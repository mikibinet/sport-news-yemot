import sys, types, importlib.util, asyncio, tempfile, os, json, time
from pathlib import Path

feedparser = types.ModuleType('feedparser')
feedparser.parse = lambda data: types.SimpleNamespace(entries=[], version='rss20', bozo=0)
sys.modules['feedparser'] = feedparser
trafilatura = types.ModuleType('trafilatura'); trafilatura.extract = lambda *a, **k: None
sys.modules['trafilatura'] = trafilatura
spec = importlib.util.spec_from_file_location('bot', str(Path(__file__).with_name('main.py')))
bot = importlib.util.module_from_spec(spec); sys.modules['bot'] = bot; spec.loader.exec_module(bot)

# Sport5 direct article URL extraction.
html_sport5 = '''<html><body><div class="story"><a href="/articles.aspx?FolderID=64&docID=571717">סלטיק וסאות'המפטון מעוניינות בדניאל דאפה</a><span>09.12.26 - 16:26</span></div></body></html>'''
class Resp:
    def __init__(self, status=200, content=b''):
        self.status_code=status; self.content=content
        self.text=content.decode('utf-8', errors='ignore')

def fake_get(url, **kwargs):
    if 'sport5' in url:
        return Resp(200, html_sport5.encode())
    if 'walla' in url:
        return Resp(200, '<html><body><article><h2><a href="/item/123456">כתבה מעניינת על מכבי תל אביב</a></h2><time>09.12.2026 / 17:08</time></article></body></html>'.encode())
    if 'isport' in url:
        return Resp(200, '<html><body><article><h2><a href="/%D7%9B%D7%AA%D7%91%D7%94-%D7%97%D7%93%D7%A9%D7%94/">כותרת כתבה חדשה בישראל ספורט</a></h2><time>09/12/2026</time></article></body></html>'.encode())
    return Resp(404, b'')
bot.requests.get=fake_get

for cfg, expected in [
    ({'name':'s5','scrape_urls':['https://www.sport5.co.il/Homepage.aspx?FolderId=890'],'scrape_mode':'sport5'}, 'דניאל דאפה'),
    ({'name':'walla','scrape_urls':['https://sports.walla.co.il/'],'scrape_mode':'walla'}, 'מכבי תל אביב'),
    ({'name':'isport','scrape_urls':['https://isport.co.il/'],'scrape_mode':'wordpress'}, 'ישראל ספורט'),
]:
    snapshot=bot.scrape_site_listing(cfg)
    assert snapshot['ok'] and snapshot['entries'], (cfg['name'], snapshot)
    assert expected in snapshot['entries'][0]['entry']['title']

# Manual entries block across feed names, even if an origin feed is present.
state={'manual_article_keys':{}}
bot.register_manual_article(state, 'כתבה שהועלתה ידנית', 'https://site.example/story', feed_name='one')
assert bot.manual_article_was_uploaded(state, 'sport5', 'כתבה שהועלתה ידנית', 'https://different.example/story')

# Bootstrap with no timestamps chooses the first item as latest.
feeds=[{'name':'x','display_name':'X','yemot_path':'ivr2:1/','url':'https://x/rss'}]
items=[]
for idx, title in enumerate(['newest no date','older no date']):
    guid=f'g{idx}'
    items.append({'guid':guid,'entry':{'id':guid,'link':f'https://x/{idx}','title':title},'published_epoch':None,'index':idx})
st={'seen_guids':{},'feed_article_keys':{},'manual_article_keys':{},'queue':[],'bootstrapped_feeds':[],'bootstrap_complete':False,'in_flight':None}
res=bot.scan_and_enqueue(st,[{'name':'x','ok':True,'entries':items}],feeds)
assert res['added']==1 and st['queue'][0]['entry']['title']=='newest no date'

# RSS failure falls back to direct HTML page, without Google News.
def fake_get_fallback(url, **kwargs):
    if url.endswith('/rss'):
        return Resp(404, b'')
    return Resp(200, html_sport5.encode())
bot.requests.get=fake_get_fallback
snap=bot.read_one_feed({'name':'sport5','url':'https://bad.example/rss','scrape_urls':['https://www.sport5.co.il/Homepage.aspx?FolderId=890'],'scrape_mode':'sport5'})
assert snap['ok'] and snap['source_type']=='html_scrape'



# A manual registry record with a source name still suppresses the same article from every other source.
with tempfile.TemporaryDirectory() as td:
    bot.MANUAL_SYNC_FILE=os.path.join(td,'manual_uploaded.json')
    with open(bot.MANUAL_SYNC_FILE,'w',encoding='utf-8') as f:
        json.dump({'articles':[{'title':'Article uploaded by hand','url':'https://publisher.example/story','feed':'one'}]},f)
    item={'feed_cfg':{'name':'sport5'},'entry':{'title':'Article uploaded by hand','link':'https://publisher.example/story?utm_source=rss'}}
    assert bot.manual_file_matches_item(item)

# Queue cap/reset preserves candidates discovered after the reset, exactly as implemented.
feeds5=[{'name':f'f{i}','display_name':f'Feed {i}','yemot_path':f'ivr2:{i}/','url':f'https://f{i}.example/rss'} for i in range(5)]
state_q={'seen_guids':{},'feed_article_keys':{},'manual_article_keys':{},'queue':[{'guid':f'old{i}','feed_cfg':{},'entry':{}} for i in range(5)],'bootstrapped_feeds':['f0','f1','f2','f3','f4'],'in_flight':None}
new_entries=[{'guid':f'n{i}','entry':{'id':f'n{i}','link':f'https://x.example/{i}','title':f'new story {i}'},'published_epoch':100+i,'index':i} for i in range(6)]
result=bot.scan_and_enqueue(state_q,[{'name':'f0','ok':True,'entries':new_entries}],feeds5[:1])
assert result['resets']==1 and result['dropped']==10 and len(state_q['queue'])==1

print('PASS: direct Sport5/Walla/Israel Sport page extraction; no Google News dependency; manual global duplicate sync; bootstrap order; queue reset.')
