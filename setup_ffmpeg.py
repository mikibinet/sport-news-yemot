"""Select the installed FFmpeg or the pinned, cached Python-wheel binary.

The GitHub Actions runner image is not guaranteed to ship FFmpeg. Avoid
apt/network-mirror setup in each ten-minute production workflow; the Python
wheel is an open-source Linux binary distributed through the already configured
pip installation. No new paid service or remote shell is required.
"""
import os
from pathlib import Path
import shutil
import subprocess

REQUIRED_FILTERS = ("afftdn", "atempo", "agate", "equalizer", "aresample", "highpass", "lowpass")


def usable(binary):
    if not binary:
        return False
    try:
        filters = subprocess.run(
            [str(binary), "-hide_banner", "-filters"], capture_output=True,
            text=True, check=True, timeout=10,
        ).stdout
        encoders = subprocess.run(
            [str(binary), "-hide_banner", "-encoders"], capture_output=True,
            text=True, check=True, timeout=10,
        ).stdout
    except (OSError, subprocess.SubprocessError):
        return False
    filter_names = {line.split()[1] for line in filters.splitlines() if len(line.split()) > 1}
    encoder_names = {line.split()[1] for line in encoders.splitlines() if len(line.split()) > 1}
    return set(REQUIRED_FILTERS) <= filter_names and "pcm_s16le" in encoder_names


def prepare():
    system = shutil.which("ffmpeg")
    if usable(system):
        print("Verified existing FFmpeg")
        return
    import imageio_ffmpeg

    bundled = Path(imageio_ffmpeg.get_ffmpeg_exe()).resolve()
    package = Path(imageio_ffmpeg.__file__).resolve().parent
    # Explicitly require the dependency-wheel binary, not an environment
    # override or an arbitrary executable discovered elsewhere.
    if package not in bundled.parents or not usable(bundled):
        raise RuntimeError("Pinned FFmpeg wheel missing or lacks required filters")
    runner_temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    folder = runner_temp / "yemot-ffmpeg"
    folder.mkdir(exist_ok=True)
    link = folder / "ffmpeg"
    if not link.exists():
        link.symlink_to(bundled)
    elif not link.is_symlink() or link.resolve() != bundled:
        raise RuntimeError("Unexpected FFmpeg executable at setup path")
    with open(os.environ["GITHUB_PATH"], "a", encoding="utf-8") as handle:
        handle.write(str(folder) + "\n")
    print("Verified cached FFmpeg wheel fallback")


if __name__ == "__main__":
    prepare()
