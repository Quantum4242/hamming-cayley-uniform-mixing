"""Select the actual Simplified-Chinese face from Noto's multi-face TTC."""
from pathlib import Path
import os
from tempfile import gettempdir
from fontTools.ttLib import TTCollection
from matplotlib import font_manager

def sc_font(weight="Regular"):
    src=Path(os.environ.get("NOTO_CJK_DIR","/usr/share/fonts/opentype/noto"))/f"NotoSansCJK-{weight}.ttc"
    dest=Path(gettempdir())/f"qwm-NotoSansCJKsc-{weight}.otf"
    if not dest.exists():
        c=TTCollection(src)
        for f in c.fonts:
            if f["name"].getDebugName(1)=="Noto Sans CJK SC":
                f.save(dest)
                break
        else:
            raise RuntimeError("Simplified Chinese face not found")
    font_manager.fontManager.addfont(str(dest))
    return str(dest)
