# Manuscript revision — 1 January 2027

This revision adds Section 1.1, "A general relation-code mixing criterion" (通用关系码均匀混合判据), to the bilingual manuscript and makes explicit the joint collision kernel and four-mode use of the existing relation-code modules. The original structural theorems were not changed; general spectral decisions remain attributed to QWM-06, and the Laurent-autocorrelation foundation to Cao–Luo. This is not a claim of a universal all-time structural solution of Q2.

- Original [v1.0.0 release](https://github.com/Quantum4242/hamming-cayley-uniform-mixing/releases/tag/v1.0.0) remains unchanged.
- The accepted 148-module Lean package, source/verification archives and checksums remain frozen.
- The separate [relation-code verification supplement](supplement/relation-criterion/README.md) contains earlier certified adapters and recorded replay boundaries. No new Lean execution is claimed for this manuscript revision.
- Bilingual manuscript PDFs and their SHA-256 list are regenerated for this revision; the prior release PDFs remain available at their original tag.

- The previously embedded Chinese CFF figure fonts failed in some PDF viewers. The Chinese vector figures now embed portable glyph outlines from Noto Sans CJK SC, and the bilingual decision flow is aligned with the explicit joint kernel. The original graph data and theorem conclusions are unchanged.
- The previously omitted `paper/relation_clock.py` dependency is restored from the existing exact reference analysis. The integral-spectrum examples and all fixed switch-family checks passed again in Python. Both PDFs were rebuilt with Tectonic, with no overfull boxes, missing-glyph or unresolved-reference diagnostics in the final logs; all pages were rendered for review. No Lean modules were rebuilt.
