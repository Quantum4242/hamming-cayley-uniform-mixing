# Uniform mixing on Hamming quotients and exponent-four Cayley graphs

**Bilingual independent research preprint.** This repository studies continuous-time quantum walks with ordinary adjacency Hamiltonians. It is not a peer-reviewed journal publication.

The common question is how the input parity relations constrain the observation clock and the interference needed for uniformity.

## Principal results

- Natural binary/ternary/quaternary Hamming clock zero-coset test and correction of the primitive quaternary single-generator condition.
- All-time double-Gram classification for low-density binary projections of exponent-four Cayley graphs.
- Arbitrary independent parity directions: simultaneous dyadic Walsh compatibility, four-mode equivalence for the pure group and sharp fastest positive observation time.
- Dependent directions: dyadic-clock permutation criterion, complete all-time even-multiplicity classification in dimension three, and full-direction ordinary graph families in dimensions 3b.
- Odd-eighth translation: arbitrary Borel observation laws supported on these clocks reduce to two equally weighted times. Rank-one interference is characterized by explicit phase residues; ordinary involution extension in dimension d≥5 reduces to a modulo-four linear system.
- Arbitrary coupled switch blocks and explicit unweighted infinite families with exact random-time uniformity but no instantaneous uniformity. Such explicit families attain their two-point support minimum.

The general joint relation-code criterion for arbitrary finite abelian Cayley graphs is now stated explicitly in Section 1.1. Its four-mode consequences reuse QWM-06; see the [separate certified relation-code supplement](supplement/relation-criterion/README.md). The stronger moment-count formula, specialized two-block modular simplifications and certain additional density constructions are analytic supplements, not claimed as new machine-certified statements. Previously published general spectral decidability is cited, not counted again. The paper does not claim unrestricted structural classification for every nonlinear Cayley graph (Godsil–Zhan Q2), nor general time rationality (Q4).

## Materials

- English and simplified Chinese papers, TeX sources and reproducible vector figures.
- Complete self-contained source-only Lean proof package, verification and attribution records.
- Two independent analytic routes to the ordinary involution moment-image existence theorem, with exact scope.

The independent human researcher and OpenAI ChatGPT collaborated on the research; the manuscript gives the model-use and verification boundaries. There is no personal author byline.

## Read and reproduce

- [English paper](paper-en.pdf) · [中文论文](paper-zh.pdf)
- [Paper source and figures](paper/)
- [Lean source archive](lean-source.zip) · [Browsable Lean source and verification instructions](lean/)
- [Verification report](verification/ACCEPTANCE.md) · [Full evidence archive](lean-verification.zip) · [SHA-256](LEAN-SHA256.txt)
- [Priority and citations](PRIORITY-AUDIT.md) · [Alternative moment-realization proof](INDEPENDENT-MOMENT-REALIZATION.md)

Manuscript revision (2027-01-01); original release v1.0.0 (2026-12-31) remains frozen. The 98 research modules contain 12,512 source lines and 485 standard-only axiom reports. All 148 distributed project modules (including dependencies) passed staged clean compilation and official stock LeanChecker replay with 728 standard-only axiom reports under pinned Lean and Mathlib. Upstream Mathlib objects were reused. This is a preprint and reproducibility release, not journal peer review.

The revised figure-generation scripts preserve the same graph data and use portable vector glyph outlines for Simplified Chinese. The missing exact-reference dependency `paper/relation_clock.py` is included. The original acceptance evidence remains unchanged.
