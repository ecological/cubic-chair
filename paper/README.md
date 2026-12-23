# From the cubic chair to polycubes with only asymmetric tilings

Randal S. Pope · 22 December 2026 · Preprint source and finite verification

Start with Cubic_Chair.tex, the sole file with a documentclass declaration and the top-level file for arXiv. The proofs, construction data and verification procedures are in the paper. Its final page explains the role of AI. The same disclosure applies to this supplement. The scripts check the finite parts of the proof. The arguments about continuous placements and infinite tilings are mathematical arguments in the paper.

## Read or rebuild

In the directory containing this file, use an ordinary TeX Live installation with pdfLaTeX, Latin Modern, mathpazo, the AMS packages, PGF/TikZ, fancyhdr, hyperref, microtype, xcolor, geometry, booktabs and tabularx.

    pdflatex -halt-on-error Cubic_Chair.tex
    pdflatex -halt-on-error Cubic_Chair.tex

The vector illustrations are already supplied. Running python3 -B draw.py regenerates the geometry figures from the data, including the four views of a single cross-section in Figure 4. The port schematic is maintained separately in figures/port.tex.

## Verify with Python

Use Python 3.10 or newer with the standard library. Do not enable optimization or set PYTHONOPTIMIZE. There is no download step. Start from the top directory.

    python3 anc/checks/run.py

The expected end line is “All requested checks passed.” The full run is recorded in anc/verification.txt. Order of printed sets and dictionaries may vary. The --core option skips crosscheck.py, solid.py, family.py and independent56.py. For review use the full run.

* tables.py reads the TeX input tables directly. It expects this layout and may require adjustment after editorial changes.
* verify.py and axisaudit.py enumerate chair shells in two matrix conventions. They also check block geometry. The extra q = 11 search in verify.py and crosscheck.py is a cross-check on the example.
* chair.py, register.py and bridge.py test color registration, hierarchy data, contact closure, the nested seed and the relation between both solids.
* frequencies.py imports classification.py, so the full run includes both. They check the panel graph, junctions, projection from the three-color rule, the extra tags, the exact 44-pose comparison with Kamenetsky (arXiv:2610.00916v1, Appendix A), shell transitions and finite counts in Appendices A to C.
* cells56.csv specifies the lower corners of P in Section 14. verify_ball56.py uses the eight changes and checks the topological and recognition tests. independent56.py uses the lower corners and a different elimination order.
* solid.py tests local geometry at q = 11. family.py tests selected parameters including 121 and 143 and implements membership without materializing the tile.

For integer lower-corner coordinates x, y, z, run python3 anc/checks/family.py q x y z. It prints 1 if the cube is in the tile and 0 otherwise. As in Section 6, q exceeds 1 and is coprime to 210. The origin is the box center, and the input uses the unscaled unit lattice. For example, these two adjacent cubes lie on opposite sides of the singular edge in Section 9.

    python3 anc/checks/family.py 11 -694 -716 -698
    python3 anc/checks/family.py 11 -693 -716 -698

Expect 0 and 1. The eleven-network example has lower corners ranging from -728 to 727 in each coordinate. The physical units and the doubled coordinates of the logical chair tests are distinct.

## Optional independent volume check

Use a C++17 compiler with assertions enabled and allow approximately 1 GiB of free memory.

    g++ -std=c++17 -O3 anc/checks/volume.cpp -o volume
    ./volume

Compare with anc/checks/volume.log. This tests ownership of the 726³ unit cells in a period box, full voxel connectivity, the transfer edits, tip degrees and a nonmanifold edge. It does not repeat the chair shell enumeration. The direct computation is only for q = 11.

SHA256SUMS.txt lists the distributed source and reference outputs. On systems with GNU coreutils, verify the unmodified files with sha256sum -c SHA256SUMS.txt.
