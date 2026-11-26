# Breaking the Single-Coordinate Barrier for the Union-Closed Sets Conjecture ($c_{\mathrm{UC}} \ge 0.3830$)

A complete, end-to-end **Lean 4** (v4.36.0 + Mathlib v4.36.0) formalization of two universal lower bounds for Frankl's union-closed sets conjecture:

| Milestone | Lean 4 Theorem | Exact Lower Bound $c_{\mathrm{UC}}$ | Method | Axioms |
| :--- | :--- | :--- | :--- | :--- |
| **Milestone 1 (Baseline)** | `Proposal4_UnionClosed.baseline_uc_2610_02295` | $\dfrac{38288525}{100000000} = 0.38288525$ | Formalization of Costa–Sadhu ([arXiv:2610.02295](https://arxiv.org/abs/2610.02295)): independent + Liu Example 5 ($\ell_0 = 1409/2000$) two-protocol coupling, $(3,3)$ Bernstein kernel certificate, and $S = 2^{56}$ interval/Hessian certificate trees | `[propext, Classical.choice, Quot.sound]` |
| **Milestone 2 (Breakthrough)** | `Proposal4_UnionClosed.target_uc_03830` | $\dfrac{383}{1000} = \mathbf{0.3830}$ | **Greedy coordinate ordering + unconditional $A$-frozen union-closed fiber inequality + four-line finite-sum martingale second-moment reduction** (reusing $\ell_0 = 1409/2000$; breaking the exact single-coordinate barrier $c_* \approx 0.38288526$) | `[propext, Classical.choice, Quot.sound]` |

- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms** across all 13 Lean source files (13,378 lines).
- All numerical interval certificates are verified directly inside Lean 4's trusted kernel via `by decide` using fixed-precision ($S = 2^{56}$) integer arithmetic.
- Accompanying paper: [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib)).

---

## Quick Reproduction

### Prerequisites
- [elan](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.36.0` from `lean-toolchain`)
- Recommended: limit parallel threads (`LEAN_NUM_THREADS=2`) during certificate compilation if memory is constrained (note: Lake 5.0 does not accept `-j`).

### 1. Fetch Prebuilt Mathlib Cache & Build Everything

**Linux / macOS:**
```bash
lake exe cache get
LEAN_NUM_THREADS=2 lake build
```

**Windows (PowerShell):**
```powershell
lake exe cache get
$env:LEAN_NUM_THREADS = "2"
lake build
```

### 2. Verify Axioms (`#print axioms`)

Run the standalone verification harness:
```bash
lake env lean LeanResearch/Main.lean
```

Expected verbatim output:
```text
'Proposal4_UnionClosed.baseline_uc_2610_02295' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proposal4_UnionClosed.baseline_uc_2610_02295_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proposal4_UnionClosed.target_uc_03830' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proposal4_UnionClosed.target_uc_03830_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3. Optional: Audit for Forbidden Keywords

```bash
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|partial)\b|implemented_by' LeanResearch.lean LeanResearch/
```
All executable Lean code has **0 matches** (any hits occur solely inside `/-! ... -/` documentation comments).

---

## Repository Structure

```text
proj_p4_unionclosed/
├── lean-toolchain                     # leanprover/lean4:v4.36.0
├── lakefile.toml                      # Mathlib v4.36.0 dependency & LeanResearch library
├── LeanResearch.lean                  # Root library import
├── LeanResearch/
│   ├── Proposals.lean                 # Core definitions & top-level theorems (baseline_uc_2610_02295, target_uc_03830)
│   ├── Main.lean                      # Verification harness & #print axioms audit
│   ├── DiscreteEntropy.lean           # Pure finite-sum Shannon entropy, chain rule, union entropy lower bound
│   ├── Coupling.lean                  # Finite conditionally i.i.d. sequential coupling & example5Protocol
│   ├── KernelBound.lean               # Tuned kernel bound (ell0 = 1409/2000), (3,3) Bernstein cert, M1 tail reduction
│   ├── IntervalCert.lean              # Pure-kernel S = 2^56 integer interval arithmetic & tree verifier
│   ├── MixtureCert.lean               # M1 pure-kernel certificates (1D grids, 71-leaf Hessian box, 791-leaf 2D tree)
│   ├── GreedyFiber.lean               # Unconditional fiber lemma, greedy ordering, martingale bound, M2 reduction
│   ├── Milestone2Analytic.lean        # M2 rational parameters, phi_A_pos, G(24v) >= 9G(v) tails, INEQ A/B reductions
│   ├── Milestone2CertEngine.lean      # M2 bundled S = 2^56 interval evaluators & first-order MV tree verifiers
│   ├── Milestone2CertA.lean           # M2 pure-kernel certificates for G(24v) (35 segs) & INEQ A (601 leaves)
│   └── Milestone2CertB.lean           # M2 pure-kernel certificate for INEQ B (889 leaves)
├── scripts/
│   ├── gen_baseline_cert.py           # Outward-rounded certificate generator for Milestone 1
│   ├── gen_m2_cert.py                 # Outward-rounded certificate generator for Milestone 2
│   └── ...                            # Barrier verification & mathematical exploration scripts
└── paper/
    ├── main.tex                       # Publication-grade arXiv LaTeX paper
    ├── refs.bib                       # Complete BibTeX references
    └── main.pdf                       # Compiled PDF (14 pages)
```

---

## Top-Level Formal Statements (`LeanResearch/Proposals.lean`)

```lean
def IsUnionClosed (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def HasNonemptyMember (F : Finset (Finset α)) : Prop :=
  ∃ A ∈ F, A.Nonempty

def freq (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter fun A => x ∈ A).card

def IsUnionClosedLowerBound (c : ℝ) : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    IsUnionClosed F → HasNonemptyMember F →
    ∃ x : Fin n, c * (F.card : ℝ) ≤ (freq F x : ℝ)

theorem baseline_uc_2610_02295 :
    IsUnionClosedLowerBound (38288525 / 100000000 : ℝ)

theorem target_uc_03830 :
    IsUnionClosedLowerBound (383 / 1000 : ℝ)
```

---

## Building the Paper

```bash
cd paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```
