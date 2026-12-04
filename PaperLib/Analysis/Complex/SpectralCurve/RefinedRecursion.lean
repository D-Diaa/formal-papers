module

public import PaperLib.Analysis.Complex.SpectralCurve.DegreeTwo
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Sort
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Genus-Zero Refined Topological Recursion

Domain-agnostic formalization of genus-zero **Refined Topological Recursion (RTR)** on the Riemann
sphere in curve coordinates:

1. **RTR quadratic and recursion operators** (`antiSymmOmega01`, `withOmega01`, `rtrTuple`,
   `rtrQuadOp`, `rtrRecOp`, `formalQuadOp`, `formalRecOp`): the quadratic and recursion operators on
   multidifferential families $\omega_{g,n}$ (with $2g \in \mathbb{N}$), the splitting identity
   `rtrQuadOp_eq_two_mul_add_rtrRecOp`, strict-rank congruence `rtrRecOp_congr`, and coordinate
   pullback invariance `rtrQuadOp_pullback`, `rtrRecOp_pullback`.
2. **Unstable RTR correlators** (`unstableOmega01`, `unstableOmega02`, `unstableOmegaHalf1`):
   the $(0, 1)$, $(0, 2)$, and $(1/2, 1)$ differentials, symmetry `unstableOmega02_symm` for any
   non-degenerate Möbius involution via
   `PaperLib.Complex.SpectralCurve.bergmanKernel_comp_mobiusInvolution`, Bergman relation
   `bergmanKernel_sub_unstableOmega02`, and vanishing `unstableOmegaHalf1_b_zero` at
   $\mathfrak{b} = 0$.
3. **Stable RTR residue operator and Residue Decomposition Theorem** (`rtrResidueSum`,
   `rtrResidueSum_eq_finset_sum`, `residue_rtrIntegrand_self`, `residue_rtrIntegrand_self_infty`,
   `residue_rtrIntegrand_arg`, `rtrResidueSum_eq_loop_form`, `rtrResidueSum_infty_eq_loop_form`):
   rigorous extraction of the $z = z_0$ and $z = z_i$ residues using
   `PaperLib.Complex.SpectralCurve.residue_etaKernel_mul_analyticAt` (and
   `residue_etaKernelInfty_mul_analyticAt`) and `residue_div_sub_sq_mul_deriv`.
4. **Recursive RTR correlators and $\mathfrak{b} = 0$ unrefined reduction** (`rtrCorrelator`,
   `ceoRecOp`, `ceoCorrelator`, `rtrCorrelator_odd_eq_zero_of_b_zero`,
   `rtrCorrelator_zero_eq_ceo`): strong-recursion construction of stable RTR correlators, vanishing
   of all half-integer-genus correlators at $\mathfrak{b} = 0$, reduction to unrefined
   Chekhov–Eynard–Orantin topological recursion, and nontrivial Joukowsky covering witnesses.

## Main definitions

- `PaperLib.Complex.SpectralCurve.antiSymmOmega01`, `PaperLib.Complex.SpectralCurve.withOmega01`,
  `PaperLib.Complex.SpectralCurve.rtrTuple`, `PaperLib.Complex.SpectralCurve.formalQuadOp`,
  `PaperLib.Complex.SpectralCurve.formalRecOp`, `PaperLib.Complex.SpectralCurve.rtrQuadOp`,
  `PaperLib.Complex.SpectralCurve.rtrRecOp`, `PaperLib.Complex.SpectralCurve.unstableOmega01`,
  `PaperLib.Complex.SpectralCurve.unstableOmega02`,
  `PaperLib.Complex.SpectralCurve.unstableOmegaHalf1`,
  `PaperLib.Complex.SpectralCurve.rtrResidueSum`, `PaperLib.Complex.SpectralCurve.rtrCorrelator`,
  `PaperLib.Complex.SpectralCurve.ceoRecOp`, `PaperLib.Complex.SpectralCurve.ceoCorrelator`

## Main results

- `PaperLib.Complex.SpectralCurve.rtrQuadOp_eq_two_mul_add_rtrRecOp`,
  `PaperLib.Complex.SpectralCurve.rtrRecOp_congr`,
  `PaperLib.Complex.SpectralCurve.rtrQuadOp_pullback`,
  `PaperLib.Complex.SpectralCurve.rtrRecOp_pullback`,
  `PaperLib.Complex.SpectralCurve.unstableOmega02_symm`,
  `PaperLib.Complex.SpectralCurve.unstableOmegaHalf1_b_zero`,
  `PaperLib.Complex.SpectralCurve.rtrResidueSum_eq_finset_sum`,
  `PaperLib.Complex.SpectralCurve.rtrResidueSum_eq_loop_form`,
  `PaperLib.Complex.SpectralCurve.rtrResidueSum_infty_eq_loop_form`,
  `PaperLib.Complex.SpectralCurve.rtrCorrelator_odd_eq_zero_of_b_zero`,
  `PaperLib.Complex.SpectralCurve.rtrCorrelator_zero_eq_ceo`

## References

- Rick Miranda, *Algebraic Curves and Riemann Surfaces*, American Mathematical Society, 1995,
  DOI `10.1090/gsm/005`.
- Peter Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser, 2010,
  DOI `10.1007/978-0-8176-4992-0`.
- Bertrand Eynard and Nicolas Orantin, "Invariants of algebraic curves and topological expansion",
  *Communications in Number Theory and Physics*, 2007, DOI `10.4310/cntp.2007.v1.n2.a4`.
- Leonid Chekhov and Bertrand Eynard, "Hermitian matrix model free energy: Feynman graph technique
  for all genera", *Journal of High Energy Physics*, 2006, DOI `10.1088/1126-6708/2006/03/014`.
- Leonid Chekhov, Bertrand Eynard, and Nicolas Orantin, "Free energy topological expansion for the
  2-matrix model", *Journal of High Energy Physics*, 2006, DOI `10.1088/1126-6708/2006/12/053`.
-/

public noncomputable section

open Filter Topology

namespace PaperLib.Complex.SpectralCurve

/-! ### 1. RTR Quadratic and Recursion Operators on Curve Coordinates -/

section Operators

/-- Delete entry `i` from `zs` and prepend `z` at index `0`, preserving the tuple length `n`. -/
@[expose] def rtrTuple : {n : ℕ} → ℂ → (Fin n → ℂ) → Fin n → (Fin n → ℂ)
  | 0, _, _, i => i.elim0
  | _ + 1, z, zs, i => Fin.cons z (Fin.removeNth i zs)

theorem rtrTuple_def {n : ℕ} (z : ℂ) (zs : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    rtrTuple z zs i = Fin.cons z (Fin.removeNth i zs) := rfl

@[simp, grind =]
theorem rtrTuple_succ {n : ℕ} (z : ℂ) (zs : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    rtrTuple z zs i = Fin.cons z (Fin.removeNth i zs) := rfl

/-- Compatibility of `rtrTuple` with post-composition along any coordinate map `x : ℂ → ℂ`. -/
theorem comp_rtrTuple {n : ℕ} (x : ℂ → ℂ) (z : ℂ) (zs : Fin n → ℂ) (i : Fin n) :
    x ∘ rtrTuple z zs i = rtrTuple (x z) (x ∘ zs) i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    ext k; refine Fin.cases rfl (fun j ↦ ?_) k
    simp [rtrTuple, Fin.removeNth, Function.comp_apply]

/-- Anti-symmetrized `(0, 1)` differential coefficient
$\tilde{\omega}_{0,1}(z) = \frac{1}{2}(\omega_{0,1}(z) - \sigma'(z)\,\omega_{0,1}(\sigma(z)))$
in coordinate `dz`. -/
@[expose] def antiSymmOmega01 (ω01 : ℂ → ℂ) (σ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (ω01 z - ω01 (σ z) * deriv σ z) / 2

theorem antiSymmOmega01_def (ω01 : ℂ → ℂ) (σ : ℂ → ℂ) (z : ℂ) :
    antiSymmOmega01 ω01 σ z = (ω01 z - ω01 (σ z) * deriv σ z) / 2 :=
  rfl

private lemma deriv_mobiusInvolution_comp_mul {p q r z : ℂ}
    (hdet : p ^ 2 + q * r ≠ 0) (hz : r * z - p ≠ 0) :
    deriv (mobiusInvolution p q r) (mobiusInvolution p q r z) *
        deriv (mobiusInvolution p q r) z = 1 := by
  have hσz : r * mobiusInvolution p q r z - p ≠ 0 := mul_mobiusInvolution_sub_ne_zero hdet hz
  rw [deriv_mobiusInvolution hσz, deriv_mobiusInvolution hz, mul_mobiusInvolution_sub hz]
  field_simp

/-- Anti-invariance of `antiSymmOmega01` as a $1$-form under any non-degenerate Möbius
involution $\sigma$: $\sigma'(z)\,\tilde{\omega}_{0,1}(\sigma(z)) = -\tilde{\omega}_{0,1}(z)$. -/
theorem antiSymmOmega01_comp_mobiusInvolution (ω01 : ℂ → ℂ) {p q r z : ℂ}
    (hdet : p ^ 2 + q * r ≠ 0) (hz : r * z - p ≠ 0) :
    antiSymmOmega01 ω01 (mobiusInvolution p q r) (mobiusInvolution p q r z) *
        deriv (mobiusInvolution p q r) z =
      -antiSymmOmega01 ω01 (mobiusInvolution p q r) z := by
  rw [antiSymmOmega01_def, antiSymmOmega01_def, mobiusInvolution_involutive hdet hz]
  linear_combination -(ω01 z / 2) * deriv_mobiusInvolution_comp_mul hdet hz

/-- Replace the `(0, 1)` entry of a multidifferential coefficient family `ω` by `tildeω01`. -/
@[expose] def withOmega01 (tildeω01 : ℂ → ℂ) (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) :
    ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ
  | 0, 1, zs => tildeω01 (zs 0)
  | g2, k, zs => ω g2 k zs

@[simp, grind =]
theorem withOmega01_zero_one (tildeω01 : ℂ → ℂ) (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ)
    (zs : Fin 1 → ℂ) : withOmega01 tildeω01 ω 0 1 zs = tildeω01 (zs 0) := rfl

@[simp, grind =]
theorem withOmega01_of_ne (tildeω01 : ℂ → ℂ) (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ)
    {g2 k : ℕ} (h : (g2, k) ≠ (0, 1)) (zs : Fin k → ℂ) :
    withOmega01 tildeω01 ω g2 k zs = ω g2 k zs := by
  rcases g2 with _ | g2
  · rcases k with _ | _ | k
    · rfl
    · exact absurd rfl h
    · rfl
  · rfl

/-- Formal base-coordinate quadratic operator $Q^\Phi_{g, 1+n}(x; x_{[n]})$ stripped of
$(dx)^2 dx_1 \cdots dx_n$, where `g2 = 2g` encodes half-integer genera. -/
@[expose] def formalQuadOp (b : ℂ) (Φ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ)
    (g2 n : ℕ) (x : ℂ) (xs : Fin n → ℂ) : ℂ :=
  (∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n),
      Φ g1 (J.card + 1) (Fin.cons x (xs ∘ J.orderEmbOfFin rfl)) *
        Φ (g2 - g1) ((Finset.univ \ J).card + 1)
          (Fin.cons x (xs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) +
    (∑ i : Fin n, Φ g2 n (rtrTuple x xs i) / (x - xs i) ^ 2) +
    (if 2 ≤ g2 then Φ (g2 - 2) (n + 2) (Fin.cons x (Fin.cons x xs)) else 0) +
    (if 1 ≤ g2 then b * deriv (fun w ↦ Φ (g2 - 1) (n + 1) (Fin.cons w xs)) x else 0)

theorem formalQuadOp_def (b : ℂ) (Φ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ)
    (g2 n : ℕ) (x : ℂ) (xs : Fin n → ℂ) :
    formalQuadOp b Φ g2 n x xs =
      (∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n),
          Φ g1 (J.card + 1) (Fin.cons x (xs ∘ J.orderEmbOfFin rfl)) *
            Φ (g2 - g1) ((Finset.univ \ J).card + 1)
              (Fin.cons x (xs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) +
        (∑ i : Fin n, Φ g2 n (rtrTuple x xs i) / (x - xs i) ^ 2) +
        (if 2 ≤ g2 then Φ (g2 - 2) (n + 2) (Fin.cons x (Fin.cons x xs)) else 0) +
        (if 1 ≤ g2 then b * deriv (fun w ↦ Φ (g2 - 1) (n + 1) (Fin.cons w xs)) x else 0) := rfl

/-- Formal base-coordinate recursion operator $\mathrm{Rec}^\Phi_{g, 1+n}(x; x_{[n]})$, excluding
`(g1 = 0 ∧ J = ∅)` and `(g1 = g2 ∧ J = Finset.univ)`. -/
@[expose] def formalRecOp (b : ℂ) (Φ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ)
    (g2 n : ℕ) (x : ℂ) (xs : Fin n → ℂ) : ℂ :=
  (∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n),
      if (g1 = 0 ∧ J = ∅) ∨ (g1 = g2 ∧ J = Finset.univ) then 0
      else Φ g1 (J.card + 1) (Fin.cons x (xs ∘ J.orderEmbOfFin rfl)) *
        Φ (g2 - g1) ((Finset.univ \ J).card + 1)
          (Fin.cons x (xs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) +
    (∑ i : Fin n, Φ g2 n (rtrTuple x xs i) / (x - xs i) ^ 2) +
    (if 2 ≤ g2 then Φ (g2 - 2) (n + 2) (Fin.cons x (Fin.cons x xs)) else 0) +
    (if 1 ≤ g2 then b * deriv (fun w ↦ Φ (g2 - 1) (n + 1) (Fin.cons w xs)) x else 0)

theorem formalRecOp_def (b : ℂ) (Φ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ)
    (g2 n : ℕ) (x : ℂ) (xs : Fin n → ℂ) :
    formalRecOp b Φ g2 n x xs =
      (∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n),
          if (g1 = 0 ∧ J = ∅) ∨ (g1 = g2 ∧ J = Finset.univ) then 0
          else Φ g1 (J.card + 1) (Fin.cons x (xs ∘ J.orderEmbOfFin rfl)) *
            Φ (g2 - g1) ((Finset.univ \ J).card + 1)
              (Fin.cons x (xs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) +
        (∑ i : Fin n, Φ g2 n (rtrTuple x xs i) / (x - xs i) ^ 2) +
        (if 2 ≤ g2 then Φ (g2 - 2) (n + 2) (Fin.cons x (Fin.cons x xs)) else 0) +
        (if 1 ≤ g2 then b * deriv (fun w ↦ Φ (g2 - 1) (n + 1) (Fin.cons w xs)) x else 0) := rfl

/-- **Curve RTR quadratic differential operator** $Q^\omega_{g, 1+n}(z; z_{[n]})$ in coordinate
`z` (coefficient of $(dz)^2 dz_1 \cdots dz_n$, with `g2 = 2g` and $\omega_{0,1}$ replaced by
`tildeω01`). -/
@[expose] def rtrQuadOp (x : ℂ → ℂ) (b : ℂ) (tildeω01 : ℂ → ℂ)
    (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) (g2 n : ℕ) (z : ℂ) (zs : Fin n → ℂ) : ℂ :=
  let ω' := withOmega01 tildeω01 ω
  (∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n),
      ω' g1 (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) *
        ω' (g2 - g1) ((Finset.univ \ J).card + 1)
          (Fin.cons z (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) +
    (∑ i : Fin n, ω' g2 n (rtrTuple z zs i) * deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2) +
    (if 2 ≤ g2 then ω' (g2 - 2) (n + 2) (Fin.cons z (Fin.cons z zs)) else 0) +
    (if 1 ≤ g2 then
      b * deriv x z * deriv (fun w ↦ ω' (g2 - 1) (n + 1) (Fin.cons w zs) / deriv x w) z else 0)

theorem rtrQuadOp_def (x : ℂ → ℂ) (b : ℂ) (tildeω01 : ℂ → ℂ)
    (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) (g2 n : ℕ) (z : ℂ) (zs : Fin n → ℂ) :
    rtrQuadOp x b tildeω01 ω g2 n z zs =
      let ω' := withOmega01 tildeω01 ω
      (∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n),
          ω' g1 (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) *
            ω' (g2 - g1) ((Finset.univ \ J).card + 1)
              (Fin.cons z (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) +
        (∑ i : Fin n,
          ω' g2 n (rtrTuple z zs i) * deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2) +
        (if 2 ≤ g2 then ω' (g2 - 2) (n + 2) (Fin.cons z (Fin.cons z zs)) else 0) +
        (if 1 ≤ g2 then
          b * deriv x z * deriv (fun w ↦ ω' (g2 - 1) (n + 1) (Fin.cons w zs) / deriv x w) z
        else 0) := rfl

/-- **Curve RTR recursion operator** $\mathrm{Rec}^\omega_{g, 1+n}(z; z_{[n]})$, obtained from
`rtrQuadOp` by excluding the `(g1 = 0 ∧ J = ∅)` and `(g1 = g2 ∧ J = Finset.univ)` terms. -/
@[expose] def rtrRecOp (x : ℂ → ℂ) (b : ℂ) (tildeω01 : ℂ → ℂ)
    (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) (g2 n : ℕ) (z : ℂ) (zs : Fin n → ℂ) : ℂ :=
  let ω' := withOmega01 tildeω01 ω
  (∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n),
      if (g1 = 0 ∧ J = ∅) ∨ (g1 = g2 ∧ J = Finset.univ) then 0
      else ω' g1 (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) *
        ω' (g2 - g1) ((Finset.univ \ J).card + 1)
          (Fin.cons z (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) +
    (∑ i : Fin n, ω' g2 n (rtrTuple z zs i) * deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2) +
    (if 2 ≤ g2 then ω' (g2 - 2) (n + 2) (Fin.cons z (Fin.cons z zs)) else 0) +
    (if 1 ≤ g2 then
      b * deriv x z * deriv (fun w ↦ ω' (g2 - 1) (n + 1) (Fin.cons w zs) / deriv x w) z else 0)

theorem rtrRecOp_def (x : ℂ → ℂ) (b : ℂ) (tildeω01 : ℂ → ℂ)
    (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) (g2 n : ℕ) (z : ℂ) (zs : Fin n → ℂ) :
    rtrRecOp x b tildeω01 ω g2 n z zs =
      let ω' := withOmega01 tildeω01 ω
      (∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n),
          if (g1 = 0 ∧ J = ∅) ∨ (g1 = g2 ∧ J = Finset.univ) then 0
          else ω' g1 (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) *
            ω' (g2 - g1) ((Finset.univ \ J).card + 1)
              (Fin.cons z (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) +
        (∑ i : Fin n,
          ω' g2 n (rtrTuple z zs i) * deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2) +
        (if 2 ≤ g2 then ω' (g2 - 2) (n + 2) (Fin.cons z (Fin.cons z zs)) else 0) +
        (if 1 ≤ g2 then
          b * deriv x z * deriv (fun w ↦ ω' (g2 - 1) (n + 1) (Fin.cons w zs) / deriv x w) z
        else 0) := rfl

private lemma orderEmbOfFin_univ_eq_id {n : ℕ}
    (h : (Finset.univ : Finset (Fin n)).card = n) :
    ((Finset.univ : Finset (Fin n)).orderEmbOfFin h : Fin n → Fin n) = id :=
  (Finset.orderEmbOfFin_unique h (fun _ ↦ Finset.mem_univ _) strictMono_id).symm

private lemma family_cons_empty (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) (g1 : ℕ) {n : ℕ}
    (z : ℂ) (zs : Fin n → ℂ) (J : Finset (Fin n)) (hJ : J = ∅) :
    ω g1 (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) = ω g1 1 (fun _ ↦ z) := by
  subst hJ
  have hfun : ∀ (k : ℕ) (_ : k = 0) (f : Fin k → ℂ),
      ω g1 (k + 1) (Fin.cons z f) = ω g1 1 (fun _ ↦ z) := by
    rintro k rfl f; congr 1; ext i; rw [Fin.eq_zero i, Fin.cons_zero]
  exact hfun _ Finset.card_empty _

private lemma family_cons_univ (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) (g1 : ℕ) {n : ℕ}
    (z : ℂ) (zs : Fin n → ℂ) (J : Finset (Fin n)) (hJ : J = Finset.univ) :
    ω g1 (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) = ω g1 (n + 1) (Fin.cons z zs) := by
  subst hJ
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hfun : ∀ (k : ℕ) (hk : (Finset.univ : Finset (Fin n)).card = k),
      ω g1 (k + 1) (Fin.cons z (zs ∘ (Finset.univ : Finset (Fin n)).orderEmbOfFin hk)) =
        ω g1 (n + 1) (Fin.cons z zs) := by
    intro k hk; obtain rfl : k = n := hk.symm.trans hcard
    rw [orderEmbOfFin_univ_eq_id hk, Function.comp_id]
  exact hfun _ rfl

@[simp, grind =]
theorem rtrQuadOp_zero_zero (x : ℂ → ℂ) (b : ℂ) (tildeω01 : ℂ → ℂ)
    (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) (z : ℂ) (zs : Fin 0 → ℂ) :
    rtrQuadOp x b tildeω01 ω 0 0 z zs = (tildeω01 z) ^ 2 := by
  rw [rtrQuadOp_def]; dsimp only
  rw [Finset.range_one, Finset.sum_singleton, Finset.univ_unique, Finset.sum_singleton,
    family_cons_empty (withOmega01 tildeω01 ω) 0 z zs default (Subsingleton.elim _ _),
    family_cons_empty (withOmega01 tildeω01 ω) 0 z zs (Finset.univ \ default)
      (Subsingleton.elim _ _), withOmega01_zero_one, sq]
  simp

@[simp, grind =]
theorem rtrRecOp_zero_zero (x : ℂ → ℂ) (b : ℂ) (tildeω01 : ℂ → ℂ)
    (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) (z : ℂ) (zs : Fin 0 → ℂ) :
    rtrRecOp x b tildeω01 ω 0 0 z zs = 0 := by
  rw [rtrRecOp_def]; simp [fun J : Finset (Fin 0) ↦ Subsingleton.elim J ∅]

/-- Splitting identity separating $2\,\tilde{\omega}_{0,1}(z)\,\omega_{g, 1+n}(z, z_{[n]})$ from
`rtrQuadOp` whenever `(g2, n) ≠ (0, 0)`. -/
theorem rtrQuadOp_eq_two_mul_add_rtrRecOp (x : ℂ → ℂ) (b : ℂ) (tildeω01 : ℂ → ℂ)
    (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) {g2 n : ℕ} (hgn : (g2, n) ≠ (0, 0))
    (z : ℂ) (zs : Fin n → ℂ) :
    rtrQuadOp x b tildeω01 ω g2 n z zs =
      2 * tildeω01 z * ω g2 (n + 1) (Fin.cons z zs) + rtrRecOp x b tildeω01 ω g2 n z zs := by
  rw [rtrQuadOp_def, rtrRecOp_def]; dsimp only
  let term (a : ℕ) (J : Finset (Fin n)) : ℂ :=
    withOmega01 tildeω01 ω a (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) *
      withOmega01 tildeω01 ω (g2 - a) ((Finset.univ \ J).card + 1)
        (Fin.cons z (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl))
  let S : Finset (ℕ × Finset (Fin n)) := Finset.range (g2 + 1) ×ˢ Finset.univ
  let p₀ : ℕ × Finset (Fin n) := (0, ∅)
  let p₁ : ℕ × Finset (Fin n) := (g2, Finset.univ)
  have hne : p₀ ≠ p₁ := fun h ↦ by
    rcases Prod.mk.inj h with ⟨hg, hJ⟩
    exact hgn (Prod.ext hg.symm (by simpa using (congrArg Finset.card hJ).symm))
  have hsplit : ∑ p ∈ S, term p.1 p.2 =
      (∑ p ∈ S, if p = p₀ ∨ p = p₁ then term p.1 p.2 else 0) +
        ∑ p ∈ S, if p = p₀ ∨ p = p₁ then 0 else term p.1 p.2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
  have hpair : (∑ p ∈ S, if p = p₀ ∨ p = p₁ then term p.1 p.2 else 0) =
      term 0 ∅ + term g2 Finset.univ := by
    have hsub : ({p₀, p₁} : Finset (ℕ × Finset (Fin n))) ⊆ S := by
      intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
      · simp [S, p₀]
      · rw [Finset.mem_singleton.mp hp]; simp [S, p₁]
    rw [← Finset.sum_filter, show S.filter (fun p ↦ p = p₀ ∨ p = p₁) = {p₀, p₁} by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub (by simp [h]), h⟩⟩, Finset.sum_pair hne]
  have hcond : (∑ p ∈ S, if p = p₀ ∨ p = p₁ then 0 else term p.1 p.2) =
      ∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n),
        if (g1 = 0 ∧ J = ∅) ∨ (g1 = g2 ∧ J = Finset.univ) then 0 else term g1 J := by
    rw [← Finset.sum_product' (s := Finset.range (g2 + 1)) (t := Finset.univ)
      (f := fun a c ↦ if (a = 0 ∧ c = ∅) ∨ (a = g2 ∧ c = Finset.univ) then 0 else term a c)]
    refine Finset.sum_congr rfl fun ⟨a, c⟩ _ ↦ ?_; simp [p₀, p₁, Prod.ext_iff]
  have hprod : (∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n), term g1 J) =
      ∑ p ∈ S, term p.1 p.2 :=
    (Finset.sum_product' (s := Finset.range (g2 + 1)) (t := Finset.univ) (f := term)).symm
  have hne01 : (g2, n + 1) ≠ (0, 1) := fun h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, hn⟩; exact hgn (Prod.ext rfl (Nat.succ.inj hn))
  have ht₀ : term 0 ∅ = tildeω01 z * ω g2 (n + 1) (Fin.cons z zs) := by
    change withOmega01 tildeω01 ω 0 ((∅ : Finset (Fin n)).card + 1) _ *
      withOmega01 tildeω01 ω (g2 - 0) ((Finset.univ \ (∅ : Finset (Fin n))).card + 1) _ = _
    rw [Nat.sub_zero, family_cons_empty (withOmega01 tildeω01 ω) 0 z zs ∅ rfl,
      family_cons_univ (withOmega01 tildeω01 ω) g2 z zs (Finset.univ \ ∅) (by simp),
      withOmega01_zero_one, withOmega01_of_ne tildeω01 ω hne01]
  have ht₁ : term g2 Finset.univ = tildeω01 z * ω g2 (n + 1) (Fin.cons z zs) := by
    change withOmega01 tildeω01 ω g2 ((Finset.univ : Finset (Fin n)).card + 1) _ *
      withOmega01 tildeω01 ω (g2 - g2)
        ((Finset.univ \ (Finset.univ : Finset (Fin n))).card + 1) _ = _
    rw [Nat.sub_self, family_cons_univ (withOmega01 tildeω01 ω) g2 z zs Finset.univ rfl,
      family_cons_empty (withOmega01 tildeω01 ω) 0 z zs (Finset.univ \ Finset.univ) (by simp),
      withOmega01_zero_one, withOmega01_of_ne tildeω01 ω hne01, mul_comm]
  have hquad : (∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n), term g1 J) =
      2 * tildeω01 z * ω g2 (n + 1) (Fin.cons z zs) +
        ∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n),
          if (g1 = 0 ∧ J = ∅) ∨ (g1 = g2 ∧ J = Finset.univ) then 0 else term g1 J := by
    rw [hprod, hsplit, hpair, hcond, ht₀, ht₁]; ring
  change (∑ g1 ∈ Finset.range (g2 + 1), ∑ J : Finset (Fin n), term g1 J) + _ + _ + _ = _
  rw [hquad]; ring

private lemma split_bounds_of_not_extreme {g2 g1 n : ℕ} {J : Finset (Fin n)}
    (hg1 : g1 ∈ Finset.range (g2 + 1))
    (hex : ¬((g1 = 0 ∧ J = ∅) ∨ (g1 = g2 ∧ J = Finset.univ))) (w : ℕ) (hw : 1 ≤ w) :
    (g1, J.card + 1) ≠ (0, 1) ∧
      (g2 - g1, (Finset.univ \ J).card + 1) ≠ (0, 1) ∧
      w * g1 + (J.card + 1) < w * g2 + (n + 1) ∧
      w * (g2 - g1) + ((Finset.univ \ J).card + 1) < w * g2 + (n + 1) := by
  have hex1 : ¬(g1 = 0 ∧ J = ∅) := fun h ↦ hex (Or.inl h)
  have hex2 : ¬(g1 = g2 ∧ J = Finset.univ) := fun h ↦ hex (Or.inr h)
  have hg1_le : g1 ≤ g2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg1)
  have hJ_le : J.card ≤ n := by simpa using J.card_le_univ
  have hc_eq : (Finset.univ \ J).card = n - J.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_, ?_⟩
  · rcases Prod.mk.inj h with ⟨rfl, hJ0⟩
    exact hex1 ⟨rfl, Finset.card_eq_zero.mp (Nat.succ.inj hJ0)⟩
  · rcases Prod.mk.inj h with ⟨_, hJ0⟩
    exact hex2 ⟨by omega, Finset.eq_univ_of_card J (by simpa using (by omega : J.card = n))⟩
  · by_cases hJn : J.card = n
    · have hg_lt : g1 < g2 :=
        lt_of_le_of_ne hg1_le fun h ↦ hex2 ⟨h, Finset.eq_univ_of_card J (by simpa using hJn)⟩
      have hmul : w * g1 + w ≤ w * g2 := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left w (Nat.succ_le_of_lt hg_lt)
      omega
    · have hmul : w * g1 ≤ w * g2 := Nat.mul_le_mul_left w hg1_le
      omega
  · by_cases hJ0 : J.card = 0
    · have hg_pos : 1 ≤ g1 := Nat.pos_of_ne_zero fun h ↦ hex1 ⟨h, Finset.card_eq_zero.mp hJ0⟩
      have hmul : w * (g2 - g1) + w ≤ w * g2 := by
        calc w * (g2 - g1) + w ≤ w * (g2 - g1) + w * g1 :=
            Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left w hg_pos) _
          _ = w * g2 := by rw [← Nat.mul_add, Nat.sub_add_cancel hg1_le]
      omega
    · have hmul : w * (g2 - g1) ≤ w * g2 := Nat.mul_le_mul_left w (Nat.sub_le g2 g1)
      omega

/-- **Localized congruence and strict-order locality of `rtrRecOp`**: on an open set `U`,
`rtrRecOp x b tildeω01 ω g2 n z zs` for `z ∈ U`, `∀ i, zs i ∈ U` depends only on the values of
`ω g2' k'` on `U`-tuples with `1 ≤ k'`, `(g2', k') ≠ (0, 1)`, and `g2' + k' < g2 + (n + 1)`. -/
theorem rtrRecOp_congrOn {U : Set ℂ} (hU : IsOpen U) {x : ℂ → ℂ} {b : ℂ} {tildeω01 : ℂ → ℂ}
    {ω₁ ω₂ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ} {g2 n : ℕ} {z : ℂ} {zs : Fin n → ℂ}
    (hz : z ∈ U) (hzs : ∀ i, zs i ∈ U)
    (heq : ∀ g2' k', 1 ≤ k' → (g2', k') ≠ (0, 1) → g2' + k' < g2 + (n + 1) →
      ∀ ws : Fin k' → ℂ, (∀ j, ws j ∈ U) → ω₁ g2' k' ws = ω₂ g2' k' ws) :
    rtrRecOp x b tildeω01 ω₁ g2 n z zs = rtrRecOp x b tildeω01 ω₂ g2 n z zs := by
  have hcons : ∀ {k : ℕ} {w : ℂ} {ws : Fin k → ℂ}, w ∈ U → (∀ j, ws j ∈ U) →
      ∀ j : Fin (k + 1), (Fin.cons w ws : Fin (k + 1) → ℂ) j ∈ U := fun hw hws ↦ Fin.cases hw hws
  rw [rtrRecOp_def, rtrRecOp_def]; dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun g1 hg1 ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs with hex
    · rfl
    · obtain ⟨hne1, hne2, hlt1, hlt2⟩ := split_bounds_of_not_extreme hg1 hex 1 (le_refl 1)
      rw [withOmega01_of_ne tildeω01 ω₁ hne1, withOmega01_of_ne tildeω01 ω₂ hne1,
        withOmega01_of_ne tildeω01 ω₁ hne2, withOmega01_of_ne tildeω01 ω₂ hne2]
      exact congrArg₂ (· * ·)
        (heq g1 (J.card + 1) (by omega) hne1 (by simpa using hlt1) _
          (hcons hz fun j ↦ hzs (J.orderEmbOfFin rfl j)))
        (heq (g2 - g1) ((Finset.univ \ J).card + 1) (by omega) hne2 (by simpa using hlt2) _
          (hcons hz fun j ↦ hzs ((Finset.univ \ J).orderEmbOfFin rfl j)))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h01 : (g2, n) = (0, 1)
    · rcases Prod.mk.inj h01 with ⟨rfl, rfl⟩; simp
    · have hmem : ∀ j, rtrTuple z zs i j ∈ U := by
        rcases n with _ | m; · exact i.elim0
        intro j; rw [rtrTuple_succ]
        exact Fin.cases hz (fun k ↦ by simpa [Fin.removeNth] using hzs (i.succAbove k)) j
      rw [withOmega01_of_ne tildeω01 ω₁ h01, withOmega01_of_ne tildeω01 ω₂ h01,
        heq g2 n (Nat.succ_le_of_lt i.pos) h01 (by omega) _ hmem]
  · split_ifs with hg2
    · have hne : (g2 - 2, n + 2) ≠ (0, 1) := fun h ↦ by rcases Prod.mk.inj h with ⟨_, hk⟩; omega
      rw [withOmega01_of_ne tildeω01 ω₁ hne, withOmega01_of_ne tildeω01 ω₂ hne,
        heq (g2 - 2) (n + 2) (by omega) hne (by omega) _ (hcons hz (hcons hz hzs))]
    · rfl
  · split_ifs with hg1
    · by_cases h01 : (g2 - 1, n + 1) = (0, 1)
      · rcases Prod.mk.inj h01 with ⟨hg0, hn0⟩
        obtain rfl : g2 = 1 := by omega
        obtain rfl : n = 0 := by omega
        simp
      · congr 1
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hU.mem_nhds hz] with w hw
        rw [withOmega01_of_ne tildeω01 ω₁ h01, withOmega01_of_ne tildeω01 ω₂ h01,
          heq (g2 - 1) (n + 1) (by omega) h01 (by omega) _ (hcons hw hzs)]
    · rfl

/-- **Congruence and strict-order locality of `rtrRecOp`**: `rtrRecOp x b tildeω01 ω g2 n z zs`
depends only on `ω g2' k'` with `1 ≤ k'`, `(g2', k') ≠ (0, 1)`, and `g2' + k' < g2 + (n + 1)`. -/
theorem rtrRecOp_congr {x : ℂ → ℂ} {b : ℂ} {tildeω01 : ℂ → ℂ}
    {ω₁ ω₂ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ} {g2 n : ℕ}
    (heq : ∀ g2' k', 1 ≤ k' → (g2', k') ≠ (0, 1) → g2' + k' < g2 + (n + 1) →
      ∀ ws : Fin k' → ℂ, ω₁ g2' k' ws = ω₂ g2' k' ws)
    (z : ℂ) (zs : Fin n → ℂ) :
    rtrRecOp x b tildeω01 ω₁ g2 n z zs = rtrRecOp x b tildeω01 ω₂ g2 n z zs :=
  rtrRecOp_congrOn isOpen_univ trivial (fun _ ↦ trivial) fun g2' k' hk hne hlt ws _ ↦
    heq g2' k' hk hne hlt ws

private lemma prod_fin_cons {n : ℕ} (f : ℂ → ℂ) (z : ℂ) (zs : Fin n → ℂ) :
    (∏ i : Fin (n + 1), f ((Fin.cons z zs : Fin (n + 1) → ℂ) i)) =
      f z * ∏ i : Fin n, f (zs i) := by
  rw [Fin.prod_univ_succ, Fin.cons_zero]; rfl

private lemma prod_orderEmbOfFin_mul_sdiff {n : ℕ} (g : Fin n → ℂ) (J : Finset (Fin n)) :
    (∏ j : Fin J.card, g (J.orderEmbOfFin rfl j)) *
        (∏ k : Fin (Finset.univ \ J).card, g ((Finset.univ \ J).orderEmbOfFin rfl k)) =
      ∏ i : Fin n, g i := by
  have hsub : ∀ S : Finset (Fin n), (∏ j : Fin S.card, g (S.orderEmbOfFin rfl j)) = ∏ i ∈ S, g i :=
    fun S ↦ by
      rw [← Finset.prod_image (s := Finset.univ)
        (fun a _ b _ hab ↦ (S.orderEmbOfFin rfl).injective hab)]
      congr 1; ext x; simp
  rw [hsub J, hsub (Finset.univ \ J), mul_comm, Finset.prod_sdiff (Finset.subset_univ J)]

private lemma prod_rtrTuple_mul_self {n : ℕ} (f : ℂ → ℂ) (z : ℂ) (zs : Fin n → ℂ) (i : Fin n) :
    (∏ k : Fin n, f (rtrTuple z zs i k)) * f (zs i) = f z * ∏ k : Fin n, f (zs k) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [rtrTuple_succ, prod_fin_cons, mul_assoc]; congr 1
    have hrem : (∏ j : Fin m, f (Fin.removeNth i zs j)) =
        ∏ j : Fin m, f (zs (i.succAbove j)) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [Fin.removeNth]
    rw [hrem, mul_comm, ← Fin.prod_univ_succAbove (fun j ↦ f (zs j)) i]

private lemma pullback_withOmega01 {x : ℂ → ℂ} {tildeω01 : ℂ → ℂ}
    {ω Φ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ}
    (hω : ∀ g2' k', (g2', k') ≠ (0, 1) → ∀ ws : Fin k' → ℂ,
      ω g2' k' ws = Φ g2' k' (x ∘ ws) * ∏ i, deriv x (ws i))
    (h01 : ∀ w, tildeω01 w = Φ 0 1 (fun _ ↦ x w) * deriv x w)
    (g2' k' : ℕ) (ws : Fin k' → ℂ) :
    withOmega01 tildeω01 ω g2' k' ws = Φ g2' k' (x ∘ ws) * ∏ i, deriv x (ws i) := by
  by_cases h : (g2', k') = (0, 1)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rw [withOmega01_zero_one, h01 (ws 0), Fin.prod_univ_one]
    congr 1; congr 1; ext i; rw [Fin.eq_zero i]; rfl
  · rw [withOmega01_of_ne tildeω01 ω h, hω g2' k' h ws]

private lemma pullback_quadSum_term {x : ℂ → ℂ} {tildeω01 : ℂ → ℂ}
    {ω Φ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ}
    (hω : ∀ g2' k', (g2', k') ≠ (0, 1) → ∀ ws : Fin k' → ℂ,
      ω g2' k' ws = Φ g2' k' (x ∘ ws) * ∏ i, deriv x (ws i))
    (h01 : ∀ w, tildeω01 w = Φ 0 1 (fun _ ↦ x w) * deriv x w)
    {g2 n : ℕ} (g1 : ℕ) (J : Finset (Fin n)) (z : ℂ) (zs : Fin n → ℂ) :
    withOmega01 tildeω01 ω g1 (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) *
        withOmega01 tildeω01 ω (g2 - g1) ((Finset.univ \ J).card + 1)
          (Fin.cons z (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl)) =
      (Φ g1 (J.card + 1) (Fin.cons (x z) ((x ∘ zs) ∘ J.orderEmbOfFin rfl)) *
        Φ (g2 - g1) ((Finset.univ \ J).card + 1)
          (Fin.cons (x z) ((x ∘ zs) ∘ (Finset.univ \ J).orderEmbOfFin rfl))) *
        ((deriv x z) ^ 2 * ∏ i, deriv x (zs i)) := by
  rw [pullback_withOmega01 hω h01, pullback_withOmega01 hω h01,
    prod_fin_cons (deriv x) z (zs ∘ J.orderEmbOfFin rfl),
    prod_fin_cons (deriv x) z (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl)]
  have hcomp : ∀ S : Finset (Fin n),
      x ∘ Fin.cons z (zs ∘ S.orderEmbOfFin rfl) = Fin.cons (x z) ((x ∘ zs) ∘ S.orderEmbOfFin rfl) :=
    fun _ ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [hcomp J, hcomp (Finset.univ \ J)]
  have hprd := prod_orderEmbOfFin_mul_sdiff (fun i ↦ deriv x (zs i)) J
  dsimp only [Function.comp_apply] at hprd ⊢
  linear_combination
    (Φ g1 (J.card + 1) (Fin.cons (x z) ((x ∘ zs) ∘ J.orderEmbOfFin rfl)) *
      Φ (g2 - g1) ((Finset.univ \ J).card + 1)
        (Fin.cons (x z) ((x ∘ zs) ∘ (Finset.univ \ J).orderEmbOfFin rfl)) *
      (deriv x z) ^ 2) * hprd

private lemma pullback_bergmanSum {x : ℂ → ℂ} {tildeω01 : ℂ → ℂ}
    {ω Φ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ}
    (hω : ∀ g2' k', (g2', k') ≠ (0, 1) → ∀ ws : Fin k' → ℂ,
      ω g2' k' ws = Φ g2' k' (x ∘ ws) * ∏ i, deriv x (ws i))
    (h01 : ∀ w, tildeω01 w = Φ 0 1 (fun _ ↦ x w) * deriv x w)
    (g2 n : ℕ) (z : ℂ) (zs : Fin n → ℂ) :
    (∑ i : Fin n, withOmega01 tildeω01 ω g2 n (rtrTuple z zs i) * deriv x z * deriv x (zs i) /
        (x z - x (zs i)) ^ 2) =
      (∑ i : Fin n, Φ g2 n (rtrTuple (x z) (x ∘ zs) i) / (x z - (x ∘ zs) i) ^ 2) *
        ((deriv x z) ^ 2 * ∏ i, deriv x (zs i)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pullback_withOmega01 hω h01, comp_rtrTuple]
  calc Φ g2 n (rtrTuple (x z) (x ∘ zs) i) * (∏ k, deriv x (rtrTuple z zs i k)) *
        deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2
      = Φ g2 n (rtrTuple (x z) (x ∘ zs) i) / (x z - (x ∘ zs) i) ^ 2 *
          (((∏ k, deriv x (rtrTuple z zs i k)) * deriv x (zs i)) * deriv x z) := by
          simp only [Function.comp_apply]; ring
    _ = Φ g2 n (rtrTuple (x z) (x ∘ zs) i) / (x z - (x ∘ zs) i) ^ 2 *
          ((deriv x z) ^ 2 * ∏ k, deriv x (zs k)) := by
          rw [prod_rtrTuple_mul_self (deriv x) z zs i]; ring

private lemma pullback_genus2_and_deriv {x : ℂ → ℂ} {b : ℂ} {tildeω01 : ℂ → ℂ}
    {ω Φ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ}
    (hω : ∀ g2' k', (g2', k') ≠ (0, 1) → ∀ ws : Fin k' → ℂ,
      ω g2' k' ws = Φ g2' k' (x ∘ ws) * ∏ i, deriv x (ws i))
    (h01 : ∀ w, tildeω01 w = Φ 0 1 (fun _ ↦ x w) * deriv x w)
    {g2 n : ℕ} {z : ℂ} {zs : Fin n → ℂ}
    (hx_an : 1 ≤ g2 → AnalyticAt ℂ x z) (hx' : 1 ≤ g2 → deriv x z ≠ 0)
    (hΦ_diff : 1 ≤ g2 →
      DifferentiableAt ℂ (fun u ↦ Φ (g2 - 1) (n + 1) (Fin.cons u (x ∘ zs))) (x z)) :
    (if 2 ≤ g2 then
      withOmega01 tildeω01 ω (g2 - 2) (n + 2) (Fin.cons z (Fin.cons z zs)) else 0) =
      (if 2 ≤ g2 then Φ (g2 - 2) (n + 2) (Fin.cons (x z) (Fin.cons (x z) (x ∘ zs))) else 0) *
        ((deriv x z) ^ 2 * ∏ i, deriv x (zs i)) ∧
    (if 1 ≤ g2 then b * deriv x z *
      deriv (fun w ↦ withOmega01 tildeω01 ω (g2 - 1) (n + 1) (Fin.cons w zs) / deriv x w) z
    else 0) =
      (if 1 ≤ g2 then
        b * deriv (fun u ↦ Φ (g2 - 1) (n + 1) (Fin.cons u (x ∘ zs))) (x z) else 0) *
        ((deriv x z) ^ 2 * ∏ i, deriv x (zs i)) := by
  constructor
  · split_ifs with hg2
    · rw [pullback_withOmega01 hω h01, prod_fin_cons (deriv x), prod_fin_cons (deriv x)]
      have hcomp : x ∘ Fin.cons z (Fin.cons z zs) = Fin.cons (x z) (Fin.cons (x z) (x ∘ zs)) := by
        ext i; exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
      rw [hcomp]; ring
    · simp
  · split_ifs with hg1
    · have hne : ∀ᶠ w in 𝓝 z, deriv x w ≠ 0 :=
        (hx_an hg1).deriv.continuousAt.eventually_ne (hx' hg1)
      have hev : (fun w ↦
          withOmega01 tildeω01 ω (g2 - 1) (n + 1) (Fin.cons w zs) / deriv x w) =ᶠ[𝓝 z]
          fun w ↦ Φ (g2 - 1) (n + 1) (Fin.cons (x w) (x ∘ zs)) * ∏ i, deriv x (zs i) := by
        filter_upwards [hne] with w hw
        rw [pullback_withOmega01 hω h01, prod_fin_cons (deriv x)]
        have hcomp : x ∘ Fin.cons w zs = Fin.cons (x w) (x ∘ zs) := by
          ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        rw [hcomp]; field_simp
      have hd : HasDerivAt
          (fun w ↦ Φ (g2 - 1) (n + 1) (Fin.cons (x w) (x ∘ zs)) * ∏ i, deriv x (zs i))
          ((deriv (fun u ↦ Φ (g2 - 1) (n + 1) (Fin.cons u (x ∘ zs))) (x z) * deriv x z) *
            ∏ i, deriv x (zs i)) z :=
        ((hΦ_diff hg1).hasDerivAt.comp z (hx_an hg1).differentiableAt.hasDerivAt).mul_const _
      rw [hev.deriv_eq, hd.deriv]; ring
    · simp

/-- **Coordinate change invariance of `rtrQuadOp`**: if `ω` pulls back `Φ` along `x` and
`tildeω01` pulls back `Φ 0 1` along `x`, then `rtrQuadOp` pulls back `formalQuadOp` up to the
differential factor `(deriv x z)^2 * ∏ i, deriv x (zs i)`. -/
theorem rtrQuadOp_pullback {x : ℂ → ℂ} {b : ℂ} {tildeω01 : ℂ → ℂ}
    {ω Φ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ} {g2 n : ℕ} {z : ℂ} {zs : Fin n → ℂ}
    (hω : ∀ g2' k', (g2', k') ≠ (0, 1) → ∀ ws : Fin k' → ℂ,
      ω g2' k' ws = Φ g2' k' (x ∘ ws) * ∏ i, deriv x (ws i))
    (h01 : ∀ w, tildeω01 w = Φ 0 1 (fun _ ↦ x w) * deriv x w)
    (hx_an : 1 ≤ g2 → AnalyticAt ℂ x z) (hx' : 1 ≤ g2 → deriv x z ≠ 0)
    (hΦ_diff : 1 ≤ g2 →
      DifferentiableAt ℂ (fun u ↦ Φ (g2 - 1) (n + 1) (Fin.cons u (x ∘ zs))) (x z)) :
    rtrQuadOp x b tildeω01 ω g2 n z zs =
      formalQuadOp b Φ g2 n (x z) (x ∘ zs) * ((deriv x z) ^ 2 * ∏ i, deriv x (zs i)) := by
  rw [rtrQuadOp_def, formalQuadOp_def]; dsimp only
  obtain ⟨h3, h4⟩ := pullback_genus2_and_deriv hω h01 hx_an hx' hΦ_diff
  rw [pullback_bergmanSum hω h01 g2 n z zs, h3, h4, add_mul, add_mul, add_mul]; congr 3
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g1 _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun J _ ↦ pullback_quadSum_term hω h01 g1 J z zs

/-- **Coordinate change invariance of `rtrRecOp`**: if `ω` pulls back `Φ` along `x` and
`tildeω01` pulls back `Φ 0 1` along `x`, then `rtrRecOp` pulls back `formalRecOp` up to
`(deriv x z)^2 * ∏ i, deriv x (zs i)`. -/
theorem rtrRecOp_pullback {x : ℂ → ℂ} {b : ℂ} {tildeω01 : ℂ → ℂ}
    {ω Φ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ} {g2 n : ℕ} {z : ℂ} {zs : Fin n → ℂ}
    (hω : ∀ g2' k', (g2', k') ≠ (0, 1) → ∀ ws : Fin k' → ℂ,
      ω g2' k' ws = Φ g2' k' (x ∘ ws) * ∏ i, deriv x (ws i))
    (h01 : ∀ w, tildeω01 w = Φ 0 1 (fun _ ↦ x w) * deriv x w)
    (hx_an : 1 ≤ g2 → AnalyticAt ℂ x z) (hx' : 1 ≤ g2 → deriv x z ≠ 0)
    (hΦ_diff : 1 ≤ g2 →
      DifferentiableAt ℂ (fun u ↦ Φ (g2 - 1) (n + 1) (Fin.cons u (x ∘ zs))) (x z)) :
    rtrRecOp x b tildeω01 ω g2 n z zs =
      formalRecOp b Φ g2 n (x z) (x ∘ zs) * ((deriv x z) ^ 2 * ∏ i, deriv x (zs i)) := by
  rw [rtrRecOp_def, formalRecOp_def]; dsimp only
  obtain ⟨h3, h4⟩ := pullback_genus2_and_deriv hω h01 hx_an hx' hΦ_diff
  rw [pullback_bergmanSum hω h01 g2 n z zs, h3, h4, add_mul, add_mul, add_mul]; congr 3
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g1 _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  split_ifs
  · simp
  · exact pullback_quadSum_term hω h01 g1 J z zs

end Operators

/-! ### 2. Unstable RTR Correlators -/

section Unstable

/-- Unstable $(0, 1)$ RTR correlator coefficient $\omega_{0,1}(z) = y(z)\,x'(z)$
(`\label{def:sc-rtr}`). -/
@[expose] def unstableOmega01 (x y : ℂ → ℂ) (z : ℂ) : ℂ := y z * deriv x z

theorem unstableOmega01_def (x y : ℂ → ℂ) (z : ℂ) : unstableOmega01 x y z = y z * deriv x z := rfl

@[simp, grind =]
theorem unstableOmega01_zero_right (x : ℂ → ℂ) (z : ℂ) : unstableOmega01 x (fun _ ↦ 0) z = 0 := by
  simp [unstableOmega01_def]

@[simp]
theorem unstableOmega01_const_left (c : ℂ) (y : ℂ → ℂ) (z : ℂ) :
    unstableOmega01 (fun _ ↦ c) y z = 0 := by simp [unstableOmega01_def]

/-- Anti-symmetrization of `unstableOmega01 x y` matches the sheet difference
$\frac{1}{2}(y(z) - y(\sigma(z)))\,x'(z)$ whenever $x \circ \sigma = x$ near $z$. -/
theorem antiSymmOmega01_unstableOmega01 {x y σ : ℂ → ℂ} {z : ℂ}
    (hx_diff : DifferentiableAt ℂ x (σ z)) (hσ_diff : DifferentiableAt ℂ σ z)
    (hx_inv : (fun w ↦ x (σ w)) =ᶠ[𝓝 z] x) :
    antiSymmOmega01 (unstableOmega01 x y) σ z = ((y z - y (σ z)) / 2) * deriv x z := by
  have hchain : deriv x (σ z) * deriv σ z = deriv x z := by
    rw [← deriv_comp z hx_diff hσ_diff]; exact hx_inv.deriv_eq
  rw [antiSymmOmega01_def, unstableOmega01_def, unstableOmega01_def]
  linear_combination -(y (σ z) / 2) * hchain

/-- Unstable $(0, 2)$ RTR correlator coefficient $\omega_{0,2}(z_1, z_2) = -\sigma'(z_2)\,
B(z_1, \sigma(z_2))$ (`\label{def:sc-rtr}`). -/
@[expose] def unstableOmega02 (σ : ℂ → ℂ) (z₁ z₂ : ℂ) : ℂ :=
  -deriv σ z₂ * bergmanKernel z₁ (σ z₂)

theorem unstableOmega02_def (σ : ℂ → ℂ) (z₁ z₂ : ℂ) :
    unstableOmega02 σ z₁ z₂ = -deriv σ z₂ * bergmanKernel z₁ (σ z₂) := rfl

@[simp]
theorem unstableOmega02_const (c z₁ z₂ : ℂ) : unstableOmega02 (fun _ ↦ c) z₁ z₂ = 0 := by
  simp [unstableOmega02_def]

/-- **Symmetry of `unstableOmega02`** for any non-degenerate Möbius involution
$\sigma = \sigma_{p,q,r}$: $\omega_{0,2}(z_1, z_2) = \omega_{0,2}(z_2, z_1)$ away from the poles
of $\sigma$, proved via `PaperLib.Complex.SpectralCurve.bergmanKernel_comp_mobiusInvolution`. -/
theorem unstableOmega02_symm {p q r z₁ z₂ : ℂ}
    (hdet : p ^ 2 + q * r ≠ 0) (hz₁ : r * z₁ - p ≠ 0) (hz₂ : r * z₂ - p ≠ 0) :
    unstableOmega02 (mobiusInvolution p q r) z₁ z₂ =
      unstableOmega02 (mobiusInvolution p q r) z₂ z₁ := by
  set σ := mobiusInvolution p q r
  have hσ₂ : r * σ z₂ - p ≠ 0 := mul_mobiusInvolution_sub_ne_zero hdet hz₂
  have hB := bergmanKernel_comp_mobiusInvolution (p := p) (q := q) (r := r) hdet hz₁ hσ₂
  rw [mobiusInvolution_involutive hdet hz₂] at hB
  rw [unstableOmega02_def, unstableOmega02_def, ← hB, bergmanKernel_comm z₂ (σ z₁)]
  calc -deriv σ z₂ * (deriv σ z₁ * deriv σ (σ z₂) * bergmanKernel (σ z₁) z₂)
      = -(deriv σ (σ z₂) * deriv σ z₂) * (deriv σ z₁ * bergmanKernel (σ z₁) z₂) := by ring
    _ = -deriv σ z₁ * bergmanKernel (σ z₁) z₂ := by
      rw [deriv_mobiusInvolution_comp_mul hdet hz₂]; ring

/-- Bergman–involution identity for `unstableOmega02`:
$B(z_1, z_2) - \omega_{0,2}(z_1, z_2) = \frac{x'(z_1)\,x'(z_2)}{(x(z_1) - x(z_2))^2}$. -/
theorem bergmanKernel_sub_unstableOmega02 {x : ℂ → ℂ} {a₂ a₁ a₀ b₂ b₁ b₀ p q r z₁ z₂ : ℂ}
    (hx_eq : ∀ w, x w = (a₂ * w ^ 2 + a₁ * w + a₀) / (b₂ * w ^ 2 + b₁ * w + b₀))
    (hN : a₁ * p + a₀ * r = a₂ * q) (hD : b₁ * p + b₀ * r = b₂ * q)
    (hD₁ : b₂ * z₁ ^ 2 + b₁ * z₁ + b₀ ≠ 0) (hD₂ : b₂ * z₂ ^ 2 + b₁ * z₂ + b₀ ≠ 0)
    (hrz₂ : r * z₂ - p ≠ 0) (hx : x z₁ ≠ x z₂) :
    bergmanKernel z₁ z₂ - unstableOmega02 (mobiusInvolution p q r) z₁ z₂ =
      deriv x z₁ * deriv x z₂ / (x z₁ - x z₂) ^ 2 := by
  rw [unstableOmega02_def, neg_mul, sub_neg_eq_add]
  exact bergmanKernel_add_mobiusInvolution hx_eq hN hD hD₁ hD₂ hrz₂ hx

/-- Unstable $(1/2, 1)$ RTR correlator coefficient (`\label{def:sc-rtr}`):
$\omega_{1/2, 1}(z) = \frac{\mathfrak{b}}{2}\bigl(-\frac{\tilde{y}'(z)}{\tilde{y}(z)} +
\sum_{c \in \mathcal{P}_+} \mu_c\,\eta^c(z)\bigr)$. -/
@[expose] def unstableOmegaHalf1 (b : ℂ) (tildeY : ℂ → ℂ) (Pplus : Finset ℂ)
    (μ : ℂ → ℂ) (eta : ℂ → ℂ → ℂ) (z : ℂ) : ℂ :=
  (b / 2) * (-deriv tildeY z / tildeY z + ∑ c ∈ Pplus, μ c * eta c z)

theorem unstableOmegaHalf1_def (b : ℂ) (tildeY : ℂ → ℂ) (Pplus : Finset ℂ)
    (μ : ℂ → ℂ) (eta : ℂ → ℂ → ℂ) (z : ℂ) :
    unstableOmegaHalf1 b tildeY Pplus μ eta z =
      (b / 2) * (-deriv tildeY z / tildeY z + ∑ c ∈ Pplus, μ c * eta c z) := rfl

@[simp, grind =]
theorem unstableOmegaHalf1_b_zero (tildeY : ℂ → ℂ) (Pplus : Finset ℂ)
    (μ : ℂ → ℂ) (eta : ℂ → ℂ → ℂ) (z : ℂ) :
    unstableOmegaHalf1 0 tildeY Pplus μ eta z = 0 := by simp [unstableOmegaHalf1_def]

@[simp, grind =]
theorem unstableOmegaHalf1_smul_b (c b : ℂ) (tildeY : ℂ → ℂ) (Pplus : Finset ℂ)
    (μ : ℂ → ℂ) (eta : ℂ → ℂ → ℂ) (z : ℂ) :
    unstableOmegaHalf1 (c * b) tildeY Pplus μ eta z =
      c * unstableOmegaHalf1 b tildeY Pplus μ eta z := by
  rw [unstableOmegaHalf1_def, unstableOmegaHalf1_def]; ring

@[simp, grind =]
theorem unstableOmegaHalf1_empty (b : ℂ) (tildeY : ℂ → ℂ) (μ : ℂ → ℂ) (eta : ℂ → ℂ → ℂ) (z : ℂ) :
    unstableOmegaHalf1 b tildeY ∅ μ eta z = (b / 2) * (-deriv tildeY z / tildeY z) := by
  simp [unstableOmegaHalf1_def]

end Unstable

/-! ### 3. Stable RTR Residue Operator and Residue Decomposition Theorem -/

section ResidueDecomposition

/-- Single-step stable RTR residue operator (`\label{def:sc-rtr}`), summing the residues of
`z ↦ eta z z₀ / (2 * tildeω01 z) * R z` over `{z₀}`, `{z₁, ..., zₙ}`, and `Pplus`. -/
@[expose] def rtrResidueSum {n : ℕ} (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ) (tildeω01 : ℂ → ℂ)
    (R : ℂ → ℂ) (z₀ : ℂ) (zs : Fin n → ℂ) : ℂ :=
  TauCeti.Contour.residue (fun z ↦ eta z z₀ / (2 * tildeω01 z) * R z) z₀ +
    ∑ i : Fin n, TauCeti.Contour.residue (fun z ↦ eta z z₀ / (2 * tildeω01 z) * R z) (zs i) +
    ∑ p ∈ Pplus, TauCeti.Contour.residue (fun z ↦ eta z z₀ / (2 * tildeω01 z) * R z) p

theorem rtrResidueSum_def {n : ℕ} (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ) (tildeω01 : ℂ → ℂ)
    (R : ℂ → ℂ) (z₀ : ℂ) (zs : Fin n → ℂ) :
    rtrResidueSum Pplus eta tildeω01 R z₀ zs =
      TauCeti.Contour.residue (fun z ↦ eta z z₀ / (2 * tildeω01 z) * R z) z₀ +
        ∑ i : Fin n, TauCeti.Contour.residue (fun z ↦ eta z z₀ / (2 * tildeω01 z) * R z) (zs i) +
        ∑ p ∈ Pplus, TauCeti.Contour.residue (fun z ↦ eta z z₀ / (2 * tildeω01 z) * R z) p := rfl

/-- Equivalence of `rtrResidueSum` with the single `Finset.sum` over
`insert z₀ (Finset.image zs Finset.univ ∪ Pplus)` when the candidate poles are pairwise disjoint. -/
theorem rtrResidueSum_eq_finset_sum {n : ℕ} (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ)
    (tildeω01 : ℂ → ℂ) (R : ℂ → ℂ) (z₀ : ℂ) (zs : Fin n → ℂ)
    (hz₀_P : z₀ ∉ Pplus) (hz₀_zs : ∀ i, z₀ ≠ zs i) (hzs_P : ∀ i, zs i ∉ Pplus)
    (hzs_inj : Function.Injective zs) :
    rtrResidueSum Pplus eta tildeω01 R z₀ zs =
      ∑ p ∈ insert z₀ (Finset.image zs Finset.univ ∪ Pplus),
        TauCeti.Contour.residue (fun z ↦ eta z z₀ / (2 * tildeω01 z) * R z) p := by
  have hz₀_not : z₀ ∉ Finset.image zs Finset.univ ∪ Pplus := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨fun ⟨i, hi⟩ ↦ hz₀_zs i hi.symm, hz₀_P⟩
  have hdisj : Disjoint (Finset.image zs Finset.univ) Pplus := by
    rw [Finset.disjoint_left]
    intro x hx hxP; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hzs_P i hxP
  rw [rtrResidueSum_def, Finset.sum_insert hz₀_not, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab ↦ hzs_inj hab)]; ring

private lemma analyticAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (w : ℂ) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) w) :
    AnalyticAt ℂ (fun z ↦ ∑ i ∈ s, f i z) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticAt_rtrLoopTail {n : ℕ} {x : ℂ → ℂ} {ωgn : (Fin n → ℂ) → ℂ}
    {zs : Fin n → ℂ} {w : ℂ} (hx_w : AnalyticAt ℂ x w)
    (hω_w : ∀ i : Fin n, AnalyticAt ℂ (fun z ↦ ωgn (rtrTuple z zs i)) w)
    (hx_ne : ∀ i : Fin n, x w ≠ x (zs i)) :
    AnalyticAt ℂ
      (fun z ↦ ∑ i : Fin n, ωgn (rtrTuple z zs i) * deriv x z * deriv x (zs i) /
        (x z - x (zs i)) ^ 2) w :=
  analyticAt_finset_sum Finset.univ _ w fun i _ ↦ (((hω_w i).mul hx_w.deriv).mul
    analyticAt_const).div ((hx_w.sub analyticAt_const).pow 2)
    (pow_ne_zero 2 (sub_ne_zero.mpr (hx_ne i)))

/-- **First pole residue (`z = z₀`) in the RTR Residue Decomposition Theorem** (finite partner
$\sigma(z)$): when $R(z) = R_0(z) + \sum_{i=1}^n \omega_{g,n}(z, z_{[n]\setminus\{i\}})
\frac{x'(z)\,x'(z_i)}{(x(z)-x(z_i))^2}$ is analytic at $z_0$, the residue at $z = z_0$ equals
$-\frac{R(z_0)}{2\,\tilde{\omega}_{0,1}(z_0)}$. -/
theorem residue_rtrIntegrand_self {n : ℕ} {x σ tildeω01 R R₀ : ℂ → ℂ}
    {ωgn : (Fin n → ℂ) → ℂ} {z₀ : ℂ} {zs : Fin n → ℂ}
    (hR : ∀ z, R z = R₀ z +
      ∑ i : Fin n, ωgn (rtrTuple z zs i) * deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2)
    (hR₀ : AnalyticAt ℂ R₀ z₀) (hx : AnalyticAt ℂ x z₀)
    (hω : ∀ i : Fin n, AnalyticAt ℂ (fun z ↦ ωgn (rtrTuple z zs i)) z₀)
    (hx_ne : ∀ i : Fin n, x z₀ ≠ x (zs i))
    (htilde : AnalyticAt ℂ tildeω01 z₀) (htilde_ne : tildeω01 z₀ ≠ 0)
    (hσ : AnalyticAt ℂ σ z₀) (hσ_ne : σ z₀ ≠ z₀) :
    TauCeti.Contour.residue
        (fun z ↦ etaKernel z (σ z) z₀ / (2 * tildeω01 z) * R z) z₀ =
      -R z₀ / (2 * tildeω01 z₀) := by
  have hR_an : AnalyticAt ℂ R z₀ := by
    rw [funext hR]; exact hR₀.add (analyticAt_rtrLoopTail hx hω hx_ne)
  have hf_an : AnalyticAt ℂ (fun z ↦ R z / (2 * tildeω01 z)) z₀ :=
    hR_an.div (analyticAt_const.mul htilde) (mul_ne_zero two_ne_zero htilde_ne)
  have heq : (fun z ↦ etaKernel z (σ z) z₀ / (2 * tildeω01 z) * R z) =
      fun z ↦ etaKernel z (σ z) z₀ * (R z / (2 * tildeω01 z)) := by ext z; ring
  rw [heq, residue_etaKernel_mul_analyticAt hf_an hσ hσ_ne, neg_div]

/-- **First pole residue (`z = z₀`) in the RTR Residue Decomposition Theorem** (infinite-partner
limit $\sigma(z) = \infty$): the residue at $z = z_0$ equals
$-\frac{R(z_0)}{2\,\tilde{\omega}_{0,1}(z_0)}$. -/
theorem residue_rtrIntegrand_self_infty {n : ℕ} {x tildeω01 R R₀ : ℂ → ℂ}
    {ωgn : (Fin n → ℂ) → ℂ} {z₀ : ℂ} {zs : Fin n → ℂ}
    (hR : ∀ z, R z = R₀ z +
      ∑ i : Fin n, ωgn (rtrTuple z zs i) * deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2)
    (hR₀ : AnalyticAt ℂ R₀ z₀) (hx : AnalyticAt ℂ x z₀)
    (hω : ∀ i : Fin n, AnalyticAt ℂ (fun z ↦ ωgn (rtrTuple z zs i)) z₀)
    (hx_ne : ∀ i : Fin n, x z₀ ≠ x (zs i))
    (htilde : AnalyticAt ℂ tildeω01 z₀) (htilde_ne : tildeω01 z₀ ≠ 0) :
    TauCeti.Contour.residue
        (fun z ↦ etaKernelInfty z z₀ / (2 * tildeω01 z) * R z) z₀ =
      -R z₀ / (2 * tildeω01 z₀) := by
  have hR_an : AnalyticAt ℂ R z₀ := by
    rw [funext hR]; exact hR₀.add (analyticAt_rtrLoopTail hx hω hx_ne)
  have hf_an : AnalyticAt ℂ (fun z ↦ R z / (2 * tildeω01 z)) z₀ :=
    hR_an.div (analyticAt_const.mul htilde) (mul_ne_zero two_ne_zero htilde_ne)
  have heq : (fun z ↦ etaKernelInfty z z₀ / (2 * tildeω01 z) * R z) =
      fun z ↦ etaKernelInfty z z₀ * (R z / (2 * tildeω01 z)) := by ext z; ring
  rw [heq, residue_etaKernelInfty_mul_analyticAt hf_an, neg_div]

/-- **Marked-point residue (`z = zs i`) in the RTR Residue Decomposition Theorem**:
each residue at $z = z_i$ equals
$\frac{d}{dw}\big|_{w = z_i}\bigl(\frac{\eta^w(z_0)}{2\,\tilde{\omega}_{0,1}(w)}\,
\omega_{g,n}(w, z_{[n]\setminus\{i\}})\bigr)$. -/
theorem residue_rtrIntegrand_arg {n : ℕ} {eta : ℂ → ℂ → ℂ} {x tildeω01 R R₀ : ℂ → ℂ}
    {ωgn : (Fin n → ℂ) → ℂ} {z₀ : ℂ} {zs : Fin n → ℂ} (i : Fin n)
    (hR : ∀ z, R z = R₀ z +
      ∑ j : Fin n, ωgn (rtrTuple z zs j) * deriv x z * deriv x (zs j) / (x z - x (zs j)) ^ 2)
    (heta : AnalyticAt ℂ (fun w ↦ eta w z₀) (zs i))
    (hR₀ : AnalyticAt ℂ R₀ (zs i)) (hx : AnalyticAt ℂ x (zs i)) (hx' : deriv x (zs i) ≠ 0)
    (hω : ∀ j : Fin n, AnalyticAt ℂ (fun z ↦ ωgn (rtrTuple z zs j)) (zs i))
    (hx_inj : ∀ j : Fin n, j ≠ i → x (zs i) ≠ x (zs j))
    (htilde : AnalyticAt ℂ tildeω01 (zs i)) (htilde_ne : tildeω01 (zs i) ≠ 0) :
    TauCeti.Contour.residue (fun z ↦ eta z z₀ / (2 * tildeω01 z) * R z) (zs i) =
      deriv (fun w ↦ eta w z₀ / (2 * tildeω01 w) * ωgn (rtrTuple w zs i)) (zs i) := by
  have hk_an : AnalyticAt ℂ (fun z ↦ eta z z₀ / (2 * tildeω01 z)) (zs i) :=
    heta.div (analyticAt_const.mul htilde) (mul_ne_zero two_ne_zero htilde_ne)
  have h0_an : AnalyticAt ℂ (fun z ↦ eta z z₀ / (2 * tildeω01 z) * R₀ z) (zs i) := hk_an.mul hR₀
  let term (j : Fin n) (z : ℂ) : ℂ :=
    (eta z z₀ / (2 * tildeω01 z) * ωgn (rtrTuple z zs j)) * deriv x z * deriv x (zs j) /
      (x z - x (zs j)) ^ 2
  have hterm_mero : ∀ j : Fin n, MeromorphicAt (term j) (zs i) := fun j ↦
    (((hk_an.mul (hω j)).mul hx.deriv).mul analyticAt_const).meromorphicAt.fun_div
      ((hx.sub analyticAt_const).pow 2).meromorphicAt
  have hsplit : (fun z ↦ eta z z₀ / (2 * tildeω01 z) * R z) =
      (fun z ↦ eta z z₀ / (2 * tildeω01 z) * R₀ z) + ∑ j : Fin n, term j := by
    ext z; simp only [Pi.add_apply, Finset.sum_apply, hR z, mul_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp only [term]; ring
  rw [hsplit,
    TauCeti.Contour.residue_add h0_an.meromorphicAt (MeromorphicAt.sum fun j _ ↦ hterm_mero j),
    TauCeti.Contour.residue_eq_zero_of_analyticAt h0_an, zero_add,
    TauCeti.Contour.residue_sum Finset.univ (fun j _ ↦ hterm_mero j),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · exact residue_div_sub_sq_mul_deriv (hk_an.mul (hω i)) hx hx'
  · intro j _ hji
    exact TauCeti.Contour.residue_eq_zero_of_analyticAt
      ((((hk_an.mul (hω j)).mul hx.deriv).mul analyticAt_const).div
        ((hx.sub analyticAt_const).pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr (hx_inj j hji))))

private lemma analyticAt_etaKernel_of_ne {σ : ℂ → ℂ} {z₀ w : ℂ}
    (hσ : AnalyticAt ℂ σ w) (hw_z₀ : w ≠ z₀) (hσ_z₀ : σ w ≠ z₀) :
    AnalyticAt ℂ (fun z ↦ etaKernel z (σ z) z₀) w := by
  rw [show (fun z ↦ etaKernel z (σ z) z₀) = fun z ↦ 1 / (z₀ - z) - 1 / (z₀ - σ z) from
    funext fun z ↦ etaKernel_def z (σ z) z₀]
  exact (analyticAt_const.div (analyticAt_const.sub analyticAt_id)
      (sub_ne_zero.mpr hw_z₀.symm)).sub
    (analyticAt_const.div (analyticAt_const.sub hσ) (sub_ne_zero.mpr hσ_z₀.symm))

private lemma analyticAt_etaKernelInfty_of_ne {z₀ w : ℂ} (hw_z₀ : w ≠ z₀) :
    AnalyticAt ℂ (fun z ↦ etaKernelInfty z z₀) w := by
  rw [show (fun z ↦ etaKernelInfty z z₀) = fun z ↦ 1 / (z₀ - z) from
    funext fun z ↦ etaKernelInfty_def z z₀]
  exact analyticAt_const.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr hw_z₀.symm)

/-- **RTR Residue Decomposition Theorem** (`\label{thm:sc-rtr-residue-decomp}`):
for $R(z) = R_0(z) + \sum_{i=1}^n \omega_{g,n}(z, z_{[n]\setminus\{i\}})
\frac{x'(z)\,x'(z_i)}{(x(z)-x(z_i))^2}$, the single-step RTR residue sum with
$\eta^z(z_0) = \frac{1}{z_0 - z} - \frac{1}{z_0 - \sigma(z)}$ decomposes into
$-\frac{R(z_0)}{2\,\tilde{\omega}_{0,1}(z_0)}$ plus the $n$ total $z_i$-derivatives plus the
remaining residues at $\mathcal{P}_+$. -/
theorem rtrResidueSum_eq_loop_form {n : ℕ} (Pplus : Finset ℂ) {x σ tildeω01 R R₀ : ℂ → ℂ}
    {ωgn : (Fin n → ℂ) → ℂ} {z₀ : ℂ} {zs : Fin n → ℂ}
    (hR : ∀ z, R z = R₀ z +
      ∑ i : Fin n, ωgn (rtrTuple z zs i) * deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2)
    (hR₀_z₀ : AnalyticAt ℂ R₀ z₀) (hx_z₀ : AnalyticAt ℂ x z₀)
    (hω_z₀ : ∀ i : Fin n, AnalyticAt ℂ (fun z ↦ ωgn (rtrTuple z zs i)) z₀)
    (hx_ne_z₀ : ∀ i : Fin n, x z₀ ≠ x (zs i))
    (htilde_z₀ : AnalyticAt ℂ tildeω01 z₀) (htilde_ne_z₀ : tildeω01 z₀ ≠ 0)
    (hσ_z₀ : AnalyticAt ℂ σ z₀) (hσ_ne_z₀ : σ z₀ ≠ z₀)
    (hR₀_zs : ∀ i : Fin n, AnalyticAt ℂ R₀ (zs i))
    (hx_zs : ∀ i : Fin n, AnalyticAt ℂ x (zs i)) (hx'_zs : ∀ i : Fin n, deriv x (zs i) ≠ 0)
    (hω_zs : ∀ i j : Fin n, AnalyticAt ℂ (fun z ↦ ωgn (rtrTuple z zs j)) (zs i))
    (hx_inj : ∀ i j : Fin n, j ≠ i → x (zs i) ≠ x (zs j))
    (htilde_zs : ∀ i : Fin n, AnalyticAt ℂ tildeω01 (zs i))
    (htilde_ne_zs : ∀ i : Fin n, tildeω01 (zs i) ≠ 0)
    (hσ_zs : ∀ i : Fin n, AnalyticAt ℂ σ (zs i))
    (hzs_ne_z₀ : ∀ i : Fin n, zs i ≠ z₀) (hσ_zs_ne : ∀ i : Fin n, σ (zs i) ≠ z₀) :
    rtrResidueSum Pplus (fun z c ↦ etaKernel z (σ z) c) tildeω01 R z₀ zs =
      -R z₀ / (2 * tildeω01 z₀) +
        ∑ i : Fin n,
          deriv (fun w ↦ etaKernel w (σ w) z₀ / (2 * tildeω01 w) * ωgn (rtrTuple w zs i)) (zs i) +
        ∑ p ∈ Pplus,
          TauCeti.Contour.residue (fun z ↦ etaKernel z (σ z) z₀ / (2 * tildeω01 z) * R z) p := by
  rw [rtrResidueSum_def,
    residue_rtrIntegrand_self hR hR₀_z₀ hx_z₀ hω_z₀ hx_ne_z₀ htilde_z₀ htilde_ne_z₀ hσ_z₀ hσ_ne_z₀]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ residue_rtrIntegrand_arg i hR
    (analyticAt_etaKernel_of_ne (hσ_zs i) (hzs_ne_z₀ i) (hσ_zs_ne i))
    (hR₀_zs i) (hx_zs i) (hx'_zs i) (hω_zs i) (hx_inj i) (htilde_zs i) (htilde_ne_zs i)

/-- **Infinite-partner RTR Residue Decomposition Theorem** (`\label{thm:sc-rtr-residue-decomp}`),
for $\eta^z_\infty(z_0) = \frac{1}{z_0 - z}$ when $\sigma(z) = \infty$. -/
theorem rtrResidueSum_infty_eq_loop_form {n : ℕ} (Pplus : Finset ℂ) {x tildeω01 R R₀ : ℂ → ℂ}
    {ωgn : (Fin n → ℂ) → ℂ} {z₀ : ℂ} {zs : Fin n → ℂ}
    (hR : ∀ z, R z = R₀ z +
      ∑ i : Fin n, ωgn (rtrTuple z zs i) * deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2)
    (hR₀_z₀ : AnalyticAt ℂ R₀ z₀) (hx_z₀ : AnalyticAt ℂ x z₀)
    (hω_z₀ : ∀ i : Fin n, AnalyticAt ℂ (fun z ↦ ωgn (rtrTuple z zs i)) z₀)
    (hx_ne_z₀ : ∀ i : Fin n, x z₀ ≠ x (zs i))
    (htilde_z₀ : AnalyticAt ℂ tildeω01 z₀) (htilde_ne_z₀ : tildeω01 z₀ ≠ 0)
    (hR₀_zs : ∀ i : Fin n, AnalyticAt ℂ R₀ (zs i))
    (hx_zs : ∀ i : Fin n, AnalyticAt ℂ x (zs i)) (hx'_zs : ∀ i : Fin n, deriv x (zs i) ≠ 0)
    (hω_zs : ∀ i j : Fin n, AnalyticAt ℂ (fun z ↦ ωgn (rtrTuple z zs j)) (zs i))
    (hx_inj : ∀ i j : Fin n, j ≠ i → x (zs i) ≠ x (zs j))
    (htilde_zs : ∀ i : Fin n, AnalyticAt ℂ tildeω01 (zs i))
    (htilde_ne_zs : ∀ i : Fin n, tildeω01 (zs i) ≠ 0)
    (hzs_ne_z₀ : ∀ i : Fin n, zs i ≠ z₀) :
    rtrResidueSum Pplus etaKernelInfty tildeω01 R z₀ zs =
      -R z₀ / (2 * tildeω01 z₀) +
        ∑ i : Fin n,
          deriv (fun w ↦ etaKernelInfty w z₀ / (2 * tildeω01 w) * ωgn (rtrTuple w zs i)) (zs i) +
        ∑ p ∈ Pplus,
          TauCeti.Contour.residue (fun z ↦ etaKernelInfty z z₀ / (2 * tildeω01 z) * R z) p := by
  rw [rtrResidueSum_def,
    residue_rtrIntegrand_self_infty hR hR₀_z₀ hx_z₀ hω_z₀ hx_ne_z₀ htilde_z₀ htilde_ne_z₀]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ residue_rtrIntegrand_arg i hR
    (analyticAt_etaKernelInfty_of_ne (hzs_ne_z₀ i))
    (hR₀_zs i) (hx_zs i) (hx'_zs i) (hω_zs i) (hx_inj i) (htilde_zs i) (htilde_ne_zs i)

end ResidueDecomposition

/-! ### 4. Recursive RTR Correlators and $\mathfrak{b} = 0$ Unrefined Reduction -/

section ReductionAndWitnesses

/-- Single recursive step for RTR correlators given lower-order correlators `prev`. -/
@[expose] def rtrStep (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ) (eta : ℂ → ℂ → ℂ) (b : ℂ)
    (prev : ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ) : ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ
  | _, 0, _ => 0
  | g2, n + 1, zs =>
    if g2 = 0 ∧ n = 0 then unstableOmega01 x y (zs 0)
    else if h01 : g2 = 0 ∧ n = 1 then unstableOmega02 σ (zs 0) (zs ⟨1, by omega⟩)
    else if g2 = 1 ∧ n = 0 then
      unstableOmegaHalf1 b (fun w ↦ (y w - y (σ w)) / 2) Pplus μ eta (zs 0)
    else
      let tildeω01 := antiSymmOmega01 (unstableOmega01 x y) σ
      rtrResidueSum Pplus eta tildeω01
        (fun z ↦ rtrRecOp x b tildeω01 prev g2 n z (Fin.tail zs)) (zs 0) (Fin.tail zs)

/-- Fuel-bounded auxiliary family computing `rtrCorrelator` in `d` recursion steps. -/
@[expose] def rtrAux (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ) (eta : ℂ → ℂ → ℂ) (b : ℂ) :
    ℕ → ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ
  | 0, g2, m, zs => rtrStep x y σ Pplus μ eta b (fun _ _ _ ↦ 0) g2 m zs
  | d + 1, g2, m, zs => rtrStep x y σ Pplus μ eta b (rtrAux x y σ Pplus μ eta b d) g2 m zs

private lemma rtrAux_eq_of_le (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ)
    (eta : ℂ → ℂ → ℂ) (b : ℂ) (d₁ : ℕ) :
    ∀ d₂ g2 m, g2 + m ≤ d₁ → g2 + m ≤ d₂ →
      ∀ zs : Fin m → ℂ,
        rtrAux x y σ Pplus μ eta b d₁ g2 m zs = rtrAux x y σ Pplus μ eta b d₂ g2 m zs := by
  induction d₁ with
  | zero =>
    intro d₂ g2 m h₁ _ _; obtain rfl : m = 0 := by omega
    cases d₂ <;> rfl
  | succ d₁ ih =>
    intro d₂ g2 m h₁ h₂ zs
    rcases m with _ | n
    · cases d₂ <;> rfl
    · rcases d₂ with _ | d₂
      · omega
      simp only [rtrAux, rtrStep]
      split_ifs <;> try rfl
      simp only [rtrResidueSum_def]
      have hrec : ∀ z,
          rtrRecOp x b (antiSymmOmega01 (unstableOmega01 x y) σ)
            (rtrAux x y σ Pplus μ eta b d₁) g2 n z (Fin.tail zs) =
          rtrRecOp x b (antiSymmOmega01 (unstableOmega01 x y) σ)
            (rtrAux x y σ Pplus μ eta b d₂) g2 n z (Fin.tail zs) :=
        fun z ↦ rtrRecOp_congr
          (fun g2' k' _ _ hlt ws ↦ ih d₂ g2' k' (by omega) (by omega) ws) z (Fin.tail zs)
      simp_rw [hrec]

/-- **Genus-zero RTR correlators** $\omega_{g, m}(z_1, \dots, z_m)$ (`\label{def:sc-rtr}`),
uniting unstable $(0, 1)$, $(0, 2)$, $(1/2, 1)$ with the stable residue recursion on `g2 + m`. -/
@[expose] def rtrCorrelator (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ) (eta : ℂ → ℂ → ℂ)
    (b : ℂ) (g2 m : ℕ) (zs : Fin m → ℂ) : ℂ :=
  rtrAux x y σ Pplus μ eta b (g2 + m) g2 m zs

theorem rtrCorrelator_def (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ) (eta : ℂ → ℂ → ℂ)
    (b : ℂ) (g2 m : ℕ) (zs : Fin m → ℂ) :
    rtrCorrelator x y σ Pplus μ eta b g2 m zs = rtrAux x y σ Pplus μ eta b (g2 + m) g2 m zs := rfl

@[simp, grind =]
theorem rtrCorrelator_zero_vars (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ)
    (eta : ℂ → ℂ → ℂ) (b : ℂ) (g2 : ℕ) (zs : Fin 0 → ℂ) :
    rtrCorrelator x y σ Pplus μ eta b g2 0 zs = 0 := by rw [rtrCorrelator_def]; cases g2 <;> rfl

@[simp, grind =]
theorem rtrCorrelator_zero_one (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ)
    (eta : ℂ → ℂ → ℂ) (b : ℂ) (zs : Fin 1 → ℂ) :
    rtrCorrelator x y σ Pplus μ eta b 0 1 zs = unstableOmega01 x y (zs 0) := by
  simp [rtrCorrelator_def, rtrAux, rtrStep]

@[simp, grind =]
theorem rtrCorrelator_zero_two (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ)
    (eta : ℂ → ℂ → ℂ) (b : ℂ) (zs : Fin 2 → ℂ) :
    rtrCorrelator x y σ Pplus μ eta b 0 2 zs = unstableOmega02 σ (zs 0) (zs 1) := by
  simp [rtrCorrelator_def, rtrAux, rtrStep]

@[simp, grind =]
theorem rtrCorrelator_one_one (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ)
    (eta : ℂ → ℂ → ℂ) (b : ℂ) (zs : Fin 1 → ℂ) :
    rtrCorrelator x y σ Pplus μ eta b 1 1 zs =
      unstableOmegaHalf1 b (fun w ↦ (y w - y (σ w)) / 2) Pplus μ eta (zs 0) := by
  simp [rtrCorrelator_def, rtrAux, rtrStep]

/-- **Stable RTR recursion equation** (`\label{def:sc-rtr}`): for `2 ≤ g2 + n`,
`rtrCorrelator` satisfies the single-step residue recursion on `rtrRecOp`. -/
theorem rtrCorrelator_stable (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ)
    (eta : ℂ → ℂ → ℂ) (b : ℂ) {g2 n : ℕ} (hstab : 2 ≤ g2 + n) (z₀ : ℂ) (zs : Fin n → ℂ) :
    rtrCorrelator x y σ Pplus μ eta b g2 (n + 1) (Fin.cons z₀ zs) =
      rtrResidueSum Pplus eta (antiSymmOmega01 (unstableOmega01 x y) σ)
        (fun z ↦ rtrRecOp x b (antiSymmOmega01 (unstableOmega01 x y) σ)
          (rtrCorrelator x y σ Pplus μ eta b) g2 n z zs) z₀ zs := by
  rw [rtrCorrelator_def, show g2 + (n + 1) = (g2 + n) + 1 by omega, rtrAux, rtrStep,
    ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
    Fin.cons_zero, Fin.tail_cons]
  simp only [rtrResidueSum_def]
  have hrec : ∀ z,
      rtrRecOp x b (antiSymmOmega01 (unstableOmega01 x y) σ)
        (rtrAux x y σ Pplus μ eta b (g2 + n)) g2 n z zs =
      rtrRecOp x b (antiSymmOmega01 (unstableOmega01 x y) σ)
        (rtrCorrelator x y σ Pplus μ eta b) g2 n z zs :=
    fun z ↦ rtrRecOp_congr (fun g2' k' _ _ hlt ws ↦
      rtrAux_eq_of_le x y σ Pplus μ eta b (g2 + n) (g2' + k') g2' k' (by omega) (le_refl _) ws) z zs
  simp_rw [hrec]

/-- Unrefined Chekhov–Eynard–Orantin (CEO) recursion operator $\mathrm{Rec}^{\mathrm{CEO}}_{g,1+n}$
on integer-genus correlator families `ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ` (no $\mathfrak{b}
\partial_z$ term, and genus shift $g - 1$ instead of $g - 1/2$). -/
@[expose] def ceoRecOp (x : ℂ → ℂ) (tildeω01 : ℂ → ℂ)
    (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) (g n : ℕ) (z : ℂ) (zs : Fin n → ℂ) : ℂ :=
  let ω' := withOmega01 tildeω01 ω
  (∑ g1 ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
      if (g1 = 0 ∧ J = ∅) ∨ (g1 = g ∧ J = Finset.univ) then 0
      else ω' g1 (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) *
        ω' (g - g1) ((Finset.univ \ J).card + 1)
          (Fin.cons z (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) +
    (∑ i : Fin n, ω' g n (rtrTuple z zs i) * deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2) +
    (if 1 ≤ g then ω' (g - 1) (n + 2) (Fin.cons z (Fin.cons z zs)) else 0)

theorem ceoRecOp_def (x : ℂ → ℂ) (tildeω01 : ℂ → ℂ)
    (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) (g n : ℕ) (z : ℂ) (zs : Fin n → ℂ) :
    ceoRecOp x tildeω01 ω g n z zs =
      let ω' := withOmega01 tildeω01 ω
      (∑ g1 ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
          if (g1 = 0 ∧ J = ∅) ∨ (g1 = g ∧ J = Finset.univ) then 0
          else ω' g1 (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) *
            ω' (g - g1) ((Finset.univ \ J).card + 1)
              (Fin.cons z (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) +
        (∑ i : Fin n,
          ω' g n (rtrTuple z zs i) * deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2) +
        (if 1 ≤ g then ω' (g - 1) (n + 2) (Fin.cons z (Fin.cons z zs)) else 0) := rfl

/-- Strict-rank congruence for `ceoRecOp`. -/
theorem ceoRecOp_congr {x : ℂ → ℂ} {tildeω01 : ℂ → ℂ}
    {ω₁ ω₂ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ} {g n : ℕ}
    (heq : ∀ g' k', 1 ≤ k' → (g', k') ≠ (0, 1) → 2 * g' + k' < 2 * g + (n + 1) →
      ∀ ws : Fin k' → ℂ, ω₁ g' k' ws = ω₂ g' k' ws)
    (z : ℂ) (zs : Fin n → ℂ) :
    ceoRecOp x tildeω01 ω₁ g n z zs = ceoRecOp x tildeω01 ω₂ g n z zs := by
  rw [ceoRecOp_def, ceoRecOp_def]; dsimp only
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun g1 hg1 ↦ Finset.sum_congr rfl fun J _ ↦ ?_
      split_ifs with hex
      · rfl
      · obtain ⟨hne1, hne2, hlt1, hlt2⟩ := split_bounds_of_not_extreme hg1 hex 2 (by omega)
        rw [withOmega01_of_ne tildeω01 ω₁ hne1, withOmega01_of_ne tildeω01 ω₂ hne1,
          withOmega01_of_ne tildeω01 ω₁ hne2, withOmega01_of_ne tildeω01 ω₂ hne2,
          heq g1 (J.card + 1) (by omega) hne1 hlt1 _,
          heq (g - g1) ((Finset.univ \ J).card + 1) (by omega) hne2 hlt2 _]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h01 : (g, n) = (0, 1)
      · rcases Prod.mk.inj h01 with ⟨rfl, rfl⟩; simp
      · rw [withOmega01_of_ne tildeω01 ω₁ h01, withOmega01_of_ne tildeω01 ω₂ h01,
          heq g n (Nat.succ_le_of_lt i.pos) h01 (by omega) _]
  · split_ifs with hg1
    · have hne : (g - 1, n + 2) ≠ (0, 1) := fun h ↦ by rcases Prod.mk.inj h with ⟨_, hk⟩; omega
      rw [withOmega01_of_ne tildeω01 ω₁ hne, withOmega01_of_ne tildeω01 ω₂ hne,
        heq (g - 1) (n + 2) (by omega) hne (by omega) _]
    · rfl

/-- Single recursive step for unrefined Chekhov–Eynard–Orantin (CEO) correlators. -/
@[expose] def ceoStep (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ)
    (prev : ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ) : ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ
  | _, 0, _ => 0
  | g, n + 1, zs =>
    if g = 0 ∧ n = 0 then unstableOmega01 x y (zs 0)
    else if h01 : g = 0 ∧ n = 1 then unstableOmega02 σ (zs 0) (zs ⟨1, by omega⟩)
    else
      let tildeω01 := antiSymmOmega01 (unstableOmega01 x y) σ
      rtrResidueSum Pplus eta tildeω01
        (fun z ↦ ceoRecOp x tildeω01 prev g n z (Fin.tail zs)) (zs 0) (Fin.tail zs)

/-- Fuel-bounded auxiliary family computing `ceoCorrelator` in `d` steps. -/
@[expose] def ceoAux (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ) :
    ℕ → ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ
  | 0, g, m, zs => ceoStep x y σ Pplus eta (fun _ _ _ ↦ 0) g m zs
  | d + 1, g, m, zs => ceoStep x y σ Pplus eta (ceoAux x y σ Pplus eta d) g m zs

private lemma ceoAux_eq_of_le (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ) (d₁ : ℕ) :
    ∀ d₂ g m, 2 * g + m ≤ d₁ → 2 * g + m ≤ d₂ →
      ∀ zs : Fin m → ℂ, ceoAux x y σ Pplus eta d₁ g m zs = ceoAux x y σ Pplus eta d₂ g m zs := by
  induction d₁ with
  | zero =>
    intro d₂ g m h₁ _ _; obtain rfl : m = 0 := by omega
    cases d₂ <;> rfl
  | succ d₁ ih =>
    intro d₂ g m h₁ h₂ zs
    rcases m with _ | n
    · cases d₂ <;> rfl
    · rcases d₂ with _ | d₂
      · omega
      simp only [ceoAux, ceoStep]
      split_ifs <;> try rfl
      simp only [rtrResidueSum_def]
      have hrec : ∀ z,
          ceoRecOp x (antiSymmOmega01 (unstableOmega01 x y) σ)
            (ceoAux x y σ Pplus eta d₁) g n z (Fin.tail zs) =
          ceoRecOp x (antiSymmOmega01 (unstableOmega01 x y) σ)
            (ceoAux x y σ Pplus eta d₂) g n z (Fin.tail zs) :=
        fun z ↦ ceoRecOp_congr
          (fun g' k' _ _ hlt ws ↦ ih d₂ g' k' (by omega) (by omega) ws) z (Fin.tail zs)
      simp_rw [hrec]

/-- **Unrefined Chekhov–Eynard–Orantin (CEO) topological recursion correlators**
$\omega^{\mathrm{CEO}}_{g, m}(z_1, \dots, z_m)$ for integer genera $g \in \mathbb{N}$. -/
@[expose] def ceoCorrelator (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ)
    (g m : ℕ) (zs : Fin m → ℂ) : ℂ :=
  ceoAux x y σ Pplus eta (2 * g + m) g m zs

theorem ceoCorrelator_def (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ)
    (g m : ℕ) (zs : Fin m → ℂ) :
    ceoCorrelator x y σ Pplus eta g m zs = ceoAux x y σ Pplus eta (2 * g + m) g m zs := rfl

@[simp, grind =]
theorem ceoCorrelator_zero_vars (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ)
    (g : ℕ) (zs : Fin 0 → ℂ) : ceoCorrelator x y σ Pplus eta g 0 zs = 0 := by
  rw [ceoCorrelator_def]; cases g <;> rfl

@[simp, grind =]
theorem ceoCorrelator_zero_one (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ)
    (zs : Fin 1 → ℂ) : ceoCorrelator x y σ Pplus eta 0 1 zs = unstableOmega01 x y (zs 0) := by
  simp [ceoCorrelator_def, ceoAux, ceoStep]

@[simp, grind =]
theorem ceoCorrelator_zero_two (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ)
    (zs : Fin 2 → ℂ) : ceoCorrelator x y σ Pplus eta 0 2 zs = unstableOmega02 σ (zs 0) (zs 1) := by
  simp [ceoCorrelator_def, ceoAux, ceoStep]

theorem ceoCorrelator_stable (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (eta : ℂ → ℂ → ℂ)
    {g n : ℕ} (hstab : 2 ≤ 2 * g + n) (z₀ : ℂ) (zs : Fin n → ℂ) :
    ceoCorrelator x y σ Pplus eta g (n + 1) (Fin.cons z₀ zs) =
      rtrResidueSum Pplus eta (antiSymmOmega01 (unstableOmega01 x y) σ)
        (fun z ↦ ceoRecOp x (antiSymmOmega01 (unstableOmega01 x y) σ)
          (ceoCorrelator x y σ Pplus eta) g n z zs) z₀ zs := by
  rw [ceoCorrelator_def, show 2 * g + (n + 1) = (2 * g + n) + 1 by omega, ceoAux, ceoStep,
    ite_eq_right (by omega), dite_eq_right (by omega), Fin.cons_zero, Fin.tail_cons]
  simp only [rtrResidueSum_def]
  have hrec : ∀ z,
      ceoRecOp x (antiSymmOmega01 (unstableOmega01 x y) σ)
        (ceoAux x y σ Pplus eta (2 * g + n)) g n z zs =
      ceoRecOp x (antiSymmOmega01 (unstableOmega01 x y) σ)
        (ceoCorrelator x y σ Pplus eta) g n z zs :=
    fun z ↦ ceoRecOp_congr (fun g' k' _ _ hlt ws ↦
      ceoAux_eq_of_le x y σ Pplus eta (2 * g + n) (2 * g' + k') g' k' (by omega) (le_refl _) ws)
      z zs
  simp_rw [hrec]

private lemma rtrRecOp_b_zero_odd_eq_zero {x : ℂ → ℂ} {tildeω01 : ℂ → ℂ}
    {ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ} {g2 n : ℕ} (hodd : Odd g2)
    (hvan : ∀ g2' k', 1 ≤ k' → (g2', k') ≠ (0, 1) → g2' + k' < g2 + (n + 1) → Odd g2' →
      ∀ ws : Fin k' → ℂ, ω g2' k' ws = 0)
    (z : ℂ) (zs : Fin n → ℂ) :
    rtrRecOp x 0 tildeω01 ω g2 n z zs = 0 := by
  rw [rtrRecOp_def]; dsimp only
  have h1 : ∀ g1 ∈ Finset.range (g2 + 1), ∀ J : Finset (Fin n),
      (if (g1 = 0 ∧ J = ∅) ∨ (g1 = g2 ∧ J = Finset.univ) then (0 : ℂ)
      else withOmega01 tildeω01 ω g1 (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) *
        withOmega01 tildeω01 ω (g2 - g1) ((Finset.univ \ J).card + 1)
          (Fin.cons z (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) = 0 := by
    intro g1 hg1 J; split_ifs with hex
    · rfl
    · obtain ⟨hne1, hne2, hlt1, hlt2⟩ := split_bounds_of_not_extreme hg1 hex 1 (le_refl 1)
      have hg1_le : g1 ≤ g2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg1)
      rcases Nat.even_or_odd g1 with ⟨m, hm⟩ | hodd1
      · obtain ⟨k, hk⟩ := hodd
        rw [withOmega01_of_ne tildeω01 ω hne2, hvan (g2 - g1) _ (by omega) hne2
          (by simpa using hlt2) ⟨k - m, by omega⟩ _, mul_zero]
      · rw [withOmega01_of_ne tildeω01 ω hne1,
          hvan g1 _ (by omega) hne1 (by simpa using hlt1) hodd1 _, zero_mul]
  have h2 : ∀ i : Fin n, withOmega01 tildeω01 ω g2 n (rtrTuple z zs i) *
      deriv x z * deriv x (zs i) / (x z - x (zs i)) ^ 2 = 0 := fun i ↦ by
    have hne : (g2, n) ≠ (0, 1) := fun h ↦ Nat.not_odd_zero ((Prod.mk.inj h).1 ▸ hodd)
    rw [withOmega01_of_ne tildeω01 ω hne,
      hvan g2 n (Nat.succ_le_of_lt i.pos) hne (by omega) hodd _, zero_mul, zero_mul, zero_div]
  have h3 : (if 2 ≤ g2 then
      withOmega01 tildeω01 ω (g2 - 2) (n + 2) (Fin.cons z (Fin.cons z zs)) else 0) = 0 := by
    split_ifs with hg2
    · obtain ⟨k, hk⟩ := hodd
      have hne : (g2 - 2, n + 2) ≠ (0, 1) := fun h ↦ by have := (Prod.mk.inj h).2; omega
      rw [withOmega01_of_ne tildeω01 ω hne,
        hvan (g2 - 2) (n + 2) (by omega) hne (by omega) ⟨k - 1, by omega⟩ _]
    · rfl
  rw [Finset.sum_eq_zero fun g1 hg1 ↦ Finset.sum_eq_zero fun J _ ↦ h1 g1 hg1 J,
    Finset.sum_eq_zero fun i _ ↦ h2 i, h3]; simp

private lemma rtrAux_b_zero_odd (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ)
    (eta : ℂ → ℂ → ℂ) (d : ℕ) :
    ∀ g2 m, g2 + m ≤ d → Odd g2 → ∀ zs : Fin m → ℂ,
      rtrAux x y σ Pplus μ eta 0 d g2 m zs = 0 := by
  induction d with
  | zero =>
    intro g2 m hle _ _; obtain rfl : m = 0 := by omega
    rfl
  | succ d ih =>
    intro g2 m hle hodd zs
    rcases m with _ | n
    · rfl
    · simp only [rtrAux, rtrStep]
      split_ifs with h00 h01 h10
      · exact absurd (h00.1 ▸ hodd) Nat.not_odd_zero
      · exact absurd (h01.1 ▸ hodd) Nat.not_odd_zero
      · exact unstableOmegaHalf1_b_zero _ Pplus μ eta (zs 0)
      · have hzero : ∀ z,
            rtrRecOp x 0 (antiSymmOmega01 (unstableOmega01 x y) σ)
              (rtrAux x y σ Pplus μ eta 0 d) g2 n z (Fin.tail zs) = 0 :=
          fun z ↦ rtrRecOp_b_zero_odd_eq_zero hodd
            (fun g2' k' _ _ hlt hodd' ws ↦ ih g2' k' (by omega) hodd' ws) z (Fin.tail zs)
        simp only [rtrResidueSum_def, hzero, mul_zero,
          TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const,
          Finset.sum_const_zero, add_zero]

/-- **Half-integer genus vanishing at $\mathfrak{b} = 0$** (`\label{prop:sc-rtr-b-zero}`):
when $\mathfrak{b} = 0$, every RTR correlator of odd `g2` ($g \in \mathbb{Z}_{\ge 0} + \frac{1}{2}$)
vanishes identically. -/
theorem rtrCorrelator_odd_eq_zero_of_b_zero (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ)
    (eta : ℂ → ℂ → ℂ) {g2 m : ℕ} (hodd : Odd g2) (zs : Fin m → ℂ) :
    rtrCorrelator x y σ Pplus μ eta 0 g2 m zs = 0 :=
  rtrAux_b_zero_odd x y σ Pplus μ eta (g2 + m) g2 m (le_refl _) hodd zs

private lemma sum_range_two_mul_add_one (G : ℕ → ℂ) (g : ℕ) :
    (∑ g1 ∈ Finset.range (2 * g + 1), G g1) =
      (∑ h ∈ Finset.range (g + 1), G (2 * h)) + ∑ h ∈ Finset.range g, G (2 * h + 1) := by
  induction g with
  | zero => simp
  | succ g ih =>
    calc ∑ g1 ∈ Finset.range (2 * (g + 1) + 1), G g1
        = ∑ g1 ∈ Finset.range ((2 * g + 1) + 1 + 1), G g1 := by
          rw [show 2 * (g + 1) + 1 = (2 * g + 1) + 1 + 1 by omega]
      _ = ((∑ h ∈ Finset.range (g + 1), G (2 * h)) + ∑ h ∈ Finset.range g, G (2 * h + 1)) +
          G (2 * g + 1) + G (2 * (g + 1)) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
            show (2 * g + 1) + 1 = 2 * (g + 1) by omega]
      _ = ((∑ h ∈ Finset.range (g + 1), G (2 * h)) + G (2 * (g + 1))) +
          ((∑ h ∈ Finset.range g, G (2 * h + 1)) + G (2 * g + 1)) := by ring
      _ = (∑ h ∈ Finset.range ((g + 1) + 1), G (2 * h)) +
          ∑ h ∈ Finset.range (g + 1), G (2 * h + 1) := by
          rw [← Finset.sum_range_succ, ← Finset.sum_range_succ]

private lemma withOmega01_two_mul {tildeω01 : ℂ → ℂ} {ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ}
    (a k : ℕ) (ws : Fin k → ℂ) :
    withOmega01 tildeω01 ω (2 * a) k ws =
      withOmega01 tildeω01 (fun h m vs ↦ ω (2 * h) m vs) a k ws := by
  by_cases h01 : (a, k) = (0, 1)
  · rcases Prod.mk.inj h01 with ⟨rfl, rfl⟩; simp
  · have h01' : (2 * a, k) ≠ (0, 1) := fun eq ↦ by
      rcases Prod.mk.inj eq with ⟨h0, rfl⟩; exact h01 (Prod.ext (by omega) rfl)
    rw [withOmega01_of_ne tildeω01 ω h01', withOmega01_of_ne tildeω01 _ h01]

/-- Operator reduction at $\mathfrak{b} = 0$: when `ω` vanishes at all lower odd `g2'`,
`rtrRecOp` at `(0, 2 * g)` equals `ceoRecOp` on the integer-genus slice `g ↦ ω (2 * g)`. -/
theorem rtrRecOp_b_zero_even_eq_ceoRecOp {x : ℂ → ℂ} {tildeω01 : ℂ → ℂ}
    {ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ} {g n : ℕ}
    (hodd : ∀ g2' k', 1 ≤ k' → g2' + k' < 2 * g + (n + 1) → Odd g2' →
      ∀ ws : Fin k' → ℂ, ω g2' k' ws = 0)
    (z : ℂ) (zs : Fin n → ℂ) :
    rtrRecOp x 0 tildeω01 ω (2 * g) n z zs =
      ceoRecOp x tildeω01 (fun h k ws ↦ ω (2 * h) k ws) g n z zs := by
  rw [rtrRecOp_def, ceoRecOp_def]; dsimp only
  let term (g1 : ℕ) (J : Finset (Fin n)) : ℂ :=
    if (g1 = 0 ∧ J = ∅) ∨ (g1 = 2 * g ∧ J = Finset.univ) then 0
    else withOmega01 tildeω01 ω g1 (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) *
      withOmega01 tildeω01 ω (2 * g - g1) ((Finset.univ \ J).card + 1)
        (Fin.cons z (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl))
  have hodd_sum : (∑ h ∈ Finset.range g, ∑ J : Finset (Fin n), term (2 * h + 1) J) = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ Finset.sum_eq_zero fun J _ ↦ ?_
    have hh_lt : h < g := Finset.mem_range.mp hh
    have hex : ¬((2 * h + 1 = 0 ∧ J = ∅) ∨ (2 * h + 1 = 2 * g ∧ J = Finset.univ)) := by omega
    change (if (2 * h + 1 = 0 ∧ J = ∅) ∨ (2 * h + 1 = 2 * g ∧ J = Finset.univ) then 0 else _) = 0
    rw [ite_eq_right hex]
    have hne1 : (2 * h + 1, J.card + 1) ≠ (0, 1) := fun eq ↦ by
      rcases Prod.mk.inj eq with ⟨h0, _⟩; omega
    have hJ_le : J.card ≤ n := by simpa using J.card_le_univ
    rw [withOmega01_of_ne tildeω01 ω hne1,
      hodd (2 * h + 1) (J.card + 1) (by omega) (by omega) ⟨h, rfl⟩ _, zero_mul]
  have hzero_b : (if 1 ≤ 2 * g then (0 : ℂ) * deriv x z *
      deriv (fun w ↦ withOmega01 tildeω01 ω (2 * g - 1) (n + 1) (Fin.cons w zs) / deriv x w) z
      else 0) = 0 := by simp
  rw [hzero_b, add_zero]
  congr 1
  · congr 1
    · rw [sum_range_two_mul_add_one (fun g1 ↦ ∑ J : Finset (Fin n), term g1 J) g,
        hodd_sum, add_zero]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
      dsimp only [term]
      have hiff : ((2 * h = 0 ∧ J = ∅) ∨ (2 * h = 2 * g ∧ J = Finset.univ)) ↔
          ((h = 0 ∧ J = ∅) ∨ (h = g ∧ J = Finset.univ)) := by
        constructor <;> rintro (⟨h0, rfl⟩ | ⟨hg, rfl⟩)
        · exact Or.inl ⟨by omega, rfl⟩
        · exact Or.inr ⟨by omega, rfl⟩
        · exact Or.inl ⟨by omega, rfl⟩
        · exact Or.inr ⟨by omega, rfl⟩
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rw [show 2 * g - 2 * h = 2 * (g - h) by omega,
          withOmega01_two_mul, withOmega01_two_mul]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [withOmega01_two_mul]
  · split_ifs with h1 h2 h2
    · rw [show 2 * g - 2 = 2 * (g - 1) by omega, withOmega01_two_mul]
    · omega
    · omega
    · rfl

private lemma rtrAux_b_zero_even_eq_ceoAux (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ)
    (eta : ℂ → ℂ → ℂ) (d : ℕ) :
    ∀ g m, 2 * g + m ≤ d → ∀ zs : Fin m → ℂ,
      rtrAux x y σ Pplus μ eta 0 d (2 * g) m zs = ceoAux x y σ Pplus eta d g m zs := by
  induction d with
  | zero => intro g m hle _; obtain rfl : m = 0 := (by omega); rfl
  | succ d ih =>
    intro g m hle zs; rcases m with _ | n; · rfl
    simp only [rtrAux, rtrStep, ceoAux, ceoStep]
    by_cases h00 : g = 0 ∧ n = 0; · rcases h00 with ⟨rfl, rfl⟩; simp
    by_cases h01 : g = 0 ∧ n = 1; · rcases h01 with ⟨rfl, rfl⟩; simp
    have h200 : ¬(2 * g = 0 ∧ n = 0) := fun ⟨hg, hn⟩ ↦ h00 ⟨by simpa using hg, hn⟩
    have h201 : ¬(2 * g = 0 ∧ n = 1) := fun ⟨hg, hn⟩ ↦ h01 ⟨by simpa using hg, hn⟩
    have h210 : ¬(2 * g = 1 ∧ n = 0) := by omega
    rw [ite_eq_right h200, dite_eq_right h201, ite_eq_right h210,
      ite_eq_right h00, dite_eq_right h01]; simp only [rtrResidueSum_def]
    have hrec : ∀ z, rtrRecOp x 0 (antiSymmOmega01 (unstableOmega01 x y) σ)
          (rtrAux x y σ Pplus μ eta 0 d) (2 * g) n z (Fin.tail zs) =
        ceoRecOp x (antiSymmOmega01 (unstableOmega01 x y) σ)
          (ceoAux x y σ Pplus eta d) g n z (Fin.tail zs) := fun z ↦ by
      rw [rtrRecOp_b_zero_even_eq_ceoRecOp (fun g2' k' _ hlt hodd' ws ↦
        rtrAux_b_zero_odd x y σ Pplus μ eta d g2' k' (by omega) hodd' ws)]
      exact ceoRecOp_congr (fun g' k' _ _ hlt ws ↦ ih g' k' (by omega) ws) z (Fin.tail zs)
    simp_rw [hrec]

/-- **$\mathfrak{b} = 0$ reduction to Chekhov–Eynard–Orantin topological recursion**
(`\label{prop:sc-rtr-b-zero}`): at $\mathfrak{b} = 0$, the integer-genus RTR correlators coincide
with the unrefined CEO correlators. -/
theorem rtrCorrelator_zero_eq_ceo (x y σ : ℂ → ℂ) (Pplus : Finset ℂ) (μ : ℂ → ℂ)
    (eta : ℂ → ℂ → ℂ) (g m : ℕ) (zs : Fin m → ℂ) :
    rtrCorrelator x y σ Pplus μ eta 0 (2 * g) m zs = ceoCorrelator x y σ Pplus eta g m zs :=
  rtrAux_b_zero_even_eq_ceoAux x y σ Pplus μ eta (2 * g + m) g m (le_refl _) zs

/-- Concrete Joukowsky $(0, 1)$ witness: for $x(z) = (z^2 + 1)/z$ and $y(z) = z$,
$\omega_{0,1}(2) = 3 / 2$. -/
private theorem joukowsky_unstableOmega01_at_two :
    unstableOmega01 (fun w : ℂ ↦ (w ^ 2 + 1) / w) id 2 = 3 / 2 := by
  have hnum : HasDerivAt (fun w : ℂ ↦ w ^ 2 + 1) (2 * 2) 2 := by
    simpa using (hasDerivAt_pow 2 (2 : ℂ)).add_const (1 : ℂ)
  rw [unstableOmega01_def, (hnum.fun_div (hasDerivAt_id' (2 : ℂ)) two_ne_zero).deriv]; norm_num

/-- Concrete Joukowsky $(0, 2)$ witness: for $\sigma(z) = \sigma_{0,1,1}(z) = 1/z$,
$\omega_{0,2}(2, 3) = \omega_{0,2}(3, 2) = 1 / 25$. -/
private theorem joukowsky_unstableOmega02_at_two_three :
    unstableOmega02 (mobiusInvolution 0 1 1) 2 3 = 1 / 25 ∧
      unstableOmega02 (mobiusInvolution 0 1 1) 2 3 =
        unstableOmega02 (mobiusInvolution 0 1 1) 3 2 := by
  refine ⟨?_, unstableOmega02_symm (by norm_num) (by norm_num) (by norm_num)⟩
  rw [unstableOmega02_def, deriv_mobiusInvolution (by norm_num), bergmanKernel_def,
    mobiusInvolution_zero_left]; norm_num

/-- Concrete Residue Decomposition witness via `rtrResidueSum_eq_loop_form`: for $x(z) = z$,
$\sigma(z) = -z$, $\tilde{\omega}_{0,1}(z) = 1$, $R_0(z) = z^2$, $\omega_{g,1}(z) = z^3$,
$z_0 = 2$, $z_1 = 3$, and $\mathcal{P}_+ = \emptyset$, both sides evaluate to $-204 / 25$. -/
private theorem joukowsky_rtrResidueSum_witness :
    rtrResidueSum (n := 1) ∅ (fun z c ↦ etaKernel z (-z) c) (fun _ ↦ 1)
        (fun z ↦ z ^ 2 + z ^ 3 / (z - 3) ^ 2) 2 (fun _ ↦ 3) = -204 / 25 := by
  have hR : ∀ z : ℂ, z ^ 2 + z ^ 3 / (z - 3) ^ 2 = z ^ 2 +
      ∑ i : Fin 1, (fun ws : Fin 1 → ℂ ↦ ws 0 ^ 3) (rtrTuple z (fun _ ↦ 3) i) *
        deriv id z * deriv id ((fun _ : Fin 1 ↦ (3 : ℂ)) i) /
          (id z - id ((fun _ : Fin 1 ↦ (3 : ℂ)) i)) ^ 2 := fun z ↦ by simp [rtrTuple]
  have hdec := rtrResidueSum_eq_loop_form (n := 1) ∅ (x := id) (σ := fun z ↦ -z)
    (tildeω01 := fun _ ↦ 1) (R := fun z ↦ z ^ 2 + z ^ 3 / (z - 3) ^ 2) (R₀ := fun z ↦ z ^ 2)
    (ωgn := fun ws ↦ ws 0 ^ 3) (z₀ := 2) (zs := fun _ ↦ 3)
    hR (analyticAt_id.pow 2) analyticAt_id (fun _ ↦ analyticAt_id.pow 3) (fun _ ↦ by norm_num)
    analyticAt_const (by norm_num) analyticAt_id.neg (by norm_num)
    (fun _ ↦ analyticAt_id.pow 2) (fun _ ↦ analyticAt_id) (fun _ ↦ by simp)
    (fun _ _ ↦ analyticAt_id.pow 3) (fun _ _ h ↦ absurd (Subsingleton.elim _ _) h)
    (fun _ ↦ analyticAt_const) (fun _ ↦ by norm_num) (fun _ ↦ analyticAt_id.neg)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  rw [hdec, Finset.sum_empty, add_zero, Fin.sum_univ_one]; simp only [rtrTuple_succ, Fin.cons_zero]
  have heta : HasDerivAt (fun w : ℂ ↦ etaKernel w (-w) 2) (26 / 25 : ℂ) 3 := by
    rw [show (fun w : ℂ ↦ etaKernel w (-w) 2) = fun w ↦ 1 / (2 - w) - 1 / (2 + w) from
      funext fun w ↦ by rw [etaKernel_def]; congr 2; ring]
    exact (((hasDerivAt_const (3 : ℂ) (1 : ℂ)).fun_div ((hasDerivAt_id (3 : ℂ)).const_sub 2)
        (by norm_num)).fun_sub ((hasDerivAt_const (3 : ℂ) (1 : ℂ)).fun_div
        ((hasDerivAt_id (3 : ℂ)).const_add 2) (by norm_num))).congr_deriv (by norm_num)
  have harg : HasDerivAt (fun w : ℂ ↦ etaKernel w (-w) 2 / (2 * 1) * w ^ 3) (-54 / 25 : ℂ) 3 := by
    have heval : etaKernel (3 : ℂ) (-3) 2 = -6 / 5 := by rw [etaKernel_def]; norm_num
    exact ((heta.div_const (2 * 1 : ℂ)).fun_mul (hasDerivAt_pow 3 (3 : ℂ))).congr_deriv
      (by rw [heval]; norm_num)
  rw [harg.deriv]; norm_num

/-- Concrete half-integer genus vanishing and $\mathfrak{b} = 0$ reduction witness on the
Joukowsky curve $x(z) = (z^2 + 1) / z$, $y(z) = z$, $\sigma(z) = 1/z$. -/
private theorem joukowsky_rtrCorrelator_half_b_zero :
    rtrCorrelator (fun w : ℂ ↦ (w ^ 2 + 1) / w) id (mobiusInvolution 0 1 1) ∅
        (fun _ ↦ 0) (fun z c ↦ etaKernel z (mobiusInvolution 0 1 1 z) c) 0 1 1 (fun _ ↦ 2) = 0 ∧
    rtrCorrelator (fun w : ℂ ↦ (w ^ 2 + 1) / w) id (mobiusInvolution 0 1 1) ∅
        (fun _ ↦ 0) (fun z c ↦ etaKernel z (mobiusInvolution 0 1 1 z) c) 0 2 1 (fun _ ↦ 2) =
      ceoCorrelator (fun w : ℂ ↦ (w ^ 2 + 1) / w) id (mobiusInvolution 0 1 1) ∅
        (fun z c ↦ etaKernel z (mobiusInvolution 0 1 1 z) c) 1 1 (fun _ ↦ 2) :=
  ⟨rtrCorrelator_odd_eq_zero_of_b_zero _ _ _ _ _ _ ⟨0, rfl⟩ _,
    rtrCorrelator_zero_eq_ceo _ _ _ _ _ _ 1 1 _⟩

end ReductionAndWitnesses
end PaperLib.Complex.SpectralCurve
end
