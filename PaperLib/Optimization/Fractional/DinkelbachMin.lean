module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinkelbach's Parametric Method for Fractional Minimization

Formalization of Dinkelbach's parametric transformation for fractional minimization problems
$\inf_{x \in S} N(x) / D(x)$ over an arbitrary feasible domain `S : Set α` in a type `α : Type*`:

1. **Core definitions and parametric `sInf` API**: `PaperLib.Optimization.dinkelbachRatio`,
   `PaperLib.Optimization.dinkelbachParamObj`, and `PaperLib.Optimization.dinkelbachParamVal`
   (`sInf` over `(dinkelbachParamObj N D q) '' S`), together with `_def`, `@[simp, grind =]`
   `_apply`, sign, and bounded-below `sInf` characterizations.
2. **Assumption-free optimality links**: for any `xStar ∈ S` with `∀ x ∈ S, 0 < D x`,
   `PaperLib.Optimization.isMinOn_dinkelbachRatio_iff_paramObj` gives the exact equivalence between
   minimality of `dinkelbachRatio N D` on `S` at `xStar` and minimality of
   `dinkelbachParamObj N D (dinkelbachRatio N D xStar)` on `S` at `xStar` (with zero compactness
   or all-parameter attainment assumptions), alongside
   `PaperLib.Optimization.dinkelbachParamVal_eq_zero_of_isMinOn_dinkelbachRatio` and
   root-attainment converses.
3. **Parametric value function properties (Dinkelbach 1967)**: antitonicity, strict antitonicity
   (`PaperLib.Optimization.strictAnti_dinkelbachParamVal`), concavity as a pointwise infimum of
   affine functions (`PaperLib.Optimization.concaveOn_dinkelbachParamVal`), global continuity on
   `ℝ` (`PaperLib.Optimization.continuous_dinkelbachParamVal`), existence and uniqueness of the
   zero root (`PaperLib.Optimization.existsUnique_dinkelbachParamVal_eq_zero` and the uniformly
   positive denominator corollary
   `PaperLib.Optimization.existsUnique_dinkelbachParamVal_eq_zero_of_bddBelow_den`), ratio
   attainment (`PaperLib.Optimization.exists_isMinOn_dinkelbachRatio`), and compact-domain
   specializations.
4. **Dinkelbach iteration step bounds**: single-step monotone improvement
   (`PaperLib.Optimization.dinkelbachStep_ratio_le`), strict-descent optimality characterization
   (`PaperLib.Optimization.dinkelbachStep_ratio_lt_iff`), denominator monotonicity
   (`PaperLib.Optimization.dinkelbachStep_den_le`), and Schaible's ratio contraction inequality
   (`PaperLib.Optimization.dinkelbachStep_ratio_sub_le_contraction`).
5. **Concrete examples**: a positive compact-interval example on `Set.Icc (0 : ℝ) 1` with interior
   rational minimizer, plus sharpness counterexamples on `Set.Ioc (0 : ℝ) 1` (unbounded ratio
   despite all-parameter attainment) and `Set.Ici (1 : ℝ)` (non-attained parametric infima).

## Main declarations

- `PaperLib.Optimization.dinkelbachRatio`, `PaperLib.Optimization.dinkelbachParamObj`,
  `PaperLib.Optimization.dinkelbachParamVal`, `PaperLib.Optimization.dinkelbachParamVal_empty`,
  `PaperLib.Optimization.dinkelbachParamVal_le_of_mem`,
  `PaperLib.Optimization.le_dinkelbachParamVal_iff`,
  `PaperLib.Optimization.dinkelbachParamVal_eq_of_isMinOn`,
  `PaperLib.Optimization.isMinOn_dinkelbachParamObj_iff_eq`.
- `PaperLib.Optimization.isMinOn_dinkelbachRatio_of_paramObj`,
  `PaperLib.Optimization.isMinOn_paramObj_of_isMinOn_dinkelbachRatio`,
  `PaperLib.Optimization.isMinOn_dinkelbachRatio_iff_paramObj`,
  `PaperLib.Optimization.dinkelbachParamVal_eq_zero_of_isMinOn_dinkelbachRatio`,
  `PaperLib.Optimization.isMinOn_dinkelbachRatio_of_isMinOn_of_paramVal_eq_zero`,
  `PaperLib.Optimization.dinkelbachParamVal_eq_zero_iff_of_isMinOn`.
- `PaperLib.Optimization.antitone_dinkelbachParamVal_of_bddBelow`,
  `PaperLib.Optimization.antitone_dinkelbachParamVal`,
  `PaperLib.Optimization.strictAnti_dinkelbachParamVal`,
  `PaperLib.Optimization.concaveOn_dinkelbachParamVal_of_bddBelow`,
  `PaperLib.Optimization.concaveOn_dinkelbachParamVal`,
  `PaperLib.Optimization.continuous_dinkelbachParamVal_of_bddBelow`,
  `PaperLib.Optimization.continuous_dinkelbachParamVal`,
  `PaperLib.Optimization.bddBelow_dinkelbachRatio_of_bddBelow_den`,
  `PaperLib.Optimization.existsUnique_dinkelbachParamVal_eq_zero`,
  `PaperLib.Optimization.existsUnique_dinkelbachParamVal_eq_zero_of_bddBelow_den`,
  `PaperLib.Optimization.exists_isMinOn_dinkelbachRatio`,
  `PaperLib.Optimization.dinkelbachParamVal_eq_zero_iff_eq_sInf_ratio`,
  `PaperLib.Optimization.existsUnique_dinkelbachParamVal_eq_zero_of_isCompact`.
- `PaperLib.Optimization.dinkelbachStep_paramVal_eq`,
  `PaperLib.Optimization.dinkelbachStep_ratio_le`,
  `PaperLib.Optimization.dinkelbachStep_ratio_lt_iff`,
  `PaperLib.Optimization.dinkelbachStep_den_le`,
  `PaperLib.Optimization.dinkelbachStep_ratio_sub_mul_den_le`,
  `PaperLib.Optimization.dinkelbachStep_ratio_sub_le_contraction`.
-/

public section

open Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### Core Definitions and Basic Parametric API -/

section CoreDefs

variable {α : Type*}

/-- The fractional objective `x ↦ N x / D x` associated with numerator `N` and denominator `D`. -/
noncomputable def dinkelbachRatio (N D : α → ℝ) (x : α) : ℝ :=
  N x / D x

/-- Definitional equality for `PaperLib.Optimization.dinkelbachRatio`. -/
lemma dinkelbachRatio_def (N D : α → ℝ) :
    dinkelbachRatio N D = fun x ↦ N x / D x := by rfl

/-- Evaluation of `PaperLib.Optimization.dinkelbachRatio` at a point `x`. -/
@[simp, grind =]
lemma dinkelbachRatio_apply (N D : α → ℝ) (x : α) :
    dinkelbachRatio N D x = N x / D x := by rfl

/-- The Dinkelbach parametric objective `x ↦ N x - q * D x` at parameter `q : ℝ`. -/
noncomputable def dinkelbachParamObj (N D : α → ℝ) (q : ℝ) (x : α) : ℝ :=
  N x - q * D x

/-- Definitional equality for `PaperLib.Optimization.dinkelbachParamObj`. -/
lemma dinkelbachParamObj_def (N D : α → ℝ) (q : ℝ) :
    dinkelbachParamObj N D q = fun x ↦ N x - q * D x := by rfl

/-- Evaluation of `PaperLib.Optimization.dinkelbachParamObj` at a point `x`. -/
@[simp, grind =]
lemma dinkelbachParamObj_apply (N D : α → ℝ) (q : ℝ) (x : α) :
    dinkelbachParamObj N D q x = N x - q * D x := by rfl

/-- The Dinkelbach parametric optimal value `q ↦ inf_{x ∈ S} (N x - q * D x)` in `ℝ`
(taking the `sInf` default `0` when `S` is empty or the parametric objective is unbounded below
on `S`). -/
noncomputable def dinkelbachParamVal (N D : α → ℝ) (S : Set α) (q : ℝ) : ℝ :=
  sInf ((dinkelbachParamObj N D q) '' S)

/-- Definitional `sInf` formula for `PaperLib.Optimization.dinkelbachParamVal`. -/
lemma dinkelbachParamVal_def (N D : α → ℝ) (S : Set α) (q : ℝ) :
    dinkelbachParamVal N D S q = sInf ((dinkelbachParamObj N D q) '' S) := by rfl

/-- Evaluating the parametric objective at `q = dinkelbachRatio N D x` gives `0` when
`D x ≠ 0`. -/
lemma dinkelbachParamObj_dinkelbachRatio_self (N D : α → ℝ) {x : α} (hx : D x ≠ 0) :
    dinkelbachParamObj N D (dinkelbachRatio N D x) x = 0 := by
  simp [div_mul_cancel₀ _ hx]

/-- Parameter difference identity for `dinkelbachParamObj`. -/
lemma dinkelbachParamObj_sub_eq (N D : α → ℝ) (q₁ q₂ : ℝ) (x : α) :
    dinkelbachParamObj N D q₁ x - dinkelbachParamObj N D q₂ x = (q₂ - q₁) * D x := by
  simp only [dinkelbachParamObj_apply]
  ring

/-- Affine combination identity for `dinkelbachParamObj` in the parameter `q`. -/
lemma dinkelbachParamObj_affineCombo (N D : α → ℝ) {a b : ℝ} (hab : a + b = 1)
    (q₁ q₂ : ℝ) (x : α) :
    dinkelbachParamObj N D (a * q₁ + b * q₂) x =
      a * dinkelbachParamObj N D q₁ x + b * dinkelbachParamObj N D q₂ x := by
  simp only [dinkelbachParamObj_apply]
  calc
    N x - (a * q₁ + b * q₂) * D x = (a + b) * N x - (a * q₁ + b * q₂) * D x := by
      rw [hab, one_mul]
    _ = a * (N x - q₁ * D x) + b * (N x - q₂ * D x) := by ring

/-- When `0 < D x`, `dinkelbachParamObj N D q x ≤ 0` iff `dinkelbachRatio N D x ≤ q`. -/
lemma dinkelbachParamObj_le_zero_iff {N D : α → ℝ} {q : ℝ} {x : α} (hx : 0 < D x) :
    dinkelbachParamObj N D q x ≤ 0 ↔ dinkelbachRatio N D x ≤ q := by
  simp only [dinkelbachParamObj_apply, dinkelbachRatio_apply, sub_nonpos, div_le_iff₀ hx]

/-- When `0 < D x`, `0 ≤ dinkelbachParamObj N D q x` iff `q ≤ dinkelbachRatio N D x`. -/
lemma zero_le_dinkelbachParamObj_iff {N D : α → ℝ} {q : ℝ} {x : α} (hx : 0 < D x) :
    0 ≤ dinkelbachParamObj N D q x ↔ q ≤ dinkelbachRatio N D x := by
  simp only [dinkelbachParamObj_apply, dinkelbachRatio_apply, sub_nonneg, le_div_iff₀ hx]

/-- When `0 < D x`, `dinkelbachParamObj N D q x < 0` iff `dinkelbachRatio N D x < q`. -/
lemma dinkelbachParamObj_lt_zero_iff {N D : α → ℝ} {q : ℝ} {x : α} (hx : 0 < D x) :
    dinkelbachParamObj N D q x < 0 ↔ dinkelbachRatio N D x < q := by
  simp only [dinkelbachParamObj_apply, dinkelbachRatio_apply, sub_lt_zero, div_lt_iff₀ hx]

/-- When `0 < D x`, `0 < dinkelbachParamObj N D q x` iff `q < dinkelbachRatio N D x`. -/
lemma zero_lt_dinkelbachParamObj_iff {N D : α → ℝ} {q : ℝ} {x : α} (hx : 0 < D x) :
    0 < dinkelbachParamObj N D q x ↔ q < dinkelbachRatio N D x := by
  simp only [dinkelbachParamObj_apply, dinkelbachRatio_apply, sub_pos, lt_div_iff₀ hx]

/-- When `0 < D x`, `dinkelbachParamObj N D q x = 0` iff `dinkelbachRatio N D x = q`. -/
lemma dinkelbachParamObj_eq_zero_iff {N D : α → ℝ} {q : ℝ} {x : α} (hx : 0 < D x) :
    dinkelbachParamObj N D q x = 0 ↔ dinkelbachRatio N D x = q := by
  simp only [dinkelbachParamObj_apply, dinkelbachRatio_apply, sub_eq_zero, div_eq_iff hx.ne']

/-- On the empty feasible set, `dinkelbachParamVal` reduces to the `ℝ` infimum default `0`. -/
@[simp, grind =]
lemma dinkelbachParamVal_empty (N D : α → ℝ) (q : ℝ) :
    dinkelbachParamVal N D ∅ q = 0 := by
  simp [dinkelbachParamVal_def]

/-- Every feasible point `x ∈ S` upper-bounds `dinkelbachParamVal N D S q` when the parametric
objective is bounded below on `S`. -/
theorem dinkelbachParamVal_le_of_mem {N D : α → ℝ} {S : Set α} {q : ℝ} {x : α}
    (hbdd : BddBelow ((dinkelbachParamObj N D q) '' S)) (hx : x ∈ S) :
    dinkelbachParamVal N D S q ≤ dinkelbachParamObj N D q x := by
  rw [dinkelbachParamVal_def]
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- Any uniform lower bound on `dinkelbachParamObj N D q` over a nonempty set `S` lower-bounds
`dinkelbachParamVal N D S q`. -/
theorem le_dinkelbachParamVal_of_forall {N D : α → ℝ} {S : Set α} {q r : ℝ} (hS : S.Nonempty)
    (h : ∀ x ∈ S, r ≤ dinkelbachParamObj N D q x) :
    r ≤ dinkelbachParamVal N D S q := by
  rw [dinkelbachParamVal_def]
  exact le_csInf (hS.image _) (forall_mem_image.mpr h)

/-- Universal lower-bound characterization of `dinkelbachParamVal N D S q` when `S` is nonempty
and `(dinkelbachParamObj N D q) '' S` is bounded below. -/
theorem le_dinkelbachParamVal_iff {N D : α → ℝ} {S : Set α} {q r : ℝ} (hS : S.Nonempty)
    (hbdd : BddBelow ((dinkelbachParamObj N D q) '' S)) :
    r ≤ dinkelbachParamVal N D S q ↔ ∀ x ∈ S, r ≤ dinkelbachParamObj N D q x := by
  rw [dinkelbachParamVal_def, le_csInf_iff hbdd (hS.image _), forall_mem_image]

/-- When `x ∈ S` minimizes `dinkelbachParamObj N D q` on `S`, `dinkelbachParamVal N D S q` equals
`dinkelbachParamObj N D q x`. -/
theorem dinkelbachParamVal_eq_of_isMinOn {N D : α → ℝ} {S : Set α} {q : ℝ} {x : α} (hx : x ∈ S)
    (hmin : IsMinOn (dinkelbachParamObj N D q) S x) :
    dinkelbachParamVal N D S q = dinkelbachParamObj N D q x := by
  rw [dinkelbachParamVal_def]
  exact (hmin.isGLB hx).csInf_eq (Set.Nonempty.image _ ⟨x, hx⟩)

/-- Characterization of minimizers of `dinkelbachParamObj N D q` on `S` by attainment of
`dinkelbachParamVal N D S q` when the parametric image is bounded below. -/
theorem isMinOn_dinkelbachParamObj_iff_eq {N D : α → ℝ} {S : Set α} {q : ℝ} {x : α}
    (hx : x ∈ S) (hbdd : BddBelow ((dinkelbachParamObj N D q) '' S)) :
    IsMinOn (dinkelbachParamObj N D q) S x ↔
      dinkelbachParamVal N D S q = dinkelbachParamObj N D q x :=
  ⟨dinkelbachParamVal_eq_of_isMinOn hx,
    fun heq _ hy ↦ heq ▸ dinkelbachParamVal_le_of_mem hbdd hy⟩

/-- If some `x ∈ S` with `0 < D x` satisfies `dinkelbachRatio N D x ≤ q` and the parametric image
is bounded below, then `dinkelbachParamVal N D S q ≤ 0`. -/
theorem dinkelbachParamVal_nonpos_of_mem_of_le {N D : α → ℝ} {S : Set α} {q : ℝ} {x : α}
    (hbdd : BddBelow ((dinkelbachParamObj N D q) '' S)) (hx : x ∈ S) (hDx : 0 < D x)
    (hle : dinkelbachRatio N D x ≤ q) :
    dinkelbachParamVal N D S q ≤ 0 :=
  (dinkelbachParamVal_le_of_mem hbdd hx).trans ((dinkelbachParamObj_le_zero_iff hDx).mpr hle)

/-- If some `x ∈ S` with `0 < D x` satisfies `dinkelbachRatio N D x < q` and the parametric image
is bounded below, then `dinkelbachParamVal N D S q < 0`. -/
theorem dinkelbachParamVal_lt_zero_of_mem_of_lt {N D : α → ℝ} {S : Set α} {q : ℝ} {x : α}
    (hbdd : BddBelow ((dinkelbachParamObj N D q) '' S)) (hx : x ∈ S) (hDx : 0 < D x)
    (hlt : dinkelbachRatio N D x < q) :
    dinkelbachParamVal N D S q < 0 :=
  (dinkelbachParamVal_le_of_mem hbdd hx).trans_lt ((dinkelbachParamObj_lt_zero_iff hDx).mpr hlt)

/-- If `S` is nonempty, `0 < D x` on `S`, and `q ≤ dinkelbachRatio N D x` for all `x ∈ S`, then
`0 ≤ dinkelbachParamVal N D S q`. -/
theorem dinkelbachParamVal_nonneg_of_forall_le {N D : α → ℝ} {S : Set α} {q : ℝ}
    (hS : S.Nonempty) (hD : ∀ x ∈ S, 0 < D x) (hle : ∀ x ∈ S, q ≤ dinkelbachRatio N D x) :
    0 ≤ dinkelbachParamVal N D S q :=
  le_dinkelbachParamVal_of_forall hS fun x hx ↦
    (zero_le_dinkelbachParamObj_iff (hD x hx)).mpr (hle x hx)

end CoreDefs

/-! ### Assumption-Free Optimality Links -/

section OptimalityLinks

variable {α : Type*}

/-- **Dinkelbach sufficiency (assumption-free)**: if `xStar ∈ S`, `D` is positive on `S`, and
`xStar` minimizes `dinkelbachParamObj N D (dinkelbachRatio N D xStar)` on `S`, then `xStar`
minimizes `dinkelbachRatio N D` on `S`. -/
theorem isMinOn_dinkelbachRatio_of_paramObj {N D : α → ℝ} {S : Set α} {xStar : α}
    (hxStar : xStar ∈ S) (hD : ∀ x ∈ S, 0 < D x)
    (hmin : IsMinOn (dinkelbachParamObj N D (dinkelbachRatio N D xStar)) S xStar) :
    IsMinOn (dinkelbachRatio N D) S xStar := by
  intro x hx
  have hobj := hmin hx
  rw [dinkelbachParamObj_dinkelbachRatio_self N D (hD xStar hxStar).ne'] at hobj
  exact (zero_le_dinkelbachParamObj_iff (hD x hx)).mp hobj

/-- **Dinkelbach necessity (assumption-free)**: if `xStar ∈ S`, `D` is positive on `S`, and
`xStar` minimizes `dinkelbachRatio N D` on `S`, then `xStar` minimizes
`dinkelbachParamObj N D (dinkelbachRatio N D xStar)` on `S`. -/
theorem isMinOn_paramObj_of_isMinOn_dinkelbachRatio {N D : α → ℝ} {S : Set α} {xStar : α}
    (hxStar : xStar ∈ S) (hD : ∀ x ∈ S, 0 < D x)
    (hmin : IsMinOn (dinkelbachRatio N D) S xStar) :
    IsMinOn (dinkelbachParamObj N D (dinkelbachRatio N D xStar)) S xStar := by
  intro x hx
  rw [dinkelbachParamObj_dinkelbachRatio_self N D (hD xStar hxStar).ne']
  exact (zero_le_dinkelbachParamObj_iff (hD x hx)).mpr (hmin hx)

/-- **Assumption-free Dinkelbach optimality equivalence**: for `xStar ∈ S` and positive
denominator `D` on `S`, `xStar` minimizes `dinkelbachRatio N D` on `S` if and only if `xStar`
minimizes `dinkelbachParamObj N D (dinkelbachRatio N D xStar)` on `S`. -/
theorem isMinOn_dinkelbachRatio_iff_paramObj {N D : α → ℝ} {S : Set α} {xStar : α}
    (hxStar : xStar ∈ S) (hD : ∀ x ∈ S, 0 < D x) :
    IsMinOn (dinkelbachRatio N D) S xStar ↔
      IsMinOn (dinkelbachParamObj N D (dinkelbachRatio N D xStar)) S xStar :=
  ⟨isMinOn_paramObj_of_isMinOn_dinkelbachRatio hxStar hD,
    isMinOn_dinkelbachRatio_of_paramObj hxStar hD⟩

/-- Every minimizer `xStar ∈ S` of `dinkelbachRatio N D` on `S` (with `0 < D` on `S`) yields a
zero of `dinkelbachParamVal N D S` at `q = dinkelbachRatio N D xStar`. -/
theorem dinkelbachParamVal_eq_zero_of_isMinOn_dinkelbachRatio {N D : α → ℝ} {S : Set α}
    {xStar : α} (hxStar : xStar ∈ S) (hD : ∀ x ∈ S, 0 < D x)
    (hmin : IsMinOn (dinkelbachRatio N D) S xStar) :
    dinkelbachParamVal N D S (dinkelbachRatio N D xStar) = 0 := by
  have hparam := isMinOn_paramObj_of_isMinOn_dinkelbachRatio hxStar hD hmin
  rw [dinkelbachParamVal_eq_of_isMinOn hxStar hparam,
    dinkelbachParamObj_dinkelbachRatio_self N D (hD xStar hxStar).ne']

/-- If `xStar ∈ S` minimizes `dinkelbachParamObj N D q` on `S` with objective value `0`, then
`q = dinkelbachRatio N D xStar` and `xStar` minimizes `dinkelbachRatio N D` on `S`. -/
theorem isMinOn_dinkelbachRatio_of_paramObj_of_eq_zero {N D : α → ℝ} {S : Set α} {q : ℝ}
    {xStar : α} (hxStar : xStar ∈ S) (hD : ∀ x ∈ S, 0 < D x)
    (hmin : IsMinOn (dinkelbachParamObj N D q) S xStar)
    (heq : dinkelbachParamObj N D q xStar = 0) :
    q = dinkelbachRatio N D xStar ∧ IsMinOn (dinkelbachRatio N D) S xStar := by
  have hq : q = dinkelbachRatio N D xStar :=
    ((dinkelbachParamObj_eq_zero_iff (hD xStar hxStar)).mp heq).symm
  refine ⟨hq, isMinOn_dinkelbachRatio_of_paramObj hxStar hD (hq ▸ hmin)⟩

/-- If `xStar ∈ S` minimizes `dinkelbachParamObj N D q` on `S` and `dinkelbachParamVal N D S q = 0`,
then `q = dinkelbachRatio N D xStar` and `xStar` minimizes `dinkelbachRatio N D` on `S`. -/
theorem isMinOn_dinkelbachRatio_of_isMinOn_of_paramVal_eq_zero {N D : α → ℝ} {S : Set α}
    {q : ℝ} {xStar : α} (hxStar : xStar ∈ S) (hD : ∀ x ∈ S, 0 < D x)
    (hmin : IsMinOn (dinkelbachParamObj N D q) S xStar)
    (hval : dinkelbachParamVal N D S q = 0) :
    q = dinkelbachRatio N D xStar ∧ IsMinOn (dinkelbachRatio N D) S xStar :=
  isMinOn_dinkelbachRatio_of_paramObj_of_eq_zero hxStar hD hmin
    ((dinkelbachParamVal_eq_of_isMinOn hxStar hmin).symm.trans hval)

/-- When `xStar ∈ S` minimizes `dinkelbachParamObj N D q` on `S` (and `0 < D` on `S`),
`dinkelbachParamVal N D S q = 0` iff `q = dinkelbachRatio N D xStar`. -/
theorem dinkelbachParamVal_eq_zero_iff_of_isMinOn {N D : α → ℝ} {S : Set α} {q : ℝ}
    {xStar : α} (hxStar : xStar ∈ S) (hD : ∀ x ∈ S, 0 < D x)
    (hmin : IsMinOn (dinkelbachParamObj N D q) S xStar) :
    dinkelbachParamVal N D S q = 0 ↔ q = dinkelbachRatio N D xStar := by
  rw [dinkelbachParamVal_eq_of_isMinOn hxStar hmin,
    dinkelbachParamObj_eq_zero_iff (hD xStar hxStar), eq_comm]

end OptimalityLinks

/-! ### Dinkelbach (1967) Parametric Value Function Properties -/

section ParametricValueProperties

variable {α : Type*}

/-- Pointwise antitonicity of `dinkelbachParamVal` for `q₁ ≤ q₂` when `D` is nonnegative on a
nonempty `S` and `dinkelbachParamObj N D q₂` is bounded below on `S`. -/
theorem dinkelbachParamVal_le_of_le {N D : α → ℝ} {S : Set α} {q₁ q₂ : ℝ}
    (hS : S.Nonempty) (hD : ∀ x ∈ S, 0 ≤ D x)
    (hbdd₂ : BddBelow ((dinkelbachParamObj N D q₂) '' S)) (hq : q₁ ≤ q₂) :
    dinkelbachParamVal N D S q₂ ≤ dinkelbachParamVal N D S q₁ := by
  refine le_dinkelbachParamVal_of_forall hS fun x hx ↦ ?_
  exact (dinkelbachParamVal_le_of_mem hbdd₂ hx).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hq (hD x hx)) (N x))

/-- Under nonemptiness of `S`, nonnegativity of `D` on `S`, and lower boundedness of every
parametric subproblem, `dinkelbachParamVal N D S` is antitone on `ℝ`. -/
theorem antitone_dinkelbachParamVal_of_bddBelow {N D : α → ℝ} {S : Set α}
    (hS : S.Nonempty) (hD : ∀ x ∈ S, 0 ≤ D x)
    (hBdd : ∀ q : ℝ, BddBelow ((dinkelbachParamObj N D q) '' S)) :
    Antitone (dinkelbachParamVal N D S) :=
  fun _ q₂ hq ↦ dinkelbachParamVal_le_of_le hS hD (hBdd q₂) hq

/-- Under nonnegativity of `D` on `S` and all-parameter attainment, `dinkelbachParamVal N D S` is
antitone on `ℝ`. -/
theorem antitone_dinkelbachParamVal {N D : α → ℝ} {S : Set α}
    (hD : ∀ x ∈ S, 0 ≤ D x)
    (hAtt : ∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x) :
    Antitone (dinkelbachParamVal N D S) := by
  obtain ⟨x₀, hx₀, _⟩ := hAtt 0
  exact antitone_dinkelbachParamVal_of_bddBelow ⟨x₀, hx₀⟩ hD
    fun q ↦ let ⟨_, _, hmin⟩ := hAtt q; hmin.bddBelow

/-- Strict decrease `dinkelbachParamVal N D S q₂ < dinkelbachParamVal N D S q₁` for `q₁ < q₂`
whenever `D` is strictly positive on `S`, `dinkelbachParamObj N D q₁` attains its minimum on `S`,
and `dinkelbachParamObj N D q₂` is bounded below on `S`. -/
theorem dinkelbachParamVal_lt_of_lt {N D : α → ℝ} {S : Set α} {q₁ q₂ : ℝ}
    (hD : ∀ x ∈ S, 0 < D x)
    (hAtt₁ : ∃ x₁ ∈ S, IsMinOn (dinkelbachParamObj N D q₁) S x₁)
    (hbdd₂ : BddBelow ((dinkelbachParamObj N D q₂) '' S)) (hq : q₁ < q₂) :
    dinkelbachParamVal N D S q₂ < dinkelbachParamVal N D S q₁ := by
  obtain ⟨x₁, hx₁, hmin₁⟩ := hAtt₁
  calc
    dinkelbachParamVal N D S q₂ ≤ dinkelbachParamObj N D q₂ x₁ :=
      dinkelbachParamVal_le_of_mem hbdd₂ hx₁
    _ < dinkelbachParamObj N D q₁ x₁ :=
      sub_lt_sub_left (mul_lt_mul_of_pos_right hq (hD x₁ hx₁)) (N x₁)
    _ = dinkelbachParamVal N D S q₁ := (dinkelbachParamVal_eq_of_isMinOn hx₁ hmin₁).symm

/-- **Dinkelbach strict antitonicity**: under positivity of `D` on `S` and all-parameter
attainment, `dinkelbachParamVal N D S` is strictly antitone on `ℝ`. -/
theorem strictAnti_dinkelbachParamVal {N D : α → ℝ} {S : Set α}
    (hD : ∀ x ∈ S, 0 < D x)
    (hAtt : ∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x) :
    StrictAnti (dinkelbachParamVal N D S) :=
  fun q₁ q₂ hq ↦ dinkelbachParamVal_lt_of_lt hD (hAtt q₁)
    (let ⟨_, _, hmin₂⟩ := hAtt q₂; hmin₂.bddBelow) hq

/-- As a pointwise infimum of affine functions of `q`, `dinkelbachParamVal N D S` is concave on
`ℝ` whenever `S` is nonempty and every parametric subproblem is bounded below. -/
theorem concaveOn_dinkelbachParamVal_of_bddBelow {N D : α → ℝ} {S : Set α}
    (hS : S.Nonempty) (hBdd : ∀ q : ℝ, BddBelow ((dinkelbachParamObj N D q) '' S)) :
    ConcaveOn ℝ univ (dinkelbachParamVal N D S) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  refine le_dinkelbachParamVal_of_forall hS fun x hx ↦ ?_
  have h₁ := dinkelbachParamVal_le_of_mem (hBdd q₁) hx
  have h₂ := dinkelbachParamVal_le_of_mem (hBdd q₂) hx
  simp only [smul_eq_mul]
  rw [dinkelbachParamObj_affineCombo N D hab q₁ q₂ x]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

/-- **Dinkelbach concavity**: under all-parameter attainment, `dinkelbachParamVal N D S` is
concave on `ℝ`. -/
theorem concaveOn_dinkelbachParamVal {N D : α → ℝ} {S : Set α}
    (hAtt : ∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x) :
    ConcaveOn ℝ univ (dinkelbachParamVal N D S) := by
  obtain ⟨x₀, hx₀, _⟩ := hAtt 0
  exact concaveOn_dinkelbachParamVal_of_bddBelow ⟨x₀, hx₀⟩
    fun q ↦ let ⟨_, _, hmin⟩ := hAtt q; hmin.bddBelow

/-- Under nonemptiness of `S` and lower boundedness of every parametric subproblem,
`dinkelbachParamVal N D S` is continuous on `ℝ`. -/
theorem continuous_dinkelbachParamVal_of_bddBelow {N D : α → ℝ} {S : Set α}
    (hS : S.Nonempty) (hBdd : ∀ q : ℝ, BddBelow ((dinkelbachParamObj N D q) '' S)) :
    Continuous (dinkelbachParamVal N D S) :=
  continuousOn_univ.mp
    ((concaveOn_dinkelbachParamVal_of_bddBelow hS hBdd).continuousOn isOpen_univ)

/-- **Dinkelbach continuity**: under all-parameter attainment, `dinkelbachParamVal N D S` is
continuous on `ℝ`. -/
theorem continuous_dinkelbachParamVal {N D : α → ℝ} {S : Set α}
    (hAtt : ∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x) :
    Continuous (dinkelbachParamVal N D S) :=
  continuousOn_univ.mp
    ((concaveOn_dinkelbachParamVal hAtt).continuousOn isOpen_univ)

/-- Lower boundedness of `N '' S` together with a uniform positive lower bound `0 < c ≤ D x` on
`S` implies lower boundedness of `dinkelbachRatio N D '' S`. -/
theorem bddBelow_dinkelbachRatio_of_bddBelow_num_of_bddBelow_den {N D : α → ℝ} {S : Set α}
    {c : ℝ} (hc : 0 < c) (hD : ∀ x ∈ S, c ≤ D x) (hBddN : BddBelow (N '' S)) :
    BddBelow (dinkelbachRatio N D '' S) := by
  obtain ⟨m, hm⟩ := hBddN
  refine ⟨min 0 (m / c), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hmx : m ≤ N x := hm ⟨x, hx, rfl⟩
  have hcx : c ≤ D x := hD x hx
  have hDx : 0 < D x := hc.trans_le hcx
  by_cases hm0 : 0 ≤ m
  · exact (min_le_left 0 (m / c)).trans (div_nonneg (hm0.trans hmx) hDx.le)
  · push Not at hm0
    refine (min_le_right 0 (m / c)).trans ?_
    have hmc : m / c ≤ m / D x := by
      rw [div_le_div_iff₀ hc hDx]
      exact mul_le_mul_of_nonpos_left hcx hm0.le
    exact hmc.trans (div_le_div_of_nonneg_right hmx hDx.le)

/-- A uniform positive denominator bound `0 < c ≤ D x` together with attainment at `q = 0`
implies lower boundedness of `dinkelbachRatio N D '' S`. -/
theorem bddBelow_dinkelbachRatio_of_bddBelow_den {N D : α → ℝ} {S : Set α}
    {c : ℝ} (hc : 0 < c) (hD : ∀ x ∈ S, c ≤ D x)
    (hAtt₀ : ∃ x₀ ∈ S, IsMinOn (dinkelbachParamObj N D 0) S x₀) :
    BddBelow (dinkelbachRatio N D '' S) := by
  obtain ⟨x₀, _, hx₀⟩ := hAtt₀
  have hBddN : BddBelow (N '' S) := by
    refine ⟨N x₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa [dinkelbachParamObj_apply] using hx₀ hx
  exact bddBelow_dinkelbachRatio_of_bddBelow_num_of_bddBelow_den hc hD hBddN

/-- **Dinkelbach unique-root theorem**: if `D` is positive on `S`, `dinkelbachRatio N D '' S` is
bounded below, and every parametric subproblem attains its minimum on `S`, then there exists a
unique `q : ℝ` with `dinkelbachParamVal N D S q = 0`. -/
theorem existsUnique_dinkelbachParamVal_eq_zero {N D : α → ℝ} {S : Set α}
    (hD : ∀ x ∈ S, 0 < D x) (hBdd : BddBelow (dinkelbachRatio N D '' S))
    (hAtt : ∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x) :
    ∃! q : ℝ, dinkelbachParamVal N D S q = 0 := by
  obtain ⟨m, hm⟩ := hBdd
  let q₁ : ℝ := m - 1
  obtain ⟨x₁, hx₁, hmin₁⟩ := hAtt q₁
  have hmx₁ : m ≤ dinkelbachRatio N D x₁ := hm ⟨x₁, hx₁, rfl⟩
  have hDx₁ : 0 < D x₁ := hD x₁ hx₁
  have hmDx₁ : m * D x₁ ≤ N x₁ := by
    have hdiv : m ≤ N x₁ / D x₁ := by simpa [dinkelbachRatio_apply] using hmx₁
    exact (le_div_iff₀ hDx₁).mp hdiv
  have hF₁_pos : 0 < dinkelbachParamVal N D S q₁ := by
    rw [dinkelbachParamVal_eq_of_isMinOn hx₁ hmin₁, dinkelbachParamObj_apply]
    have hmul : q₁ * D x₁ = m * D x₁ - D x₁ := by dsimp [q₁]; ring
    linarith [hmul]
  let q₂ : ℝ := dinkelbachRatio N D x₁ + 1
  obtain ⟨_, _, hmin₂⟩ := hAtt q₂
  have hF₂_neg : dinkelbachParamVal N D S q₂ < 0 := by
    refine dinkelbachParamVal_lt_zero_of_mem_of_lt hmin₂.bddBelow hx₁ hDx₁ ?_
    dsimp [q₂]
    linarith
  have hq₁₂ : q₁ ≤ q₂ := by
    dsimp [q₁, q₂]
    linarith
  have hcont : ContinuousOn (dinkelbachParamVal N D S) (Icc q₁ q₂) :=
    (continuous_dinkelbachParamVal hAtt).continuousOn
  obtain ⟨qStar, _, hqStar_eq⟩ :=
    intermediate_value_Icc' hq₁₂ hcont ⟨hF₂_neg.le, hF₁_pos.le⟩
  have hanti : StrictAnti (dinkelbachParamVal N D S) :=
    strictAnti_dinkelbachParamVal hD hAtt
  refine ⟨qStar, hqStar_eq, fun q hq ↦ hanti.injective (hq.trans hqStar_eq.symm)⟩

/-- **Dinkelbach unique-root theorem under a uniform positive denominator bound**: if
`0 < c ≤ D x` on `S` and every parametric subproblem attains its minimum on `S`, then
`dinkelbachParamVal N D S` has a unique zero on `ℝ`. -/
theorem existsUnique_dinkelbachParamVal_eq_zero_of_bddBelow_den {N D : α → ℝ} {S : Set α}
    {c : ℝ} (hc : 0 < c) (hD : ∀ x ∈ S, c ≤ D x)
    (hAtt : ∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x) :
    ∃! q : ℝ, dinkelbachParamVal N D S q = 0 :=
  existsUnique_dinkelbachParamVal_eq_zero (fun x hx ↦ hc.trans_le (hD x hx))
    (bddBelow_dinkelbachRatio_of_bddBelow_den hc hD (hAtt 0)) hAtt

/-- Under positivity of `D`, lower boundedness of the ratio, and all-parameter attainment, the
fractional ratio `dinkelbachRatio N D` attains its minimum on `S`. -/
theorem exists_isMinOn_dinkelbachRatio {N D : α → ℝ} {S : Set α}
    (hD : ∀ x ∈ S, 0 < D x) (hBdd : BddBelow (dinkelbachRatio N D '' S))
    (hAtt : ∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x) :
    ∃ xStar ∈ S, IsMinOn (dinkelbachRatio N D) S xStar := by
  obtain ⟨qStar, hqStar, -⟩ := existsUnique_dinkelbachParamVal_eq_zero hD hBdd hAtt
  obtain ⟨xStar, hxStar, hmin⟩ := hAtt qStar
  exact ⟨xStar, hxStar,
    (isMinOn_dinkelbachRatio_of_isMinOn_of_paramVal_eq_zero hxStar hD hmin hqStar).2⟩

/-- Under positivity of `D`, lower boundedness of the ratio, and all-parameter attainment, the
unique zero of `dinkelbachParamVal N D S` is `sInf (dinkelbachRatio N D '' S)`. -/
theorem dinkelbachParamVal_eq_zero_iff_eq_sInf_ratio {N D : α → ℝ} {S : Set α}
    (hD : ∀ x ∈ S, 0 < D x) (hBdd : BddBelow (dinkelbachRatio N D '' S))
    (hAtt : ∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x) (q : ℝ) :
    dinkelbachParamVal N D S q = 0 ↔ q = sInf (dinkelbachRatio N D '' S) := by
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_dinkelbachRatio hD hBdd hAtt
  have hsInf : sInf (dinkelbachRatio N D '' S) = dinkelbachRatio N D xStar :=
    (hmin.isGLB hxStar).csInf_eq (Set.Nonempty.image _ ⟨xStar, hxStar⟩)
  have hzero : dinkelbachParamVal N D S (dinkelbachRatio N D xStar) = 0 :=
    dinkelbachParamVal_eq_zero_of_isMinOn_dinkelbachRatio hxStar hD hmin
  have hanti := strictAnti_dinkelbachParamVal hD hAtt
  rw [hsInf]
  exact ⟨fun hq ↦ hanti.injective (hq.trans hzero.symm), fun hq ↦ hq ▸ hzero⟩

/-- Characterization of `dinkelbachParamVal N D S q < 0` as strict upper-bounding of the optimal
ratio `sInf (dinkelbachRatio N D '' S) < q`. -/
theorem dinkelbachParamVal_lt_zero_iff_sInf_ratio_lt {N D : α → ℝ} {S : Set α}
    (hD : ∀ x ∈ S, 0 < D x) (hBdd : BddBelow (dinkelbachRatio N D '' S))
    (hAtt : ∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x) (q : ℝ) :
    dinkelbachParamVal N D S q < 0 ↔ sInf (dinkelbachRatio N D '' S) < q := by
  have hzero := (dinkelbachParamVal_eq_zero_iff_eq_sInf_ratio hD hBdd hAtt
    (sInf (dinkelbachRatio N D '' S))).mpr rfl
  have hanti := strictAnti_dinkelbachParamVal hD hAtt
  calc
    dinkelbachParamVal N D S q < 0
        ↔ dinkelbachParamVal N D S q < dinkelbachParamVal N D S (sInf (dinkelbachRatio N D '' S)) :=
          by rw [hzero]
    _ ↔ sInf (dinkelbachRatio N D '' S) < q := hanti.lt_iff_gt

/-- Characterization of `0 < dinkelbachParamVal N D S q` as strict lower-bounding of the optimal
ratio `q < sInf (dinkelbachRatio N D '' S)`. -/
theorem zero_lt_dinkelbachParamVal_iff_lt_sInf_ratio {N D : α → ℝ} {S : Set α}
    (hD : ∀ x ∈ S, 0 < D x) (hBdd : BddBelow (dinkelbachRatio N D '' S))
    (hAtt : ∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x) (q : ℝ) :
    0 < dinkelbachParamVal N D S q ↔ q < sInf (dinkelbachRatio N D '' S) := by
  have hzero := (dinkelbachParamVal_eq_zero_iff_eq_sInf_ratio hD hBdd hAtt
    (sInf (dinkelbachRatio N D '' S))).mpr rfl
  have hanti := strictAnti_dinkelbachParamVal hD hAtt
  calc
    0 < dinkelbachParamVal N D S q
        ↔ dinkelbachParamVal N D S (sInf (dinkelbachRatio N D '' S)) < dinkelbachParamVal N D S q :=
          by rw [hzero]
    _ ↔ q < sInf (dinkelbachRatio N D '' S) := hanti.lt_iff_gt

/-- On a nonempty compact domain `S` with continuous `N` and `D`, every Dinkelbach parametric
subproblem attains its minimum on `S`. -/
theorem exists_isMinOn_dinkelbachParamObj_of_isCompact [TopologicalSpace α]
    {N D : α → ℝ} {S : Set α} (hS : S.Nonempty) (hcS : IsCompact S)
    (hN : ContinuousOn N S) (hD : ContinuousOn D S) (q : ℝ) :
    ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x := by
  have hcont : ContinuousOn (dinkelbachParamObj N D q) S :=
    hN.sub (continuousOn_const.mul hD)
  exact hcS.exists_isMinOn hS hcont

/-- Compact-domain specialization of Dinkelbach's unique-root theorem: when `S` is nonempty and
compact, `N` and `D` are continuous on `S`, and `0 < D x` on `S`, `dinkelbachParamVal N D S`
has a unique zero on `ℝ`. -/
theorem existsUnique_dinkelbachParamVal_eq_zero_of_isCompact [TopologicalSpace α]
    {N D : α → ℝ} {S : Set α} (hS : S.Nonempty) (hcS : IsCompact S)
    (hN : ContinuousOn N S) (hD : ContinuousOn D S) (hDpos : ∀ x ∈ S, 0 < D x) :
    ∃! q : ℝ, dinkelbachParamVal N D S q = 0 := by
  have hratioCont : ContinuousOn (dinkelbachRatio N D) S :=
    hN.div hD fun x hx ↦ (hDpos x hx).ne'
  obtain ⟨_, _, hmin⟩ := hcS.exists_isMinOn hS hratioCont
  exact existsUnique_dinkelbachParamVal_eq_zero hDpos hmin.bddBelow
    (exists_isMinOn_dinkelbachParamObj_of_isCompact hS hcS hN hD)

end ParametricValueProperties

/-! ### Dinkelbach Iteration Step and Contraction Properties -/

section IterationProperties

variable {α : Type*}

/-- Exact identity relating the parametric value at `q₀ = dinkelbachRatio N D x₀` and the
next iterate ratio `q₁ = dinkelbachRatio N D x₁`. -/
theorem dinkelbachStep_paramVal_eq {N D : α → ℝ} {S : Set α} {x₀ x₁ : α}
    (hx₁ : x₁ ∈ S) (hDx₁ : 0 < D x₁)
    (hmin : IsMinOn (dinkelbachParamObj N D (dinkelbachRatio N D x₀)) S x₁) :
    dinkelbachParamVal N D S (dinkelbachRatio N D x₀) =
      (dinkelbachRatio N D x₁ - dinkelbachRatio N D x₀) * D x₁ := by
  rw [dinkelbachParamVal_eq_of_isMinOn hx₁ hmin, dinkelbachParamObj_apply, dinkelbachRatio_apply,
    dinkelbachRatio_apply]
  have hne := hDx₁.ne'
  field_simp

/-- Monotone descent of a single Dinkelbach step: if `x₁` minimizes
`dinkelbachParamObj N D (dinkelbachRatio N D x₀)` on `S` and `x₀ ∈ S`, `0 < D x₀`, `0 < D x₁`,
then `dinkelbachRatio N D x₁ ≤ dinkelbachRatio N D x₀`. -/
theorem dinkelbachStep_ratio_le {N D : α → ℝ} {S : Set α} {x₀ x₁ : α}
    (hx₀ : x₀ ∈ S) (hDx₀ : 0 < D x₀) (hDx₁ : 0 < D x₁)
    (hmin : IsMinOn (dinkelbachParamObj N D (dinkelbachRatio N D x₀)) S x₁) :
    dinkelbachRatio N D x₁ ≤ dinkelbachRatio N D x₀ := by
  have hobj : dinkelbachParamObj N D (dinkelbachRatio N D x₀) x₁ ≤ 0 := by
    have hle : dinkelbachParamObj N D (dinkelbachRatio N D x₀) x₁ ≤
        dinkelbachParamObj N D (dinkelbachRatio N D x₀) x₀ := hmin hx₀
    rwa [dinkelbachParamObj_dinkelbachRatio_self N D hDx₀.ne'] at hle
  exact (dinkelbachParamObj_le_zero_iff hDx₁).mp hobj

/-- A single Dinkelbach step leaves the ratio unchanged if and only if `x₀` is already optimal
for `dinkelbachRatio N D` on `S`. -/
theorem dinkelbachStep_ratio_eq_iff {N D : α → ℝ} {S : Set α} {x₀ x₁ : α}
    (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) (hD : ∀ x ∈ S, 0 < D x)
    (hmin : IsMinOn (dinkelbachParamObj N D (dinkelbachRatio N D x₀)) S x₁) :
    dinkelbachRatio N D x₁ = dinkelbachRatio N D x₀ ↔ IsMinOn (dinkelbachRatio N D) S x₀ := by
  rw [isMinOn_dinkelbachRatio_iff_paramObj hx₀ hD]
  have hDx₀ := hD x₀ hx₀
  have hDx₁ := hD x₁ hx₁
  constructor
  · intro heq x hx
    have hle : dinkelbachParamObj N D (dinkelbachRatio N D x₀) x₁ ≤
        dinkelbachParamObj N D (dinkelbachRatio N D x₀) x := hmin hx
    have hx₁_zero : dinkelbachParamObj N D (dinkelbachRatio N D x₀) x₁ = 0 :=
      (dinkelbachParamObj_eq_zero_iff hDx₁).mpr heq
    rwa [dinkelbachParamObj_dinkelbachRatio_self N D hDx₀.ne', ← hx₁_zero]
  · intro hmin₀
    have hle₁ : dinkelbachParamObj N D (dinkelbachRatio N D x₀) x₁ ≤ 0 := by
      have h : dinkelbachParamObj N D (dinkelbachRatio N D x₀) x₁ ≤
          dinkelbachParamObj N D (dinkelbachRatio N D x₀) x₀ := hmin hx₀
      rwa [dinkelbachParamObj_dinkelbachRatio_self N D hDx₀.ne'] at h
    have hle₂ : 0 ≤ dinkelbachParamObj N D (dinkelbachRatio N D x₀) x₁ := by
      have h : dinkelbachParamObj N D (dinkelbachRatio N D x₀) x₀ ≤
          dinkelbachParamObj N D (dinkelbachRatio N D x₀) x₁ := hmin₀ hx₁
      rwa [dinkelbachParamObj_dinkelbachRatio_self N D hDx₀.ne'] at h
    exact (dinkelbachParamObj_eq_zero_iff hDx₁).mp (le_antisymm hle₁ hle₂)

/-- A single Dinkelbach step strictly decreases the ratio if and only if `x₀` is not yet optimal
for `dinkelbachRatio N D` on `S`. -/
theorem dinkelbachStep_ratio_lt_iff {N D : α → ℝ} {S : Set α} {x₀ x₁ : α}
    (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) (hD : ∀ x ∈ S, 0 < D x)
    (hmin : IsMinOn (dinkelbachParamObj N D (dinkelbachRatio N D x₀)) S x₁) :
    dinkelbachRatio N D x₁ < dinkelbachRatio N D x₀ ↔ ¬ IsMinOn (dinkelbachRatio N D) S x₀ := by
  have hle := dinkelbachStep_ratio_le hx₀ (hD x₀ hx₀) (hD x₁ hx₁) hmin
  rw [← dinkelbachStep_ratio_eq_iff hx₀ hx₁ hD hmin]
  exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne hle hne⟩

/-- **Schaible's denominator monotonicity**: if `x₁ ∈ S` minimizes `dinkelbachParamObj N D q₀` on
`S` with strictly improved ratio `dinkelbachRatio N D x₁ < q₀` and `x₂ ∈ S` minimizes
`dinkelbachParamObj N D (dinkelbachRatio N D x₁)` on `S`, then `D x₂ ≤ D x₁`. -/
theorem dinkelbachStep_den_le {N D : α → ℝ} {S : Set α} {q₀ : ℝ} {x₁ x₂ : α}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hDx₁ : 0 < D x₁)
    (hmin₁ : IsMinOn (dinkelbachParamObj N D q₀) S x₁)
    (hmin₂ : IsMinOn (dinkelbachParamObj N D (dinkelbachRatio N D x₁)) S x₂)
    (hq₀ : dinkelbachRatio N D x₁ < q₀) :
    D x₂ ≤ D x₁ := by
  have h₁ : N x₁ - q₀ * D x₁ ≤ N x₂ - q₀ * D x₂ := hmin₁ hx₂
  have h₂ : N x₂ - dinkelbachRatio N D x₁ * D x₂ ≤ 0 := by
    have hle : dinkelbachParamObj N D (dinkelbachRatio N D x₁) x₂ ≤
        dinkelbachParamObj N D (dinkelbachRatio N D x₁) x₁ := hmin₂ hx₁
    rwa [dinkelbachParamObj_dinkelbachRatio_self N D hDx₁.ne'] at hle
  have hN₁ : N x₁ = dinkelbachRatio N D x₁ * D x₁ := (div_mul_cancel₀ _ hDx₁.ne').symm
  have hNx₂ : N x₂ ≤ dinkelbachRatio N D x₁ * D x₂ := sub_nonpos.mp h₂
  have hmul : (q₀ - dinkelbachRatio N D x₁) * D x₂ ≤ (q₀ - dinkelbachRatio N D x₁) * D x₁ := by
    linarith [h₁, hN₁, hNx₂]
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr hq₀)).mp hmul

/-- Exact error-denominator inequality against any optimal solution `xStar ∈ S`: if `x₁ ∈ S`
minimizes `dinkelbachParamObj N D q` on `S`, then
`(dinkelbachRatio N D x₁ - dinkelbachRatio N D xStar) * D x₁ ≤`
`(q - dinkelbachRatio N D xStar) * (D x₁ - D xStar)`. -/
theorem dinkelbachStep_ratio_sub_mul_den_le {N D : α → ℝ} {S : Set α} {q : ℝ}
    {xStar x₁ : α} (hxStar : xStar ∈ S) (hDxStar : 0 < D xStar) (hDx₁ : 0 < D x₁)
    (hmin₁ : IsMinOn (dinkelbachParamObj N D q) S x₁) :
    (dinkelbachRatio N D x₁ - dinkelbachRatio N D xStar) * D x₁ ≤
      (q - dinkelbachRatio N D xStar) * (D x₁ - D xStar) := by
  have hle : N x₁ - q * D x₁ ≤ N xStar - q * D xStar := hmin₁ hxStar
  have hN₁ : N x₁ = dinkelbachRatio N D x₁ * D x₁ := (div_mul_cancel₀ _ hDx₁.ne').symm
  have hNStar : N xStar = dinkelbachRatio N D xStar * D xStar :=
    (div_mul_cancel₀ _ hDxStar.ne').symm
  rw [hN₁, hNStar] at hle
  linarith

/-- **Schaible's contraction bound**: if `xStar ∈ S` minimizes `dinkelbachRatio N D` on `S` and
`x₁ ∈ S` minimizes `dinkelbachParamObj N D q` on `S` with `dinkelbachRatio N D xStar < q`, then
`D xStar ≤ D x₁` and
`dinkelbachRatio N D x₁ - dinkelbachRatio N D xStar ≤`
`(q - dinkelbachRatio N D xStar) * (1 - D xStar / D x₁)`. -/
theorem dinkelbachStep_ratio_sub_le_contraction {N D : α → ℝ} {S : Set α} {q : ℝ}
    {xStar x₁ : α} (hxStar : xStar ∈ S) (hx₁ : x₁ ∈ S) (hDxStar : 0 < D xStar)
    (hDx₁ : 0 < D x₁) (hopt : IsMinOn (dinkelbachRatio N D) S xStar)
    (hmin₁ : IsMinOn (dinkelbachParamObj N D q) S x₁)
    (hlt : dinkelbachRatio N D xStar < q) :
    D xStar ≤ D x₁ ∧
      dinkelbachRatio N D x₁ - dinkelbachRatio N D xStar ≤
        (q - dinkelbachRatio N D xStar) * (1 - D xStar / D x₁) := by
  have hbound := dinkelbachStep_ratio_sub_mul_den_le hxStar hDxStar hDx₁ hmin₁
  have hnonneg : 0 ≤ (dinkelbachRatio N D x₁ - dinkelbachRatio N D xStar) * D x₁ :=
    mul_nonneg (sub_nonneg.mpr (hopt hx₁)) hDx₁.le
  have hden_le : D xStar ≤ D x₁ := by
    have hprod : 0 ≤ (q - dinkelbachRatio N D xStar) * (D x₁ - D xStar) := hnonneg.trans hbound
    have hsub : 0 ≤ D x₁ - D xStar :=
      nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hlt)
    linarith
  refine ⟨hden_le, ?_⟩
  rw [← le_div_iff₀ hDx₁] at hbound
  refine hbound.trans_eq ?_
  have hne := hDx₁.ne'
  field_simp

end IterationProperties

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses

-- **Positive compact-domain witness**: for `S = Set.Icc (0 : ℝ) 1`, `N x = 4 * x ^ 2 - 3 * x + 2`,
-- and `D x = x + 1`, the interior point `xStar = 1 / 2` minimizes `dinkelbachRatio N D` on `S`
-- with optimal ratio `1`, `dinkelbachParamVal N D S` is strictly antitone, concave, and continuous
-- on `ℝ` with unique zero `1`, and `dinkelbachParamVal N D S 2 < 0 < dinkelbachParamVal N D S 0`.
example :
    let N : ℝ → ℝ := fun x ↦ 4 * x ^ 2 - 3 * x + 2
    let D : ℝ → ℝ := fun x ↦ x + 1
    let S : Set ℝ := Set.Icc 0 1
    IsMinOn (dinkelbachRatio N D) S (1 / 2) ∧
      dinkelbachRatio N D (1 / 2) = 1 ∧
      StrictAnti (dinkelbachParamVal N D S) ∧
      ConcaveOn ℝ univ (dinkelbachParamVal N D S) ∧
      Continuous (dinkelbachParamVal N D S) ∧
      (∃! q : ℝ, dinkelbachParamVal N D S q = 0) ∧
      dinkelbachParamVal N D S 1 = 0 ∧
      dinkelbachParamVal N D S 2 < 0 ∧
      0 < dinkelbachParamVal N D S 0 := by
  intro N D S
  have hS : S.Nonempty := ⟨1 / 2, by norm_num [S]⟩
  have hxStar : (1 / 2 : ℝ) ∈ S := by norm_num [S]
  have hDpos : ∀ x ∈ S, 0 < D x := fun x hx ↦ by
    dsimp [D]; linarith [hx.1]
  have hNcont : ContinuousOn N S := by fun_prop
  have hDcont : ContinuousOn D S := by fun_prop
  have hAtt := exists_isMinOn_dinkelbachParamObj_of_isCompact hS isCompact_Icc hNcont hDcont
  have hratio : dinkelbachRatio N D (1 / 2) = 1 := by
    simp only [dinkelbachRatio_apply, N, D]; norm_num
  have hparam_min : IsMinOn (dinkelbachParamObj N D (dinkelbachRatio N D (1 / 2))) S (1 / 2) := by
    rw [isMinOn_iff]
    intro x _
    rw [hratio]
    simp only [dinkelbachParamObj_apply, N, D]
    have h0 : (4 * (1 / 2 : ℝ) ^ 2 - 3 * (1 / 2) + 2) - 1 * (1 / 2 + 1) = 0 := by norm_num
    have hid : (4 * x ^ 2 - 3 * x + 2) - 1 * (x + 1) = (2 * x - 1) ^ 2 := by ring
    have hsq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
    linarith [h0, hid, hsq]
  have hmin : IsMinOn (dinkelbachRatio N D) S (1 / 2) :=
    isMinOn_dinkelbachRatio_of_paramObj hxStar hDpos hparam_min
  have hzero1 : dinkelbachParamVal N D S 1 = 0 := by
    have h := dinkelbachParamVal_eq_zero_of_isMinOn_dinkelbachRatio hxStar hDpos hmin
    rwa [hratio] at h
  have hanti := strictAnti_dinkelbachParamVal hDpos hAtt
  refine ⟨hmin, hratio, hanti, concaveOn_dinkelbachParamVal hAtt,
    continuous_dinkelbachParamVal hAtt,
    existsUnique_dinkelbachParamVal_eq_zero_of_isCompact hS isCompact_Icc hNcont hDcont hDpos,
    hzero1, ?_, ?_⟩
  · simpa [hzero1] using hanti (show (1 : ℝ) < 2 by norm_num)
  · simpa [hzero1] using hanti (show (0 : ℝ) < 1 by norm_num)

-- **Sharpness witness (`BddBelow` of ratio fails)**: for `S = Set.Ioc (0 : ℝ) 1`, `N x = -x`,
-- and `D x = x ^ 2`, `S` is nonempty, `D` is strictly positive on `S`, and every parametric
-- subproblem attains its minimum on `S` (making `dinkelbachParamVal N D S` strictly antitone,
-- concave, and continuous on `ℝ`), yet `dinkelbachRatio N D '' S` is not bounded below and
-- `dinkelbachParamVal N D S q < 0` for every `q : ℝ` (so no zero exists).
example :
    let N : ℝ → ℝ := fun x ↦ -x
    let D : ℝ → ℝ := fun x ↦ x ^ 2
    let S : Set ℝ := Set.Ioc 0 1
    S.Nonempty ∧
      (∀ x ∈ S, 0 < D x) ∧
      (∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x) ∧
      StrictAnti (dinkelbachParamVal N D S) ∧
      ConcaveOn ℝ univ (dinkelbachParamVal N D S) ∧
      Continuous (dinkelbachParamVal N D S) ∧
      ¬ BddBelow (dinkelbachRatio N D '' S) ∧
      ∀ q : ℝ, dinkelbachParamVal N D S q < 0 := by
  intro N D S
  have hS : S.Nonempty := ⟨1, zero_lt_one, le_rfl⟩
  have hDpos : ∀ x ∈ S, 0 < D x := fun x hx ↦ sq_pos_of_pos hx.1
  have hAtt : ∀ q : ℝ, ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D q) S x := by
    intro q
    by_cases hq0 : 0 ≤ q
    · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, isMinOn_iff.mpr fun x hx ↦ ?_⟩
      simp only [dinkelbachParamObj_apply, N, D, one_pow, mul_one]
      have hx_le : x ≤ 1 := hx.2
      have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx_le]
      have hmul : q * x ^ 2 ≤ q := by simpa using mul_le_mul_of_nonneg_left hx_sq hq0
      linarith
    · push Not at hq0
      by_cases hqhalf : -1 / 2 ≤ q
      · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, isMinOn_iff.mpr fun x hx ↦ ?_⟩
        simp only [dinkelbachParamObj_apply, N, D, one_pow, mul_one]
        have hx_le : x ≤ 1 := hx.2
        have hx_pos : 0 < x := hx.1
        have hfac : (-x - q * x ^ 2) - (-1 - q) = (1 - x) * (1 + q * (x + 1)) := by ring
        have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx_le
        have hlin : 0 ≤ 1 + q * (x + 1) := by nlinarith [hx_pos, hx_le, hqhalf]
        have hprod : 0 ≤ (1 - x) * (1 + q * (x + 1)) := mul_nonneg hx1 hlin
        linarith [hfac, hprod]
      · push Not at hqhalf
        let xStar : ℝ := -1 / (2 * q)
        have hxStar_pos : 0 < xStar := by
          dsimp [xStar]
          rw [neg_div, neg_pos]
          exact div_neg_of_pos_of_neg zero_lt_one (by linarith)
        have hxStar_le : xStar ≤ 1 := by
          dsimp [xStar]
          rw [div_le_iff_of_neg (by linarith)]
          linarith
        refine ⟨xStar, ⟨hxStar_pos, hxStar_le⟩, fun x _ ↦ ?_⟩
        simp only [dinkelbachParamObj_apply, N, D]
        have hsq : 0 ≤ (-q) * (x - xStar) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        have hid : (-q) * (x - xStar) ^ 2 = (-x - q * x ^ 2) - (-xStar - q * xStar ^ 2) := by
          dsimp [xStar]
          have hqne : q ≠ 0 := hq0.ne
          field_simp
          ring
        exact sub_nonneg.mp (hid ▸ hsq)
  have hnotBdd : ¬ BddBelow (dinkelbachRatio N D '' S) := by
    rintro ⟨m, hm⟩
    let x : ℝ := min 1 (1 / (|m| + 1))
    have hx_pos : 0 < x := lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
    have hx_le : x ≤ 1 := min_le_left 1 _
    have hm_le : m ≤ dinkelbachRatio N D x := hm ⟨x, ⟨hx_pos, hx_le⟩, rfl⟩
    have hratio : dinkelbachRatio N D x = -(1 / x) := by
      simp only [dinkelbachRatio_apply, N, D]
      have hxne : x ≠ 0 := hx_pos.ne'
      field_simp
    have hx_inv : |m| + 1 ≤ 1 / x := by
      rw [le_div_iff₀ hx_pos]
      have h1 : x ≤ 1 / (|m| + 1) := min_le_right 1 _
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ |m| + 1)
      have hne : |m| + 1 ≠ 0 := by positivity
      rwa [mul_div_cancel₀ _ hne] at h2
    linarith [neg_abs_le m]
  have hneg : ∀ q : ℝ, dinkelbachParamVal N D S q < 0 := by
    intro q
    obtain ⟨_, _, hmin⟩ := hAtt q
    by_cases hq0 : 0 ≤ q
    · refine (dinkelbachParamVal_le_of_mem hmin.bddBelow
          (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ S)).trans_lt ?_
      simp only [dinkelbachParamObj_apply, N, D]
      linarith
    · push Not at hq0
      let y : ℝ := min 1 (1 / (-2 * q))
      have hy_pos : 0 < y := lt_min zero_lt_one (div_pos zero_lt_one (by linarith))
      have hy_mem : y ∈ S := ⟨hy_pos, min_le_left 1 _⟩
      refine (dinkelbachParamVal_le_of_mem hmin.bddBelow hy_mem).trans_lt ?_
      simp only [dinkelbachParamObj_apply, N, D]
      have hy_le : y ≤ 1 / (-2 * q) := min_le_right 1 _
      have hqy : (-q) * y ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hy_le (by linarith : (0 : ℝ) ≤ -q)
        have hqne : q ≠ 0 := hq0.ne
        have h2 : -q * (1 / (-2 * q)) = 1 / 2 := by field_simp
        linarith
      have hprod : y * (-1 + (-q) * y) ≤ y * (-1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hy_pos.le
      have hneg_y : y * (-1 / 2) < 0 := mul_neg_of_pos_of_neg hy_pos (by norm_num)
      linarith [hprod, hneg_y]
  exact ⟨hS, hDpos, hAtt, strictAnti_dinkelbachParamVal hDpos hAtt,
    concaveOn_dinkelbachParamVal hAtt, continuous_dinkelbachParamVal hAtt, hnotBdd, hneg⟩

-- **Sharpness witness (`hAtt` fails despite boundedness below for all `q`)**: for
-- `S = Set.Ici (1 : ℝ)`, `N x = 1 / x`, and `D x = 1 / x ^ 2`, `S` is nonempty, `D` is positive
-- on `S`, `dinkelbachRatio N D '' S` is bounded below, and every parametric subproblem is bounded
-- below, yet `dinkelbachParamObj N D 0` attains no minimum on `S` and
-- `dinkelbachParamVal N D S (-1) = 0 = dinkelbachParamVal N D S 0` (so strict antitonicity and
-- root uniqueness both fail).
example :
    let N : ℝ → ℝ := fun x ↦ 1 / x
    let D : ℝ → ℝ := fun x ↦ 1 / x ^ 2
    let S : Set ℝ := Set.Ici 1
    S.Nonempty ∧
      (∀ x ∈ S, 0 < D x) ∧
      BddBelow (dinkelbachRatio N D '' S) ∧
      (∀ q : ℝ, BddBelow ((dinkelbachParamObj N D q) '' S)) ∧
      (¬ ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D 0) S x) ∧
      dinkelbachParamVal N D S (-1) = 0 ∧
      dinkelbachParamVal N D S 0 = 0 ∧
      ¬ StrictAnti (dinkelbachParamVal N D S) ∧
      ¬ (∃! q : ℝ, dinkelbachParamVal N D S q = 0) := by
  intro N D S
  have hS : S.Nonempty := ⟨1, le_rfl⟩
  have hDpos : ∀ x ∈ S, 0 < D x := fun x hx ↦
    div_pos zero_lt_one (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hx))
  have hBddRatio : BddBelow (dinkelbachRatio N D '' S) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hEq : dinkelbachRatio N D x = x := by
      simp only [dinkelbachRatio_apply, N, D]
      have hne := hx_pos.ne'
      field_simp
    rwa [hEq]
  have hBddAll : ∀ q : ℝ, BddBelow ((dinkelbachParamObj N D q) '' S) := by
    intro q
    refine ⟨-|q|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simp only [dinkelbachParamObj_apply, N, D]
    have hx1 : (1 : ℝ) ≤ x := hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have h1 : 0 ≤ 1 / x := div_nonneg zero_le_one hx_pos.le
    have hx_sq : 1 ≤ x ^ 2 := by nlinarith
    have h2 : 1 / x ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hx_sq
    have h2_pos : 0 ≤ 1 / x ^ 2 := by positivity
    have hq_le : q * (1 / x ^ 2) ≤ |q| := by
      calc
        q * (1 / x ^ 2) ≤ |q| * (1 / x ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self q) h2_pos
        _ ≤ |q| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg q)
        _ = |q| := mul_one _
    linarith
  have hnotAtt0 : ¬ ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D 0) S x := by
    rintro ⟨x, hx, hmin⟩
    have hx1 : x + 1 ∈ S := le_trans hx (by linarith)
    have hle : dinkelbachParamObj N D 0 x ≤ dinkelbachParamObj N D 0 (x + 1) := hmin hx1
    simp only [dinkelbachParamObj_apply, zero_mul, sub_zero, N] at hle
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hlt : 1 / (x + 1) < 1 / x := one_div_lt_one_div_of_lt hx_pos (by linarith)
    linarith
  have hval_neg1 : dinkelbachParamVal N D S (-1) = 0 := by
    refine le_antisymm ?_ (le_dinkelbachParamVal_of_forall hS fun x hx ↦ ?_)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let x : ℝ := max 1 (2 / ε)
      have hx_mem : x ∈ S := le_max_left 1 _
      have hx_ge1 : 1 ≤ x := hx_mem
      have hx_ge : 2 / ε ≤ x := le_max_right 1 _
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
      have h1x : 1 / x ≤ ε / 2 := by
        rw [div_le_iff₀ hx_pos]
        have hmul := mul_le_mul_of_nonneg_right hx_ge (by positivity : (0 : ℝ) ≤ ε / 2)
        have heq : 2 / ε * (ε / 2) = 1 := by
          have hne := hε.ne'
          field_simp
        linarith
      have h1x2 : 1 / x ^ 2 ≤ ε / 2 := by
        have hsq : x ≤ x ^ 2 := by nlinarith
        exact (one_div_le_one_div_of_le hx_pos hsq).trans h1x
      have hle := dinkelbachParamVal_le_of_mem (hBddAll (-1)) hx_mem
      simp only [dinkelbachParamObj_apply, neg_mul, one_mul, sub_neg_eq_add, N, D] at hle
      linarith
    · simp only [dinkelbachParamObj_apply, neg_mul, one_mul, sub_neg_eq_add, N, D]
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      positivity
  have hval_0 : dinkelbachParamVal N D S 0 = 0 := by
    have hge : 0 ≤ dinkelbachParamVal N D S 0 := le_dinkelbachParamVal_of_forall hS fun x hx ↦ by
      simp only [dinkelbachParamObj_apply, zero_mul, sub_zero, N]
      exact div_nonneg zero_le_one (lt_of_lt_of_le zero_lt_one hx).le
    have hle := dinkelbachParamVal_le_of_le hS (fun x hx ↦ (hDpos x hx).le) (hBddAll 0)
      (by norm_num : (-1 : ℝ) ≤ 0)
    linarith
  have hnotStrict : ¬ StrictAnti (dinkelbachParamVal N D S) := fun h ↦ by
    have hlt := h (by norm_num : (-1 : ℝ) < 0)
    linarith
  have hnotUniq : ¬ (∃! q : ℝ, dinkelbachParamVal N D S q = 0) := by
    rintro ⟨q, _, huniq⟩
    have h1 := huniq (-1) hval_neg1
    have h2 := huniq 0 hval_0
    linarith
  exact ⟨hS, hDpos, hBddRatio, hBddAll, hnotAtt0, hval_neg1, hval_0, hnotStrict, hnotUniq⟩

-- **Sharpness witness (`hAtt` and `BddBelow` of parametric objective fail for `q > 0`)**:
-- for `S = Set.Ici (1 : ℝ)`, `N x = 1`, and `D x = x`, `S` is nonempty, `D` is positive on `S`,
-- and `dinkelbachRatio N D '' S` is bounded below, yet `dinkelbachParamObj N D 1` is unbounded
-- below and attains no minimum on `S`, with `dinkelbachParamVal N D S 0 = 1` and
-- `dinkelbachParamVal N D S 1 = 0 = dinkelbachParamVal N D S 2`.
example :
    let N : ℝ → ℝ := fun _ ↦ 1
    let D : ℝ → ℝ := fun x ↦ x
    let S : Set ℝ := Set.Ici 1
    S.Nonempty ∧
      (∀ x ∈ S, 0 < D x) ∧
      BddBelow (dinkelbachRatio N D '' S) ∧
      ¬ BddBelow ((dinkelbachParamObj N D 1) '' S) ∧
      (¬ ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D 1) S x) ∧
      dinkelbachParamVal N D S 0 = 1 ∧
      dinkelbachParamVal N D S 1 = 0 ∧
      dinkelbachParamVal N D S 2 = 0 := by
  intro N D S
  have hS : S.Nonempty := ⟨1, le_rfl⟩
  have hDpos : ∀ x ∈ S, 0 < D x := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx
  have hBddRatio : BddBelow (dinkelbachRatio N D '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg zero_le_one (hDpos x hx).le
  have hnotBdd1 : ¬ BddBelow ((dinkelbachParamObj N D 1) '' S) := by
    rintro ⟨m, hm⟩
    let x : ℝ := max 1 (2 - m)
    have hx_mem : x ∈ S := le_max_left 1 _
    have hm_le : m ≤ dinkelbachParamObj N D 1 x := hm ⟨x, hx_mem, rfl⟩
    simp only [dinkelbachParamObj_apply, one_mul, N, D] at hm_le
    have h2 : 2 - m ≤ x := le_max_right 1 _
    linarith
  have hnotBdd2 : ¬ BddBelow ((dinkelbachParamObj N D 2) '' S) := by
    rintro ⟨m, hm⟩
    let x : ℝ := max 1 (1 - m)
    have hx_mem : x ∈ S := le_max_left 1 _
    have hm_le : m ≤ dinkelbachParamObj N D 2 x := hm ⟨x, hx_mem, rfl⟩
    simp only [dinkelbachParamObj_apply, N, D] at hm_le
    have h1 : 1 ≤ x := le_max_left 1 _
    have h2 : 1 - m ≤ x := le_max_right 1 _
    linarith
  have hnotAtt1 : ¬ ∃ x ∈ S, IsMinOn (dinkelbachParamObj N D 1) S x :=
    fun ⟨_, _, hmin⟩ ↦ hnotBdd1 hmin.bddBelow
  have hval0 : dinkelbachParamVal N D S 0 = 1 := by
    have hmin0 : IsMinOn (dinkelbachParamObj N D 0) S 1 := fun x _ ↦ by
      simp [dinkelbachParamObj_apply, N]
    rw [dinkelbachParamVal_eq_of_isMinOn (le_rfl : (1 : ℝ) ∈ S) hmin0]
    simp [dinkelbachParamObj_apply, N]
  have hval1 : dinkelbachParamVal N D S 1 = 0 := by
    rw [dinkelbachParamVal_def, Real.sInf_of_not_bddBelow hnotBdd1]
  have hval2 : dinkelbachParamVal N D S 2 = 0 := by
    rw [dinkelbachParamVal_def, Real.sInf_of_not_bddBelow hnotBdd2]
  exact ⟨hS, hDpos, hBddRatio, hnotBdd1, hnotAtt1, hval0, hval1, hval2⟩

end Witnesses

end PaperLib.Optimization
