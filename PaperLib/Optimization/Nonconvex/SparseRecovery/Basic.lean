/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Basic.NNReal.Basic

/-!
# Separable CDF-Induced Penalties and the Generalized Null Space Property

Foundational infrastructure for nonconvex sparse signal recovery in finite dimensions:
coordinate support restriction (`PaperLib.Matrix.coordRestrict`), $\ell_0$-support cardinality
(`PaperLib.Matrix.l0Card`), coordinate $\ell_p$ and $\ell_\infty$ norms
(`PaperLib.Matrix.coordLpNorm`, `PaperLib.Matrix.coordSupNorm`), separable penalties induced by
cumulative distribution functions (`PaperLib.Optimization.cdfPenalty`), orthant concavity and
global subadditivity from concave generator functions, and the Generalized Null Space Property
(`PaperLib.Matrix.HasGenNullSpaceProperty`, `PaperLib.Matrix.HasGenNullSpacePropertyOrder`)
characterizing unique sparse recovery under subadditive penalties
(`PaperLib.Matrix.hasGenNullSpacePropertyOrder_iff_forall_isUniqueConstrainedMin`).

## Main definitions

* `PaperLib.Matrix.coordRestrict`, `PaperLib.Matrix.l0Card`, `PaperLib.Matrix.coordLpNorm`,
  `PaperLib.Matrix.coordSupNorm`: coordinate restriction to a finite support, $\ell_0$-sparsity
  count, and coordinate $\ell_p$ / $\ell_\infty$ norms.
* `PaperLib.Optimization.cdfPenalty`: separable penalty $\sum_j F(|x_j|)$ induced by a scalar
  generator $F : \mathbb{R} \to \mathbb{R}$.
* `PaperLib.Matrix.HasGenNullSpaceProperty`, `PaperLib.Matrix.HasGenNullSpacePropertyOrder`,
  `PaperLib.Matrix.IsUniqueConstrainedMin`: the generalized null space property, its order-$s$
  version, and unique constrained minimizers.

## Main results

* `PaperLib.Optimization.continuous_cdfPenalty`, `PaperLib.Optimization.cdfPenalty_eq_zero_iff`,
  `PaperLib.Optimization.cdfPenalty_le_l0Card`, `PaperLib.Optimization.cdfPenalty_le_card`,
  `PaperLib.Optimization.cdfPenalty_mono_abs`, `PaperLib.Optimization.cdfPenalty_add_compl`,
  `PaperLib.Optimization.concaveOn_cdfPenalty_nonneg`,
  `PaperLib.Optimization.subadditive_cdfPenalty_of_concaveOn`,
  `PaperLib.Optimization.concaveOn_Ici_of_antitoneOn_deriv`: structural, convexity, and
  subadditivity properties of separable CDF-induced penalties.
* `PaperLib.Matrix.hasGenNullSpacePropertyOrder_iff_forall_isUniqueConstrainedMin`: exact
  recovery of all $s$-sparse vectors via constrained $J$-minimization if and only if the sensing
  matrix satisfies the generalized null space property of order $s$.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013,
  DOI: `10.1007/978-0-8176-4948-7`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI: `10.1017/cbo9780511804441`.
* E. J. Candès and T. Tao, *Decoding by Linear Programming*, IEEE Trans. Inform. Theory 51
  (2005), 4203–4215, DOI: `10.1109/tit.2005.858979`.
* R. Chartrand, *Exact Reconstruction of Sparse Signals via Nonconvex Minimization*, IEEE Signal
  Process. Lett. 14 (2007), 707–710, DOI: `10.1109/lsp.2007.898300`.
-/

public section

open Filter Set Finset
open scoped NNReal

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Coordinate Restriction, Support Cardinality, and Coordinate Norms -/

section Coordinates

variable {ι : Type*}

/-- Coordinate restriction of `x : ι → ℝ` to a finite index set `S : Finset ι`. -/
def coordRestrict [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) : ι → ℝ :=
  fun j ↦ if j ∈ S then x j else 0

@[simp]
lemma coordRestrict_apply_of_mem [DecidableEq ι] {S : Finset ι} {x : ι → ℝ} {j : ι} (hj : j ∈ S) :
    coordRestrict S x j = x j := by
  simp [coordRestrict, hj]

@[simp]
lemma coordRestrict_apply_of_notMem [DecidableEq ι] {S : Finset ι} {x : ι → ℝ} {j : ι}
    (hj : j ∉ S) : coordRestrict S x j = 0 := by
  simp [coordRestrict, hj]

@[simp]
lemma coordRestrict_zero [DecidableEq ι] (S : Finset ι) :
    coordRestrict S (0 : ι → ℝ) = 0 := by
  ext j; simp [coordRestrict]

@[simp]
lemma coordRestrict_neg [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) :
    coordRestrict S (-x) = -coordRestrict S x := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

@[simp]
lemma coordRestrict_empty [DecidableEq ι] (x : ι → ℝ) :
    coordRestrict ∅ x = 0 := by
  ext j; simp

@[simp]
lemma coordRestrict_univ [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    coordRestrict Finset.univ x = x := by
  ext j; simp

lemma coordRestrict_add_compl [Fintype ι] [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) :
    coordRestrict S x + coordRestrict Sᶜ x = x := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

/-- Number of nonzero coordinates (`ℓ₀`-sparsity) of `x : ι → ℝ`. -/
noncomputable def l0Card [Fintype ι] (x : ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j ↦ x j ≠ 0).card

lemma l0Card_def [Fintype ι] (x : ι → ℝ) :
    l0Card x = (Finset.univ.filter fun j ↦ x j ≠ 0).card := by
  classical
  unfold l0Card
  congr

@[simp]
lemma l0Card_zero [Fintype ι] :
    l0Card (0 : ι → ℝ) = 0 := by
  simp [l0Card]

@[simp]
lemma l0Card_neg [Fintype ι] (x : ι → ℝ) :
    l0Card (-x) = l0Card x := by
  simp [l0Card]

@[simp]
lemma l0Card_eq_zero_iff [Fintype ι] {x : ι → ℝ} :
    l0Card x = 0 ↔ x = 0 := by
  simp [l0Card, Finset.filter_eq_empty_iff, funext_iff]

lemma l0Card_pos_iff [Fintype ι] {x : ι → ℝ} :
    0 < l0Card x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, l0Card_eq_zero_iff]

lemma l0Card_le_card [Fintype ι] (x : ι → ℝ) :
    l0Card x ≤ Fintype.card ι :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

lemma l0Card_coordRestrict_le [Fintype ι] [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) :
    l0Card (coordRestrict S x) ≤ S.card := by
  unfold l0Card
  refine (Finset.card_le_card fun j hj ↦ ?_).trans le_rfl
  simp only [coordRestrict] at hj
  by_contra hnot
  simp [hnot] at hj

lemma l0Card_add_le [Fintype ι] (x y : ι → ℝ) :
    l0Card (x + y) ≤ l0Card x + l0Card y := by
  classical
  refine (Finset.card_le_card (t := (Finset.univ.filter fun j ↦ x j ≠ 0) ∪
    (Finset.univ.filter fun j ↦ y j ≠ 0)) fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hj ⊢
  by_contra hnot
  push Not at hnot
  exact hj (by simp [hnot.1, hnot.2])

lemma l0Card_sub_le [Fintype ι] (x y : ι → ℝ) :
    l0Card (x - y) ≤ l0Card x + l0Card y := by
  simpa [sub_eq_add_neg] using l0Card_add_le x (-y)

/-- Coordinate `ℓ_q` norm `(∑ j, |x j| ^ q) ^ (1 / q)` for `q : ℝ`. -/
noncomputable def coordLpNorm [Fintype ι] (q : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ j, |x j| ^ q) ^ (1 / q)

lemma coordLpNorm_def [Fintype ι] (q : ℝ) (x : ι → ℝ) :
    coordLpNorm q x = (∑ j, |x j| ^ q) ^ (1 / q) := by
  unfold coordLpNorm; rfl

lemma coordLpNorm_nonneg [Fintype ι] (q : ℝ) (x : ι → ℝ) :
    0 ≤ coordLpNorm q x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

@[simp]
lemma coordLpNorm_zero [Fintype ι] {q : ℝ} (hq : q ≠ 0) :
    coordLpNorm q (0 : ι → ℝ) = 0 := by
  rw [coordLpNorm]
  simp [Real.zero_rpow hq, Real.zero_rpow (inv_ne_zero hq)]

@[simp]
lemma coordLpNorm_neg [Fintype ι] (q : ℝ) (x : ι → ℝ) :
    coordLpNorm q (-x) = coordLpNorm q x := by
  simp [coordLpNorm]

lemma coordLpNorm_sub_comm [Fintype ι] (q : ℝ) (x y : ι → ℝ) :
    coordLpNorm q (x - y) = coordLpNorm q (y - x) := by
  rw [← neg_sub, coordLpNorm_neg]

lemma coordLpNorm_one_eq_sum_abs [Fintype ι] (x : ι → ℝ) :
    coordLpNorm 1 x = ∑ j, |x j| := by
  simp [coordLpNorm]

lemma coordLpNorm_eq_zero_iff [Fintype ι] {q : ℝ} (hq : 0 < q) {x : ι → ℝ} :
    coordLpNorm q x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [coordLpNorm, Real.rpow_eq_zero (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) (one_div_ne_zero hq.ne')] at h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _] at h
    ext j
    have hj := h j (Finset.mem_univ j)
    rw [Real.rpow_eq_zero (abs_nonneg _) hq.ne', abs_eq_zero] at hj
    exact hj
  · rintro rfl
    exact coordLpNorm_zero hq.ne'

lemma coordLpNorm_pos_iff [Fintype ι] {q : ℝ} (hq : 0 < q) {x : ι → ℝ} :
    0 < coordLpNorm q x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, coordLpNorm_eq_zero_iff hq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨coordLpNorm_nonneg q x, h⟩⟩

/-- Coordinate `ℓ_∞` norm `max_j |x j|` on a finite index type `ι`. -/
noncomputable def coordSupNorm [Fintype ι] (x : ι → ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun j : ι ↦ Real.toNNReal |x j|)

lemma coordSupNorm_nonneg [Fintype ι] (x : ι → ℝ) :
    0 ≤ coordSupNorm x :=
  NNReal.coe_nonneg _

lemma abs_le_coordSupNorm [Fintype ι] (x : ι → ℝ) (j : ι) :
    |x j| ≤ coordSupNorm x := by
  have h : Real.toNNReal |x j| ≤ Finset.univ.sup fun i : ι ↦ Real.toNNReal |x i| :=
    Finset.le_sup (f := fun i : ι ↦ Real.toNNReal |x i|) (Finset.mem_univ j)
  have hcoe := NNReal.coe_le_coe.mpr h
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

lemma coordSupNorm_le_iff [Fintype ι] {x : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    coordSupNorm x ≤ c ↔ ∀ j, |x j| ≤ c := by
  lift c to ℝ≥0 using hc
  simp only [coordSupNorm, NNReal.coe_le_coe, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  refine forall_congr' fun j ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (abs_nonneg _)]

@[simp]
lemma coordSupNorm_zero [Fintype ι] :
    coordSupNorm (0 : ι → ℝ) = 0 := by
  simp [coordSupNorm]

@[simp]
lemma coordSupNorm_neg [Fintype ι] (x : ι → ℝ) :
    coordSupNorm (-x) = coordSupNorm x := by
  simp [coordSupNorm]

lemma coordSupNorm_sub_comm [Fintype ι] (x y : ι → ℝ) :
    coordSupNorm (x - y) = coordSupNorm (y - x) := by
  rw [← neg_sub, coordSupNorm_neg]

@[simp]
lemma coordSupNorm_eq_zero_iff [Fintype ι] {x : ι → ℝ} :
    coordSupNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hle : ∀ j, |x j| ≤ 0 := (coordSupNorm_le_iff le_rfl).mp h.le
    ext j
    exact abs_nonpos_iff.mp (hle j)
  · rintro rfl
    exact coordSupNorm_zero

lemma coordSupNorm_pos_iff [Fintype ι] {x : ι → ℝ} :
    0 < coordSupNorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, coordSupNorm_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨coordSupNorm_nonneg x, h⟩⟩

end Coordinates

end PaperLib.Matrix

namespace PaperLib.Optimization

/-! ### Separable CDF-Induced Penalties -/

section CdfPenalty

variable {ι : Type*} [Fintype ι]

/-- Separable regularization penalty `J_F(x) = ∑ j, F |x j|` induced by a scalar function
`F : ℝ → ℝ`. -/
def cdfPenalty (F : ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ j, F |x j|

lemma cdfPenalty_def (F : ℝ → ℝ) (x : ι → ℝ) :
    cdfPenalty F x = ∑ j, F |x j| := by
  unfold cdfPenalty; rfl

/-- Continuity of `cdfPenalty F` on `ι → ℝ` when `F` is continuous on `[0, ∞)`. -/
theorem continuous_cdfPenalty {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ici 0)) :
    Continuous (cdfPenalty F : (ι → ℝ) → ℝ) := by
  classical
  have hFabs : Continuous fun t : ℝ ↦ F |t| :=
    hF.comp_continuous continuous_abs fun _ ↦ abs_nonneg _
  change Continuous fun x : ι → ℝ ↦ ∑ j ∈ Finset.univ, F |x j|
  refine Finset.induction_on Finset.univ continuous_const fun a s ha ih ↦ ?_
  simp only [Finset.sum_insert ha]
  exact (hFabs.comp (continuous_apply a)).add ih

@[simp]
lemma cdfPenalty_zero {F : ℝ → ℝ} (h0 : F 0 = 0) :
    cdfPenalty F (0 : ι → ℝ) = 0 := by
  simp [cdfPenalty, h0]

@[simp]
lemma cdfPenalty_neg (F : ℝ → ℝ) (x : ι → ℝ) :
    cdfPenalty F (-x) = cdfPenalty F x := by
  simp [cdfPenalty]

lemma cdfPenalty_nonneg {F : ℝ → ℝ} (hnonneg : ∀ t ≥ 0, 0 ≤ F t) (x : ι → ℝ) :
    0 ≤ cdfPenalty F x :=
  Finset.sum_nonneg fun j _ ↦ hnonneg |x j| (abs_nonneg _)

/-- Vanishing characterization: if `F 0 = 0` and `0 < F t` for all `t > 0`, then
`cdfPenalty F x = 0` if and only if `x = 0`. -/
theorem cdfPenalty_eq_zero_iff {F : ℝ → ℝ} (h0 : F 0 = 0) (hpos : ∀ t > 0, 0 < F t) (x : ι → ℝ) :
    cdfPenalty F x = 0 ↔ x = 0 := by
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ F |x j| := fun j _ ↦ by
    rcases eq_or_lt_of_le (abs_nonneg (x j)) with hj | hj
    · rw [← hj, h0]
    · exact (hpos _ hj).le
  rw [cdfPenalty, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h
    ext j
    have hj := h j (Finset.mem_univ j)
    by_contra hne
    exact (hpos |x j| (abs_pos.mpr hne)).ne' hj
  · rintro rfl j _
    simp [h0]

/-- Upper bound `cdfPenalty F x ≤ PaperLib.Matrix.l0Card x` when `F 0 = 0` and `F t ≤ 1` for
`t ≥ 0`. -/
theorem cdfPenalty_le_l0Card {F : ℝ → ℝ} (h0 : F 0 = 0) (hle : ∀ t ≥ 0, F t ≤ 1) (x : ι → ℝ) :
    cdfPenalty F x ≤ PaperLib.Matrix.l0Card x := by
  classical
  rw [cdfPenalty, PaperLib.Matrix.l0Card_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : x j = 0
  · simp [hj, h0]
  · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte, Nat.cast_one]
    exact hle |x j| (abs_nonneg _)

/-- Dimension upper bound `cdfPenalty F x ≤ Fintype.card ι` when `F t ≤ 1` for `t ≥ 0`. -/
theorem cdfPenalty_le_card {F : ℝ → ℝ} (hle : ∀ t ≥ 0, F t ≤ 1) (x : ι → ℝ) :
    cdfPenalty F x ≤ Fintype.card ι := by
  calc cdfPenalty F x ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hle |x j| (abs_nonneg _)
    _ = Fintype.card ι := by simp

/-- Coordinatewise modulus monotonicity of `cdfPenalty F` when `F` is monotone on `[0, ∞)`. -/
theorem cdfPenalty_mono_abs {F : ℝ → ℝ} (hmono : MonotoneOn F (Set.Ici 0)) {x y : ι → ℝ}
    (hxy : ∀ j, |x j| ≤ |y j|) :
    cdfPenalty F x ≤ cdfPenalty F y :=
  Finset.sum_le_sum fun j _ ↦ hmono (abs_nonneg _) (abs_nonneg _) (hxy j)

/-- Disjoint-support additivity of `cdfPenalty F` across complementary coordinate subsets. -/
theorem cdfPenalty_add_compl [DecidableEq ι] {F : ℝ → ℝ} (h0 : F 0 = 0) (S : Finset ι)
    (x : ι → ℝ) :
    cdfPenalty F x =
      cdfPenalty F (PaperLib.Matrix.coordRestrict S x) +
        cdfPenalty F (PaperLib.Matrix.coordRestrict Sᶜ x) := by
  rw [cdfPenalty, cdfPenalty, cdfPenalty, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S <;> simp [hj, h0]

/-- Concavity of `cdfPenalty F` on the nonnegative orthant `{x : ι → ℝ | ∀ j, 0 ≤ x j}` whenever
`F` is concave on `[0, ∞)`. -/
theorem concaveOn_cdfPenalty_nonneg {F : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) F) :
    ConcaveOn ℝ {x : ι → ℝ | ∀ j, 0 ≤ x j} (cdfPenalty F) := by
  refine ⟨fun x hx y hy a b ha hb _hab ↦ fun j ↦ add_nonneg (mul_nonneg ha (hx j))
    (mul_nonneg hb (hy j)), fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [cdfPenalty, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hxj : 0 ≤ x j := hx j
  have hyj : 0 ≤ y j := hy j
  have hcomb : 0 ≤ a * x j + b * y j := add_nonneg (mul_nonneg ha hxj) (mul_nonneg hb hyj)
  rw [abs_of_nonneg hcomb, abs_of_nonneg hxj, abs_of_nonneg hyj]
  exact hconc.2 hxj hyj ha hb hab

/-- A function concave on `[0, ∞)` with `0 ≤ F 0` is subadditive on `[0, ∞)`. -/
theorem subadditive_of_concaveOn_Ici {F : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) F)
    (h0 : 0 ≤ F 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F (a + b) ≤ F a + F b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [h0]
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp [h0]
  have hab : 0 < a + b := add_pos ha' hb'
  have h1 : F a ≥ (a / (a + b)) * F (a + b) + (b / (a + b)) * F 0 := by
    have h := hconc.2 (le_of_lt hab) (le_rfl : (0 : ℝ) ≤ 0)
      (div_nonneg ha (le_of_lt hab)) (div_nonneg hb (le_of_lt hab))
      (by rw [← add_div, div_self hab.ne'])
    have heq : (a / (a + b)) • (a + b) + (b / (a + b)) • (0 : ℝ) = a := by
      simp only [smul_eq_mul, mul_zero, add_zero]
      exact div_mul_cancel₀ a hab.ne'
    rwa [heq, smul_eq_mul, smul_eq_mul] at h
  have h2 : F b ≥ (b / (a + b)) * F (a + b) + (a / (a + b)) * F 0 := by
    have h := hconc.2 (le_of_lt hab) (le_rfl : (0 : ℝ) ≤ 0)
      (div_nonneg hb (le_of_lt hab)) (div_nonneg ha (le_of_lt hab))
      (by rw [← add_div, add_comm b a, div_self hab.ne'])
    have heq : (b / (a + b)) • (a + b) + (a / (a + b)) • (0 : ℝ) = b := by
      simp only [smul_eq_mul, mul_zero, add_zero]
      exact div_mul_cancel₀ b hab.ne'
    rwa [heq, smul_eq_mul, smul_eq_mul] at h
  have hsum : (a / (a + b)) * F (a + b) + (b / (a + b)) * F (a + b) = F (a + b) := by
    rw [← add_mul, ← add_div, div_self hab.ne', one_mul]
  have h0sum : 0 ≤ (b / (a + b)) * F 0 + (a / (a + b)) * F 0 :=
    add_nonneg (mul_nonneg (div_nonneg hb hab.le) h0) (mul_nonneg (div_nonneg ha hab.le) h0)
  linarith

/-- Global subadditivity of `cdfPenalty F` on `ι → ℝ` whenever `F` is concave and monotone on
`[0, ∞)` with `0 ≤ F 0`. -/
theorem subadditive_cdfPenalty_of_concaveOn {F : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) F)
    (hmono : MonotoneOn F (Set.Ici 0)) (h0 : 0 ≤ F 0) (x y : ι → ℝ) :
    cdfPenalty F (x + y) ≤ cdfPenalty F x + cdfPenalty F y := by
  simp only [cdfPenalty, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc F |x j + y j| ≤ F (|x j| + |y j|) :=
        hmono (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_add_le _ _)
    _ ≤ F |x j| + F |y j| :=
        subadditive_of_concaveOn_Ici hconc h0 (abs_nonneg _) (abs_nonneg _)

/-- A function continuous on `[0, ∞)` with antitone derivative on `(0, ∞)` is concave on
`[0, ∞)`. -/
theorem concaveOn_Ici_of_antitoneOn_deriv {F f : ℝ → ℝ} (hcont : ContinuousOn F (Set.Ici 0))
    (hderiv : ∀ x ∈ Set.Ioi 0, HasDerivAt F (f x) x) (hant : AntitoneOn f (Set.Ioi 0)) :
    ConcaveOn ℝ (Set.Ici 0) F := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hcont ?_ ?_
  · rw [interior_Ici]
    exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    exact hant hx hy hxy

end CdfPenalty

end PaperLib.Optimization

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Generalized Null Space Property and Exact Sparse Recovery -/

section GenNSP

variable {m n : Type*} [Fintype n]

/-- A matrix `A : Matrix m n ℝ` satisfies the *generalized null space property (gNSP)* relative
to a penalty `J : (n → ℝ) → ℝ` and a support set `S : Finset n` if every nonzero null-space
vector `v ∈ ker A` satisfies `J (coordRestrict S v) < J (coordRestrict Sᶜ v)`. -/
def HasGenNullSpaceProperty [DecidableEq n] (A : Matrix m n ℝ) (J : (n → ℝ) → ℝ)
    (S : Finset n) : Prop :=
  ∀ v ∈ LinearMap.ker A.mulVecLin, v ≠ 0 →
    J (coordRestrict S v) < J (coordRestrict Sᶜ v)

lemma hasGenNullSpaceProperty_def [DecidableEq n] (A : Matrix m n ℝ) (J : (n → ℝ) → ℝ)
    (S : Finset n) :
    HasGenNullSpaceProperty A J S ↔
      ∀ v ∈ LinearMap.ker A.mulVecLin, v ≠ 0 →
        J (coordRestrict S v) < J (coordRestrict Sᶜ v) :=
  Iff.rfl

@[grind =]
lemma hasGenNullSpaceProperty_iff [DecidableEq n] {A : Matrix m n ℝ} {J : (n → ℝ) → ℝ}
    {S : Finset n} :
    HasGenNullSpaceProperty A J S ↔
      ∀ v ∈ LinearMap.ker A.mulVecLin, v ≠ 0 →
        J (coordRestrict S v) < J (coordRestrict Sᶜ v) :=
  Iff.rfl

/-- A matrix `A : Matrix m n ℝ` satisfies the *generalized null space property of order `s`*
relative to `J` if it satisfies `HasGenNullSpaceProperty A J S` for every `S : Finset n` with
`S.card ≤ s`. -/
def HasGenNullSpacePropertyOrder [DecidableEq n] (A : Matrix m n ℝ) (J : (n → ℝ) → ℝ)
    (s : ℕ) : Prop :=
  ∀ S : Finset n, S.card ≤ s → HasGenNullSpaceProperty A J S

lemma hasGenNullSpacePropertyOrder_def [DecidableEq n] (A : Matrix m n ℝ) (J : (n → ℝ) → ℝ)
    (s : ℕ) :
    HasGenNullSpacePropertyOrder A J s ↔
      ∀ S : Finset n, S.card ≤ s → HasGenNullSpaceProperty A J S :=
  Iff.rfl

@[grind =]
lemma hasGenNullSpacePropertyOrder_iff [DecidableEq n] {A : Matrix m n ℝ} {J : (n → ℝ) → ℝ}
    {s : ℕ} :
    HasGenNullSpacePropertyOrder A J s ↔
      ∀ S : Finset n, S.card ≤ s → HasGenNullSpaceProperty A J S :=
  Iff.rfl

/-- Downward monotonicity of `HasGenNullSpacePropertyOrder` in the sparsity order `s`. -/
theorem HasGenNullSpacePropertyOrder.mono [DecidableEq n] {A : Matrix m n ℝ} {J : (n → ℝ) → ℝ}
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (h : HasGenNullSpacePropertyOrder A J s₂) :
    HasGenNullSpacePropertyOrder A J s₁ :=
  fun S hS ↦ h S (hS.trans hs)

/-- `x : n → ℝ` is the unique minimizer of `J z` subject to `A *ᵥ z = A *ᵥ x`. -/
def IsUniqueConstrainedMin (A : Matrix m n ℝ) (J : (n → ℝ) → ℝ) (x : n → ℝ) : Prop :=
  ∀ z : n → ℝ, A.mulVec z = A.mulVec x → z ≠ x → J x < J z

lemma isUniqueConstrainedMin_def (A : Matrix m n ℝ) (J : (n → ℝ) → ℝ) (x : n → ℝ) :
    IsUniqueConstrainedMin A J x ↔
      ∀ z : n → ℝ, A.mulVec z = A.mulVec x → z ≠ x → J x < J z :=
  Iff.rfl

@[grind =]
lemma isUniqueConstrainedMin_iff {A : Matrix m n ℝ} {J : (n → ℝ) → ℝ} {x : n → ℝ} :
    IsUniqueConstrainedMin A J x ↔
      ∀ z : n → ℝ, A.mulVec z = A.mulVec x → z ≠ x → J x < J z :=
  Iff.rfl

/-- **Exact sparse recovery characterization via gNSP**: for any even, subadditive,
disjoint-support-additive penalty `J`, every `s`-sparse vector `x` (`l0Card x ≤ s`) is the unique
solution to `min_z J z` subject to `A *ᵥ z = A *ᵥ x` if and only if `A` satisfies the generalized
null space property of order `s` relative to `J`. -/
theorem hasGenNullSpacePropertyOrder_iff_forall_isUniqueConstrainedMin [DecidableEq n]
    (A : Matrix m n ℝ) (J : (n → ℝ) → ℝ) (s : ℕ)
    (hneg : ∀ v : n → ℝ, J (-v) = J v)
    (hsub : ∀ u v : n → ℝ, J (u + v) ≤ J u + J v)
    (hsplit : ∀ (S : Finset n) (v : n → ℝ), J v = J (coordRestrict S v) + J (coordRestrict Sᶜ v)) :
    HasGenNullSpacePropertyOrder A J s ↔
      ∀ x : n → ℝ, l0Card x ≤ s → IsUniqueConstrainedMin A J x := by
  classical
  constructor
  · intro hgnsp x hx z hz hne
    let S : Finset n := Finset.univ.filter fun j ↦ x j ≠ 0
    have hScard : S.card ≤ s := by simpa [l0Card_def, S] using hx
    let v : n → ℝ := x - z
    have hv_ker : v ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, sub_eq_zero]
      exact hz.symm
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne.symm
    have hstrict : J (coordRestrict S v) < J (coordRestrict Sᶜ v) :=
      hgnsp S hScard v hv_ker hv_ne
    have hzS : coordRestrict S z = x - coordRestrict S v := by
      ext j
      by_cases hj : j ∈ S
      · simp [v, hj]
      · have hxj : x j = 0 := by simpa [S] using hj
        simp [hj, hxj]
    have hzSc : coordRestrict Sᶜ z = -coordRestrict Sᶜ v := by
      ext j
      by_cases hj : j ∈ S
      · simp [hj]
      · have hxj : x j = 0 := by simpa [S] using hj
        simp [v, hj, hxj]
    have htri : J x ≤ J (coordRestrict S z) + J (coordRestrict S v) := by
      have hadd : coordRestrict S z + coordRestrict S v = x := by
        rw [hzS, sub_add_cancel]
      simpa [hadd] using hsub (coordRestrict S z) (coordRestrict S v)
    calc J x < J x - J (coordRestrict S v) + J (coordRestrict Sᶜ v) := by linarith
      _ ≤ J (coordRestrict S z) + J (coordRestrict Sᶜ v) := by linarith
      _ = J (coordRestrict S z) + J (-coordRestrict Sᶜ v) := by rw [hneg]
      _ = J (coordRestrict S z) + J (coordRestrict Sᶜ z) := by rw [hzSc]
      _ = J z := (hsplit S z).symm
  · intro hrec S hS v hv_ker hv_ne
    have hv_mul : A.mulVec v = 0 := by
      simpa [LinearMap.mem_ker, mulVecLin_apply] using hv_ker
    let x : n → ℝ := coordRestrict S v
    let z : n → ℝ := -coordRestrict Sᶜ v
    have hx_sparse : l0Card x ≤ s := (l0Card_coordRestrict_le S v).trans hS
    have hz_feas : A.mulVec z = A.mulVec x := by
      have hsum : x - z = v := by
        dsimp only [x, z]
        rw [sub_neg_eq_add]
        exact coordRestrict_add_compl S v
      have hdiff : A.mulVec (x - z) = 0 := by rw [hsum, hv_mul]
      rw [mulVec_sub, sub_eq_zero] at hdiff
      exact hdiff.symm
    have hz_ne : z ≠ x := by
      intro heq
      apply hv_ne
      rw [← coordRestrict_add_compl S v]
      dsimp only [x, z] at heq
      have hneg_eq : coordRestrict S v + coordRestrict Sᶜ v = 0 := by
        have h1 : -coordRestrict Sᶜ v = coordRestrict S v := heq
        calc coordRestrict S v + coordRestrict Sᶜ v
            = -coordRestrict Sᶜ v + coordRestrict Sᶜ v := by rw [← h1]
          _ = 0 := neg_add_cancel _
      exact hneg_eq
    have hlt := hrec x hx_sparse z hz_feas hz_ne
    simpa [x, z, hneg] using hlt

end GenNSP

end PaperLib.Matrix
