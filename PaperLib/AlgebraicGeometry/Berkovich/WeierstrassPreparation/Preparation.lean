/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Berkovich.WeierstrassPreparation.Basic

/-!
# Weierstrass Preparation, Strict Refinement, and Concrete Witnesses

Building on the distinguished series, Weierstrass polynomial characterizations, and contracting
tail-shift iteration of `PaperLib.AlgebraicGeometry.Berkovich.WeierstrassPreparation.Basic`,
this module establishes the Weierstrass and strict Weierstrass preparation theorems for unit
Tate algebras `MvPowerSeries.TateAlgebra (n + 1) F` over an ultrametric normed field `F` under
standard Lean axioms (with uniqueness over any ultrametric normed field `F` and existence over
complete `F`):

1. **Weierstrass preparation (uniqueness, existence, and perturbation bounds)**: unconditional
   uniqueness (`PaperLib.MvPowerSeries.TateAlgebra.eq_and_eq_of_isWeierstrassPolynomial_of_mul_eq`),
   canonical unit and Weierstrass polynomial witnesses
   (`PaperLib.MvPowerSeries.TateAlgebra.weierstrassUnit`,
   `PaperLib.MvPowerSeries.TateAlgebra.weierstrassPolynomial`), bundled `Units`, unbundled `IsUnit`,
   and coefficient-tuple `∃!` factorizations, and the quantitative perturbation bound
   (`PaperLib.MvPowerSeries.TateAlgebra.exists_unit_mul_polyToTate_of_norm_sliceCoeff_le`).
2. **Positive-order and strict Weierstrass preparation**: positive-order corollaries and the
   strict lower-degree refinement
   (`PaperLib.MvPowerSeries.TateAlgebra.isStrictWeierstrassPolynomial_weierstrassPolynomial`,
   `PaperLib.MvPowerSeries.TateAlgebra.IsDistinguished.isStrictWeierstrassPolynomial_of_mul_eq`).
3. **Concrete witnesses and sharpness**: positive and negative witnesses on `0`, `1`, and
   `X (Fin.last n) ^ s₀`, and sharpness of the strict lower-degree hypothesis on
   `X (Fin.last n) + 1`.

## Main definitions

- `PaperLib.MvPowerSeries.TateAlgebra.weierstrassUnit`,
  `PaperLib.MvPowerSeries.TateAlgebra.weierstrassPolynomial`: canonical unit and Weierstrass
  polynomial witnesses over complete ultrametric normed fields.

## Main results

- `PaperLib.MvPowerSeries.TateAlgebra.eq_and_eq_of_isWeierstrassPolynomial_of_mul_eq`:
  uniqueness of Weierstrass factorization over any ultrametric normed field `F`.
- `PaperLib.MvPowerSeries.TateAlgebra.IsDistinguished.isUnit_weierstrassUnitSeries_inv_mul`,
  `PaperLib.MvPowerSeries.TateAlgebra.weierstrassUnit_def`,
  `PaperLib.MvPowerSeries.TateAlgebra.weierstrassPolynomial_def`,
  `PaperLib.MvPowerSeries.TateAlgebra.mul_weierstrassUnit`,
  `PaperLib.MvPowerSeries.TateAlgebra.eval_weierstrassUnit_zero_ne_zero`,
  `PaperLib.MvPowerSeries.TateAlgebra.isWeierstrassPolynomial_weierstrassPolynomial`,
  `PaperLib.MvPowerSeries.TateAlgebra.weierstrassPolynomial_spec`: properties of the canonical
  Weierstrass unit and polynomial witnesses over complete `F`.
- `PaperLib.MvPowerSeries.TateAlgebra.existsUnique_units_weierstrassPolynomial`,
  `PaperLib.MvPowerSeries.TateAlgebra.existsUnique_isUnit_weierstrassPolynomial`,
  `PaperLib.MvPowerSeries.TateAlgebra.IsWeierstrassPolynomial.eq_X_last_pow_add_sum`,
  `PaperLib.MvPowerSeries.TateAlgebra.weierstrassPolynomial_eq_X_last_pow_add_sum`,
  `PaperLib.MvPowerSeries.TateAlgebra.existsUnique_weierstrass_expansion`,
  `PaperLib.MvPowerSeries.TateAlgebra.exists_unit_mul_polyToTate_of_norm_sliceCoeff_le`:
  existence, uniqueness, coordinate expansion, and quantitative perturbation bounds.
- `PaperLib.MvPowerSeries.TateAlgebra.IsDistinguishedPos.existsUnique_units_weierstrassPolynomial`,
  `PaperLib.MvPowerSeries.TateAlgebra.IsDistinguishedPos.existsUnique_isUnit_weierstrassPolynomial`,
  `PaperLib.MvPowerSeries.TateAlgebra.isStrictWeierstrassPolynomial_weierstrassPolynomial`,
  `PaperLib.MvPowerSeries.TateAlgebra.IsDistinguished.isStrictWeierstrassPolynomial_of_mul_eq`,
  `PaperLib.MvPowerSeries.TateAlgebra.IsDistinguishedPos.isStrictWeierstrassPolynomial_of_mul_eq`:
  positive-order and strict Weierstrass preparation.
- `PaperLib.MvPowerSeries.TateAlgebra.not_isDistinguished_zero`,
  `PaperLib.MvPowerSeries.TateAlgebra.isStrictWeierstrassPolynomial_X_last_pow`,
  `PaperLib.MvPowerSeries.TateAlgebra.isWeierstrassPolynomial_X_last_add_one`,
  `PaperLib.MvPowerSeries.TateAlgebra.not_isStrictWeierstrassPolynomial_X_last_add_one`,
  `PaperLib.MvPowerSeries.TateAlgebra.mul_X_last_add_one_ne_of_isStrictWeierstrassPolynomial`,
  `PaperLib.MvPowerSeries.TateAlgebra.not_exists_isStrictWeierstrassPolynomial_mul_X_last_add_one`:
  concrete witnesses and sharpness on `X (Fin.last n) + 1`.

## References

* [S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis: A Systematic Approach to Rigid
  Analytic Geometry*][bosch-guntzer-remmert] (1984), Grundlehren der mathematischen Wissenschaften
  261, §§5.2.1–5.2.2, ISBN 3-540-12546-9.

## Tags

Tate algebra, Weierstrass preparation, Weierstrass polynomial, distinguished series,
nonarchimedean analysis, Berkovich geometry
-/

public section

open Filter
open scoped Topology
open _root_.MvPowerSeries (TateAlgebra)
open _root_.MvPowerSeries.TateAlgebra

namespace PaperLib.MvPowerSeries.TateAlgebra

/-! ### 1. Weierstrass preparation: uniqueness, existence, and perturbation bounds -/

section WeierstrassPreparation

variable {n : ℕ} {F : Type*} [NormedField F] [IsUltrametricDist F]

private lemma norm_sum_lt_of_forall_lt {ι E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] (T : Finset ι) (g : ι → E) {C : ℝ} (hC : 0 < C)
    (hg : ∀ i ∈ T, ‖g i‖ < C) : ‖∑ i ∈ T, g i‖ < C := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty, norm_zero]
    exact hC
  · exact (Finset.Nonempty.norm_sum_le_sup'_norm hne g).trans_lt ((Finset.sup'_lt_iff hne).mpr hg)

private theorem eq_one_of_isWeierstrassPolynomial_mul {s₀ : ℕ}
    {W W' v : TateAlgebra (n + 1) F} (hW : IsWeierstrassPolynomial s₀ W)
    (hW' : IsWeierstrassPolynomial s₀ W') (hWv : W * v = W') : v = 1 := by
  classical
  -- Step 1: assume `z := v - 1 ≠ 0` and pick the maximal slice index `m` attaining `‖z‖`.
  let z : TateAlgebra (n + 1) F := v - 1
  suffices hz0 : z = 0 from sub_eq_zero.mp hz0
  by_contra hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (tendsto_norm_sliceCoeff_atTop z)) ‖z‖ hz_pos
  have hM_lt (j : ℕ) (hj : M ≤ j) : ‖sliceCoeff z j‖ < ‖z‖ := by
    have hMj := hM j hj
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hMj
  let S : Finset ℕ := (Finset.range M).filter fun j ↦ ‖sliceCoeff z j‖ = ‖z‖
  obtain ⟨m₀, hm₀⟩ := exists_norm_sliceCoeff_eq z
  have hS_ne : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr <| by
    by_contra! hge; exact (hM_lt m₀ hge).ne hm₀, hm₀⟩⟩
  let m : ℕ := S.max' hS_ne
  have hm_eq : ‖sliceCoeff z m‖ = ‖z‖ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hm_gt (j : ℕ) (hj : m < j) : ‖sliceCoeff z j‖ < ‖z‖ := by
    refine lt_of_le_of_ne (norm_sliceCoeff_le z j) fun hjeq ↦ hj.not_ge ?_
    refine Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hjeq⟩)
    by_contra! hge
    exact (hM_lt j hge).ne hjeq
  -- Step 2: the `(m + s₀)`-th slice coefficient of `W * z = W' - W` vanishes.
  have hWz_zero : sliceCoeff (W * z) (m + s₀) = 0 := by
    rw [show W * z = W' - W by rw [mul_sub, mul_one, hWv], sliceCoeff_sub]
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0, Nat.zero_add, hW'.1, hW.1, sub_self]
    · rw [hW'.2.2 (m + s₀) (by omega), hW.2.2 (m + s₀) (by omega), sub_self]
  -- Step 3: isolate `i = s₀` and bound every remaining Cauchy-product term strictly below `‖z‖`.
  have hmem : s₀ ∈ Finset.range (m + s₀ + 1) := Finset.mem_range.mpr (by omega)
  rw [sliceCoeff_mul, ← Finset.add_sum_erase _ _ hmem, hW.1, Nat.add_sub_cancel,
    one_mul] at hWz_zero
  have hlt : ‖sliceCoeff z m‖ < ‖z‖ := by
    rw [eq_neg_of_add_eq_zero_left hWz_zero, norm_neg]
    refine norm_sum_lt_of_forall_lt _ _ hz_pos fun i hi ↦ ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with hlt_i | hgt_i
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hW.2.1 i hlt_i) (norm_nonneg _)).trans_lt
        (by simpa only [one_mul] using hm_gt (m + s₀ - i) (by omega))
    · rw [hW.2.2 i hgt_i, zero_mul, norm_zero]
      exact hz_pos
  exact hlt.ne hm_eq

/-- Uniqueness in Weierstrass preparation (over any ultrametric normed field `F`): if `IsUnit h`
and `W`, `W'` are Weierstrass polynomials of degree `s₀` with `f * h = W` and `f * h' = W'`, then
`h = h'` and `W = W'`. -/
theorem eq_and_eq_of_isWeierstrassPolynomial_of_mul_eq {s₀ : ℕ}
    {f h h' W W' : TateAlgebra (n + 1) F} (hh : IsUnit h)
    (hW : IsWeierstrassPolynomial s₀ W) (hW' : IsWeierstrassPolynomial s₀ W')
    (hfW : f * h = W) (hfW' : f * h' = W') : h = h' ∧ W = W' := by
  let u : (TateAlgebra (n + 1) F)ˣ := hh.unit
  have hWv : W * (h' * ↑u⁻¹) = W' := by
    calc W * (h' * ↑u⁻¹) = f * h * (h' * ↑u⁻¹) := by rw [hfW]
      _ = (f * h') * (↑u * ↑u⁻¹) := by rw [IsUnit.unit_spec]; ring
      _ = W' := by rw [hfW', Units.mul_inv, mul_one]
  have hv1 : h' * ↑u⁻¹ = 1 := eq_one_of_isWeierstrassPolynomial_mul hW hW' hWv
  have hh_eq : h = h' := by
    calc h = 1 * ↑u := by rw [one_mul, IsUnit.unit_spec]
      _ = h' * ↑u⁻¹ * ↑u := by rw [hv1]
      _ = h' := by rw [mul_assoc, Units.inv_mul, mul_one]
  exact ⟨hh_eq, hfW.symm.trans (hh_eq ▸ hfW')⟩

private theorem normalized_props {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) :
    let f₁ := castSuccAlgHom (↑hf.1.unit⁻¹ : TateAlgebra n F) * f
    sliceCoeff f₁ s₀ = 1 ∧ ‖f₁‖ = 1 ∧ ‖tailShift (s₀ + 1) f₁‖ < 1 ∧
      ∀ s > s₀, ‖sliceCoeff f₁ s‖ ≤ ‖tailShift (s₀ + 1) f₁‖ := by
  intro f₁
  refine ⟨?_, ?_, ?_, fun s hs ↦ ((norm_tailShift_le_iff (s₀ + 1) f₁ _).mp le_rfl).2 s (by omega)⟩
  · dsimp only [f₁]; rw [sliceCoeff_castSuccAlgHom_mul]; exact Units.inv_mul hf.1.unit
  · dsimp only [f₁]
    rw [norm_mul, norm_castSuccAlgHom, norm_units_inv, IsUnit.unit_spec, hf.2.1,
      inv_mul_cancel₀ hf.norm_pos.ne']
  · obtain ⟨m, hm⟩ := exists_norm_sliceCoeff_eq (tailShift (s₀ + 1) f₁)
    rw [← hm, sliceCoeff_tailShift]; dsimp only [f₁]
    rw [sliceCoeff_castSuccAlgHom_mul, norm_mul, norm_units_inv, IsUnit.unit_spec]
    exact (inv_mul_lt_iff₀ hf.norm_sliceCoeff_pos).mpr
      (by simpa only [mul_one] using hf.2.2 (m + (s₀ + 1)) (by omega))

/-- Over complete `F`, `weierstrassUnitSeries s₀ (castSuccAlgHom (↑hf.1.unit⁻¹) * f)` is a unit. -/
theorem IsDistinguished.isUnit_weierstrassUnitSeries_inv_mul [CompleteSpace F] {s₀ : ℕ}
    {f : TateAlgebra (n + 1) F} (hf : IsDistinguished s₀ f) :
    IsUnit (weierstrassUnitSeries s₀ (castSuccAlgHom (↑hf.1.unit⁻¹ : TateAlgebra n F) * f)) := by
  obtain ⟨hs₀, hnorm, hlt, hle⟩ := normalized_props hf
  exact isUnit_weierstrassUnitSeries hs₀ hnorm.le hlt hle

/-- Given `hf : IsDistinguished s₀ f` over complete `F`, the unique bundled unit
`h ∈ (TateAlgebra (n + 1) F)ˣ` such that `f * h` is a Weierstrass polynomial of degree `s₀`. -/
noncomputable def weierstrassUnit [CompleteSpace F] {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) : (TateAlgebra (n + 1) F)ˣ :=
  Units.map castSuccAlgHom.toRingHom.toMonoidHom hf.1.unit⁻¹ *
    (IsDistinguished.isUnit_weierstrassUnitSeries_inv_mul hf).unit

/-- Explicit coercion formula for `PaperLib.MvPowerSeries.TateAlgebra.weierstrassUnit`. -/
theorem weierstrassUnit_def [CompleteSpace F] {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) : (weierstrassUnit hf : TateAlgebra (n + 1) F) =
      castSuccAlgHom (↑hf.1.unit⁻¹ : TateAlgebra n F) *
        weierstrassUnitSeries s₀ (castSuccAlgHom (↑hf.1.unit⁻¹ : TateAlgebra n F) * f) := by
  rw [weierstrassUnit, Units.val_mul, Units.coe_map, IsUnit.unit_spec]
  rfl

/-- Given `hf : IsDistinguished s₀ f` over complete `F`, the unique Weierstrass polynomial
`W = f * weierstrassUnit hf` of degree `s₀`. -/
noncomputable def weierstrassPolynomial [CompleteSpace F] {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) : TateAlgebra (n + 1) F :=
  f * (weierstrassUnit hf : TateAlgebra (n + 1) F)

/-- Explicit product formula for `PaperLib.MvPowerSeries.TateAlgebra.weierstrassPolynomial`. -/
theorem weierstrassPolynomial_def [CompleteSpace F] {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) :
    weierstrassPolynomial hf = f * (weierstrassUnit hf : TateAlgebra (n + 1) F) := by
  rfl

/-- Factorization identity `f * weierstrassUnit hf = weierstrassPolynomial hf`. -/
theorem mul_weierstrassUnit [CompleteSpace F] {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) :
    f * (weierstrassUnit hf : TateAlgebra (n + 1) F) = weierstrassPolynomial hf := by
  rfl

/-- Evaluating `weierstrassUnit hf` at the origin `0` yields a nonzero element of `F`. -/
theorem eval_weierstrassUnit_zero_ne_zero [CompleteSpace F] {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) : eval (weierstrassUnit hf : TateAlgebra (n + 1) F) 0 ≠ 0 :=
  eval_unit_zero_ne_zero (weierstrassUnit hf).isUnit

/-- The series `weierstrassPolynomial hf` is a Weierstrass polynomial of degree `s₀`. -/
theorem isWeierstrassPolynomial_weierstrassPolynomial [CompleteSpace F] {s₀ : ℕ}
    {f : TateAlgebra (n + 1) F} (hf : IsDistinguished s₀ f) :
    IsWeierstrassPolynomial s₀ (weierstrassPolynomial hf) := by
  obtain ⟨hs₀, hnorm₁, hlt, hle⟩ := normalized_props hf
  let f₁ := castSuccAlgHom (↑hf.1.unit⁻¹ : TateAlgebra n F) * f
  have heq : weierstrassPolynomial hf = f₁ * weierstrassUnitSeries s₀ f₁ := by
    rw [weierstrassPolynomial_def, weierstrassUnit_def]; dsimp only [f₁]; ring
  have htail : tailShift s₀ (weierstrassPolynomial hf) = 1 := by
    rw [heq]; exact tailShift_mul_weierstrassUnitSeries hs₀ hnorm₁.le hlt hle
  obtain ⟨h₀, hgt⟩ := (tailShift_eq_one_iff s₀ (weierstrassPolynomial hf)).mp htail
  have hnorm : ‖weierstrassPolynomial hf‖ = 1 := by
    rw [heq, norm_mul, hnorm₁, norm_weierstrassUnitSeries hs₀ hnorm₁.le hlt hle, mul_one]
  exact ⟨h₀, fun i _ ↦ (norm_sliceCoeff_le _ i).trans hnorm.le, hgt⟩

/-- Combined specification for `(weierstrassUnit hf, weierstrassPolynomial hf)`. -/
theorem weierstrassPolynomial_spec [CompleteSpace F] {s₀ : ℕ} {f : TateAlgebra (n + 1) F}
    (hf : IsDistinguished s₀ f) :
    IsUnit (weierstrassUnit hf : TateAlgebra (n + 1) F) ∧
      eval (weierstrassUnit hf : TateAlgebra (n + 1) F) 0 ≠ 0 ∧
      IsWeierstrassPolynomial s₀ (weierstrassPolynomial hf) ∧
      f * (weierstrassUnit hf : TateAlgebra (n + 1) F) = weierstrassPolynomial hf :=
  ⟨(weierstrassUnit hf).isUnit, eval_weierstrassUnit_zero_ne_zero hf,
    isWeierstrassPolynomial_weierstrassPolynomial hf, mul_weierstrassUnit hf⟩

/-- **Weierstrass Preparation Theorem** (bundled `Units` form): over complete `F`, every
`f ∈ TateAlgebra (n + 1) F` distinguished of order `s₀` admits a unique pair `(h, W)` with
`IsWeierstrassPolynomial s₀ W`, `f * h = W`, and `eval h 0 ≠ 0`. -/
theorem existsUnique_units_weierstrassPolynomial [CompleteSpace F] {s₀ : ℕ}
    {f : TateAlgebra (n + 1) F} (hf : IsDistinguished s₀ f) :
    ∃! p : (TateAlgebra (n + 1) F)ˣ × TateAlgebra (n + 1) F,
      IsWeierstrassPolynomial s₀ p.2 ∧ f * (p.1 : TateAlgebra (n + 1) F) = p.2 ∧
        eval (p.1 : TateAlgebra (n + 1) F) 0 ≠ 0 := by
  refine ⟨(weierstrassUnit hf, weierstrassPolynomial hf),
    ⟨isWeierstrassPolynomial_weierstrassPolynomial hf, mul_weierstrassUnit hf,
      eval_weierstrassUnit_zero_ne_zero hf⟩,
    fun p ⟨hpW, hpf, _⟩ ↦ ?_⟩
  obtain ⟨hh, hW⟩ := eq_and_eq_of_isWeierstrassPolynomial_of_mul_eq p.1.isUnit hpW
    (isWeierstrassPolynomial_weierstrassPolynomial hf) hpf (mul_weierstrassUnit hf)
  exact Prod.ext (Units.ext hh) hW

/-- **Weierstrass Preparation Theorem** (unbundled `IsUnit` form): over complete `F`, every
`f ∈ TateAlgebra (n + 1) F` distinguished of order `s₀` admits a unique pair `(h, W)` with
`IsUnit h`, `eval h 0 ≠ 0`, `IsWeierstrassPolynomial s₀ W`, and `f * h = W`. -/
theorem existsUnique_isUnit_weierstrassPolynomial [CompleteSpace F] {s₀ : ℕ}
    {f : TateAlgebra (n + 1) F} (hf : IsDistinguished s₀ f) :
    ∃! p : TateAlgebra (n + 1) F × TateAlgebra (n + 1) F,
      IsUnit p.1 ∧ eval p.1 0 ≠ 0 ∧ IsWeierstrassPolynomial s₀ p.2 ∧ f * p.1 = p.2 := by
  refine ⟨(weierstrassUnit hf, weierstrassPolynomial hf), weierstrassPolynomial_spec hf,
    fun p ⟨hpu, _, hpW, hpf⟩ ↦ ?_⟩
  obtain ⟨hh, hW⟩ := eq_and_eq_of_isWeierstrassPolynomial_of_mul_eq hpu hpW
    (isWeierstrassPolynomial_weierstrassPolynomial hf) hpf (mul_weierstrassUnit hf)
  exact Prod.ext hh hW

/-- Every Weierstrass polynomial `W` of degree `s₀` expands in powers of `X (Fin.last n)`. -/
theorem IsWeierstrassPolynomial.eq_X_last_pow_add_sum {s₀ : ℕ} {W : TateAlgebra (n + 1) F}
    (hW : IsWeierstrassPolynomial s₀ W) : W = X (Fin.last n) ^ s₀ +
      ∑ i ∈ Finset.range s₀, castSuccAlgHom (sliceCoeff W i) * X (Fin.last n) ^ i := by
  rw [ext_sliceCoeff]
  intro s
  rw [sliceCoeff_add, sliceCoeff_X_last_pow, sliceCoeff_sum]
  simp_rw [sliceCoeff_castSuccAlgHom_mul_X_last_pow]
  rw [Finset.sum_ite_eq]
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · simp [hlt.ne, Finset.mem_range.mpr hlt]
  · simp [hW.1]
  · simp [hgt.ne', hW.2.2 s hgt]

/-- Explicit coordinate-power expansion of `weierstrassPolynomial hf`. -/
theorem weierstrassPolynomial_eq_X_last_pow_add_sum [CompleteSpace F] {s₀ : ℕ}
    {f : TateAlgebra (n + 1) F} (hf : IsDistinguished s₀ f) :
    weierstrassPolynomial hf = X (Fin.last n) ^ s₀ +
      ∑ i ∈ Finset.range s₀,
        castSuccAlgHom (sliceCoeff (weierstrassPolynomial hf) i) * X (Fin.last n) ^ i :=
  IsWeierstrassPolynomial.eq_X_last_pow_add_sum
    (isWeierstrassPolynomial_weierstrassPolynomial hf)

/-- Explicit coefficient-tuple form of Weierstrass preparation: unique `(h, r)` with `‖r i‖ ≤ 1`,
`f * h = X (Fin.last n) ^ s₀ + ∑ i : Fin s₀, castSuccAlgHom (r i) * X (Fin.last n) ^ (i : ℕ)`,
and `eval h 0 ≠ 0`. -/
theorem existsUnique_weierstrass_expansion [CompleteSpace F] {s₀ : ℕ}
    {f : TateAlgebra (n + 1) F} (hf : IsDistinguished s₀ f) :
    ∃! p : (TateAlgebra (n + 1) F)ˣ × (Fin s₀ → TateAlgebra n F),
      (∀ i : Fin s₀, ‖p.2 i‖ ≤ 1) ∧
      f * (p.1 : TateAlgebra (n + 1) F) = X (Fin.last n) ^ s₀ +
        ∑ i : Fin s₀, castSuccAlgHom (p.2 i) * X (Fin.last n) ^ (i : ℕ) ∧
      eval (p.1 : TateAlgebra (n + 1) F) 0 ≠ 0 := by
  let r₀ : Fin s₀ → TateAlgebra n F := fun i ↦ sliceCoeff (weierstrassPolynomial hf) i.1
  have hW₀ := isWeierstrassPolynomial_weierstrassPolynomial hf
  have hexp₀ : f * (weierstrassUnit hf : TateAlgebra (n + 1) F) =
      X (Fin.last n) ^ s₀ + ∑ i : Fin s₀, castSuccAlgHom (r₀ i) * X (Fin.last n) ^ (i : ℕ) := by
    rw [mul_weierstrassUnit, weierstrassPolynomial_eq_X_last_pow_add_sum hf,
      ← Fin.sum_univ_eq_sum_range]
  refine ⟨(weierstrassUnit hf, r₀),
    ⟨fun i ↦ hW₀.2.1 i.1 i.2, hexp₀, eval_weierstrassUnit_zero_ne_zero hf⟩,
    fun p ⟨hple, hpeq, _⟩ ↦ ?_⟩
  let W' : TateAlgebra (n + 1) F :=
    X (Fin.last n) ^ s₀ + ∑ i : Fin s₀, castSuccAlgHom (p.2 i) * X (Fin.last n) ^ (i : ℕ)
  have hslice (s : ℕ) : sliceCoeff W' s =
      (if s = s₀ then 1 else 0) + ∑ i : Fin s₀, if s = i.1 then p.2 i else 0 := by
    dsimp only [W']; rw [sliceCoeff_add, sliceCoeff_X_last_pow, sliceCoeff_sum]
    simp_rw [sliceCoeff_castSuccAlgHom_mul_X_last_pow]
  have hslice_lt (i : Fin s₀) : sliceCoeff W' i.1 = p.2 i := by
    rw [hslice i.1]
    have hcongr : (∑ j : Fin s₀, if i.1 = j.1 then p.2 j else 0) =
        ∑ j : Fin s₀, if i = j then p.2 j else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.ext_iff]
    simp [hcongr, Finset.sum_ite_eq Finset.univ i (fun j ↦ p.2 j), i.2.ne]
  have hW' : IsWeierstrassPolynomial s₀ W' := by
    refine ⟨?_, fun s hs ↦ by simpa only [hslice_lt ⟨s, hs⟩] using hple ⟨s, hs⟩, fun s hs ↦ ?_⟩
    · rw [hslice s₀,
        Finset.sum_eq_zero (fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h j.2.ne'),
        add_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [hslice s,
        Finset.sum_eq_zero (fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (j.2.trans hs).ne'),
        add_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hs.ne']
  obtain ⟨hh, hWW⟩ := eq_and_eq_of_isWeierstrassPolynomial_of_mul_eq p.1.isUnit hW' hW₀ hpeq
    (mul_weierstrassUnit hf)
  exact Prod.ext (Units.ext hh) (funext fun i ↦ by rw [← hslice_lt i, hWW])

/-- Quantitative perturbation form of Weierstrass preparation under `r < ‖sliceCoeff f s₀‖` and
`‖sliceCoeff f s‖ ≤ r` for all `s > s₀`. -/
theorem exists_unit_mul_polyToTate_of_norm_sliceCoeff_le [CompleteSpace F] {s₀ : ℕ}
    {f : TateAlgebra (n + 1) F} (hf : IsDistinguished s₀ f) {r : ℝ}
    (hr_lt : r < ‖sliceCoeff f s₀‖) (hr : ∀ s > s₀, ‖sliceCoeff f s‖ ≤ r) :
    ∃ (u : (TateAlgebra (n + 1) F)ˣ) (Q : Polynomial (TateAlgebra n F)),
      Q.IsMonicOfDegree s₀ ∧
      castSuccAlgHom (↑hf.1.unit⁻¹ : TateAlgebra n F) * f =
        (u : TateAlgebra (n + 1) F) * polyToTate Q ∧
      f = castSuccAlgHom (sliceCoeff f s₀) * (u : TateAlgebra (n + 1) F) * polyToTate Q ∧
      IsWeierstrassPolynomial s₀ (polyToTate Q) ∧
      ‖(u : TateAlgebra (n + 1) F) - 1‖ ≤ r / ‖sliceCoeff f s₀‖ ∧
      ‖(u : TateAlgebra (n + 1) F)‖ = 1 := by
  -- Step 1: normalize `f` by `f_{s₀}⁻¹` and bound higher slices by `c' = r / ‖f_{s₀}‖ < 1`.
  obtain ⟨hs₀, hnorm₁, _, _⟩ := normalized_props hf
  let f₁ := castSuccAlgHom (↑hf.1.unit⁻¹ : TateAlgebra n F) * f
  let c' : ℝ := r / ‖sliceCoeff f s₀‖
  have hc'_lt : c' < 1 := (div_lt_one hf.norm_sliceCoeff_pos).mpr hr_lt
  have hc' (s : ℕ) (hs : s > s₀) : ‖sliceCoeff f₁ s‖ ≤ c' := by
    dsimp only [f₁]
    rw [sliceCoeff_castSuccAlgHom_mul, norm_mul, norm_units_inv, IsUnit.unit_spec, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hr s hs) hf.norm_sliceCoeff_pos.le
  -- Step 2: form the unit `u = h₁⁻¹` and monic degree-`s₀` Weierstrass polynomial `Q`.
  have hu₁ := isUnit_weierstrassUnitSeries hs₀ hnorm₁.le hc'_lt hc'
  let u : (TateAlgebra (n + 1) F)ˣ := hu₁.unit⁻¹
  let W : TateAlgebra (n + 1) F := f₁ * weierstrassUnitSeries s₀ f₁
  obtain ⟨hW₀, hWgt⟩ :=
    (tailShift_eq_one_iff s₀ W).mp (tailShift_mul_weierstrassUnitSeries hs₀ hnorm₁.le hc'_lt hc')
  have hW_norm : ‖W‖ = 1 := by
    dsimp only [W]; rw [norm_mul, hnorm₁, norm_weierstrassUnitSeries hs₀ hnorm₁.le hc'_lt hc',
      mul_one]
  have hW : IsWeierstrassPolynomial s₀ W :=
    ⟨hW₀, fun i _ ↦ (norm_sliceCoeff_le W i).trans hW_norm.le, hWgt⟩
  obtain ⟨Q, hQmon, _, hQPT⟩ := isWeierstrassPolynomial_iff_exists_polyToTate.mp hW
  -- Step 3: verify the factorization identities and quantitative norm bounds on `u`.
  have hu_norm : ‖(u : TateAlgebra (n + 1) F)‖ = 1 := by
    dsimp only [u]; rw [norm_units_inv, IsUnit.unit_spec,
      norm_weierstrassUnitSeries hs₀ hnorm₁.le hc'_lt hc', inv_one]
  have humul : (u : TateAlgebra (n + 1) F) * weierstrassUnitSeries s₀ f₁ = 1 :=
    (congrArg ((u : TateAlgebra (n + 1) F) * ·) (IsUnit.unit_spec hu₁).symm).trans
      (Units.inv_mul hu₁.unit)
  have hf₁_eq : f₁ = (u : TateAlgebra (n + 1) F) * polyToTate Q := by
    rw [hQPT]; dsimp only [W]
    rw [← mul_assoc, mul_comm (u : TateAlgebra (n + 1) F) f₁, mul_assoc, humul, mul_one]
  have hf_eq :
      f = castSuccAlgHom (sliceCoeff f s₀) * (u : TateAlgebra (n + 1) F) * polyToTate Q := by
    rw [mul_assoc, ← hf₁_eq]; dsimp only [f₁]; rw [← mul_assoc, ← map_mul]
    have hinv : sliceCoeff f s₀ * (↑hf.1.unit⁻¹ : TateAlgebra n F) = 1 :=
      (congrArg (· * _) (IsUnit.unit_spec hf.1).symm).trans (Units.mul_inv hf.1.unit)
    rw [hinv, map_one, one_mul]
  have hu_sub : ‖(u : TateAlgebra (n + 1) F) - 1‖ ≤ c' := by
    rw [show (u : TateAlgebra (n + 1) F) - 1 =
      -(u : TateAlgebra (n + 1) F) * (weierstrassUnitSeries s₀ f₁ - 1) by
        rw [neg_mul, mul_sub, mul_one, humul, neg_sub], norm_mul, norm_neg, hu_norm, one_mul]
    exact norm_weierstrassUnitSeries_sub_one_le hs₀ hnorm₁.le hc'_lt hc'
  have hWQ : IsWeierstrassPolynomial s₀ (polyToTate Q) := by rwa [hQPT]
  exact ⟨u, Q, hQmon, hf₁_eq, hf_eq, hWQ, hu_sub, hu_norm⟩

end WeierstrassPreparation

/-! ### 2. Positive-order and strict Weierstrass preparation -/

section StrictWeierstrassPreparation

variable {n : ℕ} {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- Positive-order Weierstrass preparation (bundled `Units` form). -/
theorem IsDistinguishedPos.existsUnique_units_weierstrassPolynomial [CompleteSpace F] {s₀ : ℕ}
    {f : TateAlgebra (n + 1) F} (hf : IsDistinguishedPos s₀ f) :
    ∃! p : (TateAlgebra (n + 1) F)ˣ × TateAlgebra (n + 1) F,
      IsWeierstrassPolynomial s₀ p.2 ∧ f * (p.1 : TateAlgebra (n + 1) F) = p.2 ∧
        eval (p.1 : TateAlgebra (n + 1) F) 0 ≠ 0 :=
  PaperLib.MvPowerSeries.TateAlgebra.existsUnique_units_weierstrassPolynomial hf.2

/-- Positive-order Weierstrass preparation (unbundled `IsUnit` form). -/
theorem IsDistinguishedPos.existsUnique_isUnit_weierstrassPolynomial [CompleteSpace F] {s₀ : ℕ}
    {f : TateAlgebra (n + 1) F} (hf : IsDistinguishedPos s₀ f) :
    ∃! p : TateAlgebra (n + 1) F × TateAlgebra (n + 1) F,
      IsUnit p.1 ∧ eval p.1 0 ≠ 0 ∧ IsWeierstrassPolynomial s₀ p.2 ∧ f * p.1 = p.2 :=
  PaperLib.MvPowerSeries.TateAlgebra.existsUnique_isUnit_weierstrassPolynomial hf.2

/-- **Strict Weierstrass Preparation**: if `hf : IsDistinguished s₀ f` over complete `F` and
`‖sliceCoeff f i‖ < ‖sliceCoeff f s₀‖` for `i < s₀`, `weierstrassPolynomial hf` is strict. -/
theorem isStrictWeierstrassPolynomial_weierstrassPolynomial [CompleteSpace F] {s₀ : ℕ}
    {f : TateAlgebra (n + 1) F} (hf : IsDistinguished s₀ f)
    (hlow : ∀ i < s₀, ‖sliceCoeff f i‖ < ‖sliceCoeff f s₀‖) :
    IsStrictWeierstrassPolynomial s₀ (weierstrassPolynomial hf) := by
  rw [isStrictWeierstrassPolynomial_iff_isWeierstrassPolynomial_and]
  refine ⟨isWeierstrassPolynomial_weierstrassPolynomial hf, fun i hi ↦ ?_⟩
  obtain ⟨hs₀, hnorm₁, hc₀_lt, hle⟩ := normalized_props hf
  let f₁ := castSuccAlgHom (↑hf.1.unit⁻¹ : TateAlgebra n F) * f
  let h₁ := weierstrassUnitSeries s₀ f₁
  have hdecomp : weierstrassPolynomial hf = f₁ * (h₁ - 1) + f₁ := by
    rw [weierstrassPolynomial_def, weierstrassUnit_def]; dsimp only [f₁, h₁]; ring
  rw [hdecomp, sliceCoeff_add]
  refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · calc ‖sliceCoeff (f₁ * (h₁ - 1)) i‖ ≤ ‖f₁ * (h₁ - 1)‖ := norm_sliceCoeff_le _ i
      _ = ‖h₁ - 1‖ := by rw [norm_mul, hnorm₁, one_mul]
      _ ≤ ‖tailShift (s₀ + 1) f₁‖ := norm_weierstrassUnitSeries_sub_one_le hs₀ hnorm₁.le hc₀_lt hle
      _ < 1 := hc₀_lt
  · dsimp only [f₁]; rw [sliceCoeff_castSuccAlgHom_mul, norm_mul, norm_units_inv, IsUnit.unit_spec]
    exact (inv_mul_lt_iff₀ hf.norm_sliceCoeff_pos).mpr (by simpa only [mul_one] using hlow i hi)

/-- Strict Weierstrass preparation for any Weierstrass factorization `f * h = W` of `f`. -/
theorem IsDistinguished.isStrictWeierstrassPolynomial_of_mul_eq [CompleteSpace F] {s₀ : ℕ}
    {f h W : TateAlgebra (n + 1) F} (hf : IsDistinguished s₀ f)
    (hlow : ∀ i < s₀, ‖sliceCoeff f i‖ < ‖sliceCoeff f s₀‖) (hh : IsUnit h)
    (hW : IsWeierstrassPolynomial s₀ W) (hfW : f * h = W) :
    IsStrictWeierstrassPolynomial s₀ W := by
  obtain ⟨_, rfl⟩ := eq_and_eq_of_isWeierstrassPolynomial_of_mul_eq hh hW
    (isWeierstrassPolynomial_weierstrassPolynomial hf) hfW (mul_weierstrassUnit hf)
  exact isStrictWeierstrassPolynomial_weierstrassPolynomial hf hlow

/-- Positive-order strict Weierstrass preparation for any Weierstrass factorization `f * h = W`. -/
theorem IsDistinguishedPos.isStrictWeierstrassPolynomial_of_mul_eq [CompleteSpace F] {s₀ : ℕ}
    {f h W : TateAlgebra (n + 1) F} (hf : IsDistinguishedPos s₀ f)
    (hlow : ∀ i < s₀, ‖sliceCoeff f i‖ < ‖sliceCoeff f s₀‖) (hh : IsUnit h)
    (hW : IsWeierstrassPolynomial s₀ W) (hfW : f * h = W) :
    IsStrictWeierstrassPolynomial s₀ W :=
  IsDistinguished.isStrictWeierstrassPolynomial_of_mul_eq hf.2 hlow hh hW hfW

end StrictWeierstrassPreparation

/-! ### 3. Concrete distinguished witnesses and obstruction to strict preparation -/

section ConcreteWitnesses

variable {n : ℕ} {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- The zero series `0 ∈ TateAlgebra (n + 1) F` is not distinguished of any order `s₀`. -/
theorem not_isDistinguished_zero (s₀ : ℕ) :
    ¬ IsDistinguished s₀ (0 : TateAlgebra (n + 1) F) := fun h ↦ h.ne_zero rfl

/-- The zero series `0 ∈ TateAlgebra (n + 1) F` is not a Weierstrass polynomial of any degree. -/
theorem not_isWeierstrassPolynomial_zero (s₀ : ℕ) :
    ¬ IsWeierstrassPolynomial s₀ (0 : TateAlgebra (n + 1) F) := fun h ↦ h.ne_zero rfl

/-- The zero series `0 ∈ TateAlgebra (n + 1) F` is not a strict Weierstrass polynomial. -/
theorem not_isStrictWeierstrassPolynomial_zero (s₀ : ℕ) :
    ¬ IsStrictWeierstrassPolynomial s₀ (0 : TateAlgebra (n + 1) F) :=
  fun h ↦ not_isWeierstrassPolynomial_zero s₀ h.isWeierstrassPolynomial

/-- `X (Fin.last n) ^ s₀` is a strict Weierstrass polynomial of degree `s₀`. -/
theorem isStrictWeierstrassPolynomial_X_last_pow (s₀ : ℕ) :
    IsStrictWeierstrassPolynomial s₀ ((X (Fin.last n) : TateAlgebra (n + 1) F) ^ s₀) := by
  refine ⟨by simp, fun i hi ↦ ?_, fun s hs ↦ by simp [hs.ne']⟩
  rw [sliceCoeff_X_last_pow]
  simp [hi.ne]

/-- `X (Fin.last n) ^ s₀ ∈ TateAlgebra (n + 1) F` is a Weierstrass polynomial of degree `s₀`. -/
theorem isWeierstrassPolynomial_X_last_pow (s₀ : ℕ) :
    IsWeierstrassPolynomial s₀ ((X (Fin.last n) : TateAlgebra (n + 1) F) ^ s₀) :=
  (isStrictWeierstrassPolynomial_X_last_pow s₀).isWeierstrassPolynomial

/-- `X (Fin.last n) ^ s₀ ∈ TateAlgebra (n + 1) F` is distinguished of order `s₀`. -/
theorem isDistinguished_X_last_pow (s₀ : ℕ) :
    IsDistinguished s₀ ((X (Fin.last n) : TateAlgebra (n + 1) F) ^ s₀) :=
  (isWeierstrassPolynomial_X_last_pow s₀).isDistinguished

/-- The constant series `1 ∈ TateAlgebra (n + 1) F` is strict Weierstrass of degree `0`. -/
theorem isStrictWeierstrassPolynomial_one :
    IsStrictWeierstrassPolynomial 0 (1 : TateAlgebra (n + 1) F) := by
  simpa only [pow_zero] using isStrictWeierstrassPolynomial_X_last_pow (n := n) (F := F) 0

/-- The constant series `1 ∈ TateAlgebra (n + 1) F` is a Weierstrass polynomial of degree `0`. -/
theorem isWeierstrassPolynomial_one : IsWeierstrassPolynomial 0 (1 : TateAlgebra (n + 1) F) :=
  isStrictWeierstrassPolynomial_one.isWeierstrassPolynomial

/-- The constant series `1 ∈ TateAlgebra (n + 1) F` is distinguished of order `0`. -/
theorem isDistinguished_one : IsDistinguished 0 (1 : TateAlgebra (n + 1) F) :=
  isWeierstrassPolynomial_one.isDistinguished

/-- The constant series `1 ∈ TateAlgebra (n + 1) F` is not distinguished of positive order `s₀`. -/
theorem not_isDistinguishedPos_one (s₀ : ℕ) :
    ¬ IsDistinguishedPos s₀ (1 : TateAlgebra (n + 1) F) := by
  rintro ⟨hs₀, hd⟩; have := hd.eq_of_isDistinguished isDistinguished_one; omega

/-- The last coordinate variable `X (Fin.last n)` is distinguished of positive order `1`. -/
theorem isDistinguishedPos_X_last : IsDistinguishedPos 1 (X (Fin.last n) : TateAlgebra (n + 1) F) :=
  ⟨le_rfl, by simpa only [pow_one] using isDistinguished_X_last_pow (n := n) (F := F) 1⟩

/-- The linear polynomial `X (Fin.last n) + 1` is a Weierstrass polynomial of degree `1`. -/
theorem isWeierstrassPolynomial_X_last_add_one :
    IsWeierstrassPolynomial 1 ((X (Fin.last n) : TateAlgebra (n + 1) F) + 1) := by
  refine ⟨by simp, fun i hi ↦ ?_, fun s hs ↦ ?_⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; simp
  · have hs1 : s ≠ 1 := hs.ne'; have hs0 : s ≠ 0 := by omega
    simp [hs1, hs0]

/-- The linear polynomial `X (Fin.last n) + 1` is distinguished of positive order `1`. -/
theorem isDistinguishedPos_X_last_add_one :
    IsDistinguishedPos 1 ((X (Fin.last n) : TateAlgebra (n + 1) F) + 1) :=
  ⟨le_rfl, isWeierstrassPolynomial_X_last_add_one.isDistinguished⟩

/-- `X (Fin.last n) + 1` is not a strict Weierstrass polynomial of degree `1`. -/
theorem not_isStrictWeierstrassPolynomial_X_last_add_one :
    ¬ IsStrictWeierstrassPolynomial 1 ((X (Fin.last n) : TateAlgebra (n + 1) F) + 1) := by
  intro h; have hlt := h.2.1 0 zero_lt_one
  have hs0 : sliceCoeff ((X (Fin.last n) : TateAlgebra (n + 1) F) + 1) 0 = 1 := by simp
  rw [hs0, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- For any `h, W ∈ TateAlgebra (n + 1) F`, if `W` is a strict Weierstrass polynomial of degree
`1`, then `(X (Fin.last n) + 1) * h ≠ W`. -/
theorem mul_X_last_add_one_ne_of_isStrictWeierstrassPolynomial
    {h W : TateAlgebra (n + 1) F} (hW : IsStrictWeierstrassPolynomial 1 W) :
    (X (Fin.last n) + 1) * h ≠ W := by
  intro heq
  have hslice (s : ℕ) :
      sliceCoeff W s = (if 1 ≤ s then sliceCoeff h (s - 1) else 0) + sliceCoeff h s := by
    rw [← heq, add_mul, one_mul, sliceCoeff_add, ← pow_one (X (Fin.last n)),
      sliceCoeff_X_last_pow_mul]
  have hh0_lt : ‖sliceCoeff h 0‖ < 1 := by
    have h0 : sliceCoeff W 0 = sliceCoeff h 0 := by simpa using hslice 0
    simpa only [h0] using hW.2.1 0 zero_lt_one
  have hh01 : sliceCoeff h 0 + sliceCoeff h 1 = 1 := by simpa [hW.1] using (hslice 1).symm
  have hnorm_const (m : ℕ) : ‖sliceCoeff h (m + 1)‖ = ‖sliceCoeff h 1‖ := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm2 := hslice (m + 2); rw [hW.2.2 (m + 2) (by omega)] at hm2
      simp only [show 1 ≤ m + 2 by omega, ↓reduceIte] at hm2
      rw [eq_neg_of_add_eq_zero_right hm2.symm, norm_neg]; exact ih
  have htend : Tendsto (fun _ : ℕ ↦ ‖sliceCoeff h 1‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hnorm_const] using
      (tendsto_norm_sliceCoeff_atTop h).comp (tendsto_add_atTop_nat 1)
  have hh1_zero : sliceCoeff h 1 = 0 :=
    norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htend)
  rw [hh1_zero, add_zero] at hh01; rw [hh01, norm_one] at hh0_lt
  exact lt_irrefl 1 hh0_lt

/-- Sharpness of the strict lower-degree bound: there do not exist any elements
`h, W ∈ TateAlgebra (n + 1) F` with `IsStrictWeierstrassPolynomial 1 W` and
`(X (Fin.last n) + 1) * h = W`. -/
theorem not_exists_isStrictWeierstrassPolynomial_mul_X_last_add_one :
    ¬ ∃ h W : TateAlgebra (n + 1) F,
        IsStrictWeierstrassPolynomial 1 W ∧ (X (Fin.last n) + 1) * h = W := by
  rintro ⟨h, W, hW, heq⟩
  exact mul_X_last_add_one_ne_of_isStrictWeierstrassPolynomial hW heq

end ConcreteWitnesses

end PaperLib.MvPowerSeries.TateAlgebra
