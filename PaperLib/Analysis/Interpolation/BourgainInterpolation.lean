module

public import PaperLib.MeasureTheory.Function.LorentzSpace

import PaperLib.MeasureTheory.Function.LorentzDecomposition

/-!
# Geometric Weak-`L^p` Summation and Bourgain's Restricted Weak-Type Interpolation Trick

On an arbitrary measure space `(β, ν)`, weak-`L^p` Lorentz spaces `L^{p,∞}(ν)` (`0 < p < ∞`) fail
the triangle inequality at `p ≤ 1`, yet geometric decay absorbs the quasi-triangle loss and pairs of
opposing geometric weak-type bounds interpolate cleanly at the Riesz–Thorin exponent:

1. **Geometric weak-`L^p` series summation** (`MeasureTheory.geomWeakLpSumConst`,
   `MeasureTheory.meas_tsum_gt_le_of_geom_decay`,
   `MeasureTheory.eLorentzNorm_tsum_le_of_geom_decay`,
   `MeasureTheory.eLorentzNorm_sum_range_le_of_geom_growth`): if `0 < p < ∞`, `0 < c`, and
   `eLorentzNorm (f ℓ) p ∞ ν ≤ 2 ^ (-ℓ * c) * A` for every `ℓ : ℕ`, allocating threshold weights
   `(1 - 2 ^ (-c / 2)) * 2 ^ (-ℓ * c / 2)` bounds `eLorentzNorm (fun x ↦ ∑' ℓ, f ℓ x) p ∞ ν` by
   `geomWeakLpSumConst p c * A`, and reversing the index bounds finite prefixes under `2 ^ (j * a)`
   growth.
2. **Bourgain's restricted weak-type interpolation trick** (`MeasureTheory.bourgainConst`,
   `MeasureTheory.bourgainInterpolation_eLorentzNorm_tsum`,
   `MeasureTheory.bourgainInterpolation_one_two`,
   `MeasureTheory.eLorentzNorm_tsum_le_of_weak11_and_L2`): if `g : ℕ → β → ℝ≥0∞` satisfies
   `eLorentzNorm (g j) q₀ ∞ ν ≤ 2 ^ (j * a₀) * A₀` and
   `eLorentzNorm (g j) q₁ ∞ ν ≤ 2 ^ (-j * a₁) * A₁` (`0 < q₀, q₁ < ∞`, `0 < a₀, a₁`), splitting
   each superlevel set at the altitude-dependent scale `N = ⌈t*⌉₊` bounds
   `eLorentzNorm (fun x ↦ ∑' j, g j x) q ∞ ν ≤ bourgainConst q₀ q₁ a₀ a₁ * A₀ ^ (1 - θ) * A₁ ^ θ`
   where `θ = a₀ / (a₀ + a₁)` and `1 / q = (1 - θ) / q₀ + θ / q₁`, with direct specializations to
   weak-`(1, 1)` + strong-`L^2` bounds and dimensional `d / (d - 1)` maximal scaling (`2 < d`).
3. **Witnesses and sharpness** (`MeasureTheory.exists_geom_decay_and_bourgain_witness`,
   `MeasureTheory.eLorentzNorm_tsum_const_indicator_eq_top`,
   `MeasureTheory.exists_const_weakLp_bound_tsum_eq_top`): concrete dyadic shell indicators on
   `(ℝ, volume)` witnessing simultaneous non-vacuity alongside divergence at `c = 0`.

## Main declarations

* `MeasureTheory.geomWeakLpSumConst`, `MeasureTheory.geomWeakLpSumConst_pos`,
  `MeasureTheory.meas_tsum_gt_le_of_geom_decay`,
  `MeasureTheory.eLorentzNorm_tsum_le_of_geom_decay`,
  `MeasureTheory.eLorentzNorm_sum_range_le_of_geom_growth`.
* `MeasureTheory.bourgainConst`, `MeasureTheory.bourgainConst_pos`,
  `MeasureTheory.bourgainInterpolation_eLorentzNorm_tsum`,
  `MeasureTheory.eLorentzNorm_top_right_le_eLpNorm`,
  `MeasureTheory.bourgainInterpolation_one_two`,
  `MeasureTheory.eLorentzNorm_tsum_le_of_weak11_and_L2`.
* `MeasureTheory.exists_geom_decay_and_bourgain_witness`,
  `MeasureTheory.eLorentzNorm_tsum_const_indicator_eq_top`,
  `MeasureTheory.exists_const_weakLp_bound_tsum_eq_top`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Geometric Weak-`L^p` Summation -/

section GeomWeakLp

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- Explicit positive constant `(1 - 2 ^ (-c / 2))⁻¹ * ((1 - 2 ^ (-(c / 2) * p))⁻¹) ^ p⁻¹`
governing weak-`L^p` series summation under geometric decay `2 ^ (-ℓ * c)` (`0 < p < ∞`, `0 < c`).
-/
def geomWeakLpSumConst (p : ℝ≥0∞) (c : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ (-(c / 2)))⁻¹ * ((1 - (2 : ℝ) ^ (-(c / 2) * p.toReal))⁻¹) ^ (p.toReal)⁻¹

/-- Definitional unfolding of `MeasureTheory.geomWeakLpSumConst`. -/
theorem geomWeakLpSumConst_def (p : ℝ≥0∞) (c : ℝ) :
    geomWeakLpSumConst p c =
      (1 - (2 : ℝ) ^ (-(c / 2)))⁻¹ * ((1 - (2 : ℝ) ^ (-(c / 2) * p.toReal))⁻¹) ^ (p.toReal)⁻¹ :=
  (rfl)

private lemma one_sub_two_rpow_neg_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - (2 : ℝ) ^ (-u) :=
  sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hu))

/-- `geomWeakLpSumConst p c` is strictly positive for `0 < p < ∞` and `0 < c`. -/
theorem geomWeakLpSumConst_pos {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {c : ℝ} (hc : 0 < c) :
    0 < geomWeakLpSumConst p c := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have h1 : 0 < 1 - (2 : ℝ) ^ (-(c / 2)) := one_sub_two_rpow_neg_pos (half_pos hc)
  have h2 : 0 < 1 - (2 : ℝ) ^ (-(c / 2 * p.toReal)) :=
    one_sub_two_rpow_neg_pos (mul_pos (half_pos hc) hp)
  rw [geomWeakLpSumConst_def, show -(c / 2) * p.toReal = -(c / 2 * p.toReal) by ring]
  positivity

/-- Power identity for `geomWeakLpSumConst p c` raised to `p.toReal` (`0 < p < ∞`, `0 < c`). -/
theorem geomWeakLpSumConst_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {c : ℝ} (hc : 0 < c) :
    geomWeakLpSumConst p c ^ p.toReal =
      (1 - (2 : ℝ) ^ (-(c / 2)))⁻¹ ^ p.toReal * (1 - (2 : ℝ) ^ (-(c / 2) * p.toReal))⁻¹ := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have h1 : 0 < 1 - (2 : ℝ) ^ (-(c / 2)) := one_sub_two_rpow_neg_pos (half_pos hc)
  have h2 : 0 < 1 - (2 : ℝ) ^ (-(c / 2) * p.toReal) := by
    rw [show -(c / 2) * p.toReal = -(c / 2 * p.toReal) by ring]
    exact one_sub_two_rpow_neg_pos (mul_pos (half_pos hc) hp)
  rw [geomWeakLpSumConst_def, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- **Level-set tail bound for geometrically decaying weak-`L^p` series.** If `0 < p < ∞`, `0 < c`,
and `∀ ℓ, eLorentzNorm (f ℓ) p ∞ ν ≤ ENNReal.ofReal (2 ^ (-ℓ * c)) * A`, then for every `α > 0`,
`ν {α < ∑' ℓ, f ℓ} ≤ (geomWeakLpSumConst p c * A / α) ^ p`. -/
theorem meas_tsum_gt_le_of_geom_decay {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {c : ℝ} (hc : 0 < c) {f : ℕ → β → ℝ≥0∞} {A : ℝ≥0∞}
    (hf : ∀ ℓ : ℕ, eLorentzNorm (f ℓ) p ∞ ν ≤ ENNReal.ofReal (2 ^ (-(ℓ : ℝ) * c)) * A)
    {α : ℝ} (hα : 0 < α) :
    ν {x | ENNReal.ofReal α < ∑' ℓ : ℕ, f ℓ x} ≤
      (ENNReal.ofReal (geomWeakLpSumConst p c) * A / ENNReal.ofReal α) ^ p.toReal := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  set r : ℝ := (2 : ℝ) ^ (-(c / 2))
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (half_pos hc))
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  set ρ : ℝ := (2 : ℝ) ^ (-(c / 2) * p.toReal)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (by have := mul_pos (half_pos hc) hp; linarith)
  set w : ℕ → ℝ := fun ℓ ↦ (1 - r) * r ^ ℓ
  have hw_pos : ∀ ℓ : ℕ, 0 < w ℓ := fun ℓ ↦ mul_pos h1r (pow_pos hr0 ℓ)
  have hw_hasSum : HasSum (fun ℓ : ℕ ↦ w ℓ * α) α := by
    have hgeom := ((hasSum_geometric_of_lt_one hr0.le hr1).mul_left (1 - r)).mul_right α
    rwa [mul_inv_cancel₀ h1r.ne', one_mul] at hgeom
  have hw_tsum : ∑' ℓ : ℕ, ENNReal.ofReal (w ℓ * α) = ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ℓ ↦ (mul_pos (hw_pos ℓ) hα).le) hw_hasSum.summable,
      hw_hasSum.tsum_eq]
  have hsub : {x | ENNReal.ofReal α < ∑' ℓ : ℕ, f ℓ x} ⊆
      ⋃ ℓ : ℕ, {x | ENNReal.ofReal (w ℓ * α) < f ℓ x} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_iUnion] at hx ⊢
    by_contra! hle
    exact hx.not_ge ((tsum_le_tsum hle).trans_eq hw_tsum)
  have hterm : ∀ ℓ : ℕ, ν {x | ENNReal.ofReal (w ℓ * α) < f ℓ x} ≤
      ENNReal.ofReal ((1 - r)⁻¹ ^ p.toReal * ρ ^ ℓ) * (A / ENNReal.ofReal α) ^ p.toReal := by
    intro ℓ
    have hmeas := meas_enorm_gt_le_div_eLorentzNorm_top (f ℓ) hp0 hptop
      (mul_pos (hw_pos ℓ) hα) ν
    simp only [eNorm_eq_self] at hmeas
    have hdiv : eLorentzNorm (f ℓ) p ∞ ν / ENNReal.ofReal (w ℓ * α) ≤
        ENNReal.ofReal (2 ^ (-(ℓ : ℝ) * c) / w ℓ) * (A / ENNReal.ofReal α) := by
      calc eLorentzNorm (f ℓ) p ∞ ν / ENNReal.ofReal (w ℓ * α)
          ≤ (ENNReal.ofReal (2 ^ (-(ℓ : ℝ) * c)) * A) / ENNReal.ofReal (w ℓ * α) :=
            ENNReal.div_le_div_right (hf ℓ) _
        _ = (ENNReal.ofReal (2 ^ (-(ℓ : ℝ) * c)) * ENNReal.ofReal (w ℓ)⁻¹) *
              (A * (ENNReal.ofReal α)⁻¹) := by
            rw [ENNReal.ofReal_mul (hw_pos ℓ).le, div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (hw_pos ℓ)).ne')
                (Or.inl ENNReal.ofReal_ne_top),
              ← ENNReal.ofReal_inv_of_pos (hw_pos ℓ)]
            ring
        _ = ENNReal.ofReal (2 ^ (-(ℓ : ℝ) * c) / w ℓ) * (A / ENNReal.ofReal α) := by
            rw [← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, div_eq_mul_inv]
    have hr_ratio : (2 ^ (-(ℓ : ℝ) * c) / w ℓ) ^ p.toReal = (1 - r)⁻¹ ^ p.toReal * ρ ^ ℓ := by
      have hr_pow : r ^ ℓ = (2 : ℝ) ^ (-(c / 2) * (ℓ : ℝ)) := by
        rw [← Real.rpow_natCast r ℓ, ← Real.rpow_mul two_pos.le]
      have hquot : 2 ^ (-(ℓ : ℝ) * c) / w ℓ = (1 - r)⁻¹ * (2 : ℝ) ^ (-(c / 2) * (ℓ : ℝ)) := by
        dsimp [w]
        rw [hr_pow, show (2 : ℝ) ^ (-(ℓ : ℝ) * c) / ((1 - r) * 2 ^ (-(c / 2) * (ℓ : ℝ))) =
          (1 - r)⁻¹ * ((2 : ℝ) ^ (-(ℓ : ℝ) * c) / 2 ^ (-(c / 2) * (ℓ : ℝ))) by field_simp,
          ← Real.rpow_sub two_pos]
        congr 2; ring
      rw [hquot, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast ρ ℓ, ← Real.rpow_mul two_pos.le]
      congr 2; ring
    refine hmeas.trans ((ENNReal.rpow_le_rpow hdiv hp.le).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos (by positivity), hr_ratio]
  have hsum_coeff : ∑' ℓ : ℕ, ENNReal.ofReal ((1 - r)⁻¹ ^ p.toReal * ρ ^ ℓ) =
      ENNReal.ofReal (geomWeakLpSumConst p c ^ p.toReal) := by
    have hgeom := (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left ((1 - r)⁻¹ ^ p.toReal)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ℓ ↦ by positivity) hgeom.summable, hgeom.tsum_eq,
      geomWeakLpSumConst_rpow hp0 hptop hc]
  calc ν {x | ENNReal.ofReal α < ∑' ℓ : ℕ, f ℓ x}
      ≤ ∑' ℓ : ℕ, ν {x | ENNReal.ofReal (w ℓ * α) < f ℓ x} :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' ℓ : ℕ,
          ENNReal.ofReal ((1 - r)⁻¹ ^ p.toReal * ρ ^ ℓ) * (A / ENNReal.ofReal α) ^ p.toReal :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (geomWeakLpSumConst p c ^ p.toReal) * (A / ENNReal.ofReal α) ^ p.toReal := by
        rw [ENNReal.tsum_mul_right, hsum_coeff]
    _ = (ENNReal.ofReal (geomWeakLpSumConst p c) * A / ENNReal.ofReal α) ^ p.toReal := by
        rw [← ENNReal.ofReal_rpow_of_pos (geomWeakLpSumConst_pos hp0 hptop hc),
          ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_div_assoc]

/-- **Geometric weak-`L^p` summation lemma.** For `0 < p < ∞`, `0 < c`, and `f : ℕ → β → ℝ≥0∞`
satisfying `∀ ℓ, eLorentzNorm (f ℓ) p ∞ ν ≤ ENNReal.ofReal (2 ^ (-ℓ * c)) * A`,
`eLorentzNorm (fun x ↦ ∑' ℓ, f ℓ x) p ∞ ν ≤ ENNReal.ofReal (geomWeakLpSumConst p c) * A`. -/
theorem eLorentzNorm_tsum_le_of_geom_decay {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {c : ℝ} (hc : 0 < c) {f : ℕ → β → ℝ≥0∞} {A : ℝ≥0∞}
    (hf : ∀ ℓ : ℕ, eLorentzNorm (f ℓ) p ∞ ν ≤ ENNReal.ofReal (2 ^ (-(ℓ : ℝ) * c)) * A) :
    eLorentzNorm (fun x ↦ ∑' ℓ : ℕ, f ℓ x) p ∞ ν ≤
      ENNReal.ofReal (geomWeakLpSumConst p c) * A := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hpinv : 0 < (p⁻¹).toReal := ENNReal.toReal_inv p ▸ inv_pos.2 hp
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hp0 hptop ν]
  refine iSup₂_le fun α (hα : 0 < α) ↦ ?_
  have hmeas := meas_tsum_gt_le_of_geom_decay hp0 hptop hc hf hα
  simp only [eNorm_eq_self]
  calc ENNReal.ofReal α * ν {x | ENNReal.ofReal α < ∑' ℓ : ℕ, f ℓ x} ^ (p⁻¹).toReal
      ≤ ENNReal.ofReal α *
          ((ENNReal.ofReal (geomWeakLpSumConst p c) * A / ENNReal.ofReal α) ^ p.toReal) ^
            (p⁻¹).toReal :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hmeas hpinv.le) _
    _ = ENNReal.ofReal (geomWeakLpSumConst p c) * A := by
        rw [← ENNReal.rpow_mul, ENNReal.toReal_inv, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one,
          div_eq_mul_inv, mul_left_comm,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hα).ne' ENNReal.ofReal_ne_top, mul_one]

/-- **Finite prefix weak-`L^p` bound under geometric growth.** If `0 < p < ∞`, `0 < a`, `1 ≤ N`,
and `∀ j, eLorentzNorm (g j) p ∞ ν ≤ ENNReal.ofReal (2 ^ (j * a)) * A`, then
`eLorentzNorm (fun x ↦ ∑ j ∈ Finset.range N, g j x) p ∞ ν` is bounded by
`ENNReal.ofReal (geomWeakLpSumConst p a * 2 ^ (((N : ℝ) - 1) * a)) * A`. -/
theorem eLorentzNorm_sum_range_le_of_geom_growth {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    {a : ℝ} (ha : 0 < a) {g : ℕ → β → ℝ≥0∞} {A : ℝ≥0∞}
    (hg : ∀ j : ℕ, eLorentzNorm (g j) p ∞ ν ≤ ENNReal.ofReal (2 ^ ((j : ℝ) * a)) * A)
    {N : ℕ} (hN : 1 ≤ N) :
    eLorentzNorm (fun x ↦ ∑ j ∈ Finset.range N, g j x) p ∞ ν ≤
      ENNReal.ofReal (geomWeakLpSumConst p a * 2 ^ (((N : ℝ) - 1) * a)) * A := by
  set f : ℕ → β → ℝ≥0∞ := fun ℓ x ↦ if ℓ < N then g (N - 1 - ℓ) x else 0
  have hsum_eq : (fun x ↦ ∑ j ∈ Finset.range N, g j x) = fun x ↦ ∑' ℓ : ℕ, f ℓ x := by
    ext x
    rw [tsum_eq_sum (s := Finset.range N)
      fun ℓ hℓ ↦ ite_eq_right_iff.2 fun h ↦ (hℓ (Finset.mem_range.2 h)).elim]
    refine (Finset.sum_range_reflect (fun j ↦ g j x) N).symm.trans
      (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
    simp [Finset.mem_range.1 hℓ]
  have hf_bound : ∀ ℓ : ℕ, eLorentzNorm (f ℓ) p ∞ ν ≤
      ENNReal.ofReal (2 ^ (-(ℓ : ℝ) * a)) * (ENNReal.ofReal (2 ^ (((N : ℝ) - 1) * a)) * A) := by
    intro ℓ
    by_cases hℓ : ℓ < N
    · have hfℓ : f ℓ = g (N - 1 - ℓ) := by ext x; simp [f, hℓ]
      have hcast : ((N - 1 - ℓ : ℕ) : ℝ) * a = -(ℓ : ℝ) * a + ((N : ℝ) - 1) * a := by
        have hle1 : ℓ ≤ N - 1 := Nat.le_sub_one_of_lt hℓ
        rw [Nat.cast_sub hle1, Nat.cast_sub hN, Nat.cast_one]; ring
      rw [hfℓ]
      refine (hg (N - 1 - ℓ)).trans_eq ?_
      rw [hcast, Real.rpow_add two_pos, ENNReal.ofReal_mul (by positivity), mul_assoc]
    · have hfℓ : f ℓ = 0 := by ext x; simp [f, hℓ]
      rw [hfℓ, eLorentzNorm_zero]
      exact zero_le
  rw [hsum_eq, ENNReal.ofReal_mul (geomWeakLpSumConst_pos hp0 hptop ha).le, mul_assoc]
  exact eLorentzNorm_tsum_le_of_geom_decay hp0 hptop ha hf_bound

end GeomWeakLp

/-! ### 2. Bourgain's Restricted Weak-Type Interpolation Trick -/

section BourgainInterpolation

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- Explicit positive constant in **Bourgain's restricted weak-type interpolation theorem** for
exponents `q₀, q₁ : ℝ≥0∞` and geometric rates `a₀, a₁ : ℝ`. -/
def bourgainConst (q₀ q₁ : ℝ≥0∞) (a₀ a₁ : ℝ) : ℝ :=
  ((2 * geomWeakLpSumConst q₀ a₀) ^ q₀.toReal + (2 * geomWeakLpSumConst q₁ a₁) ^ q₁.toReal) ^
    ((1 - a₀ / (a₀ + a₁)) / q₀.toReal + (a₀ / (a₀ + a₁)) / q₁.toReal)

/-- Definitional unfolding of `MeasureTheory.bourgainConst`. -/
theorem bourgainConst_def (q₀ q₁ : ℝ≥0∞) (a₀ a₁ : ℝ) :
    bourgainConst q₀ q₁ a₀ a₁ =
      ((2 * geomWeakLpSumConst q₀ a₀) ^ q₀.toReal +
        (2 * geomWeakLpSumConst q₁ a₁) ^ q₁.toReal) ^
        ((1 - a₀ / (a₀ + a₁)) / q₀.toReal + (a₀ / (a₀ + a₁)) / q₁.toReal) :=
  (rfl)

/-- `bourgainConst q₀ q₁ a₀ a₁` is strictly positive for `0 < q₀, q₁ < ∞` and `0 < a₀, a₁`. -/
theorem bourgainConst_pos {q₀ q₁ : ℝ≥0∞} (hq₀0 : q₀ ≠ 0) (hq₀top : q₀ ≠ ∞)
    (hq₁0 : q₁ ≠ 0) (hq₁top : q₁ ≠ ∞) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    0 < bourgainConst q₀ q₁ a₀ a₁ := by
  have hK₀ : 0 < geomWeakLpSumConst q₀ a₀ := geomWeakLpSumConst_pos hq₀0 hq₀top ha₀
  have hK₁ : 0 < geomWeakLpSumConst q₁ a₁ := geomWeakLpSumConst_pos hq₁0 hq₁top ha₁
  rw [bourgainConst_def]
  positivity

private lemma sum_range_add_tsum_nat_add (u : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑ j ∈ Finset.range N, u j) + ∑' m : ℕ, u (m + N) = ∑' j : ℕ, u j :=
  ((CompleteLattice.summable (f := fun m ↦ u (m + N))).hasSum.sum_range_add).tsum_eq.symm

private lemma ae_tsum_eq_zero_of_forall_eLorentzNorm_eq_zero {r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hrtop : r ≠ ∞) {g : ℕ → β → ℝ≥0∞} (hg : ∀ j : ℕ, eLorentzNorm (g j) r ∞ ν = 0) :
    (fun x ↦ ∑' j : ℕ, g j x) =ᵐ[ν] 0 := by
  have hall : ∀ᵐ x ∂ν, ∀ j : ℕ, g j x = 0 :=
    ae_all_iff.2 fun j ↦ by
      simpa using ae_enorm_eq_zero_of_eLorentzNorm_top_right_eq_zero hr0 hrtop (hg j)
  exact hall.mono fun x hx ↦ by simp [hx]

private lemma bourgain_crossover_identities {p₀ p₁ a₀ a₁ X Y : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hX : 0 < X) (hY : 0 < Y) :
    let θ := a₀ / (a₀ + a₁)
    let r := ((1 - θ) / p₀ + θ / p₁)⁻¹
    let Z := X ^ (1 - θ) * Y ^ θ
    let tstar := (p₁ * Real.log Y - p₀ * Real.log X) / ((p₀ * a₀ + p₁ * a₁) * Real.log 2)
    (tstar ≤ 0 → Y ^ p₁ ≤ Z ^ r) ∧
      (2 ^ (tstar * a₀) * X) ^ p₀ = Z ^ r ∧
      (2 ^ (-tstar * a₁) * Y) ^ p₁ = Z ^ r := by
  intro θ r Z tstar
  have ha_sum : 0 < a₀ + a₁ := add_pos ha₀ ha₁
  have h1θ : 1 - θ = a₁ / (a₀ + a₁) := by dsimp [θ]; field_simp; ring
  have hD : 0 < p₀ * a₀ + p₁ * a₁ := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr_eq : r = p₀ * p₁ * (a₀ + a₁) / (p₀ * a₀ + p₁ * a₁) := by
    dsimp [r]; rw [h1θ]; dsimp [θ]; field_simp; ring
  have hZ_pow : X ^ (r * (1 - θ)) * Y ^ (r * θ) = Z ^ r := by
    dsimp [Z]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX.le,
      ← Real.rpow_mul hY.le, mul_comm (1 - θ) r, mul_comm θ r]
  refine ⟨fun htstar ↦ ?_, ?_, ?_⟩
  · have hlog_le : p₁ * Real.log Y ≤ p₀ * Real.log X := by
      have := (div_le_iff₀ (mul_pos hD hlog2)).1 htstar
      linarith
    have hYX : Y ^ p₁ ≤ X ^ p₀ := by
      rw [Real.rpow_def_of_pos hY, Real.rpow_def_of_pos hX, mul_comm (Real.log Y),
        mul_comm (Real.log X)]
      exact Real.exp_le_exp.2 hlog_le
    set γ : ℝ := p₀ * a₀ / (p₀ * a₀ + p₁ * a₁)
    have h1γ : 0 < 1 - γ := by
      have : 1 - γ = p₁ * a₁ / (p₀ * a₀ + p₁ * a₁) := by dsimp [γ]; field_simp; ring
      rw [this]; positivity
    calc Y ^ p₁ = (Y ^ p₁) ^ (1 - γ) * (Y ^ p₁) ^ γ := by
          rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
      _ ≤ (X ^ p₀) ^ (1 - γ) * (Y ^ p₁) ^ γ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hYX h1γ.le)
            (by positivity)
      _ = X ^ (r * (1 - θ)) * Y ^ (r * θ) := by
          rw [← Real.rpow_mul hX.le, ← Real.rpow_mul hY.le]
          congr 1 <;> [congr 1; congr 1]
          · rw [hr_eq, h1θ]; dsimp [γ]; field_simp; ring
          · rw [hr_eq]; dsimp [θ, γ]; field_simp
      _ = Z ^ r := hZ_pow
  · rw [← hZ_pow, Real.rpow_def_of_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hX),
      Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' hX.ne',
      Real.log_rpow two_pos, Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hY, ← Real.exp_add]
    congr 1
    rw [hr_eq, h1θ]; dsimp [θ, tstar]
    have := hlog2.ne'; have := hD.ne'; have := ha_sum.ne'
    field_simp; ring
  · rw [← hZ_pow, Real.rpow_def_of_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hY),
      Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' hY.ne',
      Real.log_rpow two_pos, Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hY, ← Real.exp_add]
    congr 1
    rw [hr_eq, h1θ]; dsimp [θ, tstar]
    have := hlog2.ne'; have := hD.ne'; have := ha_sum.ne'
    field_simp; ring

private lemma meas_tsum_gt_le_bourgain_of_pos
    {q₀ q₁ : ℝ≥0∞} (hq₀0 : q₀ ≠ 0) (hq₀top : q₀ ≠ ∞) (hq₁0 : q₁ ≠ 0) (hq₁top : q₁ ≠ ∞)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {g : ℕ → β → ℝ≥0∞} {A₀ A₁ : ℝ} (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hg₀ : ∀ j : ℕ, eLorentzNorm (g j) q₀ ∞ ν ≤ ENNReal.ofReal (2 ^ ((j : ℝ) * a₀)) *
      ENNReal.ofReal A₀)
    (hg₁ : ∀ j : ℕ, eLorentzNorm (g j) q₁ ∞ ν ≤ ENNReal.ofReal (2 ^ (-(j : ℝ) * a₁)) *
      ENNReal.ofReal A₁)
    {α : ℝ} (hα : 0 < α) :
    let θ := a₀ / (a₀ + a₁)
    let r := ((1 - θ) / q₀.toReal + θ / q₁.toReal)⁻¹
    ν {x | ENNReal.ofReal α < ∑' j : ℕ, g j x} ≤
      ENNReal.ofReal ((bourgainConst q₀ q₁ a₀ a₁ * ((A₀ / α) ^ (1 - θ) * (A₁ / α) ^ θ)) ^ r) := by
  intro θ r
  set p₀ : ℝ := q₀.toReal
  set p₁ : ℝ := q₁.toReal
  have hp₀ : 0 < p₀ := ENNReal.toReal_pos hq₀0 hq₀top
  have hp₁ : 0 < p₁ := ENNReal.toReal_pos hq₁0 hq₁top
  have hθ0 : 0 < θ := div_pos ha₀ (add_pos ha₀ ha₁)
  have h1θ0 : 0 < 1 - θ := by
    have : 1 - θ = a₁ / (a₀ + a₁) := by dsimp [θ]; field_simp; ring
    rw [this]; exact div_pos ha₁ (add_pos ha₀ ha₁)
  have hqinv : 0 < (1 - θ) / p₀ + θ / p₁ := add_pos (div_pos h1θ0 hp₀) (div_pos hθ0 hp₁)
  set K₀ : ℝ := geomWeakLpSumConst q₀ a₀
  set K₁ : ℝ := geomWeakLpSumConst q₁ a₁
  have hK₀ : 0 < K₀ := geomWeakLpSumConst_pos hq₀0 hq₀top ha₀
  have hK₁ : 0 < K₁ := geomWeakLpSumConst_pos hq₁0 hq₁top ha₁
  set B : ℝ := bourgainConst q₀ q₁ a₀ a₁
  have hB : 0 < B := bourgainConst_pos hq₀0 hq₀top hq₁0 hq₁top ha₀ ha₁
  have hB_pow : B ^ r = (2 * K₀) ^ p₀ + (2 * K₁) ^ p₁ := by
    dsimp [B, r, θ, p₀, p₁]
    rw [bourgainConst_def, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hqinv.ne',
      Real.rpow_one]
  set X : ℝ := A₀ / α
  set Y : ℝ := A₁ / α
  have hX : 0 < X := div_pos hA₀ hα
  have hY : 0 < Y := div_pos hA₁ hα
  set Z : ℝ := X ^ (1 - θ) * Y ^ θ
  have hZ : 0 < Z := by positivity
  obtain ⟨hcross_le, hP_exp, hT_exp⟩ :=
    bourgain_crossover_identities hp₀ hp₁ ha₀ ha₁ hX hY
  set tstar : ℝ := (p₁ * Real.log Y - p₀ * Real.log X) / ((p₀ * a₀ + p₁ * a₁) * Real.log 2)
  rcases le_or_gt tstar 0 with htstar | htstar
  · have htail := meas_tsum_gt_le_of_geom_decay hq₁0 hq₁top ha₁ hg₁ hα
    have hrhs_eq : (ENNReal.ofReal K₁ * ENNReal.ofReal A₁ / ENNReal.ofReal α) ^ p₁ =
        ENNReal.ofReal (K₁ ^ p₁ * Y ^ p₁) := by
      rw [← ENNReal.ofReal_mul hK₁.le, ← ENNReal.ofReal_div_of_pos hα, mul_div_assoc,
        ENNReal.ofReal_rpow_of_pos (mul_pos hK₁ hY), Real.mul_rpow hK₁.le hY.le]
    refine htail.trans (hrhs_eq.trans_le (ENNReal.ofReal_le_ofReal ?_))
    have hK₁_le : K₁ ^ p₁ ≤ B ^ r := by
      rw [hB_pow]
      have hle2 : K₁ ^ p₁ ≤ (2 * K₁) ^ p₁ := Real.rpow_le_rpow hK₁.le (by linarith) hp₁.le
      linarith [Real.rpow_pos_of_pos (mul_pos two_pos hK₀) p₀]
    calc K₁ ^ p₁ * Y ^ p₁ ≤ B ^ r * Z ^ r :=
          mul_le_mul hK₁_le (hcross_le htstar) (by positivity) (by positivity)
      _ = (B * Z) ^ r := (Real.mul_rpow hB.le hZ.le).symm
  · set N : ℕ := ⌈tstar⌉₊
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 htstar).ne'
    have htstar_le : tstar ≤ (N : ℝ) := Nat.le_ceil tstar
    have hN_lt : (N : ℝ) - 1 < tstar := sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one htstar.le)
    set P : β → ℝ≥0∞ := fun x ↦ ∑ j ∈ Finset.range N, g j x
    set T : β → ℝ≥0∞ := fun x ↦ ∑' m : ℕ, g (m + N) x
    have hsplit_sub : {x | ENNReal.ofReal α < ∑' j : ℕ, g j x} ⊆
        {x | ENNReal.ofReal (α / 2) < P x} ∪ {x | ENNReal.ofReal (α / 2) < T x} := by
      intro x hx
      simp only [mem_ofPred_eq, mem_union] at hx ⊢
      rw [← sum_range_add_tsum_nat_add (fun j ↦ g j x) N] at hx
      by_contra! hle
      have hadd := add_le_add hle.1 hle.2
      rw [← ENNReal.ofReal_add (half_pos hα).le (half_pos hα).le, add_halves] at hadd
      exact hx.not_ge hadd
    have hP_norm : eLorentzNorm P q₀ ∞ ν ≤
        ENNReal.ofReal (K₀ * 2 ^ (tstar * a₀)) * ENNReal.ofReal A₀ :=
      (eLorentzNorm_sum_range_le_of_geom_growth hq₀0 hq₀top ha₀ hg₀ hN1).trans
        (by gcongr; norm_num)
    have hT_norm : eLorentzNorm T q₁ ∞ ν ≤
        ENNReal.ofReal (K₁ * 2 ^ (-tstar * a₁)) * ENNReal.ofReal A₁ := by
      have hshift : ∀ m : ℕ, eLorentzNorm (g (m + N)) q₁ ∞ ν ≤
          ENNReal.ofReal (2 ^ (-(m : ℝ) * a₁)) *
            (ENNReal.ofReal (2 ^ (-(N : ℝ) * a₁)) * ENNReal.ofReal A₁) := fun m ↦ by
        refine (hg₁ (m + N)).trans_eq ?_
        rw [Nat.cast_add, show -((m : ℝ) + (N : ℝ)) * a₁ = -(m : ℝ) * a₁ + -(N : ℝ) * a₁ by ring,
          Real.rpow_add two_pos, ENNReal.ofReal_mul (by positivity), mul_assoc]
      refine (eLorentzNorm_tsum_le_of_geom_decay hq₁0 hq₁top ha₁ hshift).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hK₁.le]
      gcongr; norm_num
    have hP_meas : ν {x | ENNReal.ofReal (α / 2) < P x} ≤
        ENNReal.ofReal ((2 * K₀) ^ p₀ * Z ^ r) := by
      have hm := meas_enorm_gt_le_div_eLorentzNorm_top P hq₀0 hq₀top (half_pos hα) ν
      simp only [eNorm_eq_self] at hm
      refine hm.trans
        ((ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hP_norm _) hp₀.le).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (half_pos hα),
        ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1
      have hrew : K₀ * 2 ^ (tstar * a₀) * A₀ / (α / 2) = (2 * K₀) * (2 ^ (tstar * a₀) * X) := by
        dsimp [X]; field_simp
      rw [hrew, Real.mul_rpow (by positivity) (by positivity), hP_exp]
    have hT_meas : ν {x | ENNReal.ofReal (α / 2) < T x} ≤
        ENNReal.ofReal ((2 * K₁) ^ p₁ * Z ^ r) := by
      have hm := meas_enorm_gt_le_div_eLorentzNorm_top T hq₁0 hq₁top (half_pos hα) ν
      simp only [eNorm_eq_self] at hm
      refine hm.trans
        ((ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hT_norm _) hp₁.le).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (half_pos hα),
        ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1
      have hrew : K₁ * 2 ^ (-tstar * a₁) * A₁ / (α / 2) = (2 * K₁) * (2 ^ (-tstar * a₁) * Y) := by
        dsimp [Y]; field_simp
      rw [hrew, Real.mul_rpow (by positivity) (by positivity), hT_exp]
    calc ν {x | ENNReal.ofReal α < ∑' j : ℕ, g j x}
        ≤ ν {x | ENNReal.ofReal (α / 2) < P x} + ν {x | ENNReal.ofReal (α / 2) < T x} :=
          (measure_mono hsplit_sub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((2 * K₀) ^ p₀ * Z ^ r) + ENNReal.ofReal ((2 * K₁) ^ p₁ * Z ^ r) :=
          add_le_add hP_meas hT_meas
      _ = ENNReal.ofReal ((B * Z) ^ r) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, ← hB_pow,
            Real.mul_rpow hB.le hZ.le]

/-- **Bourgain's restricted weak-type interpolation theorem.** If `0 < q₀, q₁ < ∞`, `0 < a₀, a₁`,
and `g : ℕ → β → ℝ≥0∞` satisfies `eLorentzNorm (g j) q₀ ∞ ν ≤ 2 ^ (j * a₀) * A₀` and
`eLorentzNorm (g j) q₁ ∞ ν ≤ 2 ^ (-j * a₁) * A₁` for all `j : ℕ`, then with `θ = a₀ / (a₀ + a₁)`
and `q = ((1 - θ) / q₀ + θ / q₁)⁻¹`,
`eLorentzNorm (fun x ↦ ∑' j, g j x) q ∞ ν ≤ bourgainConst q₀ q₁ a₀ a₁ * A₀ ^ (1 - θ) * A₁ ^ θ`. -/
theorem bourgainInterpolation_eLorentzNorm_tsum
    {q₀ q₁ : ℝ≥0∞} (hq₀0 : q₀ ≠ 0) (hq₀top : q₀ ≠ ∞) (hq₁0 : q₁ ≠ 0) (hq₁top : q₁ ≠ ∞)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {g : ℕ → β → ℝ≥0∞} {A₀ A₁ : ℝ≥0∞}
    (hg₀ : ∀ j : ℕ, eLorentzNorm (g j) q₀ ∞ ν ≤ ENNReal.ofReal (2 ^ ((j : ℝ) * a₀)) * A₀)
    (hg₁ : ∀ j : ℕ, eLorentzNorm (g j) q₁ ∞ ν ≤ ENNReal.ofReal (2 ^ (-(j : ℝ) * a₁)) * A₁) :
    eLorentzNorm (fun x ↦ ∑' j : ℕ, g j x)
        (ENNReal.ofReal (((1 - a₀ / (a₀ + a₁)) / q₀.toReal +
          (a₀ / (a₀ + a₁)) / q₁.toReal)⁻¹)) ∞ ν ≤
      ENNReal.ofReal (bourgainConst q₀ q₁ a₀ a₁) *
        A₀ ^ (1 - a₀ / (a₀ + a₁)) * A₁ ^ (a₀ / (a₀ + a₁)) := by
  have hp₀ : 0 < q₀.toReal := ENNReal.toReal_pos hq₀0 hq₀top
  have hp₁ : 0 < q₁.toReal := ENNReal.toReal_pos hq₁0 hq₁top
  set θ : ℝ := a₀ / (a₀ + a₁)
  have hθ0 : 0 < θ := div_pos ha₀ (add_pos ha₀ ha₁)
  have h1θ0 : 0 < 1 - θ := by
    have : 1 - θ = a₁ / (a₀ + a₁) := by dsimp [θ]; field_simp; ring
    rw [this]; exact div_pos ha₁ (add_pos ha₀ ha₁)
  set r : ℝ := ((1 - θ) / q₀.toReal + θ / q₁.toReal)⁻¹
  have hr : 0 < r := inv_pos.2 (add_pos (div_pos h1θ0 hp₀) (div_pos hθ0 hp₁))
  set B : ℝ := bourgainConst q₀ q₁ a₀ a₁
  have hB : 0 < B := bourgainConst_pos hq₀0 hq₀top hq₁0 hq₁top ha₀ ha₁
  rcases eq_or_ne A₀ 0 with rfl | hA₀0
  · have hae := ae_tsum_eq_zero_of_forall_eLorentzNorm_eq_zero hq₀0 hq₀top fun j ↦
      nonpos_iff_eq_zero.1 ((hg₀ j).trans_eq (mul_zero _))
    rw [eLorentzNorm_congr_ae hae, eLorentzNorm_zero]; exact zero_le
  rcases eq_or_ne A₁ 0 with rfl | hA₁0
  · have hae := ae_tsum_eq_zero_of_forall_eLorentzNorm_eq_zero hq₁0 hq₁top fun j ↦
      nonpos_iff_eq_zero.1 ((hg₁ j).trans_eq (mul_zero _))
    rw [eLorentzNorm_congr_ae hae, eLorentzNorm_zero]; exact zero_le
  rcases eq_or_ne A₁ ∞ with rfl | hA₁top
  · have hleft_ne : ENNReal.ofReal B * A₀ ^ (1 - θ) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.2 hB).ne'
        (by simp [ENNReal.rpow_eq_zero_iff, hA₀0, h1θ0.not_gt])
    rw [ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top hleft_ne]; exact le_top
  rcases eq_or_ne A₀ ∞ with rfl | hA₀top
  · rw [ENNReal.top_rpow_of_pos h1θ0, ENNReal.mul_top (ENNReal.ofReal_pos.2 hB).ne',
      ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA₁0) hA₁top).ne']
    exact le_top
  have hA₀_pos : 0 < A₀.toReal := ENNReal.toReal_pos hA₀0 hA₀top
  have hA₁_pos : 0 < A₁.toReal := ENNReal.toReal_pos hA₁0 hA₁top
  have hA₀_eq : ENNReal.ofReal A₀.toReal = A₀ := ENNReal.ofReal_toReal hA₀top
  have hA₁_eq : ENNReal.ofReal A₁.toReal = A₁ := ENNReal.ofReal_toReal hA₁top
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _
    (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top ν]
  refine iSup₂_le fun α (hα : 0 < α) ↦ ?_
  simp only [eNorm_eq_self]
  have hmeas := meas_tsum_gt_le_bourgain_of_pos hq₀0 hq₀top hq₁0 hq₁top ha₀ ha₁ hA₀_pos hA₁_pos
    (fun j ↦ hA₀_eq.symm ▸ hg₀ j) (fun j ↦ hA₁_eq.symm ▸ hg₁ j) hα
  have hpinv : ((ENNReal.ofReal r)⁻¹).toReal = r⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le]
  set Z : ℝ := (A₀.toReal / α) ^ (1 - θ) * (A₁.toReal / α) ^ θ
  have hZ : 0 < Z := by positivity
  calc ENNReal.ofReal α *
          ν {x | ENNReal.ofReal α < ∑' j : ℕ, g j x} ^ ((ENNReal.ofReal r)⁻¹).toReal
      ≤ ENNReal.ofReal α * ENNReal.ofReal ((B * Z) ^ r) ^ r⁻¹ := by
        rw [hpinv]
        exact mul_le_mul_right (ENNReal.rpow_le_rpow hmeas (inv_pos.2 hr).le) _
    _ = ENNReal.ofReal (B * A₀.toReal ^ (1 - θ) * A₁.toReal ^ θ) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (mul_pos hB hZ).le,
          mul_inv_cancel₀ hr.ne', Real.rpow_one, ← ENNReal.ofReal_mul hα.le]
        congr 1; dsimp [Z]
        rw [Real.div_rpow hA₀_pos.le hα.le, Real.div_rpow hA₁_pos.le hα.le]
        have hα_pow : α ^ (1 - θ) * α ^ θ = α := by
          rw [← Real.rpow_add hα, sub_add_cancel, Real.rpow_one]
        calc α * (B * (A₀.toReal ^ (1 - θ) / α ^ (1 - θ) * (A₁.toReal ^ θ / α ^ θ)))
            = α * (B * A₀.toReal ^ (1 - θ) * A₁.toReal ^ θ / (α ^ (1 - θ) * α ^ θ)) := by ring
          _ = α * (B * A₀.toReal ^ (1 - θ) * A₁.toReal ^ θ / α) := by rw [hα_pow]
          _ = B * A₀.toReal ^ (1 - θ) * A₁.toReal ^ θ := mul_div_cancel₀ _ hα.ne'
    _ = ENNReal.ofReal B * A₀ ^ (1 - θ) * A₁ ^ θ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hB.le,
          ← ENNReal.ofReal_rpow_of_pos hA₀_pos, ← ENNReal.ofReal_rpow_of_pos hA₁_pos,
          hA₀_eq, hA₁_eq]

/-- **Unconditional Chebyshev domination of weak `L^p` by `eLpNorm`.** For every `p : ℝ≥0∞` and
every function `f : β → E` (using `eLpNorm f p ν = ∞` when `¬ AEStronglyMeasurable f ν`),
`eLorentzNorm f p ∞ ν ≤ eLpNorm f p ν`. -/
theorem eLorentzNorm_top_right_le_eLpNorm {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (f : β → E) (p : ℝ≥0∞) (ν : Measure β) :
    eLorentzNorm f p ∞ ν ≤ eLpNorm f p ν := by
  by_cases hf : AEStronglyMeasurable f ν
  · exact (eLorentzNorm_top_right_le_same f p ν).trans_eq (eLorentzNorm_same_eq_eLpNorm hf p)
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]; exact le_top

/-- **Bourgain `(1, 2)` interpolation.** If `0 < a₀, a₁` and `g : ℕ → β → ℝ≥0∞` satisfies
`eLorentzNorm (g j) 1 ∞ ν ≤ 2 ^ (j * a₀) * A₀` and `eLpNorm (g j) 2 ν ≤ 2 ^ (-j * a₁) * A₁` for
all `j : ℕ`, then with `θ = a₀ / (a₀ + a₁)` and `q = ((1 - θ) + θ / 2)⁻¹`,
`eLorentzNorm (fun x ↦ ∑' j, g j x) q ∞ ν ≤ bourgainConst 1 2 a₀ a₁ * A₀ ^ (1 - θ) * A₁ ^ θ`. -/
theorem bourgainInterpolation_one_two {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {g : ℕ → β → ℝ≥0∞} {A₀ A₁ : ℝ≥0∞}
    (hg₀ : ∀ j : ℕ, eLorentzNorm (g j) 1 ∞ ν ≤ ENNReal.ofReal (2 ^ ((j : ℝ) * a₀)) * A₀)
    (hg₁ : ∀ j : ℕ, eLpNorm (g j) 2 ν ≤ ENNReal.ofReal (2 ^ (-(j : ℝ) * a₁)) * A₁) :
    eLorentzNorm (fun x ↦ ∑' j : ℕ, g j x)
        (ENNReal.ofReal (((1 - a₀ / (a₀ + a₁)) + (a₀ / (a₀ + a₁)) / 2)⁻¹)) ∞ ν ≤
      ENNReal.ofReal (bourgainConst 1 2 a₀ a₁) *
        A₀ ^ (1 - a₀ / (a₀ + a₁)) * A₁ ^ (a₀ / (a₀ + a₁)) := by
  have hg₁_weak : ∀ j : ℕ, eLorentzNorm (g j) 2 ∞ ν ≤ ENNReal.ofReal (2 ^ (-(j : ℝ) * a₁)) * A₁ :=
    fun j ↦ (eLorentzNorm_top_right_le_eLpNorm (g j) 2 ν).trans (hg₁ j)
  simpa using bourgainInterpolation_eLorentzNorm_tsum (q₀ := 1) (q₁ := 2)
    one_ne_zero ENNReal.one_ne_top two_ne_zero ENNReal.ofNat_ne_top ha₀ ha₁ hg₀ hg₁_weak

/-- **Dimensional weak-`(1, 1)` and `L^2` Bourgain interpolation (`2 < d`).** If
`eLorentzNorm (g j) 1 ∞ ν ≤ C₀ * 2 ^ j * M` and
`eLpNorm (g j) 2 ν ≤ C₁ * 2 ^ (-j * (d - 2) / 2) * M ^ (1 / 2)` for all `j : ℕ`, then at
`q = d / (d - 1)`, `eLorentzNorm (fun x ↦ ∑' j, g j x) q ∞ ν` is bounded by
`bourgainConst 1 2 1 ((d - 2) / 2) * C₀ ^ (1 - 2 / d) * C₁ ^ (2 / d) * M ^ ((d - 1) / d)`. -/
theorem eLorentzNorm_tsum_le_of_weak11_and_L2 {d : ℕ} (hd : 2 < d)
    {g : ℕ → β → ℝ≥0∞} {C₀ C₁ : ℝ} {M : ℝ≥0∞}
    (hg₁ : ∀ j : ℕ, eLorentzNorm (g j) 1 ∞ ν ≤ ENNReal.ofReal (C₀ * 2 ^ (j : ℝ)) * M)
    (hg₂ : ∀ j : ℕ, eLpNorm (g j) 2 ν ≤
      ENNReal.ofReal (C₁ * 2 ^ (-(j : ℝ) * ((d : ℝ) - 2) / 2)) * M ^ (1 / 2 : ℝ)) :
    eLorentzNorm (fun x ↦ ∑' j : ℕ, g j x) (ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 1))) ∞ ν ≤
      ENNReal.ofReal (bourgainConst 1 2 1 (((d : ℝ) - 2) / 2) *
        C₀ ^ (1 - 2 / (d : ℝ)) * C₁ ^ (2 / (d : ℝ))) * M ^ (((d : ℝ) - 1) / (d : ℝ)) := by
  have hd_gt : (2 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rcases le_or_gt C₀ 0 with hC₀ | hC₀
  · have hae := ae_tsum_eq_zero_of_forall_eLorentzNorm_eq_zero (r := 1) one_ne_zero
      ENNReal.one_ne_top fun j ↦ nonpos_iff_eq_zero.1 ((hg₁ j).trans_eq (by
        rw [ENNReal.ofReal_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg hC₀ (Real.rpow_nonneg two_pos.le _)), zero_mul]))
    rw [eLorentzNorm_congr_ae hae, eLorentzNorm_zero]; exact zero_le
  rcases le_or_gt C₁ 0 with hC₁ | hC₁
  · have hae := ae_tsum_eq_zero_of_forall_eLorentzNorm_eq_zero (r := 2) two_ne_zero
      ENNReal.ofNat_ne_top fun j ↦ nonpos_iff_eq_zero.1
        ((eLorentzNorm_top_right_le_eLpNorm (g j) 2 ν).trans ((hg₂ j).trans_eq (by
          rw [ENNReal.ofReal_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg hC₁ (Real.rpow_nonneg two_pos.le _)), zero_mul])))
    rw [eLorentzNorm_congr_ae hae, eLorentzNorm_zero]; exact zero_le
  set a₁ : ℝ := ((d : ℝ) - 2) / 2
  have ha₁ : 0 < a₁ := by dsimp [a₁]; linarith
  have hg₁' : ∀ j : ℕ,
      eLorentzNorm (g j) 1 ∞ ν ≤ ENNReal.ofReal (2 ^ ((j : ℝ) * 1)) * (ENNReal.ofReal C₀ * M) :=
    fun j ↦ (hg₁ j).trans_eq (by
      rw [mul_one, ENNReal.ofReal_mul hC₀.le, mul_comm (ENNReal.ofReal C₀), mul_assoc])
  have hg₂' : ∀ j : ℕ, eLpNorm (g j) 2 ν ≤
      ENNReal.ofReal (2 ^ (-(j : ℝ) * a₁)) * (ENNReal.ofReal C₁ * M ^ (1 / 2 : ℝ)) :=
    fun j ↦ (hg₂ j).trans_eq (by
      rw [show -(j : ℝ) * ((d : ℝ) - 2) / 2 = -(j : ℝ) * a₁ by dsimp [a₁]; ring,
        ENNReal.ofReal_mul hC₁.le, mul_comm (ENNReal.ofReal C₁), mul_assoc])
  have hmain := bourgainInterpolation_one_two one_pos ha₁ hg₁' hg₂'
  have hθ : (1 : ℝ) / (1 + a₁) = 2 / (d : ℝ) := by dsimp [a₁]; field_simp; ring
  have hq :
      ((1 - (1 : ℝ) / (1 + a₁)) + ((1 : ℝ) / (1 + a₁)) / 2)⁻¹ = (d : ℝ) / ((d : ℝ) - 1) := by
    rw [hθ]
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hq] at hmain
  refine hmain.trans_eq ?_
  rw [hθ]
  have hexp₀ : 0 < 1 - 2 / (d : ℝ) := sub_pos.2 ((div_lt_one hd_pos).2 hd_gt)
  have hexp₁ : 0 < 2 / (d : ℝ) := div_pos two_pos hd_pos
  have hB : 0 < bourgainConst 1 2 1 a₁ :=
    bourgainConst_pos one_ne_zero ENNReal.one_ne_top two_ne_zero ENNReal.ofNat_ne_top one_pos ha₁
  rw [ENNReal.mul_rpow_of_nonneg _ _ hexp₀.le, ENNReal.mul_rpow_of_nonneg _ _ hexp₁.le,
    ENNReal.ofReal_rpow_of_pos hC₀, ENNReal.ofReal_rpow_of_pos hC₁, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (2 / (d : ℝ)) = 1 / (d : ℝ) by field_simp,
    show ENNReal.ofReal (bourgainConst 1 2 1 a₁) *
        (ENNReal.ofReal (C₀ ^ (1 - 2 / (d : ℝ))) * M ^ (1 - 2 / (d : ℝ))) *
        (ENNReal.ofReal (C₁ ^ (2 / (d : ℝ))) * M ^ (1 / (d : ℝ))) =
      (ENNReal.ofReal (bourgainConst 1 2 1 a₁) * ENNReal.ofReal (C₀ ^ (1 - 2 / (d : ℝ))) *
        ENNReal.ofReal (C₁ ^ (2 / (d : ℝ)))) *
        (M ^ (1 - 2 / (d : ℝ)) * M ^ (1 / (d : ℝ))) by ring,
    ← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.rpow_add_of_nonneg _ _ hexp₀.le (by positivity)]
  congr 2; field_simp; ring

end BourgainInterpolation

/-! ### 3. Non-Vacuity and Endpoint Sharpness Witnesses on `(ℝ, volume)` -/

section Witnesses

/-- **Positive witness on `(ℝ, volume)` for geometric weak-`L^p` summation and Bourgain's
interpolation trick.** The dyadic shell sequence `g j = 2 ^ (-2 j) * 1_{[0, 2 ^ (3 j)]}` satisfies
`eLorentzNorm (g j) 1 ∞ volume = 2 ^ j`, `eLorentzNorm (g j) 2 ∞ volume = 2 ^ (-j / 2)`,
`eLpNorm (g j) 2 volume = 2 ^ (-j / 2)`, and both `eLorentzNorm (∑' j, g j) 2 ∞ volume` and
`eLorentzNorm (∑' j, g j) (3 / 2) ∞ volume` lie strictly in `(0, ∞)`. -/
theorem exists_geom_decay_and_bourgain_witness :
    ∃ g : ℕ → ℝ → ℝ≥0∞,
      (∀ j : ℕ, eLorentzNorm (g j) 1 ∞ volume = ENNReal.ofReal (2 ^ (j : ℝ))) ∧
      (∀ j : ℕ, eLorentzNorm (g j) 2 ∞ volume = ENNReal.ofReal (2 ^ (-(j : ℝ) / 2))) ∧
      (∀ j : ℕ, eLpNorm (g j) 2 volume = ENNReal.ofReal (2 ^ (-(j : ℝ) / 2))) ∧
      0 < eLorentzNorm (fun x ↦ ∑' j : ℕ, g j x) 2 ∞ volume ∧
      eLorentzNorm (fun x ↦ ∑' j : ℕ, g j x) 2 ∞ volume < ∞ ∧
      0 < eLorentzNorm (fun x ↦ ∑' j : ℕ, g j x) (ENNReal.ofReal (3 / 2 : ℝ)) ∞ volume ∧
      eLorentzNorm (fun x ↦ ∑' j : ℕ, g j x) (ENNReal.ofReal (3 / 2 : ℝ)) ∞ volume < ∞ := by
  set g : ℕ → ℝ → ℝ≥0∞ := fun j ↦
    (Icc (0 : ℝ) (2 ^ (3 * (j : ℝ)))).indicator fun _ ↦ ENNReal.ofReal (2 ^ (-2 * (j : ℝ)))
  have hvol : ∀ j : ℕ, volume (Icc (0 : ℝ) (2 ^ (3 * (j : ℝ)))) =
      ENNReal.ofReal (2 ^ (3 * (j : ℝ))) := fun j ↦ by
    rw [Real.volume_Icc, sub_zero]
  have hg1 : ∀ j : ℕ, eLorentzNorm (g j) 1 ∞ volume = ENNReal.ofReal (2 ^ (j : ℝ)) := fun j ↦ by
    rw [eLorentzNorm_indicator_top_right _ _ one_ne_zero ENNReal.one_ne_top volume, hvol j]
    simp only [inv_one, ENNReal.toReal_one, ENNReal.rpow_one, eNorm_eq_self]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    congr 2; ring
  have hg2_weak : ∀ j : ℕ,
      eLorentzNorm (g j) 2 ∞ volume = ENNReal.ofReal (2 ^ (-(j : ℝ) / 2)) := fun j ↦ by
    rw [eLorentzNorm_indicator_top_right _ _ two_ne_zero ENNReal.ofNat_ne_top volume, hvol j,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, eNorm_eq_self,
      ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul two_pos.le,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    congr 2; ring
  have hg2_lp : ∀ j : ℕ, eLpNorm (g j) 2 volume = ENNReal.ofReal (2 ^ (-(j : ℝ) / 2)) := fun j ↦ by
    have hmeas : AEStronglyMeasurable (g j) volume :=
      aestronglyMeasurable_const.indicator measurableSet_Icc
    rw [← eLorentzNorm_same_eq_eLpNorm hmeas 2,
      eLorentzNorm_indicator _ _ two_ne_zero ENNReal.ofNat_ne_top two_ne_zero ENNReal.ofNat_ne_top
        volume, hvol j]
    simp only [div_self (two_pos (α := ℝ)).ne', ENNReal.ofReal_one, ENNReal.one_rpow, one_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, eNorm_eq_self]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul two_pos.le,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    congr 2; ring
  have hpos_of_norm : ∀ {r : ℝ≥0∞}, r ≠ 0 → r ≠ ∞ →
      0 < eLorentzNorm (fun x ↦ ∑' j : ℕ, g j x) r ∞ volume := fun {r} hr0 hrtop ↦ by
    have hle := meas_enorm_gt_le_eLorentzNorm_top (fun x ↦ ∑' j : ℕ, g j x) hr0 hrtop
      (by norm_num : (0 : ℝ) < 1 / 2) volume
    simp only [eNorm_eq_self] at hle
    have hsub : Icc (0 : ℝ) 1 ⊆ {x | ENNReal.ofReal (1 / 2 : ℝ) < ∑' j : ℕ, g j x} := by
      intro x hx
      rw [mem_ofPred_eq]
      have hx0 : x ∈ Icc (0 : ℝ) (2 ^ (3 * ((0 : ℕ) : ℝ))) := by simpa using hx
      have hg0 : g 0 x = 1 := by
        dsimp [g]
        rw [indicator_of_mem hx0]
        norm_num
      exact (ENNReal.ofReal_lt_one.2 (by norm_num)).trans_le
        (hg0 ▸ le_tsum (fun j ↦ g j x) 0)
    have hmeas_ge : (1 : ℝ≥0∞) ≤ volume {x | ENNReal.ofReal (1 / 2 : ℝ) < ∑' j : ℕ, g j x} :=
      le_trans (by simp [Real.volume_Icc]) (measure_mono hsub)
    have h1pow : (1 : ℝ≥0∞) ≤
        volume {x | ENNReal.ofReal (1 / 2 : ℝ) < ∑' j : ℕ, g j x} ^ (r⁻¹).toReal :=
      le_trans (by simp) (ENNReal.rpow_le_rpow hmeas_ge ENNReal.toReal_nonneg)
    have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_pos.2 (by norm_num)
    exact hhalf_pos.trans_le ((mul_one _).symm.trans_le ((mul_le_mul_right h1pow _).trans hle))
  have hfin2 : eLorentzNorm (fun x ↦ ∑' j : ℕ, g j x) 2 ∞ volume < ∞ := by
    have hb : ∀ ℓ : ℕ, eLorentzNorm (g ℓ) 2 ∞ volume ≤
        ENNReal.ofReal (2 ^ (-(ℓ : ℝ) * (1 / 2 : ℝ))) * 1 := fun ℓ ↦
      (hg2_weak ℓ).trans_le (le_of_eq (by rw [mul_one]; congr 2; ring))
    exact (eLorentzNorm_tsum_le_of_geom_decay two_ne_zero ENNReal.ofNat_ne_top
      (by norm_num : (0 : ℝ) < 1 / 2) hb).trans_lt (by simp)
  have hfin32 : eLorentzNorm (fun x ↦ ∑' j : ℕ, g j x)
      (ENNReal.ofReal (3 / 2 : ℝ)) ∞ volume < ∞ := by
    have hb0 : ∀ j : ℕ, eLorentzNorm (g j) 1 ∞ volume ≤
        ENNReal.ofReal (2 ^ ((j : ℝ) * 1)) * 1 := fun j ↦ by rw [hg1 j, mul_one, mul_one]
    have hb1 : ∀ j : ℕ, eLorentzNorm (g j) 2 ∞ volume ≤
        ENNReal.ofReal (2 ^ (-(j : ℝ) * (1 / 2 : ℝ))) * 1 := fun j ↦
      (hg2_weak j).trans_le (le_of_eq (by rw [mul_one]; congr 2; ring))
    have hmain := bourgainInterpolation_eLorentzNorm_tsum (q₀ := 1) (q₁ := 2)
      one_ne_zero ENNReal.one_ne_top two_ne_zero ENNReal.ofNat_ne_top
      one_pos (by norm_num : (0 : ℝ) < 1 / 2) hb0 hb1
    have hq_eq : ENNReal.ofReal (((1 - 1 / (1 + (1 / 2 : ℝ))) / (1 : ℝ≥0∞).toReal +
        (1 / (1 + (1 / 2 : ℝ))) / (2 : ℝ≥0∞).toReal)⁻¹) = ENNReal.ofReal (3 / 2 : ℝ) := by
      congr 1; norm_num
    rw [hq_eq] at hmain
    exact hmain.trans_lt (by simp)
  exact ⟨g, hg1, hg2_weak, hg2_lp, hpos_of_norm two_ne_zero ENNReal.ofNat_ne_top, hfin2,
    hpos_of_norm (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top, hfin32⟩

/-- **Endpoint failure at zero decay (`c = 0`).** For every `0 < p < ∞`, the constant indicator
sequence `ℓ ↦ (Set.Icc (0 : ℝ) 1).indicator 1` satisfies `eLorentzNorm _ p ∞ volume = 1` for every
`ℓ : ℕ`, yet `∑' ℓ : ℕ, 1_{[0, 1]}(x) = ∞` on `[0, 1]` and its weak-`L^p` norm on `(ℝ, volume)` is
`∞`. -/
theorem eLorentzNorm_tsum_const_indicator_eq_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLorentzNorm (fun x : ℝ ↦ ∑' _ : ℕ, (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
      p ∞ volume = ∞ := by
  rw [eq_top_iff]
  refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr _ ↦ ?_
  have hr_pos : (0 : ℝ) < r := hr
  have hle := meas_enorm_gt_le_eLorentzNorm_top
    (fun x : ℝ ↦ ∑' _ : ℕ, (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
    hp0 hptop hr_pos volume
  simp only [eNorm_eq_self] at hle
  have hsub : Icc (0 : ℝ) 1 ⊆
      {x : ℝ | ENNReal.ofReal (r : ℝ) <
        ∑' _ : ℕ, (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x} := by
    intro x hx
    rw [mem_ofPred_eq, indicator_of_mem hx, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    exact ENNReal.ofReal_lt_top
  have hmeas_ge : (1 : ℝ≥0∞) ≤ volume {x : ℝ | ENNReal.ofReal (r : ℝ) <
      ∑' _ : ℕ, (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x} :=
    le_trans (by simp [Real.volume_Icc]) (measure_mono hsub)
  have h1pow : (1 : ℝ≥0∞) ≤ volume {x : ℝ | ENNReal.ofReal (r : ℝ) <
      ∑' _ : ℕ, (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x} ^ (p⁻¹).toReal :=
    le_trans (by simp) (ENNReal.rpow_le_rpow hmeas_ge ENNReal.toReal_nonneg)
  calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) * 1 := by rw [ENNReal.ofReal_coe_nnreal, mul_one]
    _ ≤ ENNReal.ofReal (r : ℝ) * volume {x : ℝ | ENNReal.ofReal (r : ℝ) <
          ∑' _ : ℕ, (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x} ^ (p⁻¹).toReal :=
        mul_le_mul_right h1pow _
    _ ≤ _ := hle

/-- **Existential sharpness witness for `c > 0` in `eLorentzNorm_tsum_le_of_geom_decay`.** For
every `0 < p < ∞`, there exists `f : ℕ → ℝ → ℝ≥0∞` satisfying the `c = 0` bound
`∀ ℓ, eLorentzNorm (f ℓ) p ∞ volume ≤ 1` whose pointwise sum is `∞` on `[0, 1]` and whose weak-`L^p`
norm is `∞`. -/
theorem exists_const_weakLp_bound_tsum_eq_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    ∃ f : ℕ → ℝ → ℝ≥0∞,
      (∀ ℓ : ℕ, eLorentzNorm (f ℓ) p ∞ volume = 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (∑' ℓ : ℕ, f ℓ x) = ∞) ∧
      eLorentzNorm (fun x ↦ ∑' ℓ : ℕ, f ℓ x) p ∞ volume = ∞ := by
  refine ⟨fun _ ↦ (Icc (0 : ℝ) 1).indicator fun _ ↦ 1, fun _ ↦ ?_, fun x hx ↦ ?_,
    eLorentzNorm_tsum_const_indicator_eq_top hp0 hptop⟩
  · rw [eLorentzNorm_indicator_top_right _ _ hp0 hptop volume]
    simp [Real.volume_Icc]
  · simp [hx, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

end Witnesses

end MeasureTheory
