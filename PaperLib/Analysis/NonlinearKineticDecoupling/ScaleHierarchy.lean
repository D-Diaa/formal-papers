module

public import PaperLib.Analysis.NonlinearKineticDecoupling.PbdBallInf
public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidWeights

/-!
# Bourgain–Demeter Scale Hierarchy and Critical-Exponent Inequalities

This module provides the critical-exponent inequalities and dyadic-square scale hierarchy
supporting the Bourgain–Demeter multiscale ball-inflation iteration at the critical paraboloid
decoupling exponent `p_c(d) = 2 * (d + 2) / d`:

1. **Critical exponent algebra and discrete `ENNReal` inequalities**:
   - `paraboloidCritReal d = 2 * (d + 2) / d`, `paraboloidCritENNReal d`, and
     `ballInflationR d = (d + 2) / (d + 1)`.
   - Weighted `L^{2r}_# ≤ L^2_#^{1/2} * L^{p_c}_#^{1/2}` Hölder, `Fin (n + 1)` generalized Hölder
     (both `Finset` and `tsum`), finite discrete Minkowski, and weighted `L^2_# ≤ C * L^{p_c}_#`
     comparison on `pbdWeight`.
2. **Dyadic-square scale hierarchy, cap subdivisions, and cube tilings**:
   - `scaleL K k = K ^ (2 ^ k)`, `topScale K s m = K ^ (2 ^ s) * m`,
     `remScale K s m k = K ^ (2 ^ s - 2 ^ k) * m`, and
     `tileCount K s m k = K ^ (2 ^ (s + 1) - 2 ^ k) * m ^ 2`.
   - Exact cap partitions `topSubCaps`, `nextSubCaps`, `descCaps`, cap sums `capSum`, grid cap
     centers `gridCapCenter`, parabolic rescaling compatibility, and the cube-tiling bijection
     `tileSplitEquiv`.

## Main declarations

* `MeasureTheory.paraboloidCritReal`, `MeasureTheory.paraboloidCritENNReal`,
  `MeasureTheory.ballInflationR`: critical decoupling and ball-inflation exponents.
* `MeasureTheory.lintegral_rpow_2r_le_l2_mul_lpc`, `MeasureTheory.finset_sum_prod_rpow_le`,
  `MeasureTheory.tsum_prod_rpow_le`, `MeasureTheory.finset_rpow_sum_swap_le`,
  `MeasureTheory.weightL2ToLpcConst`, `MeasureTheory.lintegral_sq_polyWeight_le_lpc`:
  critical-exponent Hölder, generalized Hölder, discrete Minkowski, and weighted `L²`-to-`L^{p_c}`
  inequalities.
* `MeasureTheory.scaleL`, `MeasureTheory.topScale`, `MeasureTheory.remScale`,
  `MeasureTheory.tileCount`: dyadic-square scale hierarchy parameters.
* `MeasureTheory.topSubCaps`, `MeasureTheory.nextSubCaps`, `MeasureTheory.descCaps`,
  `MeasureTheory.capSum`, `MeasureTheory.gridCapCenter`, `MeasureTheory.tileSplitEquiv`:
  nested paraboloid cap subdivisions, cap sums, cap centers, and cube-tiling bijection.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter

namespace MeasureTheory

@[expose] public section

/-! ### Critical exponent parameters and discrete `ENNReal` inequalities -/

section CriticalInequalities

/-- Real-valued critical Bourgain–Demeter paraboloid decoupling exponent `2 (d + 2) / d`. -/
noncomputable def paraboloidCritReal (d : ℕ) : ℝ :=
  2 * ((d : ℝ) + 2) / (d : ℝ)

/-- Extended nonnegative real critical exponent `paraboloidCritENNReal d`. -/
noncomputable def paraboloidCritENNReal (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (paraboloidCritReal d)

/-- Ball-inflation exponent `r(d) = (d + 2) / (d + 1) > 1`. -/
noncomputable def ballInflationR (d : ℕ) : ℝ :=
  ((d : ℝ) + 2) / ((d : ℝ) + 1)

/-- Definitional formula for `paraboloidCritReal d`. -/
lemma paraboloidCritReal_def (d : ℕ) :
    paraboloidCritReal d = 2 * ((d : ℝ) + 2) / (d : ℝ) := rfl

/-- Definitional formula for `ballInflationR d`. -/
lemma ballInflationR_def (d : ℕ) :
    ballInflationR d = ((d : ℝ) + 2) / ((d : ℝ) + 1) := rfl

/-- For `1 ≤ d`, the critical decoupling exponent `paraboloidCritReal d` strictly exceeds `2`. -/
lemma paraboloidCritReal_gt_two {d : ℕ} (hd : 1 ≤ d) :
    2 < paraboloidCritReal d := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rw [paraboloidCritReal_def, lt_div_iff₀ hd0]
  linarith

/-- For `1 ≤ d`, `paraboloidCritReal d` is strictly positive. -/
lemma paraboloidCritReal_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < paraboloidCritReal d :=
  zero_lt_two.trans (paraboloidCritReal_gt_two hd)

/-- Conversion of `paraboloidCritENNReal d` back to `ℝ` for `1 ≤ d`. -/
lemma paraboloidCritENNReal_toReal {d : ℕ} (hd : 1 ≤ d) :
    (paraboloidCritENNReal d).toReal = paraboloidCritReal d :=
  ENNReal.toReal_ofReal (paraboloidCritReal_pos hd).le

/-- For `1 ≤ d`, `paraboloidCritENNReal d` is at least `2`. -/
lemma two_le_paraboloidCritENNReal {d : ℕ} (hd : 1 ≤ d) :
    2 ≤ paraboloidCritENNReal d := by
  rw [paraboloidCritENNReal, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (paraboloidCritReal_gt_two hd).le

/-- The extended critical exponent `paraboloidCritENNReal d` is finite. -/
lemma paraboloidCritENNReal_ne_top (d : ℕ) :
    paraboloidCritENNReal d ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- For `1 ≤ d`, `paraboloidCritENNReal d` is nonzero. -/
lemma paraboloidCritENNReal_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    paraboloidCritENNReal d ≠ 0 :=
  (zero_lt_two.trans_le (two_le_paraboloidCritENNReal hd)).ne'

/-- The ball-inflation exponent `ballInflationR d` strictly exceeds `1`. -/
lemma one_lt_ballInflationR (d : ℕ) : 1 < ballInflationR d := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [ballInflationR_def, one_lt_div hd1]
  linarith

/-- Exponent identity `ballInflationR d / d = paraboloidCritReal d / (2 * (d + 1))` for `1 ≤ d`. -/
lemma ballInflationR_div_eq {d : ℕ} (hd : 1 ≤ d) :
    ballInflationR d / (d : ℝ) =
      paraboloidCritReal d / (2 * ((d + 1 : ℕ) : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  simp only [ballInflationR_def, paraboloidCritReal_def, Nat.cast_add, Nat.cast_one]
  field_simp [hd0, hd1]

/-- Weighted `L^{2r} ≤ L^2^{1/2} * L^{p_c}^{1/2}` Hölder inequality at the critical exponent. -/
lemma lintegral_rpow_2r_le_l2_mul_lpc {d : ℕ} (hd : 1 ≤ d) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ x, g x ^ (2 * ballInflationR d) ∂μ) ^ (1 / ballInflationR d) ≤
      (∫⁻ x, g x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫⁻ x, g x ^ paraboloidCritReal d ∂μ) ^ (1 / paraboloidCritReal d) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  set r : ℝ := ballInflationR d
  set pc : ℝ := paraboloidCritReal d
  have hr_pos : 0 < r := zero_lt_one.trans (one_lt_ballInflationR d)
  have hpc_pos : 0 < pc := paraboloidCritReal_pos hd
  set pH : ℝ := 2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)
  set qH : ℝ := 2 * ((d : ℝ) + 1) / (d : ℝ)
  have hpq : pH.HolderConjugate qH := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · simp only [pH]; rw [one_lt_div hd2]; linarith
    · simp only [pH, qH]; field_simp [hd0.ne', hd1.ne', hd2.ne']; ring
  have hrew : ∀ x, g x ^ (2 * r) =
      (g x ^ (2 / pH)) * (g x ^ (pc / qH)) := fun x ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    congr 1
    simp only [r, pc, pH, qH, ballInflationR_def, paraboloidCritReal_def]
    field_simp [hd0.ne', hd1.ne', hd2.ne']
    ring
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hg.pow_const (2 / pH)) (hg.pow_const (pc / qH))
  simp only [Pi.mul_apply, ← hrew] at hhold
  have h1 : ∀ x, (g x ^ (2 / pH)) ^ pH = g x ^ (2 : ℝ) := fun x ↦ by
    rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hpq.pos.ne']
  have h2 : ∀ x, (g x ^ (pc / qH)) ^ qH = g x ^ pc := fun x ↦ by
    rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hpq.symm.pos.ne']
  simp_rw [h1, h2] at hhold
  have hpow := ENNReal.rpow_le_rpow hhold (one_div_nonneg.2 hr_pos.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr_pos.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
  have hexp1 : 1 / pH * (1 / r) = 1 / 2 := by
    simp only [pH, r, ballInflationR_def]; field_simp [hd1.ne', hd2.ne']
  have hexp2 : 1 / qH * (1 / r) = 1 / pc := by
    simp only [qH, r, pc, ballInflationR_def, paraboloidCritReal_def]
    field_simp [hd0.ne', hd1.ne', hd2.ne']
  rwa [hexp1, hexp2] at hpow

/-- Generalized Hölder inequality for `Fin (n + 1)` products over a `Finset` in `ℝ≥0∞`. -/
lemma finset_sum_prod_rpow_le {ι : Type*} (s : Finset ι) :
    ∀ (n : ℕ) (a : Fin (n + 1) → ι → ℝ≥0∞),
      ∑ x ∈ s, (∏ j : Fin (n + 1), a j x) ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤
        ∏ j : Fin (n + 1), (∑ x ∈ s, a j x) ^ (1 / ((n + 1 : ℕ) : ℝ))
  | 0, a => by
    simp
  | n + 1, a => by
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
    have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos (n + 1))
    set pH : ℝ := ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
    set qH : ℝ := ((n + 2 : ℕ) : ℝ)
    have hpq : pH.HolderConjugate qH := by
      rw [Real.holderConjugate_iff]
      refine ⟨?_, ?_⟩
      · simp only [pH]; rw [one_lt_div hn1]; push_cast; linarith
      · simp only [pH, qH]; field_simp [hn1.ne', hn2.ne']; push_cast; ring
    have hsplit : ∀ x,
        (∏ j : Fin (n + 1 + 1), a j x) ^ (1 / ((n + 1 + 1 : ℕ) : ℝ)) =
          ((∏ j : Fin (n + 1), a (Fin.castSucc j) x) ^ (1 / ((n + 2 : ℕ) : ℝ))) *
            (a (Fin.last (n + 1)) x ^ (1 / ((n + 2 : ℕ) : ℝ))) := fun x ↦ by
      rw [Fin.prod_univ_castSucc, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hn2.le)]
    rw [Finset.sum_congr rfl fun x _ ↦ hsplit x]
    have hhold := ENNReal.inner_le_Lp_mul_Lq s
      (fun x ↦ (∏ j : Fin (n + 1), a (Fin.castSucc j) x) ^ (1 / ((n + 2 : ℕ) : ℝ)))
      (fun x ↦ a (Fin.last (n + 1)) x ^ (1 / ((n + 2 : ℕ) : ℝ))) hpq
    have h1 : ∀ x,
        ((∏ j : Fin (n + 1), a (Fin.castSucc j) x) ^ (1 / ((n + 2 : ℕ) : ℝ))) ^ pH =
          (∏ j : Fin (n + 1), a (Fin.castSucc j) x) ^ (1 / ((n + 1 : ℕ) : ℝ)) := fun x ↦ by
      rw [← ENNReal.rpow_mul]; congr 1
      simp only [pH]; field_simp [hn1.ne', hn2.ne']
    have h2 : ∀ x,
        (a (Fin.last (n + 1)) x ^ (1 / ((n + 2 : ℕ) : ℝ))) ^ qH = a (Fin.last (n + 1)) x :=
      fun x ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hn2.ne', ENNReal.rpow_one]
    simp_rw [h1, h2] at hhold
    have hih := finset_sum_prod_rpow_le s n (fun j x ↦ a (Fin.castSucc j) x)
    have hih_pow := ENNReal.rpow_le_rpow hih (one_div_nonneg.2 hpq.pos.le)
    rw [← ENNReal.prod_rpow_of_nonneg (one_div_nonneg.2 hpq.pos.le)] at hih_pow
    have hprod_eq :
        ∏ j : Fin (n + 1),
          ((∑ x ∈ s, a (Fin.castSucc j) x) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (1 / pH) =
        ∏ j : Fin (n + 1), (∑ x ∈ s, a (Fin.castSucc j) x) ^ (1 / ((n + 2 : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← ENNReal.rpow_mul]; congr 1
      simp only [pH]; field_simp [hn1.ne', hn2.ne']
    rw [hprod_eq] at hih_pow
    rw [Fin.prod_univ_castSucc]
    exact hhold.trans (mul_le_mul_left hih_pow _)

/-- Generalized Hölder inequality for `Fin (n + 1)` products over a countable `tsum` in
`ℝ≥0∞`. -/
lemma tsum_prod_rpow_le {ι : Type*} :
    ∀ (n : ℕ) (a : Fin (n + 1) → ι → ℝ≥0∞),
      ∑' x : ι, (∏ j : Fin (n + 1), a j x) ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤
        ∏ j : Fin (n + 1), (∑' x : ι, a j x) ^ (1 / ((n + 1 : ℕ) : ℝ))
  | n, a => by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ (finset_sum_prod_rpow_le s n a).trans ?_
    refine Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (sum_le_tsum s) ?_
    positivity

/-- Finite discrete Minkowski inequality for `p ≥ 2` in `ℝ≥0∞`. -/
lemma finset_rpow_sum_swap_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) {p : ℝ}
    (hp : 2 ≤ p) (h : ι → κ → ℝ≥0∞) :
    (∑ x ∈ s, (∑ y ∈ t, h x y ^ (2 / p)) ^ (p / 2)) ^ (1 / p) ≤
      (∑ y ∈ t, (∑ x ∈ s, h x y) ^ (2 / p)) ^ (1 / (2 : ℝ)) := by
  let e : {x // x ∈ s} ≃ Fin s.card := s.equivFin
  let h' : Fin s.card → κ → ℝ≥0∞ := fun m y ↦ h (e.symm m).1 y
  have hswap := tsum_finset_rpow_swap_le t hp h'
  have hlhs : (∑' m : Fin s.card, (∑ y ∈ t, h' m y ^ (2 / p)) ^ (p / 2)) =
      ∑ x ∈ s, (∑ y ∈ t, h x y ^ (2 / p)) ^ (p / 2) := by
    rw [tsum_fintype, ← Finset.sum_attach s (fun x ↦ (∑ y ∈ t, h x y ^ (2 / p)) ^ (p / 2))]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hrhs : ∀ y ∈ t, (∑' m : Fin s.card, h' m y) = ∑ x ∈ s, h x y := fun y _ ↦ by
    rw [tsum_fintype, ← Finset.sum_attach s (fun x ↦ h x y)]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [hlhs] at hswap
  refine hswap.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun y hy ↦ by rw [hrhs y hy]

/-- Constant for comparing weighted `L²_#` averages to weighted `L^{p_c}_#` averages on a cube. -/
noncomputable def weightL2ToLpcConst (d : ℕ) (E : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E) ^
    (1 - 2 / paraboloidCritReal d)

/-- Finiteness of `weightL2ToLpcConst d E` for `1 ≤ d` and `d + 1 < E`. -/
lemma weightL2ToLpcConst_ne_top {d : ℕ} (hd : 1 ≤ d) {E : ℝ}
    (hE : ((d + 1 : ℕ) : ℝ) < E) :
    weightL2ToLpcConst d E ≠ ∞ := by
  have hpc2 : 2 < paraboloidCritReal d := paraboloidCritReal_gt_two hd
  have hexp : 0 ≤ 1 - 2 / paraboloidCritReal d := by
    rw [sub_nonneg, div_le_one (zero_lt_two.trans hpc2)]
    exact hpc2.le
  exact ENNReal.rpow_ne_top_of_nonneg hexp
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (latticeSumConst_ne_top hE))

/-- Weighted `L²_# ≤ C * L^{p_c}_#` Hölder comparison on `pbdWeight E c R`. -/
lemma lintegral_sq_polyWeight_le_lpc {d : ℕ} (hd : 1 ≤ d) {E R : ℝ}
    (hE : ((d + 1 : ℕ) : ℝ) < E) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin (d + 1)))
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hf : AEStronglyMeasurable f volume) :
    ENNReal.ofReal ((R ^ (d + 1))⁻¹) *
        ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * pbdWeight E c R x ≤
      weightL2ToLpcConst d E *
        (ENNReal.ofReal ((R ^ (d + 1))⁻¹) *
          ∫⁻ x, ‖f x‖ₑ ^ paraboloidCritReal d * pbdWeight E c R x) ^
            (2 / paraboloidCritReal d) := by
  have hE0 : 0 ≤ E := (Nat.cast_pos.2 (Nat.succ_pos d)).le.trans hE.le
  set pc : ℝ := paraboloidCritReal d
  have hpc2 : 2 < pc := paraboloidCritReal_gt_two hd
  have hpc0 : 0 < pc := zero_lt_two.trans hpc2
  set pH : ℝ := pc / 2
  set qH : ℝ := pc / (pc - 2)
  have hpq : pH.HolderConjugate qH := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · simp only [pH]; rw [one_lt_div zero_lt_two]; exact hpc2
    · simp only [pH, qH]; field_simp [hpc0.ne', (sub_pos.2 hpc2).ne']; ring
  have h1q : 1 / qH = 1 - 2 / pc := by
    simp only [qH]; field_simp [hpc0.ne', (sub_pos.2 hpc2).ne']
  have h1p : 1 / pH = 2 / pc := by
    simp only [pH]; field_simp [hpc0.ne']
  let μ : Measure (EuclideanSpace ℝ (Fin (d + 1))) := polyMeasure E c R
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    ((hf.mono_ac (withDensity_absolutelyContinuous volume _)).eNorm.pow_const (2 : ℝ))
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hmeas_w : AEMeasurable (pbdWeight E c R) volume :=
    (measurable_polyWeight E c hR).aemeasurable
  have hlhs_eq : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * (1 : ℝ≥0∞) ∂μ =
      ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * pbdWeight E c R x := by
    simp only [mul_one, μ, polyMeasure_def]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hmeas_w (hf.eNorm.pow_const (2 : ℝ))]
    exact lintegral_congr fun x ↦ mul_comm _ _
  have hp_eq : ∫⁻ x, (‖f x‖ₑ ^ (2 : ℝ)) ^ pH ∂μ =
      ∫⁻ x, ‖f x‖ₑ ^ pc * pbdWeight E c R x := by
    have hpow : ∀ x, (‖f x‖ₑ ^ (2 : ℝ)) ^ pH = ‖f x‖ₑ ^ pc := fun x ↦ by
      rw [← ENNReal.rpow_mul, show (2 : ℝ) * pH = pc by simp only [pH]; ring]
    simp_rw [hpow, μ, polyMeasure_def]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hmeas_w (hf.eNorm.pow_const pc)]
    exact lintegral_congr fun x ↦ mul_comm _ _
  have hq_eq : ∫⁻ _x, (1 : ℝ≥0∞) ^ qH ∂μ = ∫⁻ x, pbdWeight E c R x := by
    simp [μ, polyMeasure_def]
  simp only [Pi.mul_apply] at hhold
  rw [hlhs_eq, hp_eq, hq_eq, h1p, h1q] at hhold
  have hw_le : ENNReal.ofReal ((R ^ (d + 1))⁻¹) * ∫⁻ x, pbdWeight E c R x ≤
      ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E := by
    have h1 := mul_le_mul_right (lintegral_polyWeight_le hE0 c hR)
      (ENNReal.ofReal ((R ^ (d + 1))⁻¹))
    have hcan : ENNReal.ofReal ((R ^ (d + 1))⁻¹) * ENNReal.ofReal (R ^ (d + 1)) = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 (pow_pos hR (d + 1)).le),
        inv_mul_cancel₀ (pow_ne_zero (d + 1) hR.ne'), ENNReal.ofReal_one]
    calc ENNReal.ofReal ((R ^ (d + 1))⁻¹) * ∫⁻ x, pbdWeight E c R x
        ≤ ENNReal.ofReal ((R ^ (d + 1))⁻¹) *
            (ENNReal.ofReal (R ^ (d + 1)) * ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
              latticeSumConst (d + 1) E) := h1
      _ = (ENNReal.ofReal ((R ^ (d + 1))⁻¹) * ENNReal.ofReal (R ^ (d + 1))) *
            (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) *
              latticeSumConst (d + 1) E) := by ring
      _ = ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E := by
            rw [hcan, one_mul]
  set Rinv : ℝ≥0∞ := ENNReal.ofReal ((R ^ (d + 1))⁻¹)
  have hRsplit : Rinv = Rinv ^ (2 / pc) * Rinv ^ (1 - 2 / pc) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by
      rw [sub_nonneg, div_le_one hpc0]; exact hpc2.le), add_sub_cancel, ENNReal.rpow_one]
  calc Rinv * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * pbdWeight E c R x
      ≤ Rinv * ((∫⁻ x, ‖f x‖ₑ ^ pc * pbdWeight E c R x) ^ (2 / pc) *
          (∫⁻ x, pbdWeight E c R x) ^ (1 - 2 / pc)) := mul_le_mul_right hhold _
    _ = (Rinv * ∫⁻ x, pbdWeight E c R x) ^ (1 - 2 / pc) *
          (Rinv * ∫⁻ x, ‖f x‖ₑ ^ pc * pbdWeight E c R x) ^ (2 / pc) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by rw [sub_nonneg, div_le_one hpc0]; exact hpc2.le),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        conv_lhs => rw [hRsplit]
        ring
    _ ≤ weightL2ToLpcConst d E *
          (Rinv * ∫⁻ x, ‖f x‖ₑ ^ pc * pbdWeight E c R x) ^ (2 / pc) := by
        refine mul_le_mul_left ?_ _
        exact ENNReal.rpow_le_rpow hw_le (by rw [sub_nonneg, div_le_one hpc0]; exact hpc2.le)

end CriticalInequalities

/-! ### Dyadic-square scale hierarchy, cube tilings, and cap subdivisions -/

section ScaleHierarchy

/-- Scale `L_k = K ^ (2 ^ k)` at ball-inflation step `k`. -/
def scaleL (K k : ℕ) : ℕ := K ^ (2 ^ k)

/-- Definitional formula `scaleL K k = K ^ (2 ^ k)`. -/
lemma scaleL_eq (K k : ℕ) : scaleL K k = K ^ (2 ^ k) := rfl

/-- Top frequency scale `N = K ^ (2 ^ s) * m` divisible by `K ^ (2 ^ s)`. -/
def topScale (K s m : ℕ) : ℕ := scaleL K s * m

/-- Remaining rescaling factor `N / L_k = K ^ (2 ^ s - 2 ^ k) * m` for `k ≤ s`. -/
def remScale (K s m k : ℕ) : ℕ := K ^ (2 ^ s - 2 ^ k) * m

/-- Number of `L_k`-subcubes per coordinate tiling an `N²`-cube: `N² / L_k`. -/
def tileCount (K s m k : ℕ) : ℕ := K ^ (2 ^ (s + 1) - 2 ^ k) * m ^ 2

/-- Base scale identity `scaleL K 0 = K`. -/
@[simp] lemma scaleL_zero (K : ℕ) : scaleL K 0 = K := by simp [scaleL]

/-- Positivity `1 ≤ scaleL K k` whenever `1 ≤ K`. -/
lemma scaleL_pos {K : ℕ} (hK : 1 ≤ K) (k : ℕ) : 1 ≤ scaleL K k :=
  Nat.one_le_pow _ _ hK

/-- Squaring recurrence `scaleL K (k + 1) = scaleL K k * scaleL K k`. -/
lemma scaleL_succ (K k : ℕ) : scaleL K (k + 1) = scaleL K k * scaleL K k := by
  simp only [scaleL, pow_succ, mul_two, pow_add]

/-- Square identity `(scaleL K k) ^ 2 = scaleL K (k + 1)`. -/
lemma scaleL_sq (K k : ℕ) : (scaleL K k) ^ 2 = scaleL K (k + 1) := by
  rw [sq, scaleL_succ]

/-- Positivity `1 ≤ topScale K s m` whenever `1 ≤ K` and `1 ≤ m`. -/
lemma topScale_pos {K m : ℕ} (hK : 1 ≤ K) (s : ℕ) (hm : 1 ≤ m) :
    1 ≤ topScale K s m :=
  Nat.mul_pos (scaleL_pos hK s) hm

/-- Positivity `1 ≤ remScale K s m k` whenever `1 ≤ K` and `1 ≤ m`. -/
lemma remScale_pos {K m : ℕ} (hK : 1 ≤ K) (s : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    1 ≤ remScale K s m k :=
  Nat.mul_pos (Nat.one_le_pow _ _ hK) hm

/-- Positivity `1 ≤ tileCount K s m k` whenever `1 ≤ K` and `1 ≤ m`. -/
lemma tileCount_pos {K m : ℕ} (hK : 1 ≤ K) (s : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    1 ≤ tileCount K s m k :=
  Nat.mul_pos (Nat.one_le_pow _ _ hK) (Nat.one_le_pow _ _ hm)

/-- Factorization `scaleL K k * remScale K s m k = topScale K s m` for `k ≤ s`. -/
lemma scaleL_mul_remScale {K s m k : ℕ} (hk : k ≤ s) :
    scaleL K k * remScale K s m k = topScale K s m := by
  have hle : 2 ^ k ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hk
  simp only [scaleL, remScale, topScale, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

/-- Terminal remaining scale identity `remScale K s m s = m`. -/
lemma remScale_self (K s m : ℕ) : remScale K s m s = m := by
  simp [remScale]

/-- One-step factorization `scaleL K k * remScale K s m (k + 1) = remScale K s m k` for `k < s`. -/
lemma scaleL_mul_remScale_succ {K s m k : ℕ} (hk : k < s) :
    scaleL K k * remScale K s m (k + 1) = remScale K s m k := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hk
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  have hsub : 2 ^ k + (2 ^ s - 2 ^ (k + 1)) = 2 ^ s - 2 ^ k := by
    rw [h2] at hle ⊢
    generalize 2 ^ k = a at hle ⊢
    generalize 2 ^ s = b at hle ⊢
    omega
  simp only [scaleL, remScale, ← mul_assoc, ← pow_add, hsub]

/-- Spatial tiling identity `scaleL K k * tileCount K s m k = (topScale K s m) ^ 2` for `k ≤ s`. -/
lemma scaleL_mul_tileCount {K s m k : ℕ} (hk : k ≤ s) :
    scaleL K k * tileCount K s m k = (topScale K s m) ^ 2 := by
  have hle : 2 ^ k ≤ 2 ^ (s + 1) :=
    Nat.pow_le_pow_right (by omega) (hk.trans (Nat.le_succ s))
  simp only [scaleL, tileCount, topScale, mul_pow, ← mul_assoc, ← pow_add,
    Nat.add_sub_of_le hle]
  rw [← pow_mul, mul_comm (2 ^ s), ← pow_succ']

/-- Hierarchical tile refinement `tileCount K s m (k + 1) * scaleL K k = tileCount K s m k`
for `k ≤ s`. -/
lemma tileCount_succ_mul_scaleL {K s m k : ℕ} (hk : k ≤ s) :
    tileCount K s m (k + 1) * scaleL K k = tileCount K s m k := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (s + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hk)
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  have hsub : (2 ^ (s + 1) - 2 ^ (k + 1)) + 2 ^ k = 2 ^ (s + 1) - 2 ^ k := by
    rw [h2] at hle ⊢
    generalize 2 ^ k = a at hle ⊢
    generalize 2 ^ (s + 1) = b at hle ⊢
    omega
  simp only [tileCount, scaleL]
  calc K ^ (2 ^ (s + 1) - 2 ^ (k + 1)) * m ^ 2 * K ^ (2 ^ k)
      = K ^ (2 ^ (s + 1) - 2 ^ (k + 1)) * K ^ (2 ^ k) * m ^ 2 := by ring
    _ = K ^ (2 ^ (s + 1) - 2 ^ k) * m ^ 2 := by rw [← pow_add, hsub]

/-- Top-scale caps `θ : Fin d → Fin (topScale K s m)` contained in scale-`k` cap `τ`. -/
def topSubCaps {d : ℕ} (K s m k : ℕ) (τ : Fin d → Fin (scaleL K k)) :
    Finset (Fin d → Fin (topScale K s m)) :=
  Finset.univ.filter fun θ ↦ ∀ i : Fin d, (θ i : ℕ) / remScale K s m k = (τ i : ℕ)

/-- Scale-`(k + 1)` subcaps `τ'` contained in scale-`k` cap `τ`. -/
def nextSubCaps {d : ℕ} (K k : ℕ) (τ : Fin d → Fin (scaleL K k)) :
    Finset (Fin d → Fin (scaleL K (k + 1))) :=
  Finset.univ.filter fun τ' ↦ ∀ i : Fin d, (τ' i : ℕ) / scaleL K k = (τ i : ℕ)

/-- Scale-`k` descendant caps `τ` contained in an initial scale-`0` cap `Ω : Fin d → Fin K`. -/
def descCaps {d : ℕ} (K k : ℕ) (Ω : Fin d → Fin K) :
    Finset (Fin d → Fin (scaleL K k)) :=
  Finset.univ.filter fun τ ↦ ∀ i : Fin d, (τ i : ℕ) / K ^ (2 ^ k - 1) = (Ω i : ℕ)

/-- Sum of top-scale cap functions `f θ` over all `θ` inside scale-`k` cap `τ`. -/
def capSum {d : ℕ} (K s m k : ℕ)
    (f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (τ : Fin d → Fin (scaleL K k)) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
  ∑ θ ∈ topSubCaps K s m k τ, f θ

/-- At scale `0`, `descCaps K 0 Ω` is the singleton containing `Ω` cast along `scaleL_zero K`. -/
@[simp] lemma descCaps_zero {d K : ℕ} (Ω : Fin d → Fin K) :
    descCaps K 0 Ω = {fun i ↦ Fin.cast (scaleL_zero K).symm (Ω i)} := by
  ext τ
  simp only [descCaps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    pow_zero, Nat.sub_self, Nat.div_one]
  constructor
  · intro h; ext i; exact h i
  · intro h i; subst h; simp

/-- At the terminal scale `k = s`, `topSubCaps K s m s τ` consists of top-scale caps with quotient
`τ` modulo `m`. -/
lemma topSubCaps_self {d K s m : ℕ}
    (τ : Fin d → Fin (scaleL K s)) :
    topSubCaps K s m s τ =
      Finset.univ.filter fun θ : Fin d → Fin (topScale K s m) ↦
        ∀ i : Fin d, (θ i : ℕ) / m = (τ i : ℕ) := by
  ext θ; simp [topSubCaps, remScale_self]

/-- Distinct scale-`k` caps have disjoint top-scale subcap families. -/
lemma topSubCaps_disjoint {d K s m k : ℕ} {τ₁ τ₂ : Fin d → Fin (scaleL K k)}
    (hne : τ₁ ≠ τ₂) :
    Disjoint (topSubCaps K s m k τ₁) (topSubCaps K s m k τ₂) := by
  refine Finset.disjoint_left.2 fun θ h₁ h₂ ↦ hne ?_
  have h1 := (Finset.mem_filter.1 h₁).2
  have h2 := (Finset.mem_filter.1 h₂).2
  ext i
  exact (h1 i).symm.trans (h2 i)

/-- Distinct scale-`k` caps have disjoint scale-`(k + 1)` subcap families. -/
lemma nextSubCaps_disjoint {d K k : ℕ} {τ₁ τ₂ : Fin d → Fin (scaleL K k)}
    (hne : τ₁ ≠ τ₂) :
    Disjoint (nextSubCaps K k τ₁) (nextSubCaps K k τ₂) := by
  refine Finset.disjoint_left.2 fun τ' h₁ h₂ ↦ hne ?_
  have h1 := (Finset.mem_filter.1 h₁).2
  have h2 := (Finset.mem_filter.1 h₂).2
  ext i
  exact (h1 i).symm.trans (h2 i)

/-- Partitioning `topSubCaps K s m k τ` into `topSubCaps K s m (k + 1)` over `nextSubCaps K k τ`
for `k < s`. -/
lemma biUnion_nextSubCaps_topSubCaps {d K s m k : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (hk : k < s)
    (τ : Fin d → Fin (scaleL K k)) :
    (nextSubCaps K k τ).biUnion (topSubCaps K s m (k + 1)) = topSubCaps K s m k τ := by
  ext θ
  simp only [Finset.mem_biUnion, nextSubCaps, topSubCaps, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨τ', hτ', hθ⟩ i
    rw [← scaleL_mul_remScale_succ hk, mul_comm, ← Nat.div_div_eq_div_mul, hθ i, hτ' i]
  · intro hθ
    have hrem : 0 < remScale K s m (k + 1) := remScale_pos hK s hm (k + 1)
    have hlt : ∀ i : Fin d,
        (θ i : ℕ) / remScale K s m (k + 1) < scaleL K (k + 1) := fun i ↦ by
      rw [Nat.div_lt_iff_lt_mul hrem, scaleL_mul_remScale (Nat.succ_le_of_lt hk)]
      exact (θ i).isLt
    refine ⟨fun i ↦ ⟨(θ i : ℕ) / remScale K s m (k + 1), hlt i⟩,
      fun i ↦ ?_, fun _ ↦ rfl⟩
    dsimp only
    rw [Nat.div_div_eq_div_mul, mul_comm, scaleL_mul_remScale_succ hk]
    exact hθ i

/-- Splitting a scale-`k` cap sum into the sum of its scale-`(k + 1)` child cap sums. -/
lemma capSum_eq_sum_nextSubCaps {d K s m k : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (hk : k < s)
    (f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (τ : Fin d → Fin (scaleL K k)) :
    capSum K s m k f τ = ∑ τ' ∈ nextSubCaps K k τ, capSum K s m (k + 1) f τ' := by
  simp only [capSum, ← biUnion_nextSubCaps_topSubCaps hK hm hk τ]
  exact Finset.sum_biUnion fun τ₁ _ τ₂ _ hne ↦ topSubCaps_disjoint hne

/-- Refining `descCaps K k Ω` by `nextSubCaps K k` yields `descCaps K (k + 1) Ω`. -/
lemma biUnion_descCaps_nextSubCaps {d K k : ℕ} (hK : 1 ≤ K) (Ω : Fin d → Fin K) :
    (descCaps K k Ω).biUnion (nextSubCaps K k) = descCaps K (k + 1) Ω := by
  ext τ'
  simp only [Finset.mem_biUnion, descCaps, nextSubCaps, Finset.mem_filter, Finset.mem_univ,
    true_and]
  have hpow : scaleL K k * K ^ (2 ^ k - 1) = K ^ (2 ^ (k + 1) - 1) := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
      rw [pow_succ, mul_two]; omega
    simp only [scaleL, ← pow_add, h2]
  constructor
  · rintro ⟨τ, hτ, hτ'⟩ i
    rw [← hpow, ← Nat.div_div_eq_div_mul, hτ' i, hτ i]
  · intro hτ'
    have hLpos : 0 < scaleL K k := scaleL_pos hK k
    have hlt : ∀ i : Fin d, (τ' i : ℕ) / scaleL K k < scaleL K k := fun i ↦ by
      rw [Nat.div_lt_iff_lt_mul hLpos, ← scaleL_succ]
      exact (τ' i).isLt
    refine ⟨fun i ↦ ⟨(τ' i : ℕ) / scaleL K k, hlt i⟩, fun i ↦ ?_, fun _ ↦ rfl⟩
    dsimp only
    rw [Nat.div_div_eq_div_mul, hpow]
    exact hτ' i

/-- The union of `topSubCaps K s m k` over `descCaps K k Ω` equals the scale-`0` top-scale
subcap set of `Ω`. -/
lemma biUnion_descCaps_topSubCaps {d K s m k : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (hk : k ≤ s)
    (Ω : Fin d → Fin K) :
    (descCaps K k Ω).biUnion (topSubCaps K s m k) =
      topSubCaps K s m 0 (fun i ↦ Fin.cast (scaleL_zero K).symm (Ω i)) := by
  induction k with
  | zero =>
    rw [descCaps_zero, Finset.singleton_biUnion]
  | succ k ih =>
    have hk' : k < s := hk
    rw [← biUnion_descCaps_nextSubCaps hK Ω, Finset.biUnion_biUnion]
    trans (descCaps K k Ω).biUnion (topSubCaps K s m k)
    · refine Finset.biUnion_congr rfl fun τ _ ↦ biUnion_nextSubCaps_topSubCaps hK hm hk' τ
    · exact ih hk'.le

/-- Every top-scale paraboloid cap `θ ∈ topSubCaps K s m k τ` is contained in the scale-`k`
paraboloid cap `τ`. -/
lemma paraboloidCap_topSubCaps_subset {d K s m k : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (hk : k ≤ s)
    {τ : Fin d → Fin (scaleL K k)} {θ : Fin d → Fin (topScale K s m)}
    (hθ : θ ∈ topSubCaps K s m k τ) :
    paraboloidCap d (topScale K s m) θ ⊆ paraboloidCap d (scaleL K k) τ := by
  have hdiv := (Finset.mem_filter.1 hθ).2
  have hLpos : (0 : ℝ) < scaleL K k := Nat.cast_pos.2 (scaleL_pos hK k)
  have hRpos : (0 : ℝ) < remScale K s m k := Nat.cast_pos.2 (remScale_pos hK s hm k)
  have hNR : (topScale K s m : ℝ) = (scaleL K k : ℝ) * (remScale K s m k : ℝ) := by
    exact_mod_cast (scaleL_mul_remScale hk).symm
  intro ξ hξ
  rw [mem_paraboloidCap_iff] at hξ ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hq := hdiv i
    have hlo_nat : (τ i : ℕ) * remScale K s m k ≤ (θ i : ℕ) := by
      rw [← hq]; exact Nat.div_mul_le_self _ _
    have hhi_nat : (θ i : ℕ) + 1 ≤ ((τ i : ℕ) + 1) * remScale K s m k := by
      have h1 := Nat.lt_div_mul_add (a := (θ i : ℕ)) (b := remScale K s m k)
        (remScale_pos hK s hm k)
      rw [hq] at h1
      have h2 : (τ i : ℕ) * remScale K s m k + remScale K s m k =
          ((τ i : ℕ) + 1) * remScale K s m k := by ring
      omega
    have hloR : ((τ i : ℕ) : ℝ) / (scaleL K k : ℝ) ≤
        ((θ i : ℕ) : ℝ) / (topScale K s m : ℝ) := by
      rw [hNR, div_le_div_iff₀ hLpos (mul_pos hLpos hRpos)]
      have hcast : ((τ i : ℕ) : ℝ) * (remScale K s m k : ℝ) ≤ ((θ i : ℕ) : ℝ) := by
        exact_mod_cast hlo_nat
      nlinarith
    have hhiR : (((θ i : ℕ) + 1 : ℕ) : ℝ) / (topScale K s m : ℝ) ≤
        (((τ i : ℕ) + 1 : ℕ) : ℝ) / (scaleL K k : ℝ) := by
      rw [hNR, div_le_div_iff₀ (mul_pos hLpos hRpos) hLpos]
      have hcast : (((θ i : ℕ) + 1 : ℕ) : ℝ) ≤
          (((τ i : ℕ) + 1 : ℕ) : ℝ) * (remScale K s m k : ℝ) := by
        exact_mod_cast hhi_nat
      nlinarith
    exact ⟨hloR.trans (hξ.1 i).1, (hξ.1 i).2.trans_le hhiR⟩
  · have hLleN : (scaleL K k : ℝ) ≤ (topScale K s m : ℝ) := by
      have h1 : 1 ≤ remScale K s m k := remScale_pos hK s hm k
      have h1R : (1 : ℝ) ≤ remScale K s m k := by exact_mod_cast h1
      nlinarith
    have hsq : ((topScale K s m : ℝ)⁻¹) ^ 2 ≤ ((scaleL K k : ℝ)⁻¹) ^ 2 := by
      gcongr
    exact hξ.2.trans hsq

/-- Fourier support inclusion for `capSum K s m k f τ` inside `paraboloidCap d (scaleL K k) τ`. -/
lemma capSum_mem_fourierSupportedIn {d K s m k : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (hk : k ≤ s)
    {f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ∀ θ, f θ ∈ fourierSupportedIn (paraboloidCap d (topScale K s m) θ))
    (τ : Fin d → Fin (scaleL K k)) :
    capSum K s m k f τ ∈ fourierSupportedIn (paraboloidCap d (scaleL K k) τ) :=
  sum_mem_fourierSupportedIn fun θ hθ ↦
    fourierSupportedIn_mono (paraboloidCap_topSubCaps_subset hK hm hk hθ) (hf θ)

/-- Lower-corner center `k_i / M` of a grid cap `k : Fin d → Fin M` in `[0, 1]^d`. -/
noncomputable def gridCapCenter {d M : ℕ} (k : Fin d → Fin M) : Fin d → ℝ :=
  fun i ↦ ((k i : ℕ) : ℝ) / (M : ℝ)

/-- Coordinatewise evaluation formula for `gridCapCenter`. -/
@[simp] lemma gridCapCenter_apply {d M : ℕ} (k : Fin d → Fin M) (i : Fin d) :
    gridCapCenter k i = ((k i : ℕ) : ℝ) / (M : ℝ) := rfl

/-- Every coordinate of `gridCapCenter k` has absolute value at most `1` for `1 ≤ M`. -/
lemma abs_gridCapCenter_le_one {d M : ℕ} (hM : 1 ≤ M) (k : Fin d → Fin M) (i : Fin d) :
    |gridCapCenter k i| ≤ 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [gridCapCenter_apply, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hMpos.le),
    div_le_one hMpos]
  exact_mod_cast (k i).isLt.le

/-- Parabolic frequency rescaling centered at `gridCapCenter τ` with scale `(scaleL K k)⁻¹` maps
every subcap `θ ∈ topSubCaps K s m k τ` into the corresponding `remScale K s m k` cap. -/
lemma paraboloidFreqMap_topSubCaps {d K s m k : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (hk : k ≤ s)
    {τ : Fin d → Fin (scaleL K k)} {θ : Fin d → Fin (topScale K s m)}
    (hθ : θ ∈ topSubCaps K s m k τ) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ paraboloidCap d (topScale K s m) θ) :
    paraboloidFreqMap (gridCapCenter τ) ((scaleL K k : ℝ)⁻¹) ξ ∈
      paraboloidCap d (remScale K s m k)
        (fun i ↦
          ⟨(θ i : ℕ) % remScale K s m k, Nat.mod_lt _ (remScale_pos hK s hm k)⟩) := by
  have hdiv := (Finset.mem_filter.1 hθ).2
  have hLpos : (0 : ℝ) < scaleL K k := Nat.cast_pos.2 (scaleL_pos hK k)
  have hRpos : (0 : ℝ) < remScale K s m k := Nat.cast_pos.2 (remScale_pos hK s hm k)
  have hNR : (topScale K s m : ℝ) = (scaleL K k : ℝ) * (remScale K s m k : ℝ) := by
    exact_mod_cast (scaleL_mul_remScale hk).symm
  rw [mem_paraboloidCap_iff] at hξ ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [paraboloidFreqMap_castSucc, inv_inv, gridCapCenter_apply]
    have hdm :
        (θ i : ℕ) = remScale K s m k * (τ i : ℕ) + (θ i : ℕ) % remScale K s m k := by
      rw [← hdiv i, Nat.div_add_mod]
    have hdmR : ((θ i : ℕ) : ℝ) =
        (remScale K s m k : ℝ) * ((τ i : ℕ) : ℝ) +
          (((θ i : ℕ) % remScale K s m k : ℕ) : ℝ) := by
      exact_mod_cast hdm
    have hlo : (((θ i : ℕ) % remScale K s m k : ℕ) : ℝ) / (remScale K s m k : ℝ) =
        (scaleL K k : ℝ) * (((θ i : ℕ) : ℝ) / (topScale K s m : ℝ) -
          ((τ i : ℕ) : ℝ) / (scaleL K k : ℝ)) := by
      rw [hNR, hdmR]; field_simp [hLpos.ne', hRpos.ne']; ring
    have hhi : (((θ i : ℕ) % remScale K s m k + 1 : ℕ) : ℝ) / (remScale K s m k : ℝ) =
        (scaleL K k : ℝ) * ((((θ i : ℕ) + 1 : ℕ) : ℝ) / (topScale K s m : ℝ) -
          ((τ i : ℕ) : ℝ) / (scaleL K k : ℝ)) := by
      rw [hNR]; push_cast; rw [hdmR]; field_simp [hLpos.ne', hRpos.ne']; ring
    constructor
    · rw [hlo]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hξ.1 i).1 _) hLpos.le
    · rw [hhi]; exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hξ.1 i).2 _) hLpos
  · rw [paraboloidFreqMap_height, inv_pow, inv_inv, abs_mul,
      abs_of_pos (pow_pos hLpos 2)]
    calc (scaleL K k : ℝ) ^ 2 * |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2|
        ≤ (scaleL K k : ℝ) ^ 2 * ((topScale K s m : ℝ)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hξ.2 (pow_pos hLpos 2).le
      _ = ((remScale K s m k : ℝ)⁻¹) ^ 2 := by
          rw [hNR]; field_simp [hLpos.ne', hRpos.ne']

/-- Every descendant cap center `gridCapCenter τ` for `τ ∈ descCaps K k Ω` lies in the
coordinate interval `[Ω_i / K, (Ω_i + 1) / K]`. -/
lemma gridCapCenter_mem_omega_of_mem_descCaps {d K k : ℕ} (hK : 1 ≤ K) {Ω : Fin d → Fin K}
    {τ : Fin d → Fin (scaleL K k)} (hτ : τ ∈ descCaps K k Ω) (i : Fin d) :
    ((Ω i : ℕ) : ℝ) / (K : ℝ) ≤ gridCapCenter τ i ∧
      gridCapCenter τ i ≤ (((Ω i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ) := by
  have hdiv := (Finset.mem_filter.1 hτ).2 i
  set q : ℕ := K ^ (2 ^ k - 1)
  have hqpos : 1 ≤ q := Nat.one_le_pow _ _ hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hqRpos : (0 : ℝ) < q := Nat.cast_pos.2 hqpos
  have hL_eq : scaleL K k = K * q := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : (2 ^ k - 1) + 1 = 2 ^ k := by omega
    dsimp only [q]
    rw [scaleL, ← pow_succ', h2]
  have hLR : (scaleL K k : ℝ) = (K : ℝ) * (q : ℝ) := by exact_mod_cast hL_eq
  have hlo_nat : (Ω i : ℕ) * q ≤ (τ i : ℕ) := by
    rw [← hdiv]; exact Nat.div_mul_le_self _ _
  have hhi_nat : (τ i : ℕ) ≤ ((Ω i : ℕ) + 1) * q := by
    have := Nat.lt_div_mul_add (a := (τ i : ℕ)) (b := q) hqpos
    rw [hdiv] at this
    have hadd : (Ω i : ℕ) * q + q = ((Ω i : ℕ) + 1) * q := by ring
    omega
  simp only [gridCapCenter_apply]
  constructor
  · rw [hLR, div_le_div_iff₀ hKpos (mul_pos hKpos hqRpos)]
    have hc : ((Ω i : ℕ) : ℝ) * (q : ℝ) ≤ ((τ i : ℕ) : ℝ) := by exact_mod_cast hlo_nat
    nlinarith
  · rw [hLR, div_le_div_iff₀ (mul_pos hKpos hqRpos) hKpos]
    have hc : ((τ i : ℕ) : ℝ) ≤ (((Ω i : ℕ) + 1 : ℕ) : ℝ) * (q : ℝ) := by
      exact_mod_cast hhi_nat
    nlinarith

/-- Exact cube-tiling bijection splitting `tileCount K s m k` into
`tileCount K s m (k + 1)` outer cubes and `scaleL K k` inner subcubes per coordinate. -/
def tileSplitEquiv {d K s m k : ℕ} (hk : k ≤ s) :
    ((Fin (d + 1) → Fin (tileCount K s m (k + 1))) ×
      (Fin (d + 1) → Fin (scaleL K k))) ≃
      (Fin (d + 1) → Fin (tileCount K s m k)) where
  toFun p i := finCongr (tileCount_succ_mul_scaleL hk) (finProdFinEquiv (p.1 i, p.2 i))
  invFun u :=
    (fun i ↦ (finProdFinEquiv.symm (finCongr (tileCount_succ_mul_scaleL hk).symm (u i))).1,
     fun i ↦ (finProdFinEquiv.symm (finCongr (tileCount_succ_mul_scaleL hk).symm (u i))).2)
  left_inv p := by
    ext i <;> simp
  right_inv u := by
    ext i
    simp [Nat.mod_add_div]

/-- Affine subcube-center compatibility for `tileSplitEquiv`. -/
lemma tileSplitEquiv_center {d K s m k : ℕ} (hk : k ≤ s)
    (c_Q : EuclideanSpace ℝ (Fin (d + 1)))
    (v : Fin (d + 1) → Fin (tileCount K s m (k + 1)))
    (w : Fin (d + 1) → Fin (scaleL K k)) :
    c_Q + (scaleL K (k + 1) : ℝ) • toEuclidNat v + (scaleL K k : ℝ) • toEuclidNat w =
      c_Q + (scaleL K k : ℝ) • toEuclidNat (tileSplitEquiv hk (v, w)) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclidNat_apply, tileSplitEquiv,
    Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, finProdFinEquiv]
  have hL : (scaleL K (k + 1) : ℝ) = (scaleL K k : ℝ) * (scaleL K k : ℝ) := by
    exact_mod_cast scaleL_succ K k
  rw [hL]
  push_cast
  ring

end ScaleHierarchy

/-- Definitional sum expansion for `capSum`. -/
lemma capSum_eq_sum {d : ℕ} (K s m k : ℕ)
    (f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (τ : Fin d → Fin (scaleL K k)) :
    capSum K s m k f τ = ∑ θ ∈ topSubCaps K s m k τ, f θ := rfl

/-- Coordinatewise quotient identity for a top-scale cap `θ ∈ topSubCaps K s m k τ`. -/
lemma topSubCaps_div_eq {d K s m k : ℕ} {τ : Fin d → Fin (scaleL K k)}
    {θ : Fin d → Fin (topScale K s m)} (hθ : θ ∈ topSubCaps K s m k τ) (i : Fin d) :
    (θ i : ℕ) / remScale K s m k = (τ i : ℕ) :=
  (Finset.mem_filter.1 hθ).2 i

end

end MeasureTheory
