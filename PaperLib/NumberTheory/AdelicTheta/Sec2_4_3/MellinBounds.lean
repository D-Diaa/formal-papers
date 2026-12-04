module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Sequences
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Real-Analytic Mellin Bounds, Dominated Convergence, and Montel Uniformity

General real-analytic, measure-theoretic, and locally convex functional-analytic tools supporting
uniform polynomial-rate estimates for functions on $(0, \infty)$ under multiplicative
differentiation $x \partial_x$, compact-orbit averaging, and locally convex inductive-limit
uniformity.

## Main declarations

- **Fundamental theorem of calculus and Mellin-derivative pointwise bounds**:
  `hasDerivAt_rpow_smul`, `norm_mul_rpow_le_integral_Ioi_of_hasDerivAt`,
  `tendsto_rpow_smul_zero_of_eventually_le_neg_rpow`,
  `tendsto_rpow_smul_zero_of_isBigO_neg_pow`, `tendsto_rpow_smul_zero_of_rapid_decay`,
  `integrableOn_Ioi_iff_Ioc_and_Ioi`, `integrableOn_Ioi_of_Ioc_and_Ioi`,
  `setIntegral_Ioi_eq_add`, `integral_Ioc_rpow_sub_one`, `integral_Ioc_rpow_sub_one_le`,
  `integral_Ioc_rpow_sub_one_le_of_rpow`, `integral_Ioi_rpow_le`,
  `integrableOn_Ioi_rpow_sub_one_of_rpow_bounds`, `integrableOn_Ioi_rpow_sub_one_of_bounds`,
  `setIntegral_Ioi_norm_mul_rpow_sub_one_le_of_rpow_bounds`,
  `setIntegral_Ioi_norm_mul_rpow_sub_one_le_of_bounds`.
- **Dominated convergence, compact-orbit uniform bounds, and character averaging**:
  `continuousOn_setIntegral_Ioi_of_dominated`, `tendsto_setIntegral_Ioi_of_dominated`,
  `exists_uniform_rpow_bound_of_bddAbove_orbit`, `exists_uniform_rpow_bound_of_compact_orbit`,
  `norm_integral_mul_char_le`.
- **Locally convex final topologies, Montel boundedness, and threshold extension**:
  `continuous_of_seqContinuous_finalLocallyConvexTopology`,
  `continuous_of_seqContinuous_of_eq_finalLocallyConvexTopology`,
  `bddAbove_image_of_isCompact_closure`, `bddAbove_norm_image_of_isVonNBounded_clm`,
  `isVonNBounded_closure_of_polynormable`,
  `bddAbove_continuous_of_isSchwartzSpace_isVonNBounded`,
  `uniform_rpow_bound_extend_to_one`, `uniform_rpow_bound_extend_to_one_of_norm_le`.
- **Concrete non-vacuity instantiation**:
  `exp_neg_mul_rpow_one_le_integral_Ioi`, `exp_neg_mul_le_two`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace NumberField.AdelicTheta.Sec243

section MultiplicativeFTC

private lemma integrableOn_norm_mul_rpow_sub_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {ε : ℝ}
    (hψ : IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • ψ x) (Ioi 0) volume) :
    IntegrableOn (fun x : ℝ ↦ ‖ψ x‖ * x ^ (ε - 1)) (Ioi 0) volume := by
  refine IntegrableOn.congr_fun hψ.norm (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := mem_Ioi.1 hx
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), mul_comm]

/-- Product rule for scaling a differentiable vector-valued function `ϕ` by `t ↦ t ^ ε` at `x > 0`,
written in terms of the multiplicative derivative `x • v`. -/
theorem hasDerivAt_rpow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ : ℝ → E} {v : E} {ε x : ℝ} (hx : 0 < x) (hϕ : HasDerivAt ϕ v x) :
    HasDerivAt (fun t : ℝ ↦ (t ^ ε : ℝ) • ϕ t)
      ((x ^ (ε - 1) : ℝ) • (x • v) + (ε * x ^ (ε - 1) : ℝ) • ϕ x) x := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ ε) (ε * x ^ (ε - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  convert hrpow.smul hϕ using 1
  rw [smul_smul, ← Real.rpow_add_one hx.ne', sub_add_cancel]

/-- Pointwise Mellin-weight bound from the fundamental theorem of calculus on `(t, ∞)`: if
`(x ∂_x) ϕ(x) = Dϕ(x)` on `(0, ∞)`, `x ^ ε • ϕ(x) → 0` as `x → ∞`, and both `x ^ (ε - 1) • Dϕ(x)`
and `x ^ (ε - 1) • ϕ(x)` are integrable on `(0, ∞)`, then for every `t > 0`,
`‖ϕ t‖ * t ^ ε ≤ (∫ x in Ioi 0, ‖Dϕ x‖ * x ^ (ε - 1)) + ε * ∫ x in Ioi 0, ‖ϕ x‖ * x ^ (ε - 1)`. -/
theorem norm_mul_rpow_le_integral_Ioi_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ϕ Dϕ : ℝ → E} {ε t : ℝ} (hε : 0 < ε)
    (hderiv : ∀ x > 0, HasDerivAt ϕ (x⁻¹ • Dϕ x) x)
    (htop : Tendsto (fun x : ℝ ↦ (x ^ ε : ℝ) • ϕ x) atTop (𝓝 0))
    (hint_D : IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • Dϕ x) (Ioi 0) volume)
    (hint_ϕ : IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • ϕ x) (Ioi 0) volume)
    (ht : 0 < t) :
    ‖ϕ t‖ * t ^ ε ≤
      (∫ x in Ioi (0 : ℝ), ‖Dϕ x‖ * x ^ (ε - 1)) +
        ε * (∫ x in Ioi (0 : ℝ), ‖ϕ x‖ * x ^ (ε - 1)) := by
  let f : ℝ → E := fun x ↦ (x ^ ε : ℝ) • ϕ x
  let f' : ℝ → E := fun x ↦ (x ^ (ε - 1) : ℝ) • Dϕ x + (ε * x ^ (ε - 1) : ℝ) • ϕ x
  have hsub : Ioi t ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ht.le
  have hderiv_f : ∀ x ∈ Ici t, HasDerivAt f (f' x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ht hx
    have hstep := hasDerivAt_rpow_smul (ε := ε) hx0 (hderiv x hx0)
    simpa only [f, f', smul_smul, mul_inv_cancel₀ hx0.ne', one_smul] using hstep
  have hint_ϕ_scaled : IntegrableOn (fun x : ℝ ↦ (ε * x ^ (ε - 1) : ℝ) • ϕ x) (Ioi 0) volume := by
    simp_rw [mul_smul]
    exact hint_ϕ.smul ε
  have hint_f' : IntegrableOn f' (Ioi t) volume :=
    (hint_D.mono_set hsub).add (hint_ϕ_scaled.mono_set hsub)
  have hftc : ∫ x in Ioi t, f' x = 0 - f t :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_f hint_f' htop
  have hnorm_ft : ‖ϕ t‖ * t ^ ε = ‖∫ x in Ioi t, f' x‖ := by
    rw [hftc, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      mul_comm]
  have hint_D_norm : IntegrableOn (fun x : ℝ ↦ ‖Dϕ x‖ * x ^ (ε - 1)) (Ioi 0) volume :=
    integrableOn_norm_mul_rpow_sub_one hint_D
  have hint_ϕ_norm : IntegrableOn (fun x : ℝ ↦ ‖ϕ x‖ * x ^ (ε - 1)) (Ioi 0) volume :=
    integrableOn_norm_mul_rpow_sub_one hint_ϕ
  have hstep1 : ‖∫ x in Ioi t, f' x‖ ≤ ∫ x in Ioi t, ‖f' x‖ := norm_integral_le_integral_norm _
  have hstep2 :
      ∫ x in Ioi t, ‖f' x‖ ≤
        ∫ x in Ioi t, (‖Dϕ x‖ * x ^ (ε - 1) + ε * (‖ϕ x‖ * x ^ (ε - 1))) := by
    refine setIntegral_mono_on hint_f'.norm
      ((hint_D_norm.mono_set hsub).add ((hint_ϕ_norm.mono_set hsub).const_mul ε))
      measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := ht.trans (mem_Ioi.1 hx)
    have hpow_nn : 0 ≤ x ^ (ε - 1) := Real.rpow_nonneg hx0.le _
    calc
      ‖f' x‖ ≤ ‖(x ^ (ε - 1) : ℝ) • Dϕ x‖ + ‖(ε * x ^ (ε - 1) : ℝ) • ϕ x‖ := norm_add_le _ _
      _ = ‖Dϕ x‖ * x ^ (ε - 1) + ε * (‖ϕ x‖ * x ^ (ε - 1)) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hpow_nn,
          Real.norm_of_nonneg (mul_nonneg hε.le hpow_nn)]
        ring
  have hstep3 :
      ∫ x in Ioi t, (‖Dϕ x‖ * x ^ (ε - 1) + ε * (‖ϕ x‖ * x ^ (ε - 1))) =
        (∫ x in Ioi t, ‖Dϕ x‖ * x ^ (ε - 1)) +
          ε * (∫ x in Ioi t, ‖ϕ x‖ * x ^ (ε - 1)) := by
    rw [integral_add (hint_D_norm.mono_set hsub) ((hint_ϕ_norm.mono_set hsub).const_mul ε),
      integral_const_mul]
  have hmono_D :
      ∫ x in Ioi t, ‖Dϕ x‖ * x ^ (ε - 1) ≤ ∫ x in Ioi (0 : ℝ), ‖Dϕ x‖ * x ^ (ε - 1) := by
    refine setIntegral_mono_set hint_D_norm ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (mem_Ioi.1 hx).le _)
  have hmono_ϕ :
      ∫ x in Ioi t, ‖ϕ x‖ * x ^ (ε - 1) ≤ ∫ x in Ioi (0 : ℝ), ‖ϕ x‖ * x ^ (ε - 1) := by
    refine setIntegral_mono_set hint_ϕ_norm ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (mem_Ioi.1 hx).le _)
  calc
    ‖ϕ t‖ * t ^ ε = ‖∫ x in Ioi t, f' x‖ := hnorm_ft
    _ ≤ ∫ x in Ioi t, ‖f' x‖ := hstep1
    _ ≤ (∫ x in Ioi t, ‖Dϕ x‖ * x ^ (ε - 1)) +
          ε * (∫ x in Ioi t, ‖ϕ x‖ * x ^ (ε - 1)) := hstep3 ▸ hstep2
    _ ≤ (∫ x in Ioi (0 : ℝ), ‖Dϕ x‖ * x ^ (ε - 1)) +
          ε * (∫ x in Ioi (0 : ℝ), ‖ϕ x‖ * x ^ (ε - 1)) :=
      add_le_add hmono_D (mul_le_mul_of_nonneg_left hmono_ϕ hε.le)

end MultiplicativeFTC

section DecayAndSplitIntegrability

/-- If `‖ϕ x‖ ≤ C * x ^ (-α)` eventually as `x → ∞` with `ε < α`, then `x ^ ε • ϕ x → 0`. -/
theorem tendsto_rpow_smul_zero_of_eventually_le_neg_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → E} {ε α C : ℝ} (hα : ε < α)
    (hbound : ∀ᶠ x : ℝ in atTop, ‖ϕ x‖ ≤ C * x ^ (-α)) :
    Tendsto (fun x : ℝ ↦ (x ^ ε : ℝ) • ϕ x) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ C * x ^ (-(α - ε))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.2 hα)).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  calc
    x ^ ε * ‖ϕ x‖ ≤ x ^ ε * (C * x ^ (-α)) :=
      mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hx0.le _)
    _ = C * (x ^ ε * x ^ (-α)) := by ring
    _ = C * x ^ (-(α - ε)) := by
      rw [← Real.rpow_add hx0]
      ring_nf

/-- If `‖ϕ x‖ ≤ C * x ^ (-N)` for all `x ≥ 1` with `ε < N`, then `x ^ ε • ϕ x → 0` as `x → ∞`. -/
theorem tendsto_rpow_smul_zero_of_isBigO_neg_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → E} {ε C : ℝ} {N : ℕ} (hN : ε < (N : ℝ))
    (hbound : ∀ x ≥ (1 : ℝ), ‖ϕ x‖ ≤ C * x ^ (-(N : ℝ))) :
    Tendsto (fun x : ℝ ↦ (x ^ ε : ℝ) • ϕ x) atTop (𝓝 0) :=
  tendsto_rpow_smul_zero_of_eventually_le_neg_rpow hN
    ((eventually_ge_atTop (1 : ℝ)).mono hbound)

/-- If `ϕ` decays faster than every negative integer power on `[1, ∞)`, then `x ^ ε • ϕ x → 0`
as `x → ∞` for every real exponent `ε`. -/
theorem tendsto_rpow_smul_zero_of_rapid_decay {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → E} {ε : ℝ}
    (hdecay : ∀ N : ℕ, ∃ C : ℝ, ∀ x ≥ (1 : ℝ), ‖ϕ x‖ ≤ C * x ^ (-(N : ℝ))) :
    Tendsto (fun x : ℝ ↦ (x ^ ε : ℝ) • ϕ x) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ε
  obtain ⟨C, hC⟩ := hdecay N
  exact tendsto_rpow_smul_zero_of_isBigO_neg_pow hN hC

/-- Splitting integrability on `(0, ∞)` across `(0, T]` and `(T, ∞)` for any `T > 0`. -/
theorem integrableOn_Ioi_iff_Ioc_and_Ioi {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) :
    IntegrableOn f (Ioi 0) volume ↔
      IntegrableOn f (Ioc 0 T) volume ∧ IntegrableOn f (Ioi T) volume := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hT.le, integrableOn_union]

/-- Combining integrability on `(0, T]` and `(T, ∞)` into integrability on `(0, ∞)`. -/
theorem integrableOn_Ioi_of_Ioc_and_Ioi {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    (h1 : IntegrableOn f (Ioc 0 T) volume) (h2 : IntegrableOn f (Ioi T) volume) :
    IntegrableOn f (Ioi 0) volume :=
  (integrableOn_Ioi_iff_Ioc_and_Ioi hT).2 ⟨h1, h2⟩

/-- Splitting a set integral over `(0, ∞)` into `(0, T]` and `(T, ∞)` for any `T > 0`. -/
theorem setIntegral_Ioi_eq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    (h1 : IntegrableOn f (Ioc 0 T) volume) (h2 : IntegrableOn f (Ioi T) volume) :
    ∫ x in Ioi (0 : ℝ), f x = (∫ x in Ioc (0 : ℝ) T, f x) + ∫ x in Ioi T, f x := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hT.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]

private lemma integrableOn_Ioc_rpow_sub_one {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ x ^ (α - 1)) (Ioc 0 T) volume := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (α - 1)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hint

/-- Explicit evaluation of `∫ x in Ioc 0 T, C₁ * x ^ (ε - 1)` for `T > 0` and `ε > 0`. -/
theorem integral_Ioc_rpow_sub_one {T ε C₁ : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∫ x in Ioc (0 : ℝ) T, C₁ * x ^ (ε - 1) = C₁ * T ^ ε / ε := by
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hT.le,
    integral_rpow (Or.inl (by linarith))]
  simp only [sub_add_cancel, Real.zero_rpow hε.ne', sub_zero, mul_div_assoc]

private lemma integrableOn_Ioc_rpow_sub_one_of_rpow_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {T ε δ C₁ : ℝ} (hT : 0 < T) (hδε : δ < ε)
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 T)))
    (hsmall : ∀ x ∈ Ioc (0 : ℝ) T, ‖ψ x‖ ≤ C₁ * x ^ (-δ)) :
    IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • ψ x) (Ioc 0 T) volume := by
  have hdom : IntegrableOn (fun x : ℝ ↦ C₁ * x ^ ((ε - δ) - 1)) (Ioc 0 T) volume :=
    (integrableOn_Ioc_rpow_sub_one hT (sub_pos.2 hδε)).const_mul C₁
  have hmeas :
      AEStronglyMeasurable (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • ψ x) (volume.restrict (Ioc 0 T)) :=
    (measurable_id.pow_const (ε - 1)).aestronglyMeasurable.smul hψ_meas
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := hx.1
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  calc
    x ^ (ε - 1) * ‖ψ x‖ ≤ x ^ (ε - 1) * (C₁ * x ^ (-δ)) :=
      mul_le_mul_of_nonneg_left (hsmall x hx) (Real.rpow_nonneg hx0.le _)
    _ = C₁ * (x ^ (ε - 1) * x ^ (-δ)) := by ring
    _ = C₁ * x ^ ((ε - δ) - 1) := by
      rw [← Real.rpow_add hx0]
      ring_nf

private lemma integrableOn_Ioi_rpow_sub_one_of_neg_pow_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {T ε C₂ : ℝ} {N : ℕ} (hT : 0 < T) (hN : ε < (N : ℝ))
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioi T)))
    (hlarge : ∀ x ∈ Ioi T, ‖ψ x‖ ≤ C₂ * x ^ (-(N : ℝ))) :
    IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • ψ x) (Ioi T) volume := by
  have hdom : IntegrableOn (fun x : ℝ ↦ C₂ * x ^ (ε - (N : ℝ) - 1)) (Ioi T) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hT).const_mul C₂
  have hmeas :
      AEStronglyMeasurable (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • ψ x) (volume.restrict (Ioi T)) :=
    (measurable_id.pow_const (ε - 1)).aestronglyMeasurable.smul hψ_meas
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hT.trans (mem_Ioi.1 hx)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  calc
    x ^ (ε - 1) * ‖ψ x‖ ≤ x ^ (ε - 1) * (C₂ * x ^ (-(N : ℝ))) :=
      mul_le_mul_of_nonneg_left (hlarge x hx) (Real.rpow_nonneg hx0.le _)
    _ = C₂ * (x ^ (ε - 1) * x ^ (-(N : ℝ))) := by ring
    _ = C₂ * x ^ (ε - (N : ℝ) - 1) := by
      rw [← Real.rpow_add hx0]
      ring_nf

/-- Explicit upper bound on `∫ x in Ioc 0 T, ‖ψ x‖ * x ^ (ε - 1)` when `‖ψ x‖ ≤ C₁ * x ^ (-δ)`
on `(0, T]` with `δ < ε`. -/
theorem integral_Ioc_rpow_sub_one_le_of_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {T ε δ C₁ : ℝ} (hT : 0 < T) (hδε : δ < ε)
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 T)))
    (hsmall : ∀ x ∈ Ioc (0 : ℝ) T, ‖ψ x‖ ≤ C₁ * x ^ (-δ)) :
    ∫ x in Ioc (0 : ℝ) T, ‖ψ x‖ * x ^ (ε - 1) ≤ C₁ * T ^ (ε - δ) / (ε - δ) := by
  have hint : IntegrableOn (fun x : ℝ ↦ ‖ψ x‖ * x ^ (ε - 1)) (Ioc 0 T) volume := by
    refine IntegrableOn.congr_fun
      (integrableOn_Ioc_rpow_sub_one_of_rpow_bound hT hδε hψ_meas hsmall).norm
      (fun x hx ↦ ?_) measurableSet_Ioc
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), mul_comm]
  have hdom : IntegrableOn (fun x : ℝ ↦ C₁ * x ^ ((ε - δ) - 1)) (Ioc 0 T) volume :=
    (integrableOn_Ioc_rpow_sub_one hT (sub_pos.2 hδε)).const_mul C₁
  calc
    ∫ x in Ioc (0 : ℝ) T, ‖ψ x‖ * x ^ (ε - 1)
      ≤ ∫ x in Ioc (0 : ℝ) T, C₁ * x ^ ((ε - δ) - 1) := by
        refine setIntegral_mono_on hint hdom measurableSet_Ioc fun x hx ↦ ?_
        have hx0 : 0 < x := hx.1
        calc
          ‖ψ x‖ * x ^ (ε - 1) ≤ (C₁ * x ^ (-δ)) * x ^ (ε - 1) :=
            mul_le_mul_of_nonneg_right (hsmall x hx) (Real.rpow_nonneg hx0.le _)
          _ = C₁ * (x ^ (-δ) * x ^ (ε - 1)) := by ring
          _ = C₁ * x ^ ((ε - δ) - 1) := by
            rw [← Real.rpow_add hx0]
            ring_nf
    _ = C₁ * T ^ (ε - δ) / (ε - δ) := integral_Ioc_rpow_sub_one hT (sub_pos.2 hδε)

/-- Explicit upper bound on `∫ x in Ioc 0 T, ‖ψ x‖ * x ^ (ε - 1)` when `‖ψ x‖ ≤ C₁` on `(0, T]`. -/
theorem integral_Ioc_rpow_sub_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → E} {T ε C₁ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 T)))
    (hsmall : ∀ x ∈ Ioc (0 : ℝ) T, ‖ψ x‖ ≤ C₁) :
    ∫ x in Ioc (0 : ℝ) T, ‖ψ x‖ * x ^ (ε - 1) ≤ C₁ * T ^ ε / ε := by
  simpa only [sub_zero] using
    integral_Ioc_rpow_sub_one_le_of_rpow (δ := 0) hT hε hψ_meas fun x hx ↦ by
      simpa only [neg_zero, Real.rpow_zero, mul_one] using hsmall x hx

/-- Explicit upper bound on `∫ x in Ioi T, ‖ψ x‖ * x ^ (ε - 1)` when `‖ψ x‖ ≤ C₂ * x ^ (-N)`
on `(T, ∞)` with `ε < N`. -/
theorem integral_Ioi_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → E} {T ε C₂ : ℝ} {N : ℕ} (hT : 0 < T) (hN : ε < (N : ℝ))
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioi T)))
    (hlarge : ∀ x ∈ Ioi T, ‖ψ x‖ ≤ C₂ * x ^ (-(N : ℝ))) :
    ∫ x in Ioi T, ‖ψ x‖ * x ^ (ε - 1) ≤ C₂ * T ^ (ε - (N : ℝ)) / ((N : ℝ) - ε) := by
  have hint : IntegrableOn (fun x : ℝ ↦ ‖ψ x‖ * x ^ (ε - 1)) (Ioi T) volume := by
    refine IntegrableOn.congr_fun
      (integrableOn_Ioi_rpow_sub_one_of_neg_pow_bound hT hN hψ_meas hlarge).norm
      (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := hT.trans (mem_Ioi.1 hx)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), mul_comm]
  have hdom : IntegrableOn (fun x : ℝ ↦ C₂ * x ^ (ε - (N : ℝ) - 1)) (Ioi T) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hT).const_mul C₂
  calc
    ∫ x in Ioi T, ‖ψ x‖ * x ^ (ε - 1)
      ≤ ∫ x in Ioi T, C₂ * x ^ (ε - (N : ℝ) - 1) := by
        refine setIntegral_mono_on hint hdom measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := hT.trans (mem_Ioi.1 hx)
        calc
          ‖ψ x‖ * x ^ (ε - 1) ≤ (C₂ * x ^ (-(N : ℝ))) * x ^ (ε - 1) :=
            mul_le_mul_of_nonneg_right (hlarge x hx) (Real.rpow_nonneg hx0.le _)
          _ = C₂ * (x ^ (-(N : ℝ)) * x ^ (ε - 1)) := by ring
          _ = C₂ * x ^ (ε - (N : ℝ) - 1) := by
            rw [← Real.rpow_add hx0]
            ring_nf
    _ = C₂ * (∫ x in Ioi T, x ^ (ε - (N : ℝ) - 1)) := integral_const_mul _ _
    _ = C₂ * (-T ^ (ε - (N : ℝ) - 1 + 1) / (ε - (N : ℝ) - 1 + 1)) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hT]
    _ = C₂ * T ^ (ε - (N : ℝ)) / ((N : ℝ) - ε) := by
        have hsub : ε - (N : ℝ) - 1 + 1 = ε - (N : ℝ) := by ring
        rw [hsub]
        have hne : (N : ℝ) - ε ≠ 0 := (sub_pos.2 hN).ne'
        have hne' : ε - (N : ℝ) ≠ 0 := by linarith
        field_simp [hne, hne']
        ring

/-- Integrability of `x ↦ x ^ (ε - 1) • ψ x` on `(0, ∞)` from a power bound `‖ψ x‖ ≤ C₁ * x ^ (-δ)`
on `(0, T]` (`δ < ε`) and polynomial decay `‖ψ x‖ ≤ C₂ * x ^ (-N)` on `(T, ∞)` (`ε < N`). -/
theorem integrableOn_Ioi_rpow_sub_one_of_rpow_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {T ε δ C₁ C₂ : ℝ} {N : ℕ}
    (hT : 0 < T) (hδε : δ < ε) (hN : ε < (N : ℝ))
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioi 0)))
    (hsmall : ∀ x ∈ Ioc (0 : ℝ) T, ‖ψ x‖ ≤ C₁ * x ^ (-δ))
    (hlarge : ∀ x ∈ Ioi T, ‖ψ x‖ ≤ C₂ * x ^ (-(N : ℝ))) :
    IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • ψ x) (Ioi 0) volume :=
  integrableOn_Ioi_of_Ioc_and_Ioi hT
    (integrableOn_Ioc_rpow_sub_one_of_rpow_bound hT hδε
      (hψ_meas.mono_set Ioc_subset_Ioi_self) hsmall)
    (integrableOn_Ioi_rpow_sub_one_of_neg_pow_bound hT hN
      (hψ_meas.mono_set (Ioi_subset_Ioi hT.le)) hlarge)

/-- Integrability of `x ↦ x ^ (ε - 1) • ψ x` on `(0, ∞)` from a uniform bound `‖ψ x‖ ≤ C₁` on
`(0, T]` and polynomial decay `‖ψ x‖ ≤ C₂ * x ^ (-N)` on `(T, ∞)` (`0 < ε < N`). -/
theorem integrableOn_Ioi_rpow_sub_one_of_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {T ε C₁ C₂ : ℝ} {N : ℕ}
    (hT : 0 < T) (hε : 0 < ε) (hN : ε < (N : ℝ))
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioi 0)))
    (hsmall : ∀ x ∈ Ioc (0 : ℝ) T, ‖ψ x‖ ≤ C₁)
    (hlarge : ∀ x ∈ Ioi T, ‖ψ x‖ ≤ C₂ * x ^ (-(N : ℝ))) :
    IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • ψ x) (Ioi 0) volume :=
  integrableOn_Ioi_rpow_sub_one_of_rpow_bounds (δ := 0) hT hε hN hψ_meas
    (fun x hx ↦ by simpa only [neg_zero, Real.rpow_zero, mul_one] using hsmall x hx) hlarge

/-- Explicit upper bound on `∫ x in Ioi 0, ‖ψ x‖ * x ^ (ε - 1)` from a near-zero power bound
`‖ψ x‖ ≤ C₁ * x ^ (-δ)` (`δ < ε`) on `(0, T]` and polynomial decay `‖ψ x‖ ≤ C₂ * x ^ (-N)`
(`ε < N`) on `(T, ∞)`. -/
theorem setIntegral_Ioi_norm_mul_rpow_sub_one_le_of_rpow_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {T ε δ C₁ C₂ : ℝ} {N : ℕ}
    (hT : 0 < T) (hδε : δ < ε) (hN : ε < (N : ℝ))
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioi 0)))
    (hsmall : ∀ x ∈ Ioc (0 : ℝ) T, ‖ψ x‖ ≤ C₁ * x ^ (-δ))
    (hlarge : ∀ x ∈ Ioi T, ‖ψ x‖ ≤ C₂ * x ^ (-(N : ℝ))) :
    ∫ x in Ioi (0 : ℝ), ‖ψ x‖ * x ^ (ε - 1) ≤
      C₁ * T ^ (ε - δ) / (ε - δ) + C₂ * T ^ (ε - (N : ℝ)) / ((N : ℝ) - ε) := by
  have hint_all : IntegrableOn (fun x : ℝ ↦ ‖ψ x‖ * x ^ (ε - 1)) (Ioi 0) volume :=
    integrableOn_norm_mul_rpow_sub_one
      (integrableOn_Ioi_rpow_sub_one_of_rpow_bounds hT hδε hN hψ_meas hsmall hlarge)
  rw [setIntegral_Ioi_eq_add hT
    (hint_all.mono_set Ioc_subset_Ioi_self)
    (hint_all.mono_set (Ioi_subset_Ioi hT.le))]
  exact add_le_add
    (integral_Ioc_rpow_sub_one_le_of_rpow hT hδε
      (hψ_meas.mono_set Ioc_subset_Ioi_self) hsmall)
    (integral_Ioi_rpow_le hT hN
      (hψ_meas.mono_set (Ioi_subset_Ioi hT.le)) hlarge)

/-- Explicit upper bound on `∫ x in Ioi 0, ‖ψ x‖ * x ^ (ε - 1)` from a uniform bound `‖ψ x‖ ≤ C₁`
on `(0, T]` and polynomial decay `‖ψ x‖ ≤ C₂ * x ^ (-N)` on `(T, ∞)` (`0 < ε < N`). -/
theorem setIntegral_Ioi_norm_mul_rpow_sub_one_le_of_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {T ε C₁ C₂ : ℝ} {N : ℕ}
    (hT : 0 < T) (hε : 0 < ε) (hN : ε < (N : ℝ))
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioi 0)))
    (hsmall : ∀ x ∈ Ioc (0 : ℝ) T, ‖ψ x‖ ≤ C₁)
    (hlarge : ∀ x ∈ Ioi T, ‖ψ x‖ ≤ C₂ * x ^ (-(N : ℝ))) :
    ∫ x in Ioi (0 : ℝ), ‖ψ x‖ * x ^ (ε - 1) ≤
      C₁ * T ^ ε / ε + C₂ * T ^ (ε - (N : ℝ)) / ((N : ℝ) - ε) := by
  simpa only [sub_zero] using
    setIntegral_Ioi_norm_mul_rpow_sub_one_le_of_rpow_bounds (δ := 0) hT hε hN hψ_meas
      (fun x hx ↦ by simpa only [neg_zero, Real.rpow_zero, mul_one] using hsmall x hx) hlarge

end DecayAndSplitIntegrability

section CompactOrbitAndAveraging

/-- Parametric dominated convergence on `(0, ∞)`: if `F g` is measurable on `(0, ∞)` and dominated
by an integrable bound uniformly for `g ∈ E`, and `g ↦ F g x` is continuous on `E` for almost
every `x > 0`, then `g ↦ ∫ x in Ioi 0, F g x` is continuous on `E`. -/
theorem continuousOn_setIntegral_Ioi_of_dominated {X G : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {E : Set X} {F : X → ℝ → G} {bound : ℝ → ℝ}
    (hF_meas : ∀ g ∈ E, AEStronglyMeasurable (F g) (volume.restrict (Ioi 0)))
    (h_bound : ∀ g ∈ E, ∀ᵐ x ∂(volume.restrict (Ioi 0)), ‖F g x‖ ≤ bound x)
    (hbound_int : IntegrableOn bound (Ioi 0) volume)
    (h_cont : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ContinuousOn (fun g ↦ F g x) E) :
    ContinuousOn (fun g ↦ ∫ x in Ioi (0 : ℝ), F g x) E :=
  MeasureTheory.continuousOn_of_dominated hF_meas h_bound hbound_int h_cont

/-- Sequential dominated convergence for parameter-dependent integrals on `(0, ∞)` (requiring no
first-countability assumption on the parameter space). -/
theorem tendsto_setIntegral_Ioi_of_dominated {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℕ → ℝ → G} {f : ℝ → G} {bound : ℝ → ℝ}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)))
    (hbound_int : IntegrableOn bound (Ioi 0) volume)
    (h_bound : ∀ n, ∀ᵐ x ∂(volume.restrict (Ioi 0)), ‖F n x‖ ≤ bound x)
    (h_lim : ∀ᵐ x ∂(volume.restrict (Ioi 0)), Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ∫ x in Ioi (0 : ℝ), F n x) atTop (𝓝 (∫ x in Ioi (0 : ℝ), f x)) :=
  MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas hbound_int h_bound h_lim

/-- Uniform pointwise bound `‖ϕ t g‖ * t ^ ε ≤ C` for all `t > 0` and all `g : X` when every
`g : X` has an orbit representative `g' ∈ E` with the same norm profile, the 1D multiplicative-FTC
hypotheses hold on `E`, and the Mellin `L¹` integrals of `Dϕ` and `ϕ` are bounded above on `E`. -/
theorem exists_uniform_rpow_bound_of_bddAbove_orbit {X V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {E : Set X} {ϕ Dϕ : ℝ → X → V} {ε : ℝ} (hε : 0 < ε)
    (horbit : ∀ g : X, ∃ g' ∈ E, ∀ t > 0, ‖ϕ t g‖ = ‖ϕ t g'‖)
    (hderiv : ∀ g ∈ E, ∀ x > 0, HasDerivAt (fun t ↦ ϕ t g) (x⁻¹ • Dϕ x g) x)
    (htop : ∀ g ∈ E, Tendsto (fun x : ℝ ↦ (x ^ ε : ℝ) • ϕ x g) atTop (𝓝 0))
    (hint_D : ∀ g ∈ E, IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • Dϕ x g) (Ioi 0) volume)
    (hint_ϕ : ∀ g ∈ E, IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • ϕ x g) (Ioi 0) volume)
    (hbdd_D : BddAbove ((fun g ↦ ∫ x in Ioi (0 : ℝ), ‖Dϕ x g‖ * x ^ (ε - 1)) '' E))
    (hbdd_ϕ : BddAbove ((fun g ↦ ∫ x in Ioi (0 : ℝ), ‖ϕ x g‖ * x ^ (ε - 1)) '' E)) :
    ∃ C ≥ 0, ∀ t > 0, ∀ g : X, ‖ϕ t g‖ * t ^ ε ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hbdd_D
  obtain ⟨C₂, hC₂⟩ := hbdd_ϕ
  refine ⟨max 0 (C₁ + ε * C₂), le_max_left _ _, fun t ht g ↦ ?_⟩
  obtain ⟨g', hg', heq⟩ := horbit g
  have h1d := norm_mul_rpow_le_integral_Ioi_of_hasDerivAt hε (hderiv g' hg')
    (htop g' hg') (hint_D g' hg') (hint_ϕ g' hg') ht
  have hD_le : ∫ x in Ioi (0 : ℝ), ‖Dϕ x g'‖ * x ^ (ε - 1) ≤ C₁ :=
    hC₁ ⟨g', hg', rfl⟩
  have hϕ_le : ∫ x in Ioi (0 : ℝ), ‖ϕ x g'‖ * x ^ (ε - 1) ≤ C₂ :=
    hC₂ ⟨g', hg', rfl⟩
  rw [heq t ht]
  exact h1d.trans ((add_le_add hD_le (mul_le_mul_of_nonneg_left hϕ_le hε.le)).trans
    (le_max_right _ _))

/-- Compact-orbit uniform pointwise bound: if `E` is compact, every `g : X` has an orbit
representative `g' ∈ E` with `∀ t > 0, ‖ϕ t g‖ = ‖ϕ t g'‖`, the 1D multiplicative-FTC hypotheses
hold on `E`, and the Mellin `L¹` integrals of `Dϕ` and `ϕ` are continuous on `E`, then
`∃ C ≥ 0, ∀ t > 0, ∀ g : X, ‖ϕ t g‖ * t ^ ε ≤ C`. -/
theorem exists_uniform_rpow_bound_of_compact_orbit {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {E : Set X} (hE : IsCompact E) {ϕ Dϕ : ℝ → X → V} {ε : ℝ} (hε : 0 < ε)
    (horbit : ∀ g : X, ∃ g' ∈ E, ∀ t > 0, ‖ϕ t g‖ = ‖ϕ t g'‖)
    (hderiv : ∀ g ∈ E, ∀ x > 0, HasDerivAt (fun t ↦ ϕ t g) (x⁻¹ • Dϕ x g) x)
    (htop : ∀ g ∈ E, Tendsto (fun x : ℝ ↦ (x ^ ε : ℝ) • ϕ x g) atTop (𝓝 0))
    (hint_D : ∀ g ∈ E, IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • Dϕ x g) (Ioi 0) volume)
    (hint_ϕ : ∀ g ∈ E, IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) • ϕ x g) (Ioi 0) volume)
    (hcont_D : ContinuousOn (fun g ↦ ∫ x in Ioi (0 : ℝ), ‖Dϕ x g‖ * x ^ (ε - 1)) E)
    (hcont_ϕ : ContinuousOn (fun g ↦ ∫ x in Ioi (0 : ℝ), ‖ϕ x g‖ * x ^ (ε - 1)) E) :
    ∃ C ≥ 0, ∀ t > 0, ∀ g : X, ‖ϕ t g‖ * t ^ ε ≤ C :=
  exists_uniform_rpow_bound_of_bddAbove_orbit hε horbit hderiv htop hint_D hint_ϕ
    (hE.image_of_continuousOn hcont_D).bddAbove
    (hE.image_of_continuousOn hcont_ϕ).bddAbove

/-- Character-averaged integral bound: averaging `f` against a unimodular function `ω` over a
probability measure `μ` preserves a pointwise norm upper bound `C`. -/
theorem norm_integral_mul_char_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f ω : X → ℂ} {C : ℝ}
    (hω : ∀ x, ‖ω x‖ = 1) (hf : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x * ω x ∂μ‖ ≤ C := by
  have hle : ∀ᵐ x ∂μ, ‖f x * ω x‖ ≤ C := .of_forall fun x ↦ by
    rw [norm_mul, hω x, mul_one]
    exact hf x
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hle

end CompactOrbitAndAveraging

section LocallyConvexAndThreshold

/-- A sequentially continuous linear map out of a `TauCeti.finalLocallyConvexTopology` generated
by sequential (in particular, first-countable) spaces into a locally convex real topological vector
space is continuous. -/
theorem continuous_of_seqContinuous_finalLocallyConvexTopology
    {ι : Type*} {E : ι → Type*} {F G 𝕜 : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, SequentialSpace (E i)]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    [Semiring 𝕜] [Algebra ℝ 𝕜]
    [Module 𝕜 F] [IsScalarTower ℝ 𝕜 F] [Module 𝕜 G] [IsScalarTower ℝ 𝕜 G]
    (f : ∀ i, E i →ₗ[ℝ] F) (T : F →ₗ[𝕜] G)
    (hT : @SeqContinuous F G (TauCeti.finalLocallyConvexTopology f) inferInstance T) :
    @Continuous F G (TauCeti.finalLocallyConvexTopology f) inferInstance T := by
  rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
  intro i
  have hcomp : SeqContinuous (T ∘ f i) := by
    let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology f
    intro x p hxp
    exact hT ((TauCeti.FinalLocallyConvexTopology.continuous f i).seqContinuous hxp)
  exact hcomp.continuous

/-- Variant of `continuous_of_seqContinuous_finalLocallyConvexTopology` for a space `F` already
carrying a `TopologicalSpace` instance proven equal to `TauCeti.finalLocallyConvexTopology f`. -/
theorem continuous_of_seqContinuous_of_eq_finalLocallyConvexTopology
    {ι : Type*} {E : ι → Type*} {F G 𝕜 : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, SequentialSpace (E i)]
    [AddCommGroup F] [Module ℝ F] [t : TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    [Semiring 𝕜] [Algebra ℝ 𝕜]
    [Module 𝕜 F] [IsScalarTower ℝ 𝕜 F] [Module 𝕜 G] [IsScalarTower ℝ 𝕜 G]
    (f : ∀ i, E i →ₗ[ℝ] F) (ht : t = TauCeti.finalLocallyConvexTopology f)
    (T : F →ₗ[𝕜] G) (hT : SeqContinuous T) :
    Continuous T := by
  subst ht
  exact continuous_of_seqContinuous_finalLocallyConvexTopology f T hT

/-- Every continuous real-valued function is bounded above by a nonnegative constant on any
relatively compact subset `B` (`IsCompact (closure B)`). -/
theorem bddAbove_image_of_isCompact_closure {E : Type*} [TopologicalSpace E]
    {B : Set E} (hB : IsCompact (closure B)) {α : E → ℝ} (hα : Continuous α) :
    ∃ C ≥ 0, ∀ f ∈ B, α f ≤ C := by
  obtain ⟨C₀, hC₀⟩ := (hB.image hα).bddAbove
  refine ⟨max 0 C₀, le_max_left _ _, fun f hf ↦ ?_⟩
  exact (hC₀ ⟨f, subset_closure hf, rfl⟩).trans (le_max_right _ _)

/-- A continuous linear map into a seminormed space sends any von Neumann bounded set to a
norm-bounded set. -/
theorem bddAbove_norm_image_of_isVonNBounded_clm {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    ∃ C ≥ 0, ∀ f ∈ B, ‖T f‖ ≤ C := by
  obtain ⟨r, hr⟩ := (NormedSpace.image_isVonNBounded_iff 𝕜).1 (hB.image T)
  exact ⟨max 0 r, le_max_left _ _, fun f hf ↦ (hr f hf).trans (le_max_right _ _)⟩

/-- In a polynormable space, the closure of a von Neumann bounded set is von Neumann bounded. -/
theorem isVonNBounded_closure_of_polynormable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
    {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    Bornology.IsVonNBounded 𝕜 (closure B) := by
  rw [(PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_bounded] at hB ⊢
  intro p
  obtain ⟨r, hr_pos, hr⟩ := hB p
  have hsub : closure B ⊆ {x : E | p.1 x ≤ r} :=
    closure_minimal (fun x hx ↦ (hr x hx).le) (isClosed_le p.2 continuous_const)
  exact ⟨r + 1, by linarith, fun x hx ↦ lt_of_le_of_lt (hsub hx) (lt_add_one r)⟩

/-- Montel uniformity in a complete polynormable uniform Schwartz space: every continuous
real-valued function is bounded above by a nonnegative constant on every von Neumann bounded
subset. -/
theorem bddAbove_continuous_of_isSchwartzSpace_isVonNBounded {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace 𝕜 E] [CompleteSpace E] [IsSchwartzSpace 𝕜 E]
    {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) {α : E → ℝ} (hα : Continuous α) :
    ∃ C ≥ 0, ∀ f ∈ B, α f ≤ C := by
  have hcl : Bornology.IsVonNBounded 𝕜 (closure B) := isVonNBounded_closure_of_polynormable hB
  have hcomp : IsCompact (closure B) :=
    IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded (𝕜 := 𝕜) isClosed_closure hcl
  exact bddAbove_image_of_isCompact_closure hcomp hα

/-- Threshold extension on `(0, 1)`: combining a uniform weighted bound on `(0, T)` and on
`[T, 1)` yields a uniform weighted bound on all of `(0, 1)`. -/
theorem uniform_rpow_bound_extend_to_one {α E : Type*} [Norm E]
    {B : Set α} {Φ : α → ℝ → E} {ε T C₁ C₂ : ℝ}
    (h₁ : ∀ f ∈ B, ∀ t : ℝ, 0 < t → t < T → ‖Φ f t‖ * t ^ ε ≤ C₁)
    (h₂ : ∀ f ∈ B, ∀ t : ℝ, T ≤ t → t < 1 → ‖Φ f t‖ * t ^ ε ≤ C₂) :
    ∀ f ∈ B, ∀ t : ℝ, 0 < t → t < 1 → ‖Φ f t‖ * t ^ ε ≤ max C₁ C₂ := by
  intro f hf t ht0 ht1
  rcases lt_or_ge t T with htT | htT
  · exact (h₁ f hf t ht0 htT).trans (le_max_left _ _)
  · exact (h₂ f hf t htT ht1).trans (le_max_right _ _)

/-- Threshold extension on `(0, 1]` from a weighted bound on `(0, T)` and a plain norm bound on
`[T, 1]`, using `t ^ ε ≤ 1` for `0 < t ≤ 1` and `ε > 0`. -/
theorem uniform_rpow_bound_extend_to_one_of_norm_le {α E : Type*} [SeminormedAddCommGroup E]
    {B : Set α} {Φ : α → ℝ → E} {ε T C₁ C₂ : ℝ} (hε : 0 < ε)
    (h₁ : ∀ f ∈ B, ∀ t : ℝ, 0 < t → t < T → ‖Φ f t‖ * t ^ ε ≤ C₁)
    (h₂ : ∀ f ∈ B, ∀ t : ℝ, T ≤ t → t ≤ 1 → ‖Φ f t‖ ≤ C₂) :
    ∀ f ∈ B, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖Φ f t‖ * t ^ ε ≤ max C₁ C₂ := by
  intro f hf t ht0 ht1
  rcases lt_or_ge t T with htT | htT
  · exact (h₁ f hf t ht0 htT).trans (le_max_left _ _)
  · have hrpow : t ^ ε ≤ 1 := Real.rpow_le_one ht0.le ht1 hε.le
    calc
      ‖Φ f t‖ * t ^ ε ≤ ‖Φ f t‖ * 1 := mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
      _ = ‖Φ f t‖ := mul_one _
      _ ≤ C₂ := h₂ f hf t htT ht1
      _ ≤ max C₁ C₂ := le_max_right _ _

end LocallyConvexAndThreshold

section NonVacuity

private lemma integrableOn_mul_exp_neg_Ioi :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Ioi 0) volume := by
  have hdom : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp ((-(1 / 2 : ℝ)) * x)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 2
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x * Real.exp (-x)) (volume.restrict (Ioi 0)) :=
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.1 hx
  rw [Real.norm_of_nonneg (mul_nonneg hx0.le (Real.exp_pos _).le)]
  have hexp : x / 2 ≤ Real.exp (x / 2) := by
    linarith [Real.add_one_le_exp (x / 2)]
  calc
    x * Real.exp (-x) = 2 * (x / 2) * Real.exp (-x) := by ring
    _ ≤ 2 * Real.exp (x / 2) * Real.exp (-x) := by
      gcongr
    _ = 2 * (Real.exp (x / 2) * Real.exp (-x)) := by ring
    _ = 2 * Real.exp ((-(1 / 2 : ℝ)) * x) := by
      rw [← Real.exp_add]
      ring_nf

private lemma integral_mul_exp_neg_Ioi :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-x) = 1 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) (x * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) x :=
      ((hasDerivAt_id x).add_const (1 : ℝ)).fun_neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    convert h1.mul h2 using 1
    ring
  have htop : Tendsto (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) atTop (𝓝 0) := by
    have hlim1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hlim2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hcomb : Tendsto (fun t : ℝ ↦ -(t * Real.exp (-t) + Real.exp (-t))) atTop (𝓝 0) := by
      simpa only [add_zero, neg_zero] using (hlim1.add hlim2).neg
    refine hcomb.congr fun t ↦ ?_
    ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrableOn_mul_exp_neg_Ioi htop
  simpa only [zero_add, neg_zero, Real.exp_zero, mul_one, sub_neg_eq_add, zero_add] using hftc

/-- Concrete non-vacuity instantiation of `norm_mul_rpow_le_integral_Ioi_of_hasDerivAt` on
`ϕ(t) = (Real.exp (-t) : ℂ)` with `Dϕ(t) = (-t : ℝ) • (Real.exp (-t) : ℂ)` and `ε = 1`. -/
theorem exp_neg_mul_rpow_one_le_integral_Ioi {t : ℝ} (ht : 0 < t) :
    ‖(Real.exp (-t) : ℂ)‖ * t ^ (1 : ℝ) ≤
      (∫ x in Ioi (0 : ℝ), ‖(-x : ℝ) • (Real.exp (-x) : ℂ)‖ * x ^ ((1 : ℝ) - 1)) +
        1 * (∫ x in Ioi (0 : ℝ), ‖(Real.exp (-x) : ℂ)‖ * x ^ ((1 : ℝ) - 1)) := by
  have hderiv : ∀ x > (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ (Real.exp (-s) : ℂ))
        (x⁻¹ • ((-x : ℝ) • (Real.exp (-x) : ℂ))) x := by
    intro x hx
    have hr : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-x)) x := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg x).exp
    convert hr.ofReal_comp using 1
    rw [smul_smul, mul_neg, inv_mul_cancel₀ hx.ne', neg_one_smul, Complex.ofReal_neg]
  have htop :
      Tendsto (fun x : ℝ ↦ (x ^ (1 : ℝ) : ℝ) • (Real.exp (-x) : ℂ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hc : Tendsto (fun x : ℝ ↦ ((x * Real.exp (-x) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hr
      simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
    refine hc.congr fun x ↦ ?_
    simp [Real.rpow_one, Complex.real_smul]
  have hint_D :
      IntegrableOn (fun x : ℝ ↦ (x ^ ((1 : ℝ) - 1) : ℝ) • ((-x : ℝ) • (Real.exp (-x) : ℂ)))
        (Ioi 0) volume := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ ((x * Real.exp (-x) : ℝ) : ℂ)) (Ioi 0) volume :=
      Complex.ofRealCLM.integrable_comp integrableOn_mul_exp_neg_Ioi
    refine IntegrableOn.congr_fun hcomp.neg (fun x _ ↦ ?_) measurableSet_Ioi
    simp [sub_self, Real.rpow_zero, Complex.real_smul]
  have hint_ϕ :
      IntegrableOn (fun x : ℝ ↦ (x ^ ((1 : ℝ) - 1) : ℝ) • (Real.exp (-x) : ℂ)) (Ioi 0) volume := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) (Ioi 0) volume :=
      Complex.ofRealCLM.integrable_comp (integrableOn_exp_neg_Ioi 0)
    refine IntegrableOn.congr_fun hcomp (fun x _ ↦ ?_) measurableSet_Ioi
    simp [sub_self, Real.rpow_zero]
  exact norm_mul_rpow_le_integral_Ioi_of_hasDerivAt one_pos hderiv htop hint_D hint_ϕ ht

/-- Concrete numerical bound `Real.exp (-t) * t ≤ 2` for `t > 0`, obtained by evaluating the
Mellin-integral right-hand side of `exp_neg_mul_rpow_one_le_integral_Ioi`. -/
theorem exp_neg_mul_le_two {t : ℝ} (ht : 0 < t) : Real.exp (-t) * t ≤ 2 := by
  have h := exp_neg_mul_rpow_one_le_integral_Ioi ht
  have hlhs : ‖(Real.exp (-t) : ℂ)‖ * t ^ (1 : ℝ) = Real.exp (-t) * t := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
  have hrhs1 :
      ∫ x in Ioi (0 : ℝ), ‖(-x : ℝ) • (Real.exp (-x) : ℂ)‖ * x ^ ((1 : ℝ) - 1) = 1 := by
    calc
      ∫ x in Ioi (0 : ℝ), ‖(-x : ℝ) • (Real.exp (-x) : ℂ)‖ * x ^ ((1 : ℝ) - 1)
        = ∫ x in Ioi (0 : ℝ), x * Real.exp (-x) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          have hx0 : 0 < x := mem_Ioi.1 hx
          rw [sub_self, Real.rpow_zero, mul_one, norm_smul, norm_neg,
            Real.norm_of_nonneg hx0.le, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
      _ = 1 := integral_mul_exp_neg_Ioi
  have hrhs2 :
      ∫ x in Ioi (0 : ℝ), ‖(Real.exp (-x) : ℂ)‖ * x ^ ((1 : ℝ) - 1) = 1 := by
    calc
      ∫ x in Ioi (0 : ℝ), ‖(Real.exp (-x) : ℂ)‖ * x ^ ((1 : ℝ) - 1)
        = ∫ x in Ioi (0 : ℝ), Real.exp (-x) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          rw [sub_self, Real.rpow_zero, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
      _ = 1 := integral_exp_neg_Ioi_zero
  linarith [hlhs, hrhs1, hrhs2]

end NonVacuity

end NumberField.AdelicTheta.Sec243
