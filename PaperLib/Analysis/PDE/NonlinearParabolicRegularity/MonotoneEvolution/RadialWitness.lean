module

public import PaperLib.Analysis.NonlinearParabolicRegularity.MonotoneEvolution.Dissipation
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Radial Power Dual Operator, Separation Witnesses, and Decay Sharpness

On a real Hilbert space `H`, this module defines the radial `p`-power dual operator
`radialPowerDualOp c₀ p v = (c₀ * ‖v‖ ^ (p - 2)) • InnerProductSpace.toDual ℝ H v`, constructs
`[Nontrivial H]` separation witnesses for `IsShiftedMonotoneOn`, `IsStronglyMonotoneOn`, and
`IsPivotPCoerciveOn`, and builds explicit weak solutions establishing sharpness of slow-diffusion
decay (`2 < p`), fast-diffusion extinction (`1 < p < 2`), and the failure of initial-data-free
universal smoothing in the fast-diffusion regime.

## Main declarations

* `PDE.radialPowerDualOp`, `PDE.radialPowerDualOp_def`, `PDE.radialPowerDualOp_apply`,
  `PDE.radialPowerDualOp_zero`, `PDE.radialPowerDualOp_apply_self`,
  `PDE.isPivotPCoerciveOn_radialPowerDualOp`, `PDE.isStronglyMonotoneOn_toDual`,
  `PDE.isShiftedMonotoneOn_neg_toDual_one`.
* `PDE.not_isShiftedMonotoneOn_neg_toDual_zero`,
  `PDE.exists_isShiftedMonotoneOn_and_not_isShiftedMonotoneOn`,
  `PDE.not_isStronglyMonotoneOn_neg_toDual`,
  `PDE.exists_isStronglyMonotoneOn_and_not_isStronglyMonotoneOn`,
  `PDE.not_isPivotPCoerciveOn_neg_toDual`,
  `PDE.exists_isPivotPCoerciveOn_and_not_isPivotPCoerciveOn`.
* `PDE.exists_radial_weakSolution_slow_diffusion_eq`,
  `PDE.exists_radial_weakSolution_fast_diffusion_eq`,
  `PDE.exists_radial_weakSolution_fast_diffusion_gt`.
-/

public section

noncomputable section

namespace PDE

open Filter MeasureTheory Set TauCeti TauCeti.PDE
open scoped Topology InnerProductSpace

/-! ### Radial `p`-power operator, `[Nontrivial]` separation witnesses, and sharpness -/

section RadialPowerOperator

private theorem hasDerivAt_max_zero_rpow {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max s 0 ^ q) (q * max x 0 ^ (q - 1)) x := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hzero : (fun s : ℝ ↦ max s 0 ^ q) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hx] with s hs; rw [max_eq_right hs.le, Real.zero_rpow hq0]
    rw [max_eq_right hx.le, Real.zero_rpow hq1, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero
  · rw [max_self, Real.zero_rpow hq1, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t ↦ |t| ^ (q - 1)) (fun t ↦ ?_) ?_
    · have h0 : 0 ≤ max t 0 := le_max_right _ _
      have hle : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
      rw [zero_add, max_self, Real.zero_rpow hq0, sub_zero, smul_eq_mul, norm_mul,
        Real.norm_eq_abs, abs_inv, Real.norm_of_nonneg (Real.rpow_nonneg h0 q)]
      rcases eq_or_ne t 0 with rfl | ht
      · simp [Real.zero_rpow hq1]
      · calc |t|⁻¹ * max t 0 ^ q ≤ |t|⁻¹ * |t| ^ q := by gcongr
          _ = |t| ^ (-1 : ℝ) * |t| ^ q := by rw [Real.rpow_neg_one]
          _ = |t| ^ (q - 1) := by rw [← Real.rpow_add (abs_pos.2 ht)]; ring_nf
    · have hcont : Continuous fun t : ℝ ↦ |t| ^ (q - 1) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow hq1] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · have hpos : (fun s : ℝ ↦ max s 0 ^ q) =ᶠ[𝓝 x] fun s ↦ s ^ q := by
      filter_upwards [Ioi_mem_nhds hx] with s hs; rw [max_eq_left hs.le]
    rw [max_eq_left hx.le]
    exact (Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')).congr_of_eventuallyEq hpos

private theorem memLp_two_restrict_Ioo_of_continuous {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {g : ℝ → E} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The radial `p`-power dual operator `v ↦ c₀ * ‖v‖ ^ (p - 2) • ⟪v, ·⟫_ℝ` on a real Hilbert
space `H`, modeling the homogeneous `p`-Laplace / porous-medium / fast-diffusion dissipation law. -/
def radialPowerDualOp (c₀ p : ℝ) (v : H) : StrongDual ℝ H :=
  (c₀ * ‖v‖ ^ (p - 2)) • InnerProductSpace.toDual ℝ H v

/-- Definitional unfolding of `radialPowerDualOp c₀ p v` as a scalar multiple of the Riesz dual
`InnerProductSpace.toDual ℝ H v`. -/
theorem radialPowerDualOp_def (c₀ p : ℝ) (v : H) :
    radialPowerDualOp c₀ p v = (c₀ * ‖v‖ ^ (p - 2)) • InnerProductSpace.toDual ℝ H v := by
  rfl

/-- Evaluation of `radialPowerDualOp c₀ p v` on a vector `w : H`. -/
@[simp, grind =]
theorem radialPowerDualOp_apply (c₀ p : ℝ) (v w : H) :
    radialPowerDualOp c₀ p v w = c₀ * ‖v‖ ^ (p - 2) * ⟪v, w⟫_ℝ := by
  simp [radialPowerDualOp]

/-- The radial `p`-power dual operator vanishes at `0 : H` for all real parameters `c₀` and `p`. -/
@[simp, grind =]
theorem radialPowerDualOp_zero (c₀ p : ℝ) :
    radialPowerDualOp c₀ p (0 : H) = 0 := by
  simp [radialPowerDualOp]

/-- On the diagonal, `radialPowerDualOp c₀ p v v = c₀ * ‖v‖ ^ p` for every `v : H` when `0 < p`. -/
theorem radialPowerDualOp_apply_self {p : ℝ} (hp : 0 < p) (c₀ : ℝ) (v : H) :
    radialPowerDualOp c₀ p v v = c₀ * ‖v‖ ^ p := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [Real.zero_rpow hp.ne']
  · rw [radialPowerDualOp_apply, real_inner_self_eq_norm_sq, mul_assoc,
      ← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_add (norm_pos_iff.2 hv)]
    congr 2; ring

/-- For `0 < p` and `0 < c₀`, `radialPowerDualOp c₀ p` is pivot `p`-coercive on `Set.univ` with
constant `c₀` relative to `ContinuousLinearMap.id ℝ H`. -/
theorem isPivotPCoerciveOn_radialPowerDualOp {p c₀ : ℝ} (hp : 0 < p) (hc₀ : 0 < c₀) :
    IsPivotPCoerciveOn (ContinuousLinearMap.id ℝ H) Set.univ
      (fun _ ↦ radialPowerDualOp c₀ p) p c₀ :=
  isPivotPCoerciveOn_iff.2 ⟨hp, hc₀, fun _ _ v ↦ by simp [radialPowerDualOp_apply_self hp]⟩

/-- The Riesz duality map `InnerProductSpace.toDual ℝ H` is strongly monotone on `Set.univ` with
coercivity `1` and shift `0`. -/
theorem isStronglyMonotoneOn_toDual :
    IsStronglyMonotoneOn (ContinuousLinearMap.id ℝ H) Set.univ
      (fun _ v ↦ InnerProductSpace.toDual ℝ H v) 1 0 :=
  isStronglyMonotoneOn_iff.2 ⟨zero_lt_one, fun _ _ _ _ ↦ by simp [← map_sub]⟩

/-- The anti-dissipative linear operator `-InnerProductSpace.toDual ℝ H` is shifted monotone on
`Set.univ` with shift `ω = 1`. -/
theorem isShiftedMonotoneOn_neg_toDual_one :
    IsShiftedMonotoneOn (ContinuousLinearMap.id ℝ H) Set.univ
      (fun _ v ↦ -InnerProductSpace.toDual ℝ H v) 1 := by
  rw [isShiftedMonotoneOn_iff]
  intro _ _ v₁ v₂
  rw [sub_apply, neg_apply, neg_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.id_apply]
  have hinner : -⟪v₁, v₁ - v₂⟫_ℝ - -⟪v₂, v₁ - v₂⟫_ℝ = -⟪v₁ - v₂, v₁ - v₂⟫_ℝ := by
    rw [inner_sub_left]; ring
  rw [hinner, real_inner_self_eq_norm_sq]; linarith

private theorem radial_memLp_and_weakDeriv {a b : ℝ} {φ φ' : ℝ → ℝ} (e : H)
    (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ')
    (hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t) :
    MemLp (fun t ↦ φ t • e) 2 (volume.restrict (Ioo a b)) ∧
      MemLp (fun t ↦ φ' t • InnerProductSpace.toDual ℝ H e) 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ (ContinuousLinearMap.id ℝ H).gelfandDual (φ t • e))
        (fun t ↦ φ' t • InnerProductSpace.toDual ℝ H e) 1 := by
  have hu_cont : Continuous fun t ↦ φ t • e := hφ_cont.smul continuous_const
  have hu'_cont : Continuous fun t ↦ φ' t • InnerProductSpace.toDual ℝ H e :=
    hφ'_cont.smul continuous_const
  have hgelfand_eq : (fun t ↦ (ContinuousLinearMap.id ℝ H).gelfandDual (φ t • e)) =
      fun t ↦ φ t • InnerProductSpace.toDual ℝ H e := by ext t v; simp
  refine ⟨memLp_two_restrict_Ioo_of_continuous hu_cont,
    memLp_two_restrict_Ioo_of_continuous hu'_cont, ?_⟩
  rw [hgelfand_eq]
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    ((hφ_cont.smul continuous_const).locallyIntegrable.locallyIntegrableOn _)
    (hu'_cont.locallyIntegrable.locallyIntegrableOn _) fun t ht ↦ ?_
  simpa using
    ((hφ_deriv t ht).smul_const (InnerProductSpace.toDual ℝ H e)).hasFDerivAt.hasLineDerivAt 1

private theorem neg_mul_rpow_smul_add_radialPowerDualOp_eq_zero {c₀ p r : ℝ} {e : H}
    (hp₁ : 1 < p) (he : ‖e‖ = 1) (hr : 0 ≤ r) :
    (-c₀ * r ^ (p - 1)) • InnerProductSpace.toDual ℝ H e + radialPowerDualOp c₀ p (r • e) = 0 := by
  ext w
  have hnorm : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr]
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
    radialPowerDualOp_apply, hnorm, real_inner_smul_left, zero_apply, smul_eq_mul]
  rcases hr.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (sub_ne_zero.2 hp₁.ne')]; ring
  · have hpow : r ^ (p - 2) * r = r ^ (p - 1) := by
      have := Real.rpow_add hpos (p - 2) 1
      rw [Real.rpow_one] at this; exact this.symm.trans (by congr 1; ring)
    calc -c₀ * r ^ (p - 1) * ⟪e, w⟫_ℝ + c₀ * r ^ (p - 2) * (r * ⟪e, w⟫_ℝ)
        = (-c₀ * r ^ (p - 1) + c₀ * (r ^ (p - 2) * r)) * ⟪e, w⟫_ℝ := by ring
      _ = 0 := by rw [hpow]; ring

section NontrivialWitnesses

variable [Nontrivial H]

/-- On any nontrivial real Hilbert space `H`, `-InnerProductSpace.toDual ℝ H` fails monotonicity
(`ω = 0`) on `Set.univ`. -/
theorem not_isShiftedMonotoneOn_neg_toDual_zero :
    ¬ IsShiftedMonotoneOn (ContinuousLinearMap.id ℝ H) Set.univ
      (fun _ v ↦ -InnerProductSpace.toDual ℝ H v) 0 := by
  intro hmon
  obtain ⟨e, he⟩ := exists_norm_eq (E := H) zero_le_one
  have hle := hmon.le_sub_apply (mem_univ (0 : ℝ)) e 0
  simp only [sub_zero, ContinuousLinearMap.id_apply, he, one_pow, neg_zero, zero_mul, map_zero,
    neg_apply, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] at hle
  norm_num at hle

/-- Non-vacuity and non-tautology separation for `IsShiftedMonotoneOn` on `[Nontrivial H]`. -/
theorem exists_isShiftedMonotoneOn_and_not_isShiftedMonotoneOn :
    (∃ A : ℝ → H → StrongDual ℝ H,
      IsShiftedMonotoneOn (ContinuousLinearMap.id ℝ H) Set.univ A 0) ∧
    (∃ A : ℝ → H → StrongDual ℝ H,
      ¬ IsShiftedMonotoneOn (ContinuousLinearMap.id ℝ H) Set.univ A 0) :=
  ⟨⟨fun _ v ↦ InnerProductSpace.toDual ℝ H v, isStronglyMonotoneOn_toDual.isShiftedMonotoneOn⟩,
   ⟨fun _ v ↦ -InnerProductSpace.toDual ℝ H v, not_isShiftedMonotoneOn_neg_toDual_zero⟩⟩

/-- On any nontrivial real Hilbert space `H`, `-InnerProductSpace.toDual ℝ H` fails
`IsStronglyMonotoneOn` on `Set.univ` at shift `ω = 1` for every `μ : ℝ`. -/
theorem not_isStronglyMonotoneOn_neg_toDual (μ : ℝ) :
    ¬ IsStronglyMonotoneOn (ContinuousLinearMap.id ℝ H) Set.univ
      (fun _ v ↦ -InnerProductSpace.toDual ℝ H v) μ 1 := by
  intro hmon
  have hμ : 0 < μ := hmon.pos
  obtain ⟨e, he⟩ := exists_norm_eq (E := H) zero_le_one
  have hle := hmon.le_sub_apply (mem_univ (0 : ℝ)) e 0
  simp only [sub_zero, ContinuousLinearMap.id_apply, he, one_pow, mul_one, map_zero, neg_zero,
    neg_apply, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] at hle
  linarith

/-- Non-vacuity and non-tautology separation for `IsStronglyMonotoneOn` on `[Nontrivial H]`. -/
theorem exists_isStronglyMonotoneOn_and_not_isStronglyMonotoneOn :
    (∃ A : ℝ → H → StrongDual ℝ H,
      IsStronglyMonotoneOn (ContinuousLinearMap.id ℝ H) Set.univ A 1 0) ∧
    (∃ A : ℝ → H → StrongDual ℝ H,
      ¬ IsStronglyMonotoneOn (ContinuousLinearMap.id ℝ H) Set.univ A 1 0) :=
  ⟨⟨fun _ v ↦ InnerProductSpace.toDual ℝ H v, isStronglyMonotoneOn_toDual⟩,
   ⟨fun _ v ↦ -InnerProductSpace.toDual ℝ H v, fun h ↦
      not_isStronglyMonotoneOn_neg_toDual 1 (h.mono_shift zero_le_one)⟩⟩

/-- On any nontrivial real Hilbert space `H`, `-InnerProductSpace.toDual ℝ H` fails
`IsPivotPCoerciveOn` on `Set.univ` for all parameters `p, c₀ : ℝ`. -/
theorem not_isPivotPCoerciveOn_neg_toDual (p c₀ : ℝ) :
    ¬ IsPivotPCoerciveOn (ContinuousLinearMap.id ℝ H) Set.univ
      (fun _ v ↦ -InnerProductSpace.toDual ℝ H v) p c₀ := by
  intro hcoer
  have hc₀ : 0 < c₀ := hcoer.const_pos
  obtain ⟨e, he⟩ := exists_norm_eq (E := H) zero_le_one
  have hle := hcoer.le_apply (mem_univ (0 : ℝ)) e
  simp only [ContinuousLinearMap.id_apply, he, Real.one_rpow, mul_one,
    neg_apply, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] at hle
  linarith

/-- Non-vacuity and non-tautology separation for `IsPivotPCoerciveOn` on `[Nontrivial H]`. -/
theorem exists_isPivotPCoerciveOn_and_not_isPivotPCoerciveOn {p c₀ : ℝ} (hp : 0 < p)
    (hc₀ : 0 < c₀) :
    (∃ A : ℝ → H → StrongDual ℝ H,
      IsPivotPCoerciveOn (ContinuousLinearMap.id ℝ H) Set.univ A p c₀) ∧
    (∃ A : ℝ → H → StrongDual ℝ H,
      ¬ IsPivotPCoerciveOn (ContinuousLinearMap.id ℝ H) Set.univ A p c₀) :=
  ⟨⟨fun _ ↦ radialPowerDualOp c₀ p, isPivotPCoerciveOn_radialPowerDualOp hp hc₀⟩,
   ⟨fun _ v ↦ -InnerProductSpace.toDual ℝ H v, not_isPivotPCoerciveOn_neg_toDual p c₀⟩⟩

/-- **Sharpness of slow-diffusion decay (`2 < p`) and absence of finite-time extinction.** On any
nontrivial real Hilbert space `H`, for `2 < p`, `0 < c₀`, and `0 < u₀`, there exists a globally
continuous weak solution `u` of `u' t + radialPowerDualOp c₀ p (u t) = 0` on `(a, b)` with
`‖u a‖ = u₀`, `u t ≠ 0` for all `t ≥ a`, and
`‖u t‖ = (‖u a‖ ^ (2 - p) + (p - 2) * c₀ * (t - a)) ^ (-1 / (p - 2))` for every `t ≥ a`. -/
theorem exists_radial_weakSolution_slow_diffusion_eq {a b p c₀ u₀ : ℝ}
    (hp : 2 < p) (hc₀ : 0 < c₀) (hu₀ : 0 < u₀) :
    ∃ (u : ℝ → H) (u' : ℝ → StrongDual ℝ H),
      Continuous u ∧ MemLp u 2 (volume.restrict (Ioo a b)) ∧
      MemLp u' 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ (ContinuousLinearMap.id ℝ H).gelfandDual (u t)) u' 1 ∧
      (∀ t ∈ Ioo a b, u' t + radialPowerDualOp c₀ p (u t) = 0) ∧ ‖u a‖ = u₀ ∧
      ∀ t ∈ Ici a, u t ≠ 0 ∧
        ‖u t‖ = (‖u a‖ ^ (2 - p) + (p - 2) * c₀ * (t - a)) ^ (-1 / (p - 2)) := by
  obtain ⟨e, he⟩ := exists_norm_eq (E := H) zero_le_one
  have hp2 : 0 < p - 2 := sub_pos.2 hp
  set g : ℝ → ℝ := fun t ↦ u₀ ^ (2 - p) + (p - 2) * c₀ * max (t - a) 0
  have hg_pos : ∀ t, 0 < g t := fun t ↦
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hu₀ _)
      (mul_nonneg (mul_nonneg hp2.le hc₀.le) (le_max_right _ _))
  set φ : ℝ → ℝ := fun t ↦ g t ^ (-1 / (p - 2))
  set φ' : ℝ → ℝ := fun t ↦ -c₀ * φ t ^ (p - 1)
  have hφ_pos : ∀ t, 0 < φ t := fun t ↦ Real.rpow_pos_of_pos (hg_pos t) _
  have hφ_cont : Continuous φ :=
    ((by fun_prop : Continuous fun t : ℝ ↦ t - a).max continuous_const |>
      fun hc ↦ (continuous_const.add (continuous_const.mul hc))).rpow_const
      fun t ↦ Or.inl (hg_pos t).ne'
  have hφ'_cont : Continuous φ' :=
    continuous_const.mul (hφ_cont.rpow_const fun _ ↦ Or.inr (by linarith))
  have hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hta : 0 < t - a := sub_pos.2 ht.1
    have hloc : φ =ᶠ[𝓝 t] fun s ↦ (u₀ ^ (2 - p) + (p - 2) * c₀ * (s - a)) ^ (-1 / (p - 2)) := by
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      simp only [φ, g, max_eq_left (sub_pos.2 hs).le]
    have hg_t : 0 < u₀ ^ (2 - p) + (p - 2) * c₀ * (t - a) := by
      simpa only [g, max_eq_left hta.le] using hg_pos t
    have hd_inner :
        HasDerivAt (fun s ↦ u₀ ^ (2 - p) + (p - 2) * c₀ * (s - a)) ((p - 2) * c₀) t := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id t).sub_const a).const_mul ((p - 2) * c₀)).const_add (u₀ ^ (2 - p))
    refine ((hd_inner.rpow_const (p := -1 / (p - 2)) (Or.inl hg_t.ne')).congr_of_eventuallyEq
      hloc).congr_deriv ?_
    have hφt : φ t = (u₀ ^ (2 - p) + (p - 2) * c₀ * (t - a)) ^ (-1 / (p - 2)) := by
      simp only [φ, g, max_eq_left hta.le]
    simp only [φ', hφt, ← Real.rpow_mul hg_t.le]
    have hexp : -1 / (p - 2) * (p - 1) = -1 / (p - 2) - 1 := by have := hp2.ne'; field_simp; ring
    rw [hexp]; have := hp2.ne'; field_simp
  obtain ⟨hu_lp, hu'_lp, hweak⟩ :=
    radial_memLp_and_weakDeriv (a := a) (b := b) e hφ_cont hφ'_cont hφ_deriv
  have hnorm_u : ∀ t, ‖φ t • e‖ = φ t := fun t ↦ by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (hφ_pos t).le]
  have hua : ‖φ a • e‖ = u₀ := by
    rw [hnorm_u]
    simp only [φ, g, sub_self, max_self, mul_zero, add_zero, ← Real.rpow_mul hu₀.le]
    have hexp : (2 - p) * (-1 / (p - 2)) = 1 := by have := hp2.ne'; field_simp; ring
    rw [hexp, Real.rpow_one]
  refine ⟨fun t ↦ φ t • e, fun t ↦ φ' t • InnerProductSpace.toDual ℝ H e,
    hφ_cont.smul continuous_const, hu_lp, hu'_lp, hweak,
    fun t _ ↦ neg_mul_rpow_smul_add_radialPowerDualOp_eq_zero (by linarith) he (hφ_pos t).le,
    hua, fun t ht ↦ ⟨fun h0 ↦ (hφ_pos t).ne' (by simpa [h0] using (hnorm_u t).symm), ?_⟩⟩
  rw [hnorm_u, hua]; simp only [φ, g, max_eq_left (sub_nonneg.2 ht)]

/-- **Sharpness of fast-diffusion decay and finite-time extinction (`1 < p < 2`).** On any
nontrivial real Hilbert space `H`, for `1 < p < 2`, `0 < c₀`, and `0 ≤ u₀`, there exists a globally
continuous weak solution `u` of `u' t + radialPowerDualOp c₀ p (u t) = 0` on `(a, b)` with
`‖u a‖ = u₀`, `‖u t‖ = max (‖u a‖ ^ (2 - p) - (2 - p) * c₀ * (t - a)) 0 ^ (1 / (2 - p))` for all
`t : ℝ`, and `u t = 0` for all `t ≥ a + ‖u a‖ ^ (2 - p) / ((2 - p) * c₀)`. -/
theorem exists_radial_weakSolution_fast_diffusion_eq {a b p c₀ u₀ : ℝ}
    (hp₁ : 1 < p) (hp₂ : p < 2) (hc₀ : 0 < c₀) (hu₀ : 0 ≤ u₀) :
    ∃ (u : ℝ → H) (u' : ℝ → StrongDual ℝ H),
      Continuous u ∧ MemLp u 2 (volume.restrict (Ioo a b)) ∧
      MemLp u' 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ (ContinuousLinearMap.id ℝ H).gelfandDual (u t)) u' 1 ∧
      (∀ t, u' t + radialPowerDualOp c₀ p (u t) = 0) ∧ ‖u a‖ = u₀ ∧
      (∀ t, ‖u t‖ = max (‖u a‖ ^ (2 - p) - (2 - p) * c₀ * (t - a)) 0 ^ (1 / (2 - p))) ∧
      ∀ t, a + ‖u a‖ ^ (2 - p) / ((2 - p) * c₀) ≤ t → u t = 0 := by
  obtain ⟨e, he⟩ := exists_norm_eq (E := H) zero_le_one
  have h2p : 0 < 2 - p := sub_pos.2 hp₂
  have hq : 1 < 1 / (2 - p) := (one_lt_div h2p).2 (by linarith)
  set g : ℝ → ℝ := fun t ↦ u₀ ^ (2 - p) - (2 - p) * c₀ * (t - a)
  set φ : ℝ → ℝ := fun t ↦ max (g t) 0 ^ (1 / (2 - p))
  set φ' : ℝ → ℝ := fun t ↦ -c₀ * φ t ^ (p - 1)
  have hφ_nn : ∀ t, 0 ≤ φ t := fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hφ_cont : Continuous φ :=
    ((by fun_prop : Continuous g).max continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)
  have hφ'_cont : Continuous φ' :=
    continuous_const.mul (hφ_cont.rpow_const fun _ ↦ Or.inr (sub_pos.2 hp₁).le)
  have hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have hg_d : HasDerivAt g (-((2 - p) * c₀)) t := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id t).sub_const a).const_mul ((2 - p) * c₀)).const_sub (u₀ ^ (2 - p))
    refine ((hasDerivAt_max_zero_rpow hq (g t)).comp t hg_d).congr_deriv ?_
    have hpow : φ t ^ (p - 1) = max (g t) 0 ^ (1 / (2 - p) - 1) := by
      simp only [φ, ← Real.rpow_mul (le_max_right _ _)]
      congr 1; have := h2p.ne'; field_simp; ring
    simp only [φ', hpow]; have := h2p.ne'; field_simp
  obtain ⟨hu_lp, hu'_lp, hweak⟩ :=
    radial_memLp_and_weakDeriv (a := a) (b := b) e hφ_cont hφ'_cont (fun t _ ↦ hφ_deriv t)
  have hnorm_u : ∀ t, ‖φ t • e‖ = φ t := fun t ↦ by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (hφ_nn t)]
  have hua : ‖φ a • e‖ = u₀ := by
    rw [hnorm_u]
    simp only [φ, g, sub_self, mul_zero, sub_zero, max_eq_left (Real.rpow_nonneg hu₀ _),
      ← Real.rpow_mul hu₀]
    have hexp : (2 - p) * (1 / (2 - p)) = 1 := by have := h2p.ne'; field_simp
    rw [hexp, Real.rpow_one]
  refine ⟨fun t ↦ φ t • e, fun t ↦ φ' t • InnerProductSpace.toDual ℝ H e,
    hφ_cont.smul continuous_const, hu_lp, hu'_lp, hweak,
    fun t ↦ neg_mul_rpow_smul_add_radialPowerDualOp_eq_zero hp₁ he (hφ_nn t), hua,
    fun t ↦ by rw [hnorm_u, hua], fun t ht ↦ ?_⟩
  rw [hua] at ht
  have hmul : u₀ ^ (2 - p) ≤ (2 - p) * c₀ * (t - a) := by
    rw [mul_comm]; exact (div_le_iff₀ (mul_pos h2p hc₀)).1 (by linarith)
  have hφ0 : φ t = 0 := by
    simp only [φ, g, max_eq_right (by linarith : u₀ ^ (2 - p) - (2 - p) * c₀ * (t - a) ≤ 0),
      Real.zero_rpow (one_div_ne_zero h2p.ne')]
  simp [hφ0]

/-- **Absence of initial-data-independent universal smoothing in fast diffusion (`1 < p < 2`).**
On any nontrivial real Hilbert space `H`, for every `t₀ ∈ (a, b]` and `M : ℝ`, there exists a weak
solution `u` of `u' t + radialPowerDualOp c₀ p (u t) = 0` on `(a, b)` with `M < ‖u t₀‖`. -/
theorem exists_radial_weakSolution_fast_diffusion_gt {a b p c₀ t₀ : ℝ}
    (hp₁ : 1 < p) (hp₂ : p < 2) (hc₀ : 0 < c₀) (ht₀ : t₀ ∈ Ioc a b) (M : ℝ) :
    ∃ (u : ℝ → H) (u' : ℝ → StrongDual ℝ H),
      ContinuousOn u (Icc a b) ∧ MemLp u 2 (volume.restrict (Ioo a b)) ∧
      MemLp u' 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ (ContinuousLinearMap.id ℝ H).gelfandDual (u t)) u' 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), u' t + radialPowerDualOp c₀ p (u t) = 0) ∧
      M < ‖u t₀‖ := by
  have h2p : 0 < 2 - p := sub_pos.2 hp₂
  set K : ℝ := max M 0 + 1
  have hK_pos : 0 < K := by positivity
  set B₀ : ℝ := K ^ (2 - p) + (2 - p) * c₀ * (t₀ - a)
  have hB₀_pos : 0 < B₀ := add_pos (Real.rpow_pos_of_pos hK_pos _)
    (mul_pos (mul_pos h2p hc₀) (sub_pos.2 ht₀.1))
  set u₀ : ℝ := B₀ ^ (1 / (2 - p))
  obtain ⟨u, u', hu_cont, hu_lp, hu'_lp, hweak, heq, hua, hnorm, -⟩ :=
    exists_radial_weakSolution_fast_diffusion_eq (H := H) (a := a) (b := b)
      hp₁ hp₂ hc₀ (Real.rpow_pos_of_pos hB₀_pos _).le
  refine ⟨u, u', hu_cont.continuousOn, hu_lp, hu'_lp, hweak, Eventually.of_forall heq, ?_⟩
  have hu₀_pow : u₀ ^ (2 - p) = B₀ := by
    simp only [u₀, ← Real.rpow_mul hB₀_pos.le]
    have hexp : 1 / (2 - p) * (2 - p) = 1 := by have := h2p.ne'; field_simp
    rw [hexp, Real.rpow_one]
  have hut₀ : ‖u t₀‖ = K := by
    rw [hnorm t₀, hua, hu₀_pow]
    have hdiff : B₀ - (2 - p) * c₀ * (t₀ - a) = K ^ (2 - p) := by simp only [B₀]; ring
    rw [hdiff, max_eq_left (Real.rpow_nonneg hK_pos.le _), ← Real.rpow_mul hK_pos.le]
    have hexp : (2 - p) * (1 / (2 - p)) = 1 := by have := h2p.ne'; field_simp
    rw [hexp, Real.rpow_one]
  exact hut₀ ▸ lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)

end NontrivialWitnesses

end RadialPowerOperator

end PDE
