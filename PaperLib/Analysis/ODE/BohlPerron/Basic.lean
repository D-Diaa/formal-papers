/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonautonomous Bounded-Delay Linear Carathéodory FDEs: Operators, Solutions, and Well-Posedness

Foundational theory for nonautonomous bounded-delay linear Carathéodory equations
$x'(t) = L(t) x + f(t)$ on arbitrary real normed and Banach spaces $E$ (without finite-dimensional
or separability assumptions). Bochner measurability is expressed via `StronglyMeasurable`, and
additivity of `L t` is stated a.e. on `[0, ∞)` over strongly measurable curves bounded on
`[t - τ, t]` to accommodate totalized Bochner integrals.

## Main declarations

* `ODE.IsDelayCaratheodoryLinearOp`, `ODE.isDelayCaratheodoryLinearOp_def`,
  `ODE.isDelayCaratheodoryLinearOp_iff`, accessors (`.tau_nonneg`, `.bound_nonneg`, `.ae_map_add`,
  `.map_smul`, `.ae_map_sub`, `.map_zero`, `.aestronglyMeasurable`, `.ae_norm_le`, `.congr_ae`,
  `.ae_eq_of_eqOn_Icc`, `.integrableOn_Icc`), constructors (`isDelayCaratheodoryLinearOp_zero`,
  `.mono`, `.add`, `.smul`, `.neg`, `.finset_sum`, `.delayApply`, `.volterraKernel`,
  `.volterraKernel_mul`).
* `ODE.IsDelayLinearSolFrom`, `ODE.isDelayLinearSolFrom_def`, `ODE.isDelayLinearSolFrom_iff`,
  accessors (`.eq_of_le`, `.eq_init`, `.acOn`, `.continuousOn`, `.ae_hasDerivAt`,
  `.stronglyMeasurable`, `.measurable`, `.locallyBounded`, `.of_eqOn_Iic`),
  `ODE.isDelayLinearSolFrom_iff_integral`, and linearity (`.add`, `.smul`, `.sub`, `.zero`).
* Global well-posedness & Grönwall: `ODE.existsUnique_on_Icc_of_isDelayCaratheodoryLinearOp`,
  `ODE.existsUnique_isDelayLinearSolFrom`, `ODE.delayLinearSol`, `ODE.delayLinearSol_spec`,
  `ODE.eq_delayLinearSol_of_isDelayLinearSolFrom`, `ODE.isDelayLinearSolFrom_iff_eq_delayLinearSol`,
  `ODE.delayLinearSol_eq_of_le`, `ODE.delayLinearSol_init`, `ODE.continuousOn_delayLinearSol`,
  `ODE.delayLinearSol_eq_integral`, `ODE.norm_le_gronwall_of_isDelayLinearSolFrom_at`,
  `ODE.norm_le_gronwall_of_isDelayLinearSolFrom`.
* Witnesses: `ODE.exists_isDelayLinearSolFrom_witness`, `ODE.not_isDelayCaratheodoryLinearOp_sq`.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace ODE

section Helpers

private lemma stronglyMeasurable_of_eqOn_Iic_continuousOn {E : Type*} [NormedAddCommGroup E]
    {φ x : ℝ → E} {t₀ : ℝ} (hφ : StronglyMeasurable φ)
    (hx_eq : ∀ t ≤ t₀, x t = φ t) (hx_cont : ContinuousOn x (Ici t₀)) :
    StronglyMeasurable x := by
  have hcont := hx_cont.comp_continuous (continuous_id.max continuous_const)
    fun t ↦ le_max_right t t₀
  have heq : x = (Iic t₀).piecewise φ (fun t ↦ x (max t t₀)) := by
    ext t; by_cases ht : t ≤ t₀
    · simp [Set.piecewise_eq_of_mem, mem_Iic.mpr ht, hx_eq t ht]
    · simp [Set.piecewise_eq_of_notMem, mem_Iic, ht, max_eq_left (not_le.mp ht).le]
  rw [heq]; exact hφ.piecewise measurableSet_Iic hcont.stronglyMeasurable

private lemma locallyBounded_of_eqOn_Iic_continuousOn {E : Type*} [NormedAddCommGroup E]
    {φ x : ℝ → E} {t₀ : ℝ} (hφ : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hx_eq : ∀ t ≤ t₀, x t = φ t) (hx_cont : ContinuousOn x (Ici t₀)) :
    ∀ a b : ℝ, ∃ C : ℝ, ∀ s ∈ Icc a b, ‖x s‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hφ; intro a b
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx_cont.mono (Icc_subset_Ici_self : Icc t₀ (max t₀ b) ⊆ Ici t₀))
  refine ⟨max C₀ C₁, fun s hs ↦ ?_⟩
  by_cases hs₀ : s ≤ t₀
  · rw [hx_eq s hs₀]; exact (hC₀ s hs₀).trans (le_max_left C₀ C₁)
  · exact (hC₁ s ⟨(not_le.mp hs₀).le, hs.2.trans (le_max_right t₀ b)⟩).trans (le_max_right C₀ C₁)

private lemma Icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (hb : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, mem_Iio.mpr hb, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

private lemma Ici_eq_iUnion_Icc (t₀ : ℝ) : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + (n : ℝ) + 1) := by
  ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
  refine ⟨fun ht ↦ ?_, fun ⟨_, h1, _⟩ ↦ h1⟩
  obtain ⟨n, _⟩ := exists_nat_gt (t - t₀); exact ⟨n, ht, by linarith⟩

private lemma neZero_volume_restrict_Ici (a : ℝ) : NeZero (volume.restrict (Ici a)) := by
  refine ⟨fun h0 ↦ ?_⟩
  have htop : volume (Ici a) = 0 := by
    have := congrArg (fun μ : Measure ℝ ↦ μ (Ici a)) h0
    simpa only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] using this
  simp [Real.volume_Ici] at htop

private lemma intervalIntegrable_opNorm_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → E →L[ℝ] E} {C_K a b : ℝ} (hab : a ≤ b)
    (hK : AEStronglyMeasurable K volume) (hKb : ∀ s, ‖K s‖ ≤ C_K) :
    IntervalIntegrable (fun s ↦ ‖K s‖) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (integrableOn_const (C := C_K) (hs := measure_Ioc_lt_top.ne)).mono'
    (hK.norm.mono_measure Measure.restrict_le_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hKb s)

end Helpers

/-! ### Delay Carathéodory linear operators -/

section DelayCaratheodoryLinearOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A time-dependent operator `L : ℝ → (ℝ → E) → E` is a **delay Carathéodory linear operator**
with delay `τ ≥ 0` and bound `M ≥ 0` if it is scalar-homogeneous, a.e. additive on strongly
measurable curves bounded on `[t - τ, t]`, preserves strong measurability on `[t₀, ∞)` for locally
bounded strongly measurable curves, and obeys `‖L t x‖ ≤ M * B` a.e. when `‖x s‖ ≤ B` on
`[t - τ, t]`. -/
@[expose] def IsDelayCaratheodoryLinearOp (L : ℝ → (ℝ → E) → E) (τ M : ℝ) : Prop :=
  0 ≤ τ ∧ 0 ≤ M ∧
    (∀ᵐ t ∂volume.restrict (Ici 0), ∀ x y : ℝ → E, StronglyMeasurable x → StronglyMeasurable y →
      (∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖x s‖ ≤ B) →
      (∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖y s‖ ≤ B) → L t (x + y) = L t x + L t y) ∧
    (∀ t (c : ℝ) (x : ℝ → E), L t (c • x) = c • L t x) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → E, StronglyMeasurable x →
      (∀ a b : ℝ, ∃ C : ℝ, ∀ s ∈ Icc a b, ‖x s‖ ≤ C) →
      AEStronglyMeasurable (fun t ↦ L t x) (volume.restrict (Ici t₀))) ∧
    (∀ᵐ t ∂volume.restrict (Ici 0), ∀ (x : ℝ → E) (B : ℝ), 0 ≤ B →
      (∀ s ∈ Icc (t - τ) t, ‖x s‖ ≤ B) → ‖L t x‖ ≤ M * B)

/-- Definitional unfolding of `ODE.IsDelayCaratheodoryLinearOp`. -/
theorem isDelayCaratheodoryLinearOp_def (L : ℝ → (ℝ → E) → E) (τ M : ℝ) :
    IsDelayCaratheodoryLinearOp L τ M = (0 ≤ τ ∧ 0 ≤ M ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), ∀ x y : ℝ → E, StronglyMeasurable x → StronglyMeasurable y →
        (∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖x s‖ ≤ B) →
        (∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖y s‖ ≤ B) → L t (x + y) = L t x + L t y) ∧
      (∀ t (c : ℝ) (x : ℝ → E), L t (c • x) = c • L t x) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → E, StronglyMeasurable x →
        (∀ a b : ℝ, ∃ C : ℝ, ∀ s ∈ Icc a b, ‖x s‖ ≤ C) →
        AEStronglyMeasurable (fun t ↦ L t x) (volume.restrict (Ici t₀))) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), ∀ (x : ℝ → E) (B : ℝ), 0 ≤ B →
        (∀ s ∈ Icc (t - τ) t, ‖x s‖ ≤ B) → ‖L t x‖ ≤ M * B)) := rfl

@[simp, grind =]
theorem isDelayCaratheodoryLinearOp_iff (L : ℝ → (ℝ → E) → E) (τ M : ℝ) :
    IsDelayCaratheodoryLinearOp L τ M ↔ 0 ≤ τ ∧ 0 ≤ M ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), ∀ x y : ℝ → E, StronglyMeasurable x → StronglyMeasurable y →
        (∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖x s‖ ≤ B) →
        (∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖y s‖ ≤ B) → L t (x + y) = L t x + L t y) ∧
      (∀ t (c : ℝ) (x : ℝ → E), L t (c • x) = c • L t x) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → E, StronglyMeasurable x →
        (∀ a b : ℝ, ∃ C : ℝ, ∀ s ∈ Icc a b, ‖x s‖ ≤ C) →
        AEStronglyMeasurable (fun t ↦ L t x) (volume.restrict (Ici t₀))) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), ∀ (x : ℝ → E) (B : ℝ), 0 ≤ B →
        (∀ s ∈ Icc (t - τ) t, ‖x s‖ ≤ B) → ‖L t x‖ ≤ M * B) := Iff.rfl

section Accessors
variable {L : ℝ → (ℝ → E) → E} {τ M : ℝ}

theorem IsDelayCaratheodoryLinearOp.tau_nonneg (hL : IsDelayCaratheodoryLinearOp L τ M) :
    0 ≤ τ := hL.1

theorem IsDelayCaratheodoryLinearOp.bound_nonneg (hL : IsDelayCaratheodoryLinearOp L τ M) :
    0 ≤ M := hL.2.1

theorem IsDelayCaratheodoryLinearOp.ae_map_add (hL : IsDelayCaratheodoryLinearOp L τ M) :
    ∀ᵐ t ∂volume.restrict (Ici 0), ∀ x y : ℝ → E, StronglyMeasurable x → StronglyMeasurable y →
      (∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖x s‖ ≤ B) →
      (∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖y s‖ ≤ B) → L t (x + y) = L t x + L t y := hL.2.2.1

theorem IsDelayCaratheodoryLinearOp.map_smul (hL : IsDelayCaratheodoryLinearOp L τ M)
    (t c : ℝ) (x : ℝ → E) : L t (c • x) = c • L t x := hL.2.2.2.1 t c x

theorem IsDelayCaratheodoryLinearOp.ae_map_sub (hL : IsDelayCaratheodoryLinearOp L τ M) :
    ∀ᵐ t ∂volume.restrict (Ici 0), ∀ x y : ℝ → E, StronglyMeasurable x → StronglyMeasurable y →
      (∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖x s‖ ≤ B) →
      (∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖y s‖ ≤ B) → L t (x - y) = L t x - L t y := by
  filter_upwards [hL.ae_map_add] with t hadd x y hx_m hy_m ⟨Bx, hBx⟩ ⟨By, hBy⟩
  have hneg_b : ∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖(-y) s‖ ≤ B :=
    ⟨By, fun s hs ↦ by simpa only [Pi.neg_apply, norm_neg] using hBy s hs⟩
  have hneg : L t (-y) = -L t y := by simpa only [neg_one_smul] using hL.map_smul t (-1) y
  rw [sub_eq_add_neg, hadd x (-y) hx_m hy_m.neg ⟨Bx, hBx⟩ hneg_b, hneg, sub_eq_add_neg]

theorem IsDelayCaratheodoryLinearOp.map_zero (hL : IsDelayCaratheodoryLinearOp L τ M) (t : ℝ) :
    L t 0 = 0 := by simpa only [zero_smul] using hL.map_smul t 0 0

theorem IsDelayCaratheodoryLinearOp.aestronglyMeasurable (hL : IsDelayCaratheodoryLinearOp L τ M)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x : ℝ → E} (hx_m : StronglyMeasurable x)
    (hx_b : ∀ a b : ℝ, ∃ C : ℝ, ∀ s ∈ Icc a b, ‖x s‖ ≤ C) :
    AEStronglyMeasurable (fun t ↦ L t x) (volume.restrict (Ici t₀)) :=
  hL.2.2.2.2.1 t₀ ht₀ x hx_m hx_b

theorem IsDelayCaratheodoryLinearOp.ae_norm_le (hL : IsDelayCaratheodoryLinearOp L τ M) :
    ∀ᵐ t ∂volume.restrict (Ici 0), ∀ (x : ℝ → E) (B : ℝ), 0 ≤ B →
      (∀ s ∈ Icc (t - τ) t, ‖x s‖ ≤ B) → ‖L t x‖ ≤ M * B := hL.2.2.2.2.2

/-- Almost-everywhere congruence on `[0, ∞)` when bounded strongly measurable curves agree on
`[t - τ, t]`. -/
theorem IsDelayCaratheodoryLinearOp.congr_ae (hL : IsDelayCaratheodoryLinearOp L τ M) :
    ∀ᵐ t ∂volume.restrict (Ici 0), ∀ x y : ℝ → E, StronglyMeasurable x → StronglyMeasurable y →
      (∃ B : ℝ, ∀ s ∈ Icc (t - τ) t, ‖x s‖ ≤ B) → EqOn x y (Icc (t - τ) t) → L t x = L t y := by
  filter_upwards [hL.ae_map_sub, hL.ae_norm_le] with t hsub hnorm x y hx_m hy_m ⟨B, hBx⟩ heq
  have hBy : ∃ B' : ℝ, ∀ s ∈ Icc (t - τ) t, ‖y s‖ ≤ B' :=
    ⟨B, fun s hs ↦ by rw [← heq hs]; exact hBx s hs⟩
  have hzero : ‖L t (x - y)‖ ≤ M * 0 := hnorm (x - y) 0 le_rfl fun s hs ↦ by
    simp only [Pi.sub_apply, heq hs, sub_self, norm_zero, le_rfl]
  rw [mul_zero, norm_le_zero_iff, hsub x y hx_m hy_m ⟨B, hBx⟩ hBy] at hzero
  exact sub_eq_zero.mp hzero

/-- Almost-everywhere congruence on `[t₀, t₁]` for bounded strongly measurable curves agreeing on
`[t₀ - τ, t₁]`. -/
theorem IsDelayCaratheodoryLinearOp.ae_eq_of_eqOn_Icc (hL : IsDelayCaratheodoryLinearOp L τ M)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) {x y : ℝ → E}
    (hx_m : StronglyMeasurable x) (hy_m : StronglyMeasurable y)
    (hx_b : ∃ B : ℝ, ∀ s ∈ Icc (t₀ - τ) t₁, ‖x s‖ ≤ B) (heq : EqOn x y (Icc (t₀ - τ) t₁)) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), L t x = L t y := by
  obtain ⟨B, hB⟩ := hx_b
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀)) hL.congr_ae] with t ht hcongr
  exact hcongr x y hx_m hy_m ⟨B, fun s hs ↦ hB s ⟨by linarith [ht.1, hs.1], hs.2.trans ht.2⟩⟩
    fun s hs ↦ heq ⟨by linarith [ht.1, hs.1], hs.2.trans ht.2⟩

/-- Bochner integrability of `t ↦ L t x` on `[t₀, t₁]` for `0 ≤ t₀` and locally bounded strongly
measurable `x`. -/
theorem IsDelayCaratheodoryLinearOp.integrableOn_Icc (hL : IsDelayCaratheodoryLinearOp L τ M)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) {x : ℝ → E} (hx_m : StronglyMeasurable x)
    (hx_b : ∀ a b : ℝ, ∃ C : ℝ, ∀ s ∈ Icc a b, ‖x s‖ ≤ C) :
    IntegrableOn (fun t ↦ L t x) (Icc t₀ t₁) := by
  obtain ⟨B, hB⟩ := hx_b (t₀ - τ) t₁
  refine (integrableOn_const (C := M * max B 0) (hs := measure_Icc_lt_top.ne)).mono'
    ((hL.aestronglyMeasurable ht₀ hx_m hx_b).mono_measure
      (Measure.restrict_mono Icc_subset_Ici_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀)) hL.ae_norm_le] with t ht hnorm
  exact hnorm x (max B 0) (le_max_right B 0) fun s hs ↦
    (hB s ⟨by linarith [ht.1, hs.1], hs.2.trans ht.2⟩).trans (le_max_left B 0)

end Accessors

section Constructors

/-- The zero operator is a delay Carathéodory linear operator for any `0 ≤ τ` and `0 ≤ M`. -/
theorem isDelayCaratheodoryLinearOp_zero {τ M : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M) :
    IsDelayCaratheodoryLinearOp (0 : ℝ → (ℝ → E) → E) τ M :=
  ⟨hτ, hM, Eventually.of_forall fun _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ _ _ ↦ aestronglyMeasurable_const,
    Eventually.of_forall fun _ _ B hB _ ↦ by simp [mul_nonneg hM hB]⟩

/-- Monotonicity in larger delay `τ ≤ τ'` and larger bound `M ≤ M'`. -/
theorem IsDelayCaratheodoryLinearOp.mono {L : ℝ → (ℝ → E) → E} {τ τ' M M' : ℝ}
    (hL : IsDelayCaratheodoryLinearOp L τ M) (hτ : τ ≤ τ') (hM : M ≤ M') :
    IsDelayCaratheodoryLinearOp L τ' M' := by
  refine ⟨hL.tau_nonneg.trans hτ, hL.bound_nonneg.trans hM, ?_, hL.map_smul,
    fun _ ht₀ _ hx_m hx_b ↦ hL.aestronglyMeasurable ht₀ hx_m hx_b, ?_⟩
  · filter_upwards [hL.ae_map_add] with t hadd x y hx_m hy_m ⟨Bx, hBx⟩ ⟨By, hBy⟩
    exact hadd x y hx_m hy_m ⟨Bx, fun s hs ↦ hBx s ⟨by linarith [hs.1], hs.2⟩⟩
      ⟨By, fun s hs ↦ hBy s ⟨by linarith [hs.1], hs.2⟩⟩
  · filter_upwards [hL.ae_norm_le] with t hnorm x B hB hx
    exact (hnorm x B hB fun s hs ↦ hx s ⟨by linarith [hs.1], hs.2⟩).trans
      (mul_le_mul_of_nonneg_right hM hB)

/-- Sum of two delay Carathéodory linear operators with common delay `τ`. -/
theorem IsDelayCaratheodoryLinearOp.add {L₁ L₂ : ℝ → (ℝ → E) → E} {τ M₁ M₂ : ℝ}
    (h₁ : IsDelayCaratheodoryLinearOp L₁ τ M₁) (h₂ : IsDelayCaratheodoryLinearOp L₂ τ M₂) :
    IsDelayCaratheodoryLinearOp (L₁ + L₂) τ (M₁ + M₂) := by
  refine ⟨h₁.tau_nonneg, add_nonneg h₁.bound_nonneg h₂.bound_nonneg, ?_,
    fun t c x ↦ by simp only [Pi.add_apply, h₁.map_smul, h₂.map_smul, smul_add],
    fun _ ht₀ _ hx_m hx_b ↦
      (h₁.aestronglyMeasurable ht₀ hx_m hx_b).add (h₂.aestronglyMeasurable ht₀ hx_m hx_b), ?_⟩
  · filter_upwards [h₁.ae_map_add, h₂.ae_map_add] with t ha₁ ha₂ x y hx_m hy_m hBx hBy
    simp only [Pi.add_apply, ha₁ x y hx_m hy_m hBx hBy, ha₂ x y hx_m hy_m hBx hBy]; abel
  · filter_upwards [h₁.ae_norm_le, h₂.ae_norm_le] with t hn₁ hn₂ x B hB hx
    calc ‖L₁ t x + L₂ t x‖ ≤ ‖L₁ t x‖ + ‖L₂ t x‖ := norm_add_le _ _
      _ ≤ M₁ * B + M₂ * B := add_le_add (hn₁ x B hB hx) (hn₂ x B hB hx)
      _ = (M₁ + M₂) * B := by ring

/-- Scalar multiple of a delay Carathéodory linear operator. -/
theorem IsDelayCaratheodoryLinearOp.smul {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (c : ℝ)
    (hL : IsDelayCaratheodoryLinearOp L τ M) : IsDelayCaratheodoryLinearOp (c • L) τ (|c| * M) := by
  refine ⟨hL.tau_nonneg, mul_nonneg (abs_nonneg c) hL.bound_nonneg, ?_,
    fun t a x ↦ by simp only [Pi.smul_apply, hL.map_smul]; rw [smul_comm],
    fun _ ht₀ _ hx_m hx_b ↦ (hL.aestronglyMeasurable ht₀ hx_m hx_b).const_smul c, ?_⟩
  · filter_upwards [hL.ae_map_add] with t hadd x y hx_m hy_m hBx hBy
    simp only [Pi.smul_apply, hadd x y hx_m hy_m hBx hBy, smul_add]
  · filter_upwards [hL.ae_norm_le] with t hnorm x B hB hx
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hnorm x B hB hx) (abs_nonneg c)

/-- Negation of a delay Carathéodory linear operator. -/
theorem IsDelayCaratheodoryLinearOp.neg {L : ℝ → (ℝ → E) → E} {τ M : ℝ}
    (hL : IsDelayCaratheodoryLinearOp L τ M) : IsDelayCaratheodoryLinearOp (-L) τ M := by
  rw [show (-L : ℝ → (ℝ → E) → E) = (-1 : ℝ) • L from
      funext fun _ ↦ funext fun _ ↦ (neg_one_smul ℝ _).symm,
    show M = |(-1 : ℝ)| * M by norm_num]
  exact hL.smul (-1)

/-- Finite sum of delay Carathéodory linear operators with common delay `τ ≥ 0`. -/
theorem IsDelayCaratheodoryLinearOp.finset_sum {ι : Type*} (s : Finset ι)
    {L : ι → ℝ → (ℝ → E) → E} {τ : ℝ} (hτ : 0 ≤ τ) {M : ι → ℝ}
    (hL : ∀ i ∈ s, IsDelayCaratheodoryLinearOp (L i) τ (M i)) :
    IsDelayCaratheodoryLinearOp (∑ i ∈ s, L i) τ (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isDelayCaratheodoryLinearOp_zero hτ le_rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hL a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))

/-- **Time-varying discrete delay operator:** `L t x := A t (x (h t))` with a.e. strongly
measurable `A : ℝ → E →L[ℝ] E` bounded by `M_A ≥ 0` and a.e. measurable `h t ∈ [t - τ, t]` is a
delay Carathéodory linear operator with delay `τ` and bound `M_A`. -/
theorem IsDelayCaratheodoryLinearOp.delayApply {A : ℝ → E →L[ℝ] E} {M_A τ : ℝ}
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ici 0)))
    (hA_bnd : ∀ᵐ t ∂volume.restrict (Ici 0), ‖A t‖ ≤ M_A) (hM_A : 0 ≤ M_A) {h : ℝ → ℝ}
    (hh_meas : AEMeasurable h (volume.restrict (Ici 0)))
    (hh_bnd : ∀ᵐ t ∂volume.restrict (Ici 0), t - τ ≤ h t ∧ h t ≤ t) :
    IsDelayCaratheodoryLinearOp (fun t x ↦ A t (x (h t))) τ M_A := by
  have : NeZero (volume.restrict (Ici (0 : ℝ))) := neZero_volume_restrict_Ici 0
  obtain ⟨_, ht_lo, ht_hi⟩ := hh_bnd.exists
  refine ⟨by linarith, hM_A, Eventually.of_forall fun t x y _ _ _ _ ↦ (A t).map_add _ _,
    fun t c x ↦ (A t).map_smul c _, fun t₀ ht₀ x hx_m _ ↦ ?_, ?_⟩
  · have hsub := Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl (μ := volume)
    exact (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
      (hA_meas.mono_measure hsub)
      (hx_m.aestronglyMeasurable.comp_aemeasurable (hh_meas.mono_measure hsub))
  · filter_upwards [hA_bnd, hh_bnd] with t htA ⟨ht1, ht2⟩ x B _ hx
    exact ((A t).le_opNorm _).trans (mul_le_mul htA (hx (h t) ⟨ht1, ht2⟩) (norm_nonneg _) hM_A)

/-- **Time-varying Volterra integral delay operator:** `L t x := ∫ s in g t..t, K t s (x s)` with
jointly a.e. strongly measurable bounded kernel `K` and a.e. measurable `g t ∈ [t - σ, t]` satisfies
`IsDelayCaratheodoryLinearOp L σ M_int` when `∫ s in g t..t, ‖K t s‖ ≤ M_int` a.e. on `[0, ∞)`. -/
theorem IsDelayCaratheodoryLinearOp.volterraKernel {K : ℝ → ℝ → E →L[ℝ] E} {C_K σ M_int : ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((volume.restrict (Ici 0)).prod volume))
    (hK_bnd : ∀ᵐ t ∂volume.restrict (Ici 0), ∀ s, ‖K t s‖ ≤ C_K) {g : ℝ → ℝ}
    (hg_meas : AEMeasurable g (volume.restrict (Ici 0)))
    (hg_bnd : ∀ᵐ t ∂volume.restrict (Ici 0), t - σ ≤ g t ∧ g t ≤ t)
    (hK_int : ∀ᵐ t ∂volume.restrict (Ici 0), (∫ s in g t..t, ‖K t s‖) ≤ M_int)
    (hM_int : 0 ≤ M_int) :
    IsDelayCaratheodoryLinearOp (fun t x ↦ ∫ s in g t..t, K t s (x s)) σ M_int := by
  have : NeZero (volume.restrict (Ici (0 : ℝ))) := neZero_volume_restrict_Ici 0
  obtain ⟨_, ht_lo, ht_hi⟩ := hg_bnd.exists
  obtain ⟨t_k, hk⟩ := hK_bnd.exists
  have hCK : 0 ≤ C_K := (norm_nonneg (K t_k 0)).trans (hk 0)
  have hK_slice : ∀ᵐ t ∂volume.restrict (Ici 0), AEStronglyMeasurable (K t) volume :=
    hK_meas.prodMk_left
  refine ⟨by linarith, hM_int, ?_, fun t c x ↦ ?_, fun t₀ ht₀ x hx_m _ ↦ ?_, ?_⟩
  · filter_upwards [hK_slice, hK_bnd, hg_bnd] with t hKt hKtb ⟨hgt1, hgt2⟩ x y hx_m hy_m
      ⟨Bx, hBx⟩ ⟨By, hBy⟩
    have hi : ∀ (z : ℝ → E) (Bz : ℝ), StronglyMeasurable z →
        (∀ s ∈ Icc (t - σ) t, ‖z s‖ ≤ Bz) →
        IntervalIntegrable (fun s ↦ K t s (z s)) volume (g t) t := fun z Bz hz_m hBz ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hgt2]
      refine (integrableOn_const (C := C_K * max Bz 0) (hs := measure_Ioc_lt_top.ne)).mono'
        (((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂ hKt
          hz_m.aestronglyMeasurable).mono_measure Measure.restrict_le_self)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ((K t s).le_opNorm (z s)).trans <|
          mul_le_mul (hKtb s) ((hBz s ⟨by linarith [hgt1, hs.1], hs.2⟩).trans (le_max_left Bz 0))
            (norm_nonneg _) hCK)
    simpa only [Pi.add_apply, ContinuousLinearMap.map_add] using
      intervalIntegral.integral_add (hi x Bx hx_m hBx) (hi y By hy_m hBy)
  · simp_rw [Pi.smul_apply, ContinuousLinearMap.map_smul, intervalIntegral.integral_smul]
  · have hsub := Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl (μ := volume)
    let gm : ℝ → ℝ := hg_meas.mk g
    let F : ℝ × ℝ → E :=
      {p : ℝ × ℝ | gm p.1 < p.2 ∧ p.2 ≤ p.1}.indicator (fun p ↦ K p.1 p.2 (x p.2))
    have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ici t₀)).prod volume) :=
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
        (hK_meas.mono_measure (Measure.prod_mono hsub le_rfl))
        (hx_m.comp_measurable measurable_snd).aestronglyMeasurable).indicator
        ((measurableSet_lt (hg_meas.measurable_mk.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst))
    refine hF_meas.integral_prod_right'.congr ?_
    filter_upwards [ae_mono hsub hg_meas.ae_eq_mk, ae_mono hsub hg_bnd] with t hgt ⟨_, hgt2⟩
    have hslice : (fun s ↦ F (t, s)) = (Ioc (gm t) t).indicator (fun s ↦ K t s (x s)) := by
      ext s; simp only [F, indicator, mem_ofPred_eq, mem_Ioc]
    have hgm_le : gm t ≤ t := by dsimp only [gm]; rw [← hgt]; exact hgt2
    rw [hslice, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hgm_le, hgt]
  · filter_upwards [hK_slice, hK_bnd, hg_bnd, hK_int] with t hKt hKtb ⟨hgt1, hgt2⟩ hKint x B hB hx
    calc ‖∫ s in g t..t, K t s (x s)‖
      _ ≤ ∫ s in g t..t, ‖K t s‖ * B := intervalIntegral.norm_integral_le_of_norm_le hgt2
          (Eventually.of_forall fun s hs ↦ ((K t s).le_opNorm (x s)).trans
            (mul_le_mul_of_nonneg_left (hx s ⟨by linarith [hgt1, hs.1], hs.2⟩) (norm_nonneg _)))
          ((intervalIntegrable_opNorm_Icc hgt2 hKt hKtb).mul_const B)
      _ = (∫ s in g t..t, ‖K t s‖) * B := intervalIntegral.integral_mul_const B _
      _ ≤ M_int * B := mul_le_mul_of_nonneg_right hKint hB

/-- Corollary of `IsDelayCaratheodoryLinearOp.volterraKernel` with uniform cap `σ * C_K`. -/
theorem IsDelayCaratheodoryLinearOp.volterraKernel_mul {K : ℝ → ℝ → E →L[ℝ] E} {C_K σ : ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((volume.restrict (Ici 0)).prod volume))
    (hK_bnd : ∀ᵐ t ∂volume.restrict (Ici 0), ∀ s, ‖K t s‖ ≤ C_K) {g : ℝ → ℝ}
    (hg_meas : AEMeasurable g (volume.restrict (Ici 0)))
    (hg_bnd : ∀ᵐ t ∂volume.restrict (Ici 0), t - σ ≤ g t ∧ g t ≤ t) :
    IsDelayCaratheodoryLinearOp (fun t x ↦ ∫ s in g t..t, K t s (x s)) σ (σ * C_K) := by
  have : NeZero (volume.restrict (Ici (0 : ℝ))) := neZero_volume_restrict_Ici 0
  obtain ⟨_, ht1, ht2⟩ := hg_bnd.exists; obtain ⟨tk, hk⟩ := hK_bnd.exists
  have hCK : 0 ≤ C_K := (norm_nonneg (K tk 0)).trans (hk 0)
  refine IsDelayCaratheodoryLinearOp.volterraKernel hK_meas hK_bnd hg_meas hg_bnd ?_
    (mul_nonneg (by linarith) hCK)
  filter_upwards [hK_meas.prodMk_left, hK_bnd, hg_bnd] with t hKt hKtb ⟨_, hgt2⟩
  calc ∫ s in g t..t, ‖K t s‖
    _ ≤ ∫ s in g t..t, C_K := intervalIntegral.integral_mono_on hgt2
        (intervalIntegrable_opNorm_Icc hgt2 hKt hKtb) intervalIntegrable_const fun s _ ↦ hKtb s
    _ = (t - g t) * C_K := by simp only [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ σ * C_K := mul_le_mul_of_nonneg_right (by linarith) hCK

end Constructors
end DelayCaratheodoryLinearOp

/-! ### Delay linear Carathéodory solutions and integral characterization -/

section DelayLinearSolFrom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **Carathéodory solution** of `x'(t) = L t x + f t` starting at `t₀`
from initial history `φ` if `x = φ` on `(-∞, t₀]`, `x` is absolutely continuous on every `[t₀, t₁]`,
and `HasDerivAt x (L t x + f t) t` holds for a.e. `t ≥ t₀`. -/
@[expose] def IsDelayLinearSolFrom (L : ℝ → (ℝ → E) → E) (φ f : ℝ → E) (t₀ : ℝ)
    (x : ℝ → E) : Prop :=
  (∀ t ≤ t₀, x t = φ t) ∧ (∀ t₁ : ℝ, t₀ ≤ t₁ → AbsolutelyContinuousOnInterval x t₀ t₁) ∧
    (∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (L t x + f t) t)

/-- Definitional unfolding of `ODE.IsDelayLinearSolFrom`. -/
theorem isDelayLinearSolFrom_def (L : ℝ → (ℝ → E) → E) (φ f : ℝ → E) (t₀ : ℝ) (x : ℝ → E) :
    IsDelayLinearSolFrom L φ f t₀ x =
      ((∀ t ≤ t₀, x t = φ t) ∧ (∀ t₁ : ℝ, t₀ ≤ t₁ → AbsolutelyContinuousOnInterval x t₀ t₁) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (L t x + f t) t)) := rfl

@[simp, grind =]
theorem isDelayLinearSolFrom_iff (L : ℝ → (ℝ → E) → E) (φ f : ℝ → E) (t₀ : ℝ) (x : ℝ → E) :
    IsDelayLinearSolFrom L φ f t₀ x ↔
      (∀ t ≤ t₀, x t = φ t) ∧ (∀ t₁ : ℝ, t₀ ≤ t₁ → AbsolutelyContinuousOnInterval x t₀ t₁) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (L t x + f t) t) := Iff.rfl

section SolAccessors
variable {L : ℝ → (ℝ → E) → E} {φ f : ℝ → E} {t₀ : ℝ} {x : ℝ → E}

theorem IsDelayLinearSolFrom.eq_of_le (hx : IsDelayLinearSolFrom L φ f t₀ x) {t : ℝ}
    (ht : t ≤ t₀) : x t = φ t := hx.1 t ht

theorem IsDelayLinearSolFrom.eq_init (hx : IsDelayLinearSolFrom L φ f t₀ x) : x t₀ = φ t₀ :=
  hx.eq_of_le le_rfl

theorem IsDelayLinearSolFrom.acOn (hx : IsDelayLinearSolFrom L φ f t₀ x) {t₁ : ℝ}
    (ht₁ : t₀ ≤ t₁) : AbsolutelyContinuousOnInterval x t₀ t₁ := hx.2.1 t₁ ht₁

theorem IsDelayLinearSolFrom.continuousOn (hx : IsDelayLinearSolFrom L φ f t₀ x) :
    ContinuousOn x (Ici t₀) := fun t ht ↦ by
  have hle : t₀ ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hIcc := (hx.acOn hle).continuousOn
  rw [uIcc_of_le hle] at hIcc
  exact (hIcc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))

theorem IsDelayLinearSolFrom.ae_hasDerivAt (hx : IsDelayLinearSolFrom L φ f t₀ x) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (L t x + f t) t := hx.2.2

theorem IsDelayLinearSolFrom.stronglyMeasurable (hx : IsDelayLinearSolFrom L φ f t₀ x)
    (hφ : StronglyMeasurable φ) : StronglyMeasurable x :=
  stronglyMeasurable_of_eqOn_Iic_continuousOn hφ hx.1 hx.continuousOn

theorem IsDelayLinearSolFrom.measurable [MeasurableSpace E] [BorelSpace E]
    (hx : IsDelayLinearSolFrom L φ f t₀ x) (hφ : StronglyMeasurable φ) : Measurable x :=
  (hx.stronglyMeasurable hφ).measurable

theorem IsDelayLinearSolFrom.locallyBounded (hx : IsDelayLinearSolFrom L φ f t₀ x)
    (hφ : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C) : ∀ a b : ℝ, ∃ C : ℝ, ∀ s ∈ Icc a b, ‖x s‖ ≤ C :=
  locallyBounded_of_eqOn_Iic_continuousOn hφ hx.1 hx.continuousOn

theorem IsDelayLinearSolFrom.of_eqOn_Iic {φ₁ φ₂ : ℝ → E}
    (hφ : EqOn φ₁ φ₂ (Iic t₀)) (hx : IsDelayLinearSolFrom L φ₁ f t₀ x) :
    IsDelayLinearSolFrom L φ₂ f t₀ x := ⟨fun _ ht ↦ (hx.eq_of_le ht).trans (hφ ht), hx.2.1, hx.2.2⟩

end SolAccessors

/-- **Volterra integral equivalence:** on a real Banach space `E`, for `x` matching `φ` on
`(-∞, t₀]` and continuous on `[t₀, ∞)`, `IsDelayLinearSolFrom L φ f t₀ x` holds iff
`x t = φ t₀ + ∫ s in t₀..t, (L s x + f s)` for all `t ≥ t₀`. -/
theorem isDelayLinearSolFrom_iff_integral [CompleteSpace E]
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    {φ f x : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁))
    (hx_init : ∀ t ≤ t₀, x t = φ t) (hx_cont : ContinuousOn x (Ici t₀)) :
    IsDelayLinearSolFrom L φ f t₀ x ↔ ∀ t ≥ t₀, x t = φ t₀ + ∫ s in t₀..t, (L s x + f s) := by
  have hx_m := stronglyMeasurable_of_eqOn_Iic_continuousOn hφ_m hx_init hx_cont
  have hx_b := locallyBounded_of_eqOn_Iic_continuousOn hφ_b hx_init hx_cont
  have hg_int : ∀ t₁ ≥ t₀, IntegrableOn (fun s ↦ L s x + f s) (Icc t₀ t₁) :=
    fun t₁ ht₁ ↦ (hL.integrableOn_Icc ht₀ hx_m hx_b).add (hf t₁ ht₁)
  have hxt₀ : x t₀ = φ t₀ := hx_init t₀ le_rfl
  constructor
  · intro hsol t ht
    have hderiv : ∀ᵐ s ∂volume.restrict (Icc t₀ t), HasDerivAt x (L s x + f s) s :=
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hsol.ae_hasDerivAt
    have heq := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht (hg_int t ht)).mp ⟨hsol.acOn ht, hderiv⟩ t (right_mem_Icc.mpr ht)
    rwa [hxt₀] at heq
  · intro hint
    refine ⟨hx_init, fun t₁ ht₁ ↦ ?_, ?_⟩
    · exact ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        ht₁ (hg_int t₁ ht₁)).mpr fun t ht ↦ by rw [hxt₀]; exact hint t ht.1).1
    · rw [Ici_eq_iUnion_Icc t₀, ae_restrict_iUnion_iff]
      intro n; have ht₁ : t₀ ≤ t₀ + (n : ℝ) + 1 := by linarith
      exact ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        ht₁ (hg_int _ ht₁)).mpr fun t ht ↦ by rw [hxt₀]; exact hint t ht.1).2

section Linearity
variable {L : ℝ → (ℝ → E) → E} {τ M : ℝ}

/-- Superposition (sum) of two solutions of `x' = L t x + f_i t` from `t₀ ≥ 0`. -/
theorem IsDelayLinearSolFrom.add (hL : IsDelayCaratheodoryLinearOp L τ M)
    {φ₁ φ₂ f₁ f₂ x₁ x₂ : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ₁_m : StronglyMeasurable φ₁) (hφ₁_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ₁ s‖ ≤ C)
    (hφ₂_m : StronglyMeasurable φ₂) (hφ₂_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ₂ s‖ ≤ C)
    (hx₁ : IsDelayLinearSolFrom L φ₁ f₁ t₀ x₁) (hx₂ : IsDelayLinearSolFrom L φ₂ f₂ t₀ x₂) :
    IsDelayLinearSolFrom L (φ₁ + φ₂) (f₁ + f₂) t₀ (x₁ + x₂) := by
  refine ⟨fun t ht ↦ by simp [hx₁.eq_of_le ht, hx₂.eq_of_le ht],
    fun _ ht₁ ↦ (hx₁.acOn ht₁).add (hx₂.acOn ht₁), ?_⟩
  have hadd_ae : ∀ᵐ t ∂volume.restrict (Ici t₀), L t (x₁ + x₂) = L t x₁ + L t x₂ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₀)
      hL.ae_map_add] with t hadd
    obtain ⟨B₁, hB₁⟩ := hx₁.locallyBounded hφ₁_b (t - τ) t
    obtain ⟨B₂, hB₂⟩ := hx₂.locallyBounded hφ₂_b (t - τ) t
    exact hadd x₁ x₂ (hx₁.stronglyMeasurable hφ₁_m) (hx₂.stronglyMeasurable hφ₂_m)
      ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩
  filter_upwards [hx₁.ae_hasDerivAt, hx₂.ae_hasDerivAt, hadd_ae] with t hd₁ hd₂ hadd
  refine (hd₁.add hd₂).congr_deriv ?_; rw [hadd, Pi.add_apply]; abel

/-- Scalar homogeneity of `ODE.IsDelayLinearSolFrom`. -/
theorem IsDelayLinearSolFrom.smul (hL : IsDelayCaratheodoryLinearOp L τ M)
    {φ f x : ℝ → E} {t₀ : ℝ} (c : ℝ) (hx : IsDelayLinearSolFrom L φ f t₀ x) :
    IsDelayLinearSolFrom L (c • φ) (c • f) t₀ (c • x) := by
  have hlip : LipschitzWith ‖c‖₊ (fun z : E ↦ c • z) := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm, Real.norm_eq_abs, le_rfl]
  refine ⟨fun t ht ↦ by simp [hx.eq_of_le ht],
    fun _ ht₁ ↦ hlip.comp_absolutelyContinuousOnInterval (hx.acOn ht₁), ?_⟩
  filter_upwards [hx.ae_hasDerivAt] with t hd
  refine (hd.const_smul c).congr_deriv ?_; simp only [Pi.smul_apply, hL.map_smul, smul_add]

/-- Difference of two solutions of `x' = L t x + f_i t` from `t₀ ≥ 0`. -/
theorem IsDelayLinearSolFrom.sub (hL : IsDelayCaratheodoryLinearOp L τ M)
    {φ₁ φ₂ f₁ f₂ x₁ x₂ : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ₁_m : StronglyMeasurable φ₁) (hφ₁_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ₁ s‖ ≤ C)
    (hφ₂_m : StronglyMeasurable φ₂) (hφ₂_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ₂ s‖ ≤ C)
    (hx₁ : IsDelayLinearSolFrom L φ₁ f₁ t₀ x₁) (hx₂ : IsDelayLinearSolFrom L φ₂ f₂ t₀ x₂) :
    IsDelayLinearSolFrom L (φ₁ - φ₂) (f₁ - f₂) t₀ (x₁ - x₂) := by
  have hneg : IsDelayLinearSolFrom L (-φ₂) (-f₂) t₀ (-x₂) := by
    simpa only [neg_one_smul] using hx₂.smul hL (-1)
  have hneg_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖(-φ₂) s‖ ≤ C :=
    hφ₂_b.imp fun C hC s hs ↦ by simpa only [Pi.neg_apply, norm_neg] using hC s hs
  simpa only [sub_eq_add_neg] using hx₁.add hL ht₀ hφ₁_m hφ₁_b hφ₂_m.neg hneg_b hneg

/-- The zero curve solves the homogeneous problem from zero initial history. -/
theorem IsDelayLinearSolFrom.zero (hL : IsDelayCaratheodoryLinearOp L τ M) (t₀ : ℝ) :
    IsDelayLinearSolFrom L 0 0 t₀ 0 :=
  ⟨fun _ _ ↦ rfl,
    fun _ _ ↦ (LipschitzWith.const (0 : E)).lipschitzOnWith.absolutelyContinuousOnInterval,
    Eventually.of_forall fun t ↦ (hasDerivAt_const t (0 : E)).congr_deriv (by simp [hL.map_zero])⟩

end Linearity
end DelayLinearSolFrom

/-! ### Bielecki contraction, global well-posedness, and Grönwall bound -/

section WellPosedness

section Bielecki

section Glue
variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def glueCurve {t₀ T : ℝ} (hT : t₀ ≤ T)
    (φ : ℝ → E) (u : C(Icc t₀ T, E)) (t : ℝ) : E :=
  if t ≤ t₀ then φ t else u (projIcc t₀ T hT t)

private lemma glueCurve_of_le {t₀ T : ℝ} (hT : t₀ ≤ T) (φ : ℝ → E) (u : C(Icc t₀ T, E))
    {t : ℝ} (ht : t ≤ t₀) : glueCurve hT φ u t = φ t := by simp [glueCurve, ht]

private lemma glueCurve_of_Icc {t₀ T : ℝ} (hT : t₀ ≤ T) (φ : ℝ → E) {u : C(Icc t₀ T, E)}
    (hu : u ⟨t₀, le_rfl, hT⟩ = φ t₀) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    glueCurve hT φ u t = u ⟨t, ht⟩ := by
  rcases ht.1.eq_or_lt with rfl | _ <;> simp [glueCurve, projIcc_of_mem hT ht, *]

private lemma continuousOn_glueCurve {t₀ T : ℝ} (hT : t₀ ≤ T) (φ : ℝ → E)
    {u : C(Icc t₀ T, E)} (hu : u ⟨t₀, le_rfl, hT⟩ = φ t₀) :
    ContinuousOn (glueCurve hT φ u) (Ici t₀) := by
  refine (u.continuous.comp (continuous_projIcc (h := hT))).continuousOn.congr fun t ht ↦ ?_
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht0 <;> simp [glueCurve, *]

private lemma stronglyMeasurable_glueCurve {t₀ T : ℝ} (hT : t₀ ≤ T) {φ : ℝ → E}
    (hφ_m : StronglyMeasurable φ) {u : C(Icc t₀ T, E)} (hu : u ⟨t₀, le_rfl, hT⟩ = φ t₀) :
    StronglyMeasurable (glueCurve hT φ u) :=
  stronglyMeasurable_of_eqOn_Iic_continuousOn hφ_m
    (fun _ ht ↦ glueCurve_of_le hT φ u ht) (continuousOn_glueCurve hT φ hu)

private lemma locallyBounded_glueCurve {t₀ T : ℝ} (hT : t₀ ≤ T) {φ : ℝ → E}
    (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C) {u : C(Icc t₀ T, E)} (hu : u ⟨t₀, le_rfl, hT⟩ = φ t₀) :
    ∀ a b : ℝ, ∃ C : ℝ, ∀ s ∈ Icc a b, ‖glueCurve hT φ u s‖ ≤ C :=
  locallyBounded_of_eqOn_Iic_continuousOn hφ_b
    (fun _ ht ↦ glueCurve_of_le hT φ u ht) (continuousOn_glueCurve hT φ hu)

private lemma continuousOn_max_sSup_norm {x : ℝ → E} {t₀ T Φ₀ : ℝ}
    (hx : ContinuousOn x (Icc t₀ T)) :
    ContinuousOn (fun r ↦ max Φ₀ (sSup ((fun u ↦ ‖x u‖) '' Icc t₀ r))) (Icc t₀ T) := by
  rw [Metric.continuousOn_iff]; intro r₁ hr₁ ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx.norm) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun r₂ hr₂ hdist ↦ ?_⟩
  let m (r : ℝ) : ℝ := max Φ₀ (sSup ((fun u ↦ ‖x u‖) '' Icc t₀ r))
  have hm_step : ∀ {a b : ℝ}, a ∈ Icc t₀ T → b ∈ Icc t₀ T → a ≤ b → dist a b < δ →
      m a ≤ m b ∧ m b ≤ m a + ε / 2 := fun {a b} ha hb hab hdab ↦ by
    have hne_b : ((fun u ↦ ‖x u‖) '' Icc t₀ b).Nonempty := ⟨‖x t₀‖, t₀, ⟨le_rfl, hb.1⟩, rfl⟩
    have hbdd_a := isCompact_Icc.bddAbove_image (hx.norm.mono (Icc_subset_Icc_right ha.2))
    have hbdd_b := isCompact_Icc.bddAbove_image (hx.norm.mono (Icc_subset_Icc_right hb.2))
    refine ⟨max_le_max_left Φ₀ (csSup_le_csSup hbdd_b ⟨‖x t₀‖, t₀, ⟨le_rfl, ha.1⟩, rfl⟩
      (image_mono (Icc_subset_Icc_right hab))), max_le (le_add_of_le_of_nonneg (le_max_left _ _)
      (half_pos hε).le) (csSup_le hne_b fun _ ⟨u, hu, hux⟩ ↦ hux ▸ ?_)⟩
    by_cases hua : u ≤ a
    · exact ((le_csSup hbdd_a ⟨u, ⟨hu.1, hua⟩, rfl⟩).trans (le_max_right _ _)).trans
        (le_add_of_nonneg_right (half_pos hε).le)
    · have hdu : dist u a < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_le.mp hua).le)]
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hdab; linarith [hu.2]
      have hxa : ‖x a‖ ≤ m a := (le_csSup hbdd_a ⟨a, ⟨ha.1, le_rfl⟩, rfl⟩).trans (le_max_right _ _)
      linarith [(le_abs_self (‖x u‖ - ‖x a‖)).trans
        (Real.dist_eq _ _ ▸ huc u ⟨hu.1, hu.2.trans hb.2⟩ a ha hdu).le]
  change |m r₂ - m r₁| < ε
  rcases le_total r₁ r₂ with h12 | h21
  · obtain ⟨h1, h2⟩ := hm_step hr₁ hr₂ h12 (by rwa [dist_comm])
    rw [abs_of_nonneg (by linarith)]; linarith
  · obtain ⟨h1, h2⟩ := hm_step hr₂ hr₁ h21 hdist
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

end Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def bieleckiScale {t₀ T : ℝ} (c : ℝ) (u : C(Icc t₀ T, E)) :
    C(Icc t₀ T, E) :=
  ⟨fun t ↦ Real.exp (c * ((t : ℝ) - t₀)) • u t,
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.sub continuous_const))).smul u.continuous⟩

private lemma bieleckiScale_init {t₀ T : ℝ} (hT : t₀ ≤ T) (c : ℝ) (u : C(Icc t₀ T, E)) :
    bieleckiScale c u ⟨t₀, le_rfl, hT⟩ = u ⟨t₀, le_rfl, hT⟩ := by simp [bieleckiScale]

private lemma bieleckiScale_neg_cancel {t₀ T : ℝ} (c : ℝ) (u : C(Icc t₀ T, E)) :
    bieleckiScale c (bieleckiScale (-c) u) = u := by
  ext t; simp only [bieleckiScale, ContinuousMap.coe_mk, smul_smul, ← Real.exp_add]
  rw [show c * ((t : ℝ) - t₀) + -c * ((t : ℝ) - t₀) = 0 by ring, Real.exp_zero, one_smul]

private lemma integral_exp_mul_sub_le {β t₀ t : ℝ} (hβ : 0 < β) :
    ∫ s in t₀..t, Real.exp (β * (s - t₀)) ≤ Real.exp (β * (t - t₀)) / β := by
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ Real.exp (β * (s - t₀)) / β) (f' := fun s ↦ Real.exp (β * (s - t₀)))
    (fun s _ ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ β * (r - t₀)) β s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).sub_const t₀).const_mul β
      convert (hd.exp).div_const β using 1; field_simp [hβ.ne'])
    (Continuous.intervalIntegrable (by fun_prop) t₀ t) (a := t₀) (b := t)
  rw [heval, sub_self, mul_zero, Real.exp_zero]
  have h1 : 0 ≤ (1 : ℝ) / β := by positivity
  linarith [show (Real.exp (β * (t - t₀)) - 1) / β = Real.exp (β * (t - t₀)) / β - 1 / β by ring]

private lemma integral_add_congr_eqOn {L : ℝ → (ℝ → E) → E} {τ M t₀ t : ℝ}
    (hL : IsDelayCaratheodoryLinearOp L τ M) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    {f x y : ℝ → E} (hx_m : StronglyMeasurable x) (hy_m : StronglyMeasurable y)
    (hx_b : ∃ B : ℝ, ∀ s ∈ Icc (t₀ - τ) t, ‖x s‖ ≤ B) (heq : EqOn x y (Icc (t₀ - τ) t)) :
    ∫ s in t₀..t, (L s x + f s) = ∫ s in t₀..t, (L s y + f s) := by
  have hae : ∀ᵐ s, s ∈ Ioc t₀ t → L s x + f s = L s y + f s := by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (hL.ae_eq_of_eqOn_Icc ht₀ hx_m hy_m hx_b heq)] with s hs; rw [hs]
  rw [intervalIntegral.integral_of_le ht, setIntegral_congr_ae measurableSet_Ioc hae,
    ← intervalIntegral.integral_of_le ht]

private noncomputable def delayPicard {L : ℝ → (ℝ → E) → E} {τ M t₀ T : ℝ}
    (hL : IsDelayCaratheodoryLinearOp L τ M) (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T)
    {φ f : ℝ → E} (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁))
    (u : {w : C(Icc t₀ T, E) // w ⟨t₀, le_rfl, hT⟩ = φ t₀}) :
    {w : C(Icc t₀ T, E) // w ⟨t₀, le_rfl, hT⟩ = φ t₀} :=
  ⟨⟨fun t ↦ φ t₀ + ∫ s in t₀..(t : ℝ), (L s (glueCurve hT φ u.1) + f s), by
      have hint : IntegrableOn (fun s ↦ L s (glueCurve hT φ u.1) + f s) (uIcc t₀ T) := by
        rw [uIcc_of_le hT]
        exact (hL.integrableOn_Icc ht₀ (stronglyMeasurable_glueCurve hT hφ_m u.2)
          (locallyBounded_glueCurve hT hφ_b u.2)).add (hf T hT)
      have hprim := intervalIntegral.continuousOn_primitive_interval hint
      rw [uIcc_of_le hT] at hprim
      exact continuous_const.add (hprim.comp_continuous continuous_subtype_val fun t ↦ t.2)⟩,
    by simp⟩

private noncomputable def delayContraction {L : ℝ → (ℝ → E) → E} {τ M t₀ T : ℝ}
    (hL : IsDelayCaratheodoryLinearOp L τ M) (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T)
    {φ f : ℝ → E} (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁)) (β : ℝ)
    (w : {w : C(Icc t₀ T, E) // w ⟨t₀, le_rfl, hT⟩ = φ t₀}) :
    {w : C(Icc t₀ T, E) // w ⟨t₀, le_rfl, hT⟩ = φ t₀} :=
  let next := delayPicard hL ht₀ hT hφ_m hφ_b hf
    ⟨bieleckiScale β w.1, by rw [bieleckiScale_init hT β w.1, w.2]⟩
  ⟨bieleckiScale (-β) next.1, by rw [bieleckiScale_init hT (-β) next.1, next.2]⟩

private lemma contractingWith_delayContraction {L : ℝ → (ℝ → E) → E} {τ M t₀ T : ℝ}
    (hL : IsDelayCaratheodoryLinearOp L τ M) (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T)
    {φ f : ℝ → E} (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁)) :
    let β : ℝ := 2 * M + 1
    ContractingWith (⟨M / β, div_nonneg hL.bound_nonneg (by linarith [hL.bound_nonneg])⟩ : ℝ≥0)
      (delayContraction hL ht₀ hT hφ_m hφ_b hf β) := by
  intro β; have hM := hL.bound_nonneg; have hβ : 0 < β := by dsimp only [β]; linarith
  refine ⟨by change M / β < 1; rw [div_lt_one hβ]; dsimp only [β]; linarith,
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  change dist (delayContraction hL ht₀ hT hφ_m hφ_b hf β w₁).1
    (delayContraction hL ht₀ hT hφ_m hφ_b hf β w₂).1 ≤ (M / β) * dist w₁.1 w₂.1
  rw [ContinuousMap.dist_le (mul_nonneg (div_nonneg hM hβ.le) dist_nonneg)]; intro t
  let u₁ : {w : C(Icc t₀ T, E) // w ⟨t₀, le_rfl, hT⟩ = φ t₀} :=
    ⟨bieleckiScale β w₁.1, by rw [bieleckiScale_init hT β w₁.1, w₁.2]⟩
  let u₂ : {w : C(Icc t₀ T, E) // w ⟨t₀, le_rfl, hT⟩ = φ t₀} :=
    ⟨bieleckiScale β w₂.1, by rw [bieleckiScale_init hT β w₂.1, w₂.2]⟩
  let x₁ := glueCurve hT φ u₁.1; let x₂ := glueCurve hT φ u₂.1
  have hi (u : {w : C(Icc t₀ T, E) // w ⟨t₀, le_rfl, hT⟩ = φ t₀}) :
      IntervalIntegrable (fun s ↦ L s (glueCurve hT φ u.1) + f s) volume t₀ (t : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1]
    exact ((hL.integrableOn_Icc ht₀ (stronglyMeasurable_glueCurve hT hφ_m u.2)
      (locallyBounded_glueCurve hT hφ_b u.2)).add (hf T hT)).mono_set (Icc_subset_Icc_right t.2.2)
  have hsub_ae : ∀ᵐ s, s ∈ Ioc t₀ (t : ℝ) →
      ‖(L s x₁ + f s) - (L s x₂ + f s)‖ ≤ (M * dist w₁.1 w₂.1) * Real.exp (β * (s - t₀)) := by
    have hae_sub : ∀ᵐ s ∂volume.restrict (Ioc t₀ (t : ℝ)), L s (x₁ - x₂) = L s x₁ - L s x₂ ∧
        ∀ (z : ℝ → E) (B : ℝ), 0 ≤ B → (∀ r ∈ Icc (s - τ) s, ‖z r‖ ≤ B) → ‖L s z‖ ≤ M * B :=
      ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀))) <| by
          filter_upwards [hL.ae_map_sub, hL.ae_norm_le] with s hsub hnorm
          refine ⟨?_, hnorm⟩
          obtain ⟨B₁, hB₁⟩ := locallyBounded_glueCurve hT hφ_b u₁.2 (s - τ) s
          obtain ⟨B₂, hB₂⟩ := locallyBounded_glueCurve hT hφ_b u₂.2 (s - τ) s
          exact hsub x₁ x₂ (stronglyMeasurable_glueCurve hT hφ_m u₁.2)
            (stronglyMeasurable_glueCurve hT hφ_m u₂.2) ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_sub
    filter_upwards [hae_sub] with s hs_fn hst
    rcases hs_fn hst with ⟨hsub, hnorm⟩; rw [add_sub_add_right_eq_sub, ← hsub]
    have hB : 0 ≤ Real.exp (β * (s - t₀)) * dist w₁.1 w₂.1 :=
      mul_nonneg (Real.exp_nonneg _) dist_nonneg
    refine (hnorm (x₁ - x₂) _ hB fun r hr ↦ ?_).trans_eq (by ring)
    by_cases hrt₀ : r ≤ t₀
    · simp [x₁, x₂, glueCurve_of_le hT φ _ hrt₀, hB]
    · have hr_mem : r ∈ Icc t₀ T := ⟨(not_le.mp hrt₀).le, hr.2.trans (hst.2.trans t.2.2)⟩
      simp only [Pi.sub_apply, x₁, x₂, glueCurve_of_Icc hT φ u₁.2 hr_mem,
        glueCurve_of_Icc hT φ u₂.2 hr_mem]
      change ‖Real.exp (β * (r - t₀)) • w₁.1 ⟨r, hr_mem⟩ -
        Real.exp (β * (r - t₀)) • w₂.1 ⟨r, hr_mem⟩‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← dist_eq_norm]
      exact mul_le_mul
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 t₀) hβ.le))
        (ContinuousMap.dist_apply_le_dist (f := w₁.1) (g := w₂.1) ⟨r, hr_mem⟩)
        dist_nonneg (Real.exp_nonneg _)
  have hpic_le : ‖(delayPicard hL ht₀ hT hφ_m hφ_b hf u₁).1 t -
        (delayPicard hL ht₀ hT hφ_m hφ_b hf u₂).1 t‖ ≤
      (M * dist w₁.1 w₂.1) * (Real.exp (β * ((t : ℝ) - t₀)) / β) := by
    change ‖(φ t₀ + ∫ s in t₀..(t : ℝ), (L s x₁ + f s)) -
      (φ t₀ + ∫ s in t₀..(t : ℝ), (L s x₂ + f s))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi u₁) (hi u₂)]
    calc ‖∫ s in t₀..(t : ℝ), ((L s x₁ + f s) - (L s x₂ + f s))‖
      _ ≤ ∫ s in t₀..(t : ℝ), (M * dist w₁.1 w₂.1) * Real.exp (β * (s - t₀)) :=
          intervalIntegral.norm_integral_le_of_norm_le t.2.1 hsub_ae
            (Continuous.intervalIntegrable (by fun_prop) _ _)
      _ = (M * dist w₁.1 w₂.1) * ∫ s in t₀..(t : ℝ), Real.exp (β * (s - t₀)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (M * dist w₁.1 w₂.1) * (Real.exp (β * ((t : ℝ) - t₀)) / β) :=
          mul_le_mul_of_nonneg_left (integral_exp_mul_sub_le hβ) (mul_nonneg hM dist_nonneg)
  rw [dist_eq_norm]
  change ‖Real.exp (-β * ((t : ℝ) - t₀)) • (delayPicard hL ht₀ hT hφ_m hφ_b hf u₁).1 t -
    Real.exp (-β * ((t : ℝ) - t₀)) • (delayPicard hL ht₀ hT hφ_m hφ_b hf u₂).1 t‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hexp : Real.exp (-β * ((t : ℝ) - t₀)) * Real.exp (β * ((t : ℝ) - t₀)) = 1 := by
    rw [← Real.exp_add, show -β * ((t : ℝ) - t₀) + β * ((t : ℝ) - t₀) = 0 by ring, Real.exp_zero]
  exact (mul_le_mul_of_nonneg_left hpic_le (Real.exp_nonneg _)).trans_eq
    (by linear_combination (M / β) * dist w₁.1 w₂.1 * hexp)

end Bielecki

section ExistenceAndGronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Finite-horizon existence and uniqueness on `[t₀, T]`** via the Bielecki weighted norm
`exp (-β * (t - t₀))` contraction on `{u : C(Icc t₀ T, E) // u ⟨t₀, ...⟩ = φ t₀}`. -/
theorem existsUnique_on_Icc_of_isDelayCaratheodoryLinearOp [CompleteSpace E]
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    {φ f : ℝ → E} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁)) :
    ∃ x : ℝ → E, (∀ t ≤ t₀, x t = φ t) ∧ ContinuousOn x (Ici t₀) ∧
      (∀ t ∈ Icc t₀ T, x t = φ t₀ + ∫ s in t₀..t, (L s x + f s)) ∧
      ∀ y : ℝ → E, (∀ t ≤ t₀, y t = φ t) → ContinuousOn y (Icc t₀ T) →
        StronglyMeasurable y → (∀ a b : ℝ, ∃ C : ℝ, ∀ s ∈ Icc a b, ‖y s‖ ≤ C) →
        (∀ t ∈ Icc t₀ T, y t = φ t₀ + ∫ s in t₀..t, (L s y + f s)) → EqOn y x (Iic T) := by
  let S := {w : C(Icc t₀ T, E) // w ⟨t₀, le_rfl, hT⟩ = φ t₀}
  have hS_comp : CompleteSpace S := (isClosed_eq
    (continuous_eval_const (⟨t₀, le_rfl, hT⟩ : Icc t₀ T)) continuous_const).completeSpace_coe
  have hS_ne : Nonempty S := ⟨⟨ContinuousMap.const _ (φ t₀), rfl⟩⟩
  let β : ℝ := 2 * M + 1; let Tβ := delayContraction hL ht₀ hT hφ_m hφ_b hf β
  have hcontr := contractingWith_delayContraction hL ht₀ hT hφ_m hφ_b hf
  let wStar : S := hcontr.fixedPoint Tβ
  let uStar : S := ⟨bieleckiScale β wStar.1, by rw [bieleckiScale_init hT β wStar.1, wStar.2]⟩
  have huStar_fix : delayPicard hL ht₀ hT hφ_m hφ_b hf uStar = uStar := by
    have h1 := congrArg (fun z : S ↦ bieleckiScale β z.1) hcontr.fixedPoint_isFixedPt
    rw [show (Tβ wStar).1 = bieleckiScale (-β) (delayPicard hL ht₀ hT hφ_m hφ_b hf uStar).1
      from rfl, bieleckiScale_neg_cancel] at h1
    exact Subtype.ext h1
  let x : ℝ → E := glueCurve hT φ uStar.1
  refine ⟨x, fun t ht ↦ glueCurve_of_le hT φ uStar.1 ht, continuousOn_glueCurve hT φ uStar.2,
    fun t ht ↦ by
      dsimp only [x]; rw [glueCurve_of_Icc hT φ uStar.2 ht]
      exact (congrArg (fun u : S ↦ u.1 ⟨t, ht⟩) huStar_fix).symm,
    fun y hy_init hy_cont hy_m _ hy_int ↦ ?_⟩
  let v : S := ⟨⟨fun t ↦ y t.1, hy_cont.comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
    hy_init t₀ le_rfl⟩
  have hv_glue : EqOn (glueCurve hT φ v.1) y (Iic T) := fun t ht ↦ by
    by_cases ht_le : t ≤ t₀
    · rw [glueCurve_of_le hT φ v.1 ht_le, hy_init t ht_le]
    · rw [glueCurve_of_Icc hT φ v.2 ⟨(not_le.mp ht_le).le, ht⟩]; rfl
  have hv_fix : delayPicard hL ht₀ hT hφ_m hφ_b hf v = v :=
    Subtype.ext <| ContinuousMap.ext fun t ↦ by
      change φ t₀ + ∫ s in t₀..(t : ℝ), (L s (glueCurve hT φ v.1) + f s) = y t.1
      obtain ⟨B, hB⟩ := locallyBounded_glueCurve hT hφ_b v.2 (t₀ - τ) t.1
      rw [integral_add_congr_eqOn hL ht₀ t.2.1 (stronglyMeasurable_glueCurve hT hφ_m v.2) hy_m
        ⟨B, hB⟩ (hv_glue.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr t.2.2)))]
      exact (hy_int t.1 t.2).symm
  let wv : S := ⟨bieleckiScale (-β) v.1, by rw [bieleckiScale_init hT (-β) v.1, v.2]⟩
  have hwv_fix : Tβ wv = wv := Subtype.ext <| by
    have hunwrap : (⟨bieleckiScale β wv.1, by rw [bieleckiScale_init hT β wv.1, wv.2]⟩ : S) = v :=
      Subtype.ext (bieleckiScale_neg_cancel β v.1)
    change bieleckiScale (-β) (delayPicard hL ht₀ hT hφ_m hφ_b hf _).1 = bieleckiScale (-β) v.1
    rw [hunwrap, hv_fix]
  have hv_eq : v = uStar := Subtype.ext <| by
    simpa only [wv, bieleckiScale_neg_cancel] using
      congrArg (fun z : S ↦ bieleckiScale β z.1) (hcontr.fixedPoint_unique hwv_fix)
  intro t ht; by_cases ht_le : t ≤ t₀
  · exact (hy_init t ht_le).trans (glueCurve_of_le hT φ uStar.1 ht_le).symm
  · dsimp only [x]; rw [glueCurve_of_Icc hT φ uStar.2 ⟨(not_le.mp ht_le).le, ht⟩, ← hv_eq]; rfl

/-- **Global existence and uniqueness** of Carathéodory solutions `x' = L t x + f t` starting at
`t₀ ≥ 0` from a strongly measurable initial history `φ` bounded on `(-∞, t₀]`. -/
theorem existsUnique_isDelayLinearSolFrom [CompleteSpace E]
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    {φ f : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁)) :
    ∃! x : ℝ → E, IsDelayLinearSolFrom L φ f t₀ x := by
  let T : ℕ → ℝ := fun n ↦ t₀ + (n : ℝ) + 1
  choose xn hxn_init hxn_cont hxn_int hxn_uniq using fun n : ℕ ↦
    existsUnique_on_Icc_of_isDelayCaratheodoryLinearOp hL ht₀ (by dsimp [T]; linarith : t₀ ≤ T n)
      hφ_m hφ_b hf
  have hpatch : ∀ {m n : ℕ}, m ≤ n → EqOn (xn n) (xn m) (Iic (T m)) := fun {m n} hmn ↦
    hxn_uniq m (xn n) (hxn_init n) ((hxn_cont n).mono Icc_subset_Ici_self)
      (stronglyMeasurable_of_eqOn_Iic_continuousOn hφ_m (hxn_init n) (hxn_cont n))
      (locallyBounded_of_eqOn_Iic_continuousOn hφ_b (hxn_init n) (hxn_cont n))
      fun t ht ↦ hxn_int n t ⟨ht.1, ht.2.trans (by dsimp [T]; exact_mod_cast by gcongr)⟩
  let x : ℝ → E := fun t ↦ if t ≤ t₀ then φ t else xn (Nat.floor (t - t₀)) t
  have hx_agree (m : ℕ) : EqOn x (xn m) (Iic (T m)) := fun t ht ↦ by
    by_cases ht_le : t ≤ t₀
    · simp only [x, ht_le, ↓reduceIte]; exact (hxn_init m t ht_le).symm
    · simp only [x, ht_le, ↓reduceIte]
      rcases le_total (Nat.floor (t - t₀)) m with hkm | hmk
      · refine (hpatch hkm ?_).symm
        rw [mem_Iic]; dsimp only [T]; linarith [Nat.lt_floor_add_one (t - t₀)]
      · exact hpatch hmk ht
  have hx_init : ∀ t ≤ t₀, x t = φ t := fun t ht ↦ by simp [x, ht]
  have hx_cont : ContinuousOn x (Ici t₀) := fun t ht ↦ by
    obtain ⟨m, _⟩ := exists_nat_gt (t - t₀)
    have htm : t < T m := by dsimp only [T]; linarith
    exact ((((hxn_cont m).mono Icc_subset_Ici_self).congr fun s hs ↦ hx_agree m hs.2) t
      ⟨ht, htm.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt htm)
  have hx_int : ∀ t ≥ t₀, x t = φ t₀ + ∫ s in t₀..t, (L s x + f s) := fun t ht ↦ by
    let m : ℕ := Nat.floor (t - t₀)
    have hm_le : t ≤ T m := by dsimp only [T, m]; linarith [Nat.lt_floor_add_one (t - t₀)]
    obtain ⟨B, hB⟩ := locallyBounded_of_eqOn_Iic_continuousOn hφ_b hx_init hx_cont (t₀ - τ) t
    rw [hx_agree m hm_le, integral_add_congr_eqOn hL ht₀ ht
      (stronglyMeasurable_of_eqOn_Iic_continuousOn hφ_m hx_init hx_cont)
      (stronglyMeasurable_of_eqOn_Iic_continuousOn hφ_m (hxn_init m) (hxn_cont m))
      ⟨B, hB⟩ ((hx_agree m).mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hm_le)))]
    exact hxn_int m t ⟨ht, hm_le⟩
  refine ⟨x, (isDelayLinearSolFrom_iff_integral hL ht₀ hφ_m hφ_b hf hx_init hx_cont).mpr hx_int,
    fun y hy ↦ funext fun t ↦ ?_⟩
  by_cases ht_le : t ≤ t₀
  · exact (hy.eq_of_le ht_le).trans (hx_init t ht_le).symm
  · let m : ℕ := Nat.floor (t - t₀)
    have hm_le : t ≤ T m := by dsimp only [T, m]; linarith [Nat.lt_floor_add_one (t - t₀)]
    have hy_int :=
      (isDelayLinearSolFrom_iff_integral hL ht₀ hφ_m hφ_b hf hy.1 hy.continuousOn).mp hy
    exact (hxn_uniq m y hy.1 (hy.continuousOn.mono Icc_subset_Ici_self)
      (hy.stronglyMeasurable hφ_m) (hy.locallyBounded hφ_b)
      (fun r hr ↦ hy_int r hr.1) hm_le).trans (hx_agree m hm_le).symm

section DelaySolAPI
variable [CompleteSpace E] {L : ℝ → (ℝ → E) → E} {τ M : ℝ}
  (hL : IsDelayCaratheodoryLinearOp L τ M) {φ f : ℝ → E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
  (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
  (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁))

/-- Canonical global Carathéodory solution of `x'(t) = L t x + f t` starting at `t₀ ≥ 0` from
initial history `φ`. -/
noncomputable def delayLinearSol : ℝ → E :=
  (existsUnique_isDelayLinearSolFrom hL ht₀ hφ_m hφ_b hf).choose

/-- Specification of `ODE.delayLinearSol` as a solution `IsDelayLinearSolFrom`. -/
theorem delayLinearSol_spec :
    IsDelayLinearSolFrom L φ f t₀ (delayLinearSol hL ht₀ hφ_m hφ_b hf) :=
  (existsUnique_isDelayLinearSolFrom hL ht₀ hφ_m hφ_b hf).choose_spec.1

/-- Uniqueness characterization: every solution equals `ODE.delayLinearSol`. -/
theorem eq_delayLinearSol_of_isDelayLinearSolFrom {x : ℝ → E}
    (hx : IsDelayLinearSolFrom L φ f t₀ x) : x = delayLinearSol hL ht₀ hφ_m hφ_b hf :=
  (existsUnique_isDelayLinearSolFrom hL ht₀ hφ_m hφ_b hf).choose_spec.2 x hx

/-- Equivalence between `IsDelayLinearSolFrom` and equality with `ODE.delayLinearSol`. -/
theorem isDelayLinearSolFrom_iff_eq_delayLinearSol (x : ℝ → E) :
    IsDelayLinearSolFrom L φ f t₀ x ↔ x = delayLinearSol hL ht₀ hφ_m hφ_b hf :=
  ⟨eq_delayLinearSol_of_isDelayLinearSolFrom hL ht₀ hφ_m hφ_b hf,
    fun h ↦ h ▸ delayLinearSol_spec hL ht₀ hφ_m hφ_b hf⟩

@[simp, grind =] theorem delayLinearSol_eq_of_le {t : ℝ} (ht : t ≤ t₀) :
    delayLinearSol hL ht₀ hφ_m hφ_b hf t = φ t :=
  (delayLinearSol_spec hL ht₀ hφ_m hφ_b hf).eq_of_le ht

/-- Initial value of `ODE.delayLinearSol` at `t₀`. -/
theorem delayLinearSol_init : delayLinearSol hL ht₀ hφ_m hφ_b hf t₀ = φ t₀ :=
  delayLinearSol_eq_of_le hL ht₀ hφ_m hφ_b hf le_rfl

/-- Continuity of `ODE.delayLinearSol` on `[t₀, ∞)`. -/
theorem continuousOn_delayLinearSol :
    ContinuousOn (delayLinearSol hL ht₀ hφ_m hφ_b hf) (Ici t₀) :=
  (delayLinearSol_spec hL ht₀ hφ_m hφ_b hf).continuousOn

/-- Volterra integral equation satisfied by `ODE.delayLinearSol` on `[t₀, ∞)`. -/
theorem delayLinearSol_eq_integral {t : ℝ} (ht : t₀ ≤ t) :
    delayLinearSol hL ht₀ hφ_m hφ_b hf t =
      φ t₀ + ∫ s in t₀..t, (L s (delayLinearSol hL ht₀ hφ_m hφ_b hf) + f s) :=
  ((isDelayLinearSolFrom_iff_integral hL ht₀ hφ_m hφ_b hf
    (delayLinearSol_spec hL ht₀ hφ_m hφ_b hf).1
    (continuousOn_delayLinearSol hL ht₀ hφ_m hφ_b hf)).mp
    (delayLinearSol_spec hL ht₀ hφ_m hφ_b hf)) t ht

end DelaySolAPI

/-- **Pointwise $L^1$ Grönwall bound** for delay linear Carathéodory solutions: for all `t ≥ t₀`,
`‖x t‖ ≤ (Φ₀ + ∫ s in t₀..t, ‖f s‖) * Real.exp (M * (t - t₀))`. -/
theorem norm_le_gronwall_of_isDelayLinearSolFrom_at [CompleteSpace E]
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    {φ f x : ℝ → E} {t₀ Φ₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₁ : ℝ, t₀ ≤ t₁ → IntegrableOn f (Icc t₀ t₁)) (hx : IsDelayLinearSolFrom L φ f t₀ x)
    (hΦ₀_nn : 0 ≤ Φ₀) (hΦ₀ : ∀ s ∈ Icc (t₀ - τ) t₀, ‖φ s‖ ≤ Φ₀) {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t‖ ≤ (Φ₀ + ∫ s in t₀..t, ‖f s‖) * Real.exp (M * (t - t₀)) := by
  have hx_int := (isDelayLinearSolFrom_iff_integral hL ht₀ hφ_m hφ_b hf hx.1 hx.continuousOn).mp hx
  let m : ℝ → ℝ := fun r ↦ max Φ₀ (sSup ((fun u ↦ ‖x u‖) '' Icc t₀ r))
  have hm_cont : ContinuousOn m (Icc t₀ t) :=
    continuousOn_max_sSup_norm (hx.continuousOn.mono Icc_subset_Ici_self)
  have hm_nn : ∀ r : ℝ, 0 ≤ m r := fun r ↦ hΦ₀_nn.trans (le_max_left _ _)
  have hf_norm_int : IntervalIntegrable (fun s ↦ ‖f s‖) volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hf t ht).norm
  have hm_int : IntervalIntegrable (fun s ↦ M * m s) volume t₀ t :=
    (ContinuousOn.mul continuousOn_const hm_cont).intervalIntegrable_of_Icc ht
  let C : ℝ := Φ₀ + ∫ s in t₀..t, ‖f s‖
  have hm_gron : ∀ r ∈ Icc t₀ t, m r ≤ C + ∫ s in t₀..r, M * m s := fun r hr ↦ by
    have hr_nn : 0 ≤ ∫ s in t₀..r, M * m s :=
      intervalIntegral.integral_nonneg hr.1 fun s _ ↦ mul_nonneg hL.bound_nonneg (hm_nn s)
    have hf_nn : 0 ≤ ∫ s in t₀..t, ‖f s‖ :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ norm_nonneg _
    refine max_le (by linarith) (csSup_le ⟨‖x t₀‖, t₀, ⟨le_rfl, hr.1⟩, rfl⟩ ?_)
    rintro _ ⟨u, hu, rfl⟩; have hut : u ∈ Icc t₀ t := ⟨hu.1, hu.2.trans hr.2⟩
    have hf_ni : IntervalIntegrable (fun s ↦ ‖f s‖) volume t₀ u :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr (hf u hu.1)).norm
    have hm_i : IntervalIntegrable (fun s ↦ M * m s) volume t₀ u := hm_int.mono_set
      (by rw [uIcc_of_le ht, uIcc_of_le hu.1]; exact Icc_subset_Icc_right hut.2)
    have hpt : ∀ᵐ s, s ∈ Ioc t₀ u → ‖L s x + f s‖ ≤ M * m s + ‖f s‖ := by
      have hae : ∀ᵐ s ∂volume.restrict (Icc t₀ t), ∀ (z : ℝ → E) (B : ℝ), 0 ≤ B →
          (∀ v ∈ Icc (s - τ) s, ‖z v‖ ≤ B) → ‖L s z‖ ≤ M * B :=
        ae_restrict_of_ae_restrict_of_subset
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀)) hL.ae_norm_le
      rw [ae_restrict_iff' measurableSet_Icc] at hae
      filter_upwards [hae] with s hs_fn hsu
      refine (norm_add_le _ _).trans (add_le_add
        (hs_fn ⟨hsu.1.le, hsu.2.trans hut.2⟩ x (m s) (hm_nn s) fun v hv ↦ ?_) le_rfl)
      by_cases hvt₀ : v ≤ t₀
      · rw [hx.eq_of_le hvt₀]
        exact (hΦ₀ v ⟨by linarith [hsu.1.le, hv.1], hvt₀⟩).trans (le_max_left _ _)
      · exact (le_csSup (isCompact_Icc.bddAbove_image
          (hx.continuousOn.norm.mono (Icc_subset_Ici_self : Icc t₀ s ⊆ Ici t₀)))
          ⟨v, ⟨(not_le.mp hvt₀).le, hv.2⟩, rfl⟩).trans (le_max_right _ _)
    have hm_mono : ∫ s in t₀..u, M * m s ≤ ∫ s in t₀..r, M * m s :=
      intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
        (Eventually.of_forall fun s ↦ mul_nonneg hL.bound_nonneg (hm_nn s))
        (hm_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2))
    have hf_mono : ∫ s in t₀..u, ‖f s‖ ≤ ∫ s in t₀..t, ‖f s‖ :=
      intervalIntegral.integral_mono_interval le_rfl hu.1 hut.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hf_norm_int
    calc ‖x u‖ = ‖φ t₀ + ∫ s in t₀..u, (L s x + f s)‖ := by rw [hx_int u hu.1]
      _ ≤ ‖φ t₀‖ + ‖∫ s in t₀..u, (L s x + f s)‖ := norm_add_le _ _
      _ ≤ Φ₀ + ∫ s in t₀..u, (M * m s + ‖f s‖) := add_le_add
          (hΦ₀ t₀ ⟨by linarith [hL.tau_nonneg], le_rfl⟩)
          (intervalIntegral.norm_integral_le_of_norm_le hu.1 hpt (hm_i.add hf_ni))
      _ = Φ₀ + (∫ s in t₀..u, M * m s) + (∫ s in t₀..u, ‖f s‖) := by
          rw [intervalIntegral.integral_add hm_i hf_ni]; ring
      _ ≤ C + ∫ s in t₀..r, M * m s := by dsimp only [C]; linarith
  have hres := le_mul_exp_integral_of_le_add_integral_mul_l1 hm_cont
    (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hL.bound_nonneg) hm_gron t ⟨ht, le_rfl⟩
  have hxt_le : ‖x t‖ ≤ m t := (le_csSup (isCompact_Icc.bddAbove_image
    (hx.continuousOn.norm.mono (Icc_subset_Ici_self : Icc t₀ t ⊆ Ici t₀)))
    ⟨t, ⟨ht, le_rfl⟩, rfl⟩).trans (le_max_right _ _)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀) M] using
    hxt_le.trans hres

/-- **Interval $L^1$ Grönwall bound** for delay linear Carathéodory solutions on `[t₀, t₁]`. -/
theorem norm_le_gronwall_of_isDelayLinearSolFrom [CompleteSpace E]
    {L : ℝ → (ℝ → E) → E} {τ M : ℝ} (hL : IsDelayCaratheodoryLinearOp L τ M)
    {φ f x : ℝ → E} {t₀ t₁ Φ₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ_m : StronglyMeasurable φ) (hφ_b : ∃ C : ℝ, ∀ s ≤ t₀, ‖φ s‖ ≤ C)
    (hf : ∀ t₂ : ℝ, t₀ ≤ t₂ → IntegrableOn f (Icc t₀ t₂)) (hx : IsDelayLinearSolFrom L φ f t₀ x)
    (hΦ₀_nn : 0 ≤ Φ₀) (hΦ₀ : ∀ s ∈ Icc (t₀ - τ) t₀, ‖φ s‖ ≤ Φ₀) :
    ∀ t ∈ Icc t₀ t₁, ‖x t‖ ≤ (Φ₀ + ∫ s in t₀..t₁, ‖f s‖) * Real.exp (M * (t - t₀)) := by
  intro t ht
  have hf_mono : ∫ s in t₀..t, ‖f s‖ ≤ ∫ s in t₀..t₁, ‖f s‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (ht.1.trans ht.2)).mpr
        (hf t₁ (ht.1.trans ht.2)).norm)
  exact (norm_le_gronwall_of_isDelayLinearSolFrom_at hL ht₀ hφ_m hφ_b hf hx hΦ₀_nn hΦ₀ ht.1).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

end ExistenceAndGronwall
end WellPosedness

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive non-vacuity witness** on any nontrivial real Banach space `E`: `L t x := -x t`
is a delay Carathéodory linear operator with `τ = 0` and `M = 1`, and `t ↦ exp (-t) • v` is a
nontrivial global solution starting at `t₀ = 0`. -/
theorem exists_isDelayLinearSolFrom_witness (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] :
    ∃ (L : ℝ → (ℝ → E) → E) (φ x : ℝ → E),
      IsDelayCaratheodoryLinearOp L 0 1 ∧ IsDelayLinearSolFrom L φ 0 0 x ∧
      x 0 ≠ 0 ∧ x 1 ≠ x 0 := by
  let L : ℝ → (ℝ → E) → E := fun t x ↦ (-ContinuousLinearMap.id ℝ E) (x t)
  have hL : IsDelayCaratheodoryLinearOp L 0 1 :=
    IsDelayCaratheodoryLinearOp.delayApply aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)
      zero_le_one measurable_id.aemeasurable (Eventually.of_forall fun t ↦ ⟨by linarith, le_rfl⟩)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : ℝ → E := fun t ↦ Real.exp (-t) • v
  have hxc : Continuous fun t : ℝ ↦ -(Real.exp (-t) • v) :=
    (Real.continuous_exp.comp continuous_neg |>.smul continuous_const).neg
  have hd : ∀ t : ℝ, HasDerivAt x (-(Real.exp (-t) • v)) t := fun t ↦
    ((hasDerivAt_neg t).exp.smul_const v).congr_deriv (by simp only [mul_neg, mul_one, neg_smul])
  have hx_sol : IsDelayLinearSolFrom L x 0 0 x := by
    refine ⟨fun _ _ ↦ rfl, fun t₁ ht₁ ↦ ?_, Eventually.of_forall fun t ↦ ?_⟩
    · refine ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht₁
        hxc.integrableOn_Icc).mpr fun t _ ↦ ?_).1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hxc.intervalIntegrable 0 t)]; abel
    · simpa only [L, neg_apply, ContinuousLinearMap.id_apply, Pi.zero_apply, add_zero] using hd t
  refine ⟨L, x, x, hL, hx_sol, by simpa [x] using hv, fun h ↦ ?_⟩
  have hsub : (Real.exp (-1) - 1) • v = 0 := by
    simpa only [x, neg_zero, Real.exp_zero, one_smul, sub_smul, sub_eq_zero] using h
  rcases smul_eq_zero.mp hsub with hexp | hv0
  · linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  · exact hv hv0

/-- **Negative non-linearity witness on `ℝ`:** `L t x := (x t) ^ 2` fails
`IsDelayCaratheodoryLinearOp` for every `τ, M : ℝ`. -/
theorem not_isDelayCaratheodoryLinearOp_sq (τ M : ℝ) :
    ¬ IsDelayCaratheodoryLinearOp (fun t (x : ℝ → ℝ) ↦ (x t) ^ 2) τ M := by
  intro hL; have h := hL.map_smul 0 2 (fun _ ↦ 1); norm_num at h

end Witnesses

end ODE
