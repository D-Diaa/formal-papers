module

public import PaperLib.Analysis.Convolution.DomainCompactness.Compactness

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Concrete Convolution Kernels, Sharpness Thresholds, and Non-Vacuity Witnesses

This module specializes the spatial domain convolution and compactness theory to two canonical
families of radial kernels on finite-dimensional real inner product spaces $E$—the smooth
isotropic Gaussian kernel `MeasureTheory.gaussianKernel` and the weakly singular Riesz power
kernel `MeasureTheory.weakSingularPowerKernel`—together with the $L^2(\Omega)$ finite-rank
projector splitting corollary, sharp $s < \dim_{\mathbb{R}} E$ local integrability threshold, and
nontrivial positive and negative slice-condition witnesses.

## Main declarations

- `MeasureTheory.gaussianKernel`, `MeasureTheory.gaussianKernel_def`,
  `MeasureTheory.gaussianKernel_apply`, `MeasureTheory.even_gaussianKernel`,
  `MeasureTheory.integrable_gaussianKernel`, `MeasureTheory.hasBoundedKernelSlice_gaussianKernel`,
  `MeasureTheory.isSelfAdjoint_domainConvL2CLM_gaussianKernel`,
  `MeasureTheory.isCompactOperator_domainConvL2CLM_gaussianKernel`,
  `MeasureTheory.isCompactOperator_domainConvTopCLM_gaussianKernel`: Gaussian kernel definition,
  integrability, self-adjointness, and compactness.
- `MeasureTheory.weakSingularPowerKernel`, `MeasureTheory.weakSingularPowerKernel_def`,
  `MeasureTheory.weakSingularPowerKernel_apply`, `MeasureTheory.even_weakSingularPowerKernel`,
  `MeasureTheory.integrableOn_ball_weakSingularPowerKernel`,
  `MeasureTheory.integrableOn_ball_weakSingularPowerKernel_iff`,
  `MeasureTheory.integrableOn_of_isBounded_weakSingularPowerKernel`,
  `MeasureTheory.hasBoundedKernelSlice_weakSingularPowerKernel`,
  `MeasureTheory.isSelfAdjoint_domainConvL2CLM_weakSingularPowerKernel`,
  `MeasureTheory.isCompactOperator_domainConvL2CLM_weakSingularPowerKernel`,
  `MeasureTheory.isCompactOperator_domainConvTopCLM_weakSingularPowerKernel`: weakly singular Riesz
  power kernel definition, sharp $s < \dim_{\mathbb{R}} E$ integrability threshold,
  self-adjointness, and compactness.
- `MeasureTheory.exists_finiteDimensional_norm_sq_domainConvL2CLM_le`: finite-rank projector
  norm-square splitting for `MeasureTheory.domainConvL2CLM`.
- `MeasureTheory.hasBoundedKernelSlice_const_of_measure_lt_top`,
  `MeasureTheory.not_hasBoundedKernelSlice_const_univ`,
  `MeasureTheory.exists_not_hasBoundedKernelSlice`,
  `MeasureTheory.exists_hasBoundedKernelSlice_and_domainConvL2CLM_ne_zero`: constant-kernel
  criteria and nontrivial negative and positive witnesses.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set
open scoped ENNReal Pointwise

namespace MeasureTheory

section KernelDefs

variable {G : Type*} [SeminormedAddCommGroup G]

/-- Isotropic smooth Gaussian kernel $k_\alpha(z) = \exp(-\alpha \|z\|^2)$ on a seminormed group. -/
def gaussianKernel (α : ℝ) (z : G) : ℝ := Real.exp (-α * ‖z‖ ^ 2)

/-- Definitional formula for `MeasureTheory.gaussianKernel`. -/
lemma gaussianKernel_def (α : ℝ) :
    gaussianKernel (G := G) α = fun z ↦ Real.exp (-α * ‖z‖ ^ 2) := by rfl

/-- Pointwise evaluation of `MeasureTheory.gaussianKernel`. -/
@[simp, grind =]
lemma gaussianKernel_apply (α : ℝ) (z : G) :
    gaussianKernel α z = Real.exp (-α * ‖z‖ ^ 2) := by rfl

/-- Every `MeasureTheory.gaussianKernel` is an even function. -/
theorem even_gaussianKernel (α : ℝ) : Function.Even (gaussianKernel (G := G) α) := fun _ ↦ by simp

/-- Weakly singular Riesz-type power kernel $k_s(z) = \|z\|^{-s}$ on a seminormed group. -/
def weakSingularPowerKernel (s : ℝ) (z : G) : ℝ := ‖z‖ ^ (-s)

/-- Definitional formula for `MeasureTheory.weakSingularPowerKernel`. -/
lemma weakSingularPowerKernel_def (s : ℝ) :
    weakSingularPowerKernel (G := G) s = fun z ↦ ‖z‖ ^ (-s) := by rfl

/-- Pointwise evaluation of `MeasureTheory.weakSingularPowerKernel`. -/
@[simp, grind =]
lemma weakSingularPowerKernel_apply (s : ℝ) (z : G) :
    weakSingularPowerKernel s z = ‖z‖ ^ (-s) := by rfl

/-- Every `MeasureTheory.weakSingularPowerKernel` is an even function. -/
theorem even_weakSingularPowerKernel (s : ℝ) :
    Function.Even (weakSingularPowerKernel (G := G) s) := fun _ ↦ by simp

end KernelDefs

section ConcreteKernelsAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Finite-rank orthogonal projector norm-square splitting specialized to
`MeasureTheory.domainConvL2CLM` on any bounded measurable domain $\Omega \subseteq E$ when
$k \in L^1(\Omega - \Omega)$. -/
theorem exists_finiteDimensional_norm_sq_domainConvL2CLM_le {k : E → ℝ} {Ω : Set E}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hk_even : k.Even)
    (hk : HasBoundedKernelSlice k Ω) (hk_int : IntegrableOn k (Ω - Ω) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ClosedSubmodule ℝ (Lp ℝ 2 (volume.restrict Ω)), FiniteDimensional ℝ W ∧
      ∀ u : Lp ℝ 2 (volume.restrict Ω),
        ‖domainConvL2CLM hk_even hk u‖ ^ 2 ≤
          ε * ‖u‖ ^ 2 +
            ‖domainConvL2CLM hk_even hk‖ ^ 2 *
              ‖(W : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))).starProjection u‖ ^ 2 :=
  (isCompactOperator_domainConvL2CLM hΩ_meas hΩ_bdd hk_even hk
    hk_int).exists_finiteDimensional_norm_sq_le_add_starProjection hε

/-- For any $\alpha > 0$, `MeasureTheory.gaussianKernel` is globally integrable on $E$. -/
theorem integrable_gaussianKernel {α : ℝ} (hα : 0 < α) :
    Integrable (gaussianKernel (G := E) α) volume := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hball : ball (0 : E) 1 = univ :=
      eq_univ_of_forall fun z ↦ by rw [Subsingleton.elim z 0]; exact mem_ball_self one_pos
    have : IsFiniteMeasure (volume : Measure E) := ⟨by rw [← hball]; exact measure_ball_lt_top⟩
    rw [show gaussianKernel (G := E) α = fun _ ↦ gaussianKernel (G := E) α 0 from
      funext fun z ↦ congrArg (gaussianKernel α) (Subsingleton.elim z 0)]
    exact integrable_const _
  · let f : ℝ → ℝ := fun r ↦ Real.exp (-α * r ^ 2)
    let m : ℕ := Module.finrank ℝ E - 1
    have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [gaussianKernel_def]
    refine (integrable_fun_norm_addHaar (volume : Measure E) (f := f)).mpr ?_
    exact (integrableOn_rpow_mul_exp_neg_mul_sq hα hm).congr_fun
      (fun r _ ↦ by simp [f, m, Real.rpow_natCast, smul_eq_mul]) measurableSet_Ioi

/-- For any $\alpha > 0$ and any $\Omega \subseteq E$, `MeasureTheory.gaussianKernel` satisfies
`MeasureTheory.HasBoundedKernelSlice`. -/
theorem hasBoundedKernelSlice_gaussianKernel {α : ℝ} (hα : 0 < α) (Ω : Set E) :
    HasBoundedKernelSlice (gaussianKernel α) Ω :=
  (integrable_gaussianKernel hα).hasBoundedKernelSlice Ω

/-- Self-adjointness of the Gaussian domain convolution operator on $L^2(\Omega)$ for
$\alpha > 0$. -/
theorem isSelfAdjoint_domainConvL2CLM_gaussianKernel {α : ℝ} (hα : 0 < α) (Ω : Set E) :
    IsSelfAdjoint
      (domainConvL2CLM (even_gaussianKernel α) (hasBoundedKernelSlice_gaussianKernel hα Ω)) :=
  isSelfAdjoint_domainConvL2CLM _ _

/-- Compactness of the Gaussian domain convolution operator on $L^2(\Omega)$ for any bounded
measurable domain $\Omega \subseteq E$ and $\alpha > 0$. -/
theorem isCompactOperator_domainConvL2CLM_gaussianKernel {α : ℝ} (hα : 0 < α) {Ω : Set E}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCompactOperator
      (domainConvL2CLM (even_gaussianKernel α) (hasBoundedKernelSlice_gaussianKernel hα Ω)) :=
  isCompactOperator_domainConvL2CLM hΩ_meas hΩ_bdd _ _ (integrable_gaussianKernel hα).integrableOn

/-- Compactness of the Gaussian domain convolution operator from $L^\infty(\Omega)$ to
$C(\overline{\Omega}, \mathbb{R})$ for any bounded open $\Omega \subseteq E$ and $\alpha > 0$. -/
theorem isCompactOperator_domainConvTopCLM_gaussianKernel {α : ℝ} (hα : 0 < α) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCompactOperator
      (domainConvTopCLM hΩ_open hΩ_bdd (integrable_gaussianKernel hα).integrableOn) :=
  isCompactOperator_domainConvTopCLM hΩ_open hΩ_bdd (integrable_gaussianKernel hα).integrableOn

/-- Local integrability of `MeasureTheory.weakSingularPowerKernel` on every open ball
$B(0, R) \subseteq E$ whenever $s < \dim_{\mathbb{R}} E$. -/
theorem integrableOn_ball_weakSingularPowerKernel {s : ℝ} (hs : s < (Module.finrank ℝ E : ℝ))
    (R : ℝ) :
    IntegrableOn (weakSingularPowerKernel (G := E) s) (ball 0 R) volume := by
  rw [weakSingularPowerKernel_def]
  exact TauCeti.integrableOn_norm_rpow_ball (mu := volume) (by linarith)

/-- On a nontrivial finite-dimensional real inner product space $E$,
`MeasureTheory.weakSingularPowerKernel` is integrable on $B(0, R)$ ($R > 0$) iff
$s < \dim_{\mathbb{R}} E$. -/
theorem integrableOn_ball_weakSingularPowerKernel_iff [Nontrivial E] {s R : ℝ} (hR : 0 < R) :
    IntegrableOn (weakSingularPowerKernel (G := E) s) (ball 0 R) volume ↔
      s < (Module.finrank ℝ E : ℝ) := by
  rw [weakSingularPowerKernel_def, TauCeti.integrableOn_norm_rpow_ball_iff (mu := volume) hR]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Integrability of `MeasureTheory.weakSingularPowerKernel` on every bounded subset $S \subseteq
E$ whenever $s < \dim_{\mathbb{R}} E$. -/
theorem integrableOn_of_isBounded_weakSingularPowerKernel {s : ℝ}
    (hs : s < (Module.finrank ℝ E : ℝ)) {S : Set E} (hS : Bornology.IsBounded S) :
    IntegrableOn (weakSingularPowerKernel (G := E) s) S volume := by
  obtain ⟨R, hR⟩ := hS.subset_ball 0
  exact (integrableOn_ball_weakSingularPowerKernel hs R).mono_set hR

/-- On any bounded measurable domain $\Omega \subseteq E$ with $s < \dim_{\mathbb{R}} E$,
`MeasureTheory.weakSingularPowerKernel` satisfies `MeasureTheory.HasBoundedKernelSlice`. -/
theorem hasBoundedKernelSlice_weakSingularPowerKernel {s : ℝ} (hs : s < (Module.finrank ℝ E : ℝ))
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    HasBoundedKernelSlice (weakSingularPowerKernel s) Ω :=
  hasBoundedKernelSlice_of_integrableOn_sub hΩ_meas
    (by rw [weakSingularPowerKernel_def]
        exact (measurable_norm.pow_const (-s)).aestronglyMeasurable)
    (integrableOn_of_isBounded_weakSingularPowerKernel hs (hΩ_bdd.sub hΩ_bdd))

/-- Self-adjointness of the power-kernel convolution operator on $L^2(\Omega)$ for any bounded
measurable domain $\Omega \subseteq E$ and $s < \dim_{\mathbb{R}} E$. -/
theorem isSelfAdjoint_domainConvL2CLM_weakSingularPowerKernel {s : ℝ}
    (hs : s < (Module.finrank ℝ E : ℝ)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    IsSelfAdjoint
      (domainConvL2CLM (even_weakSingularPowerKernel s)
        (hasBoundedKernelSlice_weakSingularPowerKernel hs hΩ_meas hΩ_bdd)) :=
  isSelfAdjoint_domainConvL2CLM _ _

/-- Compactness of the power-kernel convolution operator on $L^2(\Omega)$ for any bounded
measurable domain $\Omega \subseteq E$ and $s < \dim_{\mathbb{R}} E$. -/
theorem isCompactOperator_domainConvL2CLM_weakSingularPowerKernel {s : ℝ}
    (hs : s < (Module.finrank ℝ E : ℝ)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCompactOperator
      (domainConvL2CLM (even_weakSingularPowerKernel s)
        (hasBoundedKernelSlice_weakSingularPowerKernel hs hΩ_meas hΩ_bdd)) :=
  isCompactOperator_domainConvL2CLM hΩ_meas hΩ_bdd _ _
    (integrableOn_of_isBounded_weakSingularPowerKernel hs (hΩ_bdd.sub hΩ_bdd))

/-- Compactness of the power-kernel convolution operator from $L^\infty(\Omega)$ to
$C(\overline{\Omega}, \mathbb{R})$ for any bounded open $\Omega \subseteq E$ and
$s < \dim_{\mathbb{R}} E$. -/
theorem isCompactOperator_domainConvTopCLM_weakSingularPowerKernel {s : ℝ}
    (hs : s < (Module.finrank ℝ E : ℝ)) {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCompactOperator
      (domainConvTopCLM hΩ_open hΩ_bdd
        (integrableOn_of_isBounded_weakSingularPowerKernel hs (hΩ_bdd.sub hΩ_bdd))) :=
  isCompactOperator_domainConvTopCLM hΩ_open hΩ_bdd
    (integrableOn_of_isBounded_weakSingularPowerKernel hs (hΩ_bdd.sub hΩ_bdd))

/-- On any domain $\Omega \subseteq E$ of finite Haar measure, every constant kernel $z \mapsto c$
satisfies `MeasureTheory.HasBoundedKernelSlice`. -/
theorem hasBoundedKernelSlice_const_of_measure_lt_top (c : ℝ) {Ω : Set E} (hΩ : volume Ω < ⊤) :
    HasBoundedKernelSlice (fun _ : E ↦ c) Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ⟩
  refine hasBoundedKernelSlice_iff.mpr
    ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ integrable_const c,
      |c| * (volume Ω).toReal, by positivity, Eventually.of_forall fun _ ↦ ?_⟩
  simp [Measure.real, mul_comm]

/-- On $\Omega = E$ for any nontrivial finite-dimensional real inner product space $E$, the nonzero
constant kernel $1$ does not satisfy `MeasureTheory.HasBoundedKernelSlice`. -/
theorem not_hasBoundedKernelSlice_const_univ [Nontrivial E] :
    ¬ HasBoundedKernelSlice (fun _ : E ↦ (1 : ℝ)) univ := by
  intro hk
  have h_pos : 0 < volume (univ : Set E) :=
    (measure_ball_pos volume (0 : E) one_pos).trans_le (measure_mono (subset_univ _))
  have hk_int := hk.ae_integrableOn
  rw [Measure.restrict_univ] at hk_int
  have h_ex : ∃ _ : E, IntegrableOn (fun _ : E ↦ (1 : ℝ)) univ volume := by
    by_contra! hnone
    have h_null := mem_ae_iff.mp (hk_int.mono fun x hx ↦ hnone x hx)
    simp only [compl_ofPred, not_false_eq_true, ofPred_true] at h_null
    exact h_pos.ne' h_null
  rcases h_ex with ⟨_, hx_int⟩
  rw [IntegrableOn, Measure.restrict_univ] at hx_int
  have h_fin : volume (univ : Set E) < ⊤ :=
    ((integrable_const_iff.mp hx_int).resolve_left one_ne_zero).measure_univ_lt_top
  rw [measure_univ_of_isAddLeftInvariant] at h_fin
  exact lt_irrefl _ h_fin

/-- Nontrivial negative witness: on any nontrivial finite-dimensional real inner product space $E$,
there exist a continuous even kernel $k$ and an open domain $\Omega \subseteq E$ failing
`MeasureTheory.HasBoundedKernelSlice`. -/
theorem exists_not_hasBoundedKernelSlice [Nontrivial E] :
    ∃ (k : E → ℝ) (Ω : Set E), k.Even ∧ Continuous k ∧ IsOpen Ω ∧ ¬ HasBoundedKernelSlice k Ω :=
  ⟨fun _ ↦ 1, univ, Function.Even.const 1, continuous_const, isOpen_univ,
    not_hasBoundedKernelSlice_const_univ⟩

/-- Nontrivial positive witness: on any nontrivial finite-dimensional real inner product space $E$,
the open unit ball $\Omega = B(0, 1) \subsetneq E$ and the Gaussian kernel $k_1$ satisfy
`MeasureTheory.HasBoundedKernelSlice` and induce a nonzero self-adjoint compact operator
`MeasureTheory.domainConvL2CLM` on $L^2(\Omega)$. -/
theorem exists_hasBoundedKernelSlice_and_domainConvL2CLM_ne_zero [Nontrivial E] :
    ∃ (Ω : Set E) (k : E → ℝ) (hk_even : k.Even) (hk : HasBoundedKernelSlice k Ω),
      IsOpen Ω ∧ Ω ≠ univ ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        IsCompactOperator (domainConvL2CLM hk_even hk) ∧ domainConvL2CLM hk_even hk ≠ 0 := by
  let Ω : Set E := ball 0 1
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hΩ_ne_univ : Ω ≠ univ := fun h_eq ↦ by
    have hmem : ((2 / ‖v₀‖) • v₀) ∈ Ω := h_eq ▸ mem_univ _
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv₀_pos.ne'] at hmem; linarith
  have hΩ_pos : 0 < volume Ω := measure_ball_pos volume 0 one_pos
  have hΩ_fin : volume Ω < ⊤ := measure_ball_lt_top
  have hk_even := even_gaussianKernel (G := E) 1
  have hk := hasBoundedKernelSlice_gaussianKernel (E := E) one_pos Ω
  refine ⟨Ω, gaussianKernel 1, hk_even, hk, isOpen_ball, hΩ_ne_univ, hΩ_pos, hΩ_fin,
    isCompactOperator_domainConvL2CLM_gaussianKernel one_pos measurableSet_ball isBounded_ball, ?_⟩
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_fin⟩
  let u : Lp ℝ 2 (volume.restrict Ω) := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hu_ae : (u : E → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ 1 := (memLp_const (1 : ℝ)).coeFn_toLp
  intro hzero
  have h_in0 : ⟪domainConvL2CLM hk_even hk u, u⟫_ℝ = 0 := by simp [hzero]
  have h_ge : ∀ x ∈ Ω, Real.exp (-4) * (volume Ω).toReal ≤
      domainConv (gaussianKernel 1) Ω (fun _ ↦ 1) x := fun x hx ↦ by
    have h_pt : ∀ y ∈ Ω, Real.exp (-4) ≤ gaussianKernel 1 (x - y) * 1 := fun y hy ↦ by
      rw [mul_one, gaussianKernel_apply]
      have hnorm : ‖x - y‖ < 2 := by
        linarith [norm_sub_le x y, mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy]
      exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg (x - y)])
    rw [domainConv_apply]
    calc
      Real.exp (-4) * (volume Ω).toReal
        = ∫ _ in Ω, Real.exp (-4) := by simp [Measure.real, mul_comm]
      _ ≤ ∫ y in Ω, gaussianKernel 1 (x - y) * 1 :=
        setIntegral_mono_on (integrable_const _)
          (by simpa using
            ((integrable_gaussianKernel (E := E) one_pos).comp_sub_left x).integrableOn)
          measurableSet_ball h_pt
  have h_in_ge : Real.exp (-4) * (volume Ω).toReal ^ 2 ≤ ⟪domainConvL2CLM hk_even hk u, u⟫_ℝ := by
    rw [L2.inner_def]
    have h_ae_ge : ∀ᵐ x ∂volume.restrict Ω,
        Real.exp (-4) * (volume Ω).toReal ≤ ⟪domainConvL2CLM hk_even hk u x, u x⟫_ℝ := by
      filter_upwards [coeFn_domainConvL2CLM hk_even hk u, hu_ae, ae_restrict_mem measurableSet_ball]
        with x hx1 hx2 hxΩ
      rw [RCLike.inner_apply, conj_trivial, hx1, hx2, one_mul, domainConv_congr_ae hu_ae x]
      exact h_ge x hxΩ
    calc
      Real.exp (-4) * (volume Ω).toReal ^ 2 = ∫ _ in Ω, Real.exp (-4) * (volume Ω).toReal := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]; ring
      _ ≤ ∫ x, ⟪domainConvL2CLM hk_even hk u x, u x⟫_ℝ ∂volume.restrict Ω :=
        integral_mono_ae (integrable_const _) (L2.integrable_inner _ u) h_ae_ge
  have h_pos_rhs : 0 < Real.exp (-4) * (volume Ω).toReal ^ 2 :=
    mul_pos (Real.exp_pos _) (sq_pos_of_pos (ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin.ne))
  linarith

end ConcreteKernelsAndWitnesses

end MeasureTheory
