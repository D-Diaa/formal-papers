module

public import PaperLib.Analysis.PDE.BiharmonicMorawetzCommutator
public import PaperLib.Analysis.Sobolev.CriticalRellichTransfer

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mass, Energy, and Localized Virial Functional on $H^2(\\mathbb{R}^N)$

This module defines the conserved mass `biharmonicMass`, critical energy `biharmonicEnergy`, and
localized virial functional `virialFunctional` on `H^{2}(E, ℂ)`, and proves their basic properties
(nonnegativity, `L²` norm identity, continuity, smooth-function restriction, and Cauchy–Schwarz
estimates) under standard Lean axioms.

## Main declarations

* `BiharmonicSchrodinger.biharmonicMass`, `BiharmonicSchrodinger.biharmonicMass_def`,
  `BiharmonicSchrodinger.biharmonicMass_zero`, `BiharmonicSchrodinger.biharmonicMass_eq_norm_sq`,
  `BiharmonicSchrodinger.biharmonicMass_nonneg`, `BiharmonicSchrodinger.continuous_biharmonicMass`
* `BiharmonicSchrodinger.biharmonicEnergy`, `BiharmonicSchrodinger.biharmonicEnergy_def`,
  `BiharmonicSchrodinger.biharmonicEnergy_zero`,
  `BiharmonicSchrodinger.continuous_biharmonicEnergy`
* `BiharmonicSchrodinger.virialFunctional`, `BiharmonicSchrodinger.virialFunctional_def`,
  `BiharmonicSchrodinger.virialFunctional_zero`,
  `BiharmonicSchrodinger.virialFunctional_ofContDiffMemLpH2`,
  `BiharmonicSchrodinger.abs_virialFunctional_le`,
  `BiharmonicSchrodinger.continuous_virialFunctional`
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter Function InnerProductSpace MeasureTheory Metric Module PaperLib.Analysis.Sobolev Set
  TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal Gradient Laplacian Real RealInnerProductSpace
  Topology

section MassEnergyVirial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Conserved $L^2$ mass functional `M(u) = ∫ |u(x)|² dx` on `H^{2}(E, ℂ)`. -/
def biharmonicMass (u : H^{2}(E, ℂ)) : ℝ :=
  ∫ x : E, ‖sobolevH2Value u x‖ ^ 2

/-- Definitional unfolding of `BiharmonicSchrodinger.biharmonicMass`. -/
theorem biharmonicMass_def (u : H^{2}(E, ℂ)) :
    biharmonicMass u = ∫ x : E, ‖sobolevH2Value u x‖ ^ 2 := by
  rw [biharmonicMass]

/-- The mass of `0 : H^{2}(E, ℂ)` is `0`. -/
@[simp]
theorem biharmonicMass_zero : biharmonicMass (0 : H^{2}(E, ℂ)) = 0 := by
  have h0 : (fun x : E ↦ ‖sobolevH2Value (0 : H^{2}(E, ℂ)) x‖ ^ 2) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx
    rw [show _ = (0 : ℂ) from hx, norm_zero, sq_eq_zero_iff]
  rw [biharmonicMass_def, integral_congr_ae h0, integral_zero]

/-- `biharmonicMass u` equals `‖sobolevH2Value u‖ ^ 2`. -/
theorem biharmonicMass_eq_norm_sq (u : H^{2}(E, ℂ)) :
    biharmonicMass u = ‖sobolevH2Value u‖ ^ 2 := by
  rw [biharmonicMass_def, Lp.integral_norm_sq_eq_norm_sq]

/-- `biharmonicMass u` is nonnegative. -/
theorem biharmonicMass_nonneg (u : H^{2}(E, ℂ)) : 0 ≤ biharmonicMass u := by
  rw [biharmonicMass_eq_norm_sq]
  exact sq_nonneg _

/-- Continuity of `biharmonicMass` on `H^{2}(E, ℂ)`. -/
theorem continuous_biharmonicMass : Continuous (biharmonicMass (E := E)) := by
  have h : (biharmonicMass (E := E)) = fun u ↦ ‖sobolevH2Value u‖ ^ 2 :=
    funext biharmonicMass_eq_norm_sq
  rw [h]
  exact (sobolevH2Value.continuous.norm).pow 2

/-- Conserved critical IBNLS energy functional on `H^{2}(E, ℂ)`:
`E_b(u) = (1 / 2) * ‖Δ u‖_{L²}² - ((n - 4) / (2 * (n - b))) * ∫ |x|⁻ᵇ |u|ᵖ`. -/
def biharmonicEnergy (_hn : 5 ≤ Module.finrank ℝ E) (b : ℝ) (u : H^{2}(E, ℂ)) : ℝ :=
  (1 / 2 : ℝ) * ‖sobolevH2Laplacian u‖ ^ 2 -
    (((Module.finrank ℝ E : ℝ) - 4) / (2 * ((Module.finrank ℝ E : ℝ) - b))) *
      ∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b

/-- Definitional unfolding of `BiharmonicSchrodinger.biharmonicEnergy`. -/
theorem biharmonicEnergy_def (hn : 5 ≤ Module.finrank ℝ E) (b : ℝ) (u : H^{2}(E, ℂ)) :
    biharmonicEnergy hn b u =
      (1 / 2 : ℝ) * ‖sobolevH2Laplacian u‖ ^ 2 -
        (((Module.finrank ℝ E : ℝ) - 4) / (2 * ((Module.finrank ℝ E : ℝ) - b))) *
          ∫ x : E, ‖x‖ ^ (-b) *
            ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b := by
  rw [biharmonicEnergy]

/-- The energy of `0 : H^{2}(E, ℂ)` vanishes for `b ≤ 4`. -/
@[simp]
theorem biharmonicEnergy_zero (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb4 : b ≤ 4) :
    biharmonicEnergy hn b (0 : H^{2}(E, ℂ)) = 0 := by
  have hp_pos : 0 < rellichSobolevExp (Module.finrank ℝ E) b := rellichSobolevExp_pos hn hb4
  have h0 : (fun x : E ↦ ‖x‖ ^ (-b) *
      ‖sobolevH2Value (0 : H^{2}(E, ℂ)) x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx
    rw [show _ = (0 : ℂ) from hx, norm_zero, Real.zero_rpow hp_pos.ne', mul_zero]
  rw [biharmonicEnergy_def, map_zero, norm_zero, integral_congr_ae h0, integral_zero]
  ring

/-- Continuity of `biharmonicEnergy hn b` on `H^{2}(E, ℂ)` for `0 ≤ b ≤ 4`. -/
theorem continuous_biharmonicEnergy (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 ≤ b)
    (hb4 : b ≤ 4) : Continuous (biharmonicEnergy (E := E) hn b) := by
  have hfun : (biharmonicEnergy (E := E) hn b) = fun u ↦
      (1 / 2 : ℝ) * ‖sobolevH2Laplacian u‖ ^ 2 -
        (((Module.finrank ℝ E : ℝ) - 4) / (2 * ((Module.finrank ℝ E : ℝ) - b))) *
          ∫ x : E, ‖x‖ ^ (-b) * ‖sobolevH2Value u x‖ ^ rellichSobolevExp (Module.finrank ℝ E) b :=
    funext (biharmonicEnergy_def hn b)
  rw [hfun]
  exact (continuous_const.mul ((sobolevH2Laplacian.continuous.norm).pow 2)).sub
    (continuous_const.mul (continuous_weightedRellichSobolev_of_h2 hn hb0 hb4))

end MassEnergyVirial

section VirialFunctionalSection

/-- Localized virial functional on `H^{2}(EuclideanSpace ℝ (Fin N), ℂ)`:
`V_φ(u) = -2 * Im ∫ (∑ j, ∂_j φ * ∂_j u) * conj u`. -/
def virialFunctional (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : ℝ :=
  -2 * (∫ x, (∑ j : Fin N,
      Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
        sobolevH2Partial (EuclideanSpace.single j 1) u x) *
      starRingEnd ℂ (sobolevH2Value u x)).im

/-- Definitional unfolding of `BiharmonicSchrodinger.virialFunctional`. -/
theorem virialFunctional_def (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
    virialFunctional N φ u =
      -2 * (∫ x, (∑ j : Fin N,
          Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            sobolevH2Partial (EuclideanSpace.single j 1) u x) *
          starRingEnd ℂ (sobolevH2Value u x)).im := by
  rw [virialFunctional]

/-- The localized virial functional vanishes at `0`. -/
@[simp]
theorem virialFunctional_zero (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    virialFunctional N φ 0 = 0 := by
  have h0 : (fun x : EuclideanSpace ℝ (Fin N) ↦
      (∑ j : Fin N,
        Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          sobolevH2Partial (EuclideanSpace.single j 1) (0 : H^{2}(_, ℂ)) x) *
        starRingEnd ℂ (sobolevH2Value (0 : H^{2}(_, ℂ)) x)) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx
    rw [show _ = (0 : ℂ) from hx, map_zero, mul_zero]
  rw [virialFunctional_def, integral_congr_ae h0, integral_zero, Complex.zero_im, mul_zero]

/-- On embedded smooth $L^2 \cap \Delta^{-1} L^2$ functions, `virialFunctional` coincides with
`smoothVirial`. -/
theorem virialFunctional_ofContDiffMemLpH2 {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hf : ContDiff ℝ 2 f) (hfL2 : MemLp f 2 volume)
    (hΔL2 : MemLp (Δ f) 2 volume) :
    virialFunctional N φ (ofContDiffMemLpH2 hf hfL2 hΔL2) = smoothVirial N φ f := by
  have hval := sobolevH2Value_ofContDiffMemLpH2_ae hf hfL2 hΔL2
  have hpart : ∀ j : Fin N,
      (sobolevH2Partial (EuclideanSpace.single j 1) (ofContDiffMemLpH2 hf hfL2 hΔL2) :
          EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
        fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) :=
    fun j ↦ sobolevH2Partial_ofContDiffMemLpH2_ae (EuclideanSpace.single j 1) hf hfL2 hΔL2
  have hpart_all : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      ∀ j : Fin N,
        sobolevH2Partial (EuclideanSpace.single j 1) (ofContDiffMemLpH2 hf hfL2 hΔL2) x =
          fderiv ℝ f x (EuclideanSpace.single j 1) :=
    ae_all_iff.2 hpart
  have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦
      (∑ j : Fin N,
        Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          sobolevH2Partial (EuclideanSpace.single j 1) (ofContDiffMemLpH2 hf hfL2 hΔL2) x) *
        starRingEnd ℂ (sobolevH2Value (ofContDiffMemLpH2 hf hfL2 hΔL2) x)) =ᵐ[volume]
      fun x ↦
        (∑ j : Fin N,
          Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
            fderiv ℝ f x (EuclideanSpace.single j 1)) *
          starRingEnd ℂ (f x) := by
    filter_upwards [hval, hpart_all] with x hx hpx
    rw [hx]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpx j]
  rw [virialFunctional_def, smoothVirial_apply, integral_congr_ae hae]

private def virialBilinear (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (u v : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : ℝ :=
  -2 * (∫ x, (∑ j : Fin N,
      Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
        sobolevH2Partial (EuclideanSpace.single j 1) u x) *
      starRingEnd ℂ (sobolevH2Value v x)).im

private lemma norm_gradient_sq_eq_sum_fderiv {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ∑ j : Fin N, (fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2 = ‖∇ φ x‖ ^ 2 := by
  have h1 : ∀ j : Fin N, fderiv ℝ φ x (EuclideanSpace.single j 1) =
      ⟪EuclideanSpace.basisFun (Fin N) ℝ j, ∇ φ x⟫_ℝ := fun j ↦ by
    rw [real_inner_comm, EuclideanSpace.basisFun_apply, inner_gradient_left]
  simp_rw [h1]
  exact (EuclideanSpace.basisFun (Fin N) ℝ).sum_sq_inner_right (∇ φ x)

private lemma integrable_abs_mul_of_memLp2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ |f x| * |g x|) μ := by
  have hint_f2 : Integrable (fun x ↦ f x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow two_ne_zero
  have hint_g2 : Integrable (fun x ↦ g x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_norm_pow two_ne_zero
  refine (hint_f2.add hint_g2).mono'
    ((continuous_abs.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      (continuous_abs.comp_aestronglyMeasurable hg.aestronglyMeasurable))
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

private lemma l2_cauchy_schwarz_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hint_fg : Integrable (fun x ↦ |f x| * |g x|) μ := integrable_abs_mul_of_memLp2 hf hg
  have hint_f2 : Integrable (fun x ↦ f x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow two_ne_zero
  have hint_g2 : Integrable (fun x ↦ g x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_norm_pow two_ne_zero
  set A : ℝ := ∫ x, f x ^ 2 ∂μ
  set B : ℝ := ∫ x, g x ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hae_f : (fun x ↦ f x ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_f2).1 hA_eq.symm
    have hae_fg : (fun x ↦ |f x| * |g x|) =ᵐ[μ] fun _ ↦ (0 : ℝ) := hae_f.mono fun x hx ↦ by
      have hf0 : f x = 0 := sq_eq_zero_iff.1 hx
      simp [hf0]
    rw [integral_congr_ae hae_fg, integral_zero, ← hA_eq, Real.sqrt_zero, zero_mul]
  · rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
    · have hae_g : (fun x ↦ g x ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_g2).1 hB_eq.symm
      have hae_fg : (fun x ↦ |f x| * |g x|) =ᵐ[μ] fun _ ↦ (0 : ℝ) := hae_g.mono fun x hx ↦ by
        have hg0 : g x = 0 := sq_eq_zero_iff.1 hx
        simp [hg0]
      rw [integral_congr_ae hae_fg, integral_zero, ← hB_eq, Real.sqrt_zero, mul_zero]
    · have hsA : 0 < √A := Real.sqrt_pos.2 hA_pos
      have hsB : 0 < √B := Real.sqrt_pos.2 hB_pos
      have hpt :
          ∀ x : α, |f x| * |g x| / (√A * √B) ≤ (1 / 2 : ℝ) * (f x ^ 2 / A + g x ^ 2 / B) := by
        intro x
        have h2 := two_mul_le_add_sq (|f x| / √A) (|g x| / √B)
        rw [div_pow, div_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0, sq_abs, sq_abs] at h2
        have h3 : (|f x| / √A) * (|g x| / √B) = |f x| * |g x| / (√A * √B) := by ring
        linarith
      have hint_rhs : Integrable (fun x ↦ (1 / 2 : ℝ) * (f x ^ 2 / A + g x ^ 2 / B)) μ :=
        ((hint_f2.div_const A).add (hint_g2.div_const B)).const_mul (1 / 2)
      have hle := integral_mono (hint_fg.div_const (√A * √B)) hint_rhs hpt
      rw [integral_div, integral_const_mul, integral_add (hint_f2.div_const A)
        (hint_g2.div_const B), integral_div, integral_div,
        div_self hA_pos.ne', div_self hB_pos.ne'] at hle
      have hle1 : (∫ x, |f x| * |g x| ∂μ) / (√A * √B) ≤ 1 := by linarith
      exact (div_le_one (mul_pos hsA hsB)).1 hle1

private lemma abs_virialBilinear_le {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ x, ‖∇ φ x‖ ≤ C)
    (u v : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
    |virialBilinear N φ u v| ≤
      2 * C * √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) u‖ ^ 2) *
        ‖sobolevH2Value v‖ := by
  let F : EuclideanSpace ℝ (Fin N) → ℂ := fun x ↦
    (∑ j : Fin N,
      Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
        sobolevH2Partial (EuclideanSpace.single j 1) u x) *
      starRingEnd ℂ (sobolevH2Value v x)
  let A : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2)
  let B : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ‖sobolevH2Value v x‖
  have hφ_cont : ∀ j : Fin N, Continuous (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
    fun j ↦ (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hA_mem : MemLp A 2 volume := by
    have hsm : AEStronglyMeasurable A volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          ((Lp.stronglyMeasurable
            (sobolevH2Partial (EuclideanSpace.single j (1 : ℝ)) u)).aemeasurable.norm.pow_const
            2).aestronglyMeasurable)
    have hsq_int : Integrable (fun x ↦ A x ^ 2) volume := by
      have heq : (fun x ↦ A x ^ 2) = fun x ↦
          ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2 := by
        ext x
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [heq]
      exact integrable_finsetSum Finset.univ fun j _ ↦
        (Lp.memLp (sobolevH2Partial (EuclideanSpace.single j 1) u)).integrable_norm_pow two_ne_zero
    exact (memLp_two_iff_integrable_sq hsm).2 hsq_int
  have hB_mem : MemLp B 2 volume := (Lp.memLp (sobolevH2Value v)).norm
  have hpt : ∀ x, ‖F x‖ ≤ C * (|A x| * |B x|) := fun x ↦ by
    have hcs : ∑ j : Fin N,
        |fderiv ℝ φ x (EuclideanSpace.single j 1)| *
          ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ≤
        √(∑ j : Fin N, (fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2) * A x := by
      have hsq := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin N))
        (fun j ↦ |fderiv ℝ φ x (EuclideanSpace.single j 1)|)
        (fun j ↦ ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖)
      simpa only [sq_abs, A] using hsq
    have hgrad_x : √(∑ j : Fin N, (fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2) ≤ C := by
      rw [norm_gradient_sq_eq_sum_fderiv φ x, Real.sqrt_sq (norm_nonneg _)]
      exact hgrad x
    have hsum_le : ‖∑ j : Fin N,
        Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ≤ C * |A x| := by
      calc ‖∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
              sobolevH2Partial (EuclideanSpace.single j 1) u x‖
          ≤ ∑ j : Fin N, ‖Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
              sobolevH2Partial (EuclideanSpace.single j 1) u x‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, |fderiv ℝ φ x (EuclideanSpace.single j 1)| *
              ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ √(∑ j : Fin N, (fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2) * A x := hcs
        _ ≤ C * |A x| := by
            rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul_of_nonneg_right hgrad_x (Real.sqrt_nonneg _)
    calc ‖F x‖
        = ‖∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
              sobolevH2Partial (EuclideanSpace.single j 1) u x‖ *
            ‖starRingEnd ℂ (sobolevH2Value v x)‖ := norm_mul _ _
      _ = ‖∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
              sobolevH2Partial (EuclideanSpace.single j 1) u x‖ * |B x| := by
            rw [Complex.norm_conj, abs_of_nonneg (norm_nonneg _)]
      _ ≤ (C * |A x|) * |B x| := mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
      _ = C * (|A x| * |B x|) := mul_assoc _ _ _
  have hF_meas : AEStronglyMeasurable F volume :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (Complex.continuous_ofReal.comp (hφ_cont j)).aestronglyMeasurable.mul
        (Lp.stronglyMeasurable
          (sobolevH2Partial (EuclideanSpace.single j (1 : ℝ)) u)).aestronglyMeasurable).mul
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (Lp.stronglyMeasurable (sobolevH2Value v)).aestronglyMeasurable)
  have hint_AB : Integrable (fun x ↦ C * (|A x| * |B x|)) volume :=
    (integrable_abs_mul_of_memLp2 hA_mem hB_mem).const_mul C
  have hint_F : Integrable F volume := hint_AB.mono' hF_meas (.of_forall hpt)
  have hA_sq : ∫ x, A x ^ 2 =
      ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) u‖ ^ 2 := by
    have heq : (fun x ↦ A x ^ 2) = fun x ↦
        ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) u x‖ ^ 2 := by
      ext x; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [heq, integral_finsetSum Finset.univ fun j _ ↦
      (Lp.memLp (sobolevH2Partial (EuclideanSpace.single j 1) u)).integrable_norm_pow two_ne_zero]
    refine Finset.sum_congr rfl fun j _ ↦ Lp.integral_norm_sq_eq_norm_sq _
  have hB_sq : ∫ x, B x ^ 2 = ‖sobolevH2Value v‖ ^ 2 :=
    Lp.integral_norm_sq_eq_norm_sq _
  have hcs_L2 := l2_cauchy_schwarz_real hA_mem hB_mem
  rw [hA_sq, hB_sq, Real.sqrt_sq (norm_nonneg _)] at hcs_L2
  have him_le : |(∫ x, F x).im| ≤ ∫ x, ‖F x‖ :=
    (Complex.abs_im_le_norm _).trans (norm_integral_le_integral_norm _)
  have hint_le : ∫ x, ‖F x‖ ≤ C * ∫ x, |A x| * |B x| := by
    rw [← integral_const_mul]
    exact integral_mono hint_F.norm hint_AB hpt
  calc |virialBilinear N φ u v|
      = 2 * |(∫ x, F x).im| := by
          rw [virialBilinear, abs_mul, abs_neg, abs_of_pos two_pos]
    _ ≤ 2 * ∫ x, ‖F x‖ := mul_le_mul_of_nonneg_left him_le two_pos.le
    _ ≤ 2 * (C * ∫ x, |A x| * |B x|) := mul_le_mul_of_nonneg_left hint_le two_pos.le
    _ ≤ 2 * (C * (√(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) u‖ ^ 2) *
          ‖sobolevH2Value v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs_L2 hC) two_pos.le
    _ = 2 * C * √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) u‖ ^ 2) *
          ‖sobolevH2Value v‖ := by ring

/-- Cauchy–Schwarz upper bound for `virialFunctional N φ u` when `‖∇ φ x‖ ≤ C` uniformly. -/
theorem abs_virialFunctional_le {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ x, ‖∇ φ x‖ ≤ C)
    (u : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
    |virialFunctional N φ u| ≤
      2 * C * √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) u‖ ^ 2) *
        ‖sobolevH2Value u‖ :=
  abs_virialBilinear_le hφ hC hgrad u u

private lemma virialBilinear_sub {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ x, ‖∇ φ x‖ ≤ C)
    (u v : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) :
    |virialFunctional N φ u - virialFunctional N φ v| ≤
      2 * C * √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) (u - v)‖ ^ 2) *
        ‖sobolevH2Value u‖ +
      2 * C * √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) v‖ ^ 2) *
        ‖sobolevH2Value (u - v)‖ := by
  have hφ_cont : ∀ j : Fin N, Continuous (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
    fun j ↦ (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let I_f : H^{2}(EuclideanSpace ℝ (Fin N), ℂ) → H^{2}(EuclideanSpace ℝ (Fin N), ℂ) →
      EuclideanSpace ℝ (Fin N) → ℂ := fun a b x ↦
    (∑ j : Fin N,
      Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
        sobolevH2Partial (EuclideanSpace.single j 1) a x) *
      starRingEnd ℂ (sobolevH2Value b x)
  have hint_I (a b : H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) : Integrable (I_f a b) volume := by
    have hsm : AEStronglyMeasurable (I_f a b) volume :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (Complex.continuous_ofReal.comp (hφ_cont j)).aestronglyMeasurable.mul
          (Lp.stronglyMeasurable
            (sobolevH2Partial (EuclideanSpace.single j (1 : ℝ)) a)).aestronglyMeasurable).mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (Lp.stronglyMeasurable (sobolevH2Value b)).aestronglyMeasurable)
    have hdom : Integrable (fun x ↦
        C * (√(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ ^ 2) *
          ‖sobolevH2Value b x‖)) volume := by
      have hsum_int : Integrable
          (fun x ↦ ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ ^ 2) volume :=
        integrable_finsetSum Finset.univ fun j _ ↦
          (Lp.memLp (sobolevH2Partial (EuclideanSpace.single j 1) a)).integrable_norm_pow
            two_ne_zero
      have hA : MemLp (fun x ↦ √(∑ j : Fin N,
          ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ ^ 2)) 2 volume := by
        have hsq : Integrable (fun x ↦
            (√(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ ^ 2)) ^ 2)
            volume := by
          have heq : (fun x ↦
              (√(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ ^ 2)) ^ 2) =
              fun x ↦ ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ ^ 2 := by
            ext x; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          rw [heq]; exact hsum_int
        exact (memLp_two_iff_integrable_sq
          (Real.continuous_sqrt.comp_aestronglyMeasurable hsum_int.aestronglyMeasurable)).2 hsq
      have hAB := integrable_abs_mul_of_memLp2 hA (Lp.memLp (sobolevH2Value b)).norm
      have heq_ab : (fun x ↦ |√(∑ j : Fin N,
          ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ ^ 2)| *
          |‖sobolevH2Value b x‖|) = fun x ↦
          √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ ^ 2) *
            ‖sobolevH2Value b x‖ := by
        ext x
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)]
      rw [heq_ab] at hAB
      exact hAB.const_mul C
    refine hdom.mono' hsm (.of_forall fun x ↦ ?_)
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin N))
      (fun j ↦ |fderiv ℝ φ x (EuclideanSpace.single j 1)|)
      (fun j ↦ ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖)
    simp_rw [sq_abs] at hcs
    have hgrad_x : √(∑ j : Fin N, (fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2) ≤ C := by
      rw [norm_gradient_sq_eq_sum_fderiv φ x, Real.sqrt_sq (norm_nonneg _)]
      exact hgrad x
    have hnorm : ‖I_f a b x‖ ≤
        (∑ j : Fin N, |fderiv ℝ φ x (EuclideanSpace.single j 1)| *
          ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖) * ‖sobolevH2Value b x‖ := by
      rw [norm_mul, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
              sobolevH2Partial (EuclideanSpace.single j 1) a x‖
          ≤ ∑ j : Fin N, ‖Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
              sobolevH2Partial (EuclideanSpace.single j 1) a x‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, |fderiv ℝ φ x (EuclideanSpace.single j 1)| *
              ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖I_f a b x‖
        ≤ (√(∑ j : Fin N, (fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2) *
            √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ ^ 2)) *
            ‖sobolevH2Value b x‖ := hnorm.trans (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))
      _ ≤ (C * √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ ^ 2)) *
            ‖sobolevH2Value b x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgrad_x (Real.sqrt_nonneg _))
            (norm_nonneg _)
      _ = C * (√(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) a x‖ ^ 2) *
            ‖sobolevH2Value b x‖) := mul_assoc _ _ _
  have hae_sub : (fun x ↦ I_f u u x - I_f v v x) =ᵐ[volume]
      fun x ↦ I_f (u - v) u x + I_f v (u - v) x := by
    have hval_sub : (sobolevH2Value (u - v) : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
        fun x ↦ sobolevH2Value u x - sobolevH2Value v x := by
      rw [map_sub]; exact Lp.coeFn_sub (sobolevH2Value u) (sobolevH2Value v)
    have hpart_sub : ∀ j : Fin N,
        (sobolevH2Partial (EuclideanSpace.single j 1) (u - v) :
            EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
          fun x ↦ sobolevH2Partial (EuclideanSpace.single j 1) u x -
            sobolevH2Partial (EuclideanSpace.single j 1) v x := fun j ↦ by
      rw [map_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [hval_sub, ae_all_iff.2 hpart_sub] with x hvx hpx
    simp only [I_f]
    have hs1 : ∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
        sobolevH2Partial (EuclideanSpace.single j 1) (u - v) x =
        ∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          sobolevH2Partial (EuclideanSpace.single j 1) u x -
        ∑ j : Fin N, Complex.ofReal (fderiv ℝ φ x (EuclideanSpace.single j 1)) *
          sobolevH2Partial (EuclideanSpace.single j 1) v x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hpx j, mul_sub]
    rw [hs1, hvx, map_sub]
    ring
  have hsplit : virialFunctional N φ u - virialFunctional N φ v =
      virialBilinear N φ (u - v) u + virialBilinear N φ v (u - v) := by
    have hi : (∫ x, I_f u u x) - (∫ x, I_f v v x) =
        (∫ x, I_f (u - v) u x) + (∫ x, I_f v (u - v) x) := by
      rw [← integral_sub (hint_I u u) (hint_I v v), ← integral_add (hint_I (u - v) u)
        (hint_I v (u - v))]
      exact integral_congr_ae hae_sub
    have him := congrArg Complex.im hi
    simp only [Complex.sub_im, Complex.add_im] at him
    simp only [virialFunctional_def, virialBilinear]
    change -2 * (∫ x, I_f u u x).im - -2 * (∫ x, I_f v v x).im =
      -2 * (∫ x, I_f (u - v) u x).im + -2 * (∫ x, I_f v (u - v) x).im
    linarith
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_virialBilinear_le hφ hC hgrad (u - v) u)
    (abs_virialBilinear_le hφ hC hgrad v (u - v)))

private lemma exists_bound_of_continuous_compactSupport {α E_out : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E_out] {f : α → E_out} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : α, ‖f x‖ ≤ C := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨B, hB⟩ := (hsupp.isCompact).bddAbove_image (hf.norm.continuousOn)
    refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x ∉ tsupport f := by rw [hne]; exact Set.notMem_empty x
    rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]

/-- Continuity of `virialFunctional N φ` on `H^{2}(EuclideanSpace ℝ (Fin N), ℂ)` when `φ` is `C¹`
and `∇ φ` has compact support. -/
theorem continuous_virialFunctional {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport (∇ φ)) :
    Continuous (virialFunctional N φ) := by
  have hgrad_cont : Continuous (∇ φ) := by
    have heq : ∇ φ = fun x ↦ (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ φ x) := rfl
    rw [heq]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_continuous_compactSupport hgrad_cont hsupp
  rw [continuous_iff_continuousAt]
  intro v
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K_grad : ℝ := ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j (1 : ℝ))‖
  have hK_nn : 0 ≤ K_grad := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h_part_le : ∀ w : H^{2}(EuclideanSpace ℝ (Fin N), ℂ),
      √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j (1 : ℝ)) w‖ ^ 2) ≤
        K_grad * ‖w‖ := fun w ↦ by
    have h1 : ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j (1 : ℝ)) w‖ ^ 2 ≤
        (∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j (1 : ℝ)) w‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)
    have h2 : ∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j (1 : ℝ)) w‖ ≤
        K_grad * ‖w‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦
        ContinuousLinearMap.le_opNorm (sobolevH2Partial (EuclideanSpace.single j (1 : ℝ))) w
    exact (Real.sqrt_le_sqrt h1).trans
      ((Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans_le h2)
  let M_v : ℝ := 2 * C * (K_grad * (‖v‖ + 1) +
    √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) v‖ ^ 2)) + 1
  have hM_pos : 0 < M_v := by positivity
  refine ⟨min 1 (ε / M_v), lt_min one_pos (div_pos hε hM_pos), fun {u} hu ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hu
  have hu1 : ‖u - v‖ < 1 := hu.trans_le (min_le_left _ _)
  have huM : ‖u - v‖ < ε / M_v := hu.trans_le (min_le_right _ _)
  have hu_le : ‖sobolevH2Value u‖ ≤ ‖v‖ + 1 := by
    calc ‖sobolevH2Value u‖ ≤ ‖u‖ := norm_sobolevH2Value_le u
      _ = ‖v + (u - v)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + 1 := by linarith
  have hval_uv : ‖sobolevH2Value (u - v)‖ ≤ ‖u - v‖ := norm_sobolevH2Value_le (u - v)
  have hsub := virialBilinear_sub hφ hC0 hC u v
  have hbound : |virialFunctional N φ u - virialFunctional N φ v| ≤ M_v * ‖u - v‖ := by
    have h1 : 2 * C * √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) (u - v)‖ ^ 2) *
        ‖sobolevH2Value u‖ ≤ 2 * C * (K_grad * (‖v‖ + 1)) * ‖u - v‖ := by
      calc 2 * C * √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) (u - v)‖ ^ 2) *
            ‖sobolevH2Value u‖
          ≤ 2 * C * (K_grad * ‖u - v‖) * (‖v‖ + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (h_part_le (u - v)) (by positivity))
              hu_le (norm_nonneg _) (by positivity)
        _ = 2 * C * (K_grad * (‖v‖ + 1)) * ‖u - v‖ := by ring
    have h2 : 2 * C * √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) v‖ ^ 2) *
        ‖sobolevH2Value (u - v)‖ ≤
        2 * C * √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) v‖ ^ 2) * ‖u - v‖ :=
      mul_le_mul_of_nonneg_left hval_uv (by positivity)
    calc |virialFunctional N φ u - virialFunctional N φ v|
        ≤ 2 * C * (K_grad * (‖v‖ + 1)) * ‖u - v‖ +
            2 * C * √(∑ j : Fin N, ‖sobolevH2Partial (EuclideanSpace.single j 1) v‖ ^ 2) *
              ‖u - v‖ := hsub.trans (add_le_add h1 h2)
      _ ≤ M_v * ‖u - v‖ := by
          dsimp only [M_v]
          nlinarith [norm_nonneg (u - v)]
  calc |virialFunctional N φ u - virialFunctional N φ v|
      ≤ M_v * ‖u - v‖ := hbound
    _ < M_v * (ε / M_v) := mul_lt_mul_of_pos_left huM hM_pos
    _ = ε := mul_div_cancel₀ _ hM_pos.ne'

end VirialFunctionalSection


end BiharmonicSchrodinger
