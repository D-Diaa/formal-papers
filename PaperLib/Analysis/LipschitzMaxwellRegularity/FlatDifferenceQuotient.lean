module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.HalfSpaceKernel
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import TauCeti.Analysis.PDE.EnergyForm.DifferenceQuotient
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Localized Nirenberg Difference Quotients Across a Flat Interface

This module develops the localized difference-quotient machinery for divergence-form elliptic
equations in $\mathbb{R}^3$ with piecewise-Lipschitz coefficients jumping across $\{x_2 = 0\}$ and
an $H^1(\mathbb{R}^3_+)$ half-space boundary lift $(G, DG)$:

1. **Weak Equation Extension**: extends the distributional flat-interface equation from
   $\mathcal{D}(B, \mathbb{R})$ to all test functions in $H^1_0(B)$.
2. **Tangential Discrete IBP**: bounds the boundary-lift pairing against backward tangential
   difference quotients of localized $H^1(\mathbb{R}^3)$ test functions using only tangential
   shifts of $G$ in $L^2(\mathbb{R}^3_+)$.
3. **Localized Nirenberg Difference-Quotient Bound**: tests against
   $D^{-t}_w (\eta^2 D^t_w (\zeta u))$ with $\zeta \equiv 1$ on $\overline{B}(0, 2\delta) +
   \mathrm{supp}\,\eta \Subset B$ and deduces quantitative weak directional derivatives of
   $\nabla u$ on $B'$.

## Main declarations

* `MeasureTheory.lowerHalf3`: open lower half-space $\{x \in \mathbb{R}^3 : x_2 < 0\}$.
* `MeasureTheory.abs_integral_G_mul_grad_dq_le`: discrete IBP estimate for the lifted jump term.
* `MeasureTheory.exists_localized_dq_deriv_bound`: unified Nirenberg difference-quotient estimate.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

namespace MeasureTheory

/-- Open lower half-space $\{x \in \mathbb{R}^3 : x_2 < 0\}$ as an `Opens Euclid3`. -/
def lowerHalf3 : Opens Euclid3 :=
  ⟨{x : Euclid3 | x 2 < 0},
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const⟩

/-- Membership characterization for `lowerHalf3`. -/
@[grind =] theorem mem_lowerHalf3 {x : Euclid3} :
    x ∈ (lowerHalf3 : Set Euclid3) ↔ x 2 < 0 := by rfl

private abbrev coordProj3 (i : Fin 3) : Euclid3 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

/-! ### Elementary algebraic and measure helpers -/

private lemma quadratic_le_linear_of_sq_le {lam C₁ C₂ E X : ℝ}
    (hlam : 0 < lam) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hE : 0 ≤ E)
    (hle : lam * X ^ 2 ≤ C₁ * E * X + C₂ * E ^ 2) :
    X ≤ (C₁ / lam + C₂ / lam + 1) * E := by
  by_contra hgt
  push Not at hgt
  rcases eq_or_lt_of_le hE with rfl | hEpos
  · simp only [zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hle hgt
    have : 0 < lam * X ^ 2 := mul_pos hlam (sq_pos_of_pos hgt)
    linarith
  · have h1 : (C₂ / lam + 1) * E < X - (C₁ / lam) * E := by linarith
    have h2 : (C₂ / lam + 1) * E < X := by
      have : 0 ≤ (C₁ / lam) * E := by positivity
      linarith
    have hpos1 : 0 < (C₂ / lam + 1) * E := by positivity
    have hprod : ((C₂ / lam + 1) * E) ^ 2 < X * (X - (C₁ / lam) * E) := by
      rw [sq]
      exact mul_lt_mul'' h2 h1 hpos1.le hpos1.le
    have hmul : lam * ((C₂ / lam + 1) * E) ^ 2 < lam * (X * (X - (C₁ / lam) * E)) :=
      mul_lt_mul_of_pos_left hprod hlam
    have hsimp1 : lam * (X * (X - (C₁ / lam) * E)) = lam * X ^ 2 - C₁ * E * X := by
      field_simp [hlam.ne']
    have hsimp2 : C₂ * E ^ 2 ≤ lam * ((C₂ / lam + 1) * E) ^ 2 := by
      have hsq : C₂ / lam ≤ (C₂ / lam + 1) ^ 2 := by nlinarith [div_nonneg hC₂ hlam.le]
      have h3 := mul_le_mul_of_nonneg_right hsq (sq_nonneg E)
      have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
      have h5 : lam * (C₂ / lam * E ^ 2) = C₂ * E ^ 2 := by field_simp [hlam.ne']
      have h6 : lam * ((C₂ / lam + 1) ^ 2 * E ^ 2) = lam * ((C₂ / lam + 1) * E) ^ 2 := by ring
      linarith
    linarith

/-- The coordinate hyperplane $\{x \in \mathbb{R}^3 : x_2 = 0\}$ has zero Lebesgue measure. -/
theorem volume_hyperplane_two_eq_zero :
    volume ({x : Euclid3 | x 2 = 0} : Set Euclid3) = 0 := by
  let S : Submodule ℝ Euclid3 := LinearMap.ker (coordProj3 2).toLinearMap
  have hS_eq : (S : Set Euclid3) = {x : Euclid3 | x 2 = 0} := by
    ext x; simp [S, coordProj3]
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ S := by rw [htop]; trivial
    have : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 0 := hmem
    simp at this
  rw [← hS_eq]
  exact Measure.addHaar_submodule volume S hS_ne

private lemma abs_integral_mul_le_eLpNorm_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h1 : |∫ x, f x * g x ∂μ| = |⟪hf.toLp f, hg.toLp g⟫_ℝ| := by
    congr 1
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  rw [h1]
  refine (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)).trans_eq ?_
  rw [Lp.norm_toLp, Lp.norm_toLp]

/-- Pointwise a.e. scalar domination $|f| \le c |g|$ implies the corresponding $L^2$ norm bound. -/
theorem norm_mul_le_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hpt : ∀ᵐ x ∂μ, |f x| ≤ c * |g x|) :
    (eLpNorm f 2 μ).toReal ≤ c * (eLpNorm g 2 μ).toReal := by
  have hle : eLpNorm f 2 μ ≤ ENNReal.ofReal c * eLpNorm g 2 μ := by
    calc eLpNorm f 2 μ ≤ eLpNorm (c • g) 2 μ :=
          eLpNorm_mono_ae hf.aestronglyMeasurable
            (hpt.mono fun x hx ↦ by
              simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg hc] using hx)
      _ = ENNReal.ofReal c * eLpNorm g 2 μ := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc]
  calc (eLpNorm f 2 μ).toReal ≤ (ENNReal.ofReal c * eLpNorm g 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) hle
    _ = c * (eLpNorm g 2 μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

/-- Real-valued triangle inequality for $L^2$ seminorms. -/
theorem eLpNorm_toReal_add_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f + g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  calc (eLpNorm (f + g) 2 μ).toReal ≤ (eLpNorm f 2 μ + eLpNorm g 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
          (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    _ = (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal :=
        ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top

private lemma eLpNorm_restrict_top_eq {E : Type*} [NormedAddCommGroup E] (f : Euclid3 → E) :
    eLpNorm f 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) = eLpNorm f 2 volume := by
  simp only [Opens.coe_top, Measure.restrict_univ]

/-! ### Extension of the flat-interface weak equation to $H^1_0(B)$ -/

private lemma energyFormH1_eq_transmission_of_forall_testFunction
    {B : Opens Euclid3} {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (ha : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict B))
    {u : TauCeti.W1p volume B 2} {F : Euclid3 → ℝ} (hF : MemLp F 2 (volume.restrict B))
    {G : Euclid3 → ℝ} {DG : Euclid3 → Euclid3}
    (hG : MemLp G 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)))
    (hDG : MemLp DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)))
    (hu : ∀ φ : 𝓓(B, ℝ),
      TauCeti.PDE.energyFormH1 a 0 0 u (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
        (∫ x in (B : Set Euclid3), F x * φ x) -
        ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          (DG x 2 * φ x + G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1)))
    (v : TauCeti.W1p0 volume B 2) :
    TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p volume B 2) =
      (∫ x in (B : Set Euclid3), F x * TauCeti.W1p.value (v : TauCeti.W1p volume B 2) x) -
      ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
        (DG x 2 * TauCeti.W1p.value (v : TauCeti.W1p volume B 2) x +
          G x * (TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2) x 2)) := by
  have hUm : MeasurableSet (ifUpprHlf3 : Set Euclid3) := ifUpprHlf3.isOpen.measurableSet
  let dg2 : Euclid3 → ℝ := (ifUpprHlf3 : Set Euclid3).indicator (fun x ↦ DG x 2)
  let ge2 : Euclid3 → Euclid3 :=
    (ifUpprHlf3 : Set Euclid3).indicator (fun x ↦ G x • EuclideanSpace.single 2 1)
  have hdg2 : MemLp dg2 2 (volume.restrict B) := by
    have h1 : MemLp (fun x ↦ DG x 2) 2
        (volume.restrict ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3))) :=
      ((coordProj3 2).comp_memLp' hDG).mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)
    rw [memLp_indicator_iff_restrict hUm.nullMeasurableSet, Measure.restrict_restrict hUm,
      inter_comm]
    exact h1
  have hge2 : MemLp ge2 2 (volume.restrict B) := by
    let e2Map : ℝ →L[ℝ] Euclid3 :=
      ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have h1 : MemLp (fun x ↦ G x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2
        (volume.restrict ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3))) :=
      (e2Map.comp_memLp' hG).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    rw [memLp_indicator_iff_restrict hUm.nullMeasurableSet, Measure.restrict_restrict hUm,
      inter_comm]
    exact h1
  let ℓ : TauCeti.W1p volume B 2 →L[ℝ] ℝ :=
    ((innerSL ℝ (hF.toLp F)).comp TauCeti.W1p.valueL) -
    ((innerSL ℝ (hdg2.toLp dg2)).comp TauCeti.W1p.valueL) -
    ((innerSL ℝ (hge2.toLp ge2)).comp TauCeti.W1p.gradientL)
  have hℓ_apply (w : TauCeti.W1p volume B 2) :
      ℓ w = (∫ x in (B : Set Euclid3), F x * TauCeti.W1p.value w x) -
        ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          (DG x 2 * TauCeti.W1p.value w x + G x * (TauCeti.W1p.gradient w x 2)) := by
    simp only [ℓ, sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply]
    have h1 : ⟪hF.toLp F, TauCeti.W1p.value w⟫_ℝ =
        ∫ x in (B : Set Euclid3), F x * TauCeti.W1p.value w x := by
      rw [L2.inner_def]
      refine integral_congr_ae (hF.coeFn_toLp.mono fun x hx ↦ ?_)
      simp [hx, RCLike.inner_apply, mul_comm]
    have h2 : ⟪hdg2.toLp dg2, TauCeti.W1p.value w⟫_ℝ =
        ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          DG x 2 * TauCeti.W1p.value w x := by
      rw [L2.inner_def]
      calc ∫ a in (B : Set Euclid3), ⟪hdg2.toLp dg2 a, TauCeti.W1p.value w a⟫_ℝ
          = ∫ x in (B : Set Euclid3),
              (ifUpprHlf3 : Set Euclid3).indicator (fun x ↦ DG x 2 * TauCeti.W1p.value w x) x := by
            refine integral_congr_ae (hdg2.coeFn_toLp.mono fun x hx ↦ ?_)
            dsimp only
            rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
            by_cases hxU : x ∈ (ifUpprHlf3 : Set Euclid3) <;> simp [dg2, hxU]
        _ = ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
              DG x 2 * TauCeti.W1p.value w x := by
            rw [integral_indicator hUm, Measure.restrict_restrict hUm, inter_comm]
    have h3 : ⟪hge2.toLp ge2, TauCeti.W1p.gradient w⟫_ℝ =
        ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          G x * (TauCeti.W1p.gradient w x 2) := by
      rw [L2.inner_def]
      calc ∫ a in (B : Set Euclid3), ⟪hge2.toLp ge2 a, TauCeti.W1p.gradient w a⟫_ℝ
          = ∫ x in (B : Set Euclid3),
              (ifUpprHlf3 : Set Euclid3).indicator
                (fun x ↦ G x * (TauCeti.W1p.gradient w x 2)) x := by
            refine integral_congr_ae (hge2.coeFn_toLp.mono fun x hx ↦ ?_)
            dsimp only
            rw [hx]
            by_cases hxU : x ∈ (ifUpprHlf3 : Set Euclid3)
            · simp [ge2, hxU, inner_smul_left, EuclideanSpace.inner_single_left]
            · simp [ge2, hxU]
        _ = ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
              G x * (TauCeti.W1p.gradient w x 2) := by
            rw [integral_indicator hUm, Measure.restrict_restrict hUm, inter_comm]
    have hint1 : IntegrableOn (fun x ↦ DG x 2 * TauCeti.W1p.value w x)
        ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)) volume := by
      have hdg_int : MemLp (fun x ↦ DG x 2) 2
          (volume.restrict ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3))) :=
        ((coordProj3 2).comp_memLp' hDG).mono_measure
          (Measure.restrict_mono inter_subset_right le_rfl)
      have hv_int : MemLp (TauCeti.W1p.value w : Euclid3 → ℝ) 2
          (volume.restrict ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3))) :=
        (Lp.memLp (TauCeti.W1p.value w)).mono_measure
          (Measure.restrict_mono inter_subset_left le_rfl)
      exact hdg_int.integrable_mul hv_int
    have hint2 : IntegrableOn (fun x ↦ G x * (TauCeti.W1p.gradient w x 2))
        ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)) volume := by
      have hg_int : MemLp G 2
          (volume.restrict ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3))) :=
        hG.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
      have hgv_int : MemLp (fun x ↦ TauCeti.W1p.gradient w x 2) 2
          (volume.restrict ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3))) :=
        ((coordProj3 2).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient w))).mono_measure
          (Measure.restrict_mono inter_subset_left le_rfl)
      exact hg_int.integrable_mul hgv_int
    rw [h1, h2, h3, integral_add hint1 hint2]
    ring
  have hmain := TauCeti.PDE.energyFormH1_restrictL_eq_of_forall_testFunction
    (mu := volume) (Omega := B) (B := B) le_rfl ha (u := u) ℓ (by
      intro φ ψ hψ
      have hψ_eq : ψ = φ := by ext x; exact congrFun hψ x
      rw [hψ_eq, hu φ, hℓ_apply]
      have hA : ∫ x in (B : Set Euclid3), F x * φ x =
          ∫ x in (B : Set Euclid3),
            F x * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) x := by
        refine integral_congr_ae
          ((TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono fun x hx ↦ ?_)
        dsimp only; rw [hx]
      have hB : ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
            (DG x 2 * φ x + G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1)) =
          ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
            (DG x 2 * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) x +
              G x * (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) x 2)) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
            (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ),
          ae_restrict_of_ae_restrict_of_subset inter_subset_left
            (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ)]
          with x hval hgrad
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hval, hgrad]
        have hcoord : (∇ (φ : Euclid3 → ℝ) x) 2 =
            fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1) := by
          have h1 : ⟪∇ (φ : Euclid3 → ℝ) x, EuclideanSpace.single 2 1⟫_ℝ =
              fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1) := inner_gradient_left
          simpa only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
            star_trivial] using h1
        rw [hcoord]
      rw [hA, hB]) v
  rw [TauCeti.W1p.restrictL_self, hℓ_apply] at hmain
  exact hmain

/-! ### Tangential discrete integration by parts for the boundary lift -/

/-- Discrete tangential integration by parts transferring the backward difference quotient off
$\partial_2 \psi$ onto the half-space lift $G \in H^1(\mathbb{R}^3_+)$. -/
theorem abs_integral_G_mul_grad_dq_le
    {B : Opens Euclid3} {Kη : Set Euclid3} (hKη_cl : IsClosed Kη)
    {δ : ℝ} (hδ : 0 < δ) (hK₁_sub : closedBall (0 : Euclid3) (2 * δ) + Kη ⊆ B)
    {G : Euclid3 → ℝ} {DG : Euclid3 → Euclid3}
    (hG : MemLp G 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)))
    (hDG : MemLp DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)))
    (k : Fin 2)
    (hG_shift : ∀ h : ℝ,
      eLpNorm (fun x : Euclid3 ↦ G (x + h • EuclideanSpace.single k.castSucc 1) - G x) 2
        (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      ENNReal.ofReal |h| * eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)))
    {t : ℝ} (ht0 : t ≠ 0) (htδ : |t| ≤ δ)
    (ψ : TauCeti.W1p volume ⊤ 2)
    (hψ_supp : ∀ᵐ x ∂volume, x ∉ Kη → TauCeti.W1p.value ψ x = 0) :
    |∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
        G x * (TauCeti.W1p.gradient (TauCeti.W1p.differenceQuotient le_rfl
          (EuclideanSpace.single k.castSucc 1) (-t) (mapsTo_univ _ _) ψ) x 2)| ≤
      (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal *
        ‖TauCeti.W1p.gradient ψ‖ := by
  let w : Euclid3 := EuclideanSpace.single k.castSucc 1
  have hw2 : w 2 = 0 := by
    fin_cases k <;> simp [w]
  have hw_norm : ‖w‖ = 1 := by simp [w, PiLp.norm_single]
  let v := TauCeti.W1p.differenceQuotient le_rfl w (-t) (mapsTo_univ _ _) ψ
  have hv_grad_ae : TauCeti.W1p.gradient v =ᵐ[volume]
      fun x ↦ (-t)⁻¹ • (TauCeti.W1p.gradient ψ (x + (-t) • w) - TauCeti.W1p.gradient ψ x) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      TauCeti.W1p.gradient_differenceQuotient_ae le_rfl w (-t) (mapsTo_univ _ _) ψ
  have hψ_grad_supp : ∀ᵐ x ∂volume, x ∉ Kη → TauCeti.W1p.gradient ψ x = 0 := by
    have h := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed (Omega := ⊤)
      (u := ψ) hKη_cl (by simpa only [Opens.coe_top, Measure.restrict_univ] using hψ_supp)
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  have hv_grad_supp : ∀ᵐ x ∂volume, x ∉ (B : Set Euclid3) → TauCeti.W1p.gradient v x = 0 := by
    have hq : Tendsto (· + (-t) • w) (ae volume) (ae volume) :=
      (measurePreserving_add_right volume ((-t) • w)).quasiMeasurePreserving.tendsto_ae
    filter_upwards [hv_grad_ae, hψ_grad_supp, hq.eventually hψ_grad_supp] with x hgv h1 h2 hxB
    have hnot1 : x ∉ Kη := fun hxK ↦ hxB (hK₁_sub ⟨0, mem_closedBall_self (by positivity), x,
      hxK, zero_add x⟩)
    have hnot2 : x + (-t) • w ∉ Kη := fun hxK ↦ by
      apply hxB
      refine hK₁_sub ⟨t • w, ?_, x + (-t) • w, hxK, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hw_norm, mul_one]
        linarith
      · dsimp only; rw [neg_smul, add_comm x, ← add_assoc, add_neg_cancel, zero_add]
    rw [hgv, h1 hnot1, h2 hnot2, sub_self, smul_zero]
  have hUm : MeasurableSet (ifUpprHlf3 : Set Euclid3) := ifUpprHlf3.isOpen.measurableSet
  have hBm : MeasurableSet (B : Set Euclid3) := B.isOpen.measurableSet
  have hcut : ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
        G x * (TauCeti.W1p.gradient v x 2) =
      ∫ x in (ifUpprHlf3 : Set Euclid3), G x * (TauCeti.W1p.gradient v x 2) := by
    calc ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          G x * (TauCeti.W1p.gradient v x 2)
        = ∫ x in (ifUpprHlf3 : Set Euclid3),
            (B : Set Euclid3).indicator (fun x ↦ G x * (TauCeti.W1p.gradient v x 2)) x := by
          rw [integral_indicator hBm, Measure.restrict_restrict hBm]
      _ = ∫ x in (ifUpprHlf3 : Set Euclid3), G x * (TauCeti.W1p.gradient v x 2) := by
          refine integral_congr_ae (ae_restrict_of_ae (hv_grad_supp.mono fun x hx ↦ ?_))
          dsimp only
          by_cases hxB : x ∈ (B : Set Euclid3)
          · rw [indicator_of_mem hxB]
          · rw [indicator_of_notMem hxB, hx hxB]; simp
  rw [hcut]
  have hmp : MeasurePreserving (fun y : Euclid3 ↦ y + t • w)
      (volume.restrict (ifUpprHlf3 : Set Euclid3))
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) := by
    have hpre : (fun y : Euclid3 ↦ y + t • w) ⁻¹' (ifUpprHlf3 : Set Euclid3) =
        (ifUpprHlf3 : Set Euclid3) := by
      ext y; simp only [mem_preimage, mem_ifUpprHlf3, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, hw2, mul_zero, add_zero]
    simpa only [hpre] using (measurePreserving_add_right volume (t • w)).restrict_preimage hUm
  have hgψ2 : MemLp (fun x ↦ TauCeti.W1p.gradient ψ x 2) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) :=
    ((coordProj3 2).comp_memLp'
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.memLp (TauCeti.W1p.gradient ψ))).mono_measure Measure.restrict_le_self
  have hG_shift_mem : MemLp (fun x ↦ G (x + t • w)) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) :=
    hG.comp_measurePreserving hmp
  have hgψ2_shift : MemLp (fun x ↦ TauCeti.W1p.gradient ψ (x + (-t) • w) 2) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) := by
    have hmp' : MeasurePreserving (fun y : Euclid3 ↦ y + (-t) • w)
        (volume.restrict (ifUpprHlf3 : Set Euclid3))
        (volume.restrict (ifUpprHlf3 : Set Euclid3)) := by
      have hpre : (fun y : Euclid3 ↦ y + (-t) • w) ⁻¹' (ifUpprHlf3 : Set Euclid3) =
          (ifUpprHlf3 : Set Euclid3) := by
        ext y; simp only [mem_preimage, mem_ifUpprHlf3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, hw2, mul_zero, add_zero]
      simpa only [hpre] using (measurePreserving_add_right volume ((-t) • w)).restrict_preimage hUm
    exact hgψ2.comp_measurePreserving hmp'
  have hintA : Integrable (fun x ↦ G x * TauCeti.W1p.gradient ψ (x + (-t) • w) 2)
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) := hG.integrable_mul hgψ2_shift
  have hintB : Integrable (fun x ↦ G x * TauCeti.W1p.gradient ψ x 2)
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) := hG.integrable_mul hgψ2
  have hintA' : Integrable (fun y ↦ G (y + t • w) * TauCeti.W1p.gradient ψ y 2)
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) := hG_shift_mem.integrable_mul hgψ2
  have hshift_eq : ∫ x in (ifUpprHlf3 : Set Euclid3),
        G x * TauCeti.W1p.gradient ψ (x + (-t) • w) 2 =
      ∫ y in (ifUpprHlf3 : Set Euclid3),
        G (y + t • w) * TauCeti.W1p.gradient ψ y 2 := by
    have h1 := hmp.integral_comp (Homeomorph.addRight (t • w)).measurableEmbedding
      (fun x ↦ G x * TauCeti.W1p.gradient ψ (x + (-t) • w) 2)
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have : y + t • w + (-t) • w = y := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    rw [this]
  have heq : ∫ x in (ifUpprHlf3 : Set Euclid3), G x * (TauCeti.W1p.gradient v x 2) =
      (-t)⁻¹ * ∫ y in (ifUpprHlf3 : Set Euclid3),
        (G (y + t • w) - G y) * TauCeti.W1p.gradient ψ y 2 := by
    calc ∫ x in (ifUpprHlf3 : Set Euclid3), G x * (TauCeti.W1p.gradient v x 2)
        = ∫ x in (ifUpprHlf3 : Set Euclid3),
            (-t)⁻¹ * (G x * TauCeti.W1p.gradient ψ (x + (-t) • w) 2 -
              G x * TauCeti.W1p.gradient ψ x 2) := by
          refine integral_congr_ae (ae_restrict_of_ae (hv_grad_ae.mono fun x hx ↦ ?_))
          dsimp only
          rw [hx, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      _ = (-t)⁻¹ * ((∫ x in (ifUpprHlf3 : Set Euclid3),
              G x * TauCeti.W1p.gradient ψ (x + (-t) • w) 2) -
            (∫ x in (ifUpprHlf3 : Set Euclid3), G x * TauCeti.W1p.gradient ψ x 2)) := by
          rw [integral_const_mul, integral_sub hintA hintB]
      _ = (-t)⁻¹ * ((∫ y in (ifUpprHlf3 : Set Euclid3),
              G (y + t • w) * TauCeti.W1p.gradient ψ y 2) -
            (∫ y in (ifUpprHlf3 : Set Euclid3), G y * TauCeti.W1p.gradient ψ y 2)) := by
          rw [hshift_eq]
      _ = (-t)⁻¹ * ∫ y in (ifUpprHlf3 : Set Euclid3),
            (G (y + t • w) - G y) * TauCeti.W1p.gradient ψ y 2 := by
          rw [← integral_sub hintA' hintB]
          congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [heq, abs_mul, abs_inv, abs_neg]
  have hCS := abs_integral_mul_le_eLpNorm_mul (hG_shift_mem.sub hG) hgψ2
  have hG_bd : (eLpNorm (fun x ↦ G (x + t • w) - G x) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal ≤
      |t| * (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal := by
    calc (eLpNorm (fun x ↦ G (x + t • w) - G x) 2
            (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal
        ≤ (ENNReal.ofReal |t| * eLpNorm DG 2
            (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDG.eLpNorm_ne_top)
            (hG_shift t)
      _ = |t| * (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg t)]
  have hgψ2_le : (eLpNorm (fun x ↦ TauCeti.W1p.gradient ψ x 2) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal ≤ ‖TauCeti.W1p.gradient ψ‖ := by
    have htop_ne : eLpNorm (TauCeti.W1p.gradient ψ : Euclid3 → Euclid3) 2 volume ≠ ⊤ := by
      simpa only [eLpNorm_restrict_top_eq] using Lp.eLpNorm_ne_top (TauCeti.W1p.gradient ψ)
    rw [Lp.norm_def, eLpNorm_restrict_top_eq]
    refine ENNReal.toReal_mono htop_ne ?_
    calc eLpNorm (fun x ↦ TauCeti.W1p.gradient ψ x 2) 2
            (volume.restrict (ifUpprHlf3 : Set Euclid3))
        ≤ eLpNorm (fun x ↦ TauCeti.W1p.gradient ψ x 2) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (TauCeti.W1p.gradient ψ : Euclid3 → Euclid3) 2 volume :=
          eLpNorm_mono ((coordProj3 2).continuous.comp_aestronglyMeasurable
            (by simpa only [Opens.coe_top, Measure.restrict_univ] using
              Lp.aestronglyMeasurable (TauCeti.W1p.gradient ψ)))
            fun x ↦ PiLp.norm_apply_le (TauCeti.W1p.gradient ψ x) 2
  have hprod : |∫ y in (ifUpprHlf3 : Set Euclid3),
      (G (y + t • w) - G y) * TauCeti.W1p.gradient ψ y 2| ≤
      |t| * (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal *
        ‖TauCeti.W1p.gradient ψ‖ := by
    calc |∫ y in (ifUpprHlf3 : Set Euclid3),
            (G (y + t • w) - G y) * TauCeti.W1p.gradient ψ y 2|
        ≤ (eLpNorm (fun x ↦ G (x + t • w) - G x) 2
            (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal *
          (eLpNorm (fun x ↦ TauCeti.W1p.gradient ψ x 2) 2
            (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal := hCS
      _ ≤ (|t| * (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal) *
            ‖TauCeti.W1p.gradient ψ‖ :=
          mul_le_mul hG_bd hgψ2_le ENNReal.toReal_nonneg (by positivity)
  calc |t|⁻¹ * |∫ y in (ifUpprHlf3 : Set Euclid3),
          (G (y + t • w) - G y) * TauCeti.W1p.gradient ψ y 2|
      ≤ |t|⁻¹ * (|t| * (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal *
          ‖TauCeti.W1p.gradient ψ‖) :=
        mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (abs_nonneg t))
    _ = (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal *
          ‖TauCeti.W1p.gradient ψ‖ := by
        have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht0
        field_simp [ht_abs]

/-! ### Localized Nirenberg difference-quotient bound -/

private lemma dq_coercivity_lower_bound
    {aExt_t : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam Mη U₀ : ℝ}
    (haExt_t_ell : TauCeti.PDE.UniformlyEllipticOn univ aExt_t lam Lam)
    (haExt_t_meas : AEStronglyMeasurable aExt_t volume)
    (hcoeff_t : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (aExt_t x) 0 0) ⊤
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
    {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η) (hgradηM : ∀ x, ‖∇ η x‖ ≤ Mη)
    {d ψ : TauCeti.W1p volume ⊤ 2}
    (hψ_grad_ae : ∀ᵐ x ∂volume, TauCeti.W1p.gradient ψ x =
      (η x) ^ 2 • TauCeti.W1p.gradient d x +
        (2 * η x * TauCeti.W1p.value d x) • ∇ η x)
    (hηd_mem : MemLp (fun x ↦ η x • TauCeti.W1p.gradient d x) 2 volume)
    (hd_val_le : ‖TauCeti.W1p.value d‖ ≤ U₀) :
    let X : ℝ := (eLpNorm (fun x ↦ η x • TauCeti.W1p.gradient d x) 2 volume).toReal
    lam * X ^ 2 ≤ TauCeti.PDE.energyFormH1 aExt_t 0 0 d ψ + 2 * Lam * Mη * U₀ * X := by
  intro X
  have hLam_nn : 0 ≤ Lam := haExt_t_ell.upper_nonneg
  have hMη : 0 ≤ Mη := (norm_nonneg (∇ η 0)).trans (hgradηM 0)
  have hX_sq : ∫ x, ‖η x • TauCeti.W1p.gradient d x‖ ^ 2 = X ^ 2 := by
    let fL2 : Lp Euclid3 2 volume := hηd_mem.toLp _
    have h1 : ∫ x, ‖fL2 x‖ ^ 2 = ‖fL2‖ ^ 2 := by
      have hin := L2.inner_def (𝕜 := ℝ) fL2 fL2
      rw [real_inner_self_eq_norm_sq] at hin
      simpa only [real_inner_self_eq_norm_sq] using hin.symm
    have h2 : ‖fL2‖ = X := by
      simpa only [fL2, X] using Lp.norm_toLp (f := fun x ↦ η x • TauCeti.W1p.gradient d x) hηd_mem
    rw [← h2, ← h1]
    exact integral_congr_ae (hηd_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hd_v : MemLp (TauCeti.W1p.value d : Euclid3 → ℝ) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.value d)
  have hint_lhs : Integrable (fun x ↦ TauCeti.PDE.matrixBilinearForm (aExt_t x)
      (TauCeti.W1p.gradient ψ x) (TauCeti.W1p.gradient d x)) volume := by
    have h1 := TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff_t d ψ
    simpa only [Opens.coe_top, Measure.restrict_univ, TauCeti.PDE.energyIntegrand_apply,
      TauCeti.PDE.jetField_apply, TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply,
      Pi.zero_apply, inner_zero_left, zero_mul, mul_zero, add_zero] using h1
  have hdom : Integrable (fun x ↦ (2 * Lam * Mη) *
      (|TauCeti.W1p.value d x| * ‖η x • TauCeti.W1p.gradient d x‖)) volume :=
    (hd_v.norm.integrable_mul hηd_mem.norm).const_mul (2 * Lam * Mη)
  have hpt_bd : ∀ x, ‖2 * TauCeti.W1p.value d x *
      TauCeti.PDE.matrixBilinearForm (aExt_t x) (∇ η x)
        (η x • TauCeti.W1p.gradient d x)‖ ≤
      (2 * Lam * Mη) * (|TauCeti.W1p.value d x| * ‖η x • TauCeti.W1p.gradient d x‖) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb := haExt_t_ell.upper_bound (mem_univ x) (∇ η x) (η x • TauCeti.W1p.gradient d x)
    rw [← TauCeti.PDE.matrixBilinearForm_apply] at hb
    calc 2 * |TauCeti.W1p.value d x| *
          |TauCeti.PDE.matrixBilinearForm (aExt_t x) (∇ η x) (η x • TauCeti.W1p.gradient d x)|
        ≤ 2 * |TauCeti.W1p.value d x| *
            (Lam * ‖∇ η x‖ * ‖η x • TauCeti.W1p.gradient d x‖) := by gcongr
      _ ≤ 2 * |TauCeti.W1p.value d x| *
            (Lam * Mη * ‖η x • TauCeti.W1p.gradient d x‖) := by gcongr; exact hgradηM x
      _ = 2 * Lam * Mη * (|TauCeti.W1p.value d x| * ‖η x • TauCeti.W1p.gradient d x‖) := by ring
  have hterm2_mem : Integrable (fun x ↦ 2 * TauCeti.W1p.value d x *
      TauCeti.PDE.matrixBilinearForm (aExt_t x) (∇ η x)
        (η x • TauCeti.W1p.gradient d x)) volume := by
    have hmeas_t : AEStronglyMeasurable (fun x ↦ TauCeti.PDE.matrixBilinearForm (aExt_t x))
        volume :=
      TauCeti.PDE.continuous_matrixBilinearForm.comp_aestronglyMeasurable haExt_t_meas
    refine hdom.mono' ?_ (Eventually.of_forall hpt_bd)
    exact (aestronglyMeasurable_const.mul hd_v.aestronglyMeasurable).mul
      ((ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hηd_mem.aestronglyMeasurable
        ((ContinuousLinearMap.apply ℝ (Euclid3 →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
          (hη.continuous_gradient (by simp)).aestronglyMeasurable hmeas_t))
  have hterm1_int : Integrable (fun x ↦ TauCeti.PDE.matrixBilinearForm (aExt_t x)
      (η x • TauCeti.W1p.gradient d x) (η x • TauCeti.W1p.gradient d x)) volume := by
    refine (hint_lhs.sub hterm2_mem).congr ?_
    filter_upwards [hψ_grad_ae] with x hx
    simp only [Pi.sub_apply, hx, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  have hsplit : TauCeti.PDE.energyFormH1 aExt_t 0 0 d ψ =
      (∫ x, TauCeti.PDE.matrixBilinearForm (aExt_t x)
        (η x • TauCeti.W1p.gradient d x) (η x • TauCeti.W1p.gradient d x)) +
      ∫ x, 2 * TauCeti.W1p.value d x *
        TauCeti.PDE.matrixBilinearForm (aExt_t x) (∇ η x)
          (η x • TauCeti.W1p.gradient d x) := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    simp only [Opens.coe_top, Measure.restrict_univ]
    rw [← integral_add hterm1_int hterm2_mem]
    refine integral_congr_ae (hψ_grad_ae.mono fun x hx ↦ ?_)
    simp only [hx, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  have hcoerc : lam * X ^ 2 ≤ ∫ x, TauCeti.PDE.matrixBilinearForm (aExt_t x)
      (η x • TauCeti.W1p.gradient d x) (η x • TauCeti.W1p.gradient d x) := by
    rw [← hX_sq, ← integral_const_mul]
    refine integral_mono ((hηd_mem.norm.integrable_sq).const_mul lam) hterm1_int fun x ↦ ?_
    rw [TauCeti.PDE.matrixBilinearForm_apply, ← Matrix.toQuadraticForm'_apply]
    exact haExt_t_ell.lower_bound (mem_univ x) _
  have hcross : |∫ x, 2 * TauCeti.W1p.value d x *
      TauCeti.PDE.matrixBilinearForm (aExt_t x) (∇ η x)
        (η x • TauCeti.W1p.gradient d x)| ≤ 2 * Lam * Mη * U₀ * X := by
    have h1 : |∫ x, 2 * TauCeti.W1p.value d x *
        TauCeti.PDE.matrixBilinearForm (aExt_t x) (∇ η x)
          (η x • TauCeti.W1p.gradient d x)| ≤
        (2 * Lam * Mη) * ∫ x, |TauCeti.W1p.value d x| * ‖η x • TauCeti.W1p.gradient d x‖ := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hdom (Eventually.of_forall hpt_bd)
    have hCS := abs_integral_mul_le_eLpNorm_mul hd_v.norm hηd_mem.norm
    rw [abs_of_nonneg (integral_nonneg fun x ↦ by positivity),
      eLpNorm_norm _ hd_v.aestronglyMeasurable,
      eLpNorm_norm _ hηd_mem.aestronglyMeasurable] at hCS
    have hdv_eq : (eLpNorm (TauCeti.W1p.value d : Euclid3 → ℝ) 2 volume).toReal =
        ‖TauCeti.W1p.value d‖ := by rw [Lp.norm_def, eLpNorm_restrict_top_eq]
    rw [hdv_eq] at hCS
    calc |∫ x, 2 * TauCeti.W1p.value d x *
          TauCeti.PDE.matrixBilinearForm (aExt_t x) (∇ η x)
            (η x • TauCeti.W1p.gradient d x)|
        ≤ 2 * Lam * Mη * (‖TauCeti.W1p.value d‖ * X) :=
          h1.trans (mul_le_mul_of_nonneg_left hCS (by positivity))
      _ ≤ 2 * Lam * Mη * (U₀ * X) := by gcongr
      _ = 2 * Lam * Mη * U₀ * X := by ring
  linarith [(abs_le.mp hcross).1]

private lemma dq_commutator_bound
    {B : Opens Euclid3} {η : Euclid3 → ℝ} {δ : ℝ} {K : ℝ≥0} {t : ℝ} {w : Euclid3}
    (hδ : 0 < δ) (ht0 : t ≠ 0) (htδ : |t| ≤ δ) (hw_norm : ‖w‖ = 1)
    (hη_ts : tsupport η ⊆ B) (hK₁_sub : closedBall (0 : Euclid3) (2 * δ) + tsupport η ⊆ B)
    {a aExt : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (haExt_in : ∀ {x : Euclid3}, x ∈ (B : Set Euclid3) → aExt x = a x)
    (hcoeff_top : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (aExt x) 0 0) ⊤
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
    (ha_lip : ∀ᵐ x ∂volume, x ∈ tsupport η →
      ‖TauCeti.PDE.matrixBilinearForm (a (x + t • w)) -
        TauCeti.PDE.matrixBilinearForm (a x)‖ ≤ K * |t|)
    {u₀ ψ : TauCeti.W1p volume (⊤ : Opens Euclid3) 2}
    (hψ_grad_supp : ∀ᵐ x ∂volume, x ∉ tsupport η → TauCeti.W1p.gradient ψ x = 0) :
    |t⁻¹ * (TauCeti.PDE.energyFormH1 (fun x ↦ aExt (x + t • w)) 0 0 u₀ ψ -
      TauCeti.PDE.energyFormH1 aExt 0 0 u₀ ψ)| ≤
      K * ‖TauCeti.W1p.gradient u₀‖ * ‖TauCeti.W1p.gradient ψ‖ := by
  let aExt_t : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ aExt (x + t • w)
  have hcoeff_t := TauCeti.PDE.memLp_energyIntegrand_comp_add_right hcoeff_top (t • w)
    (by ext x; simp)
  have hdiff : TauCeti.PDE.energyFormH1 aExt_t 0 0 u₀ ψ -
      TauCeti.PDE.energyFormH1 aExt 0 0 u₀ ψ =
      ∫ x, (TauCeti.PDE.matrixBilinearForm (aExt_t x) -
        TauCeti.PDE.matrixBilinearForm (aExt x))
          (TauCeti.W1p.gradient ψ x) (TauCeti.W1p.gradient u₀ x) := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral,
      TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    simp only [Opens.coe_top, Measure.restrict_univ]
    have hint_t : Integrable (fun x ↦ TauCeti.PDE.matrixBilinearForm (aExt_t x)
        (TauCeti.W1p.gradient ψ x) (TauCeti.W1p.gradient u₀ x)) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ, TauCeti.PDE.energyIntegrand_apply,
        TauCeti.PDE.jetField_apply, TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply,
        Pi.zero_apply, inner_zero_left, zero_mul, mul_zero, add_zero] using
        TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff_t u₀ ψ
    have hint_0 : Integrable (fun x ↦ TauCeti.PDE.matrixBilinearForm (aExt x)
        (TauCeti.W1p.gradient ψ x) (TauCeti.W1p.gradient u₀ x)) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ, TauCeti.PDE.energyIntegrand_apply,
        TauCeti.PDE.jetField_apply, TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply,
        Pi.zero_apply, inner_zero_left, zero_mul, mul_zero, add_zero] using
        TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff_top u₀ ψ
    rw [← integral_sub hint_t hint_0]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
  rw [hdiff, abs_mul, abs_inv]
  have hgψ_m : MemLp (TauCeti.W1p.gradient ψ : Euclid3 → Euclid3) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.gradient ψ)
  have hgu₀_m : MemLp (TauCeti.W1p.gradient u₀ : Euclid3 → Euclid3) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.gradient u₀)
  have hdom : Integrable (fun x ↦ (K * |t|) *
      (‖TauCeti.W1p.gradient ψ x‖ * ‖TauCeti.W1p.gradient u₀ x‖)) volume :=
    (hgψ_m.norm.integrable_mul hgu₀_m.norm).const_mul (K * |t|)
  have h1 : |∫ x, (TauCeti.PDE.matrixBilinearForm (aExt_t x) -
        TauCeti.PDE.matrixBilinearForm (aExt x))
          (TauCeti.W1p.gradient ψ x) (TauCeti.W1p.gradient u₀ x)| ≤
      (K * |t|) * ∫ x, ‖TauCeti.W1p.gradient ψ x‖ * ‖TauCeti.W1p.gradient u₀ x‖ := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ha_lip, hψ_grad_supp] with x hlip hsupp
    by_cases hxη : x ∈ tsupport η
    · have hxB : x ∈ (B : Set Euclid3) := hη_ts hxη
      have hxtB : x + t • w ∈ (B : Set Euclid3) := hK₁_sub ⟨t • w, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hw_norm, mul_one]; linarith,
        x, hxη, add_comm _ _⟩
      have heq1 : aExt_t x = a (x + t • w) := haExt_in hxtB
      have heq2 : aExt x = a x := haExt_in hxB
      rw [heq1, heq2]
      calc ‖(TauCeti.PDE.matrixBilinearForm (a (x + t • w)) -
              TauCeti.PDE.matrixBilinearForm (a x))
                (TauCeti.W1p.gradient ψ x) (TauCeti.W1p.gradient u₀ x)‖
          ≤ ‖TauCeti.PDE.matrixBilinearForm (a (x + t • w)) -
              TauCeti.PDE.matrixBilinearForm (a x)‖ *
              ‖TauCeti.W1p.gradient ψ x‖ * ‖TauCeti.W1p.gradient u₀ x‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ K * |t| * ‖TauCeti.W1p.gradient ψ x‖ * ‖TauCeti.W1p.gradient u₀ x‖ := by
            gcongr; exact hlip hxη
        _ = K * |t| * (‖TauCeti.W1p.gradient ψ x‖ * ‖TauCeti.W1p.gradient u₀ x‖) := by ring
    · rw [hsupp hxη, map_zero, zero_apply, norm_zero]
      positivity
  have hCS := abs_integral_mul_le_eLpNorm_mul hgψ_m.norm hgu₀_m.norm
  rw [abs_of_nonneg (integral_nonneg fun x ↦ by positivity),
    eLpNorm_norm _ hgψ_m.aestronglyMeasurable,
    eLpNorm_norm _ hgu₀_m.aestronglyMeasurable] at hCS
  have h1' : |∫ x, (TauCeti.PDE.matrixBilinearForm (aExt_t x) -
        TauCeti.PDE.matrixBilinearForm (aExt x))
          (TauCeti.W1p.gradient ψ x) (TauCeti.W1p.gradient u₀ x)| ≤
      (K * |t|) * (‖TauCeti.W1p.gradient ψ‖ * ‖TauCeti.W1p.gradient u₀‖) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [Lp.norm_def, eLpNorm_restrict_top_eq] using hCS
  calc |t|⁻¹ * |∫ x, (TauCeti.PDE.matrixBilinearForm (aExt_t x) -
          TauCeti.PDE.matrixBilinearForm (aExt x))
            (TauCeti.W1p.gradient ψ x) (TauCeti.W1p.gradient u₀ x)|
      ≤ |t|⁻¹ * ((K * |t|) * (‖TauCeti.W1p.gradient ψ‖ * ‖TauCeti.W1p.gradient u₀‖)) :=
        mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr (abs_nonneg t))
    _ = K * ‖TauCeti.W1p.gradient u₀‖ * ‖TauCeti.W1p.gradient ψ‖ := by
        have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht0
        field_simp [ht_abs]

private lemma dq_transmission_rhs_bound
    {B : Opens Euclid3} {K₁ : Set Euclid3} (hK₁_cpt : IsCompact K₁) (hK₁_sub : K₁ ⊆ B)
    {a aExt : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (haExt_in : ∀ {x : Euclid3}, x ∈ (B : Set Euclid3) → aExt x = a x)
    {u : TauCeti.W1p volume B 2} {u₀ v ψ : TauCeti.W1p volume (⊤ : Opens Euclid3) 2}
    (hu₀_grad_eq_K₁ : ∀ᵐ x ∂volume, x ∈ K₁ →
      TauCeti.W1p.gradient u₀ x = TauCeti.W1p.gradient u x)
    (hv_val_supp : ∀ᵐ x ∂volume, x ∉ K₁ → TauCeti.W1p.value v x = 0)
    (hv_grad_supp : ∀ᵐ x ∂volume, x ∉ K₁ → TauCeti.W1p.gradient v x = 0)
    (hv_val_le : ‖TauCeti.W1p.value v‖ ≤ ‖TauCeti.W1p.gradient ψ‖)
    {F : Euclid3 → ℝ} (hF : MemLp F 2 (volume.restrict B))
    {G : Euclid3 → ℝ} {DG : Euclid3 → Euclid3}
    (hG : MemLp G 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)))
    (hDG : MemLp DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)))
    (hu_w1p0 : ∀ w : TauCeti.W1p0 volume B 2,
      TauCeti.PDE.energyFormH1 a 0 0 u (w : TauCeti.W1p volume B 2) =
        (∫ x in (B : Set Euclid3), F x * TauCeti.W1p.value (w : TauCeti.W1p volume B 2) x) -
        ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          (DG x 2 * TauCeti.W1p.value (w : TauCeti.W1p volume B 2) x +
            G x * (TauCeti.W1p.gradient (w : TauCeti.W1p volume B 2) x 2)))
    (hG_bd : |∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
        G x * (TauCeti.W1p.gradient v x 2)| ≤
      (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal *
        ‖TauCeti.W1p.gradient ψ‖) :
    |TauCeti.PDE.energyFormH1 aExt 0 0 u₀ v| ≤
      ((eLpNorm F 2 (volume.restrict B)).toReal +
        2 * (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal) *
      ‖TauCeti.W1p.gradient ψ‖ := by
  have hBm : MeasurableSet (B : Set Euclid3) := B.isOpen.measurableSet
  have hvB_mem : TauCeti.W1p.restrictL (le_top : B ≤ ⊤) v ∈ TauCeti.w1p0Submodule volume B 2 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hK₁_cpt hK₁_sub ?_
    filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : B ≤ ⊤) v,
      ae_restrict_of_ae hv_val_supp] with x h1 h2 hxK₁
    rw [h1, h2 hxK₁]
  let vB : TauCeti.W1p0 volume B 2 := ⟨TauCeti.W1p.restrictL (le_top : B ≤ ⊤) v, hvB_mem⟩
  have hform_eq : TauCeti.PDE.energyFormH1 aExt 0 0 u₀ v =
      TauCeti.PDE.energyFormH1 a 0 0 u (vB : TauCeti.W1p volume B 2) := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral,
      TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    simp only [Opens.coe_top, Measure.restrict_univ]
    rw [← integral_indicator hBm]
    refine integral_congr_ae ?_
    filter_upwards [hv_grad_supp, hu₀_grad_eq_K₁,
      (ae_restrict_iff' hBm).mp (TauCeti.W1p.gradient_restrictL_ae (le_top : B ≤ ⊤) v)]
      with x hvg hgu₀ hgvB
    by_cases hxK₁ : x ∈ K₁
    · have hxB : x ∈ (B : Set Euclid3) := hK₁_sub hxK₁
      rw [indicator_of_mem hxB, hgu₀ hxK₁, haExt_in hxB]
      simp only [vB, hgvB hxB]
    · rw [hvg hxK₁, map_zero, zero_apply]
      by_cases hxB : x ∈ (B : Set Euclid3)
      · rw [indicator_of_mem hxB]
        simp only [vB, hgvB hxB, hvg hxK₁, map_zero, zero_apply]
      · rw [indicator_of_notMem hxB]
  have hv_val_B : ∀ᵐ x ∂volume.restrict B,
      TauCeti.W1p.value (vB : TauCeti.W1p volume B 2) x = TauCeti.W1p.value v x :=
    TauCeti.W1p.value_restrictL_ae (le_top : B ≤ ⊤) v
  have hv_grad_B : ∀ᵐ x ∂volume.restrict B,
      TauCeti.W1p.gradient (vB : TauCeti.W1p volume B 2) x = TauCeti.W1p.gradient v x :=
    TauCeti.W1p.gradient_restrictL_ae (le_top : B ≤ ⊤) v
  have hv_lp : MemLp (TauCeti.W1p.value v : Euclid3 → ℝ) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.value v)
  have hgv_lp : MemLp (TauCeti.W1p.gradient v : Euclid3 → Euclid3) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.gradient v)
  have hform_rhs : TauCeti.PDE.energyFormH1 aExt 0 0 u₀ v =
      (∫ x in (B : Set Euclid3), F x * TauCeti.W1p.value v x) -
      (∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
        DG x 2 * TauCeti.W1p.value v x) -
      ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
        G x * (TauCeti.W1p.gradient v x 2) := by
    rw [hform_eq, hu_w1p0 vB]
    have h1 : ∫ x in (B : Set Euclid3),
          F x * TauCeti.W1p.value (vB : TauCeti.W1p volume B 2) x =
        ∫ x in (B : Set Euclid3), F x * TauCeti.W1p.value v x :=
      integral_congr_ae (hv_val_B.mono fun x hx ↦ by dsimp only; rw [hx])
    have hint1 : IntegrableOn (fun x ↦ DG x 2 * TauCeti.W1p.value v x)
        ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)) volume :=
      (((coordProj3 2).comp_memLp' hDG).mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)).integrable_mul
        (hv_lp.mono_measure Measure.restrict_le_self)
    have hint2 : IntegrableOn (fun x ↦ G x * (TauCeti.W1p.gradient v x 2))
        ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)) volume :=
      (hG.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).integrable_mul
        (((coordProj3 2).comp_memLp' hgv_lp).mono_measure Measure.restrict_le_self)
    have h2 : ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          (DG x 2 * TauCeti.W1p.value (vB : TauCeti.W1p volume B 2) x +
            G x * (TauCeti.W1p.gradient (vB : TauCeti.W1p volume B 2) x 2)) =
        (∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          DG x 2 * TauCeti.W1p.value v x) +
        ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          G x * (TauCeti.W1p.gradient v x 2) := by
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hv_val_B,
        ae_restrict_of_ae_restrict_of_subset inter_subset_left hv_grad_B] with x hxv hxg
      rw [hxv, hxg]
    rw [h1, h2]; ring
  let F₀ : ℝ := (eLpNorm F 2 (volume.restrict B)).toReal
  let D₀ : ℝ := (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal
  have hF_bd : |∫ x in (B : Set Euclid3), F x * TauCeti.W1p.value v x| ≤
      F₀ * ‖TauCeti.W1p.gradient ψ‖ := by
    calc |∫ x in (B : Set Euclid3), F x * TauCeti.W1p.value v x|
        ≤ F₀ * (eLpNorm (TauCeti.W1p.value v : Euclid3 → ℝ) 2 (volume.restrict B)).toReal :=
          abs_integral_mul_le_eLpNorm_mul hF (hv_lp.mono_measure Measure.restrict_le_self)
      _ ≤ F₀ * ‖TauCeti.W1p.value v‖ := by
          gcongr
          rw [Lp.norm_def, eLpNorm_restrict_top_eq]
          exact ENNReal.toReal_mono hv_lp.eLpNorm_ne_top
            (eLpNorm_mono_measure _ Measure.restrict_le_self)
      _ ≤ F₀ * ‖TauCeti.W1p.gradient ψ‖ := by gcongr
  have hDG_bd : |∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
      DG x 2 * TauCeti.W1p.value v x| ≤ D₀ * ‖TauCeti.W1p.gradient ψ‖ := by
    have hdg_m : MemLp (fun x ↦ DG x 2) 2
        (volume.restrict ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3))) :=
      ((coordProj3 2).comp_memLp' hDG).mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)
    have hdg_le : (eLpNorm (fun x ↦ DG x 2) 2
        (volume.restrict ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)))).toReal ≤ D₀ :=
      ENNReal.toReal_mono hDG.eLpNorm_ne_top
        ((eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)).trans
          (eLpNorm_mono ((coordProj3 2).continuous.comp_aestronglyMeasurable
            hDG.aestronglyMeasurable) fun x ↦ PiLp.norm_apply_le (DG x) 2))
    calc |∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
            DG x 2 * TauCeti.W1p.value v x|
        ≤ (eLpNorm (fun x ↦ DG x 2) 2
            (volume.restrict ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)))).toReal *
          (eLpNorm (TauCeti.W1p.value v : Euclid3 → ℝ) 2
            (volume.restrict ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)))).toReal :=
          abs_integral_mul_le_eLpNorm_mul hdg_m (hv_lp.mono_measure Measure.restrict_le_self)
      _ ≤ D₀ * ‖TauCeti.W1p.value v‖ := by
          refine mul_le_mul hdg_le ?_ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          rw [Lp.norm_def, eLpNorm_restrict_top_eq]
          exact ENNReal.toReal_mono hv_lp.eLpNorm_ne_top
            (eLpNorm_mono_measure _ Measure.restrict_le_self)
      _ ≤ D₀ * ‖TauCeti.W1p.gradient ψ‖ := by gcongr
  rw [hform_rhs]
  have htri := abs_sub ((∫ x in (B : Set Euclid3), F x * TauCeti.W1p.value v x) -
    ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
      DG x 2 * TauCeti.W1p.value v x)
    (∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
      G x * (TauCeti.W1p.gradient v x 2))
  have htri2 := abs_sub (∫ x in (B : Set Euclid3), F x * TauCeti.W1p.value v x)
    (∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
      DG x 2 * TauCeti.W1p.value v x)
  linarith

/-- Unified localized Nirenberg difference-quotient theorem: produces a quantitative $L^2(B')$
weak directional derivative of $\partial_j u$ along any unit direction $w$ along which the
coefficient matrix $a$ is $K$-Lipschitz a.e. on $\mathrm{supp}\,\eta$ and the boundary lift $G$
admits a uniform discrete-IBP bound. -/
theorem exists_localized_dq_deriv_bound
    {B B' : Opens Euclid3}
    {η : Euclid3 → ℝ} {Mη : ℝ} (hη : ContDiff ℝ ∞ η)
    (hη_range : range η ⊆ Icc 0 1) (hη_one : closure (B' : Set Euclid3) ⊆ interior (η ⁻¹' {1}))
    (hη_cs : HasCompactSupport η) (hη_ts : tsupport η ⊆ B)
    (hMη : 0 ≤ Mη) (hηM : ∀ x, |η x| ≤ Mη) (hgradηM : ∀ x, ‖∇ η x‖ ≤ Mη)
    {δ : ℝ} (hδ : 0 < δ) (hK₁_sub : closedBall (0 : Euclid3) (2 * δ) + tsupport η ⊆ B)
    {ζ : Euclid3 → ℝ} {Mζ : ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζ_one : closedBall (0 : Euclid3) (2 * δ) + tsupport η ⊆ interior (ζ ⁻¹' {1}))
    (hζ_cs : HasCompactSupport ζ) (hζ_ts : tsupport ζ ⊆ B)
    (hMζ : 0 ≤ Mζ) (hζM : ∀ x, |ζ x| ≤ Mζ) (hgradζM : ∀ x, ‖∇ ζ x‖ ≤ Mζ)
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (hlamLam : lam ≤ Lam)
    (ha : TauCeti.PDE.UniformlyEllipticOn (B : Set Euclid3) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict B))
    {u : TauCeti.W1p volume B 2} {F : Euclid3 → ℝ} (hF : MemLp F 2 (volume.restrict B))
    {G : Euclid3 → ℝ} {DG : Euclid3 → Euclid3}
    (hG : MemLp G 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)))
    (hDG : MemLp DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)))
    (hu : ∀ φ : 𝓓(B, ℝ),
      TauCeti.PDE.energyFormH1 a 0 0 u (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
        (∫ x in (B : Set Euclid3), F x * φ x) -
        ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          (DG x 2 * φ x + G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1)))
    {w : Euclid3} (hw_norm : ‖w‖ = 1)
    (ha_lip : ∀ t : ℝ, |t| ≤ δ → ∀ᵐ x ∂volume, x ∈ tsupport η →
      ‖TauCeti.PDE.matrixBilinearForm (a (x + t • w)) -
        TauCeti.PDE.matrixBilinearForm (a x)‖ ≤ K * |t|)
    (hG_shift : ∀ t : ℝ, t ≠ 0 → |t| ≤ δ → ∀ ψ : TauCeti.W1p volume ⊤ 2,
      (∀ᵐ x ∂volume, x ∉ tsupport η → TauCeti.W1p.value ψ x = 0) →
      |∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          G x * (TauCeti.W1p.gradient (TauCeti.W1p.differenceQuotient le_rfl w (-t)
            (mapsTo_univ _ _) ψ) x 2)| ≤
        (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal *
          ‖TauCeti.W1p.gradient ψ‖)
    (j : Fin 3) :
    ∃ H : Lp ℝ 2 (volume.restrict B'),
      ‖H‖ ≤ ((2 * Lam * Mη + K + 2) / lam + (2 * Mη * (K + 2)) / lam + 1) * (Mζ + 1) *
        (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
          (eLpNorm F 2 (volume.restrict B)).toReal +
          (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal) ∧
      TauCeti.HasWeakLineDerivOn volume B' (fun x ↦ TauCeti.W1p.gradient u x j) H w := by
  have hlam : 0 < lam := ha.pos
  have hLam_nn : 0 ≤ Lam := ha.upper_nonneg
  have hBm : MeasurableSet (B : Set Euclid3) := B.isOpen.measurableSet
  have hB'B : B' ≤ B := fun x hx ↦ hη_ts (subset_tsupport η (by
    have hx1 : η x = 1 := interior_subset (hη_one (subset_closure hx))
    simp [hx1]))
  let K₁ : Set Euclid3 := closedBall (0 : Euclid3) (2 * δ) + tsupport η
  have hK₁_cpt : IsCompact K₁ := (isCompact_closedBall 0 _).add hη_cs.isCompact
  have hcoeff_B : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict B) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hLam_nn ha_meas
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x hx ↦ ha.upper_bound hx) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hu_w1p0 := energyFormH1_eq_transmission_of_forall_testFunction hcoeff_B hF hG hDG hu
  -- Extend `a` outside `B` by `lam • 1` so the whole-space energy form is uniformly elliptic.
  let aExt : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ :=
    (B : Set Euclid3).indicator a +
      (B : Set Euclid3)ᶜ.indicator (fun _ ↦ lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))
  have haExt_in : ∀ {x : Euclid3}, x ∈ (B : Set Euclid3) → aExt x = a x := fun {x} hx ↦ by
    simp [aExt, hx]
  have haExt_out : ∀ {x : Euclid3}, x ∉ (B : Set Euclid3) →
      aExt x = lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) := fun {x} hx ↦ by
    simp [aExt, hx]
  have haExt_ell : TauCeti.PDE.UniformlyEllipticOn univ aExt lam Lam := by
    refine TauCeti.PDE.uniformlyEllipticOn_iff.mpr ⟨hlam, hlamLam, fun x _ ↦ ?_⟩
    by_cases hxB : x ∈ (B : Set Euclid3)
    · rw [haExt_in hxB]
      exact ⟨fun ξ ↦ ha.lower_bound hxB ξ, fun η' ξ ↦ ha.upper_bound hxB η' ξ⟩
    · rw [haExt_out hxB]
      refine ⟨fun ξ ↦ ?_, fun η' ξ ↦ ?_⟩
      · have h1 : dotProduct ξ (Matrix.mulVec (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ξ) =
            lam * ‖ξ‖ ^ 2 := by
          rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
            EuclideanSpace.norm_sq_eq]
          simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
        rw [Matrix.toQuadraticForm'_apply, h1]
      · have h1 : dotProduct η' (Matrix.mulVec (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ξ) =
            lam * ⟪η', ξ⟫_ℝ := by
          rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
            EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct_comm]
        rw [h1, abs_mul, abs_of_pos hlam]
        calc lam * |⟪η', ξ⟫_ℝ| ≤ lam * (‖η'‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm η' ξ) hlam.le
          _ ≤ Lam * (‖η'‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_right hlamLam (by positivity)
          _ = Lam * ‖η'‖ * ‖ξ‖ := by ring
  have haExt_meas : AEStronglyMeasurable aExt volume :=
    ((aestronglyMeasurable_indicator_iff hBm).mpr ha_meas).add
      (aestronglyMeasurable_const.indicator hBm.compl)
  have hcoeff_top : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (aExt x) 0 0) ⊤
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    refine TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hLam_nn
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using haExt_meas)
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x _ ↦ haExt_ell.upper_bound (mem_univ x)) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  -- Localize `u` by `ζ` and extend by zero to `ℝ³`.
  have hζu0 : TauCeti.W1p.contDiffSMul ζ hζ hMζ (fun x _ ↦ hζM x) (fun x _ ↦ hgradζM x) u ∈
      TauCeti.w1p0Submodule volume B 2 :=
    TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.ofNat_ne_top
      hζ hMζ (fun x _ ↦ hζM x) (fun x _ ↦ hgradζM x) hζ_cs hζ_ts u
  let u₀ : TauCeti.W1p volume ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL le_top ⟨_, hζu0⟩).1
  have hu₀_grad_ae : ∀ᵐ x ∂volume, TauCeti.W1p.gradient u₀ x =
      (B : Set Euclid3).indicator
        (fun y ↦ ζ y • TauCeti.W1p.gradient u y + TauCeti.W1p.value u y • ∇ ζ y) x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      TauCeti.W1p.gradient_extendByZeroL_contDiffSMul_ae le_top hζ hMζ
        (fun x _ ↦ hζM x) (fun x _ ↦ hgradζM x) u hζu0
  have hu₀_grad_eq_K₁ : ∀ᵐ x ∂volume, x ∈ K₁ →
      TauCeti.W1p.gradient u₀ x = TauCeti.W1p.gradient u x := by
    filter_upwards [hu₀_grad_ae] with x hx hxK₁
    have hζ_ev : ζ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := mem_interior_iff_mem_nhds.mp (hζ_one hxK₁)
    have hζ1 : ζ x = 1 := hζ_ev.eq_of_nhds
    have hgradζ0 : ∇ ζ x = 0 := hζ_ev.gradient_eq.trans (gradient_fun_const x 1)
    rw [hx, indicator_of_mem (hK₁_sub hxK₁), hζ1, hgradζ0, one_smul, smul_zero, add_zero]
  have hU₀_le : ‖TauCeti.W1p.gradient u₀‖ ≤
      Mζ * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) := by
    rw [Lp.norm_def, eLpNorm_restrict_top_eq]
    have h1 : eLpNorm (TauCeti.W1p.gradient u₀ : Euclid3 → Euclid3) 2 volume ≤
        ENNReal.ofReal Mζ * eLpNorm (TauCeti.W1p.gradient u : Euclid3 → Euclid3) 2
            (volume.restrict B) +
          ENNReal.ofReal Mζ * eLpNorm (TauCeti.W1p.value u : Euclid3 → ℝ) 2
            (volume.restrict B) := by
      let g1 : Euclid3 → Euclid3 :=
        (B : Set Euclid3).indicator (fun y ↦ ζ y • TauCeti.W1p.gradient u y)
      let g2 : Euclid3 → Euclid3 :=
        (B : Set Euclid3).indicator (fun y ↦ TauCeti.W1p.value u y • ∇ ζ y)
      have heq : (TauCeti.W1p.gradient u₀ : Euclid3 → Euclid3) =ᵐ[volume] g1 + g2 := by
        filter_upwards [hu₀_grad_ae] with x hx
        rw [hx, Pi.add_apply]; by_cases hxB : x ∈ (B : Set Euclid3) <;> simp [g1, g2, hxB]
      rw [eLpNorm_congr_ae heq]
      refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add ?_ ?_)
      · rw [eLpNorm_indicator_eq_eLpNorm_restrict hBm.nullMeasurableSet]
        calc eLpNorm (fun y ↦ ζ y • TauCeti.W1p.gradient u y) 2 (volume.restrict B)
            ≤ eLpNorm (Mζ • (TauCeti.W1p.gradient u : Euclid3 → Euclid3)) 2 (volume.restrict B) :=
              eLpNorm_mono (hζ.continuous.aestronglyMeasurable.smul
                (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u))) fun y ↦ by
                rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg hMζ]
                exact mul_le_mul_of_nonneg_right (hζM y) (norm_nonneg _)
          _ = ENNReal.ofReal Mζ * eLpNorm (TauCeti.W1p.gradient u : Euclid3 → Euclid3) 2
                (volume.restrict B) := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hMζ]
      · rw [eLpNorm_indicator_eq_eLpNorm_restrict hBm.nullMeasurableSet]
        calc eLpNorm (fun y ↦ TauCeti.W1p.value u y • ∇ ζ y) 2 (volume.restrict B)
            ≤ eLpNorm (Mζ • (TauCeti.W1p.value u : Euclid3 → ℝ)) 2 (volume.restrict B) :=
              eLpNorm_mono ((Lp.aestronglyMeasurable (TauCeti.W1p.value u)).smul
                (hζ.continuous_gradient (by simp)).aestronglyMeasurable) fun y ↦ by
                rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg hMζ, mul_comm]
                exact mul_le_mul_of_nonneg_right (hgradζM y) (abs_nonneg _)
          _ = ENNReal.ofReal Mζ * eLpNorm (TauCeti.W1p.value u : Euclid3 → ℝ) 2
                (volume.restrict B) := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hMζ]
    have hfin : ENNReal.ofReal Mζ * eLpNorm (TauCeti.W1p.gradient u : Euclid3 → Euclid3) 2
          (volume.restrict B) +
        ENNReal.ofReal Mζ * eLpNorm (TauCeti.W1p.value u : Euclid3 → ℝ) 2
          (volume.restrict B) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _),
         ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)⟩
    calc (eLpNorm (TauCeti.W1p.gradient u₀ : Euclid3 → Euclid3) 2 volume).toReal
        ≤ (ENNReal.ofReal Mζ * eLpNorm (TauCeti.W1p.gradient u : Euclid3 → Euclid3) 2
              (volume.restrict B) +
            ENNReal.ofReal Mζ * eLpNorm (TauCeti.W1p.value u : Euclid3 → ℝ) 2
              (volume.restrict B)).toReal := ENNReal.toReal_mono hfin h1
      _ = Mζ * ‖TauCeti.W1p.gradient u‖ + Mζ * ‖TauCeti.W1p.value u‖ := by
          rw [ENNReal.toReal_add
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hMζ,
            ← Lp.norm_def, ← Lp.norm_def]
      _ = Mζ * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) := by ring
  -- Bounds for the squared cutoff `η²`.
  let η2 : Euclid3 → ℝ := fun x ↦ (η x) ^ 2
  have hη2_cd : ContDiff ℝ ∞ η2 := hη.pow 2
  have hη_01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x ↦ hη_range (mem_range_self x)
  have hgradη2 : ∀ x, ∇ η2 x = (2 * η x) • ∇ η x := fun x ↦ by
    have hfd : HasFDerivAt η2 ((2 * η x) • fderiv ℝ η x) x := by
      have h1 := ((hη.differentiable (by simp)) x).hasFDerivAt.pow 2
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using h1
    rw [_root_.gradient, hfd.fderiv, map_smul, ← _root_.gradient]
  let Mη2 : ℝ := max 1 (2 * Mη)
  have hMη2_nn : 0 ≤ Mη2 := zero_le_one.trans (le_max_left 1 (2 * Mη))
  have hη2_le : ∀ x ∈ (⊤ : Opens Euclid3), |η2 x| ≤ Mη2 := fun x _ ↦ by
    have h01 := hη_01 x
    rw [abs_of_nonneg (sq_nonneg _)]
    have hle1 : (η x) ^ 2 ≤ 1 := by nlinarith
    exact hle1.trans (le_max_left 1 (2 * Mη))
  have hgradη2_le : ∀ x ∈ (⊤ : Opens Euclid3), ‖∇ η2 x‖ ≤ Mη2 := fun x _ ↦ by
    have h01 := hη_01 x
    rw [hgradη2 x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc 2 * η x * ‖∇ η x‖ ≤ 2 * 1 * Mη := by
          gcongr
          · exact h01.2
          · exact hgradηM x
      _ = 2 * Mη := by ring
      _ ≤ Mη2 := le_max_right 1 (2 * Mη)
  -- Core uniform step estimate for all `0 < |t| ≤ δ`.
  let F₀ : ℝ := (eLpNorm F 2 (volume.restrict B)).toReal
  let D₀ : ℝ := (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal
  let E : ℝ := ‖TauCeti.W1p.gradient u₀‖ + F₀ + D₀
  let Cstep : ℝ := (2 * Lam * Mη + K + 2) / lam + (2 * Mη * (K + 2)) / lam + 1
  have hstep : ∀ t : ℝ, t ≠ 0 → |t| ≤ δ →
      eLpNorm (fun x ↦ t⁻¹ * (TauCeti.W1p.gradient u (x + t • w) j -
        TauCeti.W1p.gradient u x j)) 2 (volume.restrict B') ≤ ENNReal.ofReal (Cstep * E) := by
    intro t ht0 htδ
    let d : TauCeti.W1p volume ⊤ 2 :=
      TauCeti.W1p.differenceQuotient le_rfl w t (mapsTo_univ _ _) u₀
    let ψ : TauCeti.W1p volume ⊤ 2 :=
      TauCeti.W1p.contDiffSMul η2 hη2_cd hMη2_nn hη2_le hgradη2_le d
    let v : TauCeti.W1p volume ⊤ 2 :=
      TauCeti.W1p.differenceQuotient le_rfl w (-t) (mapsTo_univ _ _) ψ
    have hd_val_le : ‖TauCeti.W1p.value d‖ ≤ ‖TauCeti.W1p.gradient u₀‖ := by
      simpa only [hw_norm, one_mul] using
        TauCeti.W1p.norm_value_differenceQuotient_le (mu := volume) ENNReal.ofNat_ne_top w t u₀
    have hv_val_le : ‖TauCeti.W1p.value v‖ ≤ ‖TauCeti.W1p.gradient ψ‖ := by
      simpa only [hw_norm, one_mul] using
        TauCeti.W1p.norm_value_differenceQuotient_le (mu := volume) ENNReal.ofNat_ne_top w (-t) ψ
    have hψ_val_ae : ∀ᵐ x ∂volume, TauCeti.W1p.value ψ x = (η x) ^ 2 * TauCeti.W1p.value d x := by
      simpa only [Opens.coe_top, Measure.restrict_univ, η2, smul_eq_mul] using
        TauCeti.W1p.value_contDiffSMul_ae hη2_cd hMη2_nn hη2_le hgradη2_le d
    have hψ_grad_raw : ∀ᵐ x ∂volume, TauCeti.W1p.gradient ψ x =
        η2 x • TauCeti.W1p.gradient d x + TauCeti.W1p.value d x • ∇ η2 x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        TauCeti.W1p.gradient_contDiffSMul_ae hη2_cd hMη2_nn hη2_le hgradη2_le d
    have hψ_grad_ae : ∀ᵐ x ∂volume, TauCeti.W1p.gradient ψ x =
        (η x) ^ 2 • TauCeti.W1p.gradient d x +
          (2 * η x * TauCeti.W1p.value d x) • ∇ η x := by
      filter_upwards [hψ_grad_raw] with x hx
      rw [hx, hgradη2 x, smul_smul]; congr 2; ring
    have hψ_supp : ∀ᵐ x ∂volume, x ∉ tsupport η → TauCeti.W1p.value ψ x = 0 := by
      filter_upwards [hψ_val_ae] with x hx hnot
      rw [hx, image_eq_zero_of_notMem_tsupport hnot]; simp
    have hψ_grad_supp : ∀ᵐ x ∂volume, x ∉ tsupport η → TauCeti.W1p.gradient ψ x = 0 := by
      have h := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed (Omega := ⊤)
        (u := ψ) (isClosed_tsupport η)
        (by simpa only [Opens.coe_top, Measure.restrict_univ] using hψ_supp)
      simpa only [Opens.coe_top, Measure.restrict_univ] using h
    have hηd_mem : MemLp (fun x ↦ η x • TauCeti.W1p.gradient d x) 2 volume := by
      have hd_g : MemLp (TauCeti.W1p.gradient d : Euclid3 → Euclid3) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.gradient d)
      exact (memLp_top_of_bound hη.continuous.aestronglyMeasurable Mη
        (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hηM x)).smul hd_g
    let X : ℝ := (eLpNorm (fun x ↦ η x • TauCeti.W1p.gradient d x) 2 volume).toReal
    have hgradψ_le : ‖TauCeti.W1p.gradient ψ‖ ≤ X + 2 * Mη * ‖TauCeti.W1p.gradient u₀‖ := by
      have hd_v : MemLp (TauCeti.W1p.value d : Euclid3 → ℝ) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.value d)
      have hpt : ∀ᵐ x ∂volume, ‖TauCeti.W1p.gradient ψ x‖ ≤
          ‖η x • TauCeti.W1p.gradient d x‖ + (2 * Mη) * |TauCeti.W1p.value d x| := by
        filter_upwards [hψ_grad_ae] with x hx
        rw [hx]
        have h01 := hη_01 x
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg _), abs_of_nonneg h01.1]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg h01.1]
          calc 2 * η x * |TauCeti.W1p.value d x| * ‖∇ η x‖
              ≤ 2 * 1 * |TauCeti.W1p.value d x| * Mη := by
                have := hgradηM x
                have : 0 ≤ |TauCeti.W1p.value d x| := abs_nonneg _
                gcongr; exact h01.2
            _ = 2 * Mη * |TauCeti.W1p.value d x| := by ring
      have hmeas_ψ : AEStronglyMeasurable (TauCeti.W1p.gradient ψ : Euclid3 → Euclid3) volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.aestronglyMeasurable (TauCeti.W1p.gradient ψ)
      have h1 : eLpNorm (TauCeti.W1p.gradient ψ : Euclid3 → Euclid3) 2 volume ≤
          eLpNorm (fun x ↦ ‖η x • TauCeti.W1p.gradient d x‖) 2 volume +
            eLpNorm (fun x ↦ (2 * Mη) * |TauCeti.W1p.value d x|) 2 volume :=
        (eLpNorm_mono_ae_real hmeas_ψ hpt).trans
          (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      have h2 : eLpNorm (fun x ↦ (2 * Mη) * |TauCeti.W1p.value d x|) 2 volume =
          ENNReal.ofReal (2 * Mη) * eLpNorm (TauCeti.W1p.value d : Euclid3 → ℝ) 2 volume := by
        change eLpNorm ((2 * Mη) • fun x ↦ ‖TauCeti.W1p.value d x‖) 2 volume = _
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity),
          eLpNorm_norm _ hd_v.aestronglyMeasurable]
      rw [eLpNorm_norm _ hηd_mem.aestronglyMeasurable, h2] at h1
      rw [Lp.norm_def, eLpNorm_restrict_top_eq]
      have hfin : eLpNorm (fun x ↦ η x • TauCeti.W1p.gradient d x) 2 volume +
          ENNReal.ofReal (2 * Mη) * eLpNorm (TauCeti.W1p.value d : Euclid3 → ℝ) 2 volume ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hηd_mem.eLpNorm_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd_v.eLpNorm_ne_top⟩
      calc (eLpNorm (TauCeti.W1p.gradient ψ : Euclid3 → Euclid3) 2 volume).toReal
          ≤ (eLpNorm (fun x ↦ η x • TauCeti.W1p.gradient d x) 2 volume +
              ENNReal.ofReal (2 * Mη) *
                eLpNorm (TauCeti.W1p.value d : Euclid3 → ℝ) 2 volume).toReal :=
            ENNReal.toReal_mono hfin h1
        _ = X + 2 * Mη * ‖TauCeti.W1p.value d‖ := by
            rw [ENNReal.toReal_add hηd_mem.eLpNorm_ne_top
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd_v.eLpNorm_ne_top),
              ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
              Lp.norm_def, eLpNorm_restrict_top_eq]
        _ ≤ X + 2 * Mη * ‖TauCeti.W1p.gradient u₀‖ := by gcongr
    -- Steps A–D via extracted helpers.
    have haExt_t_ell : TauCeti.PDE.UniformlyEllipticOn univ (fun x ↦ aExt (x + t • w)) lam Lam :=
      TauCeti.PDE.uniformlyEllipticOn_iff.mpr ⟨hlam, hlamLam, fun x _ ↦
        ⟨fun ξ ↦ haExt_ell.lower_bound (mem_univ (x + t • w)) ξ,
         fun η' ξ ↦ haExt_ell.upper_bound (mem_univ (x + t • w)) η' ξ⟩⟩
    have haExt_t_meas : AEStronglyMeasurable (fun x ↦ aExt (x + t • w)) volume :=
      haExt_meas.comp_measurePreserving (measurePreserving_add_right volume (t • w))
    have hcoeff_t := TauCeti.PDE.memLp_energyIntegrand_comp_add_right hcoeff_top (t • w)
      (by ext x; simp)
    have hA_low : lam * X ^ 2 ≤
        TauCeti.PDE.energyFormH1 (fun x ↦ aExt (x + t • w)) 0 0 d ψ +
          2 * Lam * Mη * ‖TauCeti.W1p.gradient u₀‖ * X :=
      dq_coercivity_lower_bound haExt_t_ell haExt_t_meas hcoeff_t hη hgradηM hψ_grad_ae hηd_mem
        hd_val_le
    have hibp := TauCeti.PDE.energyFormH1_differenceQuotient_eq_neg_sub hcoeff_top w t u₀ ψ
    have hcomm := dq_commutator_bound hδ ht0 htδ hw_norm hη_ts hK₁_sub haExt_in hcoeff_top
      (ha_lip t htδ) hψ_grad_supp (u₀ := u₀)
    have hv_val_ae : TauCeti.W1p.value v =ᵐ[volume]
        fun x ↦ (-t)⁻¹ * (TauCeti.W1p.value ψ (x + (-t) • w) - TauCeti.W1p.value ψ x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        TauCeti.W1p.value_differenceQuotient_ae le_rfl w (-t) (mapsTo_univ _ _) ψ
    have hv_val_supp : ∀ᵐ x ∂volume, x ∉ K₁ → TauCeti.W1p.value v x = 0 := by
      have hq : Tendsto (· + (-t) • w) (ae volume) (ae volume) :=
        (measurePreserving_add_right volume ((-t) • w)).quasiMeasurePreserving.tendsto_ae
      filter_upwards [hv_val_ae, hψ_supp, hq.eventually hψ_supp] with x hval h1 h2 hxK₁
      have hnot1 : x ∉ tsupport η := fun hxη ↦ hxK₁ ⟨0, mem_closedBall_self (by positivity), x,
        hxη, zero_add x⟩
      have hnot2 : x + (-t) • w ∉ tsupport η := fun hxη ↦ hxK₁ ⟨t • w, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hw_norm, mul_one]; linarith,
        x + (-t) • w, hxη,
        by dsimp only; rw [neg_smul, add_comm x, ← add_assoc, add_neg_cancel, zero_add]⟩
      rw [hval, h1 hnot1, h2 hnot2, sub_self, mul_zero]
    have hv_grad_supp : ∀ᵐ x ∂volume, x ∉ K₁ → TauCeti.W1p.gradient v x = 0 := by
      have h := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed (Omega := ⊤)
        (u := v) hK₁_cpt.isClosed
        (by simpa only [Opens.coe_top, Measure.restrict_univ] using hv_val_supp)
      simpa only [Opens.coe_top, Measure.restrict_univ] using h
    have hform_abs : |TauCeti.PDE.energyFormH1 aExt 0 0 u₀ v| ≤
        (F₀ + 2 * D₀) * ‖TauCeti.W1p.gradient ψ‖ :=
      dq_transmission_rhs_bound hK₁_cpt hK₁_sub haExt_in hu₀_grad_eq_K₁ hv_val_supp hv_grad_supp
        hv_val_le hF hG hDG hu_w1p0 (hG_shift t ht0 htδ ψ hψ_supp)
    -- Combine Steps A–D into the quadratic inequality for `X`.
    have hF₀_nn : 0 ≤ F₀ := ENNReal.toReal_nonneg
    have hD₀_nn : 0 ≤ D₀ := ENNReal.toReal_nonneg
    have hU₀_nn : 0 ≤ ‖TauCeti.W1p.gradient u₀‖ := norm_nonneg _
    have hE_def : E = ‖TauCeti.W1p.gradient u₀‖ + F₀ + D₀ := rfl
    have hE_nn : 0 ≤ E := by linarith only [hE_def, hF₀_nn, hD₀_nn, hU₀_nn]
    have hquad : lam * X ^ 2 ≤ (2 * Lam * Mη + K + 2) * E * X + 2 * Mη * (K + 2) * E ^ 2 := by
      have h1 : TauCeti.PDE.energyFormH1 (fun x ↦ aExt (x + t • w)) 0 0 d ψ ≤
          (K * ‖TauCeti.W1p.gradient u₀‖ + F₀ + 2 * D₀) * ‖TauCeti.W1p.gradient ψ‖ := by
        have hfa := (abs_le.mp hform_abs).1
        have hca := (abs_le.mp hcomm).1
        linarith only [hibp, hfa, hca]
      have hU₀_le_E : ‖TauCeti.W1p.gradient u₀‖ ≤ E := by linarith only [hE_def, hF₀_nn, hD₀_nn]
      have hFD_le_E : F₀ + 2 * D₀ ≤ 2 * E := by
        linarith only [hE_def, hF₀_nn, hD₀_nn, norm_nonneg (TauCeti.W1p.gradient u₀)]
      have hcoeff_le : (K : ℝ) * ‖TauCeti.W1p.gradient u₀‖ + F₀ + 2 * D₀ ≤ (K + 2) * E := by
        have hK := mul_le_mul_of_nonneg_left hU₀_le_E K.coe_nonneg
        linarith only [hK, hFD_le_E]
      have hψ' : ‖TauCeti.W1p.gradient ψ‖ ≤ X + 2 * Mη * E := by
        have hMηU := mul_le_mul_of_nonneg_left hU₀_le_E (by positivity : (0 : ℝ) ≤ 2 * Mη)
        linarith only [hgradψ_le, hMηU]
      have h2 : ((K : ℝ) * ‖TauCeti.W1p.gradient u₀‖ + F₀ + 2 * D₀) *
          ‖TauCeti.W1p.gradient ψ‖ ≤ (K + 2) * E * (X + 2 * Mη * E) :=
        mul_le_mul hcoeff_le hψ' (norm_nonneg _) (by positivity)
      have h3 : 2 * Lam * Mη * ‖TauCeti.W1p.gradient u₀‖ * X ≤ 2 * Lam * Mη * E * X := by
        rw [mul_assoc (2 * Lam * Mη), mul_assoc (2 * Lam * Mη)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hU₀_le_E ENNReal.toReal_nonneg) (by positivity)
      calc lam * X ^ 2
          ≤ TauCeti.PDE.energyFormH1 (fun x ↦ aExt (x + t • w)) 0 0 d ψ +
              2 * Lam * Mη * ‖TauCeti.W1p.gradient u₀‖ * X := hA_low
        _ ≤ (K + 2) * E * (X + 2 * Mη * E) + 2 * Lam * Mη * E * X :=
            add_le_add (h1.trans h2) h3
        _ = (2 * Lam * Mη + K + 2) * E * X + 2 * Mη * (K + 2) * E ^ 2 := by ring
    have hX_le : X ≤ Cstep * E :=
      quadratic_le_linear_of_sq_le hlam (by positivity) (by positivity) hE_nn hquad
    -- Restrict from `η • ∇d` on `ℝ³` to `t⁻¹ (∂_j u(· + t w) - ∂_j u)` on `B'`.
    have hgd_ae : TauCeti.W1p.gradient d =ᵐ[volume]
        fun x ↦ t⁻¹ • (TauCeti.W1p.gradient u₀ (x + t • w) - TauCeti.W1p.gradient u₀ x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        TauCeti.W1p.gradient_differenceQuotient_ae le_rfl w t (mapsTo_univ _ _) u₀
    have hae_B' : (fun x ↦ t⁻¹ * (TauCeti.W1p.gradient u (x + t • w) j -
          TauCeti.W1p.gradient u x j)) =ᵐ[volume.restrict B']
        fun x ↦ (η x • TauCeti.W1p.gradient d x) j := by
      have hq : Tendsto (· + t • w) (ae volume) (ae volume) :=
        (measurePreserving_add_right volume (t • w)).quasiMeasurePreserving.tendsto_ae
      filter_upwards [ae_restrict_mem B'.isOpen.measurableSet,
        ae_restrict_of_ae hgd_ae,
        ae_restrict_of_ae hu₀_grad_eq_K₁,
        ae_restrict_of_ae (hq.eventually hu₀_grad_eq_K₁)] with x hxB' hgd h1 h2
      have hxη1 : η x = 1 := interior_subset (hη_one (subset_closure hxB'))
      have hxη : x ∈ tsupport η := subset_tsupport η (by simp [hxη1])
      have hxK₁ : x ∈ K₁ := ⟨0, mem_closedBall_self (by positivity), x, hxη, zero_add x⟩
      have hxtK₁ : x + t • w ∈ K₁ := ⟨t • w, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hw_norm, mul_one]; linarith,
        x, hxη, add_comm _ _⟩
      rw [hxη1, one_smul, hgd, h1 hxK₁, h2 hxtK₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [eLpNorm_congr_ae hae_B']
    calc eLpNorm (fun x ↦ (η x • TauCeti.W1p.gradient d x) j) 2 (volume.restrict B')
        ≤ eLpNorm (fun x ↦ η x • TauCeti.W1p.gradient d x) 2 (volume.restrict B') :=
          eLpNorm_mono ((coordProj3 j).continuous.comp_aestronglyMeasurable
            hηd_mem.aestronglyMeasurable.restrict)
            fun x ↦ PiLp.norm_apply_le _ j
      _ ≤ eLpNorm (fun x ↦ η x • TauCeti.W1p.gradient d x) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = ENNReal.ofReal X := (ENNReal.ofReal_toReal hηd_mem.eLpNorm_ne_top).symm
      _ ≤ ENNReal.ofReal (Cstep * E) := ENNReal.ofReal_le_ofReal hX_le
  -- Pass from uniform difference-quotient bounds to `HasWeakLineDerivOn`.
  have hE_bound : Cstep * E ≤ Cstep * (Mζ + 1) *
      (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ + F₀ + D₀) := by
    have hE_le : E ≤ (Mζ + 1) * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ + F₀ + D₀) := by
      have hF₀_nn : 0 ≤ F₀ := ENNReal.toReal_nonneg
      have hD₀_nn : 0 ≤ D₀ := ENNReal.toReal_nonneg
      have h1 : Mζ * (F₀ + D₀) ≥ 0 := mul_nonneg hMζ (add_nonneg hF₀_nn hD₀_nn)
      have h2 : 0 ≤ ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ :=
        add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hE_def : E = ‖TauCeti.W1p.gradient u₀‖ + F₀ + D₀ := rfl
      linarith only [hE_def, hU₀_le, h1, h2]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hE_le (by positivity)
  have hloc : LocallyIntegrableOn (fun x ↦ TauCeti.W1p.gradient u x j)
      (B' : Set Euclid3) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((((coordProj3 j).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient u))).mono_measure
        (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hB'B) le_rfl)).locallyIntegrable
        (by norm_num))
  refine TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
    hloc w (by positivity) fun S hS _ ↦ Filter.Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) hδ)] with t ht0 htδ
  have htδ' : |t| ≤ δ := by simpa [Real.dist_eq] using htδ
  exact ((eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl)).trans
    (hstep t ht0 htδ')).trans (ENNReal.ofReal_le_ofReal hE_bound)

end MeasureTheory

end
