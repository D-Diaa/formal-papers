module

public import PaperLib.Analysis.ParabolicInverseSource.SmoothBoundary

import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Strong $H^{2,1}$ Regularity and Weight-Free Exterior-Center Parabolic Stability

This module establishes two core layers of the parabolic Carleman and Bukhgeim--Klibanov inverse
source theory on smooth bounded domains:

1. **Strong $H^{2,1}$ parabolic Dirichlet space (`IsParabolicStrongH21Dirichlet`)**: defines the
   anisotropic parabolic Sobolev Dirichlet class
   $L^2(I; H^2(\Omega) \cap H^1_0(\Omega)) \cap H^1(I; L^2(\Omega))$ on $\Omega \times [t_1, t_2]$,
   proves that every $C^2$ homogeneous Dirichlet function belongs to it
   (`IsParabolicStrongH21Dirichlet.of_contDiff_two`), and extends the uniform Carleman-weighted
   $L^2(\Omega)$ slice estimate to all strong $H^{2,1}$ functions and all slices
   $t \in [t_0 - \delta, t_0 + \delta]$ (`integral_sq_mul_carlemanWeight_slice_le_of_strongH21`) via
   1D Fubini integration by parts on Lebesgue primitives.
2. **Weight-free exterior-center Carleman and inverse source stability**: constructs the canonical
   radial weight $d_{x_0}(x) = \frac{1}{2}\|x - x_0\|^2$ (`exteriorRadialWeight`) for any exterior
   center $x_0 \notin \overline{\Omega}$, proving globally nonvanishing gradient on
   $\overline{\Omega}$ and deriving completely $d$-free, $c_d$-free, $(\beta, \lambda, \Phi)$-free,
   and `hnorm`-free global Carleman (`parabolic_carleman_estimate_exteriorCenter`), conditional
   H\"older stability (`parabolic_inverse_source_holder_stability_exteriorCenter`), and uniqueness
   (`parabolic_inverse_source_uniqueness_exteriorCenter`) theorems on arbitrary smooth bounded
   domains $\Omega \subset \mathbb{R}^n$ of any dimension and topology.

## Main declarations

* `TauCeti.PDE.IsParabolicStrongH21Dirichlet`,
  `TauCeti.PDE.isParabolicStrongH21Dirichlet_def`,
  `TauCeti.PDE.isParabolicStrongH21Dirichlet_iff`,
  `TauCeti.PDE.IsParabolicStrongH21Dirichlet.of_contDiff_two`,
  `TauCeti.PDE.intervalIntegral_primitive_ibp`,
  `TauCeti.PDE.integral_sq_mul_carlemanWeight_slice_le_of_strongH21`
* `TauCeti.PDE.exteriorRadialWeight`,
  `TauCeti.PDE.exteriorRadialWeight_def`,
  `TauCeti.PDE.exteriorRadialWeight_apply`,
  `TauCeti.PDE.contDiff_exteriorRadialWeight`,
  `TauCeti.PDE.gradient_exteriorRadialWeight`,
  `TauCeti.PDE.parabolic_carleman_estimate_exteriorCenter`,
  `TauCeti.PDE.parabolic_inverse_source_holder_stability_exteriorCenter`,
  `TauCeti.PDE.parabolic_inverse_source_uniqueness_exteriorCenter`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Topology

namespace TauCeti.PDE

/-! ### Strong $H^{2,1}$ Parabolic Dirichlet Class and Uniform Slice Bound -/

section StrongH21

variable {n : ℕ}

private lemma contDiff_grad_one {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

private lemma exists_nonneg_bound_on_compact {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ} (hf : Continuous f) :
    ∃ M ≥ 0, ∀ p ∈ K, |f p| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | h_ne
  · exact ⟨0, le_rfl, fun _ hp ↦ hp.elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn h_ne hf.abs.continuousOn
    exact ⟨|f p₀|, abs_nonneg _, fun p hp ↦ hp₀ hp⟩

/-- **Strong $H^{2,1}$ parabolic Dirichlet regularity class on $\Omega \times [t_1, t_2]$.**
Packages joint measurability of $(z, \partial_t z, \nabla_x z, \Delta_x z)$, slice $H^1(\Omega)$
integrability on $[t_1, t_2]$, joint $L^2(\Omega \times [t_1, t_2])$ bulk integrability, joint
$L^2(\partial\Omega \times [t_1, t_2])$ Neumann trace integrability, $\mathrm{vol}_n$-a.e.
temporal fundamental theorem of calculus on $[t_1, t_2]$, homogeneous Dirichlet weak gradient
identity ($H^1_0(\Omega)$) on $[t_1, t_2]$, and Green's first identity ($H^2(\Omega)$) for
almost every $t \in [t_1, t_2]$. -/
def IsParabolicStrongH21Dirichlet (Ω : Set (EuclideanSpace ℝ (Fin n))) (D : GaussGreenBundle n)
    (t₁ t₂ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  Measurable z ∧
  Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun τ ↦ z (p.1, τ)) p.2) ∧
  Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ z (y, p.2)) p.1) ∧
  Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ z (y, p.2)) p.1) ∧
  (∀ t ∈ Set.Icc t₁ t₂,
    IntegrableOn (fun x ↦ z (x, t) ^ 2) Ω volume ∧
    IntegrableOn (fun x ↦ ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2) Ω volume) ∧
  IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
    z p ^ 2 + ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 +
      deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2 + Δ (fun y ↦ z (y, p.2)) p.1 ^ 2)
    (Ω ×ˢ Set.Icc t₁ t₂) volume ∧
  IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
    ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ ^ 2)
    (frontier Ω ×ˢ Set.Icc t₁ t₂) (D.boundaryMeasure.prod volume) ∧
  (∀ᵐ x ∂(volume.restrict Ω),
    IntervalIntegrable (fun τ ↦ deriv (fun s ↦ z (x, s)) τ) volume t₁ t₂ ∧
    ∀ τ ∈ Set.Icc t₁ t₂, z (x, τ) - z (x, t₁) = ∫ s in t₁..τ, deriv (fun u ↦ z (x, u)) s) ∧
  (∀ t ∈ Set.Icc t₁ t₂,
    ∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 W →
      ∫ x in Ω, z (x, t) * fderivDivergence W x =
        -∫ x in Ω, ⟪gradient (fun y ↦ z (y, t)) x, W x⟫_ℝ) ∧
  (∀ᵐ t ∂(volume.restrict (Set.Icc t₁ t₂)),
    ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ →
      ∫ x in Ω, (Δ (fun y ↦ z (y, t)) x * ψ x +
        ⟪gradient (fun y ↦ z (y, t)) x, gradient ψ x⟫_ℝ) =
      ∫ x, ψ x * ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure)

/-- Definitional unfolding of `IsParabolicStrongH21Dirichlet`. -/
theorem isParabolicStrongH21Dirichlet_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (D : GaussGreenBundle n) (t₁ t₂ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsParabolicStrongH21Dirichlet Ω D t₁ t₂ z =
      (Measurable z ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun τ ↦ z (p.1, τ)) p.2) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ z (y, p.2)) p.1) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ z (y, p.2)) p.1) ∧
      (∀ t ∈ Set.Icc t₁ t₂,
        IntegrableOn (fun x ↦ z (x, t) ^ 2) Ω volume ∧
        IntegrableOn (fun x ↦ ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2) Ω volume) ∧
      IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        z p ^ 2 + ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 +
          deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2 + Δ (fun y ↦ z (y, p.2)) p.1 ^ 2)
        (Ω ×ˢ Set.Icc t₁ t₂) volume ∧
      IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ ^ 2)
        (frontier Ω ×ˢ Set.Icc t₁ t₂) (D.boundaryMeasure.prod volume) ∧
      (∀ᵐ x ∂(volume.restrict Ω),
        IntervalIntegrable (fun τ ↦ deriv (fun s ↦ z (x, s)) τ) volume t₁ t₂ ∧
        ∀ τ ∈ Set.Icc t₁ t₂, z (x, τ) - z (x, t₁) = ∫ s in t₁..τ, deriv (fun u ↦ z (x, u)) s) ∧
      (∀ t ∈ Set.Icc t₁ t₂,
        ∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 W →
          ∫ x in Ω, z (x, t) * fderivDivergence W x =
            -∫ x in Ω, ⟪gradient (fun y ↦ z (y, t)) x, W x⟫_ℝ) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc t₁ t₂)),
        ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ →
          ∫ x in Ω, (Δ (fun y ↦ z (y, t)) x * ψ x +
            ⟪gradient (fun y ↦ z (y, t)) x, gradient ψ x⟫_ℝ) =
          ∫ x, ψ x * ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure)) :=
  by rfl

@[grind =]
theorem isParabolicStrongH21Dirichlet_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {t₁ t₂ : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    IsParabolicStrongH21Dirichlet Ω D t₁ t₂ z ↔
      Measurable z ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun τ ↦ z (p.1, τ)) p.2) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ z (y, p.2)) p.1) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ z (y, p.2)) p.1) ∧
      (∀ t ∈ Set.Icc t₁ t₂,
        IntegrableOn (fun x ↦ z (x, t) ^ 2) Ω volume ∧
        IntegrableOn (fun x ↦ ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2) Ω volume) ∧
      IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        z p ^ 2 + ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 +
          deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2 + Δ (fun y ↦ z (y, p.2)) p.1 ^ 2)
        (Ω ×ˢ Set.Icc t₁ t₂) volume ∧
      IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ ^ 2)
        (frontier Ω ×ˢ Set.Icc t₁ t₂) (D.boundaryMeasure.prod volume) ∧
      (∀ᵐ x ∂(volume.restrict Ω),
        IntervalIntegrable (fun τ ↦ deriv (fun s ↦ z (x, s)) τ) volume t₁ t₂ ∧
        ∀ τ ∈ Set.Icc t₁ t₂, z (x, τ) - z (x, t₁) = ∫ s in t₁..τ, deriv (fun u ↦ z (x, u)) s) ∧
      (∀ t ∈ Set.Icc t₁ t₂,
        ∀ W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 W →
          ∫ x in Ω, z (x, t) * fderivDivergence W x =
            -∫ x in Ω, ⟪gradient (fun y ↦ z (y, t)) x, W x⟫_ℝ) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc t₁ t₂)),
        ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ →
          ∫ x in Ω, (Δ (fun y ↦ z (y, t)) x * ψ x +
            ⟪gradient (fun y ↦ z (y, t)) x, gradient ψ x⟫_ℝ) =
          ∫ x, ψ x * ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) :=
  by rfl

/-- Joint measurability of `z` from `IsParabolicStrongH21Dirichlet`. -/
theorem IsParabolicStrongH21Dirichlet.measurable
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {t₁ t₂ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : IsParabolicStrongH21Dirichlet Ω D t₁ t₂ z) : Measurable z := hz.1

/-- Joint measurability of `∇_x z` from `IsParabolicStrongH21Dirichlet`. -/
theorem IsParabolicStrongH21Dirichlet.measurable_gradient
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {t₁ t₂ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : IsParabolicStrongH21Dirichlet Ω D t₁ t₂ z) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ z (y, p.2)) p.1) :=
  hz.2.2.1

/-- Joint measurability of `Δ_x z` from `IsParabolicStrongH21Dirichlet`. -/
theorem IsParabolicStrongH21Dirichlet.measurable_laplacian
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {t₁ t₂ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : IsParabolicStrongH21Dirichlet Ω D t₁ t₂ z) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ z (y, p.2)) p.1) :=
  hz.2.2.2.1

/-- **Every $C^2$ function vanishing on $\partial\Omega \times [t_1, t_2]$ belongs to
`IsParabolicStrongH21Dirichlet`.** -/
theorem IsParabolicStrongH21Dirichlet.of_contDiff_two
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {t₁ t₂ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hz : ContDiff ℝ 2 z)
    (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ Set.Icc t₁ t₂, z (x, t) = 0) :
    IsParabolicStrongH21Dirichlet Ω D t₁ t₂ z := by
  rcases isGaussGreenBoundaryDomain_iff.mp hGG with
    ⟨_, _, _, hfin_bd, hcompl_zero, hmeas_nu, hunit_nu, hdiv_thm⟩
  have hdtz_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun τ ↦ z (p.1, τ)) p.2) :=
    (contDiff_deriv_time (m := 1) hz (by norm_num)).continuous
  have hgz_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      gradient (fun y ↦ z (y, p.2)) p.1) :=
    (contDiff_gradient_space (m := 1) hz (by norm_num)).continuous
  have hΔz_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Δ (fun y ↦ z (y, p.2)) p.1) :=
    (contDiff_laplacian_space (m := 0) hz (by norm_num)).continuous
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hI : IsCompact (Set.Icc t₁ t₂) := isCompact_Icc
  refine isParabolicStrongH21Dirichlet_iff.mpr
    ⟨hz.continuous.measurable, hdtz_cont.measurable, hgz_cont.measurable, hΔz_cont.measurable,
      fun t _ ↦ ?_, ?_, ?_, ?_, fun t ht W hW ↦ ?_, Eventually.of_forall fun t ψ hψ ↦ ?_⟩
  · exact ⟨(((hz.continuous.pow 2).comp (continuous_id.prodMk continuous_const)).continuousOn
      |>.integrableOn_compact hK).mono_set subset_closure,
      (((hgz_cont.norm.pow 2).comp (continuous_id.prodMk continuous_const)).continuousOn
      |>.integrableOn_compact hK).mono_set subset_closure⟩
  · have hbulk_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        z p ^ 2 + ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 +
          deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2 + Δ (fun y ↦ z (y, p.2)) p.1 ^ 2) :=
      (((hz.continuous.pow 2).add (hgz_cont.norm.pow 2)).add (hdtz_cont.pow 2)).add
        (hΔz_cont.pow 2)
    exact (hbulk_cont.continuousOn.integrableOn_compact (hK.prod hI)).mono_set
      (prod_mono subset_closure Subset.rfl)
  · obtain ⟨M_g, _, hMg_bd⟩ := exists_nonneg_bound_on_compact (hK.prod hI) (hgz_cont.norm.pow 2)
    have hfin_prod : (D.boundaryMeasure.prod volume) (frontier Ω ×ˢ Set.Icc t₁ t₂) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top D.boundaryMeasure _) measure_Icc_lt_top.ne
    have hflux_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ ^ 2) :=
      ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).measurable.comp
        (hgz_cont.measurable.prodMk (hmeas_nu.comp measurable_fst))).pow_const 2
    refine (integrableOn_const (hs := hfin_prod) (C := M_g)).mono'
      hflux_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (isClosed_frontier.measurableSet.prod measurableSet_Icc)).mpr
      (Eventually.of_forall fun ⟨x, t⟩ ⟨hx_fr, ht⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs : |⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ| ≤
        ‖gradient (fun y ↦ z (y, t)) x‖ := by
      simpa [hunit_nu x hx_fr] using
        abs_real_inner_le_norm (gradient (fun y ↦ z (y, t)) x) (D.outwardNormal x)
    calc ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2
        ≤ ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ ≤ M_g := (le_abs_self _).trans (hMg_bd ⟨x, t⟩ ⟨frontier_subset_closure hx_fr, ht⟩)
  · refine Eventually.of_forall fun x ↦ ⟨?_, fun τ _ ↦ ?_⟩
    · exact (hdtz_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t₁ t₂
    · have hd : ∀ u, HasDerivAt (fun s ↦ z (x, s)) (deriv (fun s ↦ z (x, s)) u) u := fun u ↦
        (((hz.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).differentiable
          one_ne_zero u).hasDerivAt
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
        ((hdtz_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t₁ τ)).symm
  · have hzt : ContDiff ℝ 1 (fun x ↦ z (x, t)) :=
      (hz.of_le one_le_two).comp (contDiff_id.prodMk (contDiff_const (c := t)))
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ z (x, t) • W x
    have hgg := (hdiv_thm F (hzt.smul hW)).2.2
    have hrhs0 : ∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
      have hcongr : ∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure =
          ∫ _ in frontier Ω, (0 : ℝ) ∂D.boundaryMeasure :=
        setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
          simp [F, hbc x hx t ht]
      rw [hcongr, integral_zero]
    have hdiv_F : fderivDivergence F = fun x ↦
        ⟪gradient (fun y ↦ z (y, t)) x, W x⟫_ℝ + z (x, t) * fderivDivergence W x :=
      funext fun x ↦ fderivDivergence_smul_eq hzt hW x
    rw [hdiv_F] at hgg
    have hW_div_cont : Continuous (fderivDivergence W) := by
      rw [fderivDivergence_def]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
      exact ((pj.contDiff.comp hW).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hint1 : IntegrableOn (fun x ↦ ⟪gradient (fun y ↦ z (y, t)) x, W x⟫_ℝ) Ω volume :=
      (((hgz_cont.comp (continuous_id.prodMk continuous_const)).inner hW.continuous).continuousOn
        |>.integrableOn_compact hK).mono_set subset_closure
    have hint2 : IntegrableOn (fun x ↦ z (x, t) * fderivDivergence W x) Ω volume :=
      ((hzt.continuous.mul hW_div_cont).continuousOn.integrableOn_compact hK).mono_set
        subset_closure
    rw [hrhs0, integral_add hint1 hint2] at hgg
    linarith
  · have hzt2 : ContDiff ℝ 2 (fun x ↦ z (x, t)) :=
      hz.comp (contDiff_id.prodMk (contDiff_const (c := t)))
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ ψ x • gradient (fun y ↦ z (y, t)) x
    have hgg := (hdiv_thm F (hψ.smul (contDiff_grad_one hzt2))).2.2
    have hdiv_F : ∀ x, fderivDivergence F x =
        Δ (fun y ↦ z (y, t)) x * ψ x + ⟪gradient (fun y ↦ z (y, t)) x, gradient ψ x⟫_ℝ := fun x ↦ by
      rw [fderivDivergence_smul_eq hψ (contDiff_grad_one hzt2) x,
        fderivDivergence_gradient_eq_laplacian hzt2 x, real_inner_comm]
      ring
    simp_rw [hdiv_F] at hgg
    have hres_fr : D.boundaryMeasure.restrict (frontier Ω) = D.boundaryMeasure :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl_zero)
    rw [hgg, hres_fr]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [F, real_inner_smul_left]

/-- **One-dimensional Fubini integration by parts for Lebesgue primitives on $[a, b]$.**
If $U$ and $V$ are indefinite Lebesgue integrals of interval-integrable derivatives $\alpha$ and
$\beta$ on $[a, b]$ ($a \le b$), then $U \beta + \alpha V$ is interval-integrable and
$U(b) V(b) - U(a) V(a) = \int_a^b (U(\tau)\beta(\tau) + \alpha(\tau) V(\tau))\,d\tau$. -/
theorem intervalIntegral_primitive_ibp {a b : ℝ} (hab : a ≤ b)
    {U V α β : ℝ → ℝ}
    (hα : IntervalIntegrable α volume a b) (hβ : IntervalIntegrable β volume a b)
    (hU : ∀ τ ∈ Set.Icc a b, U τ - U a = ∫ s in a..τ, α s)
    (hV : ∀ τ ∈ Set.Icc a b, V τ - V a = ∫ r in a..τ, β r) :
    IntervalIntegrable (fun τ ↦ U τ * β τ + α τ * V τ) volume a b ∧
      U b * V b - U a * V a = ∫ τ in a..b, (U τ * β τ + α τ * V τ) := by
  let μI : Measure ℝ := volume.restrict (Ioc a b)
  have hαI : Integrable α μI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hα
  have hβI : Integrable β μI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hβ
  let F : ℝ × ℝ → ℝ := fun p ↦ α p.1 * β p.2
  have hF_int : Integrable F (μI.prod μI) := hαI.mul_prod hβI
  let T1 : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hT1_meas : MeasurableSet T1 := measurableSet_le measurable_fst measurable_snd
  have hF1_int : Integrable (T1.indicator F) (μI.prod μI) := hF_int.indicator hT1_meas
  have hF2_int : Integrable (T1ᶜ.indicator F) (μI.prod μI) := hF_int.indicator hT1_meas.compl
  have htot : ∫ p, F p ∂(μI.prod μI) = (U b - U a) * (V b - V a) := by
    rw [MeasureTheory.integral_prod_mul (f := α) (g := β),
      ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
      ← hU b ⟨hab, le_rfl⟩, ← hV b ⟨hab, le_rfl⟩]
  have hslice1 : ∀ r ∈ Ioc a b,
      ∫ s, T1.indicator F (s, r) ∂μI = (U r - U a) * β r := by
    intro r hr
    have hind : (fun s ↦ T1.indicator F (s, r)) = (Iic r).indicator (fun s ↦ α s * β r) := by
      ext s; by_cases h : s ≤ r <;> simp [T1, F, h]
    have hres : μI.restrict (Iic r) = volume.restrict (Ioc a r) := by
      rw [Measure.restrict_restrict measurableSet_Iic]
      congr 1; ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨hsr, has, _⟩ ↦ ⟨has, hsr⟩, fun ⟨has, hsr⟩ ↦ ⟨hsr, has, hsr.trans hr.2⟩⟩
    rw [hind, integral_indicator measurableSet_Iic, hres, integral_mul_const,
      ← intervalIntegral.integral_of_le hr.1.le, ← hU r ⟨hr.1.le, hr.2⟩]
  have hslice2 : ∀ s ∈ Ioc a b,
      ∫ r, T1ᶜ.indicator F (s, r) ∂μI = α s * (V s - V a) := by
    intro s hs
    have hind : (fun r ↦ T1ᶜ.indicator F (s, r)) = (Iio s).indicator (fun r ↦ α s * β r) := by
      ext r; by_cases h : r < s
      · have hnot : ¬ (s ≤ r) := not_le.mpr h; simp [T1, F, h, hnot]
      · have hle : s ≤ r := not_lt.mp h; simp [T1, F, h, hle]
    have hres : μI.restrict (Iio s) = volume.restrict (Ioo a s) := by
      rw [Measure.restrict_restrict measurableSet_Iio]
      congr 1; ext r; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨hrs, har, _⟩ ↦ ⟨har, hrs⟩, fun ⟨har, hrs⟩ ↦ ⟨hrs, har, hrs.le.trans hs.2⟩⟩
    rw [hind, integral_indicator measurableSet_Iio, hres, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      integral_const_mul, ← intervalIntegral.integral_of_le hs.1.le, ← hV s ⟨hs.1.le, hs.2⟩]
  have hae1 : (fun r ↦ ∫ s, T1.indicator F (s, r) ∂μI) =ᵐ[μI] fun r ↦ (U r - U a) * β r :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hslice1)
  have hae2 : (fun s ↦ ∫ r, T1ᶜ.indicator F (s, r) ∂μI) =ᵐ[μI] fun s ↦ α s * (V s - V a) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hslice2)
  have hint_term1 : Integrable (fun τ ↦ (U τ - U a) * β τ) μI :=
    hF1_int.integral_prod_right.congr hae1
  have hint_term2 : Integrable (fun τ ↦ α τ * (V τ - V a)) μI :=
    hF2_int.integral_prod_left.congr hae2
  have hI1 : ∫ p, T1.indicator F p ∂(μI.prod μI) = ∫ τ, (U τ - U a) * β τ ∂μI := by
    rw [integral_prod_symm _ hF1_int]; exact integral_congr_ae hae1
  have hI2 : ∫ p, T1ᶜ.indicator F p ∂(μI.prod μI) = ∫ τ, α τ * (V τ - V a) ∂μI := by
    rw [integral_prod _ hF2_int]; exact integral_congr_ae hae2
  have hsplit : (U b - U a) * (V b - V a) =
      (∫ τ, (U τ - U a) * β τ ∂μI) + ∫ τ, α τ * (V τ - V a) ∂μI := by
    rw [← htot, ← hI1, ← hI2, ← integral_add hF1_int hF2_int]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ T1 <;> simp [hp]
  have hint_Ua_β : Integrable (fun τ ↦ U a * β τ) μI := hβI.const_mul (U a)
  have hint_α_Va : Integrable (fun τ ↦ α τ * V a) μI := hαI.mul_const (V a)
  have hdecomp : (fun τ ↦ U τ * β τ + α τ * V τ) =
      ((fun τ ↦ (U τ - U a) * β τ) + fun τ ↦ U a * β τ) +
        ((fun τ ↦ α τ * (V τ - V a)) + fun τ ↦ α τ * V a) :=
    funext fun τ ↦ by dsimp only [Pi.add_apply]; ring
  have hint_full : Integrable (fun τ ↦ U τ * β τ + α τ * V τ) μI := by
    rw [hdecomp]
    exact (hint_term1.add hint_Ua_β).add (hint_term2.add hint_α_Va)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint_full, ?_⟩
  have hUa_int : ∫ τ, U a * β τ ∂μI = U a * (V b - V a) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hab, ← hV b ⟨hab, le_rfl⟩]
  have hVa_int : ∫ τ, α τ * V a ∂μI = (U b - U a) * V a := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hab, ← hU b ⟨hab, le_rfl⟩]
  rw [intervalIntegral.integral_of_le hab]
  have hint_eq : ∫ τ, (U τ * β τ + α τ * V τ) ∂μI =
      ((∫ τ, (U τ - U a) * β τ ∂μI) + U a * (V b - V a)) +
        ((∫ τ, α τ * (V τ - V a) ∂μI) + (U b - U a) * V a) := by
    have h12 : Integrable (fun τ ↦ (U τ - U a) * β τ + U a * β τ) μI :=
      hint_term1.add hint_Ua_β
    have h34 : Integrable (fun τ ↦ α τ * (V τ - V a) + α τ * V a) μI :=
      hint_term2.add hint_α_Va
    have hcongr : ∫ τ, (U τ * β τ + α τ * V τ) ∂μI =
        ∫ τ, (((U τ - U a) * β τ + U a * β τ) + (α τ * (V τ - V a) + α τ * V a)) ∂μI :=
      integral_congr_ae (Eventually.of_forall fun τ ↦ by ring)
    rw [hcongr, integral_add h12 h34,
      integral_add hint_term1 hint_Ua_β, integral_add hint_term2 hint_α_Va, hUa_int, hVa_int]
  linarith [hsplit, hint_eq]

/-- **Uniform Carleman-weighted $L^2(\Omega)$ slice bound for strong $H^{2,1}$ functions.**
Extends `integral_sq_mul_carlemanWeight_slice_le` from $C^2$ functions at $t = t_0$ to arbitrary
`IsParabolicStrongH21Dirichlet` functions $z$ and *every* slice $t \in [t_0 - \delta, t_0 + \delta]$
via 1D Fubini integration by parts on Lebesgue primitives. -/
theorem integral_sq_mul_carlemanWeight_slice_le_of_strongH21
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {lam β δ t₀ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hd : Continuous d) (hδ : 0 < δ) :
    ∃ K_t ≥ 0, ∀ s ≥ (1 : ℝ),
      ∀ Φ_end : ℝ, (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
      ∀ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z →
      ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      (∫ x in Ω, z (x, t) ^ 2 * carlemanWeight d lam β t₀ s x t) ≤
        ((1 + 2 * K_t) / s) *
          (∫ τ in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
            ((1 / s) * (deriv (fun u ↦ z (x, u)) τ ^ 2 + Δ (fun y ↦ z (y, τ)) x ^ 2) +
              s * ‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2 + s ^ 3 * z (x, τ) ^ 2) *
            carlemanWeight d lam β t₀ s x τ) +
        Real.exp (2 * s * Φ_end) * carlemanSliceEnergy z Ω (t₀ - δ) := by
  have hKI : IsCompact (closure Ω ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hΩ_bdd.isCompact_closure.prod isCompact_Icc
  have hφ_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      carlemanPhi d lam β t₀ p.1 p.2) := by
    simp only [carlemanPhi_apply]; fun_prop
  have hdtφ_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      -2 * lam * β * (p.2 - t₀) * carlemanPhi d lam β t₀ p.1 p.2) :=
    ((continuous_const.mul (continuous_snd.sub continuous_const)).mul hφ_cont)
  obtain ⟨K_t, hK_t, hKt_bd⟩ := exists_nonneg_bound_on_compact hKI hdtφ_cont
  refine ⟨K_t, hK_t, fun s hs1 Φ_end hΦ_end z hz t ht ↦ ?_⟩
  rcases isParabolicStrongH21Dirichlet_iff.mp hz with
    ⟨hz_meas, hdtz_meas, hgz_meas, hΔz_meas, hslice_int, hbulk_int, _, hftc_ae, _, _⟩
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hab_t : t₀ - δ ≤ t := ht.1
  have hab_right : t ≤ t₀ + δ := ht.2
  have hab_full : t₀ - δ ≤ t₀ + δ := by linarith
  have hw_cont := continuous_carlemanWeight hd lam β t₀ s
  obtain ⟨M_w, _, hMw_bd⟩ := exists_nonneg_bound_on_compact hKI hw_cont
  let g' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    (2 * z p * deriv (fun u ↦ z (p.1, u)) p.2 +
      2 * s * (-2 * lam * β * (p.2 - t₀) * carlemanPhi d lam β t₀ p.1 p.2) * z p ^ 2) *
      carlemanWeight d lam β t₀ s p.1 p.2
  let L_z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    ((1 / s) * (deriv (fun u ↦ z (p.1, u)) p.2 ^ 2 + Δ (fun y ↦ z (y, p.2)) p.1 ^ 2) +
      s * ‖gradient (fun y ↦ z (y, p.2)) p.1‖ ^ 2 + s ^ 3 * z p ^ 2) *
      carlemanWeight d lam β t₀ s p.1 p.2
  have hg'_meas : Measurable g' :=
    ((((measurable_const.mul hz_meas).mul hdtz_meas).add
      ((measurable_const.mul hdtφ_cont.measurable).mul (hz_meas.pow_const 2))).mul
      hw_cont.measurable)
  have hLz_meas : Measurable L_z :=
    ((((measurable_const.mul ((hdtz_meas.pow_const 2).add (hΔz_meas.pow_const 2))).add
      (measurable_const.mul (hgz_meas.norm.pow_const 2))).add
      (measurable_const.mul (hz_meas.pow_const 2))).mul hw_cont.measurable)
  have hg'_int_box : IntegrableOn g' (Ω ×ˢ Icc (t₀ - δ) (t₀ + δ)) volume := by
    refine (hbulk_int.const_mul ((1 + 2 * s * K_t) * M_w)).mono' hg'_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (hΩ_open.measurableSet.prod measurableSet_Icc)).mpr
      (Eventually.of_forall fun ⟨x, τ⟩ ⟨hx, hτ⟩ ↦ ?_)
    have hw_nn : 0 ≤ carlemanWeight d lam β t₀ s x τ := (carlemanWeight_pos d lam β t₀ s x τ).le
    have hw_le : carlemanWeight d lam β t₀ s x τ ≤ M_w :=
      (le_abs_self _).trans (hMw_bd ⟨x, τ⟩ ⟨subset_closure hx, hτ⟩)
    have hkt_le : |-2 * lam * β * (τ - t₀) * carlemanPhi d lam β t₀ x τ| ≤ K_t :=
      hKt_bd ⟨x, τ⟩ ⟨subset_closure hx, hτ⟩
    have h2z : |2 * z (x, τ) * deriv (fun u ↦ z (x, u)) τ| ≤
        z (x, τ) ^ 2 + deriv (fun u ↦ z (x, u)) τ ^ 2 := by
      rw [abs_le]; constructor <;>
        nlinarith [sq_nonneg (z (x, τ) - deriv (fun u ↦ z (x, u)) τ),
          sq_nonneg (z (x, τ) + deriv (fun u ↦ z (x, u)) τ)]
    have h2kt : |2 * s * (-2 * lam * β * (τ - t₀) * carlemanPhi d lam β t₀ x τ) * z (x, τ) ^ 2| ≤
        2 * s * K_t * z (x, τ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hs_pos,
        abs_of_nonneg (sq_nonneg (z (x, τ)))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkt_le (by positivity)) (sq_nonneg _)
    have hsum_abs : |2 * z (x, τ) * deriv (fun u ↦ z (x, u)) τ +
          2 * s * (-2 * lam * β * (τ - t₀) * carlemanPhi d lam β t₀ x τ) * z (x, τ) ^ 2| ≤
        z (x, τ) ^ 2 + deriv (fun u ↦ z (x, u)) τ ^ 2 + 2 * s * K_t * z (x, τ) ^ 2 :=
      (abs_add_le _ _).trans (add_le_add h2z h2kt)
    have hextra1 : 0 ≤ ‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2 + Δ (fun y ↦ z (y, τ)) x ^ 2 := by
      positivity
    have hextra2 : 0 ≤ 2 * s * K_t * (‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2 +
        deriv (fun u ↦ z (x, u)) τ ^ 2 + Δ (fun y ↦ z (y, τ)) x ^ 2) := by positivity
    have hdom_left : |2 * z (x, τ) * deriv (fun u ↦ z (x, u)) τ +
          2 * s * (-2 * lam * β * (τ - t₀) * carlemanPhi d lam β t₀ x τ) * z (x, τ) ^ 2| ≤
        (1 + 2 * s * K_t) * (z (x, τ) ^ 2 + ‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2 +
          deriv (fun u ↦ z (x, u)) τ ^ 2 + Δ (fun y ↦ z (y, τ)) x ^ 2) := by
      linarith [hsum_abs, hextra1, hextra2]
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
    exact (mul_le_mul hdom_left hw_le hw_nn (by positivity)).trans_eq (by ring)
  have hLz_int_box : IntegrableOn L_z (Ω ×ˢ Icc (t₀ - δ) (t₀ + δ)) volume := by
    refine (hbulk_int.const_mul ((1 / s + s + s ^ 3) * M_w)).mono' hLz_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (hΩ_open.measurableSet.prod measurableSet_Icc)).mpr
      (Eventually.of_forall fun ⟨x, τ⟩ ⟨hx, hτ⟩ ↦ ?_)
    have hw_nn : 0 ≤ carlemanWeight d lam β t₀ s x τ := (carlemanWeight_pos d lam β t₀ s x τ).le
    have hw_le : carlemanWeight d lam β t₀ s x τ ≤ M_w :=
      (le_abs_self _).trans (hMw_bd ⟨x, τ⟩ ⟨subset_closure hx, hτ⟩)
    dsimp only [L_z]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hextra : 0 ≤ (s + s ^ 3) * (deriv (fun u ↦ z (x, u)) τ ^ 2 + Δ (fun y ↦ z (y, τ)) x ^ 2) +
        (1 / s + s ^ 3) * ‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2 +
        (1 / s + s) * z (x, τ) ^ 2 := by positivity
    have hdom_l : (1 / s) * (deriv (fun u ↦ z (x, u)) τ ^ 2 + Δ (fun y ↦ z (y, τ)) x ^ 2) +
          s * ‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2 + s ^ 3 * z (x, τ) ^ 2 ≤
        (1 / s + s + s ^ 3) * (z (x, τ) ^ 2 + ‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2 +
          deriv (fun u ↦ z (x, u)) τ ^ 2 + Δ (fun y ↦ z (y, τ)) x ^ 2) := by
      linarith [hextra]
    exact (mul_le_mul hdom_l hw_le hw_nn (by positivity)).trans_eq (by ring)
  have hg'_prod : Integrable g' ((volume.restrict Ω).prod (volume.restrict (Ioc (t₀ - δ) t))) := by
    rw [Measure.prod_restrict]
    exact hg'_int_box.mono_set (prod_mono Subset.rfl (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right hab_right)))
  have hLz_prod_full : Integrable L_z
      ((volume.restrict Ω).prod (volume.restrict (Ioc (t₀ - δ) (t₀ + δ)))) := by
    rw [Measure.prod_restrict]
    exact hLz_int_box.mono_set (prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hLz_prod_sub : Integrable L_z
      ((volume.restrict Ω).prod (volume.restrict (Ioc (t₀ - δ) t))) := by
    rw [Measure.prod_restrict]
    exact hLz_int_box.mono_set (prod_mono Subset.rfl (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right hab_right)))
  have hslice_w_int : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ),
      IntegrableOn (fun x ↦ z (x, τ) ^ 2 * carlemanWeight d lam β t₀ s x τ) Ω volume := by
    intro τ hτ
    refine ((hslice_int τ hτ).1.mul_const M_w).mono'
      (((hz_meas.comp (measurable_id.prodMk measurable_const)).pow_const 2).mul
        (hw_cont.comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable ?_
    refine (ae_restrict_iff' hΩ_open.measurableSet).mpr (Eventually.of_forall fun x hx ↦ ?_)
    have hw_nn := (carlemanWeight_pos d lam β t₀ s x τ).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn)]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hMw_bd ⟨x, τ⟩ ⟨subset_closure hx, hτ⟩)) (sq_nonneg _)
  have hftc_swap : (∫ x in Ω, z (x, t) ^ 2 * carlemanWeight d lam β t₀ s x t) -
      (∫ x in Ω, z (x, t₀ - δ) ^ 2 * carlemanWeight d lam β t₀ s x (t₀ - δ)) =
      ∫ τ in (t₀ - δ)..t, ∫ x in Ω, g' (x, τ) := by
    rw [← integral_sub (hslice_w_int t ht) (hslice_w_int (t₀ - δ) ⟨le_rfl, hab_full⟩),
      intervalIntegral.integral_of_le hab_t,
      ← MeasureTheory.integral_integral_swap hg'_prod]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hftc_ae] with x _ ⟨hdz_ii_full, hdz_ftc⟩
    have hdz_ii : IntervalIntegrable (fun τ ↦ deriv (fun u ↦ z (x, u)) τ) volume (t₀ - δ) t :=
      hdz_ii_full.mono_set
        (uIcc_of_le hab_t ▸ uIcc_of_le hab_full ▸ Icc_subset_Icc_right hab_right)
    have hdz_sub : ∀ τ ∈ Icc (t₀ - δ) t,
        z (x, τ) - z (x, t₀ - δ) = ∫ u in (t₀ - δ)..τ, deriv (fun r ↦ z (x, r)) u :=
      fun τ hτ ↦ hdz_ftc τ ⟨hτ.1, hτ.2.trans hab_right⟩
    obtain ⟨hz2_ii, hz2_eq⟩ : IntervalIntegrable
          (fun τ ↦ 2 * z (x, τ) * deriv (fun u ↦ z (x, u)) τ) volume (t₀ - δ) t ∧
        ∀ τ ∈ Icc (t₀ - δ) t, z (x, τ) ^ 2 - z (x, t₀ - δ) ^ 2 =
          ∫ u in (t₀ - δ)..τ, 2 * z (x, u) * deriv (fun r ↦ z (x, r)) u := by
      have h1 := (intervalIntegral_primitive_ibp hab_t hdz_ii hdz_ii hdz_sub hdz_sub).1
      refine ⟨h1.congr fun τ _ ↦ by ring, fun τ hτ ↦ ?_⟩
      have hdz_τ : IntervalIntegrable (fun u ↦ deriv (fun r ↦ z (x, r)) u) volume (t₀ - δ) τ :=
        hdz_ii.mono_set (uIcc_of_le hτ.1 ▸ uIcc_of_le hab_t ▸ Icc_subset_Icc_right hτ.2)
      have h2 := (intervalIntegral_primitive_ibp hτ.1 hdz_τ hdz_τ
        (fun u hu ↦ hdz_sub u ⟨hu.1, hu.2.trans hτ.2⟩)
        (fun u hu ↦ hdz_sub u ⟨hu.1, hu.2.trans hτ.2⟩)).2
      calc z (x, τ) ^ 2 - z (x, t₀ - δ) ^ 2
          = z (x, τ) * z (x, τ) - z (x, t₀ - δ) * z (x, t₀ - δ) := by ring
        _ = ∫ u in (t₀ - δ)..τ, (z (x, u) * deriv (fun r ↦ z (x, r)) u +
              deriv (fun r ↦ z (x, r)) u * z (x, u)) := h2
        _ = ∫ u in (t₀ - δ)..τ, 2 * z (x, u) * deriv (fun r ↦ z (x, r)) u :=
              intervalIntegral.integral_congr fun u _ ↦ by ring
    let dw : ℝ → ℝ := fun τ ↦
      2 * s * (-2 * lam * β * (τ - t₀) * carlemanPhi d lam β t₀ x τ) *
        carlemanWeight d lam β t₀ s x τ
    have hdw_cont : Continuous dw :=
      ((continuous_const.mul (hdtφ_cont.comp (continuous_const.prodMk continuous_id))).mul
        (hw_cont.comp (continuous_const.prodMk continuous_id)))
    have hdw_deriv : ∀ u, HasDerivAt (carlemanWeight d lam β t₀ s x) (dw u) u := fun u ↦ by
      have h1 : HasDerivAt (fun r ↦ lam * (d x - β * (r - t₀) ^ 2))
          (-2 * lam * β * (u - t₀)) u := by
        have hp := (((hasDerivAt_id' u).sub_const t₀).pow 2).const_mul β
        exact ((hasDerivAt_const u (d x)).sub hp).const_mul lam |>.congr_deriv (by ring)
      have h2 : HasDerivAt (carlemanPhi d lam β t₀ x)
          (-2 * lam * β * (u - t₀) * carlemanPhi d lam β t₀ x u) u := by
        rw [show carlemanPhi d lam β t₀ x = fun r ↦ Real.exp (lam * (d x - β * (r - t₀) ^ 2)) from
          funext fun r ↦ carlemanPhi_apply _ _ _ _ _ _]
        exact h1.exp.congr_deriv (by dsimp only; ring)
      rw [show carlemanWeight d lam β t₀ s x = fun r ↦ Real.exp (2 * s * carlemanPhi d lam β t₀ x r)
        from funext fun r ↦ carlemanWeight_apply _ _ _ _ _ _ _]
      exact (h2.const_mul (2 * s)).exp.congr_deriv (by simp only [dw, carlemanWeight_apply]; ring)
    have hw_ftc : ∀ τ ∈ Icc (t₀ - δ) t,
        carlemanWeight d lam β t₀ s x τ - carlemanWeight d lam β t₀ s x (t₀ - δ) =
          ∫ u in (t₀ - δ)..τ, dw u := fun τ _ ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hdw_deriv u)
        (hdw_cont.intervalIntegrable (t₀ - δ) τ)).symm
    have hibp := (intervalIntegral_primitive_ibp hab_t hz2_ii
      (hdw_cont.intervalIntegrable (t₀ - δ) t) hz2_eq hw_ftc).2
    rw [← intervalIntegral.integral_of_le hab_t, hibp]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [dw, g']; ring
  have hend_le : (∫ x in Ω, z (x, t₀ - δ) ^ 2 * carlemanWeight d lam β t₀ s x (t₀ - δ)) ≤
      Real.exp (2 * s * Φ_end) * carlemanSliceEnergy z Ω (t₀ - δ) := by
    have hSE_int : IntegrableOn (fun x ↦ z (x, t₀ - δ) ^ 2 +
        ‖gradient (fun y ↦ z (y, t₀ - δ)) x‖ ^ 2) Ω volume :=
      (hslice_int (t₀ - δ) ⟨le_rfl, hab_full⟩).1.add (hslice_int (t₀ - δ) ⟨le_rfl, hab_full⟩).2
    rw [carlemanSliceEnergy_apply, ← integral_const_mul]
    refine setIntegral_mono_on (hslice_w_int (t₀ - δ) ⟨le_rfl, hab_full⟩)
      (hSE_int.const_mul _) hΩ_open.measurableSet fun x hx ↦ ?_
    have hφ_le : carlemanPhi d lam β t₀ x (t₀ - δ) ≤ Φ_end := by
      rw [carlemanPhi_sub_eq_add]; exact hΦ_end x (subset_closure hx)
    have hw_le : carlemanWeight d lam β t₀ s x (t₀ - δ) ≤ Real.exp (2 * s * Φ_end) := by
      rw [carlemanWeight_apply]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc z (x, t₀ - δ) ^ 2 * carlemanWeight d lam β t₀ s x (t₀ - δ)
        ≤ z (x, t₀ - δ) ^ 2 * Real.exp (2 * s * Φ_end) :=
          mul_le_mul_of_nonneg_left hw_le (sq_nonneg _)
      _ ≤ Real.exp (2 * s * Φ_end) *
          (z (x, t₀ - δ) ^ 2 + ‖gradient (fun y ↦ z (y, t₀ - δ)) x‖ ^ 2) := by
          have := mul_nonneg (Real.exp_pos (2 * s * Φ_end)).le
            (sq_nonneg ‖gradient (fun y ↦ z (y, t₀ - δ)) x‖)
          linarith
  have hpt_g' : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Ω,
      g' (x, τ) ≤ ((1 + 2 * K_t) / s) * L_z (x, τ) := by
    intro τ hτ x hx
    have h1 : 2 * z (x, τ) * deriv (fun u ↦ z (x, u)) τ ≤
        (1 / s) ^ 2 * deriv (fun u ↦ z (x, u)) τ ^ 2 + s ^ 2 * z (x, τ) ^ 2 := by
      have hsq := sq_nonneg ((1 / s) * deriv (fun u ↦ z (x, u)) τ - s * z (x, τ))
      have hid : (1 / s) * s = 1 := div_mul_cancel₀ 1 hs_pos.ne'
      have hexp : ((1 / s) * deriv (fun u ↦ z (x, u)) τ - s * z (x, τ)) ^ 2 =
          (1 / s) ^ 2 * deriv (fun u ↦ z (x, u)) τ ^ 2 -
            2 * ((1 / s) * s) * (z (x, τ) * deriv (fun u ↦ z (x, u)) τ) + s ^ 2 * z (x, τ) ^ 2 := by
        ring
      rw [hid] at hexp; linarith
    have h2 : 2 * s * (-2 * lam * β * (τ - t₀) * carlemanPhi d lam β t₀ x τ) * z (x, τ) ^ 2 ≤
        2 * K_t * s ^ 2 * z (x, τ) ^ 2 := by
      have hkt : -2 * lam * β * (τ - t₀) * carlemanPhi d lam β t₀ x τ ≤ K_t :=
        (le_abs_self _).trans (hKt_bd ⟨x, τ⟩ ⟨subset_closure hx, hτ⟩)
      have hle_s : 2 * s * (-2 * lam * β * (τ - t₀) * carlemanPhi d lam β t₀ x τ) ≤
          2 * K_t * s ^ 2 := by
        have hm1 : 2 * s * (-2 * lam * β * (τ - t₀) * carlemanPhi d lam β t₀ x τ) ≤
            2 * s * K_t := mul_le_mul_of_nonneg_left hkt (by positivity)
        have hm2 : s ≤ s ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hm2 hK_t]
      exact mul_le_mul_of_nonneg_right hle_s (sq_nonneg (z (x, τ)))
    have hcore : 2 * z (x, τ) * deriv (fun u ↦ z (x, u)) τ +
          2 * s * (-2 * lam * β * (τ - t₀) * carlemanPhi d lam β t₀ x τ) * z (x, τ) ^ 2 ≤
        ((1 + 2 * K_t) / s) * ((1 / s) * (deriv (fun u ↦ z (x, u)) τ ^ 2 +
            Δ (fun y ↦ z (y, τ)) x ^ 2) +
          s * ‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2 + s ^ 3 * z (x, τ) ^ 2) := by
      have hrew : ((1 + 2 * K_t) / s) * ((1 / s) * (deriv (fun u ↦ z (x, u)) τ ^ 2 +
            Δ (fun y ↦ z (y, τ)) x ^ 2) +
          s * ‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2 + s ^ 3 * z (x, τ) ^ 2) =
        (1 / s) ^ 2 * deriv (fun u ↦ z (x, u)) τ ^ 2 + s ^ 2 * z (x, τ) ^ 2 +
          2 * K_t * s ^ 2 * z (x, τ) ^ 2 +
          (2 * K_t / s ^ 2) * deriv (fun u ↦ z (x, u)) τ ^ 2 +
          ((1 + 2 * K_t) / s ^ 2) * Δ (fun y ↦ z (y, τ)) x ^ 2 +
          (1 + 2 * K_t) * ‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2 := by field_simp; ring
      have hr : 0 ≤ (2 * K_t / s ^ 2) * deriv (fun u ↦ z (x, u)) τ ^ 2 +
          ((1 + 2 * K_t) / s ^ 2) * Δ (fun y ↦ z (y, τ)) x ^ 2 +
          (1 + 2 * K_t) * ‖gradient (fun y ↦ z (y, τ)) x‖ ^ 2 := by positivity
      linarith
    dsimp only [g', L_z]
    have hmul := mul_le_mul_of_nonneg_right hcore (carlemanWeight_pos d lam β t₀ s x τ).le
    linarith
  have hLz_ii_full : IntervalIntegrable (fun τ ↦ ∫ x in Ω, L_z (x, τ)) volume (t₀ - δ) (t₀ + δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab_full).mpr hLz_prod_full.integral_prod_right
  have hLz_ii_sub : IntervalIntegrable (fun τ ↦ ∫ x in Ω, L_z (x, τ)) volume (t₀ - δ) t :=
    hLz_ii_full.mono_set (uIcc_of_le hab_t ▸ uIcc_of_le hab_full ▸ Icc_subset_Icc_right hab_right)
  have hLz_ii_rem : IntervalIntegrable (fun τ ↦ ∫ x in Ω, L_z (x, τ)) volume t (t₀ + δ) :=
    hLz_ii_full.mono_set (uIcc_of_le hab_right ▸ uIcc_of_le hab_full ▸ Icc_subset_Icc_left hab_t)
  have hhalf_le : (∫ τ in (t₀ - δ)..t, ∫ x in Ω, g' (x, τ)) ≤
      ((1 + 2 * K_t) / s) * (∫ τ in (t₀ - δ)..t, ∫ x in Ω, L_z (x, τ)) := by
    rw [intervalIntegral.integral_of_le hab_t, intervalIntegral.integral_of_le hab_t,
      ← integral_const_mul]
    refine integral_mono_ae hg'_prod.integral_prod_right
      (hLz_prod_sub.integral_prod_right.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hg'_prod.prod_left_ae,
      hLz_prod_sub.prod_left_ae] with τ hτ hg_i hL_i
    rw [← integral_const_mul]
    exact setIntegral_mono_on hg_i (hL_i.const_mul _) hΩ_open.measurableSet fun x hx ↦
      hpt_g' τ ⟨hτ.1.le, hτ.2.trans hab_right⟩ x hx
  have hrem_nn : 0 ≤ ∫ τ in t..(t₀ + δ), ∫ x in Ω, L_z (x, τ) :=
    intervalIntegral.integral_nonneg hab_right fun τ _ ↦ setIntegral_nonneg_of_ae
      (Eventually.of_forall fun x ↦ by
        dsimp only [L_z]; have := carlemanWeight_pos d lam β t₀ s x τ; positivity)
  have hsplit_Lz := (intervalIntegral.integral_add_adjacent_intervals hLz_ii_sub hLz_ii_rem).symm
  have hfull_le : ((1 + 2 * K_t) / s) * (∫ τ in (t₀ - δ)..t, ∫ x in Ω, L_z (x, τ)) ≤
      ((1 + 2 * K_t) / s) * (∫ τ in (t₀ - δ)..(t₀ + δ), ∫ x in Ω, L_z (x, τ)) := by
    rw [hsplit_Lz]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  dsimp only [L_z] at hfull_le
  linarith [hftc_swap, hend_le, hhalf_le, hfull_le]

end StrongH21

/-! ### Weight-Free Exterior-Center Carleman and Inverse Source Stability -/

section ExteriorCenter

variable {n : ℕ}

/-- **Canonical exterior-center radial Carleman weight phase**
$d_{x_0}(x) = \frac{1}{2}\|x - x_0\|^2$. For any $x_0 \notin \overline{\Omega}$, its gradient
$\nabla d_{x_0}(x) = x - x_0$ is strictly bounded away from zero on $\overline{\Omega}$. -/
def exteriorRadialWeight (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2

/-- Definitional unfolding of `exteriorRadialWeight`. -/
theorem exteriorRadialWeight_def (x₀ : EuclideanSpace ℝ (Fin n)) :
    exteriorRadialWeight x₀ = fun x ↦ (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 := by rfl

@[simp, grind =]
theorem exteriorRadialWeight_apply (x₀ x : EuclideanSpace ℝ (Fin n)) :
    exteriorRadialWeight x₀ x = (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 := by rfl

/-- `exteriorRadialWeight x₀` is $C^\infty$ on $\mathbb{R}^n$. -/
theorem contDiff_exteriorRadialWeight {k : WithTop ℕ∞} (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k (exteriorRadialWeight x₀) := by
  have hfun : exteriorRadialWeight x₀ = fun x ↦ (1 / 2 : ℝ) * ⟪x - x₀, x - x₀⟫_ℝ :=
    funext fun x ↦ by simp [exteriorRadialWeight]
  rw [hfun]
  exact contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
    (contDiff_id.sub contDiff_const))

/-- Exact Euclidean gradient of `exteriorRadialWeight`:
$\nabla d_{x_0}(x) = x - x_0$. -/
@[simp, grind =]
theorem gradient_exteriorRadialWeight (x₀ x : EuclideanSpace ℝ (Fin n)) :
    gradient (exteriorRadialWeight x₀) x = x - x₀ := by
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hsq : HasFDerivAt (fun y ↦ ⟪y - x₀, y - x₀⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • (x - x₀))) x := by
    refine (hg.inner ℝ hg).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, real_inner_comm (x - x₀) v]
    ring
  have hhalf : HasGradientAt (exteriorRadialWeight x₀) (x - x₀) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : exteriorRadialWeight x₀ = fun y ↦ (1 / 2 : ℝ) * ⟪y - x₀, y - x₀⟫_ℝ :=
      funext fun y ↦ by simp [exteriorRadialWeight]
    rw [hfun]
    refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    ring
  exact hhalf.gradient

private lemma exists_lower_bound_exteriorRadialWeight {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hΩ_bdd : Bornology.IsBounded Ω) (hx₀ : x₀ ∉ closure Ω) :
    ∃ c_d > 0, ∀ x ∈ closure Ω, c_d ≤ ‖gradient (exteriorRadialWeight x₀) x‖ := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ (by simp at hx : False).elim⟩
  obtain ⟨x_m, hx_m_mem, hx_m_min⟩ := hΩ_bdd.isCompact_closure.exists_isMinOn
    (hΩ_ne.mono subset_closure) (continuous_id.sub continuous_const).norm.continuousOn
  have hne : x_m ≠ x₀ := fun h ↦ hx₀ (h ▸ hx_m_mem)
  refine ⟨‖x_m - x₀‖, norm_sub_pos_iff.mpr hne, fun x hx ↦ ?_⟩
  rw [gradient_exteriorRadialWeight]
  exact hx_m_min hx

/-- **Weight-free global parabolic Carleman estimate for an exterior center
$x_0 \notin \overline{\Omega}$.**
Requires no user-supplied weight function $d$ or lower bound $c_d$: on any smooth bounded domain
$\Omega \subset \mathbb{R}^n$ with $\langle x - x_0, \nu(x) \rangle \le 0$ almost everywhere on
$\partial\Omega \setminus \Gamma$, the perturbed Carleman estimate holds with canonical radial
phase `exteriorRadialWeight x₀`. -/
theorem parabolic_carleman_estimate_exteriorCenter
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {β δ t₀ B C₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hx₀ : x₀ ∉ closure Ω)
    (hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ Γ →
      ⟪x - x₀, D.outwardNormal x⟫_ℝ ≤ 0)
    (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₁ > 0, ∃ C' > 0, ∀ s ≥ s₁,
      ∀ Φ_end : ℝ,
      (∀ x ∈ closure Ω, carlemanPhi (exteriorRadialWeight x₀) lam β t₀ x (t₀ + δ) ≤ Φ_end) →
      ∀ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, ContDiff ℝ 2 z →
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω, z (x, t) = 0) →
      (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
          ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
            s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
          carlemanWeight (exteriorRadialWeight x₀) lam β t₀ s x t) ≤
        C' * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
            parabolicLinearOp b c z x t ^ 2 *
              carlemanWeight (exteriorRadialWeight x₀) lam β t₀ s x t) +
          C' * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
              ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
              carlemanWeight (exteriorRadialWeight x₀) lam β t₀ s x t ∂D.boundaryMeasure) +
          C' * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
            (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
  obtain ⟨c_d, hc_d, hgrad_d⟩ := exists_lower_bound_exteriorRadialWeight hΩ.isBounded hx₀
  exact parabolic_carleman_estimate_perturbed_of_smoothDomain hΩ hGG hΓ_sub hΓ_meas
    (contDiff_exteriorRadialWeight x₀) hc_d hgrad_d
    (hΓ_sign.mono fun x hx hmem ↦ by rw [gradient_exteriorRadialWeight]; exact hx hmem)
    hδ hb_meas hc_meas hb_bd hc_bd

/-- **Completely weight-free conditional H\"older stability for parabolic inverse source problems.**
On any smooth bounded domain $\Omega \subset \mathbb{R}^n$ (of arbitrary dimension and topology),
given any exterior point $x_0 \notin \overline{\Omega}$ whose unilluminated boundary
$\{x \in \partial\Omega : \langle x - x_0, \nu(x) \rangle > 0\}$ is contained in $\Gamma$ up to a
`D.boundaryMeasure`-null set, every measurable subdomain $\Omega_0 \subseteq \Omega$ enjoys
conditional H\"older stability with an automatically constructed exponent $\kappa \in (0, 1)$ —
with no weight $d$, lower bound $c_d$, Carleman parameters $(\beta, \lambda, \Phi)$, or boundary
normal-alignment assumption in the statement. -/
theorem parabolic_inverse_source_holder_stability_exteriorCenter
    {Ω Ω₀ Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ t₀ B C₀ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hΩ₀_sub : Ω₀ ⊆ Ω) (hΩ₀_meas : MeasurableSet Ω₀)
    (hx₀ : x₀ ∉ closure Ω)
    (hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ Γ →
      ⟪x - x₀, D.outwardNormal x⟫_ℝ ≤ 0)
    (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀) (hr₀ : 0 < r₀) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∃ C_stab > 0,
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (ρ : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
        (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (M D_Γ D₀ : ℝ),
        0 ≤ M → 0 ≤ D_Γ → 0 ≤ D₀ →
        Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume → Measurable R_t →
        IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
        (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
        Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume →
        (∫ x in Ω, g₀ x ^ 2) ≤ D₀ ^ 2 → ContDiff ℝ 2 z →
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω, z (x, t) = 0) →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
          parabolicLinearOp b c z x t = R_t (x, t) * f x) →
        (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
        carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ) ≤ M ^ 2 →
        (∫ x in Ω₀, f x ^ 2) ≤ M ^ 2 →
        (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) ≤
            D_Γ ^ 2 →
        Real.sqrt (∫ x in Ω₀, f x ^ 2) ≤ C_stab * M ^ (1 - κ) * (D_Γ + D₀) ^ κ := by
  obtain ⟨c_d, hc_d, hgrad_d⟩ := exists_lower_bound_exteriorRadialWeight hΩ.isBounded hx₀
  exact parabolic_inverse_source_holder_stability_auto (M_R := M_R) hΩ hGG hΓ_sub hΓ_meas
    hΩ₀_sub hΩ₀_meas (contDiff_exteriorRadialWeight x₀) hc_d hgrad_d
    (hΓ_sign.mono fun x hx hmem ↦ by rw [gradient_exteriorRadialWeight]; exact hx hmem)
    hδ hb_meas hc_meas hb_bd hc_bd hr₀

/-- **Weight-free global uniqueness for parabolic inverse source problems on smooth domains.**
Under the hypotheses of `parabolic_inverse_source_holder_stability_exteriorCenter` with
$\Omega_0 = \Omega$, vanishing lateral Neumann data on $\Gamma$ and $L^2$-vanishing slice error
$g_0$ imply $\int_\Omega f(x)^2\,dx = 0$. -/
theorem parabolic_inverse_source_uniqueness_exteriorCenter
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {δ t₀ B C₀ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hx₀ : x₀ ∉ closure Ω)
    (hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ Γ →
      ⟪x - x₀, D.outwardNormal x⟫_ℝ ≤ 0)
    (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀) (hr₀ : 0 < r₀) :
    ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
      (ρ : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume → Measurable R_t →
      IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
      (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
      (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
      Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume →
      (∫ x in Ω, g₀ x ^ 2) = 0 → ContDiff ℝ 2 z →
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω, z (x, t) = 0) →
      (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        parabolicLinearOp b c z x t = R_t (x, t) * f x) →
      (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
      (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
        ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) = 0 →
      (∫ x in Ω, f x ^ 2) = 0 := by
  obtain ⟨κ, hκ, C_stab, _, hstab⟩ :=
    parabolic_inverse_source_holder_stability_exteriorCenter (M_R := M_R) hΩ hGG hΓ_sub hΓ_meas
      Subset.rfl hΩ.isOpen.measurableSet hx₀ hΓ_sign hδ hb_meas hc_meas hb_bd hc_bd hr₀
  intro f R_t ρ g₀ z hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i hg₀_z hz hbc hpde hinit hΓ_z
  let E_tot : ℝ := carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ) +
    ∫ x in Ω, f x ^ 2
  have hf_nn : 0 ≤ ∫ x in Ω, f x ^ 2 :=
    setIntegral_nonneg hΩ.isOpen.measurableSet fun x _ ↦ sq_nonneg (f x)
  have hE_nn : 0 ≤ E_tot := add_nonneg (add_nonneg
    (carlemanSliceEnergy_nonneg z Ω (t₀ - δ)) (carlemanSliceEnergy_nonneg z Ω (t₀ + δ))) hf_nn
  let M : ℝ := Real.sqrt E_tot
  have hM_sq : M ^ 2 = E_tot := Real.sq_sqrt hE_nn
  have hle := hstab f R_t ρ g₀ z M 0 0 (Real.sqrt_nonneg _) le_rfl le_rfl
    hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i (by linarith [hg₀_z]) hz hbc hpde hinit
    (by linarith) (by linarith [carlemanSliceEnergy_nonneg z Ω (t₀ - δ),
      carlemanSliceEnergy_nonneg z Ω (t₀ + δ)]) (by linarith [hΓ_z])
  rw [add_zero, Real.zero_rpow hκ.1.ne', mul_zero] at hle
  have hsqrt0 : Real.sqrt (∫ x in Ω, f x ^ 2) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
  exact (Real.sqrt_eq_zero hf_nn).mp hsqrt0

end ExteriorCenter

end TauCeti.PDE

