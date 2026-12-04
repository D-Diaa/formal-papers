module

public import PaperLib.Analysis.PDE.Homogenization.HomogenizedMatrix
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Periodic Elliptic Homogenization: Dirichlet Energies and Periodic Weak Averaging

Defines the heterogeneous and homogenized Dirichlet energies on $H^1(\Omega)$ and establishes the
multivariate $\mathbb{Z}^d$-periodic $L^2$-weak averaging lemmas under rapid spatial rescaling
$x \mapsto x / \varepsilon$ along arbitrary filters with $\varepsilon \to 0^+$:

1. **Heterogeneous and homogenized Dirichlet energies on $H^1(\Omega)$**:
   `heterogeneousDirichletEnergy` and `homogenizedDirichletEnergy`, together with integrability,
   positivity, coercivity/boundedness comparisons, domain monotonicity, and strong $H^1(\Omega)$
   continuity.
2. **Multivariate $\mathbb{Z}^d$-periodic $L^2$-weak averaging**:
   `memLp_comp_inv_smul_of_isBounded`, `eventually_norm_toLp_comp_inv_smul_le_of_isBounded`,
   `tendsto_integral_mul_periodic_inv_smul`, and `tendsto_setIntegral_inner_periodic_inv_smul`.

## Main declarations

- `PaperLib.PeriodicHomogenization.heterogeneousDirichletEnergy`,
  `PaperLib.PeriodicHomogenization.homogenizedDirichletEnergy`,
  `PaperLib.PeriodicHomogenization.integrable_heterogeneousDirichletEnergy`,
  `PaperLib.PeriodicHomogenization.integrable_homogenizedDirichletEnergy`,
  `PaperLib.PeriodicHomogenization.heterogeneousDirichletEnergy_nonneg`,
  `PaperLib.PeriodicHomogenization.homogenizedDirichletEnergy_nonneg`,
  `PaperLib.PeriodicHomogenization.homogenizedDirichletEnergy_bounds`,
  `PaperLib.PeriodicHomogenization.homogenizedDirichletEnergy_mono_domain`,
  `PaperLib.PeriodicHomogenization.continuous_homogenizedDirichletEnergy`.
- `PaperLib.PeriodicHomogenization.memLp_comp_inv_smul_of_isBounded`,
  `PaperLib.PeriodicHomogenization.eventually_norm_toLp_comp_inv_smul_le_of_isBounded`,
  `PaperLib.PeriodicHomogenization.tendsto_integral_mul_periodic_inv_smul`,
  `PaperLib.PeriodicHomogenization.tendsto_setIntegral_inner_periodic_inv_smul`.

## References

* D. Cioranescu and P. Donato, *An Introduction to Homogenization*, Oxford University Press,
  1999, doi:10.1093/oso/9780198565543.001.0001.
* L. Tartar, *The General Theory of Homogenization*, Springer, 2009,
  doi:10.1007/978-3-642-05195-1.
* A. Braides, *Gamma-Convergence for Beginners*, Oxford University Press, 2002,
  doi:10.1093/acprof:oso/9780198507840.001.0001.
* G. Nguetseng, "A general convergence result for a functional related to the theory of
  homogenization", *SIAM J. Math. Anal.* 20 (1989), no. 3, 608–623, doi:10.1137/0520043.
* G. Allaire, "Homogenization and two-scale convergence", *SIAM J. Math. Anal.* 23 (1992),
  no. 6, 1482–1518, doi:10.1137/0523084.
-/

public section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

namespace PaperLib.PeriodicHomogenization

/-! ### 1. Heterogeneous and Homogenized Dirichlet Energies on $H^1(\Omega)$ -/

section DirichletEnergies

variable {d : ℕ}

/-- The heterogeneous Dirichlet energy at scale $\varepsilon \in \mathbb{R}$ of a Sobolev function
$u \in H^1(\Omega)$ on an open set $\Omega \subset \mathbb{R}^d$:
$F_\varepsilon(u; \Omega) = \int_\Omega w(x / \varepsilon)\,\|\nabla u(x)\|^2\,\mathrm{d}x$. -/
@[expose] noncomputable def heterogeneousDirichletEnergy
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω 2) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w (ε⁻¹ • x) * ‖W1p.gradient u x‖ ^ 2

lemma heterogeneousDirichletEnergy_def
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω 2) :
    heterogeneousDirichletEnergy w ε Ω u =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w (ε⁻¹ • x) * ‖W1p.gradient u x‖ ^ 2 := rfl

/-- The homogenized Dirichlet energy of $u \in H^1(\Omega)$ on an open set
$\Omega \subset \mathbb{R}^d$:
$F_{\mathrm{hom}}(\Omega, u) = \int_\Omega \langle A_{\mathrm{hom}} \nabla u(x),
\nabla u(x) \rangle\,\mathrm{d}x$. -/
@[expose] noncomputable def homogenizedDirichletEnergy
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω 2) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ⟪homogenizedMatrix w (W1p.gradient u x), W1p.gradient u x⟫_ℝ

lemma homogenizedDirichletEnergy_def
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω 2) :
    homogenizedDirichletEnergy w Ω u =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪homogenizedMatrix w (W1p.gradient u x), W1p.gradient u x⟫_ℝ := rfl

private lemma quasiMeasurePreserving_inv_smul {ε : ℝ} (hε : 0 < ε) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ ε⁻¹ • x) volume volume := by
  refine ⟨(measurable_id.const_smul ε⁻¹).aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hε.ne'), finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_pos (pow_pos hε d)]
  exact Measure.smul_absolutelyContinuous

private lemma aestronglyMeasurable_comp_inv_smul {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : AEStronglyMeasurable f volume)
    {ε : ℝ} (hε : 0 < ε) :
    AEStronglyMeasurable (fun x ↦ f (ε⁻¹ • x)) volume :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_smul hε)

private lemma aestronglyMeasurable_coerciveWeight {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) : AEStronglyMeasurable w volume := by
  obtain ⟨hper, hmeas, α, β, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  have hint : IntegrableOn w (unitCubeIcc d) volume :=
    Integrable.of_bound hmeas β (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hα.trans_le (hbd y).1)]; exact (hbd y).2)
  exact (hper.locallyIntegrable_of_integrableOn_unitCube hint).aestronglyMeasurable

/-- Integrability of the heterogeneous Dirichlet integrand on $\Omega$ for $\varepsilon > 0$. -/
theorem integrable_heterogeneousDirichletEnergy {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) {ε : ℝ} (hε : 0 < ε)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    Integrable (fun x ↦ w (ε⁻¹ • x) * ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hw_meas : AEStronglyMeasurable (fun x ↦ w (ε⁻¹ • x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (aestronglyMeasurable_comp_inv_smul (aestronglyMeasurable_coerciveWeight hw) hε).restrict
  obtain ⟨_, _, α, β, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  refine ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.bdd_mul hw_meas (c := β)
    (ae_of_all _ fun x ↦ ?_)).congr (ae_of_all _ fun _ ↦ rfl)
  rw [Real.norm_eq_abs, abs_of_pos (hα.trans_le (hbd _).1)]; exact (hbd _).2

/-- Integrability of the homogenized Dirichlet integrand on $\Omega$. -/
theorem integrable_homogenizedDirichletEnergy (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    Integrable (fun x ↦ ⟪homogenizedMatrix w (W1p.gradient u x), W1p.gradient u x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let A := homogenizedMatrix w
  have hm : AEStronglyMeasurable (fun x ↦ ⟪A (W1p.gradient u x), W1p.gradient u x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (A.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient u))).inner
      (Lp.aestronglyMeasurable (W1p.gradient u))
  refine ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul ‖A‖).mono' hm
    (ae_of_all _ fun x ↦ ?_)
  calc ‖⟪A (W1p.gradient u x), W1p.gradient u x⟫_ℝ‖
      ≤ ‖A (W1p.gradient u x)‖ * ‖W1p.gradient u x‖ := norm_inner_le_norm _ _
    _ ≤ (‖A‖ * ‖W1p.gradient u x‖) * ‖W1p.gradient u x‖ :=
        mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ * ‖W1p.gradient u x‖ ^ 2 := by ring

/-- Nonnegativity of `heterogeneousDirichletEnergy` for a coercive periodic weight. -/
theorem heterogeneousDirichletEnergy_nonneg {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) (ε : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω 2) :
    0 ≤ heterogeneousDirichletEnergy w ε Ω u := by
  obtain ⟨_, _, α, _, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
  exact integral_nonneg fun x ↦ mul_nonneg (hα.le.trans (hbd _).1) (sq_nonneg _)

/-- Nonnegativity of `homogenizedDirichletEnergy`. -/
theorem homogenizedDirichletEnergy_nonneg (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    0 ≤ homogenizedDirichletEnergy w Ω u := by
  classical
  by_cases hw : IsCoercivePeriodicWeight w
  · refine integral_nonneg fun x ↦ ?_
    obtain ⟨_, _, α, _, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
    exact (mul_nonneg hα.le (sq_nonneg _)).trans
      ((mul_norm_sq_le_inv_integral_inv hw hα hbd (W1p.gradient u x)).trans
        (reuss_le_inner_homogenizedMatrix_self hw (W1p.gradient u x)))
  · simp [homogenizedDirichletEnergy_def, homogenizedMatrix_of_not_isCoercivePeriodicWeight hw]

/-- Coercivity and boundedness of `homogenizedDirichletEnergy` on $H^1(\Omega)$:
$\alpha \|\nabla u\|_{L^2(\Omega)}^2 \le F_{\mathrm{hom}}(\Omega, u) \le
\beta \|\nabla u\|_{L^2(\Omega)}^2$. -/
theorem homogenizedDirichletEnergy_bounds {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCoercivePeriodicWeight w) {α β : ℝ} (hα : 0 < α)
    (hbd : ∀ y, α ≤ w y ∧ w y ≤ β) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω 2) :
    α * ‖W1p.gradient u‖ ^ 2 ≤ homogenizedDirichletEnergy w Ω u ∧
      homogenizedDirichletEnergy w Ω u ≤ β * ‖W1p.gradient u‖ ^ 2 := by
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
  constructor
  · rw [← integral_const_mul]
    exact integral_mono ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul α)
      (integrable_homogenizedDirichletEnergy w Ω u) fun x ↦
      (mul_norm_sq_le_inv_integral_inv hw hα hbd (W1p.gradient u x)).trans
        (reuss_le_inner_homogenizedMatrix_self hw (W1p.gradient u x))
  · rw [← integral_const_mul]
    exact integral_mono (integrable_homogenizedDirichletEnergy w Ω u)
      ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul β) fun x ↦
      (inner_homogenizedMatrix_self_le_voigt hw (W1p.gradient u x)).trans
        (voigt_le_mul_norm_sq hw hbd (W1p.gradient u x))

/-- Domain monotonicity of `homogenizedDirichletEnergy` under open subset inclusion
$U \le \Omega$. -/
theorem homogenizedDirichletEnergy_mono_domain (w : EuclideanSpace ℝ (Fin d) → ℝ)
    {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hUΩ : U ≤ Ω) (u : W1p volume Ω 2) :
    homogenizedDirichletEnergy w U (W1p.restrictL hUΩ u) ≤ homogenizedDirichletEnergy w Ω u := by
  classical
  by_cases hw : IsCoercivePeriodicWeight w
  · obtain ⟨_, _, α, _, hα, _, hbd⟩ := (isCoercivePeriodicWeight_iff w).mp hw
    have hnn : ∀ ξ, 0 ≤ ⟪homogenizedMatrix w ξ, ξ⟫_ℝ := fun ξ ↦
      (mul_nonneg hα.le (sq_nonneg _)).trans
        ((mul_norm_sq_le_inv_integral_inv hw hα hbd ξ).trans
          (reuss_le_inner_homogenizedMatrix_self hw ξ))
    have hcongr : homogenizedDirichletEnergy w U (W1p.restrictL hUΩ u) =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
          ⟪homogenizedMatrix w (W1p.gradient u x), W1p.gradient u x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_restrictL_ae hUΩ u] with x hx
      change ⟪homogenizedMatrix w (W1p.gradient (W1p.restrictL hUΩ u) x),
        W1p.gradient (W1p.restrictL hUΩ u) x⟫_ℝ = _
      rw [hx]
    rw [hcongr, homogenizedDirichletEnergy_def]
    exact setIntegral_mono_set (integrable_homogenizedDirichletEnergy w Ω u)
      (ae_of_all _ fun x ↦ hnn (W1p.gradient u x))
      (Eventually.of_forall fun x hx ↦ hUΩ hx)
  · simp [homogenizedDirichletEnergy_def, homogenizedMatrix_of_not_isCoercivePeriodicWeight hw]

/-- Continuity of `homogenizedDirichletEnergy w Ω` in the strong $H^1(\Omega)$ norm. -/
theorem continuous_homogenizedDirichletEnergy (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Continuous (homogenizedDirichletEnergy w Ω) := by
  rw [continuous_iff_continuousAt]; intro u
  rw [Metric.continuousAt_iff]; intro ε hε
  let A := homogenizedMatrix w
  let C : ℝ := ‖A‖ + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := min 1 (ε / (C * (2 * ‖W1p.gradient u‖ + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun v hv ↦ ?_⟩
  have hgrad_le : ‖W1p.gradient v - W1p.gradient u‖ < δ := by
    rw [← W1p.gradient_sub]
    exact (W1p.norm_gradient_le (v - u)).trans_lt (by rwa [dist_eq_norm] at hv)
  have hdiff_eq : homogenizedDirichletEnergy w Ω v - homogenizedDirichletEnergy w Ω u =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪A (W1p.gradient v x - W1p.gradient u x),
          W1p.gradient v x + W1p.gradient u x⟫_ℝ := by
    rw [homogenizedDirichletEnergy_def, homogenizedDirichletEnergy_def,
      ← integral_sub (integrable_homogenizedDirichletEnergy w Ω v)
        (integrable_homogenizedDirichletEnergy w Ω u)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [map_sub, inner_sub_left, inner_add_right, inner_add_right]
    have hsym := inner_homogenizedMatrix_symm w (W1p.gradient v x) (W1p.gradient u x)
    have hcomm : ⟪A (W1p.gradient u x), W1p.gradient v x⟫_ℝ =
        ⟪A (W1p.gradient v x), W1p.gradient u x⟫_ℝ := by
      rw [real_inner_comm, ← hsym]
    change ⟪A (W1p.gradient v x), W1p.gradient v x⟫_ℝ -
        ⟪A (W1p.gradient u x), W1p.gradient u x⟫_ℝ = _
    linarith
  rw [Real.dist_eq, hdiff_eq]
  let I_val := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ⟪A (W1p.gradient v x - W1p.gradient u x), W1p.gradient v x + W1p.gradient u x⟫_ℝ
  change |I_val| < ε
  have h1 : |I_val| ≤
      ‖A‖ * ‖W1p.gradient v - W1p.gradient u‖ * ‖W1p.gradient v + W1p.gradient u‖ := by
    let D := W1p.gradient v - W1p.gradient u
    let S := W1p.gradient v + W1p.gradient u
    have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖⟪A (W1p.gradient v x - W1p.gradient u x), W1p.gradient v x + W1p.gradient u x⟫_ℝ‖ ≤
        ‖A‖ * (‖D x‖ * ‖S x‖) := by
      filter_upwards [Lp.coeFn_sub (W1p.gradient v) (W1p.gradient u),
        Lp.coeFn_add (W1p.gradient v) (W1p.gradient u)] with x hD hS
      have hDx : D x = W1p.gradient v x - W1p.gradient u x := hD
      have hSx : S x = W1p.gradient v x + W1p.gradient u x := hS
      rw [← hDx, ← hSx]
      calc ‖⟪A (D x), S x⟫_ℝ‖ ≤ ‖A (D x)‖ * ‖S x‖ := norm_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖D x‖) * ‖S x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ * (‖D x‖ * ‖S x‖) := by ring
    let Dn : Lp ℝ 2 (volume.restrict (Ω : Set _)) := (Lp.memLp D).norm.toLp (fun x ↦ ‖D x‖)
    let Sn : Lp ℝ 2 (volume.restrict (Ω : Set _)) := (Lp.memLp S).norm.toLp (fun x ↦ ‖S x‖)
    have hDn : ‖Dn‖ = ‖D‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable D)]
    have hSn : ‖Sn‖ = ‖S‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable S)]
    have hint_DS : Integrable (fun x ↦ ‖D x‖ * ‖S x‖)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine (L2.integrable_inner Dn Sn).congr ?_
      filter_upwards [(Lp.memLp D).norm.coeFn_toLp, (Lp.memLp S).norm.coeFn_toLp] with x hx1 hx2
      change ⟪Dn x, Sn x⟫_ℝ = ‖D x‖ * ‖S x‖
      rw [hx1, hx2, real_inner_eq_re_inner, RCLike.re_to_real, mul_comm]; rfl
    have hcs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖D x‖ * ‖S x‖ ≤ ‖D‖ * ‖S‖ := by
      have heq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖D x‖ * ‖S x‖ = ⟪Dn, Sn⟫_ℝ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp D).norm.coeFn_toLp, (Lp.memLp S).norm.coeFn_toLp] with x hx1 hx2
        change ‖D x‖ * ‖S x‖ = ⟪Dn x, Sn x⟫_ℝ
        rw [hx1, hx2, real_inner_eq_re_inner, RCLike.re_to_real, mul_comm]; rfl
      rw [heq, ← hDn, ← hSn]; exact real_inner_le_norm Dn Sn
    calc |I_val|
        = ‖I_val‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖⟪A (W1p.gradient v x - W1p.gradient u x), W1p.gradient v x + W1p.gradient u x⟫_ℝ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖A‖ * (‖D x‖ * ‖S x‖) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hint_DS.const_mul ‖A‖) hpt
      _ = ‖A‖ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖D x‖ * ‖S x‖ :=
          integral_const_mul _ _
      _ ≤ ‖A‖ * (‖D‖ * ‖S‖) := mul_le_mul_of_nonneg_left hcs (norm_nonneg A)
      _ = ‖A‖ * ‖D‖ * ‖S‖ := by ring
  have hS_le : ‖W1p.gradient v + W1p.gradient u‖ ≤ 2 * ‖W1p.gradient u‖ + 1 := by
    have htri : ‖W1p.gradient v + W1p.gradient u‖ ≤
        ‖W1p.gradient v - W1p.gradient u‖ + 2 * ‖W1p.gradient u‖ := by
      have heq : W1p.gradient v + W1p.gradient u =
          (W1p.gradient v - W1p.gradient u) + (W1p.gradient u + W1p.gradient u) := by abel
      rw [heq]
      have h2 := norm_add_le (W1p.gradient u) (W1p.gradient u)
      linarith [norm_add_le (W1p.gradient v - W1p.gradient u) (W1p.gradient u + W1p.gradient u)]
    have hδ1 : δ ≤ 1 := min_le_left _ _
    linarith
  have hδ2 : δ ≤ ε / (C * (2 * ‖W1p.gradient u‖ + 1)) := min_le_right _ _
  calc |I_val|
      ≤ ‖A‖ * ‖W1p.gradient v - W1p.gradient u‖ * ‖W1p.gradient v + W1p.gradient u‖ := h1
    _ ≤ C * ‖W1p.gradient v - W1p.gradient u‖ * (2 * ‖W1p.gradient u‖ + 1) := by
        have hAC : ‖A‖ ≤ C := by dsimp [C]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right hAC (norm_nonneg _)) hS_le
          (norm_nonneg _) (by positivity)
    _ < C * δ * (2 * ‖W1p.gradient u‖ + 1) := by
        have hpos1 : 0 < 2 * ‖W1p.gradient u‖ + 1 := by positivity
        have hlt1 : C * ‖W1p.gradient v - W1p.gradient u‖ < C * δ :=
          mul_lt_mul_of_pos_left hgrad_le hC
        exact mul_lt_mul_of_pos_right hlt1 hpos1
    _ ≤ C * (ε / (C * (2 * ‖W1p.gradient u‖ + 1))) * (2 * ‖W1p.gradient u‖ + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 hC.le) (by positivity)
    _ = ε := by
        have _hne : C * (2 * ‖W1p.gradient u‖ + 1) ≠ 0 := by positivity
        field_simp

end DirichletEnergies

/-! ### 2. Multivariate $\mathbb{Z}^d$-Periodic $L^2$-Weak Averaging -/

section PeriodicWeakAveraging

variable {d : ℕ}

private noncomputable def scaledCubeIco (ε : ℝ) (m : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ε • (zLatticeVec m +ᵥ unitCubeIco d)

private lemma mem_scaledCubeIco_iff {ε : ℝ} (hε : 0 < ε) {m : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ scaledCubeIco ε m ↔ ∀ i, x i ∈ Set.Ico (ε * (m i : ℝ)) (ε * ((m i : ℝ) + 1)) := by
  rw [scaledCubeIco, mem_smul_set_iff_inv_smul_mem₀ hε.ne', mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, mem_unitCubeIco_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, zLatticeVec_apply,
    Set.mem_Ico]
  rw [← le_mul_inv_iff₀' hε, ← mul_inv_lt_iff₀' hε]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma measurableSet_scaledCubeIco {ε : ℝ} (hε : 0 < ε) (m : Fin d → ℤ) :
    MeasurableSet (scaledCubeIco ε m) := by
  have heq : scaledCubeIco ε m = (fun x ↦ ε⁻¹ • x) ⁻¹' (zLatticeVec m +ᵥ unitCubeIco d) := by
    ext x; simp [scaledCubeIco, mem_smul_set_iff_inv_smul_mem₀ hε.ne']
  rw [heq]
  exact ((measurableSet_unitCubeIco d).const_vadd (zLatticeVec m)).preimage
    (measurable_id.const_smul ε⁻¹)

private lemma pairwiseDisjoint_scaledCubeIco {ε : ℝ} (hε : 0 < ε) :
    (Set.univ : Set (Fin d → ℤ)).PairwiseDisjoint (scaledCubeIco ε) := by
  intro m₁ _ m₂ _ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rw [mem_scaledCubeIco_iff hε] at hx₁ hx₂
  ext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  have hfl1 : ⌊x i / ε⌋ = m₁ i := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀' hε).mpr h1.1, (div_lt_iff₀' hε).mpr h1.2⟩
  have hfl2 : ⌊x i / ε⌋ = m₂ i := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀' hε).mpr h2.1, (div_lt_iff₀' hε).mpr h2.2⟩
  exact hfl1.symm.trans hfl2

private lemma dist_scaledCubeIco_le {ε : ℝ} (hε : 0 < ε) (m : Fin d → ℤ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ scaledCubeIco ε m) :
    ‖x - ε • zLatticeVec m‖ ≤ Real.sqrt d * ε := by
  rw [mem_scaledCubeIco_iff hε] at hx
  have hsq : ‖x - ε • zLatticeVec m‖ ^ 2 ≤ (d : ℝ) * ε ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin d, (x i - (ε • zLatticeVec m) i) ^ 2
        ≤ ∑ _i : Fin d, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi := hx i
          simp only [PiLp.smul_apply, smul_eq_mul, zLatticeVec_apply]
          have habs : |x i - ε * (m i : ℝ)| ≤ ε :=
            abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (d : ℝ) * ε ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc ‖x - ε • zLatticeVec m‖ = Real.sqrt (‖x - ε • zLatticeVec m‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((d : ℝ) * ε ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * ε := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hε.le]

private lemma setIntegral_scaledCubeIco_isZPeriodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsZPeriodic f)
    {ε : ℝ} (hε : 0 < ε) (m : Fin d → ℤ) :
    ∫ x in scaledCubeIco ε m, f (ε⁻¹ • x) = ε ^ d • ∫ y in unitCubeIcc d, f y := by
  have hsc := Measure.setIntegral_comp_smul_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun x ↦ f (ε⁻¹ • x)) (zLatticeVec m +ᵥ unitCubeIco d) hε
  simp only [finrank_euclideanSpace_fin, smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at hsc
  have hcube : ∫ y in zLatticeVec m +ᵥ unitCubeIco d, f y = ∫ y in unitCubeIcc d, f y := by
    have hae : zLatticeVec m +ᵥ unitCubeIco d =ᵐ[volume] zLatticeVec m +ᵥ unitCubeIcc d := by
      have hs : ∀ s t : Set (EuclideanSpace ℝ (Fin d)),
          (zLatticeVec m +ᵥ s) \ (zLatticeVec m +ᵥ t) = zLatticeVec m +ᵥ (s \ t) :=
        fun _ _ ↦ by ext x; simp [mem_vadd_set_iff_neg_vadd_mem]
      rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]
      exact ae_eq_set.mp (unitCubeIco_ae_eq_unitCubeIcc d)
    rw [setIntegral_congr_set hae, hf.setIntegral_vadd_unitCube (zLatticeVec m)]
  rw [hcube] at hsc
  have hdef : scaledCubeIco ε m = ε • (zLatticeVec m +ᵥ unitCubeIco d) := rfl
  rw [hdef]
  calc ∫ x in ε • (zLatticeVec m +ᵥ unitCubeIco d), f (ε⁻¹ • x)
      = ε ^ d • ((ε ^ d)⁻¹ • ∫ x in ε • (zLatticeVec m +ᵥ unitCubeIco d), f (ε⁻¹ • x)) := by
        rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero d hε.ne'), one_smul]
    _ = ε ^ d • ∫ y in unitCubeIcc d, f y := by rw [← hsc]

private noncomputable def latticeBox (d : ℕ) (M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)

private lemma card_latticeBox (d : ℕ) (M : ℕ) :
    (latticeBox d M).card = (2 * M + 1) ^ d := by
  rw [latticeBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

private lemma subset_biUnion_scaledCubeIco_of_subset_closedBall {R ε : ℝ}
    (hε : 0 < ε) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    S ⊆ ⋃ m ∈ latticeBox d (⌈max R 0 / ε⌉₊ + 1), scaledCubeIco ε m := by
  intro x hx
  have hnorm : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hS hx)).trans (le_max_left R 0)
  let m : Fin d → ℤ := fun i ↦ ⌊x i / ε⌋
  refine Set.mem_iUnion₂.mpr ⟨m, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, ?_⟩
  · have hxi : |x i| ≤ max R 0 := (PiLp.norm_apply_le x i).trans hnorm
    have hdiv : |x i / ε| ≤ max R 0 / ε := by
      rw [abs_div, abs_of_pos hε]; exact div_le_div_of_nonneg_right hxi hε.le
    have hceil : max R 0 / ε ≤ (⌈max R 0 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have habs := abs_le.mp (hdiv.trans hceil)
    exact ⟨by exact_mod_cast (by push_cast; linarith [Int.sub_one_lt_floor (x i / ε), habs.1] :
        (-((⌈max R 0 / ε⌉₊ + 1 : ℕ) : ℤ) : ℝ) ≤ (m i : ℝ)),
      by exact_mod_cast (by push_cast; linarith [Int.floor_le (x i / ε), habs.2] :
        (m i : ℝ) ≤ ((⌈max R 0 / ε⌉₊ + 1 : ℕ) : ℝ))⟩
  · rw [mem_scaledCubeIco_iff hε]; intro i
    exact ⟨(le_div_iff₀' hε).mp (Int.floor_le (x i / ε)),
      (div_lt_iff₀' hε).mp (Int.lt_floor_add_one (x i / ε))⟩

private lemma map_restrict_scaledCubeIco_eq {ε : ℝ} (hε : 0 < ε) (m : Fin d → ℤ) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ ε⁻¹ • x)
        (volume.restrict (scaledCubeIco ε m)) =
      ENNReal.ofReal (ε ^ d) • volume.restrict (zLatticeVec m +ᵥ unitCubeIco d) := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ε⁻¹ • x
  have hf_meas : Measurable f := measurable_id.const_smul ε⁻¹
  have hpre : f ⁻¹' (zLatticeVec m +ᵥ unitCubeIco d) = scaledCubeIco ε m := by
    ext x; simp [f, scaledCubeIco, mem_smul_set_iff_inv_smul_mem₀ hε.ne']
  ext A hA
  rw [Measure.map_apply hf_meas hA, Measure.restrict_apply (hA.preimage hf_meas),
    smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  have himg : f ⁻¹' A ∩ scaledCubeIco ε m = f ⁻¹' (A ∩ (zLatticeVec m +ᵥ unitCubeIco d)) := by
    rw [← hpre]; rfl
  rw [himg, ← Measure.map_apply hf_meas
    (hA.inter ((measurableSet_unitCubeIco d).const_vadd (zLatticeVec m))),
    show f = (ε⁻¹ • ·) from rfl,
    Measure.map_addHaar_smul volume (inv_ne_zero hε.ne'), finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_pos (pow_pos hε d), smul_apply, smul_eq_mul]

private lemma eLpNorm_scaledCubeIco_comp_inv_smul {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_per : IsZPeriodic f)
    {ε : ℝ} (hε : 0 < ε) (m : Fin d → ℤ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ f (ε⁻¹ • x)) p (volume.restrict (scaledCubeIco ε m)) ≤
      ENNReal.ofReal (ε ^ d) ^ (1 / p).toReal * eLpNorm f p (volume.restrict (unitCubeIcc d)) := by
  have hle := eLpNorm_comp_le_of_map_le_smul (g := f)
    (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ε⁻¹ • x)
    (measurable_id.const_smul ε⁻¹).aemeasurable
    (map_restrict_scaledCubeIco_eq hε m).le p
  have hae : zLatticeVec m +ᵥ unitCubeIco d =ᵐ[volume] zLatticeVec m +ᵥ unitCubeIcc d := by
    have hs : ∀ s t : Set (EuclideanSpace ℝ (Fin d)),
        (zLatticeVec m +ᵥ s) \ (zLatticeVec m +ᵥ t) = zLatticeVec m +ᵥ (s \ t) :=
      fun _ _ ↦ by ext x; simp [mem_vadd_set_iff_neg_vadd_mem]
    rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]
    exact ae_eq_set.mp (unitCubeIco_ae_eq_unitCubeIcc d)
  rwa [Measure.restrict_congr_set hae, hf_per.eLpNorm_vadd_unitCube p (zLatticeVec m)] at hle

/-- If $f$ is $\mathbb{Z}^d$-periodic with $f|_Q \in L^p(Q; E)$ ($1 \le p$), then for every
$\varepsilon > 0$ and bounded set $S \subset \mathbb{R}^d$, the rescaled function
$x \mapsto f(\varepsilon^{-1} x)$ belongs to $L^p(S; E)$. -/
theorem memLp_comp_inv_smul_of_isBounded {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_per : IsZPeriodic f) {p : ℝ≥0∞}
    (hf_Lp : MemLp f p (volume.restrict (unitCubeIcc d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x ↦ f (ε⁻¹ • x)) p (volume.restrict S) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  have hcov := subset_biUnion_scaledCubeIco_of_subset_closedBall hε hR
  have hunion : ∀ Λ : Finset (Fin d → ℤ),
      MemLp (fun x ↦ f (ε⁻¹ • x)) p (volume.restrict (⋃ m ∈ Λ, scaledCubeIco ε m)) := by
    classical intro Λ; induction Λ using Finset.induction_on with
    | empty => simp [MemLp]
    | insert m₀ t _ ih =>
      rw [Finset.set_biUnion_insert]
      have hcell : MemLp (fun x ↦ f (ε⁻¹ • x)) p (volume.restrict (scaledCubeIco ε m₀)) :=
        memLp_iff.mpr ((eLpNorm_scaledCubeIco_comp_inv_smul hf_per hε m₀ p).trans_lt
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
            ENNReal.ofReal_ne_top) hf_Lp.eLpNorm_lt_top))
      exact (hcell.add_measure ih).mono_measure (Measure.restrict_union_le _ _)
  exact (hunion _).mono_measure (Measure.restrict_mono hcov le_rfl)

/-- Quantitative $L^2(S; E)$ bound on $x \mapsto f(\varepsilon^{-1} x)$ for $\varepsilon \in (0, 1]$
when $S$ is bounded, yielding uniform $L^2(S; E)$ boundedness along any filter with
$\varepsilon \to 0^+$. -/
theorem eventually_norm_toLp_comp_inv_smul_le_of_isBounded {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_per : IsZPeriodic f)
    (hf_Lp : MemLp f 2 (volume.restrict (unitCubeIcc d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝[>] 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ (hεi : 0 < ε i),
      ‖(memLp_comp_inv_smul_of_isBounded hf_per hf_Lp hS hεi).toLp
        (fun x ↦ f ((ε i)⁻¹ • x))‖ ≤ C := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  let C : ℝ := (2 * R₀ + 5) ^ d * (eLpNorm f 2 (volume.restrict (unitCubeIcc d))).toReal + 1
  refine ⟨C, by positivity, ?_⟩
  have hε_pos : ∀ᶠ i in l, 0 < ε i := hε.eventually self_mem_nhdsWithin
  have hε_le1 : ∀ᶠ i in l, ε i ≤ 1 :=
    (tendsto_nhds_of_tendsto_nhdsWithin hε).eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hε_pos, hε_le1] with i _ hε1 hεi
  let Λ := latticeBox d (⌈R₀ / ε i⌉₊ + 1)
  have hcov : S ⊆ ⋃ m ∈ Λ, scaledCubeIco (ε i) m :=
    subset_biUnion_scaledCubeIco_of_subset_closedBall hεi hR
  have hlint_cell : ∀ m : Fin d → ℤ,
      ∫⁻ x in scaledCubeIco (ε i) m, ‖f ((ε i)⁻¹ • x)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((ε i) ^ d) * eLpNorm f 2 (volume.restrict (unitCubeIcc d)) ^ (2 : ℝ) := by
    intro m
    have hm_cell := (memLp_comp_inv_smul_of_isBounded hf_per hf_Lp
      ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
        (r := ε i * (‖zLatticeVec m‖ + Real.sqrt d + 1))).subset fun x hx ↦ by
          rw [mem_closedBall_zero_iff]
          have hd := dist_scaledCubeIco_le hεi m hx
          calc ‖x‖ ≤ ‖x - ε i • zLatticeVec m‖ + ‖ε i • zLatticeVec m‖ :=
                norm_le_norm_sub_add x (ε i • zLatticeVec m)
            _ ≤ Real.sqrt d * ε i + ε i * ‖zLatticeVec m‖ := by
                rw [norm_smul, Real.norm_of_nonneg hεi.le]; linarith
            _ ≤ ε i * (‖zLatticeVec m‖ + Real.sqrt d + 1) := by nlinarith) hεi).aestronglyMeasurable
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm_cell
    have hpow := congrArg (· ^ (2 : ℝ)) he
    rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one] at hpow
    rw [← hpow]
    have hbd := ENNReal.rpow_le_rpow (eLpNorm_scaledCubeIco_comp_inv_smul hf_per hεi m 2)
      (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul] at hbd
    have hexp : (1 / (2 : ℝ≥0∞)).toReal * 2 = 1 := by norm_num
    rwa [hexp, ENNReal.rpow_one] at hbd
  have hlint_S : ∫⁻ x in S, ‖f ((ε i)⁻¹ • x)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (((2 * R₀ + 5) ^ d) ^ 2) *
        eLpNorm f 2 (volume.restrict (unitCubeIcc d)) ^ (2 : ℝ) := by
    have hcard_eps : ((Λ.card : ℝ) * (ε i) ^ d) ≤ (2 * R₀ + 5) ^ d := by
      rw [card_latticeBox, Nat.cast_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have hlt : (⌈R₀ / ε i⌉₊ : ℝ) < R₀ / ε i + 1 := Nat.ceil_lt_add_one (by positivity)
      have hm := mul_lt_mul_of_pos_right hlt hεi
      rw [add_mul, div_mul_cancel₀ _ hεi.ne', one_mul] at hm
      push_cast; nlinarith
    have h1 : (2 * R₀ + 5) ^ d ≤ ((2 * R₀ + 5) ^ d) ^ 2 := by
      have hge1 : 1 ≤ (2 * R₀ + 5) ^ d := one_le_pow₀ (by linarith)
      nlinarith
    have hdisj : (Λ : Set (Fin d → ℤ)).PairwiseDisjoint (scaledCubeIco (ε i)) :=
      (pairwiseDisjoint_scaledCubeIco hεi).subset (subset_univ _)
    calc ∫⁻ x in S, ‖f ((ε i)⁻¹ • x)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in ⋃ m ∈ Λ, scaledCubeIco (ε i) m, ‖f ((ε i)⁻¹ • x)‖ₑ ^ (2 : ℝ) :=
          lintegral_mono_set hcov
      _ = ∑ m ∈ Λ, ∫⁻ x in scaledCubeIco (ε i) m, ‖f ((ε i)⁻¹ • x)‖ₑ ^ (2 : ℝ) :=
          lintegral_biUnion_finset hdisj (fun m _ ↦ measurableSet_scaledCubeIco hεi m) _
      _ ≤ ∑ _m ∈ Λ, ENNReal.ofReal ((ε i) ^ d) *
            eLpNorm f 2 (volume.restrict (unitCubeIcc d)) ^ (2 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ hlint_cell m
      _ = ENNReal.ofReal ((Λ.card : ℝ) * (ε i) ^ d) *
            eLpNorm f 2 (volume.restrict (unitCubeIcc d)) ^ (2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((2 * R₀ + 5) ^ d) ^ 2) *
            eLpNorm f 2 (volume.restrict (unitCubeIcc d)) ^ (2 : ℝ) := by
          gcongr; exact hcard_eps.trans h1
  let hLpS := memLp_comp_inv_smul_of_isBounded hf_per hf_Lp hS hεi
  have heS := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hLpS.aestronglyMeasurable
  rw [ENNReal.toReal_ofNat] at heS
  have he_le : eLpNorm (fun x ↦ f ((ε i)⁻¹ • x)) 2 (volume.restrict S) ≤
      ENNReal.ofReal ((2 * R₀ + 5) ^ d) * eLpNorm f 2 (volume.restrict (unitCubeIcc d)) := by
    rw [heS]
    have hrpow := ENNReal.rpow_le_rpow hlint_S (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hrpow
    have hroot : ENNReal.ofReal (((2 * R₀ + 5) ^ d) ^ 2) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((2 * R₀ + 5) ^ d) := by
      have hr : (((2 * R₀ + 5) ^ d) ^ 2) ^ (1 / 2 : ℝ) = (2 * R₀ + 5) ^ d := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hr]
    rwa [hroot] at hrpow
  rw [Lp.norm_toLp]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_Lp.eLpNorm_ne_top)
    he_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  dsimp [C]; linarith

private theorem tendsto_integral_inner_zeroMean_contDiff_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : EuclideanSpace ℝ (Fin d) → E} (hh_per : IsZPeriodic h)
    (hh_int : IntegrableOn h (unitCubeIcc d) volume) (hh_zero : ∫ y in unitCubeIcc d, h y = 0)
    {φ : EuclideanSpace ℝ (Fin d) → E} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝[>] 0)) :
    Tendsto (fun i ↦ ∫ x, ⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ) l (𝓝 0) := by
  obtain ⟨R₁, hR₁⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  let R₂ : ℝ := max R₁ 0 + Real.sqrt d + 1
  have hR₂_pos : 0 < R₂ := by positivity
  have hφ_c1 : ContDiff ℝ (1 : ℕ∞) φ := hφ.of_le (by simp)
  obtain ⟨L, hL⟩ := hφ_c1.lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  have hh_loc := hh_per.locallyIntegrable_of_integrableOn_unitCube hh_int
  have hε_pos : ∀ᶠ i in l, 0 < ε i := hε.eventually self_mem_nhdsWithin
  have hε_le1 : ∀ᶠ i in l, ε i ≤ 1 :=
    (tendsto_nhds_of_tendsto_nhdsWithin hε).eventually (Iic_mem_nhds zero_lt_one)
  let K : ℝ := (L : ℝ) * Real.sqrt d * (2 * R₂ + 5) ^ d * ∫ y in unitCubeIcc d, ‖h y‖
  have hlim_rhs : Tendsto (fun i ↦ K * ε i) l (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin hε).const_mul K
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs)
  filter_upwards [hε_pos, hε_le1] with i hεi hε1
  rw [sub_zero, Real.norm_eq_abs]
  let B₂ := closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂
  let Γ := latticeBox d (⌈max R₂ 0 / ε i⌉₊ + 1)
  have hB₂_cov : B₂ ⊆ ⋃ m ∈ Γ, scaledCubeIco (ε i) m :=
    subset_biUnion_scaledCubeIco_of_subset_closedBall hεi Subset.rfl
  have hsupp_in_U : tsupport φ ⊆ ⋃ m ∈ Γ, scaledCubeIco (ε i) m :=
    (hR₁.trans (closedBall_subset_closedBall
      (by dsimp [R₂]; linarith [le_max_left R₁ 0, Real.sqrt_nonneg d]))).trans hB₂_cov
  have hdisj : (Γ : Set (Fin d → ℤ)).PairwiseDisjoint (scaledCubeIco (ε i)) :=
    (pairwiseDisjoint_scaledCubeIco hεi).subset (subset_univ _)
  have hint_glob : Integrable (fun x ↦ ⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ) volume := by
    obtain ⟨Mφ, hMφ⟩ := hsupp.exists_bound_of_continuous hφ.continuous
    have hh_S := memLp_comp_inv_smul_of_isBounded hh_per
      (memLp_one_iff_integrable.mpr hh_int) hsupp.isCompact.isBounded hεi
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) fun x hx ↦ by
      by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp ?_
    exact Integrable.mono' ((memLp_one_iff_integrable.mp hh_S).norm.const_mul Mφ)
      ((aestronglyMeasurable_comp_inv_smul hh_loc.aestronglyMeasurable hεi).restrict.inner
        hφ.continuous.aestronglyMeasurable.restrict)
      (ae_of_all _ fun x ↦ by
        have h1 : ‖⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ‖ ≤ ‖h ((ε i)⁻¹ • x)‖ * ‖φ x‖ :=
          norm_inner_le_norm _ _
        have h2 : ‖h ((ε i)⁻¹ • x)‖ * ‖φ x‖ ≤ Mφ * ‖h ((ε i)⁻¹ • x)‖ := by
          rw [mul_comm Mφ]; exact mul_le_mul_of_nonneg_left (hMφ x) (norm_nonneg _)
        exact h1.trans h2)
  have heq_sum : ∫ x, ⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ =
      ∑ m ∈ Γ, ∫ x in scaledCubeIco (ε i) m, ⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ := by
    have hset : ∫ x, ⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ =
        ∫ x in ⋃ m ∈ Γ, scaledCubeIco (ε i) m, ⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnot : x ∉ tsupport φ := fun hs ↦ hx (hsupp_in_U hs)
        simp [image_eq_zero_of_notMem_tsupport hnot]).symm
    rw [hset, integral_biUnion_finset Γ (fun m _ ↦ measurableSet_scaledCubeIco hεi m) hdisj
      fun m _ ↦ hint_glob.integrableOn]
  have hcell_bound : ∀ m ∈ Γ, |∫ x in scaledCubeIco (ε i) m, ⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ| ≤
      (L : ℝ) * Real.sqrt d * ε i * ((ε i) ^ d * ∫ y in unitCubeIcc d, ‖h y‖) := by
    intro m _
    have hh_cell : IntegrableOn (fun x ↦ h ((ε i)⁻¹ • x)) (scaledCubeIco (ε i) m) volume :=
      memLp_one_iff_integrable.mp (memLp_comp_inv_smul_of_isBounded hh_per
        (memLp_one_iff_integrable.mpr hh_int)
        ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
          (r := ε i * (‖zLatticeVec m‖ + Real.sqrt d + 1))).subset fun x hx ↦ by
            rw [mem_closedBall_zero_iff]
            have hd := dist_scaledCubeIco_le hεi m hx
            calc ‖x‖ ≤ ‖x - ε i • zLatticeVec m‖ + ‖ε i • zLatticeVec m‖ :=
                  norm_le_norm_sub_add x (ε i • zLatticeVec m)
              _ ≤ Real.sqrt d * ε i + ε i * ‖zLatticeVec m‖ := by
                  rw [norm_smul, Real.norm_of_nonneg hεi.le]; linarith
              _ ≤ ε i * (‖zLatticeVec m‖ + Real.sqrt d + 1) := by nlinarith) hεi)
    have hzero_cell : ∫ x in scaledCubeIco (ε i) m,
        ⟪h ((ε i)⁻¹ • x), φ (ε i • zLatticeVec m)⟫_ℝ = 0 := by
      have hcomm : ∀ x, ⟪h ((ε i)⁻¹ • x), φ (ε i • zLatticeVec m)⟫_ℝ =
          ⟪φ (ε i • zLatticeVec m), h ((ε i)⁻¹ • x)⟫_ℝ := fun _ ↦ real_inner_comm _ _
      simp_rw [hcomm]; rw [integral_inner hh_cell,
        setIntegral_scaledCubeIco_isZPeriodic hh_per hεi m, hh_zero, smul_zero, inner_zero_right]
    have hsub_eq : ∫ x in scaledCubeIco (ε i) m, ⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ =
        ∫ x in scaledCubeIco (ε i) m,
          ⟪h ((ε i)⁻¹ • x), φ x - φ (ε i • zLatticeVec m)⟫_ℝ := by
      have hi2 : IntegrableOn (fun x ↦ ⟪h ((ε i)⁻¹ • x), φ (ε i • zLatticeVec m)⟫_ℝ)
          (scaledCubeIco (ε i) m) volume :=
        ((innerSL ℝ (φ (ε i • zLatticeVec m))).integrable_comp hh_cell).congr
          (ae_of_all _ fun _ ↦ real_inner_comm _ _)
      rw [← sub_zero (∫ x in scaledCubeIco (ε i) m, ⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ), ← hzero_cell,
        ← integral_sub hint_glob.integrableOn hi2]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (inner_sub_right _ _ _).symm)
    rw [hsub_eq]
    have hh_norm_per : IsZPeriodic (fun y ↦ ‖h y‖) := hh_per.comp norm
    calc |∫ x in scaledCubeIco (ε i) m, ⟪h ((ε i)⁻¹ • x), φ x - φ (ε i • zLatticeVec m)⟫_ℝ|
        = ‖∫ x in scaledCubeIco (ε i) m, ⟪h ((ε i)⁻¹ • x), φ x - φ (ε i • zLatticeVec m)⟫_ℝ‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in scaledCubeIco (ε i) m, ‖⟪h ((ε i)⁻¹ • x), φ x - φ (ε i • zLatticeVec m)⟫_ℝ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in scaledCubeIco (ε i) m,
            ((L : ℝ) * Real.sqrt d * ε i) * ‖h ((ε i)⁻¹ • x)‖ := by
          refine setIntegral_mono_on (by
            exact (hint_glob.integrableOn.sub
              (((innerSL ℝ (φ (ε i • zLatticeVec m))).integrable_comp hh_cell).congr
                (ae_of_all _ fun _ ↦ real_inner_comm _ _))).congr
              (ae_of_all _ fun _ ↦ (inner_sub_right _ _ _).symm) |>.norm)
            (hh_cell.norm.const_mul _) (measurableSet_scaledCubeIco hεi m) fun x hx ↦ ?_
          rw [Real.norm_eq_abs]
          have hlip_x : ‖φ x - φ (ε i • zLatticeVec m)‖ ≤ (L : ℝ) * (Real.sqrt d * ε i) := by
            have hd := hL.dist_le_mul x (ε i • zLatticeVec m)
            rw [dist_eq_norm, dist_eq_norm] at hd
            exact hd.trans (mul_le_mul_of_nonneg_left (dist_scaledCubeIco_le hεi m hx) L.2)
          calc |⟪h ((ε i)⁻¹ • x), φ x - φ (ε i • zLatticeVec m)⟫_ℝ|
              ≤ ‖h ((ε i)⁻¹ • x)‖ * ‖φ x - φ (ε i • zLatticeVec m)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖h ((ε i)⁻¹ • x)‖ * ((L : ℝ) * (Real.sqrt d * ε i)) :=
                mul_le_mul_of_nonneg_left hlip_x (norm_nonneg _)
            _ = ((L : ℝ) * Real.sqrt d * ε i) * ‖h ((ε i)⁻¹ • x)‖ := by ring
      _ = ((L : ℝ) * Real.sqrt d * ε i) * ∫ x in scaledCubeIco (ε i) m, ‖h ((ε i)⁻¹ • x)‖ :=
          integral_const_mul _ _
      _ = (L : ℝ) * Real.sqrt d * ε i * ((ε i) ^ d * ∫ y in unitCubeIcc d, ‖h y‖) := by
          rw [setIntegral_scaledCubeIco_isZPeriodic hh_norm_per hεi m, smul_eq_mul]
  have hcard_eps : (Γ.card : ℝ) * (ε i) ^ d ≤ (2 * R₂ + 5) ^ d := by
    rw [card_latticeBox, Nat.cast_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [max_eq_left hR₂_pos.le]
    have hlt : (⌈R₂ / ε i⌉₊ : ℝ) < R₂ / ε i + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm := mul_lt_mul_of_pos_right hlt hεi
    rw [add_mul, div_mul_cancel₀ _ hεi.ne', one_mul] at hm
    push_cast; nlinarith
  rw [heq_sum]
  calc |∑ m ∈ Γ, ∫ x in scaledCubeIco (ε i) m, ⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ|
      ≤ ∑ m ∈ Γ, |∫ x in scaledCubeIco (ε i) m, ⟪h ((ε i)⁻¹ • x), φ x⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Γ, (L : ℝ) * Real.sqrt d * ε i * ((ε i) ^ d * ∫ y in unitCubeIcc d, ‖h y‖) :=
        Finset.sum_le_sum hcell_bound
    _ = ((L : ℝ) * Real.sqrt d * (∫ y in unitCubeIcc d, ‖h y‖) * ε i) *
          ((Γ.card : ℝ) * (ε i) ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((L : ℝ) * Real.sqrt d * (∫ y in unitCubeIcc d, ‖h y‖) * ε i) * (2 * R₂ + 5) ^ d := by
        refine mul_le_mul_of_nonneg_left hcard_eps ?_
        exact mul_nonneg (mul_nonneg (mul_nonneg L.2 (Real.sqrt_nonneg d))
          (integral_nonneg fun _ ↦ norm_nonneg _)) hεi.le
    _ = K * ε i := by dsimp [K]; ring

/-- **Scalar $L^1(Q)$ periodic averaging against $C_c^\infty(\mathbb{R}^d)$
(`\label{lem:perhom-periodic-weak-l2}`(iii))**:
if $q : \mathbb{R}^d \to \mathbb{R}$ is $\mathbb{Z}^d$-periodic with $q|_Q \in L^1(Q)$ and
$\phi \in C_c^\infty(\mathbb{R}^d)$, then
$\lim_{\varepsilon \to 0^+} \int_{\mathbb{R}^d} \phi(x)\,q(\varepsilon^{-1} x)\,\mathrm{d}x =
(\int_Q q)\,\int_{\mathbb{R}^d} \phi$. -/
theorem tendsto_integral_mul_periodic_inv_smul
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq_per : IsZPeriodic q)
    (hq_int : IntegrableOn q (unitCubeIcc d) volume)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ : ContDiff ℝ ∞ ϕ) (hsupp : HasCompactSupport ϕ)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝[>] 0)) :
    Tendsto (fun i ↦ ∫ x, ϕ x * q ((ε i)⁻¹ • x)) l
      (𝓝 ((∫ y in unitCubeIcc d, q y) * ∫ x, ϕ x)) := by
  let qBar : ℝ := ∫ y in unitCubeIcc d, q y
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ q y - qBar
  have hh_per : IsZPeriodic h := hq_per.sub (isZPeriodic_const qBar)
  have hh_int : IntegrableOn h (unitCubeIcc d) volume :=
    hq_int.sub (integrableOn_const (by rw [volume_unitCubeIcc]; exact ENNReal.one_ne_top))
  have hh_zero : ∫ y in unitCubeIcc d, h y = 0 := by
    dsimp [h]
    have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ qBar) (unitCubeIcc d) volume :=
      integrableOn_const (by rw [volume_unitCubeIcc]; exact ENNReal.one_ne_top)
    rw [integral_sub hq_int hc_int,
      setIntegral_const, Measure.real, volume_unitCubeIcc, ENNReal.toReal_one, one_smul, sub_self]
  have h0 := tendsto_integral_inner_zeroMean_contDiff_hasCompactSupport hh_per hh_int hh_zero
    hϕ hsupp hε
  have hϕ_int : Integrable ϕ volume := hϕ.continuous.integrable_of_hasCompactSupport hsupp
  have hq_loc := hq_per.locallyIntegrable_of_integrableOn_unitCube hq_int
  have hε_pos : ∀ᶠ i in l, 0 < ε i := hε.eventually self_mem_nhdsWithin
  have heq : ∀ᶠ i in l, ∫ x, ϕ x * q ((ε i)⁻¹ • x) =
      (∫ x, ⟪h ((ε i)⁻¹ • x), ϕ x⟫_ℝ) + qBar * ∫ x, ϕ x := by
    filter_upwards [hε_pos] with i hεi
    obtain ⟨Mϕ, hMϕ⟩ := hsupp.exists_bound_of_continuous hϕ.continuous
    have hq_S := memLp_comp_inv_smul_of_isBounded hq_per
      (memLp_one_iff_integrable.mpr hq_int) hsupp.isCompact.isBounded hεi
    have hint1 : Integrable (fun x ↦ ϕ x * q ((ε i)⁻¹ • x)) volume := by
      refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ϕ) fun x hx ↦ by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])).mp ?_
      exact Integrable.mono' ((memLp_one_iff_integrable.mp hq_S).norm.const_mul Mϕ)
        (hϕ.continuous.aestronglyMeasurable.restrict.mul
          (aestronglyMeasurable_comp_inv_smul hq_loc.aestronglyMeasurable hεi).restrict)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hMϕ x) (norm_nonneg _))
    have hint2 : Integrable (fun x ↦ ϕ x * qBar) volume := hϕ_int.mul_const qBar
    have hsub := integral_sub hint1 hint2
    have hcongr : (fun x ↦ ϕ x * q ((ε i)⁻¹ • x) - ϕ x * qBar) =
        fun x ↦ ⟪h ((ε i)⁻¹ • x), ϕ x⟫_ℝ := funext fun x ↦ by
      simp [h, mul_sub]
    rw [hcongr] at hsub
    have hmul : ∫ x, ϕ x * qBar = qBar * ∫ x, ϕ x := by rw [integral_mul_const, mul_comm]
    linarith
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  simpa only [zero_add] using h0.add (tendsto_const_nhds (x := qBar * ∫ x, ϕ x))

/-- **Multivariate $\mathbb{Z}^d$-periodic $L^2$-weak averaging on bounded measurable sets
(`\label{lem:perhom-periodic-weak-l2}`(ii))**:
for any bounded measurable $S \subset \mathbb{R}^d$, $\mathbb{Z}^d$-periodic
$f : \mathbb{R}^d \to E$ with $f|_Q \in L^2(Q; E)$, and $\psi \in L^2(S; E)$,
$\lim_{\varepsilon \to 0^+} \int_S \langle f(\varepsilon^{-1} x), \psi(x) \rangle\,\mathrm{d}x =
\int_S \langle \int_Q f, \psi(x) \rangle\,\mathrm{d}x$. -/
theorem tendsto_setIntegral_inner_periodic_inv_smul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_per : IsZPeriodic f)
    (hf_Lp : MemLp f 2 (volume.restrict (unitCubeIcc d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSm : MeasurableSet S) (hSb : Bornology.IsBounded S)
    (ψ : Lp E 2 (volume.restrict S))
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝[>] 0)) :
    Tendsto (fun i ↦ ∫ x in S, ⟪f ((ε i)⁻¹ • x), ψ x⟫_ℝ) l
      (𝓝 (∫ x in S, ⟪∫ y in unitCubeIcc d, f y, ψ x⟫_ℝ)) := by
  let fBar : E := ∫ y in unitCubeIcc d, f y
  let g : EuclideanSpace ℝ (Fin d) → E := fun y ↦ f y - fBar
  have hg_per : IsZPeriodic g := hf_per.sub (isZPeriodic_const fBar)
  have hg_Lp : MemLp g 2 (volume.restrict (unitCubeIcc d)) := hf_Lp.sub (memLp_const fBar)
  have hg_int : IntegrableOn g (unitCubeIcc d) volume := hg_Lp.integrable one_le_two
  have hg_zero : ∫ y in unitCubeIcc d, g y = 0 := by
    dsimp [g]
    rw [integral_sub (hf_Lp.integrable one_le_two)
      (integrableOn_const (by rw [volume_unitCubeIcc]; exact ENNReal.one_ne_top)),
      setIntegral_const, Measure.real, volume_unitCubeIcc, ENNReal.toReal_one, one_smul, sub_self]
  obtain ⟨R, hR⟩ := hSb.subset_closedBall 0
  let Bstar : Set (EuclideanSpace ℝ (Fin d)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 0 + 2)
  have hBstar_cpt : IsCompact Bstar := isCompact_closedBall 0 _
  have hS_sub_B : S ⊆ Bstar := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]
    exact ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)).trans (by linarith)
  obtain ⟨Cstar, hCstar_pos, hCstar_bd⟩ :=
    eventually_norm_toLp_comp_inv_smul_le_of_isBounded hg_per hg_Lp hBstar_cpt.isBounded hε
  have hε_pos : ∀ᶠ i in l, 0 < ε i := hε.eventually self_mem_nhdsWithin
  suffices hzero : Tendsto (fun i ↦ ∫ x in S, ⟪g ((ε i)⁻¹ • x), ψ x⟫_ℝ) l (𝓝 0) by
    have hsplit : ∀ᶠ i in l, ∫ x in S, ⟪f ((ε i)⁻¹ • x), ψ x⟫_ℝ =
        (∫ x in S, ⟪g ((ε i)⁻¹ • x), ψ x⟫_ℝ) + ∫ x in S, ⟪fBar, ψ x⟫_ℝ := by
      filter_upwards [hε_pos] with i hεi
      let hgS := memLp_comp_inv_smul_of_isBounded hg_per hg_Lp hSb hεi
      have hi_g : Integrable (fun x ↦ ⟪g ((ε i)⁻¹ • x), ψ x⟫_ℝ) (volume.restrict S) :=
        (L2.integrable_inner (hgS.toLp _) ψ).congr
          (hgS.coeFn_toLp.mono fun x hx ↦ by
            have hx' : (hgS.toLp _) x = g ((ε i)⁻¹ • x) := hx
            change ⟪(hgS.toLp _) x, ψ x⟫_ℝ = _; rw [hx'])
      have hS_fin : volume S < ⊤ := (measure_mono hR).trans_lt measure_closedBall_lt_top
      have hconst_Lp : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ fBar) 2 (volume.restrict S) := by
        have : IsFiniteMeasure (volume.restrict S) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
        exact memLp_const fBar
      have hi_c : Integrable (fun x ↦ ⟪fBar, ψ x⟫_ℝ) (volume.restrict S) :=
        (L2.integrable_inner (hconst_Lp.toLp _) ψ).congr
          (hconst_Lp.coeFn_toLp.mono fun x hx ↦ by
            have hx' : (hconst_Lp.toLp _) x = fBar := hx
            change ⟪(hconst_Lp.toLp _) x, ψ x⟫_ℝ = _; rw [hx'])
      rw [← integral_add hi_g hi_c]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp [g]; rw [← inner_add_left, sub_add_cancel])
    refine Tendsto.congr' (hsplit.mono fun _ h ↦ h.symm) ?_
    simpa only [zero_add] using hzero.add tendsto_const_nhds
  rw [Metric.tendsto_nhds]; intro η hη
  let ψExt : EuclideanSpace ℝ (Fin d) → E := S.indicator ψ
  have hψExt_Lp : MemLp ψExt 2 volume :=
    (memLp_indicator_iff_restrict hSm.nullMeasurableSet).mpr (Lp.memLp ψ)
  let δ : ℝ := η / (2 * Cstar)
  have hδ_pos : 0 < δ := div_pos hη (by positivity)
  let bump : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨1 / (2 * ((n : ℝ) + 2)), 1 / ((n : ℝ) + 2), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      linarith [hn0]⟩
  obtain ⟨n, hn⟩ := ((TauCeti.tendsto_eLpNorm_normed_convolution_sub (phi := bump)
    ENNReal.ofNat_ne_top
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by dsimp [bump]; push_cast; ring) hψExt_Lp).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))).exists
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := (bump n).normed volume
  let φ : EuclideanSpace ℝ (Fin d) → E := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψExt
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (bump n).hasCompactSupport_normed.contDiff_convolution_left _ (bump n).contDiff_normed
      (hψExt_Lp.locallyIntegrable one_le_two)
  have hψExt_cpt : HasCompactSupport ψExt :=
    HasCompactSupport.intro (isCompact_closedBall 0 (max R 0)) fun x hx ↦
      indicator_of_notMem (fun hxS ↦ hx (by
        rw [mem_closedBall_zero_iff]
        exact (mem_closedBall_zero_iff.mp (hR hxS)).trans (le_max_left R 0))) _
  have hφ_cpt : HasCompactSupport φ :=
    (bump n).hasCompactSupport_normed.convolution _ hψExt_cpt
  have hφ_supp_B : tsupport φ ⊆ Bstar := by
    intro x hx
    have hsub : support φ ⊆ support ρ + support ψExt :=
      support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (f := ρ) (g := ψExt)
    have hcl : tsupport φ ⊆ closure (support ρ + support ψExt) := closure_mono hsub
    have hsum_in : support ρ + support ψExt ⊆ Bstar := by
      rintro _ ⟨u, hu, v, hv, rfl⟩
      rw [(bump n).support_normed_eq, mem_ball_zero_iff] at hu
      have hu_le : ‖u‖ ≤ 1 := hu.le.trans (by
        change 1 / ((n : ℝ) + 2) ≤ 1; rw [div_le_one (by positivity)]; linarith)
      have hv_le : ‖v‖ ≤ max R 0 := by
        have hvS : v ∈ S := by by_contra hnot; exact hv (indicator_of_notMem hnot _)
        exact (mem_closedBall_zero_iff.mp (hR hvS)).trans (le_max_left R 0)
      rw [mem_closedBall_zero_iff]
      calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
        _ ≤ max R 0 + 2 := by linarith
    exact (hcl.trans (closure_minimal hsum_in isClosed_closedBall)) hx
  have hφ_lim := (tendsto_integral_inner_zeroMean_contDiff_hasCompactSupport hg_per hg_int hg_zero
    hφ_cd hφ_cpt hε).eventually (Metric.ball_mem_nhds 0 (half_pos hη))
  filter_upwards [hε_pos, hCstar_bd, hφ_lim] with i hεi hC_i hφ_i
  rw [Real.dist_eq, sub_zero] at hφ_i ⊢
  let hgB := memLp_comp_inv_smul_of_isBounded hg_per hg_Lp hBstar_cpt.isBounded hεi
  have hdiff_Lp : MemLp (ψExt - φ) 2 (volume.restrict Bstar) :=
    (hψExt_Lp.sub (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cpt)).restrict Bstar
  have hdiff_norm : ‖hdiff_Lp.toLp (ψExt - φ)‖ < δ := by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_lt_of_lt_ofReal ?_
    calc eLpNorm (ψExt - φ) 2 (volume.restrict Bstar)
        ≤ eLpNorm (ψExt - φ) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (φ - ψExt) 2 volume := by rw [← neg_sub φ ψExt, eLpNorm_neg]
      _ < ENNReal.ofReal δ := hn
  have hS_eq_B : ∫ x in S, ⟪g ((ε i)⁻¹ • x), ψ x⟫_ℝ =
      ∫ x in Bstar, ⟪g ((ε i)⁻¹ • x), ψExt x⟫_ℝ := by
    rw [← integral_indicator hSm]
    symm
    rw [← integral_indicator hBstar_cpt.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem (hS_sub_B hxS), indicator_of_mem hxS]
      simp [ψExt, hxS]
    · simp [ψExt, hxS]
  have hφ_eq_B : ∫ x, ⟪g ((ε i)⁻¹ • x), φ x⟫_ℝ =
      ∫ x in Bstar, ⟪g ((ε i)⁻¹ • x), φ x⟫_ℝ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hnot : x ∉ tsupport φ := fun hs ↦ hx (hφ_supp_B hs)
      simp [image_eq_zero_of_notMem_tsupport hnot]).symm
  have hcs_B : |∫ x in Bstar, ⟪g ((ε i)⁻¹ • x), (ψExt - φ) x⟫_ℝ| ≤
      ‖hgB.toLp (fun x ↦ g ((ε i)⁻¹ • x))‖ * ‖hdiff_Lp.toLp (ψExt - φ)‖ := by
    have heq_in : ∫ x in Bstar, ⟪g ((ε i)⁻¹ • x), (ψExt - φ) x⟫_ℝ =
        ⟪hgB.toLp (fun x ↦ g ((ε i)⁻¹ • x)), hdiff_Lp.toLp (ψExt - φ)⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hgB.coeFn_toLp, hdiff_Lp.coeFn_toLp] with x hx1 hx2
      have hx1' : (hgB.toLp _) x = g ((ε i)⁻¹ • x) := hx1
      have hx2' : (hdiff_Lp.toLp _) x = (ψExt - φ) x := hx2
      change ⟪g ((ε i)⁻¹ • x), (ψExt - φ) x⟫_ℝ = ⟪(hgB.toLp _) x, (hdiff_Lp.toLp _) x⟫_ℝ
      rw [hx1', hx2']
    rw [heq_in]; exact abs_real_inner_le_norm _ _
  have hφB_Lp : MemLp φ 2 (volume.restrict Bstar) :=
    (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cpt).restrict Bstar
  have hi_ψB : Integrable (fun x ↦ ⟪g ((ε i)⁻¹ • x), ψExt x⟫_ℝ) (volume.restrict Bstar) :=
    (L2.integrable_inner (hgB.toLp _) ((hψExt_Lp.restrict Bstar).toLp ψExt)).congr
      (by
        filter_upwards [hgB.coeFn_toLp, (hψExt_Lp.restrict Bstar).coeFn_toLp] with x hx1 hx2
        have h1 : (hgB.toLp _) x = g ((ε i)⁻¹ • x) := hx1
        have h2 : ((hψExt_Lp.restrict Bstar).toLp ψExt) x = ψExt x := hx2
        change ⟪(hgB.toLp _) x, _⟫_ℝ = _; rw [h1, h2])
  have hi_φB : Integrable (fun x ↦ ⟪g ((ε i)⁻¹ • x), φ x⟫_ℝ) (volume.restrict Bstar) :=
    (L2.integrable_inner (hgB.toLp _) (hφB_Lp.toLp φ)).congr
      (by
        filter_upwards [hgB.coeFn_toLp, hφB_Lp.coeFn_toLp] with x hx1 hx2
        have h1 : (hgB.toLp _) x = g ((ε i)⁻¹ • x) := hx1
        have h2 : (hφB_Lp.toLp φ) x = φ x := hx2
        change ⟪(hgB.toLp _) x, _⟫_ℝ = _; rw [h1, h2])
  have hsplit_B : ∫ x in Bstar, ⟪g ((ε i)⁻¹ • x), ψExt x⟫_ℝ =
      (∫ x in Bstar, ⟪g ((ε i)⁻¹ • x), (ψExt - φ) x⟫_ℝ) +
        ∫ x in Bstar, ⟪g ((ε i)⁻¹ • x), φ x⟫_ℝ := by
    have hsub := integral_sub hi_ψB hi_φB
    have hcongr : ∫ x in Bstar, (⟪g ((ε i)⁻¹ • x), ψExt x⟫_ℝ - ⟪g ((ε i)⁻¹ • x), φ x⟫_ℝ) =
        ∫ x in Bstar, ⟪g ((ε i)⁻¹ • x), (ψExt - φ) x⟫_ℝ :=
      integral_congr_ae (ae_of_all _ fun x ↦ (inner_sub_right _ _ _).symm)
    linarith
  rw [hS_eq_B, hsplit_B, ← hφ_eq_B]
  have hprod_lt : ‖hgB.toLp (fun x ↦ g ((ε i)⁻¹ • x))‖ * ‖hdiff_Lp.toLp (ψExt - φ)‖ < η / 2 := by
    calc ‖hgB.toLp (fun x ↦ g ((ε i)⁻¹ • x))‖ * ‖hdiff_Lp.toLp (ψExt - φ)‖
        ≤ Cstar * ‖hdiff_Lp.toLp (ψExt - φ)‖ :=
          mul_le_mul_of_nonneg_right (hC_i hεi) (norm_nonneg _)
      _ < Cstar * δ := mul_lt_mul_of_pos_left hdiff_norm hCstar_pos
      _ = η / 2 := by dsimp [δ]; field_simp
  calc |(∫ x in Bstar, ⟪g ((ε i)⁻¹ • x), (ψExt - φ) x⟫_ℝ) + ∫ x, ⟪g ((ε i)⁻¹ • x), φ x⟫_ℝ|
      ≤ |∫ x in Bstar, ⟪g ((ε i)⁻¹ • x), (ψExt - φ) x⟫_ℝ| + |∫ x, ⟪g ((ε i)⁻¹ • x), φ x⟫_ℝ| :=
        abs_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add (hcs_B.trans_lt hprod_lt) hφ_i
    _ = η := add_halves η

end PeriodicWeakAveraging

end PaperLib.PeriodicHomogenization
