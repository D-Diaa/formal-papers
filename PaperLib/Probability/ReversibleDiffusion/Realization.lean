module

public import PaperLib.MeasureTheory.OptimalTransport.WeightedVariation
public import PaperLib.Probability.ReversibleDiffusion.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Meta.Megatheorem
import PaperLib.Probability.MarkovProcess.SubgeometricErgodicity
import PaperLib.Probability.ReversibleDiffusion.Ergodicity
import PaperLib.Probability.ReversibleDiffusion.Lyapunov

/-!
# Symmetric Divergence-Form Diffusions: Realization, Transition Density, and Polynomial Ergodicity

Canonical missing-pillar `megatheorem` declarations and `@[megatheorem_corollary]` ergonomic bundles
for reversible symmetric divergence-form diffusions on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$) with
coefficients $\pi, a \in C^{2, \gamma}_{\mathrm{loc}}(\mathbb{R}^d)$ satisfying $\pi > 0$ and
$a > 0$:

1. **Maximal local diffusion and conormally reflected Lyons–Zheng realization**
   (`ProbabilityTheory.ikeda_watanabe_divForm_diffusion_realization`): existence of a filtered
   maximal local strong/martingale realization `IsLocalDivFormDiffusion π a ℱ P X` up to explosion
   time `ballExplosionTime X`.
2. **Minimal positive reversible pre-explosion transition density**
   (`ProbabilityTheory.kent_divForm_transition_density`): existence of a jointly continuous,
   strictly positive fundamental solution `tdens` satisfying `HasPreExplosionTransitionDensity`.
3. **Subgeometric polynomial $f$-variation ergodicity (`@[megatheorem_corollary]`)**
   (`ProbabilityTheory.douc_fort_guillin_divForm_polynomial_ergodicity`): proved from
   `kent_divForm_transition_density` and
   `PaperLib.Probability.efVariationDist_semigroup_invariant_le_of_subgeometric_drift` via the
   time-shifted concave space-time Lyapunov supermartingale $G(s, y) = (V(y)^q + c q s)^{1/q} +
   \psi(s)$ ($q = 1 - \alpha$).
4. **Ergonomic realization and real-valued `fVariationDist` corollaries**:
   `exists_localDivFormDiffusion_with_preExplosionDensity`,
   `fVariationDist_le_of_dominated_weight_subgeometric_drift`, and
   `fVariationDist_le_polynomial_of_subgeometric_drift`.

## Main declarations

* `ProbabilityTheory.ikeda_watanabe_divForm_diffusion_realization`
* `ProbabilityTheory.kent_divForm_transition_density`
* `ProbabilityTheory.douc_fort_guillin_divForm_polynomial_ergodicity`
* `ProbabilityTheory.exists_localDivFormDiffusion_with_preExplosionDensity`
* `ProbabilityTheory.fVariationDist_le_of_dominated_weight_subgeometric_drift`
* `ProbabilityTheory.fVariationDist_le_polynomial_of_subgeometric_drift`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Canonical Megatheorems -/

/-- **Ikeda–Watanabe Maximal Local Diffusion & Fukushima–Oshima–Takeda Reflected Lyons–Zheng
Realization** (N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion
Processes*, 2nd ed., North-Holland Mathematical Library, vol. 24, North-Holland, Amsterdam, 1989,
Chapter IV, Theorems 2.3, 2.4, and 3.1, and Chapter II, Theorem 7.2'; M. Fukushima, Y. Oshima, and
M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*, 2nd rev. and ext. ed., De Gruyter
Studies in Mathematics, vol. 19, Walter de Gruyter, Berlin, 2011, Theorems 5.2.2 and 5.2.5):
for $d \ge 1$ and strictly positive $\pi, a \in C^{2, \gamma}_{\mathrm{loc}}(\mathbb{R}^d)$, there
exists a filtered probability-law family $(P_x)_{x \in \mathbb{R}^d}$ and process $X$ realizing
`IsLocalDivFormDiffusion π a ℱ P X` up to `ballExplosionTime X`. -/
megatheorem ikeda_watanabe_divForm_diffusion_realization
    {d : ℕ} (hd : 0 < d)
    {π a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_reg : IsLocHolderHessian π) (hπ_pos : ∀ x, 0 < π x)
    (ha_reg : IsLocHolderHessian a) (ha_pos : ∀ x, 0 < a x) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      IsLocalDivFormDiffusion π a ℱ P X

/-- **Kent–Ichihara–Kunita–Friedman Minimal Reversible Pre-Explosion Transition Density**
(J. Kent, *Time-reversible diffusions*, Adv. in Appl. Probab. 10 (1978), no. 4, 819–835,
Sections 2–3; K. Ichihara and H. Kunita, *A classification of the second order degenerate elliptic
operators and its probabilistic characterization*, Z. Wahrsch. Verw. Gebiete 30 (1974), 235–254,
Theorem 1; A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall,
Englewood Cliffs, NJ, 1964, Chapter 1 & Chapter 3, Section 7):
every maximal local symmetric divergence-form diffusion `IsLocalDivFormDiffusion π a ℱ P X` in
dimension $d \ge 1$ with strictly positive $\pi, a \in C^{2, \gamma}_{\mathrm{loc}}(\mathbb{R}^d)$
admits a jointly continuous, strictly positive minimal pre-explosion transition density `tdens`
satisfying Chapman–Kolmogorov and $\pi$-detailed balance (`HasPreExplosionTransitionDensity`). -/
megatheorem kent_divForm_transition_density
    {d : ℕ} (hd : 0 < d)
    {π a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_reg : IsLocHolderHessian π) (hπ_pos : ∀ x, 0 < π x)
    (ha_reg : IsLocHolderHessian a) (ha_pos : ∀ x, 0 < a x)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X) :
    ∃ tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      HasPreExplosionTransitionDensity π P X tdens

/-! ### 2. Subgeometric Polynomial $f$-Variation Ergodicity -/

section SubgeometricProof

private lemma isC12SpaceTimeOn_comp_spatial_pos {d : ℕ} {T : ℝ}
    {φ : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΦ_pos : ∀ y, 0 < Φ y)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ Ioi 0))
    (hψ_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ ψ t)
    (hψ_cont : ContinuousOn ψ (Icc 0 T))
    (hψ'_cont : ContinuousOn (deriv ψ) (Icc 0 T))
    (hφ_tdiff : ∀ t ∈ Icc 0 T, ∀ z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun u ↦ φ u z) t)
    (hφ_tcont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ φ u p.2) p.1) (Icc 0 T ×ˢ Ioi 0))
    (hφ_zcd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ 2 (φ t) (Ioi 0))
    (hφ_z1cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) (Icc 0 T ×ˢ Ioi 0))
    (hφ_z2cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (φ p.1)) p.2) (Icc 0 T ×ˢ Ioi 0)) :
    IsC12SpaceTimeOn T (fun t y ↦ φ t (Φ y) + ψ t) := by
  let pMap : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × ℝ := fun q ↦ (q.1, Φ q.2)
  have hpMap_cont : Continuous pMap := continuous_fst.prodMk (hΦ.continuous.comp continuous_snd)
  have hpMap_maps : MapsTo pMap (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ Ioi 0) :=
    fun q hq ↦ ⟨hq.1, hΦ_pos q.2⟩
  refine ⟨(hφ_cont.comp hpMap_cont.continuousOn hpMap_maps).add
      (hψ_cont.comp continuous_fst.continuousOn fun q hq ↦ hq.1),
    fun t ht y ↦ (hφ_tdiff t ht (Φ y) (hΦ_pos y)).add (hψ_diff t ht), ?_,
    fun t ht ↦ (contDiff_iff_contDiffAt.mpr fun y ↦
      ((hφ_zcd t ht).contDiffAt (Ioi_mem_nhds (hΦ_pos y))).comp y hΦ.contDiffAt).add contDiff_const,
    fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hcongr : EqOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun u ↦ φ u (Φ q.2) + ψ u) q.1)
        (fun q ↦ deriv (fun u ↦ φ u (Φ q.2)) q.1 + deriv ψ q.1) (Icc 0 T ×ˢ univ) :=
      fun q hq ↦ deriv_add (hφ_tdiff q.1 hq.1 (Φ q.2) (hΦ_pos q.2)) (hψ_diff q.1 hq.1)
    exact ((hφ_tcont.comp hpMap_cont.continuousOn hpMap_maps).add
      (hψ'_cont.comp continuous_fst.continuousOn fun q hq ↦ hq.1)).congr hcongr
  · have hcongr : EqOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        eucPartial i (fun y ↦ φ q.1 (Φ y) + ψ q.1) q.2)
        (fun q ↦ deriv (φ q.1) (Φ q.2) * eucPartial i Φ q.2) (Icc 0 T ×ˢ univ) :=
      fun q hq ↦ by
        dsimp only
        have hd1 : DifferentiableAt ℝ (φ q.1) (Φ q.2) :=
          ((hφ_zcd q.1 hq.1).contDiffAt (Ioi_mem_nhds (hΦ_pos q.2))).differentiableAt (by norm_num)
        have hdΦ : DifferentiableAt ℝ Φ q.2 :=
          (hΦ.contDiffAt (x := q.2)).differentiableAt (by norm_num)
        have hd_comp : DifferentiableAt ℝ (fun y ↦ φ q.1 (Φ y)) q.2 := hd1.comp q.2 hdΦ
        rw [eucPartial_add i hd_comp (differentiableAt_const _),
          eucPartial_comp_scalar i hd1 hdΦ, eucPartial_apply i (fun _ ↦ ψ q.1) q.2,
          fderiv_const_apply, zero_apply, add_zero]
    exact ((hφ_z1cont.comp hpMap_cont.continuousOn hpMap_maps).mul
      (((continuous_eucPartial (hΦ.of_le (by norm_num)) i).comp continuous_snd).continuousOn)).congr
      hcongr
  · have hcongr : EqOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        eucHessian i j (fun y ↦ φ q.1 (Φ y) + ψ q.1) q.2)
        (fun q ↦ deriv (deriv (φ q.1)) (Φ q.2) * eucPartial i Φ q.2 * eucPartial j Φ q.2 +
          deriv (φ q.1) (Φ q.2) * eucHessian i j Φ q.2) (Icc 0 T ×ˢ univ) :=
      fun q hq ↦ by
        dsimp only
        have hcd_q := hφ_zcd q.1 hq.1
        have hd1 : ∀ y, DifferentiableAt ℝ (φ q.1) (Φ y) := fun y ↦
          (hcd_q.contDiffAt (Ioi_mem_nhds (hΦ_pos y))).differentiableAt (by norm_num)
        have hd2 : DifferentiableAt ℝ (deriv (φ q.1)) (Φ q.2) :=
          ((hcd_q.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
            (Ioi_mem_nhds (hΦ_pos q.2))).differentiableAt one_ne_zero
        have hpj : eucPartial j (fun y ↦ φ q.1 (Φ y) + ψ q.1) =
            eucPartial j (fun y ↦ φ q.1 (Φ y)) := by
          ext y
          have hdΦ : DifferentiableAt ℝ Φ y :=
            (hΦ.contDiffAt (x := y)).differentiableAt (by norm_num)
          have hd_comp : DifferentiableAt ℝ (fun z ↦ φ q.1 (Φ z)) y := (hd1 y).comp y hdΦ
          rw [eucPartial_add j hd_comp (differentiableAt_const _),
            eucPartial_apply j (fun _ ↦ ψ q.1) y, fderiv_const_apply,
            zero_apply, add_zero]
        rw [eucHessian_apply, hpj, ← eucHessian_apply,
          eucHessian_comp_scalar i j hΦ (Eventually.of_forall hd1) hd2]
    have hcont1 := ((hφ_z2cont.comp hpMap_cont.continuousOn hpMap_maps).mul
      (((continuous_eucPartial (hΦ.of_le (by norm_num)) i).comp continuous_snd).continuousOn)).mul
      (((continuous_eucPartial (hΦ.of_le (by norm_num)) j).comp continuous_snd).continuousOn)
    have hcont2 := (hφ_z1cont.comp hpMap_cont.continuousOn hpMap_maps).mul
      (((continuous_eucHessian hΦ i j).comp continuous_snd).continuousOn)
    exact (hcont1.add hcont2).congr hcongr

private lemma shifted_lyapunov_one_step {d : ℕ}
    {π a : EuclideanSpace ℝ (Fin d) → ℝ} (ha_pos : ∀ x, 0 < a x)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_reg : ContDiff ℝ 2 V) (hV_ge_one : ∀ x, 1 ≤ V x)
    {α c b R₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hb : 0 ≤ b)
    (hdrift : ∀ x, divFormGenerator π a V x ≤
      -c * (V x) ^ α +
        b * (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).indicator (fun _ ↦ (1 : ℝ)) x) :
    let q : ℝ := 1 - α
    let W : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ((V y) ^ q + c * q) ^ (1 / q)
    let B₁ : ℝ := (b / c) * ((1 + c * q) ^ (1 / q) - 1)
    ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω ↦ W (X 1 ω)) (P x) ∧ ∫ ω, W (X 1 ω) ∂P x ≤ V x + B₁ := by
  intro q W B₁ x
  have hq0 : 0 < q := sub_pos.mpr hα1
  have hq_inv_gt1 : 0 < 1 / q - 1 := by
    have : 1 < 1 / q := (one_lt_div hq0).mpr (by dsimp only [q]; linarith)
    linarith
  let φ : ℝ → ℝ → ℝ := fun s v ↦ (v ^ q + c * q * s) ^ (1 / q)
  let ψ : ℝ → ℝ := fun s ↦ (b / c) * ((1 + c * q) ^ (1 / q) - (1 + c * q * s) ^ (1 / q))
  have hbase_pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ioi (0 : ℝ), 0 < v ^ q + c * q * s :=
    fun s hs v hv ↦ add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hv q)
      (mul_nonneg (mul_nonneg hc.le hq0.le) hs.1)
  have h1base_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + c * q * s :=
    fun s hs ↦ add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg hc.le hq0.le) hs.1)
  have hφ_td : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u ↦ φ u v) (c * (v ^ q + c * q * s) ^ (1 / q - 1)) s := by
    intro s hs v hv
    have h1 : HasDerivAt (fun u ↦ v ^ q + c * q * u) (c * q) s := by
      simpa using ((hasDerivAt_id s).const_mul (c * q)).const_add (v ^ q)
    have h2 := Real.hasDerivAt_rpow_const (p := 1 / q) (Or.inl (hbase_pos s hs v hv).ne')
    refine (h2.comp s h1).congr_deriv ?_
    field_simp [hq0.ne']
  have hψ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (-b * (1 + c * q * s) ^ (1 / q - 1)) s := by
    intro s hs
    have h1 : HasDerivAt (fun u ↦ 1 + c * q * u) (c * q) s := by
      simpa using ((hasDerivAt_id s).const_mul (c * q)).const_add (1 : ℝ)
    have h2 := Real.hasDerivAt_rpow_const (p := 1 / q) (Or.inl (h1base_pos s hs).ne')
    have h3 := ((h2.comp s h1).const_sub ((1 + c * q) ^ (1 / q))).const_mul (b / c)
    refine h3.congr_deriv ?_
    field_simp [hq0.ne', hc.ne']
  have hφ_vd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ioi (0 : ℝ),
      HasDerivAt (φ s) ((v ^ q + c * q * s) ^ (1 / q - 1) * v ^ (q - 1)) v := by
    intro s hs v hv
    have h1 : HasDerivAt (fun u ↦ u ^ q + c * q * s) (q * v ^ (q - 1)) v := by
      simpa using (Real.hasDerivAt_rpow_const (p := q) (Or.inl hv.ne')).add_const (c * q * s)
    have h2 := Real.hasDerivAt_rpow_const (p := 1 / q) (Or.inl (hbase_pos s hs v hv).ne')
    refine (h2.comp v h1).congr_deriv ?_
    field_simp [hq0.ne']
  have hφ_vd_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ioi (0 : ℝ),
      deriv (φ s) v = (1 + c * q * s * v ^ (-q)) ^ (1 / q - 1) := by
    intro s hs v (hv : 0 < v)
    rw [(hφ_vd s hs v hv).deriv]
    have hvq : 0 < v ^ q := Real.rpow_pos_of_pos hv q
    have hcqs : 0 ≤ c * q * s := mul_nonneg (mul_nonneg hc.le hq0.le) hs.1
    have hfac : v ^ q + c * q * s = v ^ q * (1 + c * q * s * v ^ (-q)) := by
      have hmul : v ^ q * v ^ (-q) = 1 := by
        rw [← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero]
      linear_combination -(c * q * s) * hmul
    rw [hfac, Real.mul_rpow hvq.le (by positivity), ← Real.rpow_mul hv.le, mul_assoc,
      mul_comm ((1 + c * q * s * v ^ (-q)) ^ (1 / q - 1)) (v ^ (q - 1)), ← mul_assoc,
      ← Real.rpow_add hv, show q * (1 / q - 1) + (q - 1) = 0 by field_simp [hq0.ne']; ring,
      Real.rpow_zero, one_mul]
  have hφ_vdd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Ioi (0 : ℝ),
      deriv (deriv (φ s)) v =
        (1 / q - 1) * (1 + c * q * s * v ^ (-q)) ^ (1 / q - 2) *
          (c * q * s * ((-q) * v ^ (-q - 1))) := by
    intro s hs v (hv : 0 < v)
    have hcqs : 0 ≤ c * q * s := mul_nonneg (mul_nonneg hc.le hq0.le) hs.1
    have hloc : deriv (φ s) =ᶠ[𝓝 v] fun u ↦ (1 + c * q * s * u ^ (-q)) ^ (1 / q - 1) :=
      Filter.mem_of_superset (Ioi_mem_nhds hv) fun u hu ↦ hφ_vd_eq s hs u hu
    rw [hloc.deriv_eq]
    have hpos : 0 < 1 + c * q * s * v ^ (-q) := by positivity
    have h1 : HasDerivAt (fun u ↦ 1 + c * q * s * u ^ (-q))
        (c * q * s * ((-q) * v ^ (-q - 1))) v := by
      simpa using ((Real.hasDerivAt_rpow_const (p := -q) (Or.inl hv.ne')).const_mul
        (c * q * s)).const_add 1
    have h2 := Real.hasDerivAt_rpow_const (p := 1 / q - 1) (Or.inl hpos.ne')
    rw [show (fun u ↦ (1 + c * q * s * u ^ (-q)) ^ (1 / q - 1)) =
      (fun w ↦ w ^ (1 / q - 1)) ∘ (fun u ↦ 1 + c * q * s * u ^ (-q)) from rfl,
      (h2.comp v h1).deriv]
    have hexp : (1 / q - 1) - 1 = 1 / q - 2 := by ring
    rw [hexp]
  have hG_c12 : IsC12SpaceTimeOn 1 (fun s y ↦ φ s (V y) + ψ s) := by
    refine isC12SpaceTimeOn_comp_spatial_pos hV_reg (fun y ↦ zero_lt_one.trans_le (hV_ge_one y))
      ?_ (fun s hs ↦ (hψ_d s hs).differentiableAt) ?_ ?_
      (fun s hs v hv ↦ (hφ_td s hs v hv).differentiableAt) ?_ ?_ ?_ ?_
    · exact (((continuous_snd.rpow_const fun _ ↦ Or.inr hq0.le).add
        (continuous_const.mul continuous_fst)).rpow_const
        fun _ ↦ Or.inr (div_nonneg zero_le_one hq0.le)).continuousOn
    · exact (continuous_const.mul (continuous_const.sub
        (((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
          fun _ ↦ Or.inr (div_nonneg zero_le_one hq0.le))))).continuousOn
    · refine ContinuousOn.congr ?_ fun s hs ↦ (hψ_d s hs).deriv
      exact (continuous_const.mul
        ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
          fun _ ↦ Or.inr hq_inv_gt1.le)).continuousOn
    · refine ContinuousOn.congr ?_ fun p hp ↦ (hφ_td p.1 hp.1 p.2 hp.2).deriv
      exact (continuous_const.mul (((continuous_snd.rpow_const fun _ ↦ Or.inr hq0.le).add
        (continuous_const.mul continuous_fst)).rpow_const
        fun _ ↦ Or.inr hq_inv_gt1.le)).continuousOn
    · intro s hs v hv
      exact ((Real.contDiffAt_rpow_const_of_ne (hbase_pos s hs v hv).ne').comp v
        ((Real.contDiffAt_rpow_const_of_ne hv.ne').add contDiffAt_const)).contDiffWithinAt
    · refine ContinuousOn.congr ?_ fun p hp ↦ hφ_vd_eq p.1 hp.1 p.2 hp.2
      have hsub : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + c * q * p.1 * p.2 ^ (-q))
          (Icc 0 1 ×ˢ Ioi 0) :=
        continuousOn_const.add ((continuousOn_const.mul continuousOn_fst).mul
          (continuousOn_snd.rpow_const fun p hp ↦ Or.inl (ne_of_gt hp.2)))
      exact hsub.rpow_const fun _ _ ↦ Or.inr hq_inv_gt1.le
    · refine ContinuousOn.congr ?_ fun p hp ↦ hφ_vdd p.1 hp.1 p.2 hp.2
      have hsub : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + c * q * p.1 * p.2 ^ (-q))
          (Icc 0 1 ×ˢ Ioi 0) :=
        continuousOn_const.add ((continuousOn_const.mul continuousOn_fst).mul
          (continuousOn_snd.rpow_const fun p hp ↦ Or.inl (ne_of_gt hp.2)))
      have hsub_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), 1 + c * q * p.1 * p.2 ^ (-q) ≠ 0 :=
        fun p hp ↦ by
          have hcqp : 0 ≤ c * q * p.1 := mul_nonneg (mul_nonneg hc.le hq0.le) hp.1.1
          have hv : 0 < p.2 := hp.2
          positivity
      exact (continuousOn_const.mul (hsub.rpow_const fun p hp ↦ Or.inl (hsub_ne p hp))).mul
        ((continuousOn_const.mul continuousOn_fst).mul (continuousOn_const.mul
          (continuousOn_snd.rpow_const fun p hp ↦ Or.inl (ne_of_gt hp.2))))
  have hG_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, 0 ≤ φ s (V y) + ψ s := by
    intro s hs y
    have h1 : 0 ≤ φ s (V y) := Real.rpow_nonneg (hbase_pos s hs (V y)
      (zero_lt_one.trans_le (hV_ge_one y))).le _
    have h2 : 0 ≤ ψ s := mul_nonneg (div_nonneg hb hc.le) (sub_nonneg.mpr
      (Real.rpow_le_rpow (h1base_pos s hs).le
        (by nlinarith [hs.2, mul_pos hc hq0]) (div_nonneg zero_le_one hq0.le)))
    linarith
  have hG_drift : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
      deriv (fun u ↦ φ u (V y) + ψ u) s + divFormGenerator π a (fun z ↦ φ s (V z) + ψ s) y ≤ 0 := by
    intro s hs y
    have hVy_pos : 0 < V y := zero_lt_one.trans_le (hV_ge_one y)
    have hdt : deriv (fun u ↦ φ u (V y) + ψ u) s =
        c * ((V y) ^ q + c * q * s) ^ (1 / q - 1) - b * (1 + c * q * s) ^ (1 / q - 1) := by
      have hsum := ((hφ_td s hs (V y) hVy_pos).add (hψ_d s hs)).deriv
      change deriv (fun u ↦ φ u (V y) + ψ u) s = _ at hsum
      rw [hsum]
      ring
    have hd1 : ∀ z, DifferentiableAt ℝ (φ s) (V z) := fun z ↦
      (hφ_vd s hs (V z) (zero_lt_one.trans_le (hV_ge_one z))).differentiableAt
    have hcd : ContDiffOn ℝ 2 (φ s) (Ioi 0) := fun v hv ↦
      ((Real.contDiffAt_rpow_const_of_ne (hbase_pos s hs v hv).ne').comp v
        ((Real.contDiffAt_rpow_const_of_ne hv.ne').add contDiffAt_const)).contDiffWithinAt
    have hd2 : DifferentiableAt ℝ (deriv (φ s)) (V y) :=
      ((hcd.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
        (Ioi_mem_nhds hVy_pos)).differentiableAt one_ne_zero
    have hφV_cd : ContDiff ℝ 2 (fun z ↦ φ s (V z)) := contDiff_iff_contDiffAt.mpr fun z ↦
      (hcd.contDiffAt (Ioi_mem_nhds (zero_lt_one.trans_le (hV_ge_one z)))).comp z hV_reg.contDiffAt
    have hgen_eq : divFormGenerator π a (fun z ↦ φ s (V z) + ψ s) y =
        deriv (φ s) (V y) * divFormGenerator π a V y +
          a y * deriv (deriv (φ s)) (V y) * ‖eucGrad V y‖ ^ 2 := by
      rw [PaperLib.ProbabilityTheory.divFormGenerator_add_const π a hφV_cd (ψ s) y,
        divFormGenerator_apply,
        eucGrad_comp_scalar (hd1 y) ((hV_reg.contDiffAt (x := y)).differentiableAt (by norm_num)),
        inner_smul_right, eucLaplacian_comp_scalar hV_reg (Eventually.of_forall hd1) hd2,
        divFormGenerator_apply]
      ring
    have hdd_nonpos : deriv (deriv (φ s)) (V y) ≤ 0 := by
      rw [hφ_vdd s hs (V y) hVy_pos]
      have hcqs : 0 ≤ c * q * s := mul_nonneg (mul_nonneg hc.le hq0.le) hs.1
      have hpos1 : 0 < 1 + c * q * s * (V y) ^ (-q) := by positivity
      have hfac1 : 0 ≤ (1 / q - 1) * (1 + c * q * s * (V y) ^ (-q)) ^ (1 / q - 2) := by positivity
      have hnonneg2 : 0 ≤ c * q * s * (q * (V y) ^ (-q - 1)) := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hfac1 (by linarith)
    have hgen_le : divFormGenerator π a (fun z ↦ φ s (V z) + ψ s) y ≤
        deriv (φ s) (V y) * divFormGenerator π a V y := by
      rw [hgen_eq]
      have hquad : a y * deriv (deriv (φ s)) (V y) * ‖eucGrad V y‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (ha_pos y).le hdd_nonpos) (sq_nonneg _)
      linarith
    have hd1_nn : 0 ≤ deriv (φ s) (V y) := by
      rw [hφ_vd_eq s hs (V y) hVy_pos]
      have hcqs : 0 ≤ c * q * s := mul_nonneg (mul_nonneg hc.le hq0.le) hs.1
      positivity
    have hd1_le : deriv (φ s) (V y) ≤ (1 + c * q * s) ^ (1 / q - 1) := by
      rw [hφ_vd_eq s hs (V y) hVy_pos]
      have hcqs : 0 ≤ c * q * s := mul_nonneg (mul_nonneg hc.le hq0.le) hs.1
      have hVq_le : (V y) ^ (-q) ≤ 1 := by
        simpa [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le (hV_ge_one y) (neg_nonpos.mpr hq0.le)
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) hq_inv_gt1.le
    have hV_drift_le : divFormGenerator π a V y ≤ -c * (V y) ^ α + b := by
      have hind : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).indicator
          (fun _ ↦ (1 : ℝ)) y ≤ 1 := by
        by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀
        · simp [hy]
        · simp [hy]
      have := hdrift y
      nlinarith
    have hcancel : deriv (φ s) (V y) * (c * (V y) ^ α) =
        c * ((V y) ^ q + c * q * s) ^ (1 / q - 1) := by
      rw [(hφ_vd s hs (V y) hVy_pos).deriv]
      have hpow : (V y) ^ (q - 1) * (V y) ^ α = 1 := by
        rw [← Real.rpow_add hVy_pos, show q - 1 + α = 0 by dsimp only [q]; ring, Real.rpow_zero]
      calc ((V y) ^ q + c * q * s) ^ (1 / q - 1) * (V y) ^ (q - 1) * (c * (V y) ^ α)
          = c * ((V y) ^ q + c * q * s) ^ (1 / q - 1) * ((V y) ^ (q - 1) * (V y) ^ α) := by ring
        _ = c * ((V y) ^ q + c * q * s) ^ (1 / q - 1) := by rw [hpow, mul_one]
    have hmul_le : deriv (φ s) (V y) * divFormGenerator π a V y ≤
        -c * ((V y) ^ q + c * q * s) ^ (1 / q - 1) + b * (1 + c * q * s) ^ (1 / q - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hV_drift_le hd1_nn
      have h2 := mul_le_mul_of_nonneg_left hd1_le hb
      linarith
    linarith
  have hsup :=
    PaperLib.ProbabilityTheory.IsLocalDivFormDiffusion.integral_le_of_spacetime_supermartingale
      hdiff hnonexp zero_lt_one hG_c12 hG_nn hG_drift x
  have hG1 : ∀ y, φ 1 (V y) + ψ 1 = W y := fun y ↦ by
    simp only [φ, ψ, W, mul_one, sub_self, mul_zero, add_zero]
  have hG0 : φ 0 (V x) + ψ 0 = V x + B₁ := by
    simp only [φ, ψ, B₁, mul_zero, add_zero, Real.one_rpow]
    rw [← Real.rpow_mul (zero_le_one.trans (hV_ge_one x)), mul_one_div_cancel hq0.ne',
      Real.rpow_one]
  simpa only [hG1, hG0] using hsup

end SubgeometricProof

/-- **Douc–Fort–Guillin Subgeometric Polynomial $f$-Variation Ergodicity**
(R. Douc, G. Fort, and A. Guillin, *Subgeometric rates of convergence of $f$-ergodic strong Markov
processes*, Stochastic Process. Appl. 119 (2009), no. 3, 897–923, Theorems 3.2 and 3.4):
for a non-explosive symmetric divergence-form diffusion in dimension $d \ge 1$ with strictly
positive $\pi, a \in C^{2, \gamma}_{\mathrm{loc}}(\mathbb{R}^d)$, $\pi \in L^1(\mathbb{R}^d)$, and
coercive $C^2$ Lyapunov function $V \ge 1$ satisfying
$\mathcal{L}_{\pi, a} V \le -c V^\alpha + b \mathbf{1}_{\bar{B}_{R_0}}$ ($0 < \alpha < 1$,
$c > 0$, $b \ge 0$, $R_0 > 0$), for every $0 \le \eta < \alpha$ there exists $C > 0$ such that
`efVariationDist (fun y ↦ (V y) ^ η) ((P x).map (X t)) (lebesgueDensityMeasure π)` is bounded by
`ENNReal.ofReal (C * V x * (t + 1) ^ (-(α - η) / (1 - α)))` for all $x \in \mathbb{R}^d$ and
$t \ge 0$. -/
@[megatheorem_corollary]
theorem douc_fort_guillin_divForm_polynomial_ergodicity
    {d : ℕ} (hd : 0 < d)
    {π a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_reg : IsLocHolderHessian π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (ha_reg : IsLocHolderHessian a) (ha_pos : ∀ x, 0 < a x)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_reg : ContDiff ℝ 2 V) (hV_ge_one : ∀ x, 1 ≤ V x)
    (hV_coercive : Tendsto V (comap norm atTop) atTop)
    {α c b R₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hb : 0 ≤ b) (hR₀ : 0 < R₀)
    (hdrift : ∀ x, divFormGenerator π a V x ≤
      -c * (V x) ^ α +
        b * (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).indicator (fun _ ↦ (1 : ℝ)) x)
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 ≤ t →
      let _ : IsProbabilityMeasure ((P x).map (X t)) :=
        ⟨by rw [Measure.map_apply (hdiff.measurable_X t) MeasurableSet.univ, preimage_univ,
          @measure_univ _ _ (P x) (hdiff.isProb x)]⟩
      let _ : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
        isProbabilityMeasure_lebesgueDensityMeasure hπ_reg.contDiff.continuous hπ_pos hπ_int
      MeasureTheory.efVariationDist (fun y ↦ (V y) ^ η) ((P x).map (X t))
          (lebesgueDensityMeasure π) ≤
        ENNReal.ofReal (C * V x * (t + 1) ^ (-(α - η) / (1 - α))) := by
  let _ : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
    isProbabilityMeasure_lebesgueDensityMeasure hπ_reg.contDiff.continuous hπ_pos hπ_int
  set q : ℝ := 1 - α
  have hq0 : 0 < q := sub_pos.mpr hα1
  set W : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ((V y) ^ q + c * q) ^ (1 / q)
  set C₀ : ℝ := (1 + c * q) ^ (1 / q)
  set B₁ : ℝ := (b / c) * (C₀ - 1)
  set c₁ : ℝ := c * C₀ ^ (-α)
  have hC₀_gt1 : 1 < C₀ :=
    Real.one_lt_rpow (by linarith [mul_pos hc hq0]) (div_pos zero_lt_one hq0)
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans hC₀_gt1
  have hB₁_nn : 0 ≤ B₁ := mul_nonneg (div_nonneg hb hc.le) (sub_nonneg.mpr hC₀_gt1.le)
  have hc₁_pos : 0 < c₁ := by positivity
  have hW_cont : Continuous W :=
    ((hV_reg.continuous.rpow_const fun _ ↦ Or.inr hq0.le).add continuous_const).rpow_const
      fun _ ↦ Or.inr (div_nonneg zero_le_one hq0.le)
  have hW_meas : Measurable W := hW_cont.measurable
  have hV_le_W : ∀ y, V y ≤ W y := fun y ↦ by
    have hVy_nn : 0 ≤ V y := zero_le_one.trans (hV_ge_one y)
    have h1 : V y = ((V y) ^ q) ^ (1 / q) := by
      rw [← Real.rpow_mul hVy_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hVy_nn q)
      (le_add_of_nonneg_right (mul_nonneg hc.le hq0.le)) (div_nonneg zero_le_one hq0.le)
  have hW_ge1 : ∀ y, 1 ≤ W y := fun y ↦ (hV_ge_one y).trans (hV_le_W y)
  have hW_le_CV : ∀ y, W y ≤ C₀ * V y := fun y ↦ by
    have hVy_nn : 0 ≤ V y := zero_le_one.trans (hV_ge_one y)
    have hVyq_ge1 : 1 ≤ (V y) ^ q := Real.one_le_rpow (hV_ge_one y) hq0.le
    have hsum : (V y) ^ q + c * q ≤ (1 + c * q) * (V y) ^ q := by
      nlinarith [mul_pos hc hq0]
    calc W y ≤ ((1 + c * q) * (V y) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hVy_nn q) (mul_nonneg hc.le hq0.le))
            hsum (div_nonneg zero_le_one hq0.le)
      _ = C₀ * ((V y) ^ q) ^ (1 / q) :=
          Real.mul_rpow (by linarith [mul_pos hc hq0]) (Real.rpow_nonneg hVy_nn q)
      _ = C₀ * V y := by rw [← Real.rpow_mul hVy_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hW_sub_V : ∀ y, c₁ * (W y) ^ α ≤ W y - V y := fun y ↦ by
    have hVy_pos : 0 < V y := zero_lt_one.trans_le (hV_ge_one y)
    have hlt : (V y) ^ q < (V y) ^ q + c * q := lt_add_of_pos_right _ (mul_pos hc hq0)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun u : ℝ ↦ u ^ (1 / q)) hlt
      ((continuous_id.rpow_const fun _ ↦ Or.inr (div_nonneg zero_le_one hq0.le)).continuousOn)
      (fun u hu ↦ by
        have hu_pos : 0 < u := (Real.rpow_pos_of_pos hVy_pos q).trans hu.1
        exact (Real.hasDerivAt_rpow_const (p := 1 / q)
          (Or.inl hu_pos.ne')).differentiableAt.differentiableWithinAt)
    have hξ_pos : 0 < ξ := (Real.rpow_pos_of_pos hVy_pos q).trans hξ.1
    rw [(Real.hasDerivAt_rpow_const (p := 1 / q) (Or.inl hξ_pos.ne')).deriv,
      eq_div_iff (sub_pos.mpr hlt).ne', ← Real.rpow_mul hVy_pos.le,
      mul_one_div_cancel hq0.ne', Real.rpow_one] at hslope
    have hq_inv_gt1 : 0 ≤ 1 / q - 1 := by
      have : 1 ≤ 1 / q := (one_le_div hq0).mpr (by dsimp only [q]; linarith)
      linarith
    have hξ_ge : ((V y) ^ q) ^ (1 / q - 1) ≤ ξ ^ (1 / q - 1) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hVy_pos q).le hξ.1.le hq_inv_gt1
    have hpow_eq : ((V y) ^ q) ^ (1 / q - 1) = (V y) ^ α := by
      rw [← Real.rpow_mul hVy_pos.le]
      congr 1; field_simp [hq0.ne']; dsimp only [q]; ring
    have hWV_ge : c * (V y) ^ α ≤ W y - V y := by
      have h1 : (1 / q) * ((V y) ^ q) ^ (1 / q - 1) * ((V y) ^ q + c * q - (V y) ^ q) ≤
          (1 / q) * ξ ^ (1 / q - 1) * ((V y) ^ q + c * q - (V y) ^ q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_ge (div_nonneg zero_le_one hq0.le))
          (sub_pos.mpr hlt).le
      rw [hslope, hpow_eq] at h1
      have hsimpl : (1 / q) * (V y) ^ α * ((V y) ^ q + c * q - (V y) ^ q) = c * (V y) ^ α := by
        have : (V y) ^ q + c * q - (V y) ^ q = c * q := by ring
        rw [this]; field_simp [hq0.ne']
      linarith
    have hVα_ge : C₀ ^ (-α) * (W y) ^ α ≤ (V y) ^ α := by
      have h1 : C₀⁻¹ * W y ≤ V y := (inv_mul_le_iff₀ hC₀_pos).mpr (hW_le_CV y)
      calc C₀ ^ (-α) * (W y) ^ α = (C₀⁻¹) ^ α * (W y) ^ α := by
            rw [Real.inv_rpow hC₀_pos.le, Real.rpow_neg hC₀_pos.le]
        _ = (C₀⁻¹ * W y) ^ α := (Real.mul_rpow (inv_nonneg.mpr hC₀_pos.le)
            (zero_le_one.trans (hW_ge1 y))).symm
        _ ≤ (V y) ^ α := Real.rpow_le_rpow (by positivity) h1 hα0.le
    calc c₁ * (W y) ^ α = c * (C₀ ^ (-α) * (W y) ^ α) := by dsimp only [c₁]; ring
      _ ≤ c * (V y) ^ α := mul_le_mul_of_nonneg_left hVα_ge hc.le
      _ ≤ W y - V y := hWV_ge
  set κ := diffusionTransitionKernel P X hdiff.measurable_prob hdiff.measurable_X
  have hsemi : IsMarkovSemigroup κ := hdiff.isMarkovSemigroup_diffusionTransitionKernel hnonexp
  have hdrift1 : ∀ x, Integrable W (κ 1 x) ∧ ∫ y, W y ∂(κ 1 x) ≤ W x - c₁ * (W x) ^ α + B₁ := by
    intro x
    obtain ⟨hint, hle⟩ :=
      shifted_lyapunov_one_step ha_pos hdiff hnonexp hV_reg hV_ge_one hα0 hα1 hc hb hdrift x
    have hκ1 : κ 1 x = (P x).map (X 1) :=
      diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X zero_le_one x
    rw [hκ1]
    have hint_map : Integrable W ((P x).map (X 1)) :=
      (integrable_map_measure hW_meas.aestronglyMeasurable (hdiff.measurable_X 1).aemeasurable).mpr
        hint
    refine ⟨hint_map, ?_⟩
    rw [integral_map (hdiff.measurable_X 1).aemeasurable hW_meas.aestronglyMeasurable]
    linarith [hW_sub_V x]
  have hgen_le_b : ∀ y, divFormGenerator π a V y ≤ b := fun y ↦ by
    have hind : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).indicator
        (fun _ ↦ (1 : ℝ)) y ≤ 1 := by
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀
      · simp [hy]
      · simp [hy]
    have hVα : 0 ≤ (V y) ^ α := Real.rpow_nonneg (zero_le_one.trans (hV_ge_one y)) α
    nlinarith [hdrift y]
  set C_short : ℝ := C₀ * (1 + b)
  have hC_short_pos : 0 < C_short := by positivity
  have hshort : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable W (κ r x) ∧ ∫ y, W y ∂(κ r x) ≤ C_short * W x := by
    intro r hr x
    obtain ⟨hVr_int, hVr_le⟩ :=
      PaperLib.ProbabilityTheory.IsLocalDivFormDiffusion.integral_le_linear_growth
        hdiff hnonexp hV_reg (fun y ↦ zero_le_one.trans (hV_ge_one y)) hb hgen_le_b x hr.1
    have hκr : κ r x = (P x).map (X r) :=
      diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X hr.1 x
    rw [hκr]
    have hV_map : Integrable V ((P x).map (X r)) :=
      (integrable_map_measure hV_reg.continuous.measurable.aestronglyMeasurable
        (hdiff.measurable_X r).aemeasurable).mpr hVr_int
    have hW_map : Integrable W ((P x).map (X r)) :=
      (hV_map.const_mul C₀).mono' hW_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hW_ge1 y))]
        exact hW_le_CV y)
    refine ⟨hW_map, ?_⟩
    calc ∫ y, W y ∂((P x).map (X r))
        ≤ ∫ y, C₀ * V y ∂((P x).map (X r)) := integral_mono hW_map (hV_map.const_mul C₀) hW_le_CV
      _ = C₀ * ∫ y, V y ∂((P x).map (X r)) := integral_const_mul _ _
      _ = C₀ * ∫ ω, V (X r ω) ∂P x := by
          rw [integral_map (hdiff.measurable_X r).aemeasurable
            hV_reg.continuous.measurable.aestronglyMeasurable]
      _ ≤ C₀ * (V x + b * r) := mul_le_mul_of_nonneg_left hVr_le hC₀_pos.le
      _ ≤ C₀ * ((1 + b) * V x) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hV_ge_one x, hr.2, hb]) hC₀_pos.le
      _ ≤ C_short * W x := by dsimp only [C_short]; nlinarith [hV_le_W x]
  set R : ℝ := max R₀ ((4 * B₁ / c₁) ^ (1 / α))
  have hR_pos : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hR_drift : 4 * B₁ ≤ c₁ * R ^ α := by
    have h4B : 0 ≤ 4 * B₁ / c₁ := by positivity
    have hle : (4 * B₁ / c₁) ^ (1 / α) ≤ R := le_max_right _ _
    have h1 : 4 * B₁ / c₁ ≤ R ^ α := by
      have heq : 4 * B₁ / c₁ = ((4 * B₁ / c₁) ^ (1 / α)) ^ α := by
        rw [← Real.rpow_mul h4B, one_div_mul_cancel hα0.ne', Real.rpow_one]
      rw [heq]
      exact Real.rpow_le_rpow (Real.rpow_nonneg h4B _) hle hα0.le
    exact (div_le_iff₀ hc₁_pos).mp h1 |>.trans_eq (mul_comm _ _)
  have hK_cpt : IsCompact {y : EuclideanSpace ℝ (Fin d) | W y ≤ R} := by
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin d) | W y ≤ R} :=
      isClosed_le hW_cont continuous_const
    have hmem : ∀ᶠ y in comap norm atTop, R < V y := hV_coercive.eventually (Ioi_mem_atTop R)
    rw [eventually_comap, eventually_atTop] at hmem
    obtain ⟨M, hM⟩ := hmem
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (max M 0)).of_isClosed_subset
      hclosed fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hMle : M ≤ ‖y‖ := (le_max_left M 0).trans hgt.le
    have hVgt : R < V y := hM ‖y‖ hMle y rfl
    linarith [hV_le_W y, show W y ≤ R from hy]
  obtain ⟨tdens, hpre⟩ := kent_divForm_transition_density hd hπ_reg hπ_pos ha_reg ha_pos hdiff
  have hdens : HasReversibleTransitionDensity π P X tdens :=
    hpre.toHasReversibleTransitionDensity hnonexp
  obtain ⟨γ, ν, hγ_pos, _, _, _, hmin, _⟩ := hdens.compact_isSmallSet hdiff zero_lt_one hK_cpt
  have hinv : ∀ t ≥ 0, (κ t).Invariant (lebesgueDensityMeasure π) := fun t ht ↦
    hdens.invariant_lebesgueDensityMeasure hdiff hπ_reg.contDiff.continuous hπ_pos hπ_int ht
  have hdiag : MeasurableSet
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 = p.2} :=
    isClosed_diagonal.measurableSet
  obtain ⟨_, C₁, hC₁_pos, hbound⟩ :=
    PaperLib.Probability.efVariationDist_semigroup_invariant_le_of_subgeometric_drift
      hsemi hdiag hW_meas hW_ge1 hα0 hα1 hc₁_pos hB₁_nn hC_short_pos hdrift1 hshort
      hR_pos hR_drift hγ_pos hmin hinv hη0 hηα
  refine ⟨C₁ * C₀, mul_pos hC₁_pos hC₀_pos, fun x t ht ↦ ?_⟩
  let _ : IsProbabilityMeasure ((P x).map (X t)) :=
    ⟨by rw [Measure.map_apply (hdiff.measurable_X t) MeasurableSet.univ, preimage_univ,
      @measure_univ _ _ (P x) (hdiff.isProb x)]⟩
  have hκt : κ t x = (P x).map (X t) :=
    diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X ht x
  have h1 : MeasureTheory.efVariationDist (fun y ↦ (W y) ^ η) ((P x).map (X t))
      (lebesgueDensityMeasure π) ≤
      ENNReal.ofReal (C₁ * W x * (t + 1) ^ (-(α - η) / (1 - α))) := by
    simpa only [hκt] using hbound x t ht
  have hmono : MeasureTheory.efVariationDist (fun y ↦ (V y) ^ η) ((P x).map (X t))
      (lebesgueDensityMeasure π) ≤
      MeasureTheory.efVariationDist (fun y ↦ (W y) ^ η) ((P x).map (X t))
        (lebesgueDensityMeasure π) := by
    rw [MeasureTheory.efVariationDist_eq_lintegral (hV_reg.continuous.measurable.pow_const η)
        (fun y ↦ Real.rpow_nonneg (zero_le_one.trans (hV_ge_one y)) η),
      MeasureTheory.efVariationDist_eq_lintegral (hW_meas.pow_const η)
        (fun y ↦ Real.rpow_nonneg (zero_le_one.trans (hW_ge1 y)) η)]
    exact lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (zero_le_one.trans (hV_ge_one y)) (hV_le_W y) hη0)
  calc MeasureTheory.efVariationDist (fun y ↦ (V y) ^ η) ((P x).map (X t))
        (lebesgueDensityMeasure π)
      ≤ MeasureTheory.efVariationDist (fun y ↦ (W y) ^ η) ((P x).map (X t))
          (lebesgueDensityMeasure π) := hmono
    _ ≤ ENNReal.ofReal (C₁ * W x * (t + 1) ^ (-(α - η) / (1 - α))) := h1
    _ ≤ ENNReal.ofReal (C₁ * C₀ * V x * (t + 1) ^ (-(α - η) / (1 - α))) :=
        ENNReal.ofReal_le_ofReal (by
          have hpow_nn : 0 ≤ (t + 1) ^ (-(α - η) / (1 - α)) :=
            Real.rpow_nonneg (by linarith) _
          have h1' : C₁ * W x ≤ C₁ * C₀ * V x := by
            have := mul_le_mul_of_nonneg_left (hW_le_CV x) hC₁_pos.le
            linarith
          exact mul_le_mul_of_nonneg_right h1' hpow_nn)

/-! ### 3. Ergonomic Realization and Polynomial $f$-Variation Corollaries -/

/-- **Combined Maximal Local Diffusion and Pre-Explosion Transition Density Realization**:
for $d \ge 1$ and strictly positive $\pi, a \in C^{2, \gamma}_{\mathrm{loc}}(\mathbb{R}^d)$, there
exists a filtered probability-law family $(P_x)_{x \in \mathbb{R}^d}$, process $X$, and minimal
pre-explosion transition density `tdens` jointly satisfying `IsLocalDivFormDiffusion π a ℱ P X` and
`HasPreExplosionTransitionDensity π P X tdens`. -/
@[megatheorem_corollary]
theorem exists_localDivFormDiffusion_with_preExplosionDensity
    {d : ℕ} (hd : 0 < d)
    {π a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_reg : IsLocHolderHessian π) (hπ_pos : ∀ x, 0 < π x)
    (ha_reg : IsLocHolderHessian a) (ha_pos : ∀ x, 0 < a x) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
      (tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsLocalDivFormDiffusion π a ℱ P X ∧
      HasPreExplosionTransitionDensity π P X tdens := by
  obtain ⟨Ω, mΩ, ℱ, P, X, hdiff⟩ :=
    ikeda_watanabe_divForm_diffusion_realization hd hπ_reg hπ_pos ha_reg ha_pos
  obtain ⟨tdens, htdens⟩ :=
    kent_divForm_transition_density hd hπ_reg hπ_pos ha_reg ha_pos hdiff
  exact ⟨Ω, mΩ, ℱ, P, X, tdens, hdiff, htdens⟩

/-- **Dominated-Weight Polynomial $f$-Variation Ergodicity**: under the hypotheses of
`douc_fort_guillin_divForm_polynomial_ergodicity`, for every measurable weight $f \ge 0$ dominated
by $f(y) \le \kappa_f V(y)^\eta$ ($\kappa_f > 0$, $0 \le \eta < \alpha$), there exists $C > 0$
certifying finiteness `efVariationDist f ((P x).map (X t)) (lebesgueDensityMeasure π) < ∞` and
polynomial `fVariationDist` decay $C V(x) (t + 1)^{-(\alpha - \eta) / (1 - \alpha)}$ for all
$t \ge 0$ (hence $C V(x) t^{-(\alpha - \eta) / (1 - \alpha)}$ for all $t \ge 1$). -/
@[megatheorem_corollary]
theorem fVariationDist_le_of_dominated_weight_subgeometric_drift
    {d : ℕ} (hd : 0 < d)
    {π a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_reg : IsLocHolderHessian π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (ha_reg : IsLocHolderHessian a) (ha_pos : ∀ x, 0 < a x)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_reg : ContDiff ℝ 2 V) (hV_ge_one : ∀ x, 1 ≤ V x)
    (hV_coercive : Tendsto V (comap norm atTop) atTop)
    {α c b R₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hb : 0 ≤ b) (hR₀ : 0 < R₀)
    (hdrift : ∀ x, divFormGenerator π a V x ≤
      -c * (V x) ^ α +
        b * (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).indicator (fun _ ↦ (1 : ℝ)) x)
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η < α)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {κ_f : ℝ} (hκ : 0 < κ_f) (hf_le : ∀ y, f y ≤ κ_f * (V y) ^ η) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 ≤ t →
        let _ : IsProbabilityMeasure ((P x).map (X t)) :=
          ⟨by rw [Measure.map_apply (hdiff.measurable_X t) MeasurableSet.univ, preimage_univ,
            @measure_univ _ _ (P x) (hdiff.isProb x)]⟩
        let _ : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
          isProbabilityMeasure_lebesgueDensityMeasure hπ_reg.contDiff.continuous hπ_pos hπ_int
        MeasureTheory.efVariationDist f ((P x).map (X t)) (lebesgueDensityMeasure π) < ∞ ∧
        MeasureTheory.fVariationDist f ((P x).map (X t)) (lebesgueDensityMeasure π) ≤
          C * V x * (t + 1) ^ (-(α - η) / (1 - α))) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 1 ≤ t →
        let _ : IsProbabilityMeasure ((P x).map (X t)) :=
          ⟨by rw [Measure.map_apply (hdiff.measurable_X t) MeasurableSet.univ, preimage_univ,
            @measure_univ _ _ (P x) (hdiff.isProb x)]⟩
        let _ : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
          isProbabilityMeasure_lebesgueDensityMeasure hπ_reg.contDiff.continuous hπ_pos hπ_int
        MeasureTheory.fVariationDist f ((P x).map (X t)) (lebesgueDensityMeasure π) ≤
          C * V x * t ^ (-(α - η) / (1 - α))) := by
  obtain ⟨C₀, hC₀, hbound₀⟩ := douc_fort_guillin_divForm_polynomial_ergodicity
    hd hπ_reg hπ_pos hπ_int ha_reg ha_pos hdiff hnonexp hV_reg hV_ge_one hV_coercive
    hα0 hα1 hc hb hR₀ hdrift hη0 hηα
  have hVη_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ (V y) ^ η) :=
    hV_reg.continuous.measurable.pow_const η
  have hVη_nonneg : ∀ y : EuclideanSpace ℝ (Fin d), 0 ≤ (V y) ^ η :=
    fun y ↦ Real.rpow_nonneg (zero_le_one.trans (hV_ge_one y)) η
  have hmain : ∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 ≤ t →
      let _ : IsProbabilityMeasure ((P x).map (X t)) :=
        ⟨by rw [Measure.map_apply (hdiff.measurable_X t) MeasurableSet.univ, preimage_univ,
          @measure_univ _ _ (P x) (hdiff.isProb x)]⟩
      let _ : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
        isProbabilityMeasure_lebesgueDensityMeasure hπ_reg.contDiff.continuous hπ_pos hπ_int
      MeasureTheory.efVariationDist f ((P x).map (X t)) (lebesgueDensityMeasure π) < ∞ ∧
      MeasureTheory.fVariationDist f ((P x).map (X t)) (lebesgueDensityMeasure π) ≤
        (κ_f * C₀) * V x * (t + 1) ^ (-(α - η) / (1 - α)) := by
    intro x t ht
    let _ : IsProbabilityMeasure ((P x).map (X t)) :=
      ⟨by rw [Measure.map_apply (hdiff.measurable_X t) MeasurableSet.univ, preimage_univ,
        @measure_univ _ _ (P x) (hdiff.isProb x)]⟩
    let _ : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
      isProbabilityMeasure_lebesgueDensityMeasure hπ_reg.contDiff.continuous hπ_pos hπ_int
    have hef_le :
        MeasureTheory.efVariationDist f ((P x).map (X t)) (lebesgueDensityMeasure π) ≤
          ENNReal.ofReal ((κ_f * C₀) * V x * (t + 1) ^ (-(α - η) / (1 - α))) := by
      have hscale :
          MeasureTheory.efVariationDist f ((P x).map (X t)) (lebesgueDensityMeasure π) ≤
            ENNReal.ofReal κ_f * MeasureTheory.efVariationDist (fun y ↦ (V y) ^ η)
              ((P x).map (X t)) (lebesgueDensityMeasure π) := by
        rw [MeasureTheory.efVariationDist_eq_lintegral hf_meas hf_nonneg,
          MeasureTheory.efVariationDist_eq_lintegral hVη_meas hVη_nonneg,
          ← lintegral_const_mul _ hVη_meas.ennreal_ofReal]
        refine lintegral_mono fun y ↦ ?_
        rw [← ENNReal.ofReal_mul hκ.le]
        exact ENNReal.ofReal_le_ofReal (hf_le y)
      calc MeasureTheory.efVariationDist f ((P x).map (X t)) (lebesgueDensityMeasure π)
          ≤ ENNReal.ofReal κ_f * MeasureTheory.efVariationDist (fun y ↦ (V y) ^ η)
              ((P x).map (X t)) (lebesgueDensityMeasure π) := hscale
        _ ≤ ENNReal.ofReal κ_f *
              ENNReal.ofReal (C₀ * V x * (t + 1) ^ (-(α - η) / (1 - α))) :=
            mul_le_mul_right (hbound₀ x t ht) _
        _ = ENNReal.ofReal ((κ_f * C₀) * V x * (t + 1) ^ (-(α - η) / (1 - α))) := by
            rw [← ENNReal.ofReal_mul hκ.le]
            ring_nf
    have hrhs_nn : 0 ≤ (κ_f * C₀) * V x * (t + 1) ^ (-(α - η) / (1 - α)) :=
      mul_nonneg (mul_nonneg (mul_pos hκ hC₀).le (zero_le_one.trans (hV_ge_one x)))
        (Real.rpow_nonneg (by linarith) _)
    refine ⟨hef_le.trans_lt ENNReal.ofReal_lt_top, ?_⟩
    rw [MeasureTheory.fVariationDist_def, ← ENNReal.toReal_ofReal hrhs_nn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hef_le
  refine ⟨κ_f * C₀, mul_pos hκ hC₀, hmain, fun x t ht1 ↦ ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have h1 := (hmain x t ht0).2
  have hexp_nonpos : -(α - η) / (1 - α) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hrpow_le : (t + 1) ^ (-(α - η) / (1 - α)) ≤ t ^ (-(α - η) / (1 - α)) :=
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ht1) (by linarith) hexp_nonpos
  have hcoef_nn : 0 ≤ (κ_f * C₀) * V x :=
    mul_nonneg (mul_pos hκ hC₀).le (zero_le_one.trans (hV_ge_one x))
  exact h1.trans (mul_le_mul_of_nonneg_left hrpow_le hcoef_nn)

/-- **Real-Valued Polynomial $V^\eta$-Variation Ergodicity**: under the hypotheses of
`douc_fort_guillin_divForm_polynomial_ergodicity`, there exists $C > 0$ certifying finiteness
`efVariationDist (fun y ↦ (V y) ^ η) ((P x).map (X t)) (lebesgueDensityMeasure π) < ∞` and
polynomial `fVariationDist` decay $C V(x) (t + 1)^{-(\alpha - \eta) / (1 - \alpha)}$ for all
$t \ge 0$ and $C V(x) t^{-(\alpha - \eta) / (1 - \alpha)}$ for all $t \ge 1$. -/
@[megatheorem_corollary]
theorem fVariationDist_le_polynomial_of_subgeometric_drift
    {d : ℕ} (hd : 0 < d)
    {π a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_reg : IsLocHolderHessian π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (ha_reg : IsLocHolderHessian a) (ha_pos : ∀ x, 0 < a x)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hdiff : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_reg : ContDiff ℝ 2 V) (hV_ge_one : ∀ x, 1 ≤ V x)
    (hV_coercive : Tendsto V (comap norm atTop) atTop)
    {α c b R₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hb : 0 ≤ b) (hR₀ : 0 < R₀)
    (hdrift : ∀ x, divFormGenerator π a V x ≤
      -c * (V x) ^ α +
        b * (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀).indicator (fun _ ↦ (1 : ℝ)) x)
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η < α) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 ≤ t →
        let _ : IsProbabilityMeasure ((P x).map (X t)) :=
          ⟨by rw [Measure.map_apply (hdiff.measurable_X t) MeasurableSet.univ, preimage_univ,
            @measure_univ _ _ (P x) (hdiff.isProb x)]⟩
        let _ : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
          isProbabilityMeasure_lebesgueDensityMeasure hπ_reg.contDiff.continuous hπ_pos hπ_int
        MeasureTheory.efVariationDist (fun y ↦ (V y) ^ η) ((P x).map (X t))
            (lebesgueDensityMeasure π) < ∞ ∧
        MeasureTheory.fVariationDist (fun y ↦ (V y) ^ η) ((P x).map (X t))
            (lebesgueDensityMeasure π) ≤
          C * V x * (t + 1) ^ (-(α - η) / (1 - α))) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 1 ≤ t →
        let _ : IsProbabilityMeasure ((P x).map (X t)) :=
          ⟨by rw [Measure.map_apply (hdiff.measurable_X t) MeasurableSet.univ, preimage_univ,
            @measure_univ _ _ (P x) (hdiff.isProb x)]⟩
        let _ : IsProbabilityMeasure (lebesgueDensityMeasure π) :=
          isProbabilityMeasure_lebesgueDensityMeasure hπ_reg.contDiff.continuous hπ_pos hπ_int
        MeasureTheory.fVariationDist (fun y ↦ (V y) ^ η) ((P x).map (X t))
            (lebesgueDensityMeasure π) ≤
          C * V x * t ^ (-(α - η) / (1 - α))) :=
  fVariationDist_le_of_dominated_weight_subgeometric_drift
    hd hπ_reg hπ_pos hπ_int ha_reg ha_pos hdiff hnonexp hV_reg hV_ge_one hV_coercive
    hα0 hα1 hc hb hR₀ hdrift hη0 hηα
    (hV_reg.continuous.measurable.pow_const η)
    (fun y ↦ Real.rpow_nonneg (zero_le_one.trans (hV_ge_one y)) η)
    zero_lt_one (fun y ↦ (one_mul ((V y) ^ η)).symm.le)

end ProbabilityTheory

end
