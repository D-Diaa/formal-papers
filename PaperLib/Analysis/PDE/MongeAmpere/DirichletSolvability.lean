module

public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryRegularity
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.Convolution.HolderMollifier
import PaperLib.Analysis.EllipticPDE.BoundarySchauder
import PaperLib.Analysis.EllipticPDE.DomainInterpolation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Global `C^{2,β}` Monge–Ampère Dirichlet Solvability, Uniqueness, and Continuous Dependence

Canonical Layer-3 global `C^{2,β}` Monge–Ampère Dirichlet solvability and stability theory on
bounded uniformly convex `C⁵` domains `Ω ⊆ ℝⁿ` (`n ≥ 1`):

* Existence and uniqueness of convex `C(closure Ω) ∩ C²(Ω)` solutions of `det D²u = g` with
  `C⁵` boundary data `φ` and positive `C^{0,β}` density `g`, together with uniform `C^{2,β}`
  a priori bounds (`mongeAmpere_dirichlet_c2beta_existsUnique`).
* Uniform `C²` continuous dependence of the Dirichlet solution on the right-hand side `g`
  (`mongeAmpere_dirichlet_c2beta_continuous_dependence`).

## Main declarations

* `TauCeti.PDE.mongeAmpere_dirichlet_c2beta_existsUnique`
* `TauCeti.PDE.mongeAmpere_dirichlet_c2beta_continuous_dependence`
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereHessian mongeAmpereCofactor
  mongeAmpereCofactor_apply mongeAmpereCofactor_def mongeAmpereCofactor_posDef mongeAmpereDet
  mongeAmpereDet_apply mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_posSemidef_of_convexOn mongeAmpere_global_c4beta_regularity
  mongeAmpere_sbvp_leraySchauder_continuation_c4beta savinTrudingerWang_mongeAmpere_global_c2alpha)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Private (under standard Lean axioms) analytic helpers -/

section Helpers

private lemma mongeAmpereCofactor_posDef_of_convexOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hdet : 0 < mongeAmpereDet u x) :
    (mongeAmpereCofactor u x).PosDef := by
  have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv hu_cd hx
  have hpd : (mongeAmpereHessian u x).PosDef :=
    hpsd.posDef_iff_det_ne_zero.mpr (by rw [det_mongeAmpereHessian]; exact hdet.ne')
  exact mongeAmpereCofactor_posDef hpd

private lemma nonDivergenceOp_half_norm_sub_sq {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a 0 0 (fun y ↦ (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) x = (a x).trace := by
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) =
      fun y ↦ innerSL ℝ (y - x₀) := by
    ext y v
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).sub_const x₀
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z - x₀, z - x₀⟫_ℝ)
        ((2 : ℝ) • innerSL ℝ (y - x₀)) y := by
      have hin := hsub.inner ℝ hsub
      refine hin.congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul]
      rw [real_inner_comm w (y - x₀), two_mul]
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - x₀‖ ^ 2)
        ((1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ (y - x₀))) y := by
      simpa only [real_inner_self_eq_norm_sq] using h1.const_mul (1 / 2 : ℝ)
    rw [h2.fderiv]; simp
  have hf2 : fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) x =
      (innerSL ℝ).toContinuousLinearMap := by
    rw [hf1]
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ (y - x₀))
        ((innerSL ℝ).toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)) x :=
      (innerSL ℝ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
    simpa [ContinuousLinearMap.comp_id] using hlin.fderiv
  rw [nonDivergenceOp_apply, hf2, Matrix.trace]
  simp only [Pi.zero_apply, map_zero, add_zero, zero_mul, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∀ j : Fin n,
      (innerSL ℝ).toContinuousLinearMap (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) = if j = i then 1 else 0 := fun j ↦ by
    change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
    simp [EuclideanSpace.single]
  simp only [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Helpers

/-! ### Section 3: Global `C^{2,β}` Monge–Ampère Dirichlet existence, uniqueness, and stability -/

section DirichletC2Beta

/-- Smooth McShane–mollification approximation of a bounded `β`-Hölder function `g` on a nonempty
set `S ⊆ ℝⁿ` preserving `[a, b]` bounds and `HolderWith K β`. -/
private lemma exists_smooth_holder_approx
    {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S.Nonempty)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β ≤ 1) {K a b : ℝ} (hK : 0 ≤ K) (hab : a ≤ b)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_bnd : ∀ x ∈ S, a ≤ g x ∧ g x ≤ b) (hg_hol : HolderOnWith K.toNNReal β g S) :
    ∀ k : ℕ, ∃ gk : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ gk ∧
      (∀ x, a ≤ gk x ∧ gk x ≤ b) ∧
      HolderWith K.toNNReal β gk ∧
      (∀ x ∈ S, |gk x - g x| ≤ K * ((1 : ℝ) / ((k : ℝ) + 1)) ^ (β : ℝ)) := by
  intro k
  let g_ext : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ max a (min b (Metric.holderSupEnvelope K.toNNReal β S g x))
  have hg_ext_eq : ∀ x ∈ S, g_ext x = g x := fun x hx ↦ by
    dsimp only [g_ext]
    rw [Metric.holderSupEnvelope_eq_of_mem hβ hβ1 hg_hol hx,
      min_eq_right (hg_bnd x hx).2, max_eq_right (hg_bnd x hx).1]
  have hg_ext_bnd : ∀ x, a ≤ g_ext x ∧ g_ext x ≤ b := fun x ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hg_ext_hol : HolderWith K.toNNReal β g_ext := by
    have hclip : HolderWith 1 1 (fun t : ℝ ↦ max a (min b t)) :=
      ((LipschitzWith.id.const_min b).const_max a).holderWith
    simpa [g_ext, Function.comp_def] using
      hclip.comp (Metric.holderWith_holderSupEnvelope hS hβ1 hg_hol)
  have hg_ext_loc : LocallyIntegrable g_ext volume :=
    (hg_ext_hol.continuous hβ).locallyIntegrable
  set δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let gk : EuclideanSpace ℝ (Fin n) → ℝ :=
    MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ g_ext
  have hφ_c : Continuous (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (MeasureTheory.contDiff_normalizedRadialBump (n := 0)).continuous
  refine ⟨gk,
    MeasureTheory.contDiff_radialMollification hδ
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
      MeasureTheory.contDiff_normalizedRadialBump hg_ext_loc,
    fun x ↦ ?_, holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_), fun x hx ↦ ?_⟩
  · have h_int := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable
      hδ hφ_c (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hg_ext_loc x
    have h_const : ∀ c : ℝ,
        Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ c * MeasureTheory.rescaledMollifier
          MeasureTheory.normalizedRadialBump δ y) volume := fun c ↦
      (MeasureTheory.integrable_rescaledMollifier hδ
        MeasureTheory.integrable_normalizedRadialBump).const_mul c
    have hlo := MeasureTheory.radialMollification_mono_on_closedBall hδ
      MeasureTheory.normalizedRadialBump_nonneg
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
      (h_const a) h_int (fun z _ ↦ (hg_ext_bnd z).1)
    have hhi := MeasureTheory.radialMollification_mono_on_closedBall hδ
      MeasureTheory.normalizedRadialBump_nonneg
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
      h_int (h_const b) (fun z _ ↦ (hg_ext_bnd z).2)
    rw [MeasureTheory.radialMollification_const_of_integral_eq_one hδ
      MeasureTheory.integral_normalizedRadialBump] at hlo hhi
    exact ⟨hlo, hhi⟩
  · rw [Real.dist_eq, Real.coe_toNNReal K hK]
    have h_int_x := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable
      hδ hφ_c (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hg_ext_loc x
    have h_int_y := MeasureTheory.integrable_mul_rescaledMollifier_of_locallyIntegrable
      hδ hφ_c (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hg_ext_loc y
    have hsub : gk x - gk y = ∫ z, (g_ext (x - z) - g_ext (y - z)) *
        MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ z := by
      simp only [gk, MeasureTheory.radialMollification_apply, ← integral_sub h_int_x h_int_y,
        sub_mul]
    rw [hsub]
    calc |∫ z, (g_ext (x - z) - g_ext (y - z)) *
            MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ z|
        ≤ ∫ z, |(g_ext (x - z) - g_ext (y - z)) *
            MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, (K * dist x y ^ (β : ℝ)) *
            MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump δ z := by
          refine integral_mono ((h_int_x.sub h_int_y).congr (Eventually.of_forall fun z ↦ by
            simp [sub_mul])).abs
            ((MeasureTheory.integrable_rescaledMollifier hδ
              MeasureTheory.integrable_normalizedRadialBump).const_mul _) fun z ↦ ?_
          rw [abs_mul, abs_of_nonneg (MeasureTheory.rescaledMollifier_nonneg hδ.le
            MeasureTheory.normalizedRadialBump_nonneg z)]
          have hd := hg_ext_hol.dist_le (x - z) (y - z)
          rw [Real.dist_eq, dist_sub_right, Real.coe_toNNReal K hK] at hd
          exact mul_le_mul_of_nonneg_right hd (MeasureTheory.rescaledMollifier_nonneg hδ.le
            MeasureTheory.normalizedRadialBump_nonneg z)
      _ = K * dist x y ^ (β : ℝ) := by
          rw [integral_const_mul, MeasureTheory.integral_rescaledMollifier hδ,
            MeasureTheory.integral_normalizedRadialBump, mul_one]
  · rw [← hg_ext_eq x hx]
    simpa only [Real.coe_toNNReal K hK] using
      MeasureTheory.abs_radialMollification_sub_le_of_holderOnWith hδ hβ
        MeasureTheory.normalizedRadialBump_nonneg
        (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
        MeasureTheory.integral_normalizedRadialBump (hg_ext_hol.holderOnWith _)

/-- Under standard Lean axioms, uniqueness for `C²(Ω) ∩ C(closure Ω)` convex Monge–Ampère
Dirichlet solutions. -/
private lemma mongeAmpere_dirichlet_uniqueness_c2
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hv_c : ContinuousOn v (closure Ω)) (hv_cd : ContDiffOn ℝ 2 v Ω) (hv_conv : ConvexOn ℝ Ω v)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = mongeAmpereDet v x)
    (hbdr : Set.EqOn u v (frontier Ω)) :
    Set.EqOn u v (closure Ω) := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ ?_⟩⟩
    have := congrArg (fun f : EuclideanSpace ℝ (Fin n) ↦ f ⟨0, hn⟩) h
    simp [EuclideanSpace.single] at this
  have hdiff : ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 2 w Ω →
      DifferentiableOn ℝ w Ω ∧ DifferentiableOn ℝ (∇ w) Ω := fun hw ↦
    ⟨fun x hx ↦
        ((hw.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero).differentiableWithinAt,
     fun x hx ↦ (((hw.contDiffAt (hΩ.mem_nhds hx)).eventually_differentiableAt_gradient
       le_rfl).self_of_nhds).differentiableWithinAt⟩
  have hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (v x : EReal) else ⊤) := by
    rw [TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hΩ hu_conv
          (hdiff hu_cd).1 (hdiff hu_cd).2,
        TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hΩ hv_conv
          (hdiff hv_cd).1 (hdiff hv_cd).2]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    simpa only [mongeAmpereDet_apply] using congrArg ENNReal.ofReal (hdet x hx)
  have hΩeq : Set.EqOn u v Ω :=
    TauCeti.eqOn_of_mongeAmpereMeasure_eq_of_eqOn_frontier volume hΩ hΩb hu_conv hv_conv
      hu_c hv_c hMA hbdr
  intro z hz
  by_cases hzΩ : z ∈ Ω
  · exact hΩeq hzΩ
  · exact hbdr ⟨hz, by rwa [hΩ.interior_eq]⟩

/-- Under standard Lean axioms, classical maximum principle for `L_u h = 0` with `h → 0` on
`frontier Ω`: implies
`h = 0` on `Ω`. -/
private lemma eq_zero_of_nonDivergenceOp_cofactor_eq_zero
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ x ∈ Ω, 0 < mongeAmpereDet u x)
    (hh_cd : ContDiffOn ℝ 2 h Ω)
    (hh_bdr : ∀ z ∈ frontier Ω, Tendsto h (nhdsWithin z Ω) (nhds 0))
    (hh_pde : ∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0 h x = 0) :
    ∀ x ∈ Ω, h x = 0 := by
  classical
  have hle0 : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ 2 f Ω →
      (∀ z ∈ frontier Ω, Tendsto f (nhdsWithin z Ω) (nhds 0)) →
      (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0 f x = 0) →
      ∀ x ∈ Ω, f x ≤ 0 := fun f hf_cd hf_bdr hf_pde x hx ↦ by
    let fext : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ if z ∈ Ω then f z else 0
    have hfext_c : ContinuousOn fext (closure Ω) := fun z hz ↦ by
      by_cases hzΩ : z ∈ Ω
      · have hcont : ContinuousWithinAt f (closure Ω) z :=
          (hf_cd.continuousOn.continuousAt (hΩ.mem_nhds hzΩ)).continuousWithinAt
        refine hcont.congr_of_eventuallyEq ?_ (by simp [fext, hzΩ])
        filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds hzΩ)] with y hy; simp [fext, hy]
      · have hfr : z ∈ frontier Ω := ⟨hz, by rwa [hΩ.interior_eq]⟩
        rw [ContinuousWithinAt, show fext z = 0 by simp [fext, hzΩ], Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.mem_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (hf_bdr z hfr) ε hε))
        refine Filter.mem_of_superset (nhdsWithin_le_nhds (hU_open.mem_nhds hzU)) fun y hy ↦ ?_
        by_cases hyΩ : y ∈ Ω
        · simpa [fext, hyΩ] using hU_sub hy hyΩ
        · simpa [fext, hyΩ] using hε
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have hle_eps : ∀ ε : ℝ, 0 < ε → f x ≤ ε * (1 / 2 * R ^ 2) := fun ε hε ↦ by
      let q0 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2
      let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ fext y + ε * q0 y
      have hq_cd : ContDiff ℝ 2 q0 :=
        contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
      have hw_c : ContinuousOn w (closure Ω) :=
        hfext_c.add (continuousOn_const.mul hq_cd.continuous.continuousOn)
      obtain ⟨yStar, hyStar_cl, hyStar_max⟩ :=
        hΩb.isCompact_closure.exists_isMaxOn ⟨x, subset_closure hx⟩ hw_c
      have hyStar_notΩ : yStar ∉ Ω := fun hyΩ ↦ by
        have hU_pd := mongeAmpereCofactor_posDef_of_convexOn hΩ hu_conv hu_cd hyΩ (hdet yStar hyΩ)
        have hw_eq : w =ᶠ[𝓝 yStar] f + ε • q0 :=
          Filter.mem_of_superset (hΩ.mem_nhds hyΩ) fun y hy ↦ by simp [w, fext, hy]
        have hw_at : ContDiffAt ℝ 2 w yStar :=
          ((hf_cd.contDiffAt (hΩ.mem_nhds hyΩ)).add
            (contDiffAt_const.mul hq_cd.contDiffAt)).congr_of_eventuallyEq hw_eq
        have htr_pos : 0 < (mongeAmpereCofactor u yStar).trace := by
          rw [Matrix.trace]
          refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          have hne : WithLp.ofLp (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := fun h0 ↦ by
            simpa using congrArg (fun g : Fin n → ℝ ↦ g i) h0
          have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hU_pd).2 hne
          simpa [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply] using hpos
        have hLw_pos : 0 < nonDivergenceOp (mongeAmpereCofactor u) 0 0 w yStar := by
          have h1 : fderiv ℝ w =ᶠ[𝓝 yStar] fderiv ℝ (f + ε • q0) :=
            hw_eq.eventuallyEq_nhds.mono fun _ h ↦ h.fderiv_eq
          have hcongr : nonDivergenceOp (mongeAmpereCofactor u) 0 0 w yStar =
              nonDivergenceOp (mongeAmpereCofactor u) 0 0 (f + ε • q0) yStar := by
            simp only [nonDivergenceOp_apply, h1.fderiv_eq, Pi.zero_apply, map_zero, add_zero,
              zero_mul]
          have hεq : ContDiffAt ℝ 2 (ε • q0) yStar := hq_cd.contDiffAt.const_smul ε
          rw [hcongr, nonDivergenceOp_add _ _ _ (hf_cd.contDiffAt (hΩ.mem_nhds hyΩ)) hεq,
            nonDivergenceOp_smul, hf_pde yStar hyΩ, nonDivergenceOp_half_norm_sub_sq, zero_add]
          exact mul_pos hε htr_pos
        exact not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (v := 0)
          (fun ξ ↦ by simpa [Matrix.toQuadraticForm'_apply, star_trivial] using
            (Matrix.posSemidef_iff_dotProduct_mulVec.mp hU_pd.posSemidef).2 (WithLp.ofLp ξ))
          hw_at (by simpa [nonDivergenceOp_apply] using hLw_pos)
          (hyStar_max.isLocalMax (Filter.mem_of_superset (hΩ.mem_nhds hyΩ) subset_closure))
      have hyStar_R : ‖yStar‖ ≤ R := by
        have hcl : closure Ω ⊆ closedBall 0 R := closure_minimal hR isClosed_closedBall
        simpa [mem_closedBall, dist_zero_right] using hcl hyStar_cl
      have h1 : w x ≤ w yStar := hyStar_max (subset_closure hx)
      have h2 : f x ≤ w x := by
        dsimp only [w, fext, q0]; rw [ite_eq_left hx]; nlinarith [sq_nonneg ‖x - 0‖]
      have h3 : w yStar ≤ ε * (1 / 2 * R ^ 2) := by
        dsimp only [w, fext, q0]; rw [ite_eq_right hyStar_notΩ, zero_add, sub_zero]
        have hsq : ‖yStar‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyStar_R 2
        nlinarith
      linarith
    by_contra hpos; push Not at hpos
    set ε : ℝ := f x / (R ^ 2 + 1)
    have hε : 0 < ε := div_pos hpos (by positivity)
    have hle := hle_eps ε hε
    have : ε * (1 / 2 * R ^ 2) < f x := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [sq_nonneg R]
    linarith
  intro x hx
  have h1 := hle0 h hh_cd hh_bdr hh_pde x hx
  have h2 := hle0 (fun y ↦ -h y) hh_cd.neg
    (fun z hz ↦ by simpa using (hh_bdr z hz).neg)
    (fun y hy ↦ by
      rw [show (fun z ↦ -h z) = (-1 : ℝ) • h by ext; simp,
        nonDivergenceOp_smul, hh_pde y hy, mul_zero]) x hx
  linarith

/-- Matrix representation of a continuous linear endomorphism `H : ℝⁿ →L[ℝ] ℝⁿ` in the standard
Euclidean basis. -/
private def clmToMatrix {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ

private lemma clmToMatrix_fderiv_gradient {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    clmToMatrix (fderiv ℝ (∇ u) x) = mongeAmpereHessian u x := by
  ext i j
  rw [clmToMatrix, mongeAmpereHessian_apply, TauCeti.fderiv_gradient,
    TauCeti.inner_hessianOperator_left]

/-- Under standard Lean axioms, polynomial bound and Lipschitz estimate for `M ↦ M.adjugate i j`
on bounded
matrices. -/
private lemma adjugate_entry_bound_and_lip {n : ℕ} (R : ℝ) (i j : Fin n) :
    ∃ (C_b C_l : ℝ), 0 ≤ C_b ∧ 0 ≤ C_l ∧
      (∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ r s, |A r s| ≤ R) → |A.adjugate i j| ≤ C_b) ∧
      (∀ A B : Matrix (Fin n) (Fin n) ℝ, (∀ r s, |A r s| ≤ R) → (∀ r s, |B r s| ≤ R) →
        |A.adjugate i j - B.adjugate i j| ≤ C_l * ∑ r, ∑ s, |A r s - B r s|) := by
  have hprod_diff : ∀ (s : Finset (Fin n)) (f g : Fin n → ℝ) (M : ℝ), 0 ≤ M →
      (∀ k ∈ s, |f k| ≤ M ∧ |g k| ≤ M) →
      |∏ k ∈ s, f k - ∏ k ∈ s, g k| ≤ M ^ (s.card - 1) * ∑ k ∈ s, |f k - g k| := by
    intro s f g M hM hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
        Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
      have hsp : f a * ∏ k ∈ t, f k - g a * ∏ k ∈ t, g k =
          (f a - g a) * ∏ k ∈ t, f k + g a * (∏ k ∈ t, f k - ∏ k ∈ t, g k) := by ring
      rw [hsp]
      have hpf : |∏ k ∈ t, f k| ≤ M ^ t.card := by
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          (fun k hk ↦ (hfg k (Finset.mem_insert_of_mem hk)).1)).trans_eq (by simp)
      have h1 : |(f a - g a) * ∏ k ∈ t, f k| ≤ M ^ t.card * |f a - g a| := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hpf (abs_nonneg _)
      have hih := ih (fun k hk ↦ hfg k (Finset.mem_insert_of_mem hk))
      have h2 : |g a * (∏ k ∈ t, f k - ∏ k ∈ t, g k)| ≤
          M ^ t.card * ∑ k ∈ t, |f k - g k| := by
        rcases t.eq_empty_or_nonempty with rfl | ht_ne
        · simp
        · have ht_pos : 1 ≤ t.card := Finset.one_le_card.mpr ht_ne
          rw [abs_mul]
          calc |g a| * |∏ k ∈ t, f k - ∏ k ∈ t, g k|
              ≤ M * (M ^ (t.card - 1) * ∑ k ∈ t, |f k - g k|) :=
                mul_le_mul (hfg a (Finset.mem_insert_self a t)).2 hih (abs_nonneg _) hM
            _ = M ^ t.card * ∑ k ∈ t, |f k - g k| := by
                rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ht_pos]
      calc |(f a - g a) * ∏ k ∈ t, f k + g a * (∏ k ∈ t, f k - ∏ k ∈ t, g k)|
          ≤ |(f a - g a) * ∏ k ∈ t, f k| + |g a * (∏ k ∈ t, f k - ∏ k ∈ t, g k)| := abs_add_le _ _
        _ ≤ M ^ t.card * |f a - g a| + M ^ t.card * ∑ k ∈ t, |f k - g k| := add_le_add h1 h2
        _ = M ^ t.card * (|f a - g a| + ∑ k ∈ t, |f k - g k|) := by ring
  set M : ℝ := max R 1
  have hM : 0 ≤ M := by positivity
  have hsign_abs : ∀ σ : Equiv.Perm (Fin n), |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := fun σ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine ⟨(Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ n,
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ (n - 1), by positivity, by positivity,
    fun A hA ↦ ?_, fun A B hA hB ↦ ?_⟩
  · rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n),
            |Equiv.Perm.sign σ • ∏ k : Fin n, A.updateRow j (Pi.single i 1) (σ k) k|
        ≤ ∑ _σ : Equiv.Perm (Fin n), M ^ n := Finset.sum_le_sum fun σ _ ↦ by
          rw [Units.smul_def, zsmul_eq_mul, abs_mul, hsign_abs σ, one_mul, Finset.abs_prod]
          refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_).trans_eq
            (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
          by_cases hk : σ k = j
          · simp only [Matrix.updateRow_apply, hk, ↓reduceIte, Pi.single_apply]
            split_ifs <;> simp [M]
          · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
            exact (hA _ _).trans (le_max_left R 1)
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ n := by simp
  · rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.det_apply, Matrix.det_apply,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n),
            |Equiv.Perm.sign σ • ∏ k : Fin n, A.updateRow j (Pi.single i 1) (σ k) k -
              Equiv.Perm.sign σ • ∏ k : Fin n, B.updateRow j (Pi.single i 1) (σ k) k|
        ≤ ∑ _σ : Equiv.Perm (Fin n), M ^ (n - 1) * ∑ r, ∑ s, |A r s - B r s| := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [← smul_sub, Units.smul_def, zsmul_eq_mul, abs_mul, hsign_abs σ, one_mul]
          have hpd := hprod_diff Finset.univ
            (fun k ↦ A.updateRow j (Pi.single i 1) (σ k) k)
            (fun k ↦ B.updateRow j (Pi.single i 1) (σ k) k) M hM fun k _ ↦ by
              by_cases hk : σ k = j
              · simp only [Matrix.updateRow_apply, hk, ↓reduceIte, Pi.single_apply]
                split_ifs <;> simp [M]
              · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
                exact ⟨(hA _ _).trans (le_max_left R 1), (hB _ _).trans (le_max_left R 1)⟩
          simp only [Finset.card_univ, Fintype.card_fin] at hpd
          refine hpd.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM _))
          calc ∑ k : Fin n, |A.updateRow j (Pi.single i 1) (σ k) k -
                  B.updateRow j (Pi.single i 1) (σ k) k|
              ≤ ∑ k : Fin n, |A (σ k) k - B (σ k) k| := Finset.sum_le_sum fun k _ ↦ by
                by_cases hk : σ k = j
                · simp [Matrix.updateRow_apply, hk]
                · simp [Matrix.updateRow_apply, hk]
            _ ≤ ∑ k : Fin n, ∑ r : Fin n, |A r k - B r k| := Finset.sum_le_sum fun k _ ↦
                Finset.single_le_sum (f := fun r ↦ |A r k - B r k|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (σ k))
            _ = ∑ r, ∑ s, |A r s - B r s| := Finset.sum_comm
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ (n - 1) *
            ∑ r, ∑ s, |A r s - B r s| := by simp [mul_assoc]

/-- Smooth Monge–Ampère Dirichlet existence on uniformly convex `C⁵`
domains, proved by Leray–Schauder continuation
(`mongeAmpere_sbvp_leraySchauder_continuation_c4beta`) plus global `C^{4,β}` regularity
(`mongeAmpere_global_c4beta_regularity`). -/
private theorem mongeAmpere_dirichlet_smooth_exists
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {φ g : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ lam Lam : ℝ}
    (hMφ : 0 ≤ Mφ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hg_cd : ContDiff ℝ ∞ g) (hg_bnd : ∀ x, lam ≤ g x ∧ g x ≤ Lam) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧ ConvexOn ℝ Ω u ∧
      Set.EqOn u φ (frontier Ω) ∧ ∀ x ∈ Ω, mongeAmpereDet u x = g x := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (g x)⁻¹
  have hψ_cd : ContDiff ℝ ∞ ψ := hg_cd.inv fun x ↦ (hlam.trans_le (hg_bnd x).1).ne'
  have hψ_cd3 : ContDiff ℝ 3 ψ := hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hψ_pos : ∀ z ∈ frontier Ω, Lam⁻¹ ≤ ψ z := fun z _ ↦
    inv_anti₀ (hlam.trans_le (hg_bnd z).1) (hg_bnd z).2
  have hcomp_bound : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : EuclideanSpace ℝ (Fin n) → F),
      Continuous f → ∃ C ≥ 0, ∀ x ∈ closure Ω, ‖f x‖ ≤ C := fun f hf ↦ by
    obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩
  obtain ⟨Mψ, hMψ_nn, hMψ_bdd⟩ : ∃ Mψ ≥ 0, ∀ m ≤ 3, ∀ x ∈ closure Ω,
      ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ := by
    have h0 := hcomp_bound (iteratedFDeriv ℝ 0 ψ) (hψ_cd3.continuous_iteratedFDeriv (by norm_num))
    have h1 := hcomp_bound (iteratedFDeriv ℝ 1 ψ) (hψ_cd3.continuous_iteratedFDeriv (by norm_num))
    have h2 := hcomp_bound (iteratedFDeriv ℝ 2 ψ) (hψ_cd3.continuous_iteratedFDeriv (by norm_num))
    have h3 := hcomp_bound (iteratedFDeriv ℝ 3 ψ) (hψ_cd3.continuous_iteratedFDeriv le_rfl)
    rcases h0, h1, h2, h3 with ⟨⟨C0, hC0, b0⟩, ⟨C1, hC1, b1⟩, ⟨C2, hC2, b2⟩, ⟨C3, hC3, b3⟩⟩
    refine ⟨max (max C0 C1) (max C2 C3), by positivity, fun m hm x hx ↦ ?_⟩
    interval_cases m
    · exact (b0 x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (b1 x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (b2 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (b3 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Mψ3, hMψ3_nn, hMψ3⟩ := hcomp_bound (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)))
    (((hψ_cd3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl).continuous_fderiv
      one_ne_zero)
  let F_rhs : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun x _ _ H ↦ ∑ i : Fin n, ∑ j : Fin n, (clmToMatrix H).adjugate i j *
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hF_eq : ∀ u x, F_rhs x (u x) (∇ u x) (fderiv ℝ (∇ u) x) =
      nonDivergenceOp (mongeAmpereCofactor u) 0 0 ψ x := fun u x ↦ by
    simp only [F_rhs, clmToMatrix_fderiv_gradient, mongeAmpereCofactor_def, nonDivergenceOp_apply,
      Pi.zero_apply, map_zero, add_zero, zero_mul]
  have hψ2_bdd : ∀ x ∈ Ω, ∀ i j : Fin n,
      |fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ Mψ := by
    intro x hx i j
    have h1 := ((fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)).le_opNorm
      (EuclideanSpace.single j 1)).trans (mul_le_mul_of_nonneg_right
        ((fderiv ℝ (fderiv ℝ ψ) x).le_opNorm (EuclideanSpace.single i 1)) (norm_nonneg _))
    simp only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
      norm_fderiv_fderiv_eq_iteratedFDeriv_two] at h1
    exact h1.trans (hMψ_bdd 2 (by norm_num) x (subset_closure hx))
  have hψ2_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i j : Fin n,
      |fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        Mψ3 * dist x y := fun x hx y hy i j ↦ by
    have hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ ψ)) z := fun z _ ↦
      ((hψ_cd3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl).differentiable
        one_ne_zero z
    have hlip := hΩ.convex.norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun z hz ↦ hMψ3 z (subset_closure hz)) hx hy
    have h1 : |fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        ‖fderiv ℝ (fderiv ℝ ψ) y - fderiv ℝ (fderiv ℝ ψ) x‖ := by
      rw [norm_sub_rev]
      have h := (((fderiv ℝ (fderiv ℝ ψ) x - fderiv ℝ (fderiv ℝ ψ) y)
        (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j 1)).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ ψ) x -
          fderiv ℝ (fderiv ℝ ψ) y).le_opNorm (EuclideanSpace.single i 1)) (norm_nonneg _))
      simpa [Real.norm_eq_abs, PiLp.norm_single] using h
    rw [dist_eq_norm, norm_sub_rev]
    exact h1.trans hlip
  have hhess_ent : ∀ {v : EuclideanSpace ℝ (Fin n) → ℝ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)},
      ‖iteratedFDeriv ℝ 2 v x‖ ≤ R → ∀ i j : Fin n, |mongeAmpereHessian v x i j| ≤ R := by
    intro v R x hv i j
    rw [mongeAmpereHessian_apply, ← Real.norm_eq_abs]
    have h := ((fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)).le_opNorm
      (EuclideanSpace.single j 1)).trans (mul_le_mul_of_nonneg_right
        ((fderiv ℝ (fderiv ℝ v) x).le_opNorm (EuclideanSpace.single i 1)) (norm_nonneg _))
    simp only [PiLp.norm_single, norm_one, mul_one, norm_fderiv_fderiv_eq_iteratedFDeriv_two] at h
    exact h.trans hv
  have hF_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KF : ℝ, 0 ≤ KF ∧ ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 3 v Ω → ConvexOn ℝ Ω v →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m v x‖ ≤ R) →
        (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v x ∧ mongeAmpereDet v x ≤ δ₂) →
        (∀ x ∈ Ω, |F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)| ≤ KF) ∧
          HolderOnWith KF.toNNReal β (fun x ↦ F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)) Ω := by
    intro δ₁ δ₂ R _ _ hR
    choose C_b C_l hCb_nn hCl_nn hCb hCl using fun i j ↦ adjugate_entry_bound_and_lip (n := n) R i j
    set D : ℝ := Metric.diam Ω
    have hD_nn : 0 ≤ D := Metric.diam_nonneg
    set S_b : ℝ := ∑ i : Fin n, ∑ j : Fin n, C_b i j
    set S_l : ℝ := ∑ i : Fin n, ∑ j : Fin n, C_l i j
    set L_lip : ℝ := S_b * Mψ3 + S_l * ((n : ℝ) ^ 2 * R) * Mψ
    set KF : ℝ := max (S_b * Mψ) (L_lip * D ^ (1 - (β : ℝ)))
    have hKF_nn : 0 ≤ KF := le_max_of_le_left (mul_nonneg
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCb_nn i j) hMψ_nn)
    refine ⟨KF, hKF_nn, fun v _ hv_cd _ hv_R _ ↦ ⟨fun x hx ↦ ?_, ?_⟩⟩
    · rw [hF_eq v x, nonDivergenceOp_apply]
      simp only [Pi.zero_apply, map_zero, add_zero, zero_mul]
      calc |∑ i : Fin n, ∑ j : Fin n, mongeAmpereCofactor v x i j *
              fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
          ≤ ∑ i : Fin n, ∑ j : Fin n, C_b i j * Mψ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, mongeAmpereCofactor_apply]
                exact mul_le_mul (hCb i j _ (hhess_ent (hv_R 2 (by norm_num) x hx)))
                  (hψ2_bdd x hx i j) (abs_nonneg _) (hCb_nn i j)))
        _ = S_b * Mψ := by simp only [S_b, ← Finset.sum_mul]
        _ ≤ KF := le_max_left _ _
    · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [Real.dist_eq, Real.coe_toNNReal KF hKF_nn, hF_eq v x, hF_eq v y, nonDivergenceOp_apply,
        nonDivergenceOp_apply]
      simp only [Pi.zero_apply, map_zero, add_zero, zero_mul, ← Finset.sum_sub_distrib]
      have hH_lip : ∀ r s : Fin n, |mongeAmpereHessian v x r s - mongeAmpereHessian v y r s| ≤
          R * dist x y := fun r s ↦ by
        have hv2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ v)) Ω := fun z hz ↦ by
          have hz3 : ContDiffAt ℝ (1 + 2 : ℕ) v z := by
            simpa using hv_cd.contDiffAt (hΩ.isOpen.mem_nhds hz)
          exact ((hz3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
            le_rfl).contDiffWithinAt
        have hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ v)) z := fun z hz ↦
          (hv2.contDiffAt (hΩ.isOpen.mem_nhds hz)).differentiableAt one_ne_zero
        have h3_eq : ∀ z ∈ Ω, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z‖ ≤ R := fun z hz ↦ by
          have := hv_R 3 (by norm_num) z hz
          rwa [norm_iteratedFDeriv_fderiv (n := 2) |>.symm.trans
            (by rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two] :
              ‖iteratedFDeriv ℝ 2 (fderiv ℝ v) z‖ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) z‖)] at this
        have hmv := hΩ.convex.norm_image_sub_le_of_norm_fderiv_le hdiff h3_eq hx hy
        have h1 : |mongeAmpereHessian v x r s - mongeAmpereHessian v y r s| ≤
            ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) x‖ := by
          rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, norm_sub_rev]
          have h := (((fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y)
            (EuclideanSpace.single r 1)).le_opNorm (EuclideanSpace.single s 1)).trans
            (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ v) x -
              fderiv ℝ (fderiv ℝ v) y).le_opNorm (EuclideanSpace.single r 1)) (norm_nonneg _))
          simpa [Real.norm_eq_abs, PiLp.norm_single] using h
        rw [dist_eq_norm, norm_sub_rev]; exact h1.trans hmv
      have hterm_lip : |∑ i : Fin n, ∑ j : Fin n,
          (mongeAmpereCofactor v x i j *
            fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          mongeAmpereCofactor v y i j *
            fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤
          L_lip * dist x y := by
        calc |∑ i : Fin n, ∑ j : Fin n,
              (mongeAmpereCofactor v x i j *
                fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              mongeAmpereCofactor v y i j *
                fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))|
            ≤ ∑ i : Fin n, ∑ j : Fin n,
                (C_b i j * (Mψ3 * dist x y) +
                  C_l i j * ((n : ℝ) ^ 2 * R * dist x y) * Mψ) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                  have hsp : mongeAmpereCofactor v x i j *
                      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
                        (EuclideanSpace.single j 1) -
                    mongeAmpereCofactor v y i j *
                      fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single i 1)
                        (EuclideanSpace.single j 1) =
                    mongeAmpereCofactor v x i j *
                      (fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
                        (EuclideanSpace.single j 1) -
                      fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single i 1)
                        (EuclideanSpace.single j 1)) +
                    (mongeAmpereCofactor v x i j - mongeAmpereCofactor v y i j) *
                      fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single i 1)
                        (EuclideanSpace.single j 1) := by ring
                  rw [hsp]
                  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                  · rw [abs_mul, mongeAmpereCofactor_apply]
                    exact mul_le_mul (hCb i j _ (hhess_ent (hv_R 2 (by norm_num) x hx)))
                      (hψ2_lip x hx y hy i j) (abs_nonneg _) (hCb_nn i j)
                  · rw [abs_mul, mongeAmpereCofactor_apply, mongeAmpereCofactor_apply]
                    have hcl := (hCl i j _ _ (hhess_ent (hv_R 2 (by norm_num) x hx))
                      (hhess_ent (hv_R 2 (by norm_num) y hy))).trans (mul_le_mul_of_nonneg_left
                      (show ∑ r : Fin n, ∑ s : Fin n,
                          |mongeAmpereHessian v x r s - mongeAmpereHessian v y r s| ≤
                          (n : ℝ) ^ 2 * R * dist x y by
                        refine (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
                          hH_lip r s).trans_eq ?_
                        simp [sq]; ring) (hCl_nn i j))
                    exact mul_le_mul hcl (hψ2_bdd y hy i j) (abs_nonneg _)
                      (mul_nonneg (hCl_nn i j) (by positivity))))
          _ = L_lip * dist x y := by
              simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_assoc]
              dsimp only [L_lip, S_b, S_l]; ring
      have hdist_D : dist x y ≤ D := Metric.dist_le_diam_of_mem hΩ.isBounded hx hy
      have hpow : dist x y ≤ D ^ (1 - (β : ℝ)) * dist x y ^ (β : ℝ) := by
        rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
        · rw [← hd0, Real.zero_rpow (NNReal.coe_pos.mpr hβ).ne', mul_zero]
        · calc dist x y = dist x y ^ (1 - (β : ℝ)) * dist x y ^ (β : ℝ) := by
                rw [← Real.rpow_add hdpos, sub_add_cancel, Real.rpow_one]
            _ ≤ D ^ (1 - (β : ℝ)) * dist x y ^ (β : ℝ) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg hdist_D
                  (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hβ1.le))) (by positivity)
      calc _ ≤ L_lip * dist x y := hterm_lip
        _ ≤ L_lip * (D ^ (1 - (β : ℝ)) * dist x y ^ (β : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by
              have hSb : 0 ≤ S_b :=
                Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCb_nn i j
              have hSl : 0 ≤ S_l :=
                Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCl_nn i j
              positivity)
        _ = L_lip * D ^ (1 - (β : ℝ)) * dist x y ^ (β : ℝ) := by ring
        _ ≤ KF * dist x y ^ (β : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hF_cont : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∀ (v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (v_lim : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, ContinuousOn (v j) (closure Ω) ∧ ContDiffOn ℝ 3 (v j) Ω ∧ ConvexOn ℝ Ω (v j) ∧
          (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m (v j) x‖ ≤ R) ∧
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet (v j) x ∧ mongeAmpereDet (v j) x ≤ δ₂)) →
        ContinuousOn v_lim (closure Ω) → ContDiffOn ℝ 3 v_lim Ω → ConvexOn ℝ Ω v_lim →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m v_lim x‖ ≤ R) →
        (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v_lim x ∧ mongeAmpereDet v_lim x ≤ δ₂) →
        (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ m ≤ 2, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ m (v j) x - iteratedFDeriv ℝ m v_lim x‖ ≤ ε) →
        ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ Ω,
          |F_rhs x (v j x) (∇ (v j) x) (fderiv ℝ (∇ (v j)) x) -
            F_rhs x (v_lim x) (∇ v_lim x) (fderiv ℝ (∇ v_lim) x)| ≤ ε := by
    intro δ₁ δ₂ R _ _ _ v v_lim hv _ _ _ hv_lim_R _ hconv ε hε
    choose C_b C_l hCb_nn hCl_nn hCb hCl using fun i j ↦ adjugate_entry_bound_and_lip (n := n) R i j
    set C_tot : ℝ := (∑ i : Fin n, ∑ j : Fin n, C_l i j) * ((n : ℝ) ^ 2 * Mψ) + 1
    have hCtot : 0 < C_tot := by
      have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, C_l i j :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCl_nn i j
      positivity
    obtain ⟨J, hJ⟩ := hconv (ε / C_tot) (div_pos hε hCtot)
    refine ⟨J, fun k hk x hx ↦ ?_⟩
    rw [hF_eq (v k) x, hF_eq v_lim x, nonDivergenceOp_apply, nonDivergenceOp_apply]
    simp only [Pi.zero_apply, map_zero, add_zero, zero_mul, ← Finset.sum_sub_distrib, ← sub_mul]
    have hH_diff : ∀ r s : Fin n,
        |mongeAmpereHessian (v k) x r s - mongeAmpereHessian v_lim x r s| ≤ ε / C_tot :=
      fun r s ↦ by
        rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply]
        have h := (((fderiv ℝ (fderiv ℝ (v k)) x - fderiv ℝ (fderiv ℝ v_lim) x)
          (EuclideanSpace.single r 1)).le_opNorm (EuclideanSpace.single s 1)).trans
          (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ (v k)) x -
            fderiv ℝ (fderiv ℝ v_lim) x).le_opNorm (EuclideanSpace.single r 1)) (norm_nonneg _))
        have h2 : ‖fderiv ℝ (fderiv ℝ (v k)) x - fderiv ℝ (fderiv ℝ v_lim) x‖ =
            ‖iteratedFDeriv ℝ 2 (v k) x - iteratedFDeriv ℝ 2 v_lim x‖ := by
          rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) (v k) x,
            ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) v_lim x, ← map_sub]
          exact (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map _
        simp only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] at h
        exact h.trans (h2 ▸ hJ k hk 2 le_rfl x hx)
    calc |∑ i, ∑ j, (mongeAmpereCofactor (v k) x i j - mongeAmpereCofactor v_lim x i j) *
            ((fderiv ℝ (fderiv ℝ ψ) x) (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)|
        ≤ ∑ i : Fin n, ∑ j : Fin n, C_l i j * (n : ℝ) ^ 2 * (ε / C_tot) * Mψ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
          rw [abs_mul, mongeAmpereCofactor_apply, mongeAmpereCofactor_apply]
          have hcl := (hCl i j _ _ (hhess_ent ((hv k).2.2.2.1 2 (by norm_num) x hx))
            (hhess_ent (hv_lim_R 2 (by norm_num) x hx))).trans (mul_le_mul_of_nonneg_left
            (show ∑ r : Fin n, ∑ s : Fin n,
                |mongeAmpereHessian (v k) x r s - mongeAmpereHessian v_lim x r s| ≤
                (n : ℝ) ^ 2 * (ε / C_tot) by
              refine (Finset.sum_le_sum fun r _ ↦
                Finset.sum_le_sum fun s _ ↦ hH_diff r s).trans_eq ?_
              simp [sq]; ring) (hCl_nn i j))
          exact (mul_le_mul hcl (hψ2_bdd x hx i j) (abs_nonneg _)
            (mul_nonneg (hCl_nn i j) (by positivity))).trans_eq (by ring)
      _ ≤ ε := by
          simp only [← Finset.sum_mul]
          have hle : (∑ i : Fin n, ∑ j : Fin n, C_l i j) * (n : ℝ) ^ 2 * Mψ ≤ C_tot := by
            dsimp only [C_tot]; linarith
          calc (∑ i : Fin n, ∑ j : Fin n, C_l i j) * (n : ℝ) ^ 2 * (ε / C_tot) * Mψ
              = ((∑ i : Fin n, ∑ j : Fin n, C_l i j) * (n : ℝ) ^ 2 * Mψ) * (ε / C_tot) := by ring
            _ ≤ C_tot * (ε / C_tot) := mul_le_mul_of_nonneg_right hle (by positivity)
            _ = ε := mul_div_cancel₀ ε hCtot.ne'
  set lam_ap : ℝ := min 1 lam
  set Lam_ap : ℝ := max 1 Lam
  have hlam_ap : 0 < lam_ap := lt_min zero_lt_one hlam
  have hlamLam_ap : lam_ap ≤ Lam_ap :=
    (min_le_right 1 lam).trans (hlamLam.trans (le_max_right 1 Lam))
  have hgt_bounds : ∃ K_g ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1,
      let gt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ((1 - t) + t * ψ x)⁻¹
      (∀ x ∈ Ω, lam_ap ≤ gt x ∧ gt x ≤ Lam_ap) ∧
      ContDiffOn ℝ 2 gt Ω ∧
      (∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m gt x‖ ≤ K_g) ∧
      HolderOnWith K_g.toNNReal β (iteratedFDeriv ℝ 2 gt) Ω := by
    let F_hom : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ ((1 - p.1) + p.1 * ψ p.2)⁻¹
    let U_pos : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {p | 0 < (1 - p.1) + p.1 * ψ p.2}
    have hdenom_cd : ContDiff ℝ 3 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (1 - p.1) + p.1 * ψ p.2) :=
      (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (hψ_cd3.comp contDiff_snd))
    have hU_open : IsOpen U_pos := isOpen_lt continuous_const hdenom_cd.continuous
    have hF_hom_cd : ContDiffOn ℝ 3 F_hom U_pos := hdenom_cd.contDiffOn.inv fun p hp ↦ hp.ne'
    have hK_sub : Icc (0 : ℝ) 1 ×ˢ closure Ω ⊆ U_pos := fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
      change 0 < (1 - t) + t * ψ x
      have hge : Lam_ap⁻¹ ≤ (1 - t) + t * ψ x := by
        have h1 : Lam_ap⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left 1 Lam)
        have h2 : Lam_ap⁻¹ ≤ ψ x := inv_anti₀ (hlam.trans_le (hg_bnd x).1)
          ((hg_bnd x).2.trans (le_max_right 1 Lam))
        nlinarith [ht.1, ht.2]
      exact (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam))).trans_le hge
    have hK_comp : IsCompact (Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      isCompact_Icc.prod hΩ.isCompact_closure
    have hD_bdd : ∀ m : ℕ, m ≤ 3 → ∃ C ≥ 0, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closure Ω,
        ‖iteratedFDeriv ℝ m F_hom p‖ ≤ C := fun m hm ↦ by
      have hcont : ContinuousOn (iteratedFDeriv ℝ m F_hom) U_pos :=
        (hF_hom_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm)
          hU_open.uniqueDiffOn).congr fun p hp ↦ (iteratedFDerivWithin_of_isOpen m hU_open hp).symm
      obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn (hcont.mono hK_sub)
      exact ⟨max C 0, le_max_right _ _, fun p hp ↦ (hC p hp).trans (le_max_left _ _)⟩
    obtain ⟨C0, hC0, b0⟩ := hD_bdd 0 (by norm_num)
    obtain ⟨C1, hC1, b1⟩ := hD_bdd 1 (by norm_num)
    obtain ⟨C2, hC2, b2⟩ := hD_bdd 2 (by norm_num)
    obtain ⟨C3, hC3, b3⟩ := hD_bdd 3 le_rfl
    set D : ℝ := Metric.diam Ω
    set K_g : ℝ := max (max C0 C1) (max C2 (C3 * D ^ (1 - (β : ℝ))))
    refine ⟨K_g, by positivity, fun t ht ↦ ?_⟩
    let gt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ((1 - t) + t * ψ x)⁻¹
    have hgt_cd3 : ContDiffOn ℝ 3 gt Ω :=
      hF_hom_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx ↦
        hK_sub ⟨ht, subset_closure hx⟩
    have hιt_norm : ∀ m ≤ 3, ∀ x ∈ Ω,
        ‖iteratedFDeriv ℝ m gt x‖ ≤ ‖iteratedFDeriv ℝ m F_hom (t, x)‖ := fun m hm x hx ↦ by
      let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
        ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))
      let f_shift : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ F_hom ((t, 0) + z)
      let W : Set (ℝ × EuclideanSpace ℝ (Fin n)) := (fun z ↦ (t, 0) + z) ⁻¹' U_pos
      have hW_open : IsOpen W := hU_open.preimage (continuous_const.add continuous_id)
      have hf_cd : ContDiffOn ℝ 3 f_shift W :=
        hF_hom_cd.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hz ↦ hz
      have hgt_eq' : gt = f_shift ∘ L := funext fun y ↦ by simp [gt, f_shift, F_hom, L]
      have hLxW : L x ∈ W := by simpa [W, L] using hK_sub ⟨ht, subset_closure hx⟩
      have hpre_open : IsOpen (L ⁻¹' W) := hW_open.preimage L.continuous
      rw [hgt_eq', ← iteratedFDerivWithin_of_isOpen m hpre_open hLxW,
        L.iteratedFDerivWithin_comp_right hf_cd hW_open.uniqueDiffOn hpre_open.uniqueDiffOn hLxW
          (by exact_mod_cast hm),
        iteratedFDerivWithin_of_isOpen m hW_open hLxW,
        show iteratedFDeriv ℝ m f_shift (L x) = iteratedFDeriv ℝ m F_hom (t, x) by
          simpa [f_shift, L] using
            iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F_hom) m (t, (0 : EuclideanSpace ℝ (Fin n)))
              (L x)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v ↦ by
        simp [L, Prod.norm_def]
      calc ‖iteratedFDeriv ℝ m F_hom (t, x)‖ * ∏ _i : Fin m, ‖L‖
          ≤ ‖iteratedFDeriv ℝ m F_hom (t, x)‖ * ∏ _i : Fin m, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              (fun _ _ ↦ hL)) (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ m F_hom (t, x)‖ := by simp
    refine ⟨fun x _ ↦ ?_, hgt_cd3.of_le (by norm_num), fun m hm x hx ↦ ?_, ?_⟩
    · have hlo : Lam_ap⁻¹ ≤ (1 - t) + t * ψ x := by
        have h1 : Lam_ap⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left 1 Lam)
        have h2 : Lam_ap⁻¹ ≤ ψ x := inv_anti₀ (hlam.trans_le (hg_bnd x).1)
          ((hg_bnd x).2.trans (le_max_right 1 Lam))
        nlinarith [ht.1, ht.2]
      have hhi : (1 - t) + t * ψ x ≤ lam_ap⁻¹ := by
        have h1 : 1 ≤ lam_ap⁻¹ := (one_le_inv₀ hlam_ap).mpr (min_le_left 1 lam)
        have h2 : ψ x ≤ lam_ap⁻¹ := inv_anti₀ hlam_ap ((min_le_right 1 lam).trans (hg_bnd x).1)
        nlinarith [ht.1, ht.2]
      have hpos : 0 < (1 - t) + t * ψ x :=
        (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam))).trans_le hlo
      exact ⟨(inv_inv lam_ap).symm.trans_le (inv_anti₀ hpos hhi),
        (inv_anti₀ (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam))) hlo).trans_eq
          (inv_inv Lam_ap)⟩
    · have hb := hιt_norm m (by omega) x hx
      interval_cases m
      · exact hb.trans ((b0 _ ⟨ht, subset_closure hx⟩).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
      · exact hb.trans ((b1 _ ⟨ht, subset_closure hx⟩).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
      · exact hb.trans ((b2 _ ⟨ht, subset_closure hx⟩).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    · have hgt2_cd1 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 gt) Ω := fun z hz ↦ by
        have hz3 : ContDiffAt ℝ (1 + 2 : ℕ) gt z := by
          simpa using hgt_cd3.contDiffAt (hΩ.isOpen.mem_nhds hz)
        exact (hz3.iteratedFDeriv_right (m := 1) le_rfl).contDiffWithinAt
      have hlip : LipschitzOnWith C3.toNNReal (iteratedFDeriv ℝ 2 gt) Ω :=
        hΩ.convex.lipschitzOnWith_of_nnNorm_fderiv_le
          (fun z hz ↦ (hgt2_cd1.contDiffAt (hΩ.isOpen.mem_nhds hz)).differentiableAt one_ne_zero)
          (fun z hz ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C3 hC3,
              norm_fderiv_iteratedFDeriv (n := 2)]
            exact (hιt_norm 3 le_rfl z hz).trans (b3 _ ⟨ht, subset_closure hz⟩))
      refine (holderOnWith_of_lipschitzOnWith_of_diam hlip Metric.diam_nonneg
        (fun x hx y hy ↦ Metric.dist_le_diam_of_mem hΩ.isBounded hx hy) hβ1.le).mono_const ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal K_g (by positivity), Real.coe_toNNReal C3 hC3]
      exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K_g, hKg_nn, hKg⟩ := hgt_bounds
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := mongeAmpere_global_c4beta_regularity hΩ hβ hβ1 hlam_ap hlamLam_ap
    hKg_nn hMφ
  have hψ_cd2 : ContDiff ℝ 2 ψ := hψ_cd3.of_le (by norm_num)
  have hdet_inv_cd_of : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 4 u Ω →
      (∀ y ∈ Ω, 0 < mongeAmpereDet u y) → ContDiffOn ℝ 2 (fun y ↦ (mongeAmpereDet u y)⁻¹) Ω := by
    intro u hu4 hpos
    have hH_cd : ∀ i j : Fin n, ContDiffOn ℝ 2 (fun y ↦ mongeAmpereHessian u y i j) Ω :=
      fun i j ↦ by
        have h2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) Ω := fun z hz ↦ by
          have hz4 : ContDiffAt ℝ (2 + 2 : ℕ) u z := by
            simpa using hu4.contDiffAt (hΩ.isOpen.mem_nhds hz)
          exact ((hz4.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
            le_rfl).contDiffWithinAt
        have hcomp :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp_contDiffOn
            ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
              (EuclideanSpace.single i 1)).contDiff.comp_contDiffOn h2)
        exact hcomp.congr fun y _ ↦ mongeAmpereHessian_apply u y i j
    have hdet_eq : mongeAmpereDet u = fun y ↦
        ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ k : Fin n,
          mongeAmpereHessian u y (σ k) k := funext fun y ↦ by
      rw [← det_mongeAmpereHessian, Matrix.det_apply]
    have hdet_cd : ContDiffOn ℝ 2 (mongeAmpereDet u) Ω := by
      rw [hdet_eq]
      refine ContDiffOn.sum fun σ _ ↦ ?_
      have hprod : ContDiffOn ℝ 2 (fun y ↦ ∏ k : Fin n, mongeAmpereHessian u y (σ k) k) Ω :=
        contDiffOn_prod fun k _ ↦ hH_cd (σ k) k
      simpa only [Units.smul_def, zsmul_eq_mul] using contDiffOn_const.mul hprod
    exact hdet_cd.inv fun y hy ↦ (hpos y hy).ne'
  obtain ⟨u, hu_c, hu_cd4, hu_conv, -, -, hu_det_bnd, hu_fr, hu_det_fr, hu_pde⟩ :=
    mongeAmpere_sbvp_leraySchauder_continuation_c4beta hΩ hβ hβ1 hMφ hMψ_nn
      (inv_pos.mpr (hlam.trans_le hlamLam)) hlam_ap hlamLam_ap hC₄_pos
      hφ_c hφ_cd hφ_bdd hψ_cd3.continuous.continuousOn hψ_cd3.contDiffOn
      (fun m hm x hx ↦ hMψ_bdd m hm x (subset_closure hx)) hψ_pos F_rhs hF_bdd hF_cont
      (fun t ht u hu_c hu_cd4 hu_conv _ ⟨c0, _, hc0, hdet0⟩ hu_fr hu_det_fr hu_pde ↦ by
        let gt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ((1 - t) + t * ψ x)⁻¹
        have hdet_inv_cd := hdet_inv_cd_of hu_cd4 fun y hy ↦ hc0.trans_le (hdet0 y hy).1
        let ht_fn : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun y ↦ (mongeAmpereDet u y)⁻¹ - ((1 - t) + t * ψ y)
        have hht_cd : ContDiffOn ℝ 2 ht_fn Ω :=
          hdet_inv_cd.sub (contDiffOn_const.add (contDiffOn_const.mul hψ_cd2.contDiffOn))
        have hht_bdr : ∀ z ∈ frontier Ω, Tendsto ht_fn (nhdsWithin z Ω) (nhds 0) := fun z hz ↦ by
          have h2 : Tendsto (fun x ↦ (1 - t) + t * ψ x) (nhdsWithin z Ω)
              (nhds ((1 - t) + t * ψ z)) :=
            ((continuous_const.add (continuous_const.mul hψ_cd3.continuous)).tendsto z).mono_left
              nhdsWithin_le_nhds
          simpa [ht_fn] using (hu_det_fr z hz).sub h2
        have hht_pde : ∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0 ht_fn x = 0 :=
          fun x hx ↦ by
            have hlin_at : ContDiffAt ℝ 2 (fun y ↦ (1 - t) + t * ψ y) x :=
              contDiffAt_const.add (contDiffAt_const.mul hψ_cd2.contDiffAt)
            have hL_const : nonDivergenceOp (mongeAmpereCofactor u) 0 0
                (fun y ↦ (1 - t) + t * ψ y) x =
                t * nonDivergenceOp (mongeAmpereCofactor u) 0 0 ψ x := by
              have htψ : ContDiffAt ℝ 2 (t • ψ) x := hψ_cd2.contDiffAt.const_smul t
              rw [show (fun y ↦ (1 - t) + t * ψ y) = (fun _ ↦ 1 - t) + t • ψ from rfl,
                nonDivergenceOp_add (mongeAmpereCofactor u) 0 0 contDiffAt_const htψ,
                nonDivergenceOp_const, Pi.zero_apply, zero_mul, zero_add, nonDivergenceOp_smul]
            rw [show ht_fn = (fun y ↦ (mongeAmpereDet u y)⁻¹) -
                  (fun y ↦ (1 - t) + t * ψ y) from rfl,
              nonDivergenceOp_sub _ _ _ (hdet_inv_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)) hlin_at,
              hu_pde x hx, hF_eq u x, hL_const, sub_self]
        have hht0 := eq_zero_of_nonDivergenceOp_cofactor_eq_zero hΩ.dim_pos hΩ.isOpen hΩ.isBounded
          (hu_cd4.of_le (by norm_num)) hu_conv (fun y hy ↦ hc0.trans_le (hdet0 y hy).1) hht_cd
          hht_bdr hht_pde
        have hdet_eq : Set.EqOn (mongeAmpereDet u) gt Ω := fun y hy ↦ by
          have h0 : (mongeAmpereDet u y)⁻¹ = (1 - t) + t * ψ y := sub_eq_zero.mp (hht0 y hy)
          rw [show gt y = ((1 - t) + t * ψ y)⁻¹ from rfl, ← h0, inv_inv]
        obtain ⟨hgt_b, hgt_cd2, hgt_m, hgt_hol⟩ := hKg t ht
        have heq_ifd : ∀ m, ∀ x ∈ Ω, iteratedFDeriv ℝ m (mongeAmpereDet u) x =
            iteratedFDeriv ℝ m gt x := fun m x hx ↦
          (Filter.EventuallyEq.iteratedFDeriv ℝ
            (Filter.mem_of_superset (hΩ.isOpen.mem_nhds hx) fun y hy ↦ hdet_eq hy) m).self_of_nhds
        have hreg := hC₄ hu_c (hu_cd4.of_le (by norm_num)) hu_conv
          (fun x hx ↦ hdet_eq hx ▸ hgt_b x hx) (hgt_cd2.congr hdet_eq)
          (fun m hm x hx ↦ by rw [heq_ifd m x hx]; exact hgt_m m hm x hx)
          (HolderOnWith.of_dist_le fun x hx y hy ↦ by
            rw [heq_ifd 2 x hx, heq_ifd 2 y hy]; exact hgt_hol.dist_le hx hy)
          hφ_c hφ_cd hφ_bdd hu_fr
        exact ⟨fun x hx ↦ hdet_eq hx ▸ hgt_b x hx,
          fun m hm x hx ↦ hreg.2.1 m (by omega) x hx⟩)
  have hdet_inv_cd := hdet_inv_cd_of hu_cd4 fun y hy ↦ hlam_ap.trans_le (hu_det_bnd y hy).1
  have hh0 := eq_zero_of_nonDivergenceOp_cofactor_eq_zero hΩ.dim_pos hΩ.isOpen hΩ.isBounded
    (hu_cd4.of_le (by norm_num)) hu_conv (fun y hy ↦ hlam_ap.trans_le (hu_det_bnd y hy).1)
    (hdet_inv_cd.sub hψ_cd2.contDiffOn)
    (fun z hz ↦ by
      have hsub := (hu_det_fr z hz).sub ((hψ_cd3.continuous.tendsto z).mono_left nhdsWithin_le_nhds)
      simpa only [sub_self] using hsub)
    (fun x hx ↦ by
      rw [show (fun y ↦ (mongeAmpereDet u y)⁻¹ - ψ y) =
            (fun y ↦ (mongeAmpereDet u y)⁻¹) - ψ from rfl,
        nonDivergenceOp_sub _ _ _
          (hdet_inv_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)) hψ_cd2.contDiffAt,
        hu_pde x hx, hF_eq u x, sub_self])
  refine ⟨u, hu_c, hu_cd4.of_le (by norm_num), hu_conv, hu_fr, fun x hx ↦ ?_⟩
  exact inv_injective (sub_eq_zero.mp (hh0 x hx))

/-- Under standard Lean axioms, helper: extract a uniformly convergent subsequence on `closure Ω`
from a bounded
equicontinuous sequence of functions `Ω → P` into a finite-dimensional normed space `P`. -/
private lemma exists_subseq_tendstoUniformlyOn_of_modulus
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {β : ℝ≥0} (hβ : 0 < β) {C : ℝ} (hC : 0 ≤ C)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → P)
    (hF_bnd : ∀ k, ∀ x ∈ Ω, ‖F k x‖ ≤ C)
    (hF_mod : ∀ k, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖F k x - F k y‖ ≤ C * (dist x y + dist x y ^ (β : ℝ))) :
    ∃ (F_ext : EuclideanSpace ℝ (Fin n) → P) (φ : ℕ → ℕ), StrictMono φ ∧
      ContinuousOn F_ext (closure Ω) ∧
      TendstoUniformlyOn (fun j ↦ F (φ j)) F_ext atTop Ω := by
  let K := closure Ω
  have : CompactSpace K := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  let S : Set K := Subtype.val ⁻¹' Ω
  have hdense : Dense S := by
    rw [dense_iff_closure_eq]; ext ⟨x, hx⟩; simp only [mem_univ, iff_true]
    rw [mem_closure_iff_nhds]; intro U hU; rw [nhds_induced] at hU
    obtain ⟨V, hV, hVU⟩ := hU; obtain ⟨y, hyV, hyΩ⟩ := mem_closure_iff_nhds.mp hx V hV
    exact ⟨⟨y, subset_closure hyΩ⟩, hVU hyV, hyΩ⟩
  have huc : ∀ k, UniformContinuous (fun z : S ↦ F k z.1.1) := fun k ↦ by
    rw [Metric.uniformContinuous_iff]; intro ε hε
    set t : ℝ := ε / (2 * C + 1)
    set δ : ℝ := min t (t ^ (β : ℝ)⁻¹)
    refine ⟨δ, by positivity, fun a b hab ↦ ?_⟩
    have hd : dist a.1.1 b.1.1 < δ := hab
    have h1 : dist a.1.1 b.1.1 < t := hd.trans_le (min_le_left _ _)
    have h2 : dist a.1.1 b.1.1 ^ (β : ℝ) < t := by
      have hlt : dist a.1.1 b.1.1 < t ^ (β : ℝ)⁻¹ := hd.trans_le (min_le_right _ _)
      calc dist a.1.1 b.1.1 ^ (β : ℝ) < (t ^ (β : ℝ)⁻¹) ^ (β : ℝ) :=
            Real.rpow_lt_rpow dist_nonneg hlt (NNReal.coe_pos.mpr hβ)
        _ = t := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.mpr hβ).ne',
              Real.rpow_one]
    have hbound : C * (dist a.1.1 b.1.1 + dist a.1.1 b.1.1 ^ (β : ℝ)) < ε := by
      have hle : C * (dist a.1.1 b.1.1 + dist a.1.1 b.1.1 ^ (β : ℝ)) ≤ C * (2 * t) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
      have hlt : C * (2 * t) < ε := by
        dsimp only [t]; rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      exact hle.trans_lt hlt
    rw [dist_eq_norm]; exact (hF_mod k _ a.2 _ b.2).trans_lt hbound
  let G : ℕ → K → P := fun k ↦ hdense.extend (fun z : S ↦ F k z.1.1)
  have hG_uc : ∀ k, UniformContinuous (G k) := fun k ↦ hdense.uniformContinuous_extend (huc k)
  have hG_eq : ∀ k (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω),
      G k ⟨x, subset_closure hx⟩ = F k x :=
    fun k x hx ↦ hdense.extend_of_ind (huc k) ⟨⟨x, subset_closure hx⟩, hx⟩
  let G_bcf : ℕ → BoundedContinuousFunction K P := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨G k, (hG_uc k).continuous⟩
  have hG_bnd : ∀ k (z : K), G_bcf k z ∈ Metric.closedBall (0 : P) C := fun k z ↦
    (isClosed_closedBall.preimage (hG_uc k).continuous).closure_subset_iff.mpr
      (fun (y : K) (hy : y ∈ S) ↦ by
        change G k y ∈ Metric.closedBall (0 : P) C
        rw [hG_eq k y.1 hy, mem_closedBall, dist_zero_right]; exact hF_bnd k y.1 hy)
      (by rw [hdense.closure_eq]; exact mem_univ z)
  have hG_mod : ∀ k (a b : K), dist (G_bcf k a) (G_bcf k b) ≤ C * (dist a b + dist a b ^ (β : ℝ)) :=
    fun k a b ↦ by
      have hcl : IsClosed {p : K × K | dist (G k p.1) (G k p.2) ≤
          C * (dist p.1 p.2 + dist p.1 p.2 ^ (β : ℝ))} :=
        isClosed_le (((hG_uc k).continuous.comp continuous_fst).dist
          ((hG_uc k).continuous.comp continuous_snd))
          (continuous_const.mul (continuous_dist.add
            (continuous_dist.rpow_const fun _ ↦ Or.inr (NNReal.coe_nonneg β))))
      exact hcl.closure_subset_iff.mpr
        (fun (p : K × K) (hp : p ∈ S ×ˢ S) ↦ by
          change dist (G k p.1) (G k p.2) ≤ C * (dist p.1 p.2 + dist p.1 p.2 ^ (β : ℝ))
          rw [hG_eq k p.1.1 hp.1, hG_eq k p.2.1 hp.2, dist_eq_norm, Subtype.dist_eq]
          exact hF_mod k p.1.1 hp.1 p.2.1 hp.2)
        (by rw [(hdense.prod hdense).closure_eq]; exact mem_univ (a, b))
  classical
  have hEqui : Equicontinuous (fun (f : range G_bcf) (x : K) ↦
      (f : BoundedContinuousFunction K P) x) := by
    refine Metric.equicontinuous_of_continuity_modulus (α := P) (β := K)
      (fun r : ℝ ↦ C * (r + r ^ (β : ℝ))) ?_ _ ?_
    · have hcont : Continuous (fun r : ℝ ↦ C * (r + r ^ (β : ℝ))) :=
        continuous_const.mul (continuous_id.add (continuous_id.rpow_const
          fun _ ↦ Or.inr (NNReal.coe_nonneg β)))
      simpa [Real.zero_rpow (NNReal.coe_pos.mpr hβ).ne'] using hcont.tendsto (0 : ℝ)
    · rintro x y ⟨_, ⟨k, rfl⟩⟩; exact hG_mod k x y
  obtain ⟨G_lim, -, φ, hφ_mono, hφ_lim⟩ := (BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : P) C) (isCompact_closedBall 0 C) (range G_bcf)
    (fun _ x ⟨k, hk⟩ ↦ hk ▸ hG_bnd k x) hEqui).tendsto_subseq
    (fun k ↦ subset_closure (mem_range_self k))
  let F_ext : EuclideanSpace ℝ (Fin n) → P := fun x ↦ if hx : x ∈ K then G_lim ⟨x, hx⟩ else 0
  have hF_ext_c : ContinuousOn F_ext (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact G_lim.continuous.congr fun ⟨x, hx⟩ ↦ by simp [F_ext, K, hx]
  refine ⟨F_ext, φ, hφ_mono, hF_ext_c, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
  refine eventually_atTop.mpr ⟨N, fun j hj x hx ↦ ?_⟩
  have hd : dist (G_bcf (φ j) ⟨x, subset_closure hx⟩) (G_lim ⟨x, subset_closure hx⟩) < ε :=
    (BoundedContinuousFunction.dist_coe_le_dist ⟨x, subset_closure hx⟩).trans_lt (hN j hj)
  rw [dist_comm]; simpa [F_ext, K, subset_closure hx, G_bcf, hG_eq (φ j) x hx] using hd

/-- standard Lean axioms Arzelà–Ascoli `C²(closure Ω)` sequential compactness for sequences
with uniform
`C^{2,β}(Ω)` bounds on a bounded convex open domain `Ω ⊆ ℝⁿ`. -/
private lemma exists_subseq_c2_limit_of_c2beta_bounds
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {β : ℝ≥0} (hβ : 0 < β) {C : ℝ} (hC : 0 ≤ C)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu_c : ∀ k, ContinuousOn (u k) (closure Ω))
    (hu_cd : ∀ k, ContDiffOn ℝ 2 (u k) Ω)
    (hu_bnd : ∀ k, ∀ x ∈ Ω, |u k x| ≤ C ∧ ‖∇ (u k) x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (u k) x‖ ≤ C)
    (hu_hol : ∀ k, HolderOnWith C.toNNReal β (iteratedFDeriv ℝ 2 (u k)) Ω) :
    ∃ (u_lim : EuclideanSpace ℝ (Fin n) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ContinuousOn u_lim (closure Ω) ∧ ContDiffOn ℝ 2 u_lim Ω ∧
      TendstoUniformlyOn (fun j ↦ u (φ j)) u_lim atTop (closure Ω) ∧
      TendstoUniformlyOn (fun j ↦ fderiv ℝ (u (φ j))) (fderiv ℝ u_lim) atTop Ω ∧
      TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u (φ j))))
        (fderiv ℝ (fderiv ℝ u_lim)) atTop Ω := by
  let P := ℝ × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have h1_eq : ∀ k x, ‖fderiv ℝ (u k) x‖ = ‖∇ (u k) x‖ := fun k x ↦ by
    rw [gradient]; exact (InnerProductSpace.toDual ℝ _).symm.norm_map _ |>.symm
  have h2_eq : ∀ k x, ‖fderiv ℝ (fderiv ℝ (u k)) x‖ = ‖iteratedFDeriv ℝ 2 (u k) x‖ :=
    fun k x ↦ norm_fderiv_fderiv_eq_iteratedFDeriv_two (u k) x
  have hu_lip : ∀ k, ∀ x ∈ Ω, ∀ y ∈ Ω, |u k x - u k y| ≤ C * dist x y := fun k x hx y hy ↦ by
    have hmv := hΩc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((hu_cd k).contDiffAt (hΩo.mem_nhds hz)).differentiableAt two_ne_zero)
      (fun z hz ↦ by rw [h1_eq]; exact (hu_bnd k z hz).2.1) hx hy
    simpa only [Real.norm_eq_abs, dist_eq_norm, norm_sub_rev] using hmv
  have hdu_lip : ∀ k, ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖fderiv ℝ (u k) x - fderiv ℝ (u k) y‖ ≤ C * dist x y := fun k x hx y hy ↦ by
    have hmv := hΩc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (((hu_cd k).contDiffAt (hΩo.mem_nhds hz)).fderiv_right (m := 1)
        le_rfl).differentiableAt one_ne_zero)
      (fun z hz ↦ by rw [h2_eq]; exact (hu_bnd k z hz).2.2) hx hy
    simpa only [dist_eq_norm, norm_sub_rev] using hmv
  have hd2u_hol : ∀ k, ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤
        C * dist x y ^ (β : ℝ) := fun k x hx y hy ↦ by
    have hc := TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) (u k)
    rw [← hc x, ← hc y, ← map_sub,
      (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map _]
    simpa only [dist_eq_norm, Real.coe_toNNReal C hC] using (hu_hol k).dist_le hx hy
  let F : ℕ → EuclideanSpace ℝ (Fin n) → P := fun k x ↦
    (u k x, fderiv ℝ (u k) x, fderiv ℝ (fderiv ℝ (u k)) x)
  obtain ⟨F_lim, φ, hφ_mono, hF_c, hF_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_of_modulus hΩb hβ hC F
      (fun k x hx ↦ by
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le (by simpa [Real.norm_eq_abs] using (hu_bnd k x hx).1)
          (max_le (by rw [h1_eq]; exact (hu_bnd k x hx).2.1)
            (by rw [h2_eq]; exact (hu_bnd k x hx).2.2)))
      (fun k x hx y hy ↦ by
        have hnn1 : 0 ≤ C * dist x y := by positivity
        have hnn2 : 0 ≤ C * dist x y ^ (β : ℝ) := by positivity
        change max ‖u k x - u k y‖ (max ‖fderiv ℝ (u k) x - fderiv ℝ (u k) y‖
          ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖) ≤ _
        exact max_le (by rw [Real.norm_eq_abs]; linarith [hu_lip k x hx y hy])
          (max_le (by linarith [hdu_lip k x hx y hy]) (by linarith [hd2u_hol k x hx y hy])))
  let u_lim : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (F_lim x).1
  let du_lim : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun x ↦ (F_lim x).2.1
  let d2u_lim : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun x ↦ (F_lim x).2.2
  have hu_lim_c : ContinuousOn u_lim (closure Ω) := continuous_fst.comp_continuousOn hF_c
  have hu_unif_Ω : TendstoUniformlyOn (fun j ↦ u (φ j)) u_lim atTop Ω :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      ((Metric.tendstoUniformlyOn_iff.mp hF_unif) ε hε).mono fun j hj x hx ↦ by
        have h := hj x hx; rw [Prod.dist_eq, max_lt_iff] at h; exact h.1
  have hu_unif : TendstoUniformlyOn (fun j ↦ u (φ j)) u_lim atTop (closure Ω) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu_unif_Ω) (ε / 2) (half_pos hε)] with
      j hj z hz
    have hne : (nhdsWithin z Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
    have hle : dist (u_lim z) (u (φ j) z) ≤ ε / 2 := le_of_tendsto
      (((hu_lim_c z hz).dist (hu_c (φ j) z hz)).mono_left (nhdsWithin_mono z subset_closure))
      (eventually_nhdsWithin_of_forall fun y hy ↦ (hj y hy).le)
    linarith
  have hdu_unif : TendstoUniformlyOn (fun j ↦ fderiv ℝ (u (φ j))) du_lim atTop Ω :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      ((Metric.tendstoUniformlyOn_iff.mp hF_unif) ε hε).mono fun j hj x hx ↦ by
        have h := hj x hx; rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at h
        exact h.2.1
  have hd2u_unif : TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u (φ j)))) d2u_lim atTop Ω :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      ((Metric.tendstoUniformlyOn_iff.mp hF_unif) ε hε).mono fun j hj x hx ↦ by
        have h := hj x hx; rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at h
        exact h.2.2
  have hhas1 : ∀ x ∈ Ω, HasFDerivAt u_lim (du_lim x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn hΩo hdu_unif
      (fun j y hy ↦ ((hu_cd (φ j)).contDiffAt (hΩo.mem_nhds hy)).differentiableAt
        two_ne_zero |>.hasFDerivAt)
      (fun y hy ↦ hu_unif_Ω.tendsto_at hy) hx
  have hf1_eq : Set.EqOn (fderiv ℝ u_lim) du_lim Ω := fun x hx ↦ (hhas1 x hx).fderiv
  have hhas2 : ∀ x ∈ Ω, HasFDerivAt (fderiv ℝ u_lim) (d2u_lim x) x := fun x hx ↦
    (hasFDerivAt_of_tendstoUniformlyOn hΩo hd2u_unif
      (fun j y hy ↦ (((hu_cd (φ j)).contDiffAt (hΩo.mem_nhds hy)).fderiv_right (m := 1)
        le_rfl).differentiableAt one_ne_zero |>.hasFDerivAt)
      (fun y hy ↦ hdu_unif.tendsto_at hy) hx).congr_of_eventuallyEq
      (Filter.mem_of_superset (hΩo.mem_nhds hx) fun y hy ↦ hf1_eq hy)
  have hf2_eq : Set.EqOn (fderiv ℝ (fderiv ℝ u_lim)) d2u_lim Ω := fun x hx ↦ (hhas2 x hx).fderiv
  have hd2u_lim_c : ContinuousOn d2u_lim Ω :=
    (continuous_snd.comp continuous_snd).comp_continuousOn (hF_c.mono subset_closure)
  have hu_lim_cd : ContDiffOn ℝ 2 u_lim Ω := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hΩo]
    refine ⟨fun x hx ↦ (hhas1 x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hΩo]
    exact ⟨fun x hx ↦ (hhas2 x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, contDiffOn_zero.mpr (hd2u_lim_c.congr fun x hx ↦ hf2_eq hx)⟩
  exact ⟨u_lim, φ, hφ_mono, hu_lim_c, hu_lim_cd, hu_unif,
    hdu_unif.congr_right fun x hx ↦ (hf1_eq hx).symm,
    hd2u_unif.congr_right fun x hx ↦ (hf2_eq hx).symm⟩

private lemma tendsto_mongeAmpereDet_of_tendsto_d2
    {n : ℕ} {uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hd2 : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (uk k)) x) atTop (𝓝 (fderiv ℝ (fderiv ℝ u) x))) :
    Tendsto (fun k ↦ mongeAmpereDet (uk k) x) atTop (𝓝 (mongeAmpereDet u x)) := by
  have hH_tend : ∀ i j : Fin n, Tendsto (fun k ↦ mongeAmpereHessian (uk k) x i j)
      atTop (𝓝 (mongeAmpereHessian u x i j)) := fun i j ↦ by
    have h1 := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (EuclideanSpace.single i 1)).continuous.tendsto _).comp hd2
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j 1)).continuous.tendsto _).comp h1
    simpa [Function.comp_def, mongeAmpereHessian_apply] using h2
  have hM_tend : Tendsto (fun k ↦ mongeAmpereHessian (uk k) x) atTop (𝓝 (mongeAmpereHessian u x)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hH_tend i j
  simpa only [← det_mongeAmpereHessian, Function.comp_def, id_eq] using
    ((continuous_id.matrix_det :
      Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ)).tendsto _).comp hM_tend

/-- **Global `C^{2,β}` Monge–Ampère Dirichlet existence and uniqueness**
(`@[megatheorem_corollary]`). On a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), for
`β ∈ (0, 1)`, `C⁵` boundary data `φ` bounded by `Mφ`, and positive `C^{0,β}(closure Ω)` density `g`
with `0 < lam ≤ g ≤ Lam`, there exists a unique convex solution `u ∈ C(closure Ω) ∩ C²(Ω)` of
`det D²u = g` in `Ω` with `u = φ` on `frontier Ω`, obeying the universal `C^{2,β}` a priori bound
from `savinTrudingerWang_mongeAmpere_global_c2alpha`. -/
@[megatheorem_corollary]
theorem mongeAmpere_dirichlet_c2beta_existsUnique
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {φ g : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ lam Lam Kf : ℝ}
    (hMφ : 0 ≤ Mφ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hKf : 0 ≤ Kf)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hg_bnd : ∀ x ∈ closure Ω, lam ≤ g x ∧ g x ≤ Lam)
    (hg_hol : HolderOnWith Kf.toNNReal β g (closure Ω)) :
    ∃ (C₃ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ), 0 < C₃ ∧
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧ ConvexOn ℝ Ω u ∧
      Set.EqOn u φ (frontier Ω) ∧
      (∀ x ∈ Ω, mongeAmpereDet u x = g x) ∧
      (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) ∧
      HolderOnWith C₃.toNNReal β (iteratedFDeriv ℝ 2 u) Ω ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω → ConvexOn ℝ Ω v →
        Set.EqOn v φ (frontier Ω) → (∀ x ∈ Ω, mongeAmpereDet v x = g x) →
        Set.EqOn v u (closure Ω) := by
  have hΩ3 : IsUniformlyConvexDomainOfClass 3 Ω := hΩ.of_le (by norm_num)
  have hωφ : Filter.Tendsto (fun t : ℝ ↦ Mφ * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul Mφ).mono_left nhdsWithin_le_nhds
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := savinTrudingerWang_mongeAmpere_global_c2alpha hΩ3 hlam hlamLam
    hβ hβ1 hKf hMφ hωφ
  choose gk hgk_cd hgk_bnd hgk_hol hgk_err using exists_smooth_holder_approx
    (hΩ.nonempty.mono subset_closure) hβ hβ1.le hKf hlamLam hg_bnd hg_hol
  choose uk huk_c huk_cd huk_conv huk_fr huk_det using fun k ↦
    mongeAmpere_dirichlet_smooth_exists hΩ hβ hβ1 hMφ hlam hlamLam hφ_c hφ_cd hφ_bdd
      (hgk_cd k) (hgk_bnd k)
  have hφ_mod3 : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
      ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ Mφ * ‖x - y‖ := fun x hx y hy _ ↦
    hΩ.convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hz)).iteratedFDeriv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hφ_bdd 4 (by omega) z hz) hy hx
  have huk_est : ∀ k, (∀ x ∈ Ω, |uk k x| ≤ C₃ ∧ ‖∇ (uk k) x‖ ≤ C₃ ∧
      ‖iteratedFDeriv ℝ 2 (uk k) x‖ ≤ C₃) ∧
      HolderOnWith C₃.toNNReal β (iteratedFDeriv ℝ 2 (uk k)) Ω := fun k ↦
    hC₃ (huk_c k) (huk_cd k) (huk_conv k) (fun x hx ↦ huk_det k x hx ▸ hgk_bnd k x)
      (HolderOnWith.of_dist_le fun x hx y hy ↦ by
        rw [huk_det k x hx, huk_det k y hy]; exact (hgk_hol k).dist_le x y)
      hφ_c (hφ_cd.of_le (by norm_num)) (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hφ_mod3
      (huk_fr k)
  obtain ⟨u, σ, hσ, hu_c, hu_cd, hu_unif, _, hd2u_unif⟩ :=
    exists_subseq_c2_limit_of_c2beta_bounds hΩ.isOpen hΩ.isBounded hΩ.convex hβ hC₃_pos.le
      uk huk_c huk_cd (fun k ↦ (huk_est k).1) (fun k ↦ (huk_est k).2)
  have hu_conv : ConvexOn ℝ Ω u := ⟨hΩ.convex, fun x hx y hy a b ha hb hab ↦
    le_of_tendsto_of_tendsto (hu_unif.tendsto_at (subset_closure (hΩ.convex hx hy ha hb hab)))
      (((hu_unif.tendsto_at (subset_closure hx)).const_mul a).add
        ((hu_unif.tendsto_at (subset_closure hy)).const_mul b))
      (Eventually.of_forall fun j ↦ (huk_conv (σ j)).2 hx hy ha hb hab)⟩
  have hu_fr : Set.EqOn u φ (frontier Ω) := fun z hz ↦ by
    have h1 := hu_unif.tendsto_at (frontier_subset_closure hz)
    rw [show (fun j ↦ uk (σ j) z) = fun _ ↦ φ z from funext fun j ↦ huk_fr (σ j) hz] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have hu_det : ∀ x ∈ Ω, mongeAmpereDet u x = g x := fun x hx ↦ by
    have hdet_tend := tendsto_mongeAmpereDet_of_tendsto_d2 (hd2u_unif.tendsto_at hx)
    have hg_tend : Tendsto (fun k ↦ gk (σ k) x) atTop (𝓝 (g x)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h0 : Tendsto (fun k : ℕ ↦ Kf * (1 / ((σ k : ℝ) + 1)) ^ (β : ℝ)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((σ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
        simpa [Real.zero_rpow (NNReal.coe_pos.mpr hβ).ne'] using
          ((hinv.rpow_const (Or.inr (NNReal.coe_nonneg β))).const_mul Kf)
      filter_upwards [(Metric.tendsto_nhds.mp h0) ε hε] with k hk
      rw [Real.dist_eq]
      have hnn : 0 ≤ Kf * (1 / ((σ k : ℝ) + 1)) ^ (β : ℝ) := by positivity
      have hk' : Kf * (1 / ((σ k : ℝ) + 1)) ^ (β : ℝ) < ε := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hk
      exact (hgk_err (σ k) x (subset_closure hx)).trans_lt hk'
    rw [show (fun k ↦ mongeAmpereDet (uk (σ k)) x) = fun k ↦ gk (σ k) x from
      funext fun k ↦ huk_det (σ k) x hx] at hdet_tend
    exact tendsto_nhds_unique hdet_tend hg_tend
  have hu_est := hC₃ hu_c hu_cd hu_conv (fun x hx ↦ hu_det x hx ▸ hg_bnd x (subset_closure hx))
    (HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [hu_det x hx, hu_det y hy]; exact hg_hol.dist_le (subset_closure hx) (subset_closure hy))
    hφ_c (hφ_cd.of_le (by norm_num)) (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hφ_mod3 hu_fr
  refine ⟨C₃, u, hC₃_pos, hu_c, hu_cd, hu_conv, hu_fr, hu_det, hu_est.1, hu_est.2,
    fun v hv_c hv_cd hv_conv hv_fr hv_det ↦
      mongeAmpere_dirichlet_uniqueness_c2 hΩ.dim_pos hΩ.isOpen hΩ.isBounded hv_c hv_cd hv_conv
        hu_c hu_cd hu_conv (fun x hx ↦ (hv_det x hx).trans (hu_det x hx).symm)
        (fun z hz ↦ (hv_fr hz).trans (hu_fr hz).symm)⟩

/-- **Continuous `C²` dependence for the global `C^{2,β}` Monge–Ampère Dirichlet problem**
(`@[megatheorem_corollary]`). If `g_k → g` uniformly on `Ω` with uniform `[lam, Lam]` and
`C^{0,β}(Ω)` bounds, and `φ ∈ C³(Ω)` has third-derivative modulus `ωφ`, then the corresponding
convex `C²(Ω) ∩ C(closure Ω)` solutions `u_k` of `det D²u_k = g_k`, `u_k = φ` on `frontier Ω`
converge uniformly in `C²` (`u_k → u` on `closure Ω`, `Du_k → Du` and `D²u_k → D²u` on `Ω`) to
the unique solution `u` for `g`. -/
@[megatheorem_corollary]
theorem mongeAmpere_dirichlet_c2beta_continuous_dependence
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {φ g : EuclideanSpace ℝ (Fin n) → ℝ} (gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Mφ lam Lam Kf : ℝ}
    (hMφ : 0 ≤ Mφ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hKf : 0 ≤ Kf)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 3 φ Ω)
    (hφ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    {ωφ : ℝ → ℝ} (hω : Filter.Tendsto ωφ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hφ_mod : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
      ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ ωφ ‖x - y‖)
    (hgk_bnd : ∀ k, ∀ x ∈ Ω, lam ≤ gk k x ∧ gk k x ≤ Lam)
    (hgk_hol : ∀ k, HolderOnWith Kf.toNNReal β (gk k) Ω)
    (hg_tend : TendstoUniformlyOn gk g atTop Ω)
    (huk_c : ∀ k, ContinuousOn (uk k) (closure Ω))
    (huk_cd : ∀ k, ContDiffOn ℝ 2 (uk k) Ω)
    (huk_conv : ∀ k, ConvexOn ℝ Ω (uk k))
    (huk_fr : ∀ k, Set.EqOn (uk k) φ (frontier Ω))
    (huk_det : ∀ k, ∀ x ∈ Ω, mongeAmpereDet (uk k) x = gk k x)
    (hu_c : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hu_fr : Set.EqOn u φ (frontier Ω))
    (hu_det : ∀ x ∈ Ω, mongeAmpereDet u x = g x) :
    TendstoUniformlyOn uk u atTop (closure Ω) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (uk k)) (fderiv ℝ u) atTop Ω ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (uk k))) (fderiv ℝ (fderiv ℝ u)) atTop Ω := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := savinTrudingerWang_mongeAmpere_global_c2alpha hΩ hlam hlamLam
    hβ hβ1 hKf hMφ hω
  have huk_est : ∀ k, (∀ x ∈ Ω, |uk k x| ≤ C₃ ∧ ‖∇ (uk k) x‖ ≤ C₃ ∧
      ‖iteratedFDeriv ℝ 2 (uk k) x‖ ≤ C₃) ∧
      HolderOnWith C₃.toNNReal β (iteratedFDeriv ℝ 2 (uk k)) Ω := fun k ↦
    hC₃ (huk_c k) (huk_cd k) (huk_conv k) (fun x hx ↦ huk_det k x hx ▸ hgk_bnd k x hx)
      (HolderOnWith.of_dist_le fun x hx y hy ↦ by
        rw [huk_det k x hx, huk_det k y hy]; exact (hgk_hol k).dist_le hx hy)
      hφ_c hφ_cd hφ_bdd hφ_mod (huk_fr k)
  have hsubseq_id : ∀ (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        TendstoUniformlyOn (fun j ↦ uk (σ (τ j))) u atTop (closure Ω) ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (uk (σ (τ j)))) (fderiv ℝ u) atTop Ω ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (uk (σ (τ j)))))
          (fderiv ℝ (fderiv ℝ u)) atTop Ω := fun σ hσ ↦ by
    obtain ⟨w, τ, hτ, hw_c, hw_cd, hw_u0, hw_u1, hw_u2⟩ :=
      exists_subseq_c2_limit_of_c2beta_bounds hΩ.isOpen hΩ.isBounded hΩ.convex hβ hC₃_pos.le
        (fun j ↦ uk (σ j)) (fun j ↦ huk_c (σ j)) (fun j ↦ huk_cd (σ j))
        (fun j ↦ (huk_est (σ j)).1) (fun j ↦ (huk_est (σ j)).2)
    have hw_conv : ConvexOn ℝ Ω w := ⟨hΩ.convex, fun x hx y hy a b ha hb hab ↦
      le_of_tendsto_of_tendsto (hw_u0.tendsto_at (subset_closure (hΩ.convex hx hy ha hb hab)))
        (((hw_u0.tendsto_at (subset_closure hx)).const_mul a).add
          ((hw_u0.tendsto_at (subset_closure hy)).const_mul b))
        (Eventually.of_forall fun j ↦ (huk_conv (σ (τ j))).2 hx hy ha hb hab)⟩
    have hw_fr : Set.EqOn w φ (frontier Ω) := fun z hz ↦ by
      have h1 := hw_u0.tendsto_at (frontier_subset_closure hz)
      rw [show (fun j ↦ uk (σ (τ j)) z) = fun _ ↦ φ z from funext fun j ↦ huk_fr (σ (τ j)) hz] at h1
      exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
    have hw_det : ∀ x ∈ Ω, mongeAmpereDet w x = g x := fun x hx ↦ by
      have hdet_tend := tendsto_mongeAmpereDet_of_tendsto_d2 (hw_u2.tendsto_at hx)
      have hg_t := (hg_tend.tendsto_at hx).comp (hσ.comp hτ).tendsto_atTop
      rw [show (fun m ↦ mongeAmpereDet (uk (σ (τ m))) x) = fun m ↦ gk (σ (τ m)) x from
        funext fun m ↦ huk_det (σ (τ m)) x hx] at hdet_tend
      exact tendsto_nhds_unique hdet_tend hg_t
    have hwu_cl : Set.EqOn w u (closure Ω) :=
      mongeAmpere_dirichlet_uniqueness_c2 hΩ.dim_pos hΩ.isOpen hΩ.isBounded hw_c hw_cd hw_conv
        hu_c hu_cd hu_conv (fun x hx ↦ (hw_det x hx).trans (hu_det x hx).symm)
        (fun z hz ↦ (hw_fr hz).trans (hu_fr hz).symm)
    have hwu_f1 : Set.EqOn (fderiv ℝ w) (fderiv ℝ u) Ω := fun x hx ↦
      Filter.EventuallyEq.fderiv_eq
        (Filter.mem_of_superset (hΩ.isOpen.mem_nhds hx) fun y hy ↦ hwu_cl (subset_closure hy))
    have hwu_f2 : Set.EqOn (fderiv ℝ (fderiv ℝ w)) (fderiv ℝ (fderiv ℝ u)) Ω := fun x hx ↦
      Filter.EventuallyEq.fderiv_eq
        (Filter.mem_of_superset (hΩ.isOpen.mem_nhds hx) fun y hy ↦ hwu_f1 hy)
    exact ⟨τ, hτ, hw_u0.congr_right hwu_cl, hw_u1.congr_right hwu_f1, hw_u2.congr_right hwu_f2⟩
  have hby_contra : ∀ {F : Type} [PseudoMetricSpace F] {s : Set (EuclideanSpace ℝ (Fin n))}
      (fk : ℕ → EuclideanSpace ℝ (Fin n) → F) (f : EuclideanSpace ℝ (Fin n) → F),
      (∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
        TendstoUniformlyOn (fun j ↦ fk (σ (τ j))) f atTop s) →
      TendstoUniformlyOn fk f atTop s := by
    intro F _ s fk f hsub
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    by_contra hnot
    have hfreq : ∀ N : ℕ, ∃ k ≥ N, ∃ x ∈ s, ε ≤ dist (f x) (fk k x) := fun N ↦ by
      by_contra h; push Not at h
      exact hnot (eventually_atTop.mpr ⟨N, fun k hk x hx ↦ h k hk x hx⟩)
    choose next hnext_ge hnext_ex using hfreq
    let σ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
    have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_succ_le (hnext_ge (σ m + 1))
    obtain ⟨τ, _, hτ_lim⟩ := hsub σ hσ_mono
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hτ_lim) ε hε)
    have hbad : ∃ x ∈ s, ε ≤ dist (f x) (fk (σ (τ M)) x) := by
      cases h : τ M with
      | zero => simpa [σ, h] using hnext_ex 0
      | succ p => simpa [σ, h] using hnext_ex (σ p + 1)
    obtain ⟨x, hx, hge⟩ := hbad
    linarith [hM M le_rfl x hx]
  exact ⟨hby_contra uk u fun σ hσ ↦ let ⟨τ, hτ, h0, _, _⟩ := hsubseq_id σ hσ; ⟨τ, hτ, h0⟩,
    hby_contra (fun k ↦ fderiv ℝ (uk k)) (fderiv ℝ u)
      fun σ hσ ↦ let ⟨τ, hτ, _, h1, _⟩ := hsubseq_id σ hσ; ⟨τ, hτ, h1⟩,
    hby_contra (fun k ↦ fderiv ℝ (fderiv ℝ (uk k))) (fderiv ℝ (fderiv ℝ u))
      fun σ hσ ↦ let ⟨τ, hτ, _, _, h2⟩ := hsubseq_id σ hσ; ⟨τ, hτ, h2⟩⟩

end DirichletC2Beta

end TauCeti.PDE
