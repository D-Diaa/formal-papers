module

public import PaperLib.Analysis.PDE.MongeAmpere.DirichletBarrier

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.Convex.MongeAmpere.Convergence
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Discrete Aleksandrov Monge–Ampère Dirichlet Solutions

This module proves Step A of Aleksandrov existence for the zero-boundary Monge–Ampère Dirichlet
problem on a strictly interior section `S₁ ⊂⊂ Ω` of a convex `C²` Monge–Ampère solution `u` with
`det D²u ≥ lam > 0` on `Ω` and `u = 1` on `frontier S₁`, together with the boundary barrier,
convex locally-uniform convergence, and measure restriction utilities used for the continuous
Dirichlet problem in `AleksandrovDirichlet`.

## Main declarations

* `TauCeti.PDE.convexOn_le_of_frontier_le`
* `TauCeti.PDE.tendstoLocallyUniformlyOn_of_pointwise_convexOn_bdd`
* `TauCeti.PDE.measure_eq_of_eq_on_open_subset`
* `TauCeti.PDE.mongeAmpereMeasure_ite_compl`
* `TauCeti.PDE.exists_strict_convex_boundary_barrier`
* `TauCeti.PDE.exists_discrete_mongeAmpere_solution`
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian dotProduct_mongeAmpereHessian_mulVec mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-- Any convex function on `closure Ω` (for bounded open convex `Ω ⊆ ℝⁿ`, `n ≥ 1`) bounded above by
`c` on `frontier Ω` is bounded above by `c` on all of `closure Ω`. -/
theorem convexOn_le_of_frontier_le {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ConvexOn ℝ (closure Ω) w)
    {c : ℝ} (hfr : ∀ z ∈ frontier Ω, w z ≤ c) :
    ∀ x ∈ closure Ω, w x ≤ c := by
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have h1 : e₀ ⟨0, by omega⟩ = 0 := by rw [h0]; rfl
      simp [e₀] at h1
    obtain ⟨t₁, ht₁_pos, ht₁_fr, -⟩ := exists_ray_mem_frontier hΩo hΩb hΩc hxΩ he₀_ne
    obtain ⟨t₂, ht₂_pos, ht₂_fr, -⟩ :=
      exists_ray_mem_frontier hΩo hΩb hΩc hxΩ (neg_ne_zero.mpr he₀_ne)
    set p₁ := x + t₁ • e₀
    set p₂ := x + t₂ • (-e₀)
    have hden : 0 < t₁ + t₂ := by positivity
    set a := t₂ / (t₁ + t₂)
    set b := t₁ / (t₁ + t₂)
    have hab : a + b = 1 := by simp only [a, b]; field_simp [hden.ne']; ring
    have hx_eq : x = a • p₁ + b • p₂ := by
      simp only [p₁, p₂, smul_add, smul_smul, smul_neg]
      have hcoef : a * t₁ - b * t₂ = 0 := by simp only [a, b]; field_simp [hden.ne']; ring
      calc x = (a + b) • x + (a * t₁ - b * t₂) • e₀ := by
            rw [hab, one_smul, hcoef, zero_smul, add_zero]
        _ = (a • x + (a * t₁) • e₀) + (b • x + -((b * t₂) • e₀)) := by
            rw [add_smul, sub_smul]; abel
    have ha_nn : 0 ≤ a := by positivity
    have hb_nn : 0 ≤ b := by positivity
    have hcv := hw.2 (frontier_subset_closure ht₁_fr) (frontier_subset_closure ht₂_fr)
      ha_nn hb_nn hab
    rw [← hx_eq, smul_eq_mul, smul_eq_mul] at hcv
    have h1 : a * w p₁ ≤ a * c := mul_le_mul_of_nonneg_left (hfr p₁ ht₁_fr) ha_nn
    have h2 : b * w p₂ ≤ b * c := mul_le_mul_of_nonneg_left (hfr p₂ ht₂_fr) hb_nn
    linarith [show a * c + b * c = c by linear_combination c * hab]
  · exact hfr x (hΩo.frontier_eq.symm ▸ ⟨hx, hxΩ⟩)

/-- Pointwise convergence of uniformly bounded convex functions on an open convex set upgrades to
locally uniform convergence. -/
theorem tendstoLocallyUniformlyOn_of_pointwise_convexOn_bdd {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {m M : ℝ} (hFc : ∀ k, ConvexOn ℝ Ω (F k))
    (hFbd : ∀ k, ∀ z ∈ Ω, m ≤ F k z ∧ F k z ≤ M)
    (hpt : ∀ z ∈ Ω, Tendsto (fun k ↦ F k z) atTop (𝓝 (h z))) :
    TendstoLocallyUniformlyOn F h atTop Ω := by
  have hh_conv : ConvexOn ℝ Ω h :=
    TauCeti.convexOn_of_tendsto (Eventually.of_forall hFc) hpt
  have hh_bd : ∀ z ∈ Ω, m ≤ h z ∧ h z ≤ M := fun z hz ↦
    ⟨ge_of_tendsto (hpt z hz) (Eventually.of_forall fun k ↦ (hFbd k z hz).1),
     le_of_tendsto (hpt z hz) (Eventually.of_forall fun k ↦ (hFbd k z hz).2)⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩo x hx
  set r : ℝ := R / 5
  have hr_pos : 0 < r := by positivity
  have hball4 : closedBall x (4 * r) ⊆ Ω := fun z hz ↦ by
    apply hR_sub
    rw [mem_ball]
    rw [mem_closedBall] at hz
    have hr_eq : r = R / 5 := rfl
    linarith
  have hmM : m ≤ M := (hFbd 0 x hx).1.trans (hFbd 0 x hx).2
  set L : ℝ := (M - m) / (2 * r)
  have hL_nn : 0 ≤ L := div_nonneg (by linarith) (by positivity)
  have h4eq : 2 * (2 * r) = 4 * r := by ring
  have hh_lip : ∀ y ∈ closedBall x (2 * r), ∀ z ∈ closedBall x (2 * r),
      |h y - h z| ≤ L * ‖y - z‖ :=
    convexOn_lipschitz_on_closedBall hh_conv (r := 2 * r) (by positivity)
      (by simpa [h4eq] using hball4) (fun z hz ↦ hh_bd z (hball4 (by simpa [h4eq] using hz)))
  have hF_lip : ∀ k, ∀ y ∈ closedBall x (2 * r), ∀ z ∈ closedBall x (2 * r),
      |F k y - F k z| ≤ L * ‖y - z‖ := fun k ↦
    convexOn_lipschitz_on_closedBall (hFc k) (r := 2 * r) (by positivity)
      (by simpa [h4eq] using hball4) (fun z hz ↦ hFbd k z (hball4 (by simpa [h4eq] using hz)))
  set δ : ℝ := min r (ε / (3 * (L + 1)))
  have hδ_pos : 0 < δ := lt_min hr_pos (by positivity)
  have hLδ_lt : L * δ < ε / 3 := by
    have h1 : δ ≤ ε / (3 * (L + 1)) := min_le_right _ _
    have h2 : L * δ ≤ L * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_left h1 hL_nn
    have h3 : L * (ε / (3 * (L + 1))) < ε / 3 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact lt_of_le_of_lt h2 h3
  have hcov : closedBall x r ⊆ ⋃ y : closedBall x r, ball y.1 δ := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self hδ_pos⟩
  obtain ⟨T, hT_cov⟩ := (isCompact_closedBall x r).elim_finite_subcover
    (fun y : closedBall x r ↦ ball y.1 δ) (fun _ ↦ isOpen_ball) hcov
  have hball1 : closedBall x r ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hball4
  have hev_y : ∀ y : closedBall x r, ∃ N : ℕ, ∀ k ≥ N, |h y.1 - F k y.1| < ε / 3 := fun y ↦ by
    have ht := Metric.tendsto_atTop.mp (hpt y.1 (hball1 y.2)) (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := ht
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact h1
  choose Nof hNof using hev_y
  refine ⟨closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr_pos), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨T.sup Nof, fun k hk z hz ↦ ?_⟩
  obtain ⟨y, hyT, hz_ball⟩ := mem_iUnion₂.mp (hT_cov hz)
  have hy2 : y.1 ∈ closedBall x (2 * r) := closedBall_subset_closedBall (by linarith) y.2
  have hz2 : z ∈ closedBall x (2 * r) := closedBall_subset_closedBall (by linarith) hz
  have hdist : ‖z - y.1‖ < δ := by rwa [← dist_eq_norm]
  have h1 : |h z - h y.1| < ε / 3 := by
    have := hh_lip z hz2 y.1 hy2
    have := mul_le_mul_of_nonneg_left hdist.le hL_nn
    linarith
  have h2 : |F k y.1 - F k z| < ε / 3 := by
    have := hF_lip k y.1 hy2 z hz2
    rw [norm_sub_rev] at this
    have := mul_le_mul_of_nonneg_left hdist.le hL_nn
    linarith
  have h3 : |h y.1 - F k y.1| < ε / 3 := hNof y k ((Finset.le_sup hyT).trans hk)
  rw [Real.dist_eq]
  have htri : |h z - F k z| ≤ |h z - h y.1| + |h y.1 - F k y.1| + |F k y.1 - F k z| := by
    have s1 := abs_sub_le (h z) (h y.1) (F k z)
    have s2 := abs_sub_le (h y.1) (F k y.1) (F k z)
    linarith
  linarith

/-- Two finite measures supported on an open set `S₁` that agree on every open subset of `S₁` are
equal. -/
theorem measure_eq_of_eq_on_open_subset {n : ℕ}
    {S₁ : Set (EuclideanSpace ℝ (Fin n))} (hS₁o : IsOpen S₁)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ_compl : μ S₁ᶜ = 0) (hν_compl : ν S₁ᶜ = 0)
    (hopen : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U ⊆ S₁ → μ U = ν U) :
    μ = ν := by
  have hall_open : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → μ U = ν U := fun U hUo ↦ by
    have hμ_eq : μ U = μ (U ∩ S₁) := by
      have h0 : μ (U \ S₁) = 0 := measure_mono_null (fun x hx ↦ hx.2) hμ_compl
      rw [← measure_inter_add_sdiff U hS₁o.measurableSet, h0, add_zero]
    have hν_eq : ν U = ν (U ∩ S₁) := by
      have h0 : ν (U \ S₁) = 0 := measure_mono_null (fun x hx ↦ hx.2) hν_compl
      rw [← measure_inter_add_sdiff U hS₁o.measurableSet, h0, add_zero]
    rw [hμ_eq, hν_eq]
    exact hopen (U ∩ S₁) (hUo.inter hS₁o) inter_subset_right
  refine Measure.ext fun s _ ↦ ?_
  rw [Set.measure_eq_iInf_isOpen s, Set.measure_eq_iInf_isOpen s]
  exact iInf_congr fun U ↦ iInf_congr fun _ ↦ iInf_congr fun hUo ↦ hall_open U hUo

/-- The Monge–Ampère measure of a convex function extended by `⊤` off open `S₁` vanishes on `S₁ᶜ`.
-/
theorem mongeAmpereMeasure_ite_compl {n : ℕ}
    {S₁ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S₁)]
    (hS₁o : IsOpen S₁) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ConvexOn ℝ S₁ h) :
    TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S₁ then (h x : EReal) else ⊤) S₁ᶜ = 0 := by
  rw [TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o hh Measure.AbsolutelyContinuous.rfl
    hS₁o.isClosed_compl.measurableSet]
  have hempty : S₁ᶜ ∩ S₁ = ∅ := compl_inter_self S₁
  simp [hempty]

/-- Strict convexity and affine boundary barriers on a compactly contained section `S₁ ⊂⊂ Ω` of a
`C²` convex Monge–Ampère solution `u` with `det D²u ≥ lam > 0` and `u = 1` on `frontier S₁`. -/
theorem exists_strict_convex_boundary_barrier {n : ℕ} (hn : 1 ≤ n)
    {Ω S₁ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hS₁o : IsOpen S₁) (hS₁c : Convex ℝ S₁) (hS₁b : Bornology.IsBounded S₁)
    (hS₁cl : closure S₁ ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hu_fr : ∀ z ∈ frontier S₁, u z = 1)
    {lam : ℝ} (hlam : 0 < lam) (hdet_lo : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x) :
    ∃ c_u G_u : ℝ, 0 < c_u ∧ 0 ≤ G_u ∧
      (∀ p ∈ frontier S₁, ‖∇ u p‖ ≤ G_u ∧
        ∀ y ∈ closure S₁, ⟪∇ u p, y - p⟫_ℝ ≤ -(c_u / 2) * ‖y - p‖ ^ 2) ∧
      (∀ x ∈ S₁, u x < 1) := by
  rcases S₁.eq_empty_or_nonempty with rfl | hS₁_ne
  · refine ⟨1, 0, one_pos, le_rfl, ?_, by simp⟩
    intro p hp; simp at hp
  have hgrad_cd : ContDiffOn ℝ 1 (∇ u) Ω := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu_c2.fderiv_of_isOpen hΩo le_rfl
    have heq : ∇ u = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ u := by
      ext x; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn hfd
  have hfgrad_cont : ContinuousOn (fderiv ℝ (∇ u)) Ω :=
    (hgrad_cd.fderiv_of_isOpen (m := 0) hΩo le_rfl).continuousOn
  let qf : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun xv ↦ ⟪fderiv ℝ (∇ u) xv.1 xv.2, xv.2⟫_ℝ
  have hqf_cont : ContinuousOn qf (closure S₁ ×ˢ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have h1 : ContinuousOn (fun xv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (∇ u) xv.1) (closure S₁ ×ˢ sphere 0 1) :=
      (hfgrad_cont.mono hS₁cl).comp continuous_fst.continuousOn (fun _ h ↦ h.1)
    have h2 : ContinuousOn (fun xv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (∇ u) xv.1 xv.2) (closure S₁ ×ˢ sphere 0 1) :=
      h1.clm_apply continuous_snd.continuousOn
    exact h2.inner continuous_snd.continuousOn
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_sph : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [e₀]
  have hprod_comp : IsCompact (closure S₁ ×ˢ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    hS₁b.isCompact_closure.prod (isCompact_sphere 0 1)
  have hprod_ne : (closure S₁ ×ˢ sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨⟨hS₁_ne.some, e₀⟩, subset_closure hS₁_ne.some_mem, he₀_sph⟩
  obtain ⟨⟨xm, vm⟩, hxm_mem, hxm_min⟩ := hprod_comp.exists_isMinOn hprod_ne hqf_cont
  set c_u : ℝ := qf (xm, vm)
  have hqf_eq_dot : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      qf (x, v) = dotProduct (WithLp.ofLp v) (mongeAmpereHessian u x *ᵥ WithLp.ofLp v) :=
    fun x _ v ↦ by
      simp only [qf]
      rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left,
        dotProduct_mongeAmpereHessian_mulVec]
  have hc_u_pos : 0 < c_u := by
    have hxmΩ : xm ∈ Ω := hS₁cl hxm_mem.1
    have hpd : (mongeAmpereHessian u xm).PosDef :=
      (mongeAmpereHessian_posSemidef_of_convexOn hΩo hu_conv hu_c2 hxmΩ
        ).posDef_iff_det_ne_zero.mpr (by
          rw [det_mongeAmpereHessian]; exact (hlam.trans_le (hdet_lo xm hxmΩ)).ne')
    have hvm_ne : (WithLp.ofLp vm : Fin n → ℝ) ≠ 0 := by
      intro h0
      have hv0 : vm = 0 := by ext i; exact congrFun h0 i
      have h1 : ‖vm‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hxm_mem.2
      rw [hv0, norm_zero] at h1; norm_num at h1
    rw [show c_u = qf (xm, vm) from rfl, hqf_eq_dot xm hxmΩ vm]
    simpa [star_trivial] using hpd.dotProduct_mulVec_pos hvm_ne
  have hhess_lb : ∀ x ∈ closure S₁, ∀ v : EuclideanSpace ℝ (Fin n),
      c_u * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ := fun x hx v ↦ by
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set w : EuclideanSpace ℝ (Fin n) := (‖v‖⁻¹) • v
      have hw_sph : w ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hvn.ne']
      have hmin := hxm_min (show (x, w) ∈ closure S₁ ×ˢ sphere 0 1 from ⟨hx, hw_sph⟩)
      have hscale : qf (x, v) = ‖v‖ ^ 2 * qf (x, w) := by
        have hv_eq : v = ‖v‖ • w := by
          simp only [w, smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
        conv_lhs => rw [hv_eq]
        simp only [qf, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      have hge : c_u ≤ qf (x, w) := hmin
      dsimp only [qf] at hscale
      nlinarith [sq_nonneg ‖v‖]
  -- Second-order Taylor lower bound along every segment in `closure S₁`.
  have htaylor : ∀ p ∈ closure S₁, ∀ y ∈ closure S₁,
      u p + ⟪∇ u p, y - p⟫_ℝ + (c_u / 2) * ‖y - p‖ ^ 2 ≤ u y := fun p hp y hy ↦ by
    set d := y - p
    set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ p + t • d
    have hγ_cl : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure S₁ := fun t ht ↦ by
      have hcomb : γ t = (1 - t) • p + t • y := by
        simp only [γ, d, smul_sub, sub_smul, one_smul]; abel
      rw [hcomb]
      exact hS₁c.closure hp hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ d t := fun t ↦ by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add p
    set g : ℝ → ℝ := fun t ↦ u (γ t) - (u p + t * ⟪∇ u p, d⟫_ℝ + (c_u / 2) * t ^ 2 * ‖d‖ ^ 2)
    set g' : ℝ → ℝ := fun t ↦ ⟪∇ u (γ t), d⟫_ℝ - ⟪∇ u p, d⟫_ℝ - c_u * t * ‖d‖ ^ 2
    have hg_has : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
      have hdiff : DifferentiableAt ℝ u (γ t) :=
        (hu_c2.contDiffAt (hΩo.mem_nhds (hS₁cl (hγ_cl t ht)))).differentiableAt two_ne_zero
      have h1 : HasDerivAt (fun s ↦ u (γ s)) ⟪∇ u (γ t), d⟫_ℝ t := by
        have hcomp := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
      have h2 : HasDerivAt
          (fun s : ℝ ↦ u p + s * ⟪∇ u p, d⟫_ℝ + (c_u / 2) * s ^ 2 * ‖d‖ ^ 2)
          (⟪∇ u p, d⟫_ℝ + c_u * t * ‖d‖ ^ 2) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ u p + s * ⟪∇ u p, d⟫_ℝ) ⟪∇ u p, d⟫_ℝ t := by
          simpa using ((hasDerivAt_id t).mul_const ⟪∇ u p, d⟫_ℝ).const_add (u p)
        have hb : HasDerivAt (fun s : ℝ ↦ (c_u / 2) * s ^ 2 * ‖d‖ ^ 2)
            (c_u * t * ‖d‖ ^ 2) t := by
          convert (((hasDerivAt_pow 2 t).const_mul (c_u / 2)).mul_const (‖d‖ ^ 2)) using 1; ring
        exact ha.add hb
      convert h1.sub h2 using 1; simp only [g']; ring
    have hg'_has : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g' (⟪fderiv ℝ (∇ u) (γ t) d, d⟫_ℝ - c_u * ‖d‖ ^ 2) t := fun t ht ↦ by
      have hgd : DifferentiableAt ℝ (∇ u) (γ t) :=
        (hgrad_cd.contDiffAt (hΩo.mem_nhds (hS₁cl (hγ_cl t ht)))).differentiableAt one_ne_zero
      have hcomp : HasDerivAt (fun s ↦ ∇ u (γ s)) (fderiv ℝ (∇ u) (γ t) d) t := by
        simpa [Function.comp_def] using hgd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      have h1 : HasDerivAt (fun s ↦ ⟪∇ u (γ s), d⟫_ℝ) ⟪fderiv ℝ (∇ u) (γ t) d, d⟫_ℝ t := by
        simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
          (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hcomp
      have h2 : HasDerivAt (fun s : ℝ ↦ ⟪∇ u p, d⟫_ℝ + c_u * s * ‖d‖ ^ 2)
          (c_u * ‖d‖ ^ 2) t := by
        simpa using (((hasDerivAt_id t).const_mul c_u).mul_const (‖d‖ ^ 2)).const_add ⟪∇ u p, d⟫_ℝ
      have hsub : g' = fun s ↦ ⟪∇ u (γ s), d⟫_ℝ - (⟪∇ u p, d⟫_ℝ + c_u * s * ‖d‖ ^ 2) := by
        ext s; simp only [g']; ring
      rw [hsub]; exact h1.sub h2
    have hg'_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g' t := fun t ht ↦ by
      have hmono : MonotoneOn g' (Icc (0 : ℝ) 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun s hs ↦ (hg'_has s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hg'_has s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hg'_has s (interior_subset hs)).deriv]
            linarith [hhess_lb (γ s) (hγ_cl s (interior_subset hs)) d])
      have h0 : g' 0 = 0 := by simp [g', γ]
      rw [← h0]; exact hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
    have hg_mono : MonotoneOn g (Icc (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s hs ↦ (hg_has s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hg_has s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hg_has s (interior_subset hs)).deriv]
          exact hg'_nn s (interior_subset hs))
    have h01 := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hg0 : g 0 = 0 := by simp [g, γ]
    have hg1 : g 1 = u y - (u p + ⟪∇ u p, d⟫_ℝ + (c_u / 2) * ‖d‖ ^ 2) := by
      simp [g, γ, d]
    linarith
  have hu_le1 : ∀ y ∈ closure S₁, u y ≤ 1 :=
    convexOn_le_of_frontier_le hn hS₁o hS₁c hS₁b (hu_conv.subset hS₁cl hS₁c.closure)
      (fun z hz ↦ (hu_fr z hz).le)
  have hgrad_bdd : Bornology.IsBounded ((fun x ↦ ‖∇ u x‖) '' closure S₁) :=
    (hS₁b.isCompact_closure.image_of_continuousOn
      (hgrad_cd.continuousOn.mono hS₁cl).norm).isBounded
  obtain ⟨G_u, hG_u⟩ := hgrad_bdd.subset_closedBall (0 : ℝ)
  refine ⟨c_u, max G_u 0, hc_u_pos, le_max_right _ _, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, fun y hy ↦ ?_⟩
    · have hmem : ‖∇ u p‖ ∈ closedBall (0 : ℝ) G_u :=
        hG_u ⟨p, frontier_subset_closure hp, rfl⟩
      rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hmem
      exact hmem.trans (le_max_left _ _)
    · have h1 := htaylor p (frontier_subset_closure hp) y hy
      rw [hu_fr p hp] at h1
      linarith [hu_le1 y hy]
  · intro x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS₁o x hx
    set v : EuclideanSpace ℝ (Fin n) := (r / 2) • e₀
    have hv_norm : ‖v‖ = r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        show ‖e₀‖ = 1 by simpa [mem_sphere_zero_iff_norm] using he₀_sph, mul_one]
    have hp1 : x + v ∈ closure S₁ := subset_closure (hr_sub (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith))
    have hp2 : x - v ∈ closure S₁ := subset_closure (hr_sub (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith))
    have ht1 := htaylor x (subset_closure hx) (x + v) hp1
    have ht2 := htaylor x (subset_closure hx) (x - v) hp2
    rw [add_sub_cancel_left, hv_norm] at ht1
    rw [sub_sub_cancel_left, inner_neg_right, norm_neg, hv_norm] at ht2
    have h1 := hu_le1 (x + v) hp1
    have h2 := hu_le1 (x - v) hp2
    nlinarith [sq_pos_of_pos (show 0 < r / 2 by positivity)]

/-! ### Step A: Discrete Aleksandrov existence -/

/-- For a bounded open convex domain `S₁` with uniform affine boundary barriers, every finite set
of distinct interior points `x : Fin m → S₁` and positive weights `c : Fin m → ℝ` admits a convex
zero-boundary solution `h ∈ C(closure S₁)` to `MA(h) = ∑ i, ENNReal.ofReal (c i) • dirac (x i)`.
-/
theorem exists_discrete_mongeAmpere_solution {n : ℕ} (hn : 1 ≤ n)
    {S₁ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S₁)]
    (hS₁o : IsOpen S₁) (hS₁c : Convex ℝ S₁) (hS₁b : Bornology.IsBounded S₁)
    {c_u G_u : ℝ} (hc_u : 0 < c_u) (hG_u : 0 ≤ G_u)
    {ν_fr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hν_fr : ∀ p ∈ frontier S₁, ‖ν_fr p‖ ≤ G_u ∧
      ∀ y ∈ closure S₁, ⟪ν_fr p, y - p⟫_ℝ ≤ -(c_u / 2) * ‖y - p‖ ^ 2)
    {m : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin n)}
    (hx_inj : Function.Injective x) (hx_mem : ∀ i, x i ∈ S₁)
    {c : Fin m → ℝ} (hc_pos : ∀ i, 0 < c i)
    {d_x : ℝ} (hd_x : 0 < d_x) (hx_dist : ∀ i, ∀ p ∈ frontier S₁, d_x ≤ ‖x i - p‖) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ (closure S₁) h ∧
      ContinuousOn h (closure S₁) ∧
      (∀ z ∈ frontier S₁, h z = 0) ∧
      (∀ y ∈ closure S₁, h y ≤ 0) ∧
      TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ S₁ then (h y : EReal) else ⊤) =
        ∑ i : Fin m, ENNReal.ofReal (c i) • Measure.dirac (x i) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ y ∈ closure S₁, -M ≤ h y) →
        ∀ p ∈ frontier S₁, ∀ y ∈ closure S₁,
          -(M / ((c_u / 2) * d_x ^ 2)) * G_u * ‖y - p‖ ≤ h y) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨fun _ ↦ 0, convexOn_const 0 hS₁c.closure, continuousOn_const, fun _ _ ↦ rfl,
      fun _ _ ↦ le_rfl, ?_, fun M hM _ p _ y _ ↦ ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact TauCeti.mongeAmpereMeasure_ite_const volume 0
    · have hnn : 0 ≤ (M / ((c_u / 2) * d_x ^ 2)) * G_u * ‖y - p‖ := by positivity
      linarith
  have hfin_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  have hS₁_ne : S₁.Nonempty := ⟨x ⟨0, hm_pos⟩, hx_mem ⟨0, hm_pos⟩⟩
  have hfr_ne : (frontier S₁).Nonempty := by
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he₀ : e₀ ≠ 0 := fun h0 ↦ by
      have : e₀ ⟨0, by omega⟩ = 0 := by rw [h0]; rfl
      simp [e₀] at this
    obtain ⟨t, -, ht, -⟩ := exists_ray_mem_frontier hS₁o hS₁b hS₁c hS₁_ne.some_mem he₀
    exact ⟨_, ht⟩
  -- Admissible affine functions and polyhedral envelope `W a`.
  let Adm : (Fin m → ℝ) → Set (EuclideanSpace ℝ (Fin n) × ℝ) := fun a ↦
    {pc | (∀ z ∈ frontier S₁, ⟪z, pc.1⟫_ℝ + pc.2 ≤ 0) ∧
          (∀ i : Fin m, ⟪x i, pc.1⟫_ℝ + pc.2 ≤ a i)}
  let W : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ := fun a y ↦
    sSup ((fun pc : EuclideanSpace ℝ (Fin n) × ℝ ↦ ⟪y, pc.1⟫_ℝ + pc.2) '' Adm a)
  have hAdm_ne : ∀ a : Fin m → ℝ, (∀ i, a i ≤ 0) → (Adm a).Nonempty := fun a ha ↦ by
    let ma := Finset.univ.inf' hfin_ne a
    have hma_le : ∀ i, ma ≤ a i := fun i ↦ Finset.inf'_le a (Finset.mem_univ i)
    have hma_np : ma ≤ 0 := (hma_le ⟨0, hm_pos⟩).trans (ha ⟨0, hm_pos⟩)
    exact ⟨(0, ma), fun z _ ↦ by simpa using hma_np, fun i ↦ by simpa using hma_le i⟩
  have hAdm_ub : ∀ a : Fin m → ℝ, ∀ pc ∈ Adm a, ∀ y ∈ closure S₁, ⟪y, pc.1⟫_ℝ + pc.2 ≤ 0 :=
    fun a pc hpc y hy ↦ by
      have haff_conv : ConvexOn ℝ (closure S₁) (fun z ↦ ⟪z, pc.1⟫_ℝ + pc.2) := by
        refine ⟨hS₁c.closure, fun u _ v _ s t _ _ hst ↦ ?_⟩
        simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
        linarith [show s * pc.2 + t * pc.2 = pc.2 by linear_combination pc.2 * hst]
      exact convexOn_le_of_frontier_le hn hS₁o hS₁c hS₁b haff_conv hpc.1 y hy
  have hAdm_bdd : ∀ a : Fin m → ℝ, ∀ y ∈ closure S₁,
      BddAbove ((fun pc : EuclideanSpace ℝ (Fin n) × ℝ ↦ ⟪y, pc.1⟫_ℝ + pc.2) '' Adm a) :=
    fun a y hy ↦ ⟨0, by rintro _ ⟨pc, hpc, rfl⟩; exact hAdm_ub a pc hpc y hy⟩
  have hW_le0 : ∀ a : Fin m → ℝ, (∀ i, a i ≤ 0) → ∀ y ∈ closure S₁, W a y ≤ 0 :=
    fun a ha y hy ↦ csSup_le ((hAdm_ne a ha).image _) (by
      rintro _ ⟨pc, hpc, rfl⟩; exact hAdm_ub a pc hpc y hy)
  have hW_le_a : ∀ a : Fin m → ℝ, (∀ i, a i ≤ 0) → ∀ i : Fin m, W a (x i) ≤ a i :=
    fun a ha i ↦ csSup_le ((hAdm_ne a ha).image _) (by
      rintro _ ⟨pc, hpc, rfl⟩; exact hpc.2 i)
  have hW_bar : ∀ a : Fin m → ℝ, (∀ i, a i ≤ 0) → ∀ M : ℝ, 0 ≤ M →
      (∀ i, -M ≤ a i) → ∀ p ∈ frontier S₁, ∀ y ∈ closure S₁,
        -(M / ((c_u / 2) * d_x ^ 2)) * G_u * ‖y - p‖ ≤ W a y :=
    fun a ha M hM hMa p hp y hy ↦ by
      set κ : ℝ := M / ((c_u / 2) * d_x ^ 2)
      have hκ_nn : 0 ≤ κ := by positivity
      set q : EuclideanSpace ℝ (Fin n) := κ • ν_fr p
      set β : ℝ := -⟪p, q⟫_ℝ
      have hpc_mem : (q, β) ∈ Adm a := by
        refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
        · have heq : ⟪z, q⟫_ℝ + β = κ * ⟪ν_fr p, z - p⟫_ℝ := by
            simp only [q, β, real_inner_smul_right, inner_sub_right]
            rw [real_inner_comm (ν_fr p) z, real_inner_comm (ν_fr p) p]; ring
          rw [heq]
          exact mul_nonpos_of_nonneg_of_nonpos hκ_nn
            ((hν_fr p hp).2 z (frontier_subset_closure hz) |>.trans
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
        · have heq : ⟪x i, q⟫_ℝ + β = κ * ⟪ν_fr p, x i - p⟫_ℝ := by
            simp only [q, β, real_inner_smul_right, inner_sub_right]
            rw [real_inner_comm (ν_fr p) (x i), real_inner_comm (ν_fr p) p]; ring
          rw [heq]
          have h1 := (hν_fr p hp).2 (x i) (subset_closure (hx_mem i))
          have h2 : d_x ^ 2 ≤ ‖x i - p‖ ^ 2 :=
            pow_le_pow_left₀ hd_x.le (hx_dist i p hp) 2
          have h3 : ⟪ν_fr p, x i - p⟫_ℝ ≤ -(c_u / 2) * d_x ^ 2 := by nlinarith
          have h4 : κ * ⟪ν_fr p, x i - p⟫_ℝ ≤ -M := by
            have hmul := mul_le_mul_of_nonneg_left h3 hκ_nn
            have hcancel : κ * (-(c_u / 2) * d_x ^ 2) = -M := by
              simp only [κ]; field_simp [hc_u.ne', hd_x.ne']
            linarith
          exact h4.trans (hMa i)
      have hle : ⟪y, q⟫_ℝ + β ≤ W a y :=
        le_csSup (hAdm_bdd a y hy) ⟨(q, β), hpc_mem, rfl⟩
      have heq : ⟪y, q⟫_ℝ + β = κ * ⟪ν_fr p, y - p⟫_ℝ := by
        simp only [q, β, real_inner_smul_right, inner_sub_right]
        rw [real_inner_comm (ν_fr p) y, real_inner_comm (ν_fr p) p]; ring
      have hcs : -(G_u * ‖y - p‖) ≤ ⟪ν_fr p, y - p⟫_ℝ := by
        have h1 : |⟪ν_fr p, y - p⟫_ℝ| ≤ ‖ν_fr p‖ * ‖y - p‖ := abs_real_inner_le_norm _ _
        have h2 : ‖ν_fr p‖ * ‖y - p‖ ≤ G_u * ‖y - p‖ :=
          mul_le_mul_of_nonneg_right (hν_fr p hp).1 (norm_nonneg _)
        linarith [(abs_le.mp (h1.trans h2)).1]
      have hmul := mul_le_mul_of_nonneg_left hcs hκ_nn
      linarith
  have hW_fr : ∀ a : Fin m → ℝ, (∀ i, a i ≤ 0) → ∀ p ∈ frontier S₁, W a p = 0 :=
    fun a ha p hp ↦ by
      let M := -(Finset.univ.inf' hfin_ne a)
      have hM : 0 ≤ M := by
        have := (Finset.inf'_le a (Finset.mem_univ ⟨0, hm_pos⟩)).trans (ha ⟨0, hm_pos⟩)
        linarith
      have hMa : ∀ i, -M ≤ a i := fun i ↦ by
        simp only [M, neg_neg]; exact Finset.inf'_le a (Finset.mem_univ i)
      have hlo := hW_bar a ha M hM hMa p hp p (frontier_subset_closure hp)
      simp only [sub_self, norm_zero, mul_zero] at hlo
      exact le_antisymm (hW_le0 a ha p (frontier_subset_closure hp)) hlo
  have hW_conv : ∀ a : Fin m → ℝ, (∀ i, a i ≤ 0) → ConvexOn ℝ (closure S₁) (W a) :=
    fun a ha ↦ by
      refine ⟨hS₁c.closure, fun u hu v hv s t hs ht hst ↦ ?_⟩
      refine csSup_le ((hAdm_ne a ha).image _) ?_
      rintro _ ⟨pc, hpc, rfl⟩
      have hlin : ⟪s • u + t • v, pc.1⟫_ℝ + pc.2 =
          s * (⟪u, pc.1⟫_ℝ + pc.2) + t * (⟪v, pc.1⟫_ℝ + pc.2) := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        linear_combination pc.2 * hst.symm
      dsimp only
      rw [hlin, smul_eq_mul, smul_eq_mul]
      have hu_le : ⟪u, pc.1⟫_ℝ + pc.2 ≤ W a u := le_csSup (hAdm_bdd a u hu) ⟨pc, hpc, rfl⟩
      have hv_le : ⟪v, pc.1⟫_ℝ + pc.2 ≤ W a v := le_csSup (hAdm_bdd a v hv) ⟨pc, hpc, rfl⟩
      exact add_le_add (mul_le_mul_of_nonneg_left hu_le hs) (mul_le_mul_of_nonneg_left hv_le ht)
  have hW_cont : ∀ a : Fin m → ℝ, (∀ i, a i ≤ 0) → ContinuousOn (W a) (closure S₁) :=
    fun a ha p hp ↦ by
      by_cases hpS : p ∈ S₁
      · exact (((hW_conv a ha).subset subset_closure hS₁c).continuousOn hS₁o |>.continuousAt
          (hS₁o.mem_nhds hpS)).continuousWithinAt
      · have hp_fr : p ∈ frontier S₁ := hS₁o.frontier_eq.symm ▸ ⟨hp, hpS⟩
        rw [ContinuousWithinAt, hW_fr a ha p hp_fr]
        let M := -(Finset.univ.inf' hfin_ne a)
        have hM : 0 ≤ M := by
          have := (Finset.inf'_le a (Finset.mem_univ ⟨0, hm_pos⟩)).trans (ha ⟨0, hm_pos⟩)
          linarith
        have hMa : ∀ i, -M ≤ a i := fun i ↦ by
          simp only [M, neg_neg]; exact Finset.inf'_le a (Finset.mem_univ i)
        have hlim_lo : Tendsto
            (fun y ↦ -(M / ((c_u / 2) * d_x ^ 2)) * G_u * ‖y - p‖) (𝓝[closure S₁] p) (𝓝 0) := by
          have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
              -(M / ((c_u / 2) * d_x ^ 2)) * G_u * ‖y - p‖) := by fun_prop
          simpa using (hc.continuousWithinAt (s := closure S₁) (x := p)).tendsto
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact hW_bar a ha M hM hMa p hp_fr y hy
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact hW_le0 a ha y hy
  have hW_mono : ∀ a b : Fin m → ℝ, (∀ i, a i ≤ 0) → (∀ i, b i ≤ 0) →
      (∀ i, a i ≤ b i) → ∀ y ∈ closure S₁, W a y ≤ W b y :=
    fun a b ha _ hab y hy ↦
      csSup_le ((hAdm_ne a ha).image _) (by
        rintro _ ⟨pc, hpc, rfl⟩
        exact le_csSup (hAdm_bdd b y hy) ⟨pc, ⟨hpc.1, fun i ↦ (hpc.2 i).trans (hab i)⟩, rfl⟩)
  have hW_lip : ∀ a b : Fin m → ℝ, (∀ i, a i ≤ 0) → (∀ i, b i ≤ 0) →
      ∀ ε : ℝ, 0 ≤ ε → (∀ i, |a i - b i| ≤ ε) →
        ∀ y ∈ closure S₁, |W a y - W b y| ≤ ε :=
    fun a b ha hb ε hε hab y hy ↦ by
      have hhalf : ∀ a₁ b₁ : Fin m → ℝ, (∀ i, a₁ i ≤ 0) →
          (∀ i, a₁ i - b₁ i ≤ ε) → W a₁ y - ε ≤ W b₁ y := fun a₁ b₁ ha₁ h1 ↦ by
        rw [sub_le_iff_le_add]
        refine csSup_le ((hAdm_ne a₁ ha₁).image _) ?_
        rintro _ ⟨pc, hpc, rfl⟩
        have hmem : (pc.1, pc.2 - ε) ∈ Adm b₁ :=
          ⟨fun z hz ↦ by linarith [hpc.1 z hz], fun i ↦ by linarith [hpc.2 i, h1 i]⟩
        have hle := le_csSup (hAdm_bdd b₁ y hy) ⟨(pc.1, pc.2 - ε), hmem, rfl⟩
        linarith
      refine abs_le.mpr ⟨?_, ?_⟩
      · have := hhalf b a hb (fun i ↦ by linarith [(abs_le.mp (hab i)).1])
        linarith
      · have := hhalf a b ha (fun i ↦ (abs_le.mp (hab i)).2)
        linarith
  -- Property 5: `MA(W a) (S₁ \ range x) = 0`.
  have hW_MA_compl : ∀ a : Fin m → ℝ, (∀ i, a i ≤ 0) →
      TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ S₁ then (W a y : EReal) else ⊤)
        (S₁ \ range x) = 0 := fun a ha ↦ by
    have hrange_closed : IsClosed (range x) := (Set.finite_range x).isClosed
    have hmeas : MeasurableSet (S₁ \ range x) :=
      hS₁o.measurableSet.diff hrange_closed.measurableSet
    rw [TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o ((hW_conv a ha).subset subset_closure hS₁c)
      Measure.AbsolutelyContinuous.rfl hmeas]
    refine measure_mono_null ?_
      (TauCeti.measure_setOf_exists_ne_mem_subdifferential_eq_zero volume
        (fun z ↦ if z ∈ S₁ then (W a z : EReal) else ⊤))
    rintro p hp
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hp ⊢
    obtain ⟨y, ⟨⟨hyS, hy_nr⟩, -⟩, hp_sub⟩ := hp
    have hp_sub_cl : ∀ z ∈ closure S₁, W a y + ⟪z - y, p⟫_ℝ ≤ W a z := fun z hz ↦ by
      obtain ⟨sz, hsz_mem, hsz_lim⟩ := mem_closure_iff_seq_limit.mp hz
      have hl : Tendsto (fun k ↦ W a y + ⟪sz k - y, p⟫_ℝ) atTop
          (𝓝 (W a y + ⟪z - y, p⟫_ℝ)) :=
        tendsto_const_nhds.add ((hsz_lim.sub tendsto_const_nhds).inner tendsto_const_nhds)
      have hr : Tendsto (fun k ↦ W a (sz k)) atTop (𝓝 (W a z)) :=
        ((hW_cont a ha).continuousWithinAt hz).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsz_lim
            (Eventually.of_forall fun k ↦ subset_closure (hsz_mem k)))
      exact le_of_tendsto_of_tendsto hl hr
        (Eventually.of_forall fun k ↦ hp_sub (sz k) (hsz_mem k))
    set A : Set (EuclideanSpace ℝ (Fin n)) := frontier S₁ ∪ range x
    have hA_sub : A ⊆ closure S₁ := union_subset frontier_subset_closure
      (range_subset_iff.mpr fun i ↦ subset_closure (hx_mem i))
    have hA_comp : IsCompact A :=
      (hS₁b.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).union
        (Set.finite_range x).isCompact
    have hA_ne : A.Nonempty := hfr_ne.mono subset_union_left
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ W a z - (W a y + ⟪z - y, p⟫_ℝ)
    have hg_cont : ContinuousOn g A :=
      ((hW_cont a ha).mono hA_sub).sub (continuousOn_const.add
        (((continuous_id.sub continuous_const).inner continuous_const).continuousOn))
    obtain ⟨z₀, hz₀_A, hz₀_min⟩ := hA_comp.exists_isMinOn hA_ne hg_cont
    set m₀ : ℝ := g z₀
    have hm₀_nn : 0 ≤ m₀ := by
      have := hp_sub_cl z₀ (hA_sub hz₀_A); simp only [m₀, g]; linarith
    have hpc_mem : (p, W a y + m₀ - ⟪y, p⟫_ℝ) ∈ Adm a := by
      refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
      · have hmin : m₀ ≤ g z := hz₀_min (Or.inl hz)
        simp only [g, inner_sub_left] at hmin
        linarith [hW_fr a ha z hz]
      · have hmin : m₀ ≤ g (x i) := hz₀_min (Or.inr ⟨i, rfl⟩)
        simp only [g, inner_sub_left] at hmin
        linarith [hW_le_a a ha i]
    have hm₀_le0 : m₀ ≤ 0 := by
      have hle := le_csSup (hAdm_bdd a y (subset_closure hyS))
        ⟨(p, W a y + m₀ - ⟪y, p⟫_ℝ), hpc_mem, rfl⟩
      linarith
    have hz₀_eq : W a z₀ = W a y + ⟪z₀ - y, p⟫_ℝ := by
      have hm₀0 : m₀ = 0 := le_antisymm hm₀_le0 hm₀_nn
      simp only [m₀, g] at hm₀0; linarith
    have hz₀_ne : z₀ ≠ y := by
      rintro rfl
      rcases hz₀_A with hfr | hrg
      · exact hfr.2 (hS₁o.interior_eq.symm ▸ hyS)
      · exact hy_nr hrg
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS₁o y hyS
    set t : ℝ := min (1 / 2) (r / (2 * (‖z₀ - y‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set y₁ : EuclideanSpace ℝ (Fin n) := (1 - t) • y + t • z₀
    have hy₁_sub : y₁ - y = t • (z₀ - y) := by
      simp only [y₁, sub_smul, one_smul, smul_sub]; abel
    have hy₁_S₁ : y₁ ∈ S₁ := hr_sub (by
      rw [mem_ball, dist_eq_norm, hy₁_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_le : t ≤ r / (2 * (‖z₀ - y‖ + 1)) := min_le_right _ _
      have h1 : t * ‖z₀ - y‖ ≤ (r / (2 * (‖z₀ - y‖ + 1))) * ‖z₀ - y‖ :=
        mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      have h2 : (r / (2 * (‖z₀ - y‖ + 1))) * ‖z₀ - y‖ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (z₀ - y)]
      exact h1.trans_lt h2)
    have hy₁_ne : y ≠ y₁ := fun heq ↦ by
      have h0 : t • (z₀ - y) = 0 := by rw [← hy₁_sub, ← heq, sub_self]
      rcases smul_eq_zero.mp h0 with ht0 | hzy0
      · exact ht_pos.ne' ht0
      · exact hz₀_ne (sub_eq_zero.mp hzy0)
    have hy₁_eq : W a y₁ = W a y + ⟪y₁ - y, p⟫_ℝ := by
      have hcv := (hW_conv a ha).2 (subset_closure hyS) (hA_sub hz₀_A)
        (show 0 ≤ 1 - t by linarith) ht_pos.le (by ring)
      rw [smul_eq_mul, smul_eq_mul, hz₀_eq] at hcv
      have hlin : (1 - t) * W a y + t * (W a y + ⟪z₀ - y, p⟫_ℝ) = W a y + ⟪y₁ - y, p⟫_ℝ := by
        rw [hy₁_sub, real_inner_smul_left]; ring
      exact le_antisymm (hcv.trans_eq hlin) (hp_sub y₁ hy₁_S₁)
    refine ⟨y, y₁, hy₁_ne, (TauCeti.mem_subdifferential_ite_iff (innerₗ _) hyS).2 hp_sub,
      (TauCeti.mem_subdifferential_ite_iff (innerₗ _) hy₁_S₁).2 fun x' hx' ↦ ?_⟩
    have hdiff : x' - y = (y₁ - y) + (x' - y₁) := by abel
    have hsum : W a y₁ + ⟪x' - y₁, p⟫_ℝ = W a y + ⟪x' - y, p⟫_ℝ := by
      rw [hy₁_eq, hdiff, inner_add_left]; ring
    change W a y₁ + ⟪x' - y₁, p⟫_ℝ ≤ W a x'
    rw [hsum]; exact hp_sub x' hx'
  -- Property 6: `0 < MA(W a) {x i} → W a (x i) = a i`.
  have hW_active : ∀ a : Fin m → ℝ, (∀ i, a i ≤ 0) → ∀ i : Fin m,
      0 < TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ S₁ then (W a y : EReal) else ⊤) {x i} → W a (x i) = a i :=
    fun a ha i hpos ↦ by
      by_contra hne
      have hlt : W a (x i) < a i := lt_of_le_of_ne (hW_le_a a ha i) hne
      have hzero : TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ S₁ then (W a y : EReal) else ⊤) {x i} = 0 := by
        rw [TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o
          ((hW_conv a ha).subset subset_closure hS₁c) Measure.AbsolutelyContinuous.rfl
          (measurableSet_singleton _)]
        refine measure_mono_null ?_
          (TauCeti.measure_setOf_exists_ne_mem_subdifferential_eq_zero volume
            (fun z ↦ if z ∈ S₁ then (W a z : EReal) else ⊤))
        rintro p hp
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hp ⊢
        obtain ⟨y, ⟨hy_eq, hyS⟩, hp_sub⟩ := hp
        rw [mem_singleton_iff] at hy_eq
        subst hy_eq
        have hp_sub_cl : ∀ z ∈ closure S₁, W a (x i) + ⟪z - x i, p⟫_ℝ ≤ W a z := fun z hz ↦ by
          obtain ⟨sz, hsz_mem, hsz_lim⟩ := mem_closure_iff_seq_limit.mp hz
          have hl : Tendsto (fun k ↦ W a (x i) + ⟪sz k - x i, p⟫_ℝ) atTop
              (𝓝 (W a (x i) + ⟪z - x i, p⟫_ℝ)) :=
            tendsto_const_nhds.add ((hsz_lim.sub tendsto_const_nhds).inner tendsto_const_nhds)
          have hr : Tendsto (fun k ↦ W a (sz k)) atTop (𝓝 (W a z)) :=
            ((hW_cont a ha).continuousWithinAt hz).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsz_lim
                (Eventually.of_forall fun k ↦ subset_closure (hsz_mem k)))
          exact le_of_tendsto_of_tendsto hl hr
            (Eventually.of_forall fun k ↦ hp_sub (sz k) (hsz_mem k))
        set Ai : Set (EuclideanSpace ℝ (Fin n)) := frontier S₁ ∪ x '' {j : Fin m | j ≠ i}
        have hAi_sub : Ai ⊆ closure S₁ := union_subset frontier_subset_closure (by
          rintro _ ⟨j, -, rfl⟩; exact subset_closure (hx_mem j))
        have hAi_comp : IsCompact Ai :=
          (hS₁b.isCompact_closure.of_isClosed_subset isClosed_frontier
            frontier_subset_closure).union ((Set.toFinite _).image x).isCompact
        have hAi_ne : Ai.Nonempty := hfr_ne.mono subset_union_left
        let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ W a z - (W a (x i) + ⟪z - x i, p⟫_ℝ)
        have hg_cont : ContinuousOn g Ai :=
          ((hW_cont a ha).mono hAi_sub).sub (continuousOn_const.add
            (((continuous_id.sub continuous_const).inner continuous_const).continuousOn))
        obtain ⟨z₀, hz₀_Ai, hz₀_min⟩ := hAi_comp.exists_isMinOn hAi_ne hg_cont
        set m₀ : ℝ := g z₀
        have hm₀_nn : 0 ≤ m₀ := by
          have := hp_sub_cl z₀ (hAi_sub hz₀_Ai); simp only [m₀, g]; linarith
        set m₁ : ℝ := min m₀ (a i - W a (x i))
        have hm₁_nn : 0 ≤ m₁ := le_min hm₀_nn (by linarith)
        have hpc_mem : (p, W a (x i) + m₁ - ⟪x i, p⟫_ℝ) ∈ Adm a := by
          refine ⟨fun z hz ↦ ?_, fun j ↦ ?_⟩
          · have hmin : m₀ ≤ g z := hz₀_min (Or.inl hz)
            have hle : m₁ ≤ m₀ := min_le_left _ _
            simp only [g, inner_sub_left] at hmin
            linarith [hW_fr a ha z hz]
          · by_cases hji : j = i
            · subst hji
              have hle : m₁ ≤ a j - W a (x j) := min_le_right _ _
              linarith
            · have hmin : m₀ ≤ g (x j) := hz₀_min (Or.inr ⟨j, hji, rfl⟩)
              have hle : m₁ ≤ m₀ := min_le_left _ _
              simp only [g, inner_sub_left] at hmin
              linarith [hW_le_a a ha j]
        have hm₁_le0 : m₁ ≤ 0 := by
          have hle := le_csSup (hAdm_bdd a (x i) (subset_closure hyS))
            ⟨(p, W a (x i) + m₁ - ⟪x i, p⟫_ℝ), hpc_mem, rfl⟩
          linarith
        have hm₁0 : m₁ = 0 := le_antisymm hm₁_le0 hm₁_nn
        have hm₀0 : m₀ = 0 := by
          rcases min_cases m₀ (a i - W a (x i)) with ⟨heq, _⟩ | ⟨heq, _⟩
          · linarith
          · linarith
        have hz₀_eq : W a z₀ = W a (x i) + ⟪z₀ - x i, p⟫_ℝ := by
          simp only [m₀, g] at hm₀0; linarith
        have hz₀_ne : z₀ ≠ x i := by
          rintro rfl
          rcases hz₀_Ai with hfr | ⟨j, hji, hxj⟩
          · exact hfr.2 (hS₁o.interior_eq.symm ▸ hyS)
          · exact hji (hx_inj hxj)
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS₁o (x i) hyS
        set t : ℝ := min (1 / 2) (r / (2 * (‖z₀ - x i‖ + 1)))
        have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
        have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        set y₁ : EuclideanSpace ℝ (Fin n) := (1 - t) • x i + t • z₀
        have hy₁_sub : y₁ - x i = t • (z₀ - x i) := by
          simp only [y₁, sub_smul, one_smul, smul_sub]; abel
        have hy₁_S₁ : y₁ ∈ S₁ := hr_sub (by
          rw [mem_ball, dist_eq_norm, hy₁_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
          have ht_le : t ≤ r / (2 * (‖z₀ - x i‖ + 1)) := min_le_right _ _
          have h1 : t * ‖z₀ - x i‖ ≤ (r / (2 * (‖z₀ - x i‖ + 1))) * ‖z₀ - x i‖ :=
            mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
          have h2 : (r / (2 * (‖z₀ - x i‖ + 1))) * ‖z₀ - x i‖ < r := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg (z₀ - x i)]
          exact h1.trans_lt h2)
        have hy₁_ne : x i ≠ y₁ := fun heq ↦ by
          have h0 : t • (z₀ - x i) = 0 := by rw [← hy₁_sub, ← heq, sub_self]
          rcases smul_eq_zero.mp h0 with ht0 | hzy0
          · exact ht_pos.ne' ht0
          · exact hz₀_ne (sub_eq_zero.mp hzy0)
        have hy₁_eq : W a y₁ = W a (x i) + ⟪y₁ - x i, p⟫_ℝ := by
          have hcv := (hW_conv a ha).2 (subset_closure hyS) (hAi_sub hz₀_Ai)
            (show 0 ≤ 1 - t by linarith) ht_pos.le (by ring)
          rw [smul_eq_mul, smul_eq_mul, hz₀_eq] at hcv
          have hlin : (1 - t) * W a (x i) + t * (W a (x i) + ⟪z₀ - x i, p⟫_ℝ) =
              W a (x i) + ⟪y₁ - x i, p⟫_ℝ := by
            rw [hy₁_sub, real_inner_smul_left]; ring
          exact le_antisymm (hcv.trans_eq hlin) (hp_sub y₁ hy₁_S₁)
        refine ⟨x i, y₁, hy₁_ne, (TauCeti.mem_subdifferential_ite_iff (innerₗ _) hyS).2 hp_sub,
          (TauCeti.mem_subdifferential_ite_iff (innerₗ _) hy₁_S₁).2 fun x' hx' ↦ ?_⟩
        have hdiff : x' - x i = (y₁ - x i) + (x' - y₁) := by abel
        have hsum : W a y₁ + ⟪x' - y₁, p⟫_ℝ = W a (x i) + ⟪x' - x i, p⟫_ℝ := by
          rw [hy₁_eq, hdiff, inner_add_left]; ring
        change W a y₁ + ⟪x' - y₁, p⟫_ℝ ≤ W a x'
        rw [hsum]; exact hp_sub x' hx'
      exact hpos.ne' hzero
  -- Define the Aleksandrov set `A_set`.
  let A_set : Set (Fin m → ℝ) :=
    {a | (∀ i, a i ≤ 0) ∧ ∀ i, ENNReal.ofReal (c i) ≤
      TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ S₁ then (W a y : EReal) else ⊤) {x i}}
  -- `A_set` is nonempty via a sum of cones.
  have hA_ne : A_set.Nonempty := by
    have hB_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    let r : Fin m → ℝ := fun i ↦
      (c i / (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal + 1) ^ ((n : ℝ)⁻¹)
    have hr_pos : ∀ i, 0 < r i := fun i ↦ Real.rpow_pos_of_pos (by
      have := hc_pos i; positivity) _
    have hball_ge : ∀ i, ENNReal.ofReal (c i) ≤
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r i)) := fun i ↦ by
      have h1 : ENNReal.ofReal (c i) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) := by
        rw [Measure.addHaar_ball volume 0 (hr_pos i).le, finrank_euclideanSpace_fin]
        have hrpow : (r i) ^ n =
            c i / (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal + 1 :=
          Real.rpow_inv_natCast_pow (by have := hc_pos i; positivity) (by omega)
        rw [hrpow]
        have hle : c i ≤ (c i / (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal + 1) *
            (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
          have : c i / (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
              (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal = c i :=
            div_mul_cancel₀ _ hB_pos.ne'
          nlinarith
        calc ENNReal.ofReal (c i)
            ≤ ENNReal.ofReal
                ((c i / (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal + 1) *
                  (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) :=
              ENNReal.ofReal_le_ofReal hle
          _ = ENNReal.ofReal (c i / (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal + 1) *
                volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
              rw [ENNReal.ofReal_mul (by have := hc_pos i; positivity),
                ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      exact h1.trans (measure_mono ball_subset_closedBall)
    set D : ℝ := diam S₁ + 1
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ i : Fin m, (r i * ‖y - x i‖ - r i * D)
    have hv_le0 : ∀ y ∈ closure S₁, v y ≤ 0 := fun y hy ↦ by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hdist : ‖y - x i‖ ≤ D := by
        have h1 : dist y (x i) ≤ diam (closure S₁) :=
          dist_le_diam_of_mem hS₁b.closure hy (subset_closure (hx_mem i))
        rw [diam_closure, dist_eq_norm] at h1
        linarith
      nlinarith [hr_pos i]
    let a₀ : Fin m → ℝ := fun i ↦ v (x i)
    have ha₀_np : ∀ i, a₀ i ≤ 0 := fun i ↦ hv_le0 (x i) (subset_closure (hx_mem i))
    -- Explicit subgradient of a single cone at any point `y`.
    classical
    let coneGrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun i y ↦
      if y = x i then 0 else (r i / ‖y - x i‖) • (y - x i)
    have hcone_sub : ∀ i y z,
        r i * ‖y - x i‖ - r i * D + ⟪z - y, coneGrad i y⟫_ℝ ≤ r i * ‖z - x i‖ - r i * D :=
      fun i y z ↦ by
        dsimp only [coneGrad]
        split_ifs with hy
        · subst hy; simp only [sub_self, norm_zero, mul_zero, inner_zero_right, add_zero]
          nlinarith [hr_pos i, norm_nonneg (z - x i)]
        · have hd : 0 < ‖y - x i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
          have h1 : ⟪z - y, (r i / ‖y - x i‖) • (y - x i)⟫_ℝ =
              (r i / ‖y - x i‖) * (⟪z - x i, y - x i⟫_ℝ - ‖y - x i‖ ^ 2) := by
            rw [real_inner_smul_right, show z - y = (z - x i) - (y - x i) by abel,
              inner_sub_left, real_inner_self_eq_norm_sq]
          have h2 : ⟪z - x i, y - x i⟫_ℝ ≤ ‖z - x i‖ * ‖y - x i‖ := real_inner_le_norm _ _
          have h3 : (r i / ‖y - x i‖) * (⟪z - x i, y - x i⟫_ℝ - ‖y - x i‖ ^ 2) ≤
              r i * ‖z - x i‖ - r i * ‖y - x i‖ := by
            have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 (‖y - x i‖ ^ 2))
              (div_nonneg (hr_pos i).le hd.le)
            have hrhs : (r i / ‖y - x i‖) * (‖z - x i‖ * ‖y - x i‖ - ‖y - x i‖ ^ 2) =
                r i * ‖z - x i‖ - r i * ‖y - x i‖ := by
              field_simp [hd.ne']
            linarith
          linarith
    have hv_le_W : ∀ y ∈ closure S₁, v y ≤ W a₀ y := fun y hy ↦ by
      set qy : EuclideanSpace ℝ (Fin n) := ∑ i : Fin m, coneGrad i y
      have hsub_all : ∀ z, v y + ⟪z - y, qy⟫_ℝ ≤ v z := fun z ↦ by
        simp only [v, qy, inner_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ hcone_sub i y z
      have hpc_mem : (qy, v y - ⟪y, qy⟫_ℝ) ∈ Adm a₀ := by
        refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
        · have h1 := (hsub_all z).trans (hv_le0 z (frontier_subset_closure hz))
          rw [inner_sub_left] at h1; linarith
        · have h1 := hsub_all (x i)
          rw [inner_sub_left] at h1; exact (by linarith : ⟪x i, qy⟫_ℝ + (v y - ⟪y, qy⟫_ℝ) ≤ a₀ i)
      have hle := le_csSup (hAdm_bdd a₀ y hy) ⟨(qy, v y - ⟪y, qy⟫_ℝ), hpc_mem, rfl⟩
      linarith
    refine ⟨a₀, ha₀_np, fun i ↦ ?_⟩
    rw [TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o
      ((hW_conv a₀ ha₀_np).subset subset_closure hS₁c) Measure.AbsolutelyContinuous.rfl
      (measurableSet_singleton _)]
    set q_rest : EuclideanSpace ℝ (Fin n) :=
      ∑ j ∈ Finset.univ.erase i, coneGrad j (x i)
    have hsub_ball : closedBall q_rest (r i) ⊆
        ⋃ y ∈ ({x i} : Set _) ∩ S₁, {p | ∀ x' ∈ S₁, W a₀ y + ⟪x' - y, p⟫_ℝ ≤ W a₀ x'} := by
      intro p hp
      have hp_norm : ‖p - q_rest‖ ≤ r i := by rwa [mem_closedBall, dist_eq_norm] at hp
      refine mem_iUnion₂.mpr ⟨x i, ⟨mem_singleton _, hx_mem i⟩, fun x' hx' ↦ ?_⟩
      have hWxi : W a₀ (x i) = v (x i) :=
        le_antisymm (hW_le_a a₀ ha₀_np i) (hv_le_W (x i) (subset_closure (hx_mem i)))
      rw [hWxi]
      refine le_trans ?_ (hv_le_W x' (subset_closure hx'))
      have hterm_i : r i * ‖x i - x i‖ - r i * D + ⟪x' - x i, p - q_rest⟫_ℝ ≤
          r i * ‖x' - x i‖ - r i * D := by
        simp only [sub_self, norm_zero, mul_zero]
        have h1 : ⟪x' - x i, p - q_rest⟫_ℝ ≤ ‖x' - x i‖ * ‖p - q_rest‖ := real_inner_le_norm _ _
        have h2 : ‖x' - x i‖ * ‖p - q_rest‖ ≤ ‖x' - x i‖ * r i :=
          mul_le_mul_of_nonneg_left hp_norm (norm_nonneg _)
        linarith
      have hsum_rest : (∑ j ∈ Finset.univ.erase i, (r j * ‖x i - x j‖ - r j * D)) +
          ⟪x' - x i, q_rest⟫_ℝ ≤
          ∑ j ∈ Finset.univ.erase i, (r j * ‖x' - x j‖ - r j * D) := by
        simp only [q_rest, inner_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hcone_sub j (x i) x'
      have hv_split : ∀ z, v z = (r i * ‖z - x i‖ - r i * D) +
          ∑ j ∈ Finset.univ.erase i, (r j * ‖z - x j‖ - r j * D) := fun z ↦ by
        simp only [v]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      rw [hv_split (x i), hv_split x']
      have hp_split : ⟪x' - x i, p⟫_ℝ = ⟪x' - x i, p - q_rest⟫_ℝ + ⟪x' - x i, q_rest⟫_ℝ := by
        rw [← inner_add_right, sub_add_cancel]
      linarith
    have hvol_eq : volume (closedBall q_rest (r i)) =
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r i)) := by
      rw [Measure.addHaar_closedBall volume q_rest (hr_pos i).le,
        Measure.addHaar_closedBall volume 0 (hr_pos i).le]
    exact (hball_ge i).trans (hvol_eq.symm.trans_le (measure_mono hsub_ball))
  -- `A_set` is closed under pairwise `max`.
  have hA_max : ∀ a b : Fin m → ℝ, a ∈ A_set → b ∈ A_set → (fun i ↦ max (a i) (b i)) ∈ A_set :=
    fun a b ha hb ↦ by
      set d : Fin m → ℝ := fun i ↦ max (a i) (b i)
      have hd_np : ∀ i, d i ≤ 0 := fun i ↦ max_le (ha.1 i) (hb.1 i)
      refine ⟨hd_np, fun i ↦ ?_⟩
      have hstep : ∀ e : Fin m → ℝ, e ∈ A_set → d i = e i → (∀ j, e j ≤ d j) →
          ENNReal.ofReal (c i) ≤ TauCeti.mongeAmpereMeasure volume
            (fun y ↦ if y ∈ S₁ then (W d y : EReal) else ⊤) {x i} := fun e he hdei hed ↦ by
        have hMA_pos : 0 < TauCeti.mongeAmpereMeasure volume
            (fun y ↦ if y ∈ S₁ then (W e y : EReal) else ⊤) {x i} :=
          lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hc_pos i)) (he.2 i)
        have hWe_eq : W e (x i) = e i := hW_active e he.1 i hMA_pos
        have hWd_eq : W d (x i) = W e (x i) := le_antisymm
          ((hW_le_a d hd_np i).trans (by rw [hdei, hWe_eq]))
          (hW_mono e d he.1 hd_np hed (x i) (subset_closure (hx_mem i)))
        refine (he.2 i).trans ?_
        rw [TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o
            ((hW_conv e he.1).subset subset_closure hS₁c) Measure.AbsolutelyContinuous.rfl
            (measurableSet_singleton _),
          TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o
            ((hW_conv d hd_np).subset subset_closure hS₁c) Measure.AbsolutelyContinuous.rfl
            (measurableSet_singleton _)]
        refine measure_mono ?_
        rintro p hp
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hp ⊢
        obtain ⟨y, ⟨hy_eq, hyS⟩, hsub⟩ := hp
        rw [mem_singleton_iff] at hy_eq
        subst hy_eq
        refine ⟨x i, ⟨mem_singleton _, hyS⟩, fun x' hx' ↦ ?_⟩
        rw [hWd_eq]
        exact (hsub x' hx').trans (hW_mono e d he.1 hd_np hed x' (subset_closure hx'))
      rcases le_total (a i) (b i) with hle | hle
      · exact hstep b hb (max_eq_right hle) (fun j ↦ le_max_right _ _)
      · exact hstep a ha (max_eq_left hle) (fun j ↦ le_max_left _ _)
  -- Finite-family max closure of `A_set`.
  have hA_sup : ∀ (s : Finset (Fin m)) (hs : s.Nonempty) (f : Fin m → Fin m → ℝ),
      (∀ i ∈ s, f i ∈ A_set) → (fun j ↦ s.sup' hs (fun i ↦ f i j)) ∈ A_set := by
    intro s hs
    refine Finset.Nonempty.cons_induction (fun i f hf ↦ ?_) (fun i t hi ht ih f hf ↦ ?_) hs
    · simpa using hf i (Finset.mem_singleton_self i)
    · have h1 : f i ∈ A_set := hf i (Finset.mem_cons_self i t)
      have h2 : (fun j ↦ t.sup' ht (fun k ↦ f k j)) ∈ A_set :=
        ih f (fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))
      have h3 := hA_max (f i) (fun j ↦ t.sup' ht (fun k ↦ f k j)) h1 h2
      have heq : (fun j ↦ (Finset.cons i t hi).sup' (Finset.cons_nonempty hi)
          (fun k ↦ f k j)) = fun j ↦ max (f i j) (t.sup' ht (fun k ↦ f k j)) := by
        ext j; exact Finset.sup'_cons ht _
      rwa [heq]
  -- Define the maximal vector `a_star`.
  let a_star : Fin m → ℝ := fun i ↦ sSup ((fun a : Fin m → ℝ ↦ a i) '' A_set)
  have hA_bdd_i : ∀ i, BddAbove ((fun a : Fin m → ℝ ↦ a i) '' A_set) := fun i ↦
    ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact ha.1 i⟩
  have ha_star_np : ∀ i, a_star i ≤ 0 := fun i ↦
    csSup_le (hA_ne.image _) (by rintro _ ⟨a, ha, rfl⟩; exact ha.1 i)
  have ha_star_mem : a_star ∈ A_set := by
    have hex_b : ∀ k : ℕ, ∀ i : Fin m, ∃ a ∈ A_set, a_star i - 1 / ((k : ℝ) + 1) < a i :=
      fun k i ↦ by
        have hlt : a_star i - 1 / ((k : ℝ) + 1) < a_star i := by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        obtain ⟨_, ⟨a, ha, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (hA_ne.image _) hlt
        exact ⟨a, ha, hgt⟩
    choose b hb_mem hb_gt using hex_b
    let B : ℕ → Fin m → ℝ := fun k j ↦ Finset.univ.sup' hfin_ne (fun i ↦ b k i j)
    have hB_mem : ∀ k, B k ∈ A_set := fun k ↦
      hA_sup Finset.univ hfin_ne (b k) (fun i _ ↦ hb_mem k i)
    have hB_dist : ∀ k j, |B k j - a_star j| ≤ 1 / ((k : ℝ) + 1) := fun k j ↦ by
      have hle : B k j ≤ a_star j := by
        refine Finset.sup'_le hfin_ne _ fun i _ ↦ ?_
        exact le_csSup (hA_bdd_i j) ⟨b k i, hb_mem k i, rfl⟩
      have hge : a_star j - 1 / ((k : ℝ) + 1) < B k j :=
        (hb_gt k j).trans_le (Finset.le_sup' (fun i ↦ b k i j) (Finset.mem_univ j))
      rw [abs_le]; constructor <;> linarith
    have hWB_tend : TendstoLocallyUniformlyOn (fun k ↦ W (B k)) (W a_star) atTop S₁ := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε y hy
      refine ⟨S₁, nhdsWithin_le_nhds (hS₁o.mem_nhds hy), ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      rw [Filter.eventually_atTop]
      refine ⟨N, fun k hk z hz ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have h1 := hW_lip (B k) a_star (hB_mem k).1 ha_star_np (1 / ((k : ℝ) + 1)) (by positivity)
        (hB_dist k) z (subset_closure hz)
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        have hk' : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
        exact one_div_le_one_div_of_le (by positivity) hk'
      linarith
    refine ⟨ha_star_np, fun i ↦ ?_⟩
    have hlimsup := TauCeti.limsup_mongeAmpereMeasure_le (μ := volume) (ν := volume)
      Measure.AbsolutelyContinuous.rfl hS₁o
      (Eventually.of_forall fun k ↦ (hW_conv (B k) (hB_mem k).1).subset subset_closure hS₁c)
      hWB_tend isCompact_singleton (singleton_subset_iff.mpr (hx_mem i))
    have hle := le_limsup_of_frequently_le
      (Frequently.of_forall (f := atTop) fun k ↦ (hB_mem k).2 i) (by isBoundedDefault)
    exact hle.trans hlimsup
  -- Prove exact equality at every `x i₀`.
  have hMA_eq_pt : ∀ i₀ : Fin m,
      TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ S₁ then (W a_star y : EReal) else ⊤) {x i₀} = ENNReal.ofReal (c i₀) := by
    intro i₀
    refine le_antisymm ?_ (ha_star_mem.2 i₀)
    by_contra hnot
    have hstrict : ENNReal.ofReal (c i₀) < TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ S₁ then (W a_star y : EReal) else ⊤) {x i₀} := lt_of_not_ge hnot
    -- First show `a_star i₀ < 0`.
    have ha_star_neg : a_star i₀ < 0 := by
      refine lt_of_le_of_ne (ha_star_np i₀) fun h0 ↦ ?_
      have hMA_pos : 0 < TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ S₁ then (W a_star y : EReal) else ⊤) {x i₀} :=
        lt_of_le_of_lt bot_le hstrict
      have hW0 : W a_star (x i₀) = 0 := by rw [hW_active a_star ha_star_np i₀ hMA_pos, h0]
      have hzero : TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ S₁ then (W a_star y : EReal) else ⊤) {x i₀} = 0 := by
        rw [TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o
          ((hW_conv a_star ha_star_np).subset subset_closure hS₁c) Measure.AbsolutelyContinuous.rfl
          (measurableSet_singleton _)]
        refine measure_mono_null (t := {(0 : EuclideanSpace ℝ (Fin n))}) ?_ (measure_singleton 0)
        rintro p hp
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hp
        obtain ⟨y, ⟨hy_eq, hyS⟩, hsub⟩ := hp
        rw [mem_singleton_iff] at hy_eq
        subst hy_eq
        rw [mem_singleton_iff]
        by_contra hp0
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS₁o (x i₀) hyS
        set z : EuclideanSpace ℝ (Fin n) := x i₀ + (r / (2 * ‖p‖)) • p
        have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
        have hzS : z ∈ S₁ := hr_sub (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          have hcancel : r / (2 * ‖p‖) * ‖p‖ = r / 2 := by field_simp [hp_pos.ne']
          rw [hcancel]; linarith)
        have h1 := hsub z hzS
        rw [hW0, zero_add, add_sub_cancel_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq] at h1
        have h2 := hW_le0 a_star ha_star_np z (subset_closure hzS)
        have hpos : 0 < r / (2 * ‖p‖) * ‖p‖ ^ 2 := by positivity
        linarith
      exact hMA_pos.ne' hzero
    -- Perturb coordinate `i₀` upward by `ε_k ↓ 0`.
    let ε : ℕ → ℝ := fun k ↦ min (-a_star i₀) (1 / ((k : ℝ) + 1))
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ lt_min (by linarith) (by positivity)
    let ak : ℕ → Fin m → ℝ := fun k ↦ Function.update a_star i₀ (a_star i₀ + ε k)
    have hak_np : ∀ k j, ak k j ≤ 0 := fun k j ↦ by
      dsimp only [ak]
      by_cases hji : j = i₀
      · subst hji; simp only [Function.update_self]
        linarith [min_le_left (-a_star j) (1 / ((k : ℝ) + 1))]
      · simp only [Function.update_of_ne hji]; exact ha_star_np j
    have hak_ge : ∀ k j, a_star j ≤ ak k j := fun k j ↦ by
      dsimp only [ak]
      by_cases hji : j = i₀
      · subst hji; simp only [Function.update_self]; linarith [hε_pos k]
      · simp only [Function.update_of_ne hji]; exact le_rfl
    have hak_dist : ∀ k j, |ak k j - a_star j| ≤ 1 / ((k : ℝ) + 1) := fun k j ↦ by
      dsimp only [ak]
      by_cases hji : j = i₀
      · subst hji; simp only [Function.update_self, add_sub_cancel_left,
          abs_of_pos (hε_pos k)]
        exact min_le_right _ _
      · simp only [Function.update_of_ne hji, sub_self, abs_zero]; positivity
    -- Isolate `x i₀` in an open ball `U ⊆ S₁` disjoint from `{x j | j ≠ i₀}`.
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hS₁o (x i₀) (hx_mem i₀)
    have hU_exists : ∃ r₀ > 0, ball (x i₀) r₀ ⊆ S₁ ∧
        ∀ j : Fin m, j ≠ i₀ → x j ∉ ball (x i₀) r₀ := by
      let S_ne : Finset (Fin m) := Finset.univ.erase i₀
      by_cases hSne : S_ne.Nonempty
      · set r₂ : ℝ := S_ne.inf' hSne (fun j ↦ dist (x j) (x i₀))
        have hr₂_pos : 0 < r₂ := by
          obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hSne (fun j ↦ dist (x j) (x i₀))
          change 0 < S_ne.inf' hSne (fun j ↦ dist (x j) (x i₀))
          rw [hjeq, dist_pos]
          exact fun heq ↦ (Finset.ne_of_mem_erase hj) (hx_inj heq)
        refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos,
          (ball_subset_ball (min_le_left _ _)).trans hr₁_sub, fun j hji hmem ↦ ?_⟩
        have hjS : j ∈ S_ne := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have h1 : r₂ ≤ dist (x j) (x i₀) := Finset.inf'_le (fun k ↦ dist (x k) (x i₀)) hjS
        have h2 : dist (x j) (x i₀) < min r₁ r₂ := mem_ball.mp hmem
        linarith [min_le_right r₁ r₂]
      · refine ⟨r₁, hr₁_pos, hr₁_sub, fun j hji _ ↦
          hSne ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩⟩
    obtain ⟨r₀, hr₀_pos, hU_sub, hU_disj⟩ := hU_exists
    set U : Set (EuclideanSpace ℝ (Fin n)) := ball (x i₀) r₀
    have hU_eq : ∀ k, TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ S₁ then (W (ak k) y : EReal) else ⊤) U =
        TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ S₁ then (W (ak k) y : EReal) else ⊤) {x i₀} := fun k ↦ by
      have hdiff_sub : U \ {x i₀} ⊆ S₁ \ range x := by
        rintro y ⟨hyU, hy_ne⟩
        refine ⟨hU_sub hyU, ?_⟩
        rintro ⟨j, rfl⟩
        by_cases hji : j = i₀
        · subst hji; exact hy_ne rfl
        · exact hU_disj j hji hyU
      have hnull : TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ S₁ then (W (ak k) y : EReal) else ⊤) (U \ {x i₀}) = 0 :=
        measure_mono_null hdiff_sub (hW_MA_compl (ak k) (hak_np k))
      have hunion : {x i₀} ∪ (U \ {x i₀}) = U :=
        union_sdiff_cancel (singleton_subset_iff.mpr (mem_ball_self hr₀_pos))
      have hdisj_pt : Disjoint ({x i₀} : Set (EuclideanSpace ℝ (Fin n))) (U \ {x i₀}) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1
      rw [← hunion, measure_union hdisj_pt
        (isOpen_ball.measurableSet.diff (measurableSet_singleton _)), hnull, add_zero]
    have hWak_tend : TendstoLocallyUniformlyOn (fun k ↦ W (ak k)) (W a_star) atTop S₁ := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro δ hδ y hy
      refine ⟨S₁, nhdsWithin_le_nhds (hS₁o.mem_nhds hy), ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      rw [Filter.eventually_atTop]
      refine ⟨N, fun k hk z hz ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have h1 := hW_lip (ak k) a_star (hak_np k) ha_star_np (1 / ((k : ℝ) + 1)) (by positivity)
        (hak_dist k) z (subset_closure hz)
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        have hk' : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
        exact one_div_le_one_div_of_le (by positivity) hk'
      linarith
    have hliminf := TauCeti.mongeAmpereMeasure_le_liminf (μ := volume) (ν := volume)
      Measure.AbsolutelyContinuous.rfl hS₁o
      (Eventually.of_forall fun k ↦ (hW_conv (ak k) (hak_np k)).subset subset_closure hS₁c)
      hWak_tend isOpen_ball hU_sub
    have hlt_liminf : ENNReal.ofReal (c i₀) < liminf (fun k ↦ TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ S₁ then (W (ak k) y : EReal) else ⊤) U) atTop :=
      lt_of_lt_of_le hstrict ((measure_mono (singleton_subset_iff.mpr
        (mem_ball_self hr₀_pos))).trans hliminf)
    have hfreq := Filter.eventually_lt_of_lt_liminf hlt_liminf (by isBoundedDefault)
    obtain ⟨k, hk⟩ := hfreq.exists
    rw [hU_eq k] at hk
    have hak_mem : ak k ∈ A_set := by
      refine ⟨hak_np k, fun j ↦ ?_⟩
      by_cases hji : j = i₀
      · subst hji; exact hk.le
      · have hMA_pos : 0 < TauCeti.mongeAmpereMeasure volume
            (fun y ↦ if y ∈ S₁ then (W a_star y : EReal) else ⊤) {x j} :=
          lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hc_pos j)) (ha_star_mem.2 j)
        have hWas_eq : W a_star (x j) = a_star j := hW_active a_star ha_star_np j hMA_pos
        have hWak_eq : W (ak k) (x j) = W a_star (x j) := le_antisymm
          ((hW_le_a (ak k) (hak_np k) j).trans (by
            simp only [ak, Function.update_of_ne hji, hWas_eq]; exact le_rfl))
          (hW_mono a_star (ak k) ha_star_np (hak_np k) (hak_ge k) (x j)
            (subset_closure (hx_mem j)))
        refine (ha_star_mem.2 j).trans ?_
        rw [TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o
            ((hW_conv a_star ha_star_np).subset subset_closure hS₁c)
            Measure.AbsolutelyContinuous.rfl (measurableSet_singleton _),
          TauCeti.mongeAmpereMeasure_ite_apply volume hS₁o
            ((hW_conv (ak k) (hak_np k)).subset subset_closure hS₁c)
            Measure.AbsolutelyContinuous.rfl (measurableSet_singleton _)]
        refine measure_mono ?_
        rintro p hp
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hp ⊢
        obtain ⟨y, ⟨hy_eq, hyS⟩, hsub⟩ := hp
        rw [mem_singleton_iff] at hy_eq
        subst hy_eq
        refine ⟨x j, ⟨mem_singleton _, hyS⟩, fun x' hx' ↦ ?_⟩
        rw [hWak_eq]
        exact (hsub x' hx').trans
          (hW_mono a_star (ak k) ha_star_np (hak_np k) (hak_ge k) x' (subset_closure hx'))
    have hle_sup : ak k i₀ ≤ a_star i₀ := le_csSup (hA_bdd_i i₀) ⟨ak k, hak_mem, rfl⟩
    simp only [ak, Function.update_self] at hle_sup
    linarith [hε_pos k]
  -- Assemble the full measure equality.
  refine ⟨W a_star, hW_conv a_star ha_star_np, hW_cont a_star ha_star_np,
    hW_fr a_star ha_star_np, hW_le0 a_star ha_star_np, ?_, ?_⟩
  · refine Measure.ext fun s hs ↦ ?_
    set μh := TauCeti.mongeAmpereMeasure volume
      (fun y ↦ if y ∈ S₁ then (W a_star y : EReal) else ⊤)
    have hcompl_zero : μh (s \ range x) = 0 := by
      have hsub : s \ range x ⊆ S₁ᶜ ∪ (S₁ \ range x) := fun y hy ↦ by
        by_cases hyS : y ∈ S₁
        · exact Or.inr ⟨hyS, hy.2⟩
        · exact Or.inl hyS
      refine measure_mono_null hsub ?_
      have h1 := measure_union_le (μ := μh) S₁ᶜ (S₁ \ range x)
      rw [mongeAmpereMeasure_ite_compl hS₁o
          ((hW_conv a_star ha_star_np).subset subset_closure hS₁c),
        hW_MA_compl a_star ha_star_np, add_zero] at h1
      exact le_antisymm h1 bot_le
    have hμ_inter : μh s = μh (s ∩ range x) := by
      rw [← measure_inter_add_sdiff s (Set.finite_range x).isClosed.measurableSet,
        hcompl_zero, add_zero]
    classical
    let I : Finset (Fin m) := Finset.univ.filter fun i ↦ x i ∈ s
    have hset_eq : s ∩ range x = ⋃ i ∈ I, ({x i} : Set _) := by
      ext y
      simp only [mem_inter_iff, mem_range, mem_iUnion, mem_singleton_iff, I, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hys, i, rfl⟩; exact ⟨i, hys, rfl⟩
      · rintro ⟨i, hxi, rfl⟩; exact ⟨hxi, i, rfl⟩
    have hdisj : PairwiseDisjoint (I : Set (Fin m)) (fun i ↦ ({x i} : Set _)) :=
      fun i _ j _ hij ↦ disjoint_singleton.mpr (fun heq ↦ hij (hx_inj heq))
    rw [hμ_inter, hset_eq, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
    simp only [sum_apply, smul_apply, Measure.dirac_apply' _ hs,
      smul_eq_mul, indicator, Pi.one_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ hMA_eq_pt i
  · intro M hM hlb p hp y hy
    refine hW_bar a_star ha_star_np M hM (fun i ↦ ?_) p hp y hy
    have hMA_pos : 0 < TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ S₁ then (W a_star y : EReal) else ⊤) {x i} :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hc_pos i)) (ha_star_mem.2 i)
    rw [← hW_active a_star ha_star_np i hMA_pos]
    exact hlb (x i) (subset_closure (hx_mem i))


end TauCeti.PDE
