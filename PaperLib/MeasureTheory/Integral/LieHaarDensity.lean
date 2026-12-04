module

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Basic.Logic.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UrysohnsLemma

/-!
# Local Haar Measure Chart Density on Smooth Real Lie Groups

This module provides Euclidean scaling change of variables for extended nonnegative Lebesgue
integrals and constructs local smooth coordinate charts with continuous positive Jacobian density
at the identity on finite-dimensional smooth real Lie groups under standard Lean axioms.

## Main declarations

- `MeasureTheory.lintegral_comp_smul_euclidean`: scaling change-of-variables formula
  `∫⁻ u, f (s • u) ∂volume = ENNReal.ofReal (s⁻¹ ^ d) * ∫⁻ y, f y ∂volume` on
  `EuclideanSpace ℝ (Fin d)`.
- `MeasureTheory.exists_local_haar_chart_density`: around the identity of any $d$-dimensional
  second-countable Hausdorff smooth real Lie group $G$ inside an open neighborhood $W \ni 1$,
  constructs an open neighborhood $W_3 \subseteq W$, mutually inverse measurable charts
  $\Phi : B(0, r_3) \to W_3$ and $\Psi : W_3 \to B(0, r_3)$ with $\Phi(0) = 1$, $\Psi(1) = 0$,
  and a Jacobian density $J : \mathbb{R}^d \to \mathbb{R}$ satisfying $J \ge 0$ on $B(0, r_3)$,
  $J(0) > 0$, continuity of $J$ at $0$, the local left Haar integration identity
  $\int_G g\,d\mu = \int_{B(0, r_3)} g(\Phi(u)) J(u)\,du$, and the infinitesimal tangent-space
  limit $(k + 1)\,\Psi(\Phi((k + 1)^{-1} y)^{-1} \Phi((k + 1)^{-1} z)) \to z - y$.
-/

public section

open Filter Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal Topology

universe u

namespace MeasureTheory

private lemma exists_bump_of_compact_subset_open {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : X → ℝ, Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∀ x ∈ K, f x = 1 := by
  obtain ⟨L, hL_comp, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨g, hg0, hg1, hgI⟩ := exists_continuous_zero_one_of_isCompact hK
    isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hKL)
  refine ⟨fun x ↦ 1 - g x, continuous_const.sub g.continuous, ?_, ?_,
    fun x ↦ ⟨sub_nonneg.mpr (hgI x).2, sub_le_self _ (hgI x).1⟩,
    fun x hx ↦ by simp [hg0 hx]⟩
  · refine HasCompactSupport.of_support_subset_isCompact hL_comp fun x hx ↦ interior_subset ?_
    by_contra hx'
    exact hx (by simp [hg1 hx'])
  · refine (closure_minimal (fun x hx ↦ interior_subset ?_) hL_comp.isClosed).trans hLU
    by_contra hx'
    exact hx (by simp [hg1 hx'])

private lemma measurable_ite_of_isOpen_continuousOn {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set X} [DecidablePred (· ∈ s)] (hs : IsOpen s) {f : X → Y} (hf : ContinuousOn f s)
    (y₀ : Y) : Measurable (fun x ↦ if x ∈ s then f x else y₀) := by
  rw [BorelSpace.measurable_eq (α := Y)]
  refine measurable_generateFrom fun U hU ↦ ?_
  by_cases hy₀ : y₀ ∈ U
  · have heq : (fun x ↦ if x ∈ s then f x else y₀) ⁻¹' U = (s ∩ f ⁻¹' U) ∪ sᶜ := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx, hy₀]
    rw [heq]
    exact (hf.isOpen_inter_preimage hs hU).measurableSet.union hs.measurableSet.compl
  · have heq : (fun x ↦ if x ∈ s then f x else y₀) ⁻¹' U = s ∩ f ⁻¹' U := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx, hy₀]
    rw [heq]
    exact (hf.isOpen_inter_preimage hs hU).measurableSet

/-- Scaling change of variables for extended nonnegative Lebesgue integrals on
`EuclideanSpace ℝ (Fin d)`: pulling back along $u \mapsto s \cdot u$ ($s > 0$) introduces the
Jacobian factor $s^{-d}$. -/
theorem lintegral_comp_smul_euclidean {d : ℕ} {s : ℝ} (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ u, f (s • u) ∂volume = ENNReal.ofReal (s⁻¹ ^ d) * ∫⁻ y, f y ∂volume := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have himg : (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) '' Set.univ =
      Set.univ :=
    Set.eq_univ_of_forall fun y ↦
      ⟨s⁻¹ • y, trivial, by simp [L, smul_smul, inv_mul_cancel₀ hs.ne']⟩
  have hinj : InjOn (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) Set.univ :=
    fun u₁ _ u₂ _ h ↦ by
      simpa [L, smul_smul, inv_mul_cancel₀ hs.ne'] using congrArg (s⁻¹ • ·) h
  have hdet : L.det = s ^ d := by
    change LinearMap.det (s • LinearMap.id) = s ^ d
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
    MeasurableSet.univ (f := L) (f' := fun _ ↦ L)
    (fun _ _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hinj f
  rw [himg, setLIntegral_univ, setLIntegral_univ] at hjac
  simp_rw [hdet, abs_of_pos (pow_pos hs d)] at hjac
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hjac
  change ∫⁻ y, f y ∂volume = ENNReal.ofReal (s ^ d) * ∫⁻ u, f (s • u) ∂volume at hjac
  rw [hjac, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hs.le) d),
    ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow, ENNReal.ofReal_one, one_mul]

private lemma tendsto_slope_chartInv_mul
    {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : TopologicalGroup.HasSmoothRealLieStructure d G cs)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {Φ : EuclideanSpace ℝ (Fin d) → G} {Ψ : G → EuclideanSpace ℝ (Fin d)}
    (hΦ0 : Φ 0 = 1) (hΨ1 : Ψ 1 = 0)
    (h1_src : (1 : G) ∈ (cs.chartAt (1 : G)).source)
    (hΦ_inv : ∀ u ∈ Metric.ball 0 r₀, Ψ (Φ u) = u)
    (hΦ_mdiff : ∀ {u}, u ∈ Metric.ball 0 r₀ →
      (let _ := cs; ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞ Φ u))
    (hΨ_mdiff : ∀ {z}, z ∈ (cs.chartAt (1 : G)).source →
      (let _ := cs; ContMDiffAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Ψ z)) :
    ∀ y z : EuclideanSpace ℝ (Fin d),
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) •
        Ψ ((Φ (((k : ℝ) + 1)⁻¹ • y))⁻¹ * Φ (((k : ℝ) + 1)⁻¹ • z)))
        atTop (𝓝 (z - y)) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G := cs
  have hLie : LieGroup (𝓡 d) ∞ G := (TopologicalGroup.hasSmoothRealLieStructure_iff d G cs).mp hG
  have _ : IsManifold (𝓡 d) ∞ G := hLie.toIsManifold
  let Γ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ Ψ ((Φ q.1)⁻¹ * Φ q.2)
  have hΓ_diff0 : DifferentiableAt ℝ Γ (0, 0) := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (Φ q.1)⁻¹ * Φ q.2)
        (0, 0) :=
      (((hΦ_mdiff (Metric.mem_ball_self hr₀)).comp (0, 0)
        contDiff_fst.contMDiff.contMDiffAt).inv).mul
        ((hΦ_mdiff (Metric.mem_ball_self hr₀)).comp (0, 0)
          contDiff_snd.contMDiff.contMDiffAt)
    have h0_src : ((Φ 0)⁻¹ * Φ 0) ∈ (cs.chartAt (1 : G)).source := by
      simp [hΦ0, h1_src]
    have hmd : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Γ (0, 0) :=
      (hΨ_mdiff h0_src).comp (0, 0) h1
    exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
  have hd_line : ∀ a b : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun t : ℝ ↦ Γ (t • a, t • b)) (fderiv ℝ Γ (0, 0) (a, b)) 0 := by
    intro a b
    have hfd_p : HasFDerivAt (fun t : ℝ ↦ (t • a, t • b))
        (((ContinuousLinearMap.id ℝ ℝ).smulRight a).prod
          ((ContinuousLinearMap.id ℝ ℝ).smulRight b)) 0 :=
      ((hasFDerivAt_id 0).smul_const a).prodMk ((hasFDerivAt_id 0).smul_const b)
    have hd_at : HasFDerivAt Γ (fderiv ℝ Γ (0, 0)) ((0 : ℝ) • a, (0 : ℝ) • b) := by
      simpa using hΓ_diff0.hasFDerivAt
    convert (hd_at.comp (0 : ℝ) hfd_p).hasDerivAt using 1 <;> first | rfl | simp
  have hΓ_fderiv : ∀ y z, fderiv ℝ Γ (0, 0) (y, z) = z - y := by
    have hd_snd : ∀ w : EuclideanSpace ℝ (Fin d), fderiv ℝ Γ (0, 0) (0, w) = w := by
      intro w
      have h1 := hd_line 0 w
      have hev : (fun t : ℝ ↦ Γ (t • (0 : EuclideanSpace ℝ (Fin d)), t • w)) =ᶠ[𝓝 0]
          fun t : ℝ ↦ t • w := by
        have hmem : {t : ℝ | t • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀} ∈
            𝓝 (0 : ℝ) :=
          ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ w))
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
        refine Filter.eventuallyEq_of_mem hmem fun t ht ↦ ?_
        dsimp [Γ]
        rw [smul_zero, hΦ0, inv_one, one_mul, hΦ_inv _ ht]
      exact h1.unique (hev.hasDerivAt_iff.mpr
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w))
    have hd_diag : ∀ y : EuclideanSpace ℝ (Fin d), fderiv ℝ Γ (0, 0) (y, y) = 0 := by
      intro y
      have h1 := hd_line y y
      have hev : (fun t : ℝ ↦ Γ (t • y, t • y)) =ᶠ[𝓝 0] fun _ : ℝ ↦ 0 := by
        refine Filter.Eventually.of_forall fun t ↦ ?_
        dsimp [Γ]
        rw [inv_mul_cancel, hΨ1]
      exact h1.unique (hev.hasDerivAt_iff.mpr (hasDerivAt_const (0 : ℝ) 0))
    intro y z
    have hdecomp : (y, z) = (y, y) + ((0 : EuclideanSpace ℝ (Fin d)), z - y) := by ext <;> simp
    have hsub_z : ((0 : EuclideanSpace ℝ (Fin d)), z - y) =
        ((0 : EuclideanSpace ℝ (Fin d)), z) - ((0 : EuclideanSpace ℝ (Fin d)), y) := by
      ext <;> simp
    rw [hdecomp, map_add, hd_diag y, zero_add, hsub_z, map_sub, hd_snd z, hd_snd y]
  intro y z
  have hda : HasDerivAt (fun t : ℝ ↦ Γ (t • y, t • z)) (z - y) 0 := by
    have h1 := hd_line y z
    rwa [hΓ_fderiv y z] at h1
  have htk : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      .of_forall fun k ↦ inv_ne_zero (by positivity)⟩
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp hda).comp htk).congr fun k ↦ ?_
  dsimp [Function.comp, Γ]
  rw [zero_add, inv_inv, zero_smul, zero_smul, hΦ0, inv_one, mul_one, hΨ1, sub_zero]

private lemma setLIntegral_chartMul_eq_jacobian
    {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {r₀ r₁ r₂ r₃ r₃₄ : ℝ}
    (hr₃_lt_r₃₄ : r₃ < r₃₄) (hr₃₄_lt_r₂ : r₃₄ < r₂)
    (hr₂_lt_r₁ : r₂ < r₁) (hr₁_lt_r₀ : r₁ < r₀)
    {Φ : EuclideanSpace ℝ (Fin d) → G} {Ψ : G → EuclideanSpace ℝ (Fin d)}
    {W_r : ℝ → Set G} (hW_r_o : ∀ r, IsOpen (W_r r))
    {M : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hM_cd : ContDiffOn ℝ ∞ M (Metric.ball 0 r₁ ×ˢ Metric.ball 0 r₁))
    (hD₁_eq : ∀ q, D₁ q = (fderiv ℝ M q).comp (ContinuousLinearMap.inl ℝ _ _))
    (hM_eq : ∀ u w, M (u, w) = Ψ (Φ u * (Φ w)⁻¹))
    (hΦ_co : ContinuousOn Φ (Metric.ball 0 r₀))
    (hΦ_inv : ∀ {r}, r ≤ r₀ → ∀ u ∈ Metric.ball 0 r, Φ u ∈ W_r r ∧ Ψ (Φ u) = u)
    (hΨ_inv : ∀ {r}, r ≤ r₀ → ∀ z ∈ W_r r, Ψ z ∈ Metric.ball 0 r ∧ Φ (Ψ z) = z)
    (hM_r₂ : ∀ u ∈ Metric.ball 0 r₃₄, ∀ w ∈ Metric.ball 0 r₃₄, Φ u * (Φ w)⁻¹ ∈ W_r r₂)
    {ρ : G → ℝ} (hρ_ts : tsupport ρ ⊆ W_r r₃₄) (hρ_nn : ∀ y, 0 ≤ ρ y)
    {h : G → ℝ≥0∞} (hh_supp : ∀ z, z ∉ W_r r₃ → h z = 0) (y : G) :
    ENNReal.ofReal (ρ y) * (∫⁻ v in Metric.ball 0 r₂, h (Φ v * y) ∂volume) =
      ∫⁻ u in Metric.ball 0 r₃,
        h (Φ u) * ENNReal.ofReal (ρ y * |(D₁ (u, Ψ y)).det|) ∂volume := by
  classical
  have hr₃_lt_r₂ : r₃ < r₂ := hr₃_lt_r₃₄.trans hr₃₄_lt_r₂
  have hr₂_lt_r₀ : r₂ < r₀ := hr₂_lt_r₁.trans hr₁_lt_r₀
  have hr₃_lt_r₀ : r₃ < r₀ := hr₃_lt_r₂.trans hr₂_lt_r₀
  by_cases hy : y ∈ tsupport ρ
  · obtain ⟨hw_r₃₄, hΦΨy⟩ := hΨ_inv (hr₃₄_lt_r₂.trans hr₂_lt_r₀).le y (hρ_ts hy)
    let θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ M (u, Ψ y)
    have hθ_apply : ∀ u ∈ Metric.ball 0 r₃, θ u ∈ Metric.ball 0 r₂ ∧ Φ (θ u) * y = Φ u := by
      intro u hu
      have hm : Φ u * (Φ (Ψ y))⁻¹ ∈ W_r r₂ :=
        hM_r₂ u (Metric.ball_subset_ball hr₃_lt_r₃₄.le hu) (Ψ y) hw_r₃₄
      obtain ⟨h1, h2⟩ := hΨ_inv hr₂_lt_r₀.le _ hm
      exact ⟨by dsimp [θ]; rw [hM_eq]; exact h1,
        by dsimp [θ]; rw [hM_eq, h2, hΦΨy, inv_mul_cancel_right]⟩
    have hθ_img : θ '' Metric.ball 0 r₃ = Metric.ball 0 r₂ ∩ (fun v ↦ Φ v * y) ⁻¹' W_r r₃ := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(hθ_apply u hu).1, by
          change Φ (θ u) * y ∈ W_r r₃
          rw [(hθ_apply u hu).2]
          exact (hΦ_inv hr₃_lt_r₀.le u hu).1⟩
      · rintro ⟨hv₂, hvW⟩
        obtain ⟨hu₃, hΦu⟩ := hΨ_inv hr₃_lt_r₀.le _ hvW
        refine ⟨Ψ (Φ v * y), hu₃, ?_⟩
        dsimp [θ]
        rw [hM_eq, hΦu, hΦΨy, mul_inv_cancel_right]
        exact (hΦ_inv hr₂_lt_r₀.le v hv₂).2
    have hθ_img_o : IsOpen (θ '' Metric.ball 0 r₃) := by
      rw [hθ_img]
      exact ((hΦ_co.mono (Metric.ball_subset_ball hr₂_lt_r₀.le)).mul
        continuousOn_const).isOpen_inter_preimage Metric.isOpen_ball (hW_r_o r₃)
    have hinj : InjOn θ (Metric.ball 0 r₃) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      have hΦ_eq : Φ u₁ = Φ u₂ := by
        rw [← (hθ_apply u₁ hu₁).2, ← (hθ_apply u₂ hu₂).2, heq]
      rw [← (hΦ_inv hr₃_lt_r₀.le u₁ hu₁).2, ← (hΦ_inv hr₃_lt_r₀.le u₂ hu₂).2, hΦ_eq]
    have hfderiv_θ : ∀ u ∈ Metric.ball 0 r₃,
        HasFDerivWithinAt θ (D₁ (u, Ψ y)) (Metric.ball 0 r₃) u := by
      intro u hu
      have hu_r₁ : u ∈ Metric.ball 0 r₁ :=
        Metric.ball_subset_ball (hr₃_lt_r₂.trans hr₂_lt_r₁).le hu
      have hw_r₁ : Ψ y ∈ Metric.ball 0 r₁ :=
        Metric.ball_subset_ball (hr₃₄_lt_r₂.trans hr₂_lt_r₁).le hw_r₃₄
      have hnhds : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁ ×ˢ
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁ ∈ 𝓝 (u, Ψ y) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Metric.isOpen_ball.mem_nhds hu_r₁)
          (Metric.isOpen_ball.mem_nhds hw_r₁)
      have hdM : HasFDerivAt M (fderiv ℝ M (u, Ψ y)) (u, Ψ y) :=
        ((hM_cd.contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
      have hdθ : HasFDerivAt θ (D₁ (u, Ψ y)) u := by
        rw [hD₁_eq]
        exact hdM.comp u (hasFDerivAt_prodMk_left u (Ψ y))
      exact hdθ.hasFDerivWithinAt
    have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
      Metric.isOpen_ball.measurableSet hfderiv_θ hinj (fun v ↦ h (Φ v * y))
    have hball_eq : ∫⁻ v in Metric.ball 0 r₂, h (Φ v * y) ∂volume =
        ∫⁻ v in θ '' Metric.ball 0 r₃, h (Φ v * y) ∂volume := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
        ← lintegral_indicator hθ_img_o.measurableSet]
      refine lintegral_congr fun v ↦ ?_
      by_cases hvθ : v ∈ θ '' Metric.ball 0 r₃
      · have hv₂ : v ∈ Metric.ball 0 r₂ := (hθ_img ▸ hvθ).1
        rw [Set.indicator_of_mem hv₂, Set.indicator_of_mem hvθ]
      · rw [Set.indicator_of_notMem hvθ]
        by_cases hv₂ : v ∈ Metric.ball 0 r₂
        · have hnW : Φ v * y ∉ W_r r₃ := fun hmem ↦ hvθ (hθ_img.symm ▸ ⟨hv₂, hmem⟩)
          rw [Set.indicator_of_mem hv₂, hh_supp _ hnW]
        · rw [Set.indicator_of_notMem hv₂]
    rw [hball_eq, hjac, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu ↦ ?_
    rw [(hθ_apply u hu).2, ENNReal.ofReal_mul (hρ_nn y)]
    ac_rfl
  · simp [image_eq_zero_of_notMem_tsupport hy]

private lemma lintegral_mul_chartDensity_eq
    {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {r₀ r₁ r₂ r₃ r₃₄ : ℝ}
    (hr₃_lt_r₃₄ : r₃ < r₃₄) (hr₃₄_lt_r₂ : r₃₄ < r₂)
    (hr₂_lt_r₁ : r₂ < r₁) (hr₁_lt_r₀ : r₁ < r₀)
    {Φ : EuclideanSpace ℝ (Fin d) → G} {Ψ : G → EuclideanSpace ℝ (Fin d)}
    {W_r : ℝ → Set G} (hW_r_o : ∀ r, IsOpen (W_r r))
    {M : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hM_cd : ContDiffOn ℝ ∞ M (Metric.ball 0 r₁ ×ˢ Metric.ball 0 r₁))
    (hD₁_eq : ∀ q, D₁ q = (fderiv ℝ M q).comp (ContinuousLinearMap.inl ℝ _ _))
    (hD₁_m : Measurable (fun q ↦ |(D₁ q).det|))
    (hM_eq : ∀ u w, M (u, w) = Ψ (Φ u * (Φ w)⁻¹))
    (hΦ_co : ContinuousOn Φ (Metric.ball 0 r₀))
    (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    (hΦ_inv : ∀ {r}, r ≤ r₀ → ∀ u ∈ Metric.ball 0 r, Φ u ∈ W_r r ∧ Ψ (Φ u) = u)
    (hΨ_inv : ∀ {r}, r ≤ r₀ → ∀ z ∈ W_r r, Ψ z ∈ Metric.ball 0 r ∧ Φ (Ψ z) = z)
    (hM_r₂ : ∀ u ∈ Metric.ball 0 r₃₄, ∀ w ∈ Metric.ball 0 r₃₄, Φ u * (Φ w)⁻¹ ∈ W_r r₂)
    {ρ : G → ℝ} (hρ_c : Continuous ρ) (hρ_s : HasCompactSupport ρ)
    (hρ_ts : tsupport ρ ⊆ W_r r₃₄) (hρ_I : ∀ y, 0 ≤ ρ y ∧ ρ y ≤ 1)
    {C_det : ℝ}
    (hb_dom : ∀ u ∈ Metric.ball 0 r₂, ∀ y, ‖ρ y * |(D₁ (u, Ψ y)).det|‖ ≤ ρ y * C_det)
    {a : G → ℝ} (ha_eq : ∀ z, a z = ∫ v in Metric.ball 0 r₂, ρ ((Φ v)⁻¹ * z) ∂volume)
    {b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb_eq : ∀ u, b u = ∫ y, ρ y * |(D₁ (u, Ψ y)).det| ∂μ)
    {h : G → ℝ≥0∞} (hh_m : Measurable h) (hh_supp : ∀ z, z ∉ W_r r₃ → h z = 0) :
    ∫⁻ z, h z * ENNReal.ofReal (a z) ∂μ =
      ∫⁻ u in Metric.ball 0 r₃, h (Φ u) * ENNReal.ofReal (b u) ∂volume := by
  have ha_lint : ∀ z, ENNReal.ofReal (a z) =
      ∫⁻ v in Metric.ball 0 r₂, ENNReal.ofReal (ρ ((Φ v)⁻¹ * z)) ∂volume := fun z ↦ by
    rw [ha_eq z]
    exact ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
        (hρ_c.measurable.comp ((hΦ_m.inv).mul measurable_const)).aestronglyMeasurable
        (.of_forall fun v ↦ by rw [Real.norm_of_nonneg (hρ_I _).1]; exact (hρ_I _).2))
      (.of_forall fun _ ↦ (hρ_I _).1)
  have hstep1 : (∫⁻ z, h z * ENNReal.ofReal (a z) ∂μ) =
      ∫⁻ v in Metric.ball 0 r₂, (∫⁻ y, h (Φ v * y) * ENNReal.ofReal (ρ y) ∂μ) ∂volume := by
    simp_rw [ha_lint]
    have hpull : ∀ z, h z * (∫⁻ v in Metric.ball 0 r₂, ENNReal.ofReal (ρ ((Φ v)⁻¹ * z)) ∂volume) =
        ∫⁻ v in Metric.ball 0 r₂, h z * ENNReal.ofReal (ρ ((Φ v)⁻¹ * z)) ∂volume := fun z ↦
      (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
        (hρ_c.measurable.comp ((hΦ_m.inv).mul measurable_const)))).symm
    simp_rw [hpull]
    rw [lintegral_lintegral_swap
      (((hh_m.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp
        (hρ_c.measurable.comp ((hΦ_m.comp measurable_snd).inv.mul measurable_fst))))
        |>.aemeasurable)]
    refine lintegral_congr fun v ↦ ?_
    rw [← lintegral_mul_left_eq_self (fun z ↦ h z * ENNReal.ofReal (ρ ((Φ v)⁻¹ * z))) (Φ v)]
    simp only [inv_mul_cancel_left]
  have hstep2 : (∫⁻ v in Metric.ball 0 r₂, (∫⁻ y, h (Φ v * y) * ENNReal.ofReal (ρ y) ∂μ)
      ∂volume) = ∫⁻ y, ENNReal.ofReal (ρ y) * (∫⁻ v in Metric.ball 0 r₂, h (Φ v * y) ∂volume)
      ∂μ := by
    rw [lintegral_lintegral_swap
      (((hh_m.comp ((hΦ_m.comp measurable_fst).mul measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp (hρ_c.measurable.comp measurable_snd))).aemeasurable)]
    refine lintegral_congr fun y ↦ ?_
    simp_rw [mul_comm (h _) (ENNReal.ofReal (ρ y))]
    exact lintegral_const_mul _ (hh_m.comp (hΦ_m.mul measurable_const))
  have hstep3 := fun y ↦ setLIntegral_chartMul_eq_jacobian hr₃_lt_r₃₄ hr₃₄_lt_r₂ hr₂_lt_r₁
    hr₁_lt_r₀ hW_r_o hM_cd hD₁_eq hM_eq hΦ_co hΦ_inv hΨ_inv hM_r₂ hρ_ts
    (fun x ↦ (hρ_I x).1) hh_supp y
  rw [hstep1, hstep2]
  simp_rw [hstep3]
  have hm_prod : AEMeasurable (Function.uncurry fun (y : G) (u : EuclideanSpace ℝ (Fin d)) ↦
      h (Φ u) * ENNReal.ofReal (ρ y * |(D₁ (u, Ψ y)).det|))
      (μ.prod (volume.restrict (Metric.ball 0 r₃))) :=
    ((hh_m.comp (hΦ_m.comp measurable_snd)).mul (ENNReal.measurable_ofReal.comp
      ((hρ_c.measurable.comp measurable_fst).mul
        (hD₁_m.comp (measurable_snd.prodMk (hΨ_m.comp measurable_fst)))))).aemeasurable
  rw [lintegral_lintegral_swap hm_prod]
  refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu ↦ ?_
  have hb_m : Measurable (fun y ↦ ρ y * |(D₁ (u, Ψ y)).det|) :=
    hρ_c.measurable.mul (hD₁_m.comp (measurable_const.prodMk hΨ_m))
  have hb_em : Measurable (fun y ↦ ENNReal.ofReal (ρ y * |(D₁ (u, Ψ y)).det|)) :=
    ENNReal.measurable_ofReal.comp hb_m
  rw [lintegral_const_mul _ hb_em, hb_eq u]
  congr 1
  have hint : Integrable (fun y ↦ ρ y * |(D₁ (u, Ψ y)).det|) μ :=
    ((hρ_c.integrable_of_hasCompactSupport hρ_s).mul_const C_det).mono' hb_m.aestronglyMeasurable
      (.of_forall fun y ↦
        hb_dom u (Metric.ball_subset_ball (hr₃_lt_r₃₄.trans hr₃₄_lt_r₂).le hu) y)
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun y ↦ mul_nonneg (hρ_I y).1 (abs_nonneg _))).symm

private lemma exists_smooth_chart_around_one
    {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : TopologicalGroup.HasSmoothRealLieStructure d G cs)
    [MeasurableSpace G] [BorelSpace G] {W : Set G} (hW_open : IsOpen W) (h1W : (1 : G) ∈ W) :
    ∃ (r₀ : ℝ) (W_r : ℝ → Set G) (Φ : EuclideanSpace ℝ (Fin d) → G)
      (Ψ : G → EuclideanSpace ℝ (Fin d)),
      0 < r₀ ∧ (∀ r, IsOpen (W_r r)) ∧ (∀ {r s}, r ≤ s → W_r r ⊆ W_r s) ∧
      (∀ {r}, 0 < r → (1 : G) ∈ W_r r) ∧ Measurable Φ ∧ Measurable Ψ ∧
      Φ 0 = 1 ∧ Ψ 1 = 0 ∧
      ContinuousOn Φ (Metric.ball 0 r₀) ∧ ContinuousOn Ψ (W_r r₀) ∧
      (∀ {r}, r ≤ r₀ → ∀ u ∈ Metric.ball 0 r, Φ u ∈ W_r r ∧ Φ u ∈ W ∧ Ψ (Φ u) = u) ∧
      (∀ {r}, r ≤ r₀ → ∀ z ∈ W_r r, Ψ z ∈ Metric.ball 0 r ∧ Φ (Ψ z) = z) ∧
      (∀ {u}, u ∈ Metric.ball 0 r₀ →
        (let _ := cs; ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞ Φ u)) ∧
      (∀ {z}, z ∈ W_r r₀ →
        (let _ := cs; ContMDiffAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Ψ z)) ∧
      ∀ y z : EuclideanSpace ℝ (Fin d),
        Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) •
          Ψ ((Φ (((k : ℝ) + 1)⁻¹ • y))⁻¹ * Φ (((k : ℝ) + 1)⁻¹ • z)))
          atTop (𝓝 (z - y)) := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G := cs
  have hLie : LieGroup (𝓡 d) ∞ G := (TopologicalGroup.hasSmoothRealLieStructure_iff d G cs).mp hG
  have _ : IsManifold (𝓡 d) ∞ G := hLie.toIsManifold
  let c₀ : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin d)) := cs.chartAt (1 : G)
  have he₀_eq : extChartAt (𝓡 d) (1 : G) = c₀.toPartialEquiv := by simp [c₀, extChartAt]
  have h1_src : (1 : G) ∈ c₀.source := cs.mem_chart_source 1
  have h1_tgt : c₀ 1 ∈ c₀.target := c₀.map_source h1_src
  have ho_tgt : IsOpen (c₀.target ∩ c₀.symm ⁻¹' (W ∩ c₀.source)) :=
    c₀.continuousOn_symm.isOpen_inter_preimage c₀.open_target (hW_open.inter c₀.open_source)
  have h1_mem_tgt : c₀ 1 ∈ c₀.target ∩ c₀.symm ⁻¹' (W ∩ c₀.source) :=
    ⟨h1_tgt, by simpa [c₀.left_inv h1_src] using ⟨h1W, h1_src⟩⟩
  obtain ⟨r₀, hr₀, hball_r₀⟩ := Metric.isOpen_iff.mp
    (ho_tgt.preimage (continuous_const.add continuous_id)) 0 (by simpa using h1_mem_tgt)
  let W_r : ℝ → Set G := fun r ↦ {z ∈ c₀.source | c₀ z - c₀ 1 ∈ Metric.ball 0 r}
  have hW_r_o : ∀ r, IsOpen (W_r r) := fun r ↦
    (c₀.continuousOn.sub continuousOn_const).isOpen_inter_preimage c₀.open_source
      Metric.isOpen_ball
  have hW_r_sub : ∀ {r s}, r ≤ s → W_r r ⊆ W_r s := fun hrs _ hz ↦
    ⟨hz.1, Metric.ball_subset_ball hrs hz.2⟩
  have h1_W_r : ∀ {r}, 0 < r → (1 : G) ∈ W_r r := fun hr ↦ ⟨h1_src, by simpa using hr⟩
  let Φ : EuclideanSpace ℝ (Fin d) → G :=
    fun u ↦ if u ∈ Metric.ball 0 r₀ then c₀.symm (c₀ 1 + u) else 1
  let Ψ : G → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ if z ∈ c₀.source then c₀ z - c₀ 1 else 0
  have hΦ0 : Φ 0 = 1 := by simp [Φ, hr₀, c₀.left_inv h1_src]
  have hΨ1 : Ψ 1 = 0 := by simp [Ψ, h1_src]
  have hΦ_co : ContinuousOn Φ (Metric.ball 0 r₀) :=
    (c₀.continuousOn_symm.comp (continuous_const.add continuous_id).continuousOn
      fun u hu ↦ (hball_r₀ (by simpa using hu)).1).congr
        fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h
  have hΨ_co : ContinuousOn Ψ c₀.source :=
    (c₀.continuousOn.sub continuousOn_const).congr
      fun z hz ↦ ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hΦ_m : Measurable Φ :=
    measurable_ite_of_isOpen_continuousOn Metric.isOpen_ball
      (c₀.continuousOn_symm.comp (continuous_const.add continuous_id).continuousOn
        fun u hu ↦ (hball_r₀ (by simpa using hu)).1) 1
  have hΨ_m : Measurable Ψ :=
    measurable_ite_of_isOpen_continuousOn c₀.open_source (c₀.continuousOn.sub continuousOn_const) 0
  have hΦ_invW : ∀ {r}, r ≤ r₀ → ∀ u ∈ Metric.ball 0 r,
      Φ u ∈ W_r r ∧ Φ u ∈ W ∧ Ψ (Φ u) = u := by
    intro r hr u hu
    have hu₀ : u ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball hr hu
    have hb := hball_r₀ (by simpa using hu₀)
    have hΦu : Φ u = c₀.symm (c₀ 1 + u) := ite_eq_left_iff.mpr fun h ↦ absurd hu₀ h
    have he_Φ : c₀ (Φ u) = c₀ 1 + u := by rw [hΦu]; exact c₀.right_inv hb.1
    refine ⟨⟨hΦu ▸ hb.2.2, by rw [he_Φ, add_sub_cancel_left]; exact hu⟩, hΦu ▸ hb.2.1, ?_⟩
    dsimp [Ψ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hΦu ▸ hb.2.2) h, he_Φ, add_sub_cancel_left]
  have hΨ_inv : ∀ {r}, r ≤ r₀ → ∀ z ∈ W_r r, Ψ z ∈ Metric.ball 0 r ∧ Φ (Ψ z) = z := by
    intro r hr z hz
    have hΨz : Ψ z = c₀ z - c₀ 1 := ite_eq_left_iff.mpr fun h ↦ absurd hz.1 h
    have hu₀ : Ψ z ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball hr (hΨz ▸ hz.2)
    refine ⟨hΨz ▸ hz.2, ?_⟩
    dsimp [Φ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu₀ h, hΨz, add_sub_cancel, c₀.left_inv hz.1]
  have hΦ_mdiff : ∀ {u}, u ∈ Metric.ball 0 r₀ →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞ Φ u := by
    intro u hu
    have heq : Φ =ᶠ[𝓝 u] fun u' ↦ (extChartAt (𝓡 d) (1 : G)).symm
        (extChartAt (𝓡 d) (1 : G) 1 + u') :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hu) fun u' hu' ↦ by
        dsimp only [Φ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hu' h]
        simp [c₀, extChartAt]
    refine heq.contMDiffAt_iff.mpr ?_
    have hsymm := (contMDiffOn_extChartAt_symm (I := 𝓡 d) (n := ∞) (1 : G)).contMDiffAt
      ((isOpen_extChartAt_target 1).mem_nhds
        (by simpa [he₀_eq] using (hball_r₀ (by simpa using hu)).1))
    exact hsymm.comp u ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt)
  have hΨ_mdiff : ∀ {z}, z ∈ c₀.source →
      ContMDiffAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Ψ z := by
    intro z hz
    have heq : Ψ =ᶠ[𝓝 z] fun z' ↦
        extChartAt (𝓡 d) (1 : G) z' - extChartAt (𝓡 d) (1 : G) 1 :=
      Filter.eventuallyEq_of_mem (c₀.open_source.mem_nhds hz) fun z' hz' ↦ by
        dsimp only [Ψ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hz' h]
        simp [c₀, extChartAt]
    exact heq.contMDiffAt_iff.mpr ((contMDiffAt_extChartAt' hz).sub contMDiffAt_const)
  have hΓ_slope := tendsto_slope_chartInv_mul hG hr₀ hΦ0 hΨ1 h1_src
    (fun u hu ↦ (hΦ_invW le_rfl u hu).2.2) hΦ_mdiff hΨ_mdiff
  refine ⟨r₀, W_r, Φ, Ψ, hr₀, hW_r_o, hW_r_sub, h1_W_r, hΦ_m, hΨ_m, hΦ0, hΨ1, hΦ_co,
    hΨ_co.mono fun _ hz ↦ hz.1, hΦ_invW, hΨ_inv, hΦ_mdiff, fun {z} hz ↦ hΨ_mdiff hz.1,
    hΓ_slope⟩

private lemma exists_chart_jacobian_bounds
    {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : TopologicalGroup.HasSmoothRealLieStructure d G cs)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {W_r : ℝ → Set G} (hW_r_o : ∀ r, IsOpen (W_r r)) (h1_W_r : ∀ {r}, 0 < r → (1 : G) ∈ W_r r)
    {Φ : EuclideanSpace ℝ (Fin d) → G} {Ψ : G → EuclideanSpace ℝ (Fin d)}
    (hΦ0 : Φ 0 = 1) (hΦ_co : ContinuousOn Φ (Metric.ball 0 r₀))
    (hΦ_inv : ∀ {r}, r ≤ r₀ → ∀ u ∈ Metric.ball 0 r, Φ u ∈ W_r r ∧ Ψ (Φ u) = u)
    (hΦ_mdiff : ∀ {u}, u ∈ Metric.ball 0 r₀ →
      (let _ := cs; ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) ∞ Φ u))
    (hΨ_mdiff : ∀ {z}, z ∈ W_r r₀ →
      (let _ := cs; ContMDiffAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Ψ z)) :
    ∃ (r₁ r₂ r₃₄ C_det : ℝ)
      (M : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (D₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      0 < r₃₄ ∧ r₃₄ < r₂ ∧ r₂ < r₁ ∧ r₁ < r₀ ∧ 0 ≤ C_det ∧
      ContDiffOn ℝ ∞ M (Metric.ball 0 r₁ ×ˢ Metric.ball 0 r₁) ∧
      (∀ q, D₁ q = (fderiv ℝ M q).comp (ContinuousLinearMap.inl ℝ _ _)) ∧
      (∀ u w, M (u, w) = Ψ (Φ u * (Φ w)⁻¹)) ∧
      (∀ u ∈ Metric.ball 0 r₁, ∀ w ∈ Metric.ball 0 r₁,
        ContinuousAt (fun q ↦ |(D₁ q).det|) (u, w)) ∧
      Measurable (fun q ↦ |(D₁ q).det|) ∧
      |(D₁ (0, 0)).det| = 1 ∧
      (∀ u ∈ Metric.closedBall 0 r₂, ∀ w ∈ Metric.closedBall 0 r₂, |(D₁ (u, w)).det| ≤ C_det) ∧
      (∀ u ∈ Metric.ball 0 r₃₄, ∀ w ∈ Metric.ball 0 r₃₄, Φ u * (Φ w)⁻¹ ∈ W_r r₂) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G := cs
  have hLie : LieGroup (𝓡 d) ∞ G := (TopologicalGroup.hasSmoothRealLieStructure_iff d G cs).mp hG
  have _ : IsManifold (𝓡 d) ∞ G := hLie.toIsManifold
  have hc0 : ContinuousAt Φ 0 :=
    hΦ_co.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  have hmul_cont0 : ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Φ q.1 * (Φ q.2)⁻¹)
      ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) :=
    (hc0.comp_of_eq continuous_fst.continuousAt rfl).mul
      (hc0.comp_of_eq continuous_snd.continuousAt rfl).inv
  have hmem₀ : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Φ q.1 * (Φ q.2)⁻¹) ⁻¹' W_r r₀ ∈
      𝓝 ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) :=
    hmul_cont0 ((hW_r_o r₀).mem_nhds (by simpa [hΦ0] using h1_W_r hr₀))
  rw [nhds_prod_eq] at hmem₀
  obtain ⟨A₀, hA₀, B₀, hB₀, hAB₀⟩ := Filter.mem_prod_iff.mp hmem₀
  obtain ⟨rA₀, hrA₀, hballA₀⟩ := Metric.mem_nhds_iff.mp hA₀
  obtain ⟨rB₀, hrB₀, hballB₀⟩ := Metric.mem_nhds_iff.mp hB₀
  set r₁ := min (min rA₀ rB₀) (r₀ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (lt_min hrA₀ hrB₀) (half_pos hr₀)
  have hr₁_lt_r₀ : r₁ < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  have hr₁_A : r₁ ≤ rA₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁_B : r₁ ≤ rB₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hM_mem : ∀ u ∈ Metric.ball 0 r₁, ∀ w ∈ Metric.ball 0 r₁, Φ u * (Φ w)⁻¹ ∈ W_r r₀ := by
    intro u hu w hw
    exact hAB₀ (Set.mk_mem_prod (hballA₀ (Metric.ball_subset_ball hr₁_A hu))
      (hballB₀ (Metric.ball_subset_ball hr₁_B hw)))
  let M : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ Ψ (Φ q.1 * (Φ q.2)⁻¹)
  let U₁ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Metric.ball 0 r₁ ×ˢ Metric.ball 0 r₁
  have hU₁_nhds : ∀ q ∈ U₁, U₁ ∈ 𝓝 q := fun q hq ↦ by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.isOpen_ball.mem_nhds hq.1) (Metric.isOpen_ball.mem_nhds hq.2)
  have hU₁_o : IsOpen U₁ := isOpen_iff_mem_nhds.mpr hU₁_nhds
  have hM_cd : ContDiffOn ℝ ∞ M U₁ := by
    refine fun q hq ↦ (contMDiffAt_iff_contDiffAt.mp ?_).contDiffWithinAt
    have hq1 : q.1 ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball hr₁_lt_r₀.le hq.1
    have hq2 : q.2 ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball hr₁_lt_r₀.le hq.2
    have hprod_md : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        (𝓡 d) ∞ (fun q' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Φ q'.1 * (Φ q'.2)⁻¹) q :=
      ((hΦ_mdiff hq1).comp q contDiff_fst.contMDiff.contMDiffAt).mul
        (((hΦ_mdiff hq2).comp q contDiff_snd.contMDiff.contMDiffAt).inv)
    exact (hΨ_mdiff (hM_mem q.1 hq.1 q.2 hq.2)).comp q hprod_md
  let D₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun q ↦ (fderiv ℝ M q).comp (ContinuousLinearMap.inl ℝ _ _)
  have hD₁_co : ContinuousOn (fun q ↦ |(D₁ q).det|) U₁ := by
    have hf_co := hM_cd.continuousOn_fderiv_of_isOpen hU₁_o (by simp)
    have hD₁_c : ContinuousOn D₁ U₁ :=
      hf_co.clm_comp (continuousOn_const : ContinuousOn
        (fun _ ↦ ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))) U₁)
    exact continuous_abs.comp_continuousOn
      (ContinuousLinearMap.continuous_det.comp_continuousOn hD₁_c)
  have hD₁_m : Measurable (fun q ↦ |(D₁ q).det|) :=
    continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp
      ((continuous_id.clm_comp continuous_const).measurable.comp (measurable_fderiv ℝ M)))
  have hD₁_zero : D₁ (0, 0) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    have hdM : HasFDerivAt M (fderiv ℝ M (0, 0)) (0, 0) :=
      ((hM_cd.contDiffAt (hU₁_nhds (0, 0) ⟨Metric.mem_ball_self hr₁_pos,
        Metric.mem_ball_self hr₁_pos⟩)).differentiableAt (by simp)).hasFDerivAt
    have hmk : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin d) ↦ (u, (0 : EuclideanSpace ℝ (Fin d))))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        0 :=
      hasFDerivAt_prodMk_left (0 : EuclideanSpace ℝ (Fin d)) (0 : EuclideanSpace ℝ (Fin d))
    have hcomp1 : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin d) ↦ M (u, (0 : EuclideanSpace ℝ (Fin d))))
        (D₁ (0, 0)) 0 :=
      HasFDerivAt.comp
        (f := fun u : EuclideanSpace ℝ (Fin d) ↦ (u, (0 : EuclideanSpace ℝ (Fin d))))
        (0 : EuclideanSpace ℝ (Fin d)) hdM hmk
    have hev : (fun u : EuclideanSpace ℝ (Fin d) ↦ M (u, (0 : EuclideanSpace ℝ (Fin d)))) =ᶠ[𝓝 0]
        id := by
      refine Filter.eventuallyEq_of_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)) fun u hu ↦ ?_
      dsimp [M]; rw [hΦ0, inv_one, mul_one, (hΦ_inv hr₁_lt_r₀.le u hu).2]
    exact hcomp1.unique (hev.hasFDerivAt_iff.mpr (hasFDerivAt_id 0))
  have hdet0 : |(D₁ (0, 0)).det| = 1 := by
    rw [hD₁_zero]; change |LinearMap.det LinearMap.id| = 1; rw [LinearMap.det_id, abs_one]
  set r₂ := r₁ / 2
  have hr₂_pos : 0 < r₂ := half_pos hr₁_pos
  have hr₂_lt_r₁ : r₂ < r₁ := half_lt_self hr₁_pos
  let K₂ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₂ ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₂
  have hK₂_comp : IsCompact K₂ := (isCompact_closedBall 0 r₂).prod (isCompact_closedBall 0 r₂)
  have hK₂_U₁ : K₂ ⊆ U₁ :=
    prod_mono (Metric.closedBall_subset_ball hr₂_lt_r₁) (Metric.closedBall_subset_ball hr₂_lt_r₁)
  obtain ⟨C_det, hC_det⟩ := hK₂_comp.exists_bound_of_continuousOn (hD₁_co.mono hK₂_U₁)
  have hC_det_nn : 0 ≤ C_det := (norm_nonneg _).trans
    (hC_det (0, 0) ⟨Metric.mem_closedBall_self hr₂_pos.le, Metric.mem_closedBall_self hr₂_pos.le⟩)
  have hmem₂ : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Φ q.1 * (Φ q.2)⁻¹) ⁻¹' W_r r₂ ∈
      𝓝 ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) :=
    hmul_cont0 ((hW_r_o r₂).mem_nhds (by simpa [hΦ0] using h1_W_r hr₂_pos))
  rw [nhds_prod_eq] at hmem₂
  obtain ⟨A₂, hA₂, B₂, hB₂, hAB₂⟩ := Filter.mem_prod_iff.mp hmem₂
  obtain ⟨rA₂, hrA₂, hballA₂⟩ := Metric.mem_nhds_iff.mp hA₂
  obtain ⟨rB₂, hrB₂, hballB₂⟩ := Metric.mem_nhds_iff.mp hB₂
  set r₃₄ := min (min rA₂ rB₂) (r₂ / 2)
  have hr₃₄_pos : 0 < r₃₄ := lt_min (lt_min hrA₂ hrB₂) (half_pos hr₂_pos)
  have hr₃₄_lt_r₂ : r₃₄ < r₂ := (min_le_right _ _).trans_lt (half_lt_self hr₂_pos)
  have hr₃₄_A : r₃₄ ≤ rA₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₃₄_B : r₃₄ ≤ rB₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hM_r₂ : ∀ u ∈ Metric.ball 0 r₃₄, ∀ w ∈ Metric.ball 0 r₃₄, Φ u * (Φ w)⁻¹ ∈ W_r r₂ := by
    intro u hu w hw
    exact hAB₂ (Set.mk_mem_prod (hballA₂ (Metric.ball_subset_ball hr₃₄_A hu))
      (hballB₂ (Metric.ball_subset_ball hr₃₄_B hw)))
  refine ⟨r₁, r₂, r₃₄, C_det, M, D₁, hr₃₄_pos, hr₃₄_lt_r₂, hr₂_lt_r₁, hr₁_lt_r₀, hC_det_nn,
    hM_cd, fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun u hu w hw ↦ hD₁_co.continuousAt (hU₁_nhds (u, w) ⟨hu, hw⟩),
    hD₁_m, hdet0, fun u hu w hw ↦ ?_, hM_r₂⟩
  simpa using hC_det (u, w) ⟨hu, hw⟩

/-- **Local Haar measure chart density around the identity**: on any $d$-dimensional
second-countable Hausdorff smooth real Lie group $G$ with left Haar measure $\mu$ and open
neighborhood $W \ni 1$, there exist $r_3 > 0$, an open neighborhood $W_3 \subseteq W$ of $1$,
mutually inverse measurable coordinate maps $\Phi : B(0, r_3) \to W_3$ and
$\Psi : W_3 \to B(0, r_3)$ with $\Phi(0) = 1$, $\Psi(1) = 0$, and a Jacobian density
$J : \mathbb{R}^d \to \mathbb{R}$ nonnegative on $B(0, r_3)$, strictly positive and continuous at
$0$, satisfying the change-of-variables identity
`∫⁻ z, g z ∂μ = ∫⁻ u in Metric.ball 0 r₃, g (Φ u) * ENNReal.ofReal (J u) ∂volume`
for measurable functions vanishing outside $W_3$ together with the infinitesimal group-difference
limit `((k : ℝ) + 1) • Ψ ((Φ (((k : ℝ) + 1)⁻¹ • y))⁻¹ * Φ (((k : ℝ) + 1)⁻¹ • z)) → z - y`. -/
theorem exists_local_haar_chart_density
    {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G}
    (hG : TopologicalGroup.HasSmoothRealLieStructure d G cs)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {W : Set G} (hW_open : IsOpen W) (h1W : (1 : G) ∈ W) :
    ∃ (r₃ : ℝ) (W₃ : Set G) (Φ : EuclideanSpace ℝ (Fin d) → G)
      (Ψ : G → EuclideanSpace ℝ (Fin d)) (J : EuclideanSpace ℝ (Fin d) → ℝ),
      0 < r₃ ∧ IsOpen W₃ ∧ (1 : G) ∈ W₃ ∧ W₃ ⊆ W ∧
      Measurable Φ ∧ Measurable Ψ ∧ Φ 0 = 1 ∧ Ψ 1 = 0 ∧
      ContinuousOn Φ (Metric.ball 0 r₃) ∧ ContinuousOn Ψ W₃ ∧
      (∀ u ∈ Metric.ball 0 r₃, Φ u ∈ W₃ ∧ Ψ (Φ u) = u) ∧
      (∀ z ∈ W₃, Ψ z ∈ Metric.ball 0 r₃ ∧ Φ (Ψ z) = z) ∧
      (∀ u ∈ Metric.ball 0 r₃, 0 ≤ J u) ∧
      0 < J 0 ∧ ContinuousAt J 0 ∧
      (∀ g : G → ℝ≥0∞, Measurable g → (∀ z, z ∉ W₃ → g z = 0) →
        ∫⁻ z, g z ∂μ =
          ∫⁻ u in Metric.ball 0 r₃, g (Φ u) * ENNReal.ofReal (J u) ∂volume) ∧
      ∀ y z : EuclideanSpace ℝ (Fin d),
        Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) •
          Ψ ((Φ (((k : ℝ) + 1)⁻¹ • y))⁻¹ * Φ (((k : ℝ) + 1)⁻¹ • z)))
          atTop (𝓝 (z - y)) := by
  classical
  obtain ⟨r₀, W_r, Φ, Ψ, hr₀, hW_r_o, hW_r_sub, h1_W_r, hΦ_m, hΨ_m, hΦ0, hΨ1, hΦ_co, hΨ_co,
    hΦ_invW, hΨ_inv, hΦ_mdiff, hΨ_mdiff, hΓ_slope⟩ := exists_smooth_chart_around_one hG hW_open h1W
  have hΦ_inv : ∀ {r}, r ≤ r₀ → ∀ u ∈ Metric.ball 0 r, Φ u ∈ W_r r ∧ Ψ (Φ u) = u :=
    fun hr u hu ↦ ⟨(hΦ_invW hr u hu).1, (hΦ_invW hr u hu).2.2⟩
  obtain ⟨r₁, r₂, r₃₄, C_det, M, D₁, hr₃₄_pos, hr₃₄_lt_r₂, hr₂_lt_r₁, hr₁_lt_r₀, hC_det_nn,
    hM_cd, hD₁_eq, hM_eq, hD₁_ca, hD₁_m, hdet0, hC_det, hM_r₂⟩ :=
    exists_chart_jacobian_bounds hG hr₀ hW_r_o h1_W_r hΦ0 hΦ_co hΦ_inv hΦ_mdiff hΨ_mdiff
  have hr₂_pos : 0 < r₂ := hr₃₄_pos.trans hr₃₄_lt_r₂
  have hr₁_pos : 0 < r₁ := hr₂_pos.trans hr₂_lt_r₁
  have hr₂_lt_r₀ : r₂ < r₀ := hr₂_lt_r₁.trans hr₁_lt_r₀
  obtain ⟨ρ, hρ_c, hρ_s, hρ_ts, hρ_I, hρ_1⟩ := exists_bump_of_compact_subset_open
    (isCompact_singleton (x := (1 : G))) (hW_r_o r₃₄)
    (singleton_subset_iff.mpr (h1_W_r hr₃₄_pos))
  let a : G → ℝ := fun z ↦ ∫ v in Metric.ball 0 r₂, ρ ((Φ v)⁻¹ * z) ∂volume
  have ha_c : Continuous a := by
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · exact fun z ↦ (hρ_c.measurable.comp ((hΦ_m.inv).mul measurable_const)).aestronglyMeasurable
    · exact fun z ↦ .of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (hρ_I _).1]; exact (hρ_I _).2
    · exact integrableOn_const (hs := measure_ball_lt_top.ne)
    · exact .of_forall fun v ↦ hρ_c.comp (continuous_const.mul continuous_id)
  have ha1_pos : 0 < a 1 := by
    have hc0 : ContinuousAt (fun v ↦ ρ ((Φ v)⁻¹ * 1)) 0 :=
      (hρ_c.comp (continuous_inv.mul continuous_const)).continuousAt.comp
        (hΦ_co.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)))
    have hv0 : (1 / 2 : ℝ) < ρ ((Φ 0)⁻¹ * 1) := by
      rw [hΦ0, inv_one, mul_one, hρ_1 1 rfl]; norm_num
    obtain ⟨δa', hδa'_pos, hδa'⟩ := Metric.mem_nhds_iff.mp (hc0 (isOpen_Ioi.mem_nhds hv0))
    set δa := min (δa' / 2) (r₂ / 2)
    have hδa_pos : 0 < δa := lt_min (half_pos hδa'_pos) (half_pos hr₂_pos)
    have hδa_r₂ : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δa ⊆ Metric.ball 0 r₂ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hr₂_pos.le))
    have hint_a : IntegrableOn (fun v ↦ ρ ((Φ v)⁻¹ * 1)) (Metric.ball 0 r₂) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
        (hρ_c.measurable.comp ((hΦ_m.inv).mul measurable_const)).aestronglyMeasurable
        (.of_forall fun v ↦ by rw [Real.norm_of_nonneg (hρ_I _).1]; exact (hρ_I _).2)
    have hge : ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δa, (1 / 2 : ℝ) ∂volume ≤ a 1 := by
      refine le_trans (setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hint_a.mono_set hδa_r₂) Metric.isOpen_ball.measurableSet
        fun v hv ↦ le_of_lt (hδa' (Metric.ball_subset_ball
          ((min_le_left _ _).trans (half_le_self hδa'_pos.le)) hv))) ?_
      exact setIntegral_mono_set hint_a (.of_forall fun _ ↦ (hρ_I _).1)
        (.of_forall fun _ hv ↦ hδa_r₂ hv)
    have hpos_l : 0 < ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δa,
        (1 / 2 : ℝ) ∂volume := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos
        (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδa_pos)).ne'
        measure_ball_lt_top.ne) (by norm_num)
    exact hpos_l.trans_le hge
  have haΦ_c0 : ContinuousAt (fun u ↦ a (Φ u)) 0 :=
    ha_c.continuousAt.comp (hΦ_co.continuousAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr₀)))
  obtain ⟨ra, hra_pos, hra⟩ := Metric.mem_nhds_iff.mp
    (haΦ_c0 (isOpen_Ioi.mem_nhds (by simpa [hΦ0] using ha1_pos)))
  set r₃ := min (ra / 2) (r₃₄ / 2)
  have hr₃_pos : 0 < r₃ := lt_min (half_pos hra_pos) (half_pos hr₃₄_pos)
  have hr₃_lt_r₃₄ : r₃ < r₃₄ := (min_le_right _ _).trans_lt (half_lt_self hr₃₄_pos)
  have hr₃_lt_r₂ : r₃ < r₂ := hr₃_lt_r₃₄.trans hr₃₄_lt_r₂
  have hr₃_lt_r₀ : r₃ < r₀ := hr₃_lt_r₂.trans hr₂_lt_r₀
  have ha_pos_r₃ : ∀ u ∈ Metric.ball 0 r₃, 0 < a (Φ u) := fun u hu ↦
    hra (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hra_pos.le)) hu)
  let b : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∫ y, ρ y * |(D₁ (u, Ψ y)).det| ∂μ
  have hb_m_int : ∀ u, AEStronglyMeasurable (fun y ↦ ρ y * |(D₁ (u, Ψ y)).det|) μ := fun u ↦
    (hρ_c.measurable.mul (hD₁_m.comp (measurable_const.prodMk hΨ_m))).aestronglyMeasurable
  have hb_dom : ∀ u ∈ Metric.ball 0 r₂, ∀ y, ‖ρ y * |(D₁ (u, Ψ y)).det|‖ ≤ ρ y * C_det := by
    intro u hu y
    by_cases hy : y ∈ tsupport ρ
    · have hw_K : Ψ y ∈ Metric.closedBall 0 r₂ := Metric.ball_subset_closedBall
        (Metric.ball_subset_ball hr₃₄_lt_r₂.le
          (hΨ_inv (hr₃₄_lt_r₂.trans hr₂_lt_r₀).le y (hρ_ts hy)).1)
      have hle_C : |(D₁ (u, Ψ y)).det| ≤ C_det :=
        hC_det u (Metric.ball_subset_closedBall hu) (Ψ y) hw_K
      rw [Real.norm_of_nonneg (mul_nonneg (hρ_I y).1 (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left hle_C (hρ_I y).1
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hb_c0 : ContinuousAt b 0 := by
    refine continuousAt_of_dominated (bound := fun y ↦ ρ y * C_det)
      (.of_forall hb_m_int) ?_ ((hρ_c.integrable_of_hasCompactSupport hρ_s).mul_const C_det) ?_
    · refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos))
        fun u hu ↦ .of_forall fun y ↦ hb_dom u hu y
    · refine .of_forall fun y ↦ ?_
      by_cases hy : y ∈ tsupport ρ
      · have hw_r₁ : Ψ y ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball
          (hr₃₄_lt_r₂.trans hr₂_lt_r₁).le
          (hΨ_inv (hr₃₄_lt_r₂.trans hr₂_lt_r₀).le y (hρ_ts hy)).1
        have hco0 := hD₁_ca 0 (Metric.mem_ball_self hr₁_pos) (Ψ y) hw_r₁
        have hpair : ContinuousAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, Ψ y)) 0 :=
          continuousAt_id.prodMk continuousAt_const
        exact continuousAt_const.mul (hco0.comp_of_eq hpair rfl)
      · have hzero : (fun x : EuclideanSpace ℝ (Fin d) ↦
            ρ y * |(D₁ (x, Ψ y)).det|) = 0 := by
          ext x
          simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul, Pi.zero_apply]
        rw [hzero]
        exact continuousAt_const
  have hb0_pos : 0 < b 0 := by
    have hc_y1 : ContinuousAt (fun y ↦ ρ y * |(D₁ (0, Ψ y)).det|) 1 := by
      have hΨ_c1 : ContinuousAt Ψ 1 := hΨ_co.continuousAt ((hW_r_o r₀).mem_nhds (h1_W_r hr₀))
      have hD_c0 := hD₁_ca 0 (Metric.mem_ball_self hr₁_pos) 0 (Metric.mem_ball_self hr₁_pos)
      exact hρ_c.continuousAt.mul
        (hD_c0.comp_of_eq (continuousAt_const.prodMk hΨ_c1) (by simp [hΨ1]))
    have hv1 : (1 / 2 : ℝ) < ρ 1 * |(D₁ (0, Ψ 1)).det| := by
      rw [hρ_1 1 rfl, hΨ1, hdet0]; norm_num
    obtain ⟨Ub, hUb_sub, hUb_o, h1_Ub⟩ := mem_nhds_iff.mp (hc_y1 (isOpen_Ioi.mem_nhds hv1))
    obtain ⟨Kb, hKb_comp, h1_Kb, hKb_Ub⟩ := exists_compact_between
      (isCompact_singleton (x := 1)) hUb_o (singleton_subset_iff.mpr h1_Ub)
    have hint_b0 : Integrable (fun y ↦ ρ y * |(D₁ (0, Ψ y)).det|) μ :=
      ((hρ_c.integrable_of_hasCompactSupport hρ_s).mul_const C_det).mono' (hb_m_int 0)
        (.of_forall fun y ↦ hb_dom 0 (Metric.mem_ball_self hr₂_pos) y)
    have hμKb_pos : 0 < μ Kb := (isOpen_interior.measure_pos μ ⟨1, h1_Kb rfl⟩).trans_le
      (measure_mono interior_subset)
    have hge : ∫ _ in Kb, (1 / 2 : ℝ) ∂μ ≤ b 0 := by
      refine le_trans (setIntegral_mono_on (integrableOn_const (hs := hKb_comp.measure_lt_top.ne))
        hint_b0.integrableOn hKb_comp.isClosed.measurableSet
        fun y hy ↦ le_of_lt (hUb_sub (hKb_Ub hy))) ?_
      exact setIntegral_le_integral hint_b0 (.of_forall fun y ↦
        mul_nonneg (hρ_I y).1 (abs_nonneg _))
    have hpos_l : 0 < ∫ _ in Kb, (1 / 2 : ℝ) ∂μ := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos hμKb_pos.ne' hKb_comp.measure_lt_top.ne) (by norm_num)
    exact hpos_l.trans_le hge
  let J : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ b u / a (Φ u)
  have hJ_nn : ∀ u ∈ Metric.ball 0 r₃, 0 ≤ J u := fun u hu ↦
    div_nonneg (integral_nonneg fun y ↦ mul_nonneg (hρ_I y).1 (abs_nonneg _))
      (ha_pos_r₃ u hu).le
  have hJ0_pos : 0 < J 0 := div_pos hb0_pos (by simpa [hΦ0] using ha1_pos)
  have hJ_c0 : ContinuousAt J 0 := hb_c0.div haΦ_c0 (by simpa [hΦ0] using ha1_pos.ne')
  refine ⟨r₃, W_r r₃, Φ, Ψ, J, hr₃_pos, hW_r_o r₃, h1_W_r hr₃_pos, ?_, hΦ_m, hΨ_m, hΦ0, hΨ1,
    hΦ_co.mono (Metric.ball_subset_ball hr₃_lt_r₀.le), hΨ_co.mono (hW_r_sub hr₃_lt_r₀.le),
    hΦ_inv hr₃_lt_r₀.le, hΨ_inv hr₃_lt_r₀.le, hJ_nn, hJ0_pos, hJ_c0, ?_, hΓ_slope⟩
  · intro z hz
    obtain ⟨hz_ball, hΦΨ⟩ := hΨ_inv hr₃_lt_r₀.le z hz
    simpa [hΦΨ] using (hΦ_invW hr₃_lt_r₀.le _ hz_ball).2.1
  · intro g hg_m hg_supp
    let h : G → ℝ≥0∞ := fun z ↦ if z ∈ W_r r₃ then g z * (ENNReal.ofReal (a z))⁻¹ else 0
    have hh_m : Measurable h :=
      Measurable.ite (hW_r_o r₃).measurableSet
        (hg_m.mul (ENNReal.measurable_ofReal.comp ha_c.measurable).inv) measurable_const
    have hh_supp : ∀ z, z ∉ W_r r₃ → h z = 0 := fun z hz ↦
      ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hz
    have hhaar := lintegral_mul_chartDensity_eq μ hr₃_lt_r₃₄ hr₃₄_lt_r₂ hr₂_lt_r₁ hr₁_lt_r₀
      hW_r_o hM_cd hD₁_eq hD₁_m hM_eq hΦ_co hΦ_m hΨ_m hΦ_inv hΨ_inv hM_r₂
      hρ_c hρ_s hρ_ts hρ_I hb_dom (fun _ ↦ rfl) (fun _ ↦ rfl) hh_m hh_supp
    have hlhs : ∫⁻ z, h z * ENNReal.ofReal (a z) ∂μ = ∫⁻ z, g z ∂μ := by
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ W_r r₃
      · obtain ⟨hz_ball, hΦΨ⟩ := hΨ_inv hr₃_lt_r₀.le z hz
        have haz_pos : 0 < a z := by simpa [hΦΨ] using ha_pos_r₃ (Ψ z) hz_ball
        have haz_ne0 : ENNReal.ofReal (a z) ≠ 0 := (ENNReal.ofReal_pos.mpr haz_pos).ne'
        dsimp [h]
        rw [ite_eq_left_iff.mpr fun hmem ↦ absurd hz hmem, mul_assoc,
          ENNReal.inv_mul_cancel haz_ne0 ENNReal.ofReal_ne_top, mul_one]
      · dsimp [h]
        rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hz, zero_mul, hg_supp z hz]
    have hrhs : ∫⁻ u in Metric.ball 0 r₃, h (Φ u) * ENNReal.ofReal (b u) ∂volume =
        ∫⁻ u in Metric.ball 0 r₃, g (Φ u) * ENNReal.ofReal (J u) ∂volume := by
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu ↦ ?_
      have hΦuW : Φ u ∈ W_r r₃ := (hΦ_inv hr₃_lt_r₀.le u hu).1
      have haΦ_pos : 0 < a (Φ u) := ha_pos_r₃ u hu
      dsimp [h, J]
      rw [ite_eq_left_iff.mpr fun hmem ↦ absurd hΦuW hmem, mul_assoc,
        ← ENNReal.ofReal_inv_of_pos haΦ_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr haΦ_pos.le),
        mul_comm (a (Φ u))⁻¹, ← div_eq_mul_inv]
    rw [← hlhs, hhaar, hrhs]

end MeasureTheory
