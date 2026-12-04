module

public import PaperLib.Geometry.Riemannian.QuasilinearWeakInequalities

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed

/-!
# Ekeland Gradient Localization and Maximum Principles at Infinity on Riemannian Manifolds

General theory of superlevel sets, Ekeland gradient localization on complete Riemannian manifolds,
and weak, strong, and open weak maximum principles at infinity:

* Superlevel sets `Riemannian.superlevelSet` and `Riemannian.gradSuperlevelSet`.
* Ekeland non-emptiness `Riemannian.nonempty_gradSuperlevelSet_of_complete` on complete Riemannian
  manifolds paired with the punctured-Euclidean incomplete counterexample
  `Riemannian.gradSuperlevelSet_empty_punctured_euclidean`.
* Maximum principles at infinity `Riemannian.HasWeakMaxPrincipleAtInfty`,
  `Riemannian.HasStrongMaxPrincipleAtInfty`, and `Riemannian.HasOpenWeakMaxPrincipleAtInfty`, with
  implications to supremum reaction bounds and Liouville properties and the equivalence
  `Riemannian.hasOpenWeakMaxPrincipleAtInfty_iff_hasWeakMaxPrincipleAtInfty` on preconnected
  manifolds.

## Main declarations

* `Riemannian.superlevelSet`, `Riemannian.gradSuperlevelSet`
* `Riemannian.nonempty_gradSuperlevelSet_of_complete`,
  `Riemannian.gradSuperlevelSet_empty_punctured_euclidean`
* `Riemannian.HasWeakMaxPrincipleAtInfty`, `Riemannian.HasStrongMaxPrincipleAtInfty`,
  `Riemannian.HasOpenWeakMaxPrincipleAtInfty`
* `Riemannian.sup_reaction_nonpos_of_hasWeakMaxPrincipleAtInfty`,
  `Riemannian.hasLiouvilleProperty_of_sup_reaction_nonpos`,
  `Riemannian.hasOpenWeakMaxPrincipleAtInfty_iff_hasWeakMaxPrincipleAtInfty`

## Source correspondence

* L. J. Alías, P. Mastrolia, and M. Rigoli, *Maximum Principles and Geometric Applications*,
  Springer Monographs in Mathematics, Springer, Cham, 2016, Chapters 2–4.
* S. Pigola, M. Rigoli, and A. G. Setti, *Maximum Principles on Riemannian Manifolds and
  Applications*, Mem. Amer. Math. Soc. **174** (2005), no. 822.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace Riemannian

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-! ### 1. Superlevel Sets, Ekeland Non-Emptiness, and Incomplete Counterexample -/

/-- Upper superlevel set $\Omega_\eta(u) = \{x \in M \mid \eta < u(x)\}$. -/
def superlevelSet {M : Type*} (u : M → ℝ) (η : ℝ) : Set M :=
  {x : M | η < u x}

theorem superlevelSet_def {M : Type*} (u : M → ℝ) (η : ℝ) :
    superlevelSet u η = {x : M | η < u x} := by
  rfl

@[simp]
theorem mem_superlevelSet_iff {M : Type*} {u : M → ℝ} {η : ℝ} {x : M} :
    x ∈ superlevelSet u η ↔ η < u x := by
  rfl

theorem isOpen_superlevelSet {M : Type*} [TopologicalSpace M] {u : M → ℝ}
    (hu : Continuous u) (η : ℝ) :
    IsOpen (superlevelSet u η) :=
  isOpen_lt continuous_const hu

/-- Gradient-localized superlevel set
$\Omega_{\eta, \varepsilon}(u) = \{x \in M \mid \eta < u(x) \wedge \|\nabla u(x)\| < \varepsilon\}$.
-/
def gradSuperlevelSet (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (η ε : ℝ) : Set M :=
  {x : M | η < u x ∧ ‖TauCeti.Manifold.mgradient I u x‖ < ε}

theorem gradSuperlevelSet_def (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (η ε : ℝ) :
    gradSuperlevelSet I u η ε =
      {x : M | η < u x ∧ ‖TauCeti.Manifold.mgradient I u x‖ < ε} := by
  rfl

@[simp]
theorem mem_gradSuperlevelSet_iff {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} {η ε : ℝ} {x : M} :
    x ∈ gradSuperlevelSet I u η ε ↔ η < u x ∧ ‖TauCeti.Manifold.mgradient I u x‖ < ε := by
  rfl

private lemma hasDerivAt_comp_geodesic_zero
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {s : Set ℝ} {p : M} {w : TangentSpace I p}
    (hgeo : TauCeti.Manifold.IsGeodesicCurveOnFrom I γ s p w)
    (hs : s ∈ 𝓝 (0 : ℝ)) {u : M → ℝ} (hu : MDifferentiableAt I 𝓘(ℝ) u p) :
    HasDerivAt (u ∘ γ) (mvfderiv I u p w) 0 := by
  have hp := hgeo.base_eq
  subst p
  have hvel := hgeo.hasMFDerivAt_zero hs
  exact (TauCeti.Manifold.hasDerivWithinAt_comp_curve hu hvel.hasMFDerivWithinAt).hasDerivAt
    Filter.univ_mem

/-- **Ekeland non-emptiness of $\Omega_{\eta,\varepsilon}$ on complete Riemannian manifolds**:
for any $u \in C^1(M)$ bounded above on a nonempty complete smooth boundaryless Riemannian
manifold $(M, g)$, any $\eta < \sup_M u$, and any $\varepsilon > 0$, the set
`gradSuperlevelSet I u η ε` is nonempty. -/
theorem nonempty_gradSuperlevelSet_of_complete
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hbdd : BddAbove (range u))
    {η ε : ℝ} (hη : η < sSup (range u)) (hε : 0 < ε) :
    (gradSuperlevelSet I u η ε).Nonempty := by
  set u_star := sSup (range u)
  set δ := min ((u_star - η) / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by linarith) (half_pos hε)
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀_gt⟩ :=
    exists_lt_of_lt_csSup (range_nonempty u) (by linarith : u_star - δ < u_star)
  let Φ : M → ℝ := fun x ↦ -u x
  have hΦ_lsc : LowerSemicontinuous Φ := hu.continuous.neg.lowerSemicontinuous
  have hΦ_bdd : BddBelow (range Φ) := by
    refine ⟨-u_star, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact neg_le_neg (le_csSup hbdd (mem_range_self z))
  have hiInf_ge : -u_star ≤ ⨅ z : M, Φ z :=
    le_ciInf fun z ↦ neg_le_neg (le_csSup hbdd (mem_range_self z))
  have hmin : Φ x₀ ≤ (⨅ z : M, Φ z) + δ := by
    change -u x₀ ≤ (⨅ z : M, Φ z) + δ
    linarith
  obtain ⟨y, hle, _, hstrict⟩ := TauCeti.ekeland_two_param hΦ_lsc hΦ_bdd hδ zero_lt_one hmin
  rw [div_one] at hle hstrict
  have huy_gt : η < u y := by
    have hd_nn : 0 ≤ δ * dist y x₀ := mul_nonneg (le_of_lt hδ) dist_nonneg
    have h1 : -u y + δ * dist y x₀ ≤ -u x₀ := hle
    have h2 : δ ≤ (u_star - η) / 2 := min_le_left _ _
    linarith
  have hu_lip : ∀ z : M, u z - u y ≤ δ * dist y z := by
    intro z
    by_cases hzy : z = y
    · subst hzy
      simp
    · have h1 : -u y < -u z + δ * dist z y := hstrict z hzy
      rw [dist_comm] at h1
      linarith
  refine ⟨y, huy_gt, ?_⟩
  set v := TauCeti.Manifold.mgradient I u y
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact hε
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w : TangentSpace I y := ‖v‖⁻¹ • v
    have hnw : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (ne_of_gt hnv)]
    set γ : ℝ → M := TauCeti.Manifold.maximalGeodesic I M y w
    have hgeo := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) y w
    have hγ0 : γ 0 = y := hgeo.base_eq
    have hgeo_open := TauCeti.Manifold.isOpen_geodesicInterval (I := I) (M := M) (p := y) (v := w)
    have hgeo_nhds : TauCeti.Manifold.geodesicInterval I M y w ∈ 𝓝 (0 : ℝ) :=
      hgeo_open.mem_nhds TauCeti.Manifold.zero_mem_geodesicInterval
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.eventually_mem_set.mpr hgeo_nhds)
    set r₁ := r₀ / 2
    have hr₁ : 0 < r₁ := half_pos hr₀
    have hsub_geo : Icc 0 r₁ ⊆ TauCeti.Manifold.geodesicInterval I M y w := by
      intro s hs
      refine hball s ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      have hs2 : s ≤ r₀ / 2 := hs.2
      linarith
    have hγ_smooth : ∀ s ∈ Icc 0 r₁, ContMDiffAt 𝓘(ℝ) I 1 γ s := by
      intro s hs
      exact ((hgeo.isGeodesicCurveOn.contMDiffOn s (hsub_geo hs)).contMDiffAt
        (hgeo_open.mem_nhds (hsub_geo hs))).of_le (by simp)
    have hγ_speed : ∀ s ∈ Icc 0 r₁, ‖TauCeti.Manifold.curveVelocity I γ s‖ ≤ (1 : ℝ≥0) := by
      intro s hs
      have hsq : ‖TauCeti.Manifold.curveVelocity I γ s‖ ^ 2 = ‖w‖ ^ 2 := by
        simpa only [real_inner_self_eq_norm_sq] using
          TauCeti.Manifold.inner_curveVelocity_maximalGeodesic_self (hsub_geo hs)
      rw [hnw, one_pow] at hsq
      have hnorm_one : ‖TauCeti.Manifold.curveVelocity I γ s‖ = 1 := by
        nlinarith [norm_nonneg (TauCeti.Manifold.curveVelocity I γ s)]
      exact le_of_eq hnorm_one
    have hlip_γ : LipschitzOnWith 1 γ (Icc 0 r₁) :=
      TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
        ordConnected_Icc hγ_smooth hγ_speed
    have hdist_γ : ∀ s ∈ Ioo 0 r₁, dist y (γ s) ≤ s := by
      intro s hs
      have hd := hlip_γ.dist_le_mul 0 (left_mem_Icc.mpr (le_of_lt hr₁)) s (Ioo_subset_Icc_self hs)
      rw [hγ0, NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg,
        abs_of_pos hs.1] at hd
      exact hd
    have hderiv_max := hasDerivAt_comp_geodesic_zero hgeo hgeo_nhds
      ((hu y).mdifferentiableAt one_ne_zero)
    rw [← TauCeti.Manifold.inner_mgradient] at hderiv_max
    have hinner_vw : ⟪v, w⟫_ℝ = ‖v‖ := by
      dsimp [w]
      rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
        inv_mul_cancel_left₀ (ne_of_gt hnv)]
    rw [hinner_vw] at hderiv_max
    have hslope_tendsto : Tendsto (fun s : ℝ ↦ (u (γ s) - u (γ 0)) / s) (𝓝[>] 0) (𝓝 ‖v‖) := by
      refine hderiv_max.tendsto_slope_zero_right.congr fun s ↦ ?_
      simp [γ, smul_eq_mul, div_eq_inv_mul]
    have hslope_le : ∀ᶠ s : ℝ in 𝓝[>] 0, (u (γ s) - u (γ 0)) / s ≤ δ := by
      filter_upwards [Ioo_mem_nhdsGT hr₁] with s hs
      rw [hγ0]
      have h1 : u (γ s) - u y ≤ δ * s :=
        (hu_lip (γ s)).trans (mul_le_mul_of_nonneg_left (hdist_γ s hs) (le_of_lt hδ))
      rw [div_le_iff₀ hs.1]
      linarith
    have hnorm_le : ‖v‖ ≤ δ := le_of_tendsto hslope_tendsto hslope_le
    have hδ_le : δ ≤ ε / 2 := min_le_right _ _
    linarith

/-- **Incomplete-manifold counterexample to Ekeland gradient localization**: on the punctured
Euclidean space $\mathbb{R}^m \setminus \{0\}$ ($m \ge 1$), the smooth bounded function
$u(x) = \exp(-\|x\|)$ satisfies $\sup_{x \neq 0} u(x) = 1$, yet for $\eta = e^{-1} < 1$ and
$\varepsilon = e^{-1} > 0$, no point $x \neq 0$ satisfies both $u(x) > \eta$ and
$\|\nabla u(x)\| < \varepsilon$. -/
theorem gradSuperlevelSet_empty_punctured_euclidean {m : ℕ} (hm : 1 ≤ m) :
    let u : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ Real.exp (-‖x‖)
    ContDiffOn ℝ ∞ u {x | x ≠ 0} ∧
      sSup (u '' {x | x ≠ 0}) = 1 ∧
      Real.exp (-1) < 1 ∧ 0 < Real.exp (-1) ∧
      {x : EuclideanSpace ℝ (Fin m) |
        x ≠ 0 ∧ Real.exp (-1) < u x ∧ ‖fderiv ℝ u x‖ < Real.exp (-1)} = ∅ := by
  intro u
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congrArg norm h
    simp [he₀_norm] at this
  have hu_cd : ContDiffOn ℝ ∞ u {x | x ≠ 0} := by
    refine Real.contDiff_exp.comp_contDiffOn (ContDiffOn.neg ?_)
    intro x hx
    exact (contDiffAt_norm ℝ hx).contDiffWithinAt
  refine ⟨hu_cd, ?_, ?_, Real.exp_pos (-1), ?_⟩
  · refine le_antisymm ?_ ?_
    · refine csSup_le ⟨u e₀, e₀, he₀_ne, rfl⟩ ?_
      rintro _ ⟨x, _, rfl⟩
      simp [u]
    · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      set t := min (1 : ℝ) (δ / 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hδ)
      have hvec_ne : t • e₀ ≠ 0 := smul_ne_zero (ne_of_gt ht_pos) he₀_ne
      have hvec_norm : ‖t • e₀‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one]
      have hbove : 1 - t ≤ u (t • e₀) := by
        dsimp [u]
        rw [hvec_norm]
        linarith [Real.add_one_le_exp (-t)]
      have hle_sup : u (t • e₀) ≤ sSup (u '' {x | x ≠ 0}) := by
        refine le_csSup ⟨1, ?_⟩ ⟨t • e₀, hvec_ne, rfl⟩
        rintro _ ⟨z, _, rfl⟩
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg z))
      have ht_le : t ≤ δ / 2 := min_le_right _ _
      linarith
  · exact Real.exp_lt_one_iff.mpr (by norm_num)
  · ext x
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨hx_ne, hu_gt, hgrad_lt⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hx_lt_one : ‖x‖ < 1 := by
      have h := Real.exp_lt_exp.mp hu_gt
      linarith
    set dir : EuclideanSpace ℝ (Fin m) := ‖x‖⁻¹ • x
    have hdir_norm : ‖dir‖ = 1 := by
      dsimp [dir]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (ne_of_gt hx_pos)]
    have hc_deriv : HasDerivAt (fun t : ℝ ↦ t • dir) dir ‖x‖ := by
      simpa using (hasDerivAt_id' ‖x‖).smul_const dir
    have hc_at : (‖x‖ : ℝ) • dir = x := by
      dsimp [dir]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hx_pos), one_smul]
    have hu_diff : DifferentiableAt ℝ u x :=
      ((hu_cd x hx_ne).contDiffAt (isOpen_ne.mem_nhds hx_ne)).differentiableAt (by simp)
    have hcomp_deriv : HasDerivAt (u ∘ fun t : ℝ ↦ t • dir) (fderiv ℝ u x dir) ‖x‖ := by
      have h1 : DifferentiableAt ℝ u (‖x‖ • dir) := by rwa [hc_at]
      simpa only [hc_at] using h1.hasFDerivAt.comp_hasDerivAt ‖x‖ hc_deriv
    have hcomp_eq : (u ∘ fun t : ℝ ↦ t • dir) =ᶠ[𝓝 ‖x‖] fun t : ℝ ↦ Real.exp (-t) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with t (ht : 0 < t)
      simp only [Function.comp_apply, u, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hdir_norm,
        mul_one]
    have hexp_deriv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-‖x‖)) ‖x‖ := by
      simpa using (hasDerivAt_id' ‖x‖).neg.exp
    have hfderiv_dir : fderiv ℝ u x dir = -Real.exp (-‖x‖) :=
      hcomp_deriv.unique (hexp_deriv.congr_of_eventuallyEq hcomp_eq)
    have hle_op : Real.exp (-‖x‖) ≤ ‖fderiv ℝ u x‖ := by
      calc Real.exp (-‖x‖) = ‖-Real.exp (-‖x‖)‖ := by
            rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
        _ = ‖fderiv ℝ u x dir‖ := by rw [hfderiv_dir]
        _ ≤ ‖fderiv ℝ u x‖ * ‖dir‖ := (fderiv ℝ u x).le_opNorm dir
        _ = ‖fderiv ℝ u x‖ := by rw [hdir_norm, mul_one]
    have hgt_exp : Real.exp (-1) < Real.exp (-‖x‖) := Real.exp_lt_exp.mpr (by linarith)
    linarith

/-! ### 2. Weak, Strong, and Open Weak Maximum Principles at Infinity -/

/-- The **weak maximum principle at infinity** $(\mathrm{WMP}_\infty)$ for
$(b l)^{-1}\Delta_\varphi$: for every non-constant locally Lipschitz bounded-above
$u \colon M \to \mathbb{R}$, every $\eta < \sup_M u$, and every $K \in \mathbb{R}$, if $u$ solves
$\Delta_\varphi u \ge K b(x) l(\|\nabla u\|)$ weakly on $\Omega_\eta(u)$, then $K \le 0$. -/
def HasWeakMaxPrincipleAtInfty (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (φ : ℝ → ℝ) (b : M → ℝ) (l : ℝ → ℝ) : Prop :=
  ∀ (u : M → ℝ) (η K : ℝ),
    LocallyLipschitz u →
    (∃ x y : M, u x ≠ u y) →
    BddAbove (range u) →
    η < sSup (range u) →
    IsWeakPhiSubsolutionOn I φ b (fun _ ↦ K) l (superlevelSet u η) u →
    K ≤ 0

theorem hasWeakMaxPrincipleAtInfty_def (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (φ : ℝ → ℝ) (b : M → ℝ) (l : ℝ → ℝ) :
    HasWeakMaxPrincipleAtInfty I φ b l =
      (∀ (u : M → ℝ) (η K : ℝ),
        LocallyLipschitz u →
        (∃ x y : M, u x ≠ u y) →
        BddAbove (range u) →
        η < sSup (range u) →
        IsWeakPhiSubsolutionOn I φ b (fun _ ↦ K) l (superlevelSet u η) u →
        K ≤ 0) := by
  rfl

/-- The **strong maximum principle at infinity** $(\mathrm{SMP}_\infty)$ for
$(b l)^{-1}\Delta_\varphi$: for every non-constant $u \in C^1(M)$ bounded above, every
$\eta < \sup_M u$, and every $\varepsilon > 0$, $\Omega_{\eta,\varepsilon}(u)$ is nonempty and any
constant $K$ with $\Delta_\varphi u \ge K b(x) l(\|\nabla u\|)$ weakly on
$\Omega_{\eta,\varepsilon}(u)$ satisfies $K \le 0$. -/
def HasStrongMaxPrincipleAtInfty (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (φ : ℝ → ℝ) (b : M → ℝ) (l : ℝ → ℝ) : Prop :=
  ∀ (u : M → ℝ) (η ε : ℝ),
    ContMDiff I 𝓘(ℝ) 1 u →
    (∃ x y : M, u x ≠ u y) →
    BddAbove (range u) →
    η < sSup (range u) →
    0 < ε →
    (gradSuperlevelSet I u η ε).Nonempty ∧
      ∀ K : ℝ, IsWeakPhiSubsolutionOn I φ b (fun _ ↦ K) l (gradSuperlevelSet I u η ε) u → K ≤ 0

theorem hasStrongMaxPrincipleAtInfty_def (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (φ : ℝ → ℝ) (b : M → ℝ) (l : ℝ → ℝ) :
    HasStrongMaxPrincipleAtInfty I φ b l =
      (∀ (u : M → ℝ) (η ε : ℝ),
        ContMDiff I 𝓘(ℝ) 1 u →
        (∃ x y : M, u x ≠ u y) →
        BddAbove (range u) →
        η < sSup (range u) →
        0 < ε →
        (gradSuperlevelSet I u η ε).Nonempty ∧
          ∀ K : ℝ, IsWeakPhiSubsolutionOn I φ b (fun _ ↦ K) l (gradSuperlevelSet I u η ε) u →
            K ≤ 0) := by
  rfl

/-- The **open weak maximum principle at infinity** $(\mathrm{OWMP}_\infty)$ for
$(b l)^{-1}\Delta_\varphi$: for every $f \in C(\mathbb{R})$, every open $\Omega \subseteq M$ with
nonempty frontier, and every $u \in C(\overline{\Omega})$ locally Lipschitz on $\Omega$ with
$\sup_\Omega u < \infty$ solving $\Delta_\varphi u \ge b(x) f(u) l(\|\nabla u\|)$ weakly on
$\Omega$, either $\sup_\Omega u = \sup_{\partial \Omega} u$ or $f(\sup_\Omega u) \le 0$. -/
def HasOpenWeakMaxPrincipleAtInfty (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (φ : ℝ → ℝ) (b : M → ℝ) (l : ℝ → ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) (Ω : Set M) (u : M → ℝ),
    Continuous f →
    IsOpen Ω →
    (frontier Ω).Nonempty →
    ContinuousOn u (closure Ω) →
    IsLocallyLipschitzOn Ω u →
    BddAbove (u '' Ω) →
    IsWeakPhiSubsolutionOn I φ b f l Ω u →
    sSup (u '' Ω) = sSup (u '' frontier Ω) ∨ f (sSup (u '' Ω)) ≤ 0

theorem hasOpenWeakMaxPrincipleAtInfty_def (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (φ : ℝ → ℝ) (b : M → ℝ) (l : ℝ → ℝ) :
    HasOpenWeakMaxPrincipleAtInfty I φ b l =
      (∀ (f : ℝ → ℝ) (Ω : Set M) (u : M → ℝ),
        Continuous f →
        IsOpen Ω →
        (frontier Ω).Nonempty →
        ContinuousOn u (closure Ω) →
        IsLocallyLipschitzOn Ω u →
        BddAbove (u '' Ω) →
        IsWeakPhiSubsolutionOn I φ b f l Ω u →
        sSup (u '' Ω) = sSup (u '' frontier Ω) ∨ f (sSup (u '' Ω)) ≤ 0) := by
  rfl

/-- Implication $(\mathrm{WMP}_\infty) \Rightarrow f(\sup_M u) \le 0$: if $(b l)^{-1}\Delta_\varphi$
satisfies `HasWeakMaxPrincipleAtInfty`, then every non-constant bounded-above locally Lipschitz
weak $\varphi$-subsolution $u$ on $M$ satisfies $f(\sup_M u) \le 0$. -/
theorem sup_reaction_nonpos_of_hasWeakMaxPrincipleAtInfty
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ}
    (hwmp : HasWeakMaxPrincipleAtInfty I φ b l)
    (hf_cont : Continuous f) (hb_nn : ∀ x : M, 0 ≤ b x) (hl_nn : ∀ t ≥ 0, 0 ≤ l t)
    {u : M → ℝ} (hu_sub : IsLocLipPhiSubsolutionOn I φ b f l univ u)
    (hu_nonconst : ∃ x y : M, u x ≠ u y) (hu_bdd : BddAbove (range u)) :
    f (sSup (range u)) ≤ 0 := by
  obtain ⟨x₁, y₁, hne⟩ := hu_nonconst
  have : Nonempty M := ⟨x₁⟩
  rw [isLocLipPhiSubsolutionOn_iff] at hu_sub
  have hu_lip : LocallyLipschitz u := isLocallyLipschitzOn_univ_iff.mp hu_sub.1
  set u_star := sSup (range u)
  by_contra hpos
  push Not at hpos
  set K := f u_star / 2
  have hK_pos : 0 < K := half_pos hpos
  have hcont_at : ContinuousAt f u_star := hf_cont.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont_at K hK_pos
  set η := u_star - δ / 2
  have hη_lt : η < u_star := by dsimp [η]; linarith
  have hΩ_open : IsOpen (superlevelSet u η) := isOpen_superlevelSet hu_lip.continuous η
  have hf_ge_K : ∀ x ∈ superlevelSet u η, K ≤ f (u x) := by
    intro x hx
    have hux_le : u x ≤ u_star := le_csSup hu_bdd (mem_range_self x)
    have hdist : dist (u x) u_star < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hux_le)]
      have hgt : u_star - δ / 2 < u x := hx
      linarith
    have hlt := hclose hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1, show f u_star - K = K by dsimp [K]; ring]
  have hf_pos_on : ∀ x ∈ superlevelSet u η, 0 < f (u x) :=
    fun x hx ↦ lt_of_lt_of_le hK_pos (hf_ge_K x hx)
  have hsub_K : IsWeakPhiSubsolutionOn I φ b (fun _ ↦ K) l (superlevelSet u η) u :=
    (hu_sub.2.mono (subset_univ _)).of_const_le_reaction hΩ_open
      (hf_cont.comp hu_lip.continuous).continuousOn
      (fun x _ ↦ hb_nn x) hl_nn hf_pos_on hf_ge_K
  exact not_le_of_gt hK_pos (hwmp u η K hu_lip ⟨x₁, y₁, hne⟩ hu_bdd hη_lt hsub_K)

/-- Implication $(f(\sup_M u) \le 0) \Rightarrow (\mathrm{L})$: if every non-constant bounded-above
locally Lipschitz weak $\varphi$-subsolution satisfies $f(\sup_M u) \le 0$, and $f > 0$ on
$(0, \infty)$, then `HasLiouvilleProperty I φ b f l` holds. -/
theorem hasLiouvilleProperty_of_sup_reaction_nonpos
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t)
    (hsup : ∀ u : M → ℝ, IsLocLipPhiSubsolutionOn I φ b f l univ u →
      (∃ x y : M, u x ≠ u y) → BddAbove (range u) → f (sSup (range u)) ≤ 0) :
    HasLiouvilleProperty I φ b f l := by
  rw [hasLiouvilleProperty_def]
  intro u hu hnn hbdd x y
  by_contra hne
  have : Nonempty M := ⟨x⟩
  have hsup_pos : 0 < sSup (range u) := by
    have hmax_pos : 0 < max (u x) (u y) := by
      rcases eq_or_lt_of_le (hnn x) with hx0 | hx_pos
      · have hy_ne : u y ≠ 0 := by intro hy0; exact hne (hx0.symm.trans hy0.symm)
        exact lt_of_lt_of_le (lt_of_le_of_ne (hnn y) hy_ne.symm) (le_max_right _ _)
      · exact lt_of_lt_of_le hx_pos (le_max_left _ _)
    refine lt_of_lt_of_le hmax_pos ?_
    exact max_le (le_csSup hbdd (mem_range_self x)) (le_csSup hbdd (mem_range_self y))
  exact not_le_of_gt (hf_pos _ hsup_pos) (hsup u hu ⟨x, y, hne⟩ hbdd)

/-- Equivalence $(\mathrm{OWMP}_\infty) \Leftrightarrow (\mathrm{WMP}_\infty)$ on any preconnected
smooth Riemannian manifold when $b \ge 0$ and $l \ge 0$ on $[0, \infty)$. -/
theorem hasOpenWeakMaxPrincipleAtInfty_iff_hasWeakMaxPrincipleAtInfty
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [PreconnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {l : ℝ → ℝ}
    (hb_nn : ∀ x : M, 0 ≤ b x) (hl_nn : ∀ t ≥ 0, 0 ≤ l t) :
    HasOpenWeakMaxPrincipleAtInfty I φ b l ↔ HasWeakMaxPrincipleAtInfty I φ b l := by
  constructor
  · intro howmp u η₀ K hu_lip ⟨x₁, y₁, hne⟩ hu_bdd hη₀ hsub_η₀
    by_contra hK_pos
    push Not at hK_pos
    have : Nonempty M := ⟨x₁⟩
    set u_star := sSup (range u)
    obtain ⟨x_low, hx_low⟩ : ∃ z : M, u z < u_star := by
      by_contra hall
      push Not at hall
      have h1 : u x₁ = u_star := le_antisymm (le_csSup hu_bdd (mem_range_self x₁)) (hall x₁)
      have h2 : u y₁ = u_star := le_antisymm (le_csSup hu_bdd (mem_range_self y₁)) (hall y₁)
      exact hne (h1.trans h2.symm)
    set η := (max η₀ (u x_low) + u_star) / 2
    have hmax_lt : max η₀ (u x_low) < u_star := max_lt hη₀ hx_low
    have hη_gt₀ : η₀ < η := by
      dsimp [η]
      linarith [le_max_left η₀ (u x_low)]
    have hη_gt_low : u x_low < η := by
      dsimp [η]
      linarith [le_max_right η₀ (u x_low)]
    have hη_lt : η < u_star := by
      dsimp [η]
      linarith
    set Ω := superlevelSet u η
    have hΩ_open : IsOpen Ω := isOpen_superlevelSet hu_lip.continuous η
    obtain ⟨_, ⟨x_hi, rfl⟩, hx_hi⟩ := exists_lt_of_lt_csSup (range_nonempty u) hη_lt
    have hΩ_ne_univ : Ω ≠ univ := by
      intro heq
      have hmem : x_low ∈ Ω := heq ▸ mem_univ x_low
      exact not_lt_of_ge (le_of_lt hη_gt_low) hmem
    have hfront_ne : (frontier Ω).Nonempty := by
      by_contra hemp
      have hfr_eq : frontier Ω = ∅ := not_nonempty_iff_eq_empty.mp hemp
      have hcl_sub : closure Ω ⊆ Ω := by
        intro z hz
        by_contra hz_not
        have hz_fr : z ∈ frontier Ω :=
          ⟨hz, fun hint ↦ hz_not (interior_subset hint)⟩
        rw [hfr_eq] at hz_fr
        exact hz_fr
      have hclopen : IsClopen Ω := ⟨isClosed_of_closure_subset hcl_sub, hΩ_open⟩
      have huniv_sub : univ ⊆ Ω :=
        isPreconnected_univ.subset_isClopen hclopen ⟨x_hi, mem_univ x_hi, hx_hi⟩
      exact hΩ_ne_univ (Subset.antisymm (subset_univ Ω) huniv_sub)
    have hbdd_Ω : BddAbove (u '' Ω) := hu_bdd.mono (image_subset_range u Ω)
    have hsub_Ω : IsWeakPhiSubsolutionOn I φ b (fun _ ↦ K) l Ω u :=
      hsub_η₀.mono fun z (hz : η < u z) ↦ lt_trans hη_gt₀ hz
    have hlip_Ω : IsLocallyLipschitzOn Ω u :=
      (isLocallyLipschitzOn_univ_iff.mpr hu_lip).mono (subset_univ _)
    have hres := howmp (fun _ ↦ K) Ω u continuous_const hΩ_open hfront_ne
      hu_lip.continuous.continuousOn hlip_Ω hbdd_Ω hsub_Ω
    rcases hres with hsup_eq | hK_le
    · have hfront_eq_η : ∀ z ∈ frontier Ω, u z = η := by
        intro z hz
        have hle_z : u z ≤ η := by
          by_contra hgt
          push Not at hgt
          have hz_mem : z ∈ interior Ω := hΩ_open.interior_eq.symm ▸ hgt
          exact hz.2 hz_mem
        have hge_z : η ≤ u z := by
          have hcl : u '' closure Ω ⊆ closure (u '' Ω) :=
            image_closure_subset_closure_image hu_lip.continuous
          have hmem_cl : u z ∈ closure (u '' Ω) := hcl ⟨z, hz.1, rfl⟩
          have hsub_ici : closure (u '' Ω) ⊆ Ici η :=
            closure_minimal (by rintro _ ⟨w, hw, rfl⟩; exact le_of_lt hw) isClosed_Ici
          exact hsub_ici hmem_cl
        exact le_antisymm hle_z hge_z
      obtain ⟨z₀, hz₀⟩ := hfront_ne
      have hsup_front : sSup (u '' frontier Ω) = η := by
        have himg : u '' frontier Ω = {η} := by
          ext val
          simp only [mem_image, mem_singleton_iff]
          exact ⟨by rintro ⟨z, hz, rfl⟩; exact hfront_eq_η z hz,
            fun hval ↦ ⟨z₀, hz₀, (hfront_eq_η z₀ hz₀).trans hval.symm⟩⟩
        rw [himg, csSup_singleton]
      have hsup_Ω_gt : η < sSup (u '' Ω) :=
        lt_of_lt_of_le hx_hi (le_csSup hbdd_Ω ⟨x_hi, hx_hi, rfl⟩)
      linarith
    · linarith
  · intro hwmp f Ω u hf_cont hΩ_open hfront_ne hu_cl hu_lip hbdd_Ω hsub_Ω
    by_cases hsup_eq : sSup (u '' Ω) = sSup (u '' frontier Ω)
    · exact Or.inl hsup_eq
    · right
      have hΩ_ne : Ω.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty.mp hemp, frontier_empty] at hfront_ne
        exact not_nonempty_empty hfront_ne
      obtain ⟨z₀, hz₀⟩ := hfront_ne
      obtain ⟨x_any, hx_any⟩ := hΩ_ne
      have : Nonempty M := ⟨x_any⟩
      have hcl_le : ∀ z ∈ closure Ω, u z ≤ sSup (u '' Ω) := by
        intro z hz
        by_contra hgt
        push Not at hgt
        have hc := (hu_cl z hz).eventually (lt_mem_nhds hgt)
        rw [eventually_nhdsWithin_iff] at hc
        obtain ⟨V, hV_sub, hV_open, hzV⟩ := _root_.mem_nhds_iff.mp hc
        obtain ⟨w, hwV, hwΩ⟩ := mem_closure_iff.mp hz V hV_open hzV
        exact not_lt_of_ge (le_csSup hbdd_Ω ⟨w, hwΩ, rfl⟩) (hV_sub hwV (subset_closure hwΩ))
      have hbdd_front : BddAbove (u '' frontier Ω) := by
        refine ⟨sSup (u '' Ω), ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact hcl_le z hz.1
      have hfront_le_Ω : sSup (u '' frontier Ω) ≤ sSup (u '' Ω) := by
        refine csSup_le ⟨u z₀, z₀, hz₀, rfl⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        exact hcl_le z hz.1
      have hfront_lt_Ω : sSup (u '' frontier Ω) < sSup (u '' Ω) :=
        lt_of_le_of_ne hfront_le_Ω (Ne.symm hsup_eq)
      by_contra hf_pos
      push Not at hf_pos
      set M_sup := sSup (u '' Ω)
      set B_sup := sSup (u '' frontier Ω)
      set K := f M_sup / 2
      have hK_pos : 0 < K := half_pos hf_pos
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt K hK_pos
      set η := max ((B_sup + M_sup) / 2) (M_sup - δ / 2)
      have hη_gt_B : B_sup < η := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hη_lt_M : η < M_sup := max_lt (by linarith) (by linarith)
      let w : M → ℝ := fun x ↦ η + Ω.indicator (fun z ↦ max (u z - η) 0) x
      have hw_mem : ∀ z ∈ Ω, w z = max (u z) η := by
        intro z hz
        dsimp only [w]
        rw [Set.indicator_of_mem hz]
        rcases le_total η (u z) with hle | hle
        · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_left hle]
          ring
        · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_right hle]
          ring
      have hw_notMem : ∀ z ∉ Ω, w z = η := by
        intro z hz
        dsimp only [w]
        rw [Set.indicator_of_notMem hz, add_zero]
      have hw_lip : LocallyLipschitz w := by
        rw [isLocallyLipschitzOn_def] at hu_lip
        intro x
        by_cases hxΩ : x ∈ Ω
        · obtain ⟨L, U, hU, hlip_U⟩ := hu_lip x hxΩ
          rw [nhdsWithin_eq_nhds.mpr (hΩ_open.mem_nhds hxΩ)] at hU
          refine ⟨L, U ∩ Ω, Filter.inter_mem hU (hΩ_open.mem_nhds hxΩ), ?_⟩
          have h1 : LipschitzOnWith L u (U ∩ Ω) := hlip_U.mono inter_subset_left
          refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
          have hd := h1.dist_le_mul a ha b hb
          rw [hw_mem a ha.2, hw_mem b hb.2]
          simp only [Real.dist_eq] at hd ⊢
          exact (abs_max_sub_max_le_max _ _ _ _).trans (by simpa using hd)
        · by_cases hx_cl : x ∈ closure Ω
          · have hx_fr : x ∈ frontier Ω := ⟨hx_cl, fun hint ↦ hxΩ (interior_subset hint)⟩
            have hux_lt : u x < η :=
              lt_of_le_of_lt (le_csSup hbdd_front ⟨x, hx_fr, rfl⟩) hη_gt_B
            have hc := (hu_cl x hx_cl).eventually (gt_mem_nhds hux_lt)
            rw [eventually_nhdsWithin_iff] at hc
            refine ⟨0, {z : M | z ∈ closure Ω → u z < η}, hc, ?_⟩
            intro a ha b hb
            have hwa : w a = η := by
              by_cases haΩ : a ∈ Ω
              · rw [hw_mem a haΩ]
                exact max_eq_right (le_of_lt (ha (subset_closure haΩ)))
              · exact hw_notMem a haΩ
            have hwb : w b = η := by
              by_cases hbΩ : b ∈ Ω
              · rw [hw_mem b hbΩ]
                exact max_eq_right (le_of_lt (hb (subset_closure hbΩ)))
              · exact hw_notMem b hbΩ
            rw [hwa, hwb]
            simp
          · refine ⟨0, (closure Ω)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx_cl, ?_⟩
            intro a ha b hb
            have ha_not : a ∉ Ω := fun hm ↦ ha (subset_closure hm)
            have hb_not : b ∉ Ω := fun hm ↦ hb (subset_closure hm)
            rw [hw_notMem a ha_not, hw_notMem b hb_not]
            simp
      have himg_ne : (u '' Ω).Nonempty := ⟨u x_any, x_any, hx_any, rfl⟩
      obtain ⟨_, ⟨x_hi, hx_hi_Ω, rfl⟩, hx_hi_gt⟩ := exists_lt_of_lt_csSup himg_ne hη_lt_M
      have hw_nonconst : ∃ a b : M, w a ≠ w b := by
        refine ⟨x_hi, z₀, ?_⟩
        have hz₀_not : z₀ ∉ Ω := fun hm ↦ hz₀.2 (hΩ_open.interior_eq.symm ▸ hm)
        rw [hw_mem x_hi hx_hi_Ω, max_eq_left (le_of_lt hx_hi_gt), hw_notMem z₀ hz₀_not]
        exact ne_of_gt hx_hi_gt
      have hw_bdd : BddAbove (range w) := by
        refine ⟨M_sup, ?_⟩
        rintro _ ⟨z, rfl⟩
        by_cases hzΩ : z ∈ Ω
        · rw [hw_mem z hzΩ]
          exact max_le (le_csSup hbdd_Ω ⟨z, hzΩ, rfl⟩) (le_of_lt hη_lt_M)
        · rw [hw_notMem z hzΩ]
          exact le_of_lt hη_lt_M
      have hw_sup : sSup (range w) = M_sup := by
        refine le_antisymm ?_ ?_
        · refine csSup_le (range_nonempty w) ?_
          rintro _ ⟨z, rfl⟩
          by_cases hzΩ : z ∈ Ω
          · rw [hw_mem z hzΩ]
            exact max_le (le_csSup hbdd_Ω ⟨z, hzΩ, rfl⟩) (le_of_lt hη_lt_M)
          · rw [hw_notMem z hzΩ]
            exact le_of_lt hη_lt_M
        · refine csSup_le himg_ne ?_
          rintro _ ⟨z, hzΩ, rfl⟩
          calc u z ≤ max (u z) η := le_max_left _ _
            _ = w z := (hw_mem z hzΩ).symm
            _ ≤ sSup (range w) := le_csSup hw_bdd (mem_range_self z)
      have hset_eq : superlevelSet w η = {z ∈ Ω | η < u z} := by
        ext z
        by_cases hzΩ : z ∈ Ω
        · simp [superlevelSet, hw_mem z hzΩ, hzΩ]
        · simp [superlevelSet, hw_notMem z hzΩ, hzΩ]
      have hopen_sw : IsOpen (superlevelSet w η) := isOpen_superlevelSet hw_lip.continuous η
      have hw_eq_u_nhds : ∀ z ∈ superlevelSet w η, w =ᶠ[𝓝 z] u := by
        intro z hz
        filter_upwards [hopen_sw.mem_nhds hz] with y hy
        rw [hset_eq] at hy
        exact (hw_mem y hy.1).trans (max_eq_left (le_of_lt hy.2))
      have hf_ge_K : ∀ z ∈ superlevelSet w η, K ≤ f (u z) := by
        intro z hz
        rw [hset_eq] at hz
        have huz_le : u z ≤ M_sup := le_csSup hbdd_Ω ⟨z, hz.1, rfl⟩
        have hgt_δ : M_sup - δ / 2 ≤ η := le_max_right _ _
        have hdist : dist (u z) M_sup < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huz_le)]
          linarith [hz.2]
        have hlt := hclose hdist
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).1, show f M_sup - K = K by dsimp [K]; ring]
      have hsub_u_K : IsWeakPhiSubsolutionOn I φ b (fun _ ↦ K) l (superlevelSet w η) u :=
        (hsub_Ω.mono fun z hz ↦ ((hset_eq ▸ hz : z ∈ {z ∈ Ω | η < u z}).1)).of_const_le_reaction
          hopen_sw
          (hf_cont.comp_continuousOn (hu_cl.mono fun z hz ↦
            subset_closure ((hset_eq ▸ hz : z ∈ {z ∈ Ω | η < u z}).1)))
          (fun z _ ↦ hb_nn z) hl_nn
          (fun z hz ↦ lt_of_lt_of_le hK_pos (hf_ge_K z hz)) hf_ge_K
      have hsub_w_K : IsWeakPhiSubsolutionOn I φ b (fun _ ↦ K) l (superlevelSet w η) w := by
        rw [isWeakPhiSubsolutionOn_def] at hsub_u_K ⊢
        intro ψ hψ
        obtain ⟨hi1, hi2, hineq⟩ := hsub_u_K ψ hψ
        rw [isSmoothBumpIn_iff] at hψ
        have hgrad_congr : ∀ z : M, z ∈ tsupport ψ →
            TauCeti.Manifold.mgradient I w z = TauCeti.Manifold.mgradient I u z := by
          intro z hz_supp
          have hz_sw : z ∈ superlevelSet w η := hψ.2.2.1 hz_supp
          apply ext_inner_right ℝ
          intro v
          rw [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient,
            (hw_eq_u_nhds z hz_sw).mvfderiv_eq]
        have hfun1 : (fun z : M ↦
            ⟪EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I w z),
              TauCeti.Manifold.mgradient I ψ z⟫_ℝ) =
            fun z : M ↦
              ⟪EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u z),
                TauCeti.Manifold.mgradient I ψ z⟫_ℝ := by
          ext z
          by_cases hgrad_ψ : TauCeti.Manifold.mgradient I ψ z = 0
          · simp [hgrad_ψ]
          · have hz_supp : z ∈ tsupport ψ := by
              by_contra hnot
              have hev : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
              apply hgrad_ψ
              rw [TauCeti.Manifold.mgradient_eq_zero_iff, hev.mvfderiv_eq, mvfderiv_zero]
            rw [hgrad_congr z hz_supp]
        have hfun2 : (fun z : M ↦ ψ z * (b z * K * l ‖TauCeti.Manifold.mgradient I w z‖)) =
            fun z : M ↦ ψ z * (b z * K * l ‖TauCeti.Manifold.mgradient I u z‖) := by
          ext z
          by_cases hψ0 : ψ z = 0
          · simp [hψ0]
          · rw [hgrad_congr z (subset_tsupport ψ hψ0)]
        rw [hfun1, hfun2]
        exact ⟨hi1, hi2, hineq⟩
      have hK_nonpos := hwmp w η K hw_lip hw_nonconst hw_bdd (hw_sup ▸ hη_lt_M) hsub_w_K
      linarith

end Riemannian

end
