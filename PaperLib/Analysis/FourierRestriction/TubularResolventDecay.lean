module

public import PaperLib.Analysis.FourierRestriction.ShearResolvent
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Tubular Principal-Value and Limiting-Absorption Oscillatory Decay

Establishes pointwise limiting absorption and far-field oscillatory decay $O((1 + \|x\|)^{-k/2})$
for regularized resolvent oscillatory integrals supported in a tubular neighborhood of a compact
regular level hypersurface $M = F^{-1}(0) \subset \mathbb{R}^N$ ($N \ge 2$) with at least
$k \ge 1$ nonzero principal curvatures everywhere.

## Main declarations

* Re-exports `PaperLib.Analysis.FourierRestriction.ShearResolvent` (signed and symmetric
  resolvent integrals, shear coordinates, Hadamard factorization, and local shear estimates).
* `EuclideanSpace.exists_tubular_resolvent_limiting_absorption_decay`: pointwise limiting
  absorption as $\varepsilon \to 0^+$ with exact Sokhotski--Plemelj surface-measure residue and
  far-field decay $O((1 + \|x\|)^{-k/2})$.
* `EuclideanSpace.unitSphere_tubularResolvent_decay` (positive witness on $S^{N-1}$) and
  `EuclideanSpace.hyperplane_tubularResolvent_no_decay` (negative witness on a hyperplane).

## Implementation notes

Around each $\xi_0 \in M$, measure-preserving shear coordinates
$(y, v) \mapsto \xi_0 + Q(y, \phi_0(y) + v)$ give the Hadamard factorization
$F(\xi_0 + Q(y, \phi_0(y) + v)) = v \, q(y, v)$ ($q > 0$ smooth) with vertical phase $x_N v$
strictly linear in $v$, avoiding any artificial Hölder-in-level regularity hypothesis and directly
combining `MeasureTheory.cauchyPV_oscillatory_div_of_contDiff_eq` with
`Microlocal.exists_norm_graphOscillatoryIntegral_le`.
-/

@[expose] public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

namespace EuclideanSpace

/-! ### Section 1: Local Chart Limiting Absorption and Decay -/

section LocalChart

private lemma contDiff_mul_of_tsupport_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {χ : E → ℝ} {f : E → F} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ (fun x ↦ χ x • f x) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hnot : x ∉ tsupport χ := fun h ↦ hx (hsupp h)
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private lemma deriv_prod_snd_eq {E' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E' × ℝ → F} {y : E'} {t : ℝ}
    (hf : DifferentiableAt ℝ f (y, t)) :
    deriv (fun u : ℝ ↦ f (y, u)) t = fderiv ℝ f (y, t) ((0 : E'), (1 : ℝ)) := by
  have h1 : HasFDerivAt (fun u : ℝ ↦ (y, u)) (ContinuousLinearMap.inr ℝ E' ℝ) t :=
    (hasFDerivAt_const y t).prodMk (hasFDerivAt_id t)
  simpa [Function.comp_def] using (hf.hasFDerivAt.comp t h1).hasDerivAt.deriv

private lemma exists_local_tubular_resolvent_decay {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    {ξ₀ : EuclideanSpace ℝ (Fin N)} (hξ₀ : F ξ₀ = 0) (hreg : gradient F ξ₀ ≠ 0)
    (hcurv : k ≤ principalCurvatureCount F ξ₀) :
    ∃ U : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen U ∧ ξ₀ ∈ U ∧ (∀ ξ ∈ U, gradient F ξ ≠ 0) ∧
      ∀ g : EuclideanSpace ℝ (Fin N) → ℂ, ContDiff ℝ ∞ g → tsupport g ⊆ U →
        IntegrableOn (fun ξ ↦ g ξ / (‖gradient F ξ‖ : ℂ)) (F ⁻¹' {0}) μHE[N - 1] ∧
        ∃ (L_sym : EuclideanSpace ℝ (Fin N) → ℂ) (C : ℝ), 0 < C ∧
          (∀ s, s = 1 ∨ s = -1 → ∀ x : EuclideanSpace ℝ (Fin N),
            Tendsto (fun ε ↦ signedResolventOscillatoryIntegral F g s ε x) (𝓝[>] 0)
              (𝓝 (L_sym x + (s : ℂ) * (Real.pi : ℂ) * Complex.I *
                surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖gradient F ξ‖ : ℂ)) x))) ∧
          (∀ x : EuclideanSpace ℝ (Fin N), ‖L_sym x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ) / 2)) ∧
          (∀ x : EuclideanSpace ℝ (Fin N),
            ‖surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖gradient F ξ‖ : ℂ)) x‖ ≤
              C * (1 + ‖x‖) ^ (-(k : ℝ) / 2)) := by
  have hN1 : 1 ≤ N := by omega
  let E := EuclideanSpace ℝ (Fin N); let E' := EuclideanSpace ℝ (Fin (N - 1))
  obtain ⟨Q, r, δ, _, _, ϕ, hr_pos, hδ_pos, _, _, hQ_last, hϕ_cd, hϕ0, -, hF_zero, -, -, -,
    hrank_eq⟩ := exists_local_parametric_graph hN hF hξ₀ hreg
  have hϕ₀_cd : ContDiffOn ℝ ∞ (fun y : E' ↦ ϕ y 0) (ball 0 r) :=
    hϕ_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun y hy ↦ ⟨hy, ⟨by linarith, hδ_pos⟩⟩
  let bϕ : ContDiffBump (0 : E') := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  let ϕ_ext : E' → ℝ := fun y ↦ (bϕ : E' → ℝ) y * ϕ y 0
  have hϕ_ext_cd : ContDiff ℝ ∞ ϕ_ext := by
    have hsupp : tsupport (bϕ : E' → ℝ) ⊆ ball 0 r := by
      rw [bϕ.tsupport_eq]; exact closedBall_subset_ball (by dsimp [bϕ]; linarith)
    simpa [ϕ_ext] using contDiff_mul_of_tsupport_subset isOpen_ball bϕ.contDiff hsupp hϕ₀_cd
  have hϕ_ext_eq : ∀ y ∈ ball (0 : E') (r / 2), ϕ_ext y = ϕ y 0 := fun y hy ↦ by
    simp [ϕ_ext, bϕ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hϕ_ext_zero : ∀ y ∈ ball (0 : E') (r / 2),
      F (ξ₀ + Q (appendCoord (N := N) y (ϕ_ext y))) = 0 := fun y hy ↦ by
    rw [hϕ_ext_eq y hy]
    exact hF_zero y (ball_subset_ball (by linarith) hy) 0 ⟨by linarith, hδ_pos⟩
  have hϕ_ext_0 : ϕ_ext 0 = 0 := by rw [hϕ_ext_eq 0 (mem_ball_self (by positivity)), hϕ0]
  have hrank_ext : k ≤ Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (∇ ϕ_ext) 0 : E' →ₗ[ℝ] E')) := by
    have hev : ϕ_ext =ᶠ[𝓝 (0 : E')] (fun y : E' ↦ ϕ y 0) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr_pos))] with y hy
      exact hϕ_ext_eq y hy
    have hgrad_ev : ∇ ϕ_ext =ᶠ[𝓝 (0 : E')] ∇ (fun y : E' ↦ ϕ y 0) :=
      hev.eventuallyEq_nhds.mono fun z hz ↦ by simp [gradient, hz.fderiv_eq]
    rw [hgrad_ev.fderiv_eq, hrank_eq]; exact hcurv
  obtain ⟨r_sp, hr_sp_pos, _, hsp_bound⟩ := Microlocal.exists_norm_graphOscillatoryIntegral_le
    isOpen_univ (mem_univ (0 : E')) hk (hϕ_ext_cd.contDiffOn.of_le (by simp)) hrank_ext
  let S : E' × ℝ → E := shearMap ξ₀ Q ϕ_ext
  let eN : E := Q (appendCoord (N := N) 0 1)
  have heN_eq : eN = levelUnitNormal F ξ₀ := by simpa [eN, appendCoord_zero_one hN1] using hQ_last
  let q : E' × ℝ → ℝ := shearFactor F ξ₀ Q ϕ_ext
  obtain ⟨hq_cd, hF_had, hq_zero⟩ :=
    hadamard_shear_factorization hN1 hF ξ₀ Q hϕ_ext_cd hϕ_ext_zero
  have hS_cd : ContDiff ℝ ∞ S := shearMap_contDiff hN1 ξ₀ Q hϕ_ext_cd
  let c_q : ℝ := ‖∇ F ξ₀‖ / 2; have hcq_pos : 0 < c_q := half_pos (norm_pos_iff.mpr hreg)
  have hgn_cont : Continuous fun p : E' × ℝ ↦ ⟪∇ F (S p), eN⟫_ℝ :=
    ((hF.gradient_right (m := ∞) (by simp)).continuous.comp hS_cd.continuous).inner continuous_const
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hgn_cont)
    (0, 0) (by
      change c_q < ⟪∇ F (S (0, 0)), eN⟫_ℝ
      rw [show S (0, 0) = ξ₀ by simp [S, shearMap_def, hϕ_ext_0], heN_eq,
        inner_gradient_levelUnitNormal]; dsimp [c_q]; linarith [norm_pos_iff.mpr hreg])
  let r₂ : ℝ := min (min (r / 4) (r_sp / 2)) (R₀ / 2)
  have hr₂_pos : 0 < r₂ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hr₂_lt_half : r₂ < r / 2 :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hr₂_le_sp : r₂ ≤ r_sp := (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  let ρ : ℝ := R₀ / 2; have hρ_pos : 0 < ρ := by positivity
  let box_open : Set (E' × ℝ) := ball (0 : E') r₂ ×ˢ Ioo (-ρ) ρ
  let box_closed : Set (E' × ℝ) := closedBall (0 : E') r₂ ×ˢ Icc (-ρ) ρ
  have hbox_cpt : IsCompact box_closed := (isCompact_closedBall 0 r₂).prod isCompact_Icc
  have hgn_lb : ∀ p ∈ box_closed, c_q < ⟪∇ F (S p), eN⟫_ℝ := fun p hp ↦ hR₀_sub <| by
    change p ∈ ball (0 : E' × ℝ) R₀; rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt ((mem_closedBall_zero_iff.mp hp.1).trans_lt
      (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
      ((by rw [Real.norm_eq_abs, abs_le]; exact hp.2 : ‖p.2‖ ≤ ρ).trans_lt (by dsimp [ρ]; linarith))
  have hq_lb : ∀ p ∈ box_closed, c_q ≤ q p := fun p hp ↦ by
    rw [show c_q = ∫ _ : ℝ in (0 : ℝ)..1, c_q by simp]
    have hgi : IntervalIntegrable
        (fun t : ℝ ↦ ⟪∇ F (S (p.1, t * p.2)), eN⟫_ℝ) volume 0 1 :=
      (hgn_cont.comp (continuous_const.prodMk
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hgi fun t ht ↦
      (hgn_lb (p.1, t * p.2) ⟨hp.1, abs_le.mp ?_⟩).le
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg p.2)).trans (by simpa [abs_le] using hp.2)
  obtain ⟨p_max, -, hp_max⟩ := hbox_cpt.exists_isMaxOn ⟨(0, 0),
    ⟨mem_closedBall_self hr₂_pos.le, ⟨by linarith, hρ_pos.le⟩⟩⟩ hq_cd.continuous.continuousOn
  let M_q : ℝ := max (q p_max) c_q
  have hMq_ge : c_q ≤ M_q := le_max_right _ _
  have hq_ub : ∀ p ∈ box_closed, q p ≤ M_q := fun p hp ↦ (hp_max hp).trans (le_max_left _ _)
  obtain ⟨B_q, hBq_nn, hBq⟩ :=
    ((hq_cd.of_le (by simp)).contDiffOn (s := univ)).exists_nonneg_bound_iteratedFDeriv_of_isOpen
      (n := (1 : ℕ)) isOpen_univ hbox_cpt (subset_univ _)
  have h01 : ‖((0 : E'), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hq_lip : ∀ y ∈ closedBall (0 : E') r₂, ∀ v ∈ Icc (-ρ) ρ,
      |q (y, v) - q (y, 0)| ≤ B_q * |v| := fun y hy v hv ↦ by
    have hderiv_le : ∀ t ∈ Icc (-ρ) ρ, ‖deriv (fun u : ℝ ↦ q (y, u)) t‖ ≤ B_q := fun t ht ↦ by
      rw [deriv_prod_snd_eq (hq_cd.differentiable (by simp) (y, t))]
      exact ((fderiv ℝ q (y, t)).le_opNorm ((0 : E'), (1 : ℝ))).trans (by
        rw [h01, mul_one]; simpa [norm_iteratedFDeriv_one] using hBq 1 le_rfl (y, t) ⟨hy, ht⟩)
    have hdiff : ∀ t ∈ Icc (-ρ) ρ, DifferentiableAt ℝ (fun u : ℝ ↦ q (y, u)) t := fun t _ ↦
      (hq_cd.differentiable (by simp) (y, t)).comp t
        ((differentiableAt_const y).prodMk differentiableAt_id)
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le hdiff
      hderiv_le (convex_Icc (-ρ) ρ) ⟨by linarith, hρ_pos.le⟩ hv
  let hS_homeo := shearHomeomorph hN1 ξ₀ Q hϕ_ext_cd.continuous
  let U : Set E := S '' box_open
  refine ⟨U, hS_homeo.isOpenMap _ (isOpen_ball.prod isOpen_Ioo),
    ⟨(0, 0), ⟨mem_ball_self hr₂_pos, ⟨by linarith, hρ_pos⟩⟩, by simp [S, shearMap_def, hϕ_ext_0]⟩,
    fun ξ ⟨p, hp, hEq⟩ h0 ↦ by
      have hpos := hgn_lb p ⟨ball_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩
      rw [hEq, h0, inner_zero_left] at hpos; linarith,
    fun g hg_cd hg_supp ↦ ?_⟩
  have hg_cpt : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (hbox_cpt.image hS_cd.continuous) ((subset_tsupport g).trans (hg_supp.trans
      (image_mono (prod_mono ball_subset_closedBall Ioo_subset_Icc_self))))
  have hg_int : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport hg_cpt
  have hgS_supp : tsupport (g ∘ S) ⊆ box_open :=
    (tsupport_comp_subset_preimage g hS_cd.continuous).trans
      (by rw [← hS_homeo.injective.preimage_image box_open]; exact preimage_mono hg_supp)
  let A : E' × ℝ → ℂ := fun p ↦ g (S p) / (q p : ℂ)
  have hA_cd : ContDiff ℝ ∞ A := by
    rw [contDiff_iff_contDiffAt]; intro p; by_cases hp : p ∈ box_open
    · have hqne_r : q p ≠ 0 :=
        (hcq_pos.trans_le (hq_lb p ⟨ball_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩)).ne'
      have hq_inv : ContDiffAt ℝ ∞ (fun z : E' × ℝ ↦ (q z : ℂ)⁻¹) p := by
        simpa [Function.comp_def, Complex.ofReal_inv] using
          Complex.ofRealCLM.contDiff.contDiffAt.comp p (hq_cd.contDiffAt.inv hqne_r)
      simpa [A, div_eq_mul_inv] using ((hg_cd.comp hS_cd).contDiffAt).mul hq_inv
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (g ∘ S)).isOpen_compl.mem_nhds
        (fun h ↦ hp (hgS_supp h))] with z hz
      have h0 : g (S z) = 0 := image_eq_zero_of_notMem_tsupport (f := g ∘ S) hz; simp [A, h0]
  have hA_zero : ∀ p, p ∉ box_open → A p = 0 := fun p hp ↦ by
    have h0 : g (S p) = 0 := image_eq_zero_of_notMem_tsupport (f := g ∘ S) (fun h ↦ hp (hgS_supp h))
    simp [A, h0]
  let chart : E' → E := fun y ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ_ext y))
  have hchart_sub : chart '' ball (0 : E') r₂ ⊆ F ⁻¹' {0} := by
    rintro _ ⟨y, hy, rfl⟩; exact hϕ_ext_zero y (ball_subset_ball hr₂_lt_half.le hy)
  have hsupp_zero_level : ∀ ξ ∈ F ⁻¹' {0}, g ξ / (‖∇ F ξ‖ : ℂ) ≠ 0 →
      ξ ∈ chart '' ball (0 : E') r₂ := fun ξ hξ0 hne ↦ by
    obtain ⟨⟨y, v⟩, ⟨hy, hv⟩, hEq⟩ :=
      hg_supp (subset_tsupport g fun h ↦ hne (by rw [h, zero_div]))
    have hFv : v * q (y, v) = 0 := by
      have hhad := hF_had y (ball_subset_ball hr₂_lt_half.le hy) v
      have hS_eq : shearMap ξ₀ Q ϕ_ext (y, v) = ξ := hEq; rw [← hhad, hS_eq]; exact hξ0
    have hv0 : v = 0 := (mul_eq_zero.mp hFv).resolve_right
      (hcq_pos.trans_le (hq_lb (y, v) ⟨ball_subset_closedBall hy, Ioo_subset_Icc_self hv⟩)).ne'
    rw [hv0] at hEq; exact ⟨y, hy, by simpa [S, shearMap_def, chart] using hEq⟩
  have hres_eq_on : ∀ y ∈ ball (0 : E') r₂,
      (Real.sqrt (1 + ‖fderiv ℝ ϕ_ext y‖ ^ 2) : ℂ) * (g (chart y) / (‖∇ F (chart y)‖ : ℂ)) =
        A (y, 0) := fun y hy ↦ by
    have hq0_pos : 0 < ⟪∇ F (chart y), eN⟫_ℝ := by
      have hlt : c_q < ⟪∇ F (S (y, 0)), eN⟫_ℝ :=
        hgn_lb (y, 0) ⟨ball_subset_closedBall hy, ⟨by linarith, hρ_pos.le⟩⟩
      simpa [S, shearMap_def, chart] using lt_trans hcq_pos hlt
    have hgrad_eq := norm_gradient_eq_normal_mul_sqrt_graph hN1 hF ξ₀ Q hϕ_ext_cd hϕ_ext_zero
      (ball_subset_ball hr₂_lt_half.le hy) hq0_pos
    have hsqrt_ne : (Real.sqrt (1 + ‖fderiv ℝ ϕ_ext y‖ ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hgrad_eq]; change _ = g (S (y, 0)) / (shearFactor F ξ₀ Q ϕ_ext (y, 0) : ℂ)
    rw [hq_zero y, show S (y, 0) = chart y by simp [S, shearMap_def, chart]]
    push_cast; field_simp [hsqrt_ne]
  have hF0_meas : MeasurableSet (F ⁻¹' {0}) :=
    (isClosed_singleton.preimage hF.continuous).measurableSet
  have hres_int : IntegrableOn (fun ξ ↦ g ξ / (‖∇ F ξ‖ : ℂ)) (F ⁻¹' {0}) μHE[N - 1] := by
    have hchart_int : IntegrableOn (fun ξ ↦ g ξ / (‖∇ F ξ‖ : ℂ)) (chart '' ball (0 : E') r₂)
        μHE[N - 1] := by
      rw [integrableOn_localGraph_image_iff hN1 ξ₀ Q isOpen_ball.measurableSet
        (fun y _ ↦ hϕ_ext_cd.differentiable (by simp) y)]
      have hA0_int : IntegrableOn (fun y : E' ↦ A (y, 0)) (ball (0 : E') r₂) volume :=
        ((hA_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
          |>.integrableOn_compact (isCompact_closedBall 0 r₂)).mono_set ball_subset_closedBall
      exact hA0_int.congr_fun
        (fun y hy ↦ by simpa [Complex.real_smul, smul_eq_mul, chart] using (hres_eq_on y hy).symm)
        isOpen_ball.measurableSet
    have himg_meas : MeasurableSet (chart '' ball (0 : E') r₂) := by
      have himg_eq : chart '' ball (0 : E') r₂ = hS_homeo '' (ball (0 : E') r₂ ×ˢ {(0 : ℝ)}) := by
        ext ξ; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(y, 0), ⟨hy, rfl⟩, by simp [chart, hS_homeo, shearHomeomorph_apply, shearMap_def]⟩
        · rintro ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩; obtain rfl : v = 0 := hv
          exact ⟨y, hy, by simp [chart, hS_homeo, shearHomeomorph_apply, shearMap_def]⟩
      rw [himg_eq]
      exact hS_homeo.measurableEmbedding.measurableSet_image.mpr
        (isOpen_ball.measurableSet.prod (measurableSet_singleton 0))
    rw [← integrable_indicator_iff hF0_meas]
    rw [← integrable_indicator_iff himg_meas] at hchart_int
    refine hchart_int.congr (.of_forall fun ξ ↦ ?_)
    by_cases h1 : ξ ∈ chart '' ball (0 : E') r₂
    · rw [indicator_of_mem h1, indicator_of_mem (hchart_sub h1)]
    · rw [indicator_of_notMem h1]; by_cases h2 : ξ ∈ F ⁻¹' {0}
      · rw [indicator_of_mem h2]; by_contra hne; exact h1 (hsupp_zero_level ξ h2 (Ne.symm hne))
      · rw [indicator_of_notMem h2]
  have hres_sft : ∀ x : E,
      surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖∇ F ξ‖ : ℂ)) x =
        Complex.exp (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)) *
          Microlocal.graphOscillatoryIntegral ϕ_ext (fun y ↦ A (y, 0))
            (dropLastCoord (Q.symm x)) ((Q.symm x) ⟨N - 1, by omega⟩) := fun x ↦ by
    rw [surfaceFourierTransform_eq_exp_mul_graphOscillatoryIntegral hN1 Q isOpen_ball.measurableSet
      (fun y _ ↦ hϕ_ext_cd.differentiable (by simp) y) hchart_sub hsupp_zero_level hF0_meas x]
    congr 2; ext y; by_cases hy : y ∈ ball (0 : E') r₂
    · rw [indicator_of_mem hy]; exact hres_eq_on y hy
    · rw [indicator_of_notMem hy]; exact (hA_zero (y, 0) fun h ↦ hy h.1).symm
  obtain ⟨C_tot, hCtot_pos, hL_bd, hG_bd⟩ := local_shear_cauchyPV_decay hN1 Q hϕ_ext_cd
    hr₂_pos hρ_pos hr₂_le_sp hsp_bound hA_cd hA_zero
  refine ⟨hres_int, shearPVLimit hN1 ξ₀ Q ϕ_ext A, C_tot, hCtot_pos,
    fun s hs x ↦ local_shear_limiting_absorption hN1 hF Q hϕ_ext_cd hρ_pos hcq_pos hMq_ge hBq_nn
      hq_cd hq_lb hq_ub hq_lip hg_int (fun p hp ↦ hF_had p.1 (ball_subset_ball hr₂_lt_half.le hp.1)
      p.2) hgS_supp hA_cd (fun _ ↦ rfl) hA_zero hres_sft hs x,
    hL_bd, fun x ↦ by
      rw [hres_sft x, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hG_bd x⟩

end LocalChart

/-! ### Section 2: Global Tubular Limiting-Absorption and Far-Field Decay Theorem -/

section GlobalTheorem

private lemma tendsto_finset_sum_nhdsGT {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (L : ι → ℂ)
    (h : ∀ i ∈ s, Tendsto (f i) (𝓝[>] 0) (𝓝 (L i))) :
    Tendsto (fun ε ↦ ∑ i ∈ s, f i ε) (𝓝[>] 0) (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Tubular Principal-Value and Limiting-Absorption Oscillatory Decay Theorem**:
if $M = F^{-1}(0) \subset \mathbb{R}^N$ ($N \ge 2$) is a compact regular level hypersurface of a
smooth function $F$ with at least $k \ge 1$ nonzero principal curvatures everywhere, then there
exists an open tubular neighborhood $U \supseteq M$ (with $\nabla F \ne 0$ on $U$) such that for
every $g \in C_c^\infty(\mathbb{R}^N, \mathbb{C})$ with $\mathrm{supp}(g) \subseteq U$, the signed
and symmetric regularized resolvent integrals converge pointwise as $\varepsilon \to 0^+$ to
$L_s(x)$ and $L_{\mathrm{sym}}(x) = \frac{1}{2}(L_1(x) + L_{-1}(x))$, obeying the exact
Sokhotski--Plemelj surface-measure residue formula and far-field decay
$\|L_{\mathrm{sym}}(x)\|, \|L_s(x)\| \le C (1 + \|x\|)^{-k/2}$. -/
theorem exists_tubular_resolvent_limiting_absorption_decay {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hM_cpt : IsCompact (F ⁻¹' {0})) (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0)
    (hcurv : HasNonzeroPrincipalCurvatures F (F ⁻¹' {0}) k) :
    ∃ U : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen U ∧ F ⁻¹' {0} ⊆ U ∧ (∀ ξ ∈ U, gradient F ξ ≠ 0) ∧
      ∀ g : EuclideanSpace ℝ (Fin N) → ℂ,
        ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
        ∃ (L_sym : EuclideanSpace ℝ (Fin N) → ℂ)
          (L_signed : ℝ → EuclideanSpace ℝ (Fin N) → ℂ) (C : ℝ),
          0 < C ∧
          (∀ x, Tendsto (fun ε ↦ symmetricResolventOscillatoryIntegral F g ε x) (𝓝[>] 0)
            (𝓝 (L_sym x))) ∧
          (∀ s, s = 1 ∨ s = -1 → ∀ x,
            Tendsto (fun ε ↦ signedResolventOscillatoryIntegral F g s ε x) (𝓝[>] 0)
              (𝓝 (L_signed s x))) ∧
          (∀ x, L_sym x = (1 / 2 : ℂ) * (L_signed 1 x + L_signed (-1) x)) ∧
          (∀ s, s = 1 ∨ s = -1 → ∀ x,
            L_signed s x = L_sym x + (s : ℂ) * (Real.pi : ℂ) * Complex.I *
              surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖gradient F ξ‖ : ℂ)) x) ∧
          (∀ x, ‖L_sym x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ) / 2)) ∧
          (∀ s, s = 1 ∨ s = -1 → ∀ x,
            ‖L_signed s x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ) / 2)) := by
  classical
  let E := EuclideanSpace ℝ (Fin N); let M : Set E := F ⁻¹' {0}
  by_cases hM_empty : M = ∅
  · refine ⟨∅, isOpen_empty, by simp [M, hM_empty], fun _ h ↦ h.elim, fun g _ _ hg_supp ↦ ?_⟩
    have hg0 : g = 0 := funext fun ξ ↦ by_contra fun hne ↦ hg_supp (subset_tsupport g hne)
    subst hg0
    refine ⟨0, fun _ ↦ 0, 1, zero_lt_one, fun _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ ↦ by simp,
      fun _ _ x ↦ by simp [surfaceFourierTransform_def],
      fun _ ↦ by simp only [Pi.zero_apply, norm_zero, one_mul]; positivity,
      fun _ _ _ ↦ by simp only [Pi.zero_apply, norm_zero, one_mul]; positivity⟩
  have hloc := fun ξ : M ↦
    exists_local_tubular_resolvent_decay hN hk hF ξ.2 (hreg ξ.1 ξ.2) (hcurv ξ.1 ξ.2)
  let pickU : M → Set E := fun ξ ↦ (hloc ξ).choose
  have hpick_open : ∀ ξ : M, IsOpen (pickU ξ) := fun ξ ↦ (hloc ξ).choose_spec.1
  have hpick_mem : ∀ ξ : M, ξ.1 ∈ pickU ξ := fun ξ ↦ (hloc ξ).choose_spec.2.1
  have hpick_reg : ∀ ξ : M, ∀ z ∈ pickU ξ, gradient F z ≠ 0 := fun ξ ↦ (hloc ξ).choose_spec.2.2.1
  have hpick_dec := fun ξ : M ↦ (hloc ξ).choose_spec.2.2.2
  obtain ⟨t, ht_cover⟩ := hM_cpt.elim_finite_subcover pickU hpick_open
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hpick_mem ⟨x, hx⟩⟩
  let U : Set E := ⋃ ξ ∈ t, pickU ξ
  refine ⟨U, isOpen_biUnion fun ξ _ ↦ hpick_open ξ, ht_cover,
    fun z hz ↦ by obtain ⟨ξ, _, hzU⟩ := mem_iUnion₂.mp hz; exact hpick_reg ξ z hzU,
    fun g hg_cd hg_cpt hg_supp ↦ ?_⟩
  have hcover_g : tsupport g ⊆ ⋃ ξ : t, pickU ξ.1 := fun z hz ↦ by
    obtain ⟨ξ, hξt, hzU⟩ := mem_iUnion₂.mp (hg_supp hz); exact mem_iUnion.mpr ⟨⟨ξ, hξt⟩, hzU⟩
  obtain ⟨n, idx, ψ, W, _, hsupp_W, hψ_cd, hψ_cpt, hψ_supp, _, _, hψ_sum⟩ :=
    exists_smooth_partition_of_unity_of_isCompact hg_cpt.isCompact
      (fun ξ : t ↦ hpick_open ξ.1) hcover_g
  let gj : Fin n → E → ℂ := fun j z ↦ (ψ j z : ℂ) * g z
  have hgj_cd : ∀ j : Fin n, ContDiff ℝ ∞ (gj j) := fun j ↦
    (Complex.ofRealCLM.contDiff.comp (hψ_cd j)).mul hg_cd
  have hgj_int : ∀ j : Fin n, Integrable (gj j) volume := fun j ↦
    (hgj_cd j).continuous.integrable_of_hasCompactSupport
      ((hψ_cpt j).comp_left Complex.ofReal_zero |>.mul_right)
  have hgj_supp : ∀ j : Fin n, tsupport (gj j) ⊆ pickU (idx j).1 := fun j ↦
    (tsupport_mul_subset_left (f := fun z ↦ (ψ j z : ℂ)) (g := g)).trans
      ((tsupport_comp_subset Complex.ofReal_zero (ψ j)).trans (hψ_supp j))
  have hgj_sum : g = fun z ↦ ∑ j : Fin n, gj j z := funext fun z ↦ by
    by_cases hz : z ∈ tsupport g
    · simp only [gj, ← Finset.sum_mul, ← Complex.ofReal_sum, hψ_sum z (hsupp_W hz),
        Complex.ofReal_one, one_mul]
    · simp [gj, image_eq_zero_of_notMem_tsupport hz]
  have hpiece := fun j : Fin n ↦ hpick_dec (idx j).1 (gj j) (hgj_cd j) (hgj_supp j)
  let L_sym_j : Fin n → E → ℂ := fun j ↦ (hpiece j).2.choose
  let Cj : Fin n → ℝ := fun j ↦ (hpiece j).2.choose_spec.choose
  have hCj_pos : ∀ j : Fin n, 0 < Cj j := fun j ↦ (hpiece j).2.choose_spec.choose_spec.1
  have hlim_j := fun j : Fin n ↦ (hpiece j).2.choose_spec.choose_spec.2.1
  have hLsym_bd_j := fun j : Fin n ↦ (hpiece j).2.choose_spec.choose_spec.2.2.1
  have hres_bd_j := fun j : Fin n ↦ (hpiece j).2.choose_spec.choose_spec.2.2.2
  let L_sym : E → ℂ := fun x ↦ ∑ j : Fin n, L_sym_j j x
  let L_res : E → ℂ := fun x ↦ surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖∇ F ξ‖ : ℂ)) x
  let L_signed : ℝ → E → ℂ := fun s x ↦ L_sym x + (s : ℂ) * (Real.pi : ℂ) * Complex.I * L_res x
  have hres_sum : ∀ x : E, L_res x =
      ∑ j : Fin n, surfaceFourierTransform F 0 (fun ξ ↦ gj j ξ / (‖∇ F ξ‖ : ℂ)) x := fun x ↦ by
    have heq : (fun ξ : E ↦ g ξ / (‖∇ F ξ‖ : ℂ)) =
        fun ξ : E ↦ ∑ j : Fin n, gj j ξ / (‖∇ F ξ‖ : ℂ) := funext fun ξ ↦ by
      rw [hgj_sum, Finset.sum_div]
    rw [show L_res x = surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖∇ F ξ‖ : ℂ)) x from rfl, heq]
    exact surfaceFourierTransform_finset_sum Finset.univ (fun j _ ↦ (hpiece j).1) x
  have hg_int : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport hg_cpt
  have htend_signed : ∀ s, s = 1 ∨ s = -1 → ∀ x : E,
      Tendsto (fun ε ↦ signedResolventOscillatoryIntegral F g s ε x) (𝓝[>] 0)
        (𝓝 (L_signed s x)) := fun s hs x ↦ by
    have hsum_lim := tendsto_finset_sum_nhdsGT Finset.univ
      (fun j ε ↦ signedResolventOscillatoryIntegral F (gj j) s ε x)
      (fun j ↦ L_sym_j j x + (s : ℂ) * (Real.pi : ℂ) * Complex.I *
        surfaceFourierTransform F 0 (fun ξ ↦ gj j ξ / (‖∇ F ξ‖ : ℂ)) x)
      (fun j _ ↦ hlim_j j s hs x)
    have hlim_eq : (∑ j : Fin n, (L_sym_j j x + (s : ℂ) * (Real.pi : ℂ) * Complex.I *
        surfaceFourierTransform F 0 (fun ξ ↦ gj j ξ / (‖∇ F ξ‖ : ℂ)) x)) = L_signed s x := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hres_sum x]
    rw [hlim_eq] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hgj_sum]
    exact (signedResolventOscillatoryIntegral_finset_sum Finset.univ hF.continuous
      (fun j _ ↦ hgj_int j) hε.ne' hs x).symm
  have htend_sym : ∀ x : E,
      Tendsto (fun ε ↦ symmetricResolventOscillatoryIntegral F g ε x) (𝓝[>] 0) (𝓝 (L_sym x)) :=
    fun x ↦ by
      have hhalf := ((htend_signed 1 (.inl rfl) x).add (htend_signed (-1) (.inr rfl) x)).const_mul
        (1 / 2 : ℂ)
      rw [show (1 / 2 : ℂ) * (L_signed 1 x + L_signed (-1) x) = L_sym x by
        dsimp [L_signed]; push_cast; ring] at hhalf
      refine hhalf.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (symmetricResolventOscillatoryIntegral_eq_half_add hF.continuous hg_int hε.ne' x).symm
  let C : ℝ := (1 + Real.pi) * ((∑ j : Fin n, Cj j) + 1)
  have hC_pos : 0 < C := mul_pos (by linarith [Real.pi_pos])
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ (hCj_pos j).le) zero_lt_one)
  have hLsym_bd : ∀ x : E, ‖L_sym x‖ ≤ ((∑ j : Fin n, Cj j) + 1) * (1 + ‖x‖) ^ (-(k : ℝ) / 2) :=
    fun x ↦ calc ‖∑ j : Fin n, L_sym_j j x‖
        ≤ ∑ j : Fin n, ‖L_sym_j j x‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, Cj j * (1 + ‖x‖) ^ (-(k : ℝ) / 2) :=
          Finset.sum_le_sum fun j _ ↦ hLsym_bd_j j x
      _ = (∑ j : Fin n, Cj j) * (1 + ‖x‖) ^ (-(k : ℝ) / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hLres_bd : ∀ x : E, ‖L_res x‖ ≤ ((∑ j : Fin n, Cj j) + 1) * (1 + ‖x‖) ^ (-(k : ℝ) / 2) :=
    fun x ↦ by
      rw [hres_sum x]
      calc ‖∑ j : Fin n, surfaceFourierTransform F 0 (fun ξ ↦ gj j ξ / (‖∇ F ξ‖ : ℂ)) x‖
          ≤ ∑ j : Fin n, ‖surfaceFourierTransform F 0 (fun ξ ↦ gj j ξ / (‖∇ F ξ‖ : ℂ)) x‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin n, Cj j * (1 + ‖x‖) ^ (-(k : ℝ) / 2) :=
            Finset.sum_le_sum fun j _ ↦ hres_bd_j j x
        _ = (∑ j : Fin n, Cj j) * (1 + ‖x‖) ^ (-(k : ℝ) / 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨L_sym, L_signed, C, hC_pos, htend_sym, htend_signed,
    fun x ↦ by dsimp [L_signed]; push_cast; ring, fun _ _ _ ↦ rfl,
    fun x ↦ (hLsym_bd x).trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; nlinarith [Real.pi_pos,
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (hCj_pos j).le]) (by positivity)),
    fun s hs x ↦ ?_⟩
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hres_mul : ‖(s : ℂ) * (Real.pi : ℂ) * Complex.I * L_res x‖ = Real.pi * ‖L_res x‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, hs1, one_mul, abs_of_pos Real.pi_pos]
  calc ‖L_signed s x‖ ≤ ‖L_sym x‖ + ‖(s : ℂ) * (Real.pi : ℂ) * Complex.I * L_res x‖ :=
        norm_add_le _ _
    _ = ‖L_sym x‖ + Real.pi * ‖L_res x‖ := by rw [hres_mul]
    _ ≤ ((∑ j : Fin n, Cj j) + 1) * (1 + ‖x‖) ^ (-(k : ℝ) / 2) +
          Real.pi * (((∑ j : Fin n, Cj j) + 1) * (1 + ‖x‖) ^ (-(k : ℝ) / 2)) :=
        add_le_add (hLsym_bd x) (mul_le_mul_of_nonneg_left (hLres_bd x) Real.pi_pos.le)
    _ = C * (1 + ‖x‖) ^ (-(k : ℝ) / 2) := by dsimp [C]; ring

end GlobalTheorem

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness (unit sphere $S^{N-1}$)**: for $N \ge 2$ and $F(\xi) = \|\xi\|^2 - 1$, there
exists a smooth compactly supported $g \in C_c^\infty(\mathbb{R}^N, \mathbb{C})$ with nonvanishing
limiting-absorption residue ($L_1(0) \ne L_{-1}(0)$) and optimal decay
$O((1 + \|x\|)^{-(N-1)/2})$. -/
theorem unitSphere_tubularResolvent_decay {N : ℕ} (hN : 2 ≤ N) :
    let F : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ ‖ξ‖ ^ 2 - 1
    ∃ (g : EuclideanSpace ℝ (Fin N) → ℂ) (L_sym : EuclideanSpace ℝ (Fin N) → ℂ)
      (L_signed : ℝ → EuclideanSpace ℝ (Fin N) → ℂ) (C : ℝ),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ 0 < C ∧
      L_signed 1 0 ≠ L_signed (-1) 0 ∧
      (∀ x, Tendsto (fun ε ↦ symmetricResolventOscillatoryIntegral F g ε x) (𝓝[>] 0)
        (𝓝 (L_sym x))) ∧
      (∀ s, s = 1 ∨ s = -1 → ∀ x,
        Tendsto (fun ε ↦ signedResolventOscillatoryIntegral F g s ε x) (𝓝[>] 0)
          (𝓝 (L_signed s x))) ∧
      (∀ x, ‖L_sym x‖ ≤ C * (1 + ‖x‖) ^ (-((N - 1 : ℕ) : ℝ) / 2)) ∧
      (∀ s, s = 1 ∨ s = -1 → ∀ x,
        ‖L_signed s x‖ ≤ C * (1 + ‖x‖) ^ (-((N - 1 : ℕ) : ℝ) / 2)) := by
  intro F
  have hF_cd : ContDiff ℝ ∞ F := (contDiff_id.norm_sq ℝ).sub contDiff_const
  have hM_eq : F ⁻¹' {0} = Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    ext ξ; simp only [mem_preimage, mem_singleton_iff, mem_sphere_zero_iff_norm, F, sub_eq_zero]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg ξ], fun h ↦ by rw [h, one_pow]⟩
  have hM_cpt : IsCompact (F ⁻¹' {0}) := hM_eq ▸ isCompact_sphere 0 1
  have hgrad : ∀ ξ : EuclideanSpace ℝ (Fin N), ∇ F ξ = (2 : ℝ) • ξ := fun ξ ↦
    gradient_norm_sq_sub_one ξ
  have hreg : ∀ ξ ∈ F ⁻¹' {0}, ∇ F ξ ≠ 0 := fun ξ hξ ↦ by
    rw [hgrad ξ, smul_ne_zero_iff]
    exact ⟨two_ne_zero, fun h0 ↦ by
      rw [hM_eq, mem_sphere_zero_iff_norm, h0, norm_zero] at hξ; norm_num at hξ⟩
  obtain ⟨U, hU_open, hMU, _, hmain⟩ := exists_tubular_resolvent_limiting_absorption_decay hN
    (by omega : 1 ≤ N - 1) hF_cd hM_cpt hreg (unitSphere_hasNonzeroPrincipalCurvatures (N := N))
  obtain ⟨χ, hχ_cd, hχ_cpt, hχ_supp, _, hχ_one⟩ :=
    exists_smooth_cutoff_of_isCompact_subset_isOpen hM_cpt hU_open hMU
  let g : EuclideanSpace ℝ (Fin N) → ℂ := fun ξ ↦ (χ ξ : ℂ)
  obtain ⟨L_sym, L_signed, C, hC_pos, htend_sym, htend_signed, _, hres_eq, hLsym_bd, hLs_bd⟩ :=
    hmain g (Complex.ofRealCLM.contDiff.comp hχ_cd) (hχ_cpt.comp_left Complex.ofReal_zero)
      ((tsupport_comp_subset Complex.ofReal_zero χ).trans hχ_supp)
  have hres0_ne : surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖∇ F ξ‖ : ℂ)) 0 ≠ 0 := by
    have harea_pos : 0 < (μHE[N - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal := by
      have hpos := (unitSphere_surfaceFourierTransform_decay hN).1
      have hsft1 : surfaceFourierTransform F 0 (fun _ ↦ (1 : ℂ)) 0 =
          ((μHE[N - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal : ℂ) := by
        rw [surfaceFourierTransform_def, hM_eq]; simp [Measure.real]
      rwa [hsft1, Complex.ofReal_re] at hpos
    have hval : surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖∇ F ξ‖ : ℂ)) 0 =
        (((μHE[N - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal / 2 : ℝ) : ℂ) := by
      rw [surfaceFourierTransform_def, hM_eq]
      have hcongr : Set.EqOn
          (fun ξ : EuclideanSpace ℝ (Fin N) ↦
            Complex.exp (Complex.I * (⟪(0 : EuclideanSpace ℝ (Fin N)), ξ⟫_ℝ : ℂ)) *
              (g ξ / (‖∇ F ξ‖ : ℂ)))
          (fun _ ↦ ((1 / 2 : ℝ) : ℂ)) (Metric.sphere 0 1) := fun ξ hξ ↦ by
        have hgn : ‖∇ F ξ‖ = 2 := by
          rw [hgrad ξ, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two,
            mem_sphere_zero_iff_norm.mp hξ, mul_one]
        simp [g, hχ_one ξ (hM_eq ▸ hξ), hgn]
      rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr, setIntegral_const,
        Measure.real, Complex.real_smul]; push_cast; ring
    rw [hval]; exact_mod_cast (half_pos harea_pos).ne'
  have hne : L_signed 1 0 ≠ L_signed (-1) 0 := by
    intro heq; rw [hres_eq 1 (.inl rfl) 0, hres_eq (-1) (.inr rfl) 0] at heq
    have h0 : 2 * (Real.pi : ℂ) * Complex.I *
        surfaceFourierTransform F 0 (fun ξ ↦ g ξ / (‖∇ F ξ‖ : ℂ)) 0 = 0 := by
      push_cast at heq; linear_combination heq
    exact hres0_ne ((mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero))
  exact ⟨g, L_sym, L_signed, C, Complex.ofRealCLM.contDiff.comp hχ_cd,
    hχ_cpt.comp_left Complex.ofReal_zero, hC_pos, hne, htend_sym, htend_signed, hLsym_bd, hLs_bd⟩

/-- **Negative witness (coordinate hyperplane, sharpness of curvature)**: for $N \ge 2$ and
$F(\xi) = \xi_0$, there exists $g \in C_c^\infty(\mathbb{R}^N, \mathbb{C})$ whose signed resolvent
limits along the normal ray $t e_0$ have constant nonzero difference $L_1(t e_0) - L_{-1}(t e_0)$,
ruling out any polynomial decay $O((1 + \|x\|)^{-r})$ ($r > 0$). -/
theorem hyperplane_tubularResolvent_no_decay {N : ℕ} (hN : 2 ≤ N) :
    let F : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ ξ ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
    ∃ (g : EuclideanSpace ℝ (Fin N) → ℂ) (L_signed : ℝ → ℝ → ℂ),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ s, s = 1 ∨ s = -1 → ∀ t : ℝ,
        Tendsto (fun ε ↦ signedResolventOscillatoryIntegral F g s ε (t • e₀)) (𝓝[>] 0)
          (𝓝 (L_signed s t))) ∧
      (∃ c : ℂ, c ≠ 0 ∧ ∀ t : ℝ, L_signed 1 t - L_signed (-1) t = c) ∧
      ∀ {r C : ℝ}, 0 < r → 0 < C →
        ¬ ∀ s, s = 1 ∨ s = -1 → ∀ t : ℝ,
          ‖L_signed s t‖ ≤ C * (1 + ‖t • e₀‖) ^ (-r) := by
  intro F e₀; have hN1 : 1 ≤ N := by omega
  let E := EuclideanSpace ℝ (Fin N); let E' := EuclideanSpace ℝ (Fin (N - 1))
  let σ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, by omega⟩ ⟨N - 1, by omega⟩
  let Q : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  let bE' : ContDiffBump (0 : E') := ⟨1, 2, one_pos, one_lt_two⟩
  let b1 : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let g : E → ℂ := fun ξ ↦
    ((bE' : E' → ℝ) (dropLastCoord (Q.symm ξ)) : ℂ) * ((b1 : ℝ → ℝ) (ξ ⟨0, by omega⟩) : ℂ)
  have hdrop_cd : ContDiff ℝ ∞ (fun ξ : E ↦ dropLastCoord (Q.symm ξ)) :=
    ((ContinuousLinearMap.snd ℝ ℝ E').comp
      ((WithLp.linearEquiv 2 ℝ (ℝ × E')).toContinuousLinearMap.comp
        ((appendCoordL2 hN1).symm.toContinuousLinearMap.comp
          Q.symm.toContinuousLinearMap))).contDiff
  have hcoord0_cd : ContDiff ℝ ∞ F :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin N)).contDiff
  have hg_cd : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp (bE'.contDiff.comp hdrop_cd)).mul
      (Complex.ofRealCLM.contDiff.comp (b1.contDiff.comp hcoord0_cd))
  have hg_cpt : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4) fun ξ hξ ↦ by
      have h1' : ‖dropLastCoord (Q.symm ξ)‖ ≤ 2 := by
        simpa [mem_closedBall_zero_iff, bE'.tsupport_eq] using
          subset_tsupport _ (show (bE' : E' → ℝ) (dropLastCoord (Q.symm ξ)) ≠ 0 from
            fun h ↦ hξ (by simp [g, h]))
      have h2' : |ξ ⟨0, by omega⟩| ≤ 2 := by
        simpa [mem_closedBall_zero_iff, Real.norm_eq_abs, b1.tsupport_eq] using
          subset_tsupport _ (show (b1 : ℝ → ℝ) (ξ ⟨0, by omega⟩) ≠ 0 from
            fun h ↦ hξ (by simp [g, h]))
      have hlast : (Q.symm ξ) ⟨N - 1, by omega⟩ = ξ ⟨0, by omega⟩ := by
        dsimp only [Q, E]; simp [σ]
      have hle := norm_le_norm_dropLastCoord_add_abs_last hN1 Q ξ
      rw [hlast] at hle; rw [mem_closedBall_zero_iff]; linarith
  have hg_int : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport hg_cpt
  let I_y : ℝ := ∫ y : E', (bE' : E' → ℝ) y
  have hIy_pos : 0 < I_y := by
    have h1 : 0 < ∫ y : E', (ball (0 : E') 1).indicator (fun _ ↦ (1 : ℝ)) y := by
      rw [integral_indicator isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    exact h1.trans_le (integral_mono
      ((integrable_indicator_iff isOpen_ball.measurableSet).mpr
        (integrableOn_const measure_ball_lt_top.ne))
      (bE'.continuous.integrable_of_hasCompactSupport bE'.hasCompactSupport) fun y ↦ by
        by_cases hy : y ∈ ball (0 : E') 1
        · rw [indicator_of_mem hy, bE'.one_of_mem_closedBall (ball_subset_closedBall hy)]
        · rw [indicator_of_notMem hy]; exact bE'.nonneg' y)
  have hQ_last_0 : ∀ y : E', ∀ v : ℝ, (Q (appendCoord (N := N) y v)) ⟨0, by omega⟩ = v :=
    fun y v ↦ by
      change appendCoord (N := N) y v (σ.symm ⟨0, by omega⟩) = v
      simp [σ, appendCoord_apply_last hN1]
  have hprod_eval : ∀ (s ε t : ℝ), 0 < ε → s = 1 ∨ s = -1 →
      signedResolventOscillatoryIntegral F g s ε (t • e₀) =
        (I_y : ℂ) * ∫ v in (-2 : ℝ)..2,
          ((b1 : ℝ → ℝ) v : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) /
            ((v : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I) := fun s ε t hε hs ↦ by
    rw [signedResolventOscillatoryIntegral_def, integral_eq_integral_integral_shearMap hN1 0 Q 0
      (integrable_signedResolvent_integrand hcoord0_cd.continuous hg_int hε.ne' hs (t • e₀))]
    have hinner : ∀ y : E', ∀ v : ℝ,
        Complex.exp (Complex.I * (⟪t • e₀, shearMap 0 Q 0 (y, v)⟫_ℝ : ℂ)) *
            g (shearMap 0 Q 0 (y, v)) /
            ((F (shearMap 0 Q 0 (y, v)) : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I) =
          ((bE' : E' → ℝ) y : ℂ) *
            (((b1 : ℝ → ℝ) v : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) /
              ((v : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)) := fun y v ↦ by
      have hinn : ⟪t • e₀, shearMap 0 Q 0 (y, v)⟫_ℝ = t * v := by
        simp only [shearMap_def, zero_add, Pi.zero_apply, e₀, inner_smul_left,
          RCLike.conj_to_real, EuclideanSpace.inner_single_left, one_mul, hQ_last_0]
      have hFval : F (shearMap 0 Q 0 (y, v)) = v := by simp [F, shearMap_def, hQ_last_0]
      have hgval : g (shearMap 0 Q 0 (y, v)) = ((bE' : E' → ℝ) y : ℂ) * ((b1 : ℝ → ℝ) v : ℂ) := by
        simp [g, shearMap_def, hQ_last_0, Q.symm_apply_apply, dropLastCoord_appendCoord]
      rw [hinn, hFval, hgval, Complex.ofReal_mul, show Complex.I * ((t : ℂ) * (v : ℂ)) =
        Complex.I * (t : ℂ) * (v : ℂ) by ring]; ring
    simp_rw [hinner, integral_const_mul, integral_mul_const]
    rw [show (∫ y : E', ((bE' : E' → ℝ) y : ℂ)) = (I_y : ℂ) from integral_ofReal]; congr 1
    rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Icc (-2 : ℝ) 2
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv]
      have hnot : v ∉ tsupport (b1 : ℝ → ℝ) := by
        rw [b1.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]; exact hv
      simp [image_eq_zero_of_notMem_tsupport hnot]
  let L_signed : ℝ → ℝ → ℂ := fun s t ↦
    (I_y : ℂ) * (cauchyPV ((Icc (-2 : ℝ) 2).indicator fun v : ℝ ↦
        ((b1 : ℝ → ℝ) v : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) / (v : ℂ)) 0 +
      (s : ℂ) * (Real.pi : ℂ) * Complex.I)
  refine ⟨g, L_signed, hg_cd, hg_cpt, fun s hs t ↦ ?_,
    ⟨2 * (Real.pi : ℂ) * Complex.I * (I_y : ℂ),
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne'))
        Complex.I_ne_zero) (by exact_mod_cast hIy_pos.ne'),
      fun t ↦ by dsimp [L_signed]; push_cast; ring⟩, fun {r C} hr hC hbd ↦ ?_⟩
  · let a_t : ℝ → ℂ := fun v ↦ ((b1 : ℝ → ℝ) v : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
    have hb1 : ContDiff ℝ 1 (b1 : ℝ → ℝ) := b1.contDiff
    have ha_cd : ContDiff ℝ 1 a_t :=
      (Complex.ofRealCLM.contDiff.comp hb1).mul
        (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
    obtain ⟨v₀, -, hv₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMaxOn
      ⟨0, by norm_num⟩ (continuous_norm.comp (ha_cd.continuous_deriv le_rfl)).continuousOn
    let L : ℝ := ‖deriv a_t v₀‖
    have hlip : ∀ v ∈ Icc (-2 : ℝ) 2, ‖a_t (0 + v) - a_t 0‖ ≤ L * |v| := fun v hv ↦ by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun u _ ↦ ha_cd.differentiable one_ne_zero u) (fun u hu ↦ hv₀ hu)
        (convex_Icc (-2) 2) (show (0 : ℝ) ∈ Icc (-2 : ℝ) 2 by norm_num) hv
    have hω : IntegrableOn (fun u : ℝ ↦ (L * u) / u) (Ioo 0 2) volume :=
      (integrableOn_const (C := L) (hs := measure_Ioo_lt_top.ne)).congr_fun
        (fun u hu ↦ by field_simp [hu.1.ne']) measurableSet_Ioo
    have ht1 := @MeasureTheory.tendsto_integral_div_sub_I_mul a_t (fun u ↦ L * u) 0 2 s
      two_pos hs ha_cd.continuous.aestronglyMeasurable hlip hω
    have ha0 : a_t 0 = 1 := by
      simp [a_t, b1.one_of_mem_closedBall (mem_closedBall_self zero_le_one)]
    have ht2 := ht1.const_mul (I_y : ℂ); rw [ha0, mul_one] at ht2
    have ht3 : Tendsto (fun ε : ℝ ↦ (I_y : ℂ) * ∫ v in (-2 : ℝ)..2,
        ((b1 : ℝ → ℝ) v : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) /
          ((v : ℂ) - (s : ℂ) * (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (L_signed s t)) := by
      simpa [L_signed, a_t] using ht2
    refine ht3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hprod_eval s ε t hε hs).symm
  · have hdiff_norm : ∀ t : ℝ, 2 * Real.pi * I_y ≤ 2 * C * (1 + |t|) ^ (-r) := fun t ↦ by
      have h1 := hbd 1 (.inl rfl) t; have h2 := hbd (-1) (.inr rfl) t
      have he0_norm : ‖t • e₀‖ = |t| := by
        rw [norm_smul, Real.norm_eq_abs,
          show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], mul_one]
      rw [he0_norm] at h1 h2
      have hlnorm : ‖L_signed 1 t - L_signed (-1) t‖ = 2 * Real.pi * I_y := by
        rw [show L_signed 1 t - L_signed (-1) t = 2 * (Real.pi : ℂ) * Complex.I * (I_y : ℂ) by
          dsimp [L_signed]; push_cast; ring, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hIy_pos]
      linarith [norm_sub_le (L_signed 1 t) (L_signed (-1) t)]
    have htend0 : Tendsto (fun t : ℝ ↦ 2 * C * (1 + |t|) ^ (-r)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hr).comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_abs_atTop_atTop)).const_mul (2 * C)
    linarith [ge_of_tendsto htend0 (.of_forall hdiff_norm),
      mul_pos (mul_pos zero_lt_two Real.pi_pos) hIy_pos]

end Witnesses

end EuclideanSpace
