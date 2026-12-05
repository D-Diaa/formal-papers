module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.RieszCommutation
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.CZRieszExtension
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.CylinderCompactness
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.CylinderPairing
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.CylinderUnitBall
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.PressureDecay
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.PressurePoissonBall
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Concentric Pressure Splitting and Harmonic Time-Integral Gauge on $Q_{9/16}$

Constructs the singular Calderón–Zygmund pressure $\pi_{\mathrm{sing}} = -\sum_{i,j} R_i R_j
(\zeta u_{\mathrm{cut}, i} u_{\mathrm{cut}, j})$ and smooth harmonic gauge $P(x, t) =
\int_{t_{\mathrm{init}}}^t h_{\mathrm{harm}}(x, s)\,ds$ on concentric interior balls
$B_{r_{\mathrm{sub}}} \Subset B_{r_{\mathrm{in}}} \Subset B_{r_{\mathrm{mid}}} \Subset
B_{r_{\mathrm{out}}} \subseteq B_{9/16}$, removing the harmonic pressure remainder from the
weak Navier–Stokes momentum equation for $v := u + \nabla_x P$.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace Module InnerProductSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

/-! ### Riesz-Laplacian test-function pairing and higher-order harmonic interior estimates -/

private lemma schwartz_ofReal_lineDerivOp_ball {x₀ : Vec3} {ρ : ℝ}
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (u : Vec3) (x : Vec3) :
    ∂_{u} ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)) x = (∂_{u} φ x : ℂ) := by
  let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hcoe : (φS : Vec3 → ℂ) = fun y ↦ (φ y : ℂ) :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hd : HasFDerivAt (fun y ↦ (φ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (φ : Vec3 → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hcoe, hd.fderiv, ContinuousLinearMap.comp_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv]
  rfl

private lemma schwartz_ofReal_lineDerivOp_lineDerivOp_ball {x₀ : Vec3} {ρ : ℝ}
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (v u : Vec3) (x : Vec3) :
    ∂_{v} (∂_{u} ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff))) x = (∂_{v} (∂_{u} φ) x : ℂ) := by
  let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  let dφS : 𝓢(Vec3, ℂ) := ∂_{u} φS
  let duφ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ) := ∂_{u} φ
  have hfun : (dφS : Vec3 → ℂ) = fun y ↦ (duφ y : ℂ) :=
    funext fun y ↦ schwartz_ofReal_lineDerivOp_ball φ u y
  have hd : HasFDerivAt (fun y ↦ (duφ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (duφ : Vec3 → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (duφ.contDiff.differentiable (by simp) x).hasFDerivAt
  change ∂_{v} dφS x = (∂_{v} duφ x : ℂ)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun, hd.fderiv, ContinuousLinearMap.comp_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv]
  rfl

private lemma schwartz_ofReal_laplacian_ball {x₀ : Vec3} {ρ : ℝ}
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (x : Vec3) :
    Δ ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)) x = (Δ (φ : Vec3 → ℝ) x : ℂ) := by
  let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hcoe : (φS : Vec3 → ℂ) = fun y ↦ Complex.ofRealCLM (φ y) :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  rw [SchwartzMap.laplacian_apply, hcoe]
  exact ((φ.contDiff.of_le (by simp)).contDiffAt).laplacian_CLM_comp_left
    (l := Complex.ofRealCLM)

/-- Pairing $\Delta \varphi$ against the $L^2$ Hessian Riesz multiplier
`hessianRealCLM i j g` moves $\partial_i \partial_j$ onto $\varphi$. -/
theorem integral_laplacian_mul_hessianRealCLM_ball {x₀ : Vec3} {ρ : ℝ}
    (φ : 𝓓(⟨ball x₀ ρ, isOpen_ball⟩, ℝ)) (i j : Fin 3)
    (g : Lp ℝ 2 (volume : Measure Vec3)) :
    (∫ x, Δ (φ : Vec3 → ℝ) x * (hessianRealCLM i j g : Vec3 → ℝ) x) =
      ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x * g x := by
  let φS : 𝓢(Vec3, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  let gc : Lp ℂ 2 (volume : Measure Vec3) := Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) g
  let T : Lp ℂ 2 (volume : Measure Vec3) →L[ℂ] Lp ℂ 2 (volume : Measure Vec3) :=
    Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ)))
  have hL : (∫ x, Δ (φ : Vec3 → ℝ) x * (hessianRealCLM i j g : Vec3 → ℝ) x) =
      (inner ℂ ((Δ φS).toLp 2) (T gc)).re := by
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ (T gc))]
    refine integral_congr_ae ?_
    filter_upwards [(Δ φS).coeFn_toLp 2 volume, Complex.reCLM.coeFn_compLpL (T gc)] with x h1 h2
    rw [hessianRealCLM_apply, h1, h2, schwartz_ofReal_laplacian_ball φ x,
      Complex.reCLM_apply, RCLike.inner_apply, Complex.reCLM_apply, Complex.conj_ofReal,
      mul_comm ((T gc : Vec3 → ℂ) x), Complex.re_ofReal_mul]
  let dφS : 𝓢(Vec3, ℂ) := ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φS)
  have hadj : inner ℂ ((Δ φS).toLp 2) (T gc) = inner ℂ (dφS.toLp 2) gc := by
    rw [← ContinuousLinearMap.adjoint_inner_left T, Lp.adjoint_fourierMultiplierCLM,
      TauCeti.star_hessianSymbolLp,
      ← SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM φS]
  rw [hL, hadj, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ gc)]
  refine integral_congr_ae ?_
  filter_upwards [dφS.coeFn_toLp 2 volume, Complex.ofRealCLM.coeFn_compLpL g] with x h1 h2
  rw [h1, h2, schwartz_ofReal_lineDerivOp_lineDerivOp_ball φ _ _ x,
    Complex.reCLM_apply, RCLike.inner_apply, Complex.ofRealCLM_apply, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm]

private lemma harmonicOnNhd_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {c : Vec3} {R : ℝ} {u : Vec3 → F}
    (hu : HarmonicOnNhd u (ball c R)) :
    HarmonicOnNhd (fderiv ℝ u) (ball c R) := by
  let Ω : Opens Vec3 := ⟨ball c R, isOpen_ball⟩
  have hcont_fd : ContinuousOn (fderiv ℝ u) (Ω : Set Vec3) :=
    hu.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hloc_fd : LocallyIntegrableOn (fderiv ℝ u) (Ω : Set Vec3) volume :=
    hcont_fd.locallyIntegrableOn isOpen_ball.measurableSet
  have hwfd : TauCeti.HasWeakFDerivOn volume Ω u (fderiv ℝ u) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn hloc_fd fun x hx ↦
      (hu.contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hx)
  exact (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn hcont_fd).mpr
    (hwfd.weaklyHarmonicOn hu.weaklyHarmonicOn)

private lemma exists_norm_iteratedFDeriv_le_integral_norm_of_harmonicOnNhd_cyl_aux (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (c : Vec3) {r R : ℝ}, r < R →
      ∃ C : ℝ, 0 < C ∧ ∀ {u : Vec3 → F}, HarmonicOnNhd u (ball c R) →
        IntegrableOn u (ball c R) volume →
        ∀ x ∈ closedBall c r, ‖iteratedFDeriv ℝ k u x‖ ≤ C * ∫ z in ball c R, ‖u z‖ := by
  induction k with
  | zero =>
    intro F _ _ _ c r R hrR
    obtain ⟨C, hC⟩ := TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
      (F := F) (μ := volume) c hrR
    refine ⟨(C : ℝ) + 1, by positivity, fun {u} hu hi x hx ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have hI : 0 ≤ ∫ z in ball c R, ‖u z‖ := integral_nonneg fun _ ↦ norm_nonneg _
    exact (hC hu hi x hx).1.trans (by nlinarith)
  | succ k ih =>
    intro F _ _ _ c r R hrR
    let r_mid : ℝ := (r + R) / 2
    have hrm1 : r < r_mid := by dsimp [r_mid]; linarith
    have hrm2 : r_mid < R := by dsimp [r_mid]; linarith
    obtain ⟨C₁, hC₁⟩ := TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
      (F := F) (μ := volume) c hrm2
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := ih (F := Vec3 →L[ℝ] F) c hrm1
    let V : ℝ := volume.real (ball c r_mid) + 1
    refine ⟨C₂ * V * ((C₁ : ℝ) + 1), by positivity, fun {u} hu hi x hx ↦ ?_⟩
    have hfd_harm : HarmonicOnNhd (fderiv ℝ u) (ball c r_mid) :=
      (harmonicOnNhd_fderiv hu).mono (ball_subset_ball hrm2.le)
    have hfd_cont : ContinuousOn (fderiv ℝ u) (closedBall c r_mid) :=
      (harmonicOnNhd_fderiv hu).contDiffOn.continuousOn.mono (closedBall_subset_ball hrm2)
    have hfd_int_cb : IntegrableOn (fderiv ℝ u) (closedBall c r_mid) volume :=
      hfd_cont.integrableOn_compact (isCompact_closedBall c r_mid)
    have hfd_int : IntegrableOn (fderiv ℝ u) (ball c r_mid) volume :=
      hfd_int_cb.mono_set ball_subset_closedBall
    have hpt := hC₂ hfd_harm hfd_int x hx
    rw [norm_iteratedFDeriv_fderiv] at hpt
    have hI_bound : ∫ z in ball c r_mid, ‖fderiv ℝ u z‖ ≤
        volume.real (ball c r_mid) * ((C₁ : ℝ) * ∫ z in ball c R, ‖u z‖) := by
      refine (setIntegral_mono_on hfd_int.norm (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball fun z hz ↦ (hC₁ hu hi z (ball_subset_closedBall hz)).2).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul]
    have hI_nonneg : 0 ≤ ∫ z in ball c R, ‖u z‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have hle1 : ∫ z in ball c r_mid, ‖fderiv ℝ u z‖ ≤
        V * (((C₁ : ℝ) + 1) * ∫ z in ball c R, ‖u z‖) := by
      calc ∫ z in ball c r_mid, ‖fderiv ℝ u z‖
          ≤ volume.real (ball c r_mid) * ((C₁ : ℝ) * ∫ z in ball c R, ‖u z‖) := hI_bound
        _ ≤ V * (((C₁ : ℝ) + 1) * ∫ z in ball c R, ‖u z‖) := by
            have h1 : (C₁ : ℝ) * ∫ z in ball c R, ‖u z‖ ≤
                ((C₁ : ℝ) + 1) * ∫ z in ball c R, ‖u z‖ := by nlinarith
            exact mul_le_mul (by dsimp [V]; linarith) h1 (mul_nonneg C₁.coe_nonneg hI_nonneg)
              (by positivity)
    exact hpt.trans ((mul_le_mul_of_nonneg_left hle1 hC₂_pos.le).trans_eq (by ring))

/-- Higher-order interior derivative estimate for scalar harmonic functions on a Euclidean ball:
every iterated Fréchet derivative of order `k` on an inner closed ball is controlled by the outer
$L^1$ norm. -/
theorem exists_norm_iteratedFDeriv_le_integral_norm_of_harmonicOnNhd_cyl
    (c : Vec3) {r R : ℝ} (hrR : r < R) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : Vec3 → ℝ}, HarmonicOnNhd h (ball c R) →
      IntegrableOn h (ball c R) volume →
      ∀ x ∈ closedBall c r, ‖iteratedFDeriv ℝ k h x‖ ≤ C * ∫ z in ball c R, |h z| := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_iteratedFDeriv_le_integral_norm_of_harmonicOnNhd_cyl_aux
    k (F := ℝ) c hrR
  exact ⟨C, hCpos, fun hh hi x hx ↦ by simpa only [Real.norm_eq_abs] using hC hh hi x hx⟩

/-! ### Initial split time, truncated velocity, and singular Riesz pressure -/

/-- Canonical initial split time strictly inside $(- (9/16)^2, -1/4)$. -/
def tSplitInit : ℝ := -(5 / 16 : ℝ)

lemma tSplitInit_def : tSplitInit = -(5 / 16 : ℝ) := rfl

lemma tSplitInit_gt : -((9 / 16 : ℝ) ^ 2) < tSplitInit := by
  norm_num [tSplitInit]

lemma tSplitInit_lt : tSplitInit < -(1 / 4 : ℝ) := by
  norm_num [tSplitInit]

lemma tSplitInit_mem_Ioo : tSplitInit ∈ Ioo (-1 : ℝ) 0 := by
  norm_num [tSplitInit]

lemma ball_prod_Ioo_subset_parabolicCyl {r : ℝ} (hr : r ≤ 9 / 16) :
    ball (0 : Vec3) r ×ˢ Ioo tSplitInit 0 ⊆ parabolicCyl (0, 0) (9 / 16) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  simp only [parabolicCyl_def, mem_prod, mem_ball, dist_zero_right, mem_Ioo,
    zero_sub] at hx ht ⊢
  exact ⟨hx.trans_le hr, tSplitInit_gt.trans ht.1, ht.2⟩

/-- Truncated velocity field agreeing a.e. with $u$ on $Q_{9/16}$ and globally bounded by
$B_\infty$. -/
def cutVel (B_inf : ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  if ‖u z‖ ≤ B_inf then u z else 0

lemma cutVel_def (B_inf : ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    cutVel B_inf u z = if ‖u z‖ ≤ B_inf then u z else 0 := rfl

lemma norm_cutVel_le {B_inf : ℝ} (hB : 0 ≤ B_inf) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    ‖cutVel B_inf u z‖ ≤ B_inf := by
  unfold cutVel
  split_ifs with h
  · exact h
  · simp [hB]

lemma aestronglyMeasurable_cutVel {B_inf : ℝ} {u : Spacetime3 → Vec3} {s : Set Spacetime3}
    (hu : AEStronglyMeasurable u (volume.restrict s)) :
    AEStronglyMeasurable (cutVel B_inf u) (volume.restrict s) := by
  let u0 := hu.mk u
  have hsm : StronglyMeasurable u0 := hu.stronglyMeasurable_mk
  have hset : MeasurableSet {z : Spacetime3 | ‖u0 z‖ ≤ B_inf} :=
    measurableSet_Iic.preimage hsm.norm.measurable
  have hsm_cut : StronglyMeasurable (cutVel B_inf u0) :=
    StronglyMeasurable.ite hset hsm stronglyMeasurable_const
  refine hsm_cut.aestronglyMeasurable.congr ?_
  filter_upwards [hu.ae_eq_mk] with z hz
  dsimp only [cutVel, u0]
  rw [hz]

/-- Smooth spatial cutoff bump equal to $1$ on $\overline{B_{r_{\mathrm{mid}}}}$ and supported
strictly inside $B_{r_{\mathrm{out}}}$. -/
def splitBump (r_mid r_out : ℝ) (hmid : 0 < r_mid) (hro : r_mid < r_out) :
    ContDiffBump (0 : Vec3) :=
  ⟨r_mid, (r_mid + r_out) / 2, hmid, by linarith⟩

lemma tsupport_splitBump_subset {r_mid r_out : ℝ} (hmid : 0 < r_mid) (hro : r_mid < r_out) :
    tsupport (splitBump r_mid r_out hmid hro : Vec3 → ℝ) ⊆ ball (0 : Vec3) r_out := by
  rw [(splitBump r_mid r_out hmid hro).tsupport_eq]
  intro x hx
  exact (mem_closedBall.mp hx).trans_lt (by dsimp [splitBump]; linarith)

lemma splitBump_eq_one_of_mem_closedBall {r_mid r_out : ℝ} (hmid : 0 < r_mid)
    (hro : r_mid < r_out) {x : Vec3} (hx : x ∈ closedBall (0 : Vec3) r_mid) :
    splitBump r_mid r_out hmid hro x = 1 :=
  (splitBump r_mid r_out hmid hro).one_of_mem_closedBall hx

@[simp] lemma cutVel_zero (B_inf : ℝ) (z : Spacetime3) : cutVel B_inf 0 z = 0 := by
  simp [cutVel]

@[simp] lemma splitBump_zero {r_mid r_out : ℝ} (hmid : 0 < r_mid) (hro : r_mid < r_out) :
    (splitBump r_mid r_out hmid hro : Vec3 → ℝ) 0 = 1 :=
  splitBump_eq_one_of_mem_closedBall hmid hro (mem_closedBall_self hmid.le)

lemma ae_eq_cutVel_ball_prod_Ioo {B_inf r_out : ℝ} (hro : r_out ≤ 9 / 16)
    {u : Spacetime3 → Vec3}
    (hu_bd : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (9 / 16)), ‖u z‖ ≤ B_inf) :
    u =ᵐ[volume.restrict (ball (0 : Vec3) r_out ×ˢ Ioo tSplitInit 0)] cutVel B_inf u := by
  have hu_sub := ae_restrict_of_ae_restrict_of_subset (ball_prod_Ioo_subset_parabolicCyl hro) hu_bd
  refine hu_sub.mono fun z hz ↦ ?_
  simp [cutVel, hz]

lemma ae_slice_eq_cutVel {B_inf r_out : ℝ} (hro : r_out ≤ 9 / 16)
    {u : Spacetime3 → Vec3}
    (hu_bd : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (9 / 16)), ‖u z‖ ≤ B_inf) :
    ∀ᵐ t ∂volume.restrict (Ioo tSplitInit 0),
      (fun x ↦ u (x, t)) =ᵐ[volume.restrict (ball (0 : Vec3) r_out)]
        (fun x ↦ cutVel B_inf u (x, t)) := by
  have hae := ae_eq_cutVel_ball_prod_Ioo hro hu_bd
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hae
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae)

private lemma memLp_quadCut {B_inf r_mid r_out : ℝ} (hB : 0 ≤ B_inf) (hmid : 0 < r_mid)
    (hmo : r_mid < r_out) (hro : r_out ≤ 9 / 16) {u : Spacetime3 → Vec3}
    (hu_m : AEStronglyMeasurable u (volume.restrict (euclidBall 0 1 ×ˢ Ioo (-1) 0)))
    (i j : Fin 3) :
    MemLp (fun z : Spacetime3 ↦
      if z.2 ∈ Ioo tSplitInit 0 then
        splitBump r_mid r_out hmid hmo z.1 * (cutVel B_inf u z i * cutVel B_inf u z j)
      else 0) 2 (volume : Measure Spacetime3) := by
  let ζ := splitBump r_mid r_out hmid hmo
  let uCut := cutVel B_inf u
  let S : Set Spacetime3 := ball (0 : Vec3) r_out ×ˢ Ioo tSplitInit 0
  have hS_sub : S ⊆ euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1 : ℝ) 0 := by
    intro z hz
    refine ⟨?_, ⟨tSplitInit_mem_Ioo.1.trans hz.2.1, hz.2.2⟩⟩
    rw [mem_euclidBall_iff]
    exact (mem_ball.mp hz.1).trans_le (hro.trans (by norm_num))
  have huCut_m : AEStronglyMeasurable uCut (volume.restrict S) :=
    aestronglyMeasurable_cutVel (hu_m.mono_measure (Measure.restrict_mono hS_sub le_rfl))
  have hf_m : AEStronglyMeasurable (fun z : Spacetime3 ↦
      ζ z.1 * (uCut z i * uCut z j)) (volume.restrict S) := by
    have hζ : Continuous (fun z : Spacetime3 ↦ ζ z.1) := ζ.continuous.comp continuous_fst
    have hci : AEStronglyMeasurable (fun z ↦ uCut z i) (volume.restrict S) :=
      (proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable huCut_m
    have hcj : AEStronglyMeasurable (fun z ↦ uCut z j) (volume.restrict S) :=
      (proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable huCut_m
    exact hζ.aestronglyMeasurable.mul (hci.mul hcj)
  have hS_meas : MeasurableSet S := measurableSet_ball.prod measurableSet_Ioo
  have hind : (fun z : Spacetime3 ↦
      if z.2 ∈ Ioo tSplitInit 0 then ζ z.1 * (uCut z i * uCut z j) else 0) =
      S.indicator (fun z ↦ ζ z.1 * (uCut z i * uCut z j)) := by
    ext z
    by_cases hz : z ∈ S
    · simp only [indicator_of_mem hz, S, mem_prod] at hz ⊢
      simp [hz.2]
    · simp only [indicator_of_notMem hz, S, mem_prod, not_and] at hz ⊢
      split_ifs with h2
      · have h1 : z.1 ∉ tsupport (ζ : Vec3 → ℝ) :=
          fun hm ↦ (hz (tsupport_splitBump_subset hmid hmo hm)) h2
        rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
      · rfl
  rw [hind]
  let _ : IsFiniteMeasure (volume.restrict S) :=
    ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioo_lt_top⟩
  have hmem_res : MemLp (fun z : Spacetime3 ↦ ζ z.1 * (uCut z i * uCut z j))
      2 (volume.restrict S) := by
    refine MemLp.of_bound hf_m (B_inf ^ 2) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hζ1 : |ζ z.1| ≤ 1 := abs_le.mpr ⟨by linarith [ζ.nonneg (x := z.1)], ζ.le_one⟩
    have hbi : |uCut z i| ≤ B_inf :=
      (PiLp.norm_apply_le (uCut z) i).trans (norm_cutVel_le hB u z)
    have hbj : |uCut z j| ≤ B_inf :=
      (PiLp.norm_apply_le (uCut z) j).trans (norm_cutVel_le hB u z)
    calc |ζ z.1| * (|uCut z i| * |uCut z j|)
        ≤ 1 * (B_inf * B_inf) :=
          mul_le_mul hζ1 (mul_le_mul hbi hbj (abs_nonneg _) hB) (by positivity) zero_le_one
      _ = B_inf ^ 2 := by ring
  exact (memLp_indicator_iff_restrict hS_meas.nullMeasurableSet).mpr hmem_res

lemma memLp_slice_quadCut {B_inf r_mid r_out : ℝ} (hB : 0 ≤ B_inf) (hmid : 0 < r_mid)
    (hmo : r_mid < r_out) {u : Spacetime3 → Vec3} (i j : Fin 3) (t : ℝ)
    (hslice_m : AEStronglyMeasurable (fun x : Vec3 ↦ cutVel B_inf u (x, t))
      (volume.restrict (ball 0 r_out))) :
    MemLp (fun x : Vec3 ↦
      splitBump r_mid r_out hmid hmo x * (cutVel B_inf u (x, t) i * cutVel B_inf u (x, t) j))
      2 (volume : Measure Vec3) := by
  let ζ := splitBump r_mid r_out hmid hmo
  let uCut := cutVel B_inf u
  have hind : (fun x : Vec3 ↦ ζ x * (uCut (x, t) i * uCut (x, t) j)) =
      (ball (0 : Vec3) r_out).indicator (fun x ↦ ζ x * (uCut (x, t) i * uCut (x, t) j)) := by
    ext x
    by_cases hx : x ∈ ball (0 : Vec3) r_out
    · simp [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hnt : x ∉ tsupport (ζ : Vec3 → ℝ) := fun hm ↦ hx (tsupport_splitBump_subset hmid hmo hm)
      rw [image_eq_zero_of_notMem_tsupport hnt, zero_mul]
  rw [hind, memLp_indicator_iff_restrict
    (measurableSet_ball : MeasurableSet (ball (0 : Vec3) r_out)).nullMeasurableSet]
  have hf_m : AEStronglyMeasurable (fun x : Vec3 ↦ ζ x * (uCut (x, t) i * uCut (x, t) j))
      (volume.restrict (ball 0 r_out)) := by
    have hci : AEStronglyMeasurable (fun x ↦ uCut (x, t) i) (volume.restrict (ball 0 r_out)) :=
      (proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hslice_m
    have hcj : AEStronglyMeasurable (fun x ↦ uCut (x, t) j) (volume.restrict (ball 0 r_out)) :=
      (proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hslice_m
    exact ζ.continuous.aestronglyMeasurable.mul (hci.mul hcj)
  let _ : IsFiniteMeasure (volume.restrict (ball (0 : Vec3) r_out)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine MemLp.of_bound hf_m (B_inf ^ 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hζ1 : |ζ x| ≤ 1 := abs_le.mpr ⟨by linarith [ζ.nonneg (x := x)], ζ.le_one⟩
  have hbi : |uCut (x, t) i| ≤ B_inf :=
    (PiLp.norm_apply_le (uCut (x, t)) i).trans (norm_cutVel_le hB u (x, t))
  have hbj : |uCut (x, t) j| ≤ B_inf :=
    (PiLp.norm_apply_le (uCut (x, t)) j).trans (norm_cutVel_le hB u (x, t))
  calc |ζ x| * (|uCut (x, t) i| * |uCut (x, t) j|)
      ≤ 1 * (B_inf * B_inf) :=
        mul_le_mul hζ1 (mul_le_mul hbi hbj (abs_nonneg _) hB) (by positivity) zero_le_one
    _ = B_inf ^ 2 := by ring

private lemma eLpNorm_slice_quadCut_le {B_inf r_mid r_out : ℝ} (hB : 0 ≤ B_inf) (hmid : 0 < r_mid)
    (hmo : r_mid < r_out) {u : Spacetime3 → Vec3} (i j : Fin 3) (t : ℝ)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hmem : MemLp (fun x : Vec3 ↦
      splitBump r_mid r_out hmid hmo x * (cutVel B_inf u (x, t) i * cutVel B_inf u (x, t) j))
      2 (volume : Measure Vec3)) :
    eLpNorm (hmem.toLp _ : Vec3 → ℝ) p volume ≤
      ENNReal.ofReal (B_inf ^ 2) * volume (ball (0 : Vec3) r_out) ^ (1 / p.toReal) := by
  let ζ := splitBump r_mid r_out hmid hmo
  let uCut := cutVel B_inf u
  have hcongr : eLpNorm (hmem.toLp _ : Vec3 → ℝ) p volume =
      eLpNorm (fun x : Vec3 ↦ ζ x * (uCut (x, t) i * uCut (x, t) j)) p volume :=
    eLpNorm_congr_ae hmem.coeFn_toLp
  rw [hcongr]
  have hind : (fun x : Vec3 ↦ ζ x * (uCut (x, t) i * uCut (x, t) j)) =
      (ball (0 : Vec3) r_out).indicator (fun x ↦ ζ x * (uCut (x, t) i * uCut (x, t) j)) := by
    ext x
    by_cases hx : x ∈ ball (0 : Vec3) r_out
    · simp [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hnt : x ∉ tsupport (ζ : Vec3 → ℝ) := fun hm ↦ hx (tsupport_splitBump_subset hmid hmo hm)
      rw [image_eq_zero_of_notMem_tsupport hnt, zero_mul]
  rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_ball : MeasurableSet (ball (0 : Vec3) r_out)).nullMeasurableSet]
  have hm_res : AEStronglyMeasurable (fun x : Vec3 ↦ ζ x * (uCut (x, t) i * uCut (x, t) j))
      (volume.restrict (ball 0 r_out)) := by
    have hae := (hmem.coeFn_toLp).restrict (s := ball (0 : Vec3) r_out)
    exact (Lp.aestronglyMeasurable _).restrict.congr hae
  have hle_const : eLpNorm (fun x : Vec3 ↦ ζ x * (uCut (x, t) i * uCut (x, t) j)) p
      (volume.restrict (ball 0 r_out)) ≤
      eLpNorm (fun _ : Vec3 ↦ B_inf ^ 2) p (volume.restrict (ball 0 r_out)) := by
    refine eLpNorm_mono_ae hm_res (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_of_nonneg (sq_nonneg B_inf)]
    have hζ1 : |ζ x| ≤ 1 := abs_le.mpr ⟨by linarith [ζ.nonneg (x := x)], ζ.le_one⟩
    have hbi : |uCut (x, t) i| ≤ B_inf :=
      (PiLp.norm_apply_le (uCut (x, t)) i).trans (norm_cutVel_le hB u (x, t))
    have hbj : |uCut (x, t) j| ≤ B_inf :=
      (PiLp.norm_apply_le (uCut (x, t)) j).trans (norm_cutVel_le hB u (x, t))
    calc |ζ x| * (|uCut (x, t) i| * |uCut (x, t) j|)
        ≤ 1 * (B_inf * B_inf) :=
          mul_le_mul hζ1 (mul_le_mul hbi hbj (abs_nonneg _) hB) (by positivity) zero_le_one
      _ = B_inf ^ 2 := by ring
  refine hle_const.trans ((eLpNorm_const' (B_inf ^ 2) hp0.ne' hp_top).le.trans_eq ?_)
  rw [Measure.restrict_apply_univ, Real.eNorm_of_nonneg (sq_nonneg B_inf)]

private lemma memLp_finset_sum_fn {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    (s : Finset ι) {f : ι → α → ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have hf_a : MemLp (f a) p μ := hf a (Finset.mem_cons_self _ _)
    have hf_s : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    exact (hf_a.add hf_s).ae_eq (Eventually.of_forall fun x ↦ by simp [Finset.sum_cons])

private lemma integrable_finset_sum_fn {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_cons_self _ _)
    have hf_s : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    exact (hf_a.add hf_s).congr (Eventually.of_forall fun x ↦ by simp [Finset.sum_cons])

private lemma ae_slice_aestronglyMeasurable_of_prod {α : Type*} [NormedAddCommGroup α]
    {f : Spacetime3 → α} {s : Set Vec3} {I : Set ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (s ×ˢ I))) :
    ∀ᵐ t ∂volume.restrict I, AEStronglyMeasurable (fun x ↦ f (x, t)) (volume.restrict s) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
  let g := hf.mk f
  have hg_sm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hae : f =ᵐ[(volume.restrict s).prod (volume.restrict I)] g := hf.ae_eq_mk
  have hae_slice : ∀ᵐ t ∂volume.restrict I,
      (fun x ↦ f (x, t)) =ᵐ[volume.restrict s] (fun x ↦ g (x, t)) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae)
  refine hae_slice.mono fun t ht ↦ ?_
  have hg_t : StronglyMeasurable (fun x ↦ g (x, t)) :=
    hg_sm.comp_measurable (measurable_id.prodMk measurable_const)
  exact hg_t.aestronglyMeasurable.congr ht.symm

/-- Uniform Calderón–Zygmund $L^p$ majorant for the localized singular pressure
$\pi_{\mathrm{sing}}$ on each time slice, depending only on `(B_inf, r_out, p)`. -/
def singPressureLpBound (B_inf r_out : ℝ) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) : ℝ :=
  9 * ((exists_eLpNorm_hessianRealCLM_le hp hp_top).choose : ℝ) *
    (B_inf ^ 2 * (volume (ball (0 : Vec3) r_out) ^ (1 / p.toReal)).toReal)

/-- Unfolding lemma for `singPressureLpBound`. -/
lemma singPressureLpBound_def (B_inf r_out : ℝ) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    singPressureLpBound B_inf r_out hp hp_top =
      9 * ((exists_eLpNorm_hessianRealCLM_le hp hp_top).choose : ℝ) *
        (B_inf ^ 2 * (volume (ball (0 : Vec3) r_out) ^ (1 / p.toReal)).toReal) := rfl

lemma singPressureLpBound_nonneg {B_inf r_out : ℝ} {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) : 0 ≤ singPressureLpBound B_inf r_out hp hp_top := by
  dsimp only [singPressureLpBound]
  positivity

/-- Existence and slicewise Calderón–Zygmund $L^p$ estimates for the localized singular Riesz
pressure $\pi_{\mathrm{sing}} = -\sum_{i,j} R_i R_j(\zeta u_{\mathrm{cut}, i}
u_{\mathrm{cut}, j})$ of a suitable weak solution bounded on $Q_{9/16}$, with harmonic remainder
$\pi(\cdot, t) - \pi_{\mathrm{sing}}(\cdot, t)$ on $B_{r_{\mathrm{mid}}}$ for a.e.
$t \in (t_{\mathrm{init}}, 0)$. -/
theorem exists_singPressure {B_inf r_mid r_out : ℝ} (hB : 0 ≤ B_inf) (hmid : 0 < r_mid)
    (hmo : r_mid < r_out) (hro : r_out ≤ 9 / 16) {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π)
    (hu_bd : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (9 / 16)), ‖u z‖ ≤ B_inf) :
    ∃ π_sing : Spacetime3 → ℝ,
      MemLp π_sing 2 (volume : Measure Spacetime3) ∧
      (∀ᵐ t ∂volume.restrict (Ioo tSplitInit 0),
        AEStronglyMeasurable (fun x ↦ cutVel B_inf u (x, t)) (volume.restrict (ball 0 r_out)) ∧
        ∀ hslice : AEStronglyMeasurable (fun x ↦ cutVel B_inf u (x, t))
            (volume.restrict (ball 0 r_out)),
          (fun x ↦ π_sing (x, t)) =ᵐ[volume] fun x ↦
            -∑ i : Fin 3, ∑ j : Fin 3,
              (hessianRealCLM i j
                ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ) x) ∧
      (∀ {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)),
        0 ≤ singPressureLpBound B_inf r_out hp hp_top ∧
        ∀ᵐ t ∂volume.restrict (Ioo tSplitInit 0),
          eLpNorm (fun x ↦ π_sing (x, t)) p volume ≤
            ENNReal.ofReal (singPressureLpBound B_inf r_out hp hp_top)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo tSplitInit 0),
        TauCeti.WeaklyHarmonicOn volume ⟨ball (0 : Vec3) r_mid, isOpen_ball⟩
          (fun x ↦ π (x, t) - π_sing (x, t))) := by
  obtain ⟨_, _, hu_m, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  let ζ := splitBump r_mid r_out hmid hmo
  let uCut := cutVel B_inf u
  let q : Fin 3 → Fin 3 → Spacetime3 → ℝ := fun i j z ↦
    if z.2 ∈ Ioo tSplitInit 0 then ζ z.1 * (uCut z i * uCut z j) else 0
  have hq_mem : ∀ i j : Fin 3, MemLp (q i j) 2 (volume : Measure Spacetime3) :=
    memLp_quadCut hB hmid hmo hro hu_m
  choose P_ij hP_ij using fun i j : Fin 3 ↦
    exists_sliceLift (hessianRealCLM i j) ((hq_mem i j).toLp (q i j))
  let π_sing : Spacetime3 → ℝ := fun z ↦
    -∑ i : Fin 3, ∑ j : Fin 3, (P_ij i j : Spacetime3 → ℝ) z
  have hπ_sing_mem : MemLp π_sing 2 (volume : Measure Spacetime3) := by
    have hsum : MemLp (fun z : Spacetime3 ↦
        ∑ i : Fin 3, ∑ j : Fin 3, (P_ij i j : Spacetime3 → ℝ) z) 2 volume :=
      memLp_finset_sum_fn Finset.univ fun i _ ↦
        memLp_finset_sum_fn Finset.univ fun j _ ↦ Lp.memLp (P_ij i j)
    exact MemLp.neg hsum
  have hS_sub : ball (0 : Vec3) r_out ×ˢ Ioo tSplitInit 0 ⊆ euclidBall 0 1 ×ˢ Ioo (-1) 0 := by
    intro z hz
    refine ⟨?_, ⟨tSplitInit_mem_Ioo.1.trans hz.2.1, hz.2.2⟩⟩
    rw [mem_euclidBall_iff]
    exact (mem_ball.mp hz.1).trans_le (hro.trans (by norm_num))
  have huCut_m : AEStronglyMeasurable uCut (volume.restrict (ball 0 r_out ×ˢ Ioo tSplitInit 0)) :=
    aestronglyMeasurable_cutVel (hu_m.mono_measure (Measure.restrict_mono hS_sub le_rfl))
  have hae_uCut_slice : ∀ᵐ t ∂volume.restrict (Ioo tSplitInit 0),
      AEStronglyMeasurable (fun x ↦ uCut (x, t)) (volume.restrict (ball 0 r_out)) :=
    ae_slice_aestronglyMeasurable_of_prod huCut_m
  have hae_q_slice : ∀ i j : Fin 3, ∀ᵐ t ∂volume.restrict (Ioo tSplitInit 0),
      (fun x : Vec3 ↦ ((hq_mem i j).toLp (q i j) : Spacetime3 → ℝ) (x, t)) =ᵐ[volume]
        (fun x ↦ q i j (x, t)) := fun i j ↦ by
    have hae_st : ((hq_mem i j).toLp (q i j) : Spacetime3 → ℝ) =ᵐ[
        (volume : Measure Vec3).prod (volume : Measure ℝ)] q i j := by
      simpa only [← Measure.volume_eq_prod] using (hq_mem i j).coeFn_toLp
    exact ae_restrict_of_ae (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_st))
  have hae_P_slice : ∀ i j : Fin 3, ∀ᵐ t ∂volume.restrict (Ioo tSplitInit 0),
      ∃ hFt : MemLp (fun x : Vec3 ↦ ((hq_mem i j).toLp (q i j) : Spacetime3 → ℝ) (x, t))
          2 (volume : Measure Vec3),
        (fun x : Vec3 ↦ (P_ij i j : Spacetime3 → ℝ) (x, t)) =ᵐ[volume]
          (hessianRealCLM i j (hFt.toLp _) : Vec3 → ℝ) := fun i j ↦
    ae_restrict_of_ae (hP_ij i j)
  have hae_slice_all : ∀ᵐ t ∂volume.restrict (Ioo tSplitInit 0),
      AEStronglyMeasurable (fun x ↦ uCut (x, t)) (volume.restrict (ball 0 r_out)) ∧
      ∀ hslice : AEStronglyMeasurable (fun x ↦ uCut (x, t)) (volume.restrict (ball 0 r_out)),
        (fun x ↦ π_sing (x, t)) =ᵐ[volume] fun x ↦
          -∑ i : Fin 3, ∑ j : Fin 3,
            (hessianRealCLM i j
              ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_uCut_slice,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hae_q_slice i),
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hae_P_slice i)] with t ht hslice hqt hPt
    refine ⟨hslice, fun hslice' ↦ ?_⟩
    have hcomp : ∀ i j : Fin 3, (fun x : Vec3 ↦ (P_ij i j : Spacetime3 → ℝ) (x, t)) =ᵐ[volume]
        (hessianRealCLM i j ((memLp_slice_quadCut hB hmid hmo i j t hslice').toLp _) :
          Vec3 → ℝ) := fun i j ↦ by
      obtain ⟨hFt, hPeq⟩ := hPt i j
      have hlp_eq : hFt.toLp _ = (memLp_slice_quadCut hB hmid hmo i j t hslice').toLp _ := by
        apply Lp.ext
        filter_upwards [hFt.coeFn_toLp, hqt i j,
          (memLp_slice_quadCut hB hmid hmo i j t hslice').coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, h3]
        dsimp only [q, ζ, uCut]
        simp only [ht, ↓reduceIte]
      simpa only [hlp_eq] using hPeq
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcomp i j] with x hx
    dsimp only [π_sing]
    rw [neg_inj]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hx i j
  have hLp_bd : ∀ {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)),
      0 ≤ singPressureLpBound B_inf r_out hp hp_top ∧
      ∀ᵐ t ∂volume.restrict (Ioo tSplitInit 0),
        eLpNorm (fun x ↦ π_sing (x, t)) p volume ≤
          ENNReal.ofReal (singPressureLpBound B_inf r_out hp hp_top) := by
    intro p hp hp_top
    let C_cz := (exists_eLpNorm_hessianRealCLM_le hp hp_top).choose
    have hC_cz := (exists_eLpNorm_hessianRealCLM_le hp hp_top).choose_spec
    have hp0 : 0 < p := zero_lt_one.trans hp
    let vol_r : ℝ := (volume (ball (0 : Vec3) r_out) ^ (1 / p.toReal)).toReal
    have hvol_ne_top : volume (ball (0 : Vec3) r_out) ^ (1 / p.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
    have hvol_eq : volume (ball (0 : Vec3) r_out) ^ (1 / p.toReal) = ENNReal.ofReal vol_r :=
      (ENNReal.ofReal_toReal hvol_ne_top).symm
    refine ⟨singPressureLpBound_nonneg hp hp_top, ?_⟩
    filter_upwards [hae_slice_all] with t ⟨hslice, hsing_t⟩
    have hsing_eq : eLpNorm (fun x ↦ π_sing (x, t)) p volume =
        eLpNorm (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          (hessianRealCLM i j
            ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ) x) p volume := by
      rw [eLpNorm_congr_ae (hsing_t hslice),
        show (fun x ↦ -∑ i : Fin 3, ∑ j : Fin 3, (hessianRealCLM i j
          ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ) x) =
          -(fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, (hessianRealCLM i j
            ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ) x) from rfl,
        eLpNorm_neg]
    rw [hsing_eq]
    have hsum_bd : eLpNorm (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        (hessianRealCLM i j
          ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ) x) p volume ≤
        ∑ i : Fin 3, ∑ j : Fin 3, eLpNorm (hessianRealCLM i j
          ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ) p volume := by
      have h1 : eLpNorm (∑ i : Fin 3, ∑ j : Fin 3, (hessianRealCLM i j
          ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ)) p volume ≤
          ∑ i : Fin 3, eLpNorm (∑ j : Fin 3, (hessianRealCLM i j
          ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ)) p volume :=
        eLpNorm_sum_le hp.le
      refine (le_of_eq (congrArg (eLpNorm · p volume) (by ext x; simp))).trans (h1.trans ?_)
      exact Finset.sum_le_sum fun i _ ↦ eLpNorm_sum_le hp.le
    refine hsum_bd.trans ?_
    have hterm_bd : ∀ i j : Fin 3,
        eLpNorm (hessianRealCLM i j
          ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ) p volume ≤
          ENNReal.ofReal ((C_cz : ℝ) * (B_inf ^ 2 * vol_r)) := fun i j ↦ by
      have h1 := hC_cz i j ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _)
      have h2 := eLpNorm_slice_quadCut_le hB hmid hmo i j t hp0 hp_top
        (memLp_slice_quadCut hB hmid hmo i j t hslice)
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 zero_le).trans_eq ?_)
      rw [hvol_eq, ← ENNReal.ofReal_mul (sq_nonneg B_inf), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C_cz.coe_nonneg]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_bd i j).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [singPressureLpBound, C_cz, vol_r]; ring
  refine ⟨π_sing, hπ_sing_mem, hae_slice_all, hLp_bd, ?_⟩
  have hpp := ae_slice_pressure_poisson_unitBall hsw hmid ((hmo.le.trans hro).trans (by norm_num))
  have hpp_sub : ∀ᵐ t ∂volume.restrict (Ioo tSplitInit 0),
      LocallyIntegrableOn (fun x ↦ π (x, t)) (ball (0 : Vec3) r_mid) volume ∧
      ∀ φ : 𝓓(⟨ball (0 : Vec3) r_mid, isOpen_ball⟩, ℝ),
        (∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
              (u (x, t) i * u (x, t) j) = 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo tSplitInit_mem_Ioo.1.le le_rfl) hpp
  have hae_uCut := ae_slice_eq_cutVel hro hu_bd
  filter_upwards [hpp_sub, hae_slice_all, hae_uCut] with t ⟨hπ_loc, hπ_eq⟩ ⟨hslice, hsing_t⟩ hu_t
  have hsing_mem : MemLp (fun x ↦ π_sing (x, t)) 2 volume := by
    refine MemLp.ae_eq (hsing_t hslice).symm ?_
    exact MemLp.neg (memLp_finset_sum_fn Finset.univ fun i _ ↦
      memLp_finset_sum_fn Finset.univ fun j _ ↦ Lp.memLp _)
  have hsing_loc : LocallyIntegrableOn (fun x ↦ π_sing (x, t)) (ball (0 : Vec3) r_mid) volume :=
    (hsing_mem.locallyIntegrable one_le_two).locallyIntegrableOn _
  refine TauCeti.weaklyHarmonicOn_iff.mpr ⟨hπ_loc.sub hsing_loc, fun φ ↦ ?_⟩
  have hid : (∫ x, Δ (φ : Vec3 → ℝ) x • (π (x, t) - π_sing (x, t))) =
      (∫ x, Δ (φ : Vec3 → ℝ) x * π (x, t)) -
      ∫ x, Δ (φ : Vec3 → ℝ) x * π_sing (x, t) := by
    simp_rw [smul_eq_mul, mul_sub]
    refine integral_sub ?_ ?_
    · simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
        (LineDeriv.laplacianCLM ℝ Vec3 𝓓(⟨ball 0 r_mid, isOpen_ball⟩, ℝ) φ).integrable_smul
          hπ_loc
    · simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
        (LineDeriv.laplacianCLM ℝ Vec3 𝓓(⟨ball 0 r_mid, isOpen_ball⟩, ℝ) φ).integrable_smul
          hsing_loc
  rw [hid]
  have hsing_int : (∫ x, Δ (φ : Vec3 → ℝ) x * π_sing (x, t)) =
      -∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
          (u (x, t) i * u (x, t) j) := by
    have hcongr : (∫ x, Δ (φ : Vec3 → ℝ) x * π_sing (x, t)) =
        -∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, Δ (φ : Vec3 → ℝ) x *
            (hessianRealCLM i j
              ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ) x := by
      have hae1 : (fun x ↦ Δ (φ : Vec3 → ℝ) x * π_sing (x, t)) =ᵐ[volume]
          fun x ↦ -∑ i : Fin 3, ∑ j : Fin 3,
            Δ (φ : Vec3 → ℝ) x *
              (hessianRealCLM i j
                ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ) x := by
        filter_upwards [hsing_t hslice] with x hx
        rw [hx, mul_neg, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      rw [integral_congr_ae hae1, integral_neg, neg_inj]
      have hint_term : ∀ i j : Fin 3, Integrable (fun x : Vec3 ↦
          Δ (φ : Vec3 → ℝ) x * (hessianRealCLM i j
            ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ) x)
          volume := fun i j ↦ by
        have hloc : LocallyIntegrableOn (hessianRealCLM i j
            ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _) : Vec3 → ℝ)
            (ball (0 : Vec3) r_mid) volume :=
          ((Lp.memLp _).locallyIntegrable one_le_two).locallyIntegrableOn _
        simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
          (LineDeriv.laplacianCLM ℝ Vec3 𝓓(⟨ball 0 r_mid, isOpen_ball⟩, ℝ) φ).integrable_smul hloc
      rw [integral_finsetSum _ fun i _ ↦
        integrable_finset_sum_fn Finset.univ fun j _ ↦ hint_term i j]
      exact Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum _ fun j _ ↦ hint_term i j
    rw [hcongr, neg_inj]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_laplacian_mul_hessianRealCLM_ball φ i j]
    refine integral_congr_ae ?_
    have hu_mid : (fun x ↦ u (x, t)) =ᵐ[volume.restrict (ball 0 r_mid)]
        (fun x ↦ uCut (x, t)) :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hmo.le) hu_t
    have hae_dφ : (fun x ↦ ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
          ((memLp_slice_quadCut hB hmid hmo i j t hslice).toLp _ : Vec3 → ℝ) x) =ᵐ[volume]
        fun x ↦ ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
          (u (x, t) i * u (x, t) j) := by
      have hae_coe := (memLp_slice_quadCut hB hmid hmo i j t hslice).coeFn_toLp
      filter_upwards [hae_coe, ae_imp_of_ae_restrict hu_mid] with x h1 h2
      by_cases hx : x ∈ ball (0 : Vec3) r_mid
      · have hζ1 : ζ x = 1 :=
          splitBump_eq_one_of_mem_closedBall hmid hmo (ball_subset_closedBall hx)
        rw [h1, hζ1, one_mul, h2 hx]
      · have hd0 : ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hx
            ((∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)).tsupport_subset hmem)
        rw [hd0, zero_mul, zero_mul]
    exact hae_dφ
  linarith [hπ_eq φ]

end IncompressibleNavierStokes
