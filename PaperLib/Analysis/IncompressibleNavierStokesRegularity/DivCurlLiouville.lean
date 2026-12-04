module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import PaperLib.Analysis.Harmonic.KelvinTransform
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Div–Curl Weak Harmonicity and the Solenoidal–Irrotational Liouville Theorem

Pointwise vector-calculus identity
$\Delta F = \nabla(\mathrm{div}\,F) - \mathrm{curl}(\mathrm{curl}\,F)$ for $C^2$ vector fields
on $\mathbb{R}^3$, bridge from distributional divergence-freeness and
distributional curl-freeness on $\mathbb{R}^3$ to `TauCeti.WeaklyHarmonicOn`, the three-dimensional
weakly harmonic and solenoidal–irrotational Liouville constancy theorems under uniform unit-ball
$L^2$ bounds, and non-vacuity / non-tautology witnesses for `IsDistributionalCurlFreeOn`.

## Main declarations
* `IncompressibleNavierStokes.laplacian_eq_gradient_spatialDiv_sub_vecCurl_vecCurl`
* `IncompressibleNavierStokes.weaklyHarmonicOn_top_of_divFree_of_curlFree`
* `IncompressibleNavierStokes.exists_const_ae_eq_of_weaklyHarmonicOn_top_of_ball_sq_le`
* `IncompressibleNavierStokes.exists_const_ae_eq_of_divFree_of_curlFree_of_ball_sq_le`
* `IncompressibleNavierStokes.exists_nontrivial_isDistributionalCurlFreeOn`
* `IncompressibleNavierStokes.exists_not_isDistributionalCurlFreeOn`

## Source correspondence
* `sec:ins-liouville` — module overview and solenoidal–irrotational Liouville framework.
* `thm:ins-div-curl-liouville` — `laplacian_eq_gradient_spatialDiv_sub_vecCurl_vecCurl`,
  `weaklyHarmonicOn_top_of_divFree_of_curlFree`,
  `exists_const_ae_eq_of_weaklyHarmonicOn_top_of_ball_sq_le`,
  `exists_const_ae_eq_of_divFree_of_curlFree_of_ball_sq_le`.
* `prop:ins-nonvacuity-witnesses` — `exists_nontrivial_isDistributionalCurlFreeOn`,
  `exists_not_isDistributionalCurlFreeOn`.
-/

@[expose] public section

namespace IncompressibleNavierStokes

open EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Laplacian RealInnerProductSpace Topology

/-! ### Classical vector-calculus Laplacian–divergence–curl identity -/

/-- Classical three-dimensional vector-calculus identity
$\Delta F(x) = \nabla(\mathrm{div}\,F)(x) - \mathrm{curl}(\mathrm{curl}\,F)(x)$ for every twice
continuously differentiable vector field $F : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem laplacian_eq_gradient_spatialDiv_sub_vecCurl_vecCurl {F : Vec3 → Vec3}
    (hF : ContDiff ℝ 2 F) (x : Vec3) :
    Δ F x = ∇ (spatialDiv F) x - vecCurl (vecCurl F) x := by
  let b := basisFun (Fin 3) ℝ
  have hb : ∀ j : Fin 3, single j (1 : ℝ) = b j := fun j ↦ by simp [b]
  have hFi : ∀ k : Fin 3, ContDiff ℝ 2 (fun y ↦ F y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hF
  have hd_inner : ∀ k j : Fin 3, Differentiable ℝ (fun y ↦ fderiv ℝ (fun z ↦ F z k) y (b j)) :=
    fun k j ↦ (((hFi k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      |>.differentiable one_ne_zero
  have hsymm : ∀ k i j : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ F z k) y (b j)) x (b i) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ F z k) y (b i)) x (b j) := by
    intro k i j
    have hf' : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ F z k)) x :=
      ((hFi k).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hs := ((hFi k).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (b i) (b j)
    rw [fderiv_clm_apply hf' (differentiableAt_const _),
      fderiv_clm_apply hf' (differentiableAt_const _)]
    simpa using hs
  have hlap_coord : ∀ i : Fin 3, Δ F x i =
      ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ F z i) y (b j)) x (b j) := by
    intro i
    have hclm := (hF.contDiffAt (x := x)).laplacian_CLM_comp_left (l := (proj i : Vec3 →L[ℝ] ℝ))
    have hcomp : (⇑(proj i : Vec3 →L[ℝ] ℝ) ∘ F) = fun y ↦ F y i := rfl
    have hf' : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ F z i)) x :=
      ((hFi i).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hsum := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (x := x) hf'
    simpa [hcomp] using hclm.symm.trans hsum
  have hdiv_grad : ∀ i : Fin 3, ∇ (spatialDiv F) x i =
      ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ F z j) y (b j)) x (b i) := by
    intro i
    have hg : ∇ (spatialDiv F) x i = fderiv ℝ (spatialDiv F) x (b i) := by
      have hi : ∇ (spatialDiv F) x i = ⟪∇ (spatialDiv F) x, b i⟫ := by
        rw [PiLp.inner_apply]; simp [b]
      rw [hi, inner_gradient_left]
    rw [hg, show spatialDiv F = fun y ↦ ∑ j : Fin 3, fderiv ℝ (fun z ↦ F z j) y (b j) from
      funext fun y ↦ by simp [spatialDiv_apply, b]]
    rw [fderiv_fun_sum fun j _ ↦ hd_inner j j x]
    simp
  ext i
  rw [hlap_coord i, PiLp.sub_apply, hdiv_grad i]
  fin_cases i
  · simp only [Fin.zero_eta, vecCurl_apply, curlIndexPair_zero, curlIndexPair_one,
      curlIndexPair_two, Fin.sum_univ_three, hb]
    rw [fderiv_fun_sub (hd_inner 1 0 x) (hd_inner 0 1 x),
      fderiv_fun_sub (hd_inner 0 2 x) (hd_inner 2 0 x)]
    simp only [sub_apply]
    linarith [hsymm 1 0 1, hsymm 2 0 2]
  · simp only [Fin.mk_one, vecCurl_apply, curlIndexPair_zero, curlIndexPair_one,
      curlIndexPair_two, Fin.sum_univ_three, hb]
    rw [fderiv_fun_sub (hd_inner 2 1 x) (hd_inner 1 2 x),
      fderiv_fun_sub (hd_inner 1 0 x) (hd_inner 0 1 x)]
    simp only [sub_apply]
    linarith [hsymm 0 1 0, hsymm 2 1 2]
  · simp only [Fin.reduceFinMk, vecCurl_apply, curlIndexPair_zero, curlIndexPair_one,
      curlIndexPair_two, Fin.sum_univ_three, hb]
    rw [fderiv_fun_sub (hd_inner 0 2 x) (hd_inner 2 0 x),
      fderiv_fun_sub (hd_inner 2 1 x) (hd_inner 1 2 x)]
    simp only [sub_apply]
    linarith [hsymm 0 2 0, hsymm 1 2 1]

/-! ### Distributional div–curl bridge to `TauCeti.WeaklyHarmonicOn` -/

/-- Every vector field $w : \mathbb{R}^3 \to \mathbb{R}^3$ that is both distributionally
divergence-free and distributionally curl-free on $\mathbb{R}^3$ is weakly harmonic on
$\mathbb{R}^3$ in the sense of `TauCeti.WeaklyHarmonicOn`. -/
theorem weaklyHarmonicOn_top_of_divFree_of_curlFree {w : Vec3 → Vec3}
    (hdiv : IsDistributionalDivFreeOn Set.univ w)
    (hcurl : IsDistributionalCurlFreeOn Set.univ w) :
    TauCeti.WeaklyHarmonicOn volume (⊤ : Opens Vec3) w := by
  rw [isDistributionalDivFreeOn_iff] at hdiv
  rw [isDistributionalCurlFreeOn_iff] at hcurl
  rw [TauCeti.weaklyHarmonicOn_iff]
  refine ⟨hdiv.1, fun φ ↦ ?_⟩
  have hint_smul : Integrable (fun x ↦ Δ (φ : Vec3 → ℝ) x • w x) volume :=
    (locallyIntegrableOn_univ.mp hdiv.1).integrable_smul_left_of_hasCompactSupport
      (φ.contDiff.of_le (by simp)).continuous_laplacian φ.hasCompactSupport.laplacian
  ext i
  rw [PiLp.zero_apply, eval_integral_piLp (integrable_piLp_iff.mp hint_smul) i]
  let singleCLM : ℝ →L[ℝ] Vec3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (single i 1)
  let F : Vec3 → Vec3 := fun x ↦ singleCLM (φ x)
  have hF_cd : ContDiff ℝ ∞ F := singleCLM.contDiff.comp φ.contDiff
  have hF_cs : HasCompactSupport F := φ.hasCompactSupport.comp_left (map_zero singleCLM)
  let ψ : Vec3 → ℝ := spatialDiv F
  have hψ_cd : ContDiff ℝ ∞ ψ := hF_cd.spatialDiv (by simp)
  have hψ_cs : HasCompactSupport ψ := hF_cs.spatialDiv
  let Φ : Vec3 → Vec3 := vecCurl F
  have hΦ_cd : ContDiff ℝ ∞ Φ := hF_cd.vecCurl (by simp)
  have hΦ_cs : HasCompactSupport Φ := hF_cs.vecCurl
  have h0_div : ∫ x, ⟪w x, ∇ ψ x⟫ = 0 := by
    simpa [Measure.restrict_univ] using hdiv.2 ψ hψ_cd hψ_cs (subset_univ _)
  have h0_curl : ∫ x, ⟪w x, vecCurl Φ x⟫ = 0 := by
    simpa [Measure.restrict_univ] using hcurl.2 Φ hΦ_cd hΦ_cs (subset_univ _)
  have hpt : ∀ x : Vec3, (Δ (φ : Vec3 → ℝ) x • w x) i = ⟪w x, ∇ ψ x⟫ - ⟪w x, vecCurl Φ x⟫ := by
    intro x
    have hφ2 : ContDiffAt ℝ 2 (φ : Vec3 → ℝ) x := (φ.contDiff.of_le (by simp)).contDiffAt
    have hlapF : Δ F x = singleCLM (Δ (φ : Vec3 → ℝ) x) :=
      hφ2.laplacian_CLM_comp_left (l := singleCLM)
    have hlhs : ⟪w x, Δ F x⟫ = (Δ (φ : Vec3 → ℝ) x • w x) i := by
      rw [hlapF, PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [singleCLM, mul_comm]
      · intro j _ hji; simp [singleCLM, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [← hlhs, laplacian_eq_gradient_spatialDiv_sub_vecCurl_vecCurl (hF_cd.of_le (by simp)) x,
      inner_sub_right]
  have hint_g : Integrable (fun x ↦ ⟪w x, ∇ ψ x⟫) volume :=
    ((⟨∇ ψ, hψ_cd.gradient_right (by simp), hψ_cs.gradient, subset_univ _⟩ :
      𝓓((⊤ : Opens Vec3), Vec3)).integrable_bilin (innerSL ℝ) hdiv.1).congr
      (Eventually.of_forall fun _ ↦ (innerSL_apply_apply ℝ _ _).trans (real_inner_comm _ _))
  have hint_c : Integrable (fun x ↦ ⟪w x, vecCurl Φ x⟫) volume :=
    ((⟨vecCurl Φ, hΦ_cd.vecCurl (by simp), hΦ_cs.vecCurl, subset_univ _⟩ :
      𝓓((⊤ : Opens Vec3), Vec3)).integrable_bilin (innerSL ℝ) hdiv.1).congr
      (Eventually.of_forall fun _ ↦ (innerSL_apply_apply ℝ _ _).trans (real_inner_comm _ _))
  simp_rw [hpt]
  rw [integral_sub hint_g hint_c, h0_div, h0_curl, sub_zero]

/-! ### Uniform-local-$L^2$ harmonic and solenoidal–irrotational Liouville theorems -/

/-- Weakly harmonic Liouville theorem in uniform local $L^2$ on $\mathbb{R}^3$: if
$w : \mathbb{R}^3 \to \mathbb{R}^3$ is weakly harmonic on $\mathbb{R}^3$ and its squared norm is
integrable with integral at most $M$ on every unit ball $B(x_0, 1)$, then $w$ agrees almost
everywhere with a constant vector $c \in \mathbb{R}^3$. -/
theorem exists_const_ae_eq_of_weaklyHarmonicOn_top_of_ball_sq_le {w : Vec3 → Vec3} {M : ℝ}
    (hw : TauCeti.WeaklyHarmonicOn volume (⊤ : Opens Vec3) w)
    (hL2_uloc : ∀ x₀ : Vec3, IntegrableOn (fun x ↦ ‖w x‖ ^ 2) (euclidBall x₀ 1) volume ∧
      (∫ x in euclidBall x₀ 1, ‖w x‖ ^ 2) ≤ M) :
    ∃ c : Vec3, w =ᵐ[volume] Function.const Vec3 c := by
  obtain ⟨v, hv_harm, hwv_ae⟩ := hw.exists_harmonicOnNhd_ae_eq
  have hwv : w =ᵐ[volume] v := by simpa [Opens.coe_top, Measure.restrict_univ] using hwv_ae
  have hv_univ : HarmonicOnNhd v univ := by simpa [Opens.coe_top] using hv_harm
  let V₀ : ℝ := volume.real (ball (0 : Vec3) (1 / 2))
  have hV₀_pos : 0 < V₀ := Metric.measureReal_ball_pos volume (0 : Vec3) (by norm_num)
  let B₀ : ℝ := Real.sqrt (M / V₀)
  have hv_bdd : ∀ x : Vec3, ‖v x‖ ≤ B₀ := fun x ↦ by
    have hcb : HarmonicOnNhd v (closedBall x (1 / 2)) := hv_univ.mono (subset_univ _)
    have hmvp := hcb.measureReal_ball_mul_norm_sq_le_setIntegral (μ := volume)
    have hvol : volume.real (ball x (1 / 2)) = V₀ :=
      Measure.addHaar_real_ball_center volume x (1 / 2)
    have hsub : ball x (1 / 2) ⊆ euclidBall x 1 := by
      rw [euclidBall_def]; exact ball_subset_ball (by norm_num)
    have hae_sq : (fun y ↦ ‖v y‖ ^ 2) =ᵐ[volume.restrict (euclidBall x 1)]
        (fun y ↦ ‖w y‖ ^ 2) :=
      (ae_restrict_of_ae hwv.symm).mono fun y hy ↦ congr_arg (fun z : Vec3 ↦ ‖z‖ ^ 2) hy
    have hv_int1 : IntegrableOn (fun y ↦ ‖v y‖ ^ 2) (euclidBall x 1) volume :=
      (hL2_uloc x).1.congr_fun_ae hae_sq.symm
    have hmono : (∫ y in ball x (1 / 2), ‖v y‖ ^ 2) ≤ M :=
      (setIntegral_mono_set hv_int1 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hsub.eventuallySubset).trans ((integral_congr_ae hae_sq).trans_le (hL2_uloc x).2)
    have hsq : ‖v x‖ ^ 2 ≤ M / V₀ := by
      rw [le_div_iff₀ hV₀_pos, mul_comm, ← hvol]
      exact hmvp.trans hmono
    exact Real.le_sqrt_of_sq_le hsq
  exact ⟨v 0, hwv.trans (Eventually.of_forall fun x ↦ hv_univ.eq_of_norm_le_const hv_bdd x 0)⟩

/-- Three-dimensional solenoidal–irrotational Liouville theorem in uniform local $L^2$: if
$w : \mathbb{R}^3 \to \mathbb{R}^3$ is distributionally divergence-free and distributionally
curl-free on $\mathbb{R}^3$ and its squared norm is integrable with integral at most $M$ on every
unit ball $B(x_0, 1)$, then $w$ agrees almost everywhere with a constant vector $c \in
\mathbb{R}^3$. -/
theorem exists_const_ae_eq_of_divFree_of_curlFree_of_ball_sq_le {w : Vec3 → Vec3} {M : ℝ}
    (hdiv : IsDistributionalDivFreeOn Set.univ w)
    (hcurl : IsDistributionalCurlFreeOn Set.univ w)
    (hL2_uloc : ∀ x₀ : Vec3, IntegrableOn (fun x ↦ ‖w x‖ ^ 2) (euclidBall x₀ 1) volume ∧
      (∫ x in euclidBall x₀ 1, ‖w x‖ ^ 2) ≤ M) :
    ∃ c : Vec3, w =ᵐ[volume] Function.const Vec3 c :=
  exists_const_ae_eq_of_weaklyHarmonicOn_top_of_ball_sq_le
    (weaklyHarmonicOn_top_of_divFree_of_curlFree hdiv hcurl) hL2_uloc

/-! ### Non-vacuity and non-tautology witnesses for `IsDistributionalCurlFreeOn` -/

/-- Non-vacuity witness for `IsDistributionalCurlFreeOn` on $\mathbb{R}^3$: the radial gradient
field $w(x) = x = \nabla(\frac{1}{2}\|x\|^2)$ is distributionally curl-free on $\mathbb{R}^3$ and
is not almost everywhere zero. -/
theorem exists_nontrivial_isDistributionalCurlFreeOn :
    ∃ w : Vec3 → Vec3, IsDistributionalCurlFreeOn Set.univ w ∧ ¬ (w =ᵐ[volume] 0) := by
  refine ⟨id, ?_, ?_⟩
  · rw [isDistributionalCurlFreeOn_iff]
    refine ⟨locallyIntegrableOn_univ.mpr continuous_id.locallyIntegrable, fun Φ hΦ hΦ_cs _ ↦ ?_⟩
    rw [Measure.restrict_univ]
    have hibp : ∀ (i m j : Fin 3), i ≠ m →
        ∫ x : Vec3, x i * fderiv ℝ (fun y ↦ Φ y j) x (single m 1) = 0 := fun i m j him ↦ by
      have hw_i := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
        (Ω := (⊤ : Opens Vec3)) ((proj i : Vec3 →L[ℝ] ℝ).contDiff (n := 1)).contDiffOn
      have hld := hw_i.hasWeakLineDerivOn (single m 1)
      let φ_tf : 𝓓((⊤ : Opens Vec3), ℝ) :=
        ⟨fun y ↦ Φ y j, (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hΦ,
          hΦ_cs.comp_left (map_zero (proj j : Vec3 →L[ℝ] ℝ)), subset_univ _⟩
      have heq := hld.integral_lineDeriv_smul_eq_neg_integral_smul φ_tf
      have hgrad_i : ∀ x : Vec3,
          innerSL ℝ (∇ (⇑(proj i : Vec3 →L[ℝ] ℝ)) x) (single m 1) = 0 := fun x ↦ by
        rw [innerSL_apply_apply, inner_gradient_left, (proj i : Vec3 →L[ℝ] ℝ).fderiv]
        simp [him.symm]
      have hrhs : (∫ x : Vec3, (φ_tf : Vec3 → ℝ) x •
          innerSL ℝ (∇ (⇑(proj i : Vec3 →L[ℝ] ℝ)) x) (single m 1)) = 0 := by
        simp_rw [hgrad_i, smul_zero, integral_zero]
      rw [hrhs, neg_zero] at heq
      have hlhs : (fun x : Vec3 ↦ x i * fderiv ℝ (fun y ↦ Φ y j) x (single m 1)) =
          fun x ↦ lineDeriv ℝ (φ_tf : Vec3 → ℝ) x (single m 1) • (proj i : Vec3 →L[ℝ] ℝ) x :=
        funext fun x ↦ by
          rw [((φ_tf.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]
          exact mul_comm _ _
      exact (congr_arg (integral volume) hlhs).trans heq
    have hint_p : ∀ (i m j : Fin 3),
        Integrable (fun x : Vec3 ↦ x i * fderiv ℝ (fun y ↦ Φ y j) x (single m 1)) volume :=
      fun i m j ↦ by
        have hΦj_cd : ContDiff ℝ ∞ (fun y ↦ Φ y j) := (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hΦ
        have hd_cont : Continuous (fun x ↦ fderiv ℝ (fun y ↦ Φ y j) x (single m 1)) :=
          (((hΦj_cd.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const)).continuous
        have hd_cs : HasCompactSupport (fun x ↦ fderiv ℝ (fun y ↦ Φ y j) x (single m 1)) :=
          (hΦ_cs.comp_left (map_zero (proj j : Vec3 →L[ℝ] ℝ))).fderiv_apply ℝ (single m 1)
        exact ((proj i : Vec3 →L[ℝ] ℝ).continuous.mul hd_cont).integrable_of_hasCompactSupport
          hd_cs.mul_left
    let P : Fin 3 → Fin 3 → Fin 3 → Vec3 → ℝ :=
      fun i m j x ↦ x i * fderiv ℝ (fun y ↦ Φ y j) x (single m 1)
    have hpt : (fun x : Vec3 ↦ ⟪id x, vecCurl Φ x⟫) = fun x ↦
        ((P 0 1 2 x - P 0 2 1 x) + (P 1 2 0 x - P 1 0 2 x)) + (P 2 0 1 x - P 2 1 0 x) :=
      funext fun x ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [id_eq, vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
          RCLike.inner_apply, conj_trivial, P]
        ring
    rw [hpt, integral_add (f := fun x ↦ (P 0 1 2 x - P 0 2 1 x) + (P 1 2 0 x - P 1 0 2 x))
          (g := fun x ↦ P 2 0 1 x - P 2 1 0 x)
          (((hint_p 0 1 2).sub (hint_p 0 2 1)).add ((hint_p 1 2 0).sub (hint_p 1 0 2)))
          ((hint_p 2 0 1).sub (hint_p 2 1 0)),
      integral_add (f := fun x ↦ P 0 1 2 x - P 0 2 1 x) (g := fun x ↦ P 1 2 0 x - P 1 0 2 x)
          ((hint_p 0 1 2).sub (hint_p 0 2 1)) ((hint_p 1 2 0).sub (hint_p 1 0 2)),
      integral_sub (hint_p 0 1 2) (hint_p 0 2 1),
      integral_sub (hint_p 1 2 0) (hint_p 1 0 2),
      integral_sub (hint_p 2 0 1) (hint_p 2 1 0)]
    dsimp only [P]
    rw [hibp 0 1 2 (by decide), hibp 0 2 1 (by decide), hibp 1 2 0 (by decide),
      hibp 1 0 2 (by decide), hibp 2 0 1 (by decide), hibp 2 1 0 (by decide)]
    norm_num
  · intro hae
    have heq := congr_fun (Measure.eq_of_ae_eq hae continuous_id continuous_const) (single 0 1)
    have h0 := congr_arg (fun v : Vec3 ↦ v 0) heq
    simp at h0

/-- Non-tautology witness for `IsDistributionalCurlFreeOn` on $B_1 = B(0, 1)$: the planar Couette
shear slice $w(x) = (0, x_0, 0)$ has constant nonzero vorticity $(0, 0, 1)$ and is not
distributionally curl-free on $B_1$. -/
theorem exists_not_isDistributionalCurlFreeOn :
    ∃ w : Vec3 → Vec3, ¬ IsDistributionalCurlFreeOn (unitBall 1) w := by
  let w : Vec3 → Vec3 := fun x ↦ couetteSpacetimeVel 1 (x, 0)
  refine ⟨w, fun hcurl ↦ ?_⟩
  rw [isDistributionalCurlFreeOn_iff] at hcurl
  have hopen : IsOpen (unitBall 1) := by rw [unitBall_def]; exact isOpen_euclidBall 0 1
  let η : ContDiffBump (0 : Vec3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let singleCLM : ℝ →L[ℝ] Vec3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (single 2 1)
  let Φ : Vec3 → Vec3 := fun x ↦ singleCLM (η x)
  have hΦ_eq : ∀ x, Φ x = single 2 (η x) := fun x ↦ by ext j; simp [Φ, singleCLM]
  have hΦ_cd : ContDiff ℝ ∞ Φ := singleCLM.contDiff.comp η.contDiff
  have hΦ_cs : HasCompactSupport Φ := η.hasCompactSupport.comp_left (map_zero singleCLM)
  have hη_sub : tsupport (η : Vec3 → ℝ) ⊆ unitBall 1 := by
    rw [η.tsupport_eq]
    intro x hx
    rw [mem_unitBall_iff, ← dist_zero_right]
    exact (mem_closedBall.mp hx).trans_lt (by norm_num : η.rOut < 1)
  have hΦ_sub : tsupport Φ ⊆ unitBall 1 :=
    (tsupport_comp_subset (map_zero singleCLM) (η : Vec3 → ℝ)).trans hη_sub
  have h0 := hcurl.2 Φ hΦ_cd hΦ_cs hΦ_sub
  have hpt : (fun x : Vec3 ↦ ⟪w x, vecCurl Φ x⟫) =
      fun x ↦ -(lineDeriv ℝ (η : Vec3 → ℝ) x (single 0 1) • (proj 0 : Vec3 →L[ℝ] ℝ) x) :=
    funext fun x ↦ by
      have h0_c : (fun y ↦ Φ y 0) = fun _ ↦ 0 := funext fun y ↦ by simp [hΦ_eq]
      have h2_c : (fun y ↦ Φ y 2) = η := funext fun y ↦ by simp [hΦ_eq]
      have hd0 : fderiv ℝ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
      have hp0 : (proj 0 : Vec3 →L[ℝ] ℝ) x = x 0 := rfl
      rw [hp0, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [w, couetteSpacetimeVel_apply_zero, couetteSpacetimeVel_apply_one,
        couetteSpacetimeVel_apply_two, one_mul, RCLike.inner_apply, conj_trivial, mul_zero,
        zero_add, add_zero, vecCurl_apply, curlIndexPair_one, h0_c, h2_c, hd0, zero_apply,
        zero_sub, ((η.contDiff (n := 1).differentiable one_ne_zero) x).lineDeriv_eq_fderiv,
        smul_eq_mul]
      ring
  have hw0 := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
    (Ω := ⟨unitBall 1, hopen⟩) ((proj 0 : Vec3 →L[ℝ] ℝ).contDiff (n := 1)).contDiffOn
  have hld := hw0.hasWeakLineDerivOn (single 0 1)
  let η_tf : 𝓓(⟨unitBall 1, hopen⟩, ℝ) := ⟨η, η.contDiff, η.hasCompactSupport, hη_sub⟩
  have heq := hld.integral_lineDeriv_smul_eq_neg_integral_smul η_tf
  have hgrad0 : ∀ x : Vec3,
      innerSL ℝ (∇ (⇑(proj 0 : Vec3 →L[ℝ] ℝ)) x) (single 0 1) = 1 := fun x ↦ by
    rw [innerSL_apply_apply, inner_gradient_left, (proj 0 : Vec3 →L[ℝ] ℝ).fderiv]; simp
  have hset : ∫ x in unitBall 1, ⟪w x, vecCurl Φ x⟫ = ∫ x, ⟪w x, vecCurl Φ x⟫ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [vecCurl_of_notMem_tsupport fun hm ↦ hx (hΦ_sub hm), inner_zero_right]
  rw [hset, hpt, integral_neg] at h0
  change -(∫ x, lineDeriv ℝ (η_tf : Vec3 → ℝ) x (single 0 1) • (proj 0 : Vec3 →L[ℝ] ℝ) x) = 0
    at h0
  rw [heq, neg_neg] at h0
  have hint_pos : 0 < ∫ x : Vec3, (η_tf : Vec3 → ℝ) x •
      innerSL ℝ (∇ (⇑(proj 0 : Vec3 →L[ℝ] ℝ)) x) (single 0 1) := by
    simp only [hgrad0, smul_eq_mul, mul_one]
    exact η.integral_pos
  exact hint_pos.ne' h0

end IncompressibleNavierStokes

end
