module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.BeltramiBoost

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Space-Form Quermassintegrals: De Sitter Warped-Product Volume Invariance under Beltrami Boosts

Proof under standard Lean axioms that the de Sitter warped-product volume $\mathrm{deSitterVol}$
of a smooth spacelike coordinate slab is invariant whenever its upper boundary graph is mapped to
another smooth spacelike graph by a Beltrami boost $L_w \in \mathrm{SO}^+(1, n + 1)$ ($n \ge 1$).

The proof proceeds in three stages:
1. **Spherical tangential divergence theorem** (`integral_toSphere_fderiv_sub_nsmul_eq_zero`):
   for every $C^1$ function $g \colon S^n \to \mathbb{R}$ and vector $u \in \mathbb{R}^{n+1}$,
   $$\int_{S^n} \bigl(D\tilde{g}(\theta)(u) - n\, g(\theta)\langle \theta, u\rangle\bigr)\,
     \mathrm{d}\sigma(\theta) = 0,$$
   proved by applying compactly supported Euclidean divergence on $\mathbb{R}^{n+1}$ to a radially
   cut-off tangential vector field and disintegrating via polar coordinates (`HaarToSphere`).
2. **One-parameter directional boost flow** (`dirBoost`, `boostFlowHeight`): embedding any Beltrami
   boost $L_w$ at $t = \mathrm{dist}(w, e_0)$ into a smooth $1$-parameter subgroup $B_u(t)$ and
   constructing the deformed radial height $\rho(t, \theta)$ globally for all $t \in \mathbb{R}$
   via the $C^\infty$ inverse function theorem.
3. **Volume conservation**: differentiating $\mathrm{Vol}(K_t)$ in $t$ yields
   $-\int_{S^n} \bigl(D\tilde{g}(\theta)(u) - n\, g(\theta)\langle\theta, u\rangle\bigr)\,
   \mathrm{d}\sigma = 0$ for $g(\theta) = \frac{1}{n}\cosh^n\rho(t, \theta)$.

## Main declarations

* `SpaceForm.integral_toSphere_fderiv_sub_nsmul_eq_zero`: spherical tangential divergence identity.
* `SpaceForm.deSitterVol_eq_of_upperGraph_beltramiBoost`: invariance of `deSitterVol` between
  smooth spacelike coordinate slabs whose upper graphs are related by `beltramiBoost`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Spherical Tangential Divergence Identity -/

section SphericalDivergence

private lemma sphereRadialExt_smul {n : ℕ}
    (g : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanAmbient n) :
    sphereRadialExt g (r • x) = sphereRadialExt g x := by
  by_cases hx : x = 0
  · simp [hx, sphereRadialExt_def]
  · have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
    rw [sphereRadialExt_def, sphereRadialExt_def, dite_eq_right hrx, dite_eq_right hx]
    congr 1; apply Subtype.ext
    change ‖r • x‖⁻¹ • (r • x) = ‖x‖⁻¹ • x
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul,
      show r⁻¹ * ‖x‖⁻¹ * r = ‖x‖⁻¹ by field_simp [hr.ne']]

private lemma fderiv_sphereRadialExt_smul {n : ℕ}
    {g : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} {r : ℝ} (hr : 0 < r)
    (θ : Metric.sphere (0 : EuclideanAmbient n) 1) (v : EuclideanAmbient n) :
    fderiv ℝ (sphereRadialExt g) (r • (θ : EuclideanAmbient n)) v =
      r⁻¹ * fderiv ℝ (sphereRadialExt g) (θ : EuclideanAmbient n) v := by
  by_cases hg : DifferentiableAt ℝ (sphereRadialExt g) (θ : EuclideanAmbient n)
  · have hcomp : (fun y : EuclideanAmbient n ↦ sphereRadialExt g (r⁻¹ • y)) =
        sphereRadialExt g := funext fun y ↦ sphereRadialExt_smul g (inv_pos.mpr hr) y
    have hsmul_d : HasFDerivAt (fun y : EuclideanAmbient n ↦ r⁻¹ • y)
        (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanAmbient n)) (r • (θ : EuclideanAmbient n)) :=
      (hasFDerivAt_id _).const_smul r⁻¹
    have hpt : r⁻¹ • (r • (θ : EuclideanAmbient n)) = (θ : EuclideanAmbient n) :=
      inv_smul_smul₀ hr.ne' _
    have hd : HasFDerivAt (fun y ↦ sphereRadialExt g (r⁻¹ • y))
        ((fderiv ℝ (sphereRadialExt g) (θ : EuclideanAmbient n)).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanAmbient n)))
        (r • (θ : EuclideanAmbient n)) := by
      have hg' : HasFDerivAt (sphereRadialExt g)
          (fderiv ℝ (sphereRadialExt g) (r⁻¹ • (r • (θ : EuclideanAmbient n))))
          (r⁻¹ • (r • (θ : EuclideanAmbient n))) := by
        rw [hpt]; exact hg.hasFDerivAt
      have hcmp := hg'.comp (r • (θ : EuclideanAmbient n)) hsmul_d
      rw [hpt] at hcmp
      exact hcmp
    rw [hcomp] at hd
    rw [hd.fderiv]
    simp [smul_eq_mul]
  · have hnd : ¬ DifferentiableAt ℝ (sphereRadialExt g) (r • (θ : EuclideanAmbient n)) := by
      intro hd
      apply hg
      have hcomp : (fun y : EuclideanAmbient n ↦ sphereRadialExt g (r • y)) =
          sphereRadialExt g := funext fun y ↦ sphereRadialExt_smul g hr y
      rw [← hcomp]
      exact hd.comp (θ : EuclideanAmbient n) ((differentiableAt_id).const_smul r)
    rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hnd]
    simp

private lemma fderiv_sphereRadialExt_apply_self {n : ℕ}
    (g : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ)
    (x : EuclideanAmbient n) :
    fderiv ℝ (sphereRadialExt g) x x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hg : DifferentiableAt ℝ (sphereRadialExt g) x
    · have hray : ∀ᶠ t in 𝓝 (1 : ℝ), sphereRadialExt g (t • x) = sphereRadialExt g x := by
        filter_upwards [lt_mem_nhds zero_lt_one] with t ht
        exact sphereRadialExt_smul g ht x
      have hd1 : HasDerivAt (fun t : ℝ ↦ sphereRadialExt g (t • x))
          (fderiv ℝ (sphereRadialExt g) x x) 1 := by
        have hsmul : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
        have hg1 : HasFDerivAt (sphereRadialExt g)
            (fderiv ℝ (sphereRadialExt g) x) ((1 : ℝ) • x) := by
          simpa using hg.hasFDerivAt
        exact hg1.comp_hasDerivAt 1 hsmul
      have hd0 : HasDerivAt (fun t : ℝ ↦ sphereRadialExt g (t • x)) 0 1 :=
        (hasDerivAt_const (1 : ℝ) (sphereRadialExt g x)).congr_of_eventuallyEq hray
      exact hd1.unique hd0
    · rw [fderiv_zero_of_not_differentiableAt hg]; simp

/-- **Spherical tangential divergence identity**: for every function `g : S^n → ℝ` whose
degree-0 homogeneous extension `sphereRadialExt g` is `C¹` off `0`, and every vector
`u ∈ ℝ^{n+1}`, the spherical integral of `D(sphereRadialExt g)(θ)(u) - n * g(θ) * ⟪θ, u⟫`
vanishes. -/
theorem integral_toSphere_fderiv_sub_nsmul_eq_zero {n : ℕ}
    {g : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ}
    (hg : ContDiffOn ℝ 1 (sphereRadialExt g) {x | x ≠ 0}) (u : EuclideanAmbient n) :
    ∫ θ : Metric.sphere (0 : EuclideanAmbient n) 1,
        (fderiv ℝ (sphereRadialExt g) (θ : EuclideanAmbient n) u -
          (n : ℝ) * g θ * ⟪(θ : EuclideanAmbient n), u⟫)
        ∂(volume : Measure (EuclideanAmbient n)).toSphere = 0 := by
  let b1 : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let b2 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : ℝ → ℝ := fun s ↦ b1 s * (1 - b2 s)
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (b1.contDiff (n := (1 : ℕ∞))).mul (contDiff_const.sub (b2.contDiff (n := (1 : ℕ∞))))
  have hψ_zero_near_0 : ∀ s : ℝ, |s| ≤ 1 / 2 → ψ s = 0 := fun s hs ↦ by
    have hb2 : b2 s = 1 :=
      b2.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs])
    simp [ψ, hb2]
  have hψ_zero_far : ∀ s : ℝ, 3 ≤ |s| → ψ s = 0 := fun s hs ↦ by
    have hb1 : b1 s = 0 := b1.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
    simp [ψ, hb1]
  have hψ_one : ∀ s ∈ Icc (1 : ℝ) 2, ψ s = 1 := fun s hs ↦ by
    have hb1 : b1 s = 1 := b1.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
      exact hs.2)
    have hb2 : b2 s = 0 := b2.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hs.1])]; exact hs.1)
    simp [ψ, hb1, hb2]
  let χ : EuclideanAmbient n → ℝ := fun x ↦ ψ (‖x‖ ^ 2)
  have hχ_cd : ContDiff ℝ 1 χ := hψ_cd.comp (contDiff_norm_sq ℝ)
  have hχ_zero_near_0 : ∀ x : EuclideanAmbient n, ‖x‖ ≤ 1 / 2 → χ x = 0 := fun x hx ↦
    hψ_zero_near_0 (‖x‖ ^ 2) (by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg x])
  have hχ_zero_far : ∀ x : EuclideanAmbient n, 2 ≤ ‖x‖ → χ x = 0 := fun x hx ↦
    hψ_zero_far (‖x‖ ^ 2) (by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg x])
  let V : EuclideanAmbient n → EuclideanAmbient n := fun x ↦
    (χ x * sphereRadialExt g x) • (u - (⟪x, u⟫ / ‖x‖ ^ 2) • x)
  have hV_zero_ball : EqOn V 0 (Metric.ball 0 (1 / 2)) := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    simp [V, hχ_zero_near_0 x hx.le]
  have hV_cd : ContDiff ℝ 1 V := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have hev : V =ᶠ[𝓝 (0 : EuclideanAmbient n)] 0 :=
        Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 (by norm_num)) hV_zero_ball
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have h1 : ContDiffAt ℝ 1 χ x := hχ_cd.contDiffAt
      have h2 : ContDiffAt ℝ 1 (sphereRadialExt g) x := hg.contDiffAt (isOpen_ne.mem_nhds hx)
      have h3 : ContDiffAt ℝ 1 (fun y : EuclideanAmbient n ↦ ⟪y, u⟫) x :=
        contDiffAt_id.inner ℝ contDiffAt_const
      have h4 : ContDiffAt ℝ 1 (fun y : EuclideanAmbient n ↦ ‖y‖ ^ 2) x :=
        contDiffAt_id.norm_sq ℝ
      have hnsq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      exact (h1.mul h2).smul (contDiffAt_const.sub ((h3.div h4 hnsq_ne).smul contDiffAt_id))
  have hV_supp : HasCompactSupport V := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanAmbient n) 2) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [mem_closedBall_zero_iff]
    by_contra hlt; push Not at hlt
    exact hx (by simp [V, hχ_zero_far x hlt.le])
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)
  let F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun y ↦ e (V (e.symm y))
  have hF_cd : ContDiff ℝ 1 F := e.contDiff.comp (hV_cd.comp e.symm.contDiff)
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact
      (e.symm.toHomeomorph.isCompact_preimage.mpr hV_supp) fun y hy ↦ ?_
    rw [Function.mem_support] at hy
    rw [mem_preimage]
    refine subset_tsupport V ?_
    rw [Function.mem_support]
    intro h0; apply hy; simp only [F, ContinuousLinearEquiv.coe_toHomeomorph] at h0 ⊢
    rw [h0, map_zero]
  obtain ⟨hF_int, hF_int_zero⟩ := MeasureTheory.integral_divergence_eq_zero hF_cd hF_supp
  let divV : EuclideanAmbient n → ℝ := fun x ↦
    ∑ i : Fin (n + 1), (fderiv ℝ V x (EuclideanSpace.single i 1)).ofLp i
  have hdiv_comp : ∀ y : Fin (n + 1) → ℝ,
      (∑ i : Fin (n + 1), fderiv ℝ F y (Pi.single i 1) i) = divV (e.symm y) := by
    intro y
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : HasFDerivAt F
        (e.toContinuousLinearMap.comp ((fderiv ℝ V (e.symm y)).comp e.symm.toContinuousLinearMap))
        y :=
      e.hasFDerivAt.comp y (((hV_cd.differentiable one_ne_zero) (e.symm y)).hasFDerivAt.comp y
        e.symm.hasFDerivAt)
    rw [hd.fderiv]
    rfl
  have hmp : MeasurePreserving e.symm volume volume := PiLp.volume_preserving_toLp (Fin (n + 1))
  have hdivV_int : Integrable divV volume := by
    have hcomp_eq : divV ∘ e.symm =
        fun y ↦ ∑ i : Fin (n + 1), fderiv ℝ F y (Pi.single i 1) i :=
      funext fun y ↦ (hdiv_comp y).symm
    exact (hmp.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).mp
      (hcomp_eq.symm ▸ hF_int)
  have hdivV_zero : ∫ x, divV x ∂(volume : Measure (EuclideanAmbient n)) = 0 := by
    rw [← hmp.integral_comp e.symm.toHomeomorph.measurableEmbedding divV]
    simpa only [hdiv_comp] using hF_int_zero
  -- Pointwise formula for `divV (r • θ)` for `r > 0`
  have hdivV_polar : ∀ {r : ℝ} (hr : 0 < r) (θ : Metric.sphere (0 : EuclideanAmbient n) 1),
      divV (r • (θ : EuclideanAmbient n)) =
        r⁻¹ * ψ (r ^ 2) *
          (fderiv ℝ (sphereRadialExt g) (θ : EuclideanAmbient n) u -
            (n : ℝ) * g θ * ⟪(θ : EuclideanAmbient n), u⟫) := by
    intro r hr θ
    set x : EuclideanAmbient n := r • (θ : EuclideanAmbient n)
    have hnorm_x : ‖x‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere θ, mul_one]
    have hx_ne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm_x; linarith
    have hnsq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
    let a : EuclideanAmbient n → ℝ := fun y ↦ χ y * sphereRadialExt g y
    let q : EuclideanAmbient n → ℝ := fun y ↦ ⟪y, u⟫ / ‖y‖ ^ 2
    let W : EuclideanAmbient n → EuclideanAmbient n := fun y ↦ u - q y • y
    have hχ_fd : HasFDerivAt χ ((2 * deriv ψ (‖x‖ ^ 2)) • innerSL ℝ x) x := by
      have h1 := (hψ_cd.differentiable one_ne_zero (‖x‖ ^ 2)).hasDerivAt
      have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      refine (h1.comp_hasFDerivAt x h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [smul_eq_mul]; ring
    have hg_diff : DifferentiableAt ℝ (sphereRadialExt g) x :=
      (hg.contDiffAt (isOpen_ne.mem_nhds hx_ne)).differentiableAt one_ne_zero
    have ha_fd : HasFDerivAt a
        (sphereRadialExt g x • ((2 * deriv ψ (‖x‖ ^ 2)) • innerSL ℝ x) +
          χ x • fderiv ℝ (sphereRadialExt g) x) x := by
      have hm : HasFDerivAt (fun y ↦ χ y * sphereRadialExt g y)
          (χ x • fderiv ℝ (sphereRadialExt g) x +
            sphereRadialExt g x • ((2 * deriv ψ (‖x‖ ^ 2)) • innerSL ℝ x)) x :=
        hχ_fd.mul hg_diff.hasFDerivAt
      exact hm.congr_fderiv (add_comm _ _)
    have hq_fd : HasFDerivAt q
        ((‖x‖ ^ 2)⁻¹ • innerSL ℝ u - ((2 * ⟪x, u⟫) / (‖x‖ ^ 2) ^ 2) • innerSL ℝ x) x := by
      have hnum : HasFDerivAt (fun y : EuclideanAmbient n ↦ ⟪y, u⟫) (innerSL ℝ u) x := by
        simpa [real_inner_comm] using (innerSL ℝ u).hasFDerivAt
      have hden : HasFDerivAt (fun y : EuclideanAmbient n ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have hinv_den : HasFDerivAt (fun y : EuclideanAmbient n ↦ (‖y‖ ^ 2)⁻¹)
          (-((‖x‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ x)) x :=
        (hasDerivAt_inv hnsq_ne).comp_hasFDerivAt x hden
      have hmul : HasFDerivAt (fun y ↦ ⟪y, u⟫ * (‖y‖ ^ 2)⁻¹)
          (⟪x, u⟫ • (-((‖x‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ x)) +
            (‖x‖ ^ 2)⁻¹ • innerSL ℝ u) x :=
        hnum.mul hinv_den
      have hq_eq : q = fun y ↦ ⟪y, u⟫ * (‖y‖ ^ 2)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
      rw [hq_eq]
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp [hnsq_ne]; ring
    have hW_fd : HasFDerivAt W
        (-(((‖x‖ ^ 2)⁻¹ • innerSL ℝ u - ((2 * ⟪x, u⟫) / (‖x‖ ^ 2) ^ 2) • innerSL ℝ x).smulRight x +
          q x • ContinuousLinearMap.id ℝ (EuclideanAmbient n))) x := by
      have hsmul := hq_fd.smul (hasFDerivAt_id x)
      refine ((hasFDerivAt_const u x).sub hsmul).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [sub_apply, neg_apply, zero_sub, add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      abel
    have hV_fd : HasFDerivAt V
        ((sphereRadialExt g x • ((2 * deriv ψ (‖x‖ ^ 2)) • innerSL ℝ x) +
            χ x • fderiv ℝ (sphereRadialExt g) x).smulRight (W x) + a x •
          (-(((‖x‖ ^ 2)⁻¹ • innerSL ℝ u -
              ((2 * ⟪x, u⟫) / (‖x‖ ^ 2) ^ 2) • innerSL ℝ x).smulRight x +
            q x • ContinuousLinearMap.id ℝ (EuclideanAmbient n)))) x :=
      (ha_fd.smul hW_fd).congr_fderiv (add_comm _ _)
    have hWx_orth : ⟪x, W x⟫ = 0 := by
      simp only [W, q, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [div_mul_cancel₀ _ hnsq_ne, sub_self]
    have hsum1 : ∑ i : Fin (n + 1),
        (((sphereRadialExt g x • ((2 * deriv ψ (‖x‖ ^ 2)) • innerSL ℝ x) +
            χ x • fderiv ℝ (sphereRadialExt g) x).smulRight (W x))
          (EuclideanSpace.single i 1)).ofLp i =
        χ x * fderiv ℝ (sphereRadialExt g) x u := by
      have hlin : ∀ L : EuclideanAmbient n →L[ℝ] ℝ,
          (∑ i : Fin (n + 1), ((L.smulRight (W x)) (EuclideanSpace.single i 1)).ofLp i) =
            L (W x) := by
        intro L
        have hdecomp : W x = ∑ i : Fin (n + 1), (W x).ofLp i • EuclideanSpace.single i 1 := by
          apply e.injective
          ext j
          change (W x).ofLp j =
            e (∑ i : Fin (n + 1), (W x).ofLp i • EuclideanSpace.single i (1 : ℝ)) j
          rw [map_sum]
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
          have hps : ∀ i : Fin (n + 1),
              e (EuclideanSpace.single i (1 : ℝ)) j = if i = j then 1 else 0 := fun i ↦ by
            change Pi.single (M := fun _ : Fin (n + 1) ↦ ℝ) i (1 : ℝ) j = _
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
          simp_rw [hps, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
          simp
        calc ∑ i : Fin (n + 1), ((L.smulRight (W x)) (EuclideanSpace.single i 1)).ofLp i
            = ∑ i : Fin (n + 1), L (EuclideanSpace.single i 1) * (W x).ofLp i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [ContinuousLinearMap.smulRight_apply]
          _ = ∑ i : Fin (n + 1), L ((W x).ofLp i • EuclideanSpace.single i 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, smul_eq_mul, mul_comm]
          _ = L (W x) := by rw [← map_sum, ← hdecomp]
      rw [hlin]
      simp only [add_apply, smul_apply, innerSL_apply_apply, hWx_orth, smul_eq_mul,
        mul_zero, zero_add, W]
      rw [map_sub, map_smul, fderiv_sphereRadialExt_apply_self, smul_zero, sub_zero]
    have hsum2 : ∑ i : Fin (n + 1),
        (((-(((‖x‖ ^ 2)⁻¹ • innerSL ℝ u -
              ((2 * ⟪x, u⟫) / (‖x‖ ^ 2) ^ 2) • innerSL ℝ x).smulRight x +
            q x • ContinuousLinearMap.id ℝ (EuclideanAmbient n)))
          (EuclideanSpace.single i 1))).ofLp i =
        -((n : ℝ) * (⟪x, u⟫ / ‖x‖ ^ 2)) := by
      have hinner_single : ∀ v : EuclideanAmbient n, ∀ i : Fin (n + 1),
          ⟪v, EuclideanSpace.single i 1⟫ = v.ofLp i := fun v i ↦ by
        simp [EuclideanSpace.inner_single_right]
      have hcoord_single : ∀ i : Fin (n + 1), (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1 :=
        fun i ↦ by change Pi.single (M := fun _ : Fin (n + 1) ↦ ℝ) i (1 : ℝ) i = 1; simp
      calc ∑ i : Fin (n + 1), _
          = ∑ i : Fin (n + 1),
              -((‖x‖ ^ 2)⁻¹ * (u.ofLp i * x.ofLp i) -
                ((2 * ⟪x, u⟫) / (‖x‖ ^ 2) ^ 2) * (x.ofLp i * x.ofLp i) + q x) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [neg_apply, add_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
                smul_apply, innerSL_apply_apply, hinner_single, ContinuousLinearMap.id_apply,
                smul_eq_mul, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, hcoord_single,
                mul_one]
              ring
        _ = -(((‖x‖ ^ 2)⁻¹ * ∑ i : Fin (n + 1), u.ofLp i * x.ofLp i) -
              ((2 * ⟪x, u⟫) / (‖x‖ ^ 2) ^ 2) * (∑ i : Fin (n + 1), x.ofLp i ^ 2) +
              ((n : ℝ) + 1) * q x) := by
              rw [Finset.sum_neg_distrib]; congr 1
              simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
                Nat.cast_one]
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              have hsq_sum : (∑ i : Fin (n + 1), x.ofLp i * x.ofLp i) =
                  ∑ i : Fin (n + 1), x.ofLp i ^ 2 :=
                Finset.sum_congr rfl fun i _ ↦ (sq (x.ofLp i)).symm
              rw [hsq_sum]
        _ = -((n : ℝ) * (⟪x, u⟫ / ‖x‖ ^ 2)) := by
              have hux : (∑ i : Fin (n + 1), u.ofLp i * x.ofLp i) = ⟪x, u⟫ := by
                rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ by simp
              have hxx : (∑ i : Fin (n + 1), x.ofLp i ^ 2) = ‖x‖ ^ 2 := by
                rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
                refine Finset.sum_congr rfl fun i _ ↦ by simp [sq]
              rw [hux, hxx]
              dsimp only [q]
              field_simp [hnsq_ne]; ring
    have hsplit : divV x =
        (∑ i : Fin (n + 1),
          (((sphereRadialExt g x • ((2 * deriv ψ (‖x‖ ^ 2)) • innerSL ℝ x) +
              χ x • fderiv ℝ (sphereRadialExt g) x).smulRight (W x))
            (EuclideanSpace.single i 1)).ofLp i) +
        a x * (∑ i : Fin (n + 1),
          (((-(((‖x‖ ^ 2)⁻¹ • innerSL ℝ u -
                ((2 * ⟪x, u⟫) / (‖x‖ ^ 2) ^ 2) • innerSL ℝ x).smulRight x +
              q x • ContinuousLinearMap.id ℝ (EuclideanAmbient n)))
            (EuclideanSpace.single i 1))).ofLp i) := by
      dsimp only [divV]
      rw [hV_fd.fderiv]
      simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, hsum1, hsum2]
    have hgx : sphereRadialExt g x = g θ := by
      rw [sphereRadialExt_smul g hr, sphereRadialExt_of_mem_sphere]
    have hfgx : fderiv ℝ (sphereRadialExt g) x u =
        r⁻¹ * fderiv ℝ (sphereRadialExt g) (θ : EuclideanAmbient n) u :=
      fderiv_sphereRadialExt_smul hr θ u
    have hx_inner : ⟪x, u⟫ / ‖x‖ ^ 2 = r⁻¹ * ⟪(θ : EuclideanAmbient n), u⟫ := by
      rw [hnorm_x, show ⟪x, u⟫ = r * ⟪(θ : EuclideanAmbient n), u⟫ from real_inner_smul_left _ _ _]
      field_simp [hr.ne']
    dsimp only [a, χ]
    rw [hnorm_x, hgx, hfgx, ← hnorm_x, hx_inner, hnorm_x]
    ring
  -- Disintegrate `∫ divV = 0` via polar coordinates (`integral_eq_integral_Ioi_integral_toSphere`)
  have hpolar := TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) divV hdivV_int
  have hdim : Module.finrank ℝ (EuclideanAmbient n) - 1 = n := by
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  rw [hdivV_zero, hdim] at hpolar
  let I : ℝ := ∫ θ : Metric.sphere (0 : EuclideanAmbient n) 1,
    (fderiv ℝ (sphereRadialExt g) (θ : EuclideanAmbient n) u -
      (n : ℝ) * g θ * ⟪(θ : EuclideanAmbient n), u⟫)
    ∂(volume : Measure (EuclideanAmbient n)).toSphere
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      r ^ n • (∫ θ : Metric.sphere (0 : EuclideanAmbient n) 1,
        divV (r • (θ : EuclideanAmbient n))
        ∂(volume : Measure (EuclideanAmbient n)).toSphere) =
        (r ^ n * r⁻¹ * ψ (r ^ 2)) * I := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hcongr : (fun θ : Metric.sphere (0 : EuclideanAmbient n) 1 ↦
        divV (r • (θ : EuclideanAmbient n))) =
        fun θ : Metric.sphere (0 : EuclideanAmbient n) 1 ↦ (r⁻¹ * ψ (r ^ 2)) *
          (fderiv ℝ (sphereRadialExt g) (θ : EuclideanAmbient n) u -
            (n : ℝ) * g θ * ⟪(θ : EuclideanAmbient n), u⟫) :=
      funext fun θ ↦ hdivV_polar hr_pos θ
    rw [hcongr, integral_const_mul, smul_eq_mul]
    change r ^ n * ((r⁻¹ * ψ (r ^ 2)) * I) = (r ^ n * r⁻¹ * ψ (r ^ 2)) * I
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const] at hpolar
  -- Show the radial factor `∫_{r > 0} r^n * r⁻¹ * ψ(r^2) > 0`
  have hrad_pos : 0 < ∫ r in Ioi (0 : ℝ), r ^ n * r⁻¹ * ψ (r ^ 2) := by
    let φ_rad : ℝ → ℝ := fun r ↦ r ^ n * r⁻¹ * ψ (r ^ 2)
    have hφ_supp : ∀ r ∈ Ioi (0 : ℝ), r ∉ Icc (1 / 2 : ℝ) 2 → φ_rad r = 0 := by
      intro r hr hnot
      have hr_pos : 0 < r := hr
      by_cases hle : r < 1 / 2
      · have hsq : |r ^ 2| ≤ 1 / 2 := by rw [abs_of_nonneg (sq_nonneg r)]; nlinarith
        simp [φ_rad, hψ_zero_near_0 _ hsq]
      · push Not at hle
        have hgt : 2 < r := lt_of_not_ge fun h2 ↦ hnot ⟨hle, h2⟩
        have hsq : 3 ≤ |r ^ 2| := by rw [abs_of_nonneg (sq_nonneg r)]; nlinarith
        simp [φ_rad, hψ_zero_far _ hsq]
    have hφ_cont : ContinuousOn φ_rad (Ioi 0) := by
      refine ((continuousOn_pow n).mul (continuousOn_id.inv₀ fun r hr ↦ ne_of_gt hr)).mul ?_
      exact (hψ_cd.continuous.comp (continuous_pow 2)).continuousOn
    have hφ_int_Icc : IntegrableOn φ_rad (Icc (1 / 2 : ℝ) 2) volume :=
      (hφ_cont.mono fun r hr ↦ mem_Ioi.mpr (by linarith [hr.1])).integrableOn_compact isCompact_Icc
    have hφ_int : IntegrableOn φ_rad (Ioi 0) volume :=
      hφ_int_Icc.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr ↦ hφ_supp r hr.1 hr.2
    have hφ_nonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ φ_rad r := fun r hr ↦ by
      have hr_pos : 0 < r := hr
      have hb1_nn : 0 ≤ b1 (r ^ 2) := b1.nonneg
      have hb2_le : b2 (r ^ 2) ≤ 1 := b2.le_one
      exact mul_nonneg (mul_nonneg (pow_nonneg hr_pos.le n) (inv_nonneg.mpr hr_pos.le))
        (mul_nonneg hb1_nn (sub_nonneg.mpr hb2_le))
    have hsub_pos : 0 < ∫ r in Ioo (1 : ℝ) (Real.sqrt 2), φ_rad r := by
      have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      have hmin : ∀ r ∈ Ioo (1 : ℝ) (Real.sqrt 2), (1 / 2 : ℝ) ≤ φ_rad r := fun r hr ↦ by
        have hr1 : 1 ≤ r ^ 2 := by nlinarith [hr.1]
        have hr2 : r ^ 2 ≤ 2 := by
          have := (Real.lt_sqrt (by linarith [hr.1])).mp hr.2
          linarith
        have hψ1 : ψ (r ^ 2) = 1 := hψ_one (r ^ 2) ⟨hr1, hr2⟩
        have hpow : (1 : ℝ) ≤ r ^ n := one_le_pow₀ hr.1.le
        have hinv : (2 : ℝ)⁻¹ ≤ r⁻¹ := by
          refine inv_anti₀ (by linarith [hr.1]) ?_
          have hsq2 : r ^ 2 < 4 := by linarith
          nlinarith [hr.1]
        dsimp only [φ_rad]
        rw [hψ1, mul_one]
        nlinarith
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Ioo 1 (Real.sqrt 2)) volume :=
        integrableOn_const measure_Ioo_lt_top.ne
      have hle_int := setIntegral_mono_on hconst_int
        (hφ_int.mono_set fun r hr ↦ mem_Ioi.mpr (by linarith [hr.1]))
        measurableSet_Ioo hmin
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
        max_eq_left (by linarith)] at hle_int
      nlinarith
    refine hsub_pos.trans_le (setIntegral_mono_set hφ_int ?_ ?_)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ hφ_nonneg r hr
    · exact Eventually.of_forall fun r hr ↦ mem_Ioi.mpr (by linarith [hr.1])
  exact (mul_eq_zero.mp hpolar.symm).resolve_left hrad_pos.ne'

end SphericalDivergence

/-! ### 2. One-Parameter Directional Boost Subgroup and Deformed Height Flow -/

section BoostFlow

/-- Unit-direction 1-parameter Lorentz boost $B_u(t) \in \mathrm{SO}^+(1, n + 1)$ along a vector
$u \in \mathbb{R}^{n+1}$ (with $\|u\| = 1$ in applications). -/
private def dirBoost {n : ℕ} (u : EuclideanAmbient n) (t : ℝ) :
    DeSitterAmbient n →L[ℝ] DeSitterAmbient n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (Real.cosh t * v.1 + Real.sinh t * ⟪u, v.2⟫,
          v.2 + (Real.sinh t * v.1 + (Real.cosh t - 1) * ⟪u, v.2⟫) • u)
      map_add' := fun x y ↦ by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring
        · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
          have h : (Real.sinh t * (x.1 + y.1) + (Real.cosh t - 1) * (⟪u, x.2⟫ + ⟪u, y.2⟫)) • u =
              (Real.sinh t * x.1 + (Real.cosh t - 1) * ⟪u, x.2⟫) • u +
                (Real.sinh t * y.1 + (Real.cosh t - 1) * ⟪u, y.2⟫) • u := by
            rw [← add_smul]; congr 1; ring
          rw [h]; abel
      map_smul' := fun c x ↦ by
        apply Prod.ext
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right,
            RingHom.id_apply]; ring
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right,
            RingHom.id_apply, smul_add, smul_smul]
          congr 2; ring }

private lemma dirBoost_apply {n : ℕ} (u : EuclideanAmbient n) (t : ℝ) (v : DeSitterAmbient n) :
    dirBoost u t v =
      (Real.cosh t * v.1 + Real.sinh t * ⟪u, v.2⟫,
        v.2 + (Real.sinh t * v.1 + (Real.cosh t - 1) * ⟪u, v.2⟫) • u) := rfl

private lemma dirBoost_zero {n : ℕ} (u : EuclideanAmbient n) (v : DeSitterAmbient n) :
    dirBoost u 0 v = v := by
  apply Prod.ext <;> simp [dirBoost_apply]

private lemma dirBoost_add {n : ℕ} {u : EuclideanAmbient n} (hu : ‖u‖ = 1) (s t : ℝ)
    (v : DeSitterAmbient n) :
    dirBoost u (s + t) v = dirBoost u s (dirBoost u t v) := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  apply Prod.ext
  · simp only [dirBoost_apply, inner_add_right, real_inner_smul_right, huu, mul_one,
      Real.cosh_add, Real.sinh_add]
    ring
  · simp only [dirBoost_apply, inner_add_right, real_inner_smul_right, huu, mul_one,
      Real.cosh_add, Real.sinh_add, add_assoc, ← add_smul]
    congr 2; ring

private lemma dirBoost_neg_left_inv {n : ℕ} {u : EuclideanAmbient n} (hu : ‖u‖ = 1) (t : ℝ)
    (v : DeSitterAmbient n) :
    dirBoost u (-t) (dirBoost u t v) = v := by
  rw [← dirBoost_add hu, neg_add_cancel, dirBoost_zero]

private lemma dirBoost_neg_right_inv {n : ℕ} {u : EuclideanAmbient n} (hu : ‖u‖ = 1) (t : ℝ)
    (v : DeSitterAmbient n) :
    dirBoost u t (dirBoost u (-t) v) = v := by
  rw [← dirBoost_add hu, add_neg_cancel, dirBoost_zero]

private lemma lorentzForm_dirBoost {n : ℕ} {u : EuclideanAmbient n} (hu : ‖u‖ = 1) (t : ℝ)
    (x y : DeSitterAmbient n) :
    TauCeti.lorentzForm (dirBoost u t x) (dirBoost u t y) = TauCeti.lorentzForm x y := by
  have hu_sq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
  simp only [dirBoost_apply, TauCeti.lorentzForm_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_sq, mul_one]
  rw [show ⟪x.2, u⟫ = ⟪u, x.2⟫ from real_inner_comm u x.2]
  have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  linear_combination (⟪u, x.2⟫ * ⟪u, y.2⟫ - x.1 * y.1) * hcs

private lemma beltramiBoost_eq_dirBoost {n : ℕ} {w : HypAmbient n}
    (hw : w ≠ HyperbolicSpace.origin) :
    ∃ u : EuclideanAmbient n, ‖u‖ = 1 ∧
      beltramiBoost w = dirBoost u (dist w HyperbolicSpace.origin) := by
  set d := dist w HyperbolicSpace.origin
  have hd_pos : 0 < d := dist_pos.mpr hw
  have hsh_pos : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd_pos
  set w0 := (w.toHyperboloid : DeSitterAmbient n).1
  set wb := (w.toHyperboloid : DeSitterAmbient n).2
  have hw0 : w0 = Real.cosh d := by
    have hc := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0) w
      HyperbolicSpace.origin
    simp only [neg_neg, Real.sqrt_one, one_mul, HyperbolicSpace.coe_toHyperboloid_origin,
      TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg] at hc
    exact hc.symm
  have hwb_norm : ‖wb‖ = Real.sinh d := by
    have hsq := hyp_time_sq w
    have hwb_sq : ‖wb‖ ^ 2 = Real.sinh d ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq d
      change w0 ^ 2 = 1 + ‖wb‖ ^ 2 at hsq
      rw [hw0] at hsq; linarith
    rw [← Real.sqrt_sq (norm_nonneg wb), hwb_sq, Real.sqrt_sq hsh_pos.le]
  let u : EuclideanAmbient n := (Real.sinh d)⁻¹ • wb
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsh_pos.le), hwb_norm,
      inv_mul_cancel₀ hsh_pos.ne']
  have hwb_eq : wb = Real.sinh d • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hsh_pos.ne', one_smul]
  refine ⟨u, hu_norm, ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hc1_pos : 0 < 1 + Real.cosh d := by linarith [Real.cosh_pos d]
  have hsh_sq : Real.sinh d ^ 2 / (1 + Real.cosh d) = Real.cosh d - 1 := by
    field_simp [hc1_pos.ne']
    linarith [Real.cosh_sq_sub_sinh_sq d]
  apply Prod.ext
  · simp only [beltramiBoost_apply, dirBoost_apply]
    change w0 * v.1 + ⟪wb, v.2⟫ = Real.cosh d * v.1 + Real.sinh d * ⟪u, v.2⟫
    rw [hw0, hwb_eq, real_inner_smul_left]
  · simp only [beltramiBoost_apply, dirBoost_apply]
    change v.2 + (v.1 + ⟪wb, v.2⟫ / (1 + w0)) • wb =
      v.2 + (Real.sinh d * v.1 + (Real.cosh d - 1) * ⟪u, v.2⟫) • u
    rw [hw0, hwb_eq, real_inner_smul_left, smul_smul]
    congr 1; congr 1
    rw [show (v.1 + Real.sinh d * ⟪u, v.2⟫ / (1 + Real.cosh d)) * Real.sinh d =
        Real.sinh d * v.1 + (Real.sinh d ^ 2 / (1 + Real.cosh d)) * ⟪u, v.2⟫ by ring,
      hsh_sq]

/-- Implicit defining function for the boosted upper graph at time `t`, spatial ray `x ≠ 0`,
and radial height `r`: `(B_u(-t) (sinh r, (cosh r / ‖x‖) • x)).1 - sinh(ρ₀(y.2 / ‖y.2‖))`. -/
private def boostFlowPred {n : ℕ} (ρ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ)
    (u : EuclideanAmbient n) (t : ℝ) (x : EuclideanAmbient n) (r : ℝ) : ℝ :=
  let y := dirBoost u (-t) (Real.sinh r, (Real.cosh r / ‖x‖) • x)
  y.1 - Real.sinh (sphereRadialExt ρ₀ y.2)

private lemma boostFlow_pt_mem_deSitter {n : ℕ} {u : EuclideanAmbient n} (hu : ‖u‖ = 1)
    (t : ℝ) {x : EuclideanAmbient n} (hx : x ≠ 0) (r : ℝ) :
    let y := dirBoost u (-t) (Real.sinh r, (Real.cosh r / ‖x‖) • x)
    TauCeti.lorentzForm y y = 1 ∧ y.2 ≠ 0 := by
  intro y
  have hlor : TauCeti.lorentzForm y y = 1 := by
    dsimp only [y]
    rw [lorentzForm_dirBoost hu, TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_of_nonneg (div_nonneg (Real.cosh_pos r).le (norm_nonneg x)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
    linarith [Real.cosh_sq_sub_sinh_sq r]
  refine ⟨hlor, fun hy2 ↦ ?_⟩
  rw [TauCeti.lorentzForm_apply, hy2, inner_zero_left] at hlor
  nlinarith [sq_nonneg y.1]

private lemma contDiffAt_boostFlowPred {n : ℕ}
    {ρ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ₀ : IsSmoothDeSitterGraph ρ₀)
    {u : EuclideanAmbient n} (hu : ‖u‖ = 1)
    (t : ℝ) {x : EuclideanAmbient n} (hx : x ≠ 0) (r : ℝ) :
    ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦
      boostFlowPred ρ₀ u q.1.1 q.1.2 q.2) ((t, x), r) := by
  let a₀ : (ℝ × EuclideanAmbient n) × ℝ := ((t, x), r)
  let Y : (ℝ × EuclideanAmbient n) × ℝ → DeSitterAmbient n := fun q ↦
    dirBoost u (-q.1.1) (Real.sinh q.2, (Real.cosh q.2 / ‖q.1.2‖) • q.1.2)
  have hqt : ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦ q.1.1) a₀ :=
    contDiffAt_fst.comp a₀ contDiffAt_fst
  have hqx : ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦ q.1.2) a₀ :=
    contDiffAt_snd.comp a₀ contDiffAt_fst
  have hqr : ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦ q.2) a₀ := contDiffAt_snd
  have hnorm_cd : ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦ ‖q.1.2‖) a₀ :=
    hqx.norm ℝ hx
  have hv1 : ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦ Real.sinh q.2) a₀ :=
    Real.contDiff_sinh.contDiffAt.comp a₀ hqr
  have hv2 : ContDiffAt ℝ ⊤
      (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦ (Real.cosh q.2 / ‖q.1.2‖) • q.1.2) a₀ :=
    ((Real.contDiff_cosh.contDiffAt.comp a₀ hqr).div hnorm_cd (norm_ne_zero_iff.mpr hx)).smul hqx
  have hct : ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦ Real.cosh (-q.1.1)) a₀ :=
    Real.contDiff_cosh.contDiffAt.comp a₀ hqt.neg
  have hst : ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦ Real.sinh (-q.1.1)) a₀ :=
    Real.contDiff_sinh.contDiffAt.comp a₀ hqt.neg
  have hin : ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦
      ⟪u, (Real.cosh q.2 / ‖q.1.2‖) • q.1.2⟫) a₀ := contDiffAt_const.inner ℝ hv2
  have hY1 : ContDiffAt ℝ ⊤ (fun q ↦ (Y q).1) a₀ := (hct.mul hv1).add (hst.mul hin)
  have hY2 : ContDiffAt ℝ ⊤ (fun q ↦ (Y q).2) a₀ :=
    hv2.add (((hst.mul hv1).add ((hct.sub contDiffAt_const).mul hin)).smul contDiffAt_const)
  have hY2_ne : (Y a₀).2 ≠ 0 := (boostFlow_pt_mem_deSitter hu t hx r).2
  have hρ_cd : ContDiffAt ℝ ⊤ (sphereRadialExt ρ₀) (Y a₀).2 :=
    hρ₀.1.contDiffAt (isOpen_ne.mem_nhds hY2_ne)
  have hY2_full : ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦ (Y q).2) a₀ := by
    change ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦
        (Real.cosh q.2 / ‖q.1.2‖) • q.1.2 +
          (Real.sinh (-q.1.1) * Real.sinh q.2 +
            (Real.cosh (-q.1.1) - 1) * ⟪u, (Real.cosh q.2 / ‖q.1.2‖) • q.1.2⟫) • u) a₀
    exact hv2.add (((hst.mul hv1).add ((hct.sub contDiffAt_const).mul hin)).smul contDiffAt_const)
  have hρY : ContDiffAt ℝ ⊤ (fun q : (ℝ × EuclideanAmbient n) × ℝ ↦
      sphereRadialExt ρ₀ (Y q).2) a₀ :=
    ContDiffAt.comp (g := sphereRadialExt ρ₀) (f := fun q ↦ (Y q).2) a₀ hρ_cd hY2_full
  exact hY1.sub (ContDiffAt.comp (g := Real.sinh) a₀ Real.contDiff_sinh.contDiffAt hρY)

/-- Along every ray `(t, x)` (`x ≠ 0`), the derivative `∂_r boostFlowPred` is strictly positive
at every root, because orthogonal decomposition of `γ'.2` along `θy` yields
`|Dρ₀(θy)(γ'.2)| ≤ |Dρ₀(θy)| * ‖w‖ < cosh(ρ₀ θy) * (γ'.1 / cosh(ρ₀ θy)) = γ'.1`. -/
private lemma deriv_boostFlowPred_pos {n : ℕ}
    {ρ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ₀ : IsSmoothDeSitterGraph ρ₀)
    {u : EuclideanAmbient n} (hu : ‖u‖ = 1)
    (t : ℝ) {x : EuclideanAmbient n} (hx : x ≠ 0) (r : ℝ)
    (hroot : boostFlowPred ρ₀ u t x r = 0) :
    0 < deriv (fun s ↦ boostFlowPred ρ₀ u t x s) r := by
  let θx : Metric.sphere (0 : EuclideanAmbient n) 1 :=
    ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  have hpt_eq : ∀ s : ℝ, ((Real.cosh s / ‖x‖) • x : EuclideanAmbient n) =
      Real.cosh s • (θx : EuclideanAmbient n) := fun s ↦ by
    dsimp only [θx]; rw [smul_smul, div_eq_mul_inv]
  let γ : ℝ → DeSitterAmbient n := fun s ↦ dirBoost u (-t) (deSitterCoordPt s θx)
  let γ' : DeSitterAmbient n :=
    dirBoost u (-t) (Real.cosh r, Real.sinh r • (θx : EuclideanAmbient n))
  have hγ_deriv : HasDerivAt γ γ' r := by
    have hc : HasDerivAt (fun s : ℝ ↦ deSitterCoordPt s θx)
        (Real.cosh r, Real.sinh r • (θx : EuclideanAmbient n)) r :=
      (Real.hasDerivAt_sinh r).prodMk ((Real.hasDerivAt_cosh r).smul_const _)
    exact (dirBoost u (-t)).hasFDerivAt.comp_hasDerivAt r hc
  have hγ2_ne : (γ r).2 ≠ 0 := by
    have h := (boostFlow_pt_mem_deSitter hu t hx r).2
    simpa only [γ, deSitterCoordPt_def, hpt_eq] using h
  -- `γ'` is future-timelike with `⟨γ', γ'⟩_L = -1`, `(γ').1 > 0`, and `⟨γ r, γ'⟩_L = 0`.
  have hγ'_lor : TauCeti.lorentzForm γ' γ' = -1 := by
    dsimp only [γ']
    rw [lorentzForm_dirBoost hu, TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_eq_of_mem_sphere θx, one_pow, mul_one]
    linarith [Real.cosh_sq_sub_sinh_sq r]
  have hγ'_fst_pos : 0 < γ'.1 := by
    dsimp only [γ', dirBoost_apply]
    have hcs : |⟪u, (θx : EuclideanAmbient n)⟫| ≤ 1 := by
      have := abs_real_inner_le_norm u (θx : EuclideanAmbient n)
      rwa [hu, norm_eq_of_mem_sphere θx, mul_one] at this
    have h1 : |Real.sinh (-t) * ⟪u, (θx : EuclideanAmbient n)⟫ * Real.sinh r| ≤
        |Real.sinh (-t)| * |Real.sinh r| := by
      rw [abs_mul, abs_mul]
      calc |Real.sinh (-t)| * |⟪u, (θx : EuclideanAmbient n)⟫| * |Real.sinh r|
          ≤ |Real.sinh (-t)| * 1 * |Real.sinh r| := by gcongr
        _ = |Real.sinh (-t)| * |Real.sinh r| := by ring
    have hlt1 : |Real.sinh (-t)| < Real.cosh (-t) := by
      have : |Real.sinh (-t)| ^ 2 < Real.cosh (-t) ^ 2 := by
        rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq (-t)]
      nlinarith [abs_nonneg (Real.sinh (-t)), Real.cosh_pos (-t)]
    have hlt2 : |Real.sinh r| < Real.cosh r := by
      have : |Real.sinh r| ^ 2 < Real.cosh r ^ 2 := by
        rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq r]
      nlinarith [abs_nonneg (Real.sinh r), Real.cosh_pos r]
    have hprod : |Real.sinh (-t)| * |Real.sinh r| < Real.cosh (-t) * Real.cosh r :=
      mul_lt_mul'' hlt1 hlt2 (abs_nonneg _) (abs_nonneg _)
    have hrew : Real.cosh (-t) * Real.cosh r +
        Real.sinh (-t) * ⟪u, Real.sinh r • (θx : EuclideanAmbient n)⟫ =
        Real.cosh (-t) * Real.cosh r +
          Real.sinh (-t) * ⟪u, (θx : EuclideanAmbient n)⟫ * Real.sinh r := by
      rw [real_inner_smul_right]; ring
    rw [hrew]
    linarith [(abs_lt.mp (h1.trans_lt hprod)).1]
  have hγγ'_orth : TauCeti.lorentzForm (γ r) γ' = 0 := by
    dsimp only [γ, γ']
    rw [lorentzForm_dirBoost hu, deSitterCoordPt_def, TauCeti.lorentzForm_apply,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere θx, one_pow]
    ring
  -- At the root `hroot`, `(γ r).1 = sinh (ρ₀ θy)` and `‖(γ r).2‖ = cosh (ρ₀ θy)`.
  let ry := ‖(γ r).2‖
  have hry_pos : 0 < ry := norm_pos_iff.mpr hγ2_ne
  let θy : Metric.sphere (0 : EuclideanAmbient n) 1 :=
    ⟨ry⁻¹ • (γ r).2, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hry_pos.le),
        inv_mul_cancel₀ hry_pos.ne']⟩
  have hγ2_eq : (γ r).2 = ry • (θy : EuclideanAmbient n) := by
    dsimp only [θy]; rw [smul_smul, mul_inv_cancel₀ hry_pos.ne', one_smul]
  have hρ_val : sphereRadialExt ρ₀ (γ r).2 = ρ₀ θy := by
    rw [hγ2_eq, sphereRadialExt_smul ρ₀ hry_pos, sphereRadialExt_of_mem_sphere]
  have hγ1_eq : (γ r).1 = Real.sinh (ρ₀ θy) := by
    have hr' : (γ r).1 - Real.sinh (sphereRadialExt ρ₀ (γ r).2) = 0 := by
      simpa only [boostFlowPred, γ, deSitterCoordPt_def, hpt_eq] using hroot
    rw [← hρ_val]; linarith
  have hry_eq_cosh : ry = Real.cosh (ρ₀ θy) := by
    have hlor := (boostFlow_pt_mem_deSitter hu t hx r).1
    have hlor' : TauCeti.lorentzForm (γ r) (γ r) = 1 := by
      simpa only [γ, deSitterCoordPt_def, hpt_eq] using hlor
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq, hγ1_eq] at hlor'
    have hsq : ry ^ 2 = Real.cosh (ρ₀ θy) ^ 2 := by
      dsimp only [ry]; linarith [Real.cosh_sq_sub_sinh_sq (ρ₀ θy)]
    rw [← Real.sqrt_sq hry_pos.le, hsq, Real.sqrt_sq (Real.cosh_pos _).le]
  -- Compute derivative of `s ↦ boostFlowPred ρ₀ u t x s` at `r`
  have hfn_eq : (fun s ↦ boostFlowPred ρ₀ u t x s) =
      fun s ↦ (γ s).1 - Real.sinh (sphereRadialExt ρ₀ (γ s).2) := by
    ext s; simp only [boostFlowPred, γ, deSitterCoordPt_def, hpt_eq]
  have hd_fst : HasDerivAt (fun s ↦ (γ s).1) γ'.1 r :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp_hasDerivAt r hγ_deriv
  have hd_snd : HasDerivAt (fun s ↦ (γ s).2) γ'.2 r :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp_hasDerivAt r hγ_deriv
  have hρ_diff : DifferentiableAt ℝ (sphereRadialExt ρ₀) (γ r).2 :=
    ((hρ₀.1.of_le le_top).contDiffAt (isOpen_ne.mem_nhds hγ2_ne)).differentiableAt one_ne_zero
  have hd_sub : HasDerivAt (fun s ↦ (γ s).1 - Real.sinh (sphereRadialExt ρ₀ (γ s).2))
      (γ'.1 - Real.cosh (sphereRadialExt ρ₀ (γ r).2) *
        fderiv ℝ (sphereRadialExt ρ₀) (γ r).2 γ'.2) r := by
    have h1 := hρ_diff.hasFDerivAt.comp_hasDerivAt r hd_snd
    have h2 := (Real.hasDerivAt_sinh (sphereRadialExt ρ₀ (γ r).2)).comp r h1
    exact hd_fst.sub h2
  rw [hfn_eq, hd_sub.deriv, hρ_val, hγ2_eq, fderiv_sphereRadialExt_smul hry_pos θy γ'.2,
    hry_eq_cosh]
  have hcancel : Real.cosh (ρ₀ θy) *
      ((Real.cosh (ρ₀ θy))⁻¹ * fderiv ℝ (sphereRadialExt ρ₀) (θy : EuclideanAmbient n) γ'.2) =
      fderiv ℝ (sphereRadialExt ρ₀) (θy : EuclideanAmbient n) γ'.2 := by
    rw [← mul_assoc, mul_inv_cancel₀ (Real.cosh_pos _).ne', one_mul]
  rw [hcancel]
  -- Orthogonal decomposition of `γ'.2` along `θy`
  set α : ℝ := ⟪(θy : EuclideanAmbient n), γ'.2⟫
  let w : EuclideanAmbient n := γ'.2 - α • (θy : EuclideanAmbient n)
  have hw_orth : ⟪(θy : EuclideanAmbient n), w⟫ = 0 := by
    dsimp only [w, α]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere θy, one_pow, mul_one, sub_self]
  have hγ2_norm_sq : ‖γ'.2‖ ^ 2 = α ^ 2 + ‖w‖ ^ 2 := by
    have hde : γ'.2 = w + α • (θy : EuclideanAmbient n) := by simp [w]
    have h1 : ‖w + α • (θy : EuclideanAmbient n)‖ ^ 2 = α ^ 2 + ‖w‖ ^ 2 := by
      have ho : ⟪w, (θy : EuclideanAmbient n)⟫ = 0 := by rw [real_inner_comm, hw_orth]
      have hnt : ‖α • (θy : EuclideanAmbient n)‖ ^ 2 = α ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_eq_of_mem_sphere θy, one_pow,
          mul_one]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hw_orth, ho, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hnt]
      ring
    rwa [← hde] at h1
  have hα_cosh : Real.cosh (ρ₀ θy) * α = Real.sinh (ρ₀ θy) * γ'.1 := by
    have ho := hγγ'_orth
    rw [TauCeti.lorentzForm_apply, hγ1_eq, hγ2_eq, hry_eq_cosh, real_inner_smul_left] at ho
    linarith
  have hw_sq_bound : ‖w‖ ^ 2 = (γ'.1 / Real.cosh (ρ₀ θy)) ^ 2 - 1 := by
    have hc_ne : Real.cosh (ρ₀ θy) ≠ 0 := (Real.cosh_pos _).ne'
    have hlor2 : α ^ 2 + ‖w‖ ^ 2 - γ'.1 ^ 2 = -1 := by
      rw [← hγ2_norm_sq]
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hγ'_lor
      linarith
    have hα_eq : α = Real.sinh (ρ₀ θy) / Real.cosh (ρ₀ θy) * γ'.1 := by
      field_simp [hc_ne]; linarith
    rw [hα_eq] at hlor2
    have hcs := Real.cosh_sq_sub_sinh_sq (ρ₀ θy)
    field_simp [hc_ne] at hlor2 ⊢
    nlinarith
  have hw_lt : ‖w‖ < γ'.1 / Real.cosh (ρ₀ θy) := by
    have hsq : ‖w‖ ^ 2 < (γ'.1 / Real.cosh (ρ₀ θy)) ^ 2 := by linarith
    have hdiv_nn : 0 ≤ γ'.1 / Real.cosh (ρ₀ θy) := div_nonneg hγ'_fst_pos.le (Real.cosh_pos _).le
    nlinarith [norm_nonneg w]
  have hfderiv_eq : fderiv ℝ (sphereRadialExt ρ₀) (θy : EuclideanAmbient n) γ'.2 =
      fderiv ℝ (sphereRadialExt ρ₀) (θy : EuclideanAmbient n) w := by
    have hde : γ'.2 = w + α • (θy : EuclideanAmbient n) := by simp [w]
    rw [hde, map_add, map_smul, fderiv_sphereRadialExt_apply_self, smul_zero, add_zero]
  rw [hfderiv_eq]
  have hnorm_le : |fderiv ℝ (sphereRadialExt ρ₀) (θy : EuclideanAmbient n) w| ≤
      sphereGradNorm ρ₀ θy * ‖w‖ := by
    rw [sphereGradNorm_def]
    exact ContinuousLinearMap.le_opNorm
      (fderiv ℝ (sphereRadialExt ρ₀) (θy : EuclideanAmbient n)) w
  have hgrad_lt := (hρ₀.2 θy).2
  have hmul_lt : sphereGradNorm ρ₀ θy * ‖w‖ <
      Real.cosh (ρ₀ θy) * (γ'.1 / Real.cosh (ρ₀ θy)) := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0, mul_zero, mul_div_cancel₀ _ (Real.cosh_pos _).ne']; exact hγ'_fst_pos
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      exact mul_lt_mul'' hgrad_lt hw_lt (norm_nonneg _) (norm_nonneg _)
  rw [mul_div_cancel₀ _ (Real.cosh_pos _).ne'] at hmul_lt
  linarith [(abs_lt.mp (hnorm_le.trans_lt hmul_lt)).2]

private lemma existsUnique_boostFlowPred {n : ℕ}
    {ρ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ₀ : IsSmoothDeSitterGraph ρ₀)
    {u : EuclideanAmbient n} (hu : ‖u‖ = 1) (t : ℝ) {x : EuclideanAmbient n} (hx : x ≠ 0) :
    ∃! r : ℝ, boostFlowPred ρ₀ u t x r = 0 := by
  have hρ₀_cont : Continuous ρ₀ := by
    have hcd : ContinuousOn (sphereRadialExt ρ₀) {x : EuclideanAmbient n | x ≠ 0} :=
      hρ₀.1.continuousOn
    have hsph : Continuous (fun θ : Metric.sphere (0 : EuclideanAmbient n) 1 ↦
        sphereRadialExt ρ₀ (θ : EuclideanAmbient n)) :=
      hcd.comp_continuous continuous_subtype_val fun θ h0 ↦ by
        have := norm_eq_of_mem_sphere θ; simp [h0] at this
    simpa only [sphereRadialExt_of_mem_sphere] using hsph
  obtain ⟨θmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, mem_univ _⟩ hρ₀_cont.continuousOn
  obtain ⟨θmin, _, hmin⟩ := isCompact_univ.exists_isMinOn
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, mem_univ _⟩ hρ₀_cont.continuousOn
  let M₀ : ℝ := max (|ρ₀ θmax|) (|ρ₀ θmin|)
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hbound_ρ₀ : ∀ y : EuclideanAmbient n, y ≠ 0 → |sphereRadialExt ρ₀ y| ≤ M₀ := by
    intro y hy
    let θy : Metric.sphere (0 : EuclideanAmbient n) 1 :=
      ⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
    have hy_eq : y = ‖y‖ • (θy : EuclideanAmbient n) := by
      dsimp only [θy]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
    have hval : sphereRadialExt ρ₀ y = ρ₀ θy := by
      rw [hy_eq, sphereRadialExt_smul ρ₀ (norm_pos_iff.mpr hy), sphereRadialExt_of_mem_sphere]
    rw [hval]
    have h1 : ρ₀ θmin ≤ ρ₀ θy := hmin (mem_univ _)
    have h2 : ρ₀ θy ≤ ρ₀ θmax := hmax (mem_univ _)
    exact abs_le.mpr ⟨by linarith [neg_le_abs (ρ₀ θmin), le_max_right (|ρ₀ θmax|) (|ρ₀ θmin|)],
      by linarith [le_abs_self (ρ₀ θmax), le_max_left (|ρ₀ θmax|) (|ρ₀ θmin|)]⟩
  have hbound_sinh : ∀ y : EuclideanAmbient n, y ≠ 0 →
      |Real.sinh (sphereRadialExt ρ₀ y)| ≤ Real.sinh M₀ := fun y hy ↦ by
    have ha := hbound_ρ₀ y hy
    rw [abs_le]
    constructor
    · rw [← Real.sinh_neg]
      exact Real.sinh_le_sinh.mpr (abs_le.mp ha).1
    · exact Real.sinh_le_sinh.mpr (abs_le.mp ha).2
  let θx : Metric.sphere (0 : EuclideanAmbient n) 1 :=
    ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  have hcs : |⟪u, (θx : EuclideanAmbient n)⟫| ≤ 1 := by
    have := abs_real_inner_le_norm u (θx : EuclideanAmbient n)
    rwa [hu, norm_eq_of_mem_sphere θx, mul_one] at this
  have hpt_eq : ∀ s : ℝ, ((Real.cosh s / ‖x‖) • x : EuclideanAmbient n) =
      Real.cosh s • (θx : EuclideanAmbient n) := fun s ↦ by
    dsimp only [θx]; rw [smul_smul, div_eq_mul_inv]
  let R : ℝ := |t| + M₀ + 1
  have hR_pos : 0 < R := by positivity
  have hf_cont : Continuous (fun s ↦ boostFlowPred ρ₀ u t x s) :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((contDiffAt_boostFlowPred hρ₀ hu t hx s).continuousAt).comp
        (continuousAt_const.prodMk continuousAt_id)
  have hsinh_abs : |Real.sinh t| = Real.sinh |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht)]
    · rw [abs_of_nonpos ht, show |Real.sinh t| = -Real.sinh t from
          abs_of_nonpos (Real.sinh_nonpos_iff.mpr ht),
        Real.sinh_neg]
  have hf_hi : 0 < boostFlowPred ρ₀ u t x R := by
    let y := dirBoost u (-t) (Real.sinh R, (Real.cosh R / ‖x‖) • x)
    have hy2_ne : y.2 ≠ 0 := (boostFlow_pt_mem_deSitter hu t hx R).2
    have hsb := (abs_le.mp (hbound_sinh y.2 hy2_ne)).2
    have hy1_eq : y.1 = Real.cosh t * Real.sinh R -
        Real.sinh t * ⟪u, (θx : EuclideanAmbient n)⟫ * Real.cosh R := by
      dsimp only [y, dirBoost_apply]
      rw [Real.cosh_neg, Real.sinh_neg, hpt_eq, real_inner_smul_right]; ring
    have hsub_le : |Real.sinh t * ⟪u, (θx : EuclideanAmbient n)⟫| ≤ Real.sinh |t| := by
      rw [abs_mul, hsinh_abs]
      exact mul_le_of_le_one_right (Real.sinh_nonneg_iff.mpr (abs_nonneg t)) hcs
    have hy1_ge : Real.sinh (R - |t|) ≤ y.1 := by
      rw [Real.sinh_sub, Real.cosh_abs, hy1_eq]
      have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hsub_le).2 (Real.cosh_pos R).le
      linarith
    have hlt : Real.sinh M₀ < Real.sinh (R - |t|) :=
      Real.sinh_strictMono (by dsimp only [R]; linarith)
    change 0 < y.1 - Real.sinh (sphereRadialExt ρ₀ y.2)
    linarith
  have hf_lo : boostFlowPred ρ₀ u t x (-R) < 0 := by
    let y := dirBoost u (-t) (Real.sinh (-R), (Real.cosh (-R) / ‖x‖) • x)
    have hy2_ne : y.2 ≠ 0 := (boostFlow_pt_mem_deSitter hu t hx (-R)).2
    have hsb := (abs_le.mp (hbound_sinh y.2 hy2_ne)).1
    have hy1_eq : y.1 = -Real.cosh t * Real.sinh R -
        Real.sinh t * ⟪u, (θx : EuclideanAmbient n)⟫ * Real.cosh R := by
      dsimp only [y, dirBoost_apply]
      rw [Real.cosh_neg, Real.sinh_neg, Real.cosh_neg, Real.sinh_neg, hpt_eq,
        real_inner_smul_right]
      ring
    have hsub_le : |Real.sinh t * ⟪u, (θx : EuclideanAmbient n)⟫| ≤ Real.sinh |t| := by
      rw [abs_mul, hsinh_abs]
      exact mul_le_of_le_one_right (Real.sinh_nonneg_iff.mpr (abs_nonneg t)) hcs
    have hy1_le : y.1 ≤ Real.sinh (-R + |t|) := by
      rw [Real.sinh_add, Real.sinh_neg, Real.cosh_neg, Real.cosh_abs, hy1_eq]
      have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hsub_le).1 (Real.cosh_pos R).le
      linarith
    have hlt : Real.sinh (-R + |t|) < -Real.sinh M₀ := by
      rw [← Real.sinh_neg]; exact Real.sinh_strictMono (by dsimp only [R]; linarith)
    change y.1 - Real.sinh (sphereRadialExt ρ₀ y.2) < 0
    linarith
  obtain ⟨r₀, _, hr₀⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    hf_cont.continuousOn ⟨hf_lo.le, hf_hi.le⟩
  refine ⟨r₀, hr₀, ?_⟩
  have huniq : ∀ r₁ r₂ : ℝ, boostFlowPred ρ₀ u t x r₁ = 0 → boostFlowPred ρ₀ u t x r₂ = 0 →
      r₁ < r₂ → False := by
    intro r₁ r₂ hr₁ hr₂ hlt
    have hdiff_on : ∀ s : ℝ, DifferentiableAt ℝ (fun a ↦ boostFlowPred ρ₀ u t x a) s := fun s ↦
      ((contDiffAt_boostFlowPred hρ₀ hu t hx s).differentiableAt (by simp)).comp s
        ((differentiableAt_const (t, x)).prodMk differentiableAt_id)
    have hpos₁ : 0 < deriv (fun a ↦ boostFlowPred ρ₀ u t x a) r₁ :=
      deriv_boostFlowPred_pos hρ₀ hu t hx r₁ hr₁
    have htend₁ : Tendsto (fun s : ℝ ↦ boostFlowPred ρ₀ u t x s / (s - r₁)) (𝓝[>] r₁)
        (𝓝 (deriv (fun a ↦ boostFlowPred ρ₀ u t x a) r₁)) := by
      have hd := (hdiff_on r₁).hasDerivAt.hasDerivWithinAt (s := Ioi r₁)
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd
      have hsub : 𝓝[>] r₁ ≤ 𝓝[Ioi r₁ \ {r₁}] r₁ :=
        nhdsWithin_mono _ fun s hs ↦ ⟨hs, ne_of_gt (mem_Ioi.mp hs)⟩
      refine (hd.mono_left hsub).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [slope_def_field, hr₁, sub_zero]
    have hev_pos : ∀ᶠ s in 𝓝[>] r₁, r₁ < s ∧ s < r₂ ∧ 0 < boostFlowPred ρ₀ u t x s := by
      have h1 := htend₁.eventually (lt_mem_nhds hpos₁)
      have h2 : ∀ᶠ s in 𝓝[>] r₁, s < r₂ :=
        nhdsWithin_le_nhds (gt_mem_nhds hlt)
      filter_upwards [h1, self_mem_nhdsWithin, h2] with s hs_q hs_gt hs_lt
      have hr1s : r₁ < s := mem_Ioi.mp hs_gt
      have hs_pos : 0 < boostFlowPred ρ₀ u t x s :=
        (div_pos_iff_of_pos_right (sub_pos.mpr hr1s)).mp hs_q
      exact ⟨hr1s, hs_lt, hs_pos⟩
    obtain ⟨a, ha_gt, ha_lt, ha_pos⟩ := hev_pos.exists
    let Z : Set ℝ := {s ∈ Icc a r₂ | boostFlowPred ρ₀ u t x s = 0}
    have hZ_closed : IsClosed Z :=
      isClosed_Icc.inter (isClosed_eq hf_cont continuous_const)
    have hZ_ne : Z.Nonempty := ⟨r₂, ⟨ha_lt.le, le_rfl⟩, hr₂⟩
    have hZ_bdd : BddBelow Z := ⟨a, fun s hs ↦ hs.1.1⟩
    let rstar : ℝ := sInf Z
    have hrstar_mem : rstar ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have ha_lt_rstar : a < rstar := lt_of_le_of_ne hrstar_mem.1.1 fun h ↦ by
      have h0 : boostFlowPred ρ₀ u t x a = 0 := h ▸ hrstar_mem.2
      linarith
    have hno_root : ∀ s ∈ Ico a rstar, boostFlowPred ρ₀ u t x s ≠ 0 := fun s hs h0 ↦ by
      have hle : rstar ≤ s := csInf_le hZ_bdd ⟨⟨hs.1, hs.2.le.trans hrstar_mem.1.2⟩, h0⟩
      linarith [hs.2]
    have hpos_left : ∀ s ∈ Ico a rstar, 0 < boostFlowPred ρ₀ u t x s := fun s hs ↦ by
      by_contra hle; push Not at hle
      rcases hle.lt_or_eq with hlt_s | heq_s
      · obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hs.1
          (hf_cont.continuousOn.mono fun _ hy ↦ hy) ⟨hlt_s.le, ha_pos.le⟩
        exact hno_root z ⟨hz_mem.1, hz_mem.2.trans_lt hs.2⟩ hz0
      · exact hno_root s hs heq_s
    have hpos_star : 0 < deriv (fun a ↦ boostFlowPred ρ₀ u t x a) rstar :=
      deriv_boostFlowPred_pos hρ₀ hu t hx rstar hrstar_mem.2
    have htend_star : Tendsto (fun s : ℝ ↦ boostFlowPred ρ₀ u t x s / (s - rstar)) (𝓝[<] rstar)
        (𝓝 (deriv (fun a ↦ boostFlowPred ρ₀ u t x a) rstar)) := by
      have hd := (hdiff_on rstar).hasDerivAt.hasDerivWithinAt (s := Iio rstar)
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd
      have hsub : 𝓝[<] rstar ≤ 𝓝[Iio rstar \ {rstar}] rstar :=
        nhdsWithin_mono _ fun s hs ↦ ⟨hs, ne_of_lt (mem_Iio.mp hs)⟩
      refine (hd.mono_left hsub).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [slope_def_field, hrstar_mem.2, sub_zero]
    have hev_neg_q : ∀ᶠ s in 𝓝[<] rstar,
        0 < boostFlowPred ρ₀ u t x s / (s - rstar) ∧ s ∈ Ico a rstar := by
      have h1 := htend_star.eventually (lt_mem_nhds hpos_star)
      have h2 : ∀ᶠ s in 𝓝[<] rstar, a < s :=
        nhdsWithin_le_nhds (lt_mem_nhds ha_lt_rstar)
      filter_upwards [h1, self_mem_nhdsWithin, h2] with s hs_q hs_lt hs_gt
      exact ⟨hs_q, hs_gt.le, mem_Iio.mp hs_lt⟩
    obtain ⟨s, hs_q, hs_mem⟩ := hev_neg_q.exists
    have hs_pos := hpos_left s hs_mem
    have hs_neg : s - rstar < 0 := sub_neg.mpr hs_mem.2
    exact absurd hs_q (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hs_pos.le hs_neg.le))
  intro r₁ hr₁
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact huniq r₁ r₀ hr₁ hr₀ hlt
  · exact huniq r₀ r₁ hr₀ hr₁ hgt

/-- Deformed radial height function `ρ(t, x)` along the 1-parameter boost `dirBoost u t`
(totalized to `0` if `x = 0` or no root exists). -/
@[irreducible] private def boostFlowHeight {n : ℕ}
    (ρ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ) (u : EuclideanAmbient n)
    (t : ℝ) (x : EuclideanAmbient n) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, boostFlowPred ρ₀ u t x r = 0 then Classical.choose h else 0

private lemma boostFlowHeight_spec {n : ℕ}
    {ρ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ₀ : IsSmoothDeSitterGraph ρ₀)
    {u : EuclideanAmbient n} (hu : ‖u‖ = 1) (t : ℝ) {x : EuclideanAmbient n} (hx : x ≠ 0) :
    boostFlowPred ρ₀ u t x (boostFlowHeight ρ₀ u t x) = 0 := by
  classical
  obtain ⟨r₀, hr₀, _⟩ := existsUnique_boostFlowPred hρ₀ hu t hx
  have hex : ∃ r : ℝ, boostFlowPred ρ₀ u t x r = 0 := ⟨r₀, hr₀⟩
  rw [boostFlowHeight, dite_eq_left hex]
  exact Classical.choose_spec hex

private lemma boostFlowHeight_eq_of_pred_zero {n : ℕ}
    {ρ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ₀ : IsSmoothDeSitterGraph ρ₀)
    {u : EuclideanAmbient n} (hu : ‖u‖ = 1) (t : ℝ) {x : EuclideanAmbient n} (hx : x ≠ 0)
    {r : ℝ} (hr : boostFlowPred ρ₀ u t x r = 0) :
    boostFlowHeight ρ₀ u t x = r :=
  (existsUnique_boostFlowPred hρ₀ hu t hx).unique (boostFlowHeight_spec hρ₀ hu t hx) hr

private lemma boostFlowHeight_smul {n : ℕ}
    {ρ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ₀ : IsSmoothDeSitterGraph ρ₀)
    {u : EuclideanAmbient n} (hu : ‖u‖ = 1) (t : ℝ) {c : ℝ} (hc : 0 < c)
    {x : EuclideanAmbient n} (hx : x ≠ 0) :
    boostFlowHeight ρ₀ u t (c • x) = boostFlowHeight ρ₀ u t x := by
  apply boostFlowHeight_eq_of_pred_zero hρ₀ hu t (smul_ne_zero hc.ne' hx)
  have h1 : (Real.cosh (boostFlowHeight ρ₀ u t x) / ‖c • x‖) • (c • x) =
      (Real.cosh (boostFlowHeight ρ₀ u t x) / ‖x‖) • x := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
      show Real.cosh (boostFlowHeight ρ₀ u t x) / (c * ‖x‖) * c =
        Real.cosh (boostFlowHeight ρ₀ u t x) / ‖x‖ by field_simp [hc.ne']]
  simpa only [boostFlowPred, h1] using boostFlowHeight_spec hρ₀ hu t hx

private lemma boostFlowHeight_eq_sphereRadialExt {n : ℕ}
    {ρ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ₀ : IsSmoothDeSitterGraph ρ₀)
    {u : EuclideanAmbient n} (hu : ‖u‖ = 1) (t : ℝ) {x : EuclideanAmbient n} (hx : x ≠ 0) :
    boostFlowHeight ρ₀ u t x =
      sphereRadialExt (fun θ ↦ boostFlowHeight ρ₀ u t (θ : EuclideanAmbient n)) x := by
  rw [sphereRadialExt_def, dite_eq_right hx]
  let θx : Metric.sphere (0 : EuclideanAmbient n) 1 :=
    ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  change boostFlowHeight ρ₀ u t x = boostFlowHeight ρ₀ u t (θx : EuclideanAmbient n)
  have hx_eq : x = ‖x‖ • (θx : EuclideanAmbient n) := by
    dsimp only [θx]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have hθ_ne : (θx : EuclideanAmbient n) ≠ 0 := fun h0 ↦ by
    have := norm_eq_of_mem_sphere θx; simp [h0] at this
  conv_lhs => rw [hx_eq]
  exact boostFlowHeight_smul hρ₀ hu t (norm_pos_iff.mpr hx) hθ_ne

/-- Smoothness (`C^∞`) of `boostFlowHeight ρ₀ u` on `ℝ × {x | x ≠ 0}`, proved via the
inverse function theorem applied to `((t, x), r) ↦ ((t, x), boostFlowPred ρ₀ u t x r)`. -/
private lemma contDiffAt_boostFlowHeight {n : ℕ}
    {ρ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ₀ : IsSmoothDeSitterGraph ρ₀)
    {u : EuclideanAmbient n} (hu : ‖u‖ = 1) (t₀ : ℝ) {x₀ : EuclideanAmbient n} (hx₀ : x₀ ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × EuclideanAmbient n ↦ boostFlowHeight ρ₀ u p.1 p.2) (t₀, x₀) := by
  let r₀ := boostFlowHeight ρ₀ u t₀ x₀
  have hr₀ : boostFlowPred ρ₀ u t₀ x₀ r₀ = 0 := boostFlowHeight_spec hρ₀ hu t₀ hx₀
  let a₀ : (ℝ × EuclideanAmbient n) × ℝ := ((t₀, x₀), r₀)
  let P : ((ℝ × EuclideanAmbient n) × ℝ) → ℝ := fun q ↦ boostFlowPred ρ₀ u q.1.1 q.1.2 q.2
  have hP_cd : ContDiffAt ℝ ⊤ P a₀ := contDiffAt_boostFlowPred hρ₀ hu t₀ hx₀ r₀
  let Φ : ((ℝ × EuclideanAmbient n) × ℝ) → (ℝ × EuclideanAmbient n) × ℝ := fun q ↦ (q.1, P q)
  have hΦ_cd : ContDiffAt ℝ ⊤ Φ a₀ := contDiffAt_fst.prodMk hP_cd
  have hP_diff : DifferentiableAt ℝ P a₀ := hP_cd.differentiableAt (by simp)
  let dPr : ℝ := fderiv ℝ P a₀ ((0, 0), 1)
  have hdPr_eq : dPr = deriv (fun s ↦ boostFlowPred ρ₀ u t₀ x₀ s) r₀ := by
    have hin : HasDerivAt (fun s : ℝ ↦ ((t₀, x₀), s)) ((0, 0), 1) r₀ :=
      (hasDerivAt_const r₀ (t₀, x₀)).prodMk (hasDerivAt_id r₀)
    exact (hP_diff.hasFDerivAt.comp_hasDerivAt r₀ hin).deriv.symm
  have hdPr_ne : dPr ≠ 0 := (hdPr_eq ▸ deriv_boostFlowPred_pos hρ₀ hu t₀ hx₀ r₀ hr₀).ne'
  let L_lin : ((ℝ × EuclideanAmbient n) × ℝ) →L[ℝ] ((ℝ × EuclideanAmbient n) × ℝ) :=
    (ContinuousLinearMap.fst ℝ (ℝ × EuclideanAmbient n) ℝ).prod (fderiv ℝ P a₀)
  have hΦ_fd : HasFDerivAt Φ L_lin a₀ :=
    (ContinuousLinearMap.fst ℝ (ℝ × EuclideanAmbient n) ℝ).hasFDerivAt.prodMk hP_diff.hasFDerivAt
  have hL_inj : Injective L_lin := by
    intro q₁ q₂ hq
    have hsub : L_lin (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    set dq := q₁ - q₂
    have hdq1 : dq.1 = 0 := congrArg Prod.fst hsub
    have hdq2_eq : fderiv ℝ P a₀ dq = 0 := congrArg Prod.snd hsub
    have hdq_decomp : dq = dq.2 • (((0 : ℝ), (0 : EuclideanAmbient n)), (1 : ℝ)) :=
      Prod.ext (by rw [hdq1]; apply Prod.ext <;> simp) (by simp)
    rw [hdq_decomp, map_smul, smul_eq_mul] at hdq2_eq
    exact sub_eq_zero.mp (Prod.ext hdq1 ((mul_eq_zero.mp hdq2_eq).resolve_right hdPr_ne))
  let L_equiv : ((ℝ × EuclideanAmbient n) × ℝ) ≃L[ℝ] ((ℝ × EuclideanAmbient n) × ℝ) :=
    (LinearEquiv.ofBijective L_lin.toLinearMap
      ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
        hL_inj⟩).toContinuousLinearEquiv
  have hΦ_fd' : HasFDerivAt Φ (L_equiv : _ →L[ℝ] _) a₀ := hΦ_fd
  let Ψ := hΦ_cd.localInverse hΦ_fd' (by simp)
  have hΨ_cd : ContDiffAt ℝ ⊤ Ψ (Φ a₀) := hΦ_cd.to_localInverse hΦ_fd' (by simp)
  have hΦa0 : Φ a₀ = ((t₀, x₀), 0) := by simp [Φ, P, a₀, hr₀]
  have hΨ_right : ∀ᶠ m in 𝓝 (Φ a₀), Φ (Ψ m) = m :=
    (hΦ_cd.hasStrictFDerivAt hΦ_fd' (by simp)).eventually_right_inverse
  rw [hΦa0] at hΨ_cd hΨ_right
  let g_loc : ℝ × EuclideanAmbient n → ℝ := fun p ↦ (Ψ (p, 0)).2
  have hg_cd : ContDiffAt ℝ ⊤ g_loc (t₀, x₀) :=
    contDiffAt_snd.comp (t₀, x₀) (hΨ_cd.comp (t₀, x₀) (contDiffAt_id.prodMk contDiffAt_const))
  have hev : (fun p : ℝ × EuclideanAmbient n ↦ boostFlowHeight ρ₀ u p.1 p.2) =ᶠ[𝓝 (t₀, x₀)]
      g_loc := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hΨ_right,
      continuousAt_snd.eventually (isOpen_ne.mem_nhds hx₀)] with p hp hpx
    have hp1 : (Ψ (p, 0)).1 = p := congrArg Prod.fst hp
    have hp2 : P (Ψ (p, 0)) = 0 := congrArg Prod.snd hp
    dsimp only [P] at hp2; rw [hp1] at hp2
    exact boostFlowHeight_eq_of_pred_zero hρ₀ hu p.1 hpx hp2
  exact hg_cd.congr_of_eventuallyEq hev

/-- Group-flow PDE along the boost subgroup:
`∂_t ρ(t₀, θ) = ⟪u, θ⟫ - tanh(ρ(t₀, θ)) * fderiv_x ρ(t₀)(θ)(u)`. -/
private lemma hasDerivAt_boostFlowHeight_t {n : ℕ}
    {ρ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ₀ : IsSmoothDeSitterGraph ρ₀)
    {u : EuclideanAmbient n} (hu : ‖u‖ = 1) (t₀ : ℝ)
    (θ : Metric.sphere (0 : EuclideanAmbient n) 1) :
    let r₀ := boostFlowHeight ρ₀ u t₀ (θ : EuclideanAmbient n)
    HasDerivAt (fun t ↦ boostFlowHeight ρ₀ u t (θ : EuclideanAmbient n))
      (⟪u, (θ : EuclideanAmbient n)⟫ - Real.tanh r₀ *
        fderiv ℝ (boostFlowHeight ρ₀ u t₀) (θ : EuclideanAmbient n) u) t₀ := by
  intro r₀
  have hθ_ne : (θ : EuclideanAmbient n) ≠ 0 := fun h0 ↦ by
    have := norm_eq_of_mem_sphere θ; simp [h0] at this
  have hr₀_spec : boostFlowPred ρ₀ u t₀ (θ : EuclideanAmbient n) r₀ = 0 :=
    boostFlowHeight_spec hρ₀ hu t₀ hθ_ne
  let z₀ : DeSitterAmbient n := deSitterCoordPt r₀ θ
  let γ : ℝ → DeSitterAmbient n := fun s ↦ dirBoost u s z₀
  have hz₀_eq : z₀ = (Real.sinh r₀, (Real.cosh r₀ / ‖(θ : EuclideanAmbient n)‖) •
      (θ : EuclideanAmbient n)) := by
    dsimp only [z₀]; rw [deSitterCoordPt_def, norm_eq_of_mem_sphere θ, div_one]
  have hγ_lor : ∀ s : ℝ, TauCeti.lorentzForm (γ s) (γ s) = 1 := fun s ↦ by
    dsimp only [γ, z₀]
    rw [lorentzForm_dirBoost hu, deSitterCoordPt_def, TauCeti.lorentzForm_apply,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (Real.cosh_pos r₀).le,
      norm_eq_of_mem_sphere θ, mul_one]
    linarith [Real.cosh_sq_sub_sinh_sq r₀]
  have hγ2_ne : ∀ s : ℝ, (γ s).2 ≠ 0 := fun s h0 ↦ by
    have hl := hγ_lor s; rw [TauCeti.lorentzForm_apply, h0, inner_zero_left] at hl
    nlinarith [sq_nonneg (γ s).1]
  have horbit : ∀ s : ℝ, boostFlowHeight ρ₀ u (t₀ + s) (γ s).2 = Real.arsinh (γ s).1 := by
    intro s
    apply boostFlowHeight_eq_of_pred_zero hρ₀ hu (t₀ + s) (hγ2_ne s)
    let rs := Real.arsinh (γ s).1
    have hsh : Real.sinh rs = (γ s).1 := Real.sinh_arsinh (γ s).1
    have hnorm2 : ‖(γ s).2‖ = Real.cosh rs := by
      have hl := hγ_lor s
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq, ← hsh] at hl
      have hsq : ‖(γ s).2‖ ^ 2 = Real.cosh rs ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq rs]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (Real.cosh_pos rs).le]
    have hpt_s : (Real.sinh rs, (Real.cosh rs / ‖(γ s).2‖) • (γ s).2) = γ s :=
      Prod.ext hsh (by rw [hnorm2, div_self (Real.cosh_pos rs).ne', one_smul])
    have hboost_back : dirBoost u (-(t₀ + s)) (γ s) = dirBoost u (-t₀) z₀ := by
      dsimp only [γ]
      rw [show -(t₀ + s) = -t₀ + (-s) by ring, dirBoost_add hu, dirBoost_neg_left_inv hu]
    dsimp only [boostFlowPred]
    change (dirBoost u (-(t₀ + s)) (Real.sinh rs, (Real.cosh rs / ‖(γ s).2‖) • (γ s).2)).1 -
      Real.sinh (sphereRadialExt ρ₀
        (dirBoost u (-(t₀ + s)) (Real.sinh rs, (Real.cosh rs / ‖(γ s).2‖) • (γ s).2)).2) = 0
    rw [hpt_s, hboost_back, hz₀_eq]; exact hr₀_spec
  have hγ1_deriv : HasDerivAt (fun s : ℝ ↦ (γ s).1)
      (Real.cosh r₀ * ⟪u, (θ : EuclideanAmbient n)⟫) 0 := by
    have hfn : (fun s : ℝ ↦ (γ s).1) = fun s ↦
        Real.cosh s * Real.sinh r₀ + Real.sinh s * (Real.cosh r₀ * ⟪u, (θ : EuclideanAmbient n)⟫) :=
      funext fun s ↦ by
        simp only [γ, z₀, dirBoost_apply, deSitterCoordPt_def, real_inner_smul_right]
    rw [hfn]
    refine (((Real.hasDerivAt_cosh 0).mul_const (Real.sinh r₀)).fun_add
      ((Real.hasDerivAt_sinh 0).mul_const
        (Real.cosh r₀ * ⟪u, (θ : EuclideanAmbient n)⟫))).congr_deriv ?_
    simp [Real.sinh_zero, Real.cosh_zero]
  have hrhs_deriv : HasDerivAt (fun s : ℝ ↦ Real.arsinh (γ s).1)
      ⟪u, (θ : EuclideanAmbient n)⟫ 0 := by
    have hγ0_1 : (γ 0).1 = Real.sinh r₀ := by simp [γ, z₀, dirBoost_zero, deSitterCoordPt_def]
    refine ((Real.hasDerivAt_arsinh (γ 0).1).comp 0 hγ1_deriv).congr_deriv ?_
    rw [hγ0_1, show 1 + Real.sinh r₀ ^ 2 = Real.cosh r₀ ^ 2 by
        linarith [Real.cosh_sq_sub_sinh_sq r₀],
      Real.sqrt_sq (Real.cosh_pos r₀).le, inv_mul_cancel_left₀ (Real.cosh_pos r₀).ne']
  have hγ0_2 : (γ 0).2 = Real.cosh r₀ • (θ : EuclideanAmbient n) := by
    simp [γ, z₀, dirBoost_zero, deSitterCoordPt_def]
  have hγ2_deriv : HasDerivAt (fun s : ℝ ↦ (γ s).2) (Real.sinh r₀ • u) 0 := by
    have hfn : (fun s : ℝ ↦ (γ s).2) = fun s ↦
        Real.cosh r₀ • (θ : EuclideanAmbient n) +
          (Real.sinh s * Real.sinh r₀ +
            (Real.cosh s - 1) * (Real.cosh r₀ * ⟪u, (θ : EuclideanAmbient n)⟫)) • u :=
      funext fun s ↦ by
        simp only [γ, z₀, dirBoost_apply, deSitterCoordPt_def, real_inner_smul_right]
    rw [hfn]
    have hsc : HasDerivAt (fun s : ℝ ↦ Real.sinh s * Real.sinh r₀ +
        (Real.cosh s - 1) * (Real.cosh r₀ * ⟪u, (θ : EuclideanAmbient n)⟫)) (Real.sinh r₀) 0 :=
      (((Real.hasDerivAt_sinh 0).mul_const (Real.sinh r₀)).fun_add
        (((Real.hasDerivAt_cosh 0).sub_const 1).mul_const
          (Real.cosh r₀ * ⟪u, (θ : EuclideanAmbient n)⟫))).congr_deriv
        (by simp [Real.sinh_zero, Real.cosh_zero])
    exact ((hasDerivAt_const (0 : ℝ) (Real.cosh r₀ • (θ : EuclideanAmbient n))).fun_add
      (hsc.smul_const u)).congr_deriv (zero_add _)
  let ξ : ℝ → EuclideanAmbient n := fun s ↦ (Real.cosh r₀)⁻¹ • (γ s).2
  have hξ0 : ξ 0 = (θ : EuclideanAmbient n) := by
    dsimp only [ξ]; rw [hγ0_2, inv_smul_smul₀ (Real.cosh_pos r₀).ne']
  have hξ_deriv : HasDerivAt ξ (Real.tanh r₀ • u) 0 :=
    (hγ2_deriv.const_smul (Real.cosh r₀)⁻¹).congr_deriv
      (by rw [smul_smul, Real.tanh_eq_sinh_div_cosh, inv_mul_eq_div])
  have horbit_ξ : ∀ s : ℝ, boostFlowHeight ρ₀ u (t₀ + s) (ξ s) = Real.arsinh (γ s).1 := fun s ↦ by
    dsimp only [ξ]
    rw [boostFlowHeight_smul hρ₀ hu (t₀ + s) (inv_pos.mpr (Real.cosh_pos r₀)) (hγ2_ne s), horbit s]
  let H : ℝ × EuclideanAmbient n → ℝ := fun p ↦ boostFlowHeight ρ₀ u p.1 p.2
  have hH_diff : DifferentiableAt ℝ H (t₀, (θ : EuclideanAmbient n)) :=
    (contDiffAt_boostFlowHeight hρ₀ hu t₀ hθ_ne).differentiableAt (by simp)
  have ht_deriv : HasDerivAt (fun t : ℝ ↦ H (t, (θ : EuclideanAmbient n)))
      (fderiv ℝ H (t₀, (θ : EuclideanAmbient n)) (1, 0)) t₀ := by
    have hin : HasDerivAt (fun t : ℝ ↦ (t, (θ : EuclideanAmbient n))) (1, 0) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ _)
    exact hH_diff.hasFDerivAt.comp_hasDerivAt t₀ hin
  have hx_fderiv : HasFDerivAt (boostFlowHeight ρ₀ u t₀)
      ((fderiv ℝ H (t₀, (θ : EuclideanAmbient n))).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanAmbient n))) (θ : EuclideanAmbient n) :=
    hH_diff.hasFDerivAt.comp (θ : EuclideanAmbient n)
      ((hasFDerivAt_const t₀ _).prodMk (hasFDerivAt_id _))
  have hlhs_deriv : HasDerivAt (fun s : ℝ ↦ H (t₀ + s, ξ s))
      (fderiv ℝ H (t₀, (θ : EuclideanAmbient n)) (1, Real.tanh r₀ • u)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t₀
    have hpair : HasDerivAt (fun s : ℝ ↦ (t₀ + s, ξ s)) (1, Real.tanh r₀ • u) 0 :=
      h1.prodMk hξ_deriv
    have hpt : (t₀ + (0 : ℝ), ξ 0) = (t₀, (θ : EuclideanAmbient n)) := by simp [hξ0]
    have hH0 : HasFDerivAt H (fderiv ℝ H (t₀, (θ : EuclideanAmbient n))) (t₀ + 0, ξ 0) := by
      rw [hpt]; exact hH_diff.hasFDerivAt
    exact hH0.comp_hasDerivAt 0 hpair
  have hlhs_eq_rhs : fderiv ℝ H (t₀, (θ : EuclideanAmbient n)) (1, Real.tanh r₀ • u) =
      ⟪u, (θ : EuclideanAmbient n)⟫ :=
    hlhs_deriv.unique (hrhs_deriv.congr_of_eventuallyEq (Eventually.of_forall horbit_ξ))
  have hsplit : (1, Real.tanh r₀ • u) =
      ((1 : ℝ), (0 : EuclideanAmbient n)) + Real.tanh r₀ • ((0 : ℝ), u) := by
    apply Prod.ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hlhs_eq_rhs
  have hfx_u : fderiv ℝ (boostFlowHeight ρ₀ u t₀) (θ : EuclideanAmbient n) u =
      fderiv ℝ H (t₀, (θ : EuclideanAmbient n)) (0, u) := by rw [hx_fderiv.fderiv]; rfl
  refine ht_deriv.congr_deriv ?_
  rw [hfx_u]; linarith

/-- **Beltrami-boost invariance of de Sitter warped-product volume** (under standard Lean axioms):
whenever `ρ` and `ρt` are smooth spacelike de Sitter graphs (`n ≥ 1`) whose upper graphs satisfy
`deSitterUpperGraph ρt = beltramiBoost w '' deSitterUpperGraph ρ`, the enclosed slabs have equal
de Sitter volume: `deSitterVol (deSitterCoordSlab ρt) = deSitterVol (deSitterCoordSlab ρ)`. -/
theorem deSitterVol_eq_of_upperGraph_beltramiBoost {n : ℕ} (hn : 1 ≤ n)
    {ρ ρt : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ}
    (hρ : IsSmoothDeSitterGraph ρ) (hρt : IsSmoothDeSitterGraph ρt) (w : HypAmbient n)
    (hgraph : deSitterUpperGraph ρt = beltramiBoost w '' deSitterUpperGraph ρ) :
    deSitterVol (deSitterCoordSlab ρt) = deSitterVol (deSitterCoordSlab ρ) := by
  by_cases hw : w = HyperbolicSpace.origin
  · subst hw
    rw [beltramiBoost_origin] at hgraph
    have hρ_eq : ρt = ρ := by
      ext θ
      have hmem : deSitterCoordPt (ρt θ) θ ∈
          (ContinuousLinearMap.id ℝ (DeSitterAmbient n)) '' deSitterUpperGraph ρ := by
        rw [← hgraph]; exact ⟨θ, rfl⟩
      rcases hmem with ⟨_, ⟨ψ, rfl⟩, hid⟩
      simp only [ContinuousLinearMap.id_apply] at hid
      have hp := deSitterCoordPt_injective (a₁ := (ρ ψ, ψ)) (a₂ := (ρt θ, θ)) hid
      have h1 : ρ ψ = ρt θ := congrArg Prod.fst hp
      have h2 : ψ = θ := congrArg Prod.snd hp
      rw [← h1, h2]
    rw [hρ_eq]
  · obtain ⟨u, hu, hboost_eq⟩ := beltramiBoost_eq_dirBoost hw
    set d := dist w HyperbolicSpace.origin
    let R : ℝ → Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ :=
      fun t θ ↦ boostFlowHeight ρ u t (θ : EuclideanAmbient n)
    let F : ℝ → Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ :=
      fun t θ ↦ ∫ s in (0 : ℝ)..(R t θ), Real.cosh s ^ n
    let F' : ℝ → Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ :=
      fun t θ ↦ Real.cosh (R t θ) ^ n *
        (⟪u, (θ : EuclideanAmbient n)⟫ - Real.tanh (R t θ) *
          fderiv ℝ (boostFlowHeight ρ u t) (θ : EuclideanAmbient n) u)
    let μS : Measure (Metric.sphere (0 : EuclideanAmbient n) 1) :=
      (volume : Measure (EuclideanAmbient n)).toSphere
    have hfin : IsFiniteMeasure μS := inferInstance
    have hF_deriv_pt : ∀ (t : ℝ) (θ : Metric.sphere (0 : EuclideanAmbient n) 1),
        HasDerivAt (fun s ↦ F s θ) (F' t θ) t := fun t θ ↦ by
      have hcont_cosh : Continuous (fun s : ℝ ↦ Real.cosh s ^ n) := by fun_prop
      exact (intervalIntegral.integral_hasDerivAt_right
        (hcont_cosh.intervalIntegrable 0 (R t θ))
        hcont_cosh.aestronglyMeasurable.stronglyMeasurableAtFilter
        hcont_cosh.continuousAt).comp t (hasDerivAt_boostFlowHeight_t hρ hu t θ)
    have hR_cont : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanAmbient n) 1 ↦
        R p.1 p.2) := by
      rw [Metric.continuous_iff]; rintro ⟨t, θ⟩ ε hε
      have hθ_ne : (θ : EuclideanAmbient n) ≠ 0 := fun h0 ↦ by
        have := norm_eq_of_mem_sphere θ; simp [h0] at this
      have hc := (contDiffAt_boostFlowHeight hρ hu t hθ_ne).continuousAt
      obtain ⟨δ, hδ, hspec⟩ := Metric.continuousAt_iff.mp hc ε hε
      refine ⟨δ, hδ, fun p hp ↦ @hspec (p.1, (p.2 : EuclideanAmbient n)) ?_⟩
      simpa only [Prod.dist_eq, Subtype.dist_eq] using hp
    have hF_cont : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanAmbient n) 1 ↦ F p.1 p.2) :=
      (intervalIntegral.continuous_primitive
        (fun a b ↦ (by fun_prop : Continuous fun s : ℝ ↦ Real.cosh s ^ n).intervalIntegrable a b)
        0).comp hR_cont
    have hfderiv_cont : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanAmbient n) 1 ↦
        fderiv ℝ (boostFlowHeight ρ u p.1) (p.2 : EuclideanAmbient n) u) := by
      rw [Metric.continuous_iff]
      rintro ⟨t, θ⟩ ε hε
      have hθ_ne : (θ : EuclideanAmbient n) ≠ 0 := fun h0 ↦ by
        have := norm_eq_of_mem_sphere θ; simp [h0] at this
      let q : ℝ × EuclideanAmbient n := (t, (θ : EuclideanAmbient n))
      have hcd1 : ContDiffAt ℝ ⊤ (Function.uncurry (fun p : ℝ × EuclideanAmbient n ↦
          boostFlowHeight ρ u p.1)) (q, q.2) := by
        have h := contDiffAt_boostFlowHeight hρ hu t hθ_ne
        have hproj : ContDiffAt ℝ ⊤
            (fun z : (ℝ × EuclideanAmbient n) × EuclideanAmbient n ↦ (z.1.1, z.2)) (q, q.2) :=
          (contDiffAt_fst.comp (q, q.2) contDiffAt_fst).prodMk contDiffAt_snd
        exact h.comp (q, q.2) hproj
      have hfd : ContDiffAt ℝ 1
          (fun z : ℝ × EuclideanAmbient n ↦ fderiv ℝ (boostFlowHeight ρ u z.1) z.2) q :=
        hcd1.fderiv (contDiffAt_snd (n := 1)) le_top
      have hc := hfd.continuousAt.clm_apply continuousAt_const (g := fun _ ↦ u)
      obtain ⟨δ, hδ, hspec⟩ := Metric.continuousAt_iff.mp hc ε hε
      refine ⟨δ, hδ, fun p hp ↦ @hspec (p.1, (p.2 : EuclideanAmbient n)) ?_⟩
      simpa only [Prod.dist_eq, Subtype.dist_eq, q] using hp
    have hF'_cont : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanAmbient n) 1 ↦
        F' p.1 p.2) := by
      have h1 : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanAmbient n) 1 ↦
          Real.cosh (R p.1 p.2) ^ n) := (Real.continuous_cosh.pow n).comp hR_cont
      have h2 : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanAmbient n) 1 ↦
          ⟪u, (p.2 : EuclideanAmbient n)⟫) :=
        continuous_const.inner (continuous_subtype_val.comp continuous_snd)
      have h3 : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanAmbient n) 1 ↦
          Real.tanh (R p.1 p.2)) := by
        have htanh : Continuous Real.tanh := by
          rw [funext Real.tanh_eq_sinh_div_cosh]
          exact Real.continuous_sinh.div Real.continuous_cosh fun r ↦ (Real.cosh_pos r).ne'
        exact htanh.comp hR_cont
      exact h1.mul (h2.sub (h3.mul hfderiv_cont))
    have hV_deriv_zero : ∀ t₀ : ℝ, HasDerivAt (fun t ↦ ∫ θ, F t θ ∂μS) 0 t₀ := fun t₀ ↦ by
      let Kbox : Set (ℝ × Metric.sphere (0 : EuclideanAmbient n) 1) :=
        Icc (t₀ - 1) (t₀ + 1) ×ˢ univ
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
        (hF'_cont.continuousOn (s := Kbox))
      have hs_nhds : Icc (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
      have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μS) (x₀ := t₀)
        (F := F) (F' := F') (bound := fun _ ↦ C) hs_nhds
        (Eventually.of_forall fun t ↦
          (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun θ t ht ↦ hC (t, θ) ⟨ht, mem_univ θ⟩)
        (integrable_const C) (ae_of_all _ fun θ t _ ↦ hF_deriv_pt t θ)).2
      have hint_zero : ∫ θ, F' t₀ θ ∂μS = 0 := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        let g : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ :=
          fun θ ↦ ((n : ℝ)⁻¹) * Real.cosh (R t₀ θ) ^ n
        have hrext_eq : EqOn (sphereRadialExt g)
            (fun x : EuclideanAmbient n ↦ ((n : ℝ)⁻¹) * Real.cosh (boostFlowHeight ρ u t₀ x) ^ n)
            {x | x ≠ 0} := fun x hx ↦ by
          have hx_ne : x ≠ 0 := hx
          have hbf_eq := boostFlowHeight_eq_sphereRadialExt hρ hu t₀ hx_ne
          rw [sphereRadialExt_def, dite_eq_right hx_ne] at hbf_eq ⊢
          dsimp only [g, R]
          rw [← hbf_eq]
        have hg_cd : ContDiffOn ℝ 1 (sphereRadialExt g) {x | x ≠ 0} := by
          have hbf_cd : ContDiffOn ℝ 1 (boostFlowHeight ρ u t₀) {x | x ≠ 0} := fun x hx ↦
            (((contDiffAt_boostFlowHeight hρ hu t₀ hx).of_le le_top).comp x
              (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
          have hrhs_cd : ContDiffOn ℝ 1
              (fun x : EuclideanAmbient n ↦ ((n : ℝ)⁻¹) * Real.cosh (boostFlowHeight ρ u t₀ x) ^ n)
              {x | x ≠ 0} :=
            contDiffOn_const.mul ((Real.contDiff_cosh.of_le le_top).comp_contDiffOn hbf_cd |>.pow n)
          exact hrhs_cd.congr hrext_eq
        have hdiv0 := integral_toSphere_fderiv_sub_nsmul_eq_zero hg_cd u
        have hintegrand : ∀ θ : Metric.sphere (0 : EuclideanAmbient n) 1,
            F' t₀ θ = -(fderiv ℝ (sphereRadialExt g) (θ : EuclideanAmbient n) u -
              (n : ℝ) * g θ * ⟪(θ : EuclideanAmbient n), u⟫) := fun θ ↦ by
          have hθ_ne : (θ : EuclideanAmbient n) ≠ 0 := fun h0 ↦ by
            have := norm_eq_of_mem_sphere θ; simp [h0] at this
          have hev_g : sphereRadialExt g =ᶠ[𝓝 (θ : EuclideanAmbient n)]
              fun x ↦ ((n : ℝ)⁻¹) * Real.cosh (boostFlowHeight ρ u t₀ x) ^ n :=
            Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hθ_ne) hrext_eq
          have hbf_diff : DifferentiableAt ℝ (boostFlowHeight ρ u t₀) (θ : EuclideanAmbient n) :=
            (((contDiffAt_boostFlowHeight hρ hu t₀ hθ_ne).of_le le_top).differentiableAt
              one_ne_zero).comp (θ : EuclideanAmbient n)
              ((differentiableAt_const t₀).prodMk differentiableAt_id)
          have hcosh_pow_fd : HasFDerivAt
              (fun x : EuclideanAmbient n ↦ ((n : ℝ)⁻¹) * Real.cosh (boostFlowHeight ρ u t₀ x) ^ n)
              ((Real.cosh (R t₀ θ) ^ (n - 1) * Real.sinh (R t₀ θ)) •
                fderiv ℝ (boostFlowHeight ρ u t₀) (θ : EuclideanAmbient n))
              (θ : EuclideanAmbient n) := by
            let ϕ : ℝ → ℝ := fun r ↦ ((n : ℝ)⁻¹) * Real.cosh r ^ n
            have hc_d : HasDerivAt ϕ
                (Real.cosh (R t₀ θ) ^ (n - 1) * Real.sinh (R t₀ θ)) (R t₀ θ) := by
              have h1 := ((Real.hasDerivAt_cosh (R t₀ θ)).pow n).const_mul ((n : ℝ)⁻¹)
              refine h1.congr_deriv ?_; field_simp [hn_ne]
            exact hc_d.comp_hasFDerivAt (θ : EuclideanAmbient n) hbf_diff.hasFDerivAt
          have hfg_u : fderiv ℝ (sphereRadialExt g) (θ : EuclideanAmbient n) u =
              Real.cosh (R t₀ θ) ^ (n - 1) * Real.sinh (R t₀ θ) *
                fderiv ℝ (boostFlowHeight ρ u t₀) (θ : EuclideanAmbient n) u := by
            rw [hev_g.fderiv_eq, hcosh_pow_fd.fderiv, smul_apply, smul_eq_mul]
          have hpow_split : Real.cosh (R t₀ θ) ^ n * Real.tanh (R t₀ θ) =
              Real.cosh (R t₀ θ) ^ (n - 1) * Real.sinh (R t₀ θ) := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
            change Real.cosh (R t₀ θ) ^ (m + 1) * Real.tanh (R t₀ θ) =
              Real.cosh (R t₀ θ) ^ m * Real.sinh (R t₀ θ)
            rw [pow_succ, Real.tanh_eq_sinh_div_cosh]
            field_simp [(Real.cosh_pos (R t₀ θ)).ne']
          have hmul_n : (n : ℝ) * ((n : ℝ)⁻¹ * Real.cosh (R t₀ θ) ^ n) =
              Real.cosh (R t₀ θ) ^ n := by
            rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
          dsimp only [F', g]
          rw [hfg_u, real_inner_comm (θ : EuclideanAmbient n) u, hmul_n]
          linear_combination -hpow_split *
            fderiv ℝ (boostFlowHeight ρ u t₀) (θ : EuclideanAmbient n) u
        have hcongr_F' : F' t₀ = fun θ : Metric.sphere (0 : EuclideanAmbient n) 1 ↦
            -(fderiv ℝ (sphereRadialExt g) (θ : EuclideanAmbient n) u -
              (n : ℝ) * g θ * ⟪(θ : EuclideanAmbient n), u⟫) := funext hintegrand
        rw [hcongr_F', integral_neg, hdiv0, neg_zero]
      exact hd.congr_deriv hint_zero
    let V : ℝ → ℝ := fun t ↦ ∫ θ, F t θ ∂μS
    have hVd_eq_V0 : V d = V 0 := by
      have hc : ContinuousOn V univ := fun t _ ↦
        (hV_deriv_zero t).continuousAt.continuousWithinAt
      have hd_in : ∀ t ∈ interior (univ : Set ℝ), HasDerivWithinAt V 0 (interior univ) t :=
        fun t _ ↦ (hV_deriv_zero t).hasDerivWithinAt
      exact le_antisymm
        (antitoneOn_of_hasDerivWithinAt_nonpos convex_univ hc hd_in (fun _ _ ↦ le_rfl)
          (mem_univ 0) (mem_univ d) dist_nonneg)
        (monotoneOn_of_hasDerivWithinAt_nonneg convex_univ hc hd_in (fun _ _ ↦ le_rfl)
          (mem_univ 0) (mem_univ d) dist_nonneg)
    have hR0 : ∀ θ : Metric.sphere (0 : EuclideanAmbient n) 1, R 0 θ = ρ θ := fun θ ↦ by
      have hθ_ne : (θ : EuclideanAmbient n) ≠ 0 := fun h0 ↦ by
        have := norm_eq_of_mem_sphere θ; simp [h0] at this
      apply boostFlowHeight_eq_of_pred_zero hρ hu 0 hθ_ne
      dsimp only [boostFlowPred]
      rw [neg_zero, dirBoost_zero, norm_eq_of_mem_sphere θ, div_one,
        sphereRadialExt_smul ρ (Real.cosh_pos (ρ θ)), sphereRadialExt_of_mem_sphere, sub_self]
    have hRd : ∀ θ : Metric.sphere (0 : EuclideanAmbient n) 1, R d θ = ρt θ := fun θ ↦ by
      have hθ_ne : (θ : EuclideanAmbient n) ≠ 0 := fun h0 ↦ by
        have := norm_eq_of_mem_sphere θ; simp [h0] at this
      apply boostFlowHeight_eq_of_pred_zero hρ hu d hθ_ne
      have hmem : deSitterCoordPt (ρt θ) θ ∈ beltramiBoost w '' deSitterUpperGraph ρ := by
        rw [← hgraph]; exact ⟨θ, rfl⟩
      rcases hmem with ⟨_, ⟨ψ, rfl⟩, hpt_eq⟩
      rw [hboost_eq] at hpt_eq
      have hinv_eq : dirBoost u (-d) (deSitterCoordPt (ρt θ) θ) = deSitterCoordPt (ρ ψ) ψ := by
        rw [← hpt_eq, dirBoost_neg_left_inv hu]
      have hc_eq : (Real.sinh (ρt θ),
          (Real.cosh (ρt θ) / ‖(θ : EuclideanAmbient n)‖) • (θ : EuclideanAmbient n)) =
          deSitterCoordPt (ρt θ) θ := by
        rw [deSitterCoordPt_def, norm_eq_of_mem_sphere θ, div_one]
      dsimp only [boostFlowPred]
      change (dirBoost u (-d) (Real.sinh (ρt θ),
          (Real.cosh (ρt θ) / ‖(θ : EuclideanAmbient n)‖) • (θ : EuclideanAmbient n))).1 -
        Real.sinh (sphereRadialExt ρ (dirBoost u (-d) (Real.sinh (ρt θ),
          (Real.cosh (ρt θ) / ‖(θ : EuclideanAmbient n)‖) • (θ : EuclideanAmbient n))).2) = 0
      rw [hc_eq, hinv_eq, deSitterCoordPt_def,
        sphereRadialExt_smul ρ (Real.cosh_pos (ρ ψ)), sphereRadialExt_of_mem_sphere, sub_self]
    have hrad0 : deSitterRadialHeight (deSitterCoordSlab ρ) = ρ :=
      funext fun θ ↦ deSitterRadialHeight_coordSlab (fun ψ ↦ (hρ.2 ψ).1.le) θ
    have hradt : deSitterRadialHeight (deSitterCoordSlab ρt) = ρt :=
      funext fun θ ↦ deSitterRadialHeight_coordSlab (fun ψ ↦ (hρt.2 ψ).1.le) θ
    rw [deSitterVol_def, deSitterVol_def, hrad0, hradt]
    have hV0_eq : V 0 = ∫ θ, (∫ r in (0 : ℝ)..(ρ θ), Real.cosh r ^ n) ∂μS := by
      dsimp only [V, F]; simp_rw [hR0]
    have hVd_eq : V d = ∫ θ, (∫ r in (0 : ℝ)..(ρt θ), Real.cosh r ^ n) ∂μS := by
      dsimp only [V, F]; simp_rw [hRd]
    rw [← hVd_eq, ← hV0_eq, hVd_eq_V0]
end BoostFlow
end SpaceForm
