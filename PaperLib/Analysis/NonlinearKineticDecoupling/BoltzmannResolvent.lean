module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import TauCeti.Analysis.Fourier.LpSpace

/-!
# Spacetime Resolvent Splitting and Fourier Multiplier Decay

Core Fourier-analytic and resolvent ingredients for the Golse–Lions–Perthame–Sentis velocity
averaging lemma:

1. Measure-preserving spacetime identification $\mathbb{R} \times \mathbb{R}^d \simeq
   \mathbb{R}^{d+1}$ and the complex Laplace integral.
2. Householder reflection alignment and the velocity-averaging multiplier decay estimate.
3. Physical-space resolvent splitting along free-streaming characteristics, exact Fourier transform
   formula for the velocity-averaged resolvent, and uniform $L^2$ translation-increment control via
   Plancherel's theorem.

## Main declarations

- Spacetime identification and Laplace transform: `MeasureTheory.spacetimeEquiv`,
  `MeasureTheory.spacetimeDir`, `MeasureTheory.spacetimeDir_def`,
  `MeasureTheory.spacetimeDir_apply_zero`, `MeasureTheory.spacetimeDir_apply_succ`,
  `MeasureTheory.integral_Ioi_cexp_neg_mul`.
- Householder alignment and multiplier decay: `MeasureTheory.householderEquiv`,
  `MeasureTheory.householderEquiv_apply`, `MeasureTheory.householderEquiv_symm_apply`,
  `MeasureTheory.exists_linearIsometryEquiv_inner_eq_coord`,
  `MeasureTheory.velocityAvg_multiplier_integral_le`.
- Resolvent operators, splitting, and $L^2$ translation bounds:
  `MeasureTheory.resolventTransportOp`, `MeasureTheory.resolventSourceOp`,
  `MeasureTheory.resolvent_integrable_and_L1`, `MeasureTheory.resolvent_split_ae`,
  `MeasureTheory.fourier_velocityAvg_resolvent`,
  `MeasureTheory.velocityAvg_resolvent_L2_trans_le`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Spacetime Equivalence and Complex Laplace Integral -/

section SpacetimeTools

/-- Measure-preserving linear equivalence identifying spacetime $\mathbb{R} \times \mathbb{R}^d$
with the Euclidean space $\mathbb{R}^{d+1}$ via coordinate $0 \mapsto t$ and
$(i + 1) \mapsto x_i$. -/
noncomputable def spacetimeEquiv (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d)) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)))

/-- The $0$-th coordinate of `spacetimeEquiv d (t, x)` is the time coordinate `t`. -/
@[simp] lemma spacetimeEquiv_apply_zero (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (spacetimeEquiv d p).ofLp 0 = p.1 := by cases p; rfl

/-- The `(i + 1)`-th coordinate of `spacetimeEquiv d (t, x)` is the `i`-th coordinate of `x`. -/
@[simp] lemma spacetimeEquiv_apply_succ (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (spacetimeEquiv d p).ofLp i.succ = p.2.ofLp i := by cases p; rfl

/-- Explicit coordinate formula for `(spacetimeEquiv d).symm y` (kept untagged to preserve `@[simp]`
confluence with `MeasurableEquiv.apply_symm_apply`). -/
lemma spacetimeEquiv_symm_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    (spacetimeEquiv d).symm y =
      (y.ofLp 0, WithLp.toLp 2 fun i : Fin d ↦ y.ofLp i.succ) := by ext <;> rfl

/-- `spacetimeEquiv d` preserves addition. -/
lemma spacetimeEquiv_add (d : ℕ) (p q : ℝ × EuclideanSpace ℝ (Fin d)) :
    spacetimeEquiv d (p + q) = spacetimeEquiv d p + spacetimeEquiv d q := by
  ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp

/-- `spacetimeEquiv d` preserves subtraction. -/
lemma spacetimeEquiv_sub (d : ℕ) (p q : ℝ × EuclideanSpace ℝ (Fin d)) :
    spacetimeEquiv d (p - q) = spacetimeEquiv d p - spacetimeEquiv d q := by
  ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp

/-- `spacetimeEquiv d` preserves real scalar multiplication. -/
lemma spacetimeEquiv_smul (d : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    spacetimeEquiv d (c • p) = c • spacetimeEquiv d p := by
  ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp

/-- Inner product formula under `spacetimeEquiv d`:
$\langle (t_1, x_1), (t_2, x_2) \rangle = t_1 t_2 + \langle x_1, x_2 \rangle$. -/
lemma inner_spacetimeEquiv (d : ℕ) (p q : ℝ × EuclideanSpace ℝ (Fin d)) :
    inner ℝ (spacetimeEquiv d p) (spacetimeEquiv d q) = p.1 * q.1 + inner ℝ p.2 q.2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, spacetimeEquiv_apply_zero,
    spacetimeEquiv_apply_succ, mul_comm]

/-- Squared Euclidean norm under `spacetimeEquiv d`: $\|(t, x)\|^2 = t^2 + \|x\|^2$. -/
lemma norm_sq_spacetimeEquiv (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖spacetimeEquiv d p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_spacetimeEquiv, real_inner_self_eq_norm_sq]; ring

/-- `spacetimeEquiv d` preserves Lebesgue volume measure. -/
lemma measurePreserving_spacetimeEquiv (d : ℕ) :
    MeasurePreserving (spacetimeEquiv d) volume volume := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)
      volume (volume.prod volume) := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm.comp h1)

/-- The inverse equivalence `(spacetimeEquiv d).symm` preserves Lebesgue volume measure. -/
lemma measurePreserving_spacetimeEquiv_symm (d : ℕ) :
    MeasurePreserving (spacetimeEquiv d).symm volume volume :=
  (measurePreserving_spacetimeEquiv d).symm

/-- Free-streaming spacetime direction `(1, v)` embedded in `ℝ^{d+1}`. -/
noncomputable def spacetimeDir {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  spacetimeEquiv d (1, v)

/-- Definitional unfolding of `spacetimeDir v`. -/
lemma spacetimeDir_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    spacetimeDir v = spacetimeEquiv d (1, v) := rfl

/-- The $0$-th coordinate of `spacetimeDir v` is `1`. -/
@[simp] lemma spacetimeDir_apply_zero {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (spacetimeDir v).ofLp 0 = 1 := rfl

/-- The `(i + 1)`-th coordinate of `spacetimeDir v` is `v.ofLp i`. -/
@[simp] lemma spacetimeDir_apply_succ {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (spacetimeDir v).ofLp i.succ = v.ofLp i := rfl

/-- The free-streaming direction map `v ↦ spacetimeDir v` is continuous. -/
lemma continuous_spacetimeDir (d : ℕ) : Continuous (spacetimeDir (d := d)) := by
  have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      fun j : Fin (d + 1) ↦ (spacetimeDir v).ofLp j) := by
    refine continuous_pi fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
    · simp_rw [spacetimeDir_apply_zero]; exact continuous_const
    · simp_rw [spacetimeDir_apply_succ]
      exact PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp hcoord

/-- The free-streaming direction map `v ↦ spacetimeDir v` is measurable. -/
lemma measurable_spacetimeDir (d : ℕ) : Measurable (spacetimeDir (d := d)) :=
  (continuous_spacetimeDir d).measurable

/-- Complex Laplace integral $\int_0^\infty e^{-(\lambda + i a) r} \, dr = (\lambda + i a)^{-1}$
for $\lambda > 0$ and $a \in \mathbb{R}$. -/
lemma integral_Ioi_cexp_neg_mul {lam a : ℝ} (hlam : 0 < lam) :
    (∫ r in Set.Ioi (0 : ℝ), Complex.exp (-(↑lam + ↑a * Complex.I) * (r : ℂ))) =
      (↑lam + ↑a * Complex.I)⁻¹ := by
  let z : ℂ := ↑lam + ↑a * Complex.I
  have hz_ne : z ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp [z] at this; linarith
  let F : ℝ → ℂ := fun r ↦ -z⁻¹ * Complex.exp (-z * (r : ℂ))
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (-z * (r : ℂ))) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (-z)
    convert h1.cexp.const_mul (-z⁻¹) using 1
    field_simp [hz_ne]
  have hnorm : ∀ r : ℝ, ‖Complex.exp (-z * (r : ℂ))‖ = Real.exp (-lam * r) := fun r ↦ by
    rw [Complex.norm_exp]; congr 1; simp [z]
  have hint : IntegrableOn (fun r : ℝ ↦ Complex.exp (-z * (r : ℂ))) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).mono' (by fun_prop)
      (Eventually.of_forall fun r ↦ by rw [hnorm])
  have hlim : Tendsto F atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (show Tendsto (fun r : ℝ ↦ ‖-z⁻¹‖ * Real.exp (-lam * r)) atTop (𝓝 0) by
      simpa only [mul_zero, Function.comp_apply, id_eq] using
        ((Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by linarith : -lam < 0))).const_mul ‖-z⁻¹‖)).congr
      fun r ↦ by dsimp only [F]; rw [norm_mul, hnorm]
  simpa [F, z] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim

end SpacetimeTools

/-! ### Section 2: Householder Reflections and Velocity Averaging Multiplier Decay -/

section VelocityMultiplier

/-- Householder reflection across $w^\perp$ on $\mathbb{R}^d$ for $w \ne 0$:
$U_w(x) = x - \frac{2 \langle x, w \rangle}{\|w\|^2} w$. -/
noncomputable def householderEquiv {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (hw : w ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let c : ℝ := 2 / ‖w‖ ^ 2
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ x - (c * inner ℝ x w) • w
      map_add' := fun x y ↦ by
        simp only [inner_add_left, mul_add, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, inner_smul_left, conj_trivial, smul_sub, smul_smul]; ring_nf }
  have hinv : Function.Involutive L := fun x ↦ by
    change (x - (c * inner ℝ x w) • w) - (c * inner ℝ (x - (c * inner ℝ x w) • w) w) • w = x
    rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    have hc : c * (c * inner ℝ x w * ‖w‖ ^ 2) = 2 * (c * inner ℝ x w) := by
      dsimp only [c]; field_simp [hw2]
    rw [mul_sub, hc, show c * inner ℝ x w - 2 * (c * inner ℝ x w) = -(c * inner ℝ x w) by ring,
      neg_smul, sub_neg_eq_add, sub_add_cancel]
  { toLinearEquiv := LinearEquiv.ofInvolutive L hinv
    norm_map' := fun x ↦ by
      change ‖x - (c * inner ℝ x w) • w‖ = ‖x‖
      have hsq : ‖x - (c * inner ℝ x w) • w‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
        dsimp only [c]; field_simp [hw2]; ring
      nlinarith [norm_nonneg (x - (c * inner ℝ x w) • w), norm_nonneg x] }

/-- Evaluation formula for `householderEquiv w hw`. -/
lemma householderEquiv_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (hw : w ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    householderEquiv w hw x = x - (2 / ‖w‖ ^ 2 * inner ℝ x w) • w := rfl

/-- The Householder reflection `householderEquiv w hw` is self-inverse. -/
lemma householderEquiv_symm_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (hw : w ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    (householderEquiv w hw).symm x = x - (2 / ‖w‖ ^ 2 * inner ℝ x w) • w := rfl

/-- For any nonzero $\xi \in \mathbb{R}^d$ ($d \ge 1$), there exists a linear isometry equivalence
$U : \mathbb{R}^d \simeq_{\mathrm{li}} \mathbb{R}^d$ aligning $\xi$ with the first coordinate axis,
so $\langle U v, \xi \rangle = \|\xi\| v_0$ for all $v \in \mathbb{R}^d$. -/
lemma exists_linearIsometryEquiv_inner_eq_coord {d : ℕ} (hd : 1 ≤ d)
    (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ξ ≠ 0) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ v : EuclideanSpace ℝ (Fin d), inner ℝ (U v) ξ = ‖ξ‖ * v.ofLp ⟨0, hd⟩ := by
  let i0 : Fin d := ⟨0, hd⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_inner : ∀ v : EuclideanSpace ℝ (Fin d), inner ℝ v e0 = v.ofLp i0 := fun v ↦ by
    simp [e0, EuclideanSpace.inner_single_right]
  let u : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have hξ_eq : ξ = ‖ξ‖ • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul]
  by_cases hue : u = e0
  · refine ⟨LinearIsometryEquiv.refl ℝ _, fun v ↦ ?_⟩
    change inner ℝ v ξ = _
    conv_lhs => rw [hξ_eq, hue]
    rw [inner_smul_right, he0_inner]
  · let w : EuclideanSpace ℝ (Fin d) := e0 - u
    have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hue)
    let U := householderEquiv w hw
    have hw2 : ‖w‖ ^ 2 = 2 * inner ℝ e0 w := by
      have h1 := norm_sub_sq_real e0 u
      rw [he0_norm, hu_norm] at h1
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he0_norm]; linarith
    have hU_e0 : U e0 = u := by
      have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      rw [show U e0 = e0 - (2 / ‖w‖ ^ 2 * inner ℝ e0 w) • w from householderEquiv_apply w hw e0,
        show 2 / ‖w‖ ^ 2 * inner ℝ e0 w = 1 by rw [div_mul_eq_mul_div, ← hw2, div_self hw2_ne],
        one_smul]
      dsimp only [w]; abel
    refine ⟨U, fun v ↦ ?_⟩
    calc inner ℝ (U v) ξ = ‖ξ‖ * inner ℝ (U v) (U e0) := by
            conv_lhs => rw [hξ_eq]; rw [inner_smul_right, ← hU_e0]
      _ = ‖ξ‖ * v.ofLp i0 := by rw [U.inner_map_map, he0_inner]

/-- Golse–Lions–Perthame–Sentis velocity multiplier decay bound:
$\int_{\overline{B}(0, R)} \frac{\lambda^2}{\lambda^2 + 4\pi^2(\tau + \langle v, \xi\rangle)^2}
\, dv \le C_{d, R} \frac{\lambda}{\sqrt{\tau^2 + \|\xi\|^2}}$. -/
theorem velocityAvg_multiplier_integral_le {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam : ℝ}, 0 < lam → ∀ (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)),
      τ ^ 2 + ‖ξ‖ ^ 2 ≠ 0 →
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          lam ^ 2 / (lam ^ 2 + (2 * Real.pi * (τ + inner ℝ v ξ)) ^ 2)) ≤
        C * (lam / Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2)) := by
  let BVol : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
  let C1 : ℝ := BVol * Real.sqrt (1 + 1 / (4 * R ^ 2)) / (2 * Real.pi)
  let C2 : ℝ := (2 * R) ^ (d - 1) * Real.sqrt (4 * R ^ 2 + 1) / 2
  refine ⟨max C1 C2, le_trans (by positivity : 0 ≤ C1) (le_max_left _ _),
    fun {lam} hlam τ ξ hζ_ne ↦ ?_⟩
  have hζ_pos : 0 < τ ^ 2 + ‖ξ‖ ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg τ) (sq_nonneg ‖ξ‖)) (Ne.symm hζ_ne)
  have hsqrt_pos : 0 < Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2) := Real.sqrt_pos.mpr hζ_pos
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v ↦ lam ^ 2 / (lam ^ 2 + (2 * Real.pi * (τ + inner ℝ v ξ)) ^ 2)
  have hf_cont : Continuous f :=
    continuous_const.div (continuous_const.add
      ((continuous_const.mul (continuous_const.add (continuous_id.inner continuous_const))).pow 2))
      fun _ ↦ by positivity
  have hf_int : IntegrableOn f (Metric.closedBall 0 R) volume :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  by_cases hcase : 2 * R * ‖ξ‖ ≤ |τ|
  · have hτ_pos : 0 < |τ| := by
      by_contra h0
      have hτ0 : τ = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp h0) (abs_nonneg τ))
      have hξ0 : ‖ξ‖ = 0 := by nlinarith [norm_nonneg ξ]
      rw [hτ0, hξ0] at hζ_ne; norm_num at hζ_ne
    have hsqrt_le : Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2) ≤ Real.sqrt (1 + 1 / (4 * R ^ 2)) * |τ| := by
      have h1 : ‖ξ‖ ^ 2 ≤ |τ| ^ 2 / (4 * R ^ 2) := by
        rw [le_div_iff₀ (by positivity : 0 < 4 * R ^ 2)]
        have : (2 * R * ‖ξ‖) ^ 2 ≤ |τ| ^ 2 := pow_le_pow_left₀ (by positivity) hcase 2
        linarith
      have h2 : τ ^ 2 + ‖ξ‖ ^ 2 ≤ (1 + 1 / (4 * R ^ 2)) * |τ| ^ 2 := by
        rw [sq_abs] at h1 ⊢
        have : (1 + 1 / (4 * R ^ 2)) * τ ^ 2 = τ ^ 2 + τ ^ 2 / (4 * R ^ 2) := by ring
        linarith
      exact (Real.sqrt_le_sqrt h2).trans_eq (by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg τ)])
    have hpt : ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        f v ≤ lam * Real.sqrt (1 + 1 / (4 * R ^ 2)) /
          (2 * Real.pi * Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2)) := by
      intro v hv
      have hvR : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      have hinner : |inner ℝ v ξ| ≤ |τ| / 2 :=
        (abs_real_inner_le_norm v ξ).trans
          ((mul_le_mul_of_nonneg_right hvR (norm_nonneg ξ)).trans (by linarith))
      have hsum : |τ| / 2 ≤ |τ + inner ℝ v ξ| := by
        have htri := abs_sub_abs_le_abs_sub τ (-inner ℝ v ξ)
        rw [sub_neg_eq_add, abs_neg] at htri; linarith
      have hamgm : 2 * Real.pi * lam * |τ| ≤ lam ^ 2 + (2 * Real.pi * (τ + inner ℝ v ξ)) ^ 2 := by
        have h1 : 4 * Real.pi * lam * |τ + inner ℝ v ξ| ≤
            lam ^ 2 + (2 * Real.pi * (τ + inner ℝ v ξ)) ^ 2 := by
          have := sq_nonneg (lam - 2 * Real.pi * |τ + inner ℝ v ξ|)
          rw [sub_sq, mul_pow, sq_abs, ← mul_pow] at this; linarith
        have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4 * Real.pi * lam by positivity)
        linarith
      calc f v ≤ lam ^ 2 / (2 * Real.pi * lam * |τ|) :=
            div_le_div_of_nonneg_left (sq_nonneg lam) (by positivity) hamgm
        _ = lam / (2 * Real.pi * |τ|) := by field_simp [hlam.ne', Real.pi_ne_zero, hτ_pos.ne']
        _ ≤ lam * Real.sqrt (1 + 1 / (4 * R ^ 2)) /
              (2 * Real.pi * Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have := mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 2 * Real.pi * lam by positivity)
            linarith
    have hc := setIntegral_mono_on hf_int
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall hpt
    have hint_le : (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, f v) ≤
        C1 * (lam / Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2)) :=
      (by simpa [BVol, smul_eq_mul] using hc :
        (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, f v) ≤
          BVol * (lam * Real.sqrt (1 + 1 / (4 * R ^ 2)) /
            (2 * Real.pi * Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2)))).trans_eq (by dsimp only [C1]; ring)
    exact hint_le.trans (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (by positivity))
  · push Not at hcase
    have hξ_pos : 0 < ‖ξ‖ := by
      by_contra h0
      have hξ0 : ‖ξ‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg ξ)
      rw [hξ0, mul_zero] at hcase; linarith [abs_nonneg τ]
    obtain ⟨U, hU⟩ :=
      exists_linearIsometryEquiv_inner_eq_coord hd ξ (norm_ne_zero_iff.mp hξ_pos.ne')
    have hpre : U ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      ext v; simp [Metric.mem_closedBall, dist_zero_right]
    let i0 : Fin d := ⟨0, hd⟩
    let g1 : ℝ → ℝ := fun s ↦ lam ^ 2 / (lam ^ 2 + (2 * Real.pi * (τ + ‖ξ‖ * s)) ^ 2)
    have hg1_eq : g1 =
        fun s ↦ (1 + ((2 * Real.pi * ‖ξ‖ / lam) * s + 2 * Real.pi * τ / lam) ^ 2)⁻¹ := by
      funext s; dsimp only [g1]; field_simp [hlam.ne']; ring
    have hg1_int : Integrable g1 volume := by
      rw [hg1_eq]
      exact (((by simpa [one_div] using integrable_inv_one_add_sq :
          Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) volume).comp_add_right
        (2 * Real.pi * τ / lam)).comp_mul_left' (by positivity : 2 * Real.pi * ‖ξ‖ / lam ≠ 0))
    have hg1_val : ∫ s : ℝ, g1 s = lam / (2 * ‖ξ‖) := by
      rw [hg1_eq, Measure.integral_comp_mul_left
        (fun u : ℝ ↦ (1 + (u + 2 * Real.pi * τ / lam) ^ 2)⁻¹) (2 * Real.pi * ‖ξ‖ / lam),
        integral_add_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹), integral_univ_inv_one_add_sq,
        abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi * ‖ξ‖ / lam), smul_eq_mul]
      field_simp [hlam.ne', Real.pi_ne_zero, hξ_pos.ne']
    have hrot : (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, f v) =
        ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, g1 (v.ofLp i0) := by
      have hmp := (U.measurePreserving).restrict_preimage_emb U.toHomeomorph.measurableEmbedding
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      rw [hpre] at hmp
      rw [← hmp.integral_comp U.toHomeomorph.measurableEmbedding f]
      exact setIntegral_congr_fun measurableSet_closedBall fun v _ ↦ by
        dsimp only [Function.comp_apply, f, g1]; rw [hU v]
    let Q : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R) R
    have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Q := fun v hv i _ ↦
      abs_le.mp ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i :
        |v.ofLp i| ≤ ‖v‖).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hv))
    have htoLp_mp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hcube_bound : (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, g1 (v.ofLp i0)) ≤
        (2 * R) ^ (d - 1) * (lam / (2 * ‖ξ‖)) := by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i0
      have hmp_e : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i0
      let Qk : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-R) R
      have hQk_vol : volume.real Qk = (2 * R) ^ k := by
        simp only [Measure.real, Qk, volume_pi_pi, Real.volume_Icc, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R)]
        congr 1; ring
      have hQk_fin : volume Qk < ∞ := by
        rw [show Qk = Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-R) R from rfl, volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      have hQ_sub : Q ⊆ e ⁻¹' (Set.univ ×ˢ Qk) := fun y hy ↦
        ⟨trivial, fun j _ ↦ hy (i0.succAbove j) trivial⟩
      have hprod_int : IntegrableOn (fun p : ℝ × (Fin k → ℝ) ↦ g1 p.1)
          (Set.univ ×ˢ Qk) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact (hg1_int.integrableOn.mul_prod
          (integrableOn_const (C := (1 : ℝ)) (hs := hQk_fin.ne))).congr
          (Eventually.of_forall fun _ ↦ by simp)
      have hcube_int : IntegrableOn (fun y : Fin (k + 1) → ℝ ↦ g1 (y i0)) Q volume :=
        ((hmp_e.integrableOn_comp_preimage e.measurableEmbedding).mpr hprod_int).mono_set hQ_sub
      have hg1_nn : ∀ s, 0 ≤ g1 s := fun s ↦ by dsimp only [g1]; positivity
      rw [Nat.add_sub_cancel]
      calc (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) R, g1 (v.ofLp i0))
          ≤ ∫ v in (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm ⁻¹' Q, g1 (v.ofLp i0) :=
            setIntegral_mono_set
              ((htoLp_mp.integrableOn_comp_preimage
                (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.measurableEmbedding).mpr hcube_int)
              (Eventually.of_forall fun _ ↦ hg1_nn _) (Eventually.of_forall hball_sub)
        _ = ∫ y in Q, g1 (y i0) :=
            htoLp_mp.setIntegral_preimage_emb
              (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.measurableEmbedding
              (fun y ↦ g1 (y i0)) Q
        _ ≤ ∫ y in e ⁻¹' (Set.univ ×ˢ Qk), g1 (y i0) :=
            setIntegral_mono_set
              ((hmp_e.integrableOn_comp_preimage e.measurableEmbedding).mpr hprod_int)
              (Eventually.of_forall fun _ ↦ hg1_nn _) (Eventually.of_forall hQ_sub)
        _ = ∫ p in Set.univ ×ˢ Qk, g1 p.1 ∂(volume.prod volume) :=
            hmp_e.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ g1 p.1) (Set.univ ×ˢ Qk)
        _ = (2 * R) ^ k * (lam / (2 * ‖ξ‖)) := by
            rw [setIntegral_prod _ hprod_int, Measure.restrict_univ]
            simp_rw [setIntegral_const, smul_eq_mul, hQk_vol, integral_const_mul, hg1_val]
    have hsqrt_le2 : Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2) ≤ Real.sqrt (4 * R ^ 2 + 1) * ‖ξ‖ := by
      have h1 : τ ^ 2 + ‖ξ‖ ^ 2 ≤ (4 * R ^ 2 + 1) * ‖ξ‖ ^ 2 := by
        have : |τ| ^ 2 ≤ (2 * R * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg τ) hcase.le 2
        rw [sq_abs] at this; linarith
      simpa [Real.sqrt_mul (by positivity : 0 ≤ 4 * R ^ 2 + 1),
        Real.sqrt_sq (norm_nonneg ξ)] using Real.sqrt_le_sqrt h1
    have hfinal : (2 * R) ^ (d - 1) * (lam / (2 * ‖ξ‖)) ≤
        C2 * (lam / Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2)) := by
      have hinv : 1 / ‖ξ‖ ≤ Real.sqrt (4 * R ^ 2 + 1) / Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2) := by
        rw [div_le_div_iff₀ hξ_pos hsqrt_pos, one_mul]; exact hsqrt_le2
      have hmul := mul_le_mul_of_nonneg_left hinv
        (show 0 ≤ (2 * R) ^ (d - 1) * (lam / 2) by positivity)
      dsimp only [C2]
      calc (2 * R) ^ (d - 1) * (lam / (2 * ‖ξ‖))
          = (2 * R) ^ (d - 1) * (lam / 2) * (1 / ‖ξ‖) := by ring
        _ ≤ (2 * R) ^ (d - 1) * (lam / 2) *
              (Real.sqrt (4 * R ^ 2 + 1) / Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2)) := hmul
        _ = (2 * R) ^ (d - 1) * Real.sqrt (4 * R ^ 2 + 1) / 2 *
              (lam / Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2)) := by ring
    rw [hrot]
    exact (hcube_bound.trans hfinal).trans
      (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (by positivity))

end VelocityMultiplier

/-! ### Section 3: Fourier Helpers, Resolvent Operators, and $L^2$ Translation Bounds -/

section ResolventOperators

/-- Translation law for the Fourier transform: translating the argument by `-a` multiplies
$\widehat{f}(\xi)$ by $e^{-2\pi i \langle a, \xi \rangle}$. -/
lemma fourier_comp_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℂ) (a ξ : E) :
    𝓕 (fun y ↦ f (y - a)) ξ =
      Complex.exp (↑(-2 * Real.pi * inner ℝ a ξ) * Complex.I) * 𝓕 f ξ := by
  have h3 : 𝓕 (f ∘ fun y ↦ y + -a) ξ = Real.fourierChar (inner ℝ (-a) ξ) • 𝓕 f ξ :=
    congr_fun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      (volume : Measure E) (innerₗ E) f (-a)) ξ
  rw [show (fun y ↦ f (y - a)) = f ∘ fun y ↦ y + -a by funext y; simp [sub_eq_add_neg], h3]
  simp only [Circle.smul_def, Real.fourierChar_apply, inner_neg_left,
    Complex.ofReal_neg, mul_neg, neg_mul, smul_eq_mul]

/-- Elementary phase-difference bound $|e^{2\pi i x} - 1| \le \min(2, 2\pi |x|)$ for
$x \in \mathbb{R}$. -/
lemma norm_cexp_two_pi_I_sub_one_le (x : ℝ) :
    ‖Complex.exp (↑(2 * Real.pi * x) * Complex.I) - 1‖ ≤ min 2 (2 * Real.pi * |x|) := by
  refine le_min ?_ ?_
  · calc ‖Complex.exp (↑(2 * Real.pi * x) * Complex.I) - 1‖
        ≤ ‖Complex.exp (↑(2 * Real.pi * x) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  · let y : ℝ := 2 * Real.pi * x
    have hftc : (∫ t in (0 : ℝ)..y, Complex.I * Complex.exp (↑t * Complex.I)) =
        Complex.exp (↑y * Complex.I) - 1 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
          HasDerivAt (fun s : ℝ ↦ Complex.exp (↑s * Complex.I))
            (Complex.I * Complex.exp (↑t * Complex.I)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
        convert h1.cexp using 1; ring
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ Complex.I * Complex.exp (↑t * Complex.I))
          |>.intervalIntegrable 0 y)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
      (a := (0 : ℝ)) (b := y) (f := fun t : ℝ ↦ Complex.I * Complex.exp (↑t * Complex.I))
      fun t _ ↦ by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hftc, one_mul, sub_zero] at hle
    simpa [y, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] using hle

/-- Integral Cauchy–Schwarz inequality $(\int a b\,d\mu)^2 \le (\int a^2\,d\mu)(\int b^2\,d\mu)$
for real-valued functions with $a^2, b^2, a b \in L^1(\mu)$. -/
lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : Integrable (fun x ↦ (a x) ^ 2) μ) (hb : Integrable (fun x ↦ (b x) ^ 2) μ)
    (hab : Integrable (fun x ↦ a x * b x) μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, (a x) ^ 2 ∂μ) * (∫ x, (b x) ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, (a x) ^ 2 ∂μ
  let B : ℝ := ∫ x, a x * b x ∂μ
  let C : ℝ := ∫ x, (b x) ^ 2 ∂μ
  have hq : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x, (t * a x - b x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hi1 : Integrable (fun x ↦ t ^ 2 * (a x) ^ 2) μ := ha.const_mul (t ^ 2)
    have hi2 : Integrable (fun x ↦ 2 * t * (a x * b x)) μ := hab.const_mul (2 * t)
    have hi12 : Integrable (fun x ↦ t ^ 2 * (a x) ^ 2 - 2 * t * (a x * b x)) μ := hi1.sub hi2
    rw [show (fun x ↦ (t * a x - b x) ^ 2) =
          fun x ↦ (t ^ 2 * (a x) ^ 2 - 2 * t * (a x * b x)) + (b x) ^ 2 by funext x; ring,
      integral_add hi12 hb, integral_sub hi1 hi2, integral_const_mul, integral_const_mul] at hnn
    linarith
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  change B ^ 2 ≤ A * C
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hBne
      have h1 := hq ((C + 1) / (2 * B))
      rw [hA0, zero_mul, zero_sub, mul_div_cancel₀ (C + 1) (mul_ne_zero two_ne_zero hBne)] at h1
      linarith
    rw [hA0, hB0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 := hq (B / A)
    rw [show A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A by
        field_simp [hApos.ne']; ring, div_nonneg_iff] at h1
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma enorm_sq_eq_ofReal_sq (z : ℂ) :
    ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) (by norm_num), Real.rpow_two]

private lemma memLp_two_ofReal_of_sq_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hfm : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) :
    MemLp (fun x ↦ (f x : ℂ)) 2 μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hfm)]
  simp_rw [ENNReal.toReal_ofNat, enorm_sq_eq_ofReal_sq, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Plancherel identity in Lebesgue-integral form:
$\int^- \|\widehat{f}(\zeta)\|^2\,d\zeta = \int^- \|f(y)\|^2\,dy$ for
$f \in L^1 \cap L^2(E; \mathbb{C})$. -/
lemma lintegral_enorm_sq_fourier_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∫⁻ ζ : E, ENNReal.ofReal (‖𝓕 f ζ‖ ^ 2) = ∫⁻ y : E, ENNReal.ofReal (‖f y‖ ^ 2) := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    (hf1.memLp_fourier_two hf2).aestronglyMeasurable
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    hf2.aestronglyMeasurable
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h1 h2
  have h4 : (∫⁻ ζ : E, ‖𝓕 f ζ‖ₑ ^ (2 : ℝ)) = ∫⁻ y : E, ‖f y‖ₑ ^ (2 : ℝ) := by
    rw [← h1, hf1.eLpNorm_fourier_two_eq hf2, h2]
  simpa only [enorm_sq_eq_ofReal_sq] using h4

/-- Physical-space free-streaming resolvent operator
$(W_\lambda G)(y, v) = \lambda \int_0^\infty e^{-\lambda r} G(y - r (1, v), v)\,dr$. -/
noncomputable def resolventTransportOp {d : ℕ} (lam : ℝ)
    (G : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam * ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) * G (y - r • spacetimeDir v) v

/-- Definitional unfolding of `resolventTransportOp`. -/
lemma resolventTransportOp_def {d : ℕ} (lam : ℝ)
    (G : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin d)) :
    resolventTransportOp lam G y v =
      lam * ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) * G (y - r • spacetimeDir v) v := rfl

/-- Physical-space source resolvent operator
$(U_\lambda H)(y, v) = \int_0^\infty e^{-\lambda r} H(y - r (1, v), v)\,dr$. -/
noncomputable def resolventSourceOp {d : ℕ} (lam : ℝ)
    (H : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) * H (y - r • spacetimeDir v) v

/-- Definitional unfolding of `resolventSourceOp`. -/
lemma resolventSourceOp_def {d : ℕ} (lam : ℝ)
    (H : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin d)) :
    resolventSourceOp lam H y v =
      ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) * H (y - r • spacetimeDir v) v := rfl

/-- The backward free-streaming spacetime shift $(y, v) \mapsto (y - r(1, v), v)$ preserves
product Lebesgue measure on $\mathbb{R}^{d+1} \times \mathbb{R}^d$. -/
lemma measurePreserving_spacetimeShift (d : ℕ) (r : ℝ) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d) ↦
      (p.1 - r • spacetimeDir p.2, p.2)) (volume.prod volume) (volume.prod volume) := by
  have hsk : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (d + 1)) ↦
      (p.1, p.2 - r • spacetimeDir p.1)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun v y ↦ y - r • spacetimeDir v)
      (measurable_snd.sub (((measurable_spacetimeDir d).comp measurable_fst).const_smul r))
      (Eventually.of_forall fun v ↦
        (measurePreserving_sub_right volume (r • spacetimeDir v)).map_eq)
  exact (⟨measurable_swap, Measure.prod_swap⟩ :
    MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume)).comp
    (hsk.comp ⟨measurable_swap, Measure.prod_swap⟩)

/-- The backward free-streaming spacetime shift $(y, v) \mapsto (y - r(1, v), v)$ is a measurable
embedding on $\mathbb{R}^{d+1} \times \mathbb{R}^d$. -/
lemma measurableEmbedding_spacetimeShift (d : ℕ) (r : ℝ) :
    MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d) ↦
      (p.1 - r • spacetimeDir p.2, p.2)) :=
  ({ toFun := fun p ↦ (p.1 - r • spacetimeDir p.2, p.2)
     invFun := fun p ↦ (p.1 + r • spacetimeDir p.2, p.2)
     left_inv := fun _ ↦ Prod.ext (sub_add_cancel _ _) rfl
     right_inv := fun _ ↦ Prod.ext (add_sub_cancel_right _ _) rfl
     measurable_toFun :=
       (measurable_fst.sub
         (((measurable_spacetimeDir d).comp measurable_snd).const_smul r)).prodMk measurable_snd
     measurable_invFun :=
       (measurable_fst.add
         (((measurable_spacetimeDir d).comp measurable_snd).const_smul r)).prodMk measurable_snd } :
      (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d))).measurableEmbedding

/-- Measurability, $L^1$ integrability, and $L^1$ contraction bound
$\|U_\lambda F\|_{L^1} \le \lambda^{-1} \|F\|_{L^1}$ for the source resolvent operator
`resolventSourceOp`. -/
lemma resolvent_integrable_and_L1 {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : Integrable (Function.uncurry F) (volume.prod volume)) :
    Measurable (Function.uncurry (resolventSourceOp lam F)) ∧
    Integrable (Function.uncurry (resolventSourceOp lam F)) (volume.prod volume) ∧
    ∫ p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d),
      |resolventSourceOp lam F p.1 p.2| ≤
      lam⁻¹ * ∫ p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d), |F p.1 p.2| := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := EuclideanSpace ℝ (Fin (d + 1))
  have hexp_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-lam * r)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hexp_val : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) = lam⁻¹ := by
    simpa [div_eq_mul_inv] using integral_exp_mul_Ioi (by linarith : -lam < 0) 0
  have hmU : Measurable (Function.uncurry (resolventSourceOp lam F)) :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
      (hF_meas.comp ((measurable_fst.fst.sub
        (measurable_snd.smul ((measurable_spacetimeDir d).comp measurable_fst.snd))).prodMk
        measurable_fst.snd))).stronglyMeasurable.integral_prod_right.measurable
  have hjoint : Integrable (fun q : ℝ × (S × E) ↦
      Real.exp (-lam * q.1) * F (q.2.1 - q.1 • spacetimeDir q.2.2) q.2.2)
      ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) := by
    have hm : Measurable (fun q : ℝ × (S × E) ↦
        Real.exp (-lam * q.1) * F (q.2.1 - q.1 • spacetimeDir q.2.2) q.2.2) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
        (hF_meas.comp ((measurable_snd.fst.sub
          (measurable_fst.smul ((measurable_spacetimeDir d).comp measurable_snd.snd))).prodMk
          measurable_snd.snd))
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun r ↦ ?_, ?_⟩
    · simpa only [Function.comp_apply, Function.uncurry_apply_pair] using
        (((measurePreserving_spacetimeShift d r).integrable_comp_emb
          (measurableEmbedding_spacetimeShift d r)).mpr hF_int).const_mul (Real.exp (-lam * r))
    · refine (hexp_int.mul_const (∫ p : S × E, ‖F p.1 p.2‖ ∂(volume.prod volume))).congr
        (Eventually.of_forall fun r ↦ ?_)
      simp only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, integral_const_mul]
      rw [(measurePreserving_spacetimeShift d r).integral_comp
        (measurableEmbedding_spacetimeShift d r) (fun p : S × E ↦ ‖F p.1 p.2‖)]
  have hU_int : Integrable (Function.uncurry (resolventSourceOp lam F)) (volume.prod volume) :=
    hjoint.integral_prod_right
  have hjoint_abs : Integrable (fun q : ℝ × (S × E) ↦
      Real.exp (-lam * q.1) * |F (q.2.1 - q.1 • spacetimeDir q.2.2) q.2.2|)
      ((volume.restrict (Set.Ioi 0)).prod (volume.prod volume)) :=
    hjoint.norm.congr (Eventually.of_forall fun q ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
  refine ⟨hmU, hU_int, ?_⟩
  simp only [Measure.volume_eq_prod]
  calc (∫ p : S × E, |resolventSourceOp lam F p.1 p.2| ∂(volume.prod volume))
      ≤ ∫ p : S × E, (∫ r in Set.Ioi (0 : ℝ),
          Real.exp (-lam * r) * |F (p.1 - r • spacetimeDir p.2) p.2|) ∂(volume.prod volume) :=
        integral_mono hU_int.abs hjoint_abs.integral_prod_right fun p ↦
          ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)).trans_eq
            (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
    _ = ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) *
          ∫ p : S × E, |F (p.1 - r • spacetimeDir p.2) p.2| ∂(volume.prod volume) := by
        rw [(integral_integral_swap hjoint_abs).symm]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ integral_const_mul _ _
    _ = lam⁻¹ * ∫ p : S × E, |F p.1 p.2| ∂(volume.prod volume) := by
        have heq : ∀ r : ℝ,
            (∫ p : S × E, |F (p.1 - r • spacetimeDir p.2) p.2| ∂(volume.prod volume)) =
            ∫ p : S × E, |F p.1 p.2| ∂(volume.prod volume) := fun r ↦
          (measurePreserving_spacetimeShift d r).integral_comp
            (measurableEmbedding_spacetimeShift d r) (fun p : S × E ↦ |F p.1 p.2|)
        simp_rw [heq, integral_mul_const, hexp_val]

private lemma resolvent_compactSupp_bounds {d : ℕ} {lam R0 Rv Mg : ℝ} (hlam : 0 < lam)
    {G : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_meas : Measurable (Function.uncurry G)) (hG_bdd : ∀ y v, |G y v| ≤ Mg)
    (hG_supp : ∀ y v, (y ∉ Metric.closedBall 0 R0 ∨ v ∉ Metric.closedBall 0 Rv) → G y v = 0) :
    Integrable (Function.uncurry G) (volume.prod volume) ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d) ↦
        (G p.1 p.2) ^ 2) (volume.prod volume) ∧
    (∫ p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d), (G p.1 p.2) ^ 2 ≤
      Mg ^ 2 * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R0) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv)) ∧
    (∀ y v, v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv →
      resolventTransportOp lam G y v = 0) ∧
    (∀ y v, |resolventTransportOp lam G y v| ≤ Mg) ∧
    (∀ v, Integrable (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ G y v) volume) ∧
    (∀ v, Integrable (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ (G y v) ^ 2) volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := EuclideanSpace ℝ (Fin (d + 1))
  let K_S : Set S := Metric.closedBall (0 : S) R0
  let B_v : Set E := Metric.closedBall (0 : E) Rv
  have hfin : (volume.prod volume : Measure (S × E)) (K_S ×ˢ B_v) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  have hG_abs_le : ∀ p : S × E, |G p.1 p.2| ≤ (K_S ×ˢ B_v).indicator (fun _ ↦ Mg) p := fun p ↦ by
    by_cases hp : p ∈ K_S ×ˢ B_v
    · rw [indicator_of_mem hp]; exact hG_bdd _ _
    · rw [indicator_of_notMem hp, hG_supp p.1 p.2 (not_and_or.mp hp), abs_zero]
  have hG_sq_le : ∀ p : S × E,
      (G p.1 p.2) ^ 2 ≤ (K_S ×ˢ B_v).indicator (fun _ ↦ Mg ^ 2) p := fun p ↦ by
    by_cases hp : p ∈ K_S ×ˢ B_v
    · rw [indicator_of_mem hp, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hG_bdd _ _) 2
    · rw [indicator_of_notMem hp, hG_supp p.1 p.2 (not_and_or.mp hp), zero_pow two_ne_zero]
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) :=
    ((integrableOn_const (C := Mg) (hs := hfin.ne)).integrable_indicator
      (measurableSet_closedBall.prod measurableSet_closedBall)).mono' hG_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        dsimp only [Function.uncurry]; rw [Real.norm_eq_abs]; exact hG_abs_le p)
  have hG_sq : Integrable (fun p : S × E ↦ (G p.1 p.2) ^ 2) (volume.prod volume) :=
    ((integrableOn_const (C := Mg ^ 2) (hs := hfin.ne)).integrable_indicator
      (measurableSet_closedBall.prod measurableSet_closedBall)).mono'
      (hG_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hG_sq_le p)
  have hG_L2 : ∫ p : S × E, (G p.1 p.2) ^ 2 ≤ Mg ^ 2 * volume.real K_S * volume.real B_v := by
    have hle := integral_mono hG_sq
      ((integrableOn_const (C := Mg ^ 2) (hs := hfin.ne)).integrable_indicator
        (measurableSet_closedBall.prod measurableSet_closedBall)) hG_sq_le
    rw [integral_indicator (measurableSet_closedBall.prod measurableSet_closedBall),
      integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Measure.prod_prod,
      ENNReal.toReal_mul] at hle
    simpa [Measure.volume_eq_prod, Measure.real, mul_assoc, mul_comm, mul_left_comm] using hle
  have hW_supp : ∀ y v, v ∉ B_v → resolventTransportOp lam G y v = 0 := fun y v hv ↦ by
    simp only [resolventTransportOp, hG_supp _ v (Or.inr hv), mul_zero, integral_zero]
  have hW_bdd : ∀ y v, |resolventTransportOp lam G y v| ≤ Mg := fun y v ↦ by
    have hexp_int := integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0
    have hexp_val : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) = lam⁻¹ := by
      simpa [div_eq_mul_inv] using integral_exp_mul_Ioi (by linarith : -lam < 0) 0
    dsimp only [resolventTransportOp]; rw [abs_mul, abs_of_pos hlam]
    have hpt : ∀ r : ℝ, ‖Real.exp (-lam * r) * G (y - r • spacetimeDir v) v‖ ≤
        Real.exp (-lam * r) * Mg := fun r ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hG_bdd _ _) (Real.exp_pos _).le
    have h1 : |∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) * G (y - r • spacetimeDir v) v| ≤
        ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) * Mg :=
      ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)).trans <|
        integral_mono ((hexp_int.mul_const Mg).mono'
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
            (hG_meas.comp ((measurable_const.sub (measurable_id.smul measurable_const)).prodMk
              measurable_const))).aestronglyMeasurable.norm
          (Eventually.of_forall fun r ↦ by rw [norm_norm]; exact hpt r))
          (hexp_int.mul_const Mg) hpt
    rw [integral_mul_const, hexp_val] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
    rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at h2
  have hGv_int : ∀ v : E, Integrable (fun y : S ↦ G y v) volume := fun v ↦
    ((integrableOn_const (C := Mg) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall).mono'
      (hG_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ K_S
        · rw [indicator_of_mem hy, Real.norm_eq_abs]; exact hG_bdd _ _
        · rw [indicator_of_notMem hy, hG_supp y v (Or.inl hy), norm_zero])
  have hGv_sq : ∀ v : E, Integrable (fun y : S ↦ (G y v) ^ 2) volume := fun v ↦
    ((integrableOn_const (C := Mg ^ 2) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall).mono'
      ((hG_meas.comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ K_S
        · rw [indicator_of_mem hy, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hG_bdd _ _) 2
        · rw [indicator_of_notMem hy, hG_supp y v (Or.inl hy), zero_pow two_ne_zero, norm_zero])
  exact ⟨hG_int, hG_sq, hG_L2, hW_supp, hW_bdd, hGv_int, hGv_sq⟩

/-- Resolvent identity $G =^{\text{a.e.}} W_\lambda G + U_\lambda H$ for any bounded measurable
$g$ solving $(\partial_t + v \cdot \nabla_x) g = h$ along characteristics with $h \in L^1$. -/
theorem resolvent_split_ae {d : ℕ} {lam Mg : ℝ} (hlam : 0 < lam)
    {g h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        g q.1 q.2.1 q.2.2))
    (hh_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        h q.1 q.2.1 q.2.2))
    (hg_bdd : ∀ t x v, |g t x v| ≤ Mg)
    (hh_int : Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        h q.1 q.2.1 q.2.2) volume)
    (hchar : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
        ∀ t₁ t₂ : ℝ, g t₂ (p.1 + t₂ • p.2) p.2 - g t₁ (p.1 + t₁ • p.2) p.2 =
          ∫ s in t₁..t₂, h s (p.1 + s • p.2) p.2) :
    let G : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y v ↦ g ((spacetimeEquiv d).symm y).1 ((spacetimeEquiv d).symm y).2 v
    let H : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y v ↦ h ((spacetimeEquiv d).symm y).1 ((spacetimeEquiv d).symm y).2 v
    ∀ᵐ p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin d) ∂(volume.prod volume),
      G p.1 p.2 = resolventTransportOp lam G p.1 p.2 + resolventSourceOp lam H p.1 p.2 := by
  intro G H
  let E := EuclideanSpace ℝ (Fin d)
  let S := EuclideanSpace ℝ (Fin (d + 1))
  let e := spacetimeEquiv d
  have hexp_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-lam * r)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hexp_val : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-lam * r) = lam⁻¹ := by
    simpa [div_eq_mul_inv] using integral_exp_mul_Ioi (by linarith : -lam < 0) 0
  have hG_meas : Measurable (Function.uncurry G) :=
    hg_meas.comp ((e.symm.measurable.comp measurable_fst).fst.prodMk
      ((e.symm.measurable.comp measurable_fst).snd.prodMk measurable_snd))
  have hH_meas : Measurable (Function.uncurry H) :=
    hh_meas.comp ((e.symm.measurable.comp measurable_fst).fst.prodMk
      ((e.symm.measurable.comp measurable_fst).snd.prodMk measurable_snd))
  have hshift_m : Measurable (fun q : (S × E) × ℝ ↦ (q.1.1 - q.2 • spacetimeDir q.1.2, q.1.2)) :=
    (measurable_fst.fst.sub
      (measurable_snd.smul ((measurable_spacetimeDir d).comp measurable_fst.snd))).prodMk
      measurable_fst.snd
  have hW_meas : Measurable (Function.uncurry (resolventTransportOp lam G)) :=
    measurable_const.mul ((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_snd)).mul
      (hG_meas.comp hshift_m)).stronglyMeasurable.integral_prod_right.measurable
  have hU_meas : Measurable (Function.uncurry (resolventSourceOp lam H)) :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
      (hH_meas.comp hshift_m)).stronglyMeasurable.integral_prod_right.measurable
  let eSE : (S × E) ≃ᵐ (ℝ × (E × E)) :=
    (e.symm.prodCongr (MeasurableEquiv.refl E)).trans MeasurableEquiv.prodAssoc
  have heSE_mp : MeasurePreserving eSE (volume.prod volume) volume := by
    have h1 : MeasurePreserving (e.symm.prodCongr (MeasurableEquiv.refl E))
        (volume.prod volume) (volume.prod volume) :=
      (measurePreserving_spacetimeEquiv_symm d).prod (MeasurePreserving.id volume)
    have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc : ((ℝ × E) × E) ≃ᵐ (ℝ × (E × E)))
        (volume.prod volume) volume := by
      have hmp := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E)
        (volume : Measure E)
      simpa only [Measure.volume_eq_prod] using hmp
    exact h2.comp h1
  let Φ : (ℝ × (E × E)) ≃ᵐ (S × E) :=
    { toFun := fun q ↦ (e (q.1, q.2.1 + q.1 • q.2.2), q.2.2)
      invFun := fun p ↦ ((e.symm p.1).1, ((e.symm p.1).2 - (e.symm p.1).1 • p.2, p.2))
      left_inv := fun q ↦ by simp [e]
      right_inv := fun p ↦ by
        ext1
        · change e ((e.symm p.1).1, (e.symm p.1).2 - (e.symm p.1).1 • p.2 +
            (e.symm p.1).1 • p.2) = p.1
          rw [sub_add_cancel]; exact e.apply_symm_apply p.1
        · rfl
      measurable_toFun :=
        (e.measurable.comp (measurable_fst.prodMk
          (measurable_snd.fst.add (measurable_fst.smul measurable_snd.snd)))).prodMk
          measurable_snd.snd
      measurable_invFun :=
        (e.symm.measurable.comp measurable_fst).fst.prodMk
          (((e.symm.measurable.comp measurable_fst).snd.sub
            ((e.symm.measurable.comp measurable_fst).fst.smul measurable_snd)).prodMk
            measurable_snd) }
  have hΦ_mp : MeasurePreserving Φ volume (volume.prod volume) := by
    have hsh : MeasurePreserving (fun q : ℝ × (E × E) ↦ (q.1, (q.2.1 + q.1 • q.2.2, q.2.2)))
        volume volume := by
      rw [Measure.volume_eq_prod]
      refine (MeasurePreserving.id volume).skew_product
        (g := fun (t : ℝ) (p : E × E) ↦ (p.1 + t • p.2, p.2))
        (show Measurable (fun q : ℝ × (E × E) ↦ (q.2.1 + q.1 • q.2.2, q.2.2)) from
          (measurable_snd.fst.add (measurable_fst.smul measurable_snd.snd)).prodMk
            measurable_snd.snd)
        (Eventually.of_forall fun t ↦ ?_)
      have hsk : MeasurePreserving (fun p : E × E ↦ (p.1, p.2 + t • p.1))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).skew_product (g := fun v x ↦ x + t • v)
          (measurable_snd.add (measurable_fst.const_smul t))
          (Eventually.of_forall fun v ↦ (measurePreserving_add_right volume (t • v)).map_eq)
      have hsw : MeasurePreserving (Prod.swap : E × E → E × E)
          (volume.prod volume) (volume.prod volume) := ⟨measurable_swap, Measure.prod_swap⟩
      rw [Measure.volume_eq_prod]
      exact (hsw.comp (hsk.comp hsw)).map_eq
    exact heSE_mp.symm.comp hsh
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) :=
    (heSE_mp.integrable_comp_emb eSE.measurableEmbedding).mpr hh_int
  have hH_pull : Integrable (fun q : ℝ × (E × E) ↦ h q.1 (q.2.1 + q.1 • q.2.2) q.2.2)
      (volume.prod volume) := by
    have hcomp := (hΦ_mp.integrable_comp_emb Φ.measurableEmbedding).mpr hH_int
    rw [Measure.volume_eq_prod] at hcomp
    exact hcomp.congr (Eventually.of_forall fun q ↦ by simp [Φ, H, e])
  have hH_fiber : ∀ᵐ p : E × E ∂volume,
      Integrable (fun s : ℝ ↦ h s (p.1 + s • p.2) p.2) volume :=
    hH_pull.prod_left_ae
  have hΦ_ae : ∀ᵐ q : ℝ × (E × E) ∂volume,
      G (Φ q).1 (Φ q).2 =
        resolventTransportOp lam G (Φ q).1 (Φ q).2 + resolventSourceOp lam H (Φ q).1 (Φ q).2 := by
    have hm_eq : MeasurableSet {q : ℝ × (E × E) |
        G (Φ q).1 (Φ q).2 = resolventTransportOp lam G (Φ q).1 (Φ q).2 +
          resolventSourceOp lam H (Φ q).1 (Φ q).2} :=
      measurableSet_eq_fun (hG_meas.comp Φ.measurable)
        ((hW_meas.comp Φ.measurable).add (hU_meas.comp Φ.measurable))
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hm_eq]
    refine Eventually.of_forall fun t ↦ ?_
    filter_upwards [hchar, hH_fiber] with p hp hpi
    have hshift_eq : ∀ r : ℝ,
        (Φ (t, p)).1 - r • spacetimeDir (Φ (t, p)).2 = e (t - r, p.1 + (t - r) • p.2) := fun r ↦ by
      change spacetimeEquiv d (t, p.1 + t • p.2) - r • spacetimeEquiv d (1, p.2) =
        spacetimeEquiv d (t - r, p.1 + (t - r) • p.2)
      rw [← spacetimeEquiv_smul, ← spacetimeEquiv_sub]
      congr 1; ext1 <;> simp [sub_smul, add_sub_assoc]
    have hG_at : ∀ r : ℝ, G ((Φ (t, p)).1 - r • spacetimeDir (Φ (t, p)).2) (Φ (t, p)).2 =
        g (t - r) (p.1 + (t - r) • p.2) p.2 := fun r ↦ by
      dsimp only [G]; rw [hshift_eq r, e.symm_apply_apply]; rfl
    have hH_at : ∀ r : ℝ, H ((Φ (t, p)).1 - r • spacetimeDir (Φ (t, p)).2) (Φ (t, p)).2 =
        h (t - r) (p.1 + (t - r) • p.2) p.2 := fun r ↦ by
      dsimp only [H]; rw [hshift_eq r, e.symm_apply_apply]; rfl
    have hdiff : ∀ r : ℝ, 0 ≤ r →
        g t (p.1 + t • p.2) p.2 - g (t - r) (p.1 + (t - r) • p.2) p.2 =
          ∫ σ in (0 : ℝ)..r, h (t - σ) (p.1 + (t - σ) • p.2) p.2 := fun r _ ↦ by
      rw [hp (t - r) t]
      simpa using (intervalIntegral.integral_comp_sub_left
        (fun s ↦ h s (p.1 + s • p.2) p.2) t (a := (0 : ℝ)) (b := r)).symm
    let fH : ℝ → ℝ := fun σ ↦ h (t - σ) (p.1 + (t - σ) • p.2) p.2
    have hfH_int : Integrable fH volume := hpi.comp_sub_left t
    have htri_int : Integrable (Function.uncurry fun r σ : ℝ ↦
        if σ < r then Real.exp (-lam * r) * fH σ else 0)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
      have hm_ae : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
          if q.2 < q.1 then Real.exp (-lam * q.1) * fH q.2 else 0)
          ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
        have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ Real.exp (-lam * q.1) * fH q.2)
            ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) :=
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_fst)).aestronglyMeasurable.mul
            hfH_int.integrableOn.aestronglyMeasurable.comp_snd
        exact (h1.indicator (measurableSet_lt measurable_snd measurable_fst)).congr
          (Eventually.of_forall fun q ↦ by by_cases hq : q.2 < q.1 <;> simp [hq])
      exact (hexp_int.mul_prod hfH_int.abs.integrableOn).mono' hm_ae
        (Eventually.of_forall fun q ↦ by
          dsimp only [Function.uncurry]; split_ifs
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          · rw [norm_zero]; exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    have hFub := integral_integral_swap htri_int
    have hlhs : (∫ r in Set.Ioi (0 : ℝ), ∫ σ in Set.Ioi (0 : ℝ),
          if σ < r then Real.exp (-lam * r) * fH σ else 0) =
        lam⁻¹ * (g t (p.1 + t • p.2) p.2 -
          resolventTransportOp lam G (Φ (t, p)).1 (Φ (t, p)).2) := by
      have hinner : ∀ r : ℝ, 0 < r →
          (∫ σ in Set.Ioi (0 : ℝ), if σ < r then Real.exp (-lam * r) * fH σ else 0) =
            Real.exp (-lam * r) * (g t (p.1 + t • p.2) p.2 -
              g (t - r) (p.1 + (t - r) • p.2) p.2) := fun r hr ↦ by
        rw [hdiff r hr.le, intervalIntegral.integral_of_le hr.le, ← integral_const_mul,
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae ?_
        have hneq : (∀ᵐ σ ∂volume, σ ≠ r) := by rw [ae_iff]; simp
        filter_upwards [hneq] with σ hσ
        by_cases h0 : 0 < σ
        · by_cases hlt : σ < r
          · simp [Set.indicator, h0, hlt, hlt.le, fH]
          · have hle : ¬ σ ≤ r := fun h ↦ hlt (lt_of_le_of_ne h hσ)
            simp [Set.indicator, h0, hlt, hle]
        · simp [Set.indicator, h0]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner]
      have hint1 : IntegrableOn (fun r : ℝ ↦ Real.exp (-lam * r) * g t (p.1 + t • p.2) p.2)
          (Set.Ioi 0) volume := hexp_int.mul_const _
      have hint2 : IntegrableOn (fun r : ℝ ↦
          Real.exp (-lam * r) * g (t - r) (p.1 + (t - r) • p.2) p.2) (Set.Ioi 0) volume :=
        (hexp_int.mul_const Mg).mono'
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
            (hg_meas.comp ((measurable_const.sub measurable_id).prodMk
              ((measurable_const.add ((measurable_const.sub measurable_id).smul
                measurable_const)).prodMk measurable_const)))).aestronglyMeasurable
          (Eventually.of_forall fun r ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (hg_bdd _ _ _) (Real.exp_pos _).le)
      simp_rw [mul_sub]
      rw [integral_sub hint1 hint2, integral_mul_const, hexp_val]
      dsimp only [resolventTransportOp]; simp_rw [hG_at]; field_simp [hlam.ne']
    have hrhs : (∫ σ in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi (0 : ℝ),
          if σ < r then Real.exp (-lam * r) * fH σ else 0) =
        lam⁻¹ * resolventSourceOp lam H (Φ (t, p)).1 (Φ (t, p)).2 := by
      have hinner : ∀ σ : ℝ, 0 < σ →
          (∫ r in Set.Ioi (0 : ℝ), if σ < r then Real.exp (-lam * r) * fH σ else 0) =
            lam⁻¹ * (Real.exp (-lam * σ) * fH σ) := fun σ hσ ↦ by
        have heq : (∫ r in Set.Ioi (0 : ℝ), if σ < r then Real.exp (-lam * r) * fH σ else 0) =
            (∫ r in Set.Ioi σ, Real.exp (-lam * r)) * fH σ := by
          rw [← integral_mul_const, ← integral_indicator measurableSet_Ioi,
            ← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
          by_cases h1 : σ < r
          · simp [Set.indicator, h1, hσ.trans h1]
          · simp [Set.indicator, h1]
        rw [heq, integral_exp_mul_Ioi (by linarith : -lam < 0) σ]
        field_simp [hlam.ne']
      rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
      dsimp only [resolventSourceOp, fH]; simp_rw [hH_at]
    rw [hlhs, hrhs] at hFub
    have hcancel := mul_left_cancel₀ (inv_ne_zero hlam.ne') hFub
    have hG_at0 : G (Φ (t, p)).1 (Φ (t, p)).2 = g t (p.1 + t • p.2) p.2 := by simp [G, Φ, e]
    linarith
  have hmeas_eq : MeasurableSet
      {p : S × E |
        G p.1 p.2 = resolventTransportOp lam G p.1 p.2 + resolventSourceOp lam H p.1 p.2} :=
    measurableSet_eq_fun hG_meas (hW_meas.add hU_meas)
  rw [← hΦ_mp.map_eq, ae_map_iff Φ.measurable.aemeasurable hmeas_eq]
  exact hΦ_ae

/-- Exact Fourier transform of the velocity average $\rho_W(y) = \int \psi(v) (W_\lambda G)(y, v)
\, dv$ of a compactly supported bounded function $G$. -/
theorem fourier_velocityAvg_resolvent {d : ℕ} {lam R0 Rv Mg Mψ : ℝ} (hlam : 0 < lam)
    (hMψ : 0 ≤ Mψ)
    {G : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_meas : Measurable (Function.uncurry G)) (hψ_meas : Measurable ψ)
    (hψ_bdd : ∀ v, |ψ v| ≤ Mψ) (hG_bdd : ∀ y v, |G y v| ≤ Mg)
    (hG_supp : ∀ y v, (y ∉ Metric.closedBall 0 R0 ∨ v ∉ Metric.closedBall 0 Rv) → G y v = 0)
    (ζ : EuclideanSpace ℝ (Fin (d + 1))) :
    𝓕 (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ((∫ v, ψ v * resolventTransportOp lam G y v : ℝ) : ℂ)) ζ =
      ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv,
        (ψ v : ℂ) *
          ((lam : ℂ) / ((lam : ℂ) + ↑(2 * Real.pi * inner ℝ (spacetimeDir v) ζ) * Complex.I)) *
          𝓕 (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ (G y v : ℂ)) ζ := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := EuclideanSpace ℝ (Fin (d + 1))
  let K_S : Set S := Metric.closedBall (0 : S) R0
  let B_v : Set E := Metric.closedBall (0 : E) Rv
  let W := resolventTransportOp lam G
  have hexp_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-lam * r)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  obtain ⟨hG_int, _, _, hW_supp_v, hW_bdd, hGv_int, _⟩ :=
    resolvent_compactSupp_bounds hlam hG_meas hG_bdd hG_supp
  obtain ⟨hU_meas, hU_int, _⟩ := resolvent_integrable_and_L1 hlam hG_meas hG_int
  have hW_meas : Measurable (Function.uncurry W) := measurable_const.mul hU_meas
  have hW_int : Integrable (Function.uncurry W) (volume.prod volume) := hU_int.const_mul lam
  have hprod_c : Integrable (fun p : S × E ↦
      Real.fourierChar (-inner ℝ p.1 ζ) • ((ψ p.2 : ℂ) * (W p.1 p.2 : ℂ)))
      (volume.prod volume) := by
    refine (hW_int.abs.const_mul Mψ).mono'
      (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
          |>.aestronglyMeasurable).comp_fst).smul
        ((Complex.continuous_ofReal.measurable.comp (hψ_meas.comp measurable_snd)).mul
          (Complex.continuous_ofReal.measurable.comp hW_meas)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Circle.norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hψ_bdd p.2) (abs_nonneg _)
  rw [Real.fourier_eq]
  have h1 : (∫ y : S, Real.fourierChar (-inner ℝ y ζ) • ((∫ v, ψ v * W y v : ℝ) : ℂ)) =
      ∫ y : S, ∫ v : E, Real.fourierChar (-inner ℝ y ζ) • ((ψ v : ℂ) * (W y v : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hyW : Integrable (fun v : E ↦ ψ v * W y v) volume :=
      ((integrableOn_const (s := B_v) (C := Mψ * Mg)
        (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        (show MeasurableSet B_v from measurableSet_closedBall)).mono'
        (hψ_meas.aestronglyMeasurable.mul
          (hW_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (Eventually.of_forall fun v ↦ by
          by_cases hv : v ∈ B_v
          · rw [indicator_of_mem hv, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hψ_bdd v) (hW_bdd y v) (abs_nonneg _) hMψ
          · rw [indicator_of_notMem hv]; dsimp only [W]
            rw [hW_supp_v y v hv, mul_zero, norm_zero])
    change Real.fourierChar (-inner ℝ y ζ) • Complex.ofRealCLM (∫ v : E, ψ v * W y v) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hyW]
    simp only [Circle.smul_def, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v ↦ by simp [Complex.ofRealCLM_apply])
  rw [h1, integral_integral_swap hprod_c]
  have hinner : ∀ v : E,
      (∫ y : S, Real.fourierChar (-inner ℝ y ζ) • ((ψ v : ℂ) * (W y v : ℂ))) =
        (ψ v : ℂ) *
          ((lam : ℂ) / ((lam : ℂ) + ↑(2 * Real.pi * inner ℝ (spacetimeDir v) ζ) * Complex.I)) *
          𝓕 (fun y : S ↦ (G y v : ℂ)) ζ := fun v ↦ by
    have hpull : (fun y : S ↦ Real.fourierChar (-inner ℝ y ζ) • ((ψ v : ℂ) * (W y v : ℂ))) =
        fun y ↦ (ψ v : ℂ) * (Real.fourierChar (-inner ℝ y ζ) • (W y v : ℂ)) := by
      funext y; simp [Circle.smul_def]; ring
    rw [hpull, integral_const_mul]
    have hFub_ry : Integrable (fun q : S × ℝ ↦
        Real.fourierChar (-inner ℝ q.1 ζ) •
          ((Real.exp (-lam * q.2) : ℂ) * (G (q.1 - q.2 • spacetimeDir v) v : ℂ)))
        (volume.prod (volume.restrict (Set.Ioi 0))) := by
      have hm_ry : Measurable (fun q : S × ℝ ↦
          Real.fourierChar (-inner ℝ q.1 ζ) •
            ((Real.exp (-lam * q.2) : ℂ) * (G (q.1 - q.2 • spacetimeDir v) v : ℂ))) :=
        (Continuous.measurable (by fun_prop)).smul
          ((Complex.continuous_ofReal.measurable.comp
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))).mul
            (Complex.continuous_ofReal.measurable.comp (hG_meas.comp
              ((measurable_fst.sub (measurable_snd.smul measurable_const)).prodMk
                measurable_const))))
      rw [integrable_prod_iff' hm_ry.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun r ↦ ?_, ?_⟩
      · exact (((hGv_int v).comp_sub_right (r • spacetimeDir v)).norm.const_mul
          (Real.exp (-lam * r))).mono'
          (hm_ry.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            rw [Circle.norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le])
      · refine (hexp_int.mul_const (∫ y : S, ‖G y v‖)).congr (Eventually.of_forall fun r ↦ ?_)
        have htrans : (∫ y : S, ‖G (y - r • spacetimeDir v) v‖) = ∫ y : S, ‖G y v‖ :=
          integral_sub_right_eq_self (fun y ↦ ‖G y v‖) (r • spacetimeDir v)
        have hnorm_eq : (fun y : S ↦ ‖Real.fourierChar (-inner ℝ y ζ) •
            ((Real.exp (-lam * r) : ℂ) * (G (y - r • spacetimeDir v) v : ℂ))‖) =
            fun y ↦ Real.exp (-lam * r) * ‖G (y - r • spacetimeDir v) v‖ := funext fun y ↦ by
          rw [Circle.norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
        dsimp only; rw [hnorm_eq, integral_const_mul, htrans]
    have hstep1 : (∫ y : S, Real.fourierChar (-inner ℝ y ζ) • (W y v : ℂ)) =
        (lam : ℂ) * ∫ y : S, ∫ r in Set.Ioi (0 : ℝ),
          Real.fourierChar (-inner ℝ y ζ) •
            ((Real.exp (-lam * r) : ℂ) * (G (y - r • spacetimeDir v) v : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [W, resolventTransportOp]
      have hr_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-lam * r) * G (y - r • spacetimeDir v) v)
          (Set.Ioi 0) volume :=
        (hexp_int.mul_const Mg).mono'
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
            (hG_meas.comp ((measurable_const.sub (measurable_id.smul measurable_const)).prodMk
              measurable_const))).aestronglyMeasurable
          (Eventually.of_forall fun r ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (hG_bdd _ _) (Real.exp_pos _).le)
      rw [Complex.ofReal_mul]
      change Real.fourierChar (-inner ℝ y ζ) • ((lam : ℂ) *
        Complex.ofRealCLM (∫ r in Set.Ioi (0 : ℝ),
          Real.exp (-lam * r) * G (y - r • spacetimeDir v) v)) = _
      rw [← Complex.ofRealCLM.integral_comp_comm hr_int]
      simp only [Circle.smul_def, smul_eq_mul]
      rw [← mul_assoc, mul_comm _ (lam : ℂ), mul_assoc]
      congr 1; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        simp [Complex.ofRealCLM_apply]
    rw [hstep1, integral_integral_swap hFub_ry]
    have hstep2 : (∫ r in Set.Ioi (0 : ℝ), ∫ y : S,
          Real.fourierChar (-inner ℝ y ζ) •
            ((Real.exp (-lam * r) : ℂ) * (G (y - r • spacetimeDir v) v : ℂ))) =
        (∫ r in Set.Ioi (0 : ℝ), Complex.exp (-(↑lam + ↑(2 * Real.pi * inner ℝ (spacetimeDir v) ζ) *
            Complex.I) * (r : ℂ))) * 𝓕 (fun y : S ↦ (G y v : ℂ)) ζ := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      have hpull_r : (fun y : S ↦ Real.fourierChar (-inner ℝ y ζ) •
          ((Real.exp (-lam * r) : ℂ) * (G (y - r • spacetimeDir v) v : ℂ))) =
          fun y ↦ (Real.exp (-lam * r) : ℂ) *
            (Real.fourierChar (-inner ℝ y ζ) • (G (y - r • spacetimeDir v) v : ℂ)) :=
        funext fun y ↦ by simp [Circle.smul_def]; ring
      rw [hpull_r, integral_const_mul]
      change (Real.exp (-lam * r) : ℂ) * 𝓕 (fun y : S ↦ (G (y - r • spacetimeDir v) v : ℂ)) ζ = _
      rw [fourier_comp_sub_eq (fun y : S ↦ (G y v : ℂ)) (r • spacetimeDir v) ζ, ← mul_assoc]
      congr 1; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      rw [inner_smul_left, conj_trivial]; push_cast; ring
    rw [hstep2, integral_Ioi_cexp_neg_mul hlam, div_eq_mul_inv]; ring
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [hinner v]
  by_cases hv : v ∈ B_v
  · rw [indicator_of_mem hv]
  · rw [indicator_of_notMem hv]
    have hG0 : (fun y : S ↦ (G y v : ℂ)) = 0 := funext fun y ↦ by simp [hG_supp y v (Or.inr hv)]
    rw [hG0, Real.fourier_eq]; simp

/-- Quantitative $L^2$ translation-increment estimate for the velocity-averaged resolvent
$\rho_W(y) = \int \psi(v) (W_\lambda G)(y, v) \, dv$: for every frequency cutoff $M > 0$ and shift
$a \in \mathbb{R}^{d+1}$,
$\int (\rho_W(y + a) - \rho_W(y))^2 \, dy \le ((2\pi\|a\| M)^2 |B_{R_v}| + 4 C_{\mathrm{mult}}
\lambda / M) M_\psi^2 M_g^2 |B_{R_0}| |B_{R_v}|$. -/
theorem velocityAvg_resolvent_L2_trans_le {d : ℕ}
    {lam R0 Rv Mg Mψ C_mult M : ℝ} (hlam : 0 < lam) (hMψ : 0 ≤ Mψ)
    (hC_mult_nn : 0 ≤ C_mult) (hM_pos : 0 < M)
    (hC_mult : ∀ (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)), τ ^ 2 + ‖ξ‖ ^ 2 ≠ 0 →
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv,
          lam ^ 2 / (lam ^ 2 + (2 * Real.pi * (τ + inner ℝ v ξ)) ^ 2)) ≤
        C_mult * (lam / Real.sqrt (τ ^ 2 + ‖ξ‖ ^ 2)))
    {G : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_meas : Measurable (Function.uncurry G)) (hψ_meas : Measurable ψ)
    (hψ_bdd : ∀ v, |ψ v| ≤ Mψ) (hG_bdd : ∀ y v, |G y v| ≤ Mg)
    (hG_supp : ∀ y v, (y ∉ Metric.closedBall 0 R0 ∨ v ∉ Metric.closedBall 0 Rv) → G y v = 0)
    (a : EuclideanSpace ℝ (Fin (d + 1))) :
    let ρW : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
      fun y ↦ ∫ v, ψ v * resolventTransportOp lam G y v
    ∫ y : EuclideanSpace ℝ (Fin (d + 1)), (ρW (y + a) - ρW y) ^ 2 ≤
      ((2 * Real.pi * ‖a‖ * M) ^ 2 *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv) +
        4 * C_mult * (lam / M)) *
      (Mψ ^ 2 * (Mg ^ 2 * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R0) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv))) := by
  intro ρW
  let E := EuclideanSpace ℝ (Fin d)
  let S := EuclideanSpace ℝ (Fin (d + 1))
  let K_S : Set S := Metric.closedBall (0 : S) R0
  let B_v : Set E := Metric.closedBall (0 : E) Rv
  let W := resolventTransportOp lam G
  let m : S → E → ℂ := fun ζ v ↦
    (lam : ℂ) / ((lam : ℂ) + ↑(2 * Real.pi * inner ℝ (spacetimeDir v) ζ) * Complex.I)
  have hm_norm_sq : ∀ ζ v,
      ‖m ζ v‖ ^ 2 = lam ^ 2 / (lam ^ 2 + (2 * Real.pi * inner ℝ (spacetimeDir v) ζ) ^ 2) :=
    fun ζ v ↦ by
      dsimp only [m]
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hlam.le,
        Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
  obtain ⟨hG_int, hG_sq, hG_L2, hW_supp_v, hW_bdd, hGv_int, hGv_sq⟩ :=
    resolvent_compactSupp_bounds hlam hG_meas hG_bdd hG_supp
  obtain ⟨hU_meas, hU_int, _⟩ := resolvent_integrable_and_L1 hlam hG_meas hG_int
  have hW_meas : Measurable (Function.uncurry W) := measurable_const.mul hU_meas
  have hW_int : Integrable (Function.uncurry W) (volume.prod volume) := hU_int.const_mul lam
  have hρW_int : Integrable ρW volume :=
    ((hW_int.norm.const_mul Mψ).mono'
      ((hψ_meas.comp measurable_snd).mul hW_meas).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply, Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hψ_bdd p.2) (abs_nonneg _))).integral_prod_left
  have hρW_bdd : ∀ y, |ρW y| ≤ Mψ * Mg * volume.real B_v := fun y ↦ by
    have hsupp_eq : ρW y = ∫ v in B_v, ψ v * W y v := by
      dsimp only [ρW]
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ B_v
      · rw [indicator_of_mem hv]
      · dsimp only; rw [indicator_of_notMem hv, hW_supp_v y v hv, mul_zero]
    rw [hsupp_eq]
    have hc : IntegrableOn (fun _ : E ↦ Mψ * Mg) B_v volume :=
      integrableOn_const (hs := measure_closedBall_lt_top.ne)
    have h1 : |∫ v in B_v, ψ v * W y v| ≤ ∫ v in B_v, Mψ * Mg := by
      calc |∫ v in B_v, ψ v * W y v|
          = ‖∫ v in B_v, ψ v * W y v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ v in B_v, ‖ψ v * W y v‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ v in B_v, Mψ * Mg :=
            integral_mono (hc.mono' (hψ_meas.aestronglyMeasurable.mul
              (hW_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).norm
              (Eventually.of_forall fun v ↦ by
                rw [norm_norm, Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (hψ_bdd v) (hW_bdd y v) (abs_nonneg _) hMψ)) hc fun v ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hψ_bdd v) (hW_bdd y v) (abs_nonneg _) hMψ
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h1
  have hρW_sq_int : Integrable (fun y : S ↦ (ρW y) ^ 2) volume :=
    (hρW_int.abs.const_mul (Mψ * Mg * volume.real B_v)).mono'
      (hρW_int.aestronglyMeasurable.pow 2) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self]
        exact mul_le_mul_of_nonneg_right (hρW_bdd y) (abs_nonneg _))
  have hρW_memL2 : MemLp (fun y : S ↦ (ρW y : ℂ)) 2 volume :=
    memLp_two_ofReal_of_sq_integrable hρW_int.aestronglyMeasurable hρW_sq_int
  let K_a : ℝ := ((2 * Real.pi * ‖a‖ * M) ^ 2 * volume.real B_v + 4 * C_mult * (lam / M)) * Mψ ^ 2
  have hK_a_nn : 0 ≤ K_a := by positivity
  have hFG_meas : Measurable (fun q : S × E ↦ 𝓕 (fun y : S ↦ (G y q.2 : ℂ)) q.1) := by
    have hm : Measurable (fun r : (S × E) × S ↦
        Real.fourierChar (-inner ℝ r.2 r.1.1) • (G r.2 r.1.2 : ℂ)) :=
      (Continuous.measurable (by fun_prop)).smul
        (Complex.continuous_ofReal.measurable.comp
          (hG_meas.comp (measurable_snd.prodMk measurable_fst.snd)))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hFG_bdd : ∀ ζ v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ≤ Mg * volume.real K_S := fun ζ v ↦ by
    calc ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖
        ≤ ∫ y : S, ‖(G y v : ℂ)‖ := Real.norm_fourier_le_integral_norm _ _
      _ ≤ ∫ y : S, K_S.indicator (fun _ ↦ Mg) y := by
          refine integral_mono (Complex.ofRealCLM.integrable_comp (hGv_int v)).norm
            ((integrableOn_const (C := Mg)
              (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall)
            fun y ↦ ?_
          by_cases hy : y ∈ K_S
          · rw [indicator_of_mem hy, Complex.norm_real, Real.norm_eq_abs]; exact hG_bdd _ _
          · rw [indicator_of_notMem hy, Complex.norm_real, hG_supp y v (Or.inl hy), norm_zero]
      _ = Mg * volume.real K_S := by
          rw [integral_indicator measurableSet_closedBall, integral_const, smul_eq_mul,
            Measure.real, Measure.restrict_apply_univ, mul_comm]; rfl
  have hFG_sq_int : ∀ ζ : S,
      IntegrableOn (fun v : E ↦ ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2) B_v volume := fun ζ ↦
    (integrableOn_const (C := (Mg * volume.real K_S) ^ 2)
      (hs := measure_closedBall_lt_top.ne)).mono'
      ((hFG_meas.comp (measurable_const.prodMk measurable_id)).norm.pow_const
        2).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFG_bdd ζ v) 2)
  have hpt_F : ∀ ζ : S,
      ‖𝓕 (fun y : S ↦ ((ρW (y + a) - ρW y : ℝ) : ℂ)) ζ‖ ^ 2 ≤
        K_a * ∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2 := fun ζ ↦ by
    have hFdiff : 𝓕 (fun y : S ↦ ((ρW (y + a) - ρW y : ℝ) : ℂ)) ζ =
        (Complex.exp (↑(2 * Real.pi * inner ℝ a ζ) * Complex.I) - 1) *
          𝓕 (fun y : S ↦ (ρW y : ℂ)) ζ := by
      have hsub : (fun y : S ↦ ((ρW (y + a) - ρW y : ℝ) : ℂ)) =
          fun y ↦ (ρW (y + a) : ℂ) - (ρW y : ℂ) := by funext y; simp
      rw [hsub, Real.fourier_eq]
      have hi1 : Integrable (fun y : S ↦
          Real.fourierChar (-inner ℝ y ζ) • (ρW (y + a) : ℂ)) volume :=
        (hρW_int.comp_add_right a).norm.mono'
          ((Continuous.aestronglyMeasurable (by fun_prop)).smul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable
              (hρW_int.comp_add_right a).aestronglyMeasurable))
          (Eventually.of_forall fun y ↦ by rw [Circle.norm_smul, Complex.norm_real])
      have hi2 : Integrable (fun y : S ↦
          Real.fourierChar (-inner ℝ y ζ) • (ρW y : ℂ)) volume :=
        hρW_int.norm.mono'
          ((Continuous.aestronglyMeasurable (by fun_prop)).smul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hρW_int.aestronglyMeasurable))
          (Eventually.of_forall fun y ↦ by rw [Circle.norm_smul, Complex.norm_real])
      simp_rw [smul_sub]
      rw [integral_sub hi1 hi2]
      have htr : (∫ y : S, Real.fourierChar (-inner ℝ y ζ) • (ρW (y + a) : ℂ)) =
          Complex.exp (↑(2 * Real.pi * inner ℝ a ζ) * Complex.I) *
            𝓕 (fun y : S ↦ (ρW y : ℂ)) ζ := by
        have h1 := fourier_comp_sub_eq (fun y : S ↦ (ρW y : ℂ)) (-a) ζ
        simp only [sub_neg_eq_add, inner_neg_left, mul_neg, neg_mul, neg_neg] at h1
        exact h1
      rw [htr, sub_mul, one_mul]; rfl
    rw [hFdiff, norm_mul, mul_pow,
      fourier_velocityAvg_resolvent hlam hMψ hG_meas hψ_meas hψ_bdd hG_bdd hG_supp ζ]
    have hm_cont : Continuous (fun v : E ↦ m ζ v) := by
      have hden : ∀ v : E,
          (lam : ℂ) + ↑(2 * Real.pi * inner ℝ (spacetimeDir v) ζ) * Complex.I ≠ 0 := by
        intro v h0; have hre := congr_arg Complex.re h0; simp at hre; linarith
      exact continuous_const.div (continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.mul
          ((continuous_spacetimeDir d).inner continuous_const))).mul continuous_const)) hden
    have ha_sq : IntegrableOn (fun v : E ↦ ‖m ζ v‖ ^ 2) B_v volume :=
      (hm_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 Rv)
    have hab : IntegrableOn (fun v : E ↦ ‖m ζ v‖ * ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖) B_v volume :=
      (integrableOn_const (C := 1 * (Mg * volume.real K_S))
        (hs := measure_closedBall_lt_top.ne)).mono'
        (hm_cont.norm.aestronglyMeasurable.mul
          (hFG_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable)
        (Eventually.of_forall fun v ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          have hm1 : ‖m ζ v‖ ≤ 1 := by
            have hsq : ‖m ζ v‖ ^ 2 ≤ 1 ^ 2 := by
              rw [hm_norm_sq, one_pow, div_le_one (by positivity)]
              linarith [sq_nonneg (2 * Real.pi * inner ℝ (spacetimeDir v) ζ)]
            nlinarith [norm_nonneg (m ζ v)]
          exact mul_le_mul hm1 (hFG_bdd ζ v) (norm_nonneg _) zero_le_one)
    have hCS : ‖∫ v in B_v, (ψ v : ℂ) * m ζ v * 𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2 ≤
        Mψ ^ 2 * (∫ v in B_v, ‖m ζ v‖ ^ 2) *
          (∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2) := by
      have hnorm_le : ‖∫ v in B_v, (ψ v : ℂ) * m ζ v * 𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ≤
          Mψ * ∫ v in B_v, ‖m ζ v‖ * ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ := by
        have hpt : ∀ v : E, ‖(ψ v : ℂ) * m ζ v * 𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ≤
            Mψ * (‖m ζ v‖ * ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖) := fun v ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hψ_bdd v) (by positivity)
        have hm_int : IntegrableOn (fun v : E ↦
            ‖(ψ v : ℂ) * m ζ v * 𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖) B_v volume :=
          (hab.const_mul Mψ).mono'
            ((((Complex.continuous_ofReal.measurable.comp hψ_meas).aestronglyMeasurable.mul
              hm_cont.aestronglyMeasurable).mul
              (hFG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).norm)
            (Eventually.of_forall fun v ↦ by rw [norm_norm]; exact hpt v)
        rw [← integral_const_mul]
        exact (norm_integral_le_integral_norm _).trans (integral_mono hm_int (hab.const_mul Mψ) hpt)
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      rw [mul_pow] at hsq1
      calc ‖∫ v in B_v, (ψ v : ℂ) * m ζ v * 𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2
          ≤ Mψ ^ 2 * (∫ v in B_v, ‖m ζ v‖ * ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖) ^ 2 := hsq1
        _ ≤ Mψ ^ 2 * ((∫ v in B_v, ‖m ζ v‖ ^ 2) *
              (∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (sq_integral_mul_le ha_sq (hFG_sq_int ζ) hab) (sq_nonneg _)
        _ = Mψ ^ 2 * (∫ v in B_v, ‖m ζ v‖ ^ 2) *
              (∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2) := by ring
    have hfac : ‖Complex.exp (↑(2 * Real.pi * inner ℝ a ζ) * Complex.I) - 1‖ ^ 2 *
        (∫ v in B_v, ‖m ζ v‖ ^ 2) ≤
        (2 * Real.pi * ‖a‖ * M) ^ 2 * volume.real B_v + 4 * C_mult * (lam / M) := by
      have hexp_le := norm_cexp_two_pi_I_sub_one_le (inner ℝ a ζ)
      by_cases hζM : ‖ζ‖ ≤ M
      · have h1 : ‖Complex.exp (↑(2 * Real.pi * inner ℝ a ζ) * Complex.I) - 1‖ ≤
            2 * Real.pi * ‖a‖ * M := by
          calc ‖Complex.exp (↑(2 * Real.pi * inner ℝ a ζ) * Complex.I) - 1‖
              ≤ 2 * Real.pi * |inner ℝ a ζ| := hexp_le.trans (min_le_right _ _)
            _ ≤ 2 * Real.pi * (‖a‖ * ‖ζ‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a ζ) (by positivity)
            _ ≤ 2 * Real.pi * (‖a‖ * M) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hζM (norm_nonneg a)) (by positivity)
            _ = 2 * Real.pi * ‖a‖ * M := by ring
        have h2 : ∫ v in B_v, ‖m ζ v‖ ^ 2 ≤ volume.real B_v := by
          have hle := setIntegral_mono_on ha_sq
            (integrableOn_const (C := (1 : ℝ)) (hs := measure_closedBall_lt_top.ne))
            measurableSet_closedBall fun v _ ↦ by
              rw [hm_norm_sq, div_le_one (by positivity)]
              linarith [sq_nonneg (2 * Real.pi * inner ℝ (spacetimeDir v) ζ)]
          simpa [smul_eq_mul] using hle
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hmul := mul_le_mul hsq1 h2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        linarith [show 0 ≤ 4 * C_mult * (lam / M) by positivity]
      · push Not at hζM
        have h1 : ‖Complex.exp (↑(2 * Real.pi * inner ℝ a ζ) * Complex.I) - 1‖ ^ 2 ≤ 4 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (hexp_le.trans (min_le_left _ _)) 2
          linarith
        have hζ_eq : ((spacetimeEquiv d).symm ζ).1 ^ 2 + ‖((spacetimeEquiv d).symm ζ).2‖ ^ 2 =
            ‖ζ‖ ^ 2 := by
          simpa using (norm_sq_spacetimeEquiv d ((spacetimeEquiv d).symm ζ)).symm
        have hζ_ne : ((spacetimeEquiv d).symm ζ).1 ^ 2 +
            ‖((spacetimeEquiv d).symm ζ).2‖ ^ 2 ≠ 0 := by
          rw [hζ_eq]; exact pow_ne_zero 2 (hM_pos.trans hζM).ne'
        have h2 : ∫ v in B_v, ‖m ζ v‖ ^ 2 ≤ C_mult * (lam / M) := by
          have hrew : ∀ v : E, ‖m ζ v‖ ^ 2 =
              lam ^ 2 / (lam ^ 2 + (2 * Real.pi *
                (((spacetimeEquiv d).symm ζ).1 + inner ℝ v ((spacetimeEquiv d).symm ζ).2)) ^ 2) :=
            fun v ↦ by
              rw [hm_norm_sq]
              have hin : inner ℝ (spacetimeDir v) ζ =
                  ((spacetimeEquiv d).symm ζ).1 + inner ℝ v ((spacetimeEquiv d).symm ζ).2 := by
                have h := inner_spacetimeEquiv d (1, v) ((spacetimeEquiv d).symm ζ)
                simpa [spacetimeDir] using h
              rw [hin]
          simp_rw [hrew]
          have hcm := hC_mult ((spacetimeEquiv d).symm ζ).1 ((spacetimeEquiv d).symm ζ).2 hζ_ne
          rw [hζ_eq, Real.sqrt_sq (norm_nonneg ζ)] at hcm
          exact hcm.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hlam.le hM_pos hζM.le) hC_mult_nn)
        have hmul := mul_le_mul h1 h2 (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)
        linarith [show 0 ≤ (2 * Real.pi * ‖a‖ * M) ^ 2 * volume.real B_v by positivity]
    calc ‖Complex.exp (↑(2 * Real.pi * inner ℝ a ζ) * Complex.I) - 1‖ ^ 2 *
          ‖∫ v in B_v, (ψ v : ℂ) * m ζ v * 𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2
        ≤ ‖Complex.exp (↑(2 * Real.pi * inner ℝ a ζ) * Complex.I) - 1‖ ^ 2 *
            (Mψ ^ 2 * (∫ v in B_v, ‖m ζ v‖ ^ 2) *
              (∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = (‖Complex.exp (↑(2 * Real.pi * inner ℝ a ζ) * Complex.I) - 1‖ ^ 2 *
            (∫ v in B_v, ‖m ζ v‖ ^ 2)) *
            (Mψ ^ 2 * ∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2) := by ring
      _ ≤ ((2 * Real.pi * ‖a‖ * M) ^ 2 * volume.real B_v + 4 * C_mult * (lam / M)) *
            (Mψ ^ 2 * ∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = K_a * ∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2 := by dsimp only [K_a]; ring
  have hdiff_int1 : Integrable (fun y : S ↦ ((ρW (y + a) - ρW y : ℝ) : ℂ)) volume :=
    ((Complex.ofRealCLM.integrable_comp (hρW_int.comp_add_right a)).sub
      (Complex.ofRealCLM.integrable_comp hρW_int)).congr (Eventually.of_forall fun _ ↦ by simp)
  have hdiff_L2 : MemLp (fun y : S ↦ ((ρW (y + a) - ρW y : ℝ) : ℂ)) 2 volume := by
    have htr : MemLp (fun y : S ↦ (ρW (y + a) : ℂ)) 2 volume :=
      hρW_memL2.comp_measurePreserving (measurePreserving_add_right volume a)
    exact (htr.sub hρW_memL2).ae_eq (Eventually.of_forall fun _ ↦ by simp)
  have hdiff_sq_int : Integrable (fun y : S ↦ (ρW (y + a) - ρW y) ^ 2) volume :=
    (((hρW_sq_int.comp_add_right a).add hρW_sq_int).const_mul 2).mono'
      (((hρW_int.comp_add_right a).sub hρW_int).aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun y ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (ρW (y + a) + ρW y)])
  have hlint_eq := lintegral_enorm_sq_fourier_eq hdiff_int1 hdiff_L2
  have hlhs_lint : (∫⁻ y : S, ENNReal.ofReal (‖((ρW (y + a) - ρW y : ℝ) : ℂ)‖ ^ 2)) =
      ENNReal.ofReal (∫ y : S, (ρW (y + a) - ρW y) ^ 2) := by
    refine (lintegral_congr fun y ↦ ?_).trans
      (ofReal_integral_eq_lintegral_ofReal hdiff_sq_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hTon : (∫⁻ ζ : S, ENNReal.ofReal (∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2)) ≤
      ENNReal.ofReal (Mg ^ 2 * volume.real K_S * volume.real B_v) := by
    have hstep1 : ∀ ζ : S,
        ENNReal.ofReal (∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2) =
          ∫⁻ v in B_v, ENNReal.ofReal (‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2) := fun ζ ↦
      ofReal_integral_eq_lintegral_ofReal (hFG_sq_int ζ) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    simp_rw [hstep1]
    have hm_FG : AEMeasurable (Function.uncurry fun (ζ : S) (v : E) ↦
        ENNReal.ofReal (‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2))
        (volume.prod (volume.restrict B_v)) :=
      (ENNReal.continuous_ofReal.measurable.comp (hFG_meas.norm.pow_const 2)).aemeasurable
    rw [lintegral_lintegral_swap hm_FG]
    have hPl_v : ∀ v : E,
        (∫⁻ ζ : S, ENNReal.ofReal (‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2)) =
          ∫⁻ y : S, ENNReal.ofReal ((G y v) ^ 2) := fun v ↦ by
      have hGv_c : Integrable (fun y : S ↦ (G y v : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp (hGv_int v)
      rw [lintegral_enorm_sq_fourier_eq hGv_c
        (memLp_two_ofReal_of_sq_integrable (hGv_int v).aestronglyMeasurable (hGv_sq v))]
      exact lintegral_congr fun y ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hPl_v]
    calc (∫⁻ v in B_v, ∫⁻ y : S, ENNReal.ofReal ((G y v) ^ 2))
        ≤ ∫⁻ v : E, ∫⁻ y : S, ENNReal.ofReal ((G y v) ^ 2) := setLIntegral_le_lintegral B_v _
      _ = ∫⁻ y : S, ∫⁻ v : E, ENNReal.ofReal ((G y v) ^ 2) :=
          lintegral_lintegral_swap ((ENNReal.continuous_ofReal.measurable.comp
            ((hG_meas.comp measurable_swap).pow_const 2)).aemeasurable :
            AEMeasurable (Function.uncurry fun (v : E) (y : S) ↦ ENNReal.ofReal ((G y v) ^ 2)) _)
      _ = ∫⁻ p : S × E, ENNReal.ofReal ((G p.1 p.2) ^ 2) ∂(volume.prod volume) :=
          (lintegral_prod _ ((ENNReal.continuous_ofReal.measurable.comp
            (hG_meas.pow_const 2)).aemeasurable)).symm
      _ = ENNReal.ofReal (∫ p : S × E, (G p.1 p.2) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hG_sq (.of_forall fun _ ↦ sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (Mg ^ 2 * volume.real K_S * volume.real B_v) :=
          ENNReal.ofReal_le_ofReal hG_L2
  have hlint_bound : ENNReal.ofReal (∫ y : S, (ρW (y + a) - ρW y) ^ 2) ≤
      ENNReal.ofReal (K_a * (Mg ^ 2 * volume.real K_S * volume.real B_v)) := by
    rw [← hlhs_lint, ← hlint_eq]
    calc (∫⁻ ζ : S, ENNReal.ofReal (‖𝓕 (fun y : S ↦ ((ρW (y + a) - ρW y : ℝ) : ℂ)) ζ‖ ^ 2))
        ≤ ∫⁻ ζ : S, ENNReal.ofReal (K_a * ∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2) :=
          lintegral_mono fun ζ ↦ ENNReal.ofReal_le_ofReal (hpt_F ζ)
      _ = ENNReal.ofReal K_a *
            ∫⁻ ζ : S, ENNReal.ofReal (∫ v in B_v, ‖𝓕 (fun y : S ↦ (G y v : ℂ)) ζ‖ ^ 2) := by
          simp_rw [ENNReal.ofReal_mul hK_a_nn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal K_a * ENNReal.ofReal (Mg ^ 2 * volume.real K_S * volume.real B_v) := by
          gcongr
      _ = ENNReal.ofReal (K_a * (Mg ^ 2 * volume.real K_S * volume.real B_v)) :=
          (ENNReal.ofReal_mul hK_a_nn).symm
  simpa only [K_a, mul_assoc] using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_bound

end ResolventOperators

end MeasureTheory
