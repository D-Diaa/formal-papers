module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Odd-Order Polyharmonic Regularity and Homothetic Scale Invariance

This module establishes global $C^{k-1}$ smoothness and $C^k$ sharpness for odd-order polyharmonic
spline kernels and interpolants, together with nodal saddle-point coefficients (`phsNodalCoeffs`),
nodal polyharmonic spline interpolants (`phsNodalInterpolant`), and exact homothetic scale
invariance under nondegenerate affine dilations $z \mapsto x_c + h \cdot z$ ($h \ne 0$).

## Main declarations

* `RadialBasis.contDiff_polyharmonicKernel_of_odd`,
  `RadialBasis.contDiff_signedPolyharmonicKernel_of_odd`,
  `RadialBasis.contDiff_polyharmonicInterpolant_of_odd`,
  `RadialBasis.not_contDiff_polyharmonicKernel_of_odd`.
* `RadialBasis.phsNodalCoeffs`, `RadialBasis.phsNodalInterpolant`,
  `RadialBasis.polyharmonicInterpolant_eq_phsNodalInterpolant`,
  `RadialBasis.phsNodalInterpolant_node`.
* `RadialBasis.isUnit_phsSaddleMatrix_homothety_iff`,
  `RadialBasis.phsNodalInterpolant_homothety`,
  `RadialBasis.polyharmonicInterpolant_homothety`.
-/

public section

open Set Filter Function
open scoped InnerProductSpace Topology Matrix

namespace RadialBasis

/-! ### 1. Global $C^{k-1}$ Regularity and Sharpness of Odd-Order Polyharmonic Splines -/

section OddRegularity

universe u

private noncomputable def zpowMultilinear {E G : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (a : ℤ) {r : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) G) (x : E) : G := (‖x‖ ^ a) • M (fun _ ↦ x)

private lemma odd_int_ne_zero {a : ℤ} (ha : Odd a) : a ≠ 0 := by
  rintro rfl; obtain ⟨q, _⟩ := ha; omega

private lemma zpowMultilinear_zero {E G : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {a : ℤ} (ha : Odd a) {r : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) G) : zpowMultilinear a M 0 = 0 := by
  simp [zpowMultilinear, zero_zpow a (odd_int_ne_zero ha)]

private lemma norm_zpowMultilinear_le {E G : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {a : ℤ} (ha : Odd a) {r : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) G) (har : 1 ≤ a + (r : ℤ)) (x : E) :
    ‖zpowMultilinear a M x‖ ≤ ‖M‖ * ‖x‖ ^ (a + (r : ℤ)).toNat := by
  set p : ℕ := (a + (r : ℤ)).toNat
  have hp_cast : (p : ℤ) = a + (r : ℤ) := Int.toNat_of_nonneg (by omega)
  by_cases hx : x = 0
  · subst hx; rw [zpowMultilinear_zero ha, norm_zero, norm_zero, zero_pow (by omega), mul_zero]
  · have hnx : (‖x‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hx
    have hza : 0 ≤ (‖x‖ : ℝ) ^ a := zpow_nonneg (norm_nonneg x) a
    calc
      ‖zpowMultilinear a M x‖ = (‖x‖ : ℝ) ^ a * ‖M (fun _ ↦ x)‖ := by
          rw [zpowMultilinear, norm_smul, Real.norm_of_nonneg hza]
      _ ≤ (‖x‖ : ℝ) ^ a * (‖M‖ * ∏ _ : Fin r, ‖x‖) :=
          mul_le_mul_of_nonneg_left (M.le_opNorm (fun _ ↦ x)) hza
      _ = ‖M‖ * ((‖x‖ : ℝ) ^ a * (‖x‖ : ℝ) ^ (r : ℤ)) := by
          rw [Finset.prod_const, Finset.card_fin, ← zpow_natCast]; ring
      _ = ‖M‖ * ‖x‖ ^ p := by rw [← zpow_add₀ hnx, ← hp_cast, zpow_natCast]

private lemma hasFDerivAt_norm_zpow {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) (a : ℤ) :
    HasFDerivAt (fun y : E ↦ (‖y‖ : ℝ) ^ a) (((a : ℝ) * ‖x‖ ^ (a - 2)) • innerSL ℝ x) x := by
  have hnx : (‖x‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt : HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h1 := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnx)).comp_hasFDerivAt x hsq
    change HasFDerivAt (fun y : E ↦ √(‖y‖ ^ 2)) _ x at h1
    rw [show (fun y : E ↦ √(‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg x), smul_smul] at h1
    exact h1.congr_fderiv (by congr 1; field_simp [hnx])
  have hz := (hasDerivAt_zpow a ‖x‖ (Or.inl hnx)).comp_hasFDerivAt x hsqrt
  change HasFDerivAt (fun y : E ↦ (‖y‖ : ℝ) ^ a) _ x at hz
  rw [smul_smul] at hz; refine hz.congr_fderiv ?_
  congr 1; rw [mul_assoc, ← zpow_neg_one, ← zpow_add₀ hnx]; congr 1; congr 1; omega

private lemma hasFDerivAt_zpowMultilinear_zero {E G : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {a : ℤ} (ha : Odd a) {r : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) G) (har : 2 ≤ a + (r : ℤ)) :
    HasFDerivAt (zpowMultilinear a M) (0 : E →L[ℝ] G) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]; set p : ℕ := (a + (r : ℤ)).toNat
  have htend : Tendsto (fun v : E ↦ ‖M‖ * ‖v‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
    rw [show (0 : ℝ) = ‖M‖ * (0 : ℝ) ^ (p - 1) by rw [zero_pow (by omega), mul_zero]]
    exact tendsto_const_nhds.mul ((continuous_norm.tendsto' 0 0 norm_zero).pow (p - 1))
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [htend.eventually (gt_mem_nhds hc)] with v hv
  simp only [zero_add, zpowMultilinear_zero ha, sub_zero, zero_apply]
  calc
    ‖zpowMultilinear a M v‖ ≤ ‖M‖ * ‖v‖ ^ p := norm_zpowMultilinear_le ha M (by omega) v
    _ = (‖M‖ * ‖v‖ ^ (p - 1)) * ‖v‖ := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
        ring
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hv.le (norm_nonneg v)

private noncomputable def innerLiftMultilinear {E G : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (a : ℤ) {r : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) G) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) ↦ E) (E →L[ℝ] G) :=
  MultilinearMap.mkContinuous
    { toFun := fun u ↦ (((a : ℝ) • innerSL ℝ (u 0)).smulRight (M (Fin.tail u)))
      map_update_add' := fun u i x y ↦ Fin.cases
        (by
          have ht : ∀ z, Fin.tail (update u 0 z) = Fin.tail u := fun z ↦ by ext j; simp [Fin.tail]
          rw [ht, ht, ht, update_self, update_self, update_self]; ext v; simp [add_smul])
        (fun k ↦ by
          have h0 : ∀ z, update u k.succ z 0 = u 0 := fun z ↦
            update_of_ne (Fin.succ_ne_zero k).symm z u
          have ht : ∀ z, Fin.tail (update u k.succ z) = update (Fin.tail u) k z := fun z ↦ by
            ext j; simp [Fin.tail, update_apply]
          rw [h0, h0, h0, ht, ht, ht, M.map_update_add]; ext v; simp [smul_add]) i
      map_update_smul' := fun u i c x ↦ Fin.cases
        (by
          have ht : ∀ z, Fin.tail (update u 0 z) = Fin.tail u := fun z ↦ by ext j; simp [Fin.tail]
          rw [ht, ht, update_self, update_self]; ext v; simp [mul_left_comm, mul_smul])
        (fun k ↦ by
          have h0 : ∀ z, update u k.succ z 0 = u 0 := fun z ↦
            update_of_ne (Fin.succ_ne_zero k).symm z u
          have ht : ∀ z, Fin.tail (update u k.succ z) = update (Fin.tail u) k z := fun z ↦ by
            ext j; simp [Fin.tail, update_apply]
          rw [h0, h0, ht, ht, M.map_update_smul]; ext v
          simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
            smul_eq_mul, RingHom.id_apply]; rw [smul_comm]) i }
    (|(a : ℝ)| * ‖M‖)
    fun u ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simp only [MultilinearMap.coe_mk, ContinuousLinearMap.smulRight_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul]
      calc
        ‖((a : ℝ) * ⟪u 0, v⟫_ℝ) • M (Fin.tail u)‖
            = |(a : ℝ)| * |⟪u 0, v⟫_ℝ| * ‖M (Fin.tail u)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul]
        _ ≤ |(a : ℝ)| * (‖u 0‖ * ‖v‖) * (‖M‖ * ∏ k : Fin r, ‖Fin.tail u k‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))
              (M.le_opNorm _) (norm_nonneg _) (by positivity)
        _ = |(a : ℝ)| * ‖M‖ * (‖u 0‖ * ∏ k : Fin r, ‖u k.succ‖) * ‖v‖ := by
            simp only [Fin.tail]; ring
        _ = |(a : ℝ)| * ‖M‖ * (∏ i : Fin (r + 1), ‖u i‖) * ‖v‖ := by
            rw [Fin.prod_univ_succ (fun i : Fin (r + 1) ↦ ‖u i‖)]

private lemma innerLiftMultilinear_apply {E G : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (a : ℤ) {r : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) G) (u : Fin (r + 1) → E) (v : E) :
    innerLiftMultilinear a M u v = ((a : ℝ) * ⟪u 0, v⟫_ℝ) • M (Fin.tail u) := rfl

private lemma contDiff_zpowMultilinear {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ∀ (n : ℕ) {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {a : ℤ}, Odd a → ∀ {r : ℕ}
      (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) G), (n : ℤ) + 1 ≤ a + (r : ℤ) →
      ContDiff ℝ (n : ℕ) (zpowMultilinear a M)
  | 0, G, _, _, a, ha, r, M, har => by
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, zpowMultilinear_zero ha, tendsto_zero_iff_norm_tendsto_zero]
      set p : ℕ := (a + (r : ℤ)).toNat
      have htend : Tendsto (fun y : E ↦ ‖M‖ * ‖y‖ ^ p) (𝓝 0) (𝓝 0) := by
        rw [show (0 : ℝ) = ‖M‖ * (0 : ℝ) ^ p by rw [zero_pow (by omega), mul_zero]]
        exact tendsto_const_nhds.mul ((continuous_norm.tendsto' 0 0 norm_zero).pow p)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (norm_zpowMultilinear_le ha M (by omega)) htend
    · exact (continuous_norm.continuousAt.zpow₀ a (Or.inl (norm_ne_zero_iff.mpr hx))).smul
        (M.cont.comp (continuous_pi fun _ ↦ continuous_id)).continuousAt
  | n + 1, G, _, _, a, ha, r, M, har => by
    let Mtilde := innerLiftMultilinear a M
    let diag : E →L[ℝ] (Fin r → E) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ E
    have hhas_ne : ∀ {x : E}, x ≠ 0 → HasFDerivAt (zpowMultilinear a M)
        ((‖x‖ ^ a) • ((M.linearDeriv (fun _ ↦ x)).comp diag) +
          zpowMultilinear (a - 2) Mtilde x) x := fun {x} hx ↦ by
      refine ((hasFDerivAt_norm_zpow hx a).smul
        ((M.hasFDerivAt (diag x)).comp x diag.hasFDerivAt)).congr_fderiv ?_
      ext v
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
        zpowMultilinear, Mtilde, innerLiftMultilinear_apply, smul_eq_mul, smul_smul]
      rw [show (Fin.tail fun _ : Fin (r + 1) ↦ x) = fun _ : Fin r ↦ x from rfl]
      congr 1; congr 1; ring
    have ha2 : Odd (a - 2) := by obtain ⟨q, rfl⟩ := ha; exact ⟨q - 1, by ring⟩
    cases r with
    | zero =>
      have hfderiv_all : ∀ x : E,
          HasFDerivAt (zpowMultilinear a M) (zpowMultilinear (a - 2) Mtilde x) x := fun x ↦ by
        by_cases hx : x = 0
        · subst hx; rw [zpowMultilinear_zero ha2]
          exact hasFDerivAt_zpowMultilinear_zero ha M (by omega)
        · refine (hhas_ne hx).congr_fderiv ?_
          ext v; simp [ContinuousMultilinearMap.linearDeriv_apply]
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (hfderiv_all x).differentiableAt, by simp, ?_⟩
      rw [show fderiv ℝ (zpowMultilinear a M) = zpowMultilinear (a - 2) Mtilde from
        funext fun x ↦ (hfderiv_all x).fderiv]
      exact contDiff_zpowMultilinear n ha2 Mtilde (by omega)
    | succ m =>
      let Mi : Fin (m + 1) → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) (E →L[ℝ] G) :=
        fun i ↦ (M.domDomCongr (Equiv.swap i (Fin.last m))).curryRight
      have hMi : ∀ (i : Fin (m + 1)) (x v : E),
          Mi i (fun _ ↦ x) v = M (Function.update (fun _ ↦ x) i v) := fun i x v ↦ by
        simp only [Mi, ContinuousMultilinearMap.curryRight_apply,
          ContinuousMultilinearMap.domDomCongr_apply]
        congr 1; ext j
        by_cases hji : j = i
        · subst hji; simp
        · have hne_last : Equiv.swap i (Fin.last m) j ≠ Fin.last m := fun heq ↦
            hji (by simpa using congrArg (Equiv.swap i (Fin.last m)) heq)
          obtain ⟨k, hk⟩ := Fin.eq_castSucc_of_ne_last hne_last
          rw [← hk, Fin.snoc_castSucc, Function.update_of_ne hji]
      let df : E → (E →L[ℝ] G) := fun x ↦
        (∑ i : Fin (m + 1), zpowMultilinear a (Mi i) x) + zpowMultilinear (a - 2) Mtilde x
      have hfderiv_all : ∀ x : E, HasFDerivAt (zpowMultilinear a M) (df x) x := fun x ↦ by
        by_cases hx : x = 0
        · subst hx
          rw [show df 0 = 0 by simp [df, zpowMultilinear_zero ha, zpowMultilinear_zero ha2]]
          exact hasFDerivAt_zpowMultilinear_zero ha M (by omega)
        · refine (hhas_ne hx).congr_fderiv ?_; ext v
          simp only [df, add_apply, sum_apply, zpowMultilinear, smul_apply, hMi,
            ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply, diag,
            ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply, Finset.smul_sum]
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (hfderiv_all x).differentiableAt, by simp, ?_⟩
      rw [show fderiv ℝ (zpowMultilinear a M) = df from funext fun x ↦ (hfderiv_all x).fderiv]
      exact (ContDiff.sum fun i _ ↦ contDiff_zpowMultilinear n ha (Mi i) (by omega)).add
        (contDiff_zpowMultilinear n ha2 Mtilde (by omega))

/-- **Global $C^{k-1}$ regularity of odd-order polyharmonic kernels**: on any real inner product
space `E`, if `k` is odd, then `x ↦ polyharmonicKernel k x y` is globally $C^{k-1}$-smooth on `E`.
-/
theorem contDiff_polyharmonicKernel_of_odd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : Odd k) (y : E) :
    ContDiff ℝ (k - 1 : ℕ) (fun x : E ↦ polyharmonicKernel k x y) := by
  have hk_pos : 1 ≤ k := Odd.pos hk
  have ha : Odd (k : ℤ) := by obtain ⟨q, rfl⟩ := hk; exact ⟨q, by push_cast; ring⟩
  let M₀ : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) (E × ℝ) :=
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ E) ((0 : E), (1 : ℝ))
  have hnorm : ContDiff ℝ (k - 1 : ℕ) (fun z : E ↦ (‖z‖ : ℝ) ^ k) := by
    convert (ContinuousLinearMap.snd ℝ E ℝ).contDiff.comp
      (contDiff_zpowMultilinear (k - 1) ha M₀ (by omega)) using 1
    ext z; simp [zpowMultilinear, M₀]
  convert hnorm.comp (contDiff_id.sub (contDiff_const (c := y))) using 1
  ext x; dsimp only [Function.comp_apply, id_eq]
  rw [polyharmonicKernel_def, polyharmonicProfile_of_odd hk]

/-- Global $C^{k-1}$ regularity of `x ↦ signedPolyharmonicKernel k x y` on any real inner product
space when `k` is odd. -/
theorem contDiff_signedPolyharmonicKernel_of_odd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : Odd k) (y : E) :
    ContDiff ℝ (k - 1 : ℕ) (fun x : E ↦ signedPolyharmonicKernel k x y) :=
  contDiff_const.mul (contDiff_polyharmonicKernel_of_odd hk y)

/-- **Global $C^{k-1}$ regularity of odd-order polyharmonic spline interpolants**: for every odd
order `k`, polynomial degree `deg`, finite node family `x`, and data function `f`,
`polyharmonicInterpolant d k deg x f` is globally $C^{k-1}$-smooth on `EuclideanSpace ℝ (Fin d)`.
-/
theorem contDiff_polyharmonicInterpolant_of_odd {d k deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hk : Odd k) (x : ι → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContDiff ℝ (k - 1 : ℕ) (polyharmonicInterpolant d k deg x f) := by
  rw [show polyharmonicInterpolant d k deg x f = _ from
    funext (polyharmonicInterpolant_def d k deg x f)]
  exact (ContDiff.sum fun i _ ↦
      contDiff_const.mul (contDiff_polyharmonicKernel_of_odd hk (x i))).add
    (ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_euclideanMonomial d α.1 _))

/-- **Sharpness of odd-order polyharmonic kernel regularity**: when `0 < d` and `k` is odd,
`x ↦ polyharmonicKernel k x y` is not $C^k$-smooth on `EuclideanSpace ℝ (Fin d)`. -/
theorem not_contDiff_polyharmonicKernel_of_odd {d k : ℕ} (hd : 0 < d) (hk : Odd k)
    (y : EuclideanSpace ℝ (Fin d)) :
    ¬ ContDiff ℝ (k : ℕ) (fun x : EuclideanSpace ℝ (Fin d) ↦ polyharmonicKernel k x y) := by
  intro hcont
  obtain ⟨q, rfl⟩ := hk
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hg : ContDiff ℝ ((2 * q : WithTop ℕ∞) + 1) (fun t : ℝ ↦ |t| ^ (2 * q + 1)) := by
    have hg₀ : ContDiff ℝ (2 * q + 1 : ℕ) (fun t : ℝ ↦ |t| ^ (2 * q + 1)) := by
      convert hcont.comp (contDiff_const.add (contDiff_id.smul contDiff_const) :
        ContDiff ℝ (2 * q + 1 : ℕ) fun t : ℝ ↦ y + t • e₀) using 1
      ext t; simp [e₀, polyharmonicKernel_def, polyharmonicProfile_of_odd ⟨q, rfl⟩, norm_smul]
    simpa [Nat.cast_add, Nat.cast_one] using hg₀
  let G := iteratedDeriv (2 * q) (fun t : ℝ ↦ |t| ^ (2 * q + 1))
  have hdiff : Differentiable ℝ G := hg.differentiable_iteratedDeriv' (2 * q)
  have hdesc : (2 * q + 1).descFactorial (2 * q) = (2 * q + 1).factorial := by
    simpa using Nat.descFactorial_eq_div (n := 2 * q + 1) (k := 2 * q) (by omega)
  have hpos : ∀ {t : ℝ}, 0 < t → G t = ((2 * q + 1).factorial : ℝ) * |t| := by
    have heq : EqOn (fun t : ℝ ↦ |t| ^ (2 * q + 1)) (fun t : ℝ ↦ t ^ (2 * q + 1)) (Ioi 0) :=
      fun t ht ↦ by dsimp only; rw [abs_of_pos ht]
    intro t ht; change iteratedDeriv (2 * q) _ t = _
    rw [heq.iteratedDeriv_of_isOpen isOpen_Ioi (2 * q) ht, iteratedDeriv_pow, abs_of_pos ht,
      hdesc, show 2 * q + 1 - 2 * q = 1 by omega, pow_one]
  have hneg : ∀ {t : ℝ}, t < 0 → G t = ((2 * q + 1).factorial : ℝ) * |t| := by
    have heq : EqOn (fun t : ℝ ↦ |t| ^ (2 * q + 1))
        (-(fun t : ℝ ↦ t ^ (2 * q + 1))) (Iio 0) := fun t ht ↦ by
      dsimp only [Pi.neg_apply]; rw [abs_of_neg ht, Odd.neg_pow ⟨q, rfl⟩]
    intro t ht; change iteratedDeriv (2 * q) _ t = _
    rw [heq.iteratedDeriv_of_isOpen isOpen_Iio (2 * q) ht, iteratedDeriv_neg, iteratedDeriv_pow,
      abs_of_neg ht, hdesc, show 2 * q + 1 - 2 * q = 1 by omega, pow_one, mul_neg]
  have h0 : G 0 = 0 := by
    let c0 : ℝ := ((2 * q + 1).factorial : ℝ)
    have ht2 : Tendsto (fun t : ℝ ↦ c0 * |t|) (𝓝[>] 0) (𝓝 (c0 * |0|)) :=
      ((continuous_const.mul continuous_abs).tendsto 0).mono_left nhdsWithin_le_nhds
    simp only [abs_zero, mul_zero] at ht2
    exact tendsto_nhds_unique
      (hdiff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (ht2.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ (hpos ht).symm)))
  have hall : G = fun t : ℝ ↦ ((2 * q + 1).factorial : ℝ) * |t| := funext fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact hneg ht
    · simp [h0]
    · exact hpos ht
  rw [hall] at hdiff
  have hfac_ne : ((2 * q + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine not_differentiableAt_abs_zero ?_
  convert (hdiff 0).const_mul ((2 * q + 1).factorial : ℝ)⁻¹ using 1
  ext t; exact (inv_mul_cancel_left₀ hfac_ne |t|).symm

end OddRegularity

/-! ### 2. Nodal PHS Interpolant and Homothetic Scale Invariance -/

section NodalAndHomothety

private lemma zero_sum_elim (d deg : ℕ) (ι : Type*) :
    (0 : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ) =
      Sum.elim (0 : ι → ℝ) (0 : MvPolynomial.PrincipalLattice d deg → ℝ) := by
  ext s; cases s <;> rfl

/-- Augmented nodal saddle-point coefficient vector `(c, a) = M⁻¹ *ᵥ (u, 0)` for `u : ι → ℝ`. -/
noncomputable def phsNodalCoeffs (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (u : ι → ℝ) :
    ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ := (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim u 0

/-- Definitional formula for `RadialBasis.phsNodalCoeffs`. -/
theorem phsNodalCoeffs_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (u : ι → ℝ) :
    phsNodalCoeffs d ℓ deg x u = (phsSaddleMatrix d ℓ deg x)⁻¹ *ᵥ Sum.elim u 0 := by rfl

/-- `phsCoeffs` equals `phsNodalCoeffs` applied to sampled nodal values `fun i ↦ f (x i)`. -/
theorem phsCoeffs_eq_phsNodalCoeffs (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    phsCoeffs d ℓ deg x f = phsNodalCoeffs d ℓ deg x (fun i ↦ f (x i)) := by
  rw [phsCoeffs_def, phsNodalCoeffs_def]

@[simp, grind =]
theorem phsNodalCoeffs_zero (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) : phsNodalCoeffs d ℓ deg x 0 = 0 := by
  rw [phsNodalCoeffs_def, ← zero_sum_elim d deg ι, Matrix.mulVec_zero]

/-- Additivity of `phsNodalCoeffs` in the nodal vector `u`. -/
theorem phsNodalCoeffs_add (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (u v : ι → ℝ) :
    phsNodalCoeffs d ℓ deg x (u + v) = phsNodalCoeffs d ℓ deg x u + phsNodalCoeffs d ℓ deg x v := by
  rw [phsNodalCoeffs_def, phsNodalCoeffs_def, phsNodalCoeffs_def, ← Matrix.mulVec_add]
  congr 1; ext k; cases k <;> simp

/-- Homogeneity of `phsNodalCoeffs` in the nodal vector `u`. -/
theorem phsNodalCoeffs_smul (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (r : ℝ) (u : ι → ℝ) :
    phsNodalCoeffs d ℓ deg x (r • u) = r • phsNodalCoeffs d ℓ deg x u := by
  rw [phsNodalCoeffs_def, phsNodalCoeffs_def, ← Matrix.mulVec_smul]
  congr 1; ext k; cases k <;> simp

/-- When `phsSaddleMatrix d ℓ deg x` is invertible, `phsNodalCoeffs` solves the saddle system. -/
theorem phsSaddleMatrix_mulVec_phsNodalCoeffs {d ℓ deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (u : ι → ℝ) :
    phsSaddleMatrix d ℓ deg x *ᵥ phsNodalCoeffs d ℓ deg x u = Sum.elim u 0 := by
  rw [phsNodalCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Uniqueness of `phsNodalCoeffs` when `IsUnit (phsSaddleMatrix d ℓ deg x)`. -/
theorem phsNodalCoeffs_eq_of_mulVec_eq {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) {u : ι → ℝ}
    {v : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ}
    (hv : phsSaddleMatrix d ℓ deg x *ᵥ v = Sum.elim u 0) : v = phsNodalCoeffs d ℓ deg x u :=
  Matrix.mulVec_injective_iff_isUnit.mpr hunit
    (hv.trans (phsSaddleMatrix_mulVec_phsNodalCoeffs hunit u).symm)

/-- Nodal polyharmonic spline interpolant constructed directly from nodal values `u : ι → ℝ`. -/
noncomputable def phsNodalInterpolant (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (u : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, phsNodalCoeffs d ℓ deg x u (Sum.inl i) * polyharmonicKernel ℓ z (x i) +
    ∑ α, phsNodalCoeffs d ℓ deg x u (Sum.inr α) * euclideanMonomial d α.1 z

/-- Definitional formula for `RadialBasis.phsNodalInterpolant`. -/
theorem phsNodalInterpolant_def (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (u : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    phsNodalInterpolant d ℓ deg x u z =
      ∑ i, phsNodalCoeffs d ℓ deg x u (Sum.inl i) * polyharmonicKernel ℓ z (x i) +
        ∑ α, phsNodalCoeffs d ℓ deg x u (Sum.inr α) * euclideanMonomial d α.1 z := by rfl

@[simp, grind =]
theorem polyharmonicInterpolant_eq_phsNodalInterpolant (d ℓ deg : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d ℓ deg x f z = phsNodalInterpolant d ℓ deg x (fun i ↦ f (x i)) z := by
  rw [polyharmonicInterpolant_def, phsNodalInterpolant_def, phsCoeffs_eq_phsNodalCoeffs]

@[simp, grind =]
theorem phsNodalInterpolant_zero (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    phsNodalInterpolant d ℓ deg x 0 z = 0 := by simp [phsNodalInterpolant_def]

/-- Additivity of `phsNodalInterpolant` in the nodal vector `u`. -/
theorem phsNodalInterpolant_add (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (u v : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    phsNodalInterpolant d ℓ deg x (u + v) z =
      phsNodalInterpolant d ℓ deg x u z + phsNodalInterpolant d ℓ deg x v z := by
  simp only [phsNodalInterpolant_def, phsNodalCoeffs_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]; ring

/-- Homogeneity of `phsNodalInterpolant` in the nodal vector `u`. -/
theorem phsNodalInterpolant_smul (d ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (r : ℝ) (u : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    phsNodalInterpolant d ℓ deg x (r • u) z = r * phsNodalInterpolant d ℓ deg x u z := by
  simp only [phsNodalInterpolant_def, phsNodalCoeffs_smul, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, mul_assoc]

/-- Exact nodal interpolation for `phsNodalInterpolant` under `IsUnit (phsSaddleMatrix d ℓ deg x)`.
-/
theorem phsNodalInterpolant_node {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d ℓ deg x))
    (u : ι → ℝ) (i : ι) : phsNodalInterpolant d ℓ deg x u (x i) = u i := by
  have h := phsSaddleMatrix_mulVec_phsNodalCoeffs hunit u
  rw [show phsNodalCoeffs d ℓ deg x u = Sum.elim (phsNodalCoeffs d ℓ deg x u ∘ Sum.inl)
      (phsNodalCoeffs d ℓ deg x u ∘ Sum.inr) from by ext k; cases k <;> rfl,
    phsSaddleMatrix_mulVec_iff] at h
  exact h.1 i

private lemma eq_sum_euclideanPolyBasis_repr' {d deg : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ euclideanPolySubspace d deg) (z : EuclideanSpace ℝ (Fin d)) :
    ∑ α : MvPolynomial.PrincipalLattice d deg,
      (euclideanPolyBasis d deg).repr ⟨p, hp⟩ α * euclideanMonomial d α.1 z = p z := by
  have h := congrArg (Submodule.subtype (euclideanPolySubspace d deg))
    ((euclideanPolyBasis d deg).sum_repr ⟨p, hp⟩)
  simpa only [Submodule.subtype_apply, map_sum, map_smul, coe_euclideanPolyBasis,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h z

private lemma sum_mul_euclideanMonomial_mem' {d deg : ℕ}
    (a : MvPolynomial.PrincipalLattice d deg → ℝ) :
    (fun u ↦ ∑ α, a α * euclideanMonomial d α.1 u) ∈ euclideanPolySubspace d deg := by
  rw [show (fun u ↦ ∑ α, a α * euclideanMonomial d α.1 u) =
      ∑ α : MvPolynomial.PrincipalLattice d deg, a α • euclideanMonomial d α.1 by
    ext u; simp [Finset.sum_apply]]
  exact (euclideanPolySubspace d deg).sum_mem fun α _ ↦
    (euclideanPolySubspace d deg).smul_mem (a α) (euclideanMonomial_mem_euclideanPolySubspace α.2)

private lemma sum_mul_eq_zero_of_monomials' {d deg : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hmon : ∀ α : MvPolynomial.PrincipalLattice d deg,
      ∑ i, c i * euclideanMonomial d α.1 (x i) = 0)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ euclideanPolySubspace d deg) :
    ∑ i, c i * q (x i) = 0 := by
  calc
    ∑ i, c i * q (x i) = ∑ i, ∑ α, c i * ((euclideanPolyBasis d deg).repr ⟨q, hq⟩ α *
          euclideanMonomial d α.1 (x i)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← eq_sum_euclideanPolyBasis_repr' hq (x i), Finset.mul_sum]
    _ = ∑ α, (euclideanPolyBasis d deg).repr ⟨q, hq⟩ α *
          ∑ i, c i * euclideanMonomial d α.1 (x i) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by simp [hmon]

private lemma sum_smul_monomial_homothety_eq_zero {d deg : ℕ} {ι : Type*} [Fintype ι]
    {y : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hmon : ∀ α : MvPolynomial.PrincipalLattice d deg,
      ∑ j, c j * euclideanMonomial d α.1 (y j) = 0)
    (s r : ℝ) (b : EuclideanSpace ℝ (Fin d)) (α : MvPolynomial.PrincipalLattice d deg) :
    ∑ j, (s * c j) * euclideanMonomial d α.1 (b + r • y j) = 0 := by
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := r • LinearMap.id
  have hmem : (fun w ↦ euclideanMonomial d α.1 (A w + b)) ∈ euclideanPolySubspace d deg :=
    comp_linearMap_add_mem_euclideanPolySubspace
      (euclideanMonomial_mem_euclideanPolySubspace α.2) A b
  calc
    ∑ j, (s * c j) * euclideanMonomial d α.1 (b + r • y j)
        = s * ∑ j, c j * euclideanMonomial d α.1 (A (y j) + b) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [A]; rw [add_comm b]; ring
    _ = 0 := by rw [sum_mul_eq_zero_of_monomials' hmon hmem, mul_zero]

private lemma polyharmonicKernel_homothety_of_odd {d k : ℕ} (hk : Odd k) (h : ℝ)
    (x_c u v : EuclideanSpace ℝ (Fin d)) :
    polyharmonicKernel k (x_c + h • u) (x_c + h • v) = |h| ^ k * polyharmonicKernel k u v := by
  rw [polyharmonicKernel_def, polyharmonicKernel_def, polyharmonicProfile_of_odd hk,
    polyharmonicProfile_of_odd hk, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    mul_pow]

private lemma isUnit_phsSaddleMatrix_homothety_of_isUnit {d k deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hk : Odd k) {h : ℝ} (hh : h ≠ 0) (x_c : EuclideanSpace ℝ (Fin d))
    {xHat : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d k deg xHat)) :
    IsUnit (phsSaddleMatrix d k deg (fun i ↦ x_c + h • xHat i)) := by
  let x : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ x_c + h • xHat i
  have hhk : |h| ^ k ≠ 0 := pow_ne_zero k (abs_ne_zero.mpr hh)
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := h • LinearMap.id
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin (phsSaddleMatrix d k deg x))).mp ?_
  rw [Submodule.eq_bot_iff]; intro v hv
  have hv0 : phsSaddleMatrix d k deg x *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  let cv : ι → ℝ := fun i ↦ v (Sum.inl i)
  let av : MvPolynomial.PrincipalLattice d deg → ℝ := fun α ↦ v (Sum.inr α)
  have hv_elim : v = Sum.elim cv av := by ext s; cases s <;> rfl
  rw [hv_elim, zero_sum_elim d deg ι, phsSaddleMatrix_mulVec_iff] at hv0
  let qv : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ α, av α * euclideanMonomial d α.1 y
  have hqv_mem : (fun u ↦ qv (A u + x_c)) ∈ euclideanPolySubspace d deg :=
    comp_linearMap_add_mem_euclideanPolySubspace (sum_mul_euclideanMonomial_mem' av) A x_c
  let av_hat : MvPolynomial.PrincipalLattice d deg → ℝ :=
    (euclideanPolyBasis d deg).repr ⟨fun u ↦ qv (A u + x_c), hqv_mem⟩
  have hhat0 : phsSaddleMatrix d k deg xHat *ᵥ Sum.elim (fun j ↦ |h| ^ k * cv j) av_hat = 0 := by
    rw [zero_sum_elim d deg ι, phsSaddleMatrix_mulVec_iff]; refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
    · have h1i := hv0.1 i; simp only [x, polyharmonicKernel_homothety_of_odd hk h x_c] at h1i
      rw [eq_sum_euclideanPolyBasis_repr' hqv_mem (xHat i)]
      simpa only [A, LinearMap.smul_apply, LinearMap.id_apply, add_comm (h • xHat i) x_c,
        mul_assoc, mul_left_comm (|h| ^ k)] using h1i
    · convert sum_smul_monomial_homothety_eq_zero hv0.2 (|h| ^ k) h⁻¹ (-(h⁻¹ • x_c)) α with j
      simp [x, smul_add, smul_smul, inv_mul_cancel₀ hh]
  have hpull0 : Sum.elim (fun j ↦ |h| ^ k * cv j) av_hat = 0 :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit (by rw [hhat0, Matrix.mulVec_zero])
  have hcv0 : cv = 0 := funext fun j ↦
    (mul_eq_zero.mp (congrFun hpull0 (Sum.inl j))).resolve_left hhk
  have hav_hat0 : av_hat = 0 := funext fun α ↦ congrFun hpull0 (Sum.inr α)
  have hqv0 : qv = 0 := by
    ext y
    have hy : qv (A (h⁻¹ • (y - x_c)) + x_c) = 0 := by
      rw [← eq_sum_euclideanPolyBasis_repr' hqv_mem (h⁻¹ • (y - x_c))]
      change ∑ α, av_hat α * euclideanMonomial d α.1 (h⁻¹ • (y - x_c)) = 0; simp [hav_hat0]
    rwa [show A (h⁻¹ • (y - x_c)) + x_c = y by
      dsimp [A]; rw [smul_smul, mul_inv_cancel₀ hh, one_smul, sub_add_cancel]] at hy
  have hav0 : av = 0 := funext (Fintype.linearIndependent_iff.mp
    (linearIndependent_euclideanMonomial d deg) av
    (by ext y; simpa [qv, Finset.sum_apply] using congrFun hqv0 y))
  rw [hv_elim, hcv0, hav0]; ext s; cases s <;> rfl

/-- **Homothetic scale invariance of saddle-point matrix invertibility**: when `k` is odd and
`h ≠ 0`, `phsSaddleMatrix d k deg (fun i ↦ x_c + h • xHat i)` is invertible iff
`phsSaddleMatrix d k deg xHat` is invertible. -/
theorem isUnit_phsSaddleMatrix_homothety_iff {d k deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hk : Odd k) {h : ℝ} (hh : h ≠ 0)
    (x_c : EuclideanSpace ℝ (Fin d)) (xHat : ι → EuclideanSpace ℝ (Fin d)) :
    IsUnit (phsSaddleMatrix d k deg (fun i ↦ x_c + h • xHat i)) ↔
      IsUnit (phsSaddleMatrix d k deg xHat) := by
  refine ⟨fun hunit ↦ ?_, isUnit_phsSaddleMatrix_homothety_of_isUnit hk hh x_c⟩
  convert isUnit_phsSaddleMatrix_homothety_of_isUnit hk (inv_ne_zero hh) (-(h⁻¹ • x_c)) hunit
    using 2; ext i; simp [smul_add, smul_smul, inv_mul_cancel₀ hh]

/-- **Homothetic scale invariance of `phsNodalInterpolant`** for odd `k` and `h ≠ 0`. -/
theorem phsNodalInterpolant_homothety {d k deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : Odd k) {h : ℝ} (hh : h ≠ 0) (x_c : EuclideanSpace ℝ (Fin d))
    {xHat : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d k deg xHat))
    (u : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    phsNodalInterpolant d k deg (fun i ↦ x_c + h • xHat i) u (x_c + h • z) =
      phsNodalInterpolant d k deg xHat u z := by
  let x : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ x_c + h • xHat i
  have hhk : |h| ^ k ≠ 0 := pow_ne_zero k (abs_ne_zero.mpr hh)
  let cHat : ι → ℝ := fun j ↦ phsNodalCoeffs d k deg xHat u (Sum.inl j)
  let aHat : MvPolynomial.PrincipalLattice d deg → ℝ :=
    fun α ↦ phsNodalCoeffs d k deg xHat u (Sum.inr α)
  let pHat : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ∑ α, aHat α * euclideanMonomial d α.1 w
  let Ainv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := h⁻¹ • LinearMap.id
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ pHat (Ainv y + -(h⁻¹ • x_c))
  have hp_mem : p ∈ euclideanPolySubspace d deg :=
    comp_linearMap_add_mem_euclideanPolySubspace (sum_mul_euclideanMonomial_mem' aHat)
      Ainv (-(h⁻¹ • x_c))
  let a : MvPolynomial.PrincipalLattice d deg → ℝ := (euclideanPolyBasis d deg).repr ⟨p, hp_mem⟩
  let c : ι → ℝ := fun j ↦ (|h| ^ k)⁻¹ * cHat j
  have hp_eval : ∀ w : EuclideanSpace ℝ (Fin d),
      ∑ α, a α * euclideanMonomial d α.1 (x_c + h • w) = pHat w := fun w ↦ by
    rw [eq_sum_euclideanPolyBasis_repr' hp_mem (x_c + h • w)]
    dsimp [p, Ainv]; congr 1; simp [smul_add, smul_smul, inv_mul_cancel₀ hh]
  have hsol_hat := phsSaddleMatrix_mulVec_phsNodalCoeffs hunit u
  rw [show phsNodalCoeffs d k deg xHat u = Sum.elim cHat aHat from by ext s; cases s <;> rfl,
    phsSaddleMatrix_mulVec_iff] at hsol_hat
  have hsol : phsSaddleMatrix d k deg x *ᵥ Sum.elim c a = Sum.elim u 0 := by
    rw [phsSaddleMatrix_mulVec_iff]; refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
    · simp only [x, polyharmonicKernel_homothety_of_odd hk h x_c, hp_eval (xHat i)]
      have hmul : ∀ j, c j * (|h| ^ k * polyharmonicKernel k (xHat i) (xHat j)) =
          cHat j * polyharmonicKernel k (xHat i) (xHat j) := fun j ↦ by dsimp [c]; field_simp [hhk]
      simp_rw [hmul]; exact hsol_hat.1 i
    · exact sum_smul_monomial_homothety_eq_zero hsol_hat.2 (|h| ^ k)⁻¹ h x_c α
  have hcoeffs : Sum.elim c a = phsNodalCoeffs d k deg x u := phsNodalCoeffs_eq_of_mulVec_eq
    ((isUnit_phsSaddleMatrix_homothety_iff hk hh x_c xHat).mpr hunit) hsol
  change phsNodalInterpolant d k deg x u (x_c + h • z) = phsNodalInterpolant d k deg xHat u z
  rw [phsNodalInterpolant_def, ← hcoeffs, phsNodalInterpolant_def]
  simp only [Sum.elim_inl, Sum.elim_inr, x, polyharmonicKernel_homothety_of_odd hk h x_c,
    hp_eval z, pHat, aHat]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [c, cHat]; field_simp [hhk]

/-- **Homothetic scale invariance of odd-order polyharmonic spline interpolants** ($h \ne 0$). -/
theorem polyharmonicInterpolant_homothety {d k deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : Odd k) {h : ℝ} (hh : h ≠ 0) (x_c : EuclideanSpace ℝ (Fin d))
    {xHat : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d k deg xHat))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    polyharmonicInterpolant d k deg (fun i ↦ x_c + h • xHat i) f (x_c + h • z) =
      polyharmonicInterpolant d k deg xHat (fun y ↦ f (x_c + h • y)) z :=
  phsNodalInterpolant_homothety hk hh x_c hunit (fun i ↦ f (x_c + h • xHat i)) z

end NodalAndHomothety

end RadialBasis
