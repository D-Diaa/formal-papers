/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.UniformCrossnorm
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Non-Uniform Reasonable Crossnorms on Infinite-Dimensional Hilbert Tensor Products

While both endpoint crossnorms `TensorProduct.injectiveSeminorm` and
`TensorProduct.projectiveSeminorm` are uniform crossnorms, a reasonable crossnorm on an
infinite-dimensional Banach or Hilbert tensor product need not make `S ⊗ T` bounded even for
unitary endomorphisms.

This module constructs an explicit reasonable crossnorm `α` on
`lp (fun _ : ℕ ↦ ℂ) 2 ⊗[ℂ] lp (fun _ : ℕ ↦ ℂ) 2` — obtained by taking the supremum of the
injective crossnorm with the pullback of the projective crossnorm along odd-coordinate projection
in the first factor — together with a self-adjoint involutive unitary coordinate pair-swap operator
`U` on `lp (fun _ : ℕ ↦ ℂ) 2` such that `U ⊗ id` is unbounded with respect to `α`, proving
`¬ TensorProduct.IsUniformCrossnorm α`.

## Main declarations

* `TensorProduct.exists_isReasonableCrossnorm_not_isUniformCrossnorm_lp`: explicit reasonable
  crossnorm `α` and unitary operator `U` on `lp (fun _ : ℕ ↦ ℂ) 2` such that `U ⊗ id` is unbounded
  with respect to `α`, hence `¬ IsUniformCrossnorm α`.
-/

public section

open scoped NNReal ENNReal ComplexConjugate TensorProduct

namespace TensorProduct

section NonUniformCounterexample

private def pairSwapNat (n : ℕ) : ℕ :=
  if n % 2 = 0 then n + 1 else n - 1

private lemma pairSwapNat_involutive : Function.Involutive pairSwapNat := fun n ↦ by
  unfold pairSwapNat; split_ifs <;> omega

private def pairSwapEquiv : ℕ ≃ ℕ where
  toFun := pairSwapNat
  invFun := pairSwapNat
  left_inv := pairSwapNat_involutive
  right_inv := pairSwapNat_involutive

private lemma pairSwapNat_even (k : ℕ) : pairSwapNat (2 * k) = 2 * k + 1 := by
  unfold pairSwapNat; split_ifs <;> omega

private lemma pairSwapNat_odd (k : ℕ) : pairSwapNat (2 * k + 1) = 2 * k := by
  unfold pairSwapNat; split_ifs <;> omega

private noncomputable def lpStdBasis (m : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.single 2 m (1 : ℂ)

private lemma lpStdBasis_apply (m n : ℕ) : lpStdBasis m n = if n = m then 1 else 0 := by
  rw [lpStdBasis, lp.single_apply]
  rcases eq_or_ne n m with rfl | hne
  · simp
  · simp [hne]

private lemma orthonormal_lpStdBasis : Orthonormal ℂ lpStdBasis := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lpStdBasis, lpStdBasis, lp.inner_single_left, lp.single_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

private def lpOddFun (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : ℂ :=
  if n % 2 = 1 then f n else 0

private lemma norm_lpOddFun_le (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : ‖lpOddFun f n‖ ≤ ‖f n‖ := by
  unfold lpOddFun; split_ifs <;> simp

private noncomputable def lpOddProj : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun f := ⟨lpOddFun f, (lp.memℓp f).mono' (norm_lpOddFun_le f)⟩
      map_add' f g := by
        ext n; change lpOddFun (f + g) n = lpOddFun f n + lpOddFun g n
        unfold lpOddFun; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' c f := by
        ext n; change lpOddFun (c • f) n = c * lpOddFun f n
        unfold lpOddFun; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp }
    1 fun f ↦ by rw [one_mul]; exact lp.norm_mono (by norm_num) (norm_lpOddFun_le f)

private lemma norm_lpOddProj_le : ‖lpOddProj‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma lpOddProj_stdBasis_even (k : ℕ) : lpOddProj (lpStdBasis (2 * k)) = 0 := by
  ext n; change lpOddFun (lpStdBasis (2 * k)) n = 0; unfold lpOddFun
  split_ifs with hn
  · have hne : n ≠ 2 * k := by omega
    simp [lpStdBasis_apply, hne]
  · rfl

private lemma lpOddProj_stdBasis_odd (k : ℕ) :
    lpOddProj (lpStdBasis (2 * k + 1)) = lpStdBasis (2 * k + 1) := by
  ext n; change lpOddFun (lpStdBasis (2 * k + 1)) n = lpStdBasis (2 * k + 1) n; unfold lpOddFun
  split_ifs with hn
  · rfl
  · have hne : n ≠ 2 * k + 1 := by omega
    simp [lpStdBasis_apply, hne]

private lemma memℓp_comp_pairSwap (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n ↦ f (pairSwapNat n)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hp]
  exact pairSwapEquiv.summable_iff.2 ((lp.memℓp f).summable hp)

private lemma norm_comp_pairSwap_le (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖(⟨fun n ↦ f (pairSwapNat n), memℓp_comp_pairSwap f⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ 1 * ‖f‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  exact le_of_eq <| congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal)) <|
    pairSwapEquiv.tsum_eq (fun m ↦ ‖f m‖ ^ (2 : ℝ≥0∞).toReal)

private noncomputable def lpPairSwap : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun n ↦ f (pairSwapNat n), memℓp_comp_pairSwap f⟩
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
    1 norm_comp_pairSwap_le

private lemma lpPairSwap_apply_coe (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    lpPairSwap f n = f (pairSwapNat n) := rfl

private lemma lpPairSwap_mul_self : lpPairSwap * lpPairSwap = 1 := by
  ext f n; change f (pairSwapNat (pairSwapNat n)) = f n; rw [pairSwapNat_involutive n]

private lemma star_lpPairSwap : star lpPairSwap = lpPairSwap := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [lpPairSwap_apply_coe]
  have hterm : (fun n ↦ inner ℂ (f (pairSwapNat n)) (g n)) =
      fun n ↦ inner ℂ (f (pairSwapEquiv n)) (g (pairSwapEquiv (pairSwapEquiv n))) := by
    ext n
    change inner ℂ (f (pairSwapNat n)) (g n) =
      inner ℂ (f (pairSwapNat n)) (g (pairSwapNat (pairSwapNat n)))
    rw [pairSwapNat_involutive n]
  rw [hterm]
  exact pairSwapEquiv.tsum_eq (fun m ↦ inner ℂ (f m) (g (pairSwapEquiv m)))

private lemma lpPairSwap_stdBasis_even (k : ℕ) :
    lpPairSwap (lpStdBasis (2 * k)) = lpStdBasis (2 * k + 1) := by
  ext n; rw [lpPairSwap_apply_coe, lpStdBasis_apply, lpStdBasis_apply]
  by_cases hn : n = 2 * k + 1
  · subst hn; simp [pairSwapNat_odd]
  · have hne : pairSwapNat n ≠ 2 * k := fun h ↦ hn <| by
      have := congrArg pairSwapNat h; rwa [pairSwapNat_involutive, pairSwapNat_even] at this
    simp [hn, hne]

private def lpConjPairSwapFun (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : ℂ :=
  conj (f (pairSwapNat n))

private noncomputable def lpConjPairSwap : lp (fun _ : ℕ ↦ ℂ) 2 →L⋆[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun f := ⟨lpConjPairSwapFun f,
        (memℓp_comp_pairSwap f).mono' fun n ↦ by simp [lpConjPairSwapFun]⟩
      map_add' f g := by
        ext n; change lpConjPairSwapFun (f + g) n = lpConjPairSwapFun f n + lpConjPairSwapFun g n
        simp [lpConjPairSwapFun]
      map_smul' c f := by
        ext n; change lpConjPairSwapFun (c • f) n = conj c * lpConjPairSwapFun f n
        simp [lpConjPairSwapFun] }
    1 fun f ↦ by
      refine (lp.norm_mono (p := 2) (by norm_num) (y := lpPairSwap f) fun n ↦ ?_).trans
        (norm_comp_pairSwap_le f)
      change ‖lpConjPairSwapFun f n‖ ≤ ‖lpPairSwap f n‖
      simp [lpConjPairSwapFun, lpPairSwap_apply_coe]

private lemma norm_lpConjPairSwap_le : ‖lpConjPairSwap‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma lpConjPairSwap_stdBasis_odd (k : ℕ) :
    lpConjPairSwap (lpStdBasis (2 * k + 1)) = lpStdBasis (2 * k) := by
  ext n; change conj (lpStdBasis (2 * k + 1) (pairSwapNat n)) = lpStdBasis (2 * k) n
  rw [lpStdBasis_apply, lpStdBasis_apply]
  by_cases hn : n = 2 * k
  · subst hn; simp [pairSwapNat_even]
  · have hne : pairSwapNat n ≠ 2 * k + 1 := fun h ↦ hn <| by
      have := congrArg pairSwapNat h; rwa [pairSwapNat_involutive, pairSwapNat_odd] at this
    simp [hn, hne]

/-- **Existence of a non-uniform reasonable crossnorm on `ℓ²(ℕ, ℂ) ⊗[ℂ] ℓ²(ℕ, ℂ)`**: there exist
an explicit reasonable crossnorm `α` on `H ⊗[ℂ] H` (`H = lp (fun _ : ℕ ↦ ℂ) 2`) and a unitary
operator `U : H →L[ℂ] H` (`U * star U = 1 ∧ star U * U = 1`) such that `¬ IsUniformCrossnorm α`,
witnessed quantitatively by unboundedness of `U ⊗ id` with respect to `α`. -/
theorem exists_isReasonableCrossnorm_not_isUniformCrossnorm_lp :
    ∃ (α : Seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 2 ⊗[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
      (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      (U * star U = 1 ∧ star U * U = 1) ∧
      IsReasonableCrossnorm α ∧
      ¬ IsUniformCrossnorm α ∧
      ∀ C : ℝ, ∃ u : lp (fun _ : ℕ ↦ ℂ) 2 ⊗[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        C * α u < α (TensorProduct.map U.toLinearMap LinearMap.id u) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let α : Seminorm ℂ (H ⊗[ℂ] H) :=
    injectiveSeminorm ℂ H H ⊔
      (projectiveSeminorm ℂ H H).comp (TensorProduct.map lpOddProj.toLinearMap LinearMap.id)
  have hα_reas : IsReasonableCrossnorm α := by
    refine isReasonableCrossnorm_of_le le_sup_left
      (sup_le injectiveSeminorm_le_projectiveSeminorm ?_)
    intro u
    change projectiveSeminorm ℂ H H
        (TensorProduct.map lpOddProj.toLinearMap (ContinuousLinearMap.id ℂ H).toLinearMap u) ≤
      projectiveSeminorm ℂ H H u
    calc projectiveSeminorm ℂ H H
          (TensorProduct.map lpOddProj.toLinearMap (ContinuousLinearMap.id ℂ H).toLinearMap u)
        ≤ ‖lpOddProj‖ * ‖ContinuousLinearMap.id ℂ H‖ * projectiveSeminorm ℂ H H u :=
          projectiveSeminorm_map_le lpOddProj (ContinuousLinearMap.id ℂ H) u
      _ ≤ 1 * 1 * projectiveSeminorm ℂ H H u := by
          have hnn : 0 ≤ projectiveSeminorm ℂ H H u := apply_nonneg _ u
          gcongr
          · exact norm_lpOddProj_le
          · exact ContinuousLinearMap.norm_id_le
      _ = projectiveSeminorm ℂ H H u := by ring
  have hU_unitary : lpPairSwap * star lpPairSwap = 1 ∧ star lpPairSwap * lpPairSwap = 1 := by
    rw [star_lpPairSwap]; exact ⟨lpPairSwap_mul_self, lpPairSwap_mul_self⟩
  let v : ℕ → H := fun k ↦ lpStdBasis (2 * k)
  have hv_ortho : Orthonormal ℂ v :=
    orthonormal_lpStdBasis.comp (fun k : ℕ ↦ 2 * k) (fun _ _ (h : 2 * _ = 2 * _) ↦ by omega)
  have hunbdd : ∀ C : ℝ, ∃ u : H ⊗[ℂ] H,
      C * α u < α (TensorProduct.map lpPairSwap.toLinearMap LinearMap.id u) := fun C ↦ by
    let N : ℕ := max 1 (Nat.floor (max 0 C) + 1)
    let uN : H ⊗[ℂ] H := ∑ k ∈ Finset.range N, v k ⊗ₜ[ℂ] v k
    have hP_uN : TensorProduct.map lpOddProj.toLinearMap LinearMap.id uN = 0 := by
      simp [uN, v, map_sum, lpOddProj_stdBasis_even]
    have hinj_uN : injectiveSeminorm ℂ H H uN ≤ 1 := by
      rw [injectiveSeminorm_le_iff_forall_norm_contractStrongDual_le zero_le_one]
      intro f hf
      let z : H := (InnerProductSpace.toDual ℂ H).symm f
      have hz : ‖z‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
      have hfz : ∀ x : H, f x = inner ℂ z x := fun x ↦ by
        rw [← (InnerProductSpace.toDual ℂ H).apply_symm_apply f,
          InnerProductSpace.toDual_apply_apply]
      have hact : contractStrongDual ℂ H H uN f = ∑ k ∈ Finset.range N, f (v k) • v k := by
        simp [uN, map_sum]
      rw [hact]
      have hsq : ‖∑ k ∈ Finset.range N, f (v k) • v k‖ ^ 2 ≤ 1 := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hv_ortho.inner_sum, map_sum]
        have hterm : ∀ k : ℕ, RCLike.re (conj (f (v k)) * f (v k)) = ‖inner ℂ (v k) z‖ ^ 2 :=
          fun k ↦ by
            rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re, hfz (v k),
              norm_inner_symm]
        simp_rw [hterm]
        exact (hv_ortho.sum_inner_products_le z).trans (by nlinarith [norm_nonneg z])
      nlinarith [norm_nonneg (∑ k ∈ Finset.range N, f (v k) • v k)]
    have hα_uN : α uN ≤ 1 := by
      simp only [α, Seminorm.sup_apply, Seminorm.comp_apply, hP_uN, map_zero]
      exact max_le hinj_uN zero_le_one
    have hmap_uN : TensorProduct.map lpPairSwap.toLinearMap LinearMap.id uN =
        ∑ k ∈ Finset.range N, lpStdBasis (2 * k + 1) ⊗ₜ[ℂ] v k := by
      simp [uN, v, map_sum, lpPairSwap_stdBasis_even]
    have hfix : TensorProduct.map lpOddProj.toLinearMap LinearMap.id
        (TensorProduct.map lpPairSwap.toLinearMap LinearMap.id uN) =
        TensorProduct.map lpPairSwap.toLinearMap LinearMap.id uN := by
      rw [hmap_uN]; simp [map_sum, lpOddProj_stdBasis_odd]
    let B : H →L[ℂ] H →L[ℂ] ℂ := (innerSL ℂ).comp lpConjPairSwap
    have hB_norm : ‖B‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound B zero_le_one fun x ↦ ?_
      rw [one_mul]; change ‖innerSL ℂ (lpConjPairSwap x)‖ ≤ ‖x‖; rw [innerSL_apply_norm]
      exact (lpConjPairSwap.le_opNorm x).trans
        (by nlinarith [norm_lpConjPairSwap_le, norm_nonneg x])
    have hB_eval : _root_.TensorProduct.lift B.toLinearMap₁₂
        (TensorProduct.map lpPairSwap.toLinearMap LinearMap.id uN) = (N : ℂ) := by
      rw [hmap_uN, map_sum]
      have hterm : ∀ k : ℕ, _root_.TensorProduct.lift B.toLinearMap₁₂
          (lpStdBasis (2 * k + 1) ⊗ₜ[ℂ] v k) = (1 : ℂ) := fun k ↦ by
        change inner ℂ (lpConjPairSwap (lpStdBasis (2 * k + 1))) (v k) = 1
        rw [lpConjPairSwap_stdBasis_odd]
        exact (orthonormal_iff_ite.1 hv_ortho k k).trans (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
      simp [hterm]
    have hN_le_proj : (N : ℝ) ≤
        projectiveSeminorm ℂ H H (TensorProduct.map lpPairSwap.toLinearMap LinearMap.id uN) := by
      have hle := norm_lift_le_projectiveSeminorm B
        (TensorProduct.map lpPairSwap.toLinearMap LinearMap.id uN)
      rw [hB_eval, Complex.norm_natCast] at hle
      have hnn : 0 ≤ projectiveSeminorm ℂ H H
          (TensorProduct.map lpPairSwap.toLinearMap LinearMap.id uN) := apply_nonneg _ _
      nlinarith
    have hN_le_α : (N : ℝ) ≤ α (TensorProduct.map lpPairSwap.toLinearMap LinearMap.id uN) := by
      refine hN_le_proj.trans ?_
      simp only [α, Seminorm.sup_apply, Seminorm.comp_apply, hfix]
      exact le_max_right _ _
    refine ⟨uN, ?_⟩
    have hα_nonneg : 0 ≤ α uN := apply_nonneg α uN
    have hN_gt_max : max 0 C < (N : ℝ) := by
      have h1 : Nat.floor (max 0 C) + 1 ≤ N := le_max_right _ _
      have h2 : max 0 C < (Nat.floor (max 0 C) + 1 : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one (max 0 C)
      exact h2.trans_le (by exact_mod_cast h1)
    have hC_le : C * α uN ≤ max 0 C := by
      rcases le_or_gt C 0 with hC | hC
      · exact (mul_nonpos_of_nonpos_of_nonneg hC hα_nonneg).trans (le_max_left 0 C)
      · calc C * α uN ≤ C * 1 := mul_le_mul_of_nonneg_left hα_uN hC.le
          _ = C := mul_one C
          _ ≤ max 0 C := le_max_right 0 C
    exact (hC_le.trans_lt hN_gt_max).trans_le hN_le_α
  have hnot_unif : ¬ IsUniformCrossnorm α := fun hα ↦ by
    obtain ⟨u, hu⟩ := hunbdd (‖lpPairSwap‖ * ‖ContinuousLinearMap.id ℂ H‖)
    exact hu.not_ge (hα.map_le lpPairSwap (ContinuousLinearMap.id ℂ H) u)
  exact ⟨α, lpPairSwap, hU_unitary, hα_reas, hnot_unif, hunbdd⟩

end NonUniformCounterexample

end TensorProduct
