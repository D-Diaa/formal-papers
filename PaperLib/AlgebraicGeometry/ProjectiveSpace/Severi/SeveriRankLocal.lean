module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Severi.SeveriOsculating

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local Second Fundamental Form Normalizations

Tangential-normal coordinate transformations at $[e_0]$ and canonical binary quadratic form
normalizations for smooth nondegenerate $2$-secant defective surfaces in $\mathbb{P}^5_K$.

## Main definitions

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.tangNormalEquiv`: block-diagonal ambient linear
  equivalence fixing $e_0$ and acting via $(M_u, M_w)$ on tangential and normal coordinates.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.tangNormalFrame`: pulled-back local implicit frame
  under `tangNormalEquiv M_u M_w`.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.hessDet2`: origin Hessian determinant
  $(\partial_0^2 Q)(0)(\partial_1^2 Q)(0) - ((\partial_0 \partial_1 Q)(0))^2$ of
  $Q \in K[u_0, u_1]$.

## Main results

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.isNormalizedSeveriAtOrigin_tangNormalEquiv`,
  `isLocalImplicitFrame_tangNormalFrame`, `quadJetW_tangNormalFrame`: equivariance of normalized
  origin, local implicit frames, and quadratic jet parts.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.exists_tangNormal_quadJetW_rank_two`,
  `exists_tangNormal_quadJetW_mul`, `exists_tangNormal_quadJetW_sq`,
  `exists_tangNormal_quadJetW_rank_three`: canonical normal forms of $(q_0, q_1, q_2)$.

## References

* F. Severi, *Intorno ai punti doppi impropri di una superficie generale dello spazio a quattro
  dimensioni, e ai suoi punti tripli apparenti*, Rend. Circ. Mat. Palermo **15** (1901), 33–51.
* E. Mezzetti and D. Portelli, *A tour through some classical theorems on algebraic surfaces*,
  An. Ştiinţ. Univ. Ovidius Constanţa Ser. Mat. **5** (1997), no. 2, 51–78.
-/

public section

open MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.ProjectiveSpace

section TangentialNormalTransform

/-- Block-diagonal linear equivalence on $K^6$ fixing $e_0$, acting via $M_u$ on tangential
coordinates $(z_1, z_2)$ and via $M_w$ on normal coordinates $(z_3, z_4, z_5)$. -/
@[expose]
def tangNormalEquiv {K : Type*} [Semiring K]
    (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) :
    (Fin 6 → K) ≃ₗ[K] (Fin 6 → K) where
  toFun z := ![z 0, M_u ![z 1, z 2] 0, M_u ![z 1, z 2] 1,
    M_w ![z 3, z 4, z 5] 0, M_w ![z 3, z 4, z 5] 1, M_w ![z 3, z 4, z 5] 2]
  invFun z := ![z 0, M_u.symm ![z 1, z 2] 0, M_u.symm ![z 1, z 2] 1,
    M_w.symm ![z 3, z 4, z 5] 0, M_w.symm ![z 3, z 4, z 5] 1, M_w.symm ![z 3, z 4, z 5] 2]
  map_add' x y := by
    have hu : (![x 1 + y 1, x 2 + y 2] : Fin 2 → K) = ![x 1, x 2] + ![y 1, y 2] := by
      ext i; fin_cases i <;> rfl
    have hw : (![x 3 + y 3, x 4 + y 4, x 5 + y 5] : Fin 3 → K) =
        ![x 3, x 4, x 5] + ![y 3, y 4, y 5] := by
      ext c; fin_cases c <;> rfl
    ext k; simp only [Pi.add_apply]; rw [hu, hw, map_add, map_add]
    fin_cases k <;> rfl
  map_smul' r x := by
    have hu : (![r * x 1, r * x 2] : Fin 2 → K) = r • ![x 1, x 2] := by
      ext i; fin_cases i <;> rfl
    have hw : (![r * x 3, r * x 4, r * x 5] : Fin 3 → K) = r • ![x 3, x 4, x 5] := by
      ext c; fin_cases c <;> rfl
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [hu, hw, map_smul, map_smul]
    fin_cases k <;> rfl
  left_inv x := by
    let v : Fin 6 → K := ![x 0, M_u ![x 1, x 2] 0, M_u ![x 1, x 2] 1,
      M_w ![x 3, x 4, x 5] 0, M_w ![x 3, x 4, x 5] 1, M_w ![x 3, x 4, x 5] 2]
    have hu : (![v 1, v 2] : Fin 2 → K) = M_u ![x 1, x 2] := by ext i; fin_cases i <;> rfl
    have hw : (![v 3, v 4, v 5] : Fin 3 → K) = M_w ![x 3, x 4, x 5] := by
      ext c; fin_cases c <;> rfl
    ext k
    change ![v 0, M_u.symm ![v 1, v 2] 0, M_u.symm ![v 1, v 2] 1,
      M_w.symm ![v 3, v 4, v 5] 0, M_w.symm ![v 3, v 4, v 5] 1,
      M_w.symm ![v 3, v 4, v 5] 2] k = x k
    rw [hu, hw, M_u.symm_apply_apply, M_w.symm_apply_apply]
    fin_cases k <;> rfl
  right_inv x := by
    let v : Fin 6 → K := ![x 0, M_u.symm ![x 1, x 2] 0, M_u.symm ![x 1, x 2] 1,
      M_w.symm ![x 3, x 4, x 5] 0, M_w.symm ![x 3, x 4, x 5] 1, M_w.symm ![x 3, x 4, x 5] 2]
    have hu : (![v 1, v 2] : Fin 2 → K) = M_u.symm ![x 1, x 2] := by ext i; fin_cases i <;> rfl
    have hw : (![v 3, v 4, v 5] : Fin 3 → K) = M_w.symm ![x 3, x 4, x 5] := by
      ext c; fin_cases c <;> rfl
    ext k
    change ![v 0, M_u ![v 1, v 2] 0, M_u ![v 1, v 2] 1,
      M_w ![v 3, v 4, v 5] 0, M_w ![v 3, v 4, v 5] 1,
      M_w ![v 3, v 4, v 5] 2] k = x k
    rw [hu, hw, M_u.apply_symm_apply, M_w.apply_symm_apply]
    fin_cases k <;> rfl

/-- `0`-th coordinate of `tangNormalEquiv M_u M_w z`. -/
@[simp]
theorem tangNormalEquiv_zero {K : Type*} [Semiring K]
    (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K))
    (z : Fin 6 → K) :
    tangNormalEquiv M_u M_w z 0 = z 0 :=
  rfl

/-- Tangential `liftIdx (Sum.inl i)` coordinate of `tangNormalEquiv M_u M_w z`. -/
@[simp]
theorem tangNormalEquiv_liftIdx_inl {K : Type*} [Semiring K]
    (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K))
    (z : Fin 6 → K) (i : Fin 2) :
    tangNormalEquiv M_u M_w z (liftIdx (Sum.inl i)) =
      M_u (fun j ↦ z (liftIdx (Sum.inl j))) i := by
  have heq : (![z 1, z 2] : Fin 2 → K) = fun j ↦ z (liftIdx (Sum.inl j)) := by
    ext j; fin_cases j <;> rfl
  fin_cases i <;> simp [tangNormalEquiv, heq]

/-- Normal `liftIdx (Sum.inr c)` coordinate of `tangNormalEquiv M_u M_w z`. -/
@[simp]
theorem tangNormalEquiv_liftIdx_inr {K : Type*} [Semiring K]
    (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K))
    (z : Fin 6 → K) (c : Fin 3) :
    tangNormalEquiv M_u M_w z (liftIdx (Sum.inr c)) =
      M_w (fun d ↦ z (liftIdx (Sum.inr d))) c := by
  have heq : (![z 3, z 4, z 5] : Fin 3 → K) = fun d ↦ z (liftIdx (Sum.inr d)) := by
    ext d; fin_cases d <;> rfl
  fin_cases c <;> simp [tangNormalEquiv, heq]

private lemma tangNormalEquiv_single_zero_one {K : Type*} [Semiring K]
    (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) :
    tangNormalEquiv M_u M_w (Pi.single 0 1) = Pi.single 0 1 := by
  have hu : (![(Pi.single 0 1 : Fin 6 → K) 1, (Pi.single 0 1 : Fin 6 → K) 2] : Fin 2 → K) = 0 := by
    ext i; fin_cases i <;> simp
  have hw : (![(Pi.single 0 1 : Fin 6 → K) 3, (Pi.single 0 1 : Fin 6 → K) 4,
      (Pi.single 0 1 : Fin 6 → K) 5] : Fin 3 → K) = 0 := by
    ext c; fin_cases c <;> simp
  ext k
  change ![(Pi.single 0 1 : Fin 6 → K) 0, M_u _ 0, M_u _ 1, M_w _ 0, M_w _ 1, M_w _ 2] k =
    (Pi.single 0 1 : Fin 6 → K) k
  rw [hu, hw, map_zero, map_zero]
  fin_cases k <;> simp

private noncomputable def tangNormalSubst {K : Type*} [CommSemiring K]
    (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) :
    MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2 ⊕ Fin 3) K :=
  aeval (Sum.elim
    (fun i ↦ ∑ j : Fin 2, C (M_u (Pi.single j 1) i) * MvPolynomial.X (Sum.inl j))
    (fun c ↦ ∑ d : Fin 3, C (M_w (Pi.single d 1) c) * MvPolynomial.X (Sum.inr d)))

/-- Pulled-back local implicit frame under `tangNormalEquiv M_u M_w`. -/
noncomputable def tangNormalFrame {K : Type*} [CommSemiring K]
    (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K))
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (b : Fin 3) :
    MvPolynomial (Fin 2 ⊕ Fin 3) K :=
  ∑ a : Fin 3, C (M_w.symm (Pi.single a 1) b) * tangNormalSubst M_u M_w (f a)

private lemma eval_tangNormalSubst {K : Type*} [CommSemiring K]
    (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K))
    (G : MvPolynomial (Fin 2 ⊕ Fin 3) K) (uw : Fin 2 ⊕ Fin 3 → K) :
    eval uw (tangNormalSubst M_u M_w G) =
      eval (Sum.elim (M_u (uw ∘ Sum.inl)) (M_w (uw ∘ Sum.inr))) G := by
  have hu : ∀ i : Fin 2, (∑ j : Fin 2, M_u (Pi.single j 1) i * uw (Sum.inl j)) =
      M_u (uw ∘ Sum.inl) i := fun i ↦ by
    conv_rhs => rw [show (uw ∘ Sum.inl : Fin 2 → K) =
      ∑ j : Fin 2, uw (Sum.inl j) • Pi.single j (1 : K) by ext j; simp [Pi.single_apply]]
    simp [mul_comm]
  have hw : ∀ c : Fin 3, (∑ d : Fin 3, M_w (Pi.single d 1) c * uw (Sum.inr d)) =
      M_w (uw ∘ Sum.inr) c := fun c ↦ by
    conv_rhs => rw [show (uw ∘ Sum.inr : Fin 3 → K) =
      ∑ d : Fin 3, uw (Sum.inr d) • Pi.single d (1 : K) by ext d; simp [Pi.single_apply]]
    simp [mul_comm]
  let g : Fin 2 ⊕ Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K := Sum.elim
    (fun i ↦ ∑ j : Fin 2, C (M_u (Pi.single j 1) i) * MvPolynomial.X (Sum.inl j))
    (fun c ↦ ∑ d : Fin 3, C (M_w (Pi.single d 1) c) * MvPolynomial.X (Sum.inr d))
  have hc := AlgHom.congr_fun (comp_aeval g (aeval uw)) G
  simp only [AlgHom.comp_apply, aeval_eq_eval] at hc
  have hfn : (fun k ↦ eval uw (g k)) =
      Sum.elim (M_u (uw ∘ Sum.inl)) (M_w (uw ∘ Sum.inr)) := by
    ext (i | c)
    · rw [Sum.elim_inl, ← hu i]; simp [g]
    · rw [Sum.elim_inr, ← hw c]; simp [g]
  change eval uw (aeval g G) = _
  rw [hc, hfn]

/-- `IsNormalizedSeveriAtOrigin` is preserved by `tangNormalEquiv M_u M_w`. -/
theorem isNormalizedSeveriAtOrigin_tangNormalEquiv {K : Type*} [Field K]
    (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K))
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X) :
    let e := tangNormalEquiv M_u M_w
    IsNormalizedSeveriAtOrigin K
      (Projectivization.map e.symm.toLinearMap e.symm.injective '' X) := by
  intro e
  have he0_fix : e (Pi.single 0 1) = Pi.single 0 1 := tangNormalEquiv_single_zero_one M_u M_w
  refine ⟨isClosedSeveriSurface_image_map_linearEquiv e.symm hX.1, ?_, fun he0 ↦ ?_⟩
  · rw [Projectivization.affineCone_image_map_linearEquiv]
    exact ⟨Pi.single 0 1, hX.2.1, e.symm_apply_eq.mpr he0_fix.symm⟩
  · have hmk : Projectivization.mk K (Pi.single 0 (1 : K)) he0 =
        Projectivization.map e.symm.toLinearMap e.symm.injective
          (Projectivization.mk K (Pi.single 0 1) he0) := by
      rw [Projectivization.map_mk]; congr 1; exact (e.symm_apply_eq.mpr he0_fix.symm).symm
    rw [hmk, Projectivization.affineTangentSpace_image_map_linearEquiv]
    have hmem_T₀ : ∀ z : Fin 6 → K,
        z ∈ Projectivization.affineTangentSpace X (Projectivization.mk K (Pi.single 0 1) he0) ↔
          z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 := fun z ↦ by
      change z ∈ (Projectivization.affineTangentSpace X
        (Projectivization.mk K (Pi.single 0 1) he0) : Set (Fin 6 → K)) ↔ _
      rw [hX.2.2 he0]; rfl
    ext z
    simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy0 := (hmem_T₀ y).mp hy
      have hyw : (![y 3, y 4, y 5] : Fin 3 → K) = 0 := by
        ext c; fin_cases c <;> simp [hy0.1, hy0.2.1, hy0.2.2]
      exact ⟨by simp [e, tangNormalEquiv, hyw], by simp [e, tangNormalEquiv, hyw],
        by simp [e, tangNormalEquiv, hyw]⟩
    · rintro ⟨hz3, hz4, hz5⟩
      refine ⟨e z, (hmem_T₀ (e z)).mpr ?_, e.symm_apply_apply z⟩
      have hzw : (![z 3, z 4, z 5] : Fin 3 → K) = 0 := by
        ext c; fin_cases c <;> simp [hz3, hz4, hz5]
      exact ⟨by simp [e, tangNormalEquiv, hzw], by simp [e, tangNormalEquiv, hzw],
        by simp [e, tangNormalEquiv, hzw]⟩

/-- `tangNormalFrame M_u M_w f` is a local implicit frame on the transformed surface. -/
theorem isLocalImplicitFrame_tangNormalFrame {K : Type*} [Field K]
    (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K))
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f) :
    let e := tangNormalEquiv M_u M_w
    IsLocalImplicitFrame K (Projectivization.map e.symm.toLinearMap e.symm.injective '' X)
      (tangNormalFrame M_u M_w f) := by
  intro e
  let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
  have hX' := isNormalizedSeveriAtOrigin_tangNormalEquiv M_u M_w hX
  have hmem_aff : ∀ b : Fin 3, tangNormalFrame M_u M_w f b ∈ affIdeal K X' := fun b ↦
    (affIdeal K X').sum_mem fun a _ ↦ Ideal.mul_mem_left _ _ <|
      MvPolynomial.mem_vanishingIdeal_iff.mpr fun uw huw ↦ by
        rw [aeval_eq_eval, eval_tangNormalSubst]
        have he_lift : e (affLift uw) =
            affLift (Sum.elim (M_u (uw ∘ Sum.inl)) (M_w (uw ∘ Sum.inr))) := by
          have hinl : (fun j : Fin 2 ↦ affLift uw (liftIdx (Sum.inl j))) = uw ∘ Sum.inl := by
            ext j; simp
          have hinr : (fun d : Fin 3 ↦ affLift uw (liftIdx (Sum.inr d))) = uw ∘ Sum.inr := by
            ext d; simp
          ext k; fin_cases k
          · simp [e]
          · change e (affLift uw) (liftIdx (Sum.inl 0)) = affLift _ (liftIdx (Sum.inl 0))
            rw [tangNormalEquiv_liftIdx_inl, hinl, affLift_liftIdx, Sum.elim_inl]
          · change e (affLift uw) (liftIdx (Sum.inl 1)) = affLift _ (liftIdx (Sum.inl 1))
            rw [tangNormalEquiv_liftIdx_inl, hinl, affLift_liftIdx, Sum.elim_inl]
          · change e (affLift uw) (liftIdx (Sum.inr 0)) = affLift _ (liftIdx (Sum.inr 0))
            rw [tangNormalEquiv_liftIdx_inr, hinr, affLift_liftIdx, Sum.elim_inr]
          · change e (affLift uw) (liftIdx (Sum.inr 1)) = affLift _ (liftIdx (Sum.inr 1))
            rw [tangNormalEquiv_liftIdx_inr, hinr, affLift_liftIdx, Sum.elim_inr]
          · change e (affLift uw) (liftIdx (Sum.inr 2)) = affLift _ (liftIdx (Sum.inr 2))
            rw [tangNormalEquiv_liftIdx_inr, hinr, affLift_liftIdx, Sum.elim_inr]
        have huw_orig : Sum.elim (M_u (uw ∘ Sum.inl)) (M_w (uw ∘ Sum.inr)) ∈ affChart X := by
          change affLift _ ∈ Projectivization.affineCone X
          rw [← he_lift]
          have hc : affLift uw ∈ Projectivization.affineCone X' := huw
          rw [Projectivization.affineCone_image_map_linearEquiv] at hc
          obtain ⟨v, hvC, hv_eq⟩ := hc
          have : e (affLift uw) = v := by rw [← hv_eq, e.apply_symm_apply]
          exact this ▸ hvC
        simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp (hf.1 a) _ huw_orig
  have hp_inr_subst : ∀ (c : Fin 3) (H : MvPolynomial (Fin 2 ⊕ Fin 3) K),
      eval 0 (pderiv (Sum.inr c) (tangNormalSubst M_u M_w H)) =
        ∑ d : Fin 3, M_w (Pi.single c 1) d * eval 0 (pderiv (Sum.inr d) H) := fun c H ↦ by
    have hev0 : ∀ P : MvPolynomial (Fin 2 ⊕ Fin 3) K,
        eval 0 (tangNormalSubst M_u M_w P) = eval 0 P := fun P ↦ by
      rw [eval_tangNormalSubst]
      have h0 : Sum.elim (M_u ((0 : Fin 2 ⊕ Fin 3 → K) ∘ Sum.inl))
          (M_w ((0 : Fin 2 ⊕ Fin 3 → K) ∘ Sum.inr)) = 0 := by
        ext (i | d)
        · change M_u 0 i = 0; simp
        · change M_w 0 d = 0; simp
      rw [h0]
    induction H using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq =>
      simp_rw [map_add]
      rw [hp, hq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ (mul_add _ _ _).symm
    | mul_X p k hp =>
      rw [map_mul, pderiv_mul, eval_add, eval_mul, eval_mul, hp, hev0 p]
      rcases k with j | d₀
      · have hpX0 : pderiv (Sum.inr c) (tangNormalSubst M_u M_w (MvPolynomial.X (Sum.inl j))) =
            0 := by
          dsimp only [tangNormalSubst]; rw [aeval_X, Sum.elim_inl, map_sum]
          simp [pderiv_X]
        rw [hpX0, map_zero, mul_zero, add_zero]
        have hevX0 : eval 0 (tangNormalSubst M_u M_w (MvPolynomial.X (Sum.inl j))) = 0 := by
          rw [hev0]; simp
        rw [hevX0, mul_zero]
        symm; refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [pderiv_mul, eval_add, eval_mul, eval_mul, eval_X, Pi.zero_apply, mul_zero, zero_add]
        simp [pderiv_X]
      · have hpX : pderiv (Sum.inr c) (tangNormalSubst M_u M_w (MvPolynomial.X (Sum.inr d₀))) =
            C (M_w (Pi.single c 1) d₀) := by
          dsimp only [tangNormalSubst]; rw [aeval_X, Sum.elim_inr, map_sum]
          simp [pderiv_X, Pi.single_apply]
        have hevX0 : eval 0 (tangNormalSubst M_u M_w (MvPolynomial.X (Sum.inr d₀))) = 0 := by
          rw [hev0]; simp
        rw [hpX, hevX0, mul_zero, zero_add, eval_C]
        have hsum : (∑ d : Fin 3, M_w (Pi.single c 1) d *
            eval 0 (pderiv (Sum.inr d) (p * MvPolynomial.X (Sum.inr d₀)))) =
            M_w (Pi.single c 1) d₀ * eval 0 p := by
          have hterm : ∀ d : Fin 3,
              eval 0 (pderiv (Sum.inr d) (p * MvPolynomial.X (Sum.inr d₀))) =
                if d = d₀ then eval 0 p else 0 := fun d ↦ by
            rw [pderiv_mul, eval_add, eval_mul, eval_mul, eval_X, Pi.zero_apply, mul_zero, zero_add,
              pderiv_X, Pi.single_apply]
            by_cases hdd : d = d₀
            · subst hdd; simp
            · have hne : (Sum.inr d₀ : Fin 2 ⊕ Fin 3) ≠ Sum.inr d :=
                fun h ↦ hdd (Sum.inr.inj h).symm
              simp [hdd, hne]
          simp_rw [hterm, mul_ite, mul_zero]
          rw [Finset.sum_ite_eq' Finset.univ d₀]
          simp
        rw [hsum, mul_comm]
  refine ⟨hmem_aff, fun b ↦ ?_, fun b i ↦ eval_zero_pderiv_inl_of_mem_affIdeal hX' (hmem_aff b) i,
    fun b c ↦ ?_⟩
  · simpa [aeval_eq_eval] using
      MvPolynomial.mem_vanishingIdeal_iff.mp (hmem_aff b) 0 (zero_mem_affChart hX')
  · dsimp only [tangNormalFrame]
    rw [map_sum, map_sum]
    have hterm : ∀ a : Fin 3,
        eval 0 (pderiv (Sum.inr c) (C (M_w.symm (Pi.single a 1) b) *
          tangNormalSubst M_u M_w (f a))) =
          M_w.symm (Pi.single a 1) b * M_w (Pi.single c 1) a := fun a ↦ by
      rw [pderiv_mul, pderiv_C, zero_mul, zero_add, eval_mul, eval_C, hp_inr_subst]
      have hf_row : (∑ d : Fin 3, M_w (Pi.single c 1) d * eval 0 (pderiv (Sum.inr d) (f a))) =
          M_w (Pi.single c 1) a := by
        simp_rw [hf.2.2.2 a, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ a]; simp
      rw [hf_row]
    simp_rw [hterm]
    have hexp : M_w (Pi.single c 1) =
        ∑ a : Fin 3, M_w (Pi.single c 1) a • Pi.single a (1 : K) := by
      ext a; simp [Pi.single_apply]
    have hinv := congrFun (congrArg M_w.symm hexp) b
    rw [M_w.symm_apply_apply, map_sum, Finset.sum_apply] at hinv
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm (M_w _ _)] at hinv
    rw [← hinv, Pi.single_apply, eq_comm]

/-- Transformation law for `quadJetW` under `tangNormalFrame M_u M_w f`. -/
theorem quadJetW_tangNormalFrame {K : Type*} [Field K]
    (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K))
    {X : Set (ℙ K (Fin 6 → K))} {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K}
    (hf : IsLocalImplicitFrame K X f) (b : Fin 3) :
    let φ_u : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      aeval fun i ↦ ∑ j : Fin 2, C (M_u (Pi.single j 1) i) * MvPolynomial.X j
    quadJetW (tangNormalFrame M_u M_w f) b =
      ∑ a : Fin 3, C (M_w.symm (Pi.single a 1) b) * φ_u (quadJetW f a) := by
  intro φ_u
  have hφ_hom1 : ∀ i : Fin 2, (∑ j : Fin 2,
      C (M_u (Pi.single j 1) i) * MvPolynomial.X j).IsHomogeneous 1 := fun i ↦ by
    change _ ∈ homogeneousSubmodule (Fin 2) K 1
    exact Submodule.sum_mem _ fun j _ ↦ (isHomogeneous_X K j).C_mul _
  have hφ_isHom : ∀ {d : ℕ} {Q : MvPolynomial (Fin 2) K},
      Q.IsHomogeneous d → (φ_u Q).IsHomogeneous d := by
    intro d Q hQ
    classical
    rw [Q.as_sum, map_sum]
    change _ ∈ homogeneousSubmodule (Fin 2) K d
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hprod : (∏ i : Fin 2, (∑ j : Fin 2,
        C (M_u (Pi.single j 1) i) * MvPolynomial.X j) ^ s i).IsHomogeneous (∑ i : Fin 2, s i) := by
      have hstep : ∀ S : Finset (Fin 2),
          (∏ i ∈ S, (∑ j : Fin 2,
            C (M_u (Pi.single j 1) i) * MvPolynomial.X j) ^ s i).IsHomogeneous (∑ i ∈ S, s i) :=
        fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simpa using isHomogeneous_one (Fin 2) K
          | insert i T hiT ih =>
            rw [Finset.prod_insert hiT, Finset.sum_insert hiT]
            have hi := (hφ_hom1 i).pow (s i); rw [one_mul] at hi
            exact hi.mul ih
      exact hstep Finset.univ
    have hds : ∑ i : Fin 2, s i = d := by
      have hd := hQ (mem_support_iff.mp hs)
      rw [Finsupp.weight_apply] at hd
      have hsum : (s.sum fun i c ↦ c • (1 : Fin 2 → ℕ) i) = ∑ i : Fin 2, s i := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp
      omega
    rw [hds] at hprod
    exact hprod.C_mul _
  let z0 : Fin 3 → MvPolynomial (Fin 2) K := 0
  have hcomp_eq : ∀ a : Fin 3,
      aeval (Sum.elim MvPolynomial.X z0) (tangNormalSubst M_u M_w (f a)) =
        φ_u (aeval (Sum.elim MvPolynomial.X z0) (f a)) := fun a ↦ by
    have hhom : (aeval (Sum.elim MvPolynomial.X z0)).comp (tangNormalSubst M_u M_w) =
        φ_u.comp (aeval (Sum.elim MvPolynomial.X z0)) :=
      MvPolynomial.algHom_ext fun k ↦ by
        rcases k with i | c
        · simp [tangNormalSubst, φ_u]
        · simp [tangNormalSubst, z0]
    exact AlgHom.congr_fun hhom (f a)
  have hhom2_φ : ∀ a : Fin 3,
      MvPolynomial.homogeneousComponent 2 (φ_u (aeval (Sum.elim MvPolynomial.X z0) (f a))) =
        φ_u (MvPolynomial.homogeneousComponent 2 (aeval (Sum.elim MvPolynomial.X z0) (f a))) :=
    fun a ↦ by
      let g0 := aeval (Sum.elim MvPolynomial.X z0) (f a)
      have hg0_min : HasMinDeg 2 g0 := by
        have h := hasMinDeg_neg (hasMinDeg_jetW_two hf 1 a)
        rw [jetW_succ, jetW_zero, show (0 : Fin 3 → MvPolynomial (Fin 2) K) a = 0 from rfl,
          zero_sub, neg_neg] at h
        exact h
      have hrem3 : HasMinDeg 3 (g0 - MvPolynomial.homogeneousComponent 2 g0) := by
        rw [hasMinDeg_iff_homogeneousComponent]
        intro d hd; rw [map_sub]
        by_cases hd2 : d = 2
        · subst hd2; ext s; simp only [MvPolynomial.coeff_sub,
            MvPolynomial.coeff_homogeneousComponent]; split_ifs <;> simp
        · rw [(hasMinDeg_iff_homogeneousComponent 2 g0).mp hg0_min d (by omega), zero_sub,
            neg_eq_zero]
          ext s; have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
          rw [MvPolynomial.coeff_homogeneousComponent, hz0]
          split_ifs with hs
          · by_contra hc0
            have h2 := MvPolynomial.homogeneousComponent_isHomogeneous 2 g0 hc0
            change (s.sum fun _ e ↦ e) = d at hs
            rw [Finsupp.weight_apply,
              show (s.sum fun l e ↦ e • (1 : Fin 2 → ℕ) l) = s.sum fun _ e ↦ e by simp] at h2
            omega
          · rfl
      have hφ_rem3 : HasMinDeg 3 (φ_u (g0 - MvPolynomial.homogeneousComponent 2 g0)) :=
        hasMinDeg_aeval (fun i ↦ (hasMinDeg_one_iff_eval_zero _).mpr (by simp)) hrem3
      have hsplit : φ_u g0 = φ_u (MvPolynomial.homogeneousComponent 2 g0) +
          φ_u (g0 - MvPolynomial.homogeneousComponent 2 g0) := by rw [← map_add]; congr 1; abel
      change MvPolynomial.homogeneousComponent 2 (φ_u g0) =
        φ_u (MvPolynomial.homogeneousComponent 2 g0)
      rw [hsplit, map_add,
        MvPolynomial.homogeneousComponent_of_mem
          (hφ_isHom (MvPolynomial.homogeneousComponent_isHomogeneous 2 g0)),
        ite_eq_left rfl, (hasMinDeg_iff_homogeneousComponent 3 _).mp hφ_rem3 2 (by decide),
        add_zero]
  change -MvPolynomial.homogeneousComponent 2
    (aeval (Sum.elim MvPolynomial.X z0) (tangNormalFrame M_u M_w f b)) = _
  dsimp only [tangNormalFrame]
  rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, ← MvPolynomial.smul_eq_C_mul,
    LinearMap.map_smul_of_tower, hcomp_eq, hhom2_φ, MvPolynomial.smul_eq_C_mul]
  change _ = C _ * φ_u (-MvPolynomial.homogeneousComponent 2 (aeval (Sum.elim MvPolynomial.X z0) _))
  rw [map_neg]
  ring

end TangentialNormalTransform

section QuadraticNormalizations

/-- Origin Hessian determinant $(\partial_0^2 Q)(0)(\partial_1^2 Q)(0) -
((\partial_0 \partial_1 Q)(0))^2$ of $Q \in K[u_0, u_1]$. -/
@[expose]
noncomputable def hessDet2 {K : Type*} [CommRing K] (Q : MvPolynomial (Fin 2) K) : K :=
  eval 0 (pderiv 0 (pderiv 0 Q)) * eval 0 (pderiv 1 (pderiv 1 Q)) -
    eval 0 (pderiv 0 (pderiv 1 Q)) ^ 2

/-- `hessDet2` vanishes at $0$. -/
@[simp]
theorem hessDet2_zero {K : Type*} [CommRing K] : hessDet2 (0 : MvPolynomial (Fin 2) K) = 0 := by
  simp [hessDet2]

/-- Explicit expansion of any homogeneous degree-$2$ polynomial in $K[u_0, u_1]$ in characteristic
zero via its second partial derivatives at the origin. -/
theorem eq_quadForm_of_isHomogeneous_two {K : Type*} [Field K] [CharZero K]
    {Q : MvPolynomial (Fin 2) K} (hQ : Q.IsHomogeneous 2) :
    Q = C (2⁻¹ * eval 0 (pderiv 0 (pderiv 0 Q))) * MvPolynomial.X 0 ^ 2 +
      C (eval 0 (pderiv 0 (pderiv 1 Q))) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      C (2⁻¹ * eval 0 (pderiv 1 (pderiv 1 Q))) * MvPolynomial.X 1 ^ 2 := by
  let R : MvPolynomial (Fin 2) K :=
    C (2⁻¹ * eval 0 (pderiv 0 (pderiv 0 Q))) * MvPolynomial.X 0 ^ 2 +
      C (eval 0 (pderiv 0 (pderiv 1 Q))) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      C (2⁻¹ * eval 0 (pderiv 1 (pderiv 1 Q))) * MvPolynomial.X 1 ^ 2
  have hR_hom : R.IsHomogeneous 2 := by
    have h00 : (MvPolynomial.X (R := K) (0 : Fin 2) ^ 2).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X K (0 : Fin 2)).pow 2
    have h01 : (MvPolynomial.X (R := K) (0 : Fin 2) * MvPolynomial.X 1).IsHomogeneous 2 :=
      (isHomogeneous_X K 0).mul (isHomogeneous_X K 1)
    have h11 : (MvPolynomial.X (R := K) (1 : Fin 2) ^ 2).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X K (1 : Fin 2)).pow 2
    change R ∈ homogeneousSubmodule (Fin 2) K 2
    dsimp only [R]
    rw [mul_assoc]
    exact Submodule.add_mem _ (Submodule.add_mem _ (h00.C_mul _) (h01.C_mul _)) (h11.C_mul _)
  have hdiff_hom : (Q - R).IsHomogeneous 2 := hQ.sub hR_hom
  have hmin2 : HasMinDeg 2 (Q - R) := by
    rw [hasMinDeg_iff_homogeneousComponent]
    intro d hd; ext s
    have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
    rw [MvPolynomial.coeff_homogeneousComponent, hz0]
    split_ifs with hs
    · by_contra hc0
      have h2 := hdiff_hom hc0
      change (s.sum fun _ e ↦ e) = d at hs
      rw [Finsupp.weight_apply] at h2
      have hsum : (s.sum fun i c ↦ c • (1 : Fin 2 → ℕ) i) = s.sum fun _ e ↦ e := by simp
      rw [hsum] at h2; omega
    · rfl
  have hp_comm : eval 0 (pderiv 1 (pderiv 0 Q)) = eval 0 (pderiv 0 (pderiv 1 Q)) := by
    have hcomm : ∀ P : MvPolynomial (Fin 2) K, pderiv 1 (pderiv 0 P) = pderiv 0 (pderiv 1 P) :=
      fun P ↦ by
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p k hp =>
          fin_cases k <;>
            simp only [pderiv_mul, pderiv_X, Pi.single_apply, Fin.isValue, Fin.zero_eta,
              Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte, map_add, mul_one, mul_zero,
              add_zero, hp]
    rw [hcomm]
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hp2_0 : ∀ i j : Fin 2, eval 0 (pderiv j (pderiv i (Q - R))) = 0 := by
    intro i j
    rw [map_sub, map_sub, map_sub]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [R, Fin.zero_eta, Fin.mk_one];
        simp only [map_add, pderiv_mul, pderiv_C, pderiv_X, Pi.single_apply, Fin.isValue,
          zero_ne_one, one_ne_zero, ↓reduceIte, pow_two, eval_mul, eval_C, eval_X,
          Pi.zero_apply, map_one, mul_one, mul_zero, zero_mul, add_zero, zero_add,
          hp_comm];
        field_simp [h2ne]; ring)
  have h0 : eval 0 (Q - R) = 0 :=
    (hasMinDeg_one_iff_eval_zero _).mp (hasMinDeg_mono (by decide) hmin2)
  have hp1_0 : ∀ i : Fin 2, eval 0 (pderiv i (Q - R)) = 0 := fun i ↦
    (hasMinDeg_one_iff_eval_zero _).mp (hasMinDeg_pderiv i hmin2)
  have hmin3 : HasMinDeg 3 (Q - R) :=
    hasMinDeg_succ_of_pderiv h0 fun i ↦
      hasMinDeg_succ_of_pderiv (hp1_0 i) fun j ↦ (hasMinDeg_one_iff_eval_zero _).mpr (hp2_0 i j)
  have hhom2_zero := (hasMinDeg_iff_homogeneousComponent 3 (Q - R)).mp hmin3 2 (by decide)
  rw [MvPolynomial.homogeneousComponent_of_mem hdiff_hom, ite_eq_left rfl] at hhom2_zero
  exact sub_eq_zero.mp hhom2_zero

private def linearEquiv2 {K : Type*} [Field K] (a b c d : K) (hdet : a * d - b * c ≠ 0) :
    (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun v := ![a * v 0 + b * v 1, c * v 0 + d * v 1]
  invFun w := ![(a * d - b * c)⁻¹ * (d * w 0 - b * w 1),
    (a * d - b * c)⁻¹ * (-c * w 0 + a * w 1)]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring
  left_inv x := by
    have hinv : (a * d - b * c)⁻¹ * (a * d - b * c) = 1 := inv_mul_cancel₀ hdet
    ext i; fin_cases i
    · change (a * d - b * c)⁻¹ * (d * (a * x 0 + b * x 1) - b * (c * x 0 + d * x 1)) = x 0
      linear_combination x 0 * hinv
    · change (a * d - b * c)⁻¹ * (-c * (a * x 0 + b * x 1) + a * (c * x 0 + d * x 1)) = x 1
      linear_combination x 1 * hinv
  right_inv x := by
    have hinv : (a * d - b * c)⁻¹ * (a * d - b * c) = 1 := inv_mul_cancel₀ hdet
    ext i; fin_cases i
    · change a * ((a * d - b * c)⁻¹ * (d * x 0 - b * x 1)) +
        b * ((a * d - b * c)⁻¹ * (-c * x 0 + a * x 1)) = x 0
      linear_combination x 0 * hinv
    · change c * ((a * d - b * c)⁻¹ * (d * x 0 - b * x 1)) +
        d * ((a * d - b * c)⁻¹ * (-c * x 0 + a * x 1)) = x 1
      linear_combination x 1 * hinv

private noncomputable def matrixToLinearEquiv3 {K : Type*} [Field K]
    (A : Matrix (Fin 3) (Fin 3) K) (hdet : A.det ≠ 0) :
    (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
  have hinj : Function.Injective (Matrix.mulVecLin A) := fun x y hxy ↦ by
    have h0 : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  LinearEquiv.ofBijective (Matrix.mulVecLin A)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Normal-coordinate normalization when `sffQuadRank K f = 2`: transforms $(q_0, q_1, q_2)$ so
$q'_0, q'_1$ are linearly independent and $q'_2 = 0$. -/
theorem exists_tangNormal_quadJetW_rank_two {K : Type*} [Field K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (hrk : sffQuadRank K f = 2) :
    ∃ (X' : Set (ℙ K (Fin 6 → K))) (f' : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K),
      IsNormalizedSeveriAtOrigin K X' ∧ IsLocalImplicitFrame K X' f' ∧
      LinearIndependent K ![quadJetW f' 0, quadJetW f' 1] ∧ quadJetW f' 2 = 0 := by
  let U := Submodule.span K (Set.range (quadJetW f))
  let comb : (Fin 3 → K) →ₗ[K] U :=
    { toFun := fun α ↦ ⟨∑ a : Fin 3, α a • quadJetW f a,
        Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)⟩
      map_add' := fun _ _ ↦ by ext1; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext1; simp [Finset.smul_sum, mul_smul] }
  have hsurj : LinearMap.range comb = ⊤ := eq_top_iff.mpr fun ⟨Q, hQU⟩ _ ↦ by
    change Q ∈ Submodule.span K (Set.range (quadJetW f)) at hQU
    rw [← Fintype.range_linearCombination] at hQU
    obtain ⟨α, hα⟩ := hQU
    exact ⟨α, Subtype.ext (by simpa [comb, Fintype.linearCombination_apply] using hα)⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker comb
  rw [hsurj, finrank_top, show Module.finrank K U = 2 from hrk, Module.finrank_fin_fun] at hrn
  have hker_dim : Module.finrank K ↥(LinearMap.ker comb) = 1 := by omega
  have : Module.Free K ↥(LinearMap.ker comb) := Module.Free.of_divisionRing K _
  obtain ⟨bk⟩ : Nonempty (Module.Basis (Fin 1) K ↥(LinearMap.ker comb)) :=
    ⟨Module.finBasisOfFinrankEq K _ hker_dim⟩
  obtain ⟨C_sub, hC⟩ := Submodule.exists_isCompl (LinearMap.ker comb)
  have hC_dim : Module.finrank K C_sub = 2 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq C_sub (LinearMap.ker comb)
    rw [hC.symm.sup_eq_top, hC.symm.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun,
      hker_dim] at hs
    omega
  have : Module.Free K C_sub := Module.Free.of_divisionRing K C_sub
  obtain ⟨bc⟩ : Nonempty (Module.Basis (Fin 2) K C_sub) := ⟨Module.finBasisOfFinrankEq K _ hC_dim⟩
  let cols : Fin 3 → Fin 3 → K := ![(bc 0).1, (bc 1).1, (bk 0).1]
  have hcols_li : LinearIndependent K cols := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have hg01 : g 0 • (bc 0).1 + g 1 • (bc 1).1 ∈ C_sub :=
      C_sub.add_mem (C_sub.smul_mem _ (bc 0).2) (C_sub.smul_mem _ (bc 1).2)
    have hgk : -(g 2 • (bk 0).1) ∈ LinearMap.ker comb :=
      (LinearMap.ker comb).neg_mem ((LinearMap.ker comb).smul_mem _ (bk 0).2)
    have heq : g 0 • (bc 0).1 + g 1 • (bc 1).1 = -(g 2 • (bk 0).1) :=
      eq_neg_of_add_eq_zero_left hg
    have hmem_bot : g 0 • (bc 0).1 + g 1 • (bc 1).1 ∈ C_sub ⊓ LinearMap.ker comb :=
      ⟨hg01, heq ▸ hgk⟩
    rw [hC.symm.inf_eq_bot, Submodule.mem_bot] at hmem_bot
    have hbc_sum : ∑ i : Fin 2, ![g 0, g 1] i • bc i = 0 := Subtype.ext (by
      rw [Fin.sum_univ_two]; simpa using hmem_bot)
    have hg01_zero := Fintype.linearIndependent_iff.mp bc.linearIndependent ![g 0, g 1] hbc_sum
    have hg0 : g 0 = 0 := hg01_zero 0
    have hg1 : g 1 = 0 := hg01_zero 1
    have hbk_zero : ∑ i : Fin 1, ![g 2] i • bk i = 0 := Subtype.ext (by
      rw [Fin.sum_univ_one]
      simpa [hg0, hg1] using neg_eq_zero.mp (heq.symm.trans hmem_bot))
    have hg2 : g 2 = 0 := Fintype.linearIndependent_iff.mp bk.linearIndependent ![g 2] hbk_zero 0
    intro j; fin_cases j <;> assumption
  let M_mat : Matrix (Fin 3) (Fin 3) K := Matrix.of fun b a ↦ cols b a
  have hM_li : LinearIndependent K M_mat.row := hcols_li
  have hM_det : M_mat.det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp hM_li)
  let M_inv_equiv : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := matrixToLinearEquiv3 M_mat hM_det
  let M_w := M_inv_equiv.symm
  let X' := Projectivization.map (tangNormalEquiv (.refl K _) M_w).symm.toLinearMap
    (tangNormalEquiv (.refl K _) M_w).symm.injective '' X
  let f' := tangNormalFrame (.refl K _) M_w f
  have hquad_b : ∀ b : Fin 3, quadJetW f' b = ∑ a : Fin 3, cols b a • quadJetW f a := fun b ↦ by
    rw [quadJetW_tangNormalFrame (.refl K _) M_w hf b]
    have hφ_id : (aeval fun i : Fin 2 ↦ ∑ j : Fin 2,
        C ((LinearEquiv.refl K (Fin 2 → K)) (Pi.single j 1) i) * MvPolynomial.X j) =
        AlgHom.id K (MvPolynomial (Fin 2) K) :=
      MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [Pi.single_apply]
    rw [hφ_id]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hentry : M_w.symm (Pi.single a 1) b = cols b a := by
      change (M_mat *ᵥ Pi.single a 1) b = cols b a
      simp [M_mat, mulVec, dotProduct, Pi.single_apply]
    rw [hentry, AlgHom.id_apply, MvPolynomial.smul_eq_C_mul]
  refine ⟨X', f', isNormalizedSeveriAtOrigin_tangNormalEquiv _ _ hX,
    isLocalImplicitFrame_tangNormalFrame _ _ hX hf, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have hc' : c 0 • quadJetW f' 0 + c 1 • quadJetW f' 1 = 0 := hc
    rw [hquad_b 0, hquad_b 1] at hc'
    have hker_mem : c 0 • (bc 0).1 + c 1 • (bc 1).1 ∈ LinearMap.ker comb := by
      rw [LinearMap.mem_ker]; ext1
      change ∑ a : Fin 3, (c 0 * (bc 0).1 a + c 1 * (bc 1).1 a) • quadJetW f a = 0
      simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      exact hc'
    have hC_mem : c 0 • (bc 0).1 + c 1 • (bc 1).1 ∈ C_sub :=
      C_sub.add_mem (C_sub.smul_mem _ (bc 0).2) (C_sub.smul_mem _ (bc 1).2)
    have hbot : c 0 • (bc 0).1 + c 1 • (bc 1).1 = 0 := by
      have hm : c 0 • (bc 0).1 + c 1 • (bc 1).1 ∈ C_sub ⊓ LinearMap.ker comb := ⟨hC_mem, hker_mem⟩
      rwa [hC.symm.inf_eq_bot, Submodule.mem_bot] at hm
    have hbc0 : ∑ i : Fin 2, c i • bc i = 0 := Subtype.ext (by
      rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
        Submodule.coe_zero]
      exact hbot)
    exact Fintype.linearIndependent_iff.mp bc.linearIndependent c hbc0
  · rw [hquad_b 2]
    exact congrArg Subtype.val (LinearMap.mem_ker.mp (bk 0).2)

/-- Normalization to $(u_0 u_1, 0, 0)$ over an algebraically closed field when
`sffQuadRank K f = 1` and some `quadJetW f c₀` has `hessDet2 ≠ 0`. -/
theorem exists_tangNormal_quadJetW_mul {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (hrk : sffQuadRank K f = 1) {c₀ : Fin 3} (hdet : hessDet2 (quadJetW f c₀) ≠ 0) :
    ∃ (X' : Set (ℙ K (Fin 6 → K))) (f' : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K),
      IsNormalizedSeveriAtOrigin K X' ∧ IsLocalImplicitFrame K X' f' ∧
      quadJetW f' 0 = MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      quadJetW f' 1 = 0 ∧ quadJetW f' 2 = 0 := by
  let q := quadJetW f c₀
  have hq_ne0 : q ≠ 0 := fun h0 ↦ hdet (by change hessDet2 q = 0; rw [h0, hessDet2_zero])
  let U := Submodule.span K (Set.range (quadJetW f))
  have : FiniteDimensional K ↥U :=
    FiniteDimensional.span_of_finite K (Set.finite_range (quadJetW f))
  have hqU : q ∈ U := Submodule.subset_span ⟨c₀, rfl⟩
  have hspan_q : Submodule.span K {q} = U := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hqU)) ?_
    rw [finrank_span_singleton hq_ne0, show Module.finrank K U = 1 from hrk]
  have hprop : ∀ a : Fin 3, ∃ γ : K, quadJetW f a = γ • q := fun a ↦ by
    have hm : quadJetW f a ∈ Submodule.span K {q} := hspan_q.symm ▸ Submodule.subset_span ⟨a, rfl⟩
    obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨γ, hγ.symm⟩
  choose γ hγ using hprop
  have hγ_c₀ : γ c₀ = 1 := by
    have h := hγ c₀
    have hsub : (γ c₀ - 1) • q = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hq_ne0)
  -- First normalize M_w so quadJetW = ![q, 0, 0]
  let perm : Fin 3 ≃ Fin 3 := Equiv.swap 0 c₀
  let M_w1_inv : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun v b ↦
        ![v (perm 0), v (perm 1) - γ (perm 1) * v (perm 0),
          v (perm 2) - γ (perm 2) * v (perm 0)] b
      invFun := fun u d ↦
        ![u 0, u 1 + γ (perm 1) * u 0, u 2 + γ (perm 2) * u 0] (perm d)
      map_add' := fun x y ↦ by ext b; fin_cases b <;> simp <;> ring
      map_smul' := fun r x ↦ by ext b; fin_cases b <;> simp [smul_eq_mul] <;> ring
      left_inv := fun x ↦ by
        ext d; dsimp only [perm]; fin_cases c₀ <;> fin_cases d <;> simp [Equiv.swap_apply_def]
      right_inv := fun y ↦ by
        ext b; dsimp only [perm]; fin_cases c₀ <;> fin_cases b <;> simp [Equiv.swap_apply_def] }
  let X₁ := Projectivization.map (tangNormalEquiv (.refl K _) M_w1_inv.symm).symm.toLinearMap
    (tangNormalEquiv (.refl K _) M_w1_inv.symm).symm.injective '' X
  let f₁ := tangNormalFrame (.refl K _) M_w1_inv.symm f
  have hX₁ : IsNormalizedSeveriAtOrigin K X₁ :=
    isNormalizedSeveriAtOrigin_tangNormalEquiv (.refl K _) M_w1_inv.symm hX
  have hf₁ : IsLocalImplicitFrame K X₁ f₁ :=
    isLocalImplicitFrame_tangNormalFrame (.refl K _) M_w1_inv.symm hX hf
  have hφ_id : (aeval fun i : Fin 2 ↦ ∑ j : Fin 2,
      C ((LinearEquiv.refl K (Fin 2 → K)) (Pi.single j 1) i) * MvPolynomial.X j) =
      AlgHom.id K (MvPolynomial (Fin 2) K) :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [Pi.single_apply]
  have hsum_γ : ∀ k : Fin 3,
      (∑ a : Fin 3,
        ((Pi.single a 1 : Fin 3 → K) k - γ k * (Pi.single a 1 : Fin 3 → K) c₀) * γ a) = 0 :=
    fun k ↦ by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib,
        Finset.sum_eq_single k (fun a _ ha ↦ by simp [Pi.single_eq_of_ne ha.symm]) (by simp),
        Finset.sum_eq_single c₀ (fun a _ ha ↦ by simp [Pi.single_eq_of_ne ha.symm]) (by simp)]
      simp [hγ_c₀]
  have hq₁ : quadJetW f₁ 0 = q ∧ quadJetW f₁ 1 = 0 ∧ quadJetW f₁ 2 = 0 := by
    have hjb : ∀ b : Fin 3, quadJetW f₁ b =
        ∑ a : Fin 3, C (M_w1_inv (Pi.single a 1) b) * quadJetW f a := fun b ↦ by
      have h := quadJetW_tangNormalFrame (.refl K _) M_w1_inv.symm hf b
      dsimp only at h; rwa [hφ_id] at h
    have hperm0 : perm 0 = c₀ := Equiv.swap_apply_left 0 c₀
    refine ⟨?_, ?_, ?_⟩
    · rw [hjb 0]
      simp only [M_w1_inv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, hperm0, Pi.single_apply]
      rw [Finset.sum_eq_single c₀ (fun a _ hac ↦ by simp [hac.symm]) (by simp)]
      simp [q]
    · rw [hjb 1]
      have hterm : ∀ a : Fin 3, C (M_w1_inv (Pi.single a 1) 1) * quadJetW f a =
          C (((Pi.single a 1 : Fin 3 → K) (perm 1) -
            γ (perm 1) * (Pi.single a 1 : Fin 3 → K) c₀) * γ a) * q := fun a ↦ by
        rw [hγ a, MvPolynomial.smul_eq_C_mul, map_mul, mul_assoc]
        congr 2
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, hsum_γ (perm 1), map_zero, zero_mul]
    · rw [hjb 2]
      have hterm : ∀ a : Fin 3, C (M_w1_inv (Pi.single a 1) 2) * quadJetW f a =
          C (((Pi.single a 1 : Fin 3 → K) (perm 2) -
            γ (perm 2) * (Pi.single a 1 : Fin 3 → K) c₀) * γ a) * q := fun a ↦ by
        rw [hγ a, MvPolynomial.smul_eq_C_mul, map_mul, mul_assoc]
        congr 2
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, hsum_γ (perm 2), map_zero, zero_mul]
  -- Now transform q = a X 0 ^ 2 + b X 0 * X 1 + c X 1 ^ 2 with 4ac - b^2 ≠ 0 into X 0 * X 1
  obtain ⟨a, b, c, hq_exp, hdisc_eq⟩ : ∃ a b c : K,
      q = C a * MvPolynomial.X 0 ^ 2 + C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
        C c * MvPolynomial.X 1 ^ 2 ∧
      4 * a * c - b ^ 2 = hessDet2 q := by
    refine ⟨2⁻¹ * eval 0 (pderiv 0 (pderiv 0 q)), eval 0 (pderiv 0 (pderiv 1 q)),
      2⁻¹ * eval 0 (pderiv 1 (pderiv 1 q)),
      eq_quadForm_of_isHomogeneous_two (isHomogeneous_two_quadJetW f c₀), ?_⟩
    dsimp only [hessDet2]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2]; ring
  have hdisc : 4 * a * c - b ^ 2 ≠ 0 := by rwa [hdisc_eq]
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := by rw [ha0] at hdisc; simpa using hdisc
    let M_u := linearEquiv2 b⁻¹ (-b⁻¹ * c) 0 1 (by simp [hb0])
    let X₂ := Projectivization.map (tangNormalEquiv M_u (.refl K _)).symm.toLinearMap
      (tangNormalEquiv M_u (.refl K _)).symm.injective '' X₁
    let f₂ := tangNormalFrame M_u (.refl K _) f₁
    refine ⟨X₂, f₂, isNormalizedSeveriAtOrigin_tangNormalEquiv _ _ hX₁,
      isLocalImplicitFrame_tangNormalFrame _ _ hX₁ hf₁, ?_, ?_, ?_⟩
    · rw [quadJetW_tangNormalFrame M_u (.refl K _) hf₁ 0]
      simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply, Pi.single_apply, Fin.sum_univ_three,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, map_one, map_zero, one_mul, zero_mul, add_zero,
        hq₁.1, hq_exp, ha0, map_add, map_mul, map_pow, aeval_C, MvPolynomial.algebraMap_eq,
        aeval_X, Fin.sum_univ_two]
      dsimp only [M_u, linearEquiv2]
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.single_apply, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add, map_zero, map_one, map_neg, map_mul]
      have hb_inv : C b * C b⁻¹ = (1 : MvPolynomial (Fin 2) K) := by
        rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
      linear_combination (MvPolynomial.X 0 * MvPolynomial.X 1 - C c * MvPolynomial.X 1 ^ 2) * hb_inv
    · rw [quadJetW_tangNormalFrame M_u (.refl K _) hf₁ 1, Fin.sum_univ_three]
      simp [hq₁.2.1]
    · rw [quadJetW_tangNormalFrame M_u (.refl K _) hf₁ 2, Fin.sum_univ_three]
      simp [hq₁.2.2]
  · obtain ⟨δ, hδ_sq⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c) (by decide : 0 < 2)
    have hδ0 : δ ≠ 0 := fun h0 ↦ hdisc (by
      rw [h0, zero_pow two_ne_zero] at hδ_sq; linear_combination hδ_sq)
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    let r₁ := (2 * a)⁻¹ * (-b + δ)
    let r₂ := (2 * a)⁻¹ * (-b - δ)
    have hr_diff : r₂ - r₁ ≠ 0 := by
      have heq : r₂ - r₁ = -(a⁻¹ * δ) := by dsimp only [r₁, r₂]; field_simp [ha0, h2ne]; ring
      rw [heq]; exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha0) hδ0)
    -- Substitute u₀ = r₁ u'₀ + r₂ u'₁, u₁ = u'₀ + u'₁ so q becomes -(δ² / a) u'₀ u'₁.
    let s_scale := -a⁻¹ * δ ^ 2
    have hs_ne0 : s_scale ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha0)) (pow_ne_zero 2 hδ0)
    have hdet_u : r₁ * 1 - r₂ * 1 ≠ 0 := by
      rw [mul_one, mul_one, ← neg_ne_zero, neg_sub]; exact hr_diff
    let M_u := linearEquiv2 r₁ r₂ 1 1 hdet_u
    let M_w_inv : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
      { toFun := fun v ↦ ![s_scale⁻¹ * v 0, v 1, v 2]
        invFun := fun v ↦ ![s_scale * v 0, v 1, v 2]
        map_add' := fun x y ↦ by ext k; fin_cases k <;> simp; ring
        map_smul' := fun r x ↦ by ext k; fin_cases k <;> simp [smul_eq_mul]; ring
        left_inv := fun x ↦ by ext k; fin_cases k <;> simp [mul_inv_cancel_left₀ hs_ne0]
        right_inv := fun x ↦ by ext k; fin_cases k <;> simp [inv_mul_cancel_left₀ hs_ne0] }
    let X₂ := Projectivization.map (tangNormalEquiv M_u M_w_inv.symm).symm.toLinearMap
      (tangNormalEquiv M_u M_w_inv.symm).symm.injective '' X₁
    let f₂ := tangNormalFrame M_u M_w_inv.symm f₁
    refine ⟨X₂, f₂, isNormalizedSeveriAtOrigin_tangNormalEquiv _ _ hX₁,
      isLocalImplicitFrame_tangNormalFrame _ _ hX₁ hf₁, ?_, ?_, ?_⟩
    · rw [quadJetW_tangNormalFrame M_u M_w_inv.symm hf₁ 0]
      simp only [LinearEquiv.symm_symm, Fin.sum_univ_three, hq₁.1, hq₁.2.1, hq₁.2.2, map_zero,
        mul_zero, add_zero]
      have hw0 : M_w_inv (Pi.single 0 1) 0 = s_scale⁻¹ := by simp [M_w_inv]
      rw [hw0, hq_exp]
      simp only [map_add, map_mul, map_pow, aeval_C, MvPolynomial.algebraMap_eq, aeval_X,
        Fin.sum_univ_two, M_u, linearEquiv2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, Fin.isValue, one_ne_zero,
        zero_ne_one, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      have hc00 : a * r₁ ^ 2 + b * r₁ + c = 0 := by
        dsimp only [r₁]; field_simp [ha0, h2ne]; linear_combination hδ_sq
      have hc11 : a * r₂ ^ 2 + b * r₂ + c = 0 := by
        dsimp only [r₂]; field_simp [ha0, h2ne]; linear_combination hδ_sq
      have hc01 : 2 * a * r₁ * r₂ + b * (r₁ + r₂) + 2 * c = s_scale := by
        dsimp only [r₁, r₂, s_scale]; field_simp [ha0, h2ne]; linear_combination hδ_sq
      trans C (s_scale⁻¹ * (a * r₁ ^ 2 + b * r₁ + c)) * MvPolynomial.X 0 ^ 2 +
          C (s_scale⁻¹ * (2 * a * r₁ * r₂ + b * (r₁ + r₂) + 2 * c)) *
            MvPolynomial.X 0 * MvPolynomial.X 1 +
          C (s_scale⁻¹ * (a * r₂ ^ 2 + b * r₂ + c)) * MvPolynomial.X 1 ^ 2
      · simp only [map_add, map_mul, map_pow, map_ofNat, map_one]; ring
      · rw [hc00, hc01, hc11, mul_zero, inv_mul_cancel₀ hs_ne0, map_zero, map_one]; ring
    · rw [quadJetW_tangNormalFrame M_u M_w_inv.symm hf₁ 1, Fin.sum_univ_three]
      simp [M_w_inv, hq₁.2.1]
    · rw [quadJetW_tangNormalFrame M_u M_w_inv.symm hf₁ 2, Fin.sum_univ_three]
      simp [M_w_inv, hq₁.2.2]

/-- Normalization to $(u_0^2, 0, 0)$ when `sffQuadRank K f = 1` and `hessDet2 = 0` on
$\mathrm{span}_K\{q_0, q_1, q_2\}$. -/
theorem exists_tangNormal_quadJetW_sq {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (hrk : sffQuadRank K f = 1) (hdet0 : ∀ c : Fin 3, hessDet2 (quadJetW f c) = 0) :
    ∃ (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K))
      (f' : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K),
      e (Pi.single 0 1) = Pi.single 0 1 ∧
      let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
      IsNormalizedSeveriAtOrigin K X' ∧ IsLocalImplicitFrame K X' f' ∧
      quadJetW f' 0 = MvPolynomial.X 0 ^ 2 ∧
      quadJetW f' 1 = 0 ∧ quadJetW f' 2 = 0 := by
  have hex_ne : ∃ c₀ : Fin 3, quadJetW f c₀ ≠ 0 := by
    by_contra hall0; push Not at hall0
    have hbot : Submodule.span K (Set.range (quadJetW f)) = ⊥ :=
      Submodule.span_eq_bot.mpr (by rintro _ ⟨c, rfl⟩; exact hall0 c)
    change Module.finrank K ↥(Submodule.span K (Set.range (quadJetW f))) = 1 at hrk
    rw [hbot, finrank_bot] at hrk; omega
  obtain ⟨c₀, hq_ne0⟩ := hex_ne
  let q := quadJetW f c₀
  let U := Submodule.span K (Set.range (quadJetW f))
  have : FiniteDimensional K ↥U :=
    FiniteDimensional.span_of_finite K (Set.finite_range (quadJetW f))
  have hqU : q ∈ U := Submodule.subset_span ⟨c₀, rfl⟩
  have hspan_q : Submodule.span K {q} = U := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hqU)) ?_
    rw [finrank_span_singleton hq_ne0, show Module.finrank K U = 1 from hrk]
  have hprop : ∀ a : Fin 3, ∃ γ : K, quadJetW f a = γ • q := fun a ↦ by
    have hm : quadJetW f a ∈ Submodule.span K {q} := hspan_q.symm ▸ Submodule.subset_span ⟨a, rfl⟩
    obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨γ, hγ.symm⟩
  choose γ hγ using hprop
  have hγ_c₀ : γ c₀ = 1 := by
    have hsub : (γ c₀ - 1) • q = 0 := by rw [sub_smul, one_smul, ← hγ c₀, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hq_ne0)
  let perm : Fin 3 ≃ Fin 3 := Equiv.swap 0 c₀
  obtain ⟨a, b, c, hq_exp, hdisc_eq⟩ : ∃ a b c : K,
      q = C a * MvPolynomial.X 0 ^ 2 + C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
        C c * MvPolynomial.X 1 ^ 2 ∧
      4 * a * c - b ^ 2 = hessDet2 q := by
    refine ⟨2⁻¹ * eval 0 (pderiv 0 (pderiv 0 q)), eval 0 (pderiv 0 (pderiv 1 q)),
      2⁻¹ * eval 0 (pderiv 1 (pderiv 1 q)),
      eq_quadForm_of_isHomogeneous_two (isHomogeneous_two_quadJetW f c₀), ?_⟩
    dsimp only [hessDet2]; have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2]; ring
  have hdisc0 : 4 * a * c - b ^ 2 = 0 := hdisc_eq.trans (hdet0 c₀)
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  -- Choose M_u and scalar s_w ≠ 0 so φ_u q = s_w • X 0 ^ 2
  have hex_uw : ∃ (M_u : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) (s_w : K), s_w ≠ 0 ∧
      (aeval fun i ↦ ∑ j : Fin 2, C (M_u (Pi.single j 1) i) * MvPolynomial.X j) q =
        C s_w * MvPolynomial.X 0 ^ 2 := by
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := sq_eq_zero_iff.mp (by linear_combination -hdisc0 + 4 * c * ha0)
      have hc_ne0 : c ≠ 0 := fun hc0 ↦ hq_ne0 (by change q = 0; simp [hq_exp, ha0, hb0, hc0])
      refine ⟨linearEquiv2 0 1 1 0 (by norm_num), c, hc_ne0, ?_⟩
      rw [hq_exp, ha0, hb0]
      simp [linearEquiv2, Fin.sum_univ_two, Pi.single_apply]
    · have hdet1 : (1 : K) * 1 - -(2 * a)⁻¹ * b * 0 ≠ 0 := by
        rw [mul_one, mul_zero, sub_zero]; exact one_ne_zero
      refine ⟨linearEquiv2 1 (-(2 * a)⁻¹ * b) 0 1 hdet1, a, ha0, ?_⟩
      rw [hq_exp]
      simp only [map_add, map_mul, map_pow, aeval_C, MvPolynomial.algebraMap_eq, aeval_X,
        Fin.sum_univ_two, linearEquiv2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, Fin.isValue, one_ne_zero,
        zero_ne_one, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      have hc11 : a * (-(2 * a)⁻¹ * b) ^ 2 + b * (-(2 * a)⁻¹ * b) + c = 0 := by
        field_simp [ha0, h2ne]; linear_combination hdisc0
      have hc01 : 2 * a * (-(2 * a)⁻¹ * b) + b = 0 := by field_simp [ha0, h2ne]; ring
      trans C a * MvPolynomial.X 0 ^ 2 +
          C (2 * a * (-(2 * a)⁻¹ * b) + b) * MvPolynomial.X 0 * MvPolynomial.X 1 +
          C (a * (-(2 * a)⁻¹ * b) ^ 2 + b * (-(2 * a)⁻¹ * b) + c) * MvPolynomial.X 1 ^ 2
      · simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero]; ring
      · rw [hc01, hc11, map_zero]; ring
  obtain ⟨M_u, s_w, hs_w, hφq⟩ := hex_uw
  let M_w1_inv : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun v b ↦
        ![v (perm 0), v (perm 1) - γ (perm 1) * v (perm 0),
          v (perm 2) - γ (perm 2) * v (perm 0)] b
      invFun := fun u d ↦
        ![u 0, u 1 + γ (perm 1) * u 0, u 2 + γ (perm 2) * u 0] (perm d)
      map_add' := fun x y ↦ by ext b; fin_cases b <;> simp <;> ring
      map_smul' := fun r x ↦ by ext b; fin_cases b <;> simp [smul_eq_mul] <;> ring
      left_inv := fun x ↦ by
        ext d; dsimp only [perm]; fin_cases c₀ <;> fin_cases d <;> simp [Equiv.swap_apply_def]
      right_inv := fun y ↦ by
        ext b; dsimp only [perm]; fin_cases c₀ <;> fin_cases b <;> simp [Equiv.swap_apply_def] }
  let scale_w_inv : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun v ↦ ![s_w⁻¹ * v 0, v 1, v 2]
      invFun := fun v ↦ ![s_w * v 0, v 1, v 2]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp; ring
      map_smul' := fun r x ↦ by ext k; fin_cases k <;> simp [smul_eq_mul]; ring
      left_inv := fun x ↦ by ext k; fin_cases k <;> simp [mul_inv_cancel_left₀ hs_w]
      right_inv := fun x ↦ by ext k; fin_cases k <;> simp [inv_mul_cancel_left₀ hs_w] }
  let M_w_inv : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := M_w1_inv.trans scale_w_inv
  let e := tangNormalEquiv M_u M_w_inv.symm
  have he0 : e (Pi.single 0 1) = Pi.single 0 1 := tangNormalEquiv_single_zero_one M_u M_w_inv.symm
  have hsum_γ : ∀ k : Fin 3,
      (∑ a : Fin 3,
        ((Pi.single a 1 : Fin 3 → K) k - γ k * (Pi.single a 1 : Fin 3 → K) c₀) * γ a) = 0 :=
    fun k ↦ by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib,
        Finset.sum_eq_single k (fun a _ ha ↦ by simp [Pi.single_eq_of_ne ha.symm]) (by simp),
        Finset.sum_eq_single c₀ (fun a _ ha ↦ by simp [Pi.single_eq_of_ne ha.symm]) (by simp)]
      simp [hγ_c₀]
  have hperm0 : perm 0 = c₀ := Equiv.swap_apply_left 0 c₀
  have hw0 : ∀ a : Fin 3,
      M_w_inv (Pi.single a 1) 0 = s_w⁻¹ * (Pi.single a 1 : Fin 3 → K) c₀ := fun a ↦ by
    simp [M_w_inv, scale_w_inv, M_w1_inv, hperm0]
  have hw1 : ∀ a : Fin 3, M_w_inv (Pi.single a 1) 1 =
      (Pi.single a 1 : Fin 3 → K) (perm 1) - γ (perm 1) * (Pi.single a 1 : Fin 3 → K) c₀ :=
    fun a ↦ by simp [M_w_inv, scale_w_inv, M_w1_inv, hperm0]
  have hw2 : ∀ a : Fin 3, M_w_inv (Pi.single a 1) 2 =
      (Pi.single a 1 : Fin 3 → K) (perm 2) - γ (perm 2) * (Pi.single a 1 : Fin 3 → K) c₀ :=
    fun a ↦ by simp [M_w_inv, scale_w_inv, M_w1_inv, hperm0]
  refine ⟨e, tangNormalFrame M_u M_w_inv.symm f, he0,
    isNormalizedSeveriAtOrigin_tangNormalEquiv _ _ hX,
    isLocalImplicitFrame_tangNormalFrame _ _ hX hf, ?_, ?_, ?_⟩
  · rw [quadJetW_tangNormalFrame M_u M_w_inv.symm hf 0]
    simp only [LinearEquiv.symm_symm, hw0]
    rw [Finset.sum_eq_single c₀ (fun a _ hac ↦ by simp [Pi.single_eq_of_ne hac.symm]) (by simp)]
    simp only [Pi.single_eq_same, mul_one, show quadJetW f c₀ = q from rfl, hφq, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ hs_w, map_one, one_mul]
  · rw [quadJetW_tangNormalFrame M_u M_w_inv.symm hf 1]
    simp only [LinearEquiv.symm_symm]
    have hterm : ∀ a : Fin 3, C (M_w_inv (Pi.single a 1) 1) *
        (aeval fun i ↦ ∑ j : Fin 2, C (M_u (Pi.single j 1) i) * MvPolynomial.X j)
          (quadJetW f a) =
        C (((Pi.single a 1 : Fin 3 → K) (perm 1) -
          γ (perm 1) * (Pi.single a 1 : Fin 3 → K) c₀) * γ a) * (C s_w * MvPolynomial.X 0 ^ 2) :=
      fun a ↦ by
        rw [hw1 a, hγ a, MvPolynomial.smul_eq_C_mul, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
          hφq, ← mul_assoc, ← map_mul]
    simp_rw [hterm, ← Finset.sum_mul, ← map_sum, hsum_γ (perm 1), map_zero, zero_mul]
  · rw [quadJetW_tangNormalFrame M_u M_w_inv.symm hf 2]
    simp only [LinearEquiv.symm_symm]
    have hterm : ∀ a : Fin 3, C (M_w_inv (Pi.single a 1) 2) *
        (aeval fun i ↦ ∑ j : Fin 2, C (M_u (Pi.single j 1) i) * MvPolynomial.X j)
          (quadJetW f a) =
        C (((Pi.single a 1 : Fin 3 → K) (perm 2) -
          γ (perm 2) * (Pi.single a 1 : Fin 3 → K) c₀) * γ a) * (C s_w * MvPolynomial.X 0 ^ 2) :=
      fun a ↦ by
        rw [hw2 a, hγ a, MvPolynomial.smul_eq_C_mul, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
          hφq, ← mul_assoc, ← map_mul]
    simp_rw [hterm, ← Finset.sum_mul, ← map_sum, hsum_γ (perm 2), map_zero, zero_mul]

/-- Normal-coordinate normalization when `sffQuadRank K f = 3`: transforms $(q_0, q_1, q_2)$ onto
the standard quadratic monomial basis $(u_0^2, u_0 u_1, u_1^2)$. -/
theorem exists_tangNormal_quadJetW_rank_three {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    (hrk : sffQuadRank K f = 3) :
    ∃ (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K))
      (f' : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K),
      e (Pi.single 0 1) = Pi.single 0 1 ∧
      (∀ z : Fin 6 → K, z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 ↔
        (e z) 3 = 0 ∧ (e z) 4 = 0 ∧ (e z) 5 = 0) ∧
      let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
      IsNormalizedSeveriAtOrigin K X' ∧ IsLocalImplicitFrame K X' f' ∧
      quadJetW f' 0 = MvPolynomial.X 0 ^ 2 ∧
      quadJetW f' 1 = MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      quadJetW f' 2 = MvPolynomial.X 1 ^ 2 := by
  let stdQ : Fin 3 → MvPolynomial (Fin 2) K :=
    ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]
  let coordMap : MvPolynomial (Fin 2) K →ₗ[K] (Fin 3 → K) :=
    { toFun := fun Q ↦ ![2⁻¹ * eval 0 (pderiv 0 (pderiv 0 Q)),
        eval 0 (pderiv 0 (pderiv 1 Q)), 2⁻¹ * eval 0 (pderiv 1 (pderiv 1 Q))]
      map_add' := fun _ _ ↦ by ext b; fin_cases b <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext b; fin_cases b <;> simp [smul_eq_mul] <;> ring }
  let H2 := homogeneousSubmodule (Fin 2) K 2
  have hinj_H2 : Function.Injective (coordMap.domRestrict H2) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨Q, hQH⟩ hker
    rw [Submodule.mem_bot]; ext1; change Q = 0
    have h0 : 2⁻¹ * eval 0 (pderiv 0 (pderiv 0 Q)) = 0 := congrFun (LinearMap.mem_ker.mp hker) 0
    have h1 : eval 0 (pderiv 0 (pderiv 1 Q)) = 0 := congrFun (LinearMap.mem_ker.mp hker) 1
    have h2 : 2⁻¹ * eval 0 (pderiv 1 (pderiv 1 Q)) = 0 := congrFun (LinearMap.mem_ker.mp hker) 2
    rw [eq_quadForm_of_isHomogeneous_two hQH, h0, h1, h2]; simp
  let M_mat : Matrix (Fin 3) (Fin 3) K := Matrix.of fun a b ↦ coordMap (quadJetW f a) b
  have hM_li : LinearIndependent K M_mat.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hQ0 : ∑ a : Fin 3, g a • quadJetW f a = 0 := by
      have hmem : ∑ a : Fin 3, g a • quadJetW f a ∈ H2 :=
        H2.sum_mem fun a _ ↦ H2.smul_mem _ (isHomogeneous_two_quadJetW f a)
      have hcm : coordMap (∑ a : Fin 3, g a • quadJetW f a) = 0 := by
        rw [map_sum]; ext b
        simpa [M_mat, Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun hg b
      have hd : coordMap.domRestrict H2 ⟨_, hmem⟩ = coordMap.domRestrict H2 0 := by
        rw [map_zero]; exact hcm
      exact congrArg Subtype.val (hinj_H2 hd)
    let U := Submodule.span K (Set.range (quadJetW f))
    let comb : (Fin 3 → K) →ₗ[K] U :=
      { toFun := fun α ↦ ⟨∑ a : Fin 3, α a • quadJetW f a,
          U.sum_mem fun a _ ↦ U.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)⟩
        map_add' := fun _ _ ↦ by ext1; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext1; simp [Finset.smul_sum, mul_smul] }
    have hsurj : LinearMap.range comb = ⊤ := eq_top_iff.mpr fun ⟨Q, hQU⟩ _ ↦ by
      change Q ∈ Submodule.span K (Set.range (quadJetW f)) at hQU
      rw [← Fintype.range_linearCombination] at hQU
      obtain ⟨α, hα⟩ := hQU
      exact ⟨α, Subtype.ext (by simpa [comb, Fintype.linearCombination_apply] using hα)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker comb
    rw [hsurj, finrank_top, show Module.finrank K U = 3 from hrk, Module.finrank_fin_fun] at hrn
    have hker_bot : LinearMap.ker comb = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hg_ker : g ∈ LinearMap.ker comb := LinearMap.mem_ker.mpr (Subtype.ext hQ0)
    rw [hker_bot, Submodule.mem_bot] at hg_ker
    intro i; exact congrFun hg_ker i
  have hM_det : M_mat.det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp hM_li)
  let M_w : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := matrixToLinearEquiv3 M_mat hM_det
  let e := tangNormalEquiv (.refl K _) M_w
  have he0 : e (Pi.single 0 1) = Pi.single 0 1 := tangNormalEquiv_single_zero_one (.refl K _) M_w
  have he_T : ∀ z : Fin 6 → K, z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 ↔
      (e z) 3 = 0 ∧ (e z) 4 = 0 ∧ (e z) 5 = 0 := fun z ↦ by
    constructor
    · rintro ⟨h3, h4, h5⟩
      have hw0 : (![z 3, z 4, z 5] : Fin 3 → K) = 0 := by ext c; fin_cases c <;> simp [h3, h4, h5]
      exact ⟨by simp [e, tangNormalEquiv, hw0], by simp [e, tangNormalEquiv, hw0],
        by simp [e, tangNormalEquiv, hw0]⟩
    · rintro ⟨h3, h4, h5⟩
      have hMw0 : M_w ![z 3, z 4, z 5] = 0 := by
        ext c; fin_cases c
        · exact h3
        · exact h4
        · exact h5
      have hw0 : (![z 3, z 4, z 5] : Fin 3 → K) = 0 := M_w.map_eq_zero_iff.mp hMw0
      exact ⟨congrFun hw0 0, congrFun hw0 1, congrFun hw0 2⟩
  have hφ_id : (aeval fun i : Fin 2 ↦ ∑ j : Fin 2,
      C ((LinearEquiv.refl K (Fin 2 → K)) (Pi.single j 1) i) * MvPolynomial.X j) =
      AlgHom.id K (MvPolynomial (Fin 2) K) :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [Pi.single_apply]
  have hjb : ∀ b : Fin 3, quadJetW (tangNormalFrame (.refl K _) M_w f) b = stdQ b := fun b ↦ by
    rw [quadJetW_tangNormalFrame (.refl K _) M_w hf b]
    rw [hφ_id]
    have hsum_eq : ∑ a : Fin 3, C (M_w.symm (Pi.single a 1) b) * (AlgHom.id K _) (quadJetW f a) =
        ∑ d : Fin 3, C (∑ a : Fin 3, M_w.symm (Pi.single a 1) b * coordMap (quadJetW f a) d) *
          stdQ d := by
      have hexp_a : ∀ a : Fin 3, (AlgHom.id K _) (quadJetW f a) =
          C (coordMap (quadJetW f a) 0) * stdQ 0 +
          C (coordMap (quadJetW f a) 1) * stdQ 1 +
          C (coordMap (quadJetW f a) 2) * stdQ 2 := fun a ↦ by
        rw [AlgHom.id_apply]
        change quadJetW f a =
          _ + C (coordMap (quadJetW f a) 1) * (MvPolynomial.X 0 * MvPolynomial.X 1) + _
        rw [← mul_assoc (C _) (MvPolynomial.X 0) (MvPolynomial.X 1)]
        exact eq_quadForm_of_isHomogeneous_two (isHomogeneous_two_quadJetW f a)
      simp_rw [hexp_a]
      simp only [Fin.sum_univ_three, map_add, map_mul]
      ring
    rw [hsum_eq]
    have horth : ∀ d : Fin 3,
        (∑ a : Fin 3, M_w.symm (Pi.single a 1) b * coordMap (quadJetW f a) d) =
          if d = b then 1 else 0 := fun d ↦ by
      have hexp : M_w (Pi.single d 1) =
          ∑ a : Fin 3, coordMap (quadJetW f a) d • Pi.single a (1 : K) := by
        ext a
        change (M_mat *ᵥ Pi.single d 1) a = _
        simp [M_mat, mulVec, dotProduct, Pi.single_apply]
      have hinv := congrFun (congrArg M_w.symm hexp) b
      rw [M_w.symm_apply_apply, map_sum, Finset.sum_apply] at hinv
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm (coordMap _ _)] at hinv
      rw [← hinv, Pi.single_apply]
      by_cases hdb : d = b
      · subst hdb; simp
      · simp [hdb, Ne.symm hdb]
    simp_rw [horth]
    fin_cases b <;> simp
  exact ⟨e, tangNormalFrame (.refl K _) M_w f, he0, he_T,
    isNormalizedSeveriAtOrigin_tangNormalEquiv _ _ hX,
    isLocalImplicitFrame_tangNormalFrame _ _ hX hf, hjb 0, hjb 1, hjb 2⟩

end QuadraticNormalizations

end PaperLib.AlgebraicGeometry.ProjectiveSpace
