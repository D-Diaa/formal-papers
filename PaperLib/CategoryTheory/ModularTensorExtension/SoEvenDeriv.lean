/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenCasimir
public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenSemisimple
import TauCeti.Algebra.Lie.HighestWeight.Casimir
import TauCeti.Algebra.Lie.HighestWeight.Decomposition

/-!
# Infinitesimal Quasi-$R$-Matrix, Twist Derivative, and Character Rigidity

This module establishes the bridge between the $t \to 0^+$ infinitesimal derivative of the quantum
quasi-$R$-matrix / ribbon twist and the classical $\mathfrak{so}_{2r}$ Casimir operator:

* `thetaDerivOp_eq_two_smul_splitPos`: the rescaled derivative `thetaDerivOp A B` of the extended
  quasi-$R$-matrix at $t = 0$ equals $2 \cdot \Omega_+$, proved by verifying both satisfy the same
  commutation relation with $E_i \otimes 1 + 1 \otimes E_i$ and matching strict upper-triangular
  support, then applying `MinusculeRep.hwRaise_injective` via double induction.
* `twistDerivOp_eq_classicalCasimirOp`: the rescaled derivative `twistDerivOp L` of the ribbon twist
  `twistWordExt L` at $t = 0$ equals `classicalCasimirOp hr L`.
* `classical_submod_char_eq_of_twistDerivOp_smul`: any classically $(E, F)$-invariant subspace of a
  tensor word with weight support $\le \nu$, top weight multiplicity $1$, and `twistDerivOp L`
  acting by $\langle \nu, \nu + 4\rho \rangle$ has weight-space dimensions equal to
  `classicalChar r hr ν hν`.
-/

public section

namespace CategoryTheory

open scoped TensorProduct
open scoped MonoidalCategory
open PaperLib.CategoryTheory.ModularTensorExtension

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Part 1: Infinitesimal Quasi-$R$-Matrix $\Theta'(0) = 2 \Omega_+$ -/

private lemma thetaDerivOp_eq_smul {r : ℕ} (A B : MinusculeRep r) :
    thetaDerivOp A B = ((4 : ℂ) / (Complex.I * Real.pi)) • entryDeriv (thetaMinPiExt A B) 0 :=
  PaperLib.CategoryTheory.ModularTensorExtension.thetaDerivOp_eq_smul A B

private lemma thetaMinPiExt_eq_conj {r : ℕ} (A B : MinusculeRep r) (t : ℝ) :
    thetaMinPiExt A B t =
      tensorPiEquiv.toLinearMap ∘ₗ MinusculeRep.thetaMinExt A B t ∘ₗ
        tensorPiEquiv.symm.toLinearMap :=
  rfl

private lemma thetaDerivOp_support {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r)
    {a a' : A.idx} {b b' : B.idx}
    (hne : thetaDerivOp A B (Pi.single (a, b) 1) (a', b') ≠ 0) :
    A.wt a' + B.wt b' = A.wt a + B.wt b ∧
      soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 + 8 ≤
        soEvenInner4 (A.wt a').1 (soEvenFourRho r).1 := by
  by_contra hnot
  apply hne
  let c₀ : ℂ := if (a', b') = (a, b) then 1 else 0
  have hIoo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      thetaMinPiExt A B t (Pi.single (a, b) 1) (a', b') = c₀ := by
    intro t htIoo
    have ht : qDiff t ≠ 0 := qDiff_ne_zero_of_Ioo htIoo.1 htIoo.2
    have hr2 : 2 ≤ r := by omega
    let X := A.toSoEvenMod hr2 t ht
    let Y := B.toSoEvenMod hr2 t ht
    let e : X.carrier ⊗[ℂ] Y.carrier ≃ₗ[ℂ] (A.idx × B.idx → ℂ) := tensorPiEquiv
    let x₀ : X.carrier := Pi.single a 1
    let y₀ : Y.carrier := Pi.single b 1
    have heq : thetaMinPiExt A B t (Pi.single (a, b) 1) (a', b') =
        e (SoEvenMod.thetaMap X Y (x₀ ⊗ₜ[ℂ] y₀)) (a', b') := by
      rw [thetaMinPiExt_eq_conj, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, tensorPiEquiv_symm_single,
        MinusculeRep.thetaMinExt_eq_thetaMap A B hr2 t ht]
      rfl
    rw [heq, SoEvenMod.thetaMap_eq_sum_of_ge X Y (le_refl _), LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    rw [Finset.sum_eq_single (0 : Fin r → ℕ)]
    · rw [SoEvenMod.thetaTerm_zero, LinearMap.id_apply]
      change tensorPiEquiv ((Pi.single a (1 : ℂ) : A.idx → ℂ) ⊗ₜ[ℂ]
        (Pi.single b (1 : ℂ) : B.idx → ℂ)) (a', b') = c₀
      rw [tensorPiEquiv_tmul_single]
      simp [c₀, Pi.single_apply]
    · intro ν _ hν0
      rw [SoEvenMod.thetaTerm_def, LinearMap.sum_apply, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [TensorProduct.map_tmul]
      let uA : A.idx → ℂ := wordEval X.opE (lusztigBasis r t ν m) x₀
      let uB : B.idx → ℂ := wordEval Y.opF (lusztigDualBasis r t ν m) y₀
      change tensorPiEquiv (uA ⊗ₜ[ℂ] uB) (a', b') = 0
      rw [tensorPiEquiv_tmul_apply]
      have hpos : 0 < ∑ i : Fin r, ν i := by
        by_contra h
        have h0 : ∑ i : Fin r, ν i = 0 := Nat.eq_zero_of_not_pos h
        apply hν0; funext i
        have hi := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ν j)) (Finset.mem_univ i)
        change ν i = 0; omega
      have hxa : X.wtProj (A.wt a) x₀ = x₀ := by
        change A.wtProj (A.wt a) (Pi.single a 1) = Pi.single a 1
        simp [A.wtProj_single]
      have hyb : Y.wtProj (B.wt b) y₀ = y₀ := by
        change B.wtProj (B.wt b) (Pi.single b 1) = Pi.single b 1
        simp [B.wtProj_single]
      have hEx := SoEvenMod.wordEval_opE_apply_wt X (lusztigBasis r t ν m) hxa
      have hFy := SoEvenMod.wordEval_opF_apply_wt Y (lusztigDualBasis r t ν m) hyb
      by_cases hA : A.wt a' = A.wt a + degWt r ν
      · by_cases hB : B.wt b' = B.wt b - degWt r ν
        · exfalso; apply hnot
          refine ⟨?_, ?_⟩
          · apply Subtype.ext; funext j
            rw [hA, hB]
            change (A.wt a).1 j + (degWt r ν).1 j + ((B.wt b).1 j - (degWt r ν).1 j) =
              (A.wt a).1 j + (B.wt b).1 j
            ring
          · have hht : soEvenInner4 (A.wt a').1 (soEvenFourRho r).1 =
                soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 + 8 * ∑ i : Fin r, (ν i : ℤ) := by
              rw [hA, AddSubgroup.coe_add, soEvenInner4_add_left,
                SoEvenMod.soEvenInner4_degWt_fourRho hr2]
            have hsumZ : (1 : ℤ) ≤ ∑ i : Fin r, (ν i : ℤ) := by
              have hcast : (∑ i : Fin r, (ν i : ℤ)) = ((∑ i : Fin r, ν i : ℕ) : ℤ) := by
                push_cast; rfl
              omega
            omega
        · have hFy0 : uB b' = 0 := by
            have hc := congrFun hFy b'
            change (if B.wt b' = B.wt b - degWt r ν then uB b' else 0) = uB b' at hc
            rw [ite_eq_right hB] at hc
            exact hc.symm
          rw [hFy0, mul_zero]
      · have hEx0 : uA a' = 0 := by
          have hc := congrFun hEx a'
          change (if A.wt a' = A.wt a + degWt r ν then uA a' else 0) = uA a' at hc
          rw [ite_eq_right hA] at hc
          exact hc.symm
        rw [hEx0, zero_mul]
    · intro h0; exact (h0 (SoEvenMod.zero_mem_degBox r _)).elim
  have hall : ∀ t : ℝ, thetaMinPiExt A B t (Pi.single (a, b) 1) (a', b') = c₀ :=
    (isLaurentPiFamily_thetaMinPiExt A B (a', b') (a, b)).eq_of_eq_on_Ioo
      (isLaurentQZeta_const c₀) zero_lt_one hIoo
  rw [thetaDerivOp_eq_smul, LinearMap.smul_apply, Pi.smul_apply, entryDeriv_single_apply]
  have hfun : (fun t : ℝ ↦ thetaMinPiExt A B t (Pi.single (a, b) 1) (a', b')) = fun _ ↦ c₀ :=
    funext hall
  rw [hfun, deriv_const, smul_zero]

private lemma opKExt_single {r : ℕ} (M : MinusculeRep r) (t : ℝ) (i : Fin r) (p : M.idx) :
    M.opKExt t i (Pi.single p 1) =
      qParam t ^ soEvenCartanPair r (M.wt p) i • Pi.single p 1 := by
  change (∑ w ∈ M.wtSupp, qParam t ^ soEvenCartanPair r w i • M.wtProj w) (Pi.single p 1) = _
  rw [LinearMap.sum_apply, Finset.sum_eq_single (M.wt p)]
  · simp [M.wtProj_single]
  · intro w _ hw; simp [M.wtProj_single, hw.symm]
  · intro h; exact (h (Finset.mem_image_of_mem M.wt (Finset.mem_univ p))).elim

private lemma opKInvExt_single {r : ℕ} (M : MinusculeRep r) (t : ℝ) (i : Fin r) (p : M.idx) :
    M.opKInvExt t i (Pi.single p 1) =
      qParam t ^ (-soEvenCartanPair r (M.wt p) i) • Pi.single p 1 := by
  change (∑ w ∈ M.wtSupp, qParam t ^ (-soEvenCartanPair r w i) • M.wtProj w) (Pi.single p 1) = _
  rw [LinearMap.sum_apply, Finset.sum_eq_single (M.wt p)]
  · simp [M.wtProj_single]
  · intro w _ hw; simp [M.wtProj_single, hw.symm]
  · intro h; exact (h (Finset.mem_image_of_mem M.wt (Finset.mem_univ p))).elim

private lemma deriv_qParam_zpow_zero (n : ℤ) :
    deriv (fun t : ℝ ↦ qParam t ^ n) 0 = (n : ℂ) * Real.pi * Complex.I := by
  have hfun : (fun t : ℝ ↦ qParam t ^ n) = fun t : ℝ ↦ qZeta t ^ (4 * n) :=
    funext fun t ↦ (qZeta_zpow_four_mul t n).symm
  rw [hfun, deriv_qZeta_zpow_zero]
  push_cast
  ring

private lemma opKExt_entryDeriv_zero {r : ℕ} (M : MinusculeRep r) (i : Fin r) :
    entryDeriv (fun t ↦ M.opKExt t i) 0 = (Real.pi * Complex.I) • M.opH i := by
  apply (Pi.basisFun ℂ M.idx).ext; intro p; funext q
  simp only [Pi.basisFun_apply, entryDeriv_single_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, M.opH_single]
  have hfun : (fun t : ℝ ↦ M.opKExt t i (Pi.single p 1) q) =
      fun t : ℝ ↦ qParam t ^ soEvenCartanPair r (M.wt p) i *
        (Pi.single p (1 : ℂ) : M.idx → ℂ) q := by
    funext t; rw [opKExt_single, Pi.smul_apply, smul_eq_mul]
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ qParam t ^ soEvenCartanPair r (M.wt p) i) 0 := by
    have h4 : (fun t : ℝ ↦ qParam t ^ soEvenCartanPair r (M.wt p) i) =
        fun t : ℝ ↦ qZeta t ^ (4 * soEvenCartanPair r (M.wt p) i) :=
      funext fun t ↦ (qZeta_zpow_four_mul t _).symm
    rw [h4]
    exact differentiable_qZeta_zpow _ 0
  rw [hfun, deriv_mul_const hdiff, deriv_qParam_zpow_zero]
  ring

private lemma opKInvExt_entryDeriv_zero {r : ℕ} (M : MinusculeRep r) (i : Fin r) :
    entryDeriv (fun t ↦ M.opKInvExt t i) 0 = (-(Real.pi * Complex.I)) • M.opH i := by
  apply (Pi.basisFun ℂ M.idx).ext; intro p; funext q
  simp only [Pi.basisFun_apply, entryDeriv_single_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, M.opH_single]
  have hfun : (fun t : ℝ ↦ M.opKInvExt t i (Pi.single p 1) q) =
      fun t : ℝ ↦ qParam t ^ (-soEvenCartanPair r (M.wt p) i) *
        (Pi.single p (1 : ℂ) : M.idx → ℂ) q := by
    funext t; rw [opKInvExt_single, Pi.smul_apply, smul_eq_mul]
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ qParam t ^ (-soEvenCartanPair r (M.wt p) i)) 0 := by
    have h4 : (fun t : ℝ ↦ qParam t ^ (-soEvenCartanPair r (M.wt p) i)) =
        fun t : ℝ ↦ qZeta t ^ (4 * (-soEvenCartanPair r (M.wt p) i)) :=
      funext fun t ↦ (qZeta_zpow_four_mul t _).symm
    rw [h4]
    exact differentiable_qZeta_zpow _ 0
  rw [hfun, deriv_mul_const hdiff, deriv_qParam_zpow_zero]
  push_cast
  ring

private lemma comm_opE_thetaDerivOp {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) (i : Fin r) :
    (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) ∘ₗ
        thetaDerivOp A B -
      thetaDerivOp A B ∘ₗ
        (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) =
      (8 : ℂ) • kroneckerMap (A.opE i) (B.opH i) := by
  let L : ℝ → (A.idx × B.idx → ℂ) →ₗ[ℂ] (A.idx × B.idx → ℂ) := fun t ↦
    kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i) +
      kroneckerMap (A.opE i) (B.opKInvExt t i)
  let R : ℝ → (A.idx × B.idx → ℂ) →ₗ[ℂ] (A.idx × B.idx → ℂ) := fun t ↦
    kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i) +
      kroneckerMap (A.opE i) (B.opKExt t i)
  have hL_laur : IsLaurentPiFamily L :=
    isLaurentPiFamily_add (isLaurentPiFamily_const _)
      (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _) (isLaurentPiFamily_opKInvExt B i))
  have hR_laur : IsLaurentPiFamily R :=
    isLaurentPiFamily_add (isLaurentPiFamily_const _)
      (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _) (isLaurentPiFamily_opKExt B i))
  have hth_laur : IsLaurentPiFamily (thetaMinPiExt A B) := isLaurentPiFamily_thetaMinPiExt A B
  have hIoo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      L t ∘ₗ thetaMinPiExt A B t = thetaMinPiExt A B t ∘ₗ R t := by
    intro t htIoo
    have ht : qDiff t ≠ 0 := qDiff_ne_zero_of_Ioo htIoo.1 htIoo.2
    have hr2 : 2 ≤ r := by omega
    let X := A.toSoEvenMod hr2 t ht
    let Y := B.toSoEvenMod hr2 t ht
    let e : X.carrier ⊗[ℂ] Y.carrier ≃ₗ[ℂ] (A.idx × B.idx → ℂ) := tensorPiEquiv
    have hint := SoEvenMod.opE_intertwine_thetaMap X Y i
    have hkron : ∀ (f : (A.idx → ℂ) →ₗ[ℂ] (A.idx → ℂ)) (g : (B.idx → ℂ) →ₗ[ℂ] (B.idx → ℂ)),
        tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ tensorPiEquiv.symm.toLinearMap =
          kroneckerMap f g := fun _ _ ↦ rfl
    have hL_eq : ∀ v : A.idx × B.idx → ℂ, L t v = e
        ((TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] _) (Y.opE i) +
          TensorProduct.map (X.opE i) (Y.opKInv i)) (e.symm v)) := by
      intro v
      have h1 : L t v = (kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i) +
          kroneckerMap (A.opE i) (B.opKInvExt t i)) v := rfl
      rw [h1, LinearMap.add_apply, ← hkron, ← hkron]
      change e (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] _) (Y.opE i) (e.symm v)) +
        e (TensorProduct.map (X.opE i) (Y.opKInv i) (e.symm v)) = _
      rw [← map_add]; rfl
    have hR_eq : ∀ v : A.idx × B.idx → ℂ, R t v = e
        ((TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] _) (Y.opE i) +
          TensorProduct.map (X.opE i) (Y.opK i)) (e.symm v)) := by
      intro v
      have h1 : R t v = (kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i) +
          kroneckerMap (A.opE i) (B.opKExt t i)) v := rfl
      rw [h1, LinearMap.add_apply, ← hkron, ← hkron]
      change e (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] _) (Y.opE i) (e.symm v)) +
        e (TensorProduct.map (X.opE i) (Y.opK i) (e.symm v)) = _
      rw [← map_add]; rfl
    have hth_eq : ∀ v : A.idx × B.idx → ℂ, thetaMinPiExt A B t v =
        e (SoEvenMod.thetaMap X Y (e.symm v)) := by
      intro v
      rw [thetaMinPiExt_eq_conj, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        MinusculeRep.thetaMinExt_eq_thetaMap A B hr2 t ht]
      rfl
    apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply]
    rw [hL_eq, hth_eq, hR_eq, hth_eq, e.symm_apply_apply, e.symm_apply_apply]
    congr 1
    exact congrArg (fun φ : _ →ₗ[ℂ] _ ↦ φ (e.symm v)) hint
  have hall : ∀ t : ℝ, L t ∘ₗ thetaMinPiExt A B t = thetaMinPiExt A B t ∘ₗ R t :=
    isLaurentPiFamily_eq_of_eq_on_Ioo (isLaurentPiFamily_comp hL_laur hth_laur)
      (isLaurentPiFamily_comp hth_laur hR_laur) zero_lt_one hIoo
  have hderiv : entryDeriv (fun t ↦ L t ∘ₗ thetaMinPiExt A B t) 0 =
      entryDeriv (fun t ↦ thetaMinPiExt A B t ∘ₗ R t) 0 := by
    congr 1; funext t; exact hall t
  rw [entryDeriv_comp hL_laur hth_laur 0, entryDeriv_comp hth_laur hR_laur 0,
    thetaMinPiExt_zero, LinearMap.comp_id, LinearMap.id_comp] at hderiv
  have hL0 : L 0 = kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i) := by
    simp [L, add_comm]
  have hR0 : R 0 = kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i) := by
    simp [R, add_comm]
  have hLd : entryDeriv L 0 = (-(Real.pi * Complex.I)) • kroneckerMap (A.opE i) (B.opH i) := by
    dsimp only [L]
    rw [entryDeriv_add (isLaurentPiFamily_const _)
      (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _) (isLaurentPiFamily_opKInvExt B i)),
      entryDeriv_const, zero_add,
      entryDeriv_kronecker (isLaurentPiFamily_const _) (isLaurentPiFamily_opKInvExt B i),
      entryDeriv_const, opKInvExt_entryDeriv_zero, kroneckerMap_smul_right]
    have hz : kroneckerMap (0 : (A.idx → ℂ) →ₗ[ℂ] (A.idx → ℂ)) (B.opKInvExt 0 i) = 0 := by
      apply (Pi.basisFun ℂ (A.idx × B.idx)).ext; intro q; funext p
      simp [kroneckerMap_single_apply]
    rw [hz, zero_add]
  have hRd : entryDeriv R 0 = (Real.pi * Complex.I) • kroneckerMap (A.opE i) (B.opH i) := by
    dsimp only [R]
    rw [entryDeriv_add (isLaurentPiFamily_const _)
      (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _) (isLaurentPiFamily_opKExt B i)),
      entryDeriv_const, zero_add,
      entryDeriv_kronecker (isLaurentPiFamily_const _) (isLaurentPiFamily_opKExt B i),
      entryDeriv_const, opKExt_entryDeriv_zero, kroneckerMap_smul_right]
    have hz : kroneckerMap (0 : (A.idx → ℂ) →ₗ[ℂ] (A.idx → ℂ)) (B.opKExt 0 i) = 0 := by
      apply (Pi.basisFun ℂ (A.idx × B.idx)).ext; intro q; funext p
      simp [kroneckerMap_single_apply]
    rw [hz, zero_add]
  rw [hL0, hR0, hLd, hRd] at hderiv
  have hcomm_raw :
      (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) ∘ₗ
          entryDeriv (thetaMinPiExt A B) 0 -
        entryDeriv (thetaMinPiExt A B) 0 ∘ₗ
          (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) =
        ((2 : ℂ) * Real.pi * Complex.I) • kroneckerMap (A.opE i) (B.opH i) := by
    have h1 : (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) ∘ₗ
          entryDeriv (thetaMinPiExt A B) 0 -
        entryDeriv (thetaMinPiExt A B) 0 ∘ₗ
          (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) =
        (Real.pi * Complex.I) • kroneckerMap (A.opE i) (B.opH i) -
          (-(Real.pi * Complex.I)) • kroneckerMap (A.opE i) (B.opH i) := by
      have := congrArg (fun f ↦ f -
        entryDeriv (thetaMinPiExt A B) 0 ∘ₗ
          (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) -
        (-(Real.pi * Complex.I)) • kroneckerMap (A.opE i) (B.opH i)) hderiv
      abel_nf at this ⊢
      exact this
    rw [h1, ← sub_smul]
    congr 1; ring
  rw [thetaDerivOp_eq_smul, LinearMap.comp_smul, LinearMap.smul_comp, ← smul_sub, hcomm_raw,
    smul_smul]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hpi, hI]
  ring

/-- The rescaled derivative `thetaDerivOp A B` of the extended quasi-$R$-matrix at `t = 0` equals
twice the positive-root split Casimir `splitPos hr A B`. -/
theorem thetaDerivOp_eq_two_smul_splitPos {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) :
    thetaDerivOp A B = (2 : ℂ) • splitPos hr A B := by
  let Δ : (A.idx × B.idx → ℂ) →ₗ[ℂ] (A.idx × B.idx → ℂ) :=
    thetaDerivOp A B - (2 : ℂ) • splitPos hr A B
  have hcomm : ∀ i : Fin r,
      (kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _) +
        kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)) ∘ₗ Δ =
      Δ ∘ₗ (kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _) +
        kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)) := by
    intro i
    apply sub_eq_zero.mp
    have h1 := comm_opE_thetaDerivOp hr A B i
    have h2 := comm_opE_two_smul_splitPos hr A B i
    change (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) ∘ₗ
          (thetaDerivOp A B - (2 : ℂ) • splitPos hr A B) -
        (thetaDerivOp A B - (2 : ℂ) • splitPos hr A B) ∘ₗ
          (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) = 0
    rw [LinearMap.comp_sub, LinearMap.sub_comp]
    have hsub : ((kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) ∘ₗ
          thetaDerivOp A B -
        thetaDerivOp A B ∘ₗ
          (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i))) -
      ((kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) ∘ₗ
          ((2 : ℂ) • splitPos hr A B) -
        ((2 : ℂ) • splitPos hr A B) ∘ₗ
          (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i))) = 0 := by
      rw [h1, h2, sub_self]
    abel_nf at hsub ⊢
    exact hsub
  have hsupp : ∀ {a a' : A.idx} {b b' : B.idx},
      Δ (Pi.single (a, b) 1) (a', b') ≠ 0 →
      A.wt a' + B.wt b' = A.wt a + B.wt b ∧
        soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 + 8 ≤
          soEvenInner4 (A.wt a').1 (soEvenFourRho r).1 := by
    intro a a' b b' hne
    by_cases hth : thetaDerivOp A B (Pi.single (a, b) 1) (a', b') ≠ 0
    · exact thetaDerivOp_support hr A B hth
    · push Not at hth
      have hsp : splitPos hr A B (Pi.single (a, b) 1) (a', b') ≠ 0 := by
        intro h0
        apply hne
        simp [Δ, hth, h0]
      exact splitPos_support hr A B hsp
  have hzero : ∀ d : ℕ, ∀ m : ℕ, ∀ (a a' : A.idx) (b b' : B.idx),
      (soEvenInner4 (A.wt a').1 (soEvenFourRho r).1 -
        soEvenInner4 (A.wt a).1 (soEvenFourRho r).1).toNat = d →
      B.wtDepth b = m →
      Δ (Pi.single (a, b) 1) (a', b') = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ihd =>
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro a a' b b' hd hm
        by_cases hgt : soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 + 8 ≤
            soEvenInner4 (A.wt a').1 (soEvenFourRho r).1
        · let z : B.idx → ℂ := fun q ↦ Δ (Pi.single (a, b) 1) (a', q)
          have hz_eq : z = 0 := by
            apply B.hwRaise_injective
            rw [map_zero]
            apply Prod.ext
            · change Δ (Pi.single (a, b) 1) (a', B.pMax) = 0
              by_contra hne
              have hwt := (hsupp hne).1
              have hht_eq : soEvenInner4 (A.wt a').1 (soEvenFourRho r).1 +
                  soEvenInner4 (B.wt B.pMax).1 (soEvenFourRho r).1 =
                  soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 +
                  soEvenInner4 (B.wt b).1 (soEvenFourRho r).1 := by
                rw [← soEvenInner4_add_left, ← soEvenInner4_add_left]
                exact congrArg (fun u : SoEvenWt r ↦ soEvenInner4 u.1 (soEvenFourRho r).1) hwt
              have hmax := B.ht_le_max b
              omega
            · funext i q
              change (B.opE i z) q = 0
              have hopE_z : (B.opE i z) q =
                  (kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)
                    (Δ (Pi.single (a, b) 1))) (a', q) := by
                rw [kroneckerMap_id_opE_apply]
                have hz_exp : z = ∑ b₁ : B.idx, z b₁ • Pi.single b₁ (1 : ℂ) := by
                  funext b₁; simp [Finset.sum_apply, Pi.single_apply]
                conv_lhs => rw [hz_exp, map_sum, Finset.sum_apply]
                refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
                rw [map_smul, Pi.smul_apply, smul_eq_mul]
                have hdef : B.opE i = partialStepOp (B.eStep i) := rfl
                rw [hdef, partialStepOp_single]
                cases B.eStep i b₁ with
                | none => simp
                | some q' =>
                  by_cases hq' : q' = q
                  · subst hq'; simp [z]
                  · simp [hq']
              rw [hopE_z]
              have hc := congrFun (congrArg (fun f : _ →ₗ[ℂ] _ ↦ f (Pi.single (a, b) 1))
                (hcomm i)) (a', q)
              simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
                Pi.add_apply] at hc
              have hL1 : (kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _)
                  (Δ (Pi.single (a, b) 1))) (a', q) = 0 := by
                rw [kroneckerMap_opE_id_apply]
                refine Finset.sum_eq_zero fun a₁ _ ↦ ?_
                split_ifs with hs
                · have hstep := eStep_ht_add (by omega : 2 ≤ r) A hs
                  by_cases hlt : soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 + 8 ≤
                      soEvenInner4 (A.wt a₁).1 (soEvenFourRho r).1
                  · exact ihd _ (by omega) m a a₁ b q rfl hm
                  · by_contra hne; exact hlt (hsupp hne).2
                · rfl
              have hR1 : (Δ (kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _)
                  (Pi.single (a, b) 1))) (a', q) = 0 := by
                rw [kroneckerMap_opE_id_single]
                cases hs : A.eStep i a with
                | none => simp
                | some a₁ =>
                  have hstep := eStep_ht_add (by omega : 2 ≤ r) A hs
                  by_cases hlt : soEvenInner4 (A.wt a₁).1 (soEvenFourRho r).1 + 8 ≤
                      soEvenInner4 (A.wt a').1 (soEvenFourRho r).1
                  · exact ihd _ (by omega) m a₁ a' b q rfl hm
                  · by_contra hne; exact hlt (hsupp hne).2
              have hR2 : (Δ (kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)
                  (Pi.single (a, b) 1))) (a', q) = 0 := by
                rw [kroneckerMap_id_opE_single]
                cases hs : B.eStep i b with
                | none => simp
                | some b₁ =>
                  have hdep := B.wtDepth_eStep_lt (by omega : 2 ≤ r) hs
                  exact ihm _ (hm ▸ hdep) a a' b₁ q hd rfl
              rw [hL1, hR1, hR2, zero_add, add_zero] at hc
              exact hc
          exact congrFun hz_eq b'
        · by_contra hne; exact hgt (hsupp hne).2
  apply sub_eq_zero.mp
  apply (Pi.basisFun ℂ (A.idx × B.idx)).ext; rintro ⟨a, b⟩
  funext ⟨a', b'⟩
  rw [Pi.basisFun_apply]
  exact hzero _ _ a a' b b' rfl rfl

/-! ### Part 2: Double Braiding & Ribbon Twist Derivative Equals Classical Casimir -/

private lemma braidingMinPiExt_eq_comp {r : ℕ} (A B : MinusculeRep r) (t : ℝ) :
    braidingMinPiExt A B t =
      (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap ∘ₗ
        thetaMinPiExt A B t ∘ₗ piMinPiExt A B t :=
  rfl

private lemma braidingLeftWordExt_cons {r : ℕ} (G H : MinusculeRep r)
    (L : List (MinusculeRep r)) (t : ℝ) :
    braidingLeftWordExt G (H :: L) t =
      (reindexLinear (Equiv.prodAssoc H.idx (TensorWordIdx L) G.idx).symm).toLinearMap ∘ₗ
        kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _) (braidingLeftWordExt G L t) ∘ₗ
        (reindexLinear (Equiv.prodAssoc H.idx G.idx (TensorWordIdx L))).toLinearMap ∘ₗ
        kroneckerMap (braidingMinPiExt G H t)
          (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ
        (reindexLinear (Equiv.prodAssoc G.idx H.idx (TensorWordIdx L)).symm).toLinearMap :=
  rfl

private lemma braidingRightWordExt_cons {r : ℕ} (H : MinusculeRep r)
    (L : List (MinusculeRep r)) (G : MinusculeRep r) (t : ℝ) :
    braidingRightWordExt (H :: L) G t =
      (reindexLinear (Equiv.prodAssoc G.idx H.idx (TensorWordIdx L))).toLinearMap ∘ₗ
        kroneckerMap (braidingMinPiExt H G t)
          (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ
        (reindexLinear (Equiv.prodAssoc H.idx G.idx (TensorWordIdx L)).symm).toLinearMap ∘ₗ
        kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _) (braidingRightWordExt L G t) ∘ₗ
        (reindexLinear (Equiv.prodAssoc H.idx (TensorWordIdx L) G.idx)).toLinearMap :=
  rfl

private lemma twistWordExt_cons {r : ℕ} (G : MinusculeRep r)
    (L : List (MinusculeRep r)) (t : ℝ) :
    twistWordExt (G :: L) t =
      braidingRightWordExt L G t ∘ₗ braidingLeftWordExt G L t ∘ₗ
        kroneckerMap
          (qZeta t ^ soEvenInner4 (G.wt G.pMax).1 (G.wt G.pMax + soEvenFourRho r).1 •
            (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _))
          (twistWordExt L t) :=
  rfl

@[simp] lemma braidingMinPiExt_zero {r : ℕ} (A B : MinusculeRep r) :
    braidingMinPiExt A B 0 = (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap := by
  rw [braidingMinPiExt_eq_comp, thetaMinPiExt_zero, piMinPiExt_zero, LinearMap.id_comp,
    LinearMap.comp_id]

@[simp] lemma braidingLeftWordExt_zero {r : ℕ} (G : MinusculeRep r) (L : List (MinusculeRep r)) :
    braidingLeftWordExt G L 0 =
      (reindexLinear (Equiv.prodComm G.idx (TensorWordIdx L))).toLinearMap := by
  induction L with
  | nil => rfl
  | cons H L ih =>
    apply (Pi.basisFun ℂ (G.idx × TensorWordIdx (H :: L))).ext; rintro ⟨g, h, l⟩
    rw [Pi.basisFun_apply, braidingLeftWordExt_cons, ih, braidingMinPiExt_zero]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reindexLinear_single,
      Equiv.prodAssoc_symm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    have h1 : kroneckerMap (reindexLinear (Equiv.prodComm G.idx H.idx)).toLinearMap
        (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) (Pi.single ((g, h), l) 1) =
        Pi.single ((h, g), l) 1 := by
      funext ⟨⟨h', g'⟩, l'⟩
      rw [kroneckerMap_single_apply, LinearEquiv.coe_toLinearMap, reindexLinear_single,
        Equiv.prodComm_apply, Prod.swap_prod_mk, LinearMap.id_apply]
      by_cases heq : ((h', g'), l') = ((h, g), l)
      · rcases Prod.mk.inj heq with ⟨heq', rfl⟩
        rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩; simp
      · have hne : (h', g') ≠ (h, g) ∨ l' ≠ l := by
          by_contra hboth; push Not at hboth; exact heq (Prod.ext hboth.1 hboth.2)
        rcases hne with h1' | h2'
        · simp [h1', heq]
        · simp [h2', heq]
    have h2 : kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _)
        (reindexLinear (Equiv.prodComm G.idx (TensorWordIdx L))).toLinearMap
          (Pi.single (h, g, l) 1) = Pi.single (h, l, g) 1 := by
      funext ⟨h', ⟨l', g'⟩⟩
      rw [kroneckerMap_single_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        reindexLinear_single, Equiv.prodComm_apply, Prod.swap_prod_mk]
      by_cases heq : (h', (l', g')) = (h, (l, g))
      · rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
        rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩; simp
      · have hne : h' ≠ h ∨ (l', g') ≠ (l, g) := by
          by_contra hboth; push Not at hboth; exact heq (Prod.ext hboth.1 hboth.2)
        rcases hne with h1' | h2'
        · simp [h1', heq]
        · simp [h2', heq]
    rw [h1, reindexLinear_single, Equiv.prodAssoc_apply, h2, reindexLinear_single,
      Equiv.prodAssoc_symm_apply]

@[simp] lemma braidingRightWordExt_zero {r : ℕ} (L : List (MinusculeRep r)) (G : MinusculeRep r) :
    braidingRightWordExt L G 0 =
      (reindexLinear (Equiv.prodComm (TensorWordIdx L) G.idx)).toLinearMap := by
  induction L with
  | nil => rfl
  | cons H L ih =>
    apply (Pi.basisFun ℂ (TensorWordIdx (H :: L) × G.idx)).ext; rintro ⟨⟨h, l⟩, g⟩
    rw [Pi.basisFun_apply, braidingRightWordExt_cons, ih, braidingMinPiExt_zero]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reindexLinear_single,
      Equiv.prodAssoc_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    have h1 : kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _)
        (reindexLinear (Equiv.prodComm (TensorWordIdx L) G.idx)).toLinearMap
          (Pi.single (h, l, g) 1) = Pi.single (h, g, l) 1 := by
      funext ⟨h', ⟨g', l'⟩⟩
      rw [kroneckerMap_single_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        reindexLinear_single, Equiv.prodComm_apply, Prod.swap_prod_mk]
      by_cases heq : (h', (g', l')) = (h, (g, l))
      · rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
        rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩; simp
      · have hne : h' ≠ h ∨ (g', l') ≠ (g, l) := by
          by_contra hboth; push Not at hboth; exact heq (Prod.ext hboth.1 hboth.2)
        rcases hne with h1' | h2'
        · simp [h1', heq]
        · simp [h2', heq]
    have h2 : kroneckerMap (reindexLinear (Equiv.prodComm H.idx G.idx)).toLinearMap
        (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) (Pi.single ((h, g), l) 1) =
        Pi.single ((g, h), l) 1 := by
      funext ⟨⟨g', h'⟩, l'⟩
      rw [kroneckerMap_single_apply, LinearEquiv.coe_toLinearMap, reindexLinear_single,
        Equiv.prodComm_apply, Prod.swap_prod_mk, LinearMap.id_apply]
      by_cases heq : ((g', h'), l') = ((g, h), l)
      · rcases Prod.mk.inj heq with ⟨heq', rfl⟩
        rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩; simp
      · have hne : (g', h') ≠ (g, h) ∨ l' ≠ l := by
          by_contra hboth; push Not at hboth; exact heq (Prod.ext hboth.1 hboth.2)
        rcases hne with h1' | h2'
        · simp [h1', heq]
        · simp [h2', heq]
    rw [h1, reindexLinear_single, Equiv.prodAssoc_symm_apply, h2, reindexLinear_single,
      Equiv.prodAssoc_apply]

private lemma prodComm_comp_prodComm {ι κ : Type} :
    (reindexLinear (Equiv.prodComm κ ι)).toLinearMap ∘ₗ
        (reindexLinear (Equiv.prodComm ι κ)).toLinearMap =
      LinearMap.id := by
  ext v ⟨a, b⟩; rfl

private lemma reindexLinear_comp_symm {ι κ : Type} (e : ι ≃ κ) :
    (reindexLinear e).toLinearMap ∘ₗ (reindexLinear e.symm).toLinearMap = LinearMap.id := by
  ext v x; simp [reindexLinear_apply]

private lemma reindexLinear_symm_comp {ι κ : Type} (e : ι ≃ κ) :
    (reindexLinear e.symm).toLinearMap ∘ₗ (reindexLinear e).toLinearMap = LinearMap.id := by
  ext v x; simp [reindexLinear_apply]

@[simp] lemma twistWordExt_zero {r : ℕ} (L : List (MinusculeRep r)) :
    twistWordExt L 0 = LinearMap.id := by
  induction L with
  | nil => rfl
  | cons G L ih =>
    rw [twistWordExt_cons, braidingRightWordExt_zero, braidingLeftWordExt_zero, ih,
      qZeta_zero, one_zpow, one_smul]
    have hid : kroneckerMap (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _)
        (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) = LinearMap.id := by
      apply (Pi.basisFun ℂ (G.idx × TensorWordIdx L)).ext; rintro ⟨g, l⟩
      funext ⟨g', l'⟩
      rw [Pi.basisFun_apply, kroneckerMap_single_apply, LinearMap.id_apply, LinearMap.id_apply,
        LinearMap.id_apply]
      by_cases heq : (g', l') = (g, l)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
      · have hne : g' ≠ g ∨ l' ≠ l := by
          by_contra hboth; push Not at hboth; exact heq (Prod.ext hboth.1 hboth.2)
        rcases hne with h1 | h2
        · simp [h1, heq]
        · simp [h2, heq]
    rw [hid, LinearMap.comp_id, prodComm_comp_prodComm]

private lemma entryDeriv_braidingMinPiExt {r : ℕ} (A B : MinusculeRep r) :
    entryDeriv (braidingMinPiExt A B) 0 =
      (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap ∘ₗ
        (entryDeriv (thetaMinPiExt A B) 0 + entryDeriv (piMinPiExt A B) 0) := by
  have heq : braidingMinPiExt A B = fun t ↦
      (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap ∘ₗ
        (thetaMinPiExt A B t ∘ₗ piMinPiExt A B t) :=
    funext fun t ↦ by rw [braidingMinPiExt_eq_comp]
  rw [heq, entryDeriv_comp (isLaurentPiFamily_const _)
    (isLaurentPiFamily_comp (isLaurentPiFamily_thetaMinPiExt A B)
      (isLaurentPiFamily_piMinPiExt A B)) 0,
    entryDeriv_const, LinearMap.zero_comp, zero_add,
    entryDeriv_comp (isLaurentPiFamily_thetaMinPiExt A B) (isLaurentPiFamily_piMinPiExt A B) 0,
    thetaMinPiExt_zero, piMinPiExt_zero, LinearMap.comp_id, LinearMap.id_comp]

private lemma doubleBraidMinDeriv_eq_two_smul_splitCasimirOp {r : ℕ} (hr : 4 ≤ r)
    (A B : MinusculeRep r) :
    ((4 : ℂ) / (Complex.I * Real.pi)) •
        entryDeriv (fun t ↦ braidingMinPiExt B A t ∘ₗ braidingMinPiExt A B t) 0 =
      (2 : ℂ) • soEvenSplitCasimirOp hr (A.toClassicalLieHom hr) (B.toClassicalLieHom hr) := by
  let c : ℂ := (4 : ℂ) / (Complex.I * Real.pi)
  have hpiA : piDerivOp A B = c • entryDeriv (piMinPiExt A B) 0 := piDerivOp_eq_smul A B
  have hpiB : piDerivOp B A = c • entryDeriv (piMinPiExt B A) 0 := piDerivOp_eq_smul B A
  have hthA : thetaDerivOp A B = c • entryDeriv (thetaMinPiExt A B) 0 :=
    PaperLib.CategoryTheory.ModularTensorExtension.thetaDerivOp_eq_smul A B
  have hthB : thetaDerivOp B A = c • entryDeriv (thetaMinPiExt B A) 0 :=
    PaperLib.CategoryTheory.ModularTensorExtension.thetaDerivOp_eq_smul B A
  rw [entryDeriv_comp (isLaurentPiFamily_braidingMinPiExt B A)
      (isLaurentPiFamily_braidingMinPiExt A B) 0,
    entryDeriv_braidingMinPiExt B A, entryDeriv_braidingMinPiExt A B,
    braidingMinPiExt_zero, braidingMinPiExt_zero]
  have hL : ((reindexLinear (Equiv.prodComm B.idx A.idx)).toLinearMap ∘ₗ
        (entryDeriv (thetaMinPiExt B A) 0 + entryDeriv (piMinPiExt B A) 0)) ∘ₗ
        (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap =
      (reindexLinear (Equiv.prodComm B.idx A.idx)).toLinearMap ∘ₗ
          entryDeriv (thetaMinPiExt B A) 0 ∘ₗ
          (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap +
        (reindexLinear (Equiv.prodComm B.idx A.idx)).toLinearMap ∘ₗ
          entryDeriv (piMinPiExt B A) 0 ∘ₗ
          (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap := by
    simp only [LinearMap.comp_assoc, LinearMap.add_comp, LinearMap.comp_add]
  have hR : (reindexLinear (Equiv.prodComm B.idx A.idx)).toLinearMap ∘ₗ
        ((reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap ∘ₗ
          (entryDeriv (thetaMinPiExt A B) 0 + entryDeriv (piMinPiExt A B) 0)) =
      entryDeriv (thetaMinPiExt A B) 0 + entryDeriv (piMinPiExt A B) 0 := by
    rw [← LinearMap.comp_assoc, prodComm_comp_prodComm, LinearMap.id_comp]
  rw [hL, hR]
  change c • _ = _
  simp only [smul_add]
  rw [← LinearMap.comp_smul, ← LinearMap.smul_comp, ← LinearMap.comp_smul, ← LinearMap.smul_comp,
    ← hthB, ← hpiB, ← hthA, ← hpiA, swap_piDerivOp_swap,
    thetaDerivOp_eq_two_smul_splitPos hr B A, thetaDerivOp_eq_two_smul_splitPos hr A B,
    LinearMap.smul_comp, LinearMap.comp_smul, swap_splitPos_swap hr A B,
    ← splitZero_eq_piDerivOp hr A B, splitCasimirOp_eq_zero_add_pos_add_neg hr A B]
  simp only [smul_add, two_smul]
  abel

private lemma assoc_kronecker_id {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (A : (ι₁ → ℂ) →ₗ[ℂ] (ι₁ → ℂ)) (B : (ι₂ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)) :
    (reindexLinear (Equiv.prodAssoc ι₁ ι₂ ι₃)).toLinearMap ∘ₗ
        kroneckerMap (kroneckerMap A B) (LinearMap.id : (ι₃ → ℂ) →ₗ[ℂ] _) ∘ₗ
        (reindexLinear (Equiv.prodAssoc ι₁ ι₂ ι₃).symm).toLinearMap =
      kroneckerMap A (kroneckerMap B (LinearMap.id : (ι₃ → ℂ) →ₗ[ℂ] _)) := by
  classical
  apply (Pi.basisFun ℂ (ι₁ × ι₂ × ι₃)).ext; rintro ⟨a, b, c⟩
  funext ⟨a', b', c'⟩
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    reindexLinear_single, Equiv.prodAssoc_symm_apply, reindexLinear_apply,
    kroneckerMap_single_apply, LinearMap.id_apply]
  ring

private lemma swapAssoc_id_kronecker {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (A : (ι₁ → ℂ) →ₗ[ℂ] (ι₁ → ℂ)) (C : (ι₃ → ℂ) →ₗ[ℂ] (ι₃ → ℂ)) :
    let F0 : ((ι₂ × ι₁) × ι₃ → ℂ) →ₗ[ℂ] (ι₁ × ι₂ × ι₃ → ℂ) :=
      (reindexLinear (Equiv.prodAssoc ι₁ ι₂ ι₃)).toLinearMap ∘ₗ
        kroneckerMap (reindexLinear (Equiv.prodComm ι₂ ι₁)).toLinearMap
          (LinearMap.id : (ι₃ → ℂ) →ₗ[ℂ] _)
    let E0 : (ι₁ × ι₂ × ι₃ → ℂ) →ₗ[ℂ] ((ι₂ × ι₁) × ι₃ → ℂ) :=
      kroneckerMap (reindexLinear (Equiv.prodComm ι₁ ι₂)).toLinearMap
          (LinearMap.id : (ι₃ → ℂ) →ₗ[ℂ] _) ∘ₗ
        (reindexLinear (Equiv.prodAssoc ι₁ ι₂ ι₃).symm).toLinearMap
    F0 ∘ₗ (reindexLinear (Equiv.prodAssoc ι₂ ι₁ ι₃).symm).toLinearMap ∘ₗ
        kroneckerMap (LinearMap.id : (ι₂ → ℂ) →ₗ[ℂ] _) (kroneckerMap A C) ∘ₗ
        (reindexLinear (Equiv.prodAssoc ι₂ ι₁ ι₃)).toLinearMap ∘ₗ E0 =
      kroneckerMap A (kroneckerMap (LinearMap.id : (ι₂ → ℂ) →ₗ[ℂ] _) C) := by
  classical
  intro F0 E0
  apply (Pi.basisFun ℂ (ι₁ × ι₂ × ι₃)).ext; rintro ⟨a, b, c⟩
  funext ⟨a', b', c'⟩
  have hE : E0 (Pi.single (a, b, c) 1) = Pi.single ((b, a), c) 1 := by
    funext ⟨⟨b₁, a₁⟩, c₁⟩
    simp only [E0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reindexLinear_single,
      Equiv.prodAssoc_symm_apply, kroneckerMap_single_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, LinearMap.id_apply]
    by_cases heq : ((b₁, a₁), c₁) = ((b, a), c)
    · rcases Prod.mk.inj heq with ⟨h1, rfl⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp
    · have hne : (b₁, a₁) ≠ (b, a) ∨ c₁ ≠ c := by
        by_contra hboth; push Not at hboth; exact heq (Prod.ext hboth.1 hboth.2)
      rcases hne with h1 | h2
      · simp [h1, heq]
      · simp [h2, heq]
  have hF : ∀ v : ((ι₂ × ι₁) × ι₃ → ℂ), F0 v (a', b', c') = v ((b', a'), c') := by
    intro v
    have hv : v = ∑ q : (ι₂ × ι₁) × ι₃, v q • Pi.single q (1 : ℂ) := by
      funext q; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single ((b', a'), c')]
    · simp only [F0, map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, reindexLinear_apply, Equiv.prodAssoc_symm_apply,
        kroneckerMap_single_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
        LinearMap.id_apply, Pi.single_eq_same, mul_one]
    · intro q _ hq
      simp only [F0, map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, reindexLinear_apply, Equiv.prodAssoc_symm_apply,
        kroneckerMap_single_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
        LinearMap.id_apply]
      have hne : (b', a') ≠ q.1 ∨ c' ≠ q.2 := by
        by_contra hboth; push Not at hboth
        exact hq (Prod.ext hboth.1.symm hboth.2.symm)
      rcases hne with h1 | h2
      · simp [Pi.single_eq_of_ne h1]
      · simp [Pi.single_eq_of_ne h2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [Pi.basisFun_apply, LinearMap.comp_apply]
  rw [hE]
  simp only [LinearEquiv.coe_toLinearMap, reindexLinear_single, Equiv.prodAssoc_apply]
  rw [hF]
  simp only [reindexLinear_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
    kroneckerMap_single_apply, LinearMap.id_apply]
  ring

private lemma entryDeriv_conj_const {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (A : (ι₂ → ℂ) →ₗ[ℂ] (ι₁ → ℂ)) (B : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ))
    {f : ℝ → (ι₂ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)} (hf : IsLaurentPiFamily f) :
    entryDeriv (fun t ↦ A ∘ₗ f t ∘ₗ B) 0 = A ∘ₗ entryDeriv f 0 ∘ₗ B := by
  rw [entryDeriv_comp (isLaurentPiFamily_const A)
      (isLaurentPiFamily_comp hf (isLaurentPiFamily_const B)) 0,
    entryDeriv_const, LinearMap.zero_comp, zero_add,
    entryDeriv_comp hf (isLaurentPiFamily_const B) 0,
    entryDeriv_const, LinearMap.comp_zero, add_zero]

private lemma splitCasimirOp_eq {r : ℕ} (hr : 4 ≤ r)
    [LieAlgebra.IsKilling ℂ (typeDLie r)]
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ρ₁ : typeDLie r →ₗ⁅ℂ⁆ Module.End ℂ (ι₁ → ℂ))
    (ρ₂ : typeDLie r →ₗ⁅ℂ⁆ Module.End ℂ (ι₂ → ℂ)) :
    let bs := Module.finBasis ℂ (typeDLie r)
    soEvenSplitCasimirOp hr ρ₁ ρ₂ = (soEvenInvFormScale r hr)⁻¹ •
      ∑ k, kroneckerMap (ρ₁ (bs k)) (ρ₂ (TauCeti.killingDualBasis bs k)) :=
  soEvenSplitCasimirOp_eq hr ρ₁ ρ₂

private lemma doubleBraidWordDeriv_eq_two_smul_splitCasimirOp {r : ℕ} (hr : 4 ≤ r)
    (G : MinusculeRep r) (L : List (MinusculeRep r)) :
    ((4 : ℂ) / (Complex.I * Real.pi)) •
        entryDeriv (fun t ↦ braidingRightWordExt L G t ∘ₗ braidingLeftWordExt G L t) 0 =
      (2 : ℂ) • soEvenSplitCasimirOp hr (G.toClassicalLieHom hr)
        (tensorWordClassicalLieHom hr L) := by
  let _ := isKilling_typeDLie r hr
  induction L with
  | nil =>
    have hconst : (fun t : ℝ ↦ braidingRightWordExt [] G t ∘ₗ braidingLeftWordExt G [] t) =
        fun _ ↦ LinearMap.id :=
      funext fun _ ↦ prodComm_comp_prodComm
    rw [hconst, entryDeriv_const, smul_zero]
    symm
    have h0 : soEvenSplitCasimirOp hr (G.toClassicalLieHom hr)
        (tensorWordClassicalLieHom hr []) = 0 := by
      rw [splitCasimirOp_eq]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
      apply (Pi.basisFun ℂ (G.idx × TensorWordIdx ([] : List (MinusculeRep r)))).ext
      intro q; funext p
      rw [Pi.basisFun_apply, kroneckerMap_single_apply]
      change _ * (0 : Module.End ℂ (TensorWordIdx ([] : List (MinusculeRep r)) → ℂ)) _ _ = 0
      simp
    rw [h0, smul_zero]
  | cons H L ih =>
    let α₁ := (reindexLinear (Equiv.prodAssoc G.idx H.idx (TensorWordIdx L))).toLinearMap
    let α₁' := (reindexLinear (Equiv.prodAssoc G.idx H.idx (TensorWordIdx L)).symm).toLinearMap
    let α₂ := (reindexLinear (Equiv.prodAssoc H.idx G.idx (TensorWordIdx L))).toLinearMap
    let α₂' := (reindexLinear (Equiv.prodAssoc H.idx G.idx (TensorWordIdx L)).symm).toLinearMap
    let F : ℝ → ((H.idx × G.idx) × TensorWordIdx L → ℂ) →ₗ[ℂ]
        (G.idx × TensorWordIdx (H :: L) → ℂ) := fun t ↦
      α₁ ∘ₗ kroneckerMap (braidingMinPiExt H G t)
        (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _)
    let E : ℝ → (G.idx × TensorWordIdx (H :: L) → ℂ) →ₗ[ℂ]
        ((H.idx × G.idx) × TensorWordIdx L → ℂ) := fun t ↦
      kroneckerMap (braidingMinPiExt G H t)
        (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ α₁'
    let M : ℝ → ((H.idx × G.idx) × TensorWordIdx L → ℂ) →ₗ[ℂ]
        ((H.idx × G.idx) × TensorWordIdx L → ℂ) := fun t ↦
      α₂' ∘ₗ kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _)
        (braidingRightWordExt L G t ∘ₗ braidingLeftWordExt G L t) ∘ₗ α₂
    have hF_laur : IsLaurentPiFamily F :=
      isLaurentPiFamily_comp (isLaurentPiFamily_const _)
        (isLaurentPiFamily_kronecker (isLaurentPiFamily_braidingMinPiExt H G)
          (isLaurentPiFamily_const _))
    have hE_laur : IsLaurentPiFamily E :=
      isLaurentPiFamily_comp
        (isLaurentPiFamily_kronecker (isLaurentPiFamily_braidingMinPiExt G H)
          (isLaurentPiFamily_const _))
        (isLaurentPiFamily_const _)
    have hM_laur : IsLaurentPiFamily M :=
      isLaurentPiFamily_comp (isLaurentPiFamily_const _)
        (isLaurentPiFamily_comp
          (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _)
            (isLaurentPiFamily_comp (isLaurentPiFamily_braidingRightWordExt L G)
              (isLaurentPiFamily_braidingLeftWordExt G L)))
          (isLaurentPiFamily_const _))
    have hcomp_eq : (fun t ↦ braidingRightWordExt (H :: L) G t ∘ₗ
        braidingLeftWordExt G (H :: L) t) = fun t ↦ F t ∘ₗ (M t ∘ₗ E t) := by
      funext t
      rw [braidingRightWordExt_cons, braidingLeftWordExt_cons]
      have hα3 : (reindexLinear (Equiv.prodAssoc H.idx (TensorWordIdx L) G.idx)).toLinearMap ∘ₗ
          (reindexLinear (Equiv.prodAssoc H.idx (TensorWordIdx L) G.idx).symm).toLinearMap =
          LinearMap.id := reindexLinear_comp_symm _
      calc (α₁ ∘ₗ kroneckerMap (braidingMinPiExt H G t) LinearMap.id ∘ₗ α₂' ∘ₗ
              kroneckerMap LinearMap.id (braidingRightWordExt L G t) ∘ₗ
              (reindexLinear (Equiv.prodAssoc H.idx (TensorWordIdx L) G.idx)).toLinearMap) ∘ₗ
            ((reindexLinear (Equiv.prodAssoc H.idx (TensorWordIdx L) G.idx).symm).toLinearMap ∘ₗ
              kroneckerMap LinearMap.id (braidingLeftWordExt G L t) ∘ₗ α₂ ∘ₗ
              kroneckerMap (braidingMinPiExt G H t) LinearMap.id ∘ₗ α₁')
          = α₁ ∘ₗ kroneckerMap (braidingMinPiExt H G t) LinearMap.id ∘ₗ α₂' ∘ₗ
              kroneckerMap LinearMap.id (braidingRightWordExt L G t) ∘ₗ
              ((reindexLinear (Equiv.prodAssoc H.idx (TensorWordIdx L) G.idx)).toLinearMap ∘ₗ
                (reindexLinear (Equiv.prodAssoc H.idx (TensorWordIdx L) G.idx).symm).toLinearMap) ∘ₗ
              kroneckerMap LinearMap.id (braidingLeftWordExt G L t) ∘ₗ α₂ ∘ₗ
              kroneckerMap (braidingMinPiExt G H t) LinearMap.id ∘ₗ α₁' := by
            simp only [LinearMap.comp_assoc]
        _ = α₁ ∘ₗ kroneckerMap (braidingMinPiExt H G t) LinearMap.id ∘ₗ α₂' ∘ₗ
              (kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _) (braidingRightWordExt L G t) ∘ₗ
                kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _) (braidingLeftWordExt G L t)) ∘ₗ
              α₂ ∘ₗ kroneckerMap (braidingMinPiExt G H t) LinearMap.id ∘ₗ α₁' := by
            rw [hα3, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
        _ = F t ∘ₗ (M t ∘ₗ E t) := by
            rw [kroneckerMap_comp, LinearMap.id_comp]
            simp only [F, M, E, LinearMap.comp_assoc]
    have hM0 : M 0 = LinearMap.id := by
      simp only [M, braidingRightWordExt_zero, braidingLeftWordExt_zero, prodComm_comp_prodComm]
      have hid : kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _)
          (LinearMap.id : (G.idx × TensorWordIdx L → ℂ) →ₗ[ℂ] _) = LinearMap.id := by
        apply (Pi.basisFun ℂ (H.idx × G.idx × TensorWordIdx L)).ext; rintro ⟨h, g, l⟩
        funext ⟨h', g', l'⟩
        rw [Pi.basisFun_apply, kroneckerMap_single_apply, LinearMap.id_apply, LinearMap.id_apply,
          LinearMap.id_apply]
        by_cases heq : (h', (g', l')) = (h, (g, l))
        · rcases Prod.mk.inj heq with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp
        · have hne : h' ≠ h ∨ (g', l') ≠ (g, l) := by
            by_contra hboth; push Not at hboth; exact heq (Prod.ext hboth.1 hboth.2)
          rcases hne with h1 | h2
          · simp [h1, heq]
          · simp [h2, heq]
      rw [hid, LinearMap.id_comp]
      exact reindexLinear_symm_comp _
    have hFE : (fun t ↦ F t ∘ₗ E t) = fun t ↦
        α₁ ∘ₗ kroneckerMap (braidingMinPiExt H G t ∘ₗ braidingMinPiExt G H t)
          (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ α₁' := by
      funext t
      simp only [F, E, LinearMap.comp_assoc]
      have hmid : kroneckerMap (braidingMinPiExt H G t)
            (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ
          kroneckerMap (braidingMinPiExt G H t)
            (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ α₁' =
          kroneckerMap (braidingMinPiExt H G t ∘ₗ braidingMinPiExt G H t)
            (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ α₁' := by
        rw [← LinearMap.comp_assoc, kroneckerMap_comp, LinearMap.id_comp]
      rw [hmid]
    have hderiv_split : entryDeriv (fun t ↦ F t ∘ₗ (M t ∘ₗ E t)) 0 =
        entryDeriv (fun t ↦ F t ∘ₗ E t) 0 + F 0 ∘ₗ entryDeriv M 0 ∘ₗ E 0 := by
      rw [entryDeriv_comp hF_laur (isLaurentPiFamily_comp hM_laur hE_laur) 0,
        entryDeriv_comp hM_laur hE_laur 0, entryDeriv_comp hF_laur hE_laur 0,
        hM0, LinearMap.id_comp, LinearMap.comp_add]
      abel
    have hterm1 : ((4 : ℂ) / (Complex.I * Real.pi)) • entryDeriv (fun t ↦ F t ∘ₗ E t) 0 =
        α₁ ∘ₗ kroneckerMap
          ((2 : ℂ) • soEvenSplitCasimirOp hr (G.toClassicalLieHom hr) (H.toClassicalLieHom hr))
          (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ α₁' := by
      rw [hFE, entryDeriv_conj_const α₁ α₁'
          (isLaurentPiFamily_kronecker
            (isLaurentPiFamily_comp (isLaurentPiFamily_braidingMinPiExt H G)
              (isLaurentPiFamily_braidingMinPiExt G H))
            (isLaurentPiFamily_const _)),
        entryDeriv_kronecker
          (isLaurentPiFamily_comp (isLaurentPiFamily_braidingMinPiExt H G)
            (isLaurentPiFamily_braidingMinPiExt G H))
          (isLaurentPiFamily_const _) 0,
        entryDeriv_const]
      have hz : kroneckerMap (braidingMinPiExt H G 0 ∘ₗ braidingMinPiExt G H 0)
          (0 : (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)) = 0 := by
        apply (Pi.basisFun ℂ ((G.idx × H.idx) × TensorWordIdx L)).ext; intro q; funext p
        simp [kroneckerMap_single_apply]
      rw [hz, add_zero, ← LinearMap.comp_smul, ← LinearMap.smul_comp, ← kroneckerMap_smul_left,
        doubleBraidMinDeriv_eq_two_smul_splitCasimirOp hr G H]
    have hterm2 : ((4 : ℂ) / (Complex.I * Real.pi)) • (F 0 ∘ₗ entryDeriv M 0 ∘ₗ E 0) =
        F 0 ∘ₗ α₂' ∘ₗ kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _)
          ((2 : ℂ) • soEvenSplitCasimirOp hr (G.toClassicalLieHom hr)
            (tensorWordClassicalLieHom hr L))
          ∘ₗ α₂ ∘ₗ E 0 := by
      dsimp only [M]
      rw [entryDeriv_conj_const α₂' α₂
          (isLaurentPiFamily_kronecker (isLaurentPiFamily_const _)
            (isLaurentPiFamily_comp (isLaurentPiFamily_braidingRightWordExt L G)
              (isLaurentPiFamily_braidingLeftWordExt G L))),
        entryDeriv_kronecker (isLaurentPiFamily_const _)
          (isLaurentPiFamily_comp (isLaurentPiFamily_braidingRightWordExt L G)
            (isLaurentPiFamily_braidingLeftWordExt G L)) 0,
        entryDeriv_const]
      have hz : kroneckerMap (0 : (H.idx → ℂ) →ₗ[ℂ] (H.idx → ℂ))
          (braidingRightWordExt L G 0 ∘ₗ braidingLeftWordExt G L 0) = 0 := by
        apply (Pi.basisFun ℂ (H.idx × G.idx × TensorWordIdx L)).ext; intro q; funext p
        simp [kroneckerMap_single_apply]
      rw [hz, zero_add, ← ih]
      simp only [LinearMap.comp_assoc, kroneckerMap_smul_right, LinearMap.comp_smul,
        LinearMap.smul_comp]
    rw [hcomp_eq, hderiv_split, smul_add, hterm1, hterm2]
    let bs := Module.finBasis ℂ (typeDLie r)
    let ys := TauCeti.killingDualBasis bs
    have hS1 : α₁ ∘ₗ kroneckerMap
          ((2 : ℂ) • soEvenSplitCasimirOp hr (G.toClassicalLieHom hr) (H.toClassicalLieHom hr))
          (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ α₁' =
        ((2 : ℂ) * (soEvenInvFormScale r hr)⁻¹) • ∑ k,
          kroneckerMap (G.toClassicalLieHom hr (bs k))
            (kroneckerMap (H.toClassicalLieHom hr (ys k))
              (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _)) := by
      rw [splitCasimirOp_eq]
      simp only [smul_smul, kroneckerMap_smul_left, LinearMap.smul_comp,
        LinearMap.comp_smul, kroneckerMap_sum_left]
      congr 1
      have hconj_sum : ∀ s : Finset (Fin (Module.finrank ℂ (typeDLie r))),
          α₁ ∘ₗ (∑ k ∈ s, kroneckerMap
              (kroneckerMap (G.toClassicalLieHom hr (bs k)) (H.toClassicalLieHom hr (ys k)))
              (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _)) ∘ₗ α₁' =
            ∑ k ∈ s, α₁ ∘ₗ kroneckerMap
              (kroneckerMap (G.toClassicalLieHom hr (bs k)) (H.toClassicalLieHom hr (ys k)))
              (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ α₁' := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_comp, LinearMap.comp_add,
            ihs]
      rw [hconj_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact assoc_kronecker_id (ι₁ := G.idx) (ι₂ := H.idx) (ι₃ := TensorWordIdx L)
        (G.toClassicalLieHom hr (bs k)) (H.toClassicalLieHom hr (ys k))
    have hS2 : F 0 ∘ₗ α₂' ∘ₗ kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _)
          ((2 : ℂ) • soEvenSplitCasimirOp hr (G.toClassicalLieHom hr)
            (tensorWordClassicalLieHom hr L))
          ∘ₗ α₂ ∘ₗ E 0 =
        ((2 : ℂ) * (soEvenInvFormScale r hr)⁻¹) • ∑ k,
          kroneckerMap (G.toClassicalLieHom hr (bs k))
            (kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _)
              (tensorWordClassicalLieHom hr L (ys k))) := by
      rw [splitCasimirOp_eq]
      simp only [smul_smul, kroneckerMap_smul_right, LinearMap.smul_comp,
        LinearMap.comp_smul, kroneckerMap_sum_right]
      congr 1
      have hconj_sum : ∀ s : Finset (Fin (Module.finrank ℂ (typeDLie r))),
          F 0 ∘ₗ α₂' ∘ₗ (∑ k ∈ s, kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _)
              (kroneckerMap (G.toClassicalLieHom hr (bs k))
                (tensorWordClassicalLieHom hr L (ys k)))) ∘ₗ α₂ ∘ₗ E 0 =
            ∑ k ∈ s, F 0 ∘ₗ α₂' ∘ₗ kroneckerMap (LinearMap.id : (H.idx → ℂ) →ₗ[ℂ] _)
              (kroneckerMap (G.toClassicalLieHom hr (bs k))
                (tensorWordClassicalLieHom hr L (ys k))) ∘ₗ α₂ ∘ₗ E 0 := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_comp, LinearMap.comp_add,
            LinearMap.comp_add, ihs]
      rw [hconj_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hF0 : F 0 = α₁ ∘ₗ kroneckerMap (reindexLinear (Equiv.prodComm H.idx G.idx)).toLinearMap
          (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) := by
        simp [F, braidingMinPiExt_zero]
      have hE0 : E 0 = kroneckerMap (reindexLinear (Equiv.prodComm G.idx H.idx)).toLinearMap
          (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) ∘ₗ α₁' := by
        simp [E, braidingMinPiExt_zero]
      rw [hF0, hE0]
      exact swapAssoc_id_kronecker (ι₁ := G.idx) (ι₂ := H.idx) (ι₃ := TensorWordIdx L)
        (G.toClassicalLieHom hr (bs k)) (tensorWordClassicalLieHom hr L (ys k))
    rw [hS1, hS2, ← smul_add, ← Finset.sum_add_distrib, splitCasimirOp_eq]
    simp only [smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← kroneckerMap_add_right]
    rfl

/-- Rescaled derivative of `twistWordExt L` at `t = 0`. -/
noncomputable def twistDerivOp {r : ℕ} (L : List (MinusculeRep r)) :
    (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ) :=
  ((4 : ℂ) / (Complex.I * Real.pi)) • entryDeriv (twistWordExt L) 0

/-- Definitional formula for `twistDerivOp L`. -/
lemma twistDerivOp_def {r : ℕ} (L : List (MinusculeRep r)) :
    twistDerivOp L = ((4 : ℂ) / (Complex.I * Real.pi)) • entryDeriv (twistWordExt L) 0 := by
  rfl

@[simp] lemma twistDerivOp_nil {r : ℕ} :
    twistDerivOp ([] : List (MinusculeRep r)) = 0 := by
  have hconst : twistWordExt ([] : List (MinusculeRep r)) = fun _ ↦ LinearMap.id := rfl
  rw [twistDerivOp, hconst, entryDeriv_const, smul_zero]

/-- The rescaled derivative `twistDerivOp L` of the ribbon twist `twistWordExt L` at `t = 0`
equals the classical Casimir operator `classicalCasimirOp hr L`. -/
theorem twistDerivOp_eq_classicalCasimirOp {r : ℕ} (hr : 4 ≤ r) (L : List (MinusculeRep r)) :
    twistDerivOp L = classicalCasimirOp hr L := by
  let _ := isKilling_typeDLie r hr
  induction L with
  | nil =>
    rw [twistDerivOp_nil, classicalCasimirOp_nil]
  | cons G L ih =>
    let cG : ℤ := soEvenInner4 (G.wt G.pMax).1 (G.wt G.pMax + soEvenFourRho r).1
    let D : ℝ → (TensorWordIdx (G :: L) → ℂ) →ₗ[ℂ] (TensorWordIdx (G :: L) → ℂ) :=
      fun t ↦ braidingRightWordExt L G t ∘ₗ braidingLeftWordExt G L t
    let K : ℝ → (TensorWordIdx (G :: L) → ℂ) →ₗ[ℂ] (TensorWordIdx (G :: L) → ℂ) :=
      fun t ↦ kroneckerMap (qZeta t ^ cG • (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _))
        (twistWordExt L t)
    have hD_laur : IsLaurentPiFamily D :=
      isLaurentPiFamily_comp (isLaurentPiFamily_braidingRightWordExt L G)
        (isLaurentPiFamily_braidingLeftWordExt G L)
    have hK_laur : IsLaurentPiFamily K :=
      isLaurentPiFamily_kronecker
        (isLaurentPiFamily_smul (isLaurentQZeta_qZeta_zpow cG) (isLaurentPiFamily_const _))
        (isLaurentPiFamily_twistWordExt L)
    have hD0 : D 0 = LinearMap.id := by
      simp only [D, braidingRightWordExt_zero, braidingLeftWordExt_zero]
      exact prodComm_comp_prodComm
    have hK0 : K 0 = LinearMap.id := by
      simp only [K, qZeta_zero, one_zpow, one_smul, twistWordExt_zero]
      apply (Pi.basisFun ℂ (G.idx × TensorWordIdx L)).ext; rintro ⟨g, l⟩
      funext ⟨g', l'⟩
      rw [Pi.basisFun_apply, kroneckerMap_single_apply, LinearMap.id_apply, LinearMap.id_apply,
        LinearMap.id_apply]
      by_cases heq : (g', l') = (g, l)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
      · have hne : g' ≠ g ∨ l' ≠ l := by
          by_contra hboth; push Not at hboth; exact heq (Prod.ext hboth.1 hboth.2)
        rcases hne with h1 | h2
        · simp [h1, heq]
        · simp [h2, heq]
    have htw_eq : twistWordExt (G :: L) = fun t ↦ D t ∘ₗ K t :=
      funext fun t ↦ by rw [twistWordExt_cons, LinearMap.comp_assoc]
    have hK_deriv : ((4 : ℂ) / (Complex.I * Real.pi)) • entryDeriv K 0 =
        kroneckerMap ((cG : ℂ) • (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _)) LinearMap.id +
          kroneckerMap LinearMap.id (twistDerivOp L) := by
      dsimp only [K]
      rw [entryDeriv_kronecker
          (isLaurentPiFamily_smul (isLaurentQZeta_qZeta_zpow cG) (isLaurentPiFamily_const _))
          (isLaurentPiFamily_twistWordExt L) 0,
        entryDeriv_smul (isLaurentQZeta_qZeta_zpow cG) (isLaurentPiFamily_const _) 0,
        entryDeriv_const, smul_zero, add_zero, qZeta_zero, one_zpow, one_smul,
        twistWordExt_zero, deriv_qZeta_zpow_zero, smul_add, ← kroneckerMap_smul_left,
        ← kroneckerMap_smul_right, smul_smul]
      congr 1
      · congr 1; congr 1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        field_simp [hpi, hI]
    rw [twistDerivOp, htw_eq, entryDeriv_comp hD_laur hK_laur 0, hD0, hK0, LinearMap.comp_id,
      LinearMap.id_comp, smul_add, doubleBraidWordDeriv_eq_two_smul_splitCasimirOp hr G L,
      hK_deriv, ih, ← soEvenCasimirEnd_minuscule hr G]
    change (2 : ℂ) • soEvenSplitCasimirOp hr (G.toClassicalLieHom hr)
          (tensorWordClassicalLieHom hr L) +
        (kroneckerMap (soEvenCasimirEnd hr (G.toClassicalLieHom hr)) LinearMap.id +
          kroneckerMap LinearMap.id (soEvenCasimirEnd hr (tensorWordClassicalLieHom hr L))) =
      soEvenCasimirEnd hr (kroneckerLieHom (G.toClassicalLieHom hr)
        (tensorWordClassicalLieHom hr L))
    rw [soEvenCasimirEnd_kroneckerLieHom hr (G.toClassicalLieHom hr)
      (tensorWordClassicalLieHom hr L)]
    abel

/-! ### Part 3: Character Rigidity from Casimir Eigenvalue -/

private lemma wordMod_cartan_apply_coord {r : ℕ} (hr : 4 ≤ r) (L : List (MinusculeRep r))
    (x : typeDCartan r) (v : ClassicalWordMod L hr) (p : TensorWordIdx L) :
    (⁅(x : typeDLie r), v⁆).val p = soEvenWeightDual r (tensorWordWt L p) x * v.val p := by
  have hdecomp : v = ∑ q : TensorWordIdx L,
      v.val q • (⟨Pi.single q 1⟩ : ClassicalWordMod L hr) := by
    apply (ClassicalWordMod.toFunEquiv L hr).injective
    rw [map_sum]
    change v.val = ∑ q : TensorWordIdx L,
      (ClassicalWordMod.toFunEquiv L hr) (v.val q • (⟨Pi.single q 1⟩ : ClassicalWordMod L hr))
    conv_lhs => rw [← Finset.univ_sum_single v.val]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul]; change Pi.single q (v.val q) = v.val q • Pi.single q 1
    ext; simp [Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [lie_sum]
  have h1 : (∑ q : TensorWordIdx L, ⁅(x : typeDLie r),
      v.val q • (⟨Pi.single q 1⟩ : ClassicalWordMod L hr)⁆) =
      ∑ q : TensorWordIdx L, v.val q • (soEvenWeightDual r (tensorWordWt L q) x •
        (⟨Pi.single q 1⟩ : ClassicalWordMod L hr)) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [lie_smul, ClassicalWordMod.cartan_bracket_single]
  rw [h1]
  have h2 : (∑ q : TensorWordIdx L, v.val q • (soEvenWeightDual r (tensorWordWt L q) x •
      (⟨Pi.single q 1⟩ : ClassicalWordMod L hr))).val p =
      ∑ q : TensorWordIdx L, (v.val q • (soEvenWeightDual r (tensorWordWt L q) x •
        (⟨Pi.single q 1⟩ : ClassicalWordMod L hr))).val p :=
    (congrFun (map_sum (ClassicalWordMod.toFunEquiv L hr) _ _) p).trans (Finset.sum_apply p _ _)
  rw [h2, Finset.sum_eq_single p]
  · change v.val p * (soEvenWeightDual r (tensorWordWt L p) x *
      (Pi.single p (1 : ℂ) : TensorWordIdx L → ℂ) p) = _
    simp [mul_comm]
  · intro q _ hqp
    change v.val q * (soEvenWeightDual r (tensorWordWt L q) x *
      (Pi.single q (1 : ℂ) : TensorWordIdx L → ℂ) p) = 0
    simp [Pi.single_eq_of_ne (Ne.symm hqp)]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

/-- Any classically $(E, F)$-invariant subspace `U` of `TensorWordIdx L → ℂ` with top weight `ν`
of multiplicity `1`, weight support in `{ν - degWt r c}`, and `twistDerivOp L` acting on `U` by
the scalar `soEvenInner4 ν.1 (ν + soEvenFourRho r).1` has weight-space dimensions equal to the
irreducible classical character `classicalChar r hr ν hν`. -/
theorem classical_submod_char_eq_of_twistDerivOp_smul {r : ℕ} (hr : 4 ≤ r)
    (L : List (MinusculeRep r)) (U : Submodule ℂ (TensorWordIdx L → ℂ))
    (ν : SoEvenWt r) (hν : soEvenDominant r ν)
    (hE : ∀ i : Fin r, ∀ v ∈ U, tensorWordClOpE L i v ∈ U)
    (hF : ∀ i : Fin r, ∀ v ∈ U, tensorWordClOpF L i v ∈ U)
    (hdim_top : Module.finrank ℂ (U ⊓ LinearMap.range (tensorWordWtProj L ν) :
      Submodule ℂ (TensorWordIdx L → ℂ)) = 1)
    (hsupp : ∀ μ : SoEvenWt r,
      (U ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) ≠ ⊥ →
      ∃ c : Fin r → ℕ, ν - μ = degWt r c)
    (htwist : ∀ v ∈ U,
      twistDerivOp L v = (soEvenInner4 ν.1 (ν + soEvenFourRho r).1 : ℂ) • v) :
    ∀ μ : SoEvenWt r,
      Module.finrank ℂ (U ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) = classicalChar r hr ν hν μ := by
  classical
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let b := typeDBasis r hr
  let U₀ : Submodule ℂ (ClassicalWordMod L hr) :=
    U.comap (ClassicalWordMod.toFunEquiv L hr).toLinearMap
  have hlieU : ∀ x : typeDLie r, ∀ v ∈ U₀, ⁅x, v⁆ ∈ U₀ := by
    let Stab : LieSubalgebra ℂ (typeDLie r) := {
      carrier := { x : typeDLie r | ∀ v ∈ U₀, ⁅x, v⁆ ∈ U₀ }
      zero_mem' := fun v _ ↦ by simp
      add_mem' := fun hx hy v hv ↦ by rw [add_lie]; exact U₀.add_mem (hx v hv) (hy v hv)
      smul_mem' := fun c _ hx v hv ↦ by rw [smul_lie]; exact U₀.smul_mem c (hx v hv)
      lie_mem' := fun {x y} hx hy v hv ↦ by
        rw [eq_sub_of_add_eq (leibniz_lie x y v).symm]
        exact U₀.sub_mem (hx _ (hy v hv)) (hy _ (hx v hv)) }
    have htop : Stab = ⊤ := by
      rw [eq_top_iff, ← b.span_ef, LieSubalgebra.lieSpan_le]
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) v hv
      · change tensorWordClassicalLieHom hr L (b.e i) v.val ∈ U
        rw [tensorWordClassicalLieHom_e]; exact hE i v.val hv
      · change tensorWordClassicalLieHom hr L (b.f i) v.val ∈ U
        rw [tensorWordClassicalLieHom_f]; exact hF i v.val hv
    intro x
    have hx : x ∈ Stab := htop ▸ trivial
    exact hx
  let ULie : LieSubmodule ℂ (typeDLie r) (ClassicalWordMod L hr) :=
    { U₀ with lie_mem := fun {x v} hv ↦ hlieU x v hv }
  have hdecomp := TauCeti.formalCharacter_eq_finsum_isotypicMultiplicity_smul (M := ULie) b.base
  have hwt_finrank : ∀ μ : SoEvenWt r,
      Module.finrank ℂ (U ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) =
      Module.finrank ℂ (LieModule.genWeightSpace ULie
        (soEvenWeightDual r μ : typeDCartan r → ℂ)) := by
    intro μ
    have hzero_gen : ∀ (u : ULie),
        u ∈ LieModule.genWeightSpace ULie (soEvenWeightDual r μ : typeDCartan r → ℂ) →
          ∀ p : TensorWordIdx L, tensorWordWt L p ≠ μ → u.1.val p = 0 := by
      intro u hu p hneq
      have hu' := (LieModule.mem_genWeightSpace ULie
        (soEvenWeightDual r μ : typeDCartan r → ℂ) u).mp hu
      have hne_dual : soEvenWeightDual r (tensorWordWt L p) ≠ soEvenWeightDual r μ :=
        fun h ↦ hneq (soEvenWeightDual_injective r h)
      obtain ⟨x, hx⟩ : ∃ x : typeDCartan r,
          soEvenWeightDual r (tensorWordWt L p) x ≠ soEvenWeightDual r μ x := by
        by_contra hall; push Not at hall; exact hne_dual (LinearMap.ext hall)
      obtain ⟨k, hk⟩ := hu' x
      have hpow : ∀ n : ℕ,
          ((((LieModule.toEnd ℂ (typeDCartan r) ULie x -
            soEvenWeightDual r μ x • 1) ^ n) u).1).val p =
          (soEvenWeightDual r (tensorWordWt L p) x - soEvenWeightDual r μ x) ^ n * u.1.val p := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc, ← ih]
          set z := ((LieModule.toEnd ℂ (typeDCartan r) ULie x - soEvenWeightDual r μ x • 1) ^ n) u
          change (⁅(x : typeDLie r), z.1⁆).val p - soEvenWeightDual r μ x * z.1.val p = _
          rw [wordMod_cartan_apply_coord hr L x z.1 p]; ring
      have h0 := congrFun (congrArg (fun a : ULie ↦ a.1.val) hk) p
      rw [hpow k] at h0
      rcases mul_eq_zero.mp h0 with hpow0 | hu0
      · exact (sub_ne_zero.mpr hx (eq_zero_of_pow_eq_zero hpow0)).elim
      · exact hu0
    have hmem_iff : ∀ u : ULie,
        u ∈ LieModule.genWeightSpace ULie (soEvenWeightDual r μ : typeDCartan r → ℂ) ↔
          u.1.val ∈ LinearMap.range (tensorWordWtProj L μ) := by
      intro u
      constructor
      · intro hu
        refine ⟨u.1.val, ?_⟩
        ext p
        rw [tensorWordWtProj_apply]
        split_ifs with hp
        · rfl
        · exact (hzero_gen u hu p hp).symm
      · rintro ⟨v, hv⟩
        rw [LieModule.mem_genWeightSpace]
        intro x
        refine ⟨1, ?_⟩
        rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
          LinearMap.smul_apply, one_apply_eq_self]
        apply Subtype.ext; apply (ClassicalWordMod.toFunEquiv L hr).injective
        ext p
        change (⁅(x : typeDLie r), u.1⁆).val p - soEvenWeightDual r μ x * u.1.val p = 0
        rw [wordMod_cartan_apply_coord hr L x u.1 p]
        by_cases hp : tensorWordWt L p = μ
        · rw [hp, sub_self]
        · have hup : u.1.val p = 0 := by
            have hvp := congrFun hv p
            simp only [tensorWordWtProj_apply, hp, ↓reduceIte] at hvp
            exact hvp.symm
          rw [hup, mul_zero, mul_zero, sub_self]
    let e : (U ⊓ LinearMap.range (tensorWordWtProj L μ) : Submodule ℂ (TensorWordIdx L → ℂ)) ≃ₗ[ℂ]
        LieModule.genWeightSpace ULie (soEvenWeightDual r μ : typeDCartan r → ℂ) :=
      { toFun := fun v ↦ ⟨⟨⟨v.1⟩, v.2.1⟩, (hmem_iff ⟨⟨v.1⟩, v.2.1⟩).mpr v.2.2⟩
        invFun := fun u ↦ ⟨u.1.1.val, u.1.2, (hmem_iff u.1).mp u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  let Dom := {l : Module.Dual ℂ (typeDCartan r) // TauCeti.IsDominantIntegral b.base l}
  let mDom : Dom → ℕ := fun l ↦
    LieModule.isotypicMultiplicity ℂ (typeDLie r) ULie (TauCeti.irreducibleQuotient b.base l.1)
  let lamν : Dom :=
    ⟨soEvenWeightDual r ν, (isDominantIntegral_soEvenWeightDual_iff hr ν).mpr hν⟩
  have honly_ν : ∀ l : Dom, mDom l ≠ 0 → l = lamν := by
    intro l hl
    have hsub : ¬ Subsingleton (TauCeti.irreducibleQuotient b.base l.1 →ₗ⁅ℂ, typeDLie r⁆ ULie) :=
      fun hsub ↦ hl (by
        dsimp only [mDom]
        rw [LieModule.isotypicMultiplicity_def]
        exact Module.finrank_zero_of_subsingleton)
    obtain ⟨f, hf⟩ :
        ∃ f : TauCeti.irreducibleQuotient b.base l.1 →ₗ⁅ℂ, typeDLie r⁆ ULie, f ≠ 0 := by
      rw [not_subsingleton_iff_nontrivial] at hsub
      exact exists_ne 0
    have hfv : f (TauCeti.irreducibleQuotientGenerator b.base l.1) ≠ 0 := fun h0 ↦ by
      have htop : f.ker = ⊤ := top_unique <| by
        rw [← TauCeti.lieSpan_irreducibleQuotientGenerator_eq_top b.base l.1,
          LieSubmodule.lieSpan_le]
        exact Set.singleton_subset_iff.mpr h0
      exact hf (LieModuleHom.ext fun x ↦ (htop ▸ LieSubmodule.mem_top x : x ∈ f.ker))
    let u : ULie := f (TauCeti.irreducibleQuotientGenerator b.base l.1)
    have hu_hw : TauCeti.IsHighestWeightVector b.base l.1 u :=
      (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b.base l.1).map f hfv
    have hu_hw_amb : TauCeti.IsHighestWeightVector b.base l.1 u.1 :=
      TauCeti.isHighestWeightVector_coe_iff.mpr hu_hw
    have hu_val_ne : u.1.val ≠ 0 := fun h0 ↦
      hu_hw_amb.ne_zero ((ClassicalWordMod.toFunEquiv L hr).injective h0)
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : TensorWordIdx L, u.1.val p₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu_val_ne (funext hall)
    let w : SoEvenWt r := tensorWordWt L p₀
    have hl_eq : l.1 = soEvenWeightDual r w := by
      ext x
      have hx := congrFun (congrArg ClassicalWordMod.val (hu_hw_amb.lie_eq_smul x)) p₀
      rw [wordMod_cartan_apply_coord hr L x u.1 p₀] at hx
      change soEvenWeightDual r w x * u.1.val p₀ = l.1 x * u.1.val p₀ at hx
      exact (mul_right_cancel₀ hp₀ hx).symm
    have hw_dom : soEvenDominant r w :=
      (isDominantIntegral_soEvenWeightDual_iff hr w).mp (hl_eq ▸ l.2)
    have hu_mem_wt : u.1.val ∈ LinearMap.range (tensorWordWtProj L w) := by
      refine ⟨u.1.val, ?_⟩
      ext q
      rw [tensorWordWtProj_apply]
      split_ifs with hq
      · rfl
      · symm
        by_contra hq0
        have hdual : soEvenWeightDual r (tensorWordWt L q) = soEvenWeightDual r w := by
          ext x
          have hx := congrFun (congrArg ClassicalWordMod.val (hu_hw_amb.lie_eq_smul x)) q
          rw [wordMod_cartan_apply_coord hr L x u.1 q, hl_eq] at hx
          exact mul_right_cancel₀ hq0 hx
        exact hq (soEvenWeightDual_injective r hdual)
    have hne_bot : (U ⊓ LinearMap.range (tensorWordWtProj L w) :
        Submodule ℂ (TensorWordIdx L → ℂ)) ≠ ⊥ := by
      intro hbot
      have hmem : u.1.val ∈ (U ⊓ LinearMap.range (tensorWordWtProj L w) :
          Submodule ℂ (TensorWordIdx L → ℂ)) := ⟨u.2, hu_mem_wt⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hu_val_ne hmem
    obtain ⟨c, hc⟩ := hsupp w hne_bot
    have hcas_w : classicalCasimirOp hr L u.1.val =
        (soEvenInner4 w.1 (w + soEvenFourRho r).1 : ℂ) • u.1.val := by
      rw [classicalCasimirOp_apply_eq_rep hr L u.1,
        TauCeti.casimir_smul_of_isHighestWeightVector hu_hw_amb, hl_eq,
        casimirScalar_soEvenWeightDual hr w]
      change (soEvenInvFormScale r hr)⁻¹ •
        ((soEvenInvFormScale r hr *
          (soEvenInner4 w.1 (w + soEvenFourRho r).1 : ℂ)) • u.1.val) = _
      rw [smul_smul, inv_mul_cancel_left₀ (soEvenInvFormScale_ne_zero r hr)]
    have hcas_ν : classicalCasimirOp hr L u.1.val =
        (soEvenInner4 ν.1 (ν + soEvenFourRho r).1 : ℂ) • u.1.val := by
      rw [← twistDerivOp_eq_classicalCasimirOp hr L]
      exact htwist u.1.val u.2
    have hsc_eq : (soEvenInner4 w.1 (w + soEvenFourRho r).1 : ℂ) =
        (soEvenInner4 ν.1 (ν + soEvenFourRho r).1 : ℂ) := by
      have hsmul : (soEvenInner4 w.1 (w + soEvenFourRho r).1 : ℂ) • u.1.val =
          (soEvenInner4 ν.1 (ν + soEvenFourRho r).1 : ℂ) • u.1.val :=
        hcas_w.symm.trans hcas_ν
      have hp := congrFun hsmul p₀
      simp only [Pi.smul_apply, smul_eq_mul] at hp
      exact mul_right_cancel₀ hp₀ hp
    have hint_eq : soEvenInner4 w.1 (w + soEvenFourRho r).1 =
        soEvenInner4 ν.1 (ν + soEvenFourRho r).1 := by
      exact_mod_cast hsc_eq
    have hw_eq_ν : w = ν := by
      by_contra hne
      have hc_ne : c ≠ 0 := by
        intro h0
        have hsub0 : ν - w = 0 := by rw [hc, h0, degWt_zero]
        exact hne (sub_eq_zero.mp hsub0).symm
      have hlt := SoEvenMod.inner4_fourRho_lt_of_dominant_sub (by omega : 2 ≤ r) hw_dom hν
        hc_ne hc
      omega
    exact Subtype.ext (hl_eq.trans (congrArg (soEvenWeightDual r) hw_eq_ν))
  have hsupp_dom : Function.support (fun l : Dom ↦
      (mDom l : ℤ) • TauCeti.irreducibleFormalCharacter b.base l) ⊆ ({lamν} : Finset Dom) := by
    intro l hl
    have hmne : mDom l ≠ 0 := fun h0 ↦ hl (by simp [h0])
    exact Finset.mem_coe.mpr (Finset.mem_singleton.mpr (honly_ν l hmne))
  have hmult_formula : ∀ μ : SoEvenWt r,
      Module.finrank ℂ (U ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) =
      mDom lamν * classicalChar r hr ν hν μ := by
    intro μ
    have hcoef := congrArg (fun f : AddMonoidAlgebra ℤ (Module.Dual ℂ (typeDCartan r)) ↦
      f.coeff (soEvenWeightDual r μ)) hdecomp
    rw [TauCeti.formalCharacter_coeff, finsum_eq_sum_of_support_subset _ hsupp_dom,
      Finset.sum_singleton, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      ← classicalChar_cast_eq_coeff hr ν hν μ] at hcoef
    rw [hwt_finrank μ]
    exact_mod_cast hcoef
  have hm1 : mDom lamν = 1 := by
    have htop := hmult_formula ν
    rw [hdim_top, classicalChar_self hr ν hν, mul_one] at htop
    exact htop.symm
  intro μ
  rw [hmult_formula μ, hm1, one_mul]

end CategoryTheory
