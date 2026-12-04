/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenTensor
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
public import TauCeti.LinearAlgebra.Trace.Coevaluation

/-!
# Rigid and Pivotal Structure on $U_q(\mathfrak{so}_{2r})$-Modules

For every rank $r \ge 2$ and deformation parameter $t \in \mathbb{R}$ with $q - q^{-1} \neq 0$,
we equip `SoEvenMod r hr t ht` with its Hopf-algebra right dual `dualMod X` on
`Module.Dual ℂ X.carrier` via the antipode $S(E_i) = -K_i E_i$, $S(F_i) = -F_i K_i^{-1}$,
$S(K_i) = K_i^{-1}$, prove `RightRigidCategory`, construct the monoidal pivotal natural
isomorphism `pivotalIso : 𝟭 _ ≅ TauCeti.doubleRightDualFunctor _` from `evalEquiv ∘ₗ X.opK2Rho`,
obtain `RigidCategory` and `TauCeti.PivotalCategory`, and express `TauCeti.rightTrace` and
`TauCeti.leftTrace` as explicit linear traces with $K_{2\rho}$ and $K_{-2\rho}$.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory MonoidalCategory ExactPairing

namespace CategoryTheory

namespace SoEvenMod

variable {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}

private lemma dualMap_comp {U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (g : U →ₗ[ℂ] V) :
    g.dualMap ∘ₗ f.dualMap = (f ∘ₗ g).dualMap := by
  ext φ x; simp

private lemma dualMap_zero {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] :
    (0 : V →ₗ[ℂ] W).dualMap = 0 := by
  ext φ x; simp

private lemma dualMap_neg {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) :
    (-f).dualMap = -f.dualMap := by
  ext φ x; simp

private lemma dualMap_sub {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f g : V →ₗ[ℂ] W) :
    (f - g).dualMap = f.dualMap - g.dualMap := by
  ext φ x; simp

private lemma dualMap_smul {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (c : ℂ) (f : V →ₗ[ℂ] W) :
    (c • f).dualMap = c • f.dualMap := by
  ext φ x; simp

private lemma dualMap_sum {ι V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (s : Finset ι) (f : ι → V →ₗ[ℂ] W) :
    (∑ i ∈ s, f i).dualMap = ∑ i ∈ s, (f i).dualMap := by
  ext φ x; simp

/-! ### Degree Half-Norm and Antipode Word Identities -/

private lemma two_dvd_degPair_self (r : ℕ) (hr : 2 ≤ r) (ν : Fin r → ℕ) :
    (2 : ℤ) ∣ degPair r ν ν := by
  have haux : ∀ n : ℕ, ∀ μ : Fin r → ℕ, (∑ i : Fin r, μ i) = n → (2 : ℤ) ∣ degPair r μ μ := by
    intro n
    induction n with
    | zero =>
      intro μ hμ
      have h0 : μ = 0 := by
        funext i
        have hi := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (μ j)) (Finset.mem_univ i)
        simp only [Pi.zero_apply]
        omega
      subst h0
      simp
    | succ n ih =>
      intro μ hμ
      have hne : ∃ i : Fin r, 0 < μ i := by
        by_contra h
        have hall : ∀ i : Fin r, μ i = 0 := fun i ↦
          Nat.eq_zero_of_not_pos fun hpos ↦ h ⟨i, hpos⟩
        have hzero : (∑ i : Fin r, μ i) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
        omega
      rcases hne with ⟨i, hi⟩
      let μ' : Fin r → ℕ := Function.update μ i (μ i - 1)
      have hsplit : μ = Pi.single i 1 + μ' := by
        funext j
        by_cases hj : j = i
        · subst hj; simp only [Pi.add_apply, Pi.single_eq_same, μ', Function.update_self]; omega
        · simp [μ', Pi.single_eq_of_ne hj, Function.update_of_ne hj]
      have hsum' : (∑ j : Fin r, μ' j) = n := by
        have hsum := congrArg (fun f : Fin r → ℕ ↦ ∑ j : Fin r, f j) hsplit
        simp only [Pi.add_apply, Finset.sum_add_distrib] at hsum
        have hs1 : (∑ j : Fin r, (Pi.single i (1 : ℕ) : Fin r → ℕ) j) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        omega
      have hpair : degPair r μ μ =
          2 + 2 * degPair r (Pi.single i 1) μ' + degPair r μ' μ' := by
        rw [hsplit, degPair_add_left, degPair_add_right, degPair_add_right,
          degPair_single_single, soEvenCartanMat_diag hr, degPair_symm r μ' (Pi.single i 1)]
        ring
      rw [hpair]
      exact dvd_add (dvd_add (dvd_refl 2) (dvd_mul_right 2 _)) (ih μ' hsum')
  exact haux (∑ i : Fin r, ν i) ν rfl

private def degHalfNorm {r : ℕ} (ν : Fin r → ℕ) : ℤ :=
  (degPair r ν ν - 2 * ∑ j : Fin r, (ν j : ℤ)) / 2

private lemma degHalfNorm_zero (r : ℕ) : degHalfNorm (0 : Fin r → ℕ) = 0 := by
  simp [degHalfNorm]

private lemma degHalfNorm_add_single (r : ℕ) (hr : 2 ≤ r) (i : Fin r) (μ : Fin r → ℕ) :
    degHalfNorm (Pi.single i 1 + μ) = degHalfNorm μ + degPair r (Pi.single i 1) μ := by
  have hdvd : (2 : ℤ) ∣ degPair r μ μ - 2 * ∑ j : Fin r, (μ j : ℤ) :=
    dvd_sub (two_dvd_degPair_self r hr μ) (dvd_mul_right 2 _)
  have hsum : (∑ j : Fin r, (((Pi.single i (1 : ℕ) + μ : Fin r → ℕ) j) : ℤ)) =
      1 + ∑ j : Fin r, (μ j : ℤ) := by
    have h1 : ∀ j : Fin r, (((Pi.single i (1 : ℕ) + μ : Fin r → ℕ) j) : ℤ) =
        ((Pi.single i (1 : ℕ) : Fin r → ℕ) j : ℤ) + (μ j : ℤ) := fun j ↦ by
      simp [Pi.add_apply]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hnum : degPair r (Pi.single i 1 + μ) (Pi.single i 1 + μ) -
      2 * ∑ j : Fin r, (((Pi.single i (1 : ℕ) + μ : Fin r → ℕ) j) : ℤ) =
      (degPair r μ μ - 2 * ∑ j : Fin r, (μ j : ℤ)) + 2 * degPair r (Pi.single i 1) μ := by
    rw [degPair_add_left, degPair_add_right, degPair_add_right, degPair_single_single,
      soEvenCartanMat_diag hr, degPair_symm r μ (Pi.single i 1), hsum]
    ring
  rw [degHalfNorm, hnum, Int.add_ediv_of_dvd_left hdvd, degHalfNorm,
    Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma wordOp_opE_comp_opK (X : SoEvenMod r hr t ht) (i : Fin r) (w : List (Fin r)) :
    wordOp X.opE w ∘ₗ X.opK i =
      qParam t ^ (-degPair r (Pi.single i 1) (wordDeg w)) • (X.opK i ∘ₗ wordOp X.opE w) := by
  have h := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦
      qParam t ^ (-degPair r (Pi.single i 1) (wordDeg w)) • f) (opK_comp_wordOp_opE X i w)
  rw [smul_smul, ← zpow_add₀ (qParam_ne_zero t), neg_add_cancel, zpow_zero, one_smul] at h
  exact h.symm

private lemma opKDegInv_comp_opF (X : SoEvenMod r hr t ht) (μ : Fin r → ℕ) (i : Fin r) :
    X.opKDegInv μ ∘ₗ X.opF i =
      qParam t ^ degPair r μ (Pi.single i 1) • (X.opF i ∘ₗ X.opKDegInv μ) := by
  rw [opKDegInv_def, wtDiag_comp_opF, ← LinearMap.comp_smul]
  congr 1
  rw [wtDiag_def, wtDiag_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [smul_smul]
  congr 1
  rw [AddSubgroup.coe_sub, sub_eq_add_neg, soEvenInner4_add_left, soEvenInner4_neg_left,
    neg_add, neg_neg, zpow_add₀ (qZeta_ne_zero t), mul_comm, soEvenInner4_degWt hr]
  have h4 : ∑ j : Fin r, (μ j : ℤ) * soEvenCartanPair r (soEvenSimpleRoot r i) j =
      degPair r μ (Pi.single i 1) := by
    rw [degPair_single_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg ((μ j : ℤ) * ·) (soEvenCartanMat_symm r j i)
  rw [h4, qZeta_zpow_four_mul]

/-! ### Dual Module Construction -/

/-- Dual raising generator $E_i^{X^*} = -(K_i^X E_i^X)^*$. -/
noncomputable def dualOpE (X : SoEvenMod r hr t ht) (i : Fin r) :
    Module.Dual ℂ X.carrier →ₗ[ℂ] Module.Dual ℂ X.carrier :=
  (-(X.opK i ∘ₗ X.opE i)).dualMap

/-- Dual lowering generator $F_i^{X^*} = -(F_i^X K_i^{-1, X})^*$. -/
noncomputable def dualOpF (X : SoEvenMod r hr t ht) (i : Fin r) :
    Module.Dual ℂ X.carrier →ₗ[ℂ] Module.Dual ℂ X.carrier :=
  (-(X.opF i ∘ₗ X.opKInv i)).dualMap

private lemma wordOp_dualOpE (X : SoEvenMod r hr t ht) (w : List (Fin r)) :
    wordOp (dualOpE X) w =
      ((-1 : ℂ) ^ w.length * qParam t ^ (-degHalfNorm (wordDeg w))) •
        (X.opKDeg (wordDeg w) ∘ₗ wordOp X.opE w.reverse).dualMap := by
  induction w with
  | nil => simp [degHalfNorm_zero, opKDeg_zero]
  | cons i xs ih =>
    rw [wordOp_cons, ih, LinearMap.comp_smul, dualOpE, dualMap_comp,
      LinearMap.comp_neg, dualMap_neg, smul_neg, ← neg_smul]
    have hcomp : X.opKDeg (wordDeg xs) ∘ₗ wordOp X.opE xs.reverse ∘ₗ X.opK i ∘ₗ X.opE i =
        qParam t ^ (-degPair r (Pi.single i 1) (wordDeg xs)) •
          (X.opKDeg (wordDeg (i :: xs)) ∘ₗ wordOp X.opE (i :: xs).reverse) := by
      have hdeg : wordDeg xs.reverse = wordDeg xs := wordDeg_reverse xs
      calc X.opKDeg (wordDeg xs) ∘ₗ wordOp X.opE xs.reverse ∘ₗ X.opK i ∘ₗ X.opE i
          = X.opKDeg (wordDeg xs) ∘ₗ ((wordOp X.opE xs.reverse ∘ₗ X.opK i) ∘ₗ X.opE i) := by
              simp only [LinearMap.comp_assoc]
        _ = X.opKDeg (wordDeg xs) ∘ₗ
              ((qParam t ^ (-degPair r (Pi.single i 1) (wordDeg xs)) •
                (X.opK i ∘ₗ wordOp X.opE xs.reverse)) ∘ₗ X.opE i) := by
              rw [wordOp_opE_comp_opK, hdeg]
        _ = qParam t ^ (-degPair r (Pi.single i 1) (wordDeg xs)) •
              ((X.opKDeg (wordDeg xs) ∘ₗ X.opK i) ∘ₗ
                (wordOp X.opE xs.reverse ∘ₗ X.opE i)) := by
              simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc]
        _ = qParam t ^ (-degPair r (Pi.single i 1) (wordDeg xs)) •
              (X.opKDeg (wordDeg (i :: xs)) ∘ₗ wordOp X.opE (i :: xs).reverse) := by
              rw [wordDeg_cons, add_comm (Pi.single i 1), opKDeg_add, opKDeg_single,
                List.reverse_cons, wordOp_append, wordOp_singleton]
    have hcomp' : (X.opKDeg (wordDeg xs) ∘ₗ wordOp X.opE xs.reverse) ∘ₗ (X.opK i ∘ₗ X.opE i) =
        qParam t ^ (-degPair r (Pi.single i 1) (wordDeg xs)) •
          (X.opKDeg (wordDeg (i :: xs)) ∘ₗ wordOp X.opE (i :: xs).reverse) := by
      simpa only [LinearMap.comp_assoc] using hcomp
    rw [hcomp', dualMap_smul, smul_smul]
    congr 1
    rw [List.length_cons, pow_succ, wordDeg_cons, degHalfNorm_add_single r hr, neg_add,
      zpow_add₀ (qParam_ne_zero t)]
    ring

private lemma wordOp_dualOpF (X : SoEvenMod r hr t ht) (w : List (Fin r)) :
    wordOp (dualOpF X) w =
      ((-1 : ℂ) ^ w.length * qParam t ^ (degHalfNorm (wordDeg w))) •
        (wordOp X.opF w.reverse ∘ₗ X.opKDegInv (wordDeg w)).dualMap := by
  induction w with
  | nil => simp [degHalfNorm_zero, opKDegInv_zero]
  | cons i xs ih =>
    rw [wordOp_cons, ih, LinearMap.comp_smul, dualOpF, dualMap_comp,
      LinearMap.comp_neg, dualMap_neg, smul_neg, ← neg_smul]
    have hcomp : wordOp X.opF xs.reverse ∘ₗ X.opKDegInv (wordDeg xs) ∘ₗ X.opF i ∘ₗ X.opKInv i =
        qParam t ^ degPair r (Pi.single i 1) (wordDeg xs) •
          (wordOp X.opF (i :: xs).reverse ∘ₗ X.opKDegInv (wordDeg (i :: xs))) := by
      calc wordOp X.opF xs.reverse ∘ₗ X.opKDegInv (wordDeg xs) ∘ₗ X.opF i ∘ₗ X.opKInv i
          = wordOp X.opF xs.reverse ∘ₗ ((X.opKDegInv (wordDeg xs) ∘ₗ X.opF i) ∘ₗ X.opKInv i) := by
              simp only [LinearMap.comp_assoc]
        _ = wordOp X.opF xs.reverse ∘ₗ
              ((qParam t ^ degPair r (wordDeg xs) (Pi.single i 1) •
                (X.opF i ∘ₗ X.opKDegInv (wordDeg xs))) ∘ₗ X.opKInv i) := by
              rw [opKDegInv_comp_opF]
        _ = qParam t ^ degPair r (Pi.single i 1) (wordDeg xs) •
              ((wordOp X.opF xs.reverse ∘ₗ X.opF i) ∘ₗ
                (X.opKDegInv (wordDeg xs) ∘ₗ X.opKInv i)) := by
              rw [degPair_symm]
              simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc]
        _ = qParam t ^ degPair r (Pi.single i 1) (wordDeg xs) •
              (wordOp X.opF (i :: xs).reverse ∘ₗ X.opKDegInv (wordDeg (i :: xs))) := by
              rw [wordDeg_cons, add_comm (Pi.single i 1), opKDegInv_add, opKDegInv_single,
                List.reverse_cons, wordOp_append, wordOp_singleton]
    have hcomp' : (wordOp X.opF xs.reverse ∘ₗ X.opKDegInv (wordDeg xs)) ∘ₗ
          (X.opF i ∘ₗ X.opKInv i) =
        qParam t ^ degPair r (Pi.single i 1) (wordDeg xs) •
          (wordOp X.opF (i :: xs).reverse ∘ₗ X.opKDegInv (wordDeg (i :: xs))) := by
      simpa only [LinearMap.comp_assoc] using hcomp
    rw [hcomp', dualMap_smul, smul_smul]
    congr 1
    rw [List.length_cons, pow_succ, wordDeg_cons, degHalfNorm_add_single r hr,
      zpow_add₀ (qParam_ne_zero t)]
    ring

/-- Right dual $U_q(\mathfrak{so}_{2r})$-module $X^*$ on `Module.Dual ℂ X.carrier`. -/
noncomputable def dualMod (X : SoEvenMod r hr t ht) : SoEvenMod r hr t ht where
  carrier := Module.Dual ℂ X.carrier
  wtSupp := X.wtSupp.image Neg.neg
  wtProj w := (X.wtProj (-w)).dualMap
  wtProj_idem w := by rw [dualMap_comp, X.wtProj_idem]
  wtProj_orth w₁ w₂ hne := by
    rw [dualMap_comp,
      X.wtProj_orth (-w₂) (-w₁) (fun h ↦ hne (neg_inj.mp h.symm)), dualMap_zero]
  wtProj_eq_zero_of_notMem w hw := by
    have hnot : -w ∉ X.wtSupp := fun h ↦ hw (Finset.mem_image.mpr ⟨-w, h, neg_neg w⟩)
    rw [X.wtProj_eq_zero_of_notMem (-w) hnot, dualMap_zero]
  sum_wtProj := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
    have hneg : (∑ x ∈ X.wtSupp, (X.wtProj (-(-x))).dualMap) =
        ∑ x ∈ X.wtSupp, (X.wtProj x).dualMap :=
      Finset.sum_congr rfl fun x _ ↦ by rw [neg_neg]
    rw [hneg, ← dualMap_sum, X.sum_wtProj, LinearMap.dualMap_id]
  opE := dualOpE X
  opF := dualOpF X
  opE_wtProj i w := by
    simp only [dualOpE, dualMap_comp, LinearMap.comp_neg, LinearMap.neg_comp]
    congr 2
    have h1 : X.wtProj (-w) ∘ₗ X.opK i = X.opK i ∘ₗ X.wtProj (-w) := by
      rw [opK_def, wtProj_comp_wtDiag, wtDiag_comp_wtProj]
    have h2 : X.wtProj (-w) ∘ₗ X.opE i = X.opE i ∘ₗ X.wtProj (-(w + soEvenSimpleRoot r i)) := by
      have heq : -(w + soEvenSimpleRoot r i) + soEvenSimpleRoot r i = -w := by abel
      have := X.opE_wtProj i (-(w + soEvenSimpleRoot r i))
      rw [heq] at this
      exact this
    calc (X.opK i ∘ₗ X.opE i) ∘ₗ X.wtProj (-(w + soEvenSimpleRoot r i))
        = X.opK i ∘ₗ (X.opE i ∘ₗ X.wtProj (-(w + soEvenSimpleRoot r i))) :=
            LinearMap.comp_assoc _ _ _
      _ = X.opK i ∘ₗ (X.wtProj (-w) ∘ₗ X.opE i) := by rw [← h2]
      _ = (X.opK i ∘ₗ X.wtProj (-w)) ∘ₗ X.opE i := (LinearMap.comp_assoc _ _ _).symm
      _ = (X.wtProj (-w) ∘ₗ X.opK i) ∘ₗ X.opE i := by rw [← h1]
      _ = X.wtProj (-w) ∘ₗ X.opK i ∘ₗ X.opE i := LinearMap.comp_assoc _ _ _
  opF_wtProj i w := by
    simp only [dualOpF, dualMap_comp, LinearMap.comp_neg, LinearMap.neg_comp]
    congr 2
    have h1 : X.opKInv i ∘ₗ X.wtProj (-(w - soEvenSimpleRoot r i)) =
        X.wtProj (-(w - soEvenSimpleRoot r i)) ∘ₗ X.opKInv i := by
      rw [opKInv_def, wtDiag_comp_wtProj, wtProj_comp_wtDiag]
    have h2 : X.wtProj (-w) ∘ₗ X.opF i = X.opF i ∘ₗ X.wtProj (-(w - soEvenSimpleRoot r i)) := by
      have heq : -(w - soEvenSimpleRoot r i) - soEvenSimpleRoot r i = -w := by abel
      have := X.opF_wtProj i (-(w - soEvenSimpleRoot r i))
      rw [heq] at this
      exact this
    calc (X.opF i ∘ₗ X.opKInv i) ∘ₗ X.wtProj (-(w - soEvenSimpleRoot r i))
        = X.opF i ∘ₗ (X.opKInv i ∘ₗ X.wtProj (-(w - soEvenSimpleRoot r i))) :=
            LinearMap.comp_assoc _ _ _
      _ = X.opF i ∘ₗ (X.wtProj (-(w - soEvenSimpleRoot r i)) ∘ₗ X.opKInv i) := by rw [h1]
      _ = (X.opF i ∘ₗ X.wtProj (-(w - soEvenSimpleRoot r i))) ∘ₗ X.opKInv i :=
            (LinearMap.comp_assoc _ _ _).symm
      _ = (X.wtProj (-w) ∘ₗ X.opF i) ∘ₗ X.opKInv i := by rw [← h2]
      _ = X.wtProj (-w) ∘ₗ X.opF i ∘ₗ X.opKInv i := LinearMap.comp_assoc _ _ _
  comm_EF i j := by
    simp only [dualOpE, dualOpF, dualMap_comp, LinearMap.neg_comp,
      LinearMap.comp_neg, neg_neg, ← dualMap_sub]
    have hcommK : X.opKInv j ∘ₗ X.opK i = X.opK i ∘ₗ X.opKInv j := by
      rw [opKInv_def, opK_def, wtDiag_comp_wtDiag, wtDiag_comp_wtDiag]
      congr 1; funext w; ring
    have hswap : (X.opF j ∘ₗ X.opKInv j) ∘ₗ (X.opK i ∘ₗ X.opE i) =
        X.opK i ∘ₗ (X.opF j ∘ₗ X.opE i) ∘ₗ X.opKInv j := by
      have h1 : X.opF j ∘ₗ X.opK i = qParam t ^ soEvenCartanMat r i j • (X.opK i ∘ₗ X.opF j) :=
        opF_comp_opK X i j
      have h2 : X.opKInv j ∘ₗ X.opE i =
          qParam t ^ (-soEvenCartanMat r j i) • (X.opE i ∘ₗ X.opKInv j) :=
        opKInv_comp_opE X j i
      calc (X.opF j ∘ₗ X.opKInv j) ∘ₗ (X.opK i ∘ₗ X.opE i)
          = X.opF j ∘ₗ (X.opKInv j ∘ₗ X.opK i) ∘ₗ X.opE i := by simp only [LinearMap.comp_assoc]
        _ = X.opF j ∘ₗ (X.opK i ∘ₗ X.opKInv j) ∘ₗ X.opE i := by rw [hcommK]
        _ = (X.opF j ∘ₗ X.opK i) ∘ₗ (X.opKInv j ∘ₗ X.opE i) := by
              simp only [LinearMap.comp_assoc]
        _ = (qParam t ^ soEvenCartanMat r i j • (X.opK i ∘ₗ X.opF j)) ∘ₗ
              (qParam t ^ (-soEvenCartanMat r j i) • (X.opE i ∘ₗ X.opKInv j)) := by
              rw [h1, h2]
        _ = (qParam t ^ soEvenCartanMat r i j * qParam t ^ (-soEvenCartanMat r j i)) •
              (X.opK i ∘ₗ (X.opF j ∘ₗ X.opE i) ∘ₗ X.opKInv j) := by
              rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
              simp only [LinearMap.comp_assoc]
        _ = X.opK i ∘ₗ (X.opF j ∘ₗ X.opE i) ∘ₗ X.opKInv j := by
              rw [soEvenCartanMat_symm r j i, ← zpow_add₀ (qParam_ne_zero t), add_neg_cancel,
                zpow_zero, one_smul]
    have hdiff : (X.opF j ∘ₗ X.opKInv j) ∘ₗ (X.opK i ∘ₗ X.opE i) -
          (X.opK i ∘ₗ X.opE i) ∘ₗ (X.opF j ∘ₗ X.opKInv j) =
        -(X.opK i ∘ₗ (X.opE i ∘ₗ X.opF j - X.opF j ∘ₗ X.opE i) ∘ₗ X.opKInv j) := by
      rw [hswap]
      simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
      abel
    rw [hdiff, X.comm_EF i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsum_comm : ∀ f : SoEvenWt r → ℂ,
          (X.opK i ∘ₗ (∑ w ∈ X.wtSupp, f w • X.wtProj w) ∘ₗ X.opKInv i) =
            ∑ w ∈ X.wtSupp, f w • X.wtProj w := fun f ↦ by
        have h1 : X.opK i ∘ₗ X.wtDiag f ∘ₗ X.opKInv i = X.wtDiag f := by
          rw [opK_def, opKInv_def, wtDiag_comp_wtDiag, wtDiag_comp_wtDiag]
          congr 1; funext w
          rw [← mul_assoc, mul_comm (qParam t ^ _), mul_assoc, ← zpow_add₀ (qParam_ne_zero t),
            add_neg_cancel, zpow_zero, mul_one]
        exact h1
      have hKsimp : -(X.opK i ∘ₗ ((qDiff t)⁻¹ •
            (∑ w ∈ X.wtSupp, (qParam t ^ soEvenCartanPair r w i -
              qParam t ^ (-soEvenCartanPair r w i)) • X.wtProj w)) ∘ₗ X.opKInv i) =
          (qDiff t)⁻¹ • ∑ w ∈ X.wtSupp,
            (qParam t ^ (-soEvenCartanPair r w i) - qParam t ^ soEvenCartanPair r w i) •
              X.wtProj w := by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, hsum_comm, ← smul_neg,
          ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← neg_smul, neg_sub]
      rw [hKsimp, dualMap_smul, dualMap_sum,
        Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [dualMap_smul, neg_neg, soEvenCartanPair_neg, neg_neg]
    · simp [hij, dualMap_zero]
  radE_zero ν f hf := by
    rw [wordEval_apply]
    have hlen : ∀ w : Word r ν, w.1.length = ∑ i : Fin r, ν i := fun w ↦ by
      rw [length_eq_sum_wordDeg, w.2]
    have hrw : ∀ w : Word r ν, f w • wordOp (dualOpE X) w.1 =
        ((-1 : ℂ) ^ (∑ i : Fin r, ν i) * qParam t ^ (-degHalfNorm ν)) •
          (X.opKDeg ν ∘ₗ (f w • wordOp X.opE (reverseWord w).1)).dualMap := fun w ↦ by
      rw [wordOp_dualOpE, w.2, hlen w, LinearMap.comp_smul, dualMap_smul, smul_smul,
        smul_smul, mul_comm (f w)]
      rfl
    rw [Finset.sum_congr rfl (fun w _ ↦ hrw w), ← Finset.smul_sum,
      ← dualMap_sum, ← linearMap_comp_sum]
    have hsum : (∑ w : Word r ν, f w • wordOp X.opE (reverseWord w).1) =
        wordEval X.opE (wordRev f) := by
      rw [wordEval_apply]
      refine Fintype.sum_equiv
        ⟨reverseWord, reverseWord, reverseWord_reverseWord, reverseWord_reverseWord⟩ _ _ ?_
      intro w
      simp
    rw [hsum, X.radE_zero ν (wordRev f) (wordRev_mem_lusztigRad hf), LinearMap.comp_zero,
      dualMap_zero, smul_zero]
  radF_zero ν f hf := by
    rw [wordEval_apply]
    have hlen : ∀ w : Word r ν, w.1.length = ∑ i : Fin r, ν i := fun w ↦ by
      rw [length_eq_sum_wordDeg, w.2]
    have hrw : ∀ w : Word r ν, f w • wordOp (dualOpF X) w.1 =
        ((-1 : ℂ) ^ (∑ i : Fin r, ν i) * qParam t ^ (degHalfNorm ν)) •
          ((f w • wordOp X.opF (reverseWord w).1) ∘ₗ X.opKDegInv ν).dualMap := fun w ↦ by
      rw [wordOp_dualOpF, w.2, hlen w, LinearMap.smul_comp, dualMap_smul, smul_smul,
        smul_smul, mul_comm (f w)]
      rfl
    rw [Finset.sum_congr rfl (fun w _ ↦ hrw w), ← Finset.smul_sum,
      ← dualMap_sum, ← linearMap_sum_comp]
    have hsum : (∑ w : Word r ν, f w • wordOp X.opF (reverseWord w).1) =
        wordEval X.opF (wordRev f) := by
      rw [wordEval_apply]
      refine Fintype.sum_equiv
        ⟨reverseWord, reverseWord, reverseWord_reverseWord, reverseWord_reverseWord⟩ _ _ ?_
      intro w
      simp
    rw [hsum, X.radF_zero ν (wordRev f) (wordRev_mem_lusztigRad hf), LinearMap.zero_comp,
      dualMap_zero, smul_zero]

lemma dualMod_wtDiag (X : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ) :
    (dualMod X).wtDiag f = (X.wtDiag fun w ↦ f (-w)).dualMap := by
  rw [wtDiag_def, wtDiag_def]
  dsimp +instances only [dualMod]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h), dualMap_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [neg_neg, dualMap_smul]

@[simp] lemma dualMod_opK (X : SoEvenMod r hr t ht) (i : Fin r) :
    (dualMod X).opK i = (X.opKInv i).dualMap := by
  rw [opK_def, dualMod_wtDiag, opKInv_def]
  congr 2; funext w
  rw [soEvenCartanPair_neg]

@[simp] lemma dualMod_opKInv (X : SoEvenMod r hr t ht) (i : Fin r) :
    (dualMod X).opKInv i = (X.opK i).dualMap := by
  rw [opKInv_def, dualMod_wtDiag, opK_def]
  congr 2; funext w
  rw [soEvenCartanPair_neg, neg_neg]

@[simp] lemma dualMod_opK2Rho (X : SoEvenMod r hr t ht) :
    (dualMod X).opK2Rho = (X.opK2RhoInv).dualMap := by
  rw [opK2Rho_def, dualMod_wtDiag, opK2RhoInv_def]
  congr 2; funext w
  rw [AddSubgroup.coe_neg, soEvenInner4_neg_left]

@[simp] lemma dualMod_opK2RhoInv (X : SoEvenMod r hr t ht) :
    (dualMod X).opK2RhoInv = (X.opK2Rho).dualMap := by
  rw [opK2RhoInv_def, dualMod_wtDiag, opK2Rho_def]
  congr 2; funext w
  rw [AddSubgroup.coe_neg, soEvenInner4_neg_left, neg_neg]

/-! ### Exact Pairing and Right Rigidity -/

private lemma tensorMap_neg_left {U V W Z : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (f : U →ₗ[ℂ] V) (g : W →ₗ[ℂ] Z) :
    TensorProduct.map (-f) g = -TensorProduct.map f g := by
  apply TensorProduct.ext'; intro u w; simp [TensorProduct.neg_tmul]

private lemma tensorMap_sum_left {ι U V W Z : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (s : Finset ι) (f : ι → U →ₗ[ℂ] V) (g : W →ₗ[ℂ] Z) :
    TensorProduct.map (∑ i ∈ s, f i) g = ∑ i ∈ s, TensorProduct.map (f i) g := by
  apply TensorProduct.ext'; intro u w; simp [TensorProduct.sum_tmul]

private lemma tensorMap_dualMap_coevaluation {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A B : V →ₗ[ℂ] V) :
    TensorProduct.map A B.dualMap (coevaluation ℂ V 1) =
      TensorProduct.map (A ∘ₗ B) LinearMap.id (coevaluation ℂ V 1) := by
  classical
  rw [coevaluation_apply_one, map_sum, map_sum]
  set bV := Module.Basis.ofVectorSpace ℂ V
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
  have hcoord : ∀ i : Module.Basis.ofVectorSpaceIndex ℂ V,
      B.dualMap (bV.coord i) = ∑ j : Module.Basis.ofVectorSpaceIndex ℂ V,
        (bV.coord i (B (bV j))) • bV.coord j := fun i ↦ by
    apply bV.ext; intro k
    simp only [LinearMap.dualMap_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; simp [Ne.symm hxk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  simp_rw [hcoord, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul, ← map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.sum_tmul, ← map_sum]
  congr 2
  simp only [Module.Basis.coord_apply]
  exact bV.sum_repr (B (bV j))

/-- Evaluation morphism $\varepsilon_X : X^* \otimes X \to \mathbb{1}$. -/
noncomputable def evalHom (X : SoEvenMod r hr t ht) :
    tensorMod (dualMod X) X ⟶ unitMod r hr t ht where
  toLinearMap := contractLeft ℂ X.carrier
  map_wtProj w := by
    change contractLeft ℂ X.carrier ∘ₗ
        (∑ p ∈ ((X.wtSupp.image Neg.neg) ×ˢ X.wtSupp).filter (fun p ↦ p.1 + p.2 = w),
          TensorProduct.map (X.wtProj (-p.1)).dualMap (X.wtProj p.2)) =
      (if w = 0 then (LinearMap.id : ℂ →ₗ[ℂ] ℂ) else 0) ∘ₗ contractLeft ℂ X.carrier
    apply TensorProduct.ext'; intro φ x
    simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
      TensorProduct.map_tmul, map_sum, contractLeft_apply, LinearMap.dualMap_apply]
    have horth : ∀ p ∈ ((X.wtSupp.image Neg.neg) ×ˢ X.wtSupp).filter (fun p ↦ p.1 + p.2 = w),
        φ (X.wtProj (-p.1) (X.wtProj p.2 x)) =
          if w = 0 ∧ p.1 = -p.2 then φ (X.wtProj p.2 x) else 0 := fun p hp ↦ by
      have hsum : p.1 + p.2 = w := (Finset.mem_filter.mp hp).2
      by_cases h12 : -p.1 = p.2
      · have hw : w = 0 := by rw [← hsum, ← h12]; abel
        have hp1 : p.1 = -p.2 := by rw [← h12, neg_neg]
        simp only [hw, hp1, and_self, ↓reduceIte, neg_neg]
        have := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ φ (f x)) (X.wtProj_idem p.2)
        simpa using this
      · have hnot : ¬(w = 0 ∧ p.1 = -p.2) := fun ⟨_, hp1⟩ ↦ h12 (by rw [hp1, neg_neg])
        simp only [hnot, ↓reduceIte]
        have := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ φ (f x))
          (X.wtProj_orth (-p.1) p.2 h12)
        simpa using this
    rw [Finset.sum_congr rfl horth]
    by_cases hw : w = 0
    · subst hw
      simp only [↓reduceIte, LinearMap.id_apply, true_and]
      have hmem : ∀ u ∈ X.wtSupp,
          (-u, u) ∈ ((X.wtSupp.image Neg.neg) ×ˢ X.wtSupp).filter (fun p ↦ p.1 + p.2 = 0) :=
        fun u hu ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨u, hu, rfl⟩, hu⟩, neg_add_cancel u⟩
      have hfilt : (∑ p ∈ ((X.wtSupp.image Neg.neg) ×ˢ X.wtSupp).filter (fun p ↦ p.1 + p.2 = 0),
            if p.1 = -p.2 then φ (X.wtProj p.2 x) else 0) =
          ∑ u ∈ X.wtSupp, φ (X.wtProj u x) := by
        refine Finset.sum_bij' (fun p _ ↦ p.2) (fun u _ ↦ (-u, u)) ?_ ?_ ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        · intro u hu; exact hmem u hu
        · intro p hp
          have hsum : p.1 + p.2 = 0 := (Finset.mem_filter.mp hp).2
          exact Prod.ext (eq_neg_of_add_eq_zero_left hsum).symm rfl
        · intro u _; rfl
        · intro p hp
          have hsum : p.1 + p.2 = 0 := (Finset.mem_filter.mp hp).2
          simp [eq_neg_of_add_eq_zero_left hsum]
      rw [hfilt, ← map_sum]
      have := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ φ (f x)) X.sum_wtProj
      simpa using this
    · simp only [hw, ↓reduceIte, LinearMap.zero_apply, false_and, Finset.sum_const_zero]
  map_opE i := by
    let fK : Module.Dual ℂ X.carrier →ₗ[ℂ] Module.Dual ℂ X.carrier := (dualMod X).opKInv i
    have hfK : fK = (X.opK i).dualMap := dualMod_opKInv X i
    change contractLeft ℂ X.carrier ∘ₗ
        (TensorProduct.map (dualOpE X i) (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier) +
          TensorProduct.map fK (X.opE i)) =
      (0 : ℂ →ₗ[ℂ] ℂ) ∘ₗ contractLeft ℂ X.carrier
    rw [hfK]
    apply TensorProduct.ext'; intro φ x
    simp [dualOpE]
  map_opF i := by
    change contractLeft ℂ X.carrier ∘ₗ
        (TensorProduct.map (dualOpF X i) (X.opK i) +
          TensorProduct.map (LinearMap.id : Module.Dual ℂ X.carrier →ₗ[ℂ] _) (X.opF i)) =
      (0 : ℂ →ₗ[ℂ] ℂ) ∘ₗ contractLeft ℂ X.carrier
    apply TensorProduct.ext'; intro φ x
    have hk : X.opKInv i (X.opK i x) = x := by
      have h := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ f x) (opKInv_comp_opK X i)
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
    simp [dualOpF, hk]

/-- Coevaluation morphism $\eta_X : \mathbb{1} \to X \otimes X^*$. -/
noncomputable def coevalHom (X : SoEvenMod r hr t ht) :
    unitMod r hr t ht ⟶ tensorMod X (dualMod X) where
  toLinearMap := coevaluation ℂ X.carrier
  map_wtProj w := by
    change coevaluation ℂ X.carrier ∘ₗ (if w = 0 then (LinearMap.id : ℂ →ₗ[ℂ] ℂ) else 0) =
      (∑ p ∈ (X.wtSupp ×ˢ (X.wtSupp.image Neg.neg)).filter (fun p ↦ p.1 + p.2 = w),
        TensorProduct.map (X.wtProj p.1) (X.wtProj (-p.2)).dualMap) ∘ₗ coevaluation ℂ X.carrier
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply]
    have hterm : ∀ p ∈ (X.wtSupp ×ˢ (X.wtSupp.image Neg.neg)).filter (fun p ↦ p.1 + p.2 = w),
        TensorProduct.map (X.wtProj p.1) (X.wtProj (-p.2)).dualMap (coevaluation ℂ X.carrier 1) =
          if w = 0 ∧ p.2 = -p.1 then
            TensorProduct.map (X.wtProj p.1) LinearMap.id (coevaluation ℂ X.carrier 1)
          else 0 := fun p hp ↦ by
      rw [tensorMap_dualMap_coevaluation]
      have hsum : p.1 + p.2 = w := (Finset.mem_filter.mp hp).2
      by_cases h12 : p.1 = -p.2
      · have hw : w = 0 := by rw [← hsum, h12]; abel
        have hp2 : p.2 = -p.1 := by rw [h12, neg_neg]
        simp only [hw, hp2, and_self, ↓reduceIte, neg_neg, X.wtProj_idem]
      · have hnot : ¬(w = 0 ∧ p.2 = -p.1) := fun ⟨_, hp2⟩ ↦ h12 (by rw [hp2, neg_neg])
        simp only [hnot, ↓reduceIte, X.wtProj_orth p.1 (-p.2) h12, TensorProduct.map_zero_left,
          LinearMap.zero_apply]
    rw [Finset.sum_congr rfl hterm]
    by_cases hw : w = 0
    · subst hw
      simp only [↓reduceIte, LinearMap.id_apply, true_and]
      have hmem : ∀ u ∈ X.wtSupp,
          (u, -u) ∈ (X.wtSupp ×ˢ (X.wtSupp.image Neg.neg)).filter (fun p ↦ p.1 + p.2 = 0) :=
        fun u hu ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩, add_neg_cancel u⟩
      have hfilt : (∑ p ∈ (X.wtSupp ×ˢ (X.wtSupp.image Neg.neg)).filter (fun p ↦ p.1 + p.2 = 0),
            if p.2 = -p.1 then
              TensorProduct.map (X.wtProj p.1) LinearMap.id (coevaluation ℂ X.carrier 1)
            else 0) =
          ∑ u ∈ X.wtSupp,
            TensorProduct.map (X.wtProj u) LinearMap.id (coevaluation ℂ X.carrier 1) := by
        refine Finset.sum_bij' (fun p _ ↦ p.1) (fun u _ ↦ (u, -u)) ?_ ?_ ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro u hu; exact hmem u hu
        · intro p hp
          have hsum : p.1 + p.2 = 0 := (Finset.mem_filter.mp hp).2
          exact Prod.ext rfl (eq_neg_of_add_eq_zero_right hsum).symm
        · intro u _; rfl
        · intro p hp
          have hsum : p.1 + p.2 = 0 := (Finset.mem_filter.mp hp).2
          simp [eq_neg_of_add_eq_zero_right hsum]
      rw [hfilt, ← LinearMap.sum_apply, ← tensorMap_sum_left, X.sum_wtProj,
        TensorProduct.map_id, LinearMap.id_apply]
    · simp [hw]
  map_opE i := by
    change coevaluation ℂ X.carrier ∘ₗ (0 : ℂ →ₗ[ℂ] ℂ) =
      (TensorProduct.map (X.opE i) (LinearMap.id : Module.Dual ℂ X.carrier →ₗ[ℂ] _) +
        TensorProduct.map (X.opKInv i) (dualOpE X i)) ∘ₗ coevaluation ℂ X.carrier
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, LinearMap.add_apply, dualOpE]
    rw [tensorMap_dualMap_coevaluation, LinearMap.comp_neg, ← LinearMap.comp_assoc,
      opKInv_comp_opK, LinearMap.id_comp, tensorMap_neg_left, LinearMap.neg_apply,
      add_neg_cancel]
  map_opF i := by
    let fK : Module.Dual ℂ X.carrier →ₗ[ℂ] Module.Dual ℂ X.carrier := (dualMod X).opK i
    have hfK : fK = (X.opKInv i).dualMap := dualMod_opK X i
    change coevaluation ℂ X.carrier ∘ₗ (0 : ℂ →ₗ[ℂ] ℂ) =
      (TensorProduct.map (X.opF i) fK +
        TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier) (dualOpF X i)) ∘ₗ
      coevaluation ℂ X.carrier
    rw [hfK]
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, LinearMap.add_apply, dualOpF]
    rw [tensorMap_dualMap_coevaluation, tensorMap_dualMap_coevaluation, LinearMap.id_comp,
      tensorMap_neg_left, LinearMap.neg_apply, add_neg_cancel]

/-- Right exact pairing `(X, dualMod X)` in `SoEvenMod`. -/
@[instance_reducible]
noncomputable def dualExactPairing (X : SoEvenMod r hr t ht) : ExactPairing X (dualMod X) where
  coevaluation' := coevalHom X
  evaluation' := evalHom X
  coevaluation_evaluation' := by
    apply SoEvenModHom.ext
    simp only [comp_toLinearMap, whiskerLeft_toLinearMap, whiskerRight_toLinearMap,
      associator_inv_toLinearMap, leftUnitor_inv_toLinearMap, rightUnitor_hom_toLinearMap]
    exact contractLeft_assoc_coevaluation ℂ X.carrier
  evaluation_coevaluation' := by
    apply SoEvenModHom.ext
    simp only [comp_toLinearMap, whiskerLeft_toLinearMap, whiskerRight_toLinearMap,
      associator_hom_toLinearMap, leftUnitor_hom_toLinearMap, rightUnitor_inv_toLinearMap]
    exact contractLeft_assoc_coevaluation' ℂ X.carrier

noncomputable instance instHasRightDual (X : SoEvenMod r hr t ht) : HasRightDual X where
  rightDual := dualMod X
  exact := dualExactPairing X

noncomputable instance instRightRigidCategory : RightRigidCategory (SoEvenMod r hr t ht) where

lemma rightDual_eq (X : SoEvenMod r hr t ht) : (Xᘁ : SoEvenMod r hr t ht) = dualMod X :=
  rfl

@[simp] lemma evaluation_toLinearMap (X : SoEvenMod r hr t ht) :
    (ε_ X Xᘁ).toLinearMap = contractLeft ℂ X.carrier := rfl

@[simp] lemma coevaluation_toLinearMap (X : SoEvenMod r hr t ht) :
    (η_ X Xᘁ).toLinearMap = coevaluation ℂ X.carrier := rfl

@[simp] lemma rightAdjointMate_toLinearMap {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) :
    (fᘁ).toLinearMap = f.toLinearMap.dualMap := by
  apply LinearMap.ext; intro φ
  apply LinearMap.ext; intro x
  have h := congrArg (fun g : Yᘁ ⊗ X ⟶ 𝟙_ (SoEvenMod r hr t ht) ↦ g.toLinearMap (φ ⊗ₜ[ℂ] x))
    (rightAdjointMate_comp_evaluation f)
  simp only [comp_toLinearMap, whiskerRight_toLinearMap,
    whiskerLeft_toLinearMap, evaluation_toLinearMap] at h
  exact h

/-! ### Monoidal Pivotal Isomorphism -/

private abbrev asDual {X : SoEvenMod r hr t ht} (φ : Xᘁ.carrier) : Module.Dual ℂ X.carrier := φ

private lemma dualMod_dualMod_opE_apply (X : SoEvenMod r hr t ht) (i : Fin r)
    (F : Module.Dual ℂ (Module.Dual ℂ X.carrier)) (φ : Module.Dual ℂ X.carrier) :
    asDual (X := dualMod X) ((dualMod (dualMod X)).opE i F) φ =
      F ((qParam t ^ (2 : ℤ) • X.opE i).dualMap φ) := by
  have hK : ∀ ψ : Module.Dual ℂ X.carrier, ((dualMod X).opK i) ψ = (X.opKInv i).dualMap ψ :=
    fun ψ ↦ congrArg (fun g : Module.Dual ℂ X.carrier →ₗ[ℂ] _ ↦ g ψ) (dualMod_opK X i)
  have hcomp : X.opK i ∘ₗ X.opE i ∘ₗ X.opKInv i = qParam t ^ (2 : ℤ) • X.opE i := by
    rw [opE_comp_opKInv, LinearMap.comp_smul, ← LinearMap.comp_assoc,
      opK_comp_opKInv, LinearMap.id_comp, soEvenCartanMat_diag hr]
  change F (-((dualMod X).opK i (dualOpE X i φ))) = _
  rw [hK]
  congr 1
  apply LinearMap.ext; intro x
  have hx := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ φ (g x)) hcomp
  change (-(X.opKInv i).dualMap (dualOpE X i φ)) x = _
  rw [dualOpE, LinearMap.neg_apply, LinearMap.dualMap_apply, LinearMap.dualMap_apply,
    LinearMap.neg_apply, LinearMap.comp_apply, map_neg, neg_neg]
  simpa only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    smul_eq_mul] using hx

private lemma dualMod_dualMod_opF_apply (X : SoEvenMod r hr t ht) (i : Fin r)
    (F : Module.Dual ℂ (Module.Dual ℂ X.carrier)) (φ : Module.Dual ℂ X.carrier) :
    asDual (X := dualMod X) ((dualMod (dualMod X)).opF i F) φ =
      F ((qParam t ^ (-2 : ℤ) • X.opF i).dualMap φ) := by
  have hK : ∀ ψ : Module.Dual ℂ X.carrier, ((dualMod X).opKInv i) ψ = (X.opK i).dualMap ψ :=
    fun ψ ↦ congrArg (fun g : Module.Dual ℂ X.carrier →ₗ[ℂ] _ ↦ g ψ) (dualMod_opKInv X i)
  have hcomp : X.opK i ∘ₗ X.opF i ∘ₗ X.opKInv i = qParam t ^ (-2 : ℤ) • X.opF i := by
    rw [← LinearMap.comp_assoc, opK_comp_opF, LinearMap.smul_comp, LinearMap.comp_assoc,
      opK_comp_opKInv, LinearMap.comp_id, soEvenCartanMat_diag hr]
  change F (-(dualOpF X i ((dualMod X).opKInv i φ))) = _
  rw [hK]
  congr 1
  apply LinearMap.ext; intro x
  have hx := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ φ (g x)) hcomp
  simpa [dualOpF, neg_neg] using hx

/-- Component $\varphi_X : X \cong X^{**}$ of the pivotal structure (`evalEquiv ∘ K_{2\rho}`). -/
noncomputable def pivotalIsoApp (X : SoEvenMod r hr t ht) :
    X ≅ (TauCeti.doubleRightDualFunctor (SoEvenMod r hr t ht)).obj X := by
  refine isoOfBijective
    { toLinearMap := (Module.evalEquiv ℂ X.carrier).toLinearMap ∘ₗ X.opK2Rho
      map_wtProj := fun w ↦ by
        apply LinearMap.ext; intro x
        apply LinearMap.ext; intro φ
        let φ' : Module.Dual ℂ X.carrier := φ
        have hcomm : X.opK2Rho ∘ₗ X.wtProj w = X.wtProj w ∘ₗ X.opK2Rho := by
          rw [opK2Rho_def, wtDiag_comp_wtProj, wtProj_comp_wtDiag]
        have hx := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ φ' (g x)) hcomm
        change φ' (X.opK2Rho (X.wtProj w x)) = φ' (X.wtProj (-(-w)) (X.opK2Rho x))
        rw [neg_neg]
        exact hx
      map_opE := fun i ↦ by
        apply LinearMap.ext; intro x
        apply LinearMap.ext; intro φ
        let φ' : Module.Dual ℂ X.carrier := φ
        have hx := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ φ' (g x)) (opK2Rho_comp_opE X i)
        change φ' (X.opK2Rho (X.opE i x)) =
          asDual (X := dualMod X)
            ((dualMod (dualMod X)).opE i (Module.evalEquiv ℂ X.carrier (X.opK2Rho x))) φ'
        rw [dualMod_dualMod_opE_apply]
        simpa only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.dualMap_apply,
          LinearMap.smul_apply, LinearMap.comp_apply, map_smul] using hx
      map_opF := fun i ↦ by
        apply LinearMap.ext; intro x
        apply LinearMap.ext; intro φ
        let φ' : Module.Dual ℂ X.carrier := φ
        have hx := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ φ' (g x)) (opK2Rho_comp_opF X i)
        change φ' (X.opK2Rho (X.opF i x)) =
          asDual (X := dualMod X)
            ((dualMod (dualMod X)).opF i (Module.evalEquiv ℂ X.carrier (X.opK2Rho x))) φ'
        rw [dualMod_dualMod_opF_apply]
        simpa only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.dualMap_apply,
          LinearMap.smul_apply, LinearMap.comp_apply, map_smul] using hx }
    (by
      have hbi : Function.Bijective X.opK2Rho :=
        Function.bijective_iff_has_inverse.mpr
          ⟨X.opK2RhoInv,
            fun x ↦ by
              have h := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ f x)
                (opK2RhoInv_comp_opK2Rho X)
              simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h,
            fun x ↦ by
              have h := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ f x)
                (opK2Rho_comp_opK2RhoInv X)
              simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h⟩
      exact (Module.evalEquiv ℂ X.carrier).bijective.comp hbi)

@[simp] lemma pivotalIsoApp_hom_toLinearMap (X : SoEvenMod r hr t ht) :
    (pivotalIsoApp X).hom.toLinearMap =
      (Module.evalEquiv ℂ X.carrier).toLinearMap ∘ₗ X.opK2Rho := rfl

@[simp] lemma pivotalIsoApp_inv_toLinearMap (X : SoEvenMod r hr t ht) :
    (pivotalIsoApp X).inv.toLinearMap =
      X.opK2RhoInv ∘ₗ (Module.evalEquiv ℂ X.carrier).symm.toLinearMap := by
  apply LinearMap.ext; intro F
  have h1 := congrArg
    (fun g : (TauCeti.doubleRightDualFunctor (SoEvenMod r hr t ht)).obj X ⟶
        (TauCeti.doubleRightDualFunctor (SoEvenMod r hr t ht)).obj X ↦ g.toLinearMap F)
    (pivotalIsoApp X).inv_hom_id
  have h2 : (Module.evalEquiv ℂ X.carrier)
      (X.opK2Rho ((pivotalIsoApp X).inv.toLinearMap F)) = F := h1
  have h3 := congrArg (fun G ↦ X.opK2RhoInv ((Module.evalEquiv ℂ X.carrier).symm G)) h2
  simp only [LinearEquiv.symm_apply_apply] at h3
  have hK := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g ((pivotalIsoApp X).inv.toLinearMap F))
    (opK2RhoInv_comp_opK2Rho X)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hK
  rw [← hK, h3]
  rfl

private lemma map_opK2Rho {X Y : SoEvenMod r hr t ht} (f : X ⟶ Y) :
    f.toLinearMap ∘ₗ X.opK2Rho = Y.opK2Rho ∘ₗ f.toLinearMap := by
  let S := X.wtSupp ∪ Y.wtSupp
  rw [opK2Rho_def, opK2Rho_def, wtDiag_eq_sum_of_subset X _ (s := S) Finset.subset_union_left,
    wtDiag_eq_sum_of_subset Y _ (s := S) Finset.subset_union_right, linearMap_comp_sum,
    linearMap_sum_comp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [LinearMap.comp_smul, LinearMap.smul_comp, f.map_wtProj w]

/-- Pivotal natural isomorphism `𝟭 (SoEvenMod r hr t ht) ≅ TauCeti.doubleRightDualFunctor _`. -/
noncomputable def pivotalIso (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    𝟭 (SoEvenMod r hr t ht) ≅ TauCeti.doubleRightDualFunctor (SoEvenMod r hr t ht) :=
  NatIso.ofComponents pivotalIsoApp fun {X Y} f ↦ by
    apply SoEvenModHom.ext
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro φ
    let φ' : Module.Dual ℂ Y.carrier := φ
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] Y.carrier ↦ φ' (g x)) (map_opK2Rho f)
    change φ' (Y.opK2Rho (f.toLinearMap x)) =
      (asDual (X := Yᘁ) (((fᘁᘁ).toLinearMap ((pivotalIsoApp X).hom.toLinearMap x)))) φ'
    rw [rightAdjointMate_toLinearMap, rightAdjointMate_toLinearMap]
    change φ' (Y.opK2Rho (f.toLinearMap x)) = φ' (f.toLinearMap (X.opK2Rho x))
    exact h.symm

@[simp] lemma pivotalIso_hom_app (X : SoEvenMod r hr t ht) :
    (pivotalIso r hr t ht).hom.app X = (pivotalIsoApp X).hom := rfl

private lemma rightDualUnitIso_hom_apply (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0)
    (φ : Module.Dual ℂ ℂ) :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (SoEvenMod r hr t ht))).exact
        exactPairingUnit).hom.toLinearMap φ = φ 1 := by
  let e := rightDualIso (RightRigidCategory.rightDual (𝟙_ (SoEvenMod r hr t ht))).exact
    exactPairingUnit
  let f : Module.Dual ℂ ℂ →ₗ[ℂ] ℂ := e.hom.toLinearMap
  have h := congrArg (fun g : (𝟙_ (SoEvenMod r hr t ht))ᘁ ⊗ 𝟙_ (SoEvenMod r hr t ht) ⟶
        𝟙_ (SoEvenMod r hr t ht) ↦ g.toLinearMap (φ ⊗ₜ[ℂ] (1 : ℂ)))
    (rightDualIso_hom_whiskerRight_evaluation
      (RightRigidCategory.rightDual (𝟙_ (SoEvenMod r hr t ht))).exact exactPairingUnit)
  simp only [comp_toLinearMap, whiskerRight_toLinearMap, evaluation_toLinearMap] at h
  change (TensorProduct.rid ℂ ℂ)
      (TensorProduct.map f (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (φ ⊗ₜ[ℂ] (1 : ℂ))) =
    contractLeft ℂ ℂ (φ ⊗ₜ[ℂ] (1 : ℂ)) at h
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, one_smul,
    contractLeft_apply] at h
  exact h

private lemma rightDualTensorIso_inv_apply (X Y : SoEvenMod r hr t ht)
    (ψ : Module.Dual ℂ Y.carrier) (φ : Module.Dual ℂ X.carrier)
    (x : X.carrier) (y : Y.carrier) :
    asDual ((rightDualTensorIso X Y).inv.toLinearMap (ψ ⊗ₜ[ℂ] φ)) (x ⊗ₜ[ℂ] y) = φ x * ψ y := by
  have h := congrArg (fun g : (Yᘁ ⊗ Xᘁ) ⊗ (X ⊗ Y) ⟶ 𝟙_ (SoEvenMod r hr t ht) ↦
      g.toLinearMap ((ψ ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y)))
    (TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation X Y)
  simp only [comp_toLinearMap, whiskerRight_toLinearMap, evaluation_toLinearMap] at h
  have hL : contractLeft ℂ (X.carrier ⊗[ℂ] Y.carrier)
      (((rightDualTensorIso X Y).inv.toLinearMap (ψ ⊗ₜ[ℂ] φ)) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y)) =
      asDual ((rightDualTensorIso X Y).inv.toLinearMap (ψ ⊗ₜ[ℂ] φ)) (x ⊗ₜ[ℂ] y) := rfl
  have h_eval : ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      (α_ Yᘁ Xᘁ (X ⊗ Y)).hom ≫ Yᘁ ◁ (α_ Xᘁ X Y).inv ≫ Yᘁ ◁ (ε_ X Xᘁ ▷ Y) ≫
        Yᘁ ◁ (λ_ Y).hom ≫ ε_ Y Yᘁ := by
    rw [ExactPairing.tensor_evaluation]
    monoidal
  have hR : (ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).toLinearMap ((ψ ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y)) =
      φ x * ψ y := by
    simp only [h_eval, comp_toLinearMap, whiskerLeft_toLinearMap, whiskerRight_toLinearMap,
      associator_hom_toLinearMap, associator_inv_toLinearMap, leftUnitor_hom_toLinearMap,
      evaluation_toLinearMap]
    change contractLeft ℂ Y.carrier
      (TensorProduct.map (LinearMap.id : Module.Dual ℂ Y.carrier →ₗ[ℂ] _)
        (TensorProduct.lid ℂ Y.carrier).toLinearMap
        (TensorProduct.map (LinearMap.id : Module.Dual ℂ Y.carrier →ₗ[ℂ] _)
          (TensorProduct.map (contractLeft ℂ X.carrier) (LinearMap.id : Y.carrier →ₗ[ℂ] _))
          (TensorProduct.map (LinearMap.id : Module.Dual ℂ Y.carrier →ₗ[ℂ] _)
            (TensorProduct.assoc ℂ (Module.Dual ℂ X.carrier) X.carrier Y.carrier).symm.toLinearMap
            ((TensorProduct.assoc ℂ (Module.Dual ℂ Y.carrier) (Module.Dual ℂ X.carrier)
              (X.carrier ⊗[ℂ] Y.carrier)) ((ψ ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y)))))) = φ x * ψ y
    simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, contractLeft_apply,
      TensorProduct.lid_tmul, map_smul, smul_eq_mul]
  rw [← hL, ← hR]
  exact h

noncomputable instance instIsMonoidalPivotalIso :
    NatTrans.IsMonoidal (pivotalIso r hr t ht).hom where
  unit := by
    apply SoEvenModHom.ext
    rw [Functor.LaxMonoidal.id_ε, Category.id_comp,
      TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate]
    let e := rightDualIso (RightRigidCategory.rightDual (𝟙_ (SoEvenMod r hr t ht))).exact
      exactPairingUnit
    have hK : (unitMod r hr t ht).opK2Rho = LinearMap.id := by
      have hu : (unitMod r hr t ht).wtSupp = {0} := rfl
      have hp : (unitMod r hr t ht).wtProj 0 = (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
        change (if (0 : SoEvenWt r) = 0 then (LinearMap.id : ℂ →ₗ[ℂ] ℂ) else 0) = LinearMap.id
        simp
      rw [opK2Rho_def, wtDiag_def, hu, Finset.sum_singleton, hp]
      simp only [AddSubgroup.coe_zero, soEvenInner4_zero_left, zpow_zero]
      exact one_smul ℂ LinearMap.id
    apply LinearMap.ext; intro c
    apply LinearMap.ext; intro φ
    let c' : ℂ := c
    let φ' : Module.Dual ℂ ℂ := φ
    let ψ : Module.Dual ℂ ℂ := asDual (X := 𝟙_ (SoEvenMod r hr t ht)) (e.inv.toLinearMap c')
    have hinv : ψ 1 = c' := by
      have hh := congrArg (fun g : 𝟙_ (SoEvenMod r hr t ht) ⟶ 𝟙_ (SoEvenMod r hr t ht) ↦
          g.toLinearMap c') e.inv_hom_id
      simp only [comp_toLinearMap, id_toLinearMap] at hh
      exact (rightDualUnitIso_hom_apply r hr t ht ψ).symm.trans hh
    have hmul : ψ (φ' 1) = c' * φ' 1 := by
      have := map_smul ψ (φ' 1) (1 : ℂ)
      rw [smul_eq_mul, mul_one, smul_eq_mul, hinv, mul_comm] at this
      exact this
    have hφ : φ' c' = c' * φ' 1 := by
      have := map_smul φ' c' (1 : ℂ)
      rw [smul_eq_mul, mul_one, smul_eq_mul] at this
      exact this
    change asDual (X := (𝟙_ (SoEvenMod r hr t ht))ᘁ)
        (((pivotalIso r hr t ht).hom.app (𝟙_ (SoEvenMod r hr t ht))).toLinearMap c') φ' =
      asDual (X := (𝟙_ (SoEvenMod r hr t ht))ᘁ) ((e.inv ≫ e.homᘁ).toLinearMap c') φ'
    rw [comp_toLinearMap, rightAdjointMate_toLinearMap]
    change (Module.evalEquiv ℂ ℂ ((unitMod r hr t ht).opK2Rho c')) φ' =
      (e.hom.toLinearMap.dualMap ψ) φ'
    rw [hK]
    change φ' c' = ψ (e.hom.toLinearMap φ')
    rw [rightDualUnitIso_hom_apply r hr t ht, hmul, hφ]
  tensor X Y := by
    apply SoEvenModHom.ext
    rw [Functor.LaxMonoidal.id_μ, Category.id_comp, TauCeti.doubleRightDualFunctor_μ]
    have h_inj : Function.Injective ((rightDualTensorIso X Y).inv.toLinearMap.dualMap) := by
      intro F G hFG
      apply LinearMap.ext; intro α
      have hα := congrArg (fun g : (X ⊗ Y)ᘁ ⟶ (X ⊗ Y)ᘁ ↦ g.toLinearMap α)
        (rightDualTensorIso X Y).hom_inv_id
      simp only [comp_toLinearMap, LinearMap.comp_apply, id_toLinearMap, LinearMap.id_apply] at hα
      have := congrArg (fun H : Module.Dual ℂ (Yᘁ ⊗ Xᘁ).carrier ↦
        H ((rightDualTensorIso X Y).hom.toLinearMap α)) hFG
      simp only [LinearMap.dualMap_apply, hα] at this
      exact this
    apply TensorProduct.ext'; intro x y
    apply h_inj
    apply TensorProduct.ext'; intro ψ φ
    let ψ' : Module.Dual ℂ Y.carrier := ψ
    let φ' : Module.Dual ℂ X.carrier := φ
    have hcomp : ((rightDualTensorIso X Y).inv.toLinearMap.dualMap ∘ₗ
        (rightDualTensorIso X Y).hom.toLinearMap.dualMap) = LinearMap.id := by
      rw [dualMap_comp]
      have hhh := congrArg SoEvenModHom.toLinearMap (rightDualTensorIso X Y).inv_hom_id
      rw [comp_toLinearMap, id_toLinearMap] at hhh
      rw [hhh, LinearMap.dualMap_id]
    have hR : ((rightDualTensorIso X Y).inv.toLinearMap.dualMap
        ((((pivotalIso r hr t ht).hom.app X ⊗ₘ (pivotalIso r hr t ht).hom.app Y) ≫
          (rightDualTensorIso Yᘁ Xᘁ).inv ≫ (rightDualTensorIso X Y).homᘁ).toLinearMap
            (x ⊗ₜ[ℂ] y))) (ψ' ⊗ₜ[ℂ] φ') =
        φ' (X.opK2Rho x) * ψ' (Y.opK2Rho y) := by
      change (rightDualTensorIso X Y).inv.toLinearMap.dualMap
          (((rightDualTensorIso X Y).homᘁ).toLinearMap
            ((rightDualTensorIso Yᘁ Xᘁ).inv.toLinearMap
              (TensorProduct.map ((pivotalIsoApp X).hom.toLinearMap)
                ((pivotalIsoApp Y).hom.toLinearMap) (x ⊗ₜ[ℂ] y))))
          (ψ' ⊗ₜ[ℂ] φ') = _
      have hmate : ((rightDualTensorIso X Y).homᘁ).toLinearMap =
          (rightDualTensorIso X Y).hom.toLinearMap.dualMap := rightAdjointMate_toLinearMap _
      rw [hmate]
      have hid : ∀ z, (rightDualTensorIso X Y).inv.toLinearMap.dualMap
          ((rightDualTensorIso X Y).hom.toLinearMap.dualMap z) = z := fun z ↦ by
        have h := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f z) hcomp
        simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
      change ((rightDualTensorIso X Y).inv.toLinearMap.dualMap
          ((rightDualTensorIso X Y).hom.toLinearMap.dualMap
            (asDual ((rightDualTensorIso Yᘁ Xᘁ).inv.toLinearMap
              (TensorProduct.map (pivotalIsoApp X).hom.toLinearMap
                (pivotalIsoApp Y).hom.toLinearMap (x ⊗ₜ[ℂ] y)))))) (ψ' ⊗ₜ[ℂ] φ') = _
      rw [hid, TensorProduct.map_tmul]
      have h' := rightDualTensorIso_inv_apply Yᘁ Xᘁ
        (Module.evalEquiv ℂ X.carrier (X.opK2Rho x))
        (Module.evalEquiv ℂ Y.carrier (Y.opK2Rho y)) ψ φ
      change asDual ((rightDualTensorIso Yᘁ Xᘁ).inv.toLinearMap
          ((Module.evalEquiv ℂ X.carrier (X.opK2Rho x) : Module.Dual ℂ Xᘁ.carrier) ⊗ₜ[ℂ]
            (Module.evalEquiv ℂ Y.carrier (Y.opK2Rho y) : Module.Dual ℂ Yᘁ.carrier)))
          (ψ ⊗ₜ[ℂ] φ) = φ' (X.opK2Rho x) * ψ' (Y.opK2Rho y)
      rw [h']
      change ψ' (Y.opK2Rho y) * φ' (X.opK2Rho x) = φ' (X.opK2Rho x) * ψ' (Y.opK2Rho y)
      exact mul_comm _ _
    have hL : ((rightDualTensorIso X Y).inv.toLinearMap.dualMap
        (((pivotalIso r hr t ht).hom.app (X ⊗ Y)).toLinearMap (x ⊗ₜ[ℂ] y))) (ψ' ⊗ₜ[ℂ] φ') =
        φ' (X.opK2Rho x) * ψ' (Y.opK2Rho y) := by
      change ((rightDualTensorIso X Y).inv.toLinearMap.dualMap
          ((Module.evalEquiv ℂ (X.carrier ⊗[ℂ] Y.carrier))
            ((tensorMod X Y).opK2Rho (x ⊗ₜ[ℂ] y)))) (ψ' ⊗ₜ[ℂ] φ') = _
      rw [tensorMod_opK2Rho]
      change ((rightDualTensorIso X Y).inv.toLinearMap.dualMap
          ((Module.evalEquiv ℂ (X.carrier ⊗[ℂ] Y.carrier))
            (TensorProduct.map X.opK2Rho Y.opK2Rho (x ⊗ₜ[ℂ] y)))) (ψ' ⊗ₜ[ℂ] φ') = _
      rw [TensorProduct.map_tmul]
      change asDual ((rightDualTensorIso X Y).inv.toLinearMap (ψ' ⊗ₜ[ℂ] φ'))
          (X.opK2Rho x ⊗ₜ[ℂ] Y.opK2Rho y) = _
      exact rightDualTensorIso_inv_apply X Y ψ' φ' (X.opK2Rho x) (Y.opK2Rho y)
    exact hL.trans hR.symm

noncomputable instance instRigidCategory : RigidCategory (SoEvenMod r hr t ht) :=
  TauCeti.rigidCategoryOfIsoDoubleRightDual (pivotalIso r hr t ht).app

noncomputable instance instPivotalCategory : TauCeti.PivotalCategory (SoEvenMod r hr t ht) :=
  TauCeti.pivotalCategoryOfRightRigid (pivotalIso r hr t ht)

@[simp] lemma pivotalIsoApp_eq (X : SoEvenMod r hr t ht) :
    TauCeti.pivotalIsoApp X = pivotalIsoApp X :=
  TauCeti.pivotalIsoApp_pivotalCategoryOfRightRigid (pivotalIso r hr t ht) X

/-! ### Explicit Linear-Trace Formulas for Left and Right Traces -/

/-- Scalar corresponding to an endomorphism of the tensor unit $\mathbb{1}$. -/
def unitScalar (a : 𝟙_ (SoEvenMod r hr t ht) ⟶ 𝟙_ (SoEvenMod r hr t ht)) : ℂ :=
  a.toLinearMap (1 : ℂ)

lemma endUnit_eq_smul (a : 𝟙_ (SoEvenMod r hr t ht) ⟶ 𝟙_ (SoEvenMod r hr t ht)) :
    a = unitScalar a • 𝟙 (𝟙_ (SoEvenMod r hr t ht)) := by
  apply SoEvenModHom.ext
  apply LinearMap.ext_ring
  change a.toLinearMap (1 : ℂ) = unitScalar a * (1 : ℂ)
  exact (mul_one (unitScalar a)).symm

private lemma trace_dualMap {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (g : V →ₗ[ℂ] V) : LinearMap.trace ℂ (Module.Dual ℂ V) g.dualMap = LinearMap.trace ℂ V g := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ b.dualBasis, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp [Module.Basis.dualBasis_repr, LinearMap.dualMap_apply, Module.Basis.coe_dualBasis,
    Module.Basis.coord_apply]

/-- Right categorical trace of `f : X ⟶ X` evaluated at `1 : ℂ` is `Tr_X(K_{2\rho} ∘ f)`. -/
theorem rightTrace_apply_one {X : SoEvenMod r hr t ht} (f : X ⟶ X) :
    unitScalar (TauCeti.rightTrace f) =
      LinearMap.trace ℂ X.carrier (X.opK2Rho ∘ₗ f.toLinearMap) := by
  rw [unitScalar, TauCeti.rightTrace_eq_pivotalIsoApp, pivotalIsoApp_eq]
  simp only [comp_toLinearMap, coevaluation_toLinearMap,
    whiskerRight_toLinearMap, pivotalIsoApp_hom_toLinearMap, evaluation_toLinearMap]
  rw [LinearMap.trace_eq_contractLeft_comm_rTensor_coevaluation]
  let g := X.opK2Rho ∘ₗ f.toLinearMap
  have heq : contractLeft ℂ (Module.Dual ℂ X.carrier) ∘ₗ
        TensorProduct.map ((Module.evalEquiv ℂ X.carrier).toLinearMap ∘ₗ X.opK2Rho) LinearMap.id ∘ₗ
        TensorProduct.map f.toLinearMap LinearMap.id =
      contractLeft ℂ X.carrier ∘ₗ
        (TensorProduct.comm ℂ X.carrier (Module.Dual ℂ X.carrier)).toLinearMap ∘ₗ
        g.rTensor (Module.Dual ℂ X.carrier) := by
    apply TensorProduct.ext'; intro x φ
    simp [g]
  exact congrArg (fun h : _ →ₗ[ℂ] ℂ ↦ h (coevaluation ℂ X.carrier 1)) heq

/-- Left categorical trace of `f : X ⟶ X` evaluated at `1 : ℂ` is `Tr_X(K_{-2\rho} ∘ f)`. -/
theorem leftTrace_apply_one {X : SoEvenMod r hr t ht} (f : X ⟶ X) :
    unitScalar (TauCeti.leftTrace f) =
      LinearMap.trace ℂ X.carrier (X.opK2RhoInv ∘ₗ f.toLinearMap) := by
  rw [unitScalar, TauCeti.leftTrace_eq_pivotalIsoApp, pivotalIsoApp_eq]
  simp only [comp_toLinearMap, coevaluation_toLinearMap,
    whiskerLeft_toLinearMap, pivotalIsoApp_inv_toLinearMap, evaluation_toLinearMap]
  let g := f.toLinearMap ∘ₗ X.opK2RhoInv
  have htr : LinearMap.trace ℂ X.carrier (X.opK2RhoInv ∘ₗ f.toLinearMap) =
      LinearMap.trace ℂ (Module.Dual ℂ X.carrier) g.dualMap := by
    rw [trace_dualMap]
    exact LinearMap.trace_mul_comm ℂ X.opK2RhoInv f.toLinearMap
  rw [htr, LinearMap.trace_eq_contractLeft_comm_rTensor_coevaluation]
  have heq : contractLeft ℂ X.carrier ∘ₗ
        TensorProduct.map LinearMap.id f.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          (X.opK2RhoInv ∘ₗ (Module.evalEquiv ℂ X.carrier).symm.toLinearMap) =
      contractLeft ℂ (Module.Dual ℂ X.carrier) ∘ₗ
        (TensorProduct.comm ℂ (Module.Dual ℂ X.carrier)
          (Module.Dual ℂ (Module.Dual ℂ X.carrier))).toLinearMap ∘ₗ
        g.dualMap.rTensor (Module.Dual ℂ (Module.Dual ℂ X.carrier)) := by
    apply TensorProduct.ext'; intro φ F
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      contractLeft_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
      TensorProduct.comm_tmul, g]
    have hF := LinearEquiv.apply_symm_apply (Module.evalEquiv ℂ X.carrier) F
    have h := congrArg (fun H : Module.Dual ℂ (Module.Dual ℂ X.carrier) ↦ H (g.dualMap φ)) hF
    change φ (f.toLinearMap (X.opK2RhoInv ((Module.evalEquiv ℂ X.carrier).symm F))) =
      F (g.dualMap φ)
    exact h
  exact congrArg (fun h : _ →ₗ[ℂ] ℂ ↦ h (coevaluation ℂ (Module.Dual ℂ X.carrier) 1)) heq

/-- Right quantum dimension of `X` evaluated at `1 : ℂ` is `Tr_X(K_{2\rho})`. -/
theorem rightDim_apply_one (X : SoEvenMod r hr t ht) :
    unitScalar (TauCeti.rightDim X) = LinearMap.trace ℂ X.carrier X.opK2Rho := by
  simpa using rightTrace_apply_one (𝟙 X)

/-- Left quantum dimension of `X` evaluated at `1 : ℂ` is `Tr_X(K_{-2\rho})`. -/
theorem leftDim_apply_one (X : SoEvenMod r hr t ht) :
    unitScalar (TauCeti.leftDim X) = LinearMap.trace ℂ X.carrier X.opK2RhoInv := by
  simpa using leftTrace_apply_one (𝟙 X)

end SoEvenMod

end CategoryTheory

