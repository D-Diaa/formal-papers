/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTransfer
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicAlgebra
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlMonomialLift
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlThreeSylow

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlOddSetup
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Dyadic Odd-`q` (`ℓ = 2`, `q ≡ 3 (mod 4)`) Generators and `E_N`-Restrictions for `GL_N(𝔽_q)`

Builds the explicit cohomological generators for Quillen (1972) §7 when `4 ∣ |F| + 1`:
* Monomial Brauer-lift Chern classes `dyadicThreeRawC N d ∈ H^{2d}(GL_N(F); ZMod 2)` and
  `dyadicThreeCGen N k ∈ H^{2(k+1)}(GL_N(F); ZMod 2)` restricting on the standard diagonal
  elementary abelian `2`-subgroup `E_N = (C_2)^N` to `σ_{k+1}(w)^2 = dyadicOddQToElemTwo N c_{k+1}`.
* Nonvanishing of `dyadicThreeRawC 2 2` on the quaternion Sylow subgroup `Q_{2^{b+1}} ≤ SL_2(F)`
  (`dyadicThreeRawC_res_quat_two_ne_zero`).
* Rank-`1` base class `dyadicThreeBaseE ∈ H^1(GL_1(F); ZMod 2)` and all-rank parabolic
  corestriction classes `dyadicThreeEGen N j ∈ H^{2j+1}(GL_N(F); ZMod 2)` restricting on `E_N` to
  `dyadicOddQToElemTwo N e_{j+1}` via `GlDyadicAlgebra.dyadicOddQToElemTwo_dyadicE`.
* `S_N`-symmetry of `E_N`-restrictions (`isSymmetric_res_dyadicThreeElemTwo`).

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §7.
-/

public noncomputable section

open CategoryTheory Matrix
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Monomial Brauer-Lift Chern Classes (`4 ∣ q + 1`) -/

section DyadicThreeChern

variable (F : Type) [Field F] [Fintype F]

/-- Brauer exponent `K` dominating both `b + 1` and `v_2(|P_N|)` so `P_N` is monomial over
`μ_{2^K}(F̄)` and every element of `P_N` satisfies `h ^ (2 ^ K) = 1`. -/
def dyadicThreeBrauerExp (N : ℕ) : ℕ :=
  max (dyadicThreeExp F + 1)
    ((N / 2) * (dyadicThreeExp F + 2) + N % 2 + multiplicity 2 (N / 2).factorial)

omit [Field F] in
private lemma one_le_dyadicThreeBrauerExp (N : ℕ) : 1 ≤ dyadicThreeBrauerExp F N := by
  unfold dyadicThreeBrauerExp
  exact le_trans (by omega : 1 ≤ dyadicThreeExp F + 1) (le_max_left _ _)

private lemma orderOf_neg_one_algClos (hq4 : 4 ∣ Fintype.card F + 1) :
    orderOf (-1 : (AlgebraicClosure F)ˣ) = 2 ^ 1 := by
  have hne : (-1 : (AlgebraicClosure F)ˣ) ≠ 1 := fun h ↦ by
    have h1 : (-1 : AlgebraicClosure F) = 1 := congrArg Units.val h
    have h2 : (2 : AlgebraicClosure F) = 0 := by linear_combination -h1
    exact two_cast_ne_zero_algClos_of_four_dvd_succ F hq4 h2
  have hdvd : orderOf (-1 : (AlgebraicClosure F)ˣ) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by simp)
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
  · exact absurd (orderOf_eq_one_iff.mp h1) hne
  · simpa using h2

/-- Chosen injective root-of-unity character `θ : μ_{2^K}(F̄) →* ℂˣ` extending
`(-1) ↦ primitiveCyclicChar 2 (cyclicGrpGen 2) = -1`. -/
def dyadicThreeBrauerTheta (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    rootsOfUnitySubgroup (AlgebraicClosure F) (2 ^ dyadicThreeBrauerExp F N) →* ℂˣ :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Classical.choose (exists_rootsOfUnity_embedding_extending (E := AlgebraicClosure F)
    2 1 (dyadicThreeBrauerExp F N)
    (two_cast_ne_zero_algClos_of_four_dvd_succ F hq4)
    le_rfl (one_le_dyadicThreeBrauerExp F N)
    (-1 : (AlgebraicClosure F)ˣ) (orderOf_neg_one_algClos F hq4))

theorem neg_one_mem_roots_brauer (N : ℕ) :
    (-1 : (AlgebraicClosure F)ˣ) ∈
      rootsOfUnitySubgroup (AlgebraicClosure F) (2 ^ dyadicThreeBrauerExp F N) := by
  rw [mem_rootsOfUnitySubgroup]
  rcases pow_dvd_pow 2 (one_le_dyadicThreeBrauerExp F N) with ⟨c, hc⟩
  rw [pow_one] at hc
  rw [hc, pow_mul, show (-1 : (AlgebraicClosure F)ˣ) ^ 2 = 1 by simp, one_pow]

theorem dyadicThreeBrauerTheta_spec (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) :
    Function.Injective (dyadicThreeBrauerTheta F hq4 N) ∧
      dyadicThreeBrauerTheta F hq4 N ⟨-1, neg_one_mem_roots_brauer F N⟩ =
        primitiveCyclicChar 2 (cyclicGrpGen 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold dyadicThreeBrauerTheta
  have hspec := Classical.choose_spec (exists_rootsOfUnity_embedding_extending
    (E := AlgebraicClosure F) 2 1 (dyadicThreeBrauerExp F N)
    (two_cast_ne_zero_algClos_of_four_dvd_succ F hq4)
    le_rfl (one_le_dyadicThreeBrauerExp F N)
    (-1 : (AlgebraicClosure F)ˣ) (orderOf_neg_one_algClos F hq4))
  have h21 : ∀ (n : ℕ) (_hn : n = 2) [NeZero n],
      primitiveCyclicChar n (cyclicGrpGen n) = primitiveCyclicChar 2 (cyclicGrpGen 2) := by
    rintro _ rfl _; rfl
  exact ⟨hspec.1, hspec.2.trans (h21 (2 ^ 1) (pow_one 2))⟩

theorem dyadicThreeSylow_isMonomialIn_brauer (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ)
    (h : dyadicThreeSylowSubgroup F hq4 N) :
    IsMonomialIn (rootsOfUnitySubgroup (AlgebraicClosure F) (2 ^ dyadicThreeBrauerExp F N))
      ((dyadicThreeMonomialConj F hq4 N).1 *
        (h.1.1.map (algebraMap F (AlgebraicClosure F))) *
        (dyadicThreeMonomialConj F hq4 N)⁻¹.1) := by
  have hraw := dyadicThreeSylow_isMonomialIn F hq4 N h
  have hmat : (dyadicThreeMonomialConj F hq4 N *
        Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F)) h.1 *
        (dyadicThreeMonomialConj F hq4 N)⁻¹).1 =
      (dyadicThreeMonomialConj F hq4 N).1 *
        (h.1.1.map (algebraMap F (AlgebraicClosure F))) *
        (dyadicThreeMonomialConj F hq4 N)⁻¹.1 := by
    simp [Units.val_mul]
  rw [hmat] at hraw
  rcases hraw with ⟨σ, w, hw⟩
  have hdvd : dyadicThreeCycOrder F ∣ 2 ^ dyadicThreeBrauerExp F N :=
    pow_dvd_pow 2 (le_max_left _ _)
  refine ⟨σ, fun j ↦ ⟨(w j).1, ?_⟩, hw⟩
  rw [mem_rootsOfUnitySubgroup]
  rcases hdvd with ⟨c, hc⟩
  rw [hc, pow_mul, mem_rootsOfUnitySubgroup.mp (w j).2, one_pow]

theorem dyadicThreeSylow_pow_brauerExp (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ)
    (h : dyadicThreeSylowSubgroup F hq4 N) :
    h ^ (2 ^ dyadicThreeBrauerExp F N) = 1 := by
  let _ : Fintype (dyadicThreeSylowSubgroup F hq4 N) := Fintype.ofFinite _
  have hdvd : Fintype.card (dyadicThreeSylowSubgroup F hq4 N) ∣ 2 ^ dyadicThreeBrauerExp F N := by
    rw [← Nat.card_eq_fintype_card, dyadicThreeSylowSubgroup_card F hq4 N]
    exact pow_dvd_pow 2 (le_max_right _ _)
  rcases hdvd with ⟨c, hc⟩
  rw [hc, pow_mul, pow_card_eq_one, one_pow]

/-- Raw degree-`2d` Brauer-lift Chern class `dyadicThreeRawC N d ∈ H^{2d}(GL_N(F); ZMod 2)`. -/
def dyadicThreeRawC (hq4 : 4 ∣ Fintype.card F + 1) (N d : ℕ) :
    groupCohomology (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod 2))
      (2 * d) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := dyadicThreeMonomialConj F hq4 N
  let M : ℕ := 2 ^ dyadicThreeBrauerExp F N
  let θ := dyadicThreeBrauerTheta F hq4 N
  let P := dyadicThreeSylowSubgroup F hq4 N
  have hME : (M : AlgebraicClosure F) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (two_cast_ne_zero_algClos_of_four_dvd_succ F hq4)
  glChernClass 2 P (dyadicThreeSylow_coprime_index F hq4 N)
    (clmRepOfMatrix (monomialLiftMatHom θ P S (dyadicThreeSylow_isMonomialIn_brauer F hq4 N)))
    (glBrauerClassFn N M θ) (glBrauerClassFn_conj N M θ)
    (character_monomialLiftMatHom hME θ (dyadicThreeBrauerTheta_spec F hq4 N).1 P S
      (dyadicThreeSylow_isMonomialIn_brauer F hq4 N) (dyadicThreeSylow_pow_brauerExp F hq4 N)) d

/-- **Exact `E_N`-Restriction of `dyadicThreeRawC N d`**: restricts on the standard diagonal
elementary abelian `2`-subgroup `E_N = (C_2)^N` to `(esymmExt N d) ^ 2` ON THE NOSE! -/
theorem dyadicThreeRawC_res_elemTwo (hq4 : 4 ∣ Fintype.card F + 1) (N d : ℕ) :
    (elemAbelianTwoCohomologyRingEquiv N).symm
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N)
          (DirectSum.of (fun k ↦ (groupCohomology
            (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod 2)) k : Type))
            (2 * d) (dyadicThreeRawC F hq4 N d))) =
      (esymmExt N d) ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e2 := elemAbelianTwoCohomologyRingEquiv N
  let P := dyadicThreeSylowSubgroup F hq4 N
  let S := dyadicThreeMonomialConj F hq4 N
  let M : ℕ := 2 ^ dyadicThreeBrauerExp F N
  let θ := dyadicThreeBrauerTheta F hq4 N
  let ιE : ElemAbelianTwo N →* P :=
    (dyadicThreeSylowHom F hq4 N).rangeRestrict.comp (dyadicThreeElemTwoToSylowGrp F hq4 N)
  have hιE_sub : P.subtype.comp ιE = dyadicThreeElemTwoHom F hq4 N := by
    ext t i j
    change ((dyadicThreeSylowHom F hq4 N) (dyadicThreeElemTwoToSylowGrp F hq4 N t)).1 i j = _
    rw [← MonoidHom.comp_apply, dyadicThreeSylowHom_comp_elemTwo F hq4 N]
  let φ : Fin N → (ElemAbelianTwo N →* CyclicGrp 2) :=
    fun k ↦ Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) k
  have hME : (M : AlgebraicClosure F) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (two_cast_ne_zero_algClos_of_four_dvd_succ F hq4)
  -- Match characters on `E_N` to obtain representation equivalence to `diagCharRep`:
  have hchar_eq :
      (repFromCLM ((clmRepOfMatrix (monomialLiftMatHom θ P S
          (dyadicThreeSylow_isMonomialIn_brauer F hq4 N))).comp ιE)).character =
      (repFromCLM (diagCharRep (fun k ↦ (primitiveCyclicChar 2).comp (φ k)))).character := by
    funext t
    have hL : (repFromCLM ((clmRepOfMatrix (monomialLiftMatHom θ P S
          (dyadicThreeSylow_isMonomialIn_brauer F hq4 N))).comp ιE)).character t =
        glBrauerClassFn N M θ (dyadicThreeElemTwoHom F hq4 N t) := by
      have h1 := character_monomialLiftMatHom hME θ (dyadicThreeBrauerTheta_spec F hq4 N).1 P S
        (dyadicThreeSylow_isMonomialIn_brauer F hq4 N) (dyadicThreeSylow_pow_brauerExp F hq4 N)
        (ιE t)
      have hcomp_ch : (repFromCLM ((clmRepOfMatrix (monomialLiftMatHom θ P S
            (dyadicThreeSylow_isMonomialIn_brauer F hq4 N))).comp ιE)).character t =
          (repFromCLM (clmRepOfMatrix (monomialLiftMatHom θ P S
            (dyadicThreeSylow_isMonomialIn_brauer F hq4 N)))).character (ιE t) := by
        unfold Representation.character
        congr 1; ext v k; simp [repFromCLM_apply]
      have hsub : (ιE t).1 = dyadicThreeElemTwoHom F hq4 N t :=
        congrArg (fun f : ElemAbelianTwo N →* _ ↦ f t) hιE_sub
      rw [hcomp_ch, h1, hsub]
    let u : Fin N → rootsOfUnitySubgroup (AlgebraicClosure F) M := fun k ↦
      if Multiplicative.toAdd (t k) = 0 then 1 else ⟨-1, neg_one_mem_roots_brauer F N⟩
    have _hdiag_E : (dyadicThreeElemTwoHom F hq4 N t).1.map (algebraMap F (AlgebraicClosure F)) =
        monomialMatrix (1 : Equiv.Perm (Fin N)) (fun k ↦ ((u k).1 : AlgebraicClosure F)) := by
      ext i j
      rw [Matrix.map_apply, dyadicThreeElemTwoHom_apply, glDiagUnits_val,
        monomialMatrix_apply, Equiv.Perm.coe_one, id_eq]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, ite_eq_left rfl, dyadicThreeSignUnit_apply]
        dsimp only [u]
        split_ifs <;> simp
      · rw [Matrix.diagonal_apply_ne _ hij, ite_eq_right hij, map_zero]
    have _hpow_E : (monomialMatrix (1 : Equiv.Perm (Fin N))
        (fun k ↦ ((u k).1 : AlgebraicClosure F))) ^ M = 1 := by
      have hd : monomialMatrix (1 : Equiv.Perm (Fin N))
          (fun k ↦ ((u k).1 : AlgebraicClosure F)) =
          Matrix.diagonal (fun k ↦ ((u k).1 : AlgebraicClosure F)) := by
        ext i j; by_cases hij : i = j <;> simp [monomialMatrix_apply, Matrix.diagonal, hij]
      rw [hd, Matrix.diagonal_pow]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        have huM : (u i).1 ^ M = 1 := mem_rootsOfUnitySubgroup.mp (u i).2
        have hv := congrArg Units.val huM
        simpa [Units.val_pow_eq_pow_val] using hv
      · simp [hij]
    have _hθu : ∀ k : Fin N, θ (u k) = primitiveCyclicChar 2 (φ k t) := fun k ↦ by
      dsimp only [u, φ]
      rw [Pi.evalMonoidHom_apply]
      by_cases h0 : Multiplicative.toAdd (t k) = 0
      · rw [ite_eq_left h0, map_one]
        have ht1 : t k = 1 := Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
        rw [ht1, map_one]
      · rw [ite_eq_right h0, (dyadicThreeBrauerTheta_spec F hq4 N).2]
        have htgen : t k = cyclicGrpGen 2 := by
          apply Multiplicative.toAdd.injective
          generalize hx : Multiplicative.toAdd (t k) = x at h0 ⊢
          fin_cases x
          · exact absurd rfl h0
          · rfl
        rw [htgen]
    let diagM : ElemAbelianTwo N →* Matrix.GeneralLinearGroup (Fin N) ℂ :=
      { toFun := fun g ↦ glDiagUnits (fun k ↦ primitiveCyclicChar 2 (φ k g))
        map_one' := by
          apply Units.ext; rw [glDiagUnits_val]
          ext i j; by_cases hij : i = j <;> simp [hij]
        map_mul' := fun a b ↦ by
          apply Units.ext; rw [Units.val_mul, glDiagUnits_val, glDiagUnits_val, glDiagUnits_val,
            Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j <;> simp [hij] }
    have hbr : glBrauerClassFn N M θ (dyadicThreeElemTwoHom F hq4 N t) =
        ∑ k : Fin N, (primitiveCyclicChar 2 (φ k t) : ℂ) := by
      let Esub : Subgroup (Matrix.GeneralLinearGroup (Fin N) F) :=
        (dyadicThreeElemTwoHom F hq4 N).range
      let eE : ElemAbelianTwo N ≃* Esub :=
        MulEquiv.ofBijective (dyadicThreeElemTwoHom F hq4 N).rangeRestrict
          ⟨fun _ _ h ↦ dyadicThreeElemTwoHom_injective F hq4 N (congrArg Subtype.val h),
           (dyadicThreeElemTwoHom F hq4 N).rangeRestrict_surjective⟩
      have hmatch := character_eq_glBrauerClassFn_of_monomial hME θ
        (dyadicThreeBrauerTheta_spec F hq4 N).1 Esub (diagM.comp eE.symm.toMonoidHom)
        (fun h ↦ by
          let g := eE.symm h
          have hg_eq : h.1 = dyadicThreeElemTwoHom F hq4 N g := by
            dsimp only [g]
            exact (congrArg Subtype.val (eE.apply_symm_apply h)).symm
          let ug : Fin N → rootsOfUnitySubgroup (AlgebraicClosure F) M := fun k ↦
            if Multiplicative.toAdd (g k) = 0 then 1 else ⟨-1, neg_one_mem_roots_brauer F N⟩
          refine ⟨1, ug, 1, 1, ?_, ?_, ?_⟩
          · simp only [inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, hg_eq]
            ext i j
            rw [Matrix.map_apply, dyadicThreeElemTwoHom_apply, glDiagUnits_val,
              monomialMatrix_apply, Equiv.Perm.coe_one, id_eq]
            by_cases hij : i = j
            · subst hij
              rw [Matrix.diagonal_apply_eq, ite_eq_left rfl, dyadicThreeSignUnit_apply]
              dsimp only [ug]; split_ifs <;> simp
            · rw [Matrix.diagonal_apply_ne _ hij, ite_eq_right hij, map_zero]
          · simp only [inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one,
              MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
            ext i j
            change (glDiagUnits (fun k ↦ primitiveCyclicChar 2 (φ k g))).1 i j = _
            rw [glDiagUnits_val, monomialMatrix_apply, Equiv.Perm.coe_one, id_eq]
            by_cases hij : i = j
            · subst hij
              rw [Matrix.diagonal_apply_eq, ite_eq_left rfl]
              dsimp only [ug, φ]; rw [Pi.evalMonoidHom_apply]
              by_cases h0 : Multiplicative.toAdd (g i) = 0
              · rw [ite_eq_left h0, map_one]
                have hg1 : g i = 1 := Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
                rw [hg1, map_one]
              · rw [ite_eq_right h0, (dyadicThreeBrauerTheta_spec F hq4 N).2]
                have hggen : g i = cyclicGrpGen 2 := by
                  apply Multiplicative.toAdd.injective
                  generalize hx : Multiplicative.toAdd (g i) = x at h0 ⊢
                  fin_cases x
                  · exact absurd rfl h0
                  · rfl
                rw [hggen]
            · rw [Matrix.diagonal_apply_ne _ hij, ite_eq_right hij]
          · have hd : monomialMatrix (1 : Equiv.Perm (Fin N))
                (fun k ↦ ((ug k).1 : AlgebraicClosure F)) =
                Matrix.diagonal (fun k ↦ ((ug k).1 : AlgebraicClosure F)) := by
              ext i j; by_cases hij : i = j <;> simp [monomialMatrix_apply, Matrix.diagonal, hij]
            rw [hd, Matrix.diagonal_pow]
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              have huM : (ug i).1 ^ M = 1 := mem_rootsOfUnitySubgroup.mp (ug i).2
              have hv := congrArg Units.val huM
              simpa [Units.val_pow_eq_pow_val] using hv
            · simp [hij])
        (eE t)
      rw [character_clmRepOfMatrix] at hmatch
      have heval : (eE t).1 = dyadicThreeElemTwoHom F hq4 N t := rfl
      rw [heval] at hmatch
      rw [← hmatch]
      simp [diagM, glDiagUnits_val, Matrix.trace_diagonal]
    have hR : (repFromCLM (diagCharRep (fun k ↦ (primitiveCyclicChar 2).comp (φ k)))).character t =
        ∑ k : Fin N, (primitiveCyclicChar 2 (φ k t) : ℂ) := by
      have heq_rep : repFromCLM (diagCharRep (fun k ↦ (primitiveCyclicChar 2).comp (φ k))) =
          repFromCLM (clmRepOfMatrix diagM) := by
        apply MonoidHom.ext; intro g; apply LinearMap.ext; intro v; funext k
        rw [repFromCLM_apply, repFromCLM_apply, diagCharRep_apply, clmRepOfMatrix_apply]
        simp [diagM, glDiagUnits_val, Matrix.mulVec_diagonal]
      rw [heq_rep, character_clmRepOfMatrix]
      simp [diagM, glDiagUnits_val, Matrix.trace_diagonal]
    rw [hL, hbr, hR]
  have heq_diag : (repFromCLM ((clmRepOfMatrix (monomialLiftMatHom θ P S
        (dyadicThreeSylow_isMonomialIn_brauer F hq4 N))).comp ιE)).Equiv
      (repFromCLM (diagCharRep (fun k ↦ (primitiveCyclicChar 2).comp (φ k)))) :=
    Classical.choice (Representation.nonempty_equiv_of_character_eq _ _ hchar_eq)
  have hres := res_glChernClass_diagCharRep 2 2 (dvd_refl 2) P
    (dyadicThreeSylow_coprime_index F hq4 N)
    (clmRepOfMatrix (monomialLiftMatHom θ P S (dyadicThreeSylow_isMonomialIn_brauer F hq4 N)))
    (glBrauerClassFn N M θ) (glBrauerClassFn_conj N M θ)
    (character_monomialLiftMatHom hME θ (dyadicThreeBrauerTheta_spec F hq4 N).1 P S
      (dyadicThreeSylow_isMonomialIn_brauer F hq4 N) (dyadicThreeSylow_pow_brauerExp F hq4 N))
    ιE φ heq_diag d
  dsimp only at hres
  rw [hιE_sub] at hres
  unfold dyadicThreeRawC
  rw [hres]
  let rC : Fin N → Subalgebra.center (ZMod 2)
      (groupCohomology.CohomologyRing (ZMod 2) (ElemAbelianTwo N)) := fun k ↦
    ⟨repTopChern 2 (ElemAbelianTwo N) (Bundle.characterRep ((primitiveCyclicChar 2).comp (φ k))),
      Subalgebra.mem_center_iff.mpr fun z ↦ (repTopChern_comm 2 _ _ z).symm⟩
  have hrC_eq : ∀ k : Fin N, e2.symm (rC k).val =
      (MvPolynomial.X k : MvPolynomial (Fin N) (ZMod 2)) ^ 2 := fun k ↦ by
    dsimp only [rC]
    rw [repTopChern_characterRep_comp 2 2 (dvd_refl 2), map_smul]
    have hunit1 : (repChernUnit 2 2 (dvd_refl 2) : ZMod 2) = 1 := by
      have hne := (repChernUnit 2 2 (dvd_refl 2)).ne_zero
      generalize hx : (repChernUnit 2 2 (dvd_refl 2) : ZMod 2) = x at hne ⊢
      fin_cases x
      · exact absurd rfl hne
      · rfl
    rw [hunit1, one_smul, ← cyclicRingY_sq_modTwo_cyclicTwo, map_mul,
      ← elemAbelianTwoCohomologyRingEquiv_X N k, ← sq, ← map_pow, e2.symm_apply_apply]
  have hch_map : e2.symm (AlgebraicTopology.chernClass rC d).val =
      AlgebraicTopology.chernClass
        (fun k : Fin N ↦ (MvPolynomial.X k : MvPolynomial (Fin N) (ZMod 2)) ^ 2) d := by
    let eC : Subalgebra.center (ZMod 2)
        (groupCohomology.CohomologyRing (ZMod 2) (ElemAbelianTwo N)) →+*
        MvPolynomial (Fin N) (ZMod 2) :=
      e2.symm.toRingHom.comp (Subalgebra.val _).toRingHom
    have h1 := AlgebraicTopology.map_chernClass eC rC d
    change e2.symm (AlgebraicTopology.chernClass rC d).val = _ at h1
    rw [h1]
    congr 1; funext k; exact hrC_eq k
  rw [hch_map, AlgebraicTopology.chernClass_eq_sum_powersetCard]
  -- In characteristic `2`, `∑ s, ∏ i ∈ s, X_i^2 = (∑ s, ∏ i ∈ s, X_i)^2 = (esymmExt N d)^2`!
  have h2R : (2 : MvPolynomial (Fin N) (ZMod 2)) = 0 := by
    rw [← map_ofNat MvPolynomial.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hsum_sq : ∀ (S : Finset (Finset (Fin N)))
      (f : Finset (Fin N) → MvPolynomial (Fin N) (ZMod 2)),
      (∑ a ∈ S, f a) ^ 2 = ∑ a ∈ S, (f a) ^ 2 := fun S f ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      calc (f a + ∑ x ∈ s, f x) ^ 2
          = f a ^ 2 + 2 * (f a * ∑ x ∈ s, f x) + (∑ x ∈ s, f x) ^ 2 := by ring
        _ = f a ^ 2 + (∑ x ∈ s, f x) ^ 2 := by rw [h2R, zero_mul, add_zero]
  rw [esymmExt_eq, MvPolynomial.esymm, hsum_sq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_pow]

/-- Polynomial generator `c_{k+1} ∈ H^{2(k+1)}(GL_N(F); ZMod 2)` when `4 ∣ q + 1`. -/
def dyadicThreeCGen (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) (k : Fin N) :
    groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) :=
  DirectSum.of (fun m ↦ (groupCohomology
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod 2)) m : Type))
    (2 * (k.val + 1)) (dyadicThreeRawC F hq4 N (k.val + 1))

theorem dyadicThreeCGen_deg (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) (k : Fin N) (d : ℕ)
    (hd : d ≠ 2 * (k.val + 1)) :
    dyadicThreeCGen F hq4 N k d = 0 := by
  unfold dyadicThreeCGen
  exact DirectSum.of_eq_of_ne _ _ _ hd

theorem dyadicThreeCGen_res_elemTwo (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) (k : Fin N) :
    (elemAbelianTwoCohomologyRingEquiv N).symm
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N)
          (dyadicThreeCGen F hq4 N k)) =
      dyadicOddQToElemTwo N (dyadicC N k) := by
  rw [dyadicThreeCGen, dyadicThreeRawC_res_elemTwo, dyadicOddQToElemTwo_dyadicC]

/-- **Nonvanishing of `c_2` on `Q_{2^{b+1}} ≤ SL_2(F)`**: restricting `dyadicThreeRawC F hq4 2 2`
to `dyadicThreeQuat F hq4` is NONZERO (witnessed on the central involution `-I_2 ∈ Q ∩ E_2`,
where `σ_2(w_0, w_1)^2 = (w_0 w_1)^2` evaluates to `w^4 ≠ 0` in `H^4(C_2; 𝔽₂)`). -/
theorem dyadicThreeRawC_res_quat_two_ne_zero (hq4 : 4 ∣ Fintype.card F + 1) :
    groupCohomology.map (A := Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) (ZMod 2))
        (dyadicThreeQuat F hq4).subtype
        (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQuat F hq4) (ZMod 2))) 4
        (dyadicThreeRawC F hq4 2 2) ≠ 0 := by
  intro h0
  let Q := dyadicThreeQuat F hq4
  let _P := dyadicThreeQuatPres F hq4
  have hneg_mem : (-1 : Matrix.GeneralLinearGroup (Fin 2) F) ∈ Q := by
    rw [← dyadicThreeX_pow_half F hq4]
    have hm2 : 2 * 2 ^ (dyadicThreeExp F - 1) = 2 ^ dyadicThreeExp F := by
      have hb := two_le_dyadicThreeExp F hq4
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [← hm2, pow_mul]
    exact Subgroup.pow_mem Q (Subgroup.subset_closure (Set.mem_insert _ _)) _
  let diagE : CyclicGrp 2 →* ElemAbelianTwo 2 :=
    MonoidHom.pi fun _ : Fin 2 ↦ MonoidHom.id (CyclicGrp 2)
  let centerQ : CyclicGrp 2 →* Q :=
    { toFun := fun g ↦ ⟨dyadicThreeElemTwoHom F hq4 2 (diagE g), by
        by_cases h : Multiplicative.toAdd g = 0
        · have heq : dyadicThreeElemTwoHom F hq4 2 (diagE g) = 1 := by
            apply Units.ext; ext i j
            rw [dyadicThreeElemTwoHom_apply, glDiagUnits_val]
            fin_cases i <;> fin_cases j <;>
              simp [dyadicThreeSignUnit_apply, diagE, h]
          rw [heq]; exact Q.one_mem
        · have heq : dyadicThreeElemTwoHom F hq4 2 (diagE g) = -1 := by
            apply Units.ext; ext i j
            rw [dyadicThreeElemTwoHom_apply, glDiagUnits_val]
            fin_cases i <;> fin_cases j <;>
              simp [dyadicThreeSignUnit_apply, diagE, h]
          rw [heq]; exact hneg_mem⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp) }
  have hfac : Q.subtype.comp centerQ = (dyadicThreeElemTwoHom F hq4 2).comp diagE := by
    ext g i j; rfl
  let c2 := DirectSum.of (fun k ↦ (groupCohomology
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) (ZMod 2)) k : Type))
    4 (dyadicThreeRawC F hq4 2 2)
  have hQ0 : groupCohomology.cohomologyRingMap (k := ZMod 2) Q.subtype c2 = 0 := by
    dsimp only [c2]
    rw [groupCohomology.cohomologyRingMap_of, h0, map_zero]
  have hC0 : groupCohomology.cohomologyRingMap (k := ZMod 2)
      ((dyadicThreeElemTwoHom F hq4 2).comp diagE) c2 = 0 := by
    rw [← hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hQ0, map_zero]
  rw [groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply] at hC0
  have hres2 : groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2) c2 =
      elemAbelianTwoCohomologyRingEquiv 2 ((esymmExt 2 2) ^ 2) := by
    have h := dyadicThreeRawC_res_elemTwo F hq4 2 2
    exact (elemAbelianTwoCohomologyRingEquiv 2).symm.injective (by
      rw [AlgEquiv.symm_apply_apply]; exact h)
  rw [hres2] at hC0
  have he22 : esymmExt 2 2 =
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) * MvPolynomial.X 1 := by
    rw [esymmExt_eq, MvPolynomial.esymm]
    have hcard : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
      ext s; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
      constructor
      · intro ⟨_, hc⟩; exact Finset.eq_univ_of_card s (by simpa using hc)
      · rintro rfl; exact ⟨Finset.subset_univ _, by decide⟩
    rw [hcard, Finset.sum_singleton, Fin.prod_univ_two]
  rw [he22, map_pow, map_mul, map_pow, map_mul, elemAbelianTwoCohomologyRingEquiv_X,
    elemAbelianTwoCohomologyRingEquiv_X, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← groupCohomology.cohomologyRingMap_comp, ← groupCohomology.cohomologyRingMap_comp] at hC0
  have hcomp0 : (Pi.evalMonoidHom (fun _ : Fin 2 ↦ CyclicGrp 2) 0).comp diagE = MonoidHom.id _ :=
    MonoidHom.ext fun _ ↦ rfl
  have hcomp1 : (Pi.evalMonoidHom (fun _ : Fin 2 ↦ CyclicGrp 2) 1).comp diagE = MonoidHom.id _ :=
    MonoidHom.ext fun _ ↦ rfl
  rw [hcomp0, hcomp1, groupCohomology.cohomologyRingMap_id, AlgHom.id_apply] at hC0
  have hX4 : cyclicTwoCohomologyRingEquivPoly ((Polynomial.X : Polynomial (ZMod 2)) ^ 4) = 0 := by
    rw [map_pow, cyclicTwoCohomologyRingEquivPoly_X]
    have h4 : cyclicRingY 2 2 (dvd_refl 2) ^ 4 =
        (cyclicRingY 2 2 (dvd_refl 2) * cyclicRingY 2 2 (dvd_refl 2)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      conv_rhs => rw [← sq]
    rw [h4]; exact hC0
  have h0' := cyclicTwoCohomologyRingEquivPoly.injective (hX4.trans (map_zero _).symm)
  exact pow_ne_zero 4 Polynomial.X_ne_zero h0'

end DyadicThreeChern

/-! ### 2. Base Class (`N = 1`) and All-Rank Parabolic Exterior Classes (`4 ∣ q + 1`) -/

section DyadicThreeExterior

variable (F : Type) [Field F] [Fintype F]

/-- Quadratic-character homomorphism `GL (Fin 1) F →* CyclicGrp 2` via Euler's criterion
`u ↦ u^{(q - 1) / 2} ∈ {±1}`. When `4 ∣ q + 1`, `(q - 1) / 2` is odd so
`-1 ↦ -1 ↦ cyclicGrpGen 2`. -/
def dyadicThreeSignHom (hq4 : 4 ∣ Fintype.card F + 1) :
    Matrix.GeneralLinearGroup (Fin 1) F →* CyclicGrp 2 := by
  classical
  have h2dvd : 2 ∣ Fintype.card F - 1 := by
    rcases hq4 with ⟨c, hc⟩; exact ⟨2 * c - 1, by omega⟩
  let half : ℕ := (Fintype.card F - 1) / 2
  have hhalf_sq : ∀ u : Fˣ, (u ^ half) ^ 2 = 1 := fun u ↦ by
    rw [← pow_mul, Nat.div_mul_cancel h2dvd, ← Fintype.card_units]
    exact pow_card_eq_one
  have hhalf_pm : ∀ u : Fˣ, u ^ half = 1 ∨ u ^ half = -1 := fun u ↦ by
    have hsq : ((u ^ half : Fˣ) : F) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hhalf_sq u, Units.val_one]
    have hfac : (((u ^ half : Fˣ) : F) - 1) * (((u ^ half : Fˣ) : F) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
    · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left hm1))
  have hneg_ne_one : (-1 : Fˣ) ≠ 1 := fun h ↦ by
    have h1 : (-1 : F) = 1 := congrArg Units.val h
    have h2 : (2 : F) = 0 := by linear_combination -h1
    exact two_cast_ne_zero_of_four_dvd_succ F hq4 h2
  have hgen_sq : cyclicGrpGen 2 * cyclicGrpGen 2 = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_one]
    decide
  exact
    { toFun := fun M ↦ if M.det ^ half = 1 then 1 else cyclicGrpGen 2
      map_one' := by simp
      map_mul' := fun A B ↦ by
        simp only [map_mul, mul_pow]
        rcases hhalf_pm A.det with hA | hA <;> rcases hhalf_pm B.det with hB | hB
        · simp [hA, hB]
        · simp [hA, hB, hneg_ne_one]
        · simp [hA, hB, hneg_ne_one]
        · simp [hA, hB, hneg_ne_one, hgen_sq] }

@[simp]
theorem dyadicThreeSignHom_neg_one (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeSignHom F hq4 (glDiagUnits (fun _ : Fin 1 ↦ (-1 : Fˣ))) = cyclicGrpGen 2 := by
  classical
  have hneg_ne_one : (-1 : Fˣ) ≠ 1 := fun h ↦ by
    have h1 : (-1 : F) = 1 := congrArg Units.val h
    have h2 : (2 : F) = 0 := by linear_combination -h1
    exact two_cast_ne_zero_of_four_dvd_succ F hq4 h2
  have hhalf_odd : ((Fintype.card F - 1) / 2) % 2 = 1 := by
    rcases hq4 with ⟨c, hc⟩; omega
  have hdet : Matrix.GeneralLinearGroup.det (glDiagUnits (fun _ : Fin 1 ↦ (-1 : Fˣ))) = -1 := by
    apply Units.ext
    change Matrix.det (glDiagUnits (fun _ : Fin 1 ↦ (-1 : Fˣ))).1 = -1
    rw [glDiagUnits_val, Matrix.det_diagonal, Fin.prod_univ_one]; rfl
  have hpow : (-1 : Fˣ) ^ ((Fintype.card F - 1) / 2) = -1 := by
    conv_lhs => rw [← Nat.div_add_mod ((Fintype.card F - 1) / 2) 2]
    rw [pow_add, pow_mul, show (-1 : Fˣ) ^ 2 = 1 by simp, one_pow, one_mul, hhalf_odd, pow_one]
  dsimp only [dyadicThreeSignHom]
  change (if Matrix.GeneralLinearGroup.det _ ^ ((Fintype.card F - 1) / 2) = 1 then
    1 else cyclicGrpGen 2) = cyclicGrpGen 2
  rw [hdet, hpow, ite_eq_right hneg_ne_one]

private lemma dyadicThreeSignHom_comp_elemTwo (hq4 : 4 ∣ Fintype.card F + 1) :
    (dyadicThreeSignHom F hq4).comp (dyadicThreeElemTwoHom F hq4 1) =
      Pi.evalMonoidHom (fun _ : Fin 1 ↦ CyclicGrp 2) 0 := by
  classical
  have hneg_ne_one : (-1 : Fˣ) ≠ 1 := fun h ↦ by
    have h1 : (-1 : F) = 1 := congrArg Units.val h
    have h2 : (2 : F) = 0 := by linear_combination -h1
    exact two_cast_ne_zero_of_four_dvd_succ F hq4 h2
  have hhalf_odd : ((Fintype.card F - 1) / 2) % 2 = 1 := by
    rcases hq4 with ⟨c, hc⟩; omega
  refine MonoidHom.ext fun t ↦ ?_
  rw [MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
  have hdet : Matrix.GeneralLinearGroup.det (dyadicThreeElemTwoHom F hq4 1 t) =
      dyadicThreeSignUnit F hq4 (t 0) := by
    apply Units.ext
    change Matrix.det (dyadicThreeElemTwoHom F hq4 1 t).1 = _
    rw [dyadicThreeElemTwoHom_apply, glDiagUnits_val, Matrix.det_diagonal, Fin.prod_univ_one]
  dsimp only [dyadicThreeSignHom]
  change (if Matrix.GeneralLinearGroup.det _ ^ ((Fintype.card F - 1) / 2) = 1 then
    1 else cyclicGrpGen 2) = t 0
  rw [hdet, dyadicThreeSignUnit_apply]
  by_cases h0 : Multiplicative.toAdd (t 0) = 0
  · rw [ite_eq_left h0, one_pow, ite_eq_left rfl]
    exact (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)).symm
  · rw [ite_eq_right h0]
    have hpow : (-1 : Fˣ) ^ ((Fintype.card F - 1) / 2) = -1 := by
      conv_lhs => rw [← Nat.div_add_mod ((Fintype.card F - 1) / 2) 2]
      rw [pow_add, pow_mul, show (-1 : Fˣ) ^ 2 = 1 by simp, one_pow, one_mul, hhalf_odd, pow_one]
    rw [hpow, ite_eq_right hneg_ne_one]
    apply Multiplicative.toAdd.injective
    generalize hx : Multiplicative.toAdd (t 0) = x at h0 ⊢
    fin_cases x
    · exact absurd rfl h0
    · rfl

/-- Rank-`1` base class `dyadicThreeBaseE ∈ H^1(GL (Fin 1) F; ZMod 2)` restricting on `E_1` to
`X 0`. -/
def dyadicThreeBaseE (hq4 : 4 ∣ Fintype.card F + 1) :
    groupCohomology (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 1) F) (ZMod 2)) 1 :=
  (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeSignHom F hq4)
    (cyclicRingY 2 2 (dvd_refl 2))) 1

theorem dyadicThreeBaseE_ring_eq (hq4 : 4 ∣ Fintype.card F + 1) :
    DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 1) F) (ZMod 2)) m : Type))
      1 (dyadicThreeBaseE F hq4) =
    groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeSignHom F hq4)
      (cyclicRingY 2 2 (dvd_refl 2)) := by
  have h1 : ∀ x : groupCohomology (Rep.trivial (ZMod 2) (CyclicGrp 2) (ZMod 2)) 1,
      DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 1) F) (ZMod 2)) m : Type)) 1
        ((groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeSignHom F hq4)
          (DirectSum.of _ 1 x)) 1) =
      groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeSignHom F hq4)
        (DirectSum.of _ 1 x) := fun x ↦ by
    rw [groupCohomology.cohomologyRingMap_of, DirectSum.of_eq_same]
  exact h1 _

theorem dyadicThreeBaseE_res_elemTwo (hq4 : 4 ∣ Fintype.card F + 1) :
    (elemAbelianTwoCohomologyRingEquiv 1).symm
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 1)
          (DirectSum.of (fun m ↦ (groupCohomology
            (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 1) F) (ZMod 2)) m : Type))
            1 (dyadicThreeBaseE F hq4))) =
      MvPolynomial.X (0 : Fin 1) := by
  rw [dyadicThreeBaseE_ring_eq, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
    dyadicThreeSignHom_comp_elemTwo, ← elemAbelianTwoCohomologyRingEquiv_X 1 0,
    AlgEquiv.symm_apply_apply]

/-- Parabolic ring class `parabolicFst^*(e_1) * parabolicSnd^*(c_j)` in
`CohomologyRing (ZMod 2) (parabolicSubgroup F 1 N)`. -/
private def dyadicThreeParabClass (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) (j : Fin N) :
    groupCohomology.CohomologyRing (ZMod 2) (parabolicSubgroup F 1 N) :=
  have h1N : 1 ≤ N := Nat.pos_of_ne_zero (by have := j.isLt; omega)
  let a₁ := groupCohomology.cohomologyRingMap (k := ZMod 2) (parabolicFst (F := F) h1N)
    (DirectSum.of (fun m ↦ (groupCohomology
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 1) F) (ZMod 2)) m : Type))
      1 (dyadicThreeBaseE F hq4))
  let a₂ := groupCohomology.cohomologyRingMap (k := ZMod 2) (parabolicSnd (F := F) h1N)
    (DirectSum.of (fun m ↦ (groupCohomology
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin (N - 1)) F) (ZMod 2)) m : Type))
      (2 * j.val) (dyadicThreeRawC F hq4 (N - 1) j.val))
  a₁ * a₂

private lemma dyadicThreeParabClass_homogeneous (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ)
    (j : Fin N) :
    DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (parabolicSubgroup F 1 N) (ZMod 2)) m : Type))
      (2 * j.val + 1) (dyadicThreeParabClass F hq4 N j (2 * j.val + 1)) =
      dyadicThreeParabClass F hq4 N j := by
  dsimp only [dyadicThreeParabClass]
  rw [groupCohomology.cohomologyRingMap_of, groupCohomology.cohomologyRingMap_of,
    DirectSum.of_mul_of]
  have hdeg : 1 + 2 * j.val = 2 * j.val + 1 := by omega
  have hcast : ∀ {u v : ℕ} (_h : u = v)
      (z : groupCohomology (Rep.trivial (ZMod 2) (parabolicSubgroup F 1 N) (ZMod 2)) u),
      DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (parabolicSubgroup F 1 N) (ZMod 2)) m : Type)) v
        ((DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (parabolicSubgroup F 1 N) (ZMod 2)) m : Type)) u z) v) =
        DirectSum.of _ u z := by
    rintro _ _ rfl z; rw [DirectSum.of_eq_same]
  exact hcast hdeg _

/-- All-rank odd generator `e_{j+1} ∈ H^{2j+1}(GL_N(F); ZMod 2)` via parabolic corestriction
from `parabolicSubgroup F 1 N` when `4 ∣ q + 1`. -/
def dyadicThreeEGen (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) (j : Fin N) :
    groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) :=
  let d := 2 * j.val + 1
  DirectSum.of (fun m ↦ (groupCohomology
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod 2)) m : Type)) d
    (TauCeti.groupCohomology.corestriction (parabolicSubgroup F 1 N)
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod 2)) d
      (dyadicThreeParabClass F hq4 N j d))

theorem dyadicThreeEGen_deg (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) (j : Fin N) (d : ℕ)
    (hd : d ≠ 2 * j.val + 1) :
    dyadicThreeEGen F hq4 N j d = 0 := by
  unfold dyadicThreeEGen
  exact DirectSum.of_eq_of_ne _ _ _ hd

/-- **Exact `E_N`-Restriction of `dyadicThreeEGen N j`**: restricts on `E_N` to
`dyadicOddQToElemTwo N (dyadicE N j) = ∑_i w_i · σ_j(w_{\neq i}^2)` ON THE NOSE! -/
theorem dyadicThreeEGen_res_elemTwo (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ) (j : Fin N) :
    (elemAbelianTwoCohomologyRingEquiv N).symm
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N)
          (dyadicThreeEGen F hq4 N j)) =
      dyadicOddQToElemTwo N (dyadicE N j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e2 := elemAbelianTwoCohomologyRingEquiv N
  have h1N : 1 ≤ N := Nat.pos_of_ne_zero (by have := j.isLt; omega)
  have hN_pos : 0 < N := h1N
  let P := parabolicSubgroup F 1 N
  let T := (dyadicThreeElemTwoHom F hq4 N).range
  let d := 2 * j.val + 1
  let eT : ElemAbelianTwo N ≃* T :=
    MulEquiv.ofBijective (dyadicThreeElemTwoHom F hq4 N).rangeRestrict
      ⟨fun _ _ h ↦ dyadicThreeElemTwoHom_injective F hq4 N (congrArg Subtype.val h),
        (dyadicThreeElemTwoHom F hq4 N).rangeRestrict_surjective⟩
  let g : Fin N → T := fun i ↦ eT (Pi.mulSingle i (cyclicGrpGen 2))
  let s : Fin N → Matrix.GeneralLinearGroup (Fin N) F := fun i ↦
    glPermMat (Equiv.swap ⟨0, hN_pos⟩ i)
  have hT_comm : ∀ a b : T, a * b = b * a := fun a b ↦ by
    rw [← eT.apply_symm_apply a, ← eT.apply_symm_apply b, ← map_mul eT, ← map_mul eT,
      mul_comm (eT.symm a)]
  have hg_pow : ∀ i : Fin N, (g i) ^ 2 = 1 := fun i ↦ by
    rw [← map_pow]
    have h1 : (Pi.mulSingle i (cyclicGrpGen 2) : ElemAbelianTwo N) ^ 2 = 1 := by
      funext k
      by_cases hki : k = i
      · subst hki; simp only [Pi.pow_apply, Pi.mulSingle_eq_same, Pi.one_apply]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · simp [Pi.mulSingle_eq_of_ne hki]
    rw [h1, map_one]
  have hgi_mulVec : ∀ (i : Fin N) (v : Fin N → F) (k : Fin N),
      ((g i).1.1.mulVec v) k = if k = i then -(v k) else v k := fun i v k ↦ by
    change ((dyadicThreeElemTwoHom F hq4 N (Pi.mulSingle i (cyclicGrpGen 2))).1.mulVec v) k = _
    rw [dyadicThreeElemTwoHom_apply, glDiagUnits_val, Matrix.mulVec_diagonal]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, Pi.mulSingle_eq_same, dyadicThreeSignUnit_apply]
      have hne0 : Multiplicative.toAdd (cyclicGrpGen 2) ≠ (0 : ZMod 2) := one_ne_zero
      rw [ite_eq_right hne0]; simp
    · simp [hki]
  have hblk_iff : ∀ (i : Fin N) (v : Fin N → F),
      v ∈ blockCoordSubspace F 1 N i.val ↔ ∀ k : Fin N, k ≠ i → v k = 0 := fun i v ↦ by
    rw [mem_blockCoordSubspace_iff]
    constructor
    · intro h k hk; exact h k (by intro hle; apply hk; apply Fin.ext; omega)
    · intro h k hk; exact h k (fun heq ↦ hk (by rw [heq]; omega))
  have hg_out : ∀ (i : Fin N) (v : Fin N → F) (k : Fin N),
      ¬ (i.val * 1 ≤ k.val ∧ k.val < (i.val + 1) * 1) → ((g i).1.1.mulVec v) k = v k :=
    fun i v k hnot ↦ by
      rw [hgi_mulVec i, ite_eq_right (fun heq ↦ hnot (by rw [heq]; omega))]
  have hg_in : ∀ (i : Fin N) (v : Fin N → F) (k : Fin N),
      (i.val * 1 ≤ k.val ∧ k.val < (i.val + 1) * 1) →
        ((g i).1.1.mulVec v) k =
          ((g i).1.1.mulVec (fun a ↦
            if i.val * 1 ≤ a.val ∧ a.val < (i.val + 1) * 1 then v a else 0)) k :=
    fun i v k hle ↦ by
      have hki : k = i := Fin.ext (by omega)
      subst hki; rw [hgi_mulVec k, hgi_mulVec k]; simp
  have hg_nofix : ∀ (i : Fin N) (v : Fin N → F),
      v ∈ blockCoordSubspace F 1 N i.val → v ≠ 0 → (g i).1.1.mulVec v ≠ v :=
    fun i v hv hv_ne hfix ↦ by
      have hvi_ne : v i ≠ 0 := fun h0 ↦ hv_ne <| funext fun k ↦ by
        by_cases hki : k = i
        · subst hki; exact h0
        · exact (hblk_iff i v).mp hv k hki
      have hki := congrFun hfix i
      rw [hgi_mulVec i, ite_eq_left rfl] at hki
      have h2v : (2 : F) * v i = 0 := by linear_combination -hki
      exact hvi_ne ((mul_eq_zero.mp h2v).resolve_left (two_cast_ne_zero_of_four_dvd_succ F hq4))
  have hg_irred : ∀ (i : Fin N) (U : Submodule F (Fin N → F)),
      U ≤ blockCoordSubspace F 1 N i.val →
      (∀ v ∈ U, (g i).1.1.mulVec v ∈ U) →
      (∃ v ∈ U, v ≠ 0) → U = blockCoordSubspace F 1 N i.val :=
    fun i U hU _ ⟨v₀, hv₀U, hv₀_ne⟩ ↦ by
      have hv₀i : v₀ i ≠ 0 := fun h0 ↦ hv₀_ne <| funext fun k ↦ by
        by_cases hki : k = i
        · subst hki; exact h0
        · exact (hblk_iff i v₀).mp (hU hv₀U) k hki
      refine le_antisymm hU fun w hw ↦ ?_
      have hw_eq : w = (w i * (v₀ i)⁻¹) • v₀ := funext fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp [mul_assoc, inv_mul_cancel₀ hv₀i]
        · rw [Pi.smul_apply, smul_eq_mul, (hblk_iff i w).mp hw k hki,
            (hblk_iff i v₀).mp (hU hv₀U) k hki, mul_zero]
      rw [hw_eq]; exact U.smul_mem _ hv₀U
  have hs_mulVec : ∀ (i : Fin N) (v : Fin N → F) (k : Fin N),
      ((s i).1.mulVec v) k = v (Equiv.swap ⟨0, hN_pos⟩ i k) := fun i v k ↦ by
    dsimp only [s]
    rw [glPermMat_val, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single (Equiv.swap ⟨0, hN_pos⟩ i k)]
    · simp [monomialMatrix_apply]
    · intro a _ ha
      have hne : k ≠ Equiv.swap ⟨0, hN_pos⟩ i a := fun h ↦
        ha (by rw [h, Equiv.swap_apply_self])
      simp [monomialMatrix_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs_map : ∀ (i : Fin N) (v : Fin N → F),
      (s i).1.mulVec v ∈ blockCoordSubspace F 1 N i.val ↔ v ∈ stdCoordSubspace F 1 N := fun i v ↦ by
    rw [hblk_iff, mem_stdCoordSubspace_iff]
    simp_rw [hs_mulVec]
    constructor
    · intro h k hk
      have hne : Equiv.swap ⟨0, hN_pos⟩ i k ≠ i := fun heq ↦ by
        have := congrArg (Equiv.swap ⟨0, hN_pos⟩ i) heq
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        have := congrArg Fin.val this; dsimp only at this; omega
      have h0 := h (Equiv.swap ⟨0, hN_pos⟩ i k) hne
      rwa [Equiv.swap_apply_self] at h0
    · intro h k hki
      apply h
      have hne0 : Equiv.swap ⟨0, hN_pos⟩ i k ≠ ⟨0, hN_pos⟩ := fun heq ↦ by
        have := congrArg (Equiv.swap ⟨0, hN_pos⟩ i) heq
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact hki this
      exact Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
  have hs_conj_E : ∀ (i : Fin N) (t : ElemAbelianTwo N),
      (s i)⁻¹ * dyadicThreeElemTwoHom F hq4 N t * s i =
        dyadicThreeElemTwoHom F hq4 N (cyclicTorusPermHom 2 N (Equiv.swap ⟨0, hN_pos⟩ i) t) :=
    fun i t ↦ by
      dsimp only [s]
      rw [dyadicThreeElemTwoHom_apply, dyadicThreeElemTwoHom_apply, glPermMat_conj_glDiagUnits]
      simp [cyclicTorusPermHom_apply]
  have hT_stab : ∀ (i : Fin N) (t : T), (s i)⁻¹ * t.1 * s i ∈ P := fun i t ↦ by
    have ht_eq : t.1 = dyadicThreeElemTwoHom F hq4 N (eT.symm t) := by
      change t.1 = (eT (eT.symm t)).1; rw [eT.apply_symm_apply]
    rw [ht_eq, hs_conj_E, mem_parabolicSubgroup_iff]
    intro a b ha hb
    have hab : a ≠ b := fun h ↦ by subst h; omega
    rw [dyadicThreeElemTwoHom_apply, glDiagUnits_val]
    simp [hab]
  have hcore := res_parabolic_corestriction_eq_sum (F := F) 2 le_rfl h1N (by simp) (by omega)
    T hT_comm g hg_pow hg_out hg_in hg_nofix hg_irred s hs_map hT_stab d
    (dyadicThreeParabClass F hq4 N j d)
  have hfacT : dyadicThreeElemTwoHom F hq4 N = T.subtype.comp eT.toMonoidHom := by ext t; rfl
  have hres_ring : groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N)
      (dyadicThreeEGen F hq4 N j) =
      ∑ i : Fin N,
        groupCohomology.cohomologyRingMap (k := ZMod 2)
          ({ toFun := fun t : ElemAbelianTwo N ↦
              ⟨(s i)⁻¹ * dyadicThreeElemTwoHom F hq4 N t * s i, hT_stab i (eT t)⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : ElemAbelianTwo N →* P)
          (dyadicThreeParabClass F hq4 N j) := by
    conv_lhs => rw [hfacT, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
    unfold dyadicThreeEGen
    rw [groupCohomology.cohomologyRingMap_of]
    have hcongrT : groupCohomology.map (A := Rep.trivial (ZMod 2) _ (ZMod 2)) T.subtype
        (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d =
        groupCohomology.map (A := Rep.trivial (ZMod 2) _ (ZMod 2)) T.subtype
          (𝟙 (Rep.res T.subtype (Rep.trivial (ZMod 2) _ (ZMod 2)))) d :=
      groupCohomology.map_congr rfl rfl d
    have hval : groupCohomology.map (A := Rep.trivial (ZMod 2) _ (ZMod 2)) T.subtype
        (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d
        (TauCeti.groupCohomology.corestriction (parabolicSubgroup F 1 N)
          (Rep.trivial (ZMod 2) _ (ZMod 2)) d (dyadicThreeParabClass F hq4 N j d)) =
        ∑ i : Fin N,
          groupCohomology.map
            ({ toFun := fun t : T ↦ ⟨(s i)⁻¹ * t.1 * s i, hT_stab i t⟩
               map_one' := Subtype.ext (by simp)
               map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : T →* P)
            (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d
            (dyadicThreeParabClass F hq4 N j d) := by
      refine ((ConcreteCategory.congr_hom hcongrT _).trans hcore).trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact ConcreteCategory.congr_hom (groupCohomology.map_congr rfl rfl d) _
    change groupCohomology.cohomologyRingMap (k := ZMod 2) eT.toMonoidHom
      (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) T (ZMod 2)) m : Type)) d
        (groupCohomology.map T.subtype (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d
          (TauCeti.groupCohomology.corestriction (parabolicSubgroup F 1 N)
            (Rep.trivial (ZMod 2) _ (ZMod 2)) d
            (dyadicThreeParabClass F hq4 N j d)))) = _
    rw [hval, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let φ₁ : T →* P :=
      { toFun := fun t ↦ ⟨(s i)⁻¹ * t.1 * s i, hT_stab i t⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
    let φ₂ : ElemAbelianTwo N →* P :=
      { toFun := fun t ↦ ⟨(s i)⁻¹ * dyadicThreeElemTwoHom F hq4 N t * s i, hT_stab i (eT t)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
    have hL : DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) T (ZMod 2)) m : Type)) d
        (groupCohomology.map φ₁ (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d
          (dyadicThreeParabClass F hq4 N j d)) =
        groupCohomology.cohomologyRingMap (k := ZMod 2) φ₁ (dyadicThreeParabClass F hq4 N j) := by
      conv_rhs => rw [← dyadicThreeParabClass_homogeneous F hq4 N j]
      exact (groupCohomology.cohomologyRingMap_of (k := ZMod 2) φ₁ d _).symm
    change groupCohomology.cohomologyRingMap (k := ZMod 2) eT.toMonoidHom
      (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) T (ZMod 2)) m : Type)) d
        (groupCohomology.map φ₁ (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d
          (dyadicThreeParabClass F hq4 N j d))) =
      groupCohomology.cohomologyRingMap (k := ZMod 2) φ₂ (dyadicThreeParabClass F hq4 N j)
    rw [hL, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
    congr 1
  rw [hres_ring, map_sum, dyadicOddQToElemTwo_dyadicE]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let φi : ElemAbelianTwo N →* P :=
    { toFun := fun t ↦ ⟨(s i)⁻¹ * dyadicThreeElemTwoHom F hq4 N t * s i, hT_stab i (eT t)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
  have hφi_val : ∀ t : ElemAbelianTwo N, (φi t).1 =
      (s i)⁻¹ * dyadicThreeElemTwoHom F hq4 N t * s i := fun _ ↦ rfl
  let eval1 : ElemAbelianTwo N →* ElemAbelianTwo 1 :=
    MonoidHom.pi fun _ : Fin 1 ↦ Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) i
  have hfst_eq : (parabolicFst (F := F) h1N).comp φi =
      (dyadicThreeElemTwoHom F hq4 1).comp eval1 := by
    ext t a b; fin_cases a; fin_cases b
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, parabolicFst_val_apply, hφi_val, hs_conj_E,
      dyadicThreeElemTwoHom_apply, dyadicThreeElemTwoHom_apply, glDiagUnits_val, glDiagUnits_val]
    simp [eval1, cyclicTorusPermHom_apply]
  let embDrop : Fin (N - 1) ↪ Fin N :=
    ⟨fun k ↦ Equiv.swap ⟨0, hN_pos⟩ i ⟨k.val + 1, by have := k.isLt; omega⟩,
      fun a b hab ↦ Fin.ext <| by
        have := (Equiv.swap ⟨0, hN_pos⟩ i).injective hab
        have := congrArg Fin.val this; dsimp only at this; omega⟩
  let dropE : ElemAbelianTwo N →* ElemAbelianTwo (N - 1) :=
    MonoidHom.pi fun k ↦ Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) (embDrop k)
  have hsnd_eq : (parabolicSnd (F := F) h1N).comp φi =
      (dyadicThreeElemTwoHom F hq4 (N - 1)).comp dropE := by
    ext t a b
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, parabolicSnd_val_apply, hφi_val, hs_conj_E,
      dyadicThreeElemTwoHom_apply, dyadicThreeElemTwoHom_apply, glDiagUnits_val, glDiagUnits_val]
    by_cases hab : a = b
    · subst hab
      have hidx : (⟨1 + a.val, by have := a.isLt; omega⟩ : Fin N) =
          ⟨a.val + 1, by have := a.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]
      simp only [Matrix.diagonal_apply_eq, dropE, embDrop, cyclicTorusPermHom_apply,
        MonoidHom.pi_apply, Pi.evalMonoidHom_apply]
      rfl
    · have hne : (⟨1 + a.val, by have := a.isLt; omega⟩ : Fin N) ≠
          ⟨1 + b.val, by have := b.isLt; omega⟩ := fun h ↦ hab (Fin.ext (by
        have := congrArg Fin.val h; dsimp only at this; omega))
      simp [hab, hne]
  unfold dyadicThreeParabClass
  rw [map_mul, map_mul, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp, hfst_eq,
    ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp, hsnd_eq,
    groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
    groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
  have h1 : e2.symm (groupCohomology.cohomologyRingMap (k := ZMod 2) eval1
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 1)
        (DirectSum.of _ 1 (dyadicThreeBaseE F hq4)))) = MvPolynomial.X i := by
    rw [← (elemAbelianTwoCohomologyRingEquiv 1).apply_symm_apply
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 1) _),
      dyadicThreeBaseE_res_elemTwo F hq4, elemAbelianTwoCohomologyRingEquiv_X,
      ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
    have hce : (Pi.evalMonoidHom (fun _ : Fin 1 ↦ CyclicGrp 2) 0).comp eval1 =
        Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) i := by ext t; rfl
    rw [hce, ← elemAbelianTwoCohomologyRingEquiv_X N i, e2.symm_apply_apply]
  have h2 : e2.symm (groupCohomology.cohomologyRingMap (k := ZMod 2) dropE
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 (N - 1))
        (DirectSum.of _ (2 * j.val) (dyadicThreeRawC F hq4 (N - 1) j.val)))) =
      (MvPolynomial.rename embDrop (esymmExt (N - 1) j.val)) ^ 2 := by
    rw [← (elemAbelianTwoCohomologyRingEquiv (N - 1)).apply_symm_apply
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 (N - 1)) _),
      dyadicThreeRawC_res_elemTwo F hq4 (N - 1) j.val, map_pow, map_pow, map_pow]
    congr 1
    have hren : ∀ p : MvPolynomial (Fin (N - 1)) (ZMod 2),
        e2.symm (groupCohomology.cohomologyRingMap (k := ZMod 2) dropE
          (elemAbelianTwoCohomologyRingEquiv (N - 1) p)) = MvPolynomial.rename embDrop p :=
      fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.C_eq_algebraMap, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes,
            AlgHom.commutes]
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
        | mul_X p₁ k hp₁ =>
          rw [map_mul, map_mul, map_mul, hp₁, map_mul, MvPolynomial.rename_X]
          congr 1
          rw [elemAbelianTwoCohomologyRingEquiv_X, ← AlgHom.comp_apply,
            ← groupCohomology.cohomologyRingMap_comp]
          have hck : (Pi.evalMonoidHom (fun _ : Fin (N - 1) ↦ CyclicGrp 2) k).comp dropE =
              Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) (embDrop k) := by ext t; rfl
          rw [hck, ← elemAbelianTwoCohomologyRingEquiv_X N (embDrop k), e2.symm_apply_apply]
    exact hren _
  rw [h1, h2]
  congr 1
  have h2R : (2 : MvPolynomial (Fin N) (ZMod 2)) = 0 := by
    rw [← map_ofNat MvPolynomial.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hsum_sq : ∀ (S : Finset (Finset (Fin N)))
      (f : Finset (Fin N) → MvPolynomial (Fin N) (ZMod 2)),
      (∑ a ∈ S, f a) ^ 2 = ∑ a ∈ S, (f a) ^ 2 := fun S f ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      calc (f a + ∑ x ∈ s, f x) ^ 2
          = f a ^ 2 + 2 * (f a * ∑ x ∈ s, f x) + (∑ x ∈ s, f x) ^ 2 := by ring
        _ = f a ^ 2 + (∑ x ∈ s, f x) ^ 2 := by rw [h2R, zero_mul, add_zero]
  have hren_esymm : MvPolynomial.rename embDrop (esymmExt (N - 1) j.val) =
      ∑ s ∈ (Finset.univ.erase i).powersetCard j.val, ∏ b ∈ s, MvPolynomial.X b := by
    rw [esymmExt_eq, MvPolynomial.esymm, map_sum]
    refine Finset.sum_bij (fun s _ ↦ s.map embDrop) ?_ ?_ ?_ (fun s _ ↦ by
      rw [map_prod, Finset.prod_map]
      exact Finset.prod_congr rfl fun k _ ↦ MvPolynomial.rename_X embDrop k)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs ⊢
      refine ⟨fun x hx ↦ ?_, by rw [Finset.card_map, hs.2]⟩
      rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
      have := congrArg (Equiv.swap ⟨0, hN_pos⟩ i) heq
      change Equiv.swap ⟨0, hN_pos⟩ i (Equiv.swap ⟨0, hN_pos⟩ i ⟨k.val + 1, _⟩) =
        Equiv.swap ⟨0, hN_pos⟩ i i at this
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      have := congrArg Fin.val this; dsimp only at this; omega
    · intro s₁ _ s₂ _ hEq; exact Finset.map_injective embDrop hEq
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      let t' : Finset (Fin (N - 1)) := Finset.univ.filter fun k ↦ embDrop k ∈ t
      have hmap : t'.map embDrop = t := by
        ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, t']
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hx
          have hxi : x ≠ i := (Finset.mem_erase.mp (ht.1 hx)).1
          set y := Equiv.swap ⟨0, hN_pos⟩ i x
          have hy_ne0 : y ≠ ⟨0, hN_pos⟩ := fun h0 ↦ hxi <| by
            have := congrArg (Equiv.swap ⟨0, hN_pos⟩ i) h0
            simpa [y] using this
          have hy_pos : 1 ≤ y.val := Nat.pos_of_ne_zero fun h0 ↦ hy_ne0 (Fin.ext h0)
          have hsub : embDrop ⟨y.val - 1, by have := y.isLt; omega⟩ = x := by
            change Equiv.swap ⟨0, hN_pos⟩ i ⟨y.val - 1 + 1, _⟩ = x
            have : (⟨y.val - 1 + 1, by have := y.isLt; omega⟩ : Fin N) = y :=
              Fin.ext (by dsimp only; omega)
            rw [this]; simp [y]
          exact ⟨⟨y.val - 1, by have := y.isLt; omega⟩, hsub.symm ▸ hx, hsub⟩
      exact ⟨t', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [← Finset.card_map embDrop, hmap, ht.2]⟩, hmap⟩
  rw [hren_esymm, hsum_sq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_pow]

/-- **Permutation Symmetry of `E_N`-Restrictions**: every class `u ∈ H^*(GL_N(F); ZMod 2)`
restricts to a symmetric polynomial in `(ZMod 2)[w_1, …, w_N]`! -/
theorem isSymmetric_res_dyadicThreeElemTwo (hq4 : 4 ∣ Fintype.card F + 1) (N : ℕ)
    (u : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F)) :
    MvPolynomial.IsSymmetric ((elemAbelianTwoCohomologyRingEquiv N).symm
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 N) u)) := by
  intro σ
  apply (elemAbelianTwoCohomologyRingEquiv N).injective
  rw [elemAbelianTwoCohomologyRingEquiv_rename, AlgEquiv.apply_symm_apply,
    ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
  have hconj : ∀ t : ElemAbelianTwo N,
      (dyadicThreeElemTwoHom F hq4 N).comp (cyclicTorusPermHom 2 N σ) t =
        (glPermMat σ)⁻¹ * dyadicThreeElemTwoHom F hq4 N t * glPermMat σ := fun t ↦ by
    rw [MonoidHom.comp_apply, dyadicThreeElemTwoHom_apply, dyadicThreeElemTwoHom_apply,
      glPermMat_conj_glDiagUnits]
    simp [cyclicTorusPermHom_apply]
  exact congrArg (fun φ ↦ φ u) (cohomologyRingMap_eq_of_conj (glPermMat σ) hconj)

end DyadicThreeExterior

end PaperLib.Algebra.KTheory.QuillenFiniteField
