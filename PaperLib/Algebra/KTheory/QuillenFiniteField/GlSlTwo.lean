/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlThreeBase
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlThreeSylow
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicQuat
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlQuatAlg

/-!
# Mod-`2` Cohomology Vanishing for `SL_2(𝔽_q)` (`q ≡ 3 (mod 4)`)

Establishes Quillen's (1972) Section 7 `SL_2(𝔽_q)` cohomology bounds for every finite field `F`
with `4 ∣ |F| + 1`:
1. **Sylow Quaternion Detection (`dyadicThreeQuatInSL2_res_injective`)**: shows the generalized
   quaternion subgroup `Q_{2^{b+1}} ≤ SL_2(F)` has odd index, so restriction is injective on
   mod-`2` cohomology.
2. **Order-3 Normalizer of Both `Q_8` Subgroups (`exists_slTwo_normalizer_of_q8`)**: constructs
   `W = 2⁻¹ • (1 + A + B + A * B) ∈ SL_2(F)` normalizing each `Q_8 ≤ Q_{2^{b+1}}` and cycling
   `A ↦ B ↦ A * B`.
3. **Cohomology Vanishing and Dimension Bound (`slTwo_cohomology_vanishing`,
   `finrank_slTwo_cohomology_le`)**: combines 4-periodicity
   (`trivialCup_quat_periodicity_bijective`) and Bockstein squaring (`quatSqEquiv`) to prove
   `H^{4t+1}(SL_2(F); 𝔽₂) = H^{4t+2}(SL_2(F); 𝔽₂) = 0` and
   `dim H^n(SL_2(F); 𝔽₂) ≤ 1` for `n % 4 ∈ {0, 3}`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §7.
-/

public noncomputable section

open CategoryTheory Matrix
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Finite-Dimensionality and `SL_2(F)` Sylow Quaternion Detection -/

section SLTwoSylow

variable (F : Type) [Field F] [Fintype F]

/-- Every mod-`2` cohomology group of a finite group is finite-dimensional over `ZMod 2`. -/
theorem finite_groupCohomology_zmod2 {G : Type} [Group G] [Finite G] (n : ℕ) :
    Module.Finite (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) n : Type) := by
  let _ : Fintype G := Fintype.ofFinite G
  let C := groupCohomology.inhomogeneousCochains (Rep.trivial (ZMod 2) G (ZMod 2))
  have hX : Module.Finite (ZMod 2) ((C.sc n).X₂ : Type) := by
    change Module.Finite (ZMod 2) ((Fin n → G) → ZMod 2)
    infer_instance
  have hZ : Module.Finite (ZMod 2) ((C.sc n).cycles : Type) := by
    have hinj : Function.Injective (C.sc n).iCycles.hom :=
      (ModuleCat.mono_iff_injective (C.sc n).iCycles).mp inferInstance
    exact Module.Finite.of_injective (C.sc n).iCycles.hom hinj
  have hsurj : Function.Surjective (C.sc n).homologyπ.hom :=
    (ModuleCat.epi_iff_surjective (C.sc n).homologyπ).mp inferInstance
  exact Module.Finite.of_surjective (C.sc n).homologyπ.hom hsurj

private lemma groupCohomology_map_comp_triv {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃]
    (f : G₁ →* G₂) (g : G₂ →* G₃) (n : ℕ) :
    groupCohomology.map (A := Rep.trivial (ZMod 2) G₃ (ZMod 2)) g
        (𝟙 (Rep.trivial (ZMod 2) G₂ (ZMod 2))) n ≫
      groupCohomology.map (A := Rep.trivial (ZMod 2) G₂ (ZMod 2)) f
        (𝟙 (Rep.trivial (ZMod 2) G₁ (ZMod 2))) n =
    groupCohomology.map (A := Rep.trivial (ZMod 2) G₃ (ZMod 2)) (g.comp f)
        (𝟙 (Rep.trivial (ZMod 2) G₁ (ZMod 2))) n :=
  (groupCohomology.map_comp g f (𝟙 (Rep.res g (Rep.trivial (ZMod 2) G₃ (ZMod 2))))
    (𝟙 (Rep.res f (Rep.trivial (ZMod 2) G₂ (ZMod 2)))) n).symm.trans
    (groupCohomology.map_congr rfl rfl n)

/-- The special linear subgroup `SL_2(F) = ker(det) ≤ GL_2(F)`. -/
def slTwoSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) :=
  (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)).ker

omit [Fintype F] in
@[simp]
theorem mem_slTwoSubgroup {g : Matrix.GeneralLinearGroup (Fin 2) F} :
    g ∈ slTwoSubgroup F ↔ Matrix.GeneralLinearGroup.det g = 1 :=
  Iff.rfl

omit [Fintype F] in
theorem slTwoSubgroup_eq_ker :
    slTwoSubgroup F = (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)).ker := by
  unfold slTwoSubgroup; rfl

private lemma dyadicThreeQuat_le_slTwo (hq4 : 4 ∣ Fintype.card F + 1) :
    dyadicThreeQuat F hq4 ≤ slTwoSubgroup F :=
  fun _ hg ↦ dyadicThreeQuat_det_one F hq4 hg

/-- The quaternion Sylow `2`-subgroup viewed inside `SL_2(F)`. -/
def dyadicThreeQuatInSL2 (hq4 : 4 ∣ Fintype.card F + 1) : Subgroup (slTwoSubgroup F) :=
  (dyadicThreeQuat F hq4).subgroupOf (slTwoSubgroup F)

private lemma multiplicity_two_card_sub_one (hq4 : 4 ∣ Fintype.card F + 1) :
    multiplicity 2 (Fintype.card F - 1) = 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h2dvd : 2 ∣ Fintype.card F - 1 := by rcases hq4 with ⟨c, hc⟩; exact ⟨2 * c - 1, by omega⟩
  have h4ndvd : ¬ 4 ∣ Fintype.card F - 1 := by
    rintro ⟨a, ha⟩; rcases hq4 with ⟨c, hc⟩; omega
  have hge : 1 ≤ multiplicity 2 (Fintype.card F - 1) :=
    one_le_multiplicity_of_dvd (by omega) h2dvd
  have hlt : multiplicity 2 (Fintype.card F - 1) < 2 := by
    by_contra h2
    push Not at h2
    exact h4ndvd ((multiplicity_dvd_iff_le (by omega : Fintype.card F - 1 ≠ 0)).mpr h2)
  omega

theorem dyadicThreeQuatInSL2_coprime_index (hq4 : 4 ∣ Fintype.card F + 1) :
    Nat.Coprime (dyadicThreeQuatInSL2 F hq4).index 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply coprime_index_of_card_eq_prime_pow_padicValNat 2
  have hdet_surj : Function.Surjective (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)) := by
    intro u
    refine ⟨glDiagUnits ![u, 1], Units.ext ?_⟩
    change Matrix.det (glDiagUnits ![u, 1]).1 = u.1
    rw [glDiagUnits_val, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  have hcard_mul : Nat.card (slTwoSubgroup F) * Nat.card Fˣ =
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) F) := by
    have heq := QuotientGroup.quotientKerEquivOfSurjective
      (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)) hdet_surj
    have hidx : (slTwoSubgroup F).index = Nat.card Fˣ := by
      rw [Subgroup.index_eq_card, slTwoSubgroup_eq_ker, Nat.card_congr heq.toEquiv]
    rw [← hidx, Subgroup.card_mul_index]
  have hcard_units : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hpos_SL : Nat.card (slTwoSubgroup F) ≠ 0 := Nat.card_pos.ne'
  have hpos_U : Nat.card Fˣ ≠ 0 := Nat.card_pos.ne'
  have hv_mul := congrArg (multiplicity 2) hcard_mul
  rw [Nat.multiplicity_mul hpos_SL hpos_U, hcard_units, multiplicity_two_card_sub_one F hq4,
    padicValNat_card_GL_dyadic_three F 2 hq4] at hv_mul
  have hv_SL : multiplicity 2 (Nat.card (slTwoSubgroup F)) = dyadicThreeExp F + 1 := by
    have h1 : dyadicThreeExp F = multiplicity 2 (Fintype.card F + 1) := dyadicThreeExp_eq F
    have h2 : multiplicity 2 (2 / 2).factorial = 0 := by simp
    rw [h2] at hv_mul
    change multiplicity 2 (Nat.card (slTwoSubgroup F)) + 1 =
      2 / 2 * (multiplicity 2 (Fintype.card F + 1) + 2) + 2 % 2 + 0 at hv_mul
    rw [h1]; omega
  rw [hv_SL]
  let eQ : dyadicThreeQuat F hq4 ≃ dyadicThreeQuatInSL2 F hq4 :=
    { toFun := fun g ↦ ⟨⟨g.1, dyadicThreeQuat_le_slTwo F hq4 g.2⟩, g.2⟩
      invFun := fun g ↦ ⟨g.1.1, g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr eQ, dyadicThreeQuat_card F hq4]

theorem dyadicThreeQuatInSL2_res_injective (hq4 : 4 ∣ Fintype.card F + 1) (n : ℕ) :
    Function.Injective (groupCohomology.map
      (A := Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2))
      (dyadicThreeQuatInSL2 F hq4).subtype
      (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQuatInSL2 F hq4) (ZMod 2))) n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hinj := cohomologyRingMap_subtype_injective_of_coprime 2
    (dyadicThreeQuatInSL2 F hq4) (dyadicThreeQuatInSL2_coprime_index F hq4)
  intro x y hxy
  have hring : groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicThreeQuatInSL2 F hq4).subtype
      (DirectSum.of (fun k ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) k : Type)) n x) =
      groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicThreeQuatInSL2 F hq4).subtype
      (DirectSum.of (fun k ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) k : Type)) n y) := by
    rw [groupCohomology.cohomologyRingMap_of, groupCohomology.cohomologyRingMap_of, hxy]
  exact DirectSum.of_injective n (hinj hring)

private lemma dyadicThreeRawC_res_q8_ne_zero (hq4 : 4 ∣ Fintype.card F + 1) (k : Fin 2) :
    groupCohomology.map
      (A := Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) (ZMod 2))
      ((dyadicThreeQuat F hq4).subtype.comp (dyadicThreeQ8 F hq4 k).subtype)
      (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) 4
      (dyadicThreeRawC F hq4 2 2) ≠ 0 := by
  intro h0
  let Q := dyadicThreeQuat F hq4
  let Q8 := dyadicThreeQ8 F hq4 k
  let P8 := dyadicThreeQ8Pres F hq4 k
  have ha8_sq : (P8.a ^ 2).1.1 = (-1 : Matrix.GeneralLinearGroup (Fin 2) F) :=
    dyadicThreeQ8Pres_a_sq_val F hq4 k
  let diagE : CyclicGrp 2 →* ElemAbelianTwo 2 :=
    MonoidHom.pi fun _ : Fin 2 ↦ MonoidHom.id (CyclicGrp 2)
  let centerQ8 : CyclicGrp 2 →* Q8 :=
    { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else P8.a ^ 2
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [toAdd_mul]
        have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        have ha4 : P8.a ^ 2 * P8.a ^ 2 = 1 := by
          rw [← pow_add, show 2 + 2 = 2 * P8.m from by rw [dyadicThreeQ8Pres_m],
            ← P8.ha_ord, pow_orderOf_eq_one]
        rcases h01 (Multiplicative.toAdd a) with ha | ha <;>
          rcases h01 (Multiplicative.toAdd b) with hb | hb <;>
          simp [ha, hb, h11, h10, ha4] }
  have hfac : (Q.subtype.comp Q8.subtype).comp centerQ8 =
      (dyadicThreeElemTwoHom F hq4 2).comp diagE := by
    refine MonoidHom.ext fun g ↦ Units.ext <| Matrix.ext fun i j ↦ ?_
    change ((centerQ8 g).1.1).1 i j = (dyadicThreeElemTwoHom F hq4 2 (diagE g)).1 i j
    dsimp only [centerQ8, MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases hg : Multiplicative.toAdd g = 0
    · rw [ite_eq_left hg, dyadicThreeElemTwoHom_apply, glDiagUnits_val]
      fin_cases i <;> fin_cases j <;> simp [dyadicThreeSignUnit_apply, diagE, hg]
    · rw [ite_eq_right hg, ha8_sq, dyadicThreeElemTwoHom_apply, glDiagUnits_val]
      fin_cases i <;> fin_cases j <;> simp [dyadicThreeSignUnit_apply, diagE, hg]
  let c2 := DirectSum.of (fun m ↦ (groupCohomology
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 2) F) (ZMod 2)) m : Type))
    4 (dyadicThreeRawC F hq4 2 2)
  have hQ80 : groupCohomology.cohomologyRingMap (k := ZMod 2)
      (Q.subtype.comp Q8.subtype) c2 = 0 := by
    dsimp only [c2]; rw [groupCohomology.cohomologyRingMap_of, h0, map_zero]
  have hC0 : groupCohomology.cohomologyRingMap (k := ZMod 2)
      ((dyadicThreeElemTwoHom F hq4 2).comp diagE) c2 = 0 := by
    rw [← hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hQ80, map_zero]
  rw [groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply] at hC0
  have hres2 : groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicThreeElemTwoHom F hq4 2) c2 =
      elemAbelianTwoCohomologyRingEquiv 2 ((esymmExt 2 2) ^ 2) :=
    (elemAbelianTwoCohomologyRingEquiv 2).symm.injective (by
      rw [AlgEquiv.symm_apply_apply]; exact dyadicThreeRawC_res_elemTwo F hq4 2 2)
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
    calc cyclicRingY 2 2 (dvd_refl 2) ^ 4
        = (cyclicRingY 2 2 (dvd_refl 2) * cyclicRingY 2 2 (dvd_refl 2)) ^ 2 := by
            rw [← sq, ← pow_mul]
      _ = 0 := hC0
  exact pow_ne_zero 4 Polynomial.X_ne_zero
    (cyclicTwoCohomologyRingEquivPoly.injective (hX4.trans (map_zero _).symm))

end SLTwoSylow

/-! ### 2. Order-3 Normalizer of `Q_8` in `SL_2(F)` and Vanishing of `H^{4t+1}, H^{4t+2}(SL_2)` -/

section SLTwoVanishing

variable (F : Type) [Field F] [Fintype F]

omit [Fintype F] in
private lemma matrix_fin_two_cayley_hamilton (M : Matrix (Fin 2) (Fin 2) F) :
    M * M - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

omit [Fintype F] in
private lemma trace_eq_zero_of_sq_neg_one_det_one {A : Matrix.GeneralLinearGroup (Fin 2) F}
    (hsq : A.1 * A.1 = -(1 : Matrix (Fin 2) (Fin 2) F)) (hdet : A.1.det = 1) :
    A.1.trace = 0 := by
  have hch := matrix_fin_two_cayley_hamilton F A.1
  rw [hsq, hdet, one_smul] at hch
  have hsmul : A.1.trace • A.1 = 0 := by
    have : -(1 : Matrix (Fin 2) (Fin 2) F) - A.1.trace • A.1 + 1 = -(A.1.trace • A.1) := by abel
    rw [this, neg_eq_zero] at hch; exact hch
  have hmul := congrArg (· * (A⁻¹).1) hsmul
  rw [Matrix.zero_mul, Matrix.smul_mul, Units.mul_inv] at hmul
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 0) hmul
  simpa using h00

private lemma exists_slTwo_normalizer_of_q8 (hq4 : 4 ∣ Fintype.card F + 1)
    {A B : slTwoSubgroup F}
    (hA2 : A.1.1 * A.1.1 = -(1 : Matrix (Fin 2) (Fin 2) F))
    (hB2 : B.1.1 * B.1.1 = -(1 : Matrix (Fin 2) (Fin 2) F))
    (hBA : B.1.1 * A.1.1 = -(A.1.1 * B.1.1)) :
    ∃ W : slTwoSubgroup F, W * A * W⁻¹ = B ∧ W * B * W⁻¹ = A * B := by
  have h2ne := two_cast_ne_zero_of_four_dvd_succ F hq4
  let a := A.1.1
  let b := B.1.1
  change a * a = -(1 : Matrix (Fin 2) (Fin 2) F) at hA2
  change b * b = -(1 : Matrix (Fin 2) (Fin 2) F) at hB2
  change b * a = -(a * b) at hBA
  have hdetA : a.det = 1 := congrArg Units.val A.2
  have hdetB : b.det = 1 := congrArg Units.val B.2
  have hdetAB : (a * b).det = 1 := by rw [Matrix.det_mul, hdetA, hdetB, mul_one]
  have hAB2 : (a * b) * (a * b) = -(1 : Matrix (Fin 2) (Fin 2) F) := by
    calc (a * b) * (a * b) = a * (b * a) * b := by simp [Matrix.mul_assoc]
      _ = a * (-(a * b)) * b := by rw [hBA]
      _ = -((a * a) * (b * b)) := by simp [Matrix.mul_assoc]
      _ = -((-1) * (-1)) := by rw [hA2, hB2]
      _ = -1 := by simp
  have htrA : a.trace = 0 := trace_eq_zero_of_sq_neg_one_det_one F hA2 hdetA
  have htrB : b.trace = 0 := trace_eq_zero_of_sq_neg_one_det_one F hB2 hdetB
  have htrAB : (a * b).trace = 0 :=
    trace_eq_zero_of_sq_neg_one_det_one F (A := A.1 * B.1) hAB2 hdetAB
  let S : Matrix (Fin 2) (Fin 2) F := 1 + a + b + a * b
  let Wmat : Matrix (Fin 2) (Fin 2) F := (2 : F)⁻¹ • S
  have hb_ab : b * (a * b) = a := by
    calc b * (a * b) = (b * a) * b := (Matrix.mul_assoc _ _ _).symm
      _ = (-(a * b)) * b := by rw [hBA]
      _ = -(a * (b * b)) := by simp [Matrix.mul_assoc]
      _ = -(a * (-1)) := by rw [hB2]
      _ = a := by simp
  have hab_a : (a * b) * a = b := by
    calc (a * b) * a = a * (b * a) := Matrix.mul_assoc _ _ _
      _ = a * (-(a * b)) := by rw [hBA]
      _ = -((a * a) * b) := by simp [Matrix.mul_assoc]
      _ = -((-1) * b) := by rw [hA2]
      _ = b := by simp
  have hab_b : (a * b) * b = -a := by
    rw [Matrix.mul_assoc, hB2, Matrix.mul_neg, Matrix.mul_one]
  have ha_ab : a * (a * b) = -b := by
    rw [← Matrix.mul_assoc, hA2, Matrix.neg_mul, Matrix.one_mul]
  have hS_sq : S * S = (2 : F) • S - (4 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    dsimp only [S]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      hA2, hB2, hBA, ha_ab, hb_ab, hab_a, hab_b, hAB2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hW_sq : Wmat * Wmat = Wmat - 1 := by
    dsimp only [Wmat]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hS_sq, smul_sub, smul_smul, smul_smul]
    have hc1 : (2 : F)⁻¹ * (2 : F)⁻¹ * 2 = (2 : F)⁻¹ := by field_simp [h2ne]
    have hc2 : (2 : F)⁻¹ * (2 : F)⁻¹ * 4 = 1 := by field_simp [h2ne]; ring
    rw [hc1, hc2, one_smul]
  have hW_mul_inv : Wmat * (1 - Wmat) = 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hW_sq]; abel
  have hinv_mul_W : (1 - Wmat) * Wmat = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hW_sq]; abel
  let Wgl : Matrix.GeneralLinearGroup (Fin 2) F := ⟨Wmat, 1 - Wmat, hW_mul_inv, hinv_mul_W⟩
  have htrW : Wmat.trace = 1 := by
    dsimp only [Wmat, S]
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, htrA, htrB, htrAB,
      add_zero, add_zero, add_zero, smul_eq_mul, inv_mul_cancel₀ h2ne]
  have hdetW : Wmat.det = 1 := by
    have hch := matrix_fin_two_cayley_hamilton F Wmat
    rw [hW_sq, htrW, one_smul] at hch
    have h1 : (Wmat.det - 1) • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
      rw [sub_smul, one_smul]
      have : Wmat - 1 - Wmat + Wmat.det • (1 : Matrix (Fin 2) (Fin 2) F) =
          Wmat.det • (1 : Matrix (Fin 2) (Fin 2) F) - 1 := by abel
      rwa [this] at hch
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 0) h1
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    exact sub_eq_zero.mp h00
  let W : slTwoSubgroup F := ⟨Wgl, Units.ext hdetW⟩
  have hSA : S * a = b * S := by
    dsimp only [S]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      hA2, hB2, hBA, hb_ab, hab_a]
    abel
  have hSB : S * b = (a * b) * S := by
    dsimp only [S]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      hB2, hab_a, hab_b, hAB2]
    abel
  refine ⟨W, ?_, ?_⟩
  · apply mul_right_cancel (b := W)
    rw [mul_assoc, inv_mul_cancel, mul_one]
    apply Subtype.ext; apply Units.ext
    change Wmat * a = b * Wmat
    dsimp only [Wmat]; rw [Matrix.smul_mul, Matrix.mul_smul, hSA]
  · apply mul_right_cancel (b := W)
    rw [mul_assoc, inv_mul_cancel, mul_one]
    apply Subtype.ext; apply Units.ext
    change Wmat * b = (a * b) * Wmat
    dsimp only [Wmat]; rw [Matrix.smul_mul, Matrix.mul_smul, hSB]

private lemma H1IsoOfIsTrivial_map_apply {G H : Type} [Group G] [Group H] (φ : H →* G)
    (x : groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) 1) (h : H) :
    (groupCohomology.H1IsoOfIsTrivial (Rep.trivial (ZMod 2) H (ZMod 2))).hom
        (groupCohomology.map φ (𝟙 (Rep.trivial (ZMod 2) H (ZMod 2))) 1 x)
        (Additive.ofMul h) =
      (groupCohomology.H1IsoOfIsTrivial (Rep.trivial (ZMod 2) G (ZMod 2))).hom x
        (Additive.ofMul (φ h)) := by
  induction x using groupCohomology.H1_induction_on with | h f =>
  let fTriv : Rep.res φ (Rep.trivial (ZMod 2) G (ZMod 2)) ⟶ Rep.trivial (ZMod 2) H (ZMod 2) :=
    𝟙 (Rep.trivial (ZMod 2) H (ZMod 2))
  have hstep := groupCohomology.H1π_comp_map_apply φ fTriv f
  change (groupCohomology.H1IsoOfIsTrivial (Rep.trivial (ZMod 2) H (ZMod 2))).hom
      (groupCohomology.map φ fTriv 1
        (groupCohomology.H1π (Rep.trivial (ZMod 2) G (ZMod 2)) f))
      (Additive.ofMul h) = _
  rw [hstep, groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply,
    groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply]
  rfl

private lemma quat_periodicity_pow_bijective {Q : Type} [Group Q] (P : QuatPresentation Q)
    (z : groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) 4) (hz : z ≠ 0) (n t : ℕ) :
    Function.Bijective (fun x : groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) n ↦
      ((DirectSum.of (fun k ↦ (groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) k : Type)) n x) *
        (DirectSum.of (fun k ↦ (groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) k : Type))
          4 z) ^ t) (n + 4 * t)) := by
  let M := fun k ↦ (groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) k : Type)
  have hhom : ∀ (k : ℕ) (x : M n),
      DirectSum.of M (n + 4 * k) ((DirectSum.of M n x * (DirectSum.of M 4 z) ^ k) (n + 4 * k)) =
        DirectSum.of M n x * (DirectSum.of M 4 z) ^ k := fun k x ↦ by
    induction k with
    | zero => simp [DirectSum.of_eq_same]
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ← ih, DirectSum.of_mul_of]
      have hd : n + 4 * k + 4 = n + 4 * (k + 1) := by omega
      have hcast : ∀ {a b : ℕ} (_h : a = b) (u : M a),
          DirectSum.of M b ((DirectSum.of M a u) b) = DirectSum.of M a u := by
        rintro _ _ rfl u; exact congrArg (DirectSum.of M _) (DirectSum.of_eq_same _ u)
      exact hcast hd _
  induction t with
  | zero =>
    have hid : (fun x : M n ↦
        (DirectSum.of M n x * (DirectSum.of M 4 z) ^ 0) (n + 4 * 0)) = id := by
      funext x; simp [DirectSum.of_eq_same]
    rw [hid]; exact Function.bijective_id
  | succ t ih =>
    have hcomp : (fun x : M n ↦ (DirectSum.of M n x * (DirectSum.of M 4 z) ^ (t + 1))
          (n + 4 * (t + 1))) =
        (fun y : M (n + 4 * t) ↦
          groupCohomology.trivialCup (ZMod 2) Q (n + 4 * t) 4 (n + 4 * (t + 1)) (by omega) y z) ∘
        (fun x : M n ↦ (DirectSum.of M n x * (DirectSum.of M 4 z) ^ t) (n + 4 * t)) := by
      funext x
      rw [Function.comp_apply, pow_succ, ← mul_assoc]
      conv_lhs => rw [← hhom t x, DirectSum.of_mul_of]
      have hd : n + 4 * t + 4 = n + 4 * (t + 1) := by omega
      have hcup : ∀ {d : ℕ} (hd' : n + 4 * t + 4 = d) (u : M (n + 4 * t)),
          (DirectSum.of M (n + 4 * t + 4)
            (groupCohomology.trivialCup (ZMod 2) Q (n + 4 * t) 4 (n + 4 * t + 4) rfl u z)) d =
          groupCohomology.trivialCup (ZMod 2) Q (n + 4 * t) 4 d hd' u z := by
        rintro _ rfl u; exact DirectSum.of_eq_same _ _
      exact hcup hd _
    rw [hcomp]
    have hstep : Function.Bijective (fun y : M (n + 4 * t) ↦
        groupCohomology.trivialCup (ZMod 2) Q (n + 4 * t) 4 (n + 4 * (t + 1)) (by omega) y z) := by
      have hd : n + 4 * (t + 1) = n + 4 * t + 4 := by omega
      have hcast : ∀ {d : ℕ} (h : n + 4 * t + 4 = d),
          Function.Bijective (fun y : M (n + 4 * t) ↦
            groupCohomology.trivialCup (ZMod 2) Q (n + 4 * t) 4 d h y z) := by
        rintro _ rfl
        exact P.trivialCup_quat_periodicity_bijective z hz (n + 4 * t)
      exact hcast hd.symm
    exact hstep.comp ih

private lemma q8_H1_eq_zero_of_slTwo_res (hq4 : 4 ∣ Fintype.card F + 1) (k : Fin 2)
    (y : groupCohomology (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2)) 1)
    (conjQ8 : dyadicThreeQ8 F hq4 k →* dyadicThreeQ8 F hq4 k)
    (hconj_a : conjQ8 (dyadicThreeQ8Pres F hq4 k).a = (dyadicThreeQ8Pres F hq4 k).j)
    (hconj_j : conjQ8 (dyadicThreeQ8Pres F hq4 k).j =
      (dyadicThreeQ8Pres F hq4 k).a * (dyadicThreeQ8Pres F hq4 k).j)
    (hinv : groupCohomology.map conjQ8
      (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) 1 y = y) :
    y = 0 := by
  let P8 := dyadicThreeQ8Pres F hq4 k
  let φ : Additive (dyadicThreeQ8 F hq4 k) →+ ZMod 2 :=
    (groupCohomology.H1IsoOfIsTrivial
      (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))).hom y
  have hφ_conj : ∀ g : dyadicThreeQ8 F hq4 k,
      φ (Additive.ofMul (conjQ8 g)) = φ (Additive.ofMul g) := fun g ↦ by
    have h := congrArg (fun z ↦ (groupCohomology.H1IsoOfIsTrivial
      (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))).hom z (Additive.ofMul g)) hinv
    rw [H1IsoOfIsTrivial_map_apply] at h
    exact h
  have hφ_a_eq_j : φ (Additive.ofMul P8.j) = φ (Additive.ofMul P8.a) := by
    rw [← hconj_a]; exact hφ_conj P8.a
  have hφ_j_eq_aj :
      φ (Additive.ofMul P8.a) + φ (Additive.ofMul P8.j) = φ (Additive.ofMul P8.j) := by
    have h := hφ_conj P8.j
    rw [hconj_j, ofMul_mul, map_add] at h
    exact h
  have hφ_a : φ (Additive.ofMul P8.a) = 0 := by
    have h := congrArg (· + φ (Additive.ofMul P8.j)) hφ_j_eq_aj
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h
    exact h
  have hφ_j : φ (Additive.ofMul P8.j) = 0 := hφ_a_eq_j.trans hφ_a
  have hφ_pow : ∀ s : ℕ, φ (Additive.ofMul (P8.a ^ s)) = 0 := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ofMul_mul, map_add, ih, hφ_a, add_zero]
  have hφ_zero : φ = 0 := by
    apply AddMonoidHom.ext; intro x
    rcases P8.hgen (Additive.toMul x) with ⟨s, hs | hs⟩
    · rw [← ofMul_toMul x, hs]; exact hφ_pow s.val
    · rw [← ofMul_toMul x, hs, ofMul_mul, map_add, hφ_pow s.val, hφ_j, add_zero]; rfl
  exact ((ModuleCat.mono_iff_injective (groupCohomology.H1IsoOfIsTrivial
    (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))).hom).mp inferInstance)
    (hφ_zero.trans (map_zero _).symm)

private lemma exists_q8_normalizer_hom (hq4 : 4 ∣ Fintype.card F + 1) (k : Fin 2) :
    let ιQ : dyadicThreeQuat F hq4 →* slTwoSubgroup F :=
      { toFun := fun g ↦ ⟨g.1, dyadicThreeQuat_le_slTwo F hq4 g.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    ∃ (W : slTwoSubgroup F) (conjQ8 : dyadicThreeQ8 F hq4 k →* dyadicThreeQ8 F hq4 k),
      (∀ g : dyadicThreeQ8 F hq4 k,
        (ιQ.comp (dyadicThreeQ8 F hq4 k).subtype) (conjQ8 g) =
          W⁻¹ * (ιQ.comp (dyadicThreeQ8 F hq4 k).subtype) g * W) ∧
      conjQ8 (dyadicThreeQ8Pres F hq4 k).a = (dyadicThreeQ8Pres F hq4 k).j ∧
      conjQ8 (dyadicThreeQ8Pres F hq4 k).j =
        (dyadicThreeQ8Pres F hq4 k).a * (dyadicThreeQ8Pres F hq4 k).j := by
  intro ιQ
  let P8 := dyadicThreeQ8Pres F hq4 k
  let ι8 : dyadicThreeQ8 F hq4 k →* slTwoSubgroup F := ιQ.comp (dyadicThreeQ8 F hq4 k).subtype
  have hA2 : (ι8 P8.a).1.1 * (ι8 P8.a).1.1 = -(1 : Matrix (Fin 2) (Fin 2) F) := by
    have hval := congrArg Units.val (dyadicThreeQ8Pres_a_sq_val F hq4 k)
    simpa [sq, ι8, ιQ] using hval
  have hB2 : (ι8 P8.j).1.1 * (ι8 P8.j).1.1 = -(1 : Matrix (Fin 2) (Fin 2) F) := by
    have h1 : P8.j ^ 2 = P8.a ^ 2 := P8.hj_sq.trans (by rw [dyadicThreeQ8Pres_m])
    have h2 := congrArg (fun g : dyadicThreeQ8 F hq4 k ↦ (ι8 g).1.1) h1
    rw [map_pow, map_pow, sq, sq] at h2
    exact h2.trans hA2
  have hBA : (ι8 P8.j).1.1 * (ι8 P8.a).1.1 = -((ι8 P8.a).1.1 * (ι8 P8.j).1.1) := by
    have h1 : P8.j * P8.a = P8.a⁻¹ * P8.j := by
      have h := congrArg (· * P8.j) P8.hja; simpa [mul_assoc] using h
    have ha_inv : (ι8 P8.a⁻¹).1.1 = -(ι8 P8.a).1.1 := by
      have hmul : (-(ι8 P8.a).1.1) * (ι8 P8.a).1.1 = 1 := by
        rw [Matrix.neg_mul, hA2, neg_neg]
      have h2 := congrArg (· * (ι8 P8.a⁻¹).1.1) hmul
      have h1a : (ι8 P8.a).1.1 * (ι8 P8.a⁻¹).1.1 = 1 := by
        have hm : ι8 P8.a * ι8 P8.a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        exact congrArg (fun u : slTwoSubgroup F ↦ u.1.1) hm
      rw [Matrix.one_mul, Matrix.mul_assoc, h1a, Matrix.mul_one] at h2
      exact h2.symm
    have hval := congrArg (fun g : dyadicThreeQ8 F hq4 k ↦ (ι8 g).1.1) h1
    rw [map_mul, map_mul] at hval
    change (ι8 P8.j).1.1 * (ι8 P8.a).1.1 = (ι8 P8.a⁻¹).1.1 * (ι8 P8.j).1.1 at hval
    rw [hval, ha_inv, Matrix.neg_mul]
  obtain ⟨W₀, hWA, hWB⟩ := exists_slTwo_normalizer_of_q8 F hq4 hA2 hB2 hBA
  let W := W₀⁻¹
  have hW_mem : ∀ g : dyadicThreeQ8 F hq4 k,
      ∃ h : dyadicThreeQ8 F hq4 k, ι8 h = W⁻¹ * ι8 g * W := fun g ↦ by
    have hA_eq : W⁻¹ * ι8 P8.a * W = ι8 P8.j := by dsimp only [W]; rw [inv_inv]; exact hWA
    have hB_eq : W⁻¹ * ι8 P8.j * W = ι8 (P8.a * P8.j) := by
      dsimp only [W]; rw [inv_inv, map_mul]; exact hWB
    have hpow : ∀ s : ℕ, ∃ h : dyadicThreeQ8 F hq4 k, ι8 h = W⁻¹ * ι8 (P8.a ^ s) * W := fun s ↦ by
      refine ⟨P8.j ^ s, ?_⟩
      induction s with
      | zero => simp
      | succ s ih => rw [pow_succ, pow_succ, map_mul, map_mul, ih, ← hA_eq]; group
    rcases P8.hgen g with ⟨s, rfl | rfl⟩
    · exact hpow s.val
    · rcases hpow s.val with ⟨h₁, hh₁⟩
      refine ⟨h₁ * (P8.a * P8.j), ?_⟩
      rw [map_mul, hh₁, ← hB_eq, map_mul]; group
  have hι8_inj : Function.Injective ι8 := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun u : slTwoSubgroup F ↦ u.1) hxy))
  let conjFun : dyadicThreeQ8 F hq4 k → dyadicThreeQ8 F hq4 k :=
    fun g ↦ Classical.choose (hW_mem g)
  have hconj_spec : ∀ g : dyadicThreeQ8 F hq4 k, ι8 (conjFun g) = W⁻¹ * ι8 g * W :=
    fun g ↦ Classical.choose_spec (hW_mem g)
  let conjQ8 : dyadicThreeQ8 F hq4 k →* dyadicThreeQ8 F hq4 k :=
    { toFun := conjFun
      map_one' := hι8_inj (by rw [hconj_spec, map_one, mul_one, inv_mul_cancel])
      map_mul' := fun a b ↦ hι8_inj (by
        rw [hconj_spec, map_mul, map_mul, hconj_spec, hconj_spec]; group) }
  refine ⟨W, conjQ8, hconj_spec, ?_, ?_⟩
  · apply hι8_inj
    change ι8 (conjFun P8.a) = ι8 P8.j
    rw [hconj_spec]; dsimp only [W]; rw [inv_inv]; exact hWA
  · apply hι8_inj
    change ι8 (conjFun P8.j) = ι8 (P8.a * P8.j)
    rw [hconj_spec, map_mul]; dsimp only [W]; rw [inv_inv]; exact hWB

private lemma quat_H1_eq_zero_of_both_q8_zero (hq4 : 4 ∣ Fintype.card F + 1)
    (u : groupCohomology (Rep.trivial (ZMod 2) (dyadicThreeQuat F hq4) (ZMod 2)) 1)
    (h0 : groupCohomology.map (dyadicThreeQ8 F hq4 0).subtype
      (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 0) (ZMod 2))) 1 u = 0)
    (h1 : groupCohomology.map (dyadicThreeQ8 F hq4 1).subtype
      (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 1) (ZMod 2))) 1 u = 0) :
    u = 0 := by
  let P := dyadicThreeQuatPres F hq4
  let φ : Additive (dyadicThreeQuat F hq4) →+ ZMod 2 :=
    (groupCohomology.H1IsoOfIsTrivial
      (Rep.trivial (ZMod 2) (dyadicThreeQuat F hq4) (ZMod 2))).hom u
  have hφ_j : φ (Additive.ofMul P.j) = 0 := by
    have hj_mem : P.j ∈ dyadicThreeQ8 F hq4 0 := mem_dyadicThreeQ8_zero_j F hq4
    have h := congrArg (fun z ↦ (groupCohomology.H1IsoOfIsTrivial
      (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 0) (ZMod 2))).hom z
      (Additive.ofMul ⟨P.j, hj_mem⟩)) h0
    rw [H1IsoOfIsTrivial_map_apply, map_zero] at h
    exact h
  have hφ_aj : φ (Additive.ofMul (P.a * P.j)) = 0 := by
    have haj_mem : P.a * P.j ∈ dyadicThreeQ8 F hq4 1 := mem_dyadicThreeQ8_one_aj F hq4
    have h := congrArg (fun z ↦ (groupCohomology.H1IsoOfIsTrivial
      (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 1) (ZMod 2))).hom z
      (Additive.ofMul ⟨P.a * P.j, haj_mem⟩)) h1
    rw [H1IsoOfIsTrivial_map_apply, map_zero] at h
    exact h
  have hφ_a : φ (Additive.ofMul P.a) = 0 := by
    rw [ofMul_mul, map_add, hφ_j, add_zero] at hφ_aj
    exact hφ_aj
  have hφ_pow : ∀ s : ℕ, φ (Additive.ofMul (P.a ^ s)) = 0 := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ofMul_mul, map_add, ih, hφ_a, add_zero]
  have hφ_zero : φ = 0 := by
    apply AddMonoidHom.ext; intro x
    rcases P.hgen (Additive.toMul x) with ⟨s, hs | hs⟩
    · rw [← ofMul_toMul x, hs]; exact hφ_pow s.val
    · rw [← ofMul_toMul x, hs, ofMul_mul, map_add, hφ_pow s.val, hφ_j, add_zero]; rfl
  exact ((ModuleCat.mono_iff_injective (groupCohomology.H1IsoOfIsTrivial
    (Rep.trivial (ZMod 2) (dyadicThreeQuat F hq4) (ZMod 2))).hom).mp inferInstance)
    (hφ_zero.trans (map_zero _).symm)

private lemma slTwo_res_quat_injective (hq4 : 4 ∣ Fintype.card F + 1) (n : ℕ) :
    let ιQ : dyadicThreeQuat F hq4 →* slTwoSubgroup F :=
      { toFun := fun g ↦ ⟨g.1, dyadicThreeQuat_le_slTwo F hq4 g.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    Function.Injective (groupCohomology.map
      (A := Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) ιQ
      (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQuat F hq4) (ZMod 2))) n) := by
  intro ιQ
  let Q := dyadicThreeQuat F hq4
  let eQ : Q ≃* dyadicThreeQuatInSL2 F hq4 :=
    { toFun := fun g ↦ ⟨ιQ g, g.2⟩
      invFun := fun g ↦ ⟨g.1.1, g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have _hfac : ιQ = (dyadicThreeQuatInSL2 F hq4).subtype.comp eQ.toMonoidHom := rfl
  have heq : groupCohomology.map (A := Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) ιQ
        (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) n =
      groupCohomology.map (A := Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2))
        (dyadicThreeQuatInSL2 F hq4).subtype
        (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQuatInSL2 F hq4) (ZMod 2))) n ≫
      groupCohomology.map (A := Rep.trivial (ZMod 2) (dyadicThreeQuatInSL2 F hq4) (ZMod 2))
        eQ.toMonoidHom (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) n :=
    (groupCohomology_map_comp_triv eQ.toMonoidHom (dyadicThreeQuatInSL2 F hq4).subtype n).symm
  have hid : groupCohomology.map (A := Rep.trivial (ZMod 2) (dyadicThreeQuatInSL2 F hq4) (ZMod 2))
        eQ.toMonoidHom (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) n ≫
      groupCohomology.map (A := Rep.trivial (ZMod 2) Q (ZMod 2))
        eQ.symm.toMonoidHom (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQuatInSL2 F hq4) (ZMod 2))) n =
      𝟙 _ := by
    rw [groupCohomology_map_comp_triv]
    exact (groupCohomology.map_congr (MonoidHom.ext fun g ↦ eQ.apply_symm_apply g) rfl n).trans
      (groupCohomology.map_id n)
  intro a b hab
  apply dyadicThreeQuatInSL2_res_injective F hq4 n
  have h1 : groupCohomology.map eQ.toMonoidHom (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) n
      (groupCohomology.map (dyadicThreeQuatInSL2 F hq4).subtype
        (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQuatInSL2 F hq4) (ZMod 2))) n a) =
      groupCohomology.map eQ.toMonoidHom (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) n
      (groupCohomology.map (dyadicThreeQuatInSL2 F hq4).subtype
        (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQuatInSL2 F hq4) (ZMod 2))) n b) :=
    (ConcreteCategory.congr_hom heq a).symm.trans (hab.trans (ConcreteCategory.congr_hom heq b))
  have h2 := congrArg (groupCohomology.map eQ.symm.toMonoidHom
    (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQuatInSL2 F hq4) (ZMod 2))) n) h1
  exact (ConcreteCategory.congr_hom hid _).symm.trans
    (h2.trans (ConcreteCategory.congr_hom hid _))

private lemma q8_H2_zero_of_conj_inv (hq4 : 4 ∣ Fintype.card F + 1) (k : Fin 2)
    (v : groupCohomology (Rep.trivial (ZMod 2) (dyadicThreeQuat F hq4) (ZMod 2)) 1)
    (conjQ8 : dyadicThreeQ8 F hq4 k →* dyadicThreeQ8 F hq4 k)
    (hca : conjQ8 (dyadicThreeQ8Pres F hq4 k).a = (dyadicThreeQ8Pres F hq4 k).j)
    (hcj : conjQ8 (dyadicThreeQ8Pres F hq4 k).j =
      (dyadicThreeQ8Pres F hq4 k).a * (dyadicThreeQ8Pres F hq4 k).j)
    (h2 : groupCohomology.map conjQ8
        (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) 2
        (groupCohomology.map (dyadicThreeQ8 F hq4 k).subtype
          (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) 2
          ((dyadicThreeQuatPres F hq4).quatSqEquiv v)) =
      groupCohomology.map (dyadicThreeQ8 F hq4 k).subtype
        (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) 2
        ((dyadicThreeQuatPres F hq4).quatSqEquiv v)) :
    groupCohomology.map (dyadicThreeQ8 F hq4 k).subtype
      (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) 1 v = 0 := by
  let P := dyadicThreeQuatPres F hq4
  let P8 := dyadicThreeQ8Pres F hq4 k
  let Q8 := dyadicThreeQ8 F hq4 k
  let v8 := groupCohomology.map Q8.subtype (𝟙 (Rep.trivial (ZMod 2) Q8 (ZMod 2))) 1 v
  apply q8_H1_eq_zero_of_slTwo_res F hq4 k v8 conjQ8 hca hcj
  apply P8.quatSqEquiv.injective
  rw [P8.quatSqEquiv_apply, P8.quatSqEquiv_apply]
  have hm1 := groupCohomology.map_trivialCup (k := ZMod 2) Q8.subtype 1 1 2 rfl v v
  have hm2 := groupCohomology.map_trivialCup (k := ZMod 2) conjQ8 1 1 2 rfl v8 v8
  rw [P.quatSqEquiv_apply, hm1, hm2] at h2
  exact h2

private lemma slTwo_cohomology_vanishing_aux (hq4 : 4 ∣ Fintype.card F + 1) (r t : ℕ)
    (hmod : r = 1 ∨ r = 2)
    (x : groupCohomology (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) (r + 4 * t)) :
    x = 0 := by
  let Q := dyadicThreeQuat F hq4
  let P := dyadicThreeQuatPres F hq4
  let MQ := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) m : Type)
  let ιQ : Q →* slTwoSubgroup F :=
    { toFun := fun g ↦ ⟨g.1, dyadicThreeQuat_le_slTwo F hq4 g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let zSL : groupCohomology (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) 4 :=
    groupCohomology.map (slTwoSubgroup F).subtype
      (𝟙 (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2))) 4 (dyadicThreeRawC F hq4 2 2)
  let zQ : groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) 4 :=
    groupCohomology.map ιQ (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) 4 zSL
  have hzQ_eq : zQ = groupCohomology.map Q.subtype (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) 4
      (dyadicThreeRawC F hq4 2 2) :=
    ConcreteCategory.congr_hom (groupCohomology_map_comp_triv ιQ (slTwoSubgroup F).subtype 4) _
  have hzQ_ne : zQ ≠ 0 := by rw [hzQ_eq]; exact dyadicThreeRawC_res_quat_two_ne_zero F hq4
  have hQ8_z_ne : ∀ k : Fin 2,
      groupCohomology.map (dyadicThreeQ8 F hq4 k).subtype
        (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) 4 zQ ≠ 0 := fun k ↦ by
    rw [hzQ_eq]
    have _hcomp := ConcreteCategory.congr_hom
      (groupCohomology_map_comp_triv (dyadicThreeQ8 F hq4 k).subtype Q.subtype 4)
      (dyadicThreeRawC F hq4 2 2)
    change groupCohomology.map (dyadicThreeQ8 F hq4 k).subtype
        (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) 4
        (groupCohomology.map Q.subtype (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) 4
          (dyadicThreeRawC F hq4 2 2)) ≠ 0
    rw [← ConcreteCategory.comp_apply, groupCohomology_map_comp_triv]
    exact dyadicThreeRawC_res_q8_ne_zero F hq4 k
  apply slTwo_res_quat_injective F hq4 (r + 4 * t)
  rw [map_zero]
  let u : MQ (r + 4 * t) :=
    groupCohomology.map ιQ (𝟙 (Rep.trivial (ZMod 2) Q (ZMod 2))) (r + 4 * t) x
  obtain ⟨u_r, hu_r⟩ := (quat_periodicity_pow_bijective P zQ hzQ_ne r t).2 u
  suffices hur0 : u_r = 0 by
    change u = 0
    rw [← hu_r, hur0]
    dsimp only
    rw [map_zero, zero_mul, DirectSum.zero_apply]
  have hQ8_ur_inv : ∀ (k : Fin 2)
      (conjQ8 : dyadicThreeQ8 F hq4 k →* dyadicThreeQ8 F hq4 k) (W : slTwoSubgroup F),
      (∀ g : dyadicThreeQ8 F hq4 k,
        (ιQ.comp (dyadicThreeQ8 F hq4 k).subtype) (conjQ8 g) =
          W⁻¹ * (ιQ.comp (dyadicThreeQ8 F hq4 k).subtype) g * W) →
      groupCohomology.map conjQ8 (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) r
        (groupCohomology.map (dyadicThreeQ8 F hq4 k).subtype
          (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) r u_r) =
        groupCohomology.map (dyadicThreeQ8 F hq4 k).subtype
          (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) r u_r := by
    intro k conjQ8 W hconj
    let Q8 := dyadicThreeQ8 F hq4 k
    let P8 := dyadicThreeQ8Pres F hq4 k
    let M8 := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Q8 (ZMod 2)) m : Type)
    let z8 : M8 4 :=
      groupCohomology.map Q8.subtype (𝟙 (Rep.trivial (ZMod 2) Q8 (ZMod 2))) 4 zQ
    have hz8_ne : z8 ≠ 0 := hQ8_z_ne k
    have hconj_ring : ∀ a : groupCohomology.CohomologyRing (ZMod 2) (slTwoSubgroup F),
        groupCohomology.cohomologyRingMap (k := ZMod 2) conjQ8
          (groupCohomology.cohomologyRingMap (k := ZMod 2) (ιQ.comp Q8.subtype) a) =
        groupCohomology.cohomologyRingMap (k := ZMod 2) (ιQ.comp Q8.subtype) a := fun a ↦ by
      rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
      exact congrArg (fun φ ↦ φ a)
        (cohomologyRingMap_eq_of_conj (k := ZMod 2) (f₁ := ιQ.comp Q8.subtype)
          (f₂ := (ιQ.comp Q8.subtype).comp conjQ8) W hconj)
    have hz8_inv : groupCohomology.cohomologyRingMap (k := ZMod 2) conjQ8
        (DirectSum.of M8 4 z8) = DirectSum.of M8 4 z8 := by
      have hz_of : DirectSum.of M8 4 z8 =
          groupCohomology.cohomologyRingMap (k := ZMod 2) (ιQ.comp Q8.subtype)
            (DirectSum.of (fun m ↦ (groupCohomology
              (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) m : Type)) 4 zSL) := by
        rw [groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
          groupCohomology.cohomologyRingMap_of, groupCohomology.cohomologyRingMap_of]
      rw [hz_of, hconj_ring]
    have hu_inv : groupCohomology.cohomologyRingMap (k := ZMod 2) conjQ8
        (groupCohomology.cohomologyRingMap (k := ZMod 2) Q8.subtype
          (DirectSum.of MQ (r + 4 * t) u)) =
        groupCohomology.cohomologyRingMap (k := ZMod 2) Q8.subtype
          (DirectSum.of MQ (r + 4 * t) u) := by
      have hu_of : groupCohomology.cohomologyRingMap (k := ZMod 2) Q8.subtype
            (DirectSum.of MQ (r + 4 * t) u) =
          groupCohomology.cohomologyRingMap (k := ZMod 2) (ιQ.comp Q8.subtype)
            (DirectSum.of (fun m ↦ (groupCohomology
              (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) m : Type)) (r + 4 * t) x) := by
        rw [groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
          groupCohomology.cohomologyRingMap_of, groupCohomology.cohomologyRingMap_of,
          groupCohomology.cohomologyRingMap_of]
      rw [hu_of, hconj_ring]
    have hprod_eq : DirectSum.of MQ (r + 4 * t) u =
        DirectSum.of MQ r u_r * (DirectSum.of MQ 4 zQ) ^ t := by
      have hhom_u : ∀ k' : ℕ,
          DirectSum.of MQ (r + 4 * k') ((DirectSum.of MQ r u_r * (DirectSum.of MQ 4 zQ) ^ k')
            (r + 4 * k')) = DirectSum.of MQ r u_r * (DirectSum.of MQ 4 zQ) ^ k' := fun k' ↦ by
        induction k' with
        | zero => simp
        | succ k' ih =>
          rw [pow_succ, ← mul_assoc, ← ih, DirectSum.of_mul_of]
          have hd : r + 4 * k' + 4 = r + 4 * (k' + 1) := by omega
          have hcast : ∀ {a b : ℕ} (_h : a = b) (v : MQ a),
              DirectSum.of MQ b ((DirectSum.of MQ a v) b) = DirectSum.of MQ a v := by
            rintro _ _ rfl v; exact congrArg (DirectSum.of MQ _) (DirectSum.of_eq_same _ v)
          exact hcast hd _
      rw [← hu_r, hhom_u t]
    have h8_eq := congrArg (fun R : groupCohomology.CohomologyRing (ZMod 2) Q8 ↦ R (r + 4 * t))
      hu_inv
    rw [hprod_eq, map_mul, map_pow, groupCohomology.cohomologyRingMap_of,
      groupCohomology.cohomologyRingMap_of, map_mul, map_pow,
      groupCohomology.cohomologyRingMap_of, hz8_inv] at h8_eq
    exact (quat_periodicity_pow_bijective P8 z8 hz8_ne r t).1 h8_eq
  rcases hmod with rfl | rfl
  · apply quat_H1_eq_zero_of_both_q8_zero F hq4 u_r
    · obtain ⟨W, conjQ8, hspec, hca, hcj⟩ := exists_q8_normalizer_hom F hq4 0
      exact q8_H1_eq_zero_of_slTwo_res F hq4 0 _ conjQ8 hca hcj (hQ8_ur_inv 0 conjQ8 W hspec)
    · obtain ⟨W, conjQ8, hspec, hca, hcj⟩ := exists_q8_normalizer_hom F hq4 1
      exact q8_H1_eq_zero_of_slTwo_res F hq4 1 _ conjQ8 hca hcj (hQ8_ur_inv 1 conjQ8 W hspec)
  · obtain ⟨v, hv⟩ := P.quatSqEquiv.surjective u_r
    rw [← hv]
    suffices hv0 : v = 0 by rw [hv0, map_zero]
    have hstepQ8 : ∀ k : Fin 2,
        groupCohomology.map (dyadicThreeQ8 F hq4 k).subtype
          (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQ8 F hq4 k) (ZMod 2))) 1 v = 0 := fun k ↦ by
      obtain ⟨W, conjQ8, hspec, hca, hcj⟩ := exists_q8_normalizer_hom F hq4 k
      have h2 := hQ8_ur_inv k conjQ8 W hspec
      rw [← hv] at h2
      exact q8_H2_zero_of_conj_inv F hq4 k v conjQ8 hca hcj h2
    exact quat_H1_eq_zero_of_both_q8_zero F hq4 v (hstepQ8 0) (hstepQ8 1)

/-- **Vanishing of `H^{4t+1}(SL_2(F); 𝔽₂)` and `H^{4t+2}(SL_2(F); 𝔽₂)`** when `4 ∣ |F| + 1`. -/
theorem slTwo_cohomology_vanishing (hq4 : 4 ∣ Fintype.card F + 1) (n : ℕ)
    (hmod : n % 4 = 1 ∨ n % 4 = 2)
    (x : groupCohomology (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) n) :
    x = 0 := by
  have hcast : ∀ {a b : ℕ} (h : a = b)
      (u : groupCohomology (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) b),
      (h ▸ u : groupCohomology (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) a) = 0 →
      u = 0 := by
    rintro _ _ rfl u hu; exact hu
  exact hcast (by omega : n % 4 + 4 * (n / 4) = n) x
    (slTwo_cohomology_vanishing_aux F hq4 (n % 4) (n / 4) hmod _)

/-- **Dimension Upper Bound for `SL_2(F)`**: `dim H^n(SL_2(F); 𝔽₂) ≤ 1` if `n % 4 ∈ {0, 3}`,
and `= 0` if `n % 4 ∈ {1, 2}`! -/
theorem finrank_slTwo_cohomology_le (hq4 : 4 ∣ Fintype.card F + 1) (n : ℕ) :
    Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) n : Type) ≤
      if n % 4 = 0 ∨ n % 4 = 3 then 1 else 0 := by
  have hfinQ : Module.Finite (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) (dyadicThreeQuat F hq4) (ZMod 2)) n : Type) :=
    finite_groupCohomology_zmod2 n
  by_cases hmod : n % 4 = 0 ∨ n % 4 = 3
  · rw [ite_eq_left hmod]
    let ιQ : dyadicThreeQuat F hq4 →* slTwoSubgroup F :=
      { toFun := fun g ↦ ⟨g.1, dyadicThreeQuat_le_slTwo F hq4 g.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    let fLin :
        (groupCohomology (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) n : Type) →ₗ[ZMod 2]
        (groupCohomology (Rep.trivial (ZMod 2) (dyadicThreeQuat F hq4) (ZMod 2)) n : Type) :=
      (groupCohomology.map ιQ
        (𝟙 (Rep.trivial (ZMod 2) (dyadicThreeQuat F hq4) (ZMod 2))) n).hom
    have hinj : Function.Injective fLin := slTwo_res_quat_injective F hq4 n
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [(dyadicThreeQuatPres F hq4).finrank_groupCohomology_quat n] at hle
    have hqrank_all : ∀ m : ℕ, m % 4 = 0 ∨ m % 4 = 3 → QuatPresentation.quatRank m = 1 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm_mod
        by_cases hm4 : m < 4
        · rcases hm_mod with h0 | h3
          · have hm0 : m = 0 := by omega
            subst hm0; rfl
          · have hm3 : m = 3 := by omega
            subst hm3; rfl
        · have heq : m = (m - 4) + 4 := by omega
          rw [heq, QuatPresentation.quatRank_add_four]
          refine ih (m - 4) (by omega) ?_
          rcases hm_mod with h0 | h3
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
    have hqrank : QuatPresentation.quatRank n = 1 := hqrank_all n hmod
    omega
  · rw [ite_eq_right hmod]
    have h12 : n % 4 = 1 ∨ n % 4 = 2 := by omega
    have hsub : Subsingleton
        (groupCohomology (Rep.trivial (ZMod 2) (slTwoSubgroup F) (ZMod 2)) n : Type) :=
      ⟨fun a b ↦ (slTwo_cohomology_vanishing F hq4 n h12 a).trans
        (slTwo_cohomology_vanishing F hq4 n h12 b).symm⟩
    rw [Module.finrank_zero_of_subsingleton]

end SLTwoVanishing

end PaperLib.Algebra.KTheory.QuillenFiniteField
