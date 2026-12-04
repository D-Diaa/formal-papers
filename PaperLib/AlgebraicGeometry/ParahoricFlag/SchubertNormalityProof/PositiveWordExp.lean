/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.PositiveKostantSubgroups
public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.CartanSign

import Mathlib.Data.Finsupp.Interval

/-!
# Positive Kostant Word Automorphisms and Positive Real Root Exponential Series

For a field `k : Type u`, an index type `B : Type` with `[DecidableEq B]`, and a generalized
Cartan matrix `A : Matrix B B ℤ` satisfying `hdiag`, `hoff`, `hsymm`, together with its
associated Coxeter matrix `M : CoxeterMatrix B`, this module constructs:

1. Word Weyl automorphisms `weylLieEquivWord A l` on `Matrix.ToLieAlgebra ℚ A` and
   `weylUEAEquivWord A l` on `SerreUEA A`, proving Hopf-compatibility (`comul`, `counit`,
   `antipode`), stability of `TauCeti.serreKostantForm A`, and root-degree action via
   `cartanRootRep hdiag hoff hsymm hM (M.toCoxeterSystem.wordProd l)`.
2. For any word `l : List B` and simple index `i : B` satisfying
   `¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i` (equivalently
   `0 < δ := cartanRootRep ... (wordProd l) (Finsupp.single i 1)`), the integral divided
   powers `wordEPow A hdiag hoff hsymm hM l i hnd n` in `posKostantDeg A (n • δNat)`.
3. The positive real root group-like series `wordExpX A k hdiag hoff hsymm hM l i hnd c`
   in `PosKostantGroupLike A k` whose `n • δNat` coefficient is
   `c ^ n ⊗ₜ[ℤ] wordEPow ... l i hnd n` and all other coefficients vanish.

## Main declarations

* `AlgebraicGeometry.Parahoric.weylLieEquivWord`,
  `AlgebraicGeometry.Parahoric.weylUEAEquivWord`: word Weyl automorphisms.
* `AlgebraicGeometry.Parahoric.wordEPow`: Weyl-conjugated integral divided powers of `e_i` for
  positive real roots.
* `AlgebraicGeometry.Parahoric.PosKostantGroupLike.wordExpX`: positive real root one-parameter
  series in `PosKostantGroupLike A k`.
-/

public section

open scoped DirectSum TensorProduct

namespace AlgebraicGeometry.Parahoric

open TauCeti TauCeti.UniversalEnvelopingAlgebra

universe u

section WordAutomorphisms

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

/-- Word Weyl Lie automorphism on `Matrix.ToLieAlgebra ℚ A` associated to `l : List B`,
sending `[i₁, ..., iᵣ]` to `serreWeylLieEquiv A i₁ ∘ ... ∘ serreWeylLieEquiv A iᵣ`. -/
@[expose] noncomputable def weylLieEquivWord :
    List B → Matrix.ToLieAlgebra ℚ A ≃ₗ⁅ℚ⁆ Matrix.ToLieAlgebra ℚ A
  | [] => LieEquiv.refl
  | j :: l => (weylLieEquivWord l).trans (serreWeylLieEquiv A j)

/-- Word Weyl algebra automorphism on `SerreUEA A` induced by `weylLieEquivWord A l`. -/
@[expose] noncomputable def weylUEAEquivWord (l : List B) : SerreUEA A ≃ₐ[ℚ] SerreUEA A :=
  TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ (weylLieEquivWord A l)

@[simp]
theorem weylLieEquivWord_nil :
    weylLieEquivWord A [] = LieEquiv.refl := rfl

@[simp]
theorem weylLieEquivWord_cons (j : B) (l : List B) :
    weylLieEquivWord A (j :: l) = (weylLieEquivWord A l).trans (serreWeylLieEquiv A j) := rfl

@[simp]
theorem weylUEAEquivWord_nil (u : SerreUEA A) :
    weylUEAEquivWord A [] u = u := by
  rw [weylUEAEquivWord, weylLieEquivWord_nil, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_refl]
  rfl

@[simp]
theorem weylUEAEquivWord_cons (j : B) (l : List B) (u : SerreUEA A) :
    weylUEAEquivWord A (j :: l) u = serreWeylUEAEquiv A j (weylUEAEquivWord A l u) := by
  rw [weylUEAEquivWord, weylLieEquivWord_cons,
    ← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_trans, serreWeylUEAEquiv_def]
  rfl

/-- `weylUEAEquivWord A l` preserves `TauCeti.serreKostantForm A`. -/
theorem weylUEAEquivWord_mem_serreKostantForm (l : List B) {u : SerreUEA A}
    (hu : u ∈ TauCeti.serreKostantForm A) :
    weylUEAEquivWord A l u ∈ TauCeti.serreKostantForm A := by
  induction l with
  | nil => simpa using hu
  | cons j l ih =>
    rw [weylUEAEquivWord_cons]
    exact serreWeylUEAEquiv_mem_serreKostantForm A j ih

/-- `weylUEAEquivWord A l` commutes with `Coalgebra.comul`. -/
theorem comul_weylUEAEquivWord (l : List B) (u : SerreUEA A) :
    Coalgebra.comul (R := ℚ) (weylUEAEquivWord A l u) =
      TensorProduct.map (weylUEAEquivWord A l).toLinearMap
        (weylUEAEquivWord A l).toLinearMap (Coalgebra.comul (R := ℚ) u) := by
  induction l generalizing u with
  | nil =>
    have hid : (weylUEAEquivWord A []).toLinearMap = LinearMap.id := by
      ext x; simp
    simp [hid]
  | cons j l ih =>
    have hcomp : (weylUEAEquivWord A (j :: l)).toLinearMap =
        (serreWeylUEAEquiv A j).toLinearMap.comp (weylUEAEquivWord A l).toLinearMap := by
      ext x; simp
    rw [weylUEAEquivWord_cons, comul_serreWeylUEAEquiv, ih, hcomp, TensorProduct.map_comp]
    rfl

/-- `weylUEAEquivWord A l` commutes with `Coalgebra.counit`. -/
theorem counit_weylUEAEquivWord (l : List B) (u : SerreUEA A) :
    Coalgebra.counit (R := ℚ) (weylUEAEquivWord A l u) = Coalgebra.counit (R := ℚ) u := by
  induction l with
  | nil => simp
  | cons j l ih => rw [weylUEAEquivWord_cons, counit_serreWeylUEAEquiv, ih]

/-- `weylUEAEquivWord A l` commutes with `HopfAlgebra.antipode`. -/
theorem antipode_weylUEAEquivWord (l : List B) (u : SerreUEA A) :
    weylUEAEquivWord A l (HopfAlgebra.antipode ℚ u) =
      HopfAlgebra.antipode ℚ (weylUEAEquivWord A l u) := by
  induction l with
  | nil => simp
  | cons j l ih => rw [weylUEAEquivWord_cons, weylUEAEquivWord_cons, ih, antipode_serreWeylUEAEquiv]

/-- `weylUEAEquivWord A l` maps `serreUEADeg A γ` into
`serreUEADeg A (cartanRootRep hdiag hoff hsymm hM (M.toCoxeterSystem.wordProd l) γ)`. -/
theorem weylUEAEquivWord_mem_serreUEADeg
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    {M : CoxeterMatrix B}
    (hM : ∀ j l, j ≠ l → M j l = match A j l * A l j with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    (l : List B) {γ : B →₀ ℤ} {u : SerreUEA A} (hu : u ∈ serreUEADeg A γ) :
    weylUEAEquivWord A l u ∈
      serreUEADeg A (cartanRootRep hdiag hoff hsymm hM (M.toCoxeterSystem.wordProd l) γ) := by
  induction l with
  | nil => simpa using hu
  | cons j l ih =>
    rw [weylUEAEquivWord_cons, CoxeterSystem.wordProd_cons, map_mul, mul_apply_eq_comp,
      cartanRootRep_simple, cartanRootReflEquiv_apply]
    exact serreWeylUEAEquiv_mem_serreUEADeg A hdiag j ih

end WordAutomorphisms

section PositiveRealRootSeries

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)
  (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
  (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
  {M : CoxeterMatrix B}
  (hM : ∀ j l, j ≠ l → M j l = match A j l * A l j with
    | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)

omit [DecidableEq B] in
private theorem natToIntRootDeg_nsmul (n : ℕ) (γ : B →₀ ℕ) :
    natToIntRootDeg (n • γ) = (n : ℤ) • natToIntRootDeg γ := by
  ext j; simp

omit [DecidableEq B] in
/-- Scalar multiplication `n ↦ n • δ` on `B →₀ ℕ` is injective whenever `δ ≠ 0`. -/
theorem wordRootNat_nsmul_inj {δ : B →₀ ℕ} (hδ : δ ≠ 0) :
    Function.Injective (fun n : ℕ ↦ n • δ) := by
  intro a b hab
  have hj₀ : ∃ j₀ : B, 0 < δ j₀ := by
    by_contra hnone; push Not at hnone
    exact hδ (Finsupp.ext fun j ↦ Nat.le_zero.mp (hnone j))
  obtain ⟨j₀, hj₀⟩ := hj₀
  have h := congrArg (fun f : B →₀ ℕ ↦ f j₀) hab
  simp only [Finsupp.smul_apply, smul_eq_mul] at h
  exact Nat.mul_right_cancel hj₀ h

private theorem weylLieEquivWord_serreE_mem_serreNPlus
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j l, j ≠ l → A j l ≤ 0)
    (hsymm : ∀ j l, A j l = 0 ↔ A l j = 0)
    {M : CoxeterMatrix B}
    (hM : ∀ j l, j ≠ l → M j l = match A j l * A l j with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i) :
    weylLieEquivWord A l (serreE ℚ A i) ∈ serreNPlus A := by
  have hdeg : weylLieEquivWord A l (serreE ℚ A i) ∈
      serreLieDeg A (cartanRootRep hdiag hoff hsymm hM (M.toCoxeterSystem.wordProd l)
        (Finsupp.single i 1)) := by
    clear hnd
    induction l with
    | nil => simpa using serreE_mem_serreLieDeg A i
    | cons j l ih =>
      rw [weylLieEquivWord_cons, LieEquiv.trans_apply, CoxeterSystem.wordProd_cons, map_mul,
        mul_apply_eq_comp, cartanRootRep_simple, cartanRootReflEquiv_apply]
      exact serreWeylLieEquiv_mem_serreLieDeg A hdiag j ih
  have hpos : IsPositiveRootDeg
      (cartanRootRep hdiag hoff hsymm hM (M.toCoxeterSystem.wordProd l) (Finsupp.single i 1)) := by
    have h := (cartanRootRep_single_pos_iff hdiag hoff hsymm hM
      (M.toCoxeterSystem.wordProd l) i).mpr hnd
    exact ⟨h.ne', h.le⟩
  change weylLieEquivWord A l (serreE ℚ A i) ∈ (serreNPlus A).toSubmodule
  rw [serreNPlus_toSubmodule_eq_iSup]
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hpos hdeg)

/-- The positive `B →₀ ℕ` root vector `w(α_i)` attached to `(l, i)` when
`¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i`. -/
noncomputable def wordRootNat (l : List B) (i : B) : B →₀ ℕ :=
  (cartanRootRep hdiag hoff hsymm hM (M.toCoxeterSystem.wordProd l)
    (Finsupp.single i 1)).mapRange Int.toNat rfl

omit [DecidableEq B] in
/-- When `¬ cs.IsRightDescent (cs.wordProd l) i`, `wordRootNat` agrees with
`cartanRootRep ... (cs.wordProd l) (Finsupp.single i 1)` under `natToIntRootDeg`. -/
theorem natToIntRootDeg_wordRootNat {l : List B} {i : B}
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i) :
    natToIntRootDeg (wordRootNat A hdiag hoff hsymm hM l i) =
      cartanRootRep hdiag hoff hsymm hM (M.toCoxeterSystem.wordProd l) (Finsupp.single i 1) := by
  classical
  have hpos := (cartanRootRep_single_pos_iff hdiag hoff hsymm hM
    (M.toCoxeterSystem.wordProd l) i).mpr hnd
  ext j
  simp only [wordRootNat, natToIntRootDeg_apply, Finsupp.mapRange_apply]
  exact Int.toNat_of_nonneg (hpos.le j)

omit [DecidableEq B] in
/-- `wordRootNat` is strictly nonzero when `¬ cs.IsRightDescent (cs.wordProd l) i`. -/
theorem wordRootNat_pos {l : List B} {i : B}
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i) :
    0 < wordRootNat A hdiag hoff hsymm hM l i := by
  classical
  have hpos := (cartanRootRep_single_pos_iff hdiag hoff hsymm hM
    (M.toCoxeterSystem.wordProd l) i).mpr hnd
  rw [← natToIntRootDeg_wordRootNat A hdiag hoff hsymm hM hnd] at hpos
  exact lt_of_le_of_ne
    (show (0 : B →₀ ℕ) ≤ wordRootNat A hdiag hoff hsymm hM l i from fun _ ↦ Nat.zero_le _)
    fun h0 ↦ hpos.ne' (by rw [← h0, natToIntRootDeg_zero])

omit [DecidableEq B] in
/-- There exists a coordinate where `wordRootNat` is strictly positive. -/
theorem exists_wordRootNat_coord_pos {l : List B} {i : B}
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i) :
    ∃ j₀ : B, 0 < wordRootNat A hdiag hoff hsymm hM l i j₀ := by
  have hne : wordRootNat A hdiag hoff hsymm hM l i ≠ 0 :=
    (wordRootNat_pos A hdiag hoff hsymm hM hnd).ne'
  by_contra hnone
  push Not at hnone
  apply hne
  ext j
  exact Nat.le_zero.mp (hnone j)

/-- Weyl-conjugated divided power `weylUEAEquivWord A l ((ι (serreE ℚ A i))⁽ⁿ⁾)` in
`posKostantDeg A (n • wordRootNat ... l i)` when `¬ cs.IsRightDescent (cs.wordProd l) i`. -/
@[expose] noncomputable def wordEPow (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i) (n : ℕ) :
    posKostantDeg A (n • wordRootNat A hdiag hoff hsymm hM l i) :=
  let u : SerreUEA A := weylUEAEquivWord A l
    (Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)))
  have huK : u ∈ TauCeti.serreKostantForm A :=
    weylUEAEquivWord_mem_serreKostantForm A l (TauCeti.dividedPower_serreE_mem A i n)
  have huDeg : u ∈ serreUEADeg A (natToIntRootDeg (n • wordRootNat A hdiag hoff hsymm hM l i)) := by
    have hdeg := weylUEAEquivWord_mem_serreUEADeg A hdiag hoff hsymm hM l
      (dividedPower_ι_serreE_mem_serreUEADeg A i n)
    have hEq : natToIntRootDeg (n • wordRootNat A hdiag hoff hsymm hM l i) =
        cartanRootRep hdiag hoff hsymm hM (M.toCoxeterSystem.wordProd l)
          (natToIntRootDeg (n • Finsupp.single i 1)) := by
      rw [natToIntRootDeg_nsmul, natToIntRootDeg_nsmul,
        natToIntRootDeg_wordRootNat A hdiag hoff hsymm hM hnd, map_zsmul,
        natToIntRootDeg_single, Nat.cast_one]
    rwa [hEq]
  have huN : u ∈ envelopingSubalgebra ℚ (serreNPlus A) := by
    have hu_eq : u = Associative.dividedPower n
        (UniversalEnvelopingAlgebra.ι ℚ (weylLieEquivWord A l (serreE ℚ A i))) := by
      dsimp only [u]
      rw [Associative.dividedPower_def, Associative.dividedPower_def, map_smul, map_pow]
      congr 1
      rw [weylUEAEquivWord, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι]
    rw [hu_eq, Associative.dividedPower_def]
    refine Subalgebra.smul_mem _ (Subalgebra.pow_mem _ ?_ n) _
    rw [envelopingSubalgebra_eq_adjoin]
    exact Algebra.subset_adjoin ⟨_, weylLieEquivWord_serreE_mem_serreNPlus A hdiag hoff hsymm hM l i
      hnd, rfl⟩
  have huP : u ∈ posKostantSubring A := (mem_posKostantSubring_iff A).mpr ⟨huK, huN⟩
  ⟨⟨u, huP⟩, (mem_posKostantDeg_iff A _ ⟨u, huP⟩).mpr huDeg⟩

@[simp]
theorem coe_wordEPow (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i) (n : ℕ) :
    ((wordEPow A hdiag hoff hsymm hM l i hnd n :
        posKostantDeg A (n • wordRootNat A hdiag hoff hsymm hM l i)) : SerreUEA A) =
      weylUEAEquivWord A l
        (Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))) := rfl

private theorem wordEPow_zero (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i) :
    posKostantDegCast A (zero_nsmul (wordRootNat A hdiag hoff hsymm hM l i))
      (wordEPow A hdiag hoff hsymm hM l i hnd 0) = posKostantDegOne A := by
  apply posKostantDegVal_injective A 0
  rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantDegCast, coe_wordEPow,
    coe_posKostantDegOne, Associative.dividedPower_zero, map_one]

private theorem posKostantComulComponent_wordEPow (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i)
    (n₁ n₂ : ℕ) :
    posKostantComulComponent A
        (n₁ • wordRootNat A hdiag hoff hsymm hM l i)
        (n₂ • wordRootNat A hdiag hoff hsymm hM l i)
        (posKostantDegCast A (add_nsmul (wordRootNat A hdiag hoff hsymm hM l i) n₁ n₂)
          (wordEPow A hdiag hoff hsymm hM l i hnd (n₁ + n₂))) =
      wordEPow A hdiag hoff hsymm hM l i hnd n₁ ⊗ₜ[ℤ]
        wordEPow A hdiag hoff hsymm hM l i hnd n₂ := by
  let δ := wordRootNat A hdiag hoff hsymm hM l i
  apply posKostantDegTensorMap_injective A (n₁ • δ) (n₂ • δ)
  rw [posKostantDegTensorMap_comulComponent, coe_posKostantDegCast, coe_wordEPow,
    posKostantDegTensorMap_tmul, coe_wordEPow, coe_wordEPow,
    comul_weylUEAEquivWord, comul_dividedPower_ι_serreE, map_sum, map_sum]
  have hcomm : ∀ (p : ℕ × ℕ),
      (TensorProduct.map (serreUEAProj A (natToIntRootDeg (n₁ • δ)))
        (serreUEAProj A (natToIntRootDeg (n₂ • δ))))
        ((TensorProduct.map (weylUEAEquivWord A l).toLinearMap
          (weylUEAEquivWord A l).toLinearMap)
          (Associative.dividedPower p.1 (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) ⊗ₜ[ℚ]
           Associative.dividedPower p.2 (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)))) =
        if p = (n₁, n₂) then
          weylUEAEquivWord A l
            (Associative.dividedPower n₁ (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))) ⊗ₜ[ℚ]
          weylUEAEquivWord A l
            (Associative.dividedPower n₂ (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)))
        else 0 := by
    intro p
    simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply]
    have hp1 : weylUEAEquivWord A l
        (Associative.dividedPower p.1 (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))) ∈
        serreUEADeg A (natToIntRootDeg (p.1 • δ)) := by
      have hmem := (mem_posKostantDeg_iff A (p.1 • δ) _).mp
        (wordEPow A hdiag hoff hsymm hM l i hnd p.1).2
      simpa [coe_wordEPow] using hmem
    have hp2 : weylUEAEquivWord A l
        (Associative.dividedPower p.2 (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))) ∈
        serreUEADeg A (natToIntRootDeg (p.2 • δ)) := by
      have hmem := (mem_posKostantDeg_iff A (p.2 • δ) _).mp
        (wordEPow A hdiag hoff hsymm hM l i hnd p.2).2
      simpa [coe_wordEPow] using hmem
    have hδ0 : δ ≠ 0 := (wordRootNat_pos A hdiag hoff hsymm hM hnd).ne'
    split_ifs with hp
    · obtain ⟨rfl, rfl⟩ := hp
      rw [serreUEAProj_of_mem A hp1, serreUEAProj_of_mem A hp2]
    · by_cases h1 : p.1 = n₁
      · have h2 : p.2 ≠ n₂ := fun h2 ↦ hp (Prod.ext h1 h2)
        have hne : natToIntRootDeg (p.2 • δ) ≠ natToIntRootDeg (n₂ • δ) :=
          fun heq ↦ h2 (wordRootNat_nsmul_inj hδ0 (natToIntRootDeg_injective heq))
        rw [serreUEAProj_of_mem_ne A hp2 hne, TensorProduct.tmul_zero]
      · have hne : natToIntRootDeg (p.1 • δ) ≠ natToIntRootDeg (n₁ • δ) :=
          fun heq ↦ h1 (wordRootNat_nsmul_inj hδ0 (natToIntRootDeg_injective heq))
        rw [serreUEAProj_of_mem_ne A hp1 hne, TensorProduct.zero_tmul]
  simp_rw [hcomm]
  rw [Finset.sum_ite_eq']
  simp

private theorem wordEPow_mul (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i)
    (n₁ n₂ : ℕ) :
    posKostantMulComponent A
        (n₁ • wordRootNat A hdiag hoff hsymm hM l i)
        (n₂ • wordRootNat A hdiag hoff hsymm hM l i)
        (wordEPow A hdiag hoff hsymm hM l i hnd n₁ ⊗ₜ[ℤ]
          wordEPow A hdiag hoff hsymm hM l i hnd n₂) =
      ((n₁ + n₂).choose n₁ : ℤ) •
        posKostantDegCast A (add_nsmul (wordRootNat A hdiag hoff hsymm hM l i) n₁ n₂)
          (wordEPow A hdiag hoff hsymm hM l i hnd (n₁ + n₂)) := by
  let δ := wordRootNat A hdiag hoff hsymm hM l i
  apply posKostantDegVal_injective A (n₁ • δ + n₂ • δ)
  rw [posKostantDegVal_apply, posKostantDegVal_apply, posKostantMulComponent_tmul,
    coe_zsmul_posKostantDeg, coe_posKostantDegCast, coe_wordEPow, coe_wordEPow, coe_wordEPow,
    ← map_mul, Associative.mul_dividedPower, map_nsmul,
    Int.cast_natCast, Nat.cast_smul_eq_nsmul]

private theorem posKostantComulComponent_wordEPow_general (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i)
    (β₁ β₂ : B →₀ ℕ) (n : ℕ) (hsum : β₁ + β₂ = n • wordRootNat A hdiag hoff hsymm hM l i) :
    posKostantComulComponent A β₁ β₂
        (posKostantDegCast A hsum.symm (wordEPow A hdiag hoff hsymm hM l i hnd n)) =
      @dite (posKostantDeg A β₁ ⊗[ℤ] posKostantDeg A β₂)
        (∃ n₁ n₂ : ℕ, n₁ + n₂ = n ∧
          β₁ = n₁ • wordRootNat A hdiag hoff hsymm hM l i ∧
          β₂ = n₂ • wordRootNat A hdiag hoff hsymm hM l i) (Classical.propDecidable _)
        (fun h ↦
          let n₁ := Classical.choose h
          let hn₁ := Classical.choose_spec h
          let n₂ := Classical.choose hn₁
          let hn₂ := Classical.choose_spec hn₁
          posKostantDegCast A hn₂.2.1.symm (wordEPow A hdiag hoff hsymm hM l i hnd n₁) ⊗ₜ[ℤ]
            posKostantDegCast A hn₂.2.2.symm (wordEPow A hdiag hoff hsymm hM l i hnd n₂))
        (fun _ ↦ 0) := by
  classical
  let δ := wordRootNat A hdiag hoff hsymm hM l i
  by_cases h : ∃ n₁ n₂ : ℕ, n₁ + n₂ = n ∧ β₁ = n₁ • δ ∧ β₂ = n₂ • δ
  · rw [dite_eq_left h]
    let n₁ := Classical.choose h
    let hn₁ := Classical.choose_spec h
    let n₂ := Classical.choose hn₁
    let hn₂ := Classical.choose_spec hn₁
    have hn_eq : n₁ + n₂ = n := hn₂.1
    have hb1 : β₁ = n₁ • δ := hn₂.2.1
    have hb2 : β₂ = n₂ • δ := hn₂.2.2
    have haux : ∀ {k₁ k₂ m : ℕ} {β₁' β₂' : B →₀ ℕ} (hm : m = k₁ + k₂)
        (h₁ : β₁' = k₁ • δ) (h₂ : β₂' = k₂ • δ) (hs : β₁' + β₂' = m • δ),
        posKostantComulComponent A β₁' β₂'
          (posKostantDegCast A hs.symm (wordEPow A hdiag hoff hsymm hM l i hnd m)) =
        posKostantDegCast A h₁.symm (wordEPow A hdiag hoff hsymm hM l i hnd k₁) ⊗ₜ[ℤ]
          posKostantDegCast A h₂.symm (wordEPow A hdiag hoff hsymm hM l i hnd k₂) := by
      intro k₁ k₂ m β₁' β₂' hm h₁ h₂ hs
      subst hm h₁ h₂
      have hcastL : posKostantDegCast A hs.symm
          (wordEPow A hdiag hoff hsymm hM l i hnd (k₁ + k₂)) =
          posKostantDegCast A (add_nsmul δ k₁ k₂)
            (wordEPow A hdiag hoff hsymm hM l i hnd (k₁ + k₂)) := by
        apply posKostantDegVal_injective A (k₁ • δ + k₂ • δ); simp
      have hcast1 : posKostantDegCast A (rfl : k₁ • δ = k₁ • δ)
          (wordEPow A hdiag hoff hsymm hM l i hnd k₁) =
          wordEPow A hdiag hoff hsymm hM l i hnd k₁ := by
        apply posKostantDegVal_injective A (k₁ • δ); simp
      have hcast2 : posKostantDegCast A (rfl : k₂ • δ = k₂ • δ)
          (wordEPow A hdiag hoff hsymm hM l i hnd k₂) =
          wordEPow A hdiag hoff hsymm hM l i hnd k₂ := by
        apply posKostantDegVal_injective A (k₂ • δ); simp
      rw [hcastL, hcast1, hcast2]
      exact posKostantComulComponent_wordEPow A hdiag hoff hsymm hM l i hnd k₁ k₂
    exact haux hn_eq.symm hb1 hb2 hsum
  · rw [dite_eq_right h]
    apply posKostantDegTensorMap_injective A β₁ β₂
    rw [posKostantDegTensorMap_comulComponent, coe_posKostantDegCast, coe_wordEPow,
      comul_weylUEAEquivWord, comul_dividedPower_ι_serreE, map_sum, map_sum, map_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpsum := Finset.mem_antidiagonal.mp hp
    simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply]
    have hp1 : weylUEAEquivWord A l
        (Associative.dividedPower p.1 (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))) ∈
        serreUEADeg A (natToIntRootDeg (p.1 • δ)) := by
      have hmem := (mem_posKostantDeg_iff A (p.1 • δ) _).mp
        (wordEPow A hdiag hoff hsymm hM l i hnd p.1).2
      simpa [coe_wordEPow] using hmem
    have hp2 : weylUEAEquivWord A l
        (Associative.dividedPower p.2 (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))) ∈
        serreUEADeg A (natToIntRootDeg (p.2 • δ)) := by
      have hmem := (mem_posKostantDeg_iff A (p.2 • δ) _).mp
        (wordEPow A hdiag hoff hsymm hM l i hnd p.2).2
      simpa [coe_wordEPow] using hmem
    by_cases h1 : p.1 • δ = β₁
    · have h2 : p.2 • δ ≠ β₂ := fun h2' ↦ h ⟨p.1, p.2, hpsum, h1.symm, h2'.symm⟩
      have hne : natToIntRootDeg (p.2 • δ) ≠ natToIntRootDeg β₂ :=
        fun heq ↦ h2 (natToIntRootDeg_injective heq)
      rw [serreUEAProj_of_mem_ne A hp2 hne, TensorProduct.tmul_zero]
    · have hne : natToIntRootDeg (p.1 • δ) ≠ natToIntRootDeg β₁ :=
        fun heq ↦ h1 (natToIntRootDeg_injective heq)
      rw [serreUEAProj_of_mem_ne A hp1 hne, TensorProduct.zero_tmul]

namespace PosKostantGroupLike

/-- Positive real root one-parameter series `exp(c · Ad(w)(e_i))` in `PosKostantGroupLike A k`
whenever `¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i`. -/
noncomputable def wordExpX (k : Type u) [Field k] (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i)
    (c : k) : PosKostantGroupLike A k where
  coeff β :=
    @dite (k ⊗[ℤ] posKostantDeg A β)
      (∃ n : ℕ, β = n • wordRootNat A hdiag hoff hsymm hM l i) (Classical.propDecidable _)
      (fun h ↦
        let n := Classical.choose h
        (posKostantDegCast A (Classical.choose_spec h).symm).toLinearMap.baseChange k
          ((c ^ n) ⊗ₜ[ℤ] wordEPow A hdiag hoff hsymm hM l i hnd n))
      (fun _ ↦ 0)
  counit_eq_one := by
    have h0 : ∃ n : ℕ, (0 : B →₀ ℕ) = n • wordRootNat A hdiag hoff hsymm hM l i :=
      ⟨0, (zero_nsmul _).symm⟩
    rw [dite_eq_left h0]
    have hδ0 : wordRootNat A hdiag hoff hsymm hM l i ≠ 0 :=
      (wordRootNat_pos A hdiag hoff hsymm hM hnd).ne'
    have hn0 : Classical.choose h0 = 0 :=
      (wordRootNat_nsmul_inj hδ0
        ((Classical.choose_spec h0).symm.trans (zero_nsmul _).symm))
    have hcast : ((posKostantDegCast A (Classical.choose_spec h0).symm).toLinearMap.baseChange k
        ((c ^ Classical.choose h0) ⊗ₜ[ℤ] wordEPow A hdiag hoff hsymm hM l i hnd
          (Classical.choose h0))) =
        (1 : k) ⊗ₜ[ℤ] posKostantDegOne A := by
      rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
      have hc0 : c ^ Classical.choose h0 = 1 := by rw [hn0, pow_zero]
      rw [hc0]
      congr 1
      apply posKostantDegVal_injective A 0
      rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantDegCast, coe_wordEPow,
        hn0, Associative.dividedPower_zero, map_one, coe_posKostantDegOne]
    rw [hcast, posKostantCounitK_tmul, posKostantCounit_posKostantDegOne, Int.cast_one, mul_one]
  comul_eq β₁ β₂ := by
    let δ := wordRootNat A hdiag hoff hsymm hM l i
    have hδ0 : δ ≠ 0 := (wordRootNat_pos A hdiag hoff hsymm hM hnd).ne'
    by_cases h12 : ∃ n : ℕ, β₁ + β₂ = n • δ
    · rw [dite_eq_left h12]
      let n := Classical.choose h12
      have hn_eq : β₁ + β₂ = n • δ := Classical.choose_spec h12
      rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, posKostantComulK_tmul,
        posKostantComulComponent_wordEPow_general A hdiag hoff hsymm hM l i hnd β₁ β₂ n hn_eq]
      by_cases hpair : ∃ n₁ n₂ : ℕ, n₁ + n₂ = n ∧ β₁ = n₁ • δ ∧ β₂ = n₂ • δ
      · rw [dite_eq_left hpair]
        let n₁ := Classical.choose hpair
        let hn₁ := Classical.choose_spec hpair
        let n₂ := Classical.choose hn₁
        let hn₂ := Classical.choose_spec hn₁
        have h1 : ∃ m₁ : ℕ, β₁ = m₁ • δ := ⟨n₁, hn₂.2.1⟩
        have h2 : ∃ m₂ : ℕ, β₂ = m₂ • δ := ⟨n₂, hn₂.2.2⟩
        rw [dite_eq_left h1, dite_eq_left h2]
        have hm1 : Classical.choose h1 = n₁ :=
          wordRootNat_nsmul_inj hδ0 ((Classical.choose_spec h1).symm.trans hn₂.2.1)
        have hm2 : Classical.choose h2 = n₂ :=
          wordRootNat_nsmul_inj hδ0 ((Classical.choose_spec h2).symm.trans hn₂.2.2)
        have hcast1 : ((posKostantDegCast A (Classical.choose_spec h1).symm).toLinearMap.baseChange
            k ((c ^ Classical.choose h1) ⊗ₜ[ℤ]
              wordEPow A hdiag hoff hsymm hM l i hnd (Classical.choose h1))) =
            (c ^ n₁) ⊗ₜ[ℤ] posKostantDegCast A hn₂.2.1.symm
              (wordEPow A hdiag hoff hsymm hM l i hnd n₁) := by
          rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
          have haux : ∀ (m : ℕ) (hm : m = n₁) (h' : m • δ = β₁),
              (c ^ m) ⊗ₜ[ℤ] posKostantDegCast A h' (wordEPow A hdiag hoff hsymm hM l i hnd m) =
                (c ^ n₁) ⊗ₜ[ℤ] posKostantDegCast A hn₂.2.1.symm
                  (wordEPow A hdiag hoff hsymm hM l i hnd n₁) := by
            intro m hm h'; subst hm; rfl
          exact haux _ hm1 _
        have hcast2 : ((posKostantDegCast A (Classical.choose_spec h2).symm).toLinearMap.baseChange
            k ((c ^ Classical.choose h2) ⊗ₜ[ℤ]
              wordEPow A hdiag hoff hsymm hM l i hnd (Classical.choose h2))) =
            (c ^ n₂) ⊗ₜ[ℤ] posKostantDegCast A hn₂.2.2.symm
              (wordEPow A hdiag hoff hsymm hM l i hnd n₂) := by
          rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
          have haux : ∀ (m : ℕ) (hm : m = n₂) (h' : m • δ = β₂),
              (c ^ m) ⊗ₜ[ℤ] posKostantDegCast A h' (wordEPow A hdiag hoff hsymm hM l i hnd m) =
                (c ^ n₂) ⊗ₜ[ℤ] posKostantDegCast A hn₂.2.2.symm
                  (wordEPow A hdiag hoff hsymm hM l i hnd n₂) := by
            intro m hm h'; subst hm; rfl
          exact haux _ hm2 _
        have hpow : c ^ n = c ^ n₁ * c ^ n₂ := by rw [← hn₂.1, pow_add]
        rw [hcast1, hcast2, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
        change (c ^ n) ⊗ₜ[ℤ] (posKostantDegCast A hn₂.2.1.symm
              (wordEPow A hdiag hoff hsymm hM l i hnd n₁)) ⊗ₜ[k]
            ((1 : k) ⊗ₜ[ℤ] (posKostantDegCast A hn₂.2.2.symm
              (wordEPow A hdiag hoff hsymm hM l i hnd n₂))) =
          ((c ^ n₁) ⊗ₜ[ℤ] (posKostantDegCast A hn₂.2.1.symm
              (wordEPow A hdiag hoff hsymm hM l i hnd n₁))) ⊗ₜ[k]
            ((c ^ n₂) ⊗ₜ[ℤ] (posKostantDegCast A hn₂.2.2.symm
              (wordEPow A hdiag hoff hsymm hM l i hnd n₂)))
        rw [show c ^ n = c ^ n₂ • c ^ n₁ by rw [hpow, mul_comm, smul_eq_mul],
          ← TensorProduct.smul_tmul', TensorProduct.smul_tmul, TensorProduct.smul_tmul']
        simp [smul_eq_mul]
      · rw [dite_eq_right hpair, TensorProduct.tmul_zero,
          ← LinearEquiv.coe_toLinearMap, LinearMap.map_zero]
        by_cases h1 : ∃ n₁ : ℕ, β₁ = n₁ • δ
        · have h2 : ¬ ∃ n₂ : ℕ, β₂ = n₂ • δ := by
            rintro ⟨n₂, hb2⟩
            obtain ⟨n₁, hb1⟩ := h1
            apply hpair; refine ⟨n₁, n₂, ?_, hb1, hb2⟩
            exact wordRootNat_nsmul_inj hδ0 (by
              dsimp only; rw [add_nsmul, ← hb1, ← hb2, hn_eq])
          rw [dite_eq_right h2, TensorProduct.tmul_zero]
        · rw [dite_eq_right h1, TensorProduct.zero_tmul]
    · rw [dite_eq_right h12, map_zero]
      by_cases h1 : ∃ n₁ : ℕ, β₁ = n₁ • δ
      · have h2 : ¬ ∃ n₂ : ℕ, β₂ = n₂ • δ := by
          rintro ⟨n₂, hb2⟩
          obtain ⟨n₁, hb1⟩ := h1
          exact h12 ⟨n₁ + n₂, by rw [add_nsmul, ← hb1, ← hb2]⟩
        rw [dite_eq_right h2, TensorProduct.tmul_zero]
      · rw [dite_eq_right h1, TensorProduct.zero_tmul]

/-- Coefficient of `wordExpX` along multiples `n • wordRootNat` equals `c ^ n ⊗ₜ wordEPow n`. -/
theorem wordExpX_coeff_nsmul (k : Type u) [Field k] (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i)
    (c : k) (n : ℕ) :
    (wordExpX A hdiag hoff hsymm hM k l i hnd c).coeff
        (n • wordRootNat A hdiag hoff hsymm hM l i) =
      (c ^ n) ⊗ₜ[ℤ] wordEPow A hdiag hoff hsymm hM l i hnd n := by
  have h : ∃ m : ℕ, n • wordRootNat A hdiag hoff hsymm hM l i =
      m • wordRootNat A hdiag hoff hsymm hM l i := ⟨n, rfl⟩
  change (@dite _ _ (Classical.propDecidable _) _ _) = _
  rw [dite_eq_left h]
  have hδ0 : wordRootNat A hdiag hoff hsymm hM l i ≠ 0 :=
    (wordRootNat_pos A hdiag hoff hsymm hM hnd).ne'
  have hm : Classical.choose h = n :=
    (wordRootNat_nsmul_inj hδ0 (Classical.choose_spec h)).symm
  rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
  have haux : ∀ (m : ℕ) (hmn : m = n)
      (h' : m • wordRootNat A hdiag hoff hsymm hM l i =
        n • wordRootNat A hdiag hoff hsymm hM l i),
      (c ^ m) ⊗ₜ[ℤ] posKostantDegCast A h' (wordEPow A hdiag hoff hsymm hM l i hnd m) =
        (c ^ n) ⊗ₜ[ℤ] wordEPow A hdiag hoff hsymm hM l i hnd n := by
    intro m hmn h'; subst hmn; simp
  exact haux _ hm _

/-- Coefficient of `wordExpX` vanishes at degrees not proportional to `wordRootNat`. -/
theorem wordExpX_coeff_of_not_exists (k : Type u) [Field k] (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i)
    (c : k) {β : B →₀ ℕ}
    (hnot : ¬ ∃ n : ℕ, β = n • wordRootNat A hdiag hoff hsymm hM l i) :
    (wordExpX A hdiag hoff hsymm hM k l i hnd c).coeff β = 0 := by
  change (@dite _ _ (Classical.propDecidable _) _ _) = 0
  exact dite_eq_right hnot

@[simp]
theorem wordExpX_zero (k : Type u) [Field k] (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i) :
    wordExpX A hdiag hoff hsymm hM k l i hnd 0 = 1 := by
  ext β
  by_cases h : ∃ n : ℕ, β = n • wordRootNat A hdiag hoff hsymm hM l i
  · obtain ⟨n, rfl⟩ := h
    rw [wordExpX_coeff_nsmul, one_coeff]
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : 0 • wordRootNat A hdiag hoff hsymm hM l i = 0 := zero_nsmul _
      rw [pow_zero, dite_eq_left h0]
      have hcast := congrArg ((posKostantDegCast A h0.symm).toLinearMap.baseChange k)
        (show (1 : k) ⊗ₜ[ℤ] posKostantDegCast A h0
            (wordEPow A hdiag hoff hsymm hM l i hnd 0) =
            (1 : k) ⊗ₜ[ℤ] posKostantDegOne A by
          rw [wordEPow_zero])
      rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
        LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap] at hcast
      have hcancel : posKostantDegCast A h0.symm
          (posKostantDegCast A h0 (wordEPow A hdiag hoff hsymm hM l i hnd 0)) =
          wordEPow A hdiag hoff hsymm hM l i hnd 0 := by
        apply posKostantDegVal_injective A _; simp
      rw [hcancel] at hcast
      exact hcast
    · have hδ0 : wordRootNat A hdiag hoff hsymm hM l i ≠ 0 :=
        (wordRootNat_pos A hdiag hoff hsymm hM hnd).ne'
      have hne : n • wordRootNat A hdiag hoff hsymm hM l i ≠ 0 :=
        fun h0 ↦ hn (wordRootNat_nsmul_inj hδ0 (h0.trans (zero_nsmul _).symm))
      rw [dite_eq_right hne, zero_pow hn, TensorProduct.zero_tmul]
  · rw [wordExpX_coeff_of_not_exists A hdiag hoff hsymm hM k l i hnd 0 h, one_coeff]
    have h0 : β ≠ 0 := fun hb0 ↦ h ⟨0, by rw [hb0, zero_nsmul]⟩
    rw [dite_eq_right h0]

/-- Exponential addition law `wordExpX (c + d) = wordExpX c * wordExpX d`. -/
theorem wordExpX_add (k : Type u) [Field k] (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i)
    (c d : k) :
    wordExpX A hdiag hoff hsymm hM k l i hnd (c + d) =
      wordExpX A hdiag hoff hsymm hM k l i hnd c *
        wordExpX A hdiag hoff hsymm hM k l i hnd d := by
  classical
  let δ := wordRootNat A hdiag hoff hsymm hM l i
  have hδ0 : δ ≠ 0 := (wordRootNat_pos A hdiag hoff hsymm hM hnd).ne'
  ext γ
  rw [mul_coeff]
  by_cases hγ : ∃ n : ℕ, γ = n • δ
  · obtain ⟨n, rfl⟩ := hγ
    rw [wordExpX_coeff_nsmul]
    have hsub : (Finset.antidiagonal n).image (fun p : ℕ × ℕ ↦ (p.1 • δ, p.2 • δ)) ⊆
        Finset.antidiagonal (n • δ) := by
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_image] at hab
      obtain ⟨⟨n₁, n₂⟩, hn, hpair⟩ := hab
      rw [Finset.mem_antidiagonal]
      have ha : n₁ • δ = a := congrArg Prod.fst hpair
      have hb : n₂ • δ = b := congrArg Prod.snd hpair
      rw [← ha, ← hb, ← add_nsmul, Finset.mem_antidiagonal.mp hn]
    have hsum : ∑ p ∈ Finset.antidiagonal (n • δ),
          posKostantMulCast A k (n • δ) p
            ((wordExpX A hdiag hoff hsymm hM k l i hnd c).coeff p.1)
            ((wordExpX A hdiag hoff hsymm hM k l i hnd d).coeff p.2) =
        ∑ p ∈ (Finset.antidiagonal n).image (fun q : ℕ × ℕ ↦ (q.1 • δ, q.2 • δ)),
          posKostantMulCast A k (n • δ) p
            ((wordExpX A hdiag hoff hsymm hM k l i hnd c).coeff p.1)
            ((wordExpX A hdiag hoff hsymm hM k l i hnd d).coeff p.2) := by
      symm
      refine Finset.sum_subset hsub fun p hp hnot ↦ ?_
      have hp_eq := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : ∃ n₁ : ℕ, p.1 = n₁ • δ
      · by_cases hp2 : ∃ n₂ : ℕ, p.2 = n₂ • δ
        · exfalso; apply hnot
          obtain ⟨n₁, h1⟩ := hp1; obtain ⟨n₂, h2⟩ := hp2
          rw [Finset.mem_image]
          refine ⟨(n₁, n₂), Finset.mem_antidiagonal.mpr ?_, Prod.ext h1.symm h2.symm⟩
          exact wordRootNat_nsmul_inj hδ0 (by
            dsimp only; rw [add_nsmul, ← h1, ← h2, hp_eq])
        · rw [wordExpX_coeff_of_not_exists A hdiag hoff hsymm hM k l i hnd d hp2,
            posKostantMulCast_zero_right]
      · rw [wordExpX_coeff_of_not_exists A hdiag hoff hsymm hM k l i hnd c hp1,
          posKostantMulCast_zero_left]
    rw [hsum, Finset.sum_image (by
      rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      exact Prod.ext (wordRootNat_nsmul_inj hδ0 (congrArg Prod.fst heq))
        (wordRootNat_nsmul_inj hδ0 (congrArg Prod.snd heq)))]
    have hterm : ∀ q ∈ Finset.antidiagonal n,
        posKostantMulCast A k (n • δ) (q.1 • δ, q.2 • δ)
          ((wordExpX A hdiag hoff hsymm hM k l i hnd c).coeff (q.1 • δ))
          ((wordExpX A hdiag hoff hsymm hM k l i hnd d).coeff (q.2 • δ)) =
          ((n.choose q.1 : k) * c ^ q.1 * d ^ q.2) ⊗ₜ[ℤ]
            wordEPow A hdiag hoff hsymm hM l i hnd n := fun q hq ↦ by
      have hqeq := Finset.mem_antidiagonal.mp hq
      have hqsmul : q.1 • δ + q.2 • δ = n • δ := by rw [← add_nsmul, hqeq]
      rw [wordExpX_coeff_nsmul, wordExpX_coeff_nsmul, posKostantMulCast_of_eq A k hqsmul,
        posKostantMulK_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
        wordEPow_mul]
      have hcast : posKostantDegCast A hqsmul
          (((q.1 + q.2).choose q.1 : ℤ) •
            posKostantDegCast A (add_nsmul δ q.1 q.2)
              (wordEPow A hdiag hoff hsymm hM l i hnd (q.1 + q.2))) =
          ((n.choose q.1 : ℤ) • wordEPow A hdiag hoff hsymm hM l i hnd n) := by
        apply posKostantDegVal_injective A (n • δ)
        rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantDegCast,
          coe_zsmul_posKostantDeg, coe_posKostantDegCast, coe_zsmul_posKostantDeg, hqeq]
      rw [hcast, ← TensorProduct.smul_tmul (R := ℤ), zsmul_eq_mul, Int.cast_natCast]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, ← TensorProduct.sum_tmul]
    congr 1
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (n.choose a : k) * c ^ a * d ^ b)]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  · rw [wordExpX_coeff_of_not_exists A hdiag hoff hsymm hM k l i hnd (c + d) hγ]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpeq := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : ∃ n₁ : ℕ, p.1 = n₁ • δ
    · have hp2 : ¬ ∃ n₂ : ℕ, p.2 = n₂ • δ := by
        rintro ⟨n₂, h2⟩; obtain ⟨n₁, h1⟩ := hp1
        exact hγ ⟨n₁ + n₂, by rw [add_nsmul, ← h1, ← h2, hpeq]⟩
      rw [wordExpX_coeff_of_not_exists A hdiag hoff hsymm hM k l i hnd d hp2,
        posKostantMulCast_zero_right]
    · rw [wordExpX_coeff_of_not_exists A hdiag hoff hsymm hM k l i hnd c hp1,
        posKostantMulCast_zero_left]

@[simp]
theorem wordExpX_neg (k : Type u) [Field k] (l : List B) (i : B)
    (hnd : ¬ M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd l) i)
    (c : k) :
    wordExpX A hdiag hoff hsymm hM k l i hnd (-c) =
      (wordExpX A hdiag hoff hsymm hM k l i hnd c)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← wordExpX_add, neg_add_cancel, wordExpX_zero]

end PosKostantGroupLike

end PositiveRealRootSeries

end AlgebraicGeometry.Parahoric
