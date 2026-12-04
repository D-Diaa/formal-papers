/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.PositiveKostantSplit

/-!
# Positive Kostant Subring Factorization and Weyl Conjugation

For an index set `B` with decidable equality and an integer Cartan matrix `A : Matrix B B ℤ`
satisfying the Cartan hypotheses `hdiag : ∀ i, A i i = 2`, `hoff : ∀ i j, i ≠ j → A i j ≤ 0`,
and `hsymm : ∀ i j, A i j = 0 ↔ A j i = 0`, this module packages the integral PBW factorization
of `posKostantSubring A` over `posKostantExclSubring A i` and `(ι (serreE ℚ A i))⁽ᵐ⁾`, proves
the `0`-degree identification `posKostantExclDeg A i 0 ≃ₗ[ℤ] ℤ`, and establishes the integral
Weyl conjugation maps sending `posKostantExclSubring A i` into `posKostantSubring A`.

## Main declarations

* `AlgebraicGeometry.Parahoric.posKostantDeg_split_sum`: unique graded divided-power expansion of
  any `x : posKostantDeg A β` over `posKostantExclDeg A i`.
* `AlgebraicGeometry.Parahoric.posKostantSubring_factor_excl`: finite integral divided-power
  factorization of any `x : posKostantSubring A` over `posKostantExclSubring A i`.
* `AlgebraicGeometry.Parahoric.posKostantExclDegZeroEquiv`:
  `posKostantExclDeg A i 0 ≃ₗ[ℤ] ℤ`.
* `AlgebraicGeometry.Parahoric.serreWeylUEAEquiv_mem_posKostantSubring_of_mem_excl`,
  `AlgebraicGeometry.Parahoric.serreWeylUEAEquiv_symm_mem_posKostantSubring_of_mem_excl`:
  `serreWeylUEAEquiv A i` and its inverse map `posKostantExclSubring A i` into
  `posKostantSubring A`.
* `AlgebraicGeometry.Parahoric.posKostantExclWeylConjHom`,
  `AlgebraicGeometry.Parahoric.posKostantExclWeylSymmHom`: induced ring homomorphisms
  `posKostantExclSubring A i →+* posKostantSubring A`.
-/

public section

open scoped DirectSum TensorProduct

namespace AlgebraicGeometry.Parahoric

open TauCeti TauCeti.UniversalEnvelopingAlgebra

section Factorization

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

/-- Every element `x ∈ posKostantDeg A β` decomposes uniquely as
`∑ m, y m * posKostantEPow A i m` with `y m ∈ posKostantExclDeg A i (β - m • single i 1)`. -/
theorem posKostantDeg_split_sum
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B) (β : B →₀ ℕ)
    (x : posKostantDeg A β) :
    (x : SerreUEA A) = ∑ m : Finset.Iic (β i),
      ((posKostantDegSplitEquiv A hdiag hoff hsymm i β x m :
          posKostantExclDeg A i (β - m.1 • Finsupp.single i 1)) : SerreUEA A) *
        Associative.dividedPower m.1 (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) := by
  have hx := congrArg (posKostantDegVal A β)
    ((posKostantDegSplitEquiv A hdiag hoff hsymm i β).symm_apply_apply x)
  rw [posKostantDegVal_apply, posKostantDegVal_apply, posKostantDegSplitEquiv_symm_apply,
    coe_posKostantDegSplitMap] at hx
  exact hx.symm

/-- Every element `x : posKostantSubring A` decomposes as a finite sum
`∑ m ∈ Finset.Iic N, y m * (ι (serreE ℚ A i))⁽ᵐ⁾` with `y m ∈ posKostantExclSubring A i`. -/
theorem posKostantSubring_factor_excl
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B)
    (x : posKostantSubring A) :
    ∃ (N : ℕ) (y : ℕ → posKostantExclSubring A i),
      (x : SerreUEA A) = ∑ m ∈ Finset.Iic N,
        (y m : SerreUEA A) *
          Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) := by
  classical
  let _ := (isInternal_posKostantDeg A).chooseDecomposition
  let dec := DirectSum.decompose (posKostantDeg A) x
  let N : ℕ := dec.support.sup (fun β ↦ β i)
  let y : ℕ → posKostantExclSubring A i := fun m ↦
    ∑ β ∈ dec.support,
      if hm : m ≤ β i then
        (posKostantDegSplitEquiv A hdiag hoff hsymm i β (dec β) ⟨m, Finset.mem_Iic.mpr hm⟩).1
      else 0
  refine ⟨N, y, ?_⟩
  have hx_sum :
      (x : SerreUEA A) = ∑ β ∈ dec.support, ((dec β : posKostantDeg A β) : SerreUEA A) := by
    have h := congrArg (fun u : posKostantSubring A ↦ (u : SerreUEA A))
      ((DirectSum.sum_support_decompose (posKostantDeg A) x).symm)
    rw [h]
    change (posKostantSubring A).subtype (∑ β ∈ dec.support, (dec β : posKostantSubring A)) = _
    rw [map_sum]
    rfl
  rw [hx_sum]
  have hpiece : ∀ β ∈ dec.support,
      ((dec β : posKostantDeg A β) : SerreUEA A) = ∑ m ∈ Finset.Iic N,
        (if hm : m ≤ β i then
          ((posKostantDegSplitEquiv A hdiag hoff hsymm i β (dec β)
            ⟨m, Finset.mem_Iic.mpr hm⟩).1 : SerreUEA A)
        else 0) * Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) := by
    intro β hβ
    have hsplit := posKostantDeg_split_sum A hdiag hoff hsymm i β (dec β)
    rw [hsplit]
    have hsub : Finset.Iic (β i) ⊆ Finset.Iic N :=
      Finset.Iic_subset_Iic.mpr (Finset.le_sup (f := fun γ ↦ γ i) hβ)
    have h1 : ∑ m : Finset.Iic (β i),
        ((posKostantDegSplitEquiv A hdiag hoff hsymm i β (dec β) m :
          posKostantExclDeg A i (β - m.1 • Finsupp.single i 1)) : SerreUEA A) *
          Associative.dividedPower m.1 (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) =
        ∑ m ∈ Finset.Iic (β i),
          (if hm : m ≤ β i then
            ((posKostantDegSplitEquiv A hdiag hoff hsymm i β (dec β)
              ⟨m, Finset.mem_Iic.mpr hm⟩).1 : SerreUEA A)
          else 0) * Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (Finset.Iic (β i)) (fun m ↦
        (if hm : m ≤ β i then
          ((posKostantDegSplitEquiv A hdiag hoff hsymm i β (dec β)
            ⟨m, Finset.mem_Iic.mpr hm⟩).1 : SerreUEA A)
        else 0) * Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Finset.mem_Iic.mp m.2]
    rw [h1]
    refine Finset.sum_subset hsub fun m _ hm_not ↦ ?_
    have hm_nle : ¬m ≤ β i := fun h ↦ hm_not (Finset.mem_Iic.mpr h)
    simp [hm_nle]
  calc ∑ β ∈ dec.support, ((dec β : posKostantDeg A β) : SerreUEA A)
      = ∑ β ∈ dec.support, ∑ m ∈ Finset.Iic N,
          (if hm : m ≤ β i then
            ((posKostantDegSplitEquiv A hdiag hoff hsymm i β (dec β)
              ⟨m, Finset.mem_Iic.mpr hm⟩).1 : SerreUEA A)
          else 0) *
            Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) :=
        Finset.sum_congr rfl hpiece
    _ = ∑ m ∈ Finset.Iic N, ∑ β ∈ dec.support,
          (if hm : m ≤ β i then
            ((posKostantDegSplitEquiv A hdiag hoff hsymm i β (dec β)
              ⟨m, Finset.mem_Iic.mpr hm⟩).1 : SerreUEA A)
          else 0) *
            Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) :=
        Finset.sum_comm
    _ = ∑ m ∈ Finset.Iic N, (y m : SerreUEA A) *
          Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_mul]
        congr 1
        dsimp only [y]
        change _ = ((posKostantExclSubring A i).subtype.toAddMonoidHom
          (∑ β ∈ dec.support, _) : SerreUEA A)
        rw [map_sum (posKostantExclSubring A i).subtype.toAddMonoidHom]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs <;> simp

/-- `posKostantExclDeg A i 0` is isomorphic to `ℤ` via `posKostantCounit A` and
the inclusion into `posKostantDeg A 0`. -/
noncomputable def posKostantExclDegZeroEquiv
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B) :
    posKostantExclDeg A i 0 ≃ₗ[ℤ] ℤ :=
  let eEval : (∀ m : Finset.Iic ((0 : B →₀ ℕ) i),
      posKostantExclDeg A i (0 - m.1 • Finsupp.single i 1)) ≃ₗ[ℤ] posKostantExclDeg A i 0 :=
    { toFun := fun f ↦
        ⟨(f ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1, by
          have h2 := (f ⟨0, Finset.mem_Iic.mpr le_rfl⟩).2
          simpa using h2⟩
      invFun := fun y m ↦
        ⟨y.1, by
          have hm0 : m.1 = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp m.2)
          simp [hm0]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ by
        ext m
        have hm0 : m.1 = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp m.2)
        have hm_eq : m = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext hm0
        subst hm_eq
        rfl
      right_inv := fun _ ↦ rfl }
  (eEval.symm.trans (posKostantDegSplitEquiv A hdiag hoff hsymm i 0).symm).trans
    (posKostantDegZeroEquiv A)

@[simp]
theorem posKostantExclDegZeroEquiv_symm_coe
    (hdiag : ∀ j, A j j = 2) (hoff : ∀ j k, j ≠ k → A j k ≤ 0)
    (hsymm : ∀ j k, A j k = 0 ↔ A k j = 0) (i : B) (z : ℤ) :
    (((posKostantExclDegZeroEquiv A hdiag hoff hsymm i).symm z :
        posKostantExclDeg A i 0) : SerreUEA A) = (z : ℚ) • (1 : SerreUEA A) := by
  change (((posKostantDegSplitEquiv A hdiag hoff hsymm i 0
      ((posKostantDegZeroEquiv A).symm z) ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 :
      posKostantExclSubring A i) : SerreUEA A) = _
  have hsplit := posKostantDeg_split_sum A hdiag hoff hsymm i 0
    ((posKostantDegZeroEquiv A).symm z)
  have hfin : (Finset.Iic ((0 : B →₀ ℕ) i)).attach = {⟨0, Finset.mem_Iic.mpr le_rfl⟩} := by
    ext m
    simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Nat.le_zero.mp (Finset.mem_Iic.mp m.2))
  change _ = _ at hsplit
  rw [Finset.univ_eq_attach, hfin, Finset.sum_singleton, Associative.dividedPower_zero, mul_one,
    posKostantDegZeroEquiv_symm_coe] at hsplit
  exact hsplit.symm

end Factorization

section WeylConjugation

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

/-- `serreWeylUEAEquiv A i` maps `posKostantExclSubring A i` into `posKostantSubring A`. -/
theorem serreWeylUEAEquiv_mem_posKostantSubring_of_mem_excl (i : B) {u : SerreUEA A}
    (hu : u ∈ posKostantExclSubring A i) :
    serreWeylUEAEquiv A i u ∈ posKostantSubring A := by
  rw [mem_posKostantExclSubring_iff] at hu
  rw [mem_posKostantSubring_iff]
  refine ⟨serreWeylUEAEquiv_mem_serreKostantForm A i hu.1, ?_⟩
  exact envelopingSubalgebra_mono ℚ (serreNPlusExcluding_le_serreNPlus A i)
    (serreWeylUEAEquiv_mem_envelopingSubalgebra_serreNPlusExcluding A i hu.2)

/-- `(serreWeylUEAEquiv A i).symm` maps `posKostantExclSubring A i` into `posKostantSubring A`. -/
theorem serreWeylUEAEquiv_symm_mem_posKostantSubring_of_mem_excl (i : B) {u : SerreUEA A}
    (hu : u ∈ posKostantExclSubring A i) :
    (serreWeylUEAEquiv A i).symm u ∈ posKostantSubring A := by
  rw [mem_posKostantExclSubring_iff] at hu
  rw [mem_posKostantSubring_iff]
  refine ⟨serreWeylUEAEquiv_symm_mem_serreKostantForm A i hu.1, ?_⟩
  exact envelopingSubalgebra_mono ℚ (serreNPlusExcluding_le_serreNPlus A i)
    (serreWeylUEAEquiv_symm_mem_envelopingSubalgebra_serreNPlusExcluding A i hu.2)

/-- Integral ring homomorphism `posKostantExclSubring A i →+* posKostantSubring A` induced by
`serreWeylUEAEquiv A i`. -/
noncomputable def posKostantExclWeylConjHom (i : B) :
    posKostantExclSubring A i →+* posKostantSubring A where
  toFun x := ⟨serreWeylUEAEquiv A i x.1,
    serreWeylUEAEquiv_mem_posKostantSubring_of_mem_excl A i x.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp]
theorem coe_posKostantExclWeylConjHom (i : B) (x : posKostantExclSubring A i) :
    ((posKostantExclWeylConjHom A i x : posKostantSubring A) : SerreUEA A) =
      serreWeylUEAEquiv A i (x : SerreUEA A) := by
  rw [posKostantExclWeylConjHom]; rfl

/-- Integral ring homomorphism `posKostantExclSubring A i →+* posKostantSubring A` induced by
`(serreWeylUEAEquiv A i).symm`. -/
noncomputable def posKostantExclWeylSymmHom (i : B) :
    posKostantExclSubring A i →+* posKostantSubring A where
  toFun x := ⟨(serreWeylUEAEquiv A i).symm x.1,
    serreWeylUEAEquiv_symm_mem_posKostantSubring_of_mem_excl A i x.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp]
theorem coe_posKostantExclWeylSymmHom (i : B) (x : posKostantExclSubring A i) :
    ((posKostantExclWeylSymmHom A i x : posKostantSubring A) : SerreUEA A) =
      (serreWeylUEAEquiv A i).symm (x : SerreUEA A) := by
  rw [posKostantExclWeylSymmHom]; rfl

/-- `posKostantExclWeylConjHom A i` sends `posKostantExclDeg A i β` into
`posKostantDeg A δ` whenever `natToIntRootDeg δ = cartanRootRefl A i (natToIntRootDeg β)`. -/
theorem posKostantExclDeg_weylConj_mem
    (hdiag : ∀ j, A j j = 2) (i : B) {β δ : B →₀ ℕ}
    (hδ : natToIntRootDeg δ = cartanRootRefl A i (natToIntRootDeg β))
    {x : posKostantExclSubring A i} (hx : x ∈ posKostantExclDeg A i β) :
    posKostantExclWeylConjHom A i x ∈ posKostantDeg A δ := by
  rw [mem_posKostantDeg_iff, coe_posKostantExclWeylConjHom, hδ]
  exact serreWeylUEAEquiv_mem_serreUEADeg A hdiag i ((mem_posKostantExclDeg_iff A i β x).mp hx)

/-- `posKostantExclWeylSymmHom A i` sends `posKostantExclDeg A i β` into
`posKostantDeg A δ` whenever `natToIntRootDeg δ = cartanRootRefl A i (natToIntRootDeg β)`. -/
theorem posKostantExclDeg_weylSymm_mem
    (hdiag : ∀ j, A j j = 2) (i : B) {β δ : B →₀ ℕ}
    (hδ : natToIntRootDeg δ = cartanRootRefl A i (natToIntRootDeg β))
    {x : posKostantExclSubring A i} (hx : x ∈ posKostantExclDeg A i β) :
    posKostantExclWeylSymmHom A i x ∈ posKostantDeg A δ := by
  rw [mem_posKostantDeg_iff, coe_posKostantExclWeylSymmHom, hδ]
  exact serreWeylUEAEquiv_symm_mem_serreUEADeg A hdiag i
    ((mem_posKostantExclDeg_iff A i β x).mp hx)

/-- Graded right antipode identity in `posKostantExclSubring A i`:
`∑_{p ∈ antidiagonal γ} x_{(1)} * S(x_{(2)}) = 0` for `γ ≠ 0`. -/
theorem posKostantExclAntipode_sum_right (i : B) {γ : B →₀ ℕ} (hγ : γ ≠ 0)
    (x : posKostantExclDeg A i γ) :
    ∑ p ∈ Finset.antidiagonal γ,
      ((posKostantExclMulComponent A i p.1 p.2
        ((TensorProduct.map LinearMap.id (posKostantExclAntipodeComponent A i p.2))
          ((TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2))
            (posKostantExclComul A i x.1))) : posKostantExclDeg A i (p.1 + p.2)) :
          posKostantExclSubring A i) = 0 := by
  apply Subtype.ext
  change ((posKostantExclSubring A i).subtype.toAddMonoidHom (∑ p ∈ Finset.antidiagonal γ, _) :
    SerreUEA A) = 0
  rw [map_sum]
  have hmul : ∀ (p : (B →₀ ℕ) × (B →₀ ℕ))
      (t : posKostantExclDeg A i p.1 ⊗[ℤ] posKostantExclDeg A i p.2),
      (((posKostantExclMulComponent A i p.1 p.2
          ((TensorProduct.map LinearMap.id (posKostantExclAntipodeComponent A i p.2)) t) :
          posKostantExclDeg A i (p.1 + p.2)) : posKostantExclSubring A i) : SerreUEA A) =
        LinearMap.mul' ℚ (SerreUEA A) ((HopfAlgebra.antipode ℚ (A := SerreUEA A)).lTensor
          (SerreUEA A) (posKostantExclDegTensorMap A i p.1 p.2 t)) := fun p t ↦ by
    have hlm : (posKostantExclDegVal A i (p.1 + p.2)).comp
        ((posKostantExclMulComponent A i p.1 p.2).comp
          (TensorProduct.map LinearMap.id (posKostantExclAntipodeComponent A i p.2))) =
        (((LinearMap.mul' ℚ (SerreUEA A)).comp
          ((HopfAlgebra.antipode ℚ (A := SerreUEA A)).lTensor (SerreUEA A))).restrictScalars
            ℤ).comp (posKostantExclDegTensorMap A i p.1 p.2) := by
      apply TensorProduct.ext'; intro a b; simp
    simpa only [LinearMap.comp_apply, posKostantExclDegVal_apply,
      LinearMap.coe_restrictScalars] using LinearMap.congr_fun hlm t
  have hproj_eq : ∀ (p : (B →₀ ℕ) × (B →₀ ℕ))
      (t : posKostantExclSubring A i ⊗[ℤ] posKostantExclSubring A i),
      posKostantExclDegTensorMap A i p.1 p.2
        ((TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2)) t) =
      posKostantExclTensorMap A i
        ((TensorProduct.map (posKostantExclDeg A i p.1).subtype
            (posKostantExclDeg A i p.2).subtype)
          ((TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2)) t)) := by
    intro p t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, posKostantExclDegTensorMap_tmul,
        posKostantExclTensorMap_tmul]
      rfl
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
  have hsum_ant : (∑ p ∈ Finset.antidiagonal γ,
        LinearMap.mul' ℚ (SerreUEA A) ((HopfAlgebra.antipode ℚ (A := SerreUEA A)).lTensor
          (SerreUEA A) (posKostantExclDegTensorMap A i p.1 p.2
            ((TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2))
              (posKostantExclComul A i x.1))))) = 0 := by
    rw [← map_sum, ← map_sum]
    have hsum_t : ∑ p ∈ Finset.antidiagonal γ,
          posKostantExclDegTensorMap A i p.1 p.2
            ((TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2))
              (posKostantExclComul A i x.1)) = Coalgebra.comul (R := ℚ) (x : SerreUEA A) := by
      conv_rhs =>
        rw [← posKostantExclTensorMap_posKostantExclComul,
          posKostantExclComul_eq_sum_antidiagonal A i γ x, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ hproj_eq p (posKostantExclComul A i x.1)
    rw [hsum_t, HopfAlgebra.mul_antipode_lTensor_comul_apply,
      counit_eq_zero_of_mem_serreUEADeg_ne_zero A
        (fun h ↦ hγ (natToIntRootDeg_injective (h.trans (natToIntRootDeg_zero).symm)))
        ((mem_posKostantExclDeg_iff A i γ _).mp x.2), map_zero]
  simp_rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Subring.coe_subtype, hmul]
  exact hsum_ant

/-- Graded Weyl conjugation map `posKostantExclDeg A i β →ₗ[ℤ] posKostantDeg A δ`
when `natToIntRootDeg δ = cartanRootRefl A i (natToIntRootDeg β)`. -/
noncomputable def posKostantExclDegWeylConjLinear (hdiag : ∀ j, A j j = 2) (i : B)
    {β δ : B →₀ ℕ} (hδ : natToIntRootDeg δ = cartanRootRefl A i (natToIntRootDeg β)) :
    posKostantExclDeg A i β →ₗ[ℤ] posKostantDeg A δ where
  toFun x := ⟨posKostantExclWeylConjHom A i x.1,
    posKostantExclDeg_weylConj_mem A hdiag i hδ x.2⟩
  map_add' _ _ := by ext; simp
  map_smul' z a := by
    apply posKostantDegVal_injective A δ
    rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_zsmul_posKostantDeg]
    change serreWeylUEAEquiv A i ((z • a : posKostantExclDeg A i β) : SerreUEA A) = _
    have hsm : ((z • a : posKostantExclDeg A i β) : SerreUEA A) = (z : ℚ) • (a : SerreUEA A) := by
      rw [← posKostantExclDegVal_apply A i β (z • a), map_smul, posKostantExclDegVal_apply,
        Int.cast_smul_eq_zsmul]
    rw [hsm, map_smul, Int.cast_smul_eq_zsmul]
    rfl

@[simp]
theorem coe_posKostantExclDegWeylConjLinear (hdiag : ∀ j, A j j = 2) (i : B)
    {β δ : B →₀ ℕ} (hδ : natToIntRootDeg δ = cartanRootRefl A i (natToIntRootDeg β))
    (x : posKostantExclDeg A i β) :
    ((posKostantExclDegWeylConjLinear A hdiag i hδ x : posKostantDeg A δ) : SerreUEA A) =
      serreWeylUEAEquiv A i (x : SerreUEA A) := by
  rw [posKostantExclDegWeylConjLinear]; rfl

/-- Inverse graded Weyl conjugation map `posKostantExclDeg A i β →ₗ[ℤ] posKostantDeg A δ`
when `natToIntRootDeg δ = cartanRootRefl A i (natToIntRootDeg β)`. -/
noncomputable def posKostantExclDegWeylSymmLinear (hdiag : ∀ j, A j j = 2) (i : B)
    {β δ : B →₀ ℕ} (hδ : natToIntRootDeg δ = cartanRootRefl A i (natToIntRootDeg β)) :
    posKostantExclDeg A i β →ₗ[ℤ] posKostantDeg A δ where
  toFun x := ⟨posKostantExclWeylSymmHom A i x.1,
    posKostantExclDeg_weylSymm_mem A hdiag i hδ x.2⟩
  map_add' _ _ := by ext; simp
  map_smul' z a := by
    apply posKostantDegVal_injective A δ
    rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_zsmul_posKostantDeg]
    change (serreWeylUEAEquiv A i).symm ((z • a : posKostantExclDeg A i β) : SerreUEA A) = _
    have hsm : ((z • a : posKostantExclDeg A i β) : SerreUEA A) = (z : ℚ) • (a : SerreUEA A) := by
      rw [← posKostantExclDegVal_apply A i β (z • a), map_smul, posKostantExclDegVal_apply,
        Int.cast_smul_eq_zsmul]
    rw [hsm, map_smul, Int.cast_smul_eq_zsmul]
    rfl

@[simp]
theorem coe_posKostantExclDegWeylSymmLinear (hdiag : ∀ j, A j j = 2) (i : B)
    {β δ : B →₀ ℕ} (hδ : natToIntRootDeg δ = cartanRootRefl A i (natToIntRootDeg β))
    (x : posKostantExclDeg A i β) :
    ((posKostantExclDegWeylSymmLinear A hdiag i hδ x : posKostantDeg A δ) : SerreUEA A) =
      (serreWeylUEAEquiv A i).symm (x : SerreUEA A) := by
  rw [posKostantExclDegWeylSymmLinear]; rfl

/-- If `posKostantExclDeg A i β ≠ ⊥`, then `cartanRootRefl A i (natToIntRootDeg β)` has
nonnegative coordinates. -/
theorem cartanRootRefl_nonneg_of_posKostantExclDeg_ne_bot (hdiag : ∀ j, A j j = 2) (i : B)
    {β : B →₀ ℕ} {x : posKostantExclDeg A i β} (hx : x ≠ 0) :
    ∀ j : B, 0 ≤ cartanRootRefl A i (natToIntRootDeg β) j := by
  intro j
  by_contra hlt
  push Not at hlt
  have hmem := serreWeylUEAEquiv_mem_posKostantSubring_of_mem_excl A i x.1.2
  have hE := ((mem_posKostantSubring_iff A).mp hmem).2
  have hzero := serreUEAProj_eq_zero_of_not_nat A hE (γ := cartanRootRefl A i (natToIntRootDeg β))
    (fun δ hδ ↦ by
      have hj := DFunLike.congr_fun hδ j
      simp only [natToIntRootDeg_apply] at hj
      omega)
  have hdeg : serreWeylUEAEquiv A i (x : SerreUEA A) ∈
      serreUEADeg A (cartanRootRefl A i (natToIntRootDeg β)) :=
    serreWeylUEAEquiv_mem_serreUEADeg A hdiag i ((mem_posKostantExclDeg_iff A i β x.1).mp x.2)
  rw [serreUEAProj_of_mem A hdeg] at hzero
  have hx0 : (x : SerreUEA A) = 0 := (serreWeylUEAEquiv A i).injective (by simpa using hzero)
  exact hx (posKostantExclDegVal_injective A i β (by simpa using hx0))

/-- For `m > 0`, `posKostantExclDeg A i (m • Finsupp.single i 1)` is zero. -/
theorem posKostantExclDeg_nsmul_single_eq_bot (i : B) {m : ℕ} (hm : 0 < m) :
    posKostantExclDeg A i (m • Finsupp.single i 1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hmem := mem_envelopingSubalgebra_serreNPlusExcluding_deg_nsmul_single A i m
    ((mem_posKostantExclSubring_iff A i).mp x.2).2
    ((mem_posKostantExclDeg_iff A i (m • Finsupp.single i 1) x).mp hx)
  rcases hmem with ⟨hm0, _⟩ | ⟨_, hx0⟩
  · omega
  · exact Subtype.ext hx0

private theorem serreUEAProj_serreWeylUEAEquiv (hdiag : ∀ j, A j j = 2) (i : B)
    {γ δ : B →₀ ℤ} (hδ : δ = cartanRootRefl A i γ) (u : SerreUEA A) :
    serreUEAProj A δ (serreWeylUEAEquiv A i u) =
      serreWeylUEAEquiv A i (serreUEAProj A γ u) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) u, map_sum, map_sum]
  conv_rhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) u, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hmem : (DirectSum.decompose (serreUEADeg A) u ε : SerreUEA A) ∈ serreUEADeg A ε :=
    (DirectSum.decompose (serreUEADeg A) u ε).property
  have hmem' := serreWeylUEAEquiv_mem_serreUEADeg A hdiag i hmem
  by_cases hε : ε = γ
  · subst hε
    rw [serreUEAProj_of_mem A hmem, serreUEAProj_of_mem A (hδ ▸ hmem')]
  · have hne : cartanRootRefl A i ε ≠ δ := fun heq ↦ hε <| by
      have hinj := Function.Involutive.injective (cartanRootRefl_apply_self hdiag i)
      exact hinj (heq.trans hδ)
    rw [serreUEAProj_of_mem_ne A hmem hε, map_zero, serreUEAProj_of_mem_ne A hmem' hne]

private theorem serreUEAProj_serreWeylUEAEquiv_symm (hdiag : ∀ j, A j j = 2) (i : B)
    {γ δ : B →₀ ℤ} (hδ : δ = cartanRootRefl A i γ) (u : SerreUEA A) :
    serreUEAProj A δ ((serreWeylUEAEquiv A i).symm u) =
      (serreWeylUEAEquiv A i).symm (serreUEAProj A γ u) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) u, map_sum, map_sum]
  conv_rhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) u, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hmem : (DirectSum.decompose (serreUEADeg A) u ε : SerreUEA A) ∈ serreUEADeg A ε :=
    (DirectSum.decompose (serreUEADeg A) u ε).property
  have hmem' := serreWeylUEAEquiv_symm_mem_serreUEADeg A hdiag i hmem
  by_cases hε : ε = γ
  · subst hε
    rw [serreUEAProj_of_mem A hmem, serreUEAProj_of_mem A (hδ ▸ hmem')]
  · have hne : cartanRootRefl A i ε ≠ δ := fun heq ↦ hε <| by
      have hinj := Function.Involutive.injective (cartanRootRefl_apply_self hdiag i)
      exact hinj (heq.trans hδ)
    rw [serreUEAProj_of_mem_ne A hmem hε, map_zero, serreUEAProj_of_mem_ne A hmem' hne]

/-- `posKostantExclDegWeylConjLinear` intertwines `posKostantExclComulComponent` with
`posKostantComulComponent`. -/
theorem posKostantExclDegWeylConjLinear_comul (hdiag : ∀ j, A j j = 2) (i : B)
    {β₁ β₂ δ₁ δ₂ : B →₀ ℕ}
    (hδ₁ : natToIntRootDeg δ₁ = cartanRootRefl A i (natToIntRootDeg β₁))
    (hδ₂ : natToIntRootDeg δ₂ = cartanRootRefl A i (natToIntRootDeg β₂))
    (x : posKostantExclDeg A i (β₁ + β₂)) :
    posKostantComulComponent A δ₁ δ₂
        (posKostantExclDegWeylConjLinear A hdiag i
          (by rw [natToIntRootDeg_add, natToIntRootDeg_add, map_add, ← hδ₁, ← hδ₂]) x) =
      TensorProduct.map
        (posKostantExclDegWeylConjLinear A hdiag i hδ₁)
        (posKostantExclDegWeylConjLinear A hdiag i hδ₂)
        (posKostantExclComulComponent A i β₁ β₂ x) := by
  apply posKostantDegTensorMap_injective A δ₁ δ₂
  rw [posKostantDegTensorMap_comulComponent, coe_posKostantExclDegWeylConjLinear,
    comul_serreWeylUEAEquiv]
  have hr : ∀ t : posKostantExclDeg A i β₁ ⊗[ℤ] posKostantExclDeg A i β₂,
      posKostantDegTensorMap A δ₁ δ₂
        (TensorProduct.map
          (posKostantExclDegWeylConjLinear A hdiag i hδ₁)
          (posKostantExclDegWeylConjLinear A hdiag i hδ₂) t) =
      TensorProduct.map
        (serreWeylUEAEquiv A i).toLinearMap
        (serreWeylUEAEquiv A i).toLinearMap
        (posKostantExclDegTensorMap A i β₁ β₂ t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul, posKostantDegTensorMap_tmul,
        coe_posKostantExclDegWeylConjLinear, coe_posKostantExclDegWeylConjLinear,
        posKostantExclDegTensorMap_tmul, TensorProduct.map_tmul]
      rfl
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
  rw [hr, posKostantExclDegTensorMap_comulComponent]
  have hcomm : (TensorProduct.map (serreUEAProj A (natToIntRootDeg δ₁))
        (serreUEAProj A (natToIntRootDeg δ₂))).comp
      (TensorProduct.map (serreWeylUEAEquiv A i).toLinearMap
        (serreWeylUEAEquiv A i).toLinearMap) =
      (TensorProduct.map (serreWeylUEAEquiv A i).toLinearMap
        (serreWeylUEAEquiv A i).toLinearMap).comp
        (TensorProduct.map (serreUEAProj A (natToIntRootDeg β₁))
          (serreUEAProj A (natToIntRootDeg β₂))) := by
    apply TensorProduct.ext'; intro u v
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply]
    exact congrArg₂ (· ⊗ₜ[ℚ] ·)
      (serreUEAProj_serreWeylUEAEquiv A hdiag i hδ₁ u)
      (serreUEAProj_serreWeylUEAEquiv A hdiag i hδ₂ v)
  exact LinearMap.congr_fun hcomm (Coalgebra.comul (R := ℚ) (x : SerreUEA A))

/-- `posKostantExclDegWeylSymmLinear` intertwines `posKostantExclComulComponent` with
`posKostantComulComponent`. -/
theorem posKostantExclDegWeylSymmLinear_comul (hdiag : ∀ j, A j j = 2) (i : B)
    {β₁ β₂ δ₁ δ₂ : B →₀ ℕ}
    (hδ₁ : natToIntRootDeg δ₁ = cartanRootRefl A i (natToIntRootDeg β₁))
    (hδ₂ : natToIntRootDeg δ₂ = cartanRootRefl A i (natToIntRootDeg β₂))
    (x : posKostantExclDeg A i (β₁ + β₂)) :
    posKostantComulComponent A δ₁ δ₂
        (posKostantExclDegWeylSymmLinear A hdiag i
          (by rw [natToIntRootDeg_add, natToIntRootDeg_add, map_add, ← hδ₁, ← hδ₂]) x) =
      TensorProduct.map
        (posKostantExclDegWeylSymmLinear A hdiag i hδ₁)
        (posKostantExclDegWeylSymmLinear A hdiag i hδ₂)
        (posKostantExclComulComponent A i β₁ β₂ x) := by
  apply posKostantDegTensorMap_injective A δ₁ δ₂
  rw [posKostantDegTensorMap_comulComponent, coe_posKostantExclDegWeylSymmLinear,
    comul_serreWeylUEAEquiv_symm]
  have hr : ∀ t : posKostantExclDeg A i β₁ ⊗[ℤ] posKostantExclDeg A i β₂,
      posKostantDegTensorMap A δ₁ δ₂
        (TensorProduct.map
          (posKostantExclDegWeylSymmLinear A hdiag i hδ₁)
          (posKostantExclDegWeylSymmLinear A hdiag i hδ₂) t) =
      TensorProduct.map
        (serreWeylUEAEquiv A i).symm.toLinearMap
        (serreWeylUEAEquiv A i).symm.toLinearMap
        (posKostantExclDegTensorMap A i β₁ β₂ t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul, posKostantDegTensorMap_tmul,
        coe_posKostantExclDegWeylSymmLinear, coe_posKostantExclDegWeylSymmLinear,
        posKostantExclDegTensorMap_tmul, TensorProduct.map_tmul]
      rfl
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
  rw [hr, posKostantExclDegTensorMap_comulComponent]
  have hcomm : (TensorProduct.map (serreUEAProj A (natToIntRootDeg δ₁))
        (serreUEAProj A (natToIntRootDeg δ₂))).comp
      (TensorProduct.map (serreWeylUEAEquiv A i).symm.toLinearMap
        (serreWeylUEAEquiv A i).symm.toLinearMap) =
      (TensorProduct.map (serreWeylUEAEquiv A i).symm.toLinearMap
        (serreWeylUEAEquiv A i).symm.toLinearMap).comp
        (TensorProduct.map (serreUEAProj A (natToIntRootDeg β₁))
          (serreUEAProj A (natToIntRootDeg β₂))) := by
    apply TensorProduct.ext'; intro u v
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply]
    exact congrArg₂ (· ⊗ₜ[ℚ] ·)
      (serreUEAProj_serreWeylUEAEquiv_symm A hdiag i hδ₁ u)
      (serreUEAProj_serreWeylUEAEquiv_symm A hdiag i hδ₂ v)
  exact LinearMap.congr_fun hcomm (Coalgebra.comul (R := ℚ) (x : SerreUEA A))

/-- `posKostantExclDegWeylConjLinear` preserves `posKostantCounit`. -/
@[simp]
theorem posKostantCounit_weylConjLinear (hdiag : ∀ j, A j j = 2) (i : B)
    (x : posKostantExclDeg A i 0) :
    posKostantCounit A (posKostantExclDegWeylConjLinear A hdiag i (by simp) x) =
      posKostantCounit A (posKostantExclDegIncl A i 0 x) := by
  exact_mod_cast (by
    rw [intCast_posKostantCounit, intCast_posKostantCounit, coe_posKostantExclDegWeylConjLinear,
      coe_posKostantExclDegIncl]
    exact counit_serreWeylUEAEquiv A i (x : SerreUEA A) :
    ((posKostantCounit A (posKostantExclDegWeylConjLinear A hdiag i (by simp) x) : ℤ) : ℚ) =
      ((posKostantCounit A (posKostantExclDegIncl A i 0 x) : ℤ) : ℚ))

/-- `posKostantExclDegWeylSymmLinear` preserves `posKostantCounit`. -/
@[simp]
theorem posKostantCounit_weylSymmLinear (hdiag : ∀ j, A j j = 2) (i : B)
    (x : posKostantExclDeg A i 0) :
    posKostantCounit A (posKostantExclDegWeylSymmLinear A hdiag i (by simp) x) =
      posKostantCounit A (posKostantExclDegIncl A i 0 x) := by
  exact_mod_cast (by
    rw [intCast_posKostantCounit, intCast_posKostantCounit, coe_posKostantExclDegWeylSymmLinear,
      coe_posKostantExclDegIncl]
    exact counit_serreWeylUEAEquiv_symm A i (x : SerreUEA A) :
    ((posKostantCounit A (posKostantExclDegWeylSymmLinear A hdiag i (by simp) x) : ℤ) : ℚ) =
      ((posKostantCounit A (posKostantExclDegIncl A i 0 x) : ℤ) : ℚ))

/-- Graded comultiplication formula for `posKostantEPow A i n`. -/
theorem posKostantComulComponent_epow (i : B) (n₁ n₂ : ℕ) :
    posKostantComulComponent A (n₁ • Finsupp.single i 1) (n₂ • Finsupp.single i 1)
        ⟨(posKostantEPow A i (n₁ + n₂) : posKostantSubring A), by
          rw [← add_smul]; exact (posKostantEPow A i (n₁ + n₂)).2⟩ =
      posKostantEPow A i n₁ ⊗ₜ[ℤ] posKostantEPow A i n₂ := by
  apply posKostantDegTensorMap_injective A (n₁ • Finsupp.single i 1) (n₂ • Finsupp.single i 1)
  rw [posKostantDegTensorMap_comulComponent, posKostantDegTensorMap_tmul]
  have h1 : (((⟨(posKostantEPow A i (n₁ + n₂) : posKostantSubring A), by
        rw [← add_smul]; exact (posKostantEPow A i (n₁ + n₂)).2⟩ :
        posKostantDeg A (n₁ • Finsupp.single i 1 + n₂ • Finsupp.single i 1)) :
        posKostantSubring A) : SerreUEA A) =
      Associative.dividedPower (n₁ + n₂) (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) :=
    coe_posKostantEPow A i (n₁ + n₂)
  rw [show ((⟨(posKostantEPow A i (n₁ + n₂) : posKostantSubring A), by
        rw [← add_smul]; exact (posKostantEPow A i (n₁ + n₂)).2⟩ :
        posKostantDeg A (n₁ • Finsupp.single i 1 + n₂ • Finsupp.single i 1)) : SerreUEA A) =
      Associative.dividedPower (n₁ + n₂) (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) from h1,
    coe_posKostantEPow, coe_posKostantEPow,
    comul_dividedPower_ι_serreE, map_sum, Finset.sum_eq_single (n₁, n₂)]
  · rw [TensorProduct.map_tmul,
      serreUEAProj_of_mem A (dividedPower_ι_serreE_mem_serreUEADeg A i n₁),
      serreUEAProj_of_mem A (dividedPower_ι_serreE_mem_serreUEADeg A i n₂)]
  · intro p hp_mem hp_ne
    rw [TensorProduct.map_tmul]
    have hp1 : p.1 ≠ n₁ := fun h1 ↦ hp_ne (by
      have hsum := Finset.mem_antidiagonal.mp hp_mem
      rw [h1] at hsum; exact Prod.ext h1 (by omega))
    have hne : natToIntRootDeg (p.1 • Finsupp.single i 1) ≠
        natToIntRootDeg (n₁ • Finsupp.single i 1) := by
      intro heq; apply hp1
      have := DFunLike.congr_fun (natToIntRootDeg_injective heq) i
      simpa using this
    rw [serreUEAProj_of_mem_ne A (dividedPower_ι_serreE_mem_serreUEADeg A i p.1) hne,
      TensorProduct.zero_tmul]
  · intro habs; exact absurd (Finset.mem_antidiagonal.mpr (rfl : n₁ + n₂ = n₁ + n₂)) habs

/-- Graded antipode formula for `posKostantEPow A i n`. -/
theorem posKostantAntipodeComponent_epow (i : B) (n : ℕ) :
    posKostantAntipodeComponent A (n • Finsupp.single i 1) (posKostantEPow A i n) =
      (-1 : ℤ) ^ n • posKostantEPow A i n := by
  apply posKostantDegVal_injective A (n • Finsupp.single i 1)
  rw [posKostantDegVal_apply, posKostantDegVal_apply, coe_posKostantAntipodeComponent,
    coe_zsmul_posKostantDeg, coe_posKostantEPow]
  have hant : HopfAlgebra.antipode ℚ
      (Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))) =
      UniversalEnvelopingAlgebra.antipode ℚ
        (Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i))) := rfl
  rw [hant, UniversalEnvelopingAlgebra.antipode_dividedPower, UniversalEnvelopingAlgebra.antipode_ι,
    Associative.dividedPower_def, Associative.dividedPower_def]
  have hneg : (-UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) ^ n =
      (-1 : ℚ) ^ n • UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i) ^ n := by
    rw [← neg_one_smul ℚ (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)),
      smul_pow]
  rw [hneg, smul_comm]
  norm_cast

end WeylConjugation

end AlgebraicGeometry.Parahoric
