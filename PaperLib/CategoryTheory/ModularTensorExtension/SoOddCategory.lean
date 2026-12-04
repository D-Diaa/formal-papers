/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Linear
public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddDecomp

/-!
# Rigid Braided Pivotal Spherical Category of Specialized Spinor Tensor Powers

This file constructs the `ℂ`-linear monoidal category `SoOddCat r k hr hk` whose objects are
nonnegative integers `n` representing the spinor tensor powers $S^{\otimes n}$ of
$U_q(\mathfrak{so}_{2r+1})$ specialized at the root of unity
$s_0 = \exp(\pi i / (4(k + 2r - 1)))$, and whose morphisms `SoOddMor r k m n` are complex
intertwiners arising as specializations of pole-free regular morphisms over
`SoOddRegAt (soOddRootVal r k)`.

Main results:
1. `Category.{0}`, `Preadditive`, `Linear ℂ`, `MonoidalCategory`, `MonoidalPreadditive`, and
   `MonoidalLinear ℂ` instances on `SoOddCat r k hr hk`.
2. `BraidedCategory` instance induced by `spinorPowBraid` conjugated by `spinorPowAddIso`.
3. Base-change and coherence lemmas for `spinorPowAddIso`, `spinorPowZeroIso`, and
   `spinorPowCastIso` supporting the rigid, pivotal, and spherical structures in `SoOddPivotal`.

-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory BraidedCategory TauCeti
open scoped Matrix Kronecker

section BaseChangeHelpers

private lemma ringHom_map_unit_inv {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (u : Rˣ) :
    φ ((u⁻¹ : Rˣ) : R) = (((Units.map φ.toMonoidHom u)⁻¹ : R'ˣ) : R') := by
  have h := Units.coe_map φ.toMonoidHom u⁻¹
  rw [map_inv] at h
  exact h.symm

/-- Base-change compatibility of `spinorPowAddIso`. -/
lemma spinorPowAddIso_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (r : ℕ) (s : Rˣ) (a b : ℕ) :
    (spinorPowAddIso r R s a b).toMatrix.map φ =
      (spinorPowAddIso r R' (Units.map φ.toMonoidHom s) a b).toMatrix := by
  ext y x
  simp only [Matrix.map_apply, spinorPowAddIso_toMatrix]
  split_ifs <;> simp

/-- Base-change compatibility of `spinorPowAddIsoInv`. -/
lemma spinorPowAddIsoInv_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (r : ℕ) (s : Rˣ) (a b : ℕ) :
    (spinorPowAddIsoInv r R s a b).toMatrix.map φ =
      (spinorPowAddIsoInv r R' (Units.map φ.toMonoidHom s) a b).toMatrix := by
  ext y x
  simp only [Matrix.map_apply, spinorPowAddIsoInv_toMatrix]
  split_ifs <;> simp

/-- Base-change compatibility of `spinorPowZeroIso`. -/
lemma spinorPowZeroIso_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (r : ℕ) (s : Rˣ) :
    (spinorPowZeroIso r R s).toMatrix.map φ =
      (spinorPowZeroIso r R' (Units.map φ.toMonoidHom s)).toMatrix := by
  ext y x; simp

/-- Base-change compatibility of `spinorPowZeroIsoInv`. -/
lemma spinorPowZeroIsoInv_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (r : ℕ) (s : Rˣ) :
    (spinorPowZeroIsoInv r R s).toMatrix.map φ =
      (spinorPowZeroIsoInv r R' (Units.map φ.toMonoidHom s)).toMatrix := by
  ext y x; simp

private lemma spinorPowBraidInv_baseChange {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (r : ℕ) (s : Rˣ) (a b : ℕ) :
    (spinorPowBraidInv r R s a b).toMatrix.map φ =
      (spinorPowBraidInv r R' (Units.map φ.toMonoidHom s) a b).toMatrix := by
  let s' := Units.map φ.toMonoidHom s
  let A := (spinorPowBraid r R s a b).toMatrix
  let B := (spinorPowBraidInv r R s a b).toMatrix
  let A' := (spinorPowBraid r R' s' a b).toMatrix
  let B' := (spinorPowBraidInv r R' s' a b).toMatrix
  have hAB : A * B = 1 := congrArg SoOddQHom.toMatrix (spinorPowBraid_comp_inv r R s a b)
  have hBA' : B' * A' = 1 := congrArg SoOddQHom.toMatrix (spinorPowBraidInv_comp r R' s' a b)
  have hAmap : A.map φ = A' := spinorPowBraid_baseChange φ r a b
  let ιB := (Fin b → Fin r → Bool) × (Fin a → Fin r → Bool)
  let ιA := (Fin a → Fin r → Bool) × (Fin b → Fin r → Bool)
  have hone : (1 : Matrix ιB ιB R).map φ = (1 : Matrix ιB ιB R') :=
    Matrix.map_one φ (map_zero φ) (map_one φ)
  calc B.map φ = (1 : Matrix ιA ιA R') * B.map φ := (Matrix.one_mul _).symm
    _ = (B' * A') * B.map φ := by rw [hBA']
    _ = B' * (A.map φ * B.map φ) := by rw [Matrix.mul_assoc, hAmap]
    _ = B' * (A * B).map φ := by rw [← Matrix.map_mul]
    _ = B' * (1 : Matrix ιB ιB R') := by rw [hAB, hone]
    _ = B' := Matrix.mul_one _

private lemma finAppend_piCongr_eq {a b c : ℕ} {α : Type}
    (x : Fin ((a + b) + c) → α) :
    let e := Equiv.piCongrLeft' (fun _ ↦ α) (finCongr (Nat.add_assoc a b c))
    (finAppendEquiv a (b + c) α).symm (e x) =
      (((finAppendEquiv a b α).symm ((finAppendEquiv (a + b) c α).symm x).1).1,
        finAppendEquiv b c α
          (((finAppendEquiv a b α).symm ((finAppendEquiv (a + b) c α).symm x).1).2,
            ((finAppendEquiv (a + b) c α).symm x).2)) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · change x ((finCongr (Nat.add_assoc a b c)).symm (Fin.castAdd (b + c) j)) =
      x (Fin.castAdd c (Fin.castAdd b j))
    congr 1
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · simp only [finAppendEquiv_symm_apply, finAppendEquiv_apply, Fin.append_left]
      have h1 : (finCongr (Nat.add_assoc a b c)).symm (Fin.natAdd a (Fin.castAdd c k)) =
          Fin.castAdd c (Fin.natAdd a k) := by ext; simp
      change x ((finCongr (Nat.add_assoc a b c)).symm (Fin.natAdd a (Fin.castAdd c k))) = _
      rw [h1]
    · simp only [finAppendEquiv_symm_apply, finAppendEquiv_apply, Fin.append_right]
      have h1 : (finCongr (Nat.add_assoc a b c)).symm (Fin.natAdd a (Fin.natAdd b k)) =
          Fin.natAdd (a + b) k := by ext; simp; omega
      change x ((finCongr (Nat.add_assoc a b c)).symm (Fin.natAdd a (Fin.natAdd b k))) = _
      rw [h1]

/-- Composition of two `spinorPowCastIso` casts. -/
lemma spinorPowCastIso_comp {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) :
    (spinorPowCastIso r R s h2).comp (spinorPowCastIso r R s h1) =
      spinorPowCastIso r R s (h1.trans h2) := by
  subst h1; subst h2; ext y x; simp [Matrix.one_apply]

/-- Reflexive `spinorPowCastIso` equals `SoOddQHom.id`. -/
lemma spinorPowCastIso_refl {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} (a : ℕ) :
    spinorPowCastIso r R s (rfl : a = a) = SoOddQHom.id (SoOddQMod.spinorPow r R s a) := by
  ext y x; simp [Matrix.one_apply]

private lemma spinorPowTensorHom_castIso {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    spinorPowTensorHom (spinorPowCastIso r R s ha) (spinorPowCastIso r R s hb) =
      spinorPowCastIso r R s (congrArg₂ (· + ·) ha hb) := by
  subst ha; subst hb
  rw [spinorPowCastIso_refl, spinorPowCastIso_refl, spinorPowCastIso_refl, spinorPowTensorHom_id]

/-- Associativity coherence linking `spinorPowCastIso`, `spinorPowAddIso`, and `tensorAssoc`. -/
lemma spinorPowCastIso_comp_addIso_assoc {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (a b c : ℕ) :
    (spinorPowCastIso r R s (Nat.add_assoc a b c)).comp
      ((spinorPowAddIso r R s (a + b) c).comp
        (SoOddQHom.tensorHom (spinorPowAddIso r R s a b) (SoOddQHom.id _))) =
    (spinorPowAddIso r R s a (b + c)).comp
      ((SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowAddIso r R s b c)).comp
        (SoOddQHom.tensorAssoc (SoOddQMod.spinorPow r R s a)
          (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s c))) := by
  ext y x
  let eL : (((Fin a → Fin r → Bool) × (Fin b → Fin r → Bool)) ×
      (Fin c → Fin r → Bool)) ≃
      (Fin (a + (b + c)) → Fin r → Bool) :=
    ((Equiv.prodCongr (finAppendEquiv a b _) (Equiv.refl _)).trans
      (finAppendEquiv (a + b) c _)).trans
      (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr (Nat.add_assoc a b c)))
  let eR : (((Fin a → Fin r → Bool) × (Fin b → Fin r → Bool)) ×
      (Fin c → Fin r → Bool)) ≃
      (Fin (a + (b + c)) → Fin r → Bool) :=
    ((Equiv.prodAssoc _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (finAppendEquiv b c _))).trans
      (finAppendEquiv a (b + c) _)
  have he : eL x = eR x := by
    apply (finAppendEquiv a (b + c) _).symm.injective
    have h1 := finAppend_piCongr_eq (a := a) (b := b) (c := c)
      (finAppendEquiv (a + b) c _ (finAppendEquiv a b _ x.1, x.2))
    simpa [eL, eR] using h1
  have hL : ((spinorPowCastIso r R s (Nat.add_assoc a b c)).comp
      ((spinorPowAddIso r R s (a + b) c).comp
        (SoOddQHom.tensorHom (spinorPowAddIso r R s a b) (SoOddQHom.id _)))).toMatrix y x =
      if y = eL x then 1 else 0 := by
    simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
      spinorPowCastIso_toMatrix, spinorPowAddIso_toMatrix, Matrix.mul_apply]
    rw [Finset.sum_eq_single (finAppendEquiv (a + b) c _ (finAppendEquiv a b _ x.1, x.2))]
    · rw [Finset.sum_eq_single (finAppendEquiv a b _ x.1, x.2)]
      · simp only [Matrix.kroneckerMap_apply, spinorPowAddIso_toMatrix, Matrix.one_apply,
          ↓reduceIte, mul_one, eL, Equiv.trans_apply, Equiv.prodCongr_apply]
        rfl
      · intro z _ hz
        have hne : finAppendEquiv (a + b) c _ (finAppendEquiv a b _ x.1, x.2) ≠
            finAppendEquiv (a + b) c _ z :=
          fun h ↦ hz ((finAppendEquiv (a + b) c _).injective h).symm
        simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
      by_cases hw : z = finAppendEquiv (a + b) c _ w
      · have hne : w ≠ (finAppendEquiv a b _ x.1, x.2) := fun h ↦ hz (by rw [hw, h])
        by_cases h1 : w.1 = finAppendEquiv a b _ x.1
        · have h2 : w.2 ≠ x.2 := fun h2 ↦ hne (Prod.ext h1 h2)
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h2, ↓reduceIte, mul_zero]
        · simp only [Matrix.kroneckerMap_apply, spinorPowAddIso_toMatrix, h1, ↓reduceIte,
            zero_mul, mul_zero]
      · simp only [hw, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hR : ((spinorPowAddIso r R s a (b + c)).comp
      ((SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowAddIso r R s b c)).comp
        (SoOddQHom.tensorAssoc (SoOddQMod.spinorPow r R s a)
          (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s c)))).toMatrix y x =
      if y = eR x then 1 else 0 := by
    simp only [SoOddQHom.comp_toMatrix, SoOddQHom.tensorHom_toMatrix, SoOddQHom.id_toMatrix,
      spinorPowAddIso_toMatrix, SoOddQHom.tensorAssoc_toMatrix, Matrix.mul_apply]
    rw [Finset.sum_eq_single (x.1.1, finAppendEquiv b c _ (x.1.2, x.2))]
    · rw [Finset.sum_eq_single (x.1.1, (x.1.2, x.2))]
      · simp only [Matrix.kroneckerMap_apply, spinorPowAddIso_toMatrix, Matrix.one_apply,
          ↓reduceIte, mul_one, eR, Equiv.trans_apply, Equiv.prodAssoc_apply,
          Equiv.prodCongr_apply, Prod.map_apply]
        rfl
      · intro z _ hz
        simp only [hz, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
      by_cases hw : w = (x.1.1, (x.1.2, x.2))
      · subst hw
        have hne : z ≠ (x.1.1, finAppendEquiv b c _ (x.1.2, x.2)) := hz
        by_cases h1 : z.1 = x.1.1
        · have h2 : z.2 ≠ finAppendEquiv b c _ (x.1.2, x.2) := fun h2 ↦ hne (Prod.ext h1 h2)
          simp only [Matrix.kroneckerMap_apply, spinorPowAddIso_toMatrix, h2, ↓reduceIte,
            mul_zero, zero_mul]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h1, ↓reduceIte, zero_mul]
      · simp only [hw, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hL, hR, he]

/-- Left-unit coherence linking `spinorPowCastIso`, `spinorPowAddIso`, and `tensorOneLeft`. -/
lemma spinorPowCastIso_comp_addIso_zero_left {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (a : ℕ) :
    (spinorPowCastIso r R s (Nat.zero_add a)).comp (spinorPowAddIso r R s 0 a) =
      (SoOddQHom.tensorOneLeft (SoOddQMod.spinorPow r R s a)).comp
        (SoOddQHom.tensorHom (spinorPowZeroIso r R s) (SoOddQHom.id _)) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, spinorPowCastIso_toMatrix, spinorPowAddIso_toMatrix,
    SoOddQHom.tensorOneLeft_toMatrix, SoOddQHom.tensorHom_toMatrix,
    SoOddQHom.id_toMatrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single (finAppendEquiv 0 a _ x)]
  · rw [Finset.sum_eq_single (PUnit.unit, x.2)]
    · have h1 : Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr (Nat.zero_add a))
          (finAppendEquiv 0 a _ x) = x.2 := by
        ext j c
        change finAppendEquiv 0 a _ x ((finCongr (Nat.zero_add a)).symm j) c = x.2 j c
        have hj : (finCongr (Nat.zero_add a)).symm j = Fin.natAdd 0 j := by ext; simp
        rw [hj, finAppendEquiv_apply, Fin.append_right]
      simp only [h1, Matrix.kroneckerMap_apply, spinorPowZeroIso_toMatrix, Matrix.one_apply,
        ↓reduceIte, mul_one]
    · intro z _ hz
      by_cases h2 : z.2 = x.2
      · exfalso; exact hz (Prod.ext (Subsingleton.elim _ _) h2)
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h2, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; simp only [hz, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Right-unit coherence linking `spinorPowCastIso`, `spinorPowAddIso`, and `tensorOneRight`. -/
lemma spinorPowCastIso_comp_addIso_zero_right {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (a : ℕ) :
    (spinorPowCastIso r R s (Nat.add_zero a)).comp (spinorPowAddIso r R s a 0) =
      (SoOddQHom.tensorOneRight (SoOddQMod.spinorPow r R s a)).comp
        (SoOddQHom.tensorHom (SoOddQHom.id _) (spinorPowZeroIso r R s)) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, spinorPowCastIso_toMatrix, spinorPowAddIso_toMatrix,
    SoOddQHom.tensorOneRight_toMatrix, SoOddQHom.tensorHom_toMatrix,
    SoOddQHom.id_toMatrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single (finAppendEquiv a 0 _ x)]
  · rw [Finset.sum_eq_single (x.1, PUnit.unit)]
    · have h1 : Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr (Nat.add_zero a))
          (finAppendEquiv a 0 _ x) = x.1 := by
        ext j c
        change finAppendEquiv a 0 _ x ((finCongr (Nat.add_zero a)).symm j) c = x.1 j c
        have hj : (finCongr (Nat.add_zero a)).symm j = Fin.castAdd 0 j := by ext; simp
        rw [hj, finAppendEquiv_apply, Fin.append_left]
      simp only [h1, Matrix.kroneckerMap_apply, spinorPowZeroIso_toMatrix, Matrix.one_apply,
        ↓reduceIte, mul_one]
    · intro z _ hz
      by_cases h1 : z.1 = x.1
      · exfalso; exact hz (Prod.ext h1 (Subsingleton.elim _ _))
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h1, ↓reduceIte,
          zero_mul, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; simp only [hz, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

end BaseChangeHelpers

/-! ### 1. Category, Preadditive, and `ℂ`-Linear Structure on `SoOddCat` -/

/-- Objects of the specialized spinor tensor-power category $\mathcal{C}(r, k)$ for
$U_q(\mathfrak{so}_{2r+1})$ at $s_0 = \exp(\pi i / (4(k + 2r - 1)))$, indexed by the tensor power
exponent $n \in \mathbb{N}$ representing $S^{\otimes n}$. -/
@[ext]
structure SoOddCat (r k : ℕ) (hr : 2 ≤ r) (hk : 1 ≤ k) : Type where
  /-- Tensor power exponent $n$ representing $S^{\otimes n}$. -/
  len : ℕ

/-- Morphisms in `SoOddCat r k hr hk`: specialized complex $U_q(\mathfrak{so}_{2r+1})$-intertwiners
$S^{\otimes m} \to S^{\otimes n}$ admitting a pole-free regular lift at `soOddRootVal r k`. -/
@[ext]
structure SoOddMor (r k m n : ℕ) : Type where
  /-- Underlying specialized complex $U_q$-intertwiner. -/
  hom : SoOddQHom (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) m)
    (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) n)
  /-- Witness that `hom` arises as the evaluation of a pole-free regular intertwiner. -/
  hasReg : ∃ f_reg : SoOddQHom
    (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) m)
    (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n),
    soOddEvRoot f_reg = hom

/-- Constructor wrapping a pole-free regular morphism into `SoOddMor`. -/
noncomputable def SoOddMor.ofReg {r k m n : ℕ}
    (f_reg : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) m)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)) :
    SoOddMor r k m n :=
  ⟨soOddEvRoot f_reg, f_reg, rfl⟩

@[simp]
lemma SoOddMor.ofReg_hom {r k m n : ℕ}
    (f_reg : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) m)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n)) :
    (SoOddMor.ofReg f_reg).hom = soOddEvRoot f_reg := rfl

section AlgebraicInstances

variable {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}

noncomputable instance SoOddMor.instZero {m n : ℕ} : Zero (SoOddMor r k m n) where
  zero := ⟨SoOddQHom.zero _ _, SoOddQHom.zero _ _, soOddEvRoot_zero⟩

noncomputable instance SoOddMor.instAdd {m n : ℕ} : Add (SoOddMor r k m n) where
  add f g := ⟨f.hom.add g.hom, by
    obtain ⟨fr, hfr⟩ := f.hasReg
    obtain ⟨gr, hgr⟩ := g.hasReg
    exact ⟨fr.add gr, by rw [soOddEvRoot_add, hfr, hgr]⟩⟩

noncomputable instance SoOddMor.instNeg {m n : ℕ} : Neg (SoOddMor r k m n) where
  neg f := ⟨f.hom.neg, by
    obtain ⟨fr, hfr⟩ := f.hasReg
    exact ⟨fr.neg, by rw [soOddEvRoot_neg, hfr]⟩⟩

noncomputable instance SoOddMor.instSub {m n : ℕ} : Sub (SoOddMor r k m n) where
  sub f g := f + (-g)

noncomputable instance SoOddMor.instSMul {m n : ℕ} : SMul ℂ (SoOddMor r k m n) where
  smul z f := ⟨SoOddQHom.smul z f.hom, by
    obtain ⟨fr, hfr⟩ := f.hasReg
    exact ⟨SoOddQHom.smul (soOddRegConst (soOddRootVal r k) z) fr, by
      rw [soOddEvRoot_smul, soOddRegConst_evAt, hfr]⟩⟩

@[simp] lemma SoOddMor.zero_hom {m n : ℕ} :
    (0 : SoOddMor r k m n).hom = SoOddQHom.zero _ _ := rfl

@[simp] lemma SoOddMor.add_hom {m n : ℕ} (f g : SoOddMor r k m n) :
    (f + g).hom = f.hom.add g.hom := rfl

@[simp] lemma SoOddMor.neg_hom {m n : ℕ} (f : SoOddMor r k m n) :
    (-f).hom = f.hom.neg := rfl

@[simp] lemma SoOddMor.sub_hom {m n : ℕ} (f g : SoOddMor r k m n) :
    (f - g).hom = f.hom.add g.hom.neg := rfl

@[simp] lemma SoOddMor.smul_hom {m n : ℕ} (z : ℂ) (f : SoOddMor r k m n) :
    (z • f).hom = SoOddQHom.smul z f.hom := rfl

noncomputable instance SoOddMor.instAddCommGroup {m n : ℕ} : AddCommGroup (SoOddMor r k m n) where
  add_assoc a b c := by apply SoOddMor.ext; ext y x; simp [add_assoc]
  zero_add a := by apply SoOddMor.ext; ext y x; simp
  add_zero a := by apply SoOddMor.ext; ext y x; simp
  add_comm a b := by apply SoOddMor.ext; ext y x; simp [add_comm]
  neg_add_cancel a := by apply SoOddMor.ext; ext y x; simp
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance SoOddMor.instModule {m n : ℕ} : Module ℂ (SoOddMor r k m n) where
  one_smul f := by apply SoOddMor.ext; ext y x; simp
  mul_smul a b f := by apply SoOddMor.ext; ext y x; simp [mul_assoc]
  smul_zero a := by apply SoOddMor.ext; ext y x; simp
  smul_add a f g := by apply SoOddMor.ext; ext y x; simp [mul_add]
  add_smul a b f := by apply SoOddMor.ext; ext y x; simp [add_mul]
  zero_smul f := by apply SoOddMor.ext; ext y x; simp

noncomputable instance SoOddCat.instCategory : Category.{0} (SoOddCat r k hr hk) where
  Hom a b := SoOddMor r k a.len b.len
  id a := ⟨SoOddQHom.id _, SoOddQHom.id _, soOddEvRoot_id⟩
  comp f g := ⟨g.hom.comp f.hom, by
    obtain ⟨fr, hfr⟩ := f.hasReg
    obtain ⟨gr, hgr⟩ := g.hasReg
    exact ⟨gr.comp fr, by rw [soOddEvRoot_comp, hfr, hgr]⟩⟩
  id_comp f := by apply SoOddMor.ext; exact SoOddQHom.comp_id f.hom
  comp_id f := by apply SoOddMor.ext; exact SoOddQHom.id_comp f.hom
  assoc f g h := by apply SoOddMor.ext; exact (SoOddQHom.comp_assoc h.hom g.hom f.hom).symm

@[simp]
lemma SoOddCat.id_hom (a : SoOddCat r k hr hk) :
    (𝟙 a : a ⟶ a).hom =
      SoOddQHom.id (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a.len) := rfl

@[simp]
lemma SoOddCat.comp_hom {a b c : SoOddCat r k hr hk} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

noncomputable instance SoOddCat.instPreadditive : Preadditive (SoOddCat r k hr hk) where
  homGroup a b := inferInstanceAs (AddCommGroup (SoOddMor r k a.len b.len))
  add_comp _ _ _ f f' g := by apply SoOddMor.ext; exact SoOddQHom.comp_add g.hom f.hom f'.hom
  comp_add _ _ _ f g g' := by apply SoOddMor.ext; exact SoOddQHom.add_comp g.hom g'.hom f.hom

noncomputable instance SoOddCat.instLinear : Linear ℂ (SoOddCat r k hr hk) where
  homModule a b := inferInstanceAs (Module ℂ (SoOddMor r k a.len b.len))
  smul_comp _ _ _ c f g := by apply SoOddMor.ext; exact SoOddQHom.comp_smul c g.hom f.hom
  comp_smul _ _ _ f c g := by apply SoOddMor.ext; exact SoOddQHom.smul_comp c g.hom f.hom

end AlgebraicInstances

/-! ### 2. Monoidal Structure on `SoOddCat` -/

section MonoidalStructure

variable {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}

/-- Cast isomorphism `⟨a⟩ ≅ ⟨b⟩` in `SoOddCat r k hr hk` for `a = b`. -/
noncomputable def soOddCatCastIso {a b : ℕ} (h : a = b) :
    (⟨a⟩ : SoOddCat r k hr hk) ≅ ⟨b⟩ where
  hom := ⟨spinorPowCastIso r ℂ (soOddRootUnit r k) h,
    spinorPowCastIso r _ _ h, soOddEvRoot_castIso h⟩
  inv := ⟨spinorPowCastIso r ℂ (soOddRootUnit r k) h.symm,
    spinorPowCastIso r _ _ h.symm, soOddEvRoot_castIso h.symm⟩
  hom_inv_id := by
    apply SoOddMor.ext
    exact spinorPowCastIso_comp_symm r ℂ (soOddRootUnit r k) h.symm
  inv_hom_id := by
    apply SoOddMor.ext
    exact spinorPowCastIso_comp_symm r ℂ (soOddRootUnit r k) h

@[simp]
lemma soOddCatCastIso_hom_hom {a b : ℕ} (h : a = b) :
    (soOddCatCastIso (hr := hr) (hk := hk) h).hom.hom =
      spinorPowCastIso r ℂ (soOddRootUnit r k) h := rfl

@[simp]
lemma soOddCatCastIso_inv_hom {a b : ℕ} (h : a = b) :
    (soOddCatCastIso (hr := hr) (hk := hk) h).inv.hom =
      spinorPowCastIso r ℂ (soOddRootUnit r k) h.symm := rfl

/-- Tensor product morphism in `SoOddCat r k hr hk`. -/
noncomputable def soOddTensorHomMor {a₁ a₂ b₁ b₂ : SoOddCat r k hr hk}
    (f : a₁ ⟶ a₂) (g : b₁ ⟶ b₂) :
    (⟨a₁.len + b₁.len⟩ : SoOddCat r k hr hk) ⟶ ⟨a₂.len + b₂.len⟩ :=
  ⟨spinorPowTensorHom f.hom g.hom, by
    obtain ⟨fr, hfr⟩ := f.hasReg
    obtain ⟨gr, hgr⟩ := g.hasReg
    exact ⟨spinorPowTensorHom fr gr, by rw [soOddEvRoot_tensorHom, hfr, hgr]⟩⟩

noncomputable instance SoOddCat.instMonoidalCategoryStruct :
    MonoidalCategoryStruct (SoOddCat r k hr hk) where
  tensorObj a b := ⟨a.len + b.len⟩
  tensorUnit := ⟨0⟩
  tensorHom f g := soOddTensorHomMor f g
  whiskerLeft a _ _ g := soOddTensorHomMor (𝟙 a) g
  whiskerRight f b := soOddTensorHomMor f (𝟙 b)
  associator a b c := soOddCatCastIso (Nat.add_assoc a.len b.len c.len)
  leftUnitor a := soOddCatCastIso (Nat.zero_add a.len)
  rightUnitor a := soOddCatCastIso (Nat.add_zero a.len)

@[simp]
lemma SoOddCat.tensorObj_len (a b : SoOddCat r k hr hk) : (a ⊗ b).len = a.len + b.len := rfl

@[simp]
lemma SoOddCat.tensorUnit_len : (𝟙_ (SoOddCat r k hr hk)).len = 0 := rfl

@[simp]
lemma SoOddCat.tensorHom_hom {a₁ a₂ b₁ b₂ : SoOddCat r k hr hk}
    (f : a₁ ⟶ a₂) (g : b₁ ⟶ b₂) :
    (f ⊗ₘ g).hom = spinorPowTensorHom f.hom g.hom := rfl

@[simp]
lemma SoOddCat.whiskerLeft_hom (a : SoOddCat r k hr hk) {b₁ b₂ : SoOddCat r k hr hk}
    (g : b₁ ⟶ b₂) :
    (a ◁ g).hom = spinorPowTensorHom (SoOddQHom.id _) g.hom := rfl

@[simp]
lemma SoOddCat.whiskerRight_hom {a₁ a₂ : SoOddCat r k hr hk} (f : a₁ ⟶ a₂)
    (b : SoOddCat r k hr hk) :
    (f ▷ b).hom = spinorPowTensorHom f.hom (SoOddQHom.id _) := rfl

@[simp]
lemma SoOddCat.associator_hom_hom (a b c : SoOddCat r k hr hk) :
    (α_ a b c).hom.hom = spinorPowCastIso r ℂ (soOddRootUnit r k)
      (Nat.add_assoc a.len b.len c.len) := rfl

@[simp]
lemma SoOddCat.associator_inv_hom (a b c : SoOddCat r k hr hk) :
    (α_ a b c).inv.hom = spinorPowCastIso r ℂ (soOddRootUnit r k)
      (Nat.add_assoc a.len b.len c.len).symm := rfl

@[simp]
lemma SoOddCat.leftUnitor_hom_hom (a : SoOddCat r k hr hk) :
    (λ_ a).hom.hom = spinorPowCastIso r ℂ (soOddRootUnit r k) (Nat.zero_add a.len) := rfl

@[simp]
lemma SoOddCat.leftUnitor_inv_hom (a : SoOddCat r k hr hk) :
    (λ_ a).inv.hom = spinorPowCastIso r ℂ (soOddRootUnit r k) (Nat.zero_add a.len).symm := rfl

@[simp]
lemma SoOddCat.rightUnitor_hom_hom (a : SoOddCat r k hr hk) :
    (ρ_ a).hom.hom = spinorPowCastIso r ℂ (soOddRootUnit r k) (Nat.add_zero a.len) := rfl

@[simp]
lemma SoOddCat.rightUnitor_inv_hom (a : SoOddCat r k hr hk) :
    (ρ_ a).inv.hom = spinorPowCastIso r ℂ (soOddRootUnit r k) (Nat.add_zero a.len).symm := rfl

private lemma spinorPowTensorHom_assoc_nat {R : Type*} [CommRing R] {s : Rˣ}
    {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (f₁ : SoOddQHom (SoOddQMod.spinorPow r R s a₁) (SoOddQMod.spinorPow r R s a₂))
    (f₂ : SoOddQHom (SoOddQMod.spinorPow r R s b₁) (SoOddQMod.spinorPow r R s b₂))
    (f₃ : SoOddQHom (SoOddQMod.spinorPow r R s c₁) (SoOddQMod.spinorPow r R s c₂)) :
    (spinorPowCastIso r R s (Nat.add_assoc a₂ b₂ c₂)).comp
      (spinorPowTensorHom (spinorPowTensorHom f₁ f₂) f₃) =
    (spinorPowTensorHom f₁ (spinorPowTensorHom f₂ f₃)).comp
      (spinorPowCastIso r R s (Nat.add_assoc a₁ b₁ c₁)) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, spinorPowCastIso_toMatrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single ((Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
    (finCongr (Nat.add_assoc a₂ b₂ c₂))).symm y)]
  · rw [Finset.sum_eq_single (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
      (finCongr (Nat.add_assoc a₁ b₁ c₁)) x)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, mul_one,
        spinorPowTensorHom_toMatrix]
      have hy := finAppend_piCongr_eq (a := a₂) (b := b₂) (c := c₂)
        ((Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
          (finCongr (Nat.add_assoc a₂ b₂ c₂))).symm y)
      dsimp only at hy
      rw [Equiv.apply_symm_apply] at hy
      have hx := finAppend_piCongr_eq (a := a₁) (b := b₁) (c := c₁) x
      rw [hy, hx]
      simp only [Equiv.symm_apply_apply]
      ring
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz
    have hne : y ≠ Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
        (finCongr (Nat.add_assoc a₂ b₂ c₂)) z := fun h ↦ hz (by
      have h' := congrArg (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
        (finCongr (Nat.add_assoc a₂ b₂ c₂))).symm h
      rw [Equiv.symm_apply_apply] at h'
      exact h'.symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma spinorPowTensorHom_leftUnitor_nat {R : Type*} [CommRing R] {s : Rˣ}
    {a b : ℕ} (f : SoOddQHom (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s b)) :
    (spinorPowCastIso r R s (Nat.zero_add b)).comp
      (spinorPowTensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s 0)) f) =
    f.comp (spinorPowCastIso r R s (Nat.zero_add a)) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, spinorPowCastIso_toMatrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single ((Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
    (finCongr (Nat.zero_add b))).symm y)]
  · rw [Finset.sum_eq_single (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
      (finCongr (Nat.zero_add a)) x)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, mul_one,
        spinorPowTensorHom_toMatrix, SoOddQHom.id_toMatrix, Matrix.one_apply,
        Subsingleton.elim ((finAppendEquiv 0 b _).symm _).1 ((finAppendEquiv 0 a _).symm x).1]
      have h1 : ∀ {n : ℕ} (z : Fin n → Fin r → Bool),
          ((finAppendEquiv 0 n _).symm ((Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
            (finCongr (Nat.zero_add n))).symm z)).2 = z := by
        intro n z; ext j c
        have hj : Fin.natAdd 0 j = (finCongr (Nat.zero_add n)).symm j := by ext; simp
        change ((Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
          (finCongr (Nat.zero_add n))).symm z) (Fin.natAdd 0 j) c = z j c
        rw [hj]; simp [Equiv.piCongrLeft']
      have h2 : ∀ {n : ℕ} (w : Fin (0 + n) → Fin r → Bool),
          Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr (Nat.zero_add n)) w =
            ((finAppendEquiv 0 n _).symm w).2 := by
        intro n w; ext j c
        have hj : (finCongr (Nat.zero_add n)).symm j = Fin.natAdd 0 j := by ext; simp
        change w ((finCongr (Nat.zero_add n)).symm j) c = w (Fin.natAdd 0 j) c
        rw [hj]
      rw [h1, h2]
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz
    have hne : y ≠ Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
        (finCongr (Nat.zero_add b)) z := fun h ↦ hz (by
      have h' := congrArg (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
        (finCongr (Nat.zero_add b))).symm h
      rw [Equiv.symm_apply_apply] at h'
      exact h'.symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma spinorPowTensorHom_rightUnitor_nat {R : Type*} [CommRing R] {s : Rˣ}
    {a b : ℕ} (f : SoOddQHom (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s b)) :
    (spinorPowCastIso r R s (Nat.add_zero b)).comp
      (spinorPowTensorHom f (SoOddQHom.id (SoOddQMod.spinorPow r R s 0))) =
    f.comp (spinorPowCastIso r R s (Nat.add_zero a)) := by
  ext y x
  simp only [SoOddQHom.comp_toMatrix, spinorPowCastIso_toMatrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single ((Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
    (finCongr (Nat.add_zero b))).symm y)]
  · rw [Finset.sum_eq_single (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
      (finCongr (Nat.add_zero a)) x)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, mul_one,
        spinorPowTensorHom_toMatrix, SoOddQHom.id_toMatrix, Matrix.one_apply,
        Subsingleton.elim ((finAppendEquiv b 0 _).symm _).2 ((finAppendEquiv a 0 _).symm x).2]
      have h1 : ∀ {n : ℕ} (z : Fin n → Fin r → Bool),
          ((finAppendEquiv n 0 _).symm ((Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
            (finCongr (Nat.add_zero n))).symm z)).1 = z := by
        intro n z; ext j c; rfl
      have h2 : ∀ {n : ℕ} (w : Fin (n + 0) → Fin r → Bool),
          Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr (Nat.add_zero n)) w =
            ((finAppendEquiv n 0 _).symm w).1 := by
        intro n w; ext j c; rfl
      rw [h1, h2]
    · intro z _ hz; simp only [hz, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz
    have hne : y ≠ Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
        (finCongr (Nat.add_zero b)) z := fun h ↦ hz (by
      have h' := congrArg (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
        (finCongr (Nat.add_zero b))).symm h
      rw [Equiv.symm_apply_apply] at h'
      exact h'.symm)
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

noncomputable instance SoOddCat.instMonoidalCategory :
    MonoidalCategory (SoOddCat r k hr hk) :=
  .ofTensorHom
    (id_tensorHom_id := fun a b ↦ by
      apply SoOddMor.ext; exact spinorPowTensorHom_id)
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
      apply SoOddMor.ext; exact spinorPowTensorHom_comp g₁.hom f₁.hom g₂.hom f₂.hom)
    (associator_naturality := fun f₁ f₂ f₃ ↦ by
      apply SoOddMor.ext
      exact spinorPowTensorHom_assoc_nat f₁.hom f₂.hom f₃.hom)
    (leftUnitor_naturality := fun f ↦ by
      apply SoOddMor.ext; exact spinorPowTensorHom_leftUnitor_nat f.hom)
    (rightUnitor_naturality := fun f ↦ by
      apply SoOddMor.ext; exact spinorPowTensorHom_rightUnitor_nat f.hom)
    (pentagon := fun W X Y Z ↦ by
      apply SoOddMor.ext
      simp only [SoOddCat.comp_hom, SoOddCat.tensorHom_hom, SoOddCat.id_hom,
        SoOddCat.associator_hom_hom]
      rw [← spinorPowCastIso_refl W.len, ← spinorPowCastIso_refl Z.len,
        spinorPowTensorHom_castIso, spinorPowTensorHom_castIso,
        spinorPowCastIso_comp, spinorPowCastIso_comp, spinorPowCastIso_comp])
    (triangle := fun X Y ↦ by
      apply SoOddMor.ext
      simp only [SoOddCat.comp_hom, SoOddCat.tensorHom_hom, SoOddCat.id_hom,
        SoOddCat.associator_hom_hom, SoOddCat.leftUnitor_hom_hom, SoOddCat.rightUnitor_hom_hom]
      rw [← spinorPowCastIso_refl X.len, ← spinorPowCastIso_refl Y.len,
        spinorPowTensorHom_castIso, spinorPowTensorHom_castIso, spinorPowCastIso_comp])

noncomputable instance SoOddCat.instMonoidalPreadditive :
    MonoidalPreadditive (SoOddCat r k hr hk) where
  whiskerLeft_zero := by intros; apply SoOddMor.ext; exact spinorPowTensorHom_zero_right _
  zero_whiskerRight := by intros; apply SoOddMor.ext; exact spinorPowTensorHom_zero_left _
  whiskerLeft_add f g := by
    apply SoOddMor.ext; exact spinorPowTensorHom_add_right _ f.hom g.hom
  add_whiskerRight f g := by
    apply SoOddMor.ext; exact spinorPowTensorHom_add_left f.hom g.hom _

noncomputable instance SoOddCat.instMonoidalLinear :
    MonoidalLinear ℂ (SoOddCat r k hr hk) where
  whiskerLeft_smul _ _ _ c f := by
    apply SoOddMor.ext
    exact spinorPowTensorHom_smul_right c _ f.hom
  smul_whiskerRight c _ _ f _ := by
    apply SoOddMor.ext
    exact spinorPowTensorHom_smul_left c f.hom _

end MonoidalStructure

/-! ### 3. Braided Structure on `SoOddCat` -/

section BraidedStructure

variable {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}

/-- Conjugated braiding $S^{\otimes(a+b)} \xrightarrow{\sim} S^{\otimes(b+a)}$ matching `⊗` in
`SoOddCat`. -/
def spinorPowCatBraid (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ) :
    SoOddQHom (SoOddQMod.spinorPow r R s (a + b)) (SoOddQMod.spinorPow r R s (b + a)) :=
  (spinorPowAddIso r R s b a).comp ((spinorPowBraid r R s a b).comp (spinorPowAddIsoInv r R s a b))

/-- Inverse conjugated braiding $S^{\otimes(b+a)} \xrightarrow{\sim} S^{\otimes(a+b)}$. -/
def spinorPowCatBraidInv (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ) :
    SoOddQHom (SoOddQMod.spinorPow r R s (b + a)) (SoOddQMod.spinorPow r R s (a + b)) :=
  (spinorPowAddIso r R s a b).comp
    ((spinorPowBraidInv r R s a b).comp (spinorPowAddIsoInv r R s b a))

/-- Defining formula for `spinorPowCatBraid`. -/
lemma spinorPowCatBraid_def (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ) :
    spinorPowCatBraid r R s a b =
      (spinorPowAddIso r R s b a).comp
        ((spinorPowBraid r R s a b).comp (spinorPowAddIsoInv r R s a b)) := rfl

/-- Defining formula for `spinorPowCatBraidInv`. -/
lemma spinorPowCatBraidInv_def (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (a b : ℕ) :
    spinorPowCatBraidInv r R s a b =
      (spinorPowAddIso r R s a b).comp
        ((spinorPowBraidInv r R s a b).comp (spinorPowAddIsoInv r R s b a)) := rfl

/-- Base-change evaluation of `spinorPowCatBraid` at `soOddRootVal r k`. -/
lemma soOddEvRoot_catBraid (a b : ℕ) :
    soOddEvRoot (spinorPowCatBraid r (SoOddRegAt (soOddRootVal r k))
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a b) =
    spinorPowCatBraid r ℂ (soOddRootUnit r k) a b := by
  ext y x
  rw [soOddEvRoot_toMatrix]
  unfold spinorPowCatBraid
  simp only [SoOddQHom.comp_toMatrix, Matrix.map_mul]
  have h1 := spinorPowAddIso_map (soOddEvAt (soOddRootVal r k)).toRingHom r
    (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b a
  have h2 := spinorPowBraid_baseChange (soOddEvAt (soOddRootVal r k)).toRingHom r
    (s := soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a b
  have h3 := spinorPowAddIsoInv_map (soOddEvAt (soOddRootVal r k)).toRingHom r
    (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a b
  change (((spinorPowAddIso r _ _ b a).toMatrix.map (soOddEvAt (soOddRootVal r k)).toRingHom) *
      (((spinorPowBraid r _ _ a b).toMatrix.map (soOddEvAt (soOddRootVal r k)).toRingHom) *
        ((spinorPowAddIsoInv r _ _ a b).toMatrix.map
          (soOddEvAt (soOddRootVal r k)).toRingHom))) y x = _
  rw [h1, h2, h3]
  have hu : Units.map (soOddEvAt (soOddRootVal r k)).toRingHom.toMonoidHom
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) = soOddRootUnit r k :=
    soOddRegXUnit_map_evAt _ _
  rw [hu]

/-- Base-change evaluation of `spinorPowCatBraidInv` at `soOddRootVal r k`. -/
lemma soOddEvRoot_catBraidInv (a b : ℕ) :
    soOddEvRoot (spinorPowCatBraidInv r (SoOddRegAt (soOddRootVal r k))
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a b) =
    spinorPowCatBraidInv r ℂ (soOddRootUnit r k) a b := by
  ext y x
  rw [soOddEvRoot_toMatrix]
  unfold spinorPowCatBraidInv
  simp only [SoOddQHom.comp_toMatrix, Matrix.map_mul]
  have h1 := spinorPowAddIso_map (soOddEvAt (soOddRootVal r k)).toRingHom r
    (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a b
  have h2 := spinorPowBraidInv_baseChange (soOddEvAt (soOddRootVal r k)).toRingHom r
    (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a b
  have h3 := spinorPowAddIsoInv_map (soOddEvAt (soOddRootVal r k)).toRingHom r
    (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b a
  change (((spinorPowAddIso r _ _ a b).toMatrix.map (soOddEvAt (soOddRootVal r k)).toRingHom) *
      (((spinorPowBraidInv r _ _ a b).toMatrix.map (soOddEvAt (soOddRootVal r k)).toRingHom) *
        ((spinorPowAddIsoInv r _ _ b a).toMatrix.map
          (soOddEvAt (soOddRootVal r k)).toRingHom))) y x = _
  rw [h1, h2, h3]
  have hu : Units.map (soOddEvAt (soOddRootVal r k)).toRingHom.toMonoidHom
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) = soOddRootUnit r k :=
    soOddRegXUnit_map_evAt _ _
  rw [hu]

/-- Defining equality expanding `spinorPowTensorHom` via `spinorPowAddIso` and `tensorHom`. -/
lemma spinorPowTensorHom_eq_addIso_comp {R : Type*} [CommRing R] {s : Rˣ}
    {a₁ a₂ b₁ b₂ : ℕ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s a₁) (SoOddQMod.spinorPow r R s a₂))
    (g : SoOddQHom (SoOddQMod.spinorPow r R s b₁) (SoOddQMod.spinorPow r R s b₂)) :
    (spinorPowAddIso r R s a₂ b₂).comp
      ((SoOddQHom.tensorHom f g).comp (spinorPowAddIsoInv r R s a₁ b₁)) =
      spinorPowTensorHom f g := rfl

/-- Functoriality of `SoOddQHom.tensorHom` with respect to composition. -/
lemma spinorPowTensorHom_comp_tensorHom_eq {R : Type*} [CommRing R] {s : Rˣ}
    {I₁ I₂ I₃ J₁ J₂ J₃ : Type} [Fintype I₁] [Fintype I₂] [Fintype I₃]
    [Fintype J₁] [Fintype J₂] [Fintype J₃]
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq I₃]
    [DecidableEq J₁] [DecidableEq J₂] [DecidableEq J₃]
    {M₁ : SoOddQMod r R s I₁} {M₂ : SoOddQMod r R s I₂} {M₃ : SoOddQMod r R s I₃}
    {N₁ : SoOddQMod r R s J₁} {N₂ : SoOddQMod r R s J₂} {N₃ : SoOddQMod r R s J₃}
    (f₂ : SoOddQHom M₂ M₃) (f₁ : SoOddQHom M₁ M₂)
    (g₂ : SoOddQHom N₂ N₃) (g₁ : SoOddQHom N₁ N₂) :
    (SoOddQHom.tensorHom f₂ g₂).comp (SoOddQHom.tensorHom f₁ g₁) =
      SoOddQHom.tensorHom (f₂.comp f₁) (g₂.comp g₁) := by
  apply SoOddQHom.ext
  exact (Matrix.mul_kronecker_mul f₂.toMatrix f₁.toMatrix g₂.toMatrix g₁.toMatrix).symm

/-- Braiding isomorphism `a ⊗ b ≅ b ⊗ a` in `SoOddCat r k hr hk`. -/
noncomputable def spinorPowCatBraidIso (a b : SoOddCat r k hr hk) :
    a ⊗ b ≅ b ⊗ a where
  hom := ⟨spinorPowCatBraid r ℂ (soOddRootUnit r k) a.len b.len,
    spinorPowCatBraid r _ _ a.len b.len, soOddEvRoot_catBraid a.len b.len⟩
  inv := ⟨spinorPowCatBraidInv r ℂ (soOddRootUnit r k) a.len b.len,
    spinorPowCatBraidInv r _ _ a.len b.len, soOddEvRoot_catBraidInv a.len b.len⟩
  hom_inv_id := by
    apply SoOddMor.ext
    unfold spinorPowCatBraid spinorPowCatBraidInv
    simp only [SoOddCat.comp_hom, SoOddCat.id_hom]
    rw [SoOddQHom.comp_assoc, SoOddQHom.comp_assoc,
      ← SoOddQHom.comp_assoc (spinorPowAddIsoInv _ _ _ _ _), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp, ← SoOddQHom.comp_assoc (spinorPowBraidInv _ _ _ _ _),
      spinorPowBraidInv_comp, SoOddQHom.id_comp, spinorPowAddIso_comp_inv]; rfl
  inv_hom_id := by
    apply SoOddMor.ext
    unfold spinorPowCatBraid spinorPowCatBraidInv
    simp only [SoOddCat.comp_hom, SoOddCat.id_hom]
    rw [SoOddQHom.comp_assoc, SoOddQHom.comp_assoc,
      ← SoOddQHom.comp_assoc (spinorPowAddIsoInv _ _ _ _ _), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp, ← SoOddQHom.comp_assoc (spinorPowBraid _ _ _ _ _),
      spinorPowBraid_comp_inv, SoOddQHom.id_comp, spinorPowAddIso_comp_inv]; rfl

private lemma spinorPowCatBraid_hexagon_forward {R : Type*} [CommRing R] {s : Rˣ}
    (a b c : ℕ) :
    (spinorPowCastIso r R s (Nat.add_assoc b c a)).comp
      ((spinorPowCatBraid r R s a (b + c)).comp
        (spinorPowCastIso r R s (Nat.add_assoc a b c))) =
    (spinorPowTensorHom (SoOddQHom.id _) (spinorPowCatBraid r R s a c)).comp
      ((spinorPowCastIso r R s (Nat.add_assoc b a c)).comp
        (spinorPowTensorHom (spinorPowCatBraid r R s a b) (SoOddQHom.id _))) := by
  let A := SoOddQMod.spinorPow r R s a
  let B := SoOddQMod.spinorPow r R s b
  let C := SoOddQMod.spinorPow r R s c
  let eL := (spinorPowAddIso r R s (a + b) c).comp
    (SoOddQHom.tensorHom (spinorPowAddIso r R s a b) (SoOddQHom.id C))
  let eLInv := (SoOddQHom.tensorHom (spinorPowAddIsoInv r R s a b) (SoOddQHom.id C)).comp
    (spinorPowAddIsoInv r R s (a + b) c)
  have heL : eL.comp eLInv = SoOddQHom.id _ := by
    dsimp only [eL, eLInv]
    rw [SoOddQHom.comp_assoc, ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom _ _),
      spinorPowTensorHom_comp_tensorHom_eq, spinorPowAddIso_comp_inv, SoOddQHom.id_comp]
    have hid : SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s (a + b)))
        (SoOddQHom.id C) = SoOddQHom.id _ := by apply SoOddQHom.ext; exact Matrix.one_kronecker_one
    rw [hid, SoOddQHom.id_comp, spinorPowAddIso_comp_inv]
  suffices h :
      ((spinorPowCastIso r R s (Nat.add_assoc b c a)).comp
        ((spinorPowCatBraid r R s a (b + c)).comp
          (spinorPowCastIso r R s (Nat.add_assoc a b c)))).comp eL =
      ((spinorPowTensorHom (SoOddQHom.id _) (spinorPowCatBraid r R s a c)).comp
        ((spinorPowCastIso r R s (Nat.add_assoc b a c)).comp
          (spinorPowTensorHom (spinorPowCatBraid r R s a b) (SoOddQHom.id _)))).comp eL by
    have h2 := congrArg (fun f ↦ f.comp eLInv) h
    simpa only [SoOddQHom.comp_assoc, heL, SoOddQHom.comp_id] using h2
  let φ := (spinorPowAddIso r R s b (c + a)).comp
    (SoOddQHom.tensorHom (SoOddQHom.id B) (spinorPowAddIso r R s c a))
  have h1 : (spinorPowCastIso r R s (Nat.add_assoc a b c)).comp eL =
      (spinorPowAddIso r R s a (b + c)).comp
        ((SoOddQHom.tensorHom (SoOddQHom.id A) (spinorPowAddIso r R s b c)).comp
          (SoOddQHom.tensorAssoc A B C)) :=
    spinorPowCastIso_comp_addIso_assoc a b c
  have hhex := spinorPowBraid_hexagon_right r R s a b c
  -- Cancel outer `addIso` on the left using `φ ∘ tensorAssoc B C A`
  have hLHS : ((spinorPowCastIso r R s (Nat.add_assoc b c a)).comp
      ((spinorPowCatBraid r R s a (b + c)).comp
        (spinorPowCastIso r R s (Nat.add_assoc a b c)))).comp eL =
      φ.comp ((SoOddQHom.tensorAssoc B C A).comp
        (((SoOddQHom.tensorHom (spinorPowAddIsoInv r R s b c) (SoOddQHom.id A)).comp
          ((spinorPowBraid r R s a (b + c)).comp
            (SoOddQHom.tensorHom (SoOddQHom.id A) (spinorPowAddIso r R s b c)))).comp
          (SoOddQHom.tensorAssoc A B C))) := by
    rw [SoOddQHom.comp_assoc, SoOddQHom.comp_assoc, h1]
    unfold spinorPowCatBraid
    simp only [SoOddQHom.comp_assoc]
    rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r R s a (b + c)), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp]
    have hassoc := spinorPowCastIso_comp_addIso_assoc (r := r) (R := R) (s := s) b c a
    have hstep : (spinorPowCastIso r R s (Nat.add_assoc b c a)).comp
        (spinorPowAddIso r R s (b + c) a) =
        φ.comp ((SoOddQHom.tensorAssoc B C A).comp
          (SoOddQHom.tensorHom (spinorPowAddIsoInv r R s b c) (SoOddQHom.id A))) := by
      have hid : (SoOddQHom.tensorHom (spinorPowAddIso r R s b c) (SoOddQHom.id A)).comp
          (SoOddQHom.tensorHom (spinorPowAddIsoInv r R s b c) (SoOddQHom.id A)) =
          SoOddQHom.id _ := by
        rw [spinorPowTensorHom_comp_tensorHom_eq, spinorPowAddIso_comp_inv, SoOddQHom.id_comp]
        apply SoOddQHom.ext; exact Matrix.one_kronecker_one
      calc (spinorPowCastIso r R s (Nat.add_assoc b c a)).comp (spinorPowAddIso r R s (b + c) a)
          = ((spinorPowCastIso r R s (Nat.add_assoc b c a)).comp
              (spinorPowAddIso r R s (b + c) a)).comp
              ((SoOddQHom.tensorHom (spinorPowAddIso r R s b c) (SoOddQHom.id A)).comp
                (SoOddQHom.tensorHom (spinorPowAddIsoInv r R s b c) (SoOddQHom.id A))) := by
            rw [hid, SoOddQHom.comp_id]
        _ = ((spinorPowCastIso r R s (Nat.add_assoc b c a)).comp
              ((spinorPowAddIso r R s (b + c) a).comp
                (SoOddQHom.tensorHom (spinorPowAddIso r R s b c) (SoOddQHom.id A)))).comp
              (SoOddQHom.tensorHom (spinorPowAddIsoInv r R s b c) (SoOddQHom.id A)) := by
            simp only [SoOddQHom.comp_assoc]
        _ = _ := by rw [hassoc]; simp only [φ, SoOddQHom.comp_assoc]; rfl
    rw [← SoOddQHom.comp_assoc (spinorPowCastIso r R s (Nat.add_assoc b c a)), hstep]
    simp only [SoOddQHom.comp_assoc]
  rw [hLHS, hhex]
  simp only [SoOddQHom.comp_assoc]
  -- Now match RHS
  have hR1 : (spinorPowTensorHom (spinorPowCatBraid r R s a b) (SoOddQHom.id C)).comp eL =
      ((spinorPowAddIso r R s (b + a) c).comp
        (SoOddQHom.tensorHom (spinorPowAddIso r R s b a) (SoOddQHom.id C))).comp
        (SoOddQHom.tensorHom (spinorPowBraid r R s a b) (SoOddQHom.id C)) := by
    dsimp only [eL]
    rw [← spinorPowTensorHom_eq_addIso_comp, spinorPowCatBraid_def]
    simp only [SoOddQHom.comp_assoc]
    rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r R s (a + b) c), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp, spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
    simp only [SoOddQHom.comp_assoc]
    rw [spinorPowAddIsoInv_comp, SoOddQHom.comp_id]
    have hsep : SoOddQHom.tensorHom ((spinorPowAddIso r R s b a).comp (spinorPowBraid r R s a b))
        (SoOddQHom.id C) =
        (SoOddQHom.tensorHom (spinorPowAddIso r R s b a) (SoOddQHom.id C)).comp
          (SoOddQHom.tensorHom (spinorPowBraid r R s a b) (SoOddQHom.id C)) := by
      rw [spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
    rw [hsep, ← SoOddQHom.comp_assoc]
  have hR2 : (spinorPowCastIso r R s (Nat.add_assoc b a c)).comp
      ((spinorPowAddIso r R s (b + a) c).comp
        (SoOddQHom.tensorHom (spinorPowAddIso r R s b a) (SoOddQHom.id C))) =
      (spinorPowAddIso r R s b (a + c)).comp
        ((SoOddQHom.tensorHom (SoOddQHom.id B) (spinorPowAddIso r R s a c)).comp
          (SoOddQHom.tensorAssoc B A C)) :=
    spinorPowCastIso_comp_addIso_assoc b a c
  have hcancel1 : (SoOddQHom.tensorAssoc B C A).comp
      (SoOddQHom.tensorAssocInv B C A) = SoOddQHom.id _ := SoOddQHom.tensorAssoc_comp_inv B C A
  have hcancel2 : (SoOddQHom.tensorAssocInv A B C).comp
      (SoOddQHom.tensorAssoc A B C) = SoOddQHom.id _ := SoOddQHom.tensorAssocInv_comp A B C
  simp only [φ, SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc (SoOddQHom.tensorAssoc B C A), hcancel1, SoOddQHom.id_comp,
    hcancel2, SoOddQHom.comp_id]
  symm
  dsimp only [A, B, C] at hR1 hR2
  rw [hR1, ← SoOddQHom.comp_assoc (spinorPowCastIso r R s (Nat.add_assoc b a c)), hR2]
  rw [← spinorPowTensorHom_eq_addIso_comp, spinorPowCatBraid_def]
  simp only [SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r R s b (a + c)), spinorPowAddIsoInv_comp,
    SoOddQHom.id_comp, ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom (SoOddQHom.id _) _),
    spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
  simp only [SoOddQHom.comp_assoc]
  rw [spinorPowAddIsoInv_comp, SoOddQHom.comp_id]
  have hsep2 : SoOddQHom.tensorHom (SoOddQHom.id B)
      ((spinorPowAddIso r R s c a).comp (spinorPowBraid r R s a c)) =
      (SoOddQHom.tensorHom (SoOddQHom.id B) (spinorPowAddIso r R s c a)).comp
        (SoOddQHom.tensorHom (SoOddQHom.id B) (spinorPowBraid r R s a c)) := by
    rw [spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
  dsimp only [B] at hsep2
  rw [hsep2]
  simp only [SoOddQHom.comp_assoc]
  rfl

private lemma spinorPowCatBraid_hexagon_reverse {R : Type*} [CommRing R] {s : Rˣ}
    (a b c : ℕ) :
    (spinorPowCastIso r R s (Nat.add_assoc c a b).symm).comp
      ((spinorPowCatBraid r R s (a + b) c).comp
        (spinorPowCastIso r R s (Nat.add_assoc a b c).symm)) =
    (spinorPowTensorHom (spinorPowCatBraid r R s a c) (SoOddQHom.id _)).comp
      ((spinorPowCastIso r R s (Nat.add_assoc a c b).symm).comp
        (spinorPowTensorHom (SoOddQHom.id _) (spinorPowCatBraid r R s b c))) := by
  let A := SoOddQMod.spinorPow r R s a
  let B := SoOddQMod.spinorPow r R s b
  let C := SoOddQMod.spinorPow r R s c
  let eL := (spinorPowAddIso r R s a (b + c)).comp
    (SoOddQHom.tensorHom (SoOddQHom.id A) (spinorPowAddIso r R s b c))
  let eLInv := (SoOddQHom.tensorHom (SoOddQHom.id A) (spinorPowAddIsoInv r R s b c)).comp
    (spinorPowAddIsoInv r R s a (b + c))
  have heL : eL.comp eLInv = SoOddQHom.id _ := by
    dsimp only [eL, eLInv]
    rw [SoOddQHom.comp_assoc, ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom _ _),
      spinorPowTensorHom_comp_tensorHom_eq, spinorPowAddIso_comp_inv, SoOddQHom.id_comp]
    have hid : SoOddQHom.tensorHom (SoOddQHom.id A)
        (SoOddQHom.id (SoOddQMod.spinorPow r R s (b + c))) = SoOddQHom.id _ := by
      apply SoOddQHom.ext; exact Matrix.one_kronecker_one
    rw [hid, SoOddQHom.id_comp, spinorPowAddIso_comp_inv]
  suffices h :
      ((spinorPowCastIso r R s (Nat.add_assoc c a b).symm).comp
        ((spinorPowCatBraid r R s (a + b) c).comp
          (spinorPowCastIso r R s (Nat.add_assoc a b c).symm))).comp eL =
      ((spinorPowTensorHom (spinorPowCatBraid r R s a c) (SoOddQHom.id _)).comp
        ((spinorPowCastIso r R s (Nat.add_assoc a c b).symm).comp
          (spinorPowTensorHom (SoOddQHom.id _) (spinorPowCatBraid r R s b c)))).comp eL by
    have h2 := congrArg (fun f ↦ f.comp eLInv) h
    simpa only [SoOddQHom.comp_assoc, heL, SoOddQHom.comp_id] using h2
  have hcastInv : ∀ (x y z : ℕ),
      (spinorPowCastIso r R s (Nat.add_assoc x y z).symm).comp
        ((spinorPowAddIso r R s x (y + z)).comp
          (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s x))
            (spinorPowAddIso r R s y z))) =
      ((spinorPowAddIso r R s (x + y) z).comp
        (SoOddQHom.tensorHom (spinorPowAddIso r R s x y)
          (SoOddQHom.id (SoOddQMod.spinorPow r R s z)))).comp
        (SoOddQHom.tensorAssocInv (SoOddQMod.spinorPow r R s x)
          (SoOddQMod.spinorPow r R s y) (SoOddQMod.spinorPow r R s z)) := fun x y z ↦ by
    have h0 := spinorPowCastIso_comp_addIso_assoc (r := r) (R := R) (s := s) x y z
    have h1 := congrArg (fun f ↦ (spinorPowCastIso r R s (Nat.add_assoc x y z).symm).comp
      (f.comp (SoOddQHom.tensorAssocInv (SoOddQMod.spinorPow r R s x)
        (SoOddQMod.spinorPow r R s y) (SoOddQMod.spinorPow r R s z)))) h0
    simp only [SoOddQHom.comp_assoc] at h1
    rw [← SoOddQHom.comp_assoc (spinorPowCastIso r R s (Nat.add_assoc x y z).symm),
      spinorPowCastIso_comp_symm, SoOddQHom.id_comp,
      SoOddQHom.tensorAssoc_comp_inv, SoOddQHom.comp_id] at h1
    rw [← SoOddQHom.comp_assoc] at h1
    exact h1.symm
  let ψ := (spinorPowAddIso r R s (c + a) b).comp
    (SoOddQHom.tensorHom (spinorPowAddIso r R s c a) (SoOddQHom.id B))
  have hhex := spinorPowBraid_hexagon_left r R s a b c
  have hLHS : ((spinorPowCastIso r R s (Nat.add_assoc c a b).symm).comp
      ((spinorPowCatBraid r R s (a + b) c).comp
        (spinorPowCastIso r R s (Nat.add_assoc a b c).symm))).comp eL =
      ψ.comp ((SoOddQHom.tensorAssocInv C A B).comp
        (((SoOddQHom.tensorHom (SoOddQHom.id C) (spinorPowAddIsoInv r R s a b)).comp
          ((spinorPowBraid r R s (a + b) c).comp
            (SoOddQHom.tensorHom (spinorPowAddIso r R s a b) (SoOddQHom.id C)))).comp
          (SoOddQHom.tensorAssocInv A B C))) := by
    rw [SoOddQHom.comp_assoc, SoOddQHom.comp_assoc, hcastInv a b c]
    rw [spinorPowCatBraid_def]
    simp only [SoOddQHom.comp_assoc]
    rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r R s (a + b) c), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp]
    have hstep : (spinorPowCastIso r R s (Nat.add_assoc c a b).symm).comp
        (spinorPowAddIso r R s c (a + b)) =
        ψ.comp ((SoOddQHom.tensorAssocInv C A B).comp
          (SoOddQHom.tensorHom (SoOddQHom.id C) (spinorPowAddIsoInv r R s a b))) := by
      have hid : (SoOddQHom.tensorHom (SoOddQHom.id C) (spinorPowAddIso r R s a b)).comp
          (SoOddQHom.tensorHom (SoOddQHom.id C) (spinorPowAddIsoInv r R s a b)) =
          SoOddQHom.id _ := by
        rw [spinorPowTensorHom_comp_tensorHom_eq, spinorPowAddIso_comp_inv, SoOddQHom.id_comp]
        apply SoOddQHom.ext; exact Matrix.one_kronecker_one
      calc (spinorPowCastIso r R s (Nat.add_assoc c a b).symm).comp
            (spinorPowAddIso r R s c (a + b))
          = ((spinorPowCastIso r R s (Nat.add_assoc c a b).symm).comp
              (spinorPowAddIso r R s c (a + b))).comp
              ((SoOddQHom.tensorHom (SoOddQHom.id C) (spinorPowAddIso r R s a b)).comp
                (SoOddQHom.tensorHom (SoOddQHom.id C) (spinorPowAddIsoInv r R s a b))) := by
            rw [hid, SoOddQHom.comp_id]
        _ = ((spinorPowCastIso r R s (Nat.add_assoc c a b).symm).comp
              ((spinorPowAddIso r R s c (a + b)).comp
                (SoOddQHom.tensorHom (SoOddQHom.id C) (spinorPowAddIso r R s a b)))).comp
              (SoOddQHom.tensorHom (SoOddQHom.id C) (spinorPowAddIsoInv r R s a b)) := by
            simp only [SoOddQHom.comp_assoc]
        _ = _ := by rw [hcastInv c a b]; simp only [ψ, SoOddQHom.comp_assoc]; rfl
    rw [← SoOddQHom.comp_assoc (spinorPowCastIso r R s (Nat.add_assoc c a b).symm), hstep]
    simp only [SoOddQHom.comp_assoc]
    rfl
  rw [hLHS, hhex]
  simp only [SoOddQHom.comp_assoc]
  have hR1 : (spinorPowTensorHom (SoOddQHom.id A) (spinorPowCatBraid r R s b c)).comp eL =
      ((spinorPowAddIso r R s a (c + b)).comp
        (SoOddQHom.tensorHom (SoOddQHom.id A) (spinorPowAddIso r R s c b))).comp
        (SoOddQHom.tensorHom (SoOddQHom.id A) (spinorPowBraid r R s b c)) := by
    dsimp only [eL]
    rw [← spinorPowTensorHom_eq_addIso_comp, spinorPowCatBraid_def]
    simp only [SoOddQHom.comp_assoc]
    rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r R s a (b + c)), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp, spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
    simp only [SoOddQHom.comp_assoc]
    rw [spinorPowAddIsoInv_comp, SoOddQHom.comp_id]
    have hsep : SoOddQHom.tensorHom (SoOddQHom.id A)
        ((spinorPowAddIso r R s c b).comp (spinorPowBraid r R s b c)) =
        (SoOddQHom.tensorHom (SoOddQHom.id A) (spinorPowAddIso r R s c b)).comp
          (SoOddQHom.tensorHom (SoOddQHom.id A) (spinorPowBraid r R s b c)) := by
      rw [spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
    rw [hsep, ← SoOddQHom.comp_assoc]
  have hcancel1 : (SoOddQHom.tensorAssocInv C A B).comp
      (SoOddQHom.tensorAssoc C A B) = SoOddQHom.id _ := SoOddQHom.tensorAssocInv_comp C A B
  have hcancel2 : (SoOddQHom.tensorAssoc A B C).comp
      (SoOddQHom.tensorAssocInv A B C) = SoOddQHom.id _ := SoOddQHom.tensorAssoc_comp_inv A B C
  simp only [ψ, SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc (SoOddQHom.tensorAssocInv C A B), hcancel1, SoOddQHom.id_comp,
    hcancel2, SoOddQHom.comp_id]
  symm
  dsimp only [A, B, C] at hR1
  rw [hR1, ← SoOddQHom.comp_assoc (spinorPowCastIso r R s (Nat.add_assoc a c b).symm),
    hcastInv a c b]
  rw [← spinorPowTensorHom_eq_addIso_comp, spinorPowCatBraid_def]
  simp only [SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r R s (a + c) b), spinorPowAddIsoInv_comp,
    SoOddQHom.id_comp, ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom _ (SoOddQHom.id _)),
    spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
  simp only [SoOddQHom.comp_assoc]
  rw [spinorPowAddIsoInv_comp, SoOddQHom.comp_id]
  have hsep2 : SoOddQHom.tensorHom ((spinorPowAddIso r R s c a).comp (spinorPowBraid r R s a c))
      (SoOddQHom.id B) =
      (SoOddQHom.tensorHom (spinorPowAddIso r R s c a) (SoOddQHom.id B)).comp
        (SoOddQHom.tensorHom (spinorPowBraid r R s a c) (SoOddQHom.id B)) := by
    rw [spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
  dsimp only [B] at hsep2
  rw [hsep2]
  simp only [SoOddQHom.comp_assoc]
  rfl

private lemma spinorPowCatBraidIso_hom_hom (a b : SoOddCat r k hr hk) :
    (spinorPowCatBraidIso a b).hom.hom =
      spinorPowCatBraid r ℂ (soOddRootUnit r k) a.len b.len := rfl

noncomputable instance SoOddCat.instBraidedCategory :
    BraidedCategory (SoOddCat r k hr hk) where
  braiding a b := spinorPowCatBraidIso a b
  braiding_naturality_left f b := by
    apply SoOddMor.ext
    rw [SoOddCat.comp_hom, SoOddCat.comp_hom, SoOddCat.whiskerRight_hom, SoOddCat.whiskerLeft_hom,
      spinorPowCatBraidIso_hom_hom, spinorPowCatBraidIso_hom_hom]
    rw [← spinorPowTensorHom_eq_addIso_comp, ← spinorPowTensorHom_eq_addIso_comp,
      spinorPowCatBraid_def, spinorPowCatBraid_def]
    simp only [SoOddQHom.comp_assoc]
    rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ _ _), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp, ← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ _ _),
      spinorPowAddIsoInv_comp, SoOddQHom.id_comp,
      ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom _ f.hom),
      spinorPowBraid_natural_left f.hom b.len]
    simp only [SoOddQHom.comp_assoc]
  braiding_naturality_right a _ _ g := by
    apply SoOddMor.ext
    rw [SoOddCat.comp_hom, SoOddCat.comp_hom, SoOddCat.whiskerLeft_hom, SoOddCat.whiskerRight_hom,
      spinorPowCatBraidIso_hom_hom, spinorPowCatBraidIso_hom_hom]
    rw [← spinorPowTensorHom_eq_addIso_comp, ← spinorPowTensorHom_eq_addIso_comp,
      spinorPowCatBraid_def, spinorPowCatBraid_def]
    simp only [SoOddQHom.comp_assoc]
    rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ _ _), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp, ← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ _ _),
      spinorPowAddIsoInv_comp, SoOddQHom.id_comp,
      ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom g.hom _),
      spinorPowBraid_natural_right g.hom a.len]
    simp only [SoOddQHom.comp_assoc]
  hexagon_forward a b c := by
    apply SoOddMor.ext
    have h := spinorPowCatBraid_hexagon_forward (r := r) (R := ℂ) (s := soOddRootUnit r k)
      a.len b.len c.len
    simp only [SoOddCat.comp_hom, SoOddCat.associator_hom_hom, SoOddCat.whiskerLeft_hom,
      SoOddCat.whiskerRight_hom, spinorPowCatBraidIso_hom_hom, SoOddQHom.comp_assoc]
    exact h
  hexagon_reverse a b c := by
    apply SoOddMor.ext
    have h := spinorPowCatBraid_hexagon_reverse (r := r) (R := ℂ) (s := soOddRootUnit r k)
      a.len b.len c.len
    simp only [SoOddCat.comp_hom, SoOddCat.associator_inv_hom, SoOddCat.whiskerLeft_hom,
      SoOddCat.whiskerRight_hom, spinorPowCatBraidIso_hom_hom, SoOddQHom.comp_assoc]
    exact h

@[simp]
lemma SoOddCat.braiding_hom_hom (a b : SoOddCat r k hr hk) :
    (β_ a b).hom.hom = spinorPowCatBraid r ℂ (soOddRootUnit r k) a.len b.len := rfl

@[simp]
lemma SoOddCat.braiding_inv_hom (a b : SoOddCat r k hr hk) :
    (β_ a b).inv.hom = spinorPowCatBraidInv r ℂ (soOddRootUnit r k) a.len b.len := rfl

end BraidedStructure


end CategoryTheory
