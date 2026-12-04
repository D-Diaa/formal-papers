module

public import PaperLib.NumberTheory.DiophantineApproximation.AbsoluteMinkowski
public import PaperLib.NumberTheory.DiophantineApproximation.ExteriorSquare
public import PaperLib.NumberTheory.DiophantineApproximation.PlaceExtension
public import PaperLib.NumberTheory.DiophantineApproximation.SubspaceWeight
public import TauCeti.NumberTheory.Height.Twisted.Determinant

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.LinearAlgebra.ExteriorPower.LinearForms

/-!
# Exterior Power Lifts, Sylvester–Franke Determinant, and Row Normalization

Provides the `q`-th exterior power linear-algebraic and twisted-height toolkit:

1. **General `q`-th exterior power & Sylvester–Franke theorem**: `extDim`, `extEquiv`, `extIdx`,
   `extPlucker`, `compoundMat`, and Sylvester–Franke `det_compoundMat`.
2. **`q`-th exterior twisted forms, weights, and row normalization**: `wedgeQForms`,
   `wedgeQWeights`, `deltaL_wedgeQ`, `twistedHeight_wedgeQ_extPlucker_le`, `rowNorm`,
   `wedgeQNormForms`, and height/determinant comparison bounds.
-/

public noncomputable section

open Finset Function Module Polynomial Set Set.powersetCard Submodule TauCeti
  TauCeti.GlobalNumberFields
open scoped BigOperators Matrix NumberField

namespace NumberField

universe u

private theorem finite_range_of_out_eq {α β : Type*} {S : Finset α} {f : α → β} {f₀ : β}
    (hf : ∀ v ∉ S, f v = f₀) : (Set.range f).Finite := by
  refine ((S.finite_toSet.image f).insert f₀).subset ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ∈ S
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inl (hf v hv)

/-! ### Section 1: General `q`-th exterior power and Sylvester–Franke determinant -/

section ExteriorPower

/-- Dimension `C(n, q)` of the `q`-th exterior power of an `n`-dimensional space. -/
def extDim (n q : ℕ) : ℕ := Fintype.card (powersetCard (Fin n) q)

theorem extDim_eq_choose (n q : ℕ) : extDim n q = n.choose q := by
  rw [extDim, Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin]

/-- Equivalence between `q`-element subsets of `Fin n` and `Fin (extDim n q)`. -/
def extEquiv (n q : ℕ) : powersetCard (Fin n) q ≃ Fin (extDim n q) :=
  Fintype.equivFin (powersetCard (Fin n) q)

/-- Increasing enumeration of the `q` indices in the `a`-th `q`-element subset of `Fin n`. -/
def extIdx (n q : ℕ) (a : Fin (extDim n q)) (r : Fin q) : Fin n :=
  ofFinEmbEquiv.symm ((extEquiv n q).symm a) r

theorem extIdx_eq (n q : ℕ) (a : Fin (extDim n q)) (r : Fin q) :
    extIdx n q a r = ofFinEmbEquiv.symm ((extEquiv n q).symm a) r := by rfl

theorem extIdx_strictMono (n q : ℕ) (a : Fin (extDim n q)) : StrictMono (extIdx n q a) :=
  (ofFinEmbEquiv.symm ((extEquiv n q).symm a)).strictMono

theorem extIdx_injective (n q : ℕ) (a : Fin (extDim n q)) : Function.Injective (extIdx n q a) :=
  (extIdx_strictMono n q a).injective

theorem extIdx_mem (n q : ℕ) (a : Fin (extDim n q)) (r : Fin q) :
    extIdx n q a r ∈ ((extEquiv n q).symm a).1 := by
  exact (mem_range_ofFinEmbEquiv_symm_iff_mem ((extEquiv n q).symm a) (extIdx n q a r)).mp
    ⟨r, rfl⟩

theorem extIdx_inj {n q : ℕ} {a b : Fin (extDim n q)} (h : extIdx n q a = extIdx n q b) :
    a = b := by
  have h1 : ofFinEmbEquiv.symm ((extEquiv n q).symm a) =
      ofFinEmbEquiv.symm ((extEquiv n q).symm b) := by
    ext r; exact congrArg Fin.val (congrFun h r)
  exact (extEquiv n q).symm.injective (ofFinEmbEquiv.symm.injective h1)

/-- Plücker coordinates of `q` vectors in `R^n`, indexed by `Fin (extDim n q)`. -/
def extPlucker {R : Type*} [CommRing R] {n q : ℕ} (x : Fin q → Fin n → R) :
    Fin (extDim n q) → R :=
  fun a ↦ plucker x ((extEquiv n q).symm a)

theorem extPlucker_apply {R : Type*} [CommRing R] {n q : ℕ} (x : Fin q → Fin n → R)
    (a : Fin (extDim n q)) :
    extPlucker x a = (Matrix.of fun r s ↦ x r (extIdx n q a s)).det := by
  rw [extPlucker, plucker_apply]; rfl

theorem extPlucker_map {R S : Type*} [CommRing R] [CommRing S] {n q : ℕ} (f : R →+* S)
    (x : Fin q → Fin n → R) (a : Fin (extDim n q)) :
    extPlucker (fun r i ↦ f (x r i)) a = f (extPlucker x a) := by
  rw [extPlucker, extPlucker, plucker_map]

theorem extPlucker_sum_smul {R : Type*} [CommRing R] {n q : ℕ} (A : Matrix (Fin q) (Fin q) R)
    (x : Fin q → Fin n → R) :
    extPlucker (fun r ↦ ∑ s, A r s • x s) = A.det • extPlucker x := by
  ext a
  simp only [extPlucker, Pi.smul_apply, smul_eq_mul, plucker_sum_smul]

theorem extPlucker_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R] {n q : ℕ}
    (x : Fin q → Fin n → R) :
    extPlucker x ≠ 0 ↔ LinearIndependent R x := by
  rw [← plucker_ne_zero_iff]
  constructor
  · intro h h0
    apply h; ext a; exact congrFun h0 ((extEquiv n q).symm a)
  · intro h h0
    apply h; ext s
    have := congrFun h0 (extEquiv n q s)
    simpa [extPlucker] using this

/-- The `q`-th compound matrix `⋀^q M` whose `(a, b)` entry is the `q × q` minor of `M` on rows
`extIdx n q a` and columns `extIdx n q b`. -/
def compoundMat {R : Type*} [CommRing R] {n : ℕ} (q : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (extDim n q)) (Fin (extDim n q)) R :=
  fun a b ↦ extPlucker (fun r ↦ M (extIdx n q a r)) b

theorem compoundMat_apply {R : Type*} [CommRing R] {n q : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (a b : Fin (extDim n q)) :
    compoundMat q M a b = (Matrix.of fun r s ↦ M (extIdx n q a r) (extIdx n q b s)).det :=
  extPlucker_apply _ _

theorem compoundMat_mul {R : Type*} [CommRing R] {n q : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    compoundMat q (A * B) = compoundMat q A * compoundMat q B := by
  ext a b
  rw [compoundMat_apply, Matrix.mul_apply]
  have hmat : (Matrix.of fun r s ↦ (A * B) (extIdx n q a r) (extIdx n q b s)) =
      (Matrix.of fun r k ↦ A (extIdx n q a r) k) *
        (Matrix.of fun s k ↦ B k (extIdx n q b s))ᵀ := by
    ext r s
    simp [Matrix.mul_apply]
  rw [hmat, det_mul_transpose_eq_sum_plucker_mul]
  rw [← (extEquiv n q).symm.sum_comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hL : plucker (fun r k ↦ A (extIdx n q a r) k) ((extEquiv n q).symm c) =
      compoundMat q A a c := by
    rw [compoundMat_apply, plucker_apply]; rfl
  have hR : plucker (fun s k ↦ B k (extIdx n q b s)) ((extEquiv n q).symm c) =
      compoundMat q B c b := by
    rw [compoundMat_apply, plucker_apply, ← Matrix.det_transpose]
    congr 1
  rw [hL, hR]

@[simp]
theorem compoundMat_one {R : Type*} [CommRing R] {n q : ℕ} :
    compoundMat q (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext a b
  rw [compoundMat_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    have hmat : (Matrix.of fun r s ↦ (1 : Matrix (Fin n) (Fin n) R)
        (extIdx n q a r) (extIdx n q a s)) = 1 := by
      ext r s
      simp [Matrix.one_apply, (extIdx_injective n q a).eq_iff]
    rw [hmat, Matrix.det_one, ite_eq_left rfl]
  · rw [ite_eq_right hab]
    have hne : ((extEquiv n q).symm a).1 ≠ ((extEquiv n q).symm b).1 := fun h ↦
      hab ((extEquiv n q).symm.injective (Subtype.ext h))
    have hnot : ¬ ((extEquiv n q).symm a).1 ⊆ ((extEquiv n q).symm b).1 := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub
        (by rw [((extEquiv n q).symm a).2, ((extEquiv n q).symm b).2]))
    obtain ⟨x, hxa, hxb⟩ := Finset.not_subset.mp hnot
    obtain ⟨r₀, hr₀⟩ :=
      (mem_range_ofFinEmbEquiv_symm_iff_mem ((extEquiv n q).symm a) x).mpr hxa
    refine Matrix.det_eq_zero_of_row_eq_zero r₀ fun s ↦ ?_
    simp only [Matrix.of_apply, Matrix.one_apply]
    have hne' : extIdx n q a r₀ ≠ extIdx n q b s := by
      intro heq
      have h1 : x = extIdx n q b s := hr₀.symm.trans heq
      exact hxb (h1 ▸ extIdx_mem n q b s)
    exact ite_eq_right hne'

theorem compoundMat_diagonal {R : Type*} [CommRing R] {n q : ℕ} (D : Fin n → R) :
    compoundMat q (Matrix.diagonal D) =
      Matrix.diagonal (fun a ↦ ∏ r : Fin q, D (extIdx n q a r)) := by
  ext a b
  rw [compoundMat_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    have hmat : (Matrix.of fun r s ↦ Matrix.diagonal D (extIdx n q a r) (extIdx n q a s)) =
        Matrix.diagonal (fun r ↦ D (extIdx n q a r)) := by
      ext r s
      simp [Matrix.diagonal_apply, (extIdx_injective n q a).eq_iff]
    rw [hmat, Matrix.det_diagonal, ite_eq_left rfl]
  · rw [ite_eq_right hab]
    have hne : ((extEquiv n q).symm a).1 ≠ ((extEquiv n q).symm b).1 := fun h ↦
      hab ((extEquiv n q).symm.injective (Subtype.ext h))
    have hnot : ¬ ((extEquiv n q).symm a).1 ⊆ ((extEquiv n q).symm b).1 := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub
        (by rw [((extEquiv n q).symm a).2, ((extEquiv n q).symm b).2]))
    obtain ⟨x, hxa, hxb⟩ := Finset.not_subset.mp hnot
    obtain ⟨r₀, hr₀⟩ :=
      (mem_range_ofFinEmbEquiv_symm_iff_mem ((extEquiv n q).symm a) x).mpr hxa
    refine Matrix.det_eq_zero_of_row_eq_zero r₀ fun s ↦ ?_
    simp only [Matrix.of_apply, Matrix.diagonal_apply]
    have hne' : extIdx n q a r₀ ≠ extIdx n q b s := by
      intro heq
      exact hxb ((hr₀.symm.trans heq) ▸ extIdx_mem n q b s)
    exact ite_eq_right hne'

/-- The `q`-th compound matrix of any transvection has determinant `1`. -/
theorem compoundMat_transvection_det {K : Type*} [Field K] {n q : ℕ}
    (t : Matrix.TransvectionStruct (Fin n) K) :
    (compoundMat q t.toMatrix).det = 1 := by
  classical
  let P : Fin (extDim n q) → Prop := fun a ↦ t.i ∈ ((extEquiv n q).symm a).1
  let e : {a // P a} ⊕ {a // ¬ P a} ≃ Fin (extDim n q) := Equiv.sumCompl P
  rw [← Matrix.det_reindex_self e.symm (compoundMat q t.toMatrix)]
  set B := Matrix.reindex e.symm e.symm (compoundMat q t.toMatrix)
  have hdiag : ∀ a : Fin (extDim n q), compoundMat q t.toMatrix a a = 1 := by
    intro a
    rw [compoundMat_apply]
    by_cases hi : t.i ∈ ((extEquiv n q).symm a).1
    · by_cases hj : t.j ∈ ((extEquiv n q).symm a).1
      · obtain ⟨r₁, hr₁⟩ :=
          (mem_range_ofFinEmbEquiv_symm_iff_mem ((extEquiv n q).symm a) t.i).mpr hi
        obtain ⟨r₂, hr₂⟩ :=
          (mem_range_ofFinEmbEquiv_symm_iff_mem ((extEquiv n q).symm a) t.j).mpr hj
        have hrne : r₁ ≠ r₂ := fun h ↦ t.hij (hr₁.symm.trans (h ▸ hr₂))
        have hmat : (Matrix.of fun r s ↦
            t.toMatrix (extIdx n q a r) (extIdx n q a s)) = Matrix.transvection r₁ r₂ t.c := by
          ext r s
          simp only [Matrix.of_apply, Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
            Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
            (extIdx_injective n q a).eq_iff]
          have hri : t.i = extIdx n q a r ↔ r₁ = r := by
            rw [← hr₁]; exact (extIdx_injective n q a).eq_iff
          have hsj : t.j = extIdx n q a s ↔ r₂ = s := by
            rw [← hr₂]; exact (extIdx_injective n q a).eq_iff
          simp [hri, hsj]
        rw [hmat, Matrix.det_transvection_of_ne _ _ hrne]
      · have hmat : (Matrix.of fun r s ↦ t.toMatrix (extIdx n q a r) (extIdx n q a s)) = 1 := by
          ext r s
          simp only [Matrix.of_apply, Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
            Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
            (extIdx_injective n q a).eq_iff]
          have hsj : t.j ≠ extIdx n q a s := fun h ↦ hj (h.symm ▸ extIdx_mem n q a s)
          simp [hsj]
        rw [hmat, Matrix.det_one]
    · have hmat : (Matrix.of fun r s ↦ t.toMatrix (extIdx n q a r) (extIdx n q a s)) = 1 := by
        ext r s
        simp only [Matrix.of_apply, Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
          Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
          (extIdx_injective n q a).eq_iff]
        have hri : t.i ≠ extIdx n q a r := fun h ↦ hi (h.symm ▸ extIdx_mem n q a r)
        simp [hri]
      rw [hmat, Matrix.det_one]
  have hoff : ∀ a b : Fin (extDim n q), a ≠ b → (¬ P a ∨ P b) →
      compoundMat q t.toMatrix a b = 0 := by
    intro a b hab hcond
    rw [compoundMat_apply]
    have hne : ((extEquiv n q).symm a).1 ≠ ((extEquiv n q).symm b).1 := fun h ↦
      hab ((extEquiv n q).symm.injective (Subtype.ext h))
    have hnot : ¬ ((extEquiv n q).symm a).1 ⊆ ((extEquiv n q).symm b).1 := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub
        (by rw [((extEquiv n q).symm a).2, ((extEquiv n q).symm b).2]))
    obtain ⟨x, hxa, hxb⟩ := Finset.not_subset.mp hnot
    have hxi : x ≠ t.i := by
      intro h
      subst h
      rcases hcond with hna | hpb
      · exact hna hxa
      · exact hxb hpb
    obtain ⟨r₀, hr₀⟩ :=
      (mem_range_ofFinEmbEquiv_symm_iff_mem ((extEquiv n q).symm a) x).mpr hxa
    refine Matrix.det_eq_zero_of_row_eq_zero r₀ fun s ↦ ?_
    simp only [Matrix.of_apply, Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    have hne1 : extIdx n q a r₀ ≠ extIdx n q b s := fun heq ↦
      hxb ((hr₀.symm.trans heq) ▸ extIdx_mem n q b s)
    have hne2 : t.i ≠ extIdx n q a r₀ := fun heq ↦ hxi (hr₀.symm.trans heq.symm)
    simp [hne1, hne2]
  have hblock : B = Matrix.fromBlocks (1 : Matrix {a // P a} {a // P a} K)
      (B.submatrix Sum.inl Sum.inr) 0 (1 : Matrix {a // ¬ P a} {a // ¬ P a} K) := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₁, Matrix.one_apply, e, Equiv.sumCompl_apply_inl]
        by_cases hab : a = b
        · subst hab; simp [hdiag a.1]
        · rw [ite_eq_right hab]
          exact hoff a.1 b.1 (fun h ↦ hab (Subtype.ext h)) (Or.inr b.2)
      | inr b => simp [Matrix.fromBlocks_apply₁₂]
    | inr a =>
      cases y with
      | inl b =>
        simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, e, Equiv.sumCompl_apply_inr,
          Equiv.sumCompl_apply_inl]
        have hne : a.1 ≠ b.1 := fun h ↦ a.2 (h ▸ b.2)
        exact hoff a.1 b.1 hne (Or.inl a.2)
      | inr b =>
        simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply, e, Equiv.sumCompl_apply_inr]
        by_cases hab : a = b
        · subst hab; simp [hdiag a.1]
        · rw [ite_eq_right hab]
          exact hoff a.1 b.1 (fun h ↦ hab (Subtype.ext h)) (Or.inl a.2)
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

/-- Number of `q`-element subsets of `Fin n` containing a fixed element `i : Fin n`. -/
theorem card_powersetCard_mem {n q : ℕ} (hq : 1 ≤ q) (i : Fin n) :
    (Finset.univ.filter (fun a : Fin (extDim n q) ↦ i ∈ ((extEquiv n q).symm a).1)).card =
      (n - 1).choose (q - 1) := by
  classical
  let s1 : Finset (Finset (Fin n)) := (Finset.univ.erase i).powersetCard (q - 1)
  let s2 : Finset (Fin (extDim n q)) :=
    Finset.univ.filter (fun a : Fin (extDim n q) ↦ i ∈ ((extEquiv n q).symm a).1)
  have hcard1 : s1.card = (n - 1).choose (q - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  rw [← hcard1]
  refine Finset.card_bij (fun a _ ↦ ((extEquiv n q).symm a).1.erase i) ?_ ?_ ?_
  · intro a ha
    have hmem : i ∈ ((extEquiv n q).symm a).1 := (Finset.mem_filter.mp ha).2
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem hmem, ((extEquiv n q).symm a).2]
  · intro a₁ ha₁ a₂ ha₂ h
    have h1 : i ∈ ((extEquiv n q).symm a₁).1 := (Finset.mem_filter.mp ha₁).2
    have h2 : i ∈ ((extEquiv n q).symm a₂).1 := (Finset.mem_filter.mp ha₂).2
    have heq : ((extEquiv n q).symm a₁).1 = ((extEquiv n q).symm a₂).1 := by
      rw [← Finset.insert_erase h1, h, Finset.insert_erase h2]
    exact (extEquiv n q).symm.injective (Subtype.ext heq)
  · intro t ht
    obtain ⟨htsub, htcard⟩ := Finset.mem_powersetCard.mp ht
    have hit : i ∉ t := fun h ↦ (Finset.mem_erase.mp (htsub h)).1 rfl
    have hcard : (insert i t).card = q := by
      rw [Finset.card_insert_of_notMem hit, htcard]; omega
    let s : powersetCard (Fin n) q := ⟨insert i t, hcard⟩
    refine ⟨extEquiv n q s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp [s]
    · simp [s, Finset.erase_insert hit]

theorem prod_extDim_prod {α : Type*} [CommMonoid α] {n q : ℕ} (hq : 1 ≤ q)
    (f : Fin n → α) :
    (∏ a : Fin (extDim n q), ∏ r : Fin q, f (extIdx n q a r)) =
      (∏ i : Fin n, f i) ^ (n - 1).choose (q - 1) := by
  classical
  have hinner (a : Fin (extDim n q)) :
      ∏ r : Fin q, f (extIdx n q a r) = ∏ i ∈ ((extEquiv n q).symm a).1, f i := by
    refine Finset.prod_bij (fun r _ ↦ extIdx n q a r) (fun r _ ↦ extIdx_mem n q a r)
      (fun _ _ _ _ h ↦ extIdx_injective n q a h) ?_ (fun _ _ ↦ rfl)
    intro i hi
    obtain ⟨r, hr⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem ((extEquiv n q).symm a) i).mpr hi
    exact ⟨r, Finset.mem_univ r, hr⟩
  simp_rw [hinner]
  calc ∏ a : Fin (extDim n q), ∏ i ∈ ((extEquiv n q).symm a).1, f i
      = ∏ a : Fin (extDim n q), ∏ i : Fin n, if i ∈ ((extEquiv n q).symm a).1 then f i else 1 := by
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = ∏ i : Fin n, ∏ a : Fin (extDim n q),
          if i ∈ ((extEquiv n q).symm a).1 then f i else 1 := Finset.prod_comm
    _ = ∏ i : Fin n, f i ^ (n - 1).choose (q - 1) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          card_powersetCard_mem hq i]
    _ = (∏ i : Fin n, f i) ^ (n - 1).choose (q - 1) := Finset.prod_pow _ _ _

theorem sum_extDim_sum {α : Type*} [AddCommMonoid α] {n q : ℕ} (hq : 1 ≤ q)
    (f : Fin n → α) :
    (∑ a : Fin (extDim n q), ∑ r : Fin q, f (extIdx n q a r)) =
      ((n - 1).choose (q - 1)) • (∑ i : Fin n, f i) := by
  classical
  have hinner (a : Fin (extDim n q)) :
      ∑ r : Fin q, f (extIdx n q a r) = ∑ i ∈ ((extEquiv n q).symm a).1, f i := by
    refine Finset.sum_bij (fun r _ ↦ extIdx n q a r) (fun r _ ↦ extIdx_mem n q a r)
      (fun _ _ _ _ h ↦ extIdx_injective n q a h) ?_ (fun _ _ ↦ rfl)
    intro i hi
    obtain ⟨r, hr⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem ((extEquiv n q).symm a) i).mpr hi
    exact ⟨r, Finset.mem_univ r, hr⟩
  simp_rw [hinner]
  calc ∑ a : Fin (extDim n q), ∑ i ∈ ((extEquiv n q).symm a).1, f i
      = ∑ a : Fin (extDim n q), ∑ i : Fin n, if i ∈ ((extEquiv n q).symm a).1 then f i else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ i : Fin n, ∑ a : Fin (extDim n q),
          if i ∈ ((extEquiv n q).symm a).1 then f i else 0 := Finset.sum_comm
    _ = ∑ i : Fin n, ((n - 1).choose (q - 1)) • f i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          card_powersetCard_mem hq i]
    _ = ((n - 1).choose (q - 1)) • (∑ i : Fin n, f i) := Finset.smul_sum.symm

/-- **Sylvester–Franke determinant identity**: for any invertible `n × n` matrix `M` over a field
and `1 ≤ q`, `det (compoundMat q M) = (det M) ^ C(n - 1, q - 1)`. -/
theorem det_compoundMat {K : Type*} [Field K] {n q : ℕ} (hq : 1 ≤ q)
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) :
    (compoundMat q M).det = M.det ^ (n - 1).choose (q - 1) := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun A ↦ (compoundMat q A).det = A.det ^ (n - 1).choose (q - 1)) M hM ?_ ?_ ?_
  · intro D _
    rw [compoundMat_diagonal, Matrix.det_diagonal, Matrix.det_diagonal, prod_extDim_prod hq]
  · intro t
    rw [compoundMat_transvection_det, Matrix.TransvectionStruct.det, one_pow]
  · intro A B _ _ hA hB
    rw [compoundMat_mul, Matrix.det_mul, Matrix.det_mul, hA, hB, mul_pow]

end ExteriorPower

/-! ### Section 2: `q`-th exterior twisted forms, weights, and row normalization -/

section WedgeQSystem

/-- The `q`-th exterior power of a family of linear forms `L`. -/
def wedgeQForms {K : Type*} [Field K] {n : ℕ} (q : ℕ) (L : Place K → Fin n → Fin n → K) :
    Place K → Fin (extDim n q) → Fin (extDim n q) → K :=
  fun v a ↦ compoundMat q (Matrix.of (L v)) a

theorem wedgeQForms_apply {K : Type*} [Field K] {n q : ℕ} (L : Place K → Fin n → Fin n → K)
    (v : Place K) (a b : Fin (extDim n q)) :
    wedgeQForms q L v a b = (Matrix.of fun r s ↦ L v (extIdx n q a r) (extIdx n q b s)).det :=
  compoundMat_apply _ _ _

/-- The `q`-th exterior power weights `c̃ v a = ∑ r, c v (extIdx n q a r)`. -/
def wedgeQWeights {K : Type*} [Field K] {n : ℕ} (q : ℕ) (c : Place K → Fin n → ℝ) :
    Place K → Fin (extDim n q) → ℝ :=
  fun v a ↦ ∑ r : Fin q, c v (extIdx n q a r)

theorem wedgeQWeights_apply {K : Type*} [Field K] {n q : ℕ} (c : Place K → Fin n → ℝ)
    (v : Place K) (a : Fin (extDim n q)) :
    wedgeQWeights q c v a = ∑ r : Fin q, c v (extIdx n q a r) := by rfl

/-- Cauchy–Binet evaluation of `wedgeQForms q L` on `extPlucker x`. -/
theorem wedgeQForms_dotProduct_extPlucker {K : Type*} [Field K] {n q : ℕ}
    (L : Place K → Fin n → Fin n → K) (v : Place K) (a : Fin (extDim n q))
    (x : Fin q → Fin n → K) :
    wedgeQForms q L v a ⬝ᵥ extPlucker x =
      (Matrix.of fun r s ↦ L v (extIdx n q a r) ⬝ᵥ x s).det := by
  have hmat : (Matrix.of fun r s ↦ L v (extIdx n q a r) ⬝ᵥ x s) =
      (Matrix.of fun r j ↦ L v (extIdx n q a r) j) * (Matrix.of fun s j ↦ x s j)ᵀ := by
    ext r s; simp [Matrix.mul_apply, dotProduct]
  rw [hmat, det_mul_transpose_eq_sum_plucker_mul, dotProduct, ← (extEquiv n q).symm.sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [wedgeQForms_apply, extPlucker_apply, plucker_apply, plucker_apply]
  rfl

theorem wedgeQForms_linearIndependent {K : Type*} [Field K] {n q : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v)) (v : Place K) :
    LinearIndependent K (wedgeQForms q L v) := by
  have hdet : (Matrix.of (L v)).det ≠ 0 := det_of_linearIndependent_rows (hL v)
  have hmul : compoundMat q (Matrix.of (L v))⁻¹ * compoundMat q (Matrix.of (L v)) = 1 := by
    rw [← compoundMat_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), compoundMat_one]
  have hdetC : (Matrix.of (wedgeQForms q L v)).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at h1
    change (compoundMat q (Matrix.of (L v))⁻¹).det * (Matrix.of (wedgeQForms q L v)).det = 1 at h1
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hunit : IsUnit ((Pi.basisFun K (Fin (extDim n q))).det (wedgeQForms q L v)) := by
    rw [Pi.basisFun_det_apply]
    exact isUnit_iff_ne_zero.mpr hdetC
  exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin (extDim n q)))).mpr hunit).1

theorem wedgeQForms_out {K : Type*} [Field K] {n q : ℕ} {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} (hLout : ∀ v ∉ S, L v = coordForms K n v)
    {v : Place K} (hv : v ∉ S) :
    wedgeQForms q L v = coordForms K (extDim n q) v := by
  have hM : Matrix.of (L v) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    rw [Matrix.of_apply, hLout v hv, coordForms_apply, Matrix.one_apply, Pi.single_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  ext a b
  change compoundMat q (Matrix.of (L v)) a b = coordForms K (extDim n q) v a b
  rw [hM, compoundMat_one, Matrix.one_apply, coordForms_apply, Pi.single_apply]
  by_cases hab : a = b <;> simp [hab, eq_comm]

theorem wedgeQWeights_out {K : Type*} [Field K] {n q : ℕ} {S : Finset (Place K)}
    {c : Place K → Fin n → ℝ} (hcout : ∀ v ∉ S, c v = 0) {v : Place K} (hv : v ∉ S) :
    wedgeQWeights q c v = 0 := by
  ext a
  simp [wedgeQWeights, hcout v hv]

theorem sum_wedgeQWeights {K : Type*} [Field K] {n q : ℕ} (hq : 1 ≤ q)
    (S : Finset (Place K)) (c : Place K → Fin n → ℝ) :
    ∑ v ∈ S, ∑ a : Fin (extDim n q), wedgeQWeights q c v a =
      ((n - 1).choose (q - 1) : ℝ) * ∑ v ∈ S, ∑ i : Fin n, c v i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simpa [wedgeQWeights, nsmul_eq_mul] using sum_extDim_sum hq (c v)

theorem sum_abs_wedgeQWeights_le {K : Type*} [Field K] {n q : ℕ} (hq : 1 ≤ q)
    (S : Finset (Place K)) (c : Place K → Fin n → ℝ) :
    ∑ v ∈ S, ∑ a : Fin (extDim n q), |wedgeQWeights q c v a| ≤
      ((n - 1).choose (q - 1) : ℝ) * ∑ v ∈ S, ∑ i : Fin n, |c v i| := by
  calc ∑ v ∈ S, ∑ a : Fin (extDim n q), |wedgeQWeights q c v a|
      ≤ ∑ v ∈ S, ∑ a : Fin (extDim n q), ∑ r : Fin q, |c v (extIdx n q a r)| := by
        refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ((n - 1).choose (q - 1) : ℝ) * ∑ v ∈ S, ∑ i : Fin n, |c v i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simpa [nsmul_eq_mul] using sum_extDim_sum hq (fun i ↦ |c v i|)

theorem liftForms_wedgeQForms {K E : Type*} [Field K] [Field E]
    [Algebra K E] {n q : ℕ} (L : Place K → Fin n → Fin n → K) :
    liftForms K E (wedgeQForms q L) = wedgeQForms q (liftForms K E L) := by
  ext w a b
  rw [liftForms_apply, wedgeQForms_apply, wedgeQForms_apply,
    RingHom.map_det (algebraMap K E)]
  congr 1

theorem liftWeights_wedgeQWeights {K E : Type*} [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] {n q : ℕ} (c : Place K → Fin n → ℝ) :
    liftWeights K E (wedgeQWeights q c) = wedgeQWeights q (liftWeights K E c) := by
  ext w a
  simp only [liftWeights_apply, wedgeQWeights_apply, Finset.mul_sum]

/-- `deltaL` of the `q`-th exterior forms equals `(deltaL L) ^ C(n - 1, q - 1)`. -/
theorem deltaL_wedgeQ {K : Type*} [Field K] [NumberField K] {n q : ℕ} (hq : 1 ≤ q)
    {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v) :
    deltaL (fun v ↦ Matrix.of (wedgeQForms q L v)) =
      deltaL (fun v ↦ Matrix.of (L v)) ^ (n - 1).choose (q - 1) := by
  have hunit (v : Place K) : IsUnit (Matrix.of (L v)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (det_of_linearIndependent_rows (hL v)))
  have hfin : Function.HasFiniteMulSupport (fun v : Place K ↦ normAbs v (Matrix.of (L v)).det) :=
    hasFiniteMulSupport_normAbs_det hunit
      (finite_range_of_out_eq (f₀ := Matrix.of fun i : Fin n ↦ Pi.single i (1 : K)) fun v hv ↦ by
        rw [hLout v hv]; ext i j; exact congrFun (coordForms_apply v i) j)
  rw [deltaL_def, deltaL_def]
  have hdet (v : Place K) :
      normAbs v (Matrix.of (wedgeQForms q L v)).det =
        normAbs v (Matrix.of (L v)).det ^ (n - 1).choose (q - 1) := by
    have h1 : (Matrix.of (wedgeQForms q L v)).det =
        (Matrix.of (L v)).det ^ (n - 1).choose (q - 1) :=
      det_compoundMat hq (Matrix.of (L v)) (det_of_linearIndependent_rows (hL v))
    rw [h1, map_pow]
  simp_rw [hdet]
  have hfin' : Function.HasFiniteMulSupport
      (fun v : Place K ↦ normAbs v (Matrix.of (L v)).det ^ (n - 1).choose (q - 1)) :=
    hfin.subset fun v hv ↦ by
      intro h1; apply hv; simp [h1]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset)
      (fun v hv ↦ hfin.mem_toFinset.mpr (by intro h1; apply hv; simp [h1])),
    finprod_eq_prod _ hfin, Finset.prod_pow]

/-- Hadamard/Plücker upper bound on the twisted height of `extPlucker x`. -/
theorem twistedHeight_wedgeQ_extPlucker_le {K : Type*} [Field K] [NumberField K] {n q : ℕ}
    {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0) {Q : ℝ} (hQ : 0 < Q) (x : Fin q → Fin n → K) :
    twistedHeight (wedgeQForms q L) (wedgeQWeights q c) Q (extPlucker x) ≤
      (q.factorial : ℝ) * ∏ r : Fin q, twistedHeight L c Q (x r) := by
  classical
  by_cases hx : LinearIndependent K x
  · have hpx : extPlucker x ≠ 0 := (extPlucker_ne_zero_iff x).mpr hx
    have hxr_ne (r : Fin q) : x r ≠ 0 := hx.ne_zero r
    rw [twistedHeight_of_ne_zero hpx]
    have hloc (v : Place K) :
        twistedLocalHeight (wedgeQForms q L) (wedgeQWeights q c) Q v (extPlucker x) ≤
          placeArchFactor (q.factorial : ℝ) v *
            ∏ r : Fin q, twistedLocalHeight L c Q v (x r) := by
      rw [twistedLocalHeight_def]
      refine Real.iSup_le ?_ (mul_nonneg (placeArchFactor_nonneg (by positivity) v)
        (Finset.prod_nonneg fun r _ ↦ twistedLocalHeight_nonneg hQ.le v (x r)))
      intro a
      rw [wedgeQForms_dotProduct_extPlucker, wedgeQWeights_apply]
      have hdet_eq : (Matrix.of fun r s ↦ L v (extIdx n q a r) ⬝ᵥ x s).det =
          (Matrix.of fun s r ↦ L v (extIdx n q a r) ⬝ᵥ x s).det :=
        (Matrix.det_transpose _).symm
      have hpl : (Matrix.of fun s r ↦ L v (extIdx n q a r) ⬝ᵥ x s).det =
          plucker (fun s i ↦ L v i ⬝ᵥ x s) ((extEquiv n q).symm a) := by
        rw [plucker_apply]; rfl
      rw [hdet_eq, hpl]
      have hdet_le : normAbs v (plucker (fun s i ↦ L v i ⬝ᵥ x s) ((extEquiv n q).symm a)) *
            Q ^ (-∑ r : Fin q, c v (extIdx n q a r)) ≤
          placeArchFactor (q.factorial : ℝ) v *
            ∏ r : Fin q, twistedLocalHeight L c Q v (x r) := by
        rw [plucker_apply, Matrix.det_apply]
        have hsum := normAbs_sum_le v (Finset.univ : Finset (Equiv.Perm (Fin q)))
          (fun σ ↦ (Equiv.Perm.sign σ : K) * ∏ r : Fin q, L v (extIdx n q a r) ⬝ᵥ x (σ r))
        have hcard : (max 1 ((Finset.univ : Finset (Equiv.Perm (Fin q))).card : ℝ)) =
            (q.factorial : ℝ) := by
          rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          exact max_eq_right (Nat.one_le_cast.mpr (Nat.factorial_pos q))
        rw [hcard] at hsum
        have hterm (σ : Equiv.Perm (Fin q)) :
            normAbs v ((Equiv.Perm.sign σ : K) *
              ∏ r : Fin q, L v (extIdx n q a r) ⬝ᵥ x (σ r)) *
              Q ^ (-∑ r : Fin q, c v (extIdx n q a r)) ≤
            ∏ r : Fin q, twistedLocalHeight L c Q v (x r) := by
          have hsign : normAbs v (Equiv.Perm.sign σ : K) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [map_mul, hsign, one_mul, map_prod, ← Finset.sum_neg_distrib,
            Real.rpow_sum_of_pos hQ, ← Finset.prod_mul_distrib]
          calc ∏ r : Fin q, normAbs v (L v (extIdx n q a r) ⬝ᵥ x (σ r)) *
                  Q ^ (-c v (extIdx n q a r))
              ≤ ∏ r : Fin q, twistedLocalHeight L c Q v (x (σ r)) := by
                refine Finset.prod_le_prod₀
                  (fun r _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
                  fun r _ ↦ ?_
                rw [twistedLocalHeight_def]
                exact le_ciSup (f := fun i : Fin n ↦ normAbs v (L v i ⬝ᵥ x (σ r)) * Q ^ (-c v i))
                  (Set.finite_range _).bddAbove (extIdx n q a r)
            _ = ∏ r : Fin q, twistedLocalHeight L c Q v (x r) :=
                Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)
        have hsup_le : (⨆ σ : (Finset.univ : Finset (Equiv.Perm (Fin q))),
              normAbs v ((Equiv.Perm.sign σ.1 : K) *
                ∏ r : Fin q, L v (extIdx n q a r) ⬝ᵥ x (σ.1 r))) *
              Q ^ (-∑ r : Fin q, c v (extIdx n q a r)) ≤
            ∏ r : Fin q, twistedLocalHeight L c Q v (x r) := by
          rw [mul_comm, Real.mul_iSup_of_nonneg (Real.rpow_nonneg hQ.le _)]
          refine Real.iSup_le (fun σ ↦ by rw [mul_comm]; exact hterm σ.1)
            (Finset.prod_nonneg fun r _ ↦ twistedLocalHeight_nonneg hQ.le v (x r))
        have hmat_eq : (∑ σ : Equiv.Perm (Fin q),
            Equiv.Perm.sign σ • ∏ r : Fin q,
              (Matrix.of fun s r ↦ L v (ofFinEmbEquiv.symm ((extEquiv n q).symm a) r) ⬝ᵥ x s)
                (σ r) r) =
            ∑ σ : Equiv.Perm (Fin q), (Equiv.Perm.sign σ : K) *
              ∏ r : Fin q, L v (extIdx n q a r) ⬝ᵥ x (σ r) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Units.smul_def, zsmul_eq_mul]; rfl
        rw [hmat_eq]
        calc normAbs v (∑ σ : Equiv.Perm (Fin q), (Equiv.Perm.sign σ : K) *
                ∏ r : Fin q, L v (extIdx n q a r) ⬝ᵥ x (σ r)) *
              Q ^ (-∑ r : Fin q, c v (extIdx n q a r))
            ≤ (placeArchFactor (q.factorial : ℝ) v *
                ⨆ σ : (Finset.univ : Finset (Equiv.Perm (Fin q))),
                  normAbs v ((Equiv.Perm.sign σ.1 : K) *
                    ∏ r : Fin q, L v (extIdx n q a r) ⬝ᵥ x (σ.1 r))) *
              Q ^ (-∑ r : Fin q, c v (extIdx n q a r)) :=
              mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hQ.le _)
          _ = placeArchFactor (q.factorial : ℝ) v *
                ((⨆ σ : (Finset.univ : Finset (Equiv.Perm (Fin q))),
                  normAbs v ((Equiv.Perm.sign σ.1 : K) *
                    ∏ r : Fin q, L v (extIdx n q a r) ⬝ᵥ x (σ.1 r))) *
                Q ^ (-∑ r : Fin q, c v (extIdx n q a r))) := mul_assoc _ _ _
          _ ≤ placeArchFactor (q.factorial : ℝ) v *
                ∏ r : Fin q, twistedLocalHeight L c Q v (x r) :=
              mul_le_mul_of_nonneg_left hsup_le (placeArchFactor_nonneg (by positivity) v)
      exact hdet_le
    have hfinL : Function.HasFiniteMulSupport
        (fun v ↦ twistedLocalHeight (wedgeQForms q L) (wedgeQWeights q c) Q v (extPlucker x)) :=
      hasFiniteMulSupport_twistedLocalHeight (wedgeQForms_linearIndependent hL)
        (finite_range_of_out_eq (f₀ := fun a : Fin (extDim n q) ↦ Pi.single a (1 : K))
          fun v hv ↦ by
            rw [wedgeQForms_out hLout hv]; ext a b; exact congrFun (coordForms_apply v a) b)
        (hasFiniteSupport_of_out_eq_zero fun v hv ↦ wedgeQWeights_out hcout hv) hpx
    have hfinA : Function.HasFiniteMulSupport
        (fun v : Place K ↦ placeArchFactor (q.factorial : ℝ) v) :=
      hasFiniteMulSupport_placeArchFactor _
    have hfinR (r : Fin q) :
        Function.HasFiniteMulSupport (fun v ↦ twistedLocalHeight L c Q v (x r)) :=
      hasFiniteMulSupport_twistedLocalHeight hL
        (finite_range_of_out_eq (f₀ := fun i : Fin n ↦ Pi.single i (1 : K)) fun v hv ↦ by
          rw [hLout v hv]; ext i j; exact congrFun (coordForms_apply v i) j)
        (hasFiniteSupport_of_out_eq_zero hcout) (hxr_ne r)
    have hfinP : Function.HasFiniteMulSupport
        (fun v ↦ ∏ r : Fin q, twistedLocalHeight L c Q v (x r)) := by
      refine (Finset.univ.biUnion fun r ↦ (hfinR r).toFinset).finite_toSet.subset fun v hv ↦ ?_
      by_contra hnot
      apply hv
      refine Finset.prod_eq_one fun r _ ↦ ?_
      by_contra hne
      exact hnot (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, (hfinR r).mem_toFinset.mpr hne⟩)
    have hfinRHS : Function.HasFiniteMulSupport
        (fun v ↦ placeArchFactor (q.factorial : ℝ) v *
          ∏ r : Fin q, twistedLocalHeight L c Q v (x r)) := hfinA.mul hfinP
    have hprod_le :
        ∏ᶠ v, twistedLocalHeight (wedgeQForms q L) (wedgeQWeights q c) Q v (extPlucker x) ≤
          ∏ᶠ v, (placeArchFactor (q.factorial : ℝ) v *
            ∏ r : Fin q, twistedLocalHeight L c Q v (x r)) := by
      let T : Finset (Place K) := hfinL.toFinset ∪ hfinRHS.toFinset
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := T)
            (fun v hv ↦ Finset.mem_union_left _ (hfinL.mem_toFinset.mpr hv)),
        finprod_eq_prod_of_mulSupport_subset _ (s := T)
            (fun v hv ↦ Finset.mem_union_right _ (hfinRHS.mem_toFinset.mpr hv))]
      exact Finset.prod_le_prod₀ (fun v _ ↦ twistedLocalHeight_nonneg hQ.le v _) fun v _ ↦ hloc v
    have hprod_eq :
        ∏ᶠ v, (placeArchFactor (q.factorial : ℝ) v *
            ∏ r : Fin q, twistedLocalHeight L c Q v (x r)) =
          (q.factorial : ℝ) * ∏ r : Fin q, twistedHeight L c Q (x r) := by
      rw [finprod_mul_distrib hfinA hfinP, finprod_placeArchFactor_eq (by positivity)]
      congr 1
      let U : Finset (Place K) := Finset.univ.biUnion fun r ↦ (hfinR r).toFinset
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := U) (fun v hv ↦ by
        by_contra hnot; apply hv
        refine Finset.prod_eq_one fun r _ ↦ ?_
        by_contra hne
        exact hnot (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, (hfinR r).mem_toFinset.mpr hne⟩))]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [twistedHeight_of_ne_zero (hxr_ne r),
        finprod_eq_prod_of_mulSupport_subset _ (s := U)
          (fun v hv ↦ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, (hfinR r).mem_toFinset.mpr hv⟩)]
    exact hprod_le.trans_eq hprod_eq
  · have hpx : extPlucker x = 0 := by
      by_contra hne
      exact hx ((extPlucker_ne_zero_iff x).mp hne)
    rw [hpx, twistedHeight_zero]
    exact mul_nonneg (by positivity)
      (Finset.prod_nonneg fun r _ ↦ twistedHeight_nonneg hQ.le (x r))

/-- Scalar normalizing a nonzero vector so that a chosen nonzero coordinate becomes `1`. -/
def rowNormScalar {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) : K := by
  classical
  exact if h : v ≠ 0 then (v (Classical.choose (Function.ne_iff.mp h)))⁻¹ else 1

/-- Row-normalized vector `rowNormScalar v • v`. -/
def rowNorm {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) : Fin m → K :=
  rowNormScalar v • v

theorem rowNorm_apply {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) (j : Fin m) :
    rowNorm v j = rowNormScalar v * v j := by rfl

theorem rowNormScalar_ne_zero {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) :
    rowNormScalar v ≠ 0 := by
  classical
  unfold rowNormScalar
  split_ifs with h
  · exact inv_ne_zero (Classical.choose_spec (Function.ne_iff.mp h))
  · exact one_ne_zero

theorem rowNorm_exists_one {K : Type*} [Field K] {m : ℕ} {v : Fin m → K} (hv : v ≠ 0) :
    ∃ j : Fin m, rowNorm v j = 1 := by
  classical
  refine ⟨Classical.choose (Function.ne_iff.mp hv), ?_⟩
  simp only [rowNorm, rowNormScalar, Pi.smul_apply, smul_eq_mul]
  split_ifs
  exact inv_mul_cancel₀ (Classical.choose_spec (Function.ne_iff.mp hv))

theorem rowNorm_single {K : Type*} [Field K] {m : ℕ} (i : Fin m) :
    rowNorm (Pi.single i (1 : K)) = Pi.single i 1 := by
  have hne : (Pi.single i (1 : K) : Fin m → K) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h i)
  have hj : Classical.choose (Function.ne_iff.mp hne) = i := by
    by_contra hne'
    exact Classical.choose_spec (Function.ne_iff.mp hne) (Pi.single_eq_of_ne hne' 1)
  have hsc : rowNormScalar (Pi.single i (1 : K)) = 1 := by
    rw [rowNormScalar, dite_eq_left hne, hj, Pi.single_eq_same, inv_one]
  simp [rowNorm, hsc]

/-- Row-normalized `q`-th exterior forms: each row is rescaled so some coordinate equals `1`. -/
def wedgeQNormForms {K : Type*} [Field K] {n : ℕ} (q : ℕ) (L : Place K → Fin n → Fin n → K) :
    Place K → Fin (extDim n q) → Fin (extDim n q) → K :=
  fun v a ↦ rowNorm (wedgeQForms q L v a)

theorem wedgeQNormForms_out {K : Type*} [Field K] {n q : ℕ} {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} (hLout : ∀ v ∉ S, L v = coordForms K n v)
    {v : Place K} (hv : v ∉ S) :
    wedgeQNormForms q L v = coordForms K (extDim n q) v := by
  ext a b
  simp only [wedgeQNormForms, wedgeQForms_out hLout hv, coordForms_apply, rowNorm_single]

theorem wedgeQNormForms_linearIndependent {K : Type*} [Field K] {n q : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v)) (v : Place K) :
    LinearIndependent K (wedgeQNormForms q L v) := by
  have hli := wedgeQForms_linearIndependent (q := q) hL v
  have hsc : ∀ a, rowNormScalar (wedgeQForms q L v a) ≠ 0 := fun a ↦ rowNormScalar_ne_zero _
  refine Fintype.linearIndependent_iff.mpr fun g hg a ↦ ?_
  have hg' : ∑ b, (g b * rowNormScalar (wedgeQForms q L v b)) • wedgeQForms q L v b = 0 := by
    simpa [wedgeQNormForms, rowNorm, mul_smul] using hg
  have h0 := Fintype.linearIndependent_iff.mp hli _ hg' a
  exact (mul_eq_zero.mp h0).resolve_right (hsc a)

theorem wedgeQNormForms_exists_one {K : Type*} [Field K] {n q : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v))
    (v : Place K) (a : Fin (extDim n q)) :
    ∃ b : Fin (extDim n q), wedgeQNormForms q L v a b = 1 :=
  rowNorm_exists_one ((wedgeQForms_linearIndependent hL v).ne_zero a)

/-- Absolute height bound on each row of `wedgeQForms q L v` and `wedgeQNormForms q L v`. -/
theorem twistedHeight_wedgeQNormForms_row_le {K : Type*} [Field K] [NumberField K] {n q : ℕ}
    {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {M : ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M)
    {v : Place K} (hv : v ∈ S) (a : Fin (extDim n q)) :
    twistedHeight (coordForms K (extDim n q)) 0 1 (wedgeQNormForms q L v a) ≤
      (q.factorial : ℝ) * M ^ q := by
  have hrow_ne : wedgeQForms q L v a ≠ 0 := (wedgeQForms_linearIndependent hL v).ne_zero a
  have hrow_eq : wedgeQForms q L v a = extPlucker (fun r ↦ L v (extIdx n q a r)) := rfl
  have hproj : twistedHeight (coordForms K (extDim n q)) 0 1 (wedgeQNormForms q L v a) =
      twistedHeight (coordForms K (extDim n q)) 0 1 (wedgeQForms q L v a) := by
    rw [wedgeQNormForms, rowNorm]
    exact twistedHeight_smul (rowNormScalar_ne_zero _) (wedgeQForms q L v a)
  rw [hproj, hrow_eq]
  have hcf_out : ∀ u ∉ (∅ : Finset (Place K)), coordForms K n u = coordForms K n u := fun _ _ ↦ rfl
  have hcf_li (u : Place K) : LinearIndependent K (coordForms K n u) := by
    convert (Pi.basisFun K (Fin n)).linearIndependent using 1
    ext i j; simp [coordForms_apply]
  have hwq_cf : wedgeQForms q (coordForms K n) = coordForms K (extDim n q) := by
    ext u b c
    exact congrFun (congrFun (wedgeQForms_out (S := ∅) hcf_out (Finset.notMem_empty u)) b) c
  have hwq_wt : wedgeQWeights q (0 : Place K → Fin n → ℝ) = 0 := by
    ext u b; simp [wedgeQWeights]
  rw [← hwq_cf, ← hwq_wt]
  calc twistedHeight (wedgeQForms q (coordForms K n)) (wedgeQWeights q 0) 1
          (extPlucker (fun r ↦ L v (extIdx n q a r)))
      ≤ (q.factorial : ℝ) * ∏ r : Fin q,
          twistedHeight (coordForms K n) 0 1 (L v (extIdx n q a r)) :=
        twistedHeight_wedgeQ_extPlucker_le (S := ∅) hcf_li hcf_out (fun _ _ ↦ rfl) zero_lt_one _
    _ ≤ (q.factorial : ℝ) * ∏ _r : Fin q, M := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun r _ ↦ twistedHeight_nonneg zero_le_one _)
          (fun r _ ↦ hM v hv (extIdx n q a r))) (by positivity)
    _ = (q.factorial : ℝ) * M ^ q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Upper and lower bounds on `normAbs v (rowNormScalar (wedgeQForms q L v a))`. -/
theorem normAbs_rowNormScalar_wedgeQ_bounds {K : Type*} [Field K] [NumberField K] {n q : ℕ}
    {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {M : ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLnorm : ∀ v ∈ S, ∀ i, ∃ j, L v i j = 1)
    (hM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M) (hM1 : 1 ≤ M)
    {v : Place K} (hv : v ∈ S) (a : Fin (extDim n q)) :
    ((q.factorial : ℝ) * M ^ q)⁻¹ ≤ normAbs v (rowNormScalar (wedgeQForms q L v a)) ∧
      normAbs v (rowNormScalar (wedgeQForms q L v a)) ≤ (q.factorial : ℝ) * M ^ q := by
  classical
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hBpos : 0 < (q.factorial : ℝ) * M ^ q := by positivity
  have hrow_ne : wedgeQForms q L v a ≠ 0 := (wedgeQForms_linearIndependent hL v).ne_zero a
  set b₀ : Fin (extDim n q) := Classical.choose (Function.ne_iff.mp hrow_ne)
  have hb₀_ne : wedgeQForms q L v a b₀ ≠ 0 := Classical.choose_spec (Function.ne_iff.mp hrow_ne)
  have hsc_eq : rowNormScalar (wedgeQForms q L v a) = (wedgeQForms q L v a b₀)⁻¹ := by
    unfold rowNormScalar
    split_ifs
    rfl
  have hval_u (u : Place K) :
      normAbs u (wedgeQForms q L v a b₀) ≤
        placeArchFactor (q.factorial : ℝ) u *
          ∏ r : Fin q, ⨆ j : Fin n, normAbs u (L v (extIdx n q a r) j) :=
    normAbs_plucker_le u (fun r ↦ L v (extIdx n q a r)) ((extEquiv n q).symm b₀)
  have hupper_entry : normAbs v (wedgeQForms q L v a b₀) ≤ (q.factorial : ℝ) * M ^ q := by
    calc normAbs v (wedgeQForms q L v a b₀)
        ≤ placeArchFactor (q.factorial : ℝ) v *
            ∏ r : Fin q, ⨆ j : Fin n, normAbs v (L v (extIdx n q a r) j) := hval_u v
      _ ≤ (q.factorial : ℝ) * ∏ _r : Fin q, M := by
          refine mul_le_mul (placeArchFactor_le (Nat.one_le_cast.mpr (Nat.factorial_pos q)) v)
            (Finset.prod_le_prod₀ (fun r _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
              fun r _ ↦ (iSup_normAbs_le_twistedHeight_of_exists_eq_one
                (hLnorm v hv (extIdx n q a r)) v).trans (hM v hv (extIdx n q a r)))
            (Finset.prod_nonneg fun r _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
            (by positivity)
      _ = (q.factorial : ℝ) * M ^ q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlower_entry : ((q.factorial : ℝ) * M ^ q)⁻¹ ≤ normAbs v (wedgeQForms q L v a b₀) := by
    have hpf := finprod_normAbs_eq_one hb₀_ne
    have hfin_b₀ : Function.HasFiniteMulSupport
        (fun u : Place K ↦ normAbs u (wedgeQForms q L v a b₀)) :=
      hasFiniteMulSupport_normAbs hb₀_ne
    have hfinA : Function.HasFiniteMulSupport
        (fun u : Place K ↦ placeArchFactor (q.factorial : ℝ) u) :=
      hasFiniteMulSupport_placeArchFactor _
    have hfinR (r : Fin q) :
        Function.HasFiniteMulSupport
          (fun u : Place K ↦ ⨆ j : Fin n, normAbs u (L v (extIdx n q a r) j)) := by
      have hne : L v (extIdx n q a r) ≠ 0 := (hL v).ne_zero _
      exact hasFiniteMulSupport_iSup_normAbs hne
    let T : Finset (Place K) := insert v (hfin_b₀.toFinset ∪ hfinA.toFinset ∪
      Finset.univ.biUnion fun r ↦ (hfinR r).toFinset)
    have hvT : v ∈ T := Finset.mem_insert_self v _
    have hpfT : ∏ u ∈ T, normAbs u (wedgeQForms q L v a b₀) = 1 := by
      rw [← hpf]
      exact (finprod_eq_prod_of_mulSupport_subset _ (s := T) fun u hu ↦
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (hfin_b₀.mem_toFinset.mpr hu)))).symm
    have hprod_split : normAbs v (wedgeQForms q L v a b₀) *
        ∏ u ∈ T.erase v, normAbs u (wedgeQForms q L v a b₀) = 1 := by
      rw [Finset.mul_prod_erase T (fun u ↦ normAbs u (wedgeQForms q L v a b₀)) hvT, hpfT]
    have hother_le : ∏ u ∈ T.erase v, normAbs u (wedgeQForms q L v a b₀) ≤
        (q.factorial : ℝ) * M ^ q := by
      have h1 : ∏ u ∈ T.erase v, normAbs u (wedgeQForms q L v a b₀) ≤
          ∏ u ∈ T.erase v, (placeArchFactor (q.factorial : ℝ) u *
            ∏ r : Fin q, ⨆ j : Fin n, normAbs u (L v (extIdx n q a r) j)) :=
        Finset.prod_le_prod₀ (fun u _ ↦ normAbs_nonneg _ _) fun u _ ↦ hval_u u
      have hv_ge1 : 1 ≤ placeArchFactor (q.factorial : ℝ) v *
          ∏ r : Fin q, ⨆ j : Fin n, normAbs v (L v (extIdx n q a r) j) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_placeArchFactor (Nat.one_le_cast.mpr (Nat.factorial_pos q)) v)
          (by
            rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin q)))]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun r _ ↦
              one_le_iSup_normAbs_of_exists_eq_one (hLnorm v hv (extIdx n q a r)) v)
      have h2 : ∏ u ∈ T.erase v, (placeArchFactor (q.factorial : ℝ) u *
            ∏ r : Fin q, ⨆ j : Fin n, normAbs u (L v (extIdx n q a r) j)) ≤
          ∏ u ∈ T, (placeArchFactor (q.factorial : ℝ) u *
            ∏ r : Fin q, ⨆ j : Fin n, normAbs u (L v (extIdx n q a r) j)) := by
        rw [← Finset.mul_prod_erase _ _ hvT]
        exact le_mul_of_one_le_left
          (Finset.prod_nonneg fun u _ ↦ mul_nonneg (placeArchFactor_nonneg (by positivity) u)
            (Finset.prod_nonneg fun r _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _))
          hv_ge1
      have h3 : ∏ u ∈ T, (placeArchFactor (q.factorial : ℝ) u *
            ∏ r : Fin q, ⨆ j : Fin n, normAbs u (L v (extIdx n q a r) j)) =
          (q.factorial : ℝ) * ∏ r : Fin q,
            twistedHeight (coordForms K n) 0 1 (L v (extIdx n q a r)) := by
        rw [Finset.prod_mul_distrib,
          ← finprod_eq_prod_of_mulSupport_subset _ (s := T) (fun u hu ↦
            Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
              (hfinA.mem_toFinset.mpr hu)))),
          finprod_placeArchFactor_eq (by positivity), Finset.prod_comm]
        congr 1
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hne : L v (extIdx n q a r) ≠ 0 := (hL v).ne_zero _
        rw [twistedHeight_of_ne_zero hne,
          ← finprod_eq_prod_of_mulSupport_subset _ (s := T) (fun u hu ↦
            Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, (hfinR r).mem_toFinset.mpr hu⟩)))]
        refine finprod_congr fun u ↦ ?_
        rw [twistedLocalHeight_def]
        congr 1; ext j; simp [coordForms_apply]
      calc ∏ u ∈ T.erase v, normAbs u (wedgeQForms q L v a b₀)
          ≤ (q.factorial : ℝ) * ∏ r : Fin q,
              twistedHeight (coordForms K n) 0 1 (L v (extIdx n q a r)) :=
            (h1.trans h2).trans_eq h3
        _ ≤ (q.factorial : ℝ) * M ^ q := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∏ r : Fin q, twistedHeight (coordForms K n) 0 1 (L v (extIdx n q a r))
                ≤ ∏ _r : Fin q, M := Finset.prod_le_prod₀
                    (fun r _ ↦ twistedHeight_nonneg zero_le_one _)
                    (fun r _ ↦ hM v hv (extIdx n q a r))
              _ = M ^ q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpos_v : 0 < normAbs v (wedgeQForms q L v a b₀) := normAbs_pos v hb₀_ne
    have hinv_eq : (normAbs v (wedgeQForms q L v a b₀))⁻¹ =
        ∏ u ∈ T.erase v, normAbs u (wedgeQForms q L v a b₀) :=
      inv_eq_of_mul_eq_one_right hprod_split
    have hinv_le : (normAbs v (wedgeQForms q L v a b₀))⁻¹ ≤ (q.factorial : ℝ) * M ^ q :=
      hinv_eq.symm ▸ hother_le
    exact (inv_le_comm₀ hpos_v hBpos).mp hinv_le
  rw [hsc_eq, map_inv₀]
  exact ⟨(inv_le_inv₀ hBpos (normAbs_pos v hb₀_ne)).mpr hupper_entry,
    (inv_le_comm₀ (normAbs_pos v hb₀_ne) hBpos).mpr hlower_entry⟩

/-- Comparison of `twistedHeight` between `wedgeQForms` and `wedgeQNormForms` over any extension. -/
theorem twistedHeight_wedgeQNormForms_bounds {K E : Type u} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] {n q : ℕ} {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin (extDim n q) → ℝ} {M Q : ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0) (hLnorm : ∀ v ∈ S, ∀ i, ∃ j, L v i j = 1)
    (hM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M)
    (hM1 : 1 ≤ M) (hQ : 0 < Q) (x : Fin (extDim n q) → E) :
    let B : ℝ := ((q.factorial : ℝ) * M ^ q) ^ S.card
    B⁻¹ * twistedHeight (liftForms K E (wedgeQForms q L)) (liftWeights K E c) Q x ≤
        twistedHeight (liftForms K E (wedgeQNormForms q L)) (liftWeights K E c) Q x ∧
      twistedHeight (liftForms K E (wedgeQNormForms q L)) (liftWeights K E c) Q x ≤
        B * twistedHeight (liftForms K E (wedgeQForms q L)) (liftWeights K E c) Q x := by
  classical
  intro B
  set C : ℝ := (q.factorial : ℝ) * M ^ q
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos q))
    (one_le_pow₀ hM1)
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  by_cases hx : x = 0
  · subst hx; simp [twistedHeight_zero]
  have hloc_bounds (w : Place E) :
      let f : Place E → ℝ := fun u ↦
        if placeDown K u ∈ S then C ^ ((localDeg K u : ℝ) / Module.finrank K E) else 1
      (f w)⁻¹ * twistedLocalHeight (liftForms K E (wedgeQForms q L))
          (liftWeights K E c) Q w x ≤
          twistedLocalHeight (liftForms K E (wedgeQNormForms q L)) (liftWeights K E c) Q w x ∧
        twistedLocalHeight (liftForms K E (wedgeQNormForms q L)) (liftWeights K E c) Q w x ≤
          f w * twistedLocalHeight (liftForms K E (wedgeQForms q L)) (liftWeights K E c) Q w x := by
    intro f
    by_cases hw : placeDown K w ∈ S
    · have hexp_nn : 0 ≤ (localDeg K w : ℝ) / Module.finrank K E := by positivity
      have hsc_w (a : Fin (extDim n q)) :
          (f w)⁻¹ ≤ normAbs w (algebraMap K E (rowNormScalar (wedgeQForms q L (placeDown K w) a))) ∧
          normAbs w (algebraMap K E (rowNormScalar (wedgeQForms q L (placeDown K w) a))) ≤ f w := by
        obtain ⟨hlo, hhi⟩ := normAbs_rowNormScalar_wedgeQ_bounds hL hLnorm hM hM1 hw a
        rw [normAbs_algebraMap]
        simp only [f, ite_eq_left hw]
        refine ⟨?_, Real.rpow_le_rpow (normAbs_nonneg _ _) hhi hexp_nn⟩
        rw [← Real.inv_rpow hCpos.le]
        exact Real.rpow_le_rpow (by positivity) hlo hexp_nn
      have hdot (a : Fin (extDim n q)) :
          liftForms K E (wedgeQNormForms q L) w a ⬝ᵥ x =
            algebraMap K E (rowNormScalar (wedgeQForms q L (placeDown K w) a)) *
              (liftForms K E (wedgeQForms q L) w a ⬝ᵥ x) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [liftForms_apply, liftForms_apply, wedgeQNormForms, rowNorm, Pi.smul_apply, smul_eq_mul,
          map_mul, mul_assoc]
      have hterm_lo (a : Fin (extDim n q)) :
          (f w)⁻¹ * (normAbs w (liftForms K E (wedgeQForms q L) w a ⬝ᵥ x) *
              Q ^ (-liftWeights K E c w a)) ≤
            normAbs w (liftForms K E (wedgeQNormForms q L) w a ⬝ᵥ x) *
              Q ^ (-liftWeights K E c w a) := by
        rw [hdot a, map_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hsc_w a).1
          (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
      have hterm_hi (a : Fin (extDim n q)) :
          normAbs w (liftForms K E (wedgeQNormForms q L) w a ⬝ᵥ x) *
              Q ^ (-liftWeights K E c w a) ≤
            f w * (normAbs w (liftForms K E (wedgeQForms q L) w a ⬝ᵥ x) *
              Q ^ (-liftWeights K E c w a)) := by
        rw [hdot a, map_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hsc_w a).2
          (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
      have hfw_pos : 0 < f w := by simp only [f, ite_eq_left hw]; positivity
      rw [twistedLocalHeight_def, twistedLocalHeight_def,
        Real.mul_iSup_of_nonneg (inv_nonneg.mpr hfw_pos.le),
        Real.mul_iSup_of_nonneg hfw_pos.le]
      exact ⟨Real.iSup_le (fun a ↦ (hterm_lo a).trans
            (le_ciSup (f := fun b ↦ normAbs w (liftForms K E (wedgeQNormForms q L) w b ⬝ᵥ x) *
              Q ^ (-liftWeights K E c w b)) (Set.finite_range _).bddAbove a))
          (Real.iSup_nonneg fun _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)),
        Real.iSup_le (fun a ↦ (hterm_hi a).trans
          (le_ciSup (f := fun b ↦ f w * (normAbs w (liftForms K E (wedgeQForms q L) w b ⬝ᵥ x) *
            Q ^ (-liftWeights K E c w b))) (Set.finite_range _).bddAbove a))
          (Real.iSup_nonneg fun _ ↦
            mul_nonneg hfw_pos.le (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)))⟩
    · have heq : liftForms K E (wedgeQNormForms q L) w = liftForms K E (wedgeQForms q L) w := by
        rw [liftForms_out (fun v hv ↦ wedgeQNormForms_out hLout hv)
            (fun h ↦ hw (mem_liftPlaces.mp h)),
          liftForms_out (fun v hv ↦ wedgeQForms_out hLout hv) (fun h ↦ hw (mem_liftPlaces.mp h))]
      have hloc_eq : twistedLocalHeight (liftForms K E (wedgeQNormForms q L))
          (liftWeights K E c) Q w x =
          twistedLocalHeight (liftForms K E (wedgeQForms q L)) (liftWeights K E c) Q w x := by
        rw [twistedLocalHeight_def, twistedLocalHeight_def, heq]
      simp [f, hw, hloc_eq]
  set f : Place E → ℝ := fun u ↦
    if placeDown K u ∈ S then C ^ ((localDeg K u : ℝ) / Module.finrank K E) else 1
  have hfin_f : Function.HasFiniteMulSupport f :=
    (liftPlaces K (E := E) S).finite_toSet.subset fun w hw ↦ by
      by_contra hnot
      exact hw (ite_eq_right fun h ↦ hnot (mem_liftPlaces.mpr h))
  have hprod_f : ∏ᶠ w : Place E, f w = B := by
    have h1 : ∏ᶠ w : Place E, f w = ∏ w ∈ liftPlaces K (E := E) S,
        C ^ ((localDeg K w : ℝ) / Module.finrank K E) := by
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := liftPlaces K (E := E) S) (fun w hw ↦ by
        by_contra hnot; exact hw (ite_eq_right fun h ↦ hnot (mem_liftPlaces.mpr h)))]
      exact Finset.prod_congr rfl fun w hw ↦ ite_eq_left (mem_liftPlaces.mp hw)
    rw [h1]
    have hbi : liftPlaces K (E := E) S = S.biUnion (placesAbove K E) := by
      ext w; simp [mem_liftPlaces, mem_placesAbove]
    rw [hbi, Finset.prod_biUnion]
    · calc ∏ v ∈ S, ∏ w ∈ placesAbove K E v, C ^ ((localDeg K w : ℝ) / Module.finrank K E)
          = ∏ v ∈ S, C := Finset.prod_congr rfl fun v _ ↦
              prod_rpow_localDeg_div_finrank K hCpos.le v
        _ = B := by rw [Finset.prod_const]
    · intro v₁ _ v₂ _ hne
      change Disjoint (placesAbove K E v₁) (placesAbove K E v₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hne ((mem_placesAbove.mp hw₁).symm.trans (mem_placesAbove.mp hw₂))
  have hfin1 : Function.HasFiniteMulSupport
      (fun w ↦ twistedLocalHeight (liftForms K E (wedgeQForms q L)) (liftWeights K E c) Q w x) :=
    hasFiniteMulSupport_twistedLocalHeight
      (liftForms_linearIndependent (wedgeQForms_linearIndependent hL))
      (finite_range_of_out_eq (f₀ := fun a : Fin (extDim n q) ↦ Pi.single a (1 : E))
        (S := liftPlaces K S) fun w hw ↦ by
          rw [liftForms_out (fun v hv ↦ wedgeQForms_out hLout hv) hw]; ext a b
          exact congrFun (coordForms_apply w a) b)
      (hasFiniteSupport_of_out_eq_zero (S := liftPlaces K S)
        (fun w hw ↦ liftWeights_out hcout hw)) hx
  have hfin2 : Function.HasFiniteMulSupport
      (fun w ↦ twistedLocalHeight (liftForms K E (wedgeQNormForms q L))
        (liftWeights K E c) Q w x) :=
    hasFiniteMulSupport_twistedLocalHeight
      (liftForms_linearIndependent (wedgeQNormForms_linearIndependent hL))
      (finite_range_of_out_eq (f₀ := fun a : Fin (extDim n q) ↦ Pi.single a (1 : E))
        (S := liftPlaces K S) fun w hw ↦ by
          rw [liftForms_out (fun v hv ↦ wedgeQNormForms_out hLout hv) hw]; ext a b
          exact congrFun (coordForms_apply w a) b)
      (hasFiniteSupport_of_out_eq_zero (S := liftPlaces K S)
        (fun w hw ↦ liftWeights_out hcout hw)) hx
  let T : Finset (Place E) := hfin_f.toFinset ∪ hfin1.toFinset ∪ hfin2.toFinset
  rw [twistedHeight_of_ne_zero hx, twistedHeight_of_ne_zero hx]
  have hT1 : ∏ᶠ w, twistedLocalHeight (liftForms K E (wedgeQForms q L))
      (liftWeights K E c) Q w x =
      ∏ w ∈ T, twistedLocalHeight (liftForms K E (wedgeQForms q L)) (liftWeights K E c) Q w x :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦
      Finset.mem_union_left _ (Finset.mem_union_right _ (hfin1.mem_toFinset.mpr hw))
  have hT2 : ∏ᶠ w, twistedLocalHeight (liftForms K E (wedgeQNormForms q L))
      (liftWeights K E c) Q w x =
      ∏ w ∈ T, twistedLocalHeight (liftForms K E (wedgeQNormForms q L))
        (liftWeights K E c) Q w x :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦
      Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hw)
  have hTf : ∏ w ∈ T, f w = B := by
    rw [← hprod_f]
    exact (finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦
      Finset.mem_union_left _ (Finset.mem_union_left _ (hfin_f.mem_toFinset.mpr hw))).symm
  rw [hT1, hT2]
  constructor
  · rw [← hTf, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ ↦ mul_nonneg (by dsimp [f]; split_ifs <;> positivity)
      (twistedLocalHeight_nonneg hQ.le w x)) fun w _ ↦ (hloc_bounds w).1
  · rw [← hTf, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ ↦ twistedLocalHeight_nonneg hQ.le w x) fun w _ ↦
      (hloc_bounds w).2

/-- Comparison of `twistedSubspaceDet` between `wedgeQForms` and `wedgeQNormForms`. -/
theorem twistedSubspaceDet_wedgeQNormForms_bounds {K : Type*} [Field K] [NumberField K]
    {n q : ℕ} {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin (extDim n q) → ℝ} {M Q : ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0) (hLnorm : ∀ v ∈ S, ∀ i, ∃ j, L v i j = 1)
    (hM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M)
    (hM1 : 1 ≤ M) (hQ : 0 < Q) (W : Submodule K (Fin (extDim n q) → K)) :
    let B : ℝ := ((q.factorial : ℝ) * M ^ q) ^ (Module.finrank K W * S.card)
    B⁻¹ * twistedSubspaceDet (wedgeQForms q L) c Q W ≤
        twistedSubspaceDet (wedgeQNormForms q L) c Q W ∧
      twistedSubspaceDet (wedgeQNormForms q L) c Q W ≤
        B * twistedSubspaceDet (wedgeQForms q L) c Q W := by
  classical
  intro B
  set p := Module.finrank K W
  set b := Module.finBasis K W
  set x : Fin p → Fin (extDim n q) → K := fun k ↦ (b k : Fin (extDim n q) → K)
  have hx_li : LinearIndependent K x := b.linearIndependent_coe_basis
  set C : ℝ := (q.factorial : ℝ) * M ^ q
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos q))
    (one_le_pow₀ hM1)
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hloc (v : Place K) :
      let f : Place K → ℝ := fun u ↦ if u ∈ S then C ^ p else 1
      (f v)⁻¹ * localTwistedSubspaceDet (wedgeQForms q L) c Q v x ≤
          localTwistedSubspaceDet (wedgeQNormForms q L) c Q v x ∧
        localTwistedSubspaceDet (wedgeQNormForms q L) c Q v x ≤
          f v * localTwistedSubspaceDet (wedgeQForms q L) c Q v x := by
    intro f
    by_cases hv : v ∈ S
    · have hfv_pos : 0 < f v := by simp only [f, ite_eq_left hv]; positivity
      have hpl_eq (s : powersetCard (Fin (extDim n q)) p) :
          plucker (fun k a ↦ wedgeQNormForms q L v a ⬝ᵥ x k) s =
            (∏ r : Fin p, rowNormScalar (wedgeQForms q L v (ofFinEmbEquiv.symm s r))) *
              plucker (fun k a ↦ wedgeQForms q L v a ⬝ᵥ x k) s := by
        rw [plucker_apply, plucker_apply]
        have hmat : (Matrix.of fun k r ↦
              wedgeQNormForms q L v (ofFinEmbEquiv.symm s r) ⬝ᵥ x k) =
            (Matrix.of fun k r ↦ wedgeQForms q L v (ofFinEmbEquiv.symm s r) ⬝ᵥ x k) *
              Matrix.diagonal (fun r ↦
                rowNormScalar (wedgeQForms q L v (ofFinEmbEquiv.symm s r))) := by
          ext k r
          simp only [Matrix.of_apply, Matrix.mul_diagonal, wedgeQNormForms, rowNorm, dotProduct,
            Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
      have hsc_prod (s : powersetCard (Fin (extDim n q)) p) :
          (f v)⁻¹ ≤ normAbs v (∏ r : Fin p,
            rowNormScalar (wedgeQForms q L v (ofFinEmbEquiv.symm s r))) ∧
          normAbs v (∏ r : Fin p,
            rowNormScalar (wedgeQForms q L v (ofFinEmbEquiv.symm s r))) ≤ f v := by
        simp only [f, ite_eq_left hv, map_prod]
        constructor
        · calc (C ^ p)⁻¹ = ∏ _r : Fin p, C⁻¹ := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
            _ ≤ ∏ r : Fin p, normAbs v
                  (rowNormScalar (wedgeQForms q L v (ofFinEmbEquiv.symm s r))) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r _ ↦
                  (normAbs_rowNormScalar_wedgeQ_bounds hL hLnorm hM hM1 hv _).1
        · calc ∏ r : Fin p, normAbs v
                  (rowNormScalar (wedgeQForms q L v (ofFinEmbEquiv.symm s r)))
              ≤ ∏ _r : Fin p, C := Finset.prod_le_prod₀ (fun _ _ ↦ normAbs_nonneg _ _) fun r _ ↦
                  (normAbs_rowNormScalar_wedgeQ_bounds hL hLnorm hM hM1 hv _).2
            _ = C ^ p := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [localTwistedSubspaceDet_def, localTwistedSubspaceDet_def,
        Real.mul_iSup_of_nonneg (inv_nonneg.mpr hfv_pos.le),
        Real.mul_iSup_of_nonneg hfv_pos.le]
      constructor
      · refine Real.iSup_le (fun s ↦ ?_)
          (Real.iSup_nonneg fun _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
        refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove s)
        rw [hpl_eq s, map_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hsc_prod s).1
          (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
      · refine Real.iSup_le (fun s ↦ ?_)
          (Real.iSup_nonneg fun _ ↦
            mul_nonneg hfv_pos.le (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)))
        refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove s)
        rw [hpl_eq s, map_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hsc_prod s).2
          (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
    · simp [f, ite_eq_right hv, localTwistedSubspaceDet_def, wedgeQNormForms_out hLout hv,
        wedgeQForms_out hLout hv]
  set f : Place K → ℝ := fun u ↦ if u ∈ S then C ^ p else 1
  have hfin1 := hasFiniteMulSupport_localTwistedSubspaceDet
    (fun v hv ↦ wedgeQForms_out hLout hv) hcout Q hx_li
  have hfin2 := hasFiniteMulSupport_localTwistedSubspaceDet
    (fun v hv ↦ wedgeQNormForms_out hLout hv) hcout Q hx_li
  let T : Finset (Place K) := S ∪ hfin1.toFinset ∪ hfin2.toFinset
  have hT1 : twistedSubspaceDet (wedgeQForms q L) c Q W =
      ∏ v ∈ T, localTwistedSubspaceDet (wedgeQForms q L) c Q v x := by
    rw [twistedSubspaceDet_eq_of_basis _ _ _ b]
    exact finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦
      Finset.mem_union_left _ (Finset.mem_union_right _ (hfin1.mem_toFinset.mpr hv))
  have hT2 : twistedSubspaceDet (wedgeQNormForms q L) c Q W =
      ∏ v ∈ T, localTwistedSubspaceDet (wedgeQNormForms q L) c Q v x := by
    rw [twistedSubspaceDet_eq_of_basis _ _ _ b]
    exact finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦
      Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hv)
  have hTf : ∏ v ∈ T, f v = B := by
    have hsub : S ⊆ T := fun v hv ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hv)
    calc ∏ v ∈ T, f v = ∏ v ∈ S, f v :=
          (Finset.prod_subset hsub fun v _ hv ↦ ite_eq_right hv).symm
      _ = ∏ _v ∈ S, C ^ p := Finset.prod_congr rfl fun v hv ↦ ite_eq_left hv
      _ = B := by rw [Finset.prod_const, ← pow_mul]
  rw [hT1, hT2]
  constructor
  · rw [← hTf, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun v _ ↦ mul_nonneg (by dsimp [f]; split_ifs <;> positivity)
      (localTwistedSubspaceDet_nonneg _ _ hQ.le v x)) fun v _ ↦ (hloc v).1
  · rw [← hTf, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun v _ ↦ localTwistedSubspaceDet_nonneg _ _ hQ.le v x) fun v _ ↦
      (hloc v).2

end WedgeQSystem

end NumberField

end
