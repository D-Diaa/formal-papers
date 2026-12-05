module

public import PaperLib.Combinatorics.Matroid.CovectorComplex.Basic
public import PaperLib.Combinatorics.OrientedMatroid.PolytopeGale
public import PaperLib.Combinatorics.OrientedMatroid.SignedCircuit
public import PaperLib.Combinatorics.OrientedMatroid.VectorMatroid
public import PaperLib.Combinatorics.SignedMatroid.Orientation

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Oriented Matroid Covector Axioms, Minty's Lemma, Strong Elimination, and Minors

This module develops sign-vector conversions and orthogonality on `OrientedMatroid.SignedSet`,
bridges `OrientedMatroid.SignedMatroid` to `Matroid.Orientation` to establish Minty's colored
painting lemma (`SignedMatroid.minty_lemma`), strong circuit elimination
(`SignedMatroid.strong_circuit_elim`), signed cocircuits and duality (`SignedMatroid.IsCocircuit`,
`SignedMatroid.dual`, `SignedMatroid.dual_dual`), and deletion/contraction minors
(`SignedMatroid.delete`, `SignedMatroid.contract`), constructs the covector complex
`SignedMatroid.toCovectorComplex` with conformal decomposition, verifies cocircuit and duality
witnesses on $U_{2,3}$, and bridges combinatorial signed cocircuits (`SignedMatroid.IsCocircuit`)
with linear-algebraic matrix row-space cocircuits (`OrientedMatroid.IsCocircuit` in
`PaperLib.Combinatorics.OrientedMatroid.PolytopeGale`) on realizable vector oriented matroids.

Note on cocircuit notions: `OrientedMatroid.SignedMatroid.IsCocircuit M D` is a combinatorial
signed cocircuit of an arbitrary (not necessarily realizable) finite signed-circuit oriented
matroid `M : SignedMatroid α` on an arbitrary ground type `α`, whereas
`OrientedMatroid.IsCocircuit A v` (in `PolytopeGale`) is a scalar-valued minimal-support vector in
the row space of a matrix `A : Matrix (Fin r) (Fin m) K` over an arbitrary semiring `K`. On the
realizable vector oriented matroid `vectorSignedMatroid K A.col Set.univ Set.finite_univ` over any
linearly ordered field `K`, the signed cocircuits are precisely the sign patterns of matrix
cocircuits (`vectorSignedMatroid_isCocircuit_iff_exists_matrix_isCocircuit`).

## Main declarations

- `OrientedMatroid.SignedSet`: sign-vector conversions (`ofSignFun`, `toSignFun`), set operations
  (`sdiff`, `map`), and Bland–Las Vergnas orthogonality (`IsOrthogonal`, `IsOrthogonalSign`).
- `OrientedMatroid.SignedMatroid`: signed cocircuits (`IsCocircuit`), Minty's colored painting
  lemma (`minty_lemma`), strong circuit elimination (`strong_circuit_elim`), duality (`dual`), and
  deletion/contraction minors (`delete`, `contract`).
- `OrientedMatroid.SignedMatroid.toCovectorComplex`: covector complex construction, conformal
  cocircuit existence, and conformal decomposition, plus $U_{2,3}$ witnesses.
- `OrientedMatroid.vectorMatroid_col_isCocircuit_iff_exists_matrix_isCocircuit`,
  `OrientedMatroid.isCocircuit_vectorSignedMatroid_of_matrix_isCocircuit`,
  `OrientedMatroid.vectorSignedMatroid_isCocircuit_iff_exists_matrix_isCocircuit`:
  unoriented and signed cocircuit comparison bridge between `OrientedMatroid.IsCocircuit` and
  `OrientedMatroid.SignedMatroid.IsCocircuit` on realizable matrix column matroids.
-/

public section

namespace OrientedMatroid

open PaperLib (CovectorComplex)
open scoped Matroid

/-! ### 1. Sign-Vector Conversions, Operations, and Orthogonality -/

namespace SignedSet

section SignFun

variable {α β : Type*} {S T : SignedSet α} {X Y : α → SignType} {e : α}

/-- Converts a sign vector `X : α → SignType` to a `SignedSet α` with `pos = {e | X e = 1}`
and `neg = {e | X e = -1}`. -/
def ofSignFun (X : α → SignType) : SignedSet α where
  pos := {e | X e = 1}
  neg := {e | X e = -1}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    change X _ = 1 at h1; change X _ = -1 at h2; rw [h1] at h2; cases h2

/-- Definitional unfolding of `OrientedMatroid.SignedSet.ofSignFun`. -/
theorem ofSignFun_def (X : α → SignType) :
    ofSignFun X = ⟨{e | X e = 1}, {e | X e = -1}, Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      change X _ = 1 at h1; change X _ = -1 at h2; rw [h1] at h2; cases h2⟩ := by
  rw [ofSignFun]

@[simp, grind =] theorem ofSignFun_pos (X : α → SignType) :
    (ofSignFun X).pos = {e | X e = 1} := by rw [ofSignFun]

@[simp, grind =] theorem ofSignFun_neg (X : α → SignType) :
    (ofSignFun X).neg = {e | X e = -1} := by rw [ofSignFun]

@[grind =] theorem mem_ofSignFun_pos_iff : e ∈ (ofSignFun X).pos ↔ X e = 1 := by
  rw [ofSignFun_pos]; rfl

@[grind =] theorem mem_ofSignFun_neg_iff : e ∈ (ofSignFun X).neg ↔ X e = -1 := by
  rw [ofSignFun_neg]; rfl

@[simp, grind =] theorem ofSignFun_support (X : α → SignType) :
    (ofSignFun X).support = CovectorComplex.support X := by
  ext x; simp only [support_def, ofSignFun_pos, ofSignFun_neg, Set.mem_union,
    Set.mem_ofPred_eq, CovectorComplex.mem_support, ne_eq]
  rcases SignType.trichotomy (X x) with h | h | h <;> simp [h]

@[simp, grind =] theorem ofSignFun_zero :
    ofSignFun (0 : α → SignType) = SignedSet.empty := by ext x <;> simp

@[simp, grind =] theorem ofSignFun_neg_fun (X : α → SignType) :
    ofSignFun (-X) = -ofSignFun X := by ext x <;> simp [neg_eq_iff_eq_neg]

/-- `ofSignFun` is injective. -/
theorem ofSignFun_injective : Function.Injective (ofSignFun : (α → SignType) → SignedSet α) :=
  fun X₁ X₂ h ↦ funext fun x ↦ by
    have hp := congrArg (fun S ↦ x ∈ S.pos) h
    have hn := congrArg (fun S ↦ x ∈ S.neg) h
    simp only [mem_ofSignFun_pos_iff, mem_ofSignFun_neg_iff, eq_iff_iff] at hp hn
    rcases SignType.trichotomy (X₁ x) with h1 | h1 | h1 <;>
      rcases SignType.trichotomy (X₂ x) with h2 | h2 | h2 <;> simp_all

/-- Converts a signed set `S : SignedSet α` to a `SignType`-valued vector equal to `1` on
`S.pos`, `-1` on `S.neg`, and `0` outside `S.support`. -/
noncomputable def toSignFun (S : SignedSet α) (e : α) : SignType := by
  classical exact if e ∈ S.pos then 1 else if e ∈ S.neg then -1 else 0

/-- Definitional unfolding of `OrientedMatroid.SignedSet.toSignFun`. -/
theorem toSignFun_def (S : SignedSet α) : S.toSignFun = fun e ↦ by
    classical exact if e ∈ S.pos then 1 else if e ∈ S.neg then -1 else 0 :=
  funext fun _ ↦ by rw [toSignFun]

@[simp, grind =] theorem toSignFun_eq_one_iff : S.toSignFun e = 1 ↔ e ∈ S.pos := by
  classical
  rw [toSignFun_def]; by_cases hp : e ∈ S.pos <;> by_cases hn : e ∈ S.neg <;> simp [hp, hn]

@[simp, grind =] theorem toSignFun_eq_neg_one_iff : S.toSignFun e = -1 ↔ e ∈ S.neg := by
  classical
  rw [toSignFun_def]; by_cases hp : e ∈ S.pos
  · simp [hp, S.notMem_neg_of_mem_pos hp]
  · by_cases hn : e ∈ S.neg <;> simp [hp, hn]

@[simp, grind =] theorem toSignFun_eq_zero_iff : S.toSignFun e = 0 ↔ e ∉ S.support := by
  classical
  rw [toSignFun_def, mem_support_iff, not_or]
  by_cases hp : e ∈ S.pos <;> by_cases hn : e ∈ S.neg <;> simp [hp, hn]

theorem toSignFun_apply_of_mem_pos (he : e ∈ S.pos) : S.toSignFun e = 1 :=
  toSignFun_eq_one_iff.mpr he

theorem toSignFun_apply_of_mem_neg (he : e ∈ S.neg) : S.toSignFun e = -1 :=
  toSignFun_eq_neg_one_iff.mpr he

theorem toSignFun_apply_of_notMem_support (he : e ∉ S.support) : S.toSignFun e = 0 :=
  toSignFun_eq_zero_iff.mpr he

@[simp, grind =] theorem support_toSignFun (S : SignedSet α) :
    CovectorComplex.support S.toSignFun = S.support := by
  ext e; rw [CovectorComplex.mem_support, ne_eq, toSignFun_eq_zero_iff, not_not]

@[simp, grind =] theorem ofSignFun_toSignFun (S : SignedSet α) : ofSignFun S.toSignFun = S := by
  ext e <;> simp

@[simp, grind =] theorem toSignFun_ofSignFun (X : α → SignType) :
    (ofSignFun X).toSignFun = X := ofSignFun_injective (ofSignFun_toSignFun _)

theorem toSignFun_injective : Function.Injective (toSignFun : SignedSet α → (α → SignType)) :=
  fun _ _ h ↦ by simpa using congrArg ofSignFun h

@[simp, grind =] theorem toSignFun_neg (S : SignedSet α) : (-S).toSignFun = -S.toSignFun :=
  ofSignFun_injective (by simp)

@[simp, grind =] theorem toSignFun_empty :
    (SignedSet.empty : SignedSet α).toSignFun = 0 := by ext e; simp

@[simp, grind =] theorem toSignFun_eq_zero_iff_empty :
    S.toSignFun = 0 ↔ S = SignedSet.empty :=
  ⟨fun h ↦ support_eq_empty_iff.mp (by rw [← support_toSignFun, h, CovectorComplex.support_zero]),
    fun h ↦ h ▸ toSignFun_empty⟩

/-- Removing a set `F` from the support of `S : SignedSet α`. -/
def sdiff (S : SignedSet α) (F : Set α) : SignedSet α where
  pos := S.pos \ F
  neg := S.neg \ F
  disjoint := S.disjoint.mono Set.sdiff_subset Set.sdiff_subset

/-- Definitional unfolding of `OrientedMatroid.SignedSet.sdiff`. -/
theorem sdiff_def (S : SignedSet α) (F : Set α) :
    S.sdiff F = ⟨S.pos \ F, S.neg \ F, S.disjoint.mono Set.sdiff_subset Set.sdiff_subset⟩ := by
  rw [sdiff]

@[simp, grind =] theorem sdiff_pos (S : SignedSet α) (F : Set α) :
    (S.sdiff F).pos = S.pos \ F := by rw [sdiff]

@[simp, grind =] theorem sdiff_neg_set (S : SignedSet α) (F : Set α) :
    (S.sdiff F).neg = S.neg \ F := by rw [sdiff]

@[simp, grind =] theorem sdiff_support (S : SignedSet α) (F : Set α) :
    (S.sdiff F).support = S.support \ F := by
  ext e; simp only [mem_support_iff, sdiff_pos, sdiff_neg_set, Set.mem_sdiff]; tauto

@[simp, grind =] theorem sdiff_neg (S : SignedSet α) (F : Set α) :
    (-S).sdiff F = -(S.sdiff F) := by ext e <;> simp

/-- Pushforward of a signed set along an injective map `f : α → β`. -/
def map (f : α → β) (hf : Function.Injective f) (S : SignedSet α) : SignedSet β where
  pos := f '' S.pos
  neg := f '' S.neg
  disjoint := Set.disjoint_image_of_injective hf S.disjoint

/-- Definitional unfolding of `OrientedMatroid.SignedSet.map`. -/
theorem map_def (f : α → β) (hf : Function.Injective f) (S : SignedSet α) :
    S.map f hf = ⟨f '' S.pos, f '' S.neg, Set.disjoint_image_of_injective hf S.disjoint⟩ := by
  rw [map]

@[simp, grind =] theorem map_pos (f : α → β) (hf : Function.Injective f) (S : SignedSet α) :
    (S.map f hf).pos = f '' S.pos := by rw [map]

@[simp, grind =] theorem map_neg_set (f : α → β) (hf : Function.Injective f) (S : SignedSet α) :
    (S.map f hf).neg = f '' S.neg := by rw [map]

@[simp, grind =] theorem map_support (f : α → β) (hf : Function.Injective f) (S : SignedSet α) :
    (S.map f hf).support = f '' S.support := by simp [support_def, Set.image_union]

@[simp, grind =] theorem map_neg (f : α → β) (hf : Function.Injective f) (S : SignedSet α) :
    (-S).map f hf = -(S.map f hf) := by ext y <;> simp

@[simp, grind =] theorem map_empty (f : α → β) (hf : Function.Injective f) :
    (SignedSet.empty : SignedSet α).map f hf = SignedSet.empty := by ext y <;> simp

end SignFun

section Orthogonality

variable {α : Type*} {X Y : SignedSet α}

/-- **Oriented-matroid orthogonality** of signed sets `X, Y : SignedSet α`: `X` and `Y` agree at
some common element iff they oppose at some common element. -/
def IsOrthogonal (X Y : SignedSet α) : Prop :=
  (X.pos ∩ Y.pos ∪ X.neg ∩ Y.neg).Nonempty ↔ (X.pos ∩ Y.neg ∪ X.neg ∩ Y.pos).Nonempty

/-- Definitional unfolding of `OrientedMatroid.SignedSet.IsOrthogonal`. -/
theorem isOrthogonal_def (X Y : SignedSet α) : X.IsOrthogonal Y =
    ((X.pos ∩ Y.pos ∪ X.neg ∩ Y.neg).Nonempty ↔
      (X.pos ∩ Y.neg ∪ X.neg ∩ Y.pos).Nonempty) := by
  rw [IsOrthogonal]

/-- Orthogonality of a sign vector `X : α → SignType` with a signed set `S : SignedSet α`. -/
def IsOrthogonalSign (X : α → SignType) (S : SignedSet α) : Prop := IsOrthogonal (ofSignFun X) S

/-- Definitional unfolding of `OrientedMatroid.SignedSet.IsOrthogonalSign`. -/
theorem isOrthogonalSign_def (X : α → SignType) (S : SignedSet α) :
    IsOrthogonalSign X S = IsOrthogonal (ofSignFun X) S := by
  rw [IsOrthogonalSign]

theorem isOrthogonal_symm (h : X.IsOrthogonal Y) : Y.IsOrthogonal X := by
  simp only [isOrthogonal_def] at h ⊢
  rwa [Set.inter_comm Y.pos X.pos, Set.inter_comm Y.neg X.neg, Set.inter_comm Y.pos X.neg,
    Set.inter_comm Y.neg X.pos, Set.union_comm (X.neg ∩ Y.pos)]

theorem isOrthogonal_comm : X.IsOrthogonal Y ↔ Y.IsOrthogonal X :=
  ⟨isOrthogonal_symm, isOrthogonal_symm⟩

@[simp, grind =] theorem isOrthogonal_neg_right : X.IsOrthogonal (-Y) ↔ X.IsOrthogonal Y := by
  simp only [isOrthogonal_def, neg_pos, neg_neg_eq_pos]; exact iff_comm

@[simp, grind =] theorem isOrthogonal_neg_left : (-X).IsOrthogonal Y ↔ X.IsOrthogonal Y := by
  rw [isOrthogonal_comm, isOrthogonal_neg_right, isOrthogonal_comm]

@[simp] theorem isOrthogonal_empty_left (Y : SignedSet α) : SignedSet.empty.IsOrthogonal Y := by
  simp [isOrthogonal_def]

@[simp] theorem isOrthogonal_empty_right (X : SignedSet α) : X.IsOrthogonal SignedSet.empty := by
  simp [isOrthogonal_def]

theorem isOrthogonal_of_disjoint (h : Disjoint X.support Y.support) : X.IsOrthogonal Y := by
  have h0 : ∀ A B : Set α, A ⊆ X.support → B ⊆ Y.support → A ∩ B = ∅ :=
    fun _ _ hA hB ↦ (h.mono hA hB).inter_eq
  simp [isOrthogonal_def, h0 _ _ X.pos_subset_support Y.pos_subset_support,
    h0 _ _ X.neg_subset_support Y.neg_subset_support,
    h0 _ _ X.pos_subset_support Y.neg_subset_support,
    h0 _ _ X.neg_subset_support Y.pos_subset_support]

private lemma sign_mul_eq_one_iff (a b : SignType) :
    a * b = 1 ↔ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by revert a b; decide

private lemma sign_mul_eq_neg_one_iff (a b : SignType) :
    a * b = -1 ↔ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by revert a b; decide

theorem isOrthogonalSign_iff_mul (X : α → SignType) (S : SignedSet α) :
    IsOrthogonalSign X S ↔ ((∃ e, X e * S.toSignFun e = 1) ↔ (∃ e, X e * S.toSignFun e = -1)) := by
  rw [isOrthogonalSign_def, isOrthogonal_def]
  simp only [sign_mul_eq_one_iff, sign_mul_eq_neg_one_iff, Set.Nonempty, Set.mem_union,
    Set.mem_inter_iff, mem_ofSignFun_pos_iff, mem_ofSignFun_neg_iff, toSignFun_eq_one_iff,
    toSignFun_eq_neg_one_iff]

@[simp, grind =] theorem isOrthogonalSign_neg_left (X : α → SignType) (S : SignedSet α) :
    IsOrthogonalSign (-X) S ↔ IsOrthogonalSign X S := by simp [isOrthogonalSign_def]

@[simp, grind =] theorem isOrthogonalSign_neg_right (X : α → SignType) (S : SignedSet α) :
    IsOrthogonalSign X (-S) ↔ IsOrthogonalSign X S := by simp [isOrthogonalSign_def]

theorem isOrthogonalSign_comp {X Y : α → SignType} {S : SignedSet α}
    (hX : IsOrthogonalSign X S) (hY : IsOrthogonalSign Y S) :
    IsOrthogonalSign (CovectorComplex.comp X Y) S := by
  classical
  rw [isOrthogonalSign_iff_mul] at hX hY ⊢
  by_cases hdisj : Disjoint (CovectorComplex.support X) S.support
  · have hcomp : ∀ e, CovectorComplex.comp X Y e * S.toSignFun e = Y e * S.toSignFun e :=
      fun e ↦ if he : e ∈ S.support then by
        rw [CovectorComplex.comp_apply_of_zero Y
          (not_not.mp fun h ↦ Set.disjoint_left.mp hdisj h he)]
      else by simp [toSignFun_apply_of_notMem_support he]
    simpa only [hcomp] using hY
  · obtain ⟨e, heX, heS⟩ := Set.not_disjoint_iff.mp hdisj
    have hmul0 : X e * S.toSignFun e ≠ 0 :=
      mul_ne_zero heX fun h0 ↦ (toSignFun_eq_zero_iff.mp h0) heS
    have h12 : (∃ a, X a * S.toSignFun a = 1) ∧ (∃ b, X b * S.toSignFun b = -1) := by
      rcases SignType.trichotomy (X e * S.toSignFun e) with hm | hm | hm
      exacts [⟨hX.mpr ⟨e, hm⟩, ⟨e, hm⟩⟩, False.elim (hmul0 hm), ⟨⟨e, hm⟩, hX.mp ⟨e, hm⟩⟩]
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h12
    refine iff_of_true ⟨a, ?_⟩ ⟨b, ?_⟩
    · rwa [CovectorComplex.comp_apply_of_ne_zero Y fun h0 ↦ by rw [h0, zero_mul] at ha; cases ha]
    · rwa [CovectorComplex.comp_apply_of_ne_zero Y fun h0 ↦ by rw [h0, zero_mul] at hb; cases hb]

end Orthogonality

end SignedSet

/-! ### 2. Bridge to `Matroid.Orientation`, Minty's Lemma, Strong Elimination, Duality & Minors -/

private def toMatroidSignedSet {α : Type*} (S : SignedSet α) : Matroid.SignedSet α :=
  ⟨S.pos, S.neg, S.disjoint⟩

private def ofMatroidSignedSet {α : Type*} (S : Matroid.SignedSet α) : SignedSet α :=
  ⟨S.pos, S.neg, S.disjoint⟩

@[simp] private lemma ofMatroid_toMatroid {α : Type*} (S : SignedSet α) :
    ofMatroidSignedSet (toMatroidSignedSet S) = S := by cases S; rfl

@[simp] private lemma toMatroid_ofMatroid {α : Type*} (S : Matroid.SignedSet α) :
    toMatroidSignedSet (ofMatroidSignedSet S) = S := by cases S; rfl

@[simp] private lemma toMatroidSignedSet_supp {α : Type*} (S : SignedSet α) :
    (toMatroidSignedSet S).supp = S.support := rfl

@[simp] private lemma ofMatroidSignedSet_support {α : Type*} (S : Matroid.SignedSet α) :
    (ofMatroidSignedSet S).support = S.supp := rfl

@[simp] private lemma toMatroidSignedSet_neg {α : Type*} (S : SignedSet α) :
    toMatroidSignedSet (-S) = -toMatroidSignedSet S := rfl

@[simp] private lemma ofMatroidSignedSet_neg {α : Type*} (S : Matroid.SignedSet α) :
    ofMatroidSignedSet (-S) = -ofMatroidSignedSet S := rfl

@[simp] private lemma toMatroidSignedSet_sdiff {α : Type*} (S : SignedSet α) (F : Set α) :
    toMatroidSignedSet (S.sdiff F) = (toMatroidSignedSet S).sdiff F := by
  ext e <;> simp [toMatroidSignedSet, SignedSet.sdiff_def]

@[simp] private lemma ofMatroidSignedSet_sdiff {α : Type*} (S : Matroid.SignedSet α)
    (F : Set α) : ofMatroidSignedSet (S.sdiff F) = (ofMatroidSignedSet S).sdiff F := by
  ext e <;> simp [ofMatroidSignedSet, SignedSet.sdiff_def]

private lemma toMatroid_ne_and_ne_neg {α : Type*} {A B : SignedSet α} {e : α}
    (hne : A ≠ -B) (heA : e ∈ A.pos) (heB : e ∈ B.neg) :
    toMatroidSignedSet B ≠ toMatroidSignedSet A ∧ toMatroidSignedSet B ≠ -toMatroidSignedSet A :=
  ⟨fun h ↦ SignedSet.notMem_neg_of_mem_pos heA
    ((by simpa using congrArg ofMatroidSignedSet h : B = A) ▸ heB),
   fun h ↦ hne (neg_eq_iff_eq_neg.mp
     (by simpa using congrArg ofMatroidSignedSet h : B = -A).symm)⟩

private lemma toMatroid_apply_eq_iff {α : Type*} (X Y : SignedSet α) (e : α) :
    ((e ∈ (toMatroidSignedSet X).supp ∩ (toMatroidSignedSet Y).supp ∧
        toMatroidSignedSet X e = toMatroidSignedSet Y e) ↔
        e ∈ X.pos ∩ Y.pos ∪ X.neg ∩ Y.neg) ∧
      ((e ∈ (toMatroidSignedSet X).supp ∩ (toMatroidSignedSet Y).supp ∧
        toMatroidSignedSet X e = -toMatroidSignedSet Y e) ↔
        e ∈ X.pos ∩ Y.neg ∪ X.neg ∩ Y.pos) := by
  refine ⟨⟨fun ⟨⟨hx, hy⟩, h⟩ ↦ ?_, ?_⟩, ⟨fun ⟨⟨hx, hy⟩, h⟩ ↦ ?_, ?_⟩⟩
  · rcases hx with hxp | hxn <;> rcases hy with hyp | hyn
    · exact Or.inl ⟨hxp, hyp⟩
    · rw [Matroid.SignedSet.apply_of_mem_pos hxp, Matroid.SignedSet.apply_of_mem_neg hyn] at h
      cases h
    · rw [Matroid.SignedSet.apply_of_mem_neg hxn, Matroid.SignedSet.apply_of_mem_pos hyp] at h
      cases h
    · exact Or.inr ⟨hxn, hyn⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨Or.inl h1, Or.inl h2⟩, by rw [Matroid.SignedSet.apply_of_mem_pos h1,
        Matroid.SignedSet.apply_of_mem_pos h2]⟩
    · exact ⟨⟨Or.inr h1, Or.inr h2⟩, by rw [Matroid.SignedSet.apply_of_mem_neg h1,
        Matroid.SignedSet.apply_of_mem_neg h2]⟩
  · rcases hx with hxp | hxn <;> rcases hy with hyp | hyn
    · rw [Matroid.SignedSet.apply_of_mem_pos hxp, Matroid.SignedSet.apply_of_mem_pos hyp] at h
      cases h
    · exact Or.inl ⟨hxp, hyn⟩
    · exact Or.inr ⟨hxn, hyp⟩
    · rw [Matroid.SignedSet.apply_of_mem_neg hxn, Matroid.SignedSet.apply_of_mem_neg hyn] at h
      cases h
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨Or.inl h1, Or.inr h2⟩, by rw [Matroid.SignedSet.apply_of_mem_pos h1,
        Matroid.SignedSet.apply_of_mem_neg h2, neg_neg]⟩
    · exact ⟨⟨Or.inr h1, Or.inl h2⟩, by rw [Matroid.SignedSet.apply_of_mem_neg h1,
        Matroid.SignedSet.apply_of_mem_pos h2]⟩

private lemma isOrthogonal_iff_matroid_orthogonal {α : Type*} (X Y : SignedSet α) :
    X.IsOrthogonal Y ↔ (toMatroidSignedSet X).Orthogonal (toMatroidSignedSet Y) := by
  rw [Matroid.SignedSet.orthogonal_iff_exists_same_and_opp,
    exists_congr fun e ↦ (toMatroid_apply_eq_iff X Y e).1,
    exists_congr fun e ↦ (toMatroid_apply_eq_iff X Y e).2]
  refine ⟨fun h ⟨e, hx, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hm : e ∈ X.pos ∩ Y.pos ∪ X.neg ∩ Y.neg ∨ e ∈ X.pos ∩ Y.neg ∪ X.neg ∩ Y.pos := by
      rcases hx with hxp | hxn <;> rcases hy with hyp | hyn
      exacts [Or.inl (Or.inl ⟨hxp, hyp⟩), Or.inr (Or.inl ⟨hxp, hyn⟩),
        Or.inr (Or.inr ⟨hxn, hyp⟩), Or.inl (Or.inr ⟨hxn, hyn⟩)]
    rw [SignedSet.isOrthogonal_def] at h
    exact hm.elim (fun h1 ↦ ⟨⟨e, h1⟩, h.mp ⟨e, h1⟩⟩) (fun h2 ↦ ⟨h.mpr ⟨e, h2⟩, ⟨e, h2⟩⟩)
  · by_cases hne : ((toMatroidSignedSet X).supp ∩ (toMatroidSignedSet Y).supp).Nonempty
    · rw [SignedSet.isOrthogonal_def]; exact iff_of_true (h hne).1 (h hne).2
    · exact SignedSet.isOrthogonal_of_disjoint
        (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))

private def signedMatroidToOrientation {α : Type*} (M : SignedMatroid α) :
    M.toMatroid.Orientation where
  circuits := toMatroidSignedSet '' {C | M.IsCircuit C}
  isSignature_circuits := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨C, hC, rfl⟩; exact ⟨hC.toMatroid_isCircuit, -C, M.isCircuit_neg hC, rfl⟩
    · intro S hS; obtain ⟨C, hC, rfl⟩ := M.toMatroid_isCircuit_iff.mp hS
      exact ⟨hC.support_nonempty, toMatroidSignedSet C, ⟨C, hC, rfl⟩, rfl⟩
    · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hsupp
      rcases M.eq_or_eq_neg_of_support_eq hC₂ hC₁ hsupp.symm with rfl | rfl
      exacts [Or.inl rfl, Or.inr (toMatroidSignedSet_neg _)]
  circuit_elim := by
    rintro _ _ ⟨C₀, hC₀, rfl⟩ ⟨C₁, hC₁, rfl⟩ _ hneg e ⟨he0, he1⟩
    obtain ⟨C₃, hC₃, hp, hn⟩ := M.circuit_elim hC₀ hC₁
      (fun h ↦ hneg (by rw [h, toMatroidSignedSet_neg, neg_neg])) he0 he1
    exact ⟨toMatroidSignedSet C₃, ⟨C₃, hC₃, rfl⟩, hp, hn⟩

private lemma mem_signedMatroidToOrientation_circuits_iff {α : Type*} {M : SignedMatroid α}
    {C : Matroid.SignedSet α} :
    C ∈ (signedMatroidToOrientation M).circuits ↔ M.IsCircuit (ofMatroidSignedSet C) :=
  ⟨fun ⟨_, hC₀, h⟩ ↦ by simpa [← h] using hC₀,
    fun hC ↦ ⟨ofMatroidSignedSet C, hC, toMatroid_ofMatroid C⟩⟩

namespace SignedMatroid

section CocircuitsAndMinty

variable {α : Type*} {M : SignedMatroid α} {C D : SignedSet α}

/-- A signed set `D : SignedSet α` is a **signed cocircuit** of `M : SignedMatroid α` if
`D.support` is a cocircuit of `M.toMatroid` and `D` is orthogonal to every signed circuit of `M`.

Unlike `OrientedMatroid.IsCocircuit` (a scalar-valued minimal-support row-space vector of a
matrix `A : Matrix (Fin r) (Fin m) K` over a semiring `K`), this predicate applies to any
abstract (possibly non-realizable) finite signed-circuit oriented matroid on an arbitrary type
`α`. For realizable matrix column matroids over a linearly ordered field `K`, the two notions
correspond via sign extraction
(`OrientedMatroid.vectorSignedMatroid_isCocircuit_iff_exists_matrix_isCocircuit`). -/
def IsCocircuit (M : SignedMatroid α) (D : SignedSet α) : Prop :=
  M.toMatroid.IsCocircuit D.support ∧ ∀ C : SignedSet α, M.IsCircuit C → C.IsOrthogonal D

/-- Definitional unfolding of `OrientedMatroid.SignedMatroid.IsCocircuit`. -/
theorem isCocircuit_def (M : SignedMatroid α) (D : SignedSet α) : M.IsCocircuit D =
    (M.toMatroid.IsCocircuit D.support ∧ ∀ C : SignedSet α, M.IsCircuit C → C.IsOrthogonal D) := by
  rw [IsCocircuit]

theorem isCocircuit_iff : M.IsCocircuit D ↔
    M.toMatroid.IsCocircuit D.support ∧ ∀ C : SignedSet α, M.IsCircuit C → C.IsOrthogonal D := by
  rw [isCocircuit_def]

private lemma isCocircuit_iff_mem_cocircuits (M : SignedMatroid α) (D : SignedSet α) :
    M.IsCocircuit D ↔ toMatroidSignedSet D ∈ (signedMatroidToOrientation M).cocircuits := by
  rw [isCocircuit_iff, Matroid.Orientation.cocircuits_def]
  simp only [toMatroidSignedSet_supp, Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  exact ⟨fun h C hC ↦ by
      rw [mem_signedMatroidToOrientation_circuits_iff] at hC
      simpa only [toMatroid_ofMatroid] using
        (isOrthogonal_iff_matroid_orthogonal (ofMatroidSignedSet C) D).mp (h _ hC),
    fun h C hC ↦ (isOrthogonal_iff_matroid_orthogonal C D).mpr (h _ ⟨C, hC, rfl⟩)⟩

theorem isCocircuit_subset_ground (hD : M.IsCocircuit D) : D.support ⊆ M.E :=
  (isCocircuit_iff.mp hD).1.subset_ground

theorem IsCocircuit.support_nonempty (hD : M.IsCocircuit D) : D.support.Nonempty :=
  (isCocircuit_iff.mp hD).1.nonempty

theorem not_isCocircuit_empty (M : SignedMatroid α) : ¬ M.IsCocircuit SignedSet.empty :=
  fun h ↦ h.support_nonempty.ne_empty SignedSet.empty_support

theorem isCocircuit_neg (hD : M.IsCocircuit D) : M.IsCocircuit (-D) := by
  rw [isCocircuit_iff] at hD ⊢
  exact ⟨by simpa using hD.1, fun C hC ↦ SignedSet.isOrthogonal_neg_right.mpr (hD.2 C hC)⟩

@[simp, grind =] theorem isCocircuit_neg_iff : M.IsCocircuit (-D) ↔ M.IsCocircuit D :=
  ⟨fun h ↦ by simpa using isCocircuit_neg h, isCocircuit_neg⟩

theorem IsCocircuit.eq_or_eq_neg_of_subset {D₁ D₂ : SignedSet α}
    (h₁ : M.IsCocircuit D₁) (h₂ : M.IsCocircuit D₂) (hsub : D₁.support ⊆ D₂.support) :
    D₁ = D₂ ∨ D₁ = -D₂ := by
  have heq : D₁.support = D₂.support :=
    (Matroid.isCocircuit_def.mp h₁.1).eq_of_subset_isCircuit (Matroid.isCocircuit_def.mp h₂.1) hsub
  rcases (signedMatroidToOrientation M).isSignature_cocircuits.eq_or_eq_neg_of_supp_eq
      ((isCocircuit_iff_mem_cocircuits M D₁).mp h₁)
      ((isCocircuit_iff_mem_cocircuits M D₂).mp h₂) heq with h | h
  · exact Or.inl (by simpa using congrArg ofMatroidSignedSet h.symm)
  · exact Or.inr (neg_eq_iff_eq_neg.mp
      (by simpa using congrArg ofMatroidSignedSet h : D₂ = -D₁).symm)

/-- **Exclusivity of Minty's Colored Painting Lemma** for `SignedMatroid`. -/
theorem not_exists_isCircuit_and_isCocircuit_colored (M : SignedMatroid α) {e : α}
    {R G W : Set α} (hGW : Disjoint G W) :
    ¬ ((∃ C : SignedSet α, M.IsCircuit C ∧ e ∈ C.pos ∧
          C.support ⊆ R ∪ G ∧ C.support ∩ R ⊆ C.pos) ∧
        (∃ D : SignedSet α, M.IsCocircuit D ∧ e ∈ D.pos ∧
          D.support ⊆ R ∪ W ∧ D.support ∩ R ⊆ D.pos)) := by
  rintro ⟨⟨C, hC, heC, hCRG, hCRp⟩, ⟨D, hD, heD, hDRW, hDRp⟩⟩
  exact Matroid.not_exists_isCircuit_and_isCocircuit_colored_of_orthogonal
    (fun _ hC' _ hD' ↦ (signedMatroidToOrientation M).orthogonal_of_mem hC' hD') hGW
    ⟨⟨toMatroidSignedSet C, ⟨C, hC, rfl⟩, heC, hCRG, hCRp⟩,
      ⟨toMatroidSignedSet D, (isCocircuit_iff_mem_cocircuits M D).mp hD, heD, hDRW, hDRp⟩⟩

/-- **Minty's Colored Painting Lemma** for `SignedMatroid`: for any tripartition `M.E = R ∪ G ∪ W`
with `e ∈ R`, either there is a signed circuit of `M` through `e` avoiding `W` and positive on `R`,
or there is a signed cocircuit of `M` through `e` avoiding `G` and positive on `R`. -/
theorem minty_lemma (M : SignedMatroid α) {e : α} {R G W : Set α}
    (hpart : M.E = R ∪ G ∪ W) (heR : e ∈ R)
    (hRG : Disjoint R G) (hRW : Disjoint R W) (hGW : Disjoint G W) :
    (∃ C : SignedSet α, M.IsCircuit C ∧ e ∈ C.pos ∧
        C.support ⊆ R ∪ G ∧ C.support ∩ R ⊆ C.pos) ∨
      (∃ D : SignedSet α, M.IsCocircuit D ∧ e ∈ D.pos ∧
        D.support ⊆ R ∪ W ∧ D.support ∩ R ⊆ D.pos) := by
  let hO := signedMatroidToOrientation M
  rcases Matroid.exists_isCircuit_or_isCocircuit_colored_of_orthogonal hO.isSignature_circuits
      hO.isSignature_cocircuits (fun _ hC _ hD ↦ hO.orthogonal_of_mem hC hD) hpart heR hRG hRW hGW
    with ⟨C, hC, heC, hCRG, hCRp⟩ | ⟨D, hD, heD, hDRW, hDRp⟩
  · exact Or.inl ⟨ofMatroidSignedSet C,
      mem_signedMatroidToOrientation_circuits_iff.mp hC, heC, hCRG, hCRp⟩
  · exact Or.inr ⟨ofMatroidSignedSet D,
      (isCocircuit_iff_mem_cocircuits M _).mpr (by simpa using hD), heD, hDRW, hDRp⟩

private lemma strong_circuit_elim_left {M : SignedMatroid α} {C₁ C₂ : SignedSet α} {e f : α}
    (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (he₁ : e ∈ C₁.pos) (he₂ : e ∈ C₂.neg)
    (hf : f ∈ C₁.pos \ C₂.neg ∪ C₁.neg \ C₂.pos) :
    ∃ C₃ : SignedSet α, M.IsCircuit C₃ ∧ f ∈ C₃.support ∧
      C₃.pos ⊆ (C₁.pos ∪ C₂.pos) \ {e} ∧ C₃.neg ⊆ (C₁.neg ∪ C₂.neg) \ {e} := by
  classical
  let hO := signedMatroidToOrientation M; let R₀ := C₁.support ∪ C₂.support
  have hR₀E : R₀ ⊆ M.E := Set.union_subset (M.subset_ground hC₁) (M.subset_ground hC₂)
  let T := C₁.neg ∪ C₂.neg; let O' := hO.reorient T
  let G := ((C₁.pos ∩ C₂.neg) ∪ (C₁.neg ∩ C₂.pos)) \ {e}
  let W := {e} ∪ (M.E \ R₀); let R := R₀ \ (W ∪ G)
  have hGR₀ : G ⊆ R₀ := fun _ hx ↦ Or.inl (hx.1.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  have hpart : M.E = R ∪ G ∪ W := by
    ext x; simp only [R, W, G, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ if hxR₀ : x ∈ R₀ then if hWG : x ∈ W ∪ G then
        hWG.elim Or.inr (Or.inl ∘ Or.inr) else Or.inl (Or.inl ⟨hxR₀, hWG⟩)
      else Or.inr (Or.inr ⟨hx, hxR₀⟩), fun h ↦ by rcases h with (⟨hx, _⟩ | hG) | (rfl | ⟨hx, _⟩)
        <;> first | exact hR₀E hx | exact hR₀E (hGR₀ hG) |
          exact M.subset_ground hC₁ (Or.inl he₁) | exact hx⟩
  have hfC₁ : f ∈ C₁.support := hf.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hf_ne : f ≠ e := fun h ↦ by
    subst h; exact hf.elim (fun k ↦ k.2 he₂) (fun k ↦ C₁.notMem_neg_of_mem_pos he₁ k.1)
  have hfG : f ∉ G := fun ⟨hsep, _⟩ ↦ hf.elim
    (fun h ↦ hsep.elim (fun k ↦ h.2 k.2) (fun k ↦ C₁.notMem_neg_of_mem_pos h.1 k.1))
    (fun h ↦ hsep.elim (fun k ↦ C₁.notMem_pos_of_mem_neg h.1 k.1) (fun k ↦ h.2 k.2))
  have hGW : Disjoint G W := Set.disjoint_left.mpr fun _ hxG hxW ↦
    hxW.elim (fun h ↦ hxG.2 h) fun h ↦ h.2 (hGR₀ hxG)
  have hC_R : ∀ (A B : SignedSet α), (A = C₁ ∧ B = C₂) ∨ (A = C₂ ∧ B = C₁) →
      ∀ x ∈ ((toMatroidSignedSet A).reorient T).supp ∩ R,
        ((toMatroidSignedSet A).reorient T) x = 1 := by
    intro A B hAB x ⟨hxA, _, hxWG⟩; rw [Matroid.SignedSet.reorient_supp] at hxA
    rcases hxA with hxp | hxn
    · have hxT : x ∉ T := fun hxT ↦ by
        have hxBn : x ∈ B.neg := by
          rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxT.elim (fun hA ↦ False.elim (A.notMem_neg_of_mem_pos hxp hA)) id
          · exact hxT.elim id (fun hA ↦ False.elim (A.notMem_neg_of_mem_pos hxp hA))
        rcases eq_or_ne x e with rfl | hxe
        · exact hxWG (Or.inl (Or.inl rfl))
        · refine hxWG (Or.inr ⟨?_, hxe⟩)
          rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [Or.inl ⟨hxp, hxBn⟩, Or.inr ⟨hxBn, hxp⟩]
      rw [(toMatroidSignedSet A).reorient_apply_of_notMem hxT,
        Matroid.SignedSet.apply_of_mem_pos hxp]
    · have hxT : x ∈ T := by
        rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inl hxn, Or.inr hxn]
      rw [(toMatroidSignedSet A).reorient_apply_of_mem hxT, Matroid.SignedSet.apply_of_mem_neg hxn]
      decide
  rcases Matroid.exists_isCircuit_or_isCocircuit_colored_of_orthogonal O'.isSignature_circuits
      O'.isSignature_cocircuits (fun _ hC' _ hD' ↦ O'.orthogonal_of_mem hC' hD')
      hpart ⟨Or.inl hfC₁, fun h ↦ h.elim (fun h ↦ h.elim hf_ne fun k ↦ k.2 (Or.inl hfC₁)) hfG⟩
      (Set.disjoint_sdiff_left.mono_right Set.subset_union_right)
      (Set.disjoint_sdiff_left.mono_right Set.subset_union_left) hGW with
    ⟨C', hC', hfC'p, hC'sub, hC'Rp⟩ | ⟨D', hD', hfD'p, hD'sub, hD'Rp⟩
  · obtain ⟨mC, hmC, rfl⟩ := hC'
    have hne_e : ∀ x ∈ R ∪ G, x ≠ e := fun x hx h ↦
      (h ▸ hx).elim (fun k ↦ k.2 (Or.inl (Or.inl rfl))) fun k ↦ k.2 rfl
    refine ⟨ofMatroidSignedSet mC, mem_signedMatroidToOrientation_circuits_iff.mp hmC,
      by simpa [Matroid.SignedSet.reorient_supp] using (mC.reorient T).pos_subset_supp hfC'p,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hC'sub ((Matroid.SignedSet.reorient_supp mC T) ▸ mC.pos_subset_supp hx) with
        hxR | ⟨⟨h1p, _⟩ | ⟨_, h2p⟩, hne⟩
      · have hxT : x ∉ T := fun hxT ↦ by
          have h1 := Matroid.SignedSet.apply_of_mem_pos
            (hC'Rp ⟨(Matroid.SignedSet.reorient_supp mC T) ▸ mC.pos_subset_supp hx, hxR⟩)
          rw [Matroid.SignedSet.reorient_apply_of_mem hxT,
            Matroid.SignedSet.apply_of_mem_pos hx] at h1; cases h1
        exact ⟨hxR.1.elim (fun h ↦ Or.inl (h.resolve_right fun hn ↦ hxT (Or.inl hn)))
          (fun h ↦ Or.inr (h.resolve_right fun hn ↦ hxT (Or.inr hn))), hne_e x (Or.inl hxR)⟩
      exacts [⟨Or.inl h1p, hne⟩, ⟨Or.inr h2p, hne⟩]
    · rcases hC'sub ((Matroid.SignedSet.reorient_supp mC T) ▸ mC.neg_subset_supp hx) with
        hxR | ⟨⟨_, h2n⟩ | ⟨h1n, _⟩, hne⟩
      · have hxT : x ∈ T := by_contra fun hxT ↦ by
          have h1 := Matroid.SignedSet.apply_of_mem_pos
            (hC'Rp ⟨(Matroid.SignedSet.reorient_supp mC T) ▸ mC.neg_subset_supp hx, hxR⟩)
          rw [Matroid.SignedSet.reorient_apply_of_notMem hxT,
            Matroid.SignedSet.apply_of_mem_neg hx] at h1; cases h1
        exact ⟨hxT, hne_e x (Or.inl hxR)⟩
      exacts [⟨Or.inr h2n, hne⟩, ⟨Or.inl h1n, hne⟩]
  · exfalso
    have hcontra : ∀ (C₀ : SignedSet α), M.IsCircuit C₀ → C₀.support ⊆ R₀ → ∀ {g₀ : α},
        g₀ ∈ ((toMatroidSignedSet C₀).reorient T).supp → g₀ ∈ D'.supp →
        (∀ x ∈ ((toMatroidSignedSet C₀).reorient T).supp ∩ R,
          ((toMatroidSignedSet C₀).reorient T) x = 1) →
        (e ∈ D'.supp → ((toMatroidSignedSet C₀).reorient T) e ≠ -D' e) → False := by
      intro C₀ hC₀ hC₀R₀ g₀ hg₀C hg₀D hC₀R hCe
      obtain ⟨_, ⟨z, ⟨hzC, hzD⟩, hzeq⟩⟩ := (Matroid.SignedSet.orthogonal_iff_exists_same_and_opp.mp
        (O'.orthogonal_of_mem ⟨toMatroidSignedSet C₀, ⟨C₀, hC₀, rfl⟩, rfl⟩ hD')) ⟨g₀, hg₀C, hg₀D⟩
      rcases hD'sub hzD with hzR | (hzW | hzOut)
      · rw [hC₀R z ⟨hzC, hzR⟩, Matroid.SignedSet.apply_of_mem_pos (hD'Rp ⟨hzD, hzR⟩)] at hzeq
        cases hzeq
      · obtain rfl : z = e := Set.mem_singleton_iff.mp hzW; exact hCe hzD hzeq
      · exact hzOut.2 (hC₀R₀ (by simpa [Matroid.SignedSet.reorient_supp] using hzC))
    by_cases heD'p : e ∈ D'.pos
    · refine hcontra C₂ hC₂ Set.subset_union_right
        (by simpa [Matroid.SignedSet.reorient_supp] using C₂.neg_subset_support he₂)
        (D'.pos_subset_supp heD'p) (hC_R C₂ C₁ (Or.inr ⟨rfl, rfl⟩)) fun _ h ↦ ?_
      rw [(toMatroidSignedSet C₂).reorient_apply_of_mem (Or.inr he₂),
        Matroid.SignedSet.apply_of_mem_neg he₂, Matroid.SignedSet.apply_of_mem_pos heD'p] at h
      cases h
    · refine hcontra C₁ hC₁ Set.subset_union_left
        (by simpa [Matroid.SignedSet.reorient_supp] using hfC₁)
        (D'.pos_subset_supp hfD'p) (hC_R C₁ C₂ (Or.inl ⟨rfl, rfl⟩)) fun heD' h ↦ ?_
      rw [(toMatroidSignedSet C₁).reorient_apply_of_mem (Or.inr he₂),
        Matroid.SignedSet.apply_of_mem_pos he₁,
        Matroid.SignedSet.apply_of_mem_neg (heD'.resolve_left heD'p)] at h; cases h

/-- **Strong Circuit Elimination** for `SignedMatroid`: given signed circuits `C₁, C₂` of `M`,
`e ∈ C₁.pos ∩ C₂.neg`, and `f ∈ (C₁.pos \ C₂.neg) ∪ (C₁.neg \ C₂.pos) ∪ (C₂.pos \ C₁.neg) ∪
(C₂.neg \ C₁.pos)`, there exists a signed circuit `C₃` of `M` containing `f` with
`C₃.pos ⊆ (C₁.pos ∪ C₂.pos) \ {e}` and `C₃.neg ⊆ (C₁.neg ∪ C₂.neg) \ {e}`. -/
theorem strong_circuit_elim (M : SignedMatroid α) {C₁ C₂ : SignedSet α} {e f : α}
    (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (he₁ : e ∈ C₁.pos) (he₂ : e ∈ C₂.neg)
    (hf : f ∈ (C₁.pos \ C₂.neg) ∪ (C₁.neg \ C₂.pos) ∪ (C₂.pos \ C₁.neg) ∪ (C₂.neg \ C₁.pos)) :
    ∃ C₃ : SignedSet α, M.IsCircuit C₃ ∧ f ∈ C₃.support ∧
      C₃.pos ⊆ (C₁.pos ∪ C₂.pos) \ {e} ∧ C₃.neg ⊆ (C₁.neg ∪ C₂.neg) \ {e} := by
  have hswap : f ∈ C₂.pos \ C₁.neg ∪ C₂.neg \ C₁.pos →
      ∃ C₃ : SignedSet α, M.IsCircuit C₃ ∧ f ∈ C₃.support ∧
        C₃.pos ⊆ (C₁.pos ∪ C₂.pos) \ {e} ∧ C₃.neg ⊆ (C₁.neg ∪ C₂.neg) \ {e} := fun hf' ↦ by
    obtain ⟨C₃, hC₃, hf3, hp, hn⟩ := strong_circuit_elim_left (M.isCircuit_neg hC₂)
      (M.isCircuit_neg hC₁) he₂ he₁ (by simpa [Set.union_comm] using hf')
    exact ⟨-C₃, M.isCircuit_neg hC₃, by simpa using hf3,
      by simpa [Set.union_comm] using hn, by simpa [Set.union_comm] using hp⟩
  rcases hf with ((hf1 | hf1) | hf2) | hf2
  exacts [strong_circuit_elim_left hC₁ hC₂ he₁ he₂ (Or.inl hf1),
    strong_circuit_elim_left hC₁ hC₂ he₁ he₂ (Or.inr hf1), hswap (Or.inl hf2), hswap (Or.inr hf2)]

end CocircuitsAndMinty

section DualityAndMinors

variable {α : Type*}

/-- The **dual oriented matroid** `M.dual` of `M : SignedMatroid α`, whose signed circuits are
the signed cocircuits of `M`. -/
def dual (M : SignedMatroid α) : SignedMatroid α where
  E := M.E
  finite_ground := M.finite_ground
  IsCircuit := M.IsCocircuit
  subset_ground _ hD := M.isCocircuit_subset_ground hD
  not_isCircuit_empty := M.not_isCocircuit_empty
  isCircuit_neg _ hD := isCocircuit_neg hD
  eq_or_eq_neg_of_subset _ _ h₁ h₂ hsub := h₁.eq_or_eq_neg_of_subset h₂ hsub
  circuit_elim _ _ _ h₁ h₂ hne he₁ he₂ := by
    obtain ⟨hne1, hneg1⟩ := toMatroid_ne_and_ne_neg hne he₁ he₂
    obtain ⟨D₃, hD₃, hp, hn⟩ := (signedMatroidToOrientation M).dual.circuit_elim
      ((isCocircuit_iff_mem_cocircuits M _).mp h₁)
      ((isCocircuit_iff_mem_cocircuits M _).mp h₂) hne1 hneg1 ⟨he₁, he₂⟩
    exact ⟨ofMatroidSignedSet D₃, (isCocircuit_iff_mem_cocircuits M _).mpr (by simpa using hD₃),
      hp, hn⟩

/-- Definitional unfolding of `OrientedMatroid.SignedMatroid.dual`. -/
theorem dual_def (M : SignedMatroid α) :
    M.dual.E = M.E ∧ M.dual.IsCircuit = M.IsCocircuit := by rw [dual]; exact ⟨rfl, rfl⟩

@[simp, grind =] theorem dual_ground (M : SignedMatroid α) : M.dual.E = M.E := (dual_def M).1

@[simp, grind =] theorem dual_isCircuit_iff (M : SignedMatroid α) (D : SignedSet α) :
    M.dual.IsCircuit D ↔ M.IsCocircuit D := by rw [(dual_def M).2]

/-- The underlying unoriented matroid of `M.dual` is `M.toMatroid✶`. -/
@[simp, grind =] theorem dual_toMatroid (M : SignedMatroid α) :
    M.dual.toMatroid = M.toMatroid✶ := by
  refine Matroid.ext_isCircuit (by simp [dual_ground]) fun C _ ↦ ?_
  rw [toMatroid_isCircuit_iff, ← Matroid.isCocircuit_def]
  refine ⟨fun ⟨D, hD, hsupp⟩ ↦ hsupp ▸ ((dual_isCircuit_iff M D).mp hD).1, fun hC ↦ ?_⟩
  obtain ⟨D, hD, hDsupp⟩ :=
    (signedMatroidToOrientation M).isSignature_cocircuits.exists_mem_supp_eq hC
  exact ⟨ofMatroidSignedSet D, by rw [dual_isCircuit_iff, isCocircuit_iff_mem_cocircuits]; simpa,
    by simpa using hDsupp⟩

@[simp, grind =] theorem dual_isCocircuit_iff (M : SignedMatroid α) (C : SignedSet α) :
    M.dual.IsCocircuit C ↔ M.IsCircuit C := by
  rw [isCocircuit_iff, dual_toMatroid, Matroid.dual_isCocircuit_iff]
  refine ⟨fun ⟨hCsupp, hCorth⟩ ↦ ?_, fun hC ↦ ⟨hC.toMatroid_isCircuit, fun D hD ↦
    SignedSet.isOrthogonal_symm ((dual_isCircuit_iff M D).mp hD |>.2 C hC)⟩⟩
  obtain ⟨C₀, hC₀, hC₀supp⟩ := M.toMatroid_isCircuit_iff.mp hCsupp
  let hO := signedMatroidToOrientation M
  have hD_orth : ∀ D ∈ hO.cocircuits, D.Orthogonal (toMatroidSignedSet C) := fun D hD ↦ by
    have hD' : M.dual.IsCircuit (ofMatroidSignedSet D) := by
      rw [dual_isCircuit_iff, isCocircuit_iff_mem_cocircuits]; simpa using hD
    simpa using (isOrthogonal_iff_matroid_orthogonal (ofMatroidSignedSet D) C).mp (hCorth _ hD')
  rcases Matroid.eq_or_eq_neg_of_forall_orthogonal_isSignature (M := M.toMatroid✶)
      (by simpa [Matroid.isCocircuit_def] using hO.isSignature_cocircuits)
      (by simpa [Matroid.isCocircuit_def, Matroid.dual_dual] using hCsupp)
      (show (toMatroidSignedSet C₀).supp = C.support from hC₀supp) rfl
      (fun D hD ↦ (hO.orthogonal_of_mem ⟨C₀, hC₀, rfl⟩ hD).symm) hD_orth with h | h
  · exact (by simpa using congrArg ofMatroidSignedSet h : C = C₀) ▸ hC₀
  · exact (by simpa using congrArg ofMatroidSignedSet h : C = -C₀) ▸ M.isCircuit_neg hC₀

@[simp, grind =] theorem dual_dual (M : SignedMatroid α) : M.dual.dual = M := by ext C <;> simp

/-- **Oriented Deletion** `M.delete F` of a subset `F : Set α` from `M : SignedMatroid α`,
with ground set `M.E \ F` and signed circuits `{C | M.IsCircuit C ∧ Disjoint C.support F}`. -/
def delete (M : SignedMatroid α) (F : Set α) : SignedMatroid α where
  E := M.E \ F
  finite_ground := M.finite_ground.sdiff
  IsCircuit C := M.IsCircuit C ∧ Disjoint C.support F
  subset_ground _ hC := Set.subset_sdiff.mpr ⟨M.subset_ground hC.1, hC.2⟩
  not_isCircuit_empty h := M.not_isCircuit_empty h.1
  isCircuit_neg _ hC := ⟨M.isCircuit_neg hC.1, by simpa using hC.2⟩
  eq_or_eq_neg_of_subset _ _ h₁ h₂ hsub := M.eq_or_eq_neg_of_subset h₁.1 h₂.1 hsub
  circuit_elim _ _ _ h₁ h₂ hne he₁ he₂ := by
    obtain ⟨C₃, hC₃, hp, hn⟩ := M.circuit_elim h₁.1 h₂.1 hne he₁ he₂
    refine ⟨C₃, ⟨hC₃, Set.disjoint_left.mpr fun x hx hxF ↦ ?_⟩, hp, hn⟩
    rcases hx with hxp | hxn
    · exact (hp hxp).1.elim (fun h ↦ Set.disjoint_left.mp h₁.2 (Or.inl h) hxF)
        (fun h ↦ Set.disjoint_left.mp h₂.2 (Or.inl h) hxF)
    · exact (hn hxn).1.elim (fun h ↦ Set.disjoint_left.mp h₁.2 (Or.inr h) hxF)
        (fun h ↦ Set.disjoint_left.mp h₂.2 (Or.inr h) hxF)

/-- Definitional unfolding of `OrientedMatroid.SignedMatroid.delete`. -/
theorem delete_def (M : SignedMatroid α) (F : Set α) : (M.delete F).E = M.E \ F ∧
    ∀ C, (M.delete F).IsCircuit C ↔ M.IsCircuit C ∧ Disjoint C.support F := by
  rw [delete]; exact ⟨rfl, fun _ ↦ Iff.rfl⟩

@[simp, grind =] theorem delete_ground (M : SignedMatroid α) (F : Set α) :
    (M.delete F).E = M.E \ F := (delete_def M F).1

@[simp, grind =] theorem delete_isCircuit_iff (M : SignedMatroid α) (F : Set α) (C : SignedSet α) :
    (M.delete F).IsCircuit C ↔ M.IsCircuit C ∧ Disjoint C.support F := (delete_def M F).2 C

@[simp, grind =] theorem delete_toMatroid (M : SignedMatroid α) (F : Set α) :
    (M.delete F).toMatroid = M.toMatroid ＼ F := by
  refine Matroid.ext_isCircuit (by simp [delete_ground]) fun S _ ↦ ?_
  rw [toMatroid_isCircuit_iff, Matroid.delete_isCircuit_iff, toMatroid_isCircuit_iff]
  exact ⟨fun ⟨C, hC, hEq⟩ ↦ ⟨⟨C, ((delete_isCircuit_iff M F C).mp hC).1, hEq⟩,
      hEq ▸ ((delete_isCircuit_iff M F C).mp hC).2⟩,
    fun ⟨⟨C, hC, hEq⟩, hd⟩ ↦ ⟨C, (delete_isCircuit_iff M F C).mpr ⟨hC, hEq ▸ hd⟩, hEq⟩⟩

private lemma mem_contract_circuits_bridge {M : SignedMatroid α} {F : Set α} {C' : SignedSet α}
    (h1 : (M.toMatroid ／ F).IsCircuit C'.support) (h2 : ∃ C, M.IsCircuit C ∧ C' = C.sdiff F) :
    toMatroidSignedSet C' ∈ ((signedMatroidToOrientation M).contract F).circuits := by
  rw [Matroid.Orientation.mem_contract_circuits_iff]; obtain ⟨C, hC, rfl⟩ := h2
  exact ⟨h1, toMatroidSignedSet C, ⟨C, hC, rfl⟩, toMatroidSignedSet_sdiff C F⟩

/-- **Oriented Contraction** `M.contract F` of a subset `F : Set α` from `M : SignedMatroid α`,
with ground set `M.E \ F` and signed circuits minimal nonempty reductions `C.sdiff F`. -/
def contract (M : SignedMatroid α) (F : Set α) : SignedMatroid α where
  E := M.E \ F
  finite_ground := M.finite_ground.sdiff
  IsCircuit C' := (M.toMatroid ／ F).IsCircuit C'.support ∧ ∃ C, M.IsCircuit C ∧ C' = C.sdiff F
  subset_ground _ hC' := hC'.1.subset_ground
  not_isCircuit_empty h := h.1.nonempty.ne_empty SignedSet.empty_support
  isCircuit_neg _ hC' := by
    obtain ⟨C, hC, rfl⟩ := hC'.2
    exact ⟨by simpa using hC'.1, -C, M.isCircuit_neg hC, (SignedSet.sdiff_neg C F).symm⟩
  eq_or_eq_neg_of_subset C₁' C₂' h₁ h₂ hsub := by
    rcases ((signedMatroidToOrientation M).contract F).isSignature_circuits.eq_or_eq_neg_of_supp_eq
        (mem_contract_circuits_bridge h₁.1 h₁.2) (mem_contract_circuits_bridge h₂.1 h₂.2)
        (h₁.1.eq_of_subset_isCircuit h₂.1 hsub) with h | h
    · exact Or.inl (by simpa using congrArg ofMatroidSignedSet h.symm)
    · exact Or.inr (neg_eq_iff_eq_neg.mp
        (show C₂' = -C₁' from by simpa using congrArg ofMatroidSignedSet h).symm)
  circuit_elim _ _ _ h₁ h₂ hne he₁ he₂ := by
    obtain ⟨hne1, hneg1⟩ := toMatroid_ne_and_ne_neg hne he₁ he₂
    obtain ⟨C₃, hC₃, hp, hn⟩ := ((signedMatroidToOrientation M).contract F).circuit_elim
      (mem_contract_circuits_bridge h₁.1 h₁.2) (mem_contract_circuits_bridge h₂.1 h₂.2)
      hne1 hneg1 ⟨he₁, he₂⟩
    obtain ⟨hC₃supp, C, hC, hEq⟩ := (Matroid.Orientation.mem_contract_circuits_iff _ _).mp hC₃
    exact ⟨ofMatroidSignedSet C₃, ⟨by simpa using hC₃supp, ofMatroidSignedSet C,
      mem_signedMatroidToOrientation_circuits_iff.mp hC,
      by simpa using congrArg ofMatroidSignedSet hEq⟩, hp, hn⟩

/-- Definitional unfolding of `OrientedMatroid.SignedMatroid.contract`. -/
theorem contract_def (M : SignedMatroid α) (F : Set α) : (M.contract F).E = M.E \ F ∧
    ∀ C', (M.contract F).IsCircuit C' ↔
      (M.toMatroid ／ F).IsCircuit C'.support ∧ ∃ C, M.IsCircuit C ∧ C' = C.sdiff F := by
  rw [contract]; exact ⟨rfl, fun _ ↦ Iff.rfl⟩

@[simp, grind =] theorem contract_ground (M : SignedMatroid α) (F : Set α) :
    (M.contract F).E = M.E \ F := (contract_def M F).1

@[simp, grind =] theorem contract_isCircuit_iff (M : SignedMatroid α) (F : Set α)
    (C' : SignedSet α) : (M.contract F).IsCircuit C' ↔
      (M.toMatroid ／ F).IsCircuit C'.support ∧ ∃ C, M.IsCircuit C ∧ C' = C.sdiff F :=
  (contract_def M F).2 C'

@[simp, grind =] theorem contract_toMatroid (M : SignedMatroid α) (F : Set α) :
    (M.contract F).toMatroid = M.toMatroid ／ F := by
  refine Matroid.ext_isCircuit (by simp [contract_ground]) fun S _ ↦ ?_
  rw [toMatroid_isCircuit_iff]
  refine ⟨fun ⟨C', hC', hEq⟩ ↦ hEq ▸ ((contract_isCircuit_iff M F C').mp hC').1, fun hS ↦ ?_⟩
  obtain ⟨C', hC', hC'supp⟩ :=
    ((signedMatroidToOrientation M).contract F).isSignature_circuits.exists_mem_supp_eq hS
  obtain ⟨hC'c, C, hC, rfl⟩ := (Matroid.Orientation.mem_contract_circuits_iff _ _).mp hC'
  exact ⟨(ofMatroidSignedSet C).sdiff F, (contract_isCircuit_iff M F _).mpr
    ⟨by simpa using hC'c, ofMatroidSignedSet C,
      mem_signedMatroidToOrientation_circuits_iff.mp hC, rfl⟩, by simpa using hC'supp⟩

private lemma delete_orientation_eq (M : SignedMatroid α) (F : Set α) :
    (signedMatroidToOrientation (M.delete F)).circuits =
      ((signedMatroidToOrientation M).delete F).circuits := by
  ext C; rw [mem_signedMatroidToOrientation_circuits_iff,
    Matroid.Orientation.mem_delete_circuits_iff, delete_isCircuit_iff,
    mem_signedMatroidToOrientation_circuits_iff]; simp

private lemma contract_orientation_eq (M : SignedMatroid α) (F : Set α) :
    (signedMatroidToOrientation (M.contract F)).circuits =
      ((signedMatroidToOrientation M).contract F).circuits := by
  ext C'; rw [mem_signedMatroidToOrientation_circuits_iff,
    Matroid.Orientation.mem_contract_circuits_iff, contract_isCircuit_iff]
  simp only [ofMatroidSignedSet_support, and_congr_right_iff]; intro _
  exact ⟨fun ⟨C, hC, hEq⟩ ↦ ⟨toMatroidSignedSet C, ⟨C, hC, rfl⟩,
      by simpa using congrArg toMatroidSignedSet hEq⟩,
    fun ⟨C, hC, hEq⟩ ↦ ⟨ofMatroidSignedSet C, mem_signedMatroidToOrientation_circuits_iff.mp hC,
      by simpa using congrArg ofMatroidSignedSet hEq⟩⟩

@[simp, grind =] theorem delete_isCocircuit_iff (M : SignedMatroid α) (F : Set α)
    (D' : SignedSet α) : (M.delete F).IsCocircuit D' ↔
      (M.toMatroid ＼ F).IsCocircuit D'.support ∧ ∃ D, M.IsCocircuit D ∧ D' = D.sdiff F := by
  rw [isCocircuit_iff_mem_cocircuits]; let hO := signedMatroidToOrientation M
  have hdel := Matroid.delete_isSignature_and_orthogonal hO.isSignature_circuits
    hO.isSignature_cocircuits (fun _ hC _ hD ↦ hO.orthogonal_of_mem hC hD) F
  have huniq := Matroid.signature_cocircuits_unique
    (signedMatroidToOrientation (M.delete F)).isSignature_circuits
    (M.delete_toMatroid F ▸ hdel.2.1 : Matroid.SignedSet.IsSignature
      {K | (M.delete F).toMatroid.IsCocircuit K} _)
    fun C hC D hD ↦ hdel.2.2 C (by have h := delete_orientation_eq M F ▸ hC; exact h) D hD
  rw [Matroid.Orientation.cocircuits_def, ← huniq]
  simp only [Set.mem_ofPred_eq, toMatroidSignedSet_supp, and_congr_right_iff]; intro _
  exact ⟨fun ⟨D, hD, hEq⟩ ↦ ⟨ofMatroidSignedSet D,
      (isCocircuit_iff_mem_cocircuits M _).mpr (by simpa using hD),
      by simpa using congrArg ofMatroidSignedSet hEq⟩,
    fun ⟨D, hD, hEq⟩ ↦ ⟨toMatroidSignedSet D, (isCocircuit_iff_mem_cocircuits M D).mp hD,
      hEq ▸ toMatroidSignedSet_sdiff D F⟩⟩

@[simp, grind =] theorem contract_isCocircuit_iff (M : SignedMatroid α) (F : Set α)
    (D : SignedSet α) :
    (M.contract F).IsCocircuit D ↔ M.IsCocircuit D ∧ Disjoint D.support F := by
  rw [isCocircuit_iff_mem_cocircuits]; let hO := signedMatroidToOrientation M
  have hcon := Matroid.contract_isSignature_and_orthogonal hO.isSignature_circuits
    hO.isSignature_cocircuits (fun _ hC _ hD ↦ hO.orthogonal_of_mem hC hD) F
  have huniq := Matroid.signature_cocircuits_unique
    (signedMatroidToOrientation (M.contract F)).isSignature_circuits
    (M.contract_toMatroid F ▸ hcon.2.1 : Matroid.SignedSet.IsSignature
      {K | (M.contract F).toMatroid.IsCocircuit K} _)
    fun C hC D hD ↦ hcon.2.2 C (by have h := contract_orientation_eq M F ▸ hC; exact h) D hD
  rw [Matroid.Orientation.cocircuits_def, ← huniq]
  simp only [Set.mem_ofPred_eq, toMatroidSignedSet_supp, isCocircuit_iff_mem_cocircuits]; rfl

/-- Minor duality: `(M.delete F).dual = M.dual.contract F`. -/
@[simp, grind =] theorem dual_delete (M : SignedMatroid α) (F : Set α) :
    (M.delete F).dual = M.dual.contract F := by
  ext C
  · simp
  · rw [dual_isCircuit_iff, delete_isCocircuit_iff, contract_isCircuit_iff, dual_toMatroid,
      Matroid.isCocircuit_def, Matroid.dual_delete]; simp only [dual_isCircuit_iff]

/-- Minor duality: `(M.contract F).dual = M.dual.delete F`. -/
@[simp, grind =] theorem dual_contract (M : SignedMatroid α) (F : Set α) :
    (M.contract F).dual = M.dual.delete F := by ext C <;> simp

end DualityAndMinors

/-! ### 3. From Signed Matroids to Covector Complexes and Conformal Decomposition -/

section ToCovectorComplex

private lemma foldr_comp_apply_eq_zero {E : Type*} (l : List (E → SignType)) {g : E}
    (hg : ∀ v ∈ l, v g = 0) : (l.foldr CovectorComplex.comp 0) g = 0 := by
  induction l with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldr_cons, CovectorComplex.comp_apply_of_zero _ (hg v (by simp))]
    exact ih fun w hw ↦ hg w (by simp [hw])

private lemma foldr_comp_apply_eq_of_mem {E : Type*} (l : List (E → SignType)) {g : E}
    {s : SignType} (hs : s ≠ 0) (hall : ∀ v ∈ l, v g = 0 ∨ v g = s) (hex : ∃ v ∈ l, v g = s) :
    (l.foldr CovectorComplex.comp 0) g = s := by
  induction l with
  | nil => simp at hex
  | cons v vs ih =>
    simp only [List.foldr_cons]; rcases hall v (by simp) with hv0 | hvs
    · rw [CovectorComplex.comp_apply_of_zero _ hv0]; obtain ⟨w, hw, hwg⟩ := hex
      exact ih (fun w hw ↦ hall w (by simp [hw])) ⟨w, (List.mem_cons.mp hw).resolve_left
        (fun h ↦ hs ((h ▸ hwg).symm.trans hv0)), hwg⟩
    · rw [CovectorComplex.comp_apply_of_ne_zero _ (hvs.symm ▸ hs), hvs]

private lemma toSignFun_ofMatroid_reorient {E : Type*} (S : Matroid.SignedSet E)
    (T : Set E) [DecidablePred (· ∈ T)] (g : E) :
    (ofMatroidSignedSet (S.reorient T)).toSignFun g =
      (if g ∈ T then (-1 : SignType) else 1) * (ofMatroidSignedSet S).toSignFun g := by
  by_cases hp : g ∈ S.pos
  · by_cases hgT : g ∈ T <;> simp [hgT, hp, S.notMem_neg_of_mem_pos hp, SignedSet.toSignFun_def,
      ofMatroidSignedSet]
  · by_cases hn : g ∈ S.neg <;> by_cases hgT : g ∈ T <;>
      simp [hgT, hp, hn, SignedSet.toSignFun_def, ofMatroidSignedSet]

private lemma isOrthogonalSign_reorient_iff {E : Type*} (X : E → SignType) (T : Set E)
    [DecidablePred (· ∈ T)] (C : Matroid.SignedSet E) :
    SignedSet.IsOrthogonalSign X (ofMatroidSignedSet (C.reorient T)) ↔
      SignedSet.IsOrthogonalSign (fun g ↦ (if g ∈ T then -1 else 1) * X g)
        (ofMatroidSignedSet C) := by
  have hmul : ∀ g, X g * (ofMatroidSignedSet (C.reorient T)).toSignFun g =
      ((if g ∈ T then (-1 : SignType) else 1) * X g) * (ofMatroidSignedSet C).toSignFun g :=
    fun g ↦ by rw [toSignFun_ofMatroid_reorient]; ac_rfl
  simp only [SignedSet.isOrthogonalSign_iff_mul, hmul]

private lemma ne_neg_one_of_comp_ne_neg_one {a b : SignType}
    (hS : ¬ (a = -b ∧ a ≠ 0)) (hc : (if a ≠ 0 then a else b) ≠ -1) : a ≠ -1 ∧ b ≠ -1 := by
  revert a b; decide

private lemma match_sign_of_opp {a b c : SignType} (h1 : a = -b) (ha : a ≠ 0) (hc : c ≠ 0) :
    (a = c ∧ a * c = 1) ∨ (b = c ∧ b * c = 1) := by revert a b c; decide

private lemma foldr_comp_mem {E : Type*} (L : Set (E → SignType))
    (hFS : CovectorComplex.HasFaceSymmetry L) (h0 : (0 : E → SignType) ∈ L)
    (ls : List (E → SignType)) (hls : ∀ v ∈ ls, v ∈ L) : ls.foldr CovectorComplex.comp 0 ∈ L := by
  induction ls with
  | nil => exact h0
  | cons v vs ih =>
    exact CovectorComplex.hasComposition_of_hasFaceSymmetry hFS
      v (hls v (by simp)) _ (ih fun w hw ↦ hls w (by simp [hw]))

private lemma strongElim_exists_cocircuit {E : Type*} (M : SignedMatroid E) {X Y : E → SignType}
    (hXE : ∀ e ∉ M.E, X e = 0) (hX : ∀ C, M.IsCircuit C → SignedSet.IsOrthogonalSign X C)
    (hYE : ∀ e ∉ M.E, Y e = 0) (hY : ∀ C, M.IsCircuit C → SignedSet.IsOrthogonalSign Y C)
    {e₀ f : E} (he₀ : e₀ ∈ CovectorComplex.separator X Y) (he₀E : e₀ ∈ M.E)
    (hfP : f ∈ M.E \ CovectorComplex.separator X Y ∧ CovectorComplex.comp X Y f ≠ 0) :
    ∃ D : SignedSet E, M.IsCocircuit D ∧
      D.toSignFun f = CovectorComplex.comp X Y f ∧ D.toSignFun e₀ = 0 ∧
      (∀ g ∈ M.E \ CovectorComplex.separator X Y,
        CovectorComplex.comp X Y g = 0 → D.toSignFun g = 0) ∧
      (∀ g ∈ M.E \ CovectorComplex.separator X Y, CovectorComplex.comp X Y g ≠ 0 →
        D.toSignFun g = 0 ∨ D.toSignFun g = CovectorComplex.comp X Y g) := by
  classical
  let S := CovectorComplex.separator X Y; let T := {k ∈ M.E | CovectorComplex.comp X Y k = -1}
  let ε : E → SignType := fun g ↦ if g ∈ T then -1 else 1
  have hε_sq : ∀ g, ε g * ε g = 1 := fun g ↦ by by_cases hg : g ∈ T <;> simp [ε, hg]
  let X' : E → SignType := fun g ↦ ε g * X g; let Y' : E → SignType := fun g ↦ ε g * Y g
  have hcomp_re : ∀ g, CovectorComplex.comp X' Y' g = ε g * CovectorComplex.comp X Y g := fun g ↦
    if hXg : X g = 0 then by simp [X', Y', hXg]
    else by have hε0 : ε g ≠ 0 := by by_cases hg : g ∈ T <;> simp [ε, hg]
            simp [X', Y', hXg, hε0]
  have hcomp_nonneg : ∀ g ∉ S, CovectorComplex.comp X' Y' g ≠ -1 := fun g _ hneg ↦ by
    rw [hcomp_re] at hneg; by_cases hgE : g ∈ M.E
    · by_cases hgT : g ∈ T
      · simp only [ε, hgT, ↓reduceIte] at hneg; rw [hgT.2] at hneg; cases hneg
      · simp only [ε, hgT, ↓reduceIte, one_mul] at hneg; exact hgT ⟨hgE, hneg⟩
    · rw [CovectorComplex.comp_apply_of_zero Y (hXE g hgE), hYE g hgE, mul_zero] at hneg; cases hneg
  have hXY'_nonneg : ∀ g ∉ S, X' g ≠ -1 ∧ Y' g ≠ -1 := fun g hgS ↦
    ne_neg_one_of_comp_ne_neg_one (fun ⟨h1, h2⟩ ↦ hgS ⟨by
      simpa [X', Y', mul_neg, ← mul_assoc, hε_sq g] using congrArg (ε g * ·) h1,
      fun h ↦ h2 (by simp [X', h])⟩) (by simpa [CovectorComplex.comp_def] using hcomp_nonneg g hgS)
  let P := {g ∈ M.E \ S | CovectorComplex.comp X' Y' g = 1}; let W := S \ {e₀}
  let G := {g ∈ M.E \ S | CovectorComplex.comp X' Y' g = 0} ∪ {e₀}
  have hpart : M.E = P ∪ G ∪ W := by
    ext g; simp only [P, G, W, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun hgE ↦ if hgS : g ∈ S then if hge : g = e₀ then Or.inl (Or.inr (Or.inr hge))
        else Or.inr ⟨hgS, hge⟩ else ?_, fun h ↦ by
      rcases h with (⟨⟨hgE, _⟩, _⟩ | (⟨⟨hgE, _⟩, _⟩ | rfl)) | ⟨hgS, _⟩
      exacts [hgE, hgE, he₀E, by_contra fun h ↦ hgS.2 (hXE g h)]⟩
    rcases SignType.trichotomy (CovectorComplex.comp X' Y' g) with h | h | h
    exacts [False.elim (hcomp_nonneg g hgS h), Or.inl (Or.inr (Or.inl ⟨⟨hgE, hgS⟩, h⟩)),
      Or.inl (Or.inl ⟨⟨hgE, hgS⟩, h⟩)]
  have hPG : Disjoint P G := Set.disjoint_left.mpr fun _ hgP hgG ↦
    hgG.elim (fun ⟨_, h0⟩ ↦ by rw [hgP.2] at h0; cases h0) (fun h ↦ hgP.1.2 (h ▸ he₀))
  have hPW : Disjoint P W := Set.disjoint_left.mpr fun _ hgP hgW ↦ hgP.1.2 hgW.1
  have hGW : Disjoint G W := Set.disjoint_left.mpr fun _ hgG hgW ↦
    hgG.elim (fun ⟨⟨_, hgS⟩, _⟩ ↦ hgS hgW.1) (fun h ↦ hgW.2 h)
  let hO := signedMatroidToOrientation M; let O' := hO.reorient T
  have horth_re : ∀ {V : E → SignType}, (∀ C, M.IsCircuit C → SignedSet.IsOrthogonalSign V C) →
      ∀ C' ∈ O'.circuits, SignedSet.IsOrthogonalSign (fun g ↦ ε g * V g)
        (ofMatroidSignedSet C') := by
    rintro V hV C' ⟨mC, ⟨C, hC, rfl⟩, rfl⟩
    have hεV : (fun g ↦ (if g ∈ T then (-1 : SignType) else 1) * (ε g * V g)) = V :=
      funext fun g ↦ by by_cases hg : g ∈ T <;> simp [ε, hg]
    rw [isOrthogonalSign_reorient_iff, hεV]; exact hV C hC
  have hmemP : ∀ g ∈ M.E \ S, CovectorComplex.comp X Y g ≠ 0 → g ∈ P := fun g hg hne ↦ by
    refine ⟨hg, ?_⟩; rw [hcomp_re]
    rcases SignType.trichotomy (CovectorComplex.comp X Y g) with h | h | h
    · have hgT : g ∈ T := ⟨hg.1, h⟩; simp only [ε, hgT, ↓reduceIte, h]; rfl
    · exact False.elim (hne h)
    · have hgNT : g ∉ T := fun ht ↦ by rw [ht.2] at h; cases h
      simp only [ε, hgNT, ↓reduceIte, one_mul, h]
  have hfP' : f ∈ P := hmemP f hfP.1 hfP.2
  rcases Matroid.exists_isCircuit_or_isCocircuit_colored_of_orthogonal O'.isSignature_circuits
      O'.isSignature_cocircuits (fun _ hC' _ hD' ↦ O'.orthogonal_of_mem hC' hD') hpart hfP'
      hPG hPW hGW with ⟨C', hC', hfC'p, hC'sub, hC'Rp⟩ | ⟨D', hD', hfD'p, hD'sub, hD'Rp⟩
  · exfalso
    have hV_contra : ∀ (V : E → SignType), (∀ g ∉ S, V g ≠ -1) →
        (∀ g ∈ M.E \ S, CovectorComplex.comp X' Y' g = 0 → V g = 0) →
        SignedSet.IsOrthogonalSign V (ofMatroidSignedSet C') →
        (∃ g, V g * (ofMatroidSignedSet C').toSignFun g = 1) →
        (e₀ ∈ C'.supp → V e₀ = (ofMatroidSignedSet C').toSignFun e₀) → False := by
      intro V hVS hVZ hV_orth hpos he₀eq
      obtain ⟨g, hg⟩ := (SignedSet.isOrthogonalSign_iff_mul V _).mp hV_orth |>.mp hpos
      have hgC : g ∈ C'.supp := by
        rw [← ofMatroidSignedSet_support, ← SignedSet.support_toSignFun]
        exact fun h0 ↦ by rw [h0, mul_zero] at hg; cases hg
      rcases hC'sub hgC with hgP | (⟨hgNS, hg0⟩ | hge₀)
      · rcases SignType.trichotomy (V g) with h | h | h
        · exact hVS g hgP.1.2 h
        · simp [h] at hg
        · rw [h, SignedSet.toSignFun_apply_of_mem_pos (hC'Rp ⟨hgC, hgP⟩)] at hg; cases hg
      · rw [hVZ g hgNS hg0, zero_mul] at hg; cases hg
      · rw [Set.mem_singleton_iff.mp hge₀] at hgC hg
        have hsq : ∀ s : SignType, s ≠ 0 → s * s = 1 := by decide
        rw [he₀eq hgC, hsq _ (mt SignedSet.toSignFun_eq_zero_iff.mp
          (not_not.mpr hgC : ¬ e₀ ∉ (ofMatroidSignedSet C').support))] at hg; cases hg
    have hX'Z : ∀ g ∈ M.E \ S, CovectorComplex.comp X' Y' g = 0 → X' g = 0 := fun g _ h0 ↦
      by_contra fun hXg ↦ hXg ((CovectorComplex.comp_apply_of_ne_zero Y' hXg).symm.trans h0)
    have hY'Z : ∀ g ∈ M.E \ S, CovectorComplex.comp X' Y' g = 0 → Y' g = 0 := fun g hg h0 ↦
      by_contra fun hYg ↦ if hXg : X' g = 0 then
        hYg ((CovectorComplex.comp_apply_of_zero Y' hXg).symm.trans h0)
      else absurd (hX'Z g hg h0) hXg
    by_cases he₀C : e₀ ∈ C'.supp
    · have hsep_XY' : X' e₀ = -Y' e₀ ∧ X' e₀ ≠ 0 :=
        ⟨by simpa [X', Y', mul_neg] using congrArg (ε e₀ * ·) he₀.1,
          fun h ↦ he₀.2 (by simpa [X', ← mul_assoc, hε_sq e₀] using congrArg (ε e₀ * ·) h)⟩
      rcases match_sign_of_opp hsep_XY'.1 hsep_XY'.2 (mt SignedSet.toSignFun_eq_zero_iff.mp
          (not_not.mpr he₀C : ¬ e₀ ∉ (ofMatroidSignedSet C').support)) with
        ⟨hXm, hmul⟩ | ⟨hYm, hmul⟩
      · exact hV_contra X' (fun g hg ↦ (hXY'_nonneg g hg).1) hX'Z (horth_re hX C' hC')
          ⟨e₀, hmul⟩ (fun _ ↦ hXm)
      · exact hV_contra Y' (fun g hg ↦ (hXY'_nonneg g hg).2) hY'Z (horth_re hY C' hC')
          ⟨e₀, hmul⟩ (fun _ ↦ hYm)
    · have hCf1 : (ofMatroidSignedSet C').toSignFun f = 1 :=
        SignedSet.toSignFun_apply_of_mem_pos hfC'p
      by_cases hXf0 : X' f = 0
      · exact hV_contra Y' (fun g hg ↦ (hXY'_nonneg g hg).2) hY'Z (horth_re hY C' hC')
          ⟨f, by rw [← CovectorComplex.comp_apply_of_zero Y' hXf0, hfP'.2, hCf1]; rfl⟩
          (fun h ↦ False.elim (he₀C h))
      · exact hV_contra X' (fun g hg ↦ (hXY'_nonneg g hg).1) hX'Z (horth_re hX C' hC')
          ⟨f, by rw [← CovectorComplex.comp_apply_of_ne_zero Y' hXf0, hfP'.2, hCf1]; rfl⟩
          (fun h ↦ False.elim (he₀C h))
  · let D : SignedSet E := ofMatroidSignedSet (D'.reorient T)
    have hD_coc : M.IsCocircuit D :=
      (isCocircuit_iff_mem_cocircuits M _).mpr
        (by simpa [D] using (hO.mem_reorient_cocircuits_iff).mp hD')
    have hD_sign : ∀ g, D.toSignFun g = ε g * (ofMatroidSignedSet D').toSignFun g :=
      fun g ↦ toSignFun_ofMatroid_reorient D' T g
    have hD_comp : ∀ g ∈ P, CovectorComplex.comp X Y g = ε g := fun g hgP ↦ by
      have h1 := hgP.2; rw [hcomp_re] at h1
      simpa [← mul_assoc, hε_sq g] using congrArg (ε g * ·) h1
    refine ⟨D, hD_coc,
      by rw [hD_sign f, SignedSet.toSignFun_apply_of_mem_pos hfD'p, mul_one, hD_comp f hfP'],
      by rw [hD_sign e₀, SignedSet.toSignFun_apply_of_notMem_support, mul_zero]
         exact fun h ↦ (hD'sub (by simpa using h)).elim (fun k ↦ k.1.2 he₀) (fun k ↦ k.2 rfl),
      fun g hgNS hg0 ↦ by
        rw [hD_sign g, SignedSet.toSignFun_apply_of_notMem_support, mul_zero]
        intro hgD; rcases hD'sub (by simpa using hgD) with hgP | hgW
        · have h1 := hgP.2; rw [hcomp_re, hg0, mul_zero] at h1; cases h1
        · exact hgNS.2 hgW.1,
      fun g hgNS hg1 ↦ by
        have hgP : g ∈ P := hmemP g hgNS hg1; by_cases hgD : g ∈ D'.supp
        · right; rw [hD_sign g, SignedSet.toSignFun_apply_of_mem_pos (hD'Rp ⟨hgD, hgP⟩),
            mul_one, hD_comp g hgP]
        · left; rw [hD_sign g, SignedSet.toSignFun_apply_of_notMem_support (by simpa using hgD),
            mul_zero]⟩

/-- The **covector complex** `M.toCovectorComplex : CovectorComplex E` associated to a
signed-circuit oriented matroid `M : SignedMatroid E`, consisting of all sign vectors vanishing
outside `M.E` that are orthogonal to every signed circuit of `M`. -/
def toCovectorComplex {E : Type*} (M : SignedMatroid E) : CovectorComplex E where
  covectors := {X : E → SignType | (∀ e ∉ M.E, X e = 0) ∧
    ∀ C : SignedSet E, M.IsCircuit C → SignedSet.IsOrthogonalSign X C}
  faceSymmetry := fun X ⟨hXE, hX⟩ Y ⟨hYE, hY⟩ ↦ ⟨fun e he ↦ by simp [hXE e he, hYE e he],
    fun C hC ↦ SignedSet.isOrthogonalSign_comp (hX C hC)
      ((SignedSet.isOrthogonalSign_neg_left Y C).mpr (hY C hC))⟩
  strongElimination := by
    classical
    rintro X ⟨hXE, hX⟩ Y ⟨hYE, hY⟩ e₀ he₀
    let S := CovectorComplex.separator X Y
    have he₀E : e₀ ∈ M.E := by_contra fun h ↦ he₀.2 (hXE e₀ h)
    let P := {g ∈ M.E \ S | CovectorComplex.comp X Y g ≠ 0}
    choose D_fun hD_coc hDf hDe₀ hDZ hDP using
      fun f : P ↦ strongElim_exists_cocircuit M hXE hX hYE hY he₀ he₀E f.2
    have hPfin : P.Finite := M.finite_ground.subset fun _ h ↦ h.1.1
    let l := hPfin.toFinset.toList.map fun f ↦ if hf : f ∈ P then (D_fun ⟨f, hf⟩).toSignFun else 0
    have hl_of : ∀ v ∈ l, ∃ (f : E) (hf : f ∈ P), v = (D_fun ⟨f, hf⟩).toSignFun := fun v hv ↦ by
      simp only [l, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset] at hv
      obtain ⟨f, hfP, rfl⟩ := hv; exact ⟨f, hfP, dite_eq_left hfP⟩
    let L₀ : Set (E → SignType) := {Z | (∀ e ∉ M.E, Z e = 0) ∧
      ∀ C : SignedSet E, M.IsCircuit C → SignedSet.IsOrthogonalSign Z C}
    have hl_mem : ∀ v ∈ l, v ∈ L₀ := fun v hv ↦ by
      obtain ⟨f, hfP, rfl⟩ := hl_of v hv
      exact ⟨fun e he ↦ SignedSet.toSignFun_apply_of_notMem_support
          fun h ↦ he (M.isCocircuit_subset_ground (hD_coc ⟨f, hfP⟩) h),
        fun C hC ↦ by rw [SignedSet.isOrthogonalSign_def, SignedSet.ofSignFun_toSignFun]
                      exact SignedSet.isOrthogonal_symm ((hD_coc ⟨f, hfP⟩).2 C hC)⟩
    refine ⟨l.foldr CovectorComplex.comp 0, foldr_comp_mem L₀
      (fun A ⟨hAE, hA⟩ B ⟨hBE, hB⟩ ↦ ⟨fun e he ↦ by simp [hAE e he, hBE e he], fun C hC ↦
        SignedSet.isOrthogonalSign_comp (hA C hC)
          ((SignedSet.isOrthogonalSign_neg_left B C).mpr (hB C hC))⟩)
      ⟨fun _ _ ↦ rfl, fun C _ ↦ by simp [SignedSet.isOrthogonalSign_def]⟩ l hl_mem,
      foldr_comp_apply_eq_zero l fun v hv ↦ let ⟨f, hfP, hEq⟩ := hl_of v hv; hEq ▸ hDe₀ ⟨f, hfP⟩,
      fun g hgS ↦ ?_⟩
    by_cases hgE : g ∈ M.E
    · by_cases hne : CovectorComplex.comp X Y g ≠ 0
      · have hgP : g ∈ P := ⟨⟨hgE, hgS⟩, hne⟩
        refine foldr_comp_apply_eq_of_mem l hne
          (fun v hv ↦ let ⟨f, hfP, hEq⟩ := hl_of v hv; hEq ▸ hDP ⟨f, hfP⟩ g ⟨hgE, hgS⟩ hne)
          ⟨(D_fun ⟨g, hgP⟩).toSignFun, by
            simp only [l, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset]
            exact ⟨g, hgP, dite_eq_left hgP⟩, hDf ⟨g, hgP⟩⟩
      · have hcomp0 : CovectorComplex.comp X Y g = 0 := not_not.mp hne
        rw [hcomp0]; exact foldr_comp_apply_eq_zero l fun v hv ↦
          let ⟨f, hfP, hEq⟩ := hl_of v hv; hEq ▸ hDZ ⟨f, hfP⟩ g ⟨hgE, hgS⟩ hcomp0
    · rw [CovectorComplex.comp_apply_of_zero Y (hXE g hgE), hYE g hgE]
      exact foldr_comp_apply_eq_zero l fun v hv ↦ (hl_mem v hv).1 g hgE

/-- Definitional unfolding of `OrientedMatroid.SignedMatroid.toCovectorComplex`. -/
theorem toCovectorComplex_def {E : Type*} (M : SignedMatroid E) : M.toCovectorComplex.covectors =
    {X : E → SignType | (∀ e ∉ M.E, X e = 0) ∧
      ∀ C : SignedSet E, M.IsCircuit C → SignedSet.IsOrthogonalSign X C} := by
  rw [toCovectorComplex]

@[simp, grind =]
theorem mem_toCovectorComplex_iff {E : Type*} (M : SignedMatroid E) (X : E → SignType) :
    X ∈ M.toCovectorComplex ↔ (∀ e ∉ M.E, X e = 0) ∧
      ∀ C : SignedSet E, M.IsCircuit C → SignedSet.IsOrthogonalSign X C := by
  rw [← CovectorComplex.mem_covectors_iff, toCovectorComplex_def]; rfl

theorem mem_toCovectorComplex_iff_of_ground_eq_univ {E : Type*} (M : SignedMatroid E)
    (hME : M.E = Set.univ) (X : E → SignType) : X ∈ M.toCovectorComplex ↔
      ∀ C : SignedSet E, M.IsCircuit C → SignedSet.IsOrthogonalSign X C := by
  rw [mem_toCovectorComplex_iff, and_iff_right fun e he ↦ False.elim (he (hME ▸ Set.mem_univ e))]

/-- `M.toCovectorComplex` is an oriented matroid (`0` is a covector). -/
theorem isOrientedMatroid_toCovectorComplex {E : Type*} (M : SignedMatroid E) :
    M.toCovectorComplex.IsOrientedMatroid := by
  rw [CovectorComplex.isOrientedMatroid_iff, mem_toCovectorComplex_iff]
  exact ⟨fun _ _ ↦ rfl, fun C _ ↦ by simp [SignedSet.isOrthogonalSign_def]⟩

theorem IsCocircuit.toSignFun_mem_toCovectorComplex {E : Type*} {M : SignedMatroid E}
    {D : SignedSet E} (hD : M.IsCocircuit D) : D.toSignFun ∈ M.toCovectorComplex := by
  rw [mem_toCovectorComplex_iff]
  refine ⟨fun e he ↦ SignedSet.toSignFun_apply_of_notMem_support
      fun h ↦ he (M.isCocircuit_subset_ground hD h), fun C hC ↦ ?_⟩
  rw [SignedSet.isOrthogonalSign_def, SignedSet.ofSignFun_toSignFun]
  exact SignedSet.isOrthogonal_symm (hD.2 C hC)

/-- **Conformal Cocircuit Existence**: for every covector `X ∈ M.toCovectorComplex` and every
coordinate `e` with `X e ≠ 0`, there exists a signed cocircuit `D` of `M` conformal with `X`
containing `e` in its support. -/
theorem exists_isCocircuit_conformal_of_mem_toCovectorComplex {E : Type*} (M : SignedMatroid E)
    {X : E → SignType} (hX : X ∈ M.toCovectorComplex) {e : E} (he : X e ≠ 0) :
    ∃ D : SignedSet E, M.IsCocircuit D ∧ e ∈ D.support ∧
      D.pos ⊆ {g | X g = 1} ∧ D.neg ⊆ {g | X g = -1} := by
  classical
  obtain ⟨hXE, hXorth⟩ := (mem_toCovectorComplex_iff M X).mp hX
  let R := CovectorComplex.support X; let T := {g ∈ M.E | X g = -1}
  have hRE : R ⊆ M.E := fun g hg ↦ by_contra fun hnot ↦ hg (hXE g hnot)
  let hO := signedMatroidToOrientation M; let O' := hO.reorient T
  rcases Matroid.exists_isCircuit_or_isCocircuit_colored_of_orthogonal O'.isSignature_circuits
      O'.isSignature_cocircuits (fun _ hC' _ hD' ↦ O'.orthogonal_of_mem hC' hD')
      (by rw [Set.union_empty, Set.union_sdiff_cancel hRE] : M.E = R ∪ (M.E \ R) ∪ ∅)
      (show e ∈ R from he) Set.disjoint_sdiff_right (Set.disjoint_empty _) (Set.disjoint_empty _)
    with ⟨C', hC', heC', _, hC'Rp⟩ | ⟨D', hD', heD', hD'sub, hD'Rp⟩
  · exfalso; obtain ⟨mC, ⟨C, hC, rfl⟩, rfl⟩ := hC'
    have hmatch : ∀ g ∈ ((toMatroidSignedSet C).reorient T).pos, X g ≠ 0 →
        X g * C.toSignFun g = 1 := fun g hgpos hgX ↦ by
      have hg1 := Matroid.SignedSet.apply_of_mem_pos hgpos
      by_cases hgT : g ∈ T
      · rw [Matroid.SignedSet.reorient_apply_of_mem hgT, neg_eq_iff_eq_neg] at hg1
        rw [hgT.2, SignedSet.toSignFun_apply_of_mem_neg
          (Matroid.SignedSet.apply_eq_neg_one_iff.mp hg1)]; rfl
      · have hXg : X g = 1 := by
          rcases SignType.trichotomy (X g) with h | h | h
          exacts [False.elim (hgT ⟨hRE hgX, h⟩), False.elim (hgX h), h]
        rw [Matroid.SignedSet.reorient_apply_of_notMem hgT] at hg1
        rw [hXg, SignedSet.toSignFun_apply_of_mem_pos (Matroid.SignedSet.apply_eq_one_iff.mp hg1)]
        rfl
    obtain ⟨g, hg⟩ := (SignedSet.isOrthogonalSign_iff_mul X C).mp (hXorth C hC) |>.mp
      ⟨e, hmatch e heC' he⟩
    have hgX : X g ≠ 0 := fun h0 ↦ by simp [h0] at hg
    have hgC : g ∈ ((toMatroidSignedSet C).reorient T).supp := by
      rw [Matroid.SignedSet.reorient_supp, toMatroidSignedSet_supp, ← SignedSet.support_toSignFun]
      intro h0; rw [h0, mul_zero] at hg; cases hg
    rw [hmatch g (hC'Rp ⟨hgC, hgX⟩) hgX] at hg; cases hg
  · let D : SignedSet E := ofMatroidSignedSet (D'.reorient T)
    have hsub : D.support ⊆ R := by
      simpa [D, Matroid.SignedSet.reorient_supp, Set.union_empty] using hD'sub
    refine ⟨D, (isCocircuit_iff_mem_cocircuits M _).mpr
      (by simpa [D] using (hO.mem_reorient_cocircuits_iff).mp hD'),
      by simpa [D, Matroid.SignedSet.reorient_supp] using D'.pos_subset_supp heD',
      fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · have hgR := hsub (SignedSet.pos_subset_support D hg)
      rcases hg with ⟨_, hgT⟩ | ⟨hgn, _⟩
      · rcases SignType.trichotomy (X g) with h | h | h
        exacts [False.elim (hgT ⟨hRE hgR, h⟩), False.elim (hgR h), h]
      · exact False.elim (D'.notMem_neg_of_mem_pos (hD'Rp ⟨D'.neg_subset_supp hgn, hgR⟩) hgn)
    · have hgR := hsub (SignedSet.neg_subset_support D hg)
      rcases hg with ⟨hgn, _⟩ | ⟨_, hgT⟩
      · exact False.elim (D'.notMem_neg_of_mem_pos (hD'Rp ⟨D'.neg_subset_supp hgn, hgR⟩) hgn)
      · exact hgT.2

/-- **Conformal Decomposition** in `M.toCovectorComplex`: every nonzero covector `X` decomposes as
`X = CovectorComplex.comp D.toSignFun X'` for a conformal signed cocircuit `D` and strictly
smaller-support covector `X' ∈ M.toCovectorComplex`. -/
theorem conformal_decomp_toCovectorComplex {E : Type*} (M : SignedMatroid E) {X : E → SignType}
    (hX : X ∈ M.toCovectorComplex) (hX0 : X ≠ 0) :
    ∃ D : SignedSet E, M.IsCocircuit D ∧ ∃ X' ∈ M.toCovectorComplex,
      D.pos ⊆ {g | X g = 1} ∧ D.neg ⊆ {g | X g = -1} ∧
      CovectorComplex.support X' ⊂ CovectorComplex.support X ∧
      X = CovectorComplex.comp D.toSignFun X' := by
  obtain ⟨e, he⟩ := Function.ne_iff.mp hX0
  obtain ⟨D, hD, heD, hDp, hDn⟩ := M.exists_isCocircuit_conformal_of_mem_toCovectorComplex hX he
  have hD_le : ∀ g ∈ D.support, D.toSignFun g = X g := fun g hg ↦ hg.elim
    (fun h ↦ (SignedSet.toSignFun_apply_of_mem_pos h).trans (hDp h).symm)
    (fun h ↦ (SignedSet.toSignFun_apply_of_mem_neg h).trans (hDn h).symm)
  have hsep : CovectorComplex.separator X (-D.toSignFun) = D.support := by
    ext g; simp only [CovectorComplex.mem_separator, Pi.neg_apply, neg_neg]
    exact ⟨fun ⟨h1, h2⟩ ↦ by_contra fun hns ↦
        h2 (h1.trans (SignedSet.toSignFun_apply_of_notMem_support hns)),
      fun hg ↦ ⟨(hD_le g hg).symm, fun h0 ↦ (SignedSet.toSignFun_eq_zero_iff.mp
        ((hD_le g hg).trans h0)) hg⟩⟩
  obtain ⟨X', hX', hX'e, hX'out⟩ := M.toCovectorComplex.strongElimination X hX (-D.toSignFun)
    (M.isOrientedMatroid_toCovectorComplex.neg_mem hD.toSignFun_mem_toCovectorComplex)
    e (hsep ▸ heD)
  refine ⟨D, hD, X', hX', hDp, hDn, Set.ssubset_iff_subset_ne.mpr ⟨fun g hg ↦ ?_,
      fun hEq ↦ (show e ∈ CovectorComplex.support X' from hEq ▸ he) hX'e⟩, funext fun g ↦ ?_⟩
  · by_cases hgD : g ∈ D.support
    · exact fun h0 ↦ (SignedSet.toSignFun_eq_zero_iff.mp ((hD_le g hgD).trans h0)) hgD
    · have h1 := hX'out g (hsep ▸ hgD); intro hXg
      rw [CovectorComplex.comp_apply_of_zero (-D.toSignFun) hXg, Pi.neg_apply,
        SignedSet.toSignFun_apply_of_notMem_support hgD, neg_zero] at h1; exact hg h1
  · by_cases hgD : g ∈ D.support
    · rw [CovectorComplex.comp_apply_of_ne_zero X'
        (fun h0 ↦ (SignedSet.toSignFun_eq_zero_iff.mp h0) hgD), hD_le g hgD]
    · rw [CovectorComplex.comp_apply_of_zero X' (SignedSet.toSignFun_eq_zero_iff.mpr hgD),
        hX'out g (hsep ▸ hgD)]
      by_cases hXg : X g = 0 <;> simp [hXg, SignedSet.toSignFun_apply_of_notMem_support hgD]

end ToCovectorComplex

end SignedMatroid

/-! ### 4. Concrete Witnesses on $U_{2,3}$ -/

section UniformTwoThreeWitnesses

/-- Cocircuit characterization for `uniformTwoThreeSignedMatroid`: `D` is a signed cocircuit iff
`D.support.ncard = 2` and `D` is orthogonal to `uniformTwoThreeCircuit`. -/
theorem uniformTwoThreeSignedMatroid_isCocircuit_iff (D : SignedSet (Fin 3)) :
    uniformTwoThreeSignedMatroid.IsCocircuit D ↔
      D.support.ncard = 2 ∧ D.IsOrthogonal uniformTwoThreeCircuit := by
  rw [SignedMatroid.isCocircuit_iff, uniformTwoThreeSignedMatroid_toMatroid_eq,
    Matroid.isCocircuit_def, Matroid.unif_dual_eq (by decide : 2 ≤ 3), Matroid.unif_isCircuit_iff]
  have hcard : D.support.encard = ((3 - 2 : ℕ) : ℕ∞) + 1 ↔ D.support.ncard = 2 := by
    rw [← (Set.toFinite D.support).cast_ncard_eq]; norm_cast
  rw [hcard]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ SignedSet.isOrthogonal_symm (h _ (Or.inl rfl)), ?_⟩
  rintro h C (rfl | rfl)
  · exact SignedSet.isOrthogonal_symm h
  · exact SignedSet.isOrthogonal_neg_left.mpr (SignedSet.isOrthogonal_symm h)

/-- The underlying unoriented matroid of `uniformTwoThreeSignedMatroid.dual` is `Matroid.unif 1 3`.
-/
theorem uniformTwoThreeSignedMatroid_dual_toMatroid_eq :
    uniformTwoThreeSignedMatroid.dual.toMatroid = Matroid.unif 1 3 := by
  rw [SignedMatroid.dual_toMatroid, uniformTwoThreeSignedMatroid_toMatroid_eq,
    Matroid.unif_dual_eq (by decide : 2 ≤ 3)]

end UniformTwoThreeWitnesses

/-! ### 5. Comparison with Matrix Row-Space Cocircuits -/

section MatrixCocircuitBridge

open scoped Matrix

private lemma exists_col_notMem_span_compl_iff {K : Type*} [Field K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (X : Set (Fin m)) :
    (∃ i : Fin m, A.col i ∉ Submodule.span K (A.col '' Xᶜ)) ↔
      ∃ v : Fin m → K, v ≠ 0 ∧ v ∈ Submodule.span K (Set.range A.row) ∧
        Function.support v ⊆ X := by
  constructor
  · rintro ⟨i₀, hi₀⟩
    set W : Submodule K (Fin r → K) := Submodule.span K (A.col '' Xᶜ)
    have hq0 : W.mkQ (A.col i₀) ≠ 0 := fun h0 ↦ hi₀ ((Submodule.Quotient.mk_eq_zero W).mp h0)
    have hex : ∃ ψ : Module.Dual K ((Fin r → K) ⧸ W), ψ (W.mkQ (A.col i₀)) ≠ 0 := by
      by_contra h; push Not at h
      exact hq0 ((Module.eval_apply_eq_zero_iff K (W.mkQ (A.col i₀))).mp (LinearMap.ext h))
    obtain ⟨ψ, hψ⟩ := hex
    let φ : (Fin r → K) →ₗ[K] K := ψ.comp W.mkQ
    let y : Fin r → K := fun j ↦ φ (Pi.single j 1)
    let v : Fin m → K := Aᵀ *ᵥ y
    have hv_eq : ∀ i : Fin m, v i = φ (A.col i) := fun i ↦ by
      have hcol : A.col i = ∑ j : Fin r, A j i • Pi.single j (1 : K) := by
        ext k; simp [Matrix.col_apply, Pi.single_apply]
      rw [hcol, map_sum]; simp [v, Matrix.mulVec, dotProduct, y, Matrix.transpose_apply]
    refine ⟨v, fun h0 ↦ hψ ((hv_eq i₀).symm.trans (congr_fun h0 i₀)),
      (mem_span_row_iff_exists_transpose_mulVec A v).mpr ⟨y, rfl⟩, fun i hi ↦ by_contra fun hiX ↦
        hi ((hv_eq i).trans (by simp [φ, (Submodule.Quotient.mk_eq_zero W).mpr
          (Submodule.subset_span ⟨i, hiX, rfl⟩)]))⟩
  · rintro ⟨v, hv0, hv_row, hv_supp⟩
    obtain ⟨y, hy⟩ := (mem_span_row_iff_exists_transpose_mulVec A v).mp hv_row
    let φ : (Fin r → K) →ₗ[K] K :=
      { toFun := fun w ↦ y ⬝ᵥ w
        map_add' := dotProduct_add y
        map_smul' := fun a w ↦ by simp [dotProduct_smul] }
    have hφ_col : ∀ i : Fin m, φ (A.col i) = v i := fun i ↦ by
      rw [← hy]; simp [φ, Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
    have hle : Submodule.span K (A.col '' Xᶜ) ≤ LinearMap.ker φ := Submodule.span_le.mpr <| by
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφ_col]
      exact Function.notMem_support.mp fun hsup ↦ hi (hv_supp hsup)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    exact ⟨i₀, fun hmem ↦ hi₀ ((hφ_col i₀).symm.trans (LinearMap.mem_ker.mp (hle hmem)))⟩

/-- Over any field `K`, the cocircuits of the unoriented column vector matroid
`Matroid.vectorMatroid K A.col Set.univ` are precisely the supports of matrix cocircuits
`OrientedMatroid.IsCocircuit A v`. -/
theorem vectorMatroid_col_isCocircuit_iff_exists_matrix_isCocircuit
    {K : Type*} [Field K] {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) (S : Set (Fin m)) :
    (Matroid.vectorMatroid K A.col Set.univ).IsCocircuit S ↔
      ∃ v : Fin m → K, OrientedMatroid.IsCocircuit A v ∧ Function.support v = S := by
  let M := Matroid.vectorMatroid K A.col Set.univ
  have hdep : ∀ X : Set (Fin m), M✶.Dep X ↔
      ∃ v : Fin m → K, v ≠ 0 ∧ v ∈ Submodule.span K (Set.range A.row) ∧
        Function.support v ⊆ X := fun X ↦ by
    rw [Matroid.dep_iff, Matroid.dual_ground, Matroid.vectorMatroid_ground,
      ← Matroid.coindep_def, Matroid.coindep_iff_compl_spanning (Set.subset_univ X),
      Matroid.vectorMatroid_ground, ← Set.compl_eq_univ_sdiff,
      Matroid.spanning_iff_closure_eq, Matroid.vectorMatroid_closure_eq,
      Matroid.vectorMatroid_ground]
    simp only [Set.subset_univ, and_true, Set.inter_univ, Set.ext_iff, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true, true_and, not_forall]
    exact exists_col_notMem_span_compl_iff A X
  rw [Matroid.isCocircuit_def, Matroid.isCircuit_def]
  change Minimal M✶.Dep S ↔ _
  simp only [Minimal, hdep]
  constructor
  · rintro ⟨⟨v, hv0, hv_row, hv_supp⟩, hmin⟩
    have hsupp_eq : Function.support v = S :=
      Set.Subset.antisymm hv_supp (hmin ⟨v, hv0, hv_row, Set.Subset.rfl⟩ hv_supp)
    exact ⟨v, ⟨hv0, hv_row, fun v' hv'0 hv'_row hsub ↦ Set.Subset.antisymm hsub
      (hsupp_eq.symm ▸ hmin ⟨v', hv'0, hv'_row, Set.Subset.rfl⟩ (hsupp_eq ▸ hsub))⟩, hsupp_eq⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨v, hv.ne_zero, hv.mem_span_row, Set.Subset.rfl⟩, ?_⟩
    rintro X ⟨v', hv'0, hv'_row, hv'_supp⟩ hXS
    exact (hv.minimal_support hv'0 hv'_row (hv'_supp.trans hXS)).symm.subset.trans hv'_supp

private lemma sign_eq_one_iff_pos {K : Type*} [Zero K] [LinearOrder K] {a : K} :
    SignType.sign a = 1 ↔ 0 < a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [sign_neg h, h.not_gt]
  · simp [sign_zero]
  · simp [sign_pos h, h]

private lemma sign_eq_neg_one_iff_neg {K : Type*} [Zero K] [LinearOrder K] {a : K} :
    SignType.sign a = -1 ↔ a < 0 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [sign_neg h, h]
  · simp [sign_zero]
  · simp [sign_pos h, h.not_gt]

private lemma sign_eq_zero_iff_zero {K : Type*} [Zero K] [LinearOrder K] {a : K} :
    SignType.sign a = 0 ↔ a = 0 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [sign_neg h, h.ne]
  · simp [sign_zero]
  · simp [sign_pos h, h.ne']

private lemma sign_neg_eq_neg_sign {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : K) : SignType.sign (-a) = -SignType.sign a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [sign_neg h, sign_pos (neg_pos.mpr h), neg_neg]
  · simp [sign_zero]
  · rw [sign_pos h, sign_neg (neg_lt_zero.mpr h)]

private lemma ofSignFun_sign_support {K : Type*} [Zero K] [LinearOrder K] {α : Type*}
    (v : α → K) : (SignedSet.ofSignFun (fun i ↦ SignType.sign (v i))).support =
      Function.support v := by
  ext i; simp only [SignedSet.ofSignFun_support, CovectorComplex.mem_support, Function.mem_support,
    ne_eq, sign_eq_zero_iff_zero]

private lemma matrix_isCocircuit_neg {K : Type*} [Ring K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {v : Fin m → K}
    (hv : OrientedMatroid.IsCocircuit A v) : OrientedMatroid.IsCocircuit A (-v) :=
  ⟨neg_ne_zero.mpr hv.ne_zero, Submodule.neg_mem _ hv.mem_span_row, fun v' hv'0 hv'_row hsub ↦ by
    rw [Function.support_neg] at hsub ⊢; exact hv.minimal_support hv'0 hv'_row hsub⟩

/-- Over any linearly ordered field `K`, the sign pattern of every matrix row-space cocircuit
`OrientedMatroid.IsCocircuit A v` is a signed cocircuit of the realizable vector oriented matroid
`vectorSignedMatroid K A.col Set.univ Set.finite_univ`. -/
theorem isCocircuit_vectorSignedMatroid_of_matrix_isCocircuit
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {v : Fin m → K}
    (hv : OrientedMatroid.IsCocircuit A v) :
    (vectorSignedMatroid K A.col Set.univ Set.finite_univ).IsCocircuit
      (SignedSet.ofSignFun (fun i ↦ SignType.sign (v i))) := by
  set D := SignedSet.ofSignFun (fun i ↦ SignType.sign (v i))
  rw [SignedMatroid.isCocircuit_iff, vectorSignedMatroid_toMatroid_eq]
  refine ⟨(vectorMatroid_col_isCocircuit_iff_exists_matrix_isCocircuit A D.support).mpr
      ⟨v, hv, (ofSignFun_sign_support v).symm⟩, fun C hC ↦ ?_⟩
  rw [vectorSignedMatroid_isCircuit_iff, isVectorSignedCircuit_iff] at hC
  obtain ⟨_, _, c, hpos, hneg, hzero, hsum⟩ := hC
  obtain ⟨y, hy⟩ := (mem_span_row_iff_exists_transpose_mulVec A v).mp hv.mem_span_row
  have hAc : ∀ j : Fin r, ∑ i : Fin m, c i * A j i = 0 := fun j ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using
      congr_fun (by rwa [finsum_eq_sum_of_fintype] at hsum : ∑ i : Fin m, c i • A.col i = 0) j
  have hdot : ∑ i : Fin m, c i * v i = 0 := by
    have hrew : ∀ i : Fin m, c i * v i = ∑ j : Fin r, (c i * A j i) * y j := fun i ↦ by
      rw [← hy, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply, mul_assoc]
    simp_rw [hrew]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hAc j, zero_mul]
  have hpos_iff : ∀ i : Fin m, i ∈ C.pos ∩ D.pos ∪ C.neg ∩ D.neg ↔ 0 < c i * v i := fun i ↦ by
    simp only [Set.mem_union, Set.mem_inter_iff, D, SignedSet.mem_ofSignFun_pos_iff,
      SignedSet.mem_ofSignFun_neg_iff, sign_eq_one_iff_pos, sign_eq_neg_one_iff_neg]
    refine ⟨fun h ↦ h.elim (fun ⟨hc, hv_i⟩ ↦ mul_pos (hpos i hc) hv_i)
      (fun ⟨hc, hv_i⟩ ↦ mul_pos_of_neg_of_neg (hneg i hc) hv_i), fun hcv ↦ ?_⟩
    rcases (by_contra fun h ↦ (fun h0 ↦ by simp [h0] at hcv) (hzero i h) : i ∈ C.support) with
      hcp | hcn
    · exact Or.inl ⟨hcp, pos_of_mul_pos_right hcv (hpos i hcp).le⟩
    · exact Or.inr ⟨hcn, neg_of_mul_pos_right hcv (hneg i hcn).le⟩
  have hneg_iff : ∀ i : Fin m, i ∈ C.pos ∩ D.neg ∪ C.neg ∩ D.pos ↔ c i * v i < 0 := fun i ↦ by
    simp only [Set.mem_union, Set.mem_inter_iff, D, SignedSet.mem_ofSignFun_pos_iff,
      SignedSet.mem_ofSignFun_neg_iff, sign_eq_one_iff_pos, sign_eq_neg_one_iff_neg]
    refine ⟨fun h ↦ h.elim (fun ⟨hc, hv_i⟩ ↦ mul_neg_of_pos_of_neg (hpos i hc) hv_i)
      (fun ⟨hc, hv_i⟩ ↦ mul_neg_of_neg_of_pos (hneg i hc) hv_i), fun hcv ↦ ?_⟩
    rcases (by_contra fun h ↦ (fun h0 ↦ by simp [h0] at hcv) (hzero i h) : i ∈ C.support) with
      hcp | hcn
    · exact Or.inl ⟨hcp, neg_of_mul_neg_right hcv (hpos i hcp).le⟩
    · exact Or.inr ⟨hcn, pos_of_mul_neg_right hcv (hneg i hcn).le⟩
  rw [SignedSet.isOrthogonal_def]
  refine ⟨fun ⟨i, hi⟩ ↦ by_contra fun hno ↦ (Finset.sum_pos' (fun j _ ↦ le_of_not_gt fun hj ↦
      hno ⟨j, (hneg_iff j).mpr hj⟩) ⟨i, Finset.mem_univ i, (hpos_iff i).mp hi⟩).ne' hdot,
    fun ⟨i, hi⟩ ↦ by_contra fun hno ↦ ?_⟩
  have hlt : 0 < ∑ j : Fin m, -(c j * v j) := Finset.sum_pos' (fun j _ ↦ neg_nonneg.mpr
    (le_of_not_gt fun hj ↦ hno ⟨j, (hpos_iff j).mpr hj⟩))
    ⟨i, Finset.mem_univ i, neg_pos.mpr ((hneg_iff i).mp hi)⟩
  rw [Finset.sum_neg_distrib, hdot, neg_zero] at hlt; exact lt_irrefl 0 hlt

/-- Over any linearly ordered field `K`, the signed cocircuits of the realizable vector oriented
matroid `vectorSignedMatroid K A.col Set.univ Set.finite_univ` are precisely the sign patterns of
matrix row-space cocircuits `OrientedMatroid.IsCocircuit A v`. -/
theorem vectorSignedMatroid_isCocircuit_iff_exists_matrix_isCocircuit
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (D : SignedSet (Fin m)) :
    (vectorSignedMatroid K A.col Set.univ Set.finite_univ).IsCocircuit D ↔
      ∃ v : Fin m → K, OrientedMatroid.IsCocircuit A v ∧
        D = SignedSet.ofSignFun (fun i ↦ SignType.sign (v i)) := by
  refine ⟨fun hD ↦ ?_,
    fun ⟨v, hv, hEq⟩ ↦ hEq ▸ isCocircuit_vectorSignedMatroid_of_matrix_isCocircuit hv⟩
  have hsupp_coc : (Matroid.vectorMatroid K A.col Set.univ).IsCocircuit D.support := by
    simpa [vectorSignedMatroid_toMatroid_eq] using (SignedMatroid.isCocircuit_iff.mp hD).1
  obtain ⟨v, hv, hsupp⟩ :=
    (vectorMatroid_col_isCocircuit_iff_exists_matrix_isCocircuit A D.support).mp hsupp_coc
  have hDv := isCocircuit_vectorSignedMatroid_of_matrix_isCocircuit hv
  rcases hD.eq_or_eq_neg_of_subset hDv (by rw [ofSignFun_sign_support, hsupp]) with hEq | hEq
  · exact ⟨v, hv, hEq⟩
  · refine ⟨-v, matrix_isCocircuit_neg hv, ?_⟩
    rw [hEq, ← SignedSet.ofSignFun_neg_fun]
    congr 1; ext i; exact (sign_neg_eq_neg_sign (v i)).symm

end MatrixCocircuitBridge

end OrientedMatroid
