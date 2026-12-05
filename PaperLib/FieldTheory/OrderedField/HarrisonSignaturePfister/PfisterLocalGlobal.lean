module

public import PaperLib.FieldTheory.QuadraticForm.PythagorasLevel
public import Mathlib.Algebra.Order.Ring.Ordering.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.TFAE
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sets.Closeds
import TauCeti.Algebra.Order.Ring.Ordering.Basic
import TauCeti.Algebra.Order.Ring.Ordering.Extension
import TauCeti.Algebra.Order.Ring.Ordering.Map
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.LinearAlgebra.QuadraticForm.Binary

/-!
# Space of Orderings, Total Signature, and Pfister's Local-Global Principle

This module develops the Harrison Stone-space topology on the space of orderings
`FieldOrdering F` of a field `F`, the continuous total signature ring homomorphism
`TauCeti.WittRing F →+* C(FieldOrdering F, ℤ)`, Pfister's local-global principle identifying
its kernel with the torsion and `2`-primary torsion ideal of `TauCeti.WittRing F`, the
characterization of formally real Pythagorean fields via torsion-free Witt rings, and separating
witnesses over `ℝ`, `ℂ`, `ℚ`, and `RatFunc ℝ`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.FieldTheory.SchmidWittKrullPfister

universe u v

/-! ### 1. Space of Orderings and Harrison Stone-Space Topology -/

section SpaceOfOrderings

/-- The space of orderings $X_F$ of a field $F$, consisting of subsemirings $P \subseteq F$
satisfying `Subsemiring.IsOrdering`. -/
@[ext]
structure FieldOrdering (F : Type u) [Field F] where
  /-- The underlying subsemiring of nonnegative elements. -/
  toSubsemiring : Subsemiring F
  /-- Proof that `toSubsemiring` is a ring ordering. -/
  isOrdering : toSubsemiring.IsOrdering

instance FieldOrdering.instSetLike {F : Type u} [Field F] : SetLike (FieldOrdering F) F where
  coe P := P.toSubsemiring
  coe_injective P Q h := by cases P; cases Q; congr 1; exact SetLike.coe_injective h

instance FieldOrdering.instSubsemiringClass {F : Type u} [Field F] :
    SubsemiringClass (FieldOrdering F) F where
  zero_mem P := P.toSubsemiring.zero_mem
  one_mem P := P.toSubsemiring.one_mem
  add_mem {P} := P.toSubsemiring.add_mem
  mul_mem {P} := P.toSubsemiring.mul_mem

section OrderingAPI

variable {F : Type u} [Field F]

@[simp, grind =]
theorem FieldOrdering.mem_toSubsemiring {P : FieldOrdering F} {a : F} :
    a ∈ P.toSubsemiring ↔ a ∈ P := Iff.rfl

theorem FieldOrdering.ext_iff_mem {P Q : FieldOrdering F} : P = Q ↔ ∀ a : F, a ∈ P ↔ a ∈ Q :=
  SetLike.ext_iff

variable (F) in
/-- Equivalence between `FieldOrdering F` and `{P : Subsemiring F // P.IsOrdering}`. -/
@[expose]
def FieldOrdering.equivOrderingSubtype :
    FieldOrdering F ≃ {P : Subsemiring F // P.IsOrdering} where
  toFun P := ⟨P.toSubsemiring, P.isOrdering⟩
  invFun P := ⟨P.1, P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem FieldOrdering.equivOrderingSubtype_apply (P : FieldOrdering F) :
    FieldOrdering.equivOrderingSubtype F P = ⟨P.toSubsemiring, P.isOrdering⟩ := rfl

@[simp] theorem FieldOrdering.equivOrderingSubtype_symm_apply
    (P : {P : Subsemiring F // P.IsOrdering}) :
    (FieldOrdering.equivOrderingSubtype F).symm P = ⟨P.1, P.2⟩ := rfl

theorem FieldOrdering.isPreordering (P : FieldOrdering F) : P.toSubsemiring.IsPreordering :=
  P.isOrdering.isPreordering

theorem FieldOrdering.isSpanning (P : FieldOrdering F) : P.toSubsemiring.IsSpanning :=
  P.isOrdering.isSpanning

theorem FieldOrdering.mem_or_neg_mem (P : FieldOrdering F) (a : F) : a ∈ P ∨ -a ∈ P :=
  (Subsemiring.isSpanning_def.mp P.isSpanning) a

@[simp] theorem FieldOrdering.neg_one_notMem (P : FieldOrdering F) : (-1 : F) ∉ P :=
  P.isPreordering.neg_one_notMem

@[simp] theorem FieldOrdering.sq_mem (P : FieldOrdering F) (a : F) : a ^ 2 ∈ P :=
  P.isPreordering.pow_two_mem a

theorem FieldOrdering.mem_of_isSquare (P : FieldOrdering F) {a : F} (ha : IsSquare a) : a ∈ P :=
  P.isPreordering.mem_of_isSquare ha

theorem FieldOrdering.eq_zero_of_mem_of_neg_mem (P : FieldOrdering F) {a : F}
    (ha : a ∈ P) (hna : -a ∈ P) : a = 0 :=
  P.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem ha hna

theorem FieldOrdering.notMem_iff (P : FieldOrdering F) {a : F} : a ∉ P ↔ -a ∈ P ∧ a ≠ 0 :=
  ⟨fun h ↦ ⟨(P.mem_or_neg_mem a).resolve_left h, fun ha ↦ h (ha ▸ zero_mem P)⟩,
    fun ⟨hna, ha0⟩ ha ↦ ha0 (P.eq_zero_of_mem_of_neg_mem ha hna)⟩

theorem FieldOrdering.mul_mem_iff_of_ne_zero (P : FieldOrdering F) {a b : F}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    a * b ∈ P ↔ (a ∈ P ∧ b ∈ P) ∨ (-a ∈ P ∧ -b ∈ P) := by
  refine ⟨fun hab ↦ ?_, ?_⟩
  · by_cases ha : a ∈ P
    · refine .inl ⟨ha, ?_⟩; by_contra hnb
      exact mul_ne_zero ha0 hb0 (P.eq_zero_of_mem_of_neg_mem hab
        (by simpa [mul_neg] using mul_mem ha (P.notMem_iff.mp hnb).1))
    · have hna := (P.notMem_iff.mp ha).1; refine .inr ⟨hna, ?_⟩; by_contra hnb
      have hb : b ∈ P := by simpa using (P.notMem_iff.mp hnb).1
      exact mul_ne_zero ha0 hb0
        (P.eq_zero_of_mem_of_neg_mem hab (by simpa [neg_mul] using mul_mem hna hb))
  · rintro (⟨ha, hb⟩ | ⟨hna, hnb⟩)
    · exact mul_mem ha hb
    · simpa [neg_mul_neg] using mul_mem hna hnb

/-- The compatible linear order on `F` induced by `P : FieldOrdering F` (`x ≤ y ↔ y - x ∈ P`). -/
@[instance_reducible]
noncomputable def FieldOrdering.toLinearOrder (P : FieldOrdering F) : LinearOrder F :=
  LinearOrder.ofAddSubmonoid P.isPreordering.isPointed P.isSpanning (dec := Classical.decPred _)

theorem FieldOrdering.toLinearOrder_le_iff (P : FieldOrdering F) {x y : F} :
    P.toLinearOrder.le x y ↔ y - x ∈ P := by rw [FieldOrdering.toLinearOrder]; rfl

theorem FieldOrdering.toLinearOrder_nonneg_iff (P : FieldOrdering F) {x : F} :
    P.toLinearOrder.le 0 x ↔ x ∈ P := by rw [FieldOrdering.toLinearOrder_le_iff, sub_zero]

theorem FieldOrdering.isStrictOrderedRing (P : FieldOrdering F) :
    @IsStrictOrderedRing F _ P.toLinearOrder.toPartialOrder := by
  let _ := P.toLinearOrder; have := IsOrderedRing.ofSubsemiring P.isPreordering.isPointed
  infer_instance

/-- The canonical `FieldOrdering F` attached to a strictly ordered field order on `F`. -/
noncomputable def FieldOrdering.ofLinearOrder (o : LinearOrder F)
    (ho : @IsStrictOrderedRing F _ o.toPartialOrder) : FieldOrdering F where
  toSubsemiring := @Subsemiring.nonneg F _ o.toPartialOrder (by
    let _ := o; exact IsStrictOrderedRing.toIsOrderedRing)
  isOrdering := by
    let _ := o; have : IsStrictOrderedRing F := ho
    exact (Subsemiring.IsPreordering.of_sumSq_le (Subsemiring.IsSpanning.nonneg F).sumSq_le
      (by simp)).isOrdering_of_isSpanning (Subsemiring.IsSpanning.nonneg F)

@[simp, grind =] theorem FieldOrdering.mem_ofLinearOrder_iff (o : LinearOrder F)
    (ho : @IsStrictOrderedRing F _ o.toPartialOrder) {x : F} :
    x ∈ FieldOrdering.ofLinearOrder o ho ↔ o.le 0 x := by rw [FieldOrdering.ofLinearOrder]; rfl

@[simp] theorem FieldOrdering.ofLinearOrder_toLinearOrder (P : FieldOrdering F) :
    FieldOrdering.ofLinearOrder P.toLinearOrder P.isStrictOrderedRing = P :=
  FieldOrdering.ext_iff_mem.mpr fun _ ↦
    (FieldOrdering.mem_ofLinearOrder_iff _ _).trans P.toLinearOrder_nonneg_iff

theorem FieldOrdering.toLinearOrder_ofLinearOrder (o : LinearOrder F)
    (ho : @IsStrictOrderedRing F _ o.toPartialOrder) :
    (FieldOrdering.ofLinearOrder o ho).toLinearOrder = o := by
  let _ := o; have : IsStrictOrderedRing F := ho
  refine LinearOrder.toPartialOrder_injective ?_; ext x y
  change (FieldOrdering.ofLinearOrder o ho).toLinearOrder.le x y ↔ x ≤ y
  rw [FieldOrdering.toLinearOrder_le_iff, FieldOrdering.mem_ofLinearOrder_iff]; exact sub_nonneg

variable (F) in
/-- Equivalence between `FieldOrdering F` and compatible strict linear orders on `F`. -/
@[expose]
noncomputable def FieldOrdering.equivLinearOrder :
    FieldOrdering F ≃ {o : LinearOrder F // @IsStrictOrderedRing F _ o.toPartialOrder} where
  toFun P := ⟨P.toLinearOrder, P.isStrictOrderedRing⟩
  invFun o := FieldOrdering.ofLinearOrder o.1 o.2
  left_inv P := FieldOrdering.ofLinearOrder_toLinearOrder P
  right_inv o := Subtype.ext (FieldOrdering.toLinearOrder_ofLinearOrder o.1 o.2)

@[simp] theorem FieldOrdering.equivLinearOrder_apply (P : FieldOrdering F) :
    (FieldOrdering.equivLinearOrder F P).1 = P.toLinearOrder := rfl

@[simp] theorem FieldOrdering.equivLinearOrder_symm_apply
    (o : {o : LinearOrder F // @IsStrictOrderedRing F _ o.toPartialOrder}) :
    (FieldOrdering.equivLinearOrder F).symm o = FieldOrdering.ofLinearOrder o.1 o.2 := rfl

/-- Contravariant functoriality of `FieldOrdering` along ring homomorphisms `φ : F →+* L`. -/
def FieldOrdering.comap {L : Type v} [Field L] (φ : F →+* L) (Q : FieldOrdering L) :
    FieldOrdering F where
  toSubsemiring := Q.toSubsemiring.comap φ
  isOrdering := Q.isOrdering.comap φ

theorem FieldOrdering.comap_def {L : Type v} [Field L] (φ : F →+* L) (Q : FieldOrdering L) :
    (FieldOrdering.comap φ Q).toSubsemiring = Q.toSubsemiring.comap φ := by rw [FieldOrdering.comap]

@[simp, grind =] theorem FieldOrdering.mem_comap_iff {L : Type v} [Field L] (φ : F →+* L)
    (Q : FieldOrdering L) {a : F} : a ∈ FieldOrdering.comap φ Q ↔ φ a ∈ Q := by
  rw [FieldOrdering.comap]; rfl

@[simp] theorem FieldOrdering.comap_id : FieldOrdering.comap (RingHom.id F) = id := by ext P a; simp

theorem FieldOrdering.comap_comp {L : Type*} {M : Type*} [Field L] [Field M]
    (φ : F →+* L) (ψ : L →+* M) :
    FieldOrdering.comap (ψ.comp φ) = FieldOrdering.comap φ ∘ FieldOrdering.comap ψ := by
  ext Q a; simp

variable (F) in
/-- Artin–Schreier criterion: `FieldOrdering F` is nonempty iff `F` is formally real. -/
theorem FieldOrdering.nonempty_iff_isFormallyReal :
    Nonempty (FieldOrdering F) ↔ IsFormallyReal F := by
  refine ⟨fun ⟨P⟩ ↦ ?_, fun hF ↦ ?_⟩
  · let _ := P.toLinearOrder; have := P.isStrictOrderedRing; infer_instance
  · have hsemi : IsSemireal F := Field.isFormallyReal_iff_isSemireal.mp hF
    obtain ⟨Q, -, hQ⟩ := (Subsemiring.IsPreordering.sumSq (K := F)).exists_le_isOrdering
    exact ⟨⟨Q, hQ⟩⟩

end OrderingAPI

section HarrisonTopology

variable {F : Type u} [Field F]

/-- The *Harrison set* $H(a) := \{P \in X_F \mid a \in P\}$ associated to $a \in F$. -/
@[expose]
def harrisonSet (a : F) : Set (FieldOrdering F) := {P : FieldOrdering F | a ∈ P}

theorem harrisonSet_def (a : F) : harrisonSet a = {P : FieldOrdering F | a ∈ P} := rfl

@[simp, grind =] theorem mem_harrisonSet_iff {a : F} {P : FieldOrdering F} :
    P ∈ harrisonSet a ↔ a ∈ P := Iff.rfl

@[simp] theorem harrisonSet_zero : harrisonSet (0 : F) = Set.univ :=
  Set.eq_univ_of_forall fun P ↦ zero_mem P

@[simp] theorem harrisonSet_one : harrisonSet (1 : F) = Set.univ :=
  Set.eq_univ_of_forall fun P ↦ one_mem P

@[simp] theorem harrisonSet_neg_one : harrisonSet (-1 : F) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun P ↦ P.neg_one_notMem

theorem harrisonSet_compl_of_ne_zero {a : F} (ha : a ≠ 0) :
    (harrisonSet a)ᶜ = harrisonSet (-a) := by ext P; simp [P.notMem_iff, ha]

theorem harrisonSet_mul_of_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    harrisonSet (a * b) =
      (harrisonSet a ∩ harrisonSet b) ∪ (harrisonSet (-a) ∩ harrisonSet (-b)) := by
  ext P; simpa using P.mul_mem_iff_of_ne_zero ha hb

@[simp] theorem harrisonSet_sq (a : F) : harrisonSet (a ^ 2) = Set.univ :=
  Set.eq_univ_of_forall fun P ↦ P.sq_mem a

@[simp] theorem preimage_comap_harrisonSet {L : Type v} [Field L] (φ : F →+* L) (a : F) :
    FieldOrdering.comap φ ⁻¹' harrisonSet a = harrisonSet (φ a) := by ext Q; simp

/-- The *Harrison topology* on `FieldOrdering F`, generated by `{harrisonSet a | a : F}`. -/
instance FieldOrdering.instTopologicalSpace : TopologicalSpace (FieldOrdering F) :=
  TopologicalSpace.generateFrom (Set.range (harrisonSet (F := F)))

theorem FieldOrdering.topologicalSpace_eq_generateFrom :
    (FieldOrdering.instTopologicalSpace (F := F) : TopologicalSpace (FieldOrdering F)) =
      TopologicalSpace.generateFrom (Set.range (harrisonSet (F := F))) := rfl

@[simp] theorem isOpen_harrisonSet (a : F) : IsOpen (harrisonSet a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

@[simp] theorem isClosed_harrisonSet (a : F) : IsClosed (harrisonSet a) := by
  by_cases ha : a = 0
  · subst ha; rw [harrisonSet_zero]; exact isClosed_univ
  · rw [← isOpen_compl_iff, harrisonSet_compl_of_ne_zero ha]; exact isOpen_harrisonSet (-a)

@[simp] theorem isClopen_harrisonSet (a : F) : IsClopen (harrisonSet a) :=
  ⟨isClosed_harrisonSet a, isOpen_harrisonSet a⟩

@[continuity, fun_prop]
theorem FieldOrdering.continuous_comap {L : Type v} [Field L] (φ : F →+* L) :
    Continuous (FieldOrdering.comap φ) := by
  rw [continuous_generateFrom_iff]; rintro _ ⟨a, rfl⟩
  rw [preimage_comap_harrisonSet]; exact isOpen_harrisonSet (φ a)

/-- The Harrison clopen `harrisonClopen a : TopologicalSpace.Clopens (FieldOrdering F)`. -/
@[expose]
def harrisonClopen (a : F) : TopologicalSpace.Clopens (FieldOrdering F) :=
  ⟨harrisonSet a, isClopen_harrisonSet a⟩

@[simp] theorem coe_harrisonClopen (a : F) :
    (harrisonClopen a : Set (FieldOrdering F)) = harrisonSet a := rfl

@[simp, grind =] theorem mem_harrisonClopen_iff {a : F} {P : FieldOrdering F} :
    P ∈ harrisonClopen a ↔ a ∈ P := Iff.rfl

@[simp] theorem harrisonClopen_zero : harrisonClopen (0 : F) = ⊤ := by ext P; simp

@[simp] theorem harrisonClopen_one : harrisonClopen (1 : F) = ⊤ := by ext P; simp

@[simp] theorem harrisonClopen_neg_one : harrisonClopen (-1 : F) = ⊥ := by ext P; simp

theorem harrisonClopen_compl_of_ne_zero {a : F} (ha : a ≠ 0) :
    (harrisonClopen a)ᶜ = harrisonClopen (-a) := by
  ext P; simpa using (Set.ext_iff.mp (harrisonSet_compl_of_ne_zero ha) P)

private noncomputable def harrisonIndicator (P : FieldOrdering F) (a : F) : Bool :=
  @decide (a ∈ P) (Classical.propDecidable _)

private theorem harrisonIndicator_eq_true_iff {P : FieldOrdering F} {a : F} :
    harrisonIndicator P a = true ↔ a ∈ P := by simp [harrisonIndicator, decide_eq_true_eq]

private theorem continuous_harrisonIndicator : Continuous (harrisonIndicator (F := F)) := by
  classical
  refine continuous_pi fun a ↦ continuous_def.mpr fun s _ ↦ ?_
  have heq : (fun P : FieldOrdering F ↦ harrisonIndicator P a) ⁻¹' s =
      (if true ∈ s then harrisonSet a else ∅) ∪
        (if false ∈ s then (harrisonSet a)ᶜ else ∅) := by
    ext P; cases h : harrisonIndicator P a
    · have hna : a ∉ P := fun ha ↦
        Bool.false_ne_true (h.symm.trans (harrisonIndicator_eq_true_iff.mpr ha))
      simp [h, hna]
    · simp [h, harrisonIndicator_eq_true_iff.mp h]
  rw [heq]
  exact IsOpen.union (by split_ifs <;> simp [isOpen_harrisonSet])
    (by split_ifs <;> simp [(isClosed_harrisonSet a).isOpen_compl])

private theorem isClosed_range_harrisonIndicator :
    IsClosed (Set.range (harrisonIndicator (F := F))) := by
  let T (c : F) : Set (F → Bool) := {f | f c = true}
  have heq : Set.range (harrisonIndicator (F := F)) =
      T 0 ∩ T 1 ∩ {f | f (-1) = false} ∩
        (⋂ a : F, ⋂ b : F, (T a)ᶜ ∪ (T b)ᶜ ∪ T (a + b)) ∩
        (⋂ a : F, ⋂ b : F, (T a)ᶜ ∪ (T b)ᶜ ∪ T (a * b)) ∩
        (⋂ a : F, T a ∪ T (-a)) ∩
        (⋂ a : F, ⋂ b : F, (T (-(a * b)))ᶜ ∪ T a ∪ T b) := by
    ext f; refine ⟨?_, ?_⟩
    · rintro ⟨P, rfl⟩
      simp only [Set.mem_inter_iff, T, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq, harrisonIndicator_eq_true_iff]
      refine ⟨⟨⟨⟨⟨⟨zero_mem P, one_mem P⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · by_contra h; simp only [Bool.not_eq_false] at h
        exact P.neg_one_notMem (harrisonIndicator_eq_true_iff.mp h)
      · intro a b; by_cases ha : a ∈ P
        · exact (em (b ∈ P)).elim (fun hb ↦ .inr (add_mem ha hb)) (.inl ∘ .inr)
        · exact .inl (.inl ha)
      · intro a b; by_cases ha : a ∈ P
        · exact (em (b ∈ P)).elim (fun hb ↦ .inr (mul_mem ha hb)) (.inl ∘ .inr)
        · exact .inl (.inl ha)
      · exact fun a ↦ P.mem_or_neg_mem a
      · intro a b; by_cases hab : -(a * b) ∈ P
        · exact (P.isPreordering.isOrdering_iff.mp P.isOrdering a b hab).elim (.inl ∘ .inr) .inr
        · exact .inl (.inl hab)
    · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, hm1⟩, hadd⟩, hmul⟩, hspan⟩, hprime⟩
      simp only [T, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
        at h0 h1 hm1 hadd hmul hspan hprime
      let S : Subsemiring F :=
        { carrier := {a : F | f a = true}
          zero_mem' := h0, one_mem' := h1
          add_mem' := fun {a b} ha hb ↦
            (hadd a b).elim (fun h ↦ h.elim (fun h1 ↦ absurd ha h1) (fun h2 ↦ absurd hb h2)) id
          mul_mem' := fun {a b} ha hb ↦
            (hmul a b).elim (fun h ↦ h.elim (fun h1 ↦ absurd ha h1) (fun h2 ↦ absurd hb h2)) id }
      have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
        have hmem : (-1 : F) ∈ S := htop ▸ Set.mem_univ (-1)
        change f (-1) = true at hmem; rw [hm1] at hmem; exact Bool.false_ne_true hmem
      have hS_ord : S.IsOrdering :=
        (Subsemiring.IsPreordering.of_isSpanning (Subsemiring.isSpanning_def.mpr hspan)
          hS_ne_top).isOrdering_iff.mpr fun a b hab ↦
            (hprime a b).elim (fun h ↦ h.elim (fun h1 ↦ absurd hab h1) .inl) .inr
      refine ⟨⟨S, hS_ord⟩, funext fun a ↦ ?_⟩
      cases hfa : f a
      · by_contra ht; simp only [Bool.not_eq_false] at ht
        have hs : a ∈ S := harrisonIndicator_eq_true_iff.mp ht
        change f a = true at hs; rw [hfa] at hs; exact Bool.false_ne_true hs
      · exact harrisonIndicator_eq_true_iff.mpr hfa
  rw [heq]
  have hcl_true (c : F) : IsClosed (T c) := by
    change IsClosed ((fun f : F → Bool ↦ f c) ⁻¹' ({true} : Set Bool))
    exact (isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply c)
  have hcl_false (c : F) : IsClosed {f : F → Bool | f c = false} := by
    change IsClosed ((fun f : F → Bool ↦ f c) ⁻¹' ({false} : Set Bool))
    exact (isClosed_discrete ({false} : Set Bool)).preimage (continuous_apply c)
  have hcl_not (c : F) : IsClosed (T c)ᶜ := by
    have hop : IsOpen (T c) := by
      change IsOpen ((fun f : F → Bool ↦ f c) ⁻¹' ({true} : Set Bool))
      exact (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply c)
    exact hop.isClosed_compl
  refine ((((((hcl_true 0).inter (hcl_true 1)).inter (hcl_false (-1))).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      ((hcl_not a).union (hcl_not b)).union (hcl_true (a + b)))).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      ((hcl_not a).union (hcl_not b)).union (hcl_true (a * b)))).inter
    (isClosed_iInter fun a ↦ (hcl_true a).union (hcl_true (-a)))).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      ((hcl_not (-(a * b))).union (hcl_true a)).union (hcl_true b))

private theorem isClosedEmbedding_harrisonIndicator :
    Topology.IsClosedEmbedding (harrisonIndicator (F := F)) where
  toIsEmbedding :=
    { toIsInducing :=
        { eq_induced := by
            refine le_antisymm continuous_harrisonIndicator.le_induced (le_generateFrom ?_)
            rintro _ ⟨a, rfl⟩
            have hpre : harrisonSet a =
                harrisonIndicator (F := F) ⁻¹' {f : F → Bool | f a = true} := by
              ext P; simp [harrisonIndicator_eq_true_iff]
            rw [hpre]; refine ⟨{f : F → Bool | f a = true}, ?_, rfl⟩
            change IsOpen ((fun f : F → Bool ↦ f a) ⁻¹' ({true} : Set Bool))
            exact (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply a) }
      injective P Q h := by
        ext a; change a ∈ P ↔ a ∈ Q
        rw [← harrisonIndicator_eq_true_iff (P := P), ← harrisonIndicator_eq_true_iff (P := Q),
          congrFun h a] }
  isClosed_range := isClosed_range_harrisonIndicator

/-- `FieldOrdering F` is compact in the Harrison topology. -/
instance FieldOrdering.instCompactSpace : CompactSpace (FieldOrdering F) :=
  (isClosedEmbedding_harrisonIndicator (F := F)).compactSpace

instance FieldOrdering.instTotallySeparatedSpace : TotallySeparatedSpace (FieldOrdering F) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]; intro P Q hne
  have hex : ∃ a : F, ¬ (a ∈ P ↔ a ∈ Q) := by
    by_contra hall; push Not at hall; exact hne (FieldOrdering.ext_iff_mem.mpr hall)
  obtain ⟨a, ha⟩ := hex
  by_cases haP : a ∈ P
  · exact ⟨harrisonSet a, isClopen_harrisonSet a, haP, fun haQ ↦ ha ⟨fun _ ↦ haQ, fun _ ↦ haP⟩⟩
  · exact ⟨(harrisonSet a)ᶜ, (isClopen_harrisonSet a).compl, haP, fun hnaQ ↦
      hnaQ (by_contra fun hnq ↦ ha ⟨fun h ↦ absurd h haP, fun h ↦ absurd h hnq⟩)⟩

/-- `FieldOrdering F` is Hausdorff in the Harrison topology. -/
instance FieldOrdering.instT2Space : T2Space (FieldOrdering F) :=
  (isClosedEmbedding_harrisonIndicator (F := F)).toIsEmbedding.t2Space

instance FieldOrdering.instTotallyDisconnectedSpace :
    TotallyDisconnectedSpace (FieldOrdering F) :=
  TotallySeparatedSpace.totallyDisconnectedSpace (FieldOrdering F)

variable (F) in
/-- **Harrison's Stone-space theorem**: `FieldOrdering F` with the topology generated by
`{harrisonSet a | a : F}` has clopen subbasis `harrisonSet a` and is a compact, Hausdorff,
totally disconnected, totally separated Stone space. -/
theorem spaceOfOrderings_harrisonSubbasis_stoneSpace :
    (FieldOrdering.instTopologicalSpace (F := F) : TopologicalSpace (FieldOrdering F)) =
        TopologicalSpace.generateFrom (Set.range (harrisonSet (F := F))) ∧
      (∀ a : F, IsClopen (harrisonSet a)) ∧
      CompactSpace (FieldOrdering F) ∧ T2Space (FieldOrdering F) ∧
      TotallyDisconnectedSpace (FieldOrdering F) ∧ TotallySeparatedSpace (FieldOrdering F) :=
  ⟨rfl, isClopen_harrisonSet, inferInstance, inferInstance, inferInstance, inferInstance⟩

end HarrisonTopology

end SpaceOfOrderings

/-! ### 2. Ordering Signatures and the Continuous Total Signature Homomorphism -/

section TotalSignature

variable {F : Type u} [Field F] [Invertible (2 : F)]

/-- The *ordering signature homomorphism* $\sigma_P : W(F) \to \mathbb{Z}$ attached to a field
ordering $P \in X_F$ (`FieldOrdering F`). -/
noncomputable def orderingSignature (P : FieldOrdering F) : TauCeti.WittRing F →+* ℤ :=
  @TauCeti.WittRing.signature F _ P.toLinearOrder P.isStrictOrderedRing ‹_›

theorem orderingSignature_def (P : FieldOrdering F) :
    orderingSignature P =
      @TauCeti.WittRing.signature F _ P.toLinearOrder P.isStrictOrderedRing ‹_› := by
  rw [orderingSignature]

theorem orderingSignature_rankOne_of_mem (P : FieldOrdering F) {a : Fˣ} (ha : (a : F) ∈ P) :
    orderingSignature P
      (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩)) = 1 := by
  let _ := P.toLinearOrder; have := P.isStrictOrderedRing
  rw [orderingSignature_def]
  change @TauCeti.WittRing.signature F _ P.toLinearOrder P.isStrictOrderedRing ‹_›
    (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩)) = 1
  rw [TauCeti.WittRing.signature_wittClass, TauCeti.RegularFormClass.signature_mk_rankOne]
  split_ifs with hpos
  · rfl
  · exact absurd (lt_iff_le_and_ne.mpr ⟨P.toLinearOrder_nonneg_iff.mpr ha, a.ne_zero.symm⟩) hpos

theorem orderingSignature_rankOne_of_neg_mem (P : FieldOrdering F) {a : Fˣ} (ha : -(a : F) ∈ P) :
    orderingSignature P
      (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩)) = -1 := by
  have hneg := orderingSignature_rankOne_of_mem P (a := -a) (by simpa using ha)
  rwa [TauCeti.wittClass_rankOne_neg, map_neg, neg_eq_iff_eq_neg] at hneg

theorem orderingSignature_rankOne (P : FieldOrdering F) (a : Fˣ) [Decidable ((a : F) ∈ P)] :
    orderingSignature P
      (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩)) =
      if (a : F) ∈ P then 1 else -1 := by
  split_ifs with ha
  · exact orderingSignature_rankOne_of_mem P ha
  · exact orderingSignature_rankOne_of_neg_mem P ((P.mem_or_neg_mem (a : F)).resolve_left ha)

theorem orderingSignature_oneFoldPfisterClass (P : FieldOrdering F) (a : Fˣ)
    [Decidable ((a : F) ∈ P)] :
    orderingSignature P (TauCeti.oneFoldPfisterClass a) = if (a : F) ∈ P then 0 else 2 := by
  rw [TauCeti.oneFoldPfisterClass_eq, TauCeti.wittClass_rankOne_neg, map_add, map_one, map_neg,
    orderingSignature_rankOne]
  split_ifs <;> norm_num

theorem orderingSignature_surjective (P : FieldOrdering F) :
    Function.Surjective (orderingSignature P) := fun n ↦ ⟨n, map_intCast (orderingSignature P) n⟩

@[simp]
theorem orderingSignature_ofLinearOrder {K : Type u} [Field K] [o : LinearOrder K]
    [ho : IsStrictOrderedRing K] [Invertible (2 : K)] :
    orderingSignature (FieldOrdering.ofLinearOrder o ho) = TauCeti.WittRing.signature := by
  ext x; obtain ⟨q, rfl⟩ := TauCeti.wittClass_surjective x
  induction q using TauCeti.RegularFormClass.induction_on_rankOne with
  | zero => simp
  | add_rankOne c a ih =>
    rw [map_add, map_add, map_add, ih]; congr 1
    classical
    rw [orderingSignature_rankOne, TauCeti.WittRing.signature_wittClass,
      TauCeti.RegularFormClass.signature_mk_rankOne]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd
        (lt_of_le_of_ne ((FieldOrdering.mem_ofLinearOrder_iff o ho).mp h1) a.ne_zero.symm) h2
    · exact absurd ((FieldOrdering.mem_ofLinearOrder_iff o ho).mpr h2.le) h1
    · rfl

private theorem baseChange_rankOne {L : Type v} [Field L] [Algebra F L] [Invertible (2 : L)]
    (a : Fˣ) :
    TauCeti.WittRing.baseChange (L := L)
        (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩)) =
      TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid L)
        ⟨1, fun _ ↦ Units.map (algebraMap F L).toMonoidHom a⟩) := by
  rw [TauCeti.WittRing.baseChange_wittClass, TauCeti.RegularFormClass.baseChange_mk,
    TauCeti.RegularFormPresentation.baseChange_def]

theorem orderingSignature_baseChange {L : Type v} [Field L] [Algebra F L] [Invertible (2 : L)]
    (Q : FieldOrdering L) (x : TauCeti.WittRing F) :
    orderingSignature Q (TauCeti.WittRing.baseChange (L := L) x) =
      orderingSignature (FieldOrdering.comap (algebraMap F L) Q) x := by
  obtain ⟨q, rfl⟩ := TauCeti.wittClass_surjective x
  induction q using TauCeti.RegularFormClass.induction_on_rankOne with
  | zero => simp
  | add_rankOne c a ih =>
    rw [map_add, map_add, map_add, map_add, ih]; congr 1; rw [baseChange_rankOne (L := L) a]
    rcases (FieldOrdering.comap (algebraMap F L) Q).mem_or_neg_mem (a : F) with ha | hna
    · rw [orderingSignature_rankOne_of_mem _ ha,
        orderingSignature_rankOne_of_mem Q (by simpa using ha)]
    · rw [orderingSignature_rankOne_of_neg_mem _ hna,
        orderingSignature_rankOne_of_neg_mem Q (by simpa using hna)]

variable (F) in
/-- The *total signature homomorphism* $\mathrm{sgn} : W(F) \to \prod_{P \in X_F} \mathbb{Z}$. -/
noncomputable def totalSignature : TauCeti.WittRing F →+* (FieldOrdering F → ℤ) :=
  RingHom.pi orderingSignature

variable (F) in
theorem totalSignature_def : totalSignature F = RingHom.pi orderingSignature := by
  rw [totalSignature]

@[simp, grind =] theorem totalSignature_apply (x : TauCeti.WittRing F) (P : FieldOrdering F) :
    totalSignature F x P = orderingSignature P x := by rw [totalSignature]; rfl

theorem continuous_totalSignature_apply (x : TauCeti.WittRing F) :
    Continuous (totalSignature F x) := by
  classical
  obtain ⟨q, rfl⟩ := TauCeti.wittClass_surjective x
  induction q using TauCeti.RegularFormClass.induction_on_rankOne with
  | zero => rw [map_zero, map_zero]; exact continuous_const
  | add_rankOne c a ih =>
    rw [map_add, map_add]; refine ih.add ?_; rw [continuous_def]; intro U _
    have hval (P : FieldOrdering F) :
        totalSignature F
          (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩)) P =
          if (a : F) ∈ P then (1 : ℤ) else -1 := by
      rw [totalSignature_apply]; exact orderingSignature_rankOne P a
    have hpre :
        totalSignature F
          (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩)) ⁻¹' U =
          (if (1 : ℤ) ∈ U then harrisonSet (a : F) else ∅) ∪
            (if (-1 : ℤ) ∈ U then (harrisonSet (a : F))ᶜ else ∅) := by
      ext P; simp only [Set.mem_preimage, hval, Set.mem_union]
      split_ifs <;> simp [mem_harrisonSet_iff, *]
    rw [hpre]
    exact IsOpen.union (by split_ifs <;> simp [isOpen_harrisonSet])
      (by split_ifs <;> simp [(isClosed_harrisonSet (a : F)).isOpen_compl])

variable (F) in
/-- The *continuous total signature homomorphism*
$\mathrm{sgn} : W(F) \to+* C(X_F, \mathbb{Z})$. -/
noncomputable def totalSignatureContinuousHom :
    TauCeti.WittRing F →+* C(FieldOrdering F, ℤ) where
  toFun x := ⟨totalSignature F x, continuous_totalSignature_apply x⟩
  map_one' := by ext P; simp
  map_mul' x y := by ext P; simp
  map_zero' := by ext P; simp
  map_add' x y := by ext P; simp

@[simp, grind =] theorem totalSignatureContinuousHom_apply (x : TauCeti.WittRing F)
    (P : FieldOrdering F) : totalSignatureContinuousHom F x P = orderingSignature P x := by
  rw [totalSignatureContinuousHom]; rfl

theorem totalSignatureContinuousHom_coe (x : TauCeti.WittRing F) :
    (totalSignatureContinuousHom F x : FieldOrdering F → ℤ) = totalSignature F x := by
  ext P; rw [totalSignatureContinuousHom_apply, totalSignature_apply]

theorem totalSignatureContinuousHom_rankOne (a : Fˣ) (P : FieldOrdering F)
    [Decidable ((a : F) ∈ P)] :
    totalSignatureContinuousHom F
      (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩)) P =
      if (a : F) ∈ P then 1 else -1 := by
  rw [totalSignatureContinuousHom_apply]; exact orderingSignature_rankOne P a

theorem totalSignatureContinuousHom_oneFoldPfisterClass (a : Fˣ) (P : FieldOrdering F)
    [Decidable ((a : F) ∈ P)] :
    totalSignatureContinuousHom F (TauCeti.oneFoldPfisterClass a) P =
      if (a : F) ∈ P then 0 else 2 := by
  rw [totalSignatureContinuousHom_apply]; exact orderingSignature_oneFoldPfisterClass P a

theorem totalSignatureContinuousHom_baseChange {L : Type v} [Field L] [Algebra F L]
    [Invertible (2 : L)] (x : TauCeti.WittRing F) (Q : FieldOrdering L) :
    totalSignatureContinuousHom L (TauCeti.WittRing.baseChange (L := L) x) Q =
      totalSignatureContinuousHom F x (FieldOrdering.comap (algebraMap F L) Q) := by
  simp only [totalSignatureContinuousHom_apply]; exact orderingSignature_baseChange Q x

end TotalSignature

/-! ### 3. Pfister's Local-Global Principle (`ker(sgn) = W_t(F)` is `2`-Primary Torsion) -/

section PfisterLocalGlobal

variable {F : Type u} [Field F] [Invertible (2 : F)]

variable (F) in
/-- The *torsion ideal* $W_t(F)$ of `TauCeti.WittRing F`. -/
@[expose]
def wittTorsionIdeal : Ideal (TauCeti.WittRing F) where
  carrier := {x : TauCeti.WittRing F | ∃ n : ℕ, n ≠ 0 ∧ n • x = 0}
  zero_mem' := ⟨1, one_ne_zero, smul_zero 1⟩
  add_mem' := fun {x y} ⟨m, hm, hmx⟩ ⟨n, hn, hny⟩ ↦ ⟨m * n, mul_ne_zero hm hn, by
    have hx : (m * n) • x = 0 := by rw [mul_comm, mul_smul, hmx, smul_zero]
    have hy : (m * n) • y = 0 := by rw [mul_smul, hny, smul_zero]
    rw [smul_add, hx, hy, zero_add]⟩
  smul_mem' _ := fun ⟨n, hn, hnx⟩ ↦ ⟨n, hn, by
    rw [smul_eq_mul, nsmul_eq_mul, mul_left_comm, ← nsmul_eq_mul, hnx, mul_zero]⟩

variable (F) in
theorem wittTorsionIdeal_def :
    (wittTorsionIdeal F : Set (TauCeti.WittRing F)) =
      {x : TauCeti.WittRing F | ∃ n : ℕ, n ≠ 0 ∧ n • x = 0} := rfl

@[grind =] theorem mem_wittTorsionIdeal_iff {x : TauCeti.WittRing F} :
    x ∈ wittTorsionIdeal F ↔ ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := Iff.rfl

variable (F) in
/-- The *$2$-primary torsion ideal* $W_{2^\infty}(F)$ of `TauCeti.WittRing F`. -/
@[expose]
def wittTwoPrimaryTorsionIdeal : Ideal (TauCeti.WittRing F) where
  carrier := {x : TauCeti.WittRing F | ∃ k : ℕ, (2 ^ k : ℕ) • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := fun {x y} ⟨j, hjx⟩ ⟨k, hky⟩ ↦ ⟨j + k, by
    have hx : (2 ^ (j + k) : ℕ) • x = 0 := by rw [pow_add, mul_comm, mul_smul, hjx, smul_zero]
    have hy : (2 ^ (j + k) : ℕ) • y = 0 := by rw [pow_add, mul_smul, hky, smul_zero]
    rw [smul_add, hx, hy, zero_add]⟩
  smul_mem' _ := fun ⟨k, hkx⟩ ↦ ⟨k, by
    rw [smul_eq_mul, nsmul_eq_mul, mul_left_comm, ← nsmul_eq_mul, hkx, mul_zero]⟩

variable (F) in
theorem wittTwoPrimaryTorsionIdeal_def :
    (wittTwoPrimaryTorsionIdeal F : Set (TauCeti.WittRing F)) =
      {x : TauCeti.WittRing F | ∃ k : ℕ, (2 ^ k : ℕ) • x = 0} := rfl

@[grind =] theorem mem_wittTwoPrimaryTorsionIdeal_iff {x : TauCeti.WittRing F} :
    x ∈ wittTwoPrimaryTorsionIdeal F ↔ ∃ k : ℕ, (2 ^ k : ℕ) • x = 0 := Iff.rfl

theorem wittTwoPrimaryTorsionIdeal_le_wittTorsionIdeal :
    wittTwoPrimaryTorsionIdeal F ≤ wittTorsionIdeal F := fun _ ⟨k, hk⟩ ↦
  ⟨2 ^ k, pow_ne_zero k (by decide), hk⟩

theorem wittTorsionIdeal_le_ker_totalSignatureContinuousHom :
    wittTorsionIdeal F ≤ RingHom.ker (totalSignatureContinuousHom F) := by
  rintro x ⟨n, hn, hnx⟩; rw [RingHom.mem_ker]; ext P
  simp only [totalSignatureContinuousHom_apply, ContinuousMap.coe_zero, Pi.zero_apply]
  have hz : (n : ℤ) * orderingSignature P x = 0 := by
    rw [← nsmul_eq_mul, ← map_nsmul, hnx, map_zero]
  exact (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hn)

private theorem quotient_mk_rankOne_eq_one_or_neg_one
    (𝔭 : Ideal (TauCeti.WittRing F)) [𝔭.IsPrime] (a : Fˣ) :
    Ideal.Quotient.mk 𝔭
        (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩)) = 1 ∨
      Ideal.Quotient.mk 𝔭
        (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩)) = -1 :=
  sq_eq_one_iff.mp (by rw [← map_pow, TauCeti.WittRing.wittClass_rankOne_sq, map_one])

omit [Invertible (2 : F)] in
private theorem binary_add_represented {a b : Fˣ} (hab : (a : F) + (b : F) ≠ 0) :
    Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩ +
        Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ b⟩ =
      Quotient.mk (TauCeti.regularFormSetoid F)
          ⟨1, fun _ ↦ Units.mk0 ((a : F) + (b : F)) hab⟩ +
        Quotient.mk (TauCeti.regularFormSetoid F)
          ⟨1, fun _ ↦ a * b * Units.mk0 ((a : F) + (b : F)) hab⟩ := by
  set s : Fˣ := Units.mk0 ((a : F) + (b : F)) hab
  rw [TauCeti.RegularFormClass.mk_rankOne_add_mk_rankOne_eq_two,
    TauCeti.RegularFormClass.mk_rankOne_add_mk_rankOne_eq_two,
    TauCeti.RegularFormClass.mk_eq_mk_iff, TauCeti.presentedForm_two, TauCeti.presentedForm_two]
  refine TauCeti.equivalent_binaryNormalForm_of_mem_unitValueSet ?_
  rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff, Set.mem_range]
  exact ⟨![1, 1], by simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, s]⟩

private noncomputable def orderingOfPrimeIdeal (𝔭 : Ideal (TauCeti.WittRing F)) [𝔭.IsPrime]
    (h2 : (2 : TauCeti.WittRing F) ∉ 𝔭) : FieldOrdering F where
  toSubsemiring :=
    { carrier := {a : F | a = 0 ∨ ∃ u : Fˣ, (u : F) = a ∧
        TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ u⟩) - 1 ∈ 𝔭}
      zero_mem' := .inl rfl
      one_mem' := .inr ⟨1, rfl, by
        rw [TauCeti.RegularFormClass.mk_rankOne_eq_one_of_isSquare IsSquare.one, map_one, sub_self]
        exact 𝔭.zero_mem⟩
      mul_mem' := by
        rintro a b (rfl | ⟨u, rfl, hu⟩) (rfl | ⟨v, rfl, hv⟩)
        · exact .inl (zero_mul _)
        · exact .inl (zero_mul _)
        · exact .inl (mul_zero _)
        · refine .inr ⟨u * v, rfl, ?_⟩
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero] at hu hv ⊢
          rw [← TauCeti.RegularFormClass.mk_rankOne_mul_mk_rankOne, map_mul, map_mul, hu, hv,
            mul_one]
      add_mem' := by
        rintro a b (rfl | ⟨u, rfl, hu⟩) (rfl | ⟨v, rfl, hv⟩)
        · exact .inl (add_zero _)
        · exact .inr ⟨v, (zero_add _).symm, hv⟩
        · exact .inr ⟨u, (add_zero _).symm, hu⟩
        · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero] at hu hv
          have huv_ne : (u : F) + (v : F) ≠ 0 := fun h0 ↦ by
            have hvu : v = -u := Units.ext (eq_neg_of_add_eq_zero_right h0)
            rw [hvu, TauCeti.wittClass_rankOne_neg, map_neg, hu] at hv
            exact h2 (Ideal.Quotient.eq_zero_iff_mem.mp (by
              rw [show (2 : TauCeti.WittRing F) = 1 - -1 by ring, map_sub, map_neg, map_one, hv,
                sub_self]))
          set s : Fˣ := Units.mk0 ((u : F) + (v : F)) huv_ne
          refine .inr ⟨s, rfl, ?_⟩
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
          have hbin := congrArg (fun c ↦ Ideal.Quotient.mk 𝔭 (TauCeti.wittClass c))
            (binary_add_represented huv_ne)
          change _ = Ideal.Quotient.mk 𝔭
            (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ s⟩ +
              Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ u * v * s⟩)) at hbin
          rw [← TauCeti.RegularFormClass.mk_rankOne_mul_mk_rankOne (u * v) s,
            ← TauCeti.RegularFormClass.mk_rankOne_mul_mk_rankOne u v] at hbin
          simp only [map_add, map_mul, hu, hv, one_mul] at hbin
          have htwo_ne : (2 : TauCeti.WittRing F ⧸ 𝔭) ≠ 0 := fun h20 ↦
            h2 (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_ofNat]; exact h20))
          have h2s : (2 : TauCeti.WittRing F ⧸ 𝔭) * (Ideal.Quotient.mk 𝔭
              (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ s⟩)) -
              1) = 0 := by linear_combination -hbin
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2s).resolve_left htwo_ne) }
  isOrdering := by
    refine Subsemiring.IsPreordering.isOrdering_of_isSpanning
      { mem_of_isSquare := ?_, neg_one_notMem := ?_ } (Subsemiring.isSpanning_def.mpr fun a ↦ ?_)
    · rintro a ⟨r, rfl⟩; by_cases hr0 : r = 0
      · subst hr0; exact .inl (mul_zero 0)
      · refine .inr ⟨Units.mk0 r hr0 ^ 2, by simp [sq], ?_⟩
        rw [TauCeti.RegularFormClass.mk_rankOne_eq_one_of_isSquare (IsSquare.sq _), map_one,
          sub_self]
        exact 𝔭.zero_mem
    · rintro (h0 | ⟨u, hu_val, hu_mem⟩)
      · exact one_ne_zero (neg_eq_zero.mp h0)
      · have hu_eq : u = -1 := Units.ext hu_val
        rw [hu_eq, TauCeti.wittClass_rankOne_neg,
          TauCeti.RegularFormClass.mk_rankOne_eq_one_of_isSquare IsSquare.one, map_one,
          show (-1 : TauCeti.WittRing F) - 1 = -2 by ring, Ideal.neg_mem_iff] at hu_mem
        exact h2 hu_mem
    · by_cases ha0 : a = 0
      · exact .inl (.inl ha0)
      · let ua : Fˣ := Units.mk0 a ha0
        rcases quotient_mk_rankOne_eq_one_or_neg_one 𝔭 ua with h1 | hn1
        · exact .inl (.inr ⟨ua, rfl, by
            rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]⟩)
        · exact .inr (.inr ⟨-ua, by simp [ua], by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero,
              TauCeti.wittClass_rankOne_neg, map_neg, hn1, neg_neg]⟩)

private theorem unit_mem_orderingOfPrimeIdeal_iff {𝔭 : Ideal (TauCeti.WittRing F)} [𝔭.IsPrime]
    {h2 : (2 : TauCeti.WittRing F) ∉ 𝔭} {u : Fˣ} :
    (u : F) ∈ orderingOfPrimeIdeal 𝔭 h2 ↔
      TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ u⟩) - 1 ∈ 𝔭 :=
  ⟨fun h ↦ (h.resolve_left u.ne_zero).elim fun _ ⟨hvu, hv⟩ ↦ Units.ext hvu ▸ hv,
    fun h ↦ .inr ⟨u, rfl, h⟩⟩

private theorem mem_prime_of_orderingSignature_orderingOfPrimeIdeal_eq_zero
    (𝔭 : Ideal (TauCeti.WittRing F)) [𝔭.IsPrime] (h2 : (2 : TauCeti.WittRing F) ∉ 𝔭)
    {y : TauCeti.WittRing F} (hy : orderingSignature (orderingOfPrimeIdeal 𝔭 h2) y = 0) :
    y ∈ 𝔭 := by
  set P := orderingOfPrimeIdeal 𝔭 h2
  have hdiff (z : TauCeti.WittRing F) : z - (orderingSignature P z : TauCeti.WittRing F) ∈ 𝔭 := by
    obtain ⟨q, rfl⟩ := TauCeti.wittClass_surjective z
    induction q using TauCeti.RegularFormClass.induction_on_rankOne with
    | zero => simp
    | add_rankOne c a ih =>
      rw [map_add, map_add, Int.cast_add]
      have ha_mem :
          TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩) -
            (orderingSignature P
              (TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩)) :
              TauCeti.WittRing F) ∈ 𝔭 := by
        rcases P.mem_or_neg_mem (a : F) with ha | hna
        · rw [orderingSignature_rankOne_of_mem P ha, Int.cast_one]
          exact unit_mem_orderingOfPrimeIdeal_iff.mp ha
        · rw [orderingSignature_rankOne_of_neg_mem P hna, Int.cast_neg, Int.cast_one,
            sub_neg_eq_add]
          have hu := unit_mem_orderingOfPrimeIdeal_iff.mp (show ((-a : Fˣ) : F) ∈ P by simpa)
          rw [TauCeti.wittClass_rankOne_neg] at hu
          exact 𝔭.neg_mem_iff.mp (by convert hu using 1; ring)
      convert 𝔭.add_mem ih ha_mem using 1; ring
  simpa [hy] using hdiff y

private theorem zmod2_orderingSignature_eq_dimMod2 (P : FieldOrdering F) (y : TauCeti.WittRing F) :
    (orderingSignature P y : ZMod 2) = TauCeti.WittRing.dimMod2 y := by
  obtain ⟨q, rfl⟩ := TauCeti.wittClass_surjective y
  induction q using TauCeti.RegularFormClass.induction_on_rankOne with
  | zero => simp
  | add_rankOne c a ih =>
    rw [map_add, map_add, Int.cast_add, map_add, ih]; congr 1
    rw [TauCeti.WittRing.dimMod2_wittClass, TauCeti.RegularFormClass.rank_mk]; dsimp only
    classical
    rw [orderingSignature_rankOne]; split_ifs <;> decide

private theorem fundamentalIdeal_le_prime_of_two_mem (𝔭 : Ideal (TauCeti.WittRing F)) [𝔭.IsPrime]
    (h2 : (2 : TauCeti.WittRing F) ∈ 𝔭) : TauCeti.fundamentalIdeal F ≤ 𝔭 := by
  rw [TauCeti.fundamentalIdeal_eq_span_oneFoldPfisterClass, Ideal.span_le]
  rintro _ ⟨a, rfl⟩
  have heq : TauCeti.oneFoldPfisterClass a ^ 2 = 2 * TauCeti.oneFoldPfisterClass a := by
    rw [TauCeti.oneFoldPfisterClass_eq, TauCeti.wittClass_rankOne_neg]
    linear_combination TauCeti.WittRing.wittClass_rankOne_sq a
  exact ‹𝔭.IsPrime›.mem_of_pow_mem 2 (heq ▸ 𝔭.mul_mem_right _ h2)

/-- Over a formally real field `F`, `ker (totalSignatureContinuousHom F) = nilradical (W(F))`. -/
theorem ker_totalSignatureContinuousHom_eq_nilradical_of_isFormallyReal [IsFormallyReal F] :
    RingHom.ker (totalSignatureContinuousHom F) = nilradical (TauCeti.WittRing F) := by
  refine le_antisymm ?_ ?_
  · intro y hy; rw [RingHom.mem_ker] at hy
    rw [mem_nilradical, nilpotent_iff_mem_prime]; intro 𝔭 h𝔭; have : 𝔭.IsPrime := h𝔭
    by_cases h2 : (2 : TauCeti.WittRing F) ∈ 𝔭
    · obtain ⟨P₀⟩ := (FieldOrdering.nonempty_iff_isFormallyReal F).mpr ‹_›
      have hsig0 : orderingSignature P₀ y = 0 := DFunLike.congr_fun hy P₀
      have hdim : TauCeti.WittRing.dimMod2 y = 0 := by
        rw [← zmod2_orderingSignature_eq_dimMod2 P₀ y, hsig0, Int.cast_zero]
      exact fundamentalIdeal_le_prime_of_two_mem 𝔭 h2 (TauCeti.mem_fundamentalIdeal_iff.mpr hdim)
    · exact mem_prime_of_orderingSignature_orderingOfPrimeIdeal_eq_zero 𝔭 h2
        (DFunLike.congr_fun hy (orderingOfPrimeIdeal 𝔭 h2))
  · intro y hy; obtain ⟨m, hm⟩ := mem_nilradical.mp hy; rw [RingHom.mem_ker]; ext P
    simp only [totalSignatureContinuousHom_apply, ContinuousMap.coe_zero, Pi.zero_apply]
    exact isNilpotent_iff_eq_zero.mp ⟨m, by rw [← map_pow, hm, map_zero]⟩

private theorem wittClass_mk_eq_sum_rankOne {n : ℕ} (w : Fin n → Fˣ) :
    TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨n, w⟩) =
      ∑ i : Fin n, TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1,
        fun _ ↦ w i⟩) := by
  induction n with
  | zero =>
    obtain rfl : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
    rw [← TauCeti.RegularFormClass.zero_def, map_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [TauCeti.RegularFormClass.mk_succ_eq_mk_rankOne_add, map_add, ih, Fin.sum_univ_succ]

private theorem ker_totalSignatureContinuousHom_le_twoPow_of_isFormallyReal [IsFormallyReal F] :
    RingHom.ker (totalSignatureContinuousHom F) ≤ wittTwoPrimaryTorsionIdeal F := by
  classical
  intro x hx; obtain ⟨q, rfl⟩ := TauCeti.wittClass_surjective x
  obtain ⟨⟨r, w⟩, hq⟩ := Quotient.exists_rep q; rw [← hq, wittClass_mk_eq_sum_rankOne] at hx ⊢
  set u : Fin r → TauCeti.WittRing F := fun i ↦
    TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ w i⟩)
  have hu_sq (i : Fin r) : u i ^ 2 = 1 := TauCeti.WittRing.wittClass_rankOne_sq (w i)
  let E : Finset (Fin r) → TauCeti.WittRing F := fun S ↦
    ∏ i : Fin r, (if i ∈ S then (1 + u i) else (1 - u i))
  let c : Finset (Fin r) → ℤ := fun S ↦ ∑ i : Fin r, (if i ∈ S then (1 : ℤ) else -1)
  have hsum_E : ∑ S : Finset (Fin r), E S = ((2 ^ r : ℕ) : TauCeti.WittRing F) := by
    have hprod := Finset.prod_add (fun i ↦ 1 + u i) (fun i ↦ 1 - u i) (Finset.univ : Finset (Fin r))
    have hlhs : ∏ i : Fin r, ((1 + u i) + (1 - u i)) = ((2 ^ r : ℕ) : TauCeti.WittRing F) := by
      have htwo (i : Fin r) : (1 + u i) + (1 - u i) = (2 : TauCeti.WittRing F) := by ring
      simp [htwo]
    calc ∑ S : Finset (Fin r), E S
        = ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
            (∏ i ∈ S, (1 + u i)) * (∏ i ∈ Finset.univ \ S, (1 - u i)) := by
          rw [Finset.powerset_univ]; refine Finset.sum_congr rfl fun S _ ↦ ?_; dsimp [E]
          rw [← Finset.prod_inter_mul_prod_sdiff Finset.univ S, Finset.univ_inter]; congr 1
          · exact Finset.prod_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
          · exact Finset.prod_congr rfl fun i hi ↦ by
              simp only [(Finset.mem_sdiff.mp hi).2, ↓reduceIte]
      _ = ∏ i : Fin r, ((1 + u i) + (1 - u i)) := hprod.symm
      _ = ((2 ^ r : ℕ) : TauCeti.WittRing F) := hlhs
  have hmul_E (S : Finset (Fin r)) : (∑ i : Fin r, u i) * E S = c S • E S := by
    have hu_mul (i : Fin r) : u i * E S = (if i ∈ S then (1 : ℤ) else -1) • E S := by
      dsimp [E]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if j ∈ S then 1 + u j else 1 - u j)
        (Finset.mem_univ i), ← mul_assoc]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, one_zsmul]; congr 1; linear_combination hu_sq i
      · simp only [hi, ↓reduceIte, neg_one_zsmul, ← neg_mul]; congr 1; linear_combination -hu_sq i
    rw [Finset.sum_mul]; simp_rw [hu_mul, ← Finset.sum_smul]; rfl
  have hE_sq (S : Finset (Fin r)) : E S * E S = (2 ^ r : ℕ) • E S := by
    dsimp [E]; rw [← Finset.prod_mul_distrib]
    have hterm (i : Fin r) :
        (if i ∈ S then 1 + u i else 1 - u i) * (if i ∈ S then 1 + u i else 1 - u i) =
          (2 : TauCeti.WittRing F) * (if i ∈ S then 1 + u i else 1 - u i) := by
      split_ifs <;> linear_combination hu_sq i
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hE_pow (S : Finset (Fin r)) (m : ℕ) : E S ^ (m + 1) = (2 ^ (r * m) : ℕ) • E S := by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, ihm, nsmul_eq_mul, mul_assoc, ← nsmul_eq_mul, hE_sq,
        ← mul_nsmul, Nat.mul_succ, pow_add, mul_comm (2 ^ r)]
  have hterm_torsion (S : Finset (Fin r)) :
      ∃ k : ℕ, (2 ^ k : ℕ) • ((∑ i : Fin r, u i) * E S) = 0 := by
    by_cases hc : c S = 0
    · exact ⟨0, by rw [hmul_E S, hc, zero_zsmul, smul_zero]⟩
    · have hcE_ker : c S • E S ∈ RingHom.ker (totalSignatureContinuousHom F) := by
        rw [← hmul_E S]; exact (RingHom.ker (totalSignatureContinuousHom F)).mul_mem_right _ hx
      have hE_ker : E S ∈ RingHom.ker (totalSignatureContinuousHom F) := by
        rw [RingHom.mem_ker] at hcE_ker ⊢; ext P
        have hP := DFunLike.congr_fun hcE_ker P
        simp only [ContinuousMap.coe_zero, Pi.zero_apply, map_zsmul,
          totalSignatureContinuousHom_apply] at hP ⊢
        exact (mul_eq_zero.mp hP).resolve_left hc
      rw [ker_totalSignatureContinuousHom_eq_nilradical_of_isFormallyReal, mem_nilradical] at hE_ker
      obtain ⟨m, hm⟩ := hE_ker
      have hm1 : E S ^ (m + 1) = 0 := by rw [pow_succ, hm, zero_mul]
      rw [hE_pow S m] at hm1
      exact ⟨r * m, by
        rw [hmul_E S, nsmul_eq_mul, zsmul_eq_mul, mul_left_comm, ← nsmul_eq_mul, hm1, mul_zero]⟩
  choose k hk using hterm_torsion; let K : ℕ := Finset.univ.sup k
  refine mem_wittTwoPrimaryTorsionIdeal_iff.mpr ⟨K + r, ?_⟩
  have hK_term (S : Finset (Fin r)) : (2 ^ K : ℕ) • ((∑ i : Fin r, u i) * E S) = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) (Finset.mem_univ S))
    rw [show K = k S + d from hd, add_comm, pow_add, mul_smul, hk S, smul_zero]
  calc (2 ^ (K + r) : ℕ) • (∑ i : Fin r, u i)
      = (2 ^ K : ℕ) • ((∑ i : Fin r, u i) * ((2 ^ r : ℕ) : TauCeti.WittRing F)) := by
        rw [pow_add, mul_smul]; congr 1; rw [nsmul_eq_mul, mul_comm]
    _ = ∑ S : Finset (Fin r), (2 ^ K : ℕ) • ((∑ i : Fin r, u i) * E S) := by
        rw [← hsum_E, Finset.mul_sum, Finset.smul_sum]
    _ = 0 := Finset.sum_eq_zero fun S _ ↦ hK_term S

theorem ker_totalSignatureContinuousHom_eq_wittTorsionIdeal :
    RingHom.ker (totalSignatureContinuousHom F) = wittTorsionIdeal F := by
  refine le_antisymm ?_ wittTorsionIdeal_le_ker_totalSignatureContinuousHom
  by_cases hreal : IsFormallyReal F
  · exact ker_totalSignatureContinuousHom_le_twoPow_of_isFormallyReal.trans
      wittTwoPrimaryTorsionIdeal_le_wittTorsionIdeal
  · intro x _; rcases Field.stufe_eq_top_or_exists_two_pow F with htop | ⟨k, hk⟩
    · exact absurd (Field.stufe_eq_top_iff_isFormallyReal.mp htop) hreal
    · exact mem_wittTorsionIdeal_iff.mpr ⟨2 ^ (k + 1), pow_ne_zero (k + 1) (by decide),
        TauCeti.WittRing.two_pow_succ_nsmul_eq_zero_of_stufe_eq hk x⟩

theorem wittTorsionIdeal_eq_wittTwoPrimaryTorsionIdeal :
    wittTorsionIdeal F = wittTwoPrimaryTorsionIdeal F := by
  refine le_antisymm ?_ wittTwoPrimaryTorsionIdeal_le_wittTorsionIdeal
  by_cases hreal : IsFormallyReal F
  · exact wittTorsionIdeal_le_ker_totalSignatureContinuousHom.trans
      ker_totalSignatureContinuousHom_le_twoPow_of_isFormallyReal
  · intro x _; rcases Field.stufe_eq_top_or_exists_two_pow F with htop | ⟨k, hk⟩
    · exact absurd (Field.stufe_eq_top_iff_isFormallyReal.mp htop) hreal
    · exact mem_wittTwoPrimaryTorsionIdeal_iff.mpr
        ⟨k + 1, TauCeti.WittRing.two_pow_succ_nsmul_eq_zero_of_stufe_eq hk x⟩

variable (F) in
/-- **Pfister's local-global principle**: for every field `F` with `Invertible (2 : F)`,
$\ker(\mathrm{sgn}) = W_t(F) = W_{2^\infty}(F)$, and pointwise `totalSignatureContinuousHom F x = 0`
iff `x` is torsion iff `x` is `2`-power torsion. -/
theorem totalSignatureHom_pfisterTorsionKernel_twoPow :
    RingHom.ker (totalSignatureContinuousHom F) = wittTorsionIdeal F ∧
      wittTorsionIdeal F = wittTwoPrimaryTorsionIdeal F ∧
      ∀ x : TauCeti.WittRing F,
        (totalSignatureContinuousHom F x = 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ n • x = 0) ∧
          ((∃ n : ℕ, n ≠ 0 ∧ n • x = 0) ↔ ∃ k : ℕ, (2 ^ k : ℕ) • x = 0) := by
  refine ⟨ker_totalSignatureContinuousHom_eq_wittTorsionIdeal,
    wittTorsionIdeal_eq_wittTwoPrimaryTorsionIdeal, fun x ↦ ⟨?_, ?_⟩⟩
  · simpa [RingHom.mem_ker, mem_wittTorsionIdeal_iff] using
      show x ∈ RingHom.ker (totalSignatureContinuousHom F) ↔ x ∈ wittTorsionIdeal F by
        rw [ker_totalSignatureContinuousHom_eq_wittTorsionIdeal]
  · simpa [mem_wittTorsionIdeal_iff, mem_wittTwoPrimaryTorsionIdeal_iff] using
      show x ∈ wittTorsionIdeal F ↔ x ∈ wittTwoPrimaryTorsionIdeal F by
        rw [wittTorsionIdeal_eq_wittTwoPrimaryTorsionIdeal]

theorem mem_wittTorsionIdeal_iff_isNilpotent_of_isFormallyReal [IsFormallyReal F]
    {x : TauCeti.WittRing F} : x ∈ wittTorsionIdeal F ↔ IsNilpotent x := by
  rw [← ker_totalSignatureContinuousHom_eq_wittTorsionIdeal,
    ker_totalSignatureContinuousHom_eq_nilradical_of_isFormallyReal, mem_nilradical]

end PfisterLocalGlobal

/-! ### 4. Pythagorean Fields and Torsion-Free Witt Rings -/

section PythagoreanTorsionFree

variable {F : Type u} [Field F] [Invertible (2 : F)]

private theorem isSquare_of_wittClass_rankOne_eq {a b : Fˣ}
    (h : TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩) =
      TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ b⟩)) :
    IsSquare ((a : F)⁻¹ * (b : F)) := by
  have ha : TauCeti.RegularFormClass.Anisotropic
      (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ a⟩) :=
    TauCeti.RegularFormClass.anisotropic_of_rank_le_one (by rw [TauCeti.RegularFormClass.rank_mk])
  have hb : TauCeti.RegularFormClass.Anisotropic
      (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ b⟩) :=
    TauCeti.RegularFormClass.anisotropic_of_rank_le_one (by rw [TauCeti.RegularFormClass.rank_mk])
  obtain ⟨e⟩ := TauCeti.RegularFormClass.mk_eq_mk_iff.mp
    (TauCeti.eq_of_anisotropic_of_anisotropic_of_wittClass_eq ha hb h)
  have hval := e.map_app (fun _ ↦ (1 : F))
  rw [TauCeti.presentedForm_apply, TauCeti.presentedForm_apply,
    Fin.sum_univ_one, Fin.sum_univ_one] at hval
  set c : F := e (fun _ ↦ 1) 0
  have hc : c ≠ 0 := fun hc0 ↦ by
    rw [hc0, mul_zero, mul_zero] at hval; exact a.ne_zero (by simpa using hval.symm)
  refine ⟨c⁻¹, ?_⟩
  have hba : (b : F) * (c * c) = (a : F) := by simpa [c] using hval
  rw [← hba]; field_simp [b.ne_zero, hc]

private theorem eq_zero_of_two_nsmul_eq_zero [IsFormallyReal F] [IsPythagorean F]
    {z : TauCeti.WittRing F} (hz : (2 : ℕ) • z = 0) : z = 0 := by
  obtain ⟨q₀, rfl⟩ := TauCeti.wittClass_surjective z
  let q := TauCeti.RegularFormClass.anisotropicPart q₀
  have hq_aniso : q.Anisotropic := TauCeti.RegularFormClass.anisotropic_anisotropicPart q₀
  have hwq : TauCeti.wittClass q = TauCeti.wittClass q₀ := TauCeti.wittClass_anisotropicPart q₀
  rw [← hwq] at hz ⊢; by_contra hnz
  have hq0 : q ≠ 0 := fun h0 ↦ hnz (by rw [h0, map_zero])
  have h2q_zero : TauCeti.wittClass (q + q) = 0 := by rw [map_add, ← two_nsmul, hz]
  have h2q_not_aniso : ¬ (q + q).Anisotropic := fun h2a ↦ by
    have hqq : q + q = 0 := TauCeti.eq_of_anisotropic_of_anisotropic_of_wittClass_eq h2a
      TauCeti.RegularFormClass.anisotropic_zero (by simpa using h2q_zero)
    have hr : q.rank + q.rank = 0 := by
      rw [← TauCeti.RegularFormClass.rank_add, hqq, TauCeti.RegularFormClass.rank_zero]
    exact hq0 (TauCeti.RegularFormClass.rank_eq_zero_iff.mp (by omega))
  obtain ⟨p, hp⟩ := Quotient.exists_rep q
  have hp_aniso : (TauCeti.presentedForm p).Anisotropic :=
    (TauCeti.RegularFormClass.anisotropic_mk p).mp (hp ▸ hq_aniso)
  have hpp_not_aniso : ¬ (TauCeti.presentedForm (p.append p)).Anisotropic := by
    rw [← TauCeti.RegularFormClass.anisotropic_mk, ← TauCeti.RegularFormClass.mk_add_mk, hp]
    exact h2q_not_aniso
  simp only [QuadraticMap.Anisotropic, not_forall] at hpp_not_aniso
  obtain ⟨u, hu0, hune⟩ := hpp_not_aniso
  let iso := TauCeti.presentedFormAppendIsometryEquiv p p; let vw := iso u
  have hvw_ne : vw ≠ 0 := fun h0 ↦ hune (iso.injective (by simpa [vw] using h0))
  have hvw0 : (TauCeti.presentedForm p).prod (TauCeti.presentedForm p) vw = 0 := by
    change ((TauCeti.presentedForm p).prod (TauCeti.presentedForm p)) (iso u) = 0
    rw [iso.map_app, hu0]
  rw [QuadraticMap.prod_apply, TauCeti.presentedForm_apply, TauCeti.presentedForm_apply,
    ← Finset.sum_add_distrib] at hvw0
  have hsum_sq (i : Fin p.1) : ∃ t : F, vw.1 i * vw.1 i + vw.2 i * vw.2 i = t * t := by
    obtain ⟨t, ht⟩ := IsPythagorean.add_sq_isSquare (vw.1 i) (vw.2 i)
    exact ⟨t, by simpa [pow_two] using ht⟩
  choose t ht using hsum_sq
  have hpt : TauCeti.presentedForm p t = 0 := by
    rw [TauCeti.presentedForm_apply]
    calc ∑ i : Fin p.1, (p.2 i : F) * (t i * t i)
        = ∑ i : Fin p.1, ((p.2 i : F) * (vw.1 i * vw.1 i) + (p.2 i : F) * (vw.2 i * vw.2 i)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← ht i, mul_add]
      _ = 0 := hvw0
  have ht0 : t = 0 := hp_aniso t hpt
  have hvw_eq0 : vw = 0 := by
    ext i <;>
    · have hsq0 : vw.1 i * vw.1 i + vw.2 i * vw.2 i = 0 := by rw [ht i, ht0]; simp
      first
      | exact mul_self_eq_zero.mp (IsFormallyReal.eq_zero_of_add_right
          (IsSumSq.mul_self _) (IsSumSq.mul_self _) hsq0)
      | exact mul_self_eq_zero.mp (IsFormallyReal.eq_zero_of_add_left
          (IsSumSq.mul_self _) (IsSumSq.mul_self _) hsq0)
  exact hvw_ne hvw_eq0

variable (F) in
/-- **Pfister–Schmid characterization of formally real Pythagorean fields**: a field `F` with
`Invertible (2 : F)` is formally real and Pythagorean iff `TauCeti.WittRing F` is torsion-free. -/
theorem pythagoreanField_wittRing_torsionFree_iff :
    (IsFormallyReal F ∧ IsPythagorean F) ↔
      ∀ x : TauCeti.WittRing F, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0 := by
  refine ⟨fun ⟨hreal, hpyth⟩ x n hn hnx ↦ ?_, fun htf ↦ ?_⟩
  · obtain ⟨k, hk⟩ := ((totalSignatureHom_pfisterTorsionKernel_twoPow F).2.2 x).2.mp ⟨n, hn, hnx⟩
    clear n hn hnx
    induction k generalizing x with
    | zero => simpa using hk
    | succ k ih =>
      have h2x : (2 : ℕ) • ((2 ^ k : ℕ) • x) = 0 := by rwa [← mul_smul, ← pow_succ']
      exact ih x (eq_zero_of_two_nsmul_eq_zero h2x)
  · have hreal : IsFormallyReal F := by
      by_contra hnot; rcases Field.stufe_eq_top_or_exists_two_pow F with htop | ⟨k, hk⟩
      · exact hnot (Field.stufe_eq_top_iff_isFormallyReal.mp htop)
      · have h1 :=
          TauCeti.WittRing.two_pow_succ_nsmul_eq_zero_of_stufe_eq hk (1 : TauCeti.WittRing F)
        have hd := congrArg TauCeti.WittRing.dimMod2
          (htf 1 (2 ^ (k + 1)) (pow_ne_zero (k + 1) (by decide)) h1)
        rw [map_one, map_zero] at hd; exact absurd hd (by decide)
    refine ⟨hreal, Field.isPythagorean_iff_forall_one_add_sq_isSquare.mpr fun a ↦ ?_⟩
    have hne : (1 : F) + a ^ 2 ≠ 0 := fun h0 ↦ one_ne_zero (mul_self_eq_zero.mp
      (IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self 1) (IsSumSq.mul_self a)
        (by simpa [pow_two] using h0)))
    let u : Fˣ := Units.mk0 (1 + a ^ 2) hne
    have hker : totalSignatureContinuousHom F (TauCeti.oneFoldPfisterClass u) = 0 := by
      ext P
      classical
      rw [totalSignatureContinuousHom_oneFoldPfisterClass]
      have huP : (u : F) ∈ P := by simpa [u, pow_two] using add_mem (one_mem P) (P.sq_mem a)
      simp [huP]
    obtain ⟨n, hn, hnu⟩ :=
      ((totalSignatureHom_pfisterTorsionKernel_twoPow F).2.2 (TauCeti.oneFoldPfisterClass u)).1.mp
        hker
    have hp0 : TauCeti.oneFoldPfisterClass u = 0 := htf _ n hn hnu
    have h1u :
        TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ (1 : Fˣ)⟩) =
          TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid F) ⟨1, fun _ ↦ u⟩) := by
      rw [TauCeti.RegularFormClass.mk_rankOne_eq_one_of_isSquare IsSquare.one, map_one]
      rw [TauCeti.oneFoldPfisterClass_eq, TauCeti.wittClass_rankOne_neg] at hp0
      linear_combination hp0
    simpa [u] using isSquare_of_wittClass_rankOne_eq h1u

variable (F) in
theorem pythagoreanField_iff_injective_totalSignatureContinuousHom :
    (IsFormallyReal F ∧ IsPythagorean F) ↔ Function.Injective (totalSignatureContinuousHom F) := by
  rw [pythagoreanField_wittRing_torsionFree_iff, RingHom.injective_iff_ker_eq_bot,
    (totalSignatureHom_pfisterTorsionKernel_twoPow F).1, eq_bot_iff]
  refine ⟨fun htf x hx ↦ Ideal.mem_bot.mpr ?_,
    fun hle x n hn hnx ↦ Ideal.mem_bot.mp (hle ⟨n, hn, hnx⟩)⟩
  obtain ⟨n, hn, hnx⟩ := mem_wittTorsionIdeal_iff.mp hx; exact htf x n hn hnx

variable (F) in
theorem pythagoreanField_iff_moduleIsTorsionFree_wittRing :
    (IsFormallyReal F ∧ IsPythagorean F) ↔ Module.IsTorsionFree ℤ (TauCeti.WittRing F) := by
  rw [pythagoreanField_wittRing_torsionFree_iff]
  refine ⟨fun htf ↦ ⟨fun r hr x y hxy ↦ ?_⟩, fun htf x n hn hnx ↦ ?_⟩
  · dsimp only at hxy; have hdiff : r • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
    have hnat : r.natAbs • (x - y) = 0 := by
      rcases Int.natAbs_eq r with hpos | hneg
      · rwa [← natCast_zsmul, ← hpos]
      · have hneg' : -(r.natAbs : ℤ) • (x - y) = 0 := by rwa [← hneg]
        rw [neg_zsmul, neg_eq_zero, natCast_zsmul] at hneg'; exact hneg'
    exact sub_eq_zero.mp (htf (x - y) r.natAbs
      (Int.natAbs_ne_zero.mpr (isRegular_iff_ne_zero.mp hr)) hnat)
  · exact ((isRegular_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr hn)).smul_eq_zero_iff_right).mp
      (by rwa [natCast_zsmul])

variable (F) in
theorem pythagoreanField_wittRing_tfae :
    [IsFormallyReal F ∧ IsPythagorean F,
      ∀ x : TauCeti.WittRing F, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0,
      Function.Injective (totalSignatureContinuousHom F),
      Module.IsTorsionFree ℤ (TauCeti.WittRing F)].TFAE := by
  tfae_have 1 ↔ 2 := pythagoreanField_wittRing_torsionFree_iff F
  tfae_have 1 ↔ 3 := pythagoreanField_iff_injective_totalSignatureContinuousHom F
  tfae_have 1 ↔ 4 := pythagoreanField_iff_moduleIsTorsionFree_wittRing F
  tfae_finish

theorem isPythagorean_iff_injective_totalSignatureContinuousHom_of_isFormallyReal
    [IsFormallyReal F] : IsPythagorean F ↔ Function.Injective (totalSignatureContinuousHom F) := by
  rw [← pythagoreanField_iff_injective_totalSignatureContinuousHom F]
  exact ⟨fun h ↦ ⟨‹_›, h⟩, fun h ↦ h.2⟩

theorem isPythagorean_iff_wittRing_torsionFree_of_isFormallyReal [IsFormallyReal F] :
    IsPythagorean F ↔ Module.IsTorsionFree ℤ (TauCeti.WittRing F) := by
  rw [← pythagoreanField_iff_moduleIsTorsionFree_wittRing F]
  exact ⟨fun h ↦ ⟨‹_›, h⟩, fun h ↦ h.2⟩

end PythagoreanTorsionFree

/-! ### 5. Concrete Separating Witnesses (`RatFunc ℝ`, `ℝ`, `ℂ`, `ℚ`) -/

section ConcreteWitnesses

open Polynomial

private theorem trailingCoeff_mul_real (p q : ℝ[X]) :
    (p * q).trailingCoeff = p.trailingCoeff * q.trailingCoeff := by
  by_cases hp : p = 0; · simp [hp]
  by_cases hq : q = 0; · simp [hq]
  rw [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_mul hp hq,
    Polynomial.coeff_mul_natTrailingDegree_add_natTrailingDegree]

private theorem trailingCoeff_add_nonneg_of_lt {P Q : ℝ[X]} (hP0 : P ≠ 0) (hP : 0 ≤ P.trailingCoeff)
    (hlt : P.natTrailingDegree < Q.natTrailingDegree) : 0 ≤ (P + Q).trailingCoeff := by
  have hPpos : 0 < P.trailingCoeff :=
    lt_of_le_of_ne hP (Polynomial.trailingCoeff_ne_zero.mpr hP0).symm
  have hcoeff : (P + Q).coeff P.natTrailingDegree = P.trailingCoeff := by
    rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, add_zero]; rfl
  have hPQ0 : P + Q ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hcoeff; exact hPpos.ne' hcoeff.symm
  have hnat : (P + Q).natTrailingDegree = P.natTrailingDegree := by
    refine le_antisymm
      (Polynomial.natTrailingDegree_le_of_ne_zero (by rw [hcoeff]; exact hPpos.ne'))
      (Polynomial.le_natTrailingDegree hPQ0 fun m hm ↦ ?_)
    rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm,
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm.trans hlt), zero_add]
  rw [Polynomial.trailingCoeff, hnat, hcoeff]; exact hP

private theorem trailingCoeff_add_nonneg {P Q : ℝ[X]} (hP : 0 ≤ P.trailingCoeff)
    (hQ : 0 ≤ Q.trailingCoeff) : 0 ≤ (P + Q).trailingCoeff := by
  by_cases hP0 : P = 0; · subst hP0; simpa using hQ
  by_cases hQ0 : Q = 0; · subst hQ0; simpa using hP
  rcases lt_trichotomy P.natTrailingDegree Q.natTrailingDegree with hlt | heq | hgt
  · exact trailingCoeff_add_nonneg_of_lt hP0 hP hlt
  · have hcoeff : (P + Q).coeff P.natTrailingDegree = P.trailingCoeff + Q.trailingCoeff := by
      rw [Polynomial.coeff_add, Polynomial.trailingCoeff, Polynomial.trailingCoeff, heq]
    have hsum_pos : 0 < P.trailingCoeff + Q.trailingCoeff := add_pos
      (lt_of_le_of_ne hP (Polynomial.trailingCoeff_ne_zero.mpr hP0).symm)
      (lt_of_le_of_ne hQ (Polynomial.trailingCoeff_ne_zero.mpr hQ0).symm)
    have hPQ0 : P + Q ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.coeff_zero] at hcoeff; exact hsum_pos.ne' hcoeff.symm
    have hnat : (P + Q).natTrailingDegree = P.natTrailingDegree := by
      refine le_antisymm
        (Polynomial.natTrailingDegree_le_of_ne_zero (by rw [hcoeff]; exact hsum_pos.ne'))
        (Polynomial.le_natTrailingDegree hPQ0 fun m hm ↦ ?_)
      rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm,
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (heq ▸ hm), zero_add]
    rw [Polynomial.trailingCoeff, hnat, hcoeff]; exact hsum_pos.le
  · rw [add_comm]; exact trailingCoeff_add_nonneg_of_lt hQ0 hQ hgt

private theorem ratFuncPosAtZero_iff_div {x : RatFunc ℝ} {p q : ℝ[X]} (hq : q ≠ 0)
    (hx : x = algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) :
    0 ≤ (x.num * x.denom).trailingCoeff ↔ 0 ≤ (p * q).trailingCoeff := by
  have hmul : (x.num * x.denom) * (q * q) = (p * q) * (x.denom * x.denom) := by
    linear_combination (x.denom * q) * ((RatFunc.num_mul_eq_mul_denom_iff hq).mpr hx)
  have htc := congrArg Polynomial.trailingCoeff hmul
  rw [trailingCoeff_mul_real (x.num * x.denom) (q * q),
    trailingCoeff_mul_real (p * q) (x.denom * x.denom)] at htc
  have hqtc : 0 < (q * q).trailingCoeff := by
    rw [trailingCoeff_mul_real]; exact mul_self_pos.mpr (Polynomial.trailingCoeff_ne_zero.mpr hq)
  have hdc : 0 < (x.denom * x.denom).trailingCoeff := by
    rw [trailingCoeff_mul_real]
    exact mul_self_pos.mpr (Polynomial.trailingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero x))
  rw [← mul_nonneg_iff_of_pos_right hqtc, htc, mul_nonneg_iff_of_pos_right hdc]

private noncomputable def ratFuncPosAtZeroSubsemiring : Subsemiring (RatFunc ℝ) where
  carrier := {x : RatFunc ℝ | 0 ≤ (x.num * x.denom).trailingCoeff}
  zero_mem' := by change 0 ≤ ((0 : RatFunc ℝ).num * (0 : RatFunc ℝ).denom).trailingCoeff; simp
  one_mem' := by
    change 0 ≤ ((1 : RatFunc ℝ).num * (1 : RatFunc ℝ).denom).trailingCoeff
    rw [RatFunc.num_one, RatFunc.denom_one, mul_one,
      Polynomial.trailingCoeff_eq_coeff_zero (by simp)]; simp
  add_mem' := by
    intro x y hx hy
    have hxy : x + y = algebraMap ℝ[X] (RatFunc ℝ) (x.num * y.denom + x.denom * y.num) /
        algebraMap ℝ[X] (RatFunc ℝ) (x.denom * y.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))
        (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)), map_add, map_mul, map_mul,
        map_mul]
    change 0 ≤ ((x + y).num * (x + y).denom).trailingCoeff
    rw [ratFuncPosAtZero_iff_div (mul_ne_zero (RatFunc.denom_ne_zero x)
      (RatFunc.denom_ne_zero y)) hxy, show (x.num * y.denom + x.denom * y.num) *
      (x.denom * y.denom) = (x.num * x.denom) * (y.denom * y.denom) +
      (y.num * y.denom) * (x.denom * x.denom) by ring]
    refine trailingCoeff_add_nonneg ?_ ?_
    · rw [trailingCoeff_mul_real (x.num * x.denom), trailingCoeff_mul_real y.denom]
      exact mul_nonneg hx (mul_self_nonneg _)
    · rw [trailingCoeff_mul_real (y.num * y.denom), trailingCoeff_mul_real x.denom]
      exact mul_nonneg hy (mul_self_nonneg _)
  mul_mem' := by
    intro x y hx hy
    have hxy : x * y = algebraMap ℝ[X] (RatFunc ℝ) (x.num * y.num) /
        algebraMap ℝ[X] (RatFunc ℝ) (x.denom * y.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_mul_div_comm, ← map_mul, ← map_mul]
    change 0 ≤ ((x * y).num * (x * y).denom).trailingCoeff
    rw [ratFuncPosAtZero_iff_div (mul_ne_zero (RatFunc.denom_ne_zero x)
      (RatFunc.denom_ne_zero y)) hxy, show (x.num * y.num) * (x.denom * y.denom) =
      (x.num * x.denom) * (y.num * y.denom) by ring, trailingCoeff_mul_real]
    exact mul_nonneg hx hy

private noncomputable def ratFuncPosAtZero : FieldOrdering (RatFunc ℝ) where
  toSubsemiring := ratFuncPosAtZeroSubsemiring
  isOrdering := by
    have hspan : ratFuncPosAtZeroSubsemiring.IsSpanning := Subsemiring.isSpanning_def.mpr fun x ↦ by
      have hneg : -x = algebraMap ℝ[X] (RatFunc ℝ) (-x.num) /
          algebraMap ℝ[X] (RatFunc ℝ) x.denom := by rw [map_neg, neg_div, RatFunc.num_div_denom]
      change 0 ≤ (x.num * x.denom).trailingCoeff ∨ 0 ≤ ((-x).num * (-x).denom).trailingCoeff
      rw [ratFuncPosAtZero_iff_div (RatFunc.denom_ne_zero x) hneg, neg_mul,
        Polynomial.trailingCoeff_neg]
      exact (le_total 0 (x.num * x.denom).trailingCoeff).imp id neg_nonneg.mpr
    have hsupp : ratFuncPosAtZeroSubsemiring.supportIdeal hspan = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Subsemiring.mem_supportIdeal, Subsemiring.mem_support] at hx
      change 0 ≤ (x.num * x.denom).trailingCoeff ∧
        0 ≤ ((-x).num * (-x).denom).trailingCoeff at hx
      have hneg : -x = algebraMap ℝ[X] (RatFunc ℝ) (-x.num) /
          algebraMap ℝ[X] (RatFunc ℝ) x.denom := by rw [map_neg, neg_div, RatFunc.num_div_denom]
      rw [ratFuncPosAtZero_iff_div (RatFunc.denom_ne_zero x) hneg, neg_mul,
        Polynomial.trailingCoeff_neg, neg_nonneg] at hx
      have hmul0 : x.num * x.denom = 0 :=
        Polynomial.trailingCoeff_eq_zero.mp (le_antisymm hx.2 hx.1)
      rw [Ideal.mem_bot, RatFunc.num_eq_zero_iff.mp
        ((mul_eq_zero.mp hmul0).resolve_right (RatFunc.denom_ne_zero x))]
    exact Subsemiring.IsOrdering.of_isPrime_supportIdeal hspan (hsupp ▸ Ideal.isPrime_bot)

private noncomputable def negXPolyHom : ℝ[X] →+* ℝ[X] := Polynomial.compRingHom (-Polynomial.X)

private theorem negXPolyHom_invol (p : ℝ[X]) : negXPolyHom (negXPolyHom p) = p := by
  simp [negXPolyHom, Polynomial.comp_assoc]

private noncomputable def ratFuncNegXHom : RatFunc ℝ →+* RatFunc ℝ :=
  RatFunc.mapRingHom negXPolyHom (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (Function.LeftInverse.injective negXPolyHom_invol))

private theorem ratFuncNegXHom_div (p : ℝ[X]) :
    ratFuncNegXHom (algebraMap ℝ[X] (RatFunc ℝ) p) =
      algebraMap ℝ[X] (RatFunc ℝ) (negXPolyHom p) / algebraMap ℝ[X] (RatFunc ℝ) 1 := by
  rw [ratFuncNegXHom, RatFunc.coe_mapRingHom_eq_coe_map, ← div_one (algebraMap _ _ p),
    ← map_one (algebraMap ℝ[X] (RatFunc ℝ)), RatFunc.map_apply_div, map_one]

private noncomputable def ratFuncNegAtZero : FieldOrdering (RatFunc ℝ) :=
  FieldOrdering.comap ratFuncNegXHom ratFuncPosAtZero

-- Two infinitesimal orderings at zero on `ℝ(X)`: there exist distinct orderings `O₁, O₂`
-- on `RatFunc ℝ` making `X` positive in `O₁`, negative in `O₂`, and strictly smaller than every
-- positive real constant (`0 < X < r` in `O₁`, `-r < X < 0` in `O₂`).
private theorem rationalFuncReal_twoOrderingsAtZero_witness :
    ∃ O₁ O₂ : FieldOrdering (RatFunc ℝ),
      O₁ ≠ O₂ ∧ O₁ ∈ harrisonSet (RatFunc.X : RatFunc ℝ) ∧
      O₂ ∉ harrisonSet (RatFunc.X : RatFunc ℝ) ∧
      ∀ r : ℝ, 0 < r → RatFunc.C r - RatFunc.X ∈ O₁ ∧ RatFunc.C r + RatFunc.X ∈ O₂ := by
  have hX_div : (RatFunc.X : RatFunc ℝ) =
      algebraMap ℝ[X] (RatFunc ℝ) Polynomial.X / algebraMap ℝ[X] (RatFunc ℝ) 1 := by
    rw [RatFunc.algebraMap_X, map_one, div_one]
  have hX1 : (RatFunc.X : RatFunc ℝ) ∈ ratFuncPosAtZero := by
    change 0 ≤ ((RatFunc.X : RatFunc ℝ).num * (RatFunc.X : RatFunc ℝ).denom).trailingCoeff
    rw [ratFuncPosAtZero_iff_div one_ne_zero hX_div, mul_one,
      show (Polynomial.X : ℝ[X]) = Polynomial.X ^ 1 by simp, Polynomial.trailingCoeff_X_pow]
    norm_num
  have hX2 : (RatFunc.X : RatFunc ℝ) ∉ ratFuncNegAtZero := by
    intro hmem
    change 0 ≤ ((ratFuncNegXHom RatFunc.X).num * (ratFuncNegXHom RatFunc.X).denom).trailingCoeff
      at hmem
    rw [← RatFunc.algebraMap_X, ratFuncNegXHom_div] at hmem
    have hnegX : negXPolyHom Polynomial.X = -Polynomial.X := by simp [negXPolyHom]
    rw [hnegX, ratFuncPosAtZero_iff_div one_ne_zero rfl, mul_one, Polynomial.trailingCoeff_neg,
      show (Polynomial.X : ℝ[X]) = Polynomial.X ^ 1 by simp, Polynomial.trailingCoeff_X_pow] at hmem
    linarith
  refine ⟨ratFuncPosAtZero, ratFuncNegAtZero, fun heq ↦ hX2 (heq ▸ hX1), hX1, hX2, fun r hr ↦ ?_⟩
  have hC_X : RatFunc.C r - RatFunc.X = algebraMap ℝ[X] (RatFunc ℝ)
      (Polynomial.C r - Polynomial.X) / algebraMap ℝ[X] (RatFunc ℝ) 1 := by
    rw [map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_one, div_one]
  have htc : (Polynomial.C r - Polynomial.X).trailingCoeff = r := by
    rw [Polynomial.trailingCoeff_eq_coeff_zero (by simp [hr.ne'])]; simp
  refine ⟨?_, ?_⟩
  · change 0 ≤ ((RatFunc.C r - RatFunc.X).num * (RatFunc.C r - RatFunc.X).denom).trailingCoeff
    rw [ratFuncPosAtZero_iff_div one_ne_zero hC_X, mul_one, htc]; exact hr.le
  · change 0 ≤ ((ratFuncNegXHom (RatFunc.C r + RatFunc.X)).num *
      (ratFuncNegXHom (RatFunc.C r + RatFunc.X)).denom).trailingCoeff
    have hmap : ratFuncNegXHom (RatFunc.C r + RatFunc.X) = algebraMap ℝ[X] (RatFunc ℝ)
        (Polynomial.C r - Polynomial.X) / algebraMap ℝ[X] (RatFunc ℝ) 1 := by
      rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_add, ratFuncNegXHom_div]
      simp [negXPolyHom, sub_eq_add_neg]
    rw [ratFuncPosAtZero_iff_div one_ne_zero hmap, mul_one, htc]; exact hr.le

-- Total signature on `⟨X⟩` separates the two infinitesimal orderings of `RatFunc ℝ`.
example :
    ∃ O₁ O₂ : FieldOrdering (RatFunc ℝ),
      let xX : TauCeti.WittRing (RatFunc ℝ) :=
        TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid (RatFunc ℝ))
          ⟨1, fun _ ↦ Units.mk0 (RatFunc.X : RatFunc ℝ) RatFunc.X_ne_zero⟩)
      totalSignatureContinuousHom (RatFunc ℝ) xX O₁ = 1 ∧
        totalSignatureContinuousHom (RatFunc ℝ) xX O₂ = -1 := by
  obtain ⟨O₁, O₂, -, h1, h2, -⟩ := rationalFuncReal_twoOrderingsAtZero_witness
  refine ⟨O₁, O₂, ?_, ?_⟩
  · classical
    rw [totalSignatureContinuousHom_rankOne]; simp [mem_harrisonSet_iff.mp h1]
  · classical
    rw [totalSignatureContinuousHom_rankOne]; simp [mem_harrisonSet_iff.not.mp h2]

/-- Witness on `ℝ`: formally real, Pythagorean, unique ordering, and `W(ℝ) ≃+* ℤ`. -/
theorem real_isFormallyReal_isPythagorean_injective :
    IsFormallyReal ℝ ∧ IsPythagorean ℝ ∧ Function.Injective (totalSignatureContinuousHom ℝ) ∧
      Nonempty (Unique (FieldOrdering ℝ)) ∧ Nonempty (TauCeti.WittRing ℝ ≃+* ℤ) := by
  refine ⟨inferInstance, inferInstance,
    (pythagoreanField_iff_injective_totalSignatureContinuousHom ℝ).mp
      ⟨inferInstance, inferInstance⟩, ⟨⟨⟨FieldOrdering.ofLinearOrder inferInstance inferInstance⟩,
        fun P ↦ ?_⟩⟩, ⟨TauCeti.WittRing.equivInt⟩⟩
  ext x; change x ∈ P ↔ x ∈ FieldOrdering.ofLinearOrder inferInstance inferInstance
  rw [FieldOrdering.mem_ofLinearOrder_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ P.mem_of_isSquare ⟨Real.sqrt x, by rw [Real.mul_self_sqrt hx]⟩⟩
  by_contra hlt; push Not at hlt
  have hsq : IsSquare (-x) := ⟨Real.sqrt (-x), by rw [Real.mul_self_sqrt (neg_pos.mpr hlt).le]⟩
  exact hlt.ne (P.eq_zero_of_mem_of_neg_mem hx (P.mem_of_isSquare hsq))

/-- Witness on `ℂ`: Pythagorean, not formally real, and non-injective total signature. -/
theorem complex_pythagorean_not_formallyReal_not_injective :
    IsPythagorean ℂ ∧ ¬ IsFormallyReal ℂ ∧
      ¬ Function.Injective (totalSignatureContinuousHom ℂ) := by
  have hnot_real : ¬ IsFormallyReal ℂ := fun _ ↦ one_ne_zero (mul_self_eq_zero.mp
    (IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self 1) (IsSumSq.mul_self Complex.I)
      (by simp)))
  exact ⟨inferInstance, hnot_real, fun hinj ↦
    hnot_real ((pythagoreanField_iff_injective_totalSignatureContinuousHom ℂ).mpr hinj).1⟩

-- Witness on `ℚ`: formally real, not Pythagorean, with nonzero 2-torsion class `⟨1, -2⟩`.
example :
    IsFormallyReal ℚ ∧ ¬ IsPythagorean ℚ ∧
      ∃ x : TauCeti.WittRing ℚ, x ≠ 0 ∧ (2 : ℕ) • x = 0 := by
  refine ⟨inferInstance, Ring.not_isPythagorean_rat, ?_⟩
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  refine ⟨TauCeti.oneFoldPfisterClass u2, ?_, ?_⟩
  · intro hx0
    have h1u :
        TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid ℚ) ⟨1, fun _ ↦ (1 : ℚˣ)⟩) =
          TauCeti.wittClass (Quotient.mk (TauCeti.regularFormSetoid ℚ) ⟨1, fun _ ↦ u2⟩) := by
      rw [TauCeti.RegularFormClass.mk_rankOne_eq_one_of_isSquare IsSquare.one, map_one]
      rw [TauCeti.oneFoldPfisterClass_eq, TauCeti.wittClass_rankOne_neg] at hx0
      linear_combination hx0
    have hsq : IsSquare (((1 : ℚˣ) : ℚ)⁻¹ * (u2 : ℚ)) := isSquare_of_wittClass_rankOne_eq h1u
    simp only [Units.val_one, inv_one, one_mul] at hsq
    exact QuadraticForm.not_isSquare_two_rat hsq
  · have hmem : u2 ∈ QuadraticMap.unitValueSet
        (QuadraticMap.weightedSumSquares ℚ ![(1 : ℚ), -((-1 : ℚˣ) : ℚ)]) := by
      rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff, Set.mem_range]
      refine ⟨![1, 1], ?_⟩
      simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, u2]; norm_num
    have hpf : TauCeti.pfisterClass ![(-1 : ℚˣ), u2] = 0 :=
      (Field.mem_unitValueSet_one_neg_iff_pfisterClass_eq_zero (-1 : ℚˣ) u2).mp hmem
    rw [TauCeti.pfisterClass_two, TauCeti.oneFoldPfisterClass_neg_one, nsmul_eq_mul] at hpf
    simpa [nsmul_eq_mul] using hpf

end ConcreteWitnesses

end PaperLib.FieldTheory.SchmidWittKrullPfister
