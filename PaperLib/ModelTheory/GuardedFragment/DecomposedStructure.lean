module

public import PaperLib.ModelTheory.GuardedFragment.PresburgerTwoVar
public import PaperLib.ModelTheory.Arithmetic.HybridLinear
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Behaviors, Behavior Vectors, and Decomposed Structures for Guarded Presburger Logic

This module develops local behavior profiles, hybrid-linear behavior bases, local and global
behavior vectors (`LBV` and `GBV`), linear overapproximation constraints (matching, structural
consistency, and global cardinality constraints), and decomposed multigraph structures
(`DStructure`) with concrete and phantom vertices for normal-form $\mathrm{GP}^2$ sentences.
All results are proved under standard Lean axioms.

## Main declarations

- `FirstOrder.PresburgerTwoVar.Behavior`, `FirstOrder.PresburgerTwoVar.FinStructure.behaviorOf`,
  `FirstOrder.PresburgerTwoVar.NormalFormGP2.IsConformantBehavior`,
  `FirstOrder.PresburgerTwoVar.NormalFormGP2.conformantBehaviors`: local behaviors and conformance.
- `FirstOrder.PresburgerTwoVar.BehaviorBasis`, `FirstOrder.PresburgerTwoVar.LBV`,
  `FirstOrder.PresburgerTwoVar.GBV`: hybrid-linear bases, local/global behavior vectors, validity,
  evaluation, sizes, and incorporation predicates.
- `FirstOrder.PresburgerTwoVar.GBV.sumCon`, `FirstOrder.PresburgerTwoVar.GBV.SatisfiesMatch`,
  `FirstOrder.PresburgerTwoVar.GBV.SatisfiesStructCon`,
  `FirstOrder.PresburgerTwoVar.GBV.SatisfiesGCC`,
  `FirstOrder.PresburgerTwoVar.GBV.SatisfiesOverapprox`: overapproximation constraints.
- `FirstOrder.PresburgerTwoVar.DStructure`, `FirstOrder.PresburgerTwoVar.FinStructure.RealizesGBV`,
  `FirstOrder.PresburgerTwoVar.DStructure.RealizesGBV`: decomposed structures and `GBV` realization.
- `FirstOrder.PresburgerTwoVar.exampleVocab`, `FirstOrder.PresburgerTwoVar.exampleNormalForm`,
  `FirstOrder.PresburgerTwoVar.exampleBehaviorBasis`, `FirstOrder.PresburgerTwoVar.exampleGBV`,
  `FirstOrder.PresburgerTwoVar.exampleDStructure`: concrete non-vacuity example.
-/

namespace FirstOrder.PresburgerTwoVar

universe u v w

public section

/-! ### 1. Behaviors and Conformant Behaviors -/

section Behaviors

variable {V : RelVocab}

/-- A local behavior profile over vocabulary `V`: for each 2-type `η` and neighbor 1-type `π`,
the number of neighbors connected via `η` that realize `π`. -/
abbrev Behavior (V : RelVocab) : Type := TwoType V → OneType V → ℕ

section FinBehavior

variable {α : Type u} [Fintype α] [DecidableEq α] (G : FinStructure V α) (v : α)

/-- Local behavior profile of vertex `v` in `G` (zero on `TwoType.null`). -/
def FinStructure.behaviorOf : Behavior V :=
  fun η π ↦
    if η.IsNonNull then
      (Finset.univ.filter fun u : α ↦ u ≠ v ∧ G.twoTypeOf v u = η ∧ G.oneTypeOf u = π).card
    else 0

theorem FinStructure.behaviorOf_def :
    G.behaviorOf v = fun η π ↦
      if η.IsNonNull then
        (Finset.univ.filter fun u : α ↦ u ≠ v ∧ G.twoTypeOf v u = η ∧ G.oneTypeOf u = π).card
      else 0 := by rfl

theorem FinStructure.behaviorOf_apply (η : TwoType V) (π : OneType V) :
    G.behaviorOf v η π =
      if η.IsNonNull then
        (Finset.univ.filter fun u : α ↦ u ≠ v ∧ G.twoTypeOf v u = η ∧ G.oneTypeOf u = π).card
      else 0 := by rfl

/-- The behavior of any vertex vanishes on the null 2-type. -/
@[simp] theorem FinStructure.behaviorOf_null (π : OneType V) :
    G.behaviorOf v TwoType.null π = 0 := by
  rw [FinStructure.behaviorOf_apply]
  have h : ¬(TwoType.null : TwoType V).IsNonNull := by
    rw [TwoType.isNonNull_iff]; exact not_not.mpr rfl
  simp [h]

/-- On any non-null 2-type `η`, `G.behaviorOf v η π` counts matching neighbors `u ≠ v`. -/
theorem FinStructure.behaviorOf_of_isNonNull {η : TwoType V} (hη : η.IsNonNull) (π : OneType V) :
    G.behaviorOf v η π =
      (Finset.univ.filter fun u : α ↦ u ≠ v ∧ G.twoTypeOf v u = η ∧ G.oneTypeOf u = π).card := by
  rw [FinStructure.behaviorOf_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hη hn)]

end FinBehavior

private lemma card_filter_equiv_ds {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ a, q (e a) ↔ p a) : (Finset.univ.filter q).card = (Finset.univ.filter p).card := by
  refine Finset.card_bij (fun b _ ↦ e.symm b) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (h (e.symm b)).mp (by simpa using hb)
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ⟨e a, by simp [(h a).mpr ha], by simp⟩

/-- Vertex behaviors are invariant under structure isomorphisms. -/
theorem FinStructure.behaviorOf_mapEquiv {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (G : FinStructure V α) (e : α ≃ β) (v : α) :
    (G.mapEquiv e).behaviorOf (e v) = G.behaviorOf v := by
  funext η π
  rw [FinStructure.behaviorOf_apply, FinStructure.behaviorOf_apply]
  split_ifs with hη
  · exact card_filter_equiv_ds e
      (fun u ↦ u ≠ v ∧ G.twoTypeOf v u = η ∧ G.oneTypeOf u = π)
      (fun b ↦ b ≠ e v ∧ (G.mapEquiv e).twoTypeOf (e v) b = η ∧
        (G.mapEquiv e).oneTypeOf b = π)
      (fun u ↦ by simp [e.injective.ne_iff])
  · rfl

private lemma evalCountSum_mapEquiv_ds {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] (G : FinStructure V α) (e : α ≃ β) (v : α)
    (terms : List (ℤ × Fin V.numBinary)) :
    NormalFormGP2.evalCountSum (G.mapEquiv e) (e v) terms =
      NormalFormGP2.evalCountSum G v terms := by
  change (terms.map fun p ↦ p.1 * ((Finset.univ.filter fun w : β ↦
      (G.mapEquiv e).binary p.2 (e v) w = true).card : ℤ)).sum =
    (terms.map fun p ↦ p.1 * ((Finset.univ.filter fun w : α ↦
      G.binary p.2 v w = true).card : ℤ)).sum
  congr 1; apply List.map_congr_left; intro p _; congr 2
  exact card_filter_equiv_ds e (fun w ↦ G.binary p.2 v w = true)
    (fun b ↦ (G.mapEquiv e).binary p.2 (e v) b = true) (fun _ ↦ by simp)

private lemma normalForm_satisfiesAt_mapEquiv_mpr {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (nf : NormalFormGP2 V) (G : FinStructure V α) (e : α ≃ β) (v : α)
    (h : nf.SatisfiesAt G v) : nf.SatisfiesAt (G.mapEquiv e) (e v) := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · have hcomp : (fun _ : Var2 ↦ e v) = e ∘ (fun _ : Var2 ↦ v) := rfl
    change nf.qfPart.Satisfies (G.mapEquiv e) (fun _ ↦ e v)
    rw [hcomp, Pres2Formula.satisfies_mapEquiv]; exact h1
  · intro p hp b hb
    have hb' : G.binary p.1 v (e.symm b) = true := by simpa using hb
    have hsat := (p.2.satisfies_mapEquiv G e (fun | .x => v | .y => e.symm b)).mpr
      (h2 p hp (e.symm b) hb')
    convert hsat using 1; funext z; cases z <;> simp
  · intro rule hrule hu
    have hu' : G.unary rule.1 v = true := by simpa using hu
    rw [evalCountSum_mapEquiv_ds]; exact h3 rule hrule hu'

/-- A behavior `β` conforms to `nf` at 1-type `π` if some finite loopless structure on `Fin n`
(`0 < n`) with conformant 1-types and pairwise conformant or null 2-types realizes `(π, β)` at a
vertex satisfying `nf` locally. -/
def NormalFormGP2.IsConformantBehavior (nf : NormalFormGP2 V)
    (π : OneType V) (β : Behavior V) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (G : FinStructure V (Fin n)) (v : Fin n),
    G.oneTypeOf v = π ∧ G.behaviorOf v = β ∧ nf.SatisfiesAt G v ∧
    (∀ u : Fin n, nf.IsConformantOneType (G.oneTypeOf u)) ∧
    (∀ u₁ u₂ : Fin n, u₁ ≠ u₂ → G.twoTypeOf u₁ u₂ = TwoType.null ∨
      nf.IsConformantTwoType (G.oneTypeOf u₁) (G.oneTypeOf u₂) (G.twoTypeOf u₁ u₂))

theorem NormalFormGP2.isConformantBehavior_def (nf : NormalFormGP2 V)
    (π : OneType V) (β : Behavior V) :
    nf.IsConformantBehavior π β =
      (∃ (n : ℕ) (_ : 0 < n) (G : FinStructure V (Fin n)) (v : Fin n),
        G.oneTypeOf v = π ∧ G.behaviorOf v = β ∧ nf.SatisfiesAt G v ∧
        (∀ u : Fin n, nf.IsConformantOneType (G.oneTypeOf u)) ∧
        (∀ u₁ u₂ : Fin n, u₁ ≠ u₂ → G.twoTypeOf u₁ u₂ = TwoType.null ∨
          nf.IsConformantTwoType (G.oneTypeOf u₁) (G.oneTypeOf u₂) (G.twoTypeOf u₁ u₂))) := by
  rfl

theorem NormalFormGP2.isConformantBehavior_iff (nf : NormalFormGP2 V)
    (π : OneType V) (β : Behavior V) :
    nf.IsConformantBehavior π β ↔
      ∃ (n : ℕ) (_ : 0 < n) (G : FinStructure V (Fin n)) (v : Fin n),
        G.oneTypeOf v = π ∧ G.behaviorOf v = β ∧ nf.SatisfiesAt G v ∧
        (∀ u : Fin n, nf.IsConformantOneType (G.oneTypeOf u)) ∧
        (∀ u₁ u₂ : Fin n, u₁ ≠ u₂ → G.twoTypeOf u₁ u₂ = TwoType.null ∨
          nf.IsConformantTwoType (G.oneTypeOf u₁) (G.oneTypeOf u₂) (G.twoTypeOf u₁ u₂)) :=
  Iff.rfl

/-- Any finite structure in an arbitrary universe whose vertex `v` satisfies `nf` locally and whose
1-types and non-null 2-types are conformant witnesses `IsConformantBehavior`. -/
theorem NormalFormGP2.isConformantBehavior_of_finStructure {α : Type u}
    [Fintype α] [DecidableEq α] (nf : NormalFormGP2 V) (G : FinStructure V α) (v : α)
    (hSat : nf.SatisfiesAt G v)
    (hOne : ∀ u : α, nf.IsConformantOneType (G.oneTypeOf u))
    (hTwo : ∀ u₁ u₂ : α, u₁ ≠ u₂ → G.twoTypeOf u₁ u₂ = TwoType.null ∨
      nf.IsConformantTwoType (G.oneTypeOf u₁) (G.oneTypeOf u₂) (G.twoTypeOf u₁ u₂)) :
    nf.IsConformantBehavior (G.oneTypeOf v) (G.behaviorOf v) := by
  have : Nonempty α := ⟨v⟩
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  refine ⟨Fintype.card α, Fintype.card_pos, G.mapEquiv e, e v, by simp,
    G.behaviorOf_mapEquiv e v, normalForm_satisfiesAt_mapEquiv_mpr nf G e v hSat,
    fun u ↦ by simpa using hOne (e.symm u), fun u₁ u₂ hne ↦ ?_⟩
  simpa using hTwo (e.symm u₁) (e.symm u₂) (fun h ↦ hne (e.symm.injective h))

/-- If `β` is a conformant behavior at 1-type `π`, then `π` is a conformant 1-type. -/
theorem NormalFormGP2.IsConformantBehavior.oneType_conformant {nf : NormalFormGP2 V}
    {π : OneType V} {β : Behavior V} (h : nf.IsConformantBehavior π β) :
    nf.IsConformantOneType π := by
  rcases h with ⟨_, _, G, v, hπ, _, _, hOne, _⟩; rw [← hπ]; exact hOne v

/-- Every conformant behavior vanishes on the null 2-type. -/
theorem NormalFormGP2.IsConformantBehavior.null_eq_zero {nf : NormalFormGP2 V}
    {π : OneType V} {β : Behavior V} (h : nf.IsConformantBehavior π β) (π' : OneType V) :
    β TwoType.null π' = 0 := by
  rcases h with ⟨_, _, G, v, _, hβ, _, _, _⟩; rw [← hβ, FinStructure.behaviorOf_null]

/-- The set of all conformant behaviors for 1-type `π` under `nf`. -/
def NormalFormGP2.conformantBehaviors (nf : NormalFormGP2 V) (π : OneType V) :
    Set (Behavior V) := {β | nf.IsConformantBehavior π β}

theorem NormalFormGP2.conformantBehaviors_def (nf : NormalFormGP2 V) (π : OneType V) :
    nf.conformantBehaviors π = {β | nf.IsConformantBehavior π β} := by rfl

@[simp] theorem NormalFormGP2.mem_conformantBehaviors_iff (nf : NormalFormGP2 V)
    (π : OneType V) (β : Behavior V) :
    β ∈ nf.conformantBehaviors π ↔ nf.IsConformantBehavior π β := Iff.rfl

end Behaviors

/-! ### 2. Behavior Bases, Local Behavior Vectors, and Global Behavior Vectors -/

/-- A hybrid-linear basis representing the conformant behaviors of each conformant 1-type of `nf`
via finite indexed families of base behaviors and nonzero period behaviors. -/
structure BehaviorBasis {V : RelVocab} (nf : NormalFormGP2 V) where
  /-- Number of base behaviors for each 1-type. -/
  numBases : OneType V → ℕ
  /-- Indexed base behaviors for each 1-type. -/
  base : (π : OneType V) → Fin (numBases π) → Behavior V
  /-- Number of period behaviors for each 1-type. -/
  numPeriods : OneType V → ℕ
  /-- Indexed period behaviors for each 1-type. -/
  period : (π : OneType V) → Fin (numPeriods π) → Behavior V
  /-- Every period behavior is nonzero. -/
  period_ne_zero : ∀ π j, period π j ≠ 0
  /-- For every conformant 1-type `π`, its conformant behaviors coincide with the hybrid linear
  set generated by its base and period behaviors. -/
  represents : ∀ π, nf.IsConformantOneType π →
    nf.conformantBehaviors π =
      ⋃ i : Fin (numBases π), Presburger.linearSet (base π i) (Finset.univ.image (period π))

section BehaviorVectors

variable {V : RelVocab} {nf : NormalFormGP2 V}

/-- The homogeneous linear set of behaviors generated by the period behaviors of `B` at `π`. -/
def BehaviorBasis.homoBehaviors (B : BehaviorBasis nf) (π : OneType V) : Set (Behavior V) :=
  Presburger.homoLinearSet (Finset.univ.image (B.period π))

theorem BehaviorBasis.homoBehaviors_def (B : BehaviorBasis nf) (π : OneType V) :
    B.homoBehaviors π = Presburger.homoLinearSet (Finset.univ.image (B.period π)) := by rfl

@[simp] theorem BehaviorBasis.mem_homoBehaviors_iff (B : BehaviorBasis nf)
    (π : OneType V) (β : Behavior V) :
    β ∈ B.homoBehaviors π ↔
      β ∈ Presburger.homoLinearSet (Finset.univ.image (B.period π)) := Iff.rfl

/-- A local behavior vector (`LBV`) for a 1-type `π` relative to a behavior basis `B`. -/
@[ext]
structure LBV (B : BehaviorBasis nf) (π : OneType V) where
  /-- Multiplicity of each base behavior of `π`. -/
  baseCoeff : Fin (B.numBases π) → ℕ
  /-- Multiplicity of each period behavior of `π`. -/
  periodCoeff : Fin (B.numPeriods π) → ℕ

/-- Zero local behavior vector. -/
instance LBV.instZero (B : BehaviorBasis nf) (π : OneType V) : Zero (LBV B π) := ⟨⟨0, 0⟩⟩

/-- Coordinatewise addition of local behavior vectors. -/
instance LBV.instAdd (B : BehaviorBasis nf) (π : OneType V) : Add (LBV B π) where
  add r s := ⟨fun i ↦ r.baseCoeff i + s.baseCoeff i, fun j ↦ r.periodCoeff j + s.periodCoeff j⟩

/-- Coordinatewise natural-number scalar multiplication on local behavior vectors. -/
instance LBV.instSMulNat (B : BehaviorBasis nf) (π : OneType V) : SMul ℕ (LBV B π) where
  smul n r := ⟨fun i ↦ n * r.baseCoeff i, fun j ↦ n * r.periodCoeff j⟩

/-- Additive commutative monoid structure on local behavior vectors. -/
instance LBV.instAddCommMonoid (B : BehaviorBasis nf) (π : OneType V) :
    AddCommMonoid (LBV B π) where
  add_assoc _ _ _ := by ext i <;> exact Nat.add_assoc _ _ _
  zero_add _ := by ext i <;> exact Nat.zero_add _
  add_zero _ := by ext i <;> exact Nat.add_zero _
  add_comm _ _ := by ext i <;> exact Nat.add_comm _ _
  nsmul n r := n • r
  nsmul_zero _ := by ext i <;> exact Nat.zero_mul _
  nsmul_succ n _ := by ext i <;> exact Nat.succ_mul n _

section LBVApi

variable {B : BehaviorBasis nf} {π : OneType V}

@[simp] theorem LBV.zero_baseCoeff (i : Fin (B.numBases π)) :
    (0 : LBV B π).baseCoeff i = 0 := by rfl

@[simp] theorem LBV.zero_periodCoeff (j : Fin (B.numPeriods π)) :
    (0 : LBV B π).periodCoeff j = 0 := by rfl

@[simp] theorem LBV.add_baseCoeff (r s : LBV B π) (i : Fin (B.numBases π)) :
    (r + s).baseCoeff i = r.baseCoeff i + s.baseCoeff i := by rfl

@[simp] theorem LBV.add_periodCoeff (r s : LBV B π) (j : Fin (B.numPeriods π)) :
    (r + s).periodCoeff j = r.periodCoeff j + s.periodCoeff j := by rfl

@[simp] theorem LBV.smul_baseCoeff (n : ℕ) (r : LBV B π) (i : Fin (B.numBases π)) :
    (n • r).baseCoeff i = n * r.baseCoeff i := by rfl

@[simp] theorem LBV.smul_periodCoeff (n : ℕ) (r : LBV B π) (j : Fin (B.numPeriods π)) :
    (n • r).periodCoeff j = n * r.periodCoeff j := by rfl

@[simp] theorem LBV.sum_baseCoeff {ι : Type*} (s : Finset ι) (f : ι → LBV B π)
    (i : Fin (B.numBases π)) : (∑ a ∈ s, f a).baseCoeff i = ∑ a ∈ s, (f a).baseCoeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem LBV.sum_periodCoeff {ι : Type*} (s : Finset ι) (f : ι → LBV B π)
    (j : Fin (B.numPeriods π)) :
    (∑ a ∈ s, f a).periodCoeff j = ∑ a ∈ s, (f a).periodCoeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- A local behavior vector is a base-unit vector if its base coefficients sum to `1`. -/
structure LBV.IsBaseUnit (r : LBV B π) : Prop where
  /-- The base coefficients of `r` sum to `1`. -/
  sum_baseCoeff_eq_one : (∑ i : Fin (B.numBases π), r.baseCoeff i) = 1

theorem LBV.isBaseUnit_iff (r : LBV B π) :
    r.IsBaseUnit ↔ (∑ i : Fin (B.numBases π), r.baseCoeff i) = 1 :=
  ⟨fun h ↦ h.sum_baseCoeff_eq_one, fun h ↦ ⟨h⟩⟩

theorem LBV.isBaseUnit_def (r : LBV B π) :
    r.IsBaseUnit = ((∑ i : Fin (B.numBases π), r.baseCoeff i) = 1) :=
  propext (LBV.isBaseUnit_iff r)

/-- A local behavior vector is a base-unit vector iff one base coefficient is `1` and all
others are `0`. -/
theorem LBV.isBaseUnit_iff_exists_unique (r : LBV B π) :
    r.IsBaseUnit ↔
      ∃ i : Fin (B.numBases π), r.baseCoeff i = 1 ∧ ∀ j, j ≠ i → r.baseCoeff j = 0 := by
  rw [LBV.isBaseUnit_iff]
  constructor
  · intro hsum
    have hpos : 0 < ∑ i : Fin (B.numBases π), r.baseCoeff i := by omega
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hsplit : r.baseCoeff i + ∑ j ∈ Finset.univ.erase i, r.baseCoeff j = 1 := by
      simpa [Finset.add_sum_erase Finset.univ r.baseCoeff (Finset.mem_univ i)] using hsum
    have hi_eq : r.baseCoeff i = 1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i, r.baseCoeff j = 0 := by omega
    exact ⟨i, hi_eq, fun j hj ↦
      (Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩
  · rintro ⟨i, hi, hrest⟩
    rw [← Finset.add_sum_erase Finset.univ r.baseCoeff (Finset.mem_univ i), hi]
    have hzero : ∑ j ∈ Finset.univ.erase i, r.baseCoeff j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hrest j (Finset.mem_erase.mp hj).1
    omega

/-- A local behavior vector is homogeneously valid if all of its base coefficients vanish. -/
def LBV.IsHomoValid (r : LBV B π) : Prop := ∀ i : Fin (B.numBases π), r.baseCoeff i = 0

theorem LBV.isHomoValid_def (r : LBV B π) :
    r.IsHomoValid = (∀ i : Fin (B.numBases π), r.baseCoeff i = 0) := by rfl

theorem LBV.isHomoValid_iff (r : LBV B π) :
    r.IsHomoValid ↔ ∀ i : Fin (B.numBases π), r.baseCoeff i = 0 := Iff.rfl

/-- Adding a homogeneously valid vector to a base-unit vector preserves base-unit validity. -/
theorem LBV.isBaseUnit_add_homoValid {r s : LBV B π} (hr : r.IsBaseUnit) (hs : s.IsHomoValid) :
    (r + s).IsBaseUnit := by
  rw [LBV.isBaseUnit_iff] at hr ⊢
  simp only [LBV.add_baseCoeff, Finset.sum_add_distrib]
  have hz : ∑ i : Fin (B.numBases π), s.baseCoeff i = 0 := Finset.sum_eq_zero fun i _ ↦ hs i
  rw [hz, add_zero]; exact hr

/-- The zero local behavior vector is homogeneously valid. -/
theorem LBV.isHomoValid_zero : (0 : LBV B π).IsHomoValid := fun _ ↦ rfl

/-- Homogeneously valid local behavior vectors are closed under addition. -/
theorem LBV.isHomoValid_add {r s : LBV B π} (hr : r.IsHomoValid) (hs : s.IsHomoValid) :
    (r + s).IsHomoValid := fun i ↦ by simp [hr i, hs i]

/-- Evaluates a local behavior vector `r` to a concrete `Behavior V`. -/
def LBV.eval (r : LBV B π) : Behavior V :=
  (∑ i : Fin (B.numBases π), r.baseCoeff i • B.base π i) +
    (∑ j : Fin (B.numPeriods π), r.periodCoeff j • B.period π j)

theorem LBV.eval_def (r : LBV B π) :
    r.eval = (∑ i : Fin (B.numBases π), r.baseCoeff i • B.base π i) +
      (∑ j : Fin (B.numPeriods π), r.periodCoeff j • B.period π j) := by rfl

theorem LBV.eval_apply (r : LBV B π) (η : TwoType V) (π' : OneType V) :
    r.eval η π' =
      (∑ i : Fin (B.numBases π), r.baseCoeff i * B.base π i η π') +
        (∑ j : Fin (B.numPeriods π), r.periodCoeff j * B.period π j η π') := by
  simp [LBV.eval_def]

@[simp] theorem LBV.eval_zero : (0 : LBV B π).eval = 0 := by simp [LBV.eval_def]

@[simp] theorem LBV.eval_add (r s : LBV B π) : (r + s).eval = r.eval + s.eval := by
  funext η π'
  simp only [LBV.eval_apply, LBV.add_baseCoeff, LBV.add_periodCoeff, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]; omega

@[simp] theorem LBV.eval_smul (n : ℕ) (r : LBV B π) : (n • r).eval = n • r.eval := by
  funext η π'; simp [LBV.eval_apply, Finset.mul_sum, mul_add, mul_assoc]

@[simp] theorem LBV.eval_sum {ι : Type*} (s : Finset ι) (f : ι → LBV B π) :
    (∑ a ∈ s, f a).eval = ∑ a ∈ s, (f a).eval := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Every base-unit `LBV` at a conformant 1-type evaluates to a conformant behavior. -/
theorem LBV.eval_mem_conformantBehaviors_of_isBaseUnit (hπ : nf.IsConformantOneType π)
    {r : LBV B π} (hr : r.IsBaseUnit) : r.eval ∈ nf.conformantBehaviors π := by
  rw [B.represents π hπ, Set.mem_iUnion]
  obtain ⟨i, hi, hrest⟩ := (LBV.isBaseUnit_iff_exists_unique r).mp hr
  refine ⟨i, (Presburger.mem_linearSet_iff).mpr
    ⟨∑ j : Fin (B.numPeriods π), r.periodCoeff j • B.period π j, ?_, ?_⟩⟩
  · exact AddSubmonoid.sum_mem _ fun j _ ↦
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))) _
  · rw [LBV.eval_def]; congr 1
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ r.baseCoeff k • B.base π k)
      (Finset.mem_univ i), hi, one_smul]
    have hzero : ∑ k ∈ Finset.univ.erase i, r.baseCoeff k • B.base π k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hrest k (Finset.mem_erase.mp hk).1, zero_smul]
    rw [hzero, add_zero]

/-- Every conformant behavior at a conformant 1-type is the evaluation of some base-unit `LBV`. -/
theorem LBV.exists_baseUnit_eval_eq_of_mem_conformantBehaviors (hπ : nf.IsConformantOneType π)
    {β : Behavior V} (hβ : β ∈ nf.conformantBehaviors π) :
    ∃ r : LBV B π, r.IsBaseUnit ∧ r.eval = β := by
  rw [B.represents π hπ, Set.mem_iUnion] at hβ
  obtain ⟨i, hi⟩ := hβ
  obtain ⟨c, hβeq⟩ := (Presburger.mem_linearSet_iff_exists_finsupp _ _ _).mp hi
  classical
  let P : Finset (Behavior V) := Finset.univ.image (B.period π)
  have hrep : ∀ p : P, ∃ j : Fin (B.numPeriods π), B.period π j = p.1 := fun p ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp p.2; exact ⟨j, hj⟩
  choose idx hidx using hrep
  let coeff : Fin (B.numPeriods π) → ℕ := fun j ↦ ∑ p : P, if idx p = j then c p else 0
  let r : LBV B π := ⟨fun k ↦ if k = i then 1 else 0, coeff⟩
  refine ⟨r, (LBV.isBaseUnit_iff_exists_unique r).mpr
    ⟨i, by simp [r], fun j hj ↦ by simp [r, hj]⟩, ?_⟩
  rw [hβeq, LBV.eval_def]; congr 1
  · simp [r]
  · funext η π'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, r, coeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hstep :
        ∑ j : Fin (B.numPeriods π), (if idx p = j then c p else 0) * B.period π j η π' =
        c p * B.period π (idx p) η π' := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (idx p))]; simp only [↓reduceIte]
      have hzero : ∑ j ∈ Finset.univ.erase (idx p),
          (if idx p = j then c p else 0) * B.period π j η π' = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
      rw [hzero, add_zero]
    rw [hstep, hidx p]

/-- Every homogeneously valid `LBV` evaluates into `B.homoBehaviors π`. -/
theorem LBV.eval_mem_homoBehaviors_of_isHomoValid {r : LBV B π} (hr : r.IsHomoValid) :
    r.eval ∈ B.homoBehaviors π := by
  rw [BehaviorBasis.mem_homoBehaviors_iff, Presburger.mem_homoLinearSet_iff, LBV.eval_def]
  have hzero : ∑ i : Fin (B.numBases π), r.baseCoeff i • B.base π i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hr i, zero_smul]
  rw [hzero, zero_add]
  exact AddSubmonoid.sum_mem _ fun j _ ↦
    AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))) _

end LBVApi

/-- A global behavior vector (`GBV`) relative to a behavior basis `B`. -/
@[ext]
structure GBV (B : BehaviorBasis nf) where
  /-- The local behavior vector slice for each 1-type. -/
  slice : (π : OneType V) → LBV B π

/-- Zero global behavior vector. -/
instance GBV.instZero (B : BehaviorBasis nf) : Zero (GBV B) := ⟨⟨fun _ ↦ 0⟩⟩

/-- Coordinatewise addition of global behavior vectors. -/
instance GBV.instAdd (B : BehaviorBasis nf) : Add (GBV B) where
  add g₁ g₂ := ⟨fun π ↦ g₁.slice π + g₂.slice π⟩

/-- Coordinatewise natural-number scalar multiplication of global behavior vectors. -/
instance GBV.instSMulNat (B : BehaviorBasis nf) : SMul ℕ (GBV B) where
  smul n g := ⟨fun π ↦ n • g.slice π⟩

/-- Additive commutative monoid structure on global behavior vectors. -/
instance GBV.instAddCommMonoid (B : BehaviorBasis nf) : AddCommMonoid (GBV B) where
  add_assoc _ _ _ := by ext π i <;> exact Nat.add_assoc _ _ _
  zero_add _ := by ext π i <;> exact Nat.zero_add _
  add_zero _ := by ext π i <;> exact Nat.add_zero _
  add_comm _ _ := by ext π i <;> exact Nat.add_comm _ _
  nsmul n g := n • g
  nsmul_zero _ := by ext π i <;> exact Nat.zero_mul _
  nsmul_succ n _ := by ext π i <;> exact Nat.succ_mul n _

section GBVApi

variable {B : BehaviorBasis nf}

@[simp] theorem GBV.zero_slice (π : OneType V) : (0 : GBV B).slice π = 0 := by rfl

@[simp] theorem GBV.add_slice (g₁ g₂ : GBV B) (π : OneType V) :
    (g₁ + g₂).slice π = g₁.slice π + g₂.slice π := by rfl

@[simp] theorem GBV.smul_slice (n : ℕ) (g : GBV B) (π : OneType V) :
    (n • g).slice π = n • g.slice π := by rfl

/-- Total base-coefficient count of a global behavior vector at 1-type `π`. -/
def GBV.baseSizeAt (g : GBV B) (π : OneType V) : ℕ :=
  ∑ i : Fin (B.numBases π), (g.slice π).baseCoeff i

theorem GBV.baseSizeAt_def (g : GBV B) (π : OneType V) :
    g.baseSizeAt π = ∑ i : Fin (B.numBases π), (g.slice π).baseCoeff i := by rfl

@[simp] theorem GBV.baseSizeAt_zero (π : OneType V) : (0 : GBV B).baseSizeAt π = 0 := by
  simp [GBV.baseSizeAt_def]

@[simp] theorem GBV.baseSizeAt_add (g₁ g₂ : GBV B) (π : OneType V) :
    (g₁ + g₂).baseSizeAt π = g₁.baseSizeAt π + g₂.baseSizeAt π := by
  simp [GBV.baseSizeAt_def, Finset.sum_add_distrib]

/-- Total number of base-behavior occurrences summed over all conformant 1-types. -/
def GBV.baseSize (g : GBV B) : ℕ := ∑ π ∈ nf.conformantOneTypes, g.baseSizeAt π

theorem GBV.baseSize_def (g : GBV B) :
    g.baseSize = ∑ π ∈ nf.conformantOneTypes, g.baseSizeAt π := by rfl

@[simp] theorem GBV.baseSize_zero : (0 : GBV B).baseSize = 0 := by simp [GBV.baseSize_def]

@[simp] theorem GBV.baseSize_add (g₁ g₂ : GBV B) :
    (g₁ + g₂).baseSize = g₁.baseSize + g₂.baseSize := by
  simp [GBV.baseSize_def, Finset.sum_add_distrib]

/-- Total ℓ¹-size of a global behavior vector over all conformant 1-types. -/
def GBV.size (g : GBV B) : ℕ :=
  ∑ π ∈ nf.conformantOneTypes,
    ((∑ i : Fin (B.numBases π), (g.slice π).baseCoeff i) +
      (∑ j : Fin (B.numPeriods π), (g.slice π).periodCoeff j))

theorem GBV.size_def (g : GBV B) :
    g.size = ∑ π ∈ nf.conformantOneTypes,
      ((∑ i : Fin (B.numBases π), (g.slice π).baseCoeff i) +
        (∑ j : Fin (B.numPeriods π), (g.slice π).periodCoeff j)) := by rfl

@[simp] theorem GBV.size_zero : (0 : GBV B).size = 0 := by simp [GBV.size_def]

@[simp] theorem GBV.size_add (g₁ g₂ : GBV B) : (g₁ + g₂).size = g₁.size + g₂.size := by
  simp only [GBV.size_def, GBV.add_slice, LBV.add_baseCoeff, LBV.add_periodCoeff,
    Finset.sum_add_distrib]; omega

/-- The base size of a global behavior vector never exceeds its total size. -/
theorem GBV.baseSize_le_size (g : GBV B) : g.baseSize ≤ g.size := by
  rw [GBV.baseSize_def, GBV.size_def]
  exact Finset.sum_le_sum fun π _ ↦ by rw [GBV.baseSizeAt_def]; exact Nat.le_add_right _ _

/-- `g` incorporates a base behavior of `π` if some base coefficient is positive. -/
def GBV.IncorporatesBase (g : GBV B) (π : OneType V) : Prop :=
  ∃ i : Fin (B.numBases π), 0 < (g.slice π).baseCoeff i

theorem GBV.incorporatesBase_def (g : GBV B) (π : OneType V) :
    g.IncorporatesBase π = ∃ i : Fin (B.numBases π), 0 < (g.slice π).baseCoeff i := by rfl

theorem GBV.incorporatesBase_iff (g : GBV B) (π : OneType V) :
    g.IncorporatesBase π ↔ ∃ i : Fin (B.numBases π), 0 < (g.slice π).baseCoeff i := Iff.rfl

theorem GBV.incorporatesBase_iff_baseSizeAt_pos (g : GBV B) (π : OneType V) :
    g.IncorporatesBase π ↔ 0 < g.baseSizeAt π := by
  rw [GBV.incorporatesBase_iff, GBV.baseSizeAt_def, Finset.sum_pos_iff_of_nonneg]
  · simp
  · intro _ _; exact Nat.zero_le _

/-- `g` incorporates a period behavior of `π` if some period coefficient is positive. -/
def GBV.IncorporatesPeriod (g : GBV B) (π : OneType V) : Prop :=
  ∃ j : Fin (B.numPeriods π), 0 < (g.slice π).periodCoeff j

theorem GBV.incorporatesPeriod_def (g : GBV B) (π : OneType V) :
    g.IncorporatesPeriod π = ∃ j : Fin (B.numPeriods π), 0 < (g.slice π).periodCoeff j := by rfl

theorem GBV.incorporatesPeriod_iff (g : GBV B) (π : OneType V) :
    g.IncorporatesPeriod π ↔ ∃ j : Fin (B.numPeriods π), 0 < (g.slice π).periodCoeff j := Iff.rfl

/-- `g` incorporates 1-type `π` if it incorporates a base or period behavior of `π`. -/
def GBV.IncorporatesOneType (g : GBV B) (π : OneType V) : Prop :=
  g.IncorporatesBase π ∨ g.IncorporatesPeriod π

theorem GBV.incorporatesOneType_def (g : GBV B) (π : OneType V) :
    g.IncorporatesOneType π = (g.IncorporatesBase π ∨ g.IncorporatesPeriod π) := by rfl

theorem GBV.incorporatesOneType_iff (g : GBV B) (π : OneType V) :
    g.IncorporatesOneType π ↔ g.IncorporatesBase π ∨ g.IncorporatesPeriod π := Iff.rfl

/-- `g` incorporates 2-type `η` from `π₁` to `π₂` if `(g.slice π₁).eval η π₂ > 0`. -/
def GBV.IncorporatesTwoType (g : GBV B) (π₁ : OneType V) (η : TwoType V) (π₂ : OneType V) :
    Prop := 0 < (g.slice π₁).eval η π₂

theorem GBV.incorporatesTwoType_def (g : GBV B) (π₁ : OneType V) (η : TwoType V)
    (π₂ : OneType V) : g.IncorporatesTwoType π₁ η π₂ = (0 < (g.slice π₁).eval η π₂) := by rfl

theorem GBV.incorporatesTwoType_iff (g : GBV B) (π₁ : OneType V) (η : TwoType V)
    (π₂ : OneType V) : g.IncorporatesTwoType π₁ η π₂ ↔ 0 < (g.slice π₁).eval η π₂ := Iff.rfl

/-! ### 3. Overapproximation Constraints on Global Behavior Vectors -/

/-- Aggregate connection count from `π₁` along `η` to `π₂` induced by `g`. -/
def GBV.sumCon (g : GBV B) (π₁ : OneType V) (η : TwoType V) (π₂ : OneType V) : ℕ :=
  (g.slice π₁).eval η π₂

theorem GBV.sumCon_def (g : GBV B) (π₁ : OneType V) (η : TwoType V) (π₂ : OneType V) :
    g.sumCon π₁ η π₂ = (g.slice π₁).eval η π₂ := by rfl

@[simp] theorem GBV.sumCon_zero (π₁ : OneType V) (η : TwoType V) (π₂ : OneType V) :
    (0 : GBV B).sumCon π₁ η π₂ = 0 := by simp [GBV.sumCon_def]

@[simp] theorem GBV.sumCon_add (g₁ g₂ : GBV B) (π₁ : OneType V) (η : TwoType V)
    (π₂ : OneType V) :
    (g₁ + g₂).sumCon π₁ η π₂ = g₁.sumCon π₁ η π₂ + g₂.sumCon π₁ η π₂ := by simp [GBV.sumCon_def]

/-- Edge-matching constraint on a global behavior vector. -/
def GBV.SatisfiesMatch (g : GBV B) : Prop :=
  ∀ π₁ ∈ nf.conformantOneTypes, ∀ π₂ ∈ nf.conformantOneTypes,
    ∀ η ∈ nf.conformantTwoTypes π₁ π₂, g.sumCon π₁ η π₂ = g.sumCon π₂ η.dual π₁

theorem GBV.satisfiesMatch_def (g : GBV B) :
    g.SatisfiesMatch = (∀ π₁ ∈ nf.conformantOneTypes, ∀ π₂ ∈ nf.conformantOneTypes,
      ∀ η ∈ nf.conformantTwoTypes π₁ π₂, g.sumCon π₁ η π₂ = g.sumCon π₂ η.dual π₁) := by rfl

theorem GBV.satisfiesMatch_iff (g : GBV B) :
    g.SatisfiesMatch ↔ ∀ π₁ ∈ nf.conformantOneTypes, ∀ π₂ ∈ nf.conformantOneTypes,
      ∀ η ∈ nf.conformantTwoTypes π₁ π₂, g.sumCon π₁ η π₂ = g.sumCon π₂ η.dual π₁ := Iff.rfl

theorem GBV.SatisfiesMatch.zero : (0 : GBV B).SatisfiesMatch := fun _ _ _ _ _ _ ↦ by simp

theorem GBV.SatisfiesMatch.add {g₁ g₂ : GBV B}
    (h₁ : g₁.SatisfiesMatch) (h₂ : g₂.SatisfiesMatch) : (g₁ + g₂).SatisfiesMatch :=
  fun π₁ hπ₁ π₂ hπ₂ η hη ↦ by
    rw [GBV.sumCon_add, GBV.sumCon_add, h₁ π₁ hπ₁ π₂ hπ₂ η hη, h₂ π₁ hπ₁ π₂ hπ₂ η hη]

/-- Structural consistency: any incorporated period of a conformant 1-type has a base. -/
def GBV.SatisfiesStructCon (g : GBV B) : Prop :=
  ∀ π ∈ nf.conformantOneTypes, g.IncorporatesPeriod π → g.IncorporatesBase π

theorem GBV.satisfiesStructCon_def (g : GBV B) :
    g.SatisfiesStructCon =
      (∀ π ∈ nf.conformantOneTypes, g.IncorporatesPeriod π → g.IncorporatesBase π) := by rfl

theorem GBV.satisfiesStructCon_iff (g : GBV B) :
    g.SatisfiesStructCon ↔
      ∀ π ∈ nf.conformantOneTypes, g.IncorporatesPeriod π → g.IncorporatesBase π := Iff.rfl

/-- Weighted unary-cardinality sum of an atomic GCC evaluated on a global behavior vector. -/
def GBV.evalAtomicGCCSum (g : GBV B) (a : AtomicGCC V) : ℤ :=
  (a.terms.map fun p ↦
    p.1 * ((∑ π ∈ nf.conformantOneTypes.filter (fun π ↦ π p.2 = true), g.baseSizeAt π) : ℤ)).sum

theorem GBV.evalAtomicGCCSum_def (g : GBV B) (a : AtomicGCC V) :
    g.evalAtomicGCCSum a = (a.terms.map fun p ↦
      p.1 * ((∑ π ∈ nf.conformantOneTypes.filter (fun π ↦ π p.2 = true),
        g.baseSizeAt π) : ℤ)).sum := by rfl

/-- Computable Boolean evaluation of a global cardinality constraint on a GBV. -/
def GBV.evalGCCBool (g : GBV B) : GCC V → Bool
  | .atom a => decide (g.evalAtomicGCCSum a ≤ a.rhs)
  | .top => true
  | .neg c => !(g.evalGCCBool c)
  | .and c₁ c₂ => g.evalGCCBool c₁ && g.evalGCCBool c₂

@[simp] theorem GBV.evalGCCBool_atom (g : GBV B) (a : AtomicGCC V) :
    g.evalGCCBool (.atom a) = decide (g.evalAtomicGCCSum a ≤ a.rhs) := by rfl

@[simp] theorem GBV.evalGCCBool_top (g : GBV B) :
    g.evalGCCBool .top = true := by rfl

@[simp] theorem GBV.evalGCCBool_neg (g : GBV B) (c : GCC V) :
    g.evalGCCBool (.neg c) = !(g.evalGCCBool c) := by rfl

@[simp] theorem GBV.evalGCCBool_and (g : GBV B) (c₁ c₂ : GCC V) :
    g.evalGCCBool (.and c₁ c₂) = (g.evalGCCBool c₁ && g.evalGCCBool c₂) := by rfl

/-- Satisfaction of a global cardinality constraint by a GBV. -/
def GBV.SatisfiesGCC (g : GBV B) (gcc : GCC V) : Prop := g.evalGCCBool gcc = true

theorem GBV.satisfiesGCC_def (g : GBV B) (gcc : GCC V) :
    g.SatisfiesGCC gcc = (g.evalGCCBool gcc = true) := by rfl

theorem GBV.satisfiesGCC_iff (g : GBV B) (gcc : GCC V) :
    g.SatisfiesGCC gcc ↔ g.evalGCCBool gcc = true := Iff.rfl

@[simp] theorem GBV.satisfiesGCC_atom (g : GBV B) (a : AtomicGCC V) :
    g.SatisfiesGCC (.atom a) ↔ g.evalAtomicGCCSum a ≤ a.rhs := by
  simp [GBV.SatisfiesGCC]

@[simp] theorem GBV.satisfiesGCC_top (g : GBV B) : g.SatisfiesGCC .top := by
  simp [GBV.SatisfiesGCC]

@[simp] theorem GBV.satisfiesGCC_bot (g : GBV B) : ¬g.SatisfiesGCC GCC.bot := by
  simp [GCC.bot_def, GBV.SatisfiesGCC]

@[simp] theorem GBV.satisfiesGCC_neg (g : GBV B) (c : GCC V) :
    g.SatisfiesGCC (.neg c) ↔ ¬g.SatisfiesGCC c := by simp [GBV.SatisfiesGCC]

@[simp] theorem GBV.satisfiesGCC_and (g : GBV B) (c₁ c₂ : GCC V) :
    g.SatisfiesGCC (.and c₁ c₂) ↔ g.SatisfiesGCC c₁ ∧ g.SatisfiesGCC c₂ := by
  simp [GBV.SatisfiesGCC]

@[simp] theorem GBV.satisfiesGCC_or (g : GBV B) (c₁ c₂ : GCC V) :
    g.SatisfiesGCC (c₁.or c₂) ↔ g.SatisfiesGCC c₁ ∨ g.SatisfiesGCC c₂ := by
  simp [GCC.or_def, not_and, Classical.or_iff_not_imp_left]

@[simp] theorem GBV.satisfiesGCC_imp (g : GBV B) (c₁ c₂ : GCC V) :
    g.SatisfiesGCC (c₁.imp c₂) ↔ (g.SatisfiesGCC c₁ → g.SatisfiesGCC c₂) := by
  simp [GCC.imp_def, imp_iff_not_or]

@[simp] theorem GBV.satisfiesGCC_iff_op (g : GBV B) (c₁ c₂ : GCC V) :
    g.SatisfiesGCC (c₁.iff c₂) ↔ (g.SatisfiesGCC c₁ ↔ g.SatisfiesGCC c₂) := by
  simp [GCC.iff_def, iff_iff_implies_and_implies]

/-- Full overapproximation constraint on a global behavior vector. -/
def GBV.SatisfiesOverapprox (g : GBV B) (gcc : GCC V) : Prop :=
  g.SatisfiesMatch ∧ g.SatisfiesStructCon ∧ g.SatisfiesGCC gcc

theorem GBV.satisfiesOverapprox_def (g : GBV B) (gcc : GCC V) :
    g.SatisfiesOverapprox gcc =
      (g.SatisfiesMatch ∧ g.SatisfiesStructCon ∧ g.SatisfiesGCC gcc) := by rfl

theorem GBV.satisfiesOverapprox_iff (g : GBV B) (gcc : GCC V) :
    g.SatisfiesOverapprox gcc ↔
      g.SatisfiesMatch ∧ g.SatisfiesStructCon ∧ g.SatisfiesGCC gcc := Iff.rfl

end GBVApi

end BehaviorVectors

/-! ### 4. Decomposed Structures (`DStructure`) and GBV Realization -/

/-- A decomposed multigraph structure (D-structure) over vocabulary `V` with concrete vertices
`C`, phantom vertices `P`, and directed edges `E` labeled by non-null 2-types. -/
structure DStructure (V : RelVocab) (C : Type u) (P : Type v) (E : Type w) where
  /-- The 1-type assigned to each concrete or phantom vertex. -/
  oneType : C ⊕ P → OneType V
  /-- Source endpoint of each edge. -/
  src : E → C ⊕ P
  /-- Target endpoint of each edge. -/
  dst : E → C ⊕ P
  /-- The 2-type label of each edge. -/
  edgeType : E → TwoType V
  /-- Every edge carries a non-null 2-type. -/
  edgeType_nonNull : ∀ e, (edgeType e).IsNonNull
  /-- The total vertex set `C ⊕ P` is nonempty. -/
  nonempty : Nonempty (C ⊕ P)

section DStructures

variable {V : RelVocab} {C : Type u} {P : Type v} {E : Type w} (D : DStructure V C P E)

/-- An explicit `η`-edge from `u` to `v`. -/
def DStructure.IsExplicitEtaEdge (e : E) (u v : C ⊕ P) (η : TwoType V) : Prop :=
  D.src e = u ∧ D.dst e = v ∧ D.edgeType e = η

theorem DStructure.isExplicitEtaEdge_def (e : E) (u v : C ⊕ P) (η : TwoType V) :
    D.IsExplicitEtaEdge e u v η = (D.src e = u ∧ D.dst e = v ∧ D.edgeType e = η) := by rfl

theorem DStructure.isExplicitEtaEdge_iff (e : E) (u v : C ⊕ P) (η : TwoType V) :
    D.IsExplicitEtaEdge e u v η ↔ D.src e = u ∧ D.dst e = v ∧ D.edgeType e = η := Iff.rfl

/-- An implicit `η`-edge from `u` to `v` (an explicit `η.dual`-edge from `v` to `u`). -/
def DStructure.IsImplicitEtaEdge (e : E) (u v : C ⊕ P) (η : TwoType V) : Prop :=
  D.src e = v ∧ D.dst e = u ∧ D.edgeType e = η.dual

theorem DStructure.isImplicitEtaEdge_def (e : E) (u v : C ⊕ P) (η : TwoType V) :
    D.IsImplicitEtaEdge e u v η = (D.src e = v ∧ D.dst e = u ∧ D.edgeType e = η.dual) := by rfl

theorem DStructure.isImplicitEtaEdge_iff (e : E) (u v : C ⊕ P) (η : TwoType V) :
    D.IsImplicitEtaEdge e u v η ↔ D.src e = v ∧ D.dst e = u ∧ D.edgeType e = η.dual := Iff.rfl

/-- An `η`-edge from `u` to `v` (either explicit or implicit). -/
def DStructure.IsEtaEdge (e : E) (u v : C ⊕ P) (η : TwoType V) : Prop :=
  D.IsExplicitEtaEdge e u v η ∨ D.IsImplicitEtaEdge e u v η

theorem DStructure.isEtaEdge_def (e : E) (u v : C ⊕ P) (η : TwoType V) :
    D.IsEtaEdge e u v η = (D.IsExplicitEtaEdge e u v η ∨ D.IsImplicitEtaEdge e u v η) := by rfl

theorem DStructure.isEtaEdge_iff (e : E) (u v : C ⊕ P) (η : TwoType V) :
    D.IsEtaEdge e u v η ↔ D.IsExplicitEtaEdge e u v η ∨ D.IsImplicitEtaEdge e u v η := Iff.rfl

/-- Being an `η`-edge is symmetric under swapping endpoints and dualizing `η`. -/
theorem DStructure.isEtaEdge_symm_dual (e : E) (u v : C ⊕ P) (η : TwoType V) :
    D.IsEtaEdge e v u η.dual ↔ D.IsEtaEdge e u v η := by
  simp only [DStructure.isEtaEdge_iff, DStructure.isExplicitEtaEdge_iff,
    DStructure.isImplicitEtaEdge_iff, TwoType.dual_dual]
  exact or_comm

/-- Local behavior of a vertex `v` in a finite-edge D-structure `D`. -/
def DStructure.behaviorOf [Fintype E] [DecidableEq C] [DecidableEq P] (v : C ⊕ P) : Behavior V :=
  fun η π ↦
    (Finset.univ.filter fun e : E ↦
      D.src e = v ∧ D.edgeType e = η ∧ D.oneType (D.dst e) = π).card +
    (Finset.univ.filter fun e : E ↦
      D.dst e = v ∧ D.edgeType e = η.dual ∧ D.oneType (D.src e) = π).card

theorem DStructure.behaviorOf_def [Fintype E] [DecidableEq C] [DecidableEq P] (v : C ⊕ P) :
    D.behaviorOf v = fun η π ↦
      (Finset.univ.filter fun e : E ↦
        D.src e = v ∧ D.edgeType e = η ∧ D.oneType (D.dst e) = π).card +
      (Finset.univ.filter fun e : E ↦
        D.dst e = v ∧ D.edgeType e = η.dual ∧ D.oneType (D.src e) = π).card := by rfl

theorem DStructure.behaviorOf_apply [Fintype E] [DecidableEq C] [DecidableEq P]
    (v : C ⊕ P) (η : TwoType V) (π : OneType V) :
    D.behaviorOf v η π =
      (Finset.univ.filter fun e : E ↦
        D.src e = v ∧ D.edgeType e = η ∧ D.oneType (D.dst e) = π).card +
      (Finset.univ.filter fun e : E ↦
        D.dst e = v ∧ D.edgeType e = η.dual ∧ D.oneType (D.src e) = π).card := by rfl

@[simp] theorem DStructure.behaviorOf_null [Fintype E] [DecidableEq C] [DecidableEq P]
    (v : C ⊕ P) (π : OneType V) : D.behaviorOf v TwoType.null π = 0 := by
  rw [DStructure.behaviorOf_apply]
  have h1 : (Finset.univ.filter fun e : E ↦
      D.src e = v ∧ D.edgeType e = TwoType.null ∧ D.oneType (D.dst e) = π) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun e _ h ↦ (TwoType.isNonNull_iff _).mp (D.edgeType_nonNull e)
      h.2.1
  have h2 : (Finset.univ.filter fun e : E ↦
      D.dst e = v ∧ D.edgeType e = TwoType.null.dual ∧ D.oneType (D.src e) = π) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun e _ h ↦ by
      rw [TwoType.dual_null] at h; exact (TwoType.isNonNull_iff _).mp (D.edgeType_nonNull e) h.2.1
  rw [h1, h2]; rfl

/-- A D-structure is phantomless if its phantom vertex set `P` is empty. -/
def DStructure.IsPhantomless (_ : DStructure V C P E) : Prop := IsEmpty P

theorem DStructure.isPhantomless_def : D.IsPhantomless = IsEmpty P := by rfl

theorem DStructure.isPhantomless_iff : D.IsPhantomless ↔ IsEmpty P := Iff.rfl

/-- A D-structure is asymmetric if every edge carries an asymmetric 2-type. -/
def DStructure.IsAsymmetric : Prop := ∀ e : E, (D.edgeType e).IsAsymmetric

theorem DStructure.isAsymmetric_def : D.IsAsymmetric = ∀ e : E, (D.edgeType e).IsAsymmetric := by
  rfl

theorem DStructure.isAsymmetric_iff : D.IsAsymmetric ↔ ∀ e : E, (D.edgeType e).IsAsymmetric :=
  Iff.rfl

/-- A D-structure has no self-loops if every edge has distinct source and target. -/
def DStructure.HasNoSelfLoops : Prop := ∀ e : E, D.src e ≠ D.dst e

theorem DStructure.hasNoSelfLoops_def : D.HasNoSelfLoops = ∀ e : E, D.src e ≠ D.dst e := by rfl

theorem DStructure.hasNoSelfLoops_iff : D.HasNoSelfLoops ↔ ∀ e : E, D.src e ≠ D.dst e := Iff.rfl

/-- A D-structure has no multi-edges if parallel edges between an unordered pair coincide. -/
def DStructure.HasNoMultiEdges : Prop :=
  ∀ e₁ e₂ : E, ((D.src e₁ = D.src e₂ ∧ D.dst e₁ = D.dst e₂) ∨
    (D.src e₁ = D.dst e₂ ∧ D.dst e₁ = D.src e₂)) → e₁ = e₂

theorem DStructure.hasNoMultiEdges_def :
    D.HasNoMultiEdges = (∀ e₁ e₂ : E, ((D.src e₁ = D.src e₂ ∧ D.dst e₁ = D.dst e₂) ∨
      (D.src e₁ = D.dst e₂ ∧ D.dst e₁ = D.src e₂)) → e₁ = e₂) := by rfl

theorem DStructure.hasNoMultiEdges_iff :
    D.HasNoMultiEdges ↔ ∀ e₁ e₂ : E, ((D.src e₁ = D.src e₂ ∧ D.dst e₁ = D.dst e₂) ∨
      (D.src e₁ = D.dst e₂ ∧ D.dst e₁ = D.src e₂)) → e₁ = e₂ := Iff.rfl

/-- Realization of a global behavior vector by a finite loopless structure `G`. -/
def FinStructure.RealizesGBV {nf : NormalFormGP2 V} {α : Type u}
    [Fintype α] [DecidableEq α] (B : BehaviorBasis nf) (G : FinStructure V α) (g : GBV B) :
    Prop :=
  ∃ rep : (π : OneType V) → α → LBV B π,
    (∀ v : α, nf.IsConformantOneType (G.oneTypeOf v)) ∧
    (∀ v : α, (rep (G.oneTypeOf v) v).IsBaseUnit ∧
      G.behaviorOf v = (rep (G.oneTypeOf v) v).eval) ∧
    ∀ π ∈ nf.conformantOneTypes,
      g.slice π = ∑ v ∈ Finset.univ.filter (fun u : α ↦ G.oneTypeOf u = π), rep π v

theorem FinStructure.realizesGBV_def {nf : NormalFormGP2 V} {α : Type u}
    [Fintype α] [DecidableEq α] (B : BehaviorBasis nf) (G : FinStructure V α) (g : GBV B) :
    G.RealizesGBV B g = (∃ rep : (π : OneType V) → α → LBV B π,
      (∀ v : α, nf.IsConformantOneType (G.oneTypeOf v)) ∧
      (∀ v : α, (rep (G.oneTypeOf v) v).IsBaseUnit ∧
        G.behaviorOf v = (rep (G.oneTypeOf v) v).eval) ∧
      ∀ π ∈ nf.conformantOneTypes,
        g.slice π = ∑ v ∈ Finset.univ.filter (fun u : α ↦ G.oneTypeOf u = π), rep π v) := by rfl

theorem FinStructure.realizesGBV_iff {nf : NormalFormGP2 V} {α : Type u}
    [Fintype α] [DecidableEq α] (B : BehaviorBasis nf) (G : FinStructure V α) (g : GBV B) :
    G.RealizesGBV B g ↔ ∃ rep : (π : OneType V) → α → LBV B π,
      (∀ v : α, nf.IsConformantOneType (G.oneTypeOf v)) ∧
      (∀ v : α, (rep (G.oneTypeOf v) v).IsBaseUnit ∧
        G.behaviorOf v = (rep (G.oneTypeOf v) v).eval) ∧
      ∀ π ∈ nf.conformantOneTypes,
        g.slice π = ∑ v ∈ Finset.univ.filter (fun u : α ↦ G.oneTypeOf u = π), rep π v := Iff.rfl

/-- Realization of a global behavior vector by a finite D-structure `D`. -/
def DStructure.RealizesGBV {nf : NormalFormGP2 V}
    [Fintype C] [Fintype P] [Fintype E] [DecidableEq C] [DecidableEq P]
    (B : BehaviorBasis nf) (g : GBV B) : Prop :=
  ∃ rep : (π : OneType V) → (C ⊕ P) → LBV B π,
    (∀ v : C ⊕ P, nf.IsConformantOneType (D.oneType v)) ∧
    (∀ c : C, (rep (D.oneType (Sum.inl c)) (Sum.inl c)).IsBaseUnit) ∧
    (∀ p : P, (rep (D.oneType (Sum.inr p)) (Sum.inr p)).IsHomoValid) ∧
    (∀ v : C ⊕ P, D.behaviorOf v = (rep (D.oneType v) v).eval) ∧
    ∀ π ∈ nf.conformantOneTypes,
      g.slice π = ∑ v ∈ Finset.univ.filter (fun u : C ⊕ P ↦ D.oneType u = π), rep π v

theorem DStructure.realizesGBV_def {nf : NormalFormGP2 V}
    [Fintype C] [Fintype P] [Fintype E] [DecidableEq C] [DecidableEq P]
    (B : BehaviorBasis nf) (g : GBV B) :
    D.RealizesGBV B g = (∃ rep : (π : OneType V) → (C ⊕ P) → LBV B π,
      (∀ v : C ⊕ P, nf.IsConformantOneType (D.oneType v)) ∧
      (∀ c : C, (rep (D.oneType (Sum.inl c)) (Sum.inl c)).IsBaseUnit) ∧
      (∀ p : P, (rep (D.oneType (Sum.inr p)) (Sum.inr p)).IsHomoValid) ∧
      (∀ v : C ⊕ P, D.behaviorOf v = (rep (D.oneType v) v).eval) ∧
      ∀ π ∈ nf.conformantOneTypes,
        g.slice π = ∑ v ∈ Finset.univ.filter (fun u : C ⊕ P ↦ D.oneType u = π), rep π v) := by
  rfl

theorem DStructure.realizesGBV_iff {nf : NormalFormGP2 V}
    [Fintype C] [Fintype P] [Fintype E] [DecidableEq C] [DecidableEq P]
    (B : BehaviorBasis nf) (g : GBV B) :
    D.RealizesGBV B g ↔ ∃ rep : (π : OneType V) → (C ⊕ P) → LBV B π,
      (∀ v : C ⊕ P, nf.IsConformantOneType (D.oneType v)) ∧
      (∀ c : C, (rep (D.oneType (Sum.inl c)) (Sum.inl c)).IsBaseUnit) ∧
      (∀ p : P, (rep (D.oneType (Sum.inr p)) (Sum.inr p)).IsHomoValid) ∧
      (∀ v : C ⊕ P, D.behaviorOf v = (rep (D.oneType v) v).eval) ∧
      ∀ π ∈ nf.conformantOneTypes,
        g.slice π = ∑ v ∈ Finset.univ.filter (fun u : C ⊕ P ↦ D.oneType u = π), rep π v :=
  Iff.rfl

/-- If `D` realizes `g`, then `g.baseSizeAt π` counts concrete vertices of `D` with 1-type `π`. -/
theorem DStructure.RealizesGBV.baseSizeAt_eq_card {nf : NormalFormGP2 V}
    [Fintype C] [Fintype P] [Fintype E] [DecidableEq C] [DecidableEq P]
    {B : BehaviorBasis nf} {D : DStructure V C P E} {g : GBV B}
    (h : D.RealizesGBV B g) {π : OneType V} (hπ : π ∈ nf.conformantOneTypes) :
    g.baseSizeAt π = (Finset.univ.filter fun c : C ↦ D.oneType (Sum.inl c) = π).card := by
  rcases h with ⟨rep, _, hC, hP, _, hslice⟩
  rw [GBV.baseSizeAt_def, hslice π hπ]; simp_rw [LBV.sum_baseCoeff]; rw [Finset.sum_comm]
  have hsum :
      ∑ v ∈ Finset.univ.filter (fun u : C ⊕ P ↦ D.oneType u = π),
        ∑ i : Fin (B.numBases π), (rep π v).baseCoeff i =
      ∑ v ∈ Finset.univ.filter (fun u : C ⊕ P ↦ D.oneType u = π),
        match v with | Sum.inl _ => 1 | Sum.inr _ => 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvπ : D.oneType v = π := (Finset.mem_filter.mp hv).2
    cases v with
    | inl c => subst hvπ; exact (LBV.isBaseUnit_iff _).mp (hC c)
    | inr p => subst hvπ; exact Finset.sum_eq_zero fun i _ ↦ hP p i
  rw [hsum, Finset.sum_filter, Fintype.sum_sum_type]
  have hPzero : ∑ p : P, (if D.oneType (Sum.inr p) = π then (0 : ℕ) else 0) = 0 := by simp
  rw [hPzero, add_zero, Finset.card_filter]

/-- If `D` realizes `g`, then `g.baseSize` equals the total number of concrete vertices in `D`. -/
theorem DStructure.RealizesGBV.baseSize_eq_card {nf : NormalFormGP2 V}
    [Fintype C] [Fintype P] [Fintype E] [DecidableEq C] [DecidableEq P]
    {B : BehaviorBasis nf} {D : DStructure V C P E} {g : GBV B}
    (h : D.RealizesGBV B g) :
    g.baseSize = Fintype.card C := by
  have hconf : ∀ c : C, D.oneType (Sum.inl c) ∈ nf.conformantOneTypes := by
    rcases h with ⟨_, hOne, _⟩
    intro c
    exact (NormalFormGP2.mem_conformantOneTypes nf _).mpr (hOne (Sum.inl c))
  rw [GBV.baseSize_def]
  have hsum :
      ∑ π ∈ nf.conformantOneTypes, g.baseSizeAt π =
      ∑ π ∈ nf.conformantOneTypes,
        (Finset.univ.filter fun c : C ↦ D.oneType (Sum.inl c) = π).card :=
    Finset.sum_congr rfl fun π hπ ↦ h.baseSizeAt_eq_card hπ
  rw [hsum, Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_true_of_mem (fun c _ ↦ hconf c), Finset.card_univ]

end DStructures

/-! ### 5. Concrete Non-Vacuity Example -/

/-- A vocabulary with one unary relation symbol and no binary relation symbols. -/
def exampleVocab : RelVocab := ⟨1, 0⟩

theorem exampleVocab_def : exampleVocab = ⟨1, 0⟩ := by rfl

/-- Normal-form $\mathrm{GP}^2$ sentence over `exampleVocab` requiring `U₀(x)` everywhere. -/
def exampleNormalForm : NormalFormGP2 exampleVocab where
  qfPart := Pres2Formula.unary ⟨0, by decide⟩ Var2.x
  qfPart_qf := trivial
  qfPart_vars := Finset.Subset.refl _
  guardedRules := []
  guardedRules_qf := by simp
  countingRules := []

theorem exampleNormalForm_def :
    exampleNormalForm =
      { qfPart := Pres2Formula.unary ⟨0, by decide⟩ Var2.x
        qfPart_qf := trivial
        qfPart_vars := Finset.Subset.refl _
        guardedRules := []
        guardedRules_qf := by simp
        countingRules := [] } := by rfl

/-- The unique conformant 1-type of `exampleNormalForm`. -/
def exampleOneType : OneType exampleVocab := fun _ ↦ true

theorem exampleOneType_def : exampleOneType = fun _ ↦ true := by rfl

private lemma exampleTwoType_eq_null (η : TwoType exampleVocab) : η = TwoType.null := by
  ext r <;> exact r.elim0

private lemma exampleBehavior_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (G : FinStructure exampleVocab α) (v : α) : G.behaviorOf v = 0 := by
  funext η π; rw [exampleTwoType_eq_null η, FinStructure.behaviorOf_null]; rfl

/-- A 1-vertex structure over `exampleVocab` where the unary relation holds. -/
def exampleSingletonStructure : FinStructure exampleVocab (Fin 1) where
  unary _ _ := true
  binary r _ _ := r.elim0
  loopless r _ := r.elim0

theorem exampleSingletonStructure_def :
    exampleSingletonStructure =
      { unary := fun _ _ ↦ true
        binary := fun r _ _ ↦
          absurd (r.isLt.trans_eq (by rw [exampleVocab_def])) (Nat.not_lt_zero r.1)
        loopless := fun r _ ↦
          absurd (r.isLt.trans_eq (by rw [exampleVocab_def])) (Nat.not_lt_zero r.1) } := by rfl

/-- `exampleOneType` is conformant for `exampleNormalForm`. -/
theorem exampleOneType_isConformant : exampleNormalForm.IsConformantOneType exampleOneType := by
  rfl

/-- The conformant behaviors of `exampleNormalForm` at `exampleOneType` consist solely of `0`. -/
theorem exampleNormalForm_conformantBehaviors :
    exampleNormalForm.conformantBehaviors exampleOneType = {0} := by
  ext β; simp only [NormalFormGP2.mem_conformantBehaviors_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, G, v, _, hβ, _, _, _⟩; rw [← hβ, exampleBehavior_eq_zero]
  · intro hβ; subst hβ
    refine ⟨1, by decide, exampleSingletonStructure, 0, ?_,
      exampleBehavior_eq_zero exampleSingletonStructure 0, ?_, ?_, fun _ _ _ ↦ Or.inl
      (exampleTwoType_eq_null _)⟩
    · funext u; simp [exampleSingletonStructure, exampleOneType]
    · refine ⟨?_, fun _ hp ↦ by simp [exampleNormalForm] at hp,
        fun _ hr ↦ by simp [exampleNormalForm] at hr⟩
      change (Pres2Formula.unary ⟨0, by decide⟩ Var2.x).Satisfies
        exampleSingletonStructure (fun _ ↦ 0)
      rw [Pres2Formula.satisfies_unary]; rfl
    · intro u
      have hu : exampleSingletonStructure.oneTypeOf u = exampleOneType := by
        funext i; simp [exampleSingletonStructure, exampleOneType]
      rw [hu]; exact exampleOneType_isConformant

/-- Explicit behavior basis for `exampleNormalForm` with one base (`0`) and zero periods. -/
def exampleBehaviorBasis : BehaviorBasis exampleNormalForm where
  numBases _ := 1
  base _ _ := 0
  numPeriods _ := 0
  period _ j := j.elim0
  period_ne_zero _ j := j.elim0
  represents π hπ := by
    have hπeq : π = exampleOneType := by
      funext u; have hu : u = ⟨0, by decide⟩ := Fin.eq_zero u; subst hu; exact hπ
    subst hπeq; rw [exampleNormalForm_conformantBehaviors]
    ext β; simp [Presburger.mem_linearSet_iff, eq_comm]

theorem exampleBehaviorBasis_def :
    exampleBehaviorBasis =
      { numBases := fun _ ↦ 1
        base := fun _ _ ↦ 0
        numPeriods := fun _ ↦ 0
        period := fun _ j ↦ absurd j.isLt (Nat.not_lt_zero j.1)
        period_ne_zero := fun _ j ↦ absurd j.isLt (Nat.not_lt_zero j.1)
        represents := fun π hπ ↦ by
          have hπeq : π = exampleOneType := by
            funext u; have hu : u = ⟨0, by decide⟩ := Fin.eq_zero u; subst hu; exact hπ
          subst hπeq; rw [exampleNormalForm_conformantBehaviors]
          ext β; simp [Presburger.mem_linearSet_iff, eq_comm] } := by rfl

/-- Global cardinality constraint requiring `|U₀| ≤ 1`. -/
def exampleGCC : GCC exampleVocab := .atom ⟨[(1, ⟨0, by decide⟩)], 1⟩

theorem exampleGCC_def : exampleGCC = .atom ⟨[(1, ⟨0, by decide⟩)], 1⟩ := by rfl

/-- Global behavior vector assigning multiplicity `1` to `exampleOneType`. -/
def exampleGBV : GBV exampleBehaviorBasis where
  slice π := ⟨fun _ ↦ if π = exampleOneType then 1 else 0, fun j ↦ j.elim0⟩

theorem exampleGBV_def :
    exampleGBV =
      { slice := fun π ↦
          ⟨fun _ ↦ if π = exampleOneType then 1 else 0,
           fun j ↦
             absurd (j.isLt.trans_eq (by rw [exampleBehaviorBasis_def]))
               (Nat.not_lt_zero j.1)⟩ } := by
  rfl

/-- `exampleGBV` satisfies the full overapproximation for `exampleGCC`. -/
theorem exampleGBV_satisfiesOverapprox : exampleGBV.SatisfiesOverapprox exampleGCC := by
  rw [GBV.satisfiesOverapprox_iff]
  refine ⟨fun _ _ _ _ η hη ↦ False.elim (((NormalFormGP2.mem_conformantTwoTypes _ _ _ _).mp hη).1
    |>.ne_null (exampleTwoType_eq_null η)), fun _ _ ⟨j, _⟩ ↦ j.elim0, ?_⟩
  rw [exampleGCC_def, GBV.satisfiesGCC_atom, GBV.evalAtomicGCCSum_def]
  have hconf : exampleNormalForm.conformantOneTypes = {exampleOneType} := by
    ext π; simp only [NormalFormGP2.mem_conformantOneTypes, Finset.mem_singleton]
    exact ⟨fun hπ ↦ by funext u; have hu : u = ⟨0, by decide⟩ := Fin.eq_zero u; subst hu; exact hπ,
      fun hπ ↦ hπ ▸ exampleOneType_isConformant⟩
  rw [hconf]; simp [exampleGBV, GBV.baseSizeAt_def, exampleBehaviorBasis, exampleOneType]

/-- A 1-vertex phantomless, edgeless D-structure over `exampleVocab`. -/
def exampleDStructure : DStructure exampleVocab (Fin 1) PEmpty PEmpty where
  oneType _ := exampleOneType
  src e := e.elim
  dst e := e.elim
  edgeType e := e.elim
  edgeType_nonNull e := e.elim
  nonempty := ⟨Sum.inl 0⟩

theorem exampleDStructure_def :
    exampleDStructure =
      { oneType := fun _ ↦ exampleOneType
        src := fun e ↦ e.elim
        dst := fun e ↦ e.elim
        edgeType := fun e ↦ e.elim
        edgeType_nonNull := fun e ↦ e.elim
        nonempty := ⟨Sum.inl 0⟩ } := by rfl

/-- `exampleDStructure` is phantomless, asymmetric, loopless, and has no multi-edges. -/
theorem exampleDStructure_regular :
    exampleDStructure.IsPhantomless ∧ exampleDStructure.IsAsymmetric ∧
    exampleDStructure.HasNoSelfLoops ∧ exampleDStructure.HasNoMultiEdges :=
  ⟨⟨fun p ↦ p.elim⟩, fun e ↦ e.elim, fun e ↦ e.elim, fun e ↦ e.elim⟩

/-- `exampleDStructure` realizes `exampleGBV` relative to `exampleBehaviorBasis`. -/
theorem exampleDStructure_realizes_exampleGBV :
    exampleDStructure.RealizesGBV exampleBehaviorBasis exampleGBV := by
  rw [DStructure.realizesGBV_iff]
  refine ⟨fun π _ ↦ exampleGBV.slice π, fun _ ↦ exampleOneType_isConformant,
    fun _ ↦ (LBV.isBaseUnit_iff _).mpr (by
      simp [exampleDStructure, exampleGBV, exampleBehaviorBasis]; rfl),
    fun p ↦ p.elim, ?_, ?_⟩
  · intro v; funext η π
    rw [exampleTwoType_eq_null η, DStructure.behaviorOf_null, LBV.eval_apply]
    simp only [exampleBehaviorBasis, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact (Finset.sum_eq_zero fun j _ ↦ j.elim0).symm
  · intro π hπ
    have hπeq : π = exampleOneType := by
      rw [NormalFormGP2.mem_conformantOneTypes] at hπ
      funext u; have hu : u = ⟨0, by decide⟩ := Fin.eq_zero u; subst hu; exact hπ
    subst hπeq
    have hfilt : (Finset.univ.filter fun u : Fin 1 ⊕ PEmpty ↦
        exampleDStructure.oneType u = exampleOneType) = {Sum.inl 0} := by
      ext u; cases u with
      | inl c => have hc : c = 0 := Fin.eq_zero c; subst hc; simp [exampleDStructure]
      | inr p => exact p.elim
    rw [hfilt, Finset.sum_singleton]

private lemma exampleSingletonStructure_oneTypeOf_eq (u : Fin 1) :
    exampleSingletonStructure.oneTypeOf u = exampleOneType := by
  funext i; simp [exampleSingletonStructure, exampleOneType]

/-- `exampleSingletonStructure` realizes `exampleGBV` relative to `exampleBehaviorBasis`. -/
theorem exampleSingletonStructure_realizes_exampleGBV :
    exampleSingletonStructure.RealizesGBV exampleBehaviorBasis exampleGBV := by
  rw [FinStructure.realizesGBV_iff]
  refine ⟨fun π _ ↦ exampleGBV.slice π,
    fun v ↦ (exampleSingletonStructure_oneTypeOf_eq v) ▸ exampleOneType_isConformant,
    fun v ↦ ?_, ?_⟩
  · refine ⟨(LBV.isBaseUnit_iff _).mpr ?_, ?_⟩
    · rw [exampleSingletonStructure_oneTypeOf_eq v]
      simp [exampleGBV, exampleBehaviorBasis]; rfl
    · funext η π
      rw [exampleTwoType_eq_null η, FinStructure.behaviorOf_null, LBV.eval_apply]
      simp only [exampleBehaviorBasis, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      exact (Finset.sum_eq_zero fun j _ ↦ j.elim0).symm
  · intro π hπ
    have hπeq : π = exampleOneType := by
      rw [NormalFormGP2.mem_conformantOneTypes] at hπ
      funext u; have hu : u = ⟨0, by decide⟩ := Fin.eq_zero u; subst hu; exact hπ
    subst hπeq
    have hfilt : (Finset.univ.filter fun u : Fin 1 ↦
        exampleSingletonStructure.oneTypeOf u = exampleOneType) = {0} := by
      ext u; have hu : u = 0 := Fin.eq_zero u; subst hu
      simp [exampleSingletonStructure_oneTypeOf_eq]
    rw [hfilt, Finset.sum_singleton]

end

end FirstOrder.PresburgerTwoVar
