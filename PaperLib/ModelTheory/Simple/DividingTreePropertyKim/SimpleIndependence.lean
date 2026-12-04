module

public import PaperLib.ModelTheory.Simple.DividingForkingKim.LocalRank
public import PaperLib.ModelTheory.Simple.DividingForkingKim.SimpleTheories
public import PaperLib.ModelTheory.Simple.LascarInequalityCanonical.CanonicalBaseSimple

import PaperLib.ModelTheory.QuantifierElimination.CooperFerranteRackoffQE.RadoRandomGraph
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.ModelTheory.Order
import Mathlib.ModelTheory.Types

/-!
# Dividing, Forking, Shelah's Tree Property, and Simple-Theory Independence

Extends `PaperLib.ModelTheory.Simple.DividingForkingKim.{DividingForking,LocalRank,SimpleTheories}`
and `PaperLib.ModelTheory.Simple.LascarInequalityCanonical.CanonicalBaseSimple` with:
1. Monotonicity, semantic weakening, non-forking compatibility, and complete-type extension lemmas
   for `k`-dividing, dividing, forking, and Shelah's tree property
   (`kDividing_kForking_shelahTreeProperty_iff`).
2. Kim–Pillay simple-theory independence (`IsKimPillaySystem`), symmetry, dual transitivity,
   normal base absorption, and uniqueness of anti-reflexive Adler–Kim–Pillay independence on pure
   sets (`kimPillay_abstractSimpleIndependence_symm`).
3. 3-Amalgamation (independent triple amalgamation) from amalgamation bases, Lascar `SU`-rank
   sandwich bounds, and full instantiation on the Rado random graph `TauCeti.radoGraph.structure`
   with its automorphism group (`typeAmalgamation_threeAmalgamation_lascar`).

## Main definitions

- `PaperLib.ModelTheory.NIPSimpleImaginaries.IsKimPillaySystem`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.HasIndependentTripleAmalgamation`

## Main results

- `PaperLib.ModelTheory.NIPSimpleImaginaries.kDividing_kForking_shelahTreeProperty_iff`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.kimPillay_abstractSimpleIndependence_symm`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.isSimpleForkingSystem_disjoint_radoGraph`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.typeAmalgamation_threeAmalgamation_lascar`

## References

- B. Kim and A. Pillay, *Simple theories*, Ann. Pure Appl. Logic 88 (1997), 149–164.
- S. Shelah, *Simple unstable theories*, Ann. Math. Logic 19 (1980), 177–203.
- F. O. Wagner, *Simple Theories*, Mathematics and Its Applications 503, Kluwer, 2000.
-/

public section

universe u v u₁ u₂ w

open ModelTheory.TypesNIPSimple

namespace PaperLib.ModelTheory.NIPSimpleImaginaries

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Independence
open PaperLib.ModelTheory.TypesNIPSimple PaperLib.ModelTheory.Simple
open scoped Cardinal

/-! ### 1. Dividing, Forking, and Shelah's Tree Property -/

section DividingAndTreeProperty

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- Semantic weakening preserves `IsKInconsistentIn` upward from a stronger formula. -/
theorem isKInconsistentIn_of_imp {M : Type w} [L.Structure M]
    {φ₁ φ₂ : L.Formula (α ⊕ β)}
    (himp : ∀ (a : α → M) (b : β → M), φ₁.Realize (Sum.elim a b) → φ₂.Realize (Sum.elim a b))
    {k : ℕ} {b : ℕ → β → M} (hk : φ₂.IsKInconsistentIn M k b) :
    φ₁.IsKInconsistentIn M k b := by
  rw [Formula.isKInconsistentIn_iff] at hk ⊢
  rintro J hJ ⟨a, ha⟩
  exact hk J hJ ⟨a, fun i hi ↦ himp a (b i) (ha i hi)⟩

/-- Semantic weakening preserves `KDividesOver` upward. -/
theorem kDividesOver_of_imp {M : Type w} [L.Structure M]
    {φ₁ φ₂ : L.Formula (α ⊕ β)}
    (himp : ∀ (a : α → M) (b : β → M), φ₁.Realize (Sum.elim a b) → φ₂.Realize (Sum.elim a b))
    {A : Set M} {k : ℕ} {b : β → M} (hk : φ₂.KDividesOver M A k b) :
    φ₁.KDividesOver M A k b := by
  rw [Formula.kDividesOver_iff] at hk ⊢
  rcases hk with ⟨hk2, seq, htp, hinc⟩
  exact ⟨hk2, seq, htp, isKInconsistentIn_of_imp himp hinc⟩

/-- Semantic weakening preserves `DividesOver` upward. -/
theorem dividesOver_of_imp {M : Type w} [L.Structure M]
    {φ₁ φ₂ : L.Formula (α ⊕ β)}
    (himp : ∀ (a : α → M) (b : β → M), φ₁.Realize (Sum.elim a b) → φ₂.Realize (Sum.elim a b))
    {A : Set M} {b : β → M} (hd : φ₂.DividesOver M A b) :
    φ₁.DividesOver M A b := by
  rw [Formula.dividesOver_iff] at hd ⊢
  rcases hd with ⟨k, hk⟩
  exact ⟨k, kDividesOver_of_imp himp hk⟩

/-- `IsKInconsistentIn` is monotone in the inconsistency threshold `k`. -/
@[gcongr] theorem isKInconsistentIn_mono_k {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {b : ℕ → β → M}
    (hinc : φ.IsKInconsistentIn M k₁ b) : φ.IsKInconsistentIn M k₂ b := by
  rw [Formula.isKInconsistentIn_iff] at hinc ⊢
  rintro J hJ ⟨a, ha⟩
  obtain ⟨J', hJsub, hJcard⟩ := Finset.exists_subset_card_eq (hJ ▸ hk)
  exact hinc J' hJcard ⟨a, fun i hi ↦ ha i (hJsub hi)⟩

/-- `KDividesOver` is monotone in `k` (`k₁ ≤ k₂`). -/
@[gcongr] theorem kDividesOver_mono_k {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {A : Set M} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {b : β → M}
    (hd : φ.KDividesOver M A k₁ b) : φ.KDividesOver M A k₂ b := by
  rw [Formula.kDividesOver_iff] at hd ⊢
  rcases hd with ⟨hk2, seq, htp, hinc⟩
  exact ⟨hk2.trans hk, seq, htp, isKInconsistentIn_mono_k hk hinc⟩

/-- If `L.NonForking A a B` and `φ(a; b)` holds with parameters `b` inside `A ∪ B`, then `φ(x; b)`
does not divide over `A`. -/
theorem nonForking_not_dividesOver {M : Type w} [L.Structure M] {d : ℕ}
    {A B : Set M} {a : α → M} (hnf : L.NonForking A a B)
    {φ : L.Formula (α ⊕ Fin d)} {b : Fin d → M} (hb : ∀ i, b i ∈ A ∪ B)
    (hreal : φ.Realize (Sum.elim a b)) : ¬ φ.DividesOver M A b := by
  intro hdiv
  let b' : Fin d → ↥(A ∪ B : Set M) := fun i ↦ ⟨b i, hb i⟩
  let ψ : L[[(A ∪ B : Set M)]].Formula α :=
    ((L.lhomWithConstants (A ∪ B : Set M)).onFormula φ).subst
      (Sum.elim Term.var fun j ↦ (L.con (b' j)).term)
  have hrealψ : ψ.Realize a := by
    rw [Formula.Realize, BoundedFormula.realize_subst]
    have hcomp : (fun z ↦ Term.realize a (Sum.elim Term.var (fun j ↦ (L.con (b' j)).term) z)) =
        Sum.elim a b := funext fun z ↦ by cases z <;> rfl
    have hhom := LHom.realize_onBoundedFormula (M := M) (φ := L.lhomWithConstants (A ∪ B : Set M))
      (ψ := φ)
      (v := fun z ↦ Term.realize a (Sum.elim Term.var (fun j ↦ (L.con (b' j)).term) z))
      (xs := default)
    change BoundedFormula.Realize ((L.lhomWithConstants (A ∪ B : Set M)).onBoundedFormula φ) _
      default
    rw [hhom, hcomp]; exact hreal
  have htoAmb : ∀ x : α → M, ψ.toAmbient.Realize x ↔ (φ.instParam b).Realize x := fun x ↦ by
    rw [Formula.realize_toAmbient, Formula.realize_instParam, Formula.Realize,
      BoundedFormula.realize_subst]
    have hcomp : (fun z ↦ Term.realize x (Sum.elim Term.var (fun j ↦ (L.con (b' j)).term) z)) =
        Sum.elim x b := funext fun z ↦ by cases z <;> rfl
    have hhom := LHom.realize_onBoundedFormula (M := M) (φ := L.lhomWithConstants (A ∪ B : Set M))
      (ψ := φ)
      (v := fun z ↦ Term.realize x (Sum.elim Term.var (fun j ↦ (L.con (b' j)).term) z))
      (xs := default)
    change BoundedFormula.Realize ((L.lhomWithConstants (A ∪ B : Set M)).onBoundedFormula φ) _
      default ↔ _
    rw [hhom, hcomp]; exact Iff.rfl
  have hfork : ψ.toAmbient.ForksOver A :=
    hdiv.forksOver_instParam.of_imp fun x hx ↦ (htoAmb x).mp hx
  exact (nonForking_iff.mp hnf) ψ hrealψ hfork

/-- If `L.NonForking A a B` and `φ(a; b)` holds with `b` in `A ∪ B`, then `φ(x; b)` does not
`k`-divide over `A`. -/
theorem nonForking_not_kDividesOver {M : Type w} [L.Structure M] {d : ℕ}
    {A B : Set M} {a : α → M} (hnf : L.NonForking A a B)
    {φ : L.Formula (α ⊕ Fin d)} {k : ℕ} {b : Fin d → M} (hb : ∀ i, b i ∈ A ∪ B)
    (hreal : φ.Realize (Sum.elim a b)) : ¬ φ.KDividesOver M A k b :=
  fun hk ↦ nonForking_not_dividesOver hnf hb hreal hk.dividesOver

/-- Non-forking extension of a partial type: if `π` does not fork over `A`, it extends to a
complete type over `C ⊇ B` not forking over `A`. -/
theorem exists_nonForking_completeType_of_not_partialTypeForksOver {M : Type w} [L.Structure M]
    [Nonempty M] {A B C : Set M} (hBC : B ⊆ C) {π : Set (L[[B]].Formula α)}
    (hno : ¬ L.PartialTypeForksOver A π) :
    ∃ q : (L[[C]].completeTheory M).CompleteType α,
      (∀ χ ∈ π, Formula.equivSentence
        ((L.lhomWithConstantsMap (Set.inclusion hBC)).onFormula χ) ∈ q) ∧
      ∀ ψ : L[[C]].Formula α, Formula.equivSentence ψ ∈ q → ¬ ψ.toAmbient.ForksOver A :=
  (not_partialTypeForksOver_iff_exists_completeType hBC).mp hno

/-- **Dividing, Forking, and Shelah Tree Property Equivalence Package**:
1. A formula `φ` has Shelah's tree property relative to `T` iff `theoryLocalDRank T φ k = ⊤` for
   some `k ≥ 2`.
2. `IsSimpleFormula T φ` holds iff `theoryLocalDRank T φ k < ⊤` for every `k ≥ 2`.
3. `IsSimpleTheory T` holds iff `theoryLocalDRank T φ k < ⊤` for every partitioned `φ` and `k ≥ 2`.
4. Whenever `IsSimpleFormula T φ` holds, every `κ`-strongly homogeneous model (`ℵ₀ ≤ κ`) of `T`
   with finite parameter type `β` admits no infinite dividing chain for `φ` at any `k ≥ 2`.
5. Every `k`-dividing formula `φ(x; b)` forks over `A`. -/
theorem kDividing_kForking_shelahTreeProperty_iff (T : L.Theory) :
    (∀ {α : Type u₁} {β : Type u₂} (φ : L.Formula (α ⊕ β)),
      HasTreeProperty T φ ↔ ∃ k : ℕ, 2 ≤ k ∧ theoryLocalDRank T φ k = ⊤) ∧
    (∀ {α : Type u₁} {β : Type u₂} (φ : L.Formula (α ⊕ β)),
      IsSimpleFormula T φ ↔ ∀ k : ℕ, 2 ≤ k → theoryLocalDRank T φ k < ⊤) ∧
    (IsSimpleTheory T ↔ ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (k : ℕ),
      2 ≤ k → theoryLocalDRank T φ k < ⊤) ∧
    (∀ {α : Type u₁} {β : Type u₂} [Finite β] (φ : L.Formula (α ⊕ β)),
      IsSimpleFormula T φ →
        ∀ {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
          {κ : Cardinal.{w}}, Cardinal.aleph0 ≤ κ → L.IsStronglyHomogeneous M κ →
            ∀ k : ℕ, 2 ≤ k → ∃ h : ℕ, ¬ HasDividingChain M φ k h) ∧
    (∀ {α : Type u₁} {M : Type w} [L.Structure M] (A : Set M) (d k : ℕ)
      (φ : L.Formula (α ⊕ Fin d)) (b : Fin d → M),
      φ.KDividesOver M A k b → (φ.instParam b).ForksOver A) := by
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_, ?_, fun φ hsimp M _ _ _ κ hκ hHom k hk ↦ ?_, ?_⟩
  · rw [hasTreeProperty_iff]
    refine exists_congr fun k ↦ ?_
    by_cases hk2 : 2 ≤ k
    · have hiff := not_hasTreePropertyAt_iff_theoryLocalDRank_lt_top (T := T) (φ := φ) hk2
      rw [lt_top_iff_ne_top] at hiff
      refine ⟨fun htp ↦ ⟨hk2, not_not.mp fun hne ↦ (hiff.mpr hne) htp⟩,
        fun ⟨_, htop⟩ ↦ by_contra fun hno ↦ absurd htop (hiff.mp hno)⟩
    · refine ⟨fun htp ↦ absurd ((hasTreePropertyAt_iff.mp htp).1) hk2,
        fun ⟨h2, _⟩ ↦ absurd h2 hk2⟩
  · rw [isSimpleFormula_iff, hasTreeProperty_iff]
    refine ⟨fun hno k hk2 ↦ (not_hasTreePropertyAt_iff_theoryLocalDRank_lt_top hk2).mp
        fun htp ↦ hno ⟨k, htp⟩,
      fun hlt ⟨k, htp⟩ ↦ ?_⟩
    have hk2 : 2 ≤ k := (hasTreePropertyAt_iff.mp htp).1
    exact ((not_hasTreePropertyAt_iff_theoryLocalDRank_lt_top hk2).mpr (hlt k hk2)) htp
  · rw [isSimpleTheory_iff]
    refine forall₃_congr fun m n φ ↦ ?_
    rw [isSimpleFormula_iff, hasTreeProperty_iff]
    refine ⟨fun hno k hk2 ↦ (not_hasTreePropertyAt_iff_theoryLocalDRank_lt_top hk2).mp
        fun htp ↦ hno ⟨k, htp⟩,
      fun hlt ⟨k, htp⟩ ↦ ?_⟩
    exact ((not_hasTreePropertyAt_iff_theoryLocalDRank_lt_top (hasTreePropertyAt_iff.mp htp).1).mpr
      (hlt k (hasTreePropertyAt_iff.mp htp).1)) htp
  · have hlt : theoryLocalDRank T φ k < ⊤ := by
      rw [← not_hasTreePropertyAt_iff_theoryLocalDRank_lt_top hk]
      intro htp
      exact (isSimpleFormula_iff.mp hsimp) (hasTreeProperty_iff.mpr ⟨k, htp⟩)
    obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    refine ⟨h + 1, fun hc ↦ ?_⟩
    have hlt' : theoryLocalDRank T φ k < ((h + 1 : ℕ) : ℕ∞) := by
      rw [← hh]; exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self h)
    exact hc.not_of_theoryLocalDRank_lt hκ hHom hlt'
  · intro α M _ A d k φ b hk
    exact hk.dividesOver.forksOver_instParam

end DividingAndTreeProperty

/-! ### 2. Kim–Pillay Independence, Symmetry, and Uniqueness -/

section KimPillayAndSymmetry

/-- Equivariant Kim–Pillay independence system on `(M, G, κ)`: a simple forking system
additionally enjoying finite local character. -/
@[expose] def IsKimPillaySystem {M : Type w} (Ind : Set M → Set M → Set M → Prop)
    (G : Type v) [Group G] [MulAction G M] (κ : Cardinal.{w}) : Prop :=
  IsSimpleForkingSystem Ind G κ ∧ HasFiniteLocalCharacter Ind

/-- Equivalence unfolding `IsKimPillaySystem`. -/
theorem isKimPillaySystem_iff {M : Type w} {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}} :
    IsKimPillaySystem Ind G κ ↔ IsSimpleForkingSystem Ind G κ ∧ HasFiniteLocalCharacter Ind :=
  Iff.rfl

private lemma exists_perm_map_disjoint_sets {M : Type*} {A₀ A₁ F : Finset M}
    (hcard : A₀.card = A₁.card)
    (hdisj₀ : Disjoint (A₀ : Set M) (F : Set M))
    (hdisj₁ : Disjoint (A₁ : Set M) (F : Set M)) :
    ∃ σ : Equiv.Perm M, (∀ x ∈ F, σ x = x) ∧ σ '' (A₀ : Set M) = (A₁ : Set M) := by
  classical
  have hdiff_card : (A₀ \ A₁).card = (A₁ \ A₀).card := by
    have h1 := Finset.card_sdiff_add_card_inter A₀ A₁
    have h2 := Finset.card_sdiff_add_card_inter A₁ A₀
    rw [Finset.inter_comm] at h2
    omega
  let e : ↥(A₀ \ A₁) ≃ ↥(A₁ \ A₀) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (A₀ \ A₁))).trans
      ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hdiff_card])).symm)
  let swapFun : M → M := fun x ↦
    if hx : x ∈ A₀ \ A₁ then (e ⟨x, hx⟩).1
    else if hy : x ∈ A₁ \ A₀ then (e.symm ⟨x, hy⟩).1
    else x
  have hinv : Function.Involutive swapFun := fun x ↦ by
    by_cases hx : x ∈ A₀ \ A₁
    · have h1 : swapFun x = (e ⟨x, hx⟩).1 := dite_eq_left hx
      have hy : (e ⟨x, hx⟩).1 ∈ A₁ \ A₀ := (e ⟨x, hx⟩).2
      have hnot : (e ⟨x, hx⟩).1 ∉ A₀ \ A₁ := fun h ↦
        (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hy).1
      rw [h1]; dsimp only [swapFun]; rw [dite_eq_right hnot, dite_eq_left hy]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    · by_cases hy : x ∈ A₁ \ A₀
      · have h1 : swapFun x = (e.symm ⟨x, hy⟩).1 := by
          dsimp only [swapFun]; rw [dite_eq_right hx, dite_eq_left hy]
        have hx' : (e.symm ⟨x, hy⟩).1 ∈ A₀ \ A₁ := (e.symm ⟨x, hy⟩).2
        rw [h1]; dsimp only [swapFun]; rw [dite_eq_left hx']
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hy⟩)
      · have h1 : swapFun x = x := by
          dsimp only [swapFun]; rw [dite_eq_right hx, dite_eq_right hy]
        rw [h1]; exact h1
  refine ⟨hinv.toPerm swapFun, fun x hxF ↦ ?_, ?_⟩
  · have hx0 : x ∉ A₀ \ A₁ := fun h ↦
      Set.disjoint_left.mp hdisj₀ (Finset.mem_sdiff.mp h).1 hxF
    have hx1 : x ∉ A₁ \ A₀ := fun h ↦
      Set.disjoint_left.mp hdisj₁ (Finset.mem_sdiff.mp h).1 hxF
    change swapFun x = x
    dsimp only [swapFun]; rw [dite_eq_right hx0, dite_eq_right hx1]
  · ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hxA₀, rfl⟩
      by_cases hx1 : x ∈ A₁
      · have hx0 : x ∉ A₀ \ A₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hx1
        have hx2 : x ∉ A₁ \ A₀ := fun h ↦ (Finset.mem_sdiff.mp h).2 hxA₀
        change swapFun x ∈ (A₁ : Set M)
        dsimp only [swapFun]; rw [dite_eq_right hx0, dite_eq_right hx2]; exact hx1
      · have hx0 : x ∈ A₀ \ A₁ := Finset.mem_sdiff.mpr ⟨hxA₀, hx1⟩
        change swapFun x ∈ (A₁ : Set M)
        rw [show swapFun x = (e ⟨x, hx0⟩).1 from dite_eq_left hx0]
        exact (Finset.mem_sdiff.mp (e ⟨x, hx0⟩).2).1
    · intro hyA₁
      by_cases hy0 : y ∈ A₀
      · refine ⟨y, hy0, ?_⟩
        have h1 : y ∉ A₀ \ A₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hyA₁
        have h2 : y ∉ A₁ \ A₀ := fun h ↦ (Finset.mem_sdiff.mp h).2 hy0
        change swapFun y = y; dsimp only [swapFun]; rw [dite_eq_right h1, dite_eq_right h2]
      · have hy1 : y ∈ A₁ \ A₀ := Finset.mem_sdiff.mpr ⟨hyA₁, hy0⟩
        refine ⟨(e.symm ⟨y, hy1⟩).1, (Finset.mem_sdiff.mp (e.symm ⟨y, hy1⟩).2).1, ?_⟩
        change swapFun (e.symm ⟨y, hy1⟩).1 = y
        rw [show swapFun (e.symm ⟨y, hy1⟩).1 = (e (e.symm ⟨y, hy1⟩)).1 from
          dite_eq_left (e.symm ⟨y, hy1⟩).2]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy1⟩)

/-- **Kim–Pillay Abstract Simple Independence Symmetry & Pure-Set Uniqueness**:
1. Every `IsKimPillaySystem Ind G κ` enjoys full symmetry (`Ind A B C ↔ Ind B A C`), monotonicity,
   left/right transitivity, normal base absorption (`Ind (A ∪ C) (B ∪ C) C ↔ Ind A B C`),
   local character, and small finite extension.
2. In any infinite pure set `(M, Language.empty)`, every anti-reflexive Adler–Kim–Pillay
   independence relation agrees with `disjointIndependence` on all finite bases `C`. -/
theorem kimPillay_abstractSimpleIndependence_symm :
    (∀ {M : Type w} {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G] [MulAction G M]
      {κ : Cardinal.{w}}, IsKimPillaySystem Ind G κ →
        (∀ A B C : Set M, Ind A B C ↔ Ind B A C) ∧
        (∀ A A' B B' C : Set M, A' ⊆ A → B' ⊆ B → Ind A B C → Ind A' B' C) ∧
        (∀ A B C D : Set M, C ⊆ D → D ⊆ B → Ind A D C → Ind A B D → Ind A B C) ∧
        (∀ A B C D : Set M, C ⊆ D → D ⊆ A → Ind D B C → Ind A B D → Ind A B C) ∧
        (∀ A B C : Set M, Ind (A ∪ C) (B ∪ C) C ↔ Ind A B C)) ∧
    (∀ {M : Type w} [Infinite M] {Ind : Set M → Set M → Set M → Prop},
      @IsAdlerKimPillayIndependence Language.empty M Language.emptyStructure Ind →
      (∀ (x : M) (C : Set M), x ∉ C → ¬ Ind {x} {x} C) →
      ∀ (A B C : Set M), C.Finite → (Ind A B C ↔ disjointIndependence A B C)) := by
  refine ⟨fun hkp ↦ ?_, fun {M} _ {Ind} hakp hanti A B C hC ↦ ?_⟩
  · have hind := hkp.1.isAbstractIndependence
    have hnorm := hkp.1.isNormal
    refine ⟨fun _ _ _ ↦ hind.comm, fun _ _ _ _ _ hA hB h ↦ hind.mono h hA hB,
      fun _ _ _ _ hCD hDB h1 h2 ↦ hind.right_trans hCD hDB h1 h2,
      fun _ _ _ _ hCD hDA h1 h2 ↦ ?_, fun A B C ↦ ?_⟩
    · exact hind.symm (hind.right_trans hCD hDA (hind.symm h1) (hind.symm h2))
    · refine ⟨fun h ↦ hind.mono h Set.subset_union_left Set.subset_union_left,
        fun h ↦ hind.symm (hnorm (hind.symm (hnorm h)))⟩
  · classical
    let _ := @Language.emptyStructure M
    obtain ⟨hAut, hind, _, hExt, _⟩ := isAdlerKimPillayIndependence_iff.mp hakp
    refine ⟨fun hInd x ⟨hxA, hxB⟩ ↦ by_contra fun hxC ↦
        hanti x C hxC (hind.mono hInd (Set.singleton_subset_iff.mpr hxA)
          (Set.singleton_subset_iff.mpr hxB)),
      fun hdisj ↦ hind.of_finite fun A₀ hA₀A hA₀fin B₀ hB₀B hB₀fin ↦ ?_⟩
    have hdisj₀ : A₀ ∩ B₀ ⊆ C := fun x ⟨hxA, hxB⟩ ↦ hdisj ⟨hA₀A hxA, hB₀B hxB⟩
    have hA₀emp : Ind A₀ ∅ C := hind.empty_right A₀ C
    obtain ⟨σ, hσfix, hσInd⟩ := (hasFiniteExtension_iff.mp hExt) hA₀fin Set.finite_empty hC
      hB₀fin (Set.empty_subset B₀) hA₀emp
    have hσ_disj : σ '' A₀ ∩ B₀ ⊆ C := fun y ⟨hyA, hyB⟩ ↦ by_contra fun hyC ↦
      hanti y C hyC (hind.mono hσInd (Set.singleton_subset_iff.mpr hyA)
        (Set.singleton_subset_iff.mpr hyB))
    let F_fin : Finset M := (hB₀fin.union hC).toFinset
    let S₀ : Finset M := (hA₀fin.subset (Set.sdiff_subset : A₀ \ C ⊆ A₀)).toFinset
    let S₁ : Finset M :=
      ((hA₀fin.image σ).subset (Set.sdiff_subset : (σ '' A₀) \ C ⊆ σ '' A₀)).toFinset
    have hS_card : S₁.card = S₀.card := by
      have hsub : ((σ '' A₀) \ C) = σ '' (A₀ \ C) := by
        ext y
        refine ⟨fun ⟨⟨x, hxA, hxy⟩, hyC⟩ ↦ ⟨x, ⟨hxA, fun hxC ↦ hyC ?_⟩, hxy⟩,
          fun ⟨x, ⟨hxA, hxC⟩, hxy⟩ ↦ ⟨⟨x, hxA, hxy⟩, fun hyC ↦ ?_⟩⟩
        · have hfix : σ x = x := hσfix x (Or.inr hxC)
          rw [← hxy, hfix]
          exact hxC
        · have hxeq : x = y := σ.injective (hxy.trans (hσfix y (Or.inr hyC)).symm)
          exact hxC (hxeq.symm ▸ hyC)
      have hcard_eq : (S₁ : Set M) = σ '' (S₀ : Set M) := by
        ext x; simp [S₀, S₁, ← hsub]
      rw [← Set.ncard_coe_finset S₁, ← Set.ncard_coe_finset S₀, hcard_eq,
        Set.ncard_image_of_injective _ σ.injective]
    have hdisj_S₁ : Disjoint (S₁ : Set M) (F_fin : Set M) :=
      Set.disjoint_left.mpr fun x hx₁ hxF ↦ by
        have hx' := ((hA₀fin.image σ).subset
          (Set.sdiff_subset : (σ '' A₀) \ C ⊆ σ '' A₀)).mem_toFinset.mp hx₁
        rcases (hB₀fin.union hC).mem_toFinset.mp hxF with hxB | hxC
        · exact hx'.2 (hσ_disj ⟨hx'.1, hxB⟩)
        · exact hx'.2 hxC
    have hdisj_S₀ : Disjoint (S₀ : Set M) (F_fin : Set M) :=
      Set.disjoint_left.mpr fun x hx₀ hxF ↦ by
        have hx' := (hA₀fin.subset (Set.sdiff_subset : A₀ \ C ⊆ A₀)).mem_toFinset.mp hx₀
        rcases (hB₀fin.union hC).mem_toFinset.mp hxF with hxB | hxC
        · exact hx'.2 (hdisj₀ ⟨hx'.1, hxB⟩)
        · exact hx'.2 hxC
    obtain ⟨τ_perm, hτfix, hτimg⟩ := exists_perm_map_disjoint_sets hS_card hdisj_S₁ hdisj_S₀
    let τ : M ≃[Language.empty] M :=
      { toEquiv := τ_perm
        map_fun' := fun {l} fn _ ↦ Empty.elim fn
        map_rel' := fun {l} r _ ↦ Empty.elim r }
    have hτB : τ '' B₀ = B₀ := by
      ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, ?_⟩⟩
      · have hfix : τ x = x := hτfix x ((hB₀fin.union hC).mem_toFinset.mpr (Or.inl hx))
        exact (hxy.symm.trans hfix) ▸ hx
      · exact hτfix y ((hB₀fin.union hC).mem_toFinset.mpr (Or.inl hy))
    have hτC : τ '' C = C := by
      ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, ?_⟩⟩
      · have hfix : τ x = x := hτfix x ((hB₀fin.union hC).mem_toFinset.mpr (Or.inr hx))
        exact (hxy.symm.trans hfix) ▸ hx
      · exact hτfix y ((hB₀fin.union hC).mem_toFinset.mpr (Or.inr hy))
    have hτA : τ '' (σ '' A₀) = A₀ := by
      have hS₁_set : (S₁ : Set M) = (σ '' A₀) \ C := by ext x; simp [S₁]
      have hS₀_set : (S₀ : Set M) = A₀ \ C := by ext x; simp [S₀]
      have hAC : (σ '' A₀) ∩ C = A₀ ∩ C := by
        ext x
        refine ⟨fun ⟨⟨y, hyA, hyx⟩, hxC⟩ ↦ ⟨?_, hxC⟩, fun ⟨hxA, hxC⟩ ↦ ⟨⟨x, hxA, ?_⟩, hxC⟩⟩
        · exact σ.injective (hyx.trans (hσfix x (Or.inr hxC)).symm) ▸ hyA
        · exact hσfix x (Or.inr hxC)
      rw [← Set.sdiff_union_inter (σ '' A₀) C, Set.image_union, ← hS₁_set,
        show (τ '' (S₁ : Set M)) = (S₀ : Set M) from hτimg, hS₀_set, hAC]
      have hfix_inter : τ '' (A₀ ∩ C) = A₀ ∩ C := by
        ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, ?_⟩⟩
        · have hfix : τ x = x := hτfix x ((hB₀fin.union hC).mem_toFinset.mpr (Or.inr hx.2))
          exact (hxy.symm.trans hfix) ▸ hx
        · exact hτfix y ((hB₀fin.union hC).mem_toFinset.mpr (Or.inr hy.2))
      rw [hfix_inter, Set.sdiff_union_inter]
    have hres := (isAutInvariant_iff.mp hAut τ (σ '' A₀) B₀ C).mpr hσInd
    rwa [hτA, hτB, hτC] at hres

end KimPillayAndSymmetry

/-! ### 3. 3-Amalgamation, Rado Random Graph, and Lascar Inequalities -/

section ThreeAmalgamationAndRado

open scoped PaperLib.FirstOrder.Language.AutGroup

/-- **3-Amalgamation (Independent Triple Amalgamation)** over a base `A`: for any `κ`-small
independent triple `(B₁, B₂, B₃)` over `A` (with `Ind B₁ B₂ A` and `Ind (B₁ ∪ B₂) B₃ A`) and
realizations `a₁, a₂, a₃` (`#aᵢ < κ`) with `Ind aᵢ Bᵢ A` and matching `G`-types over `A`, there
exists a joint realization `a_star` independent of `B₁ ∪ B₂ ∪ B₃` over `A` matching each `aᵢ` over
`A ∪ Bᵢ`. -/
@[expose] def HasIndependentTripleAmalgamation {M : Type w}
    (Ind : Set M → Set M → Set M → Prop) (G : Type v) [Group G] [MulAction G M]
    (κ : Cardinal.{w}) (A : Set M) : Prop :=
  ∀ B₁ B₂ B₃ a₁ a₂ a₃ : Set M,
    #B₁ < κ → #B₂ < κ → #B₃ < κ → #a₁ < κ → #a₂ < κ → #a₃ < κ →
    Ind B₁ B₂ A → Ind (B₁ ∪ B₂) B₃ A →
    Ind a₁ B₁ A → Ind a₂ B₂ A → Ind a₃ B₃ A →
    (∃ g₁₂ : G, FixesPointwise g₁₂ A ∧ (g₁₂ • ·) '' a₁ = a₂) →
    (∃ g₂₃ : G, FixesPointwise g₂₃ A ∧ (g₂₃ • ·) '' a₂ = a₃) →
    ∃ (a_star : Set M) (h₁ h₂ h₃ : G),
      FixesPointwise h₁ (A ∪ B₁) ∧ FixesPointwise h₂ (A ∪ B₂) ∧ FixesPointwise h₃ (A ∪ B₃) ∧
      (h₁ • ·) '' a₁ = a_star ∧ (h₂ • ·) '' a₂ = a_star ∧ (h₃ • ·) '' a₃ = a_star ∧
      Ind a_star (B₁ ∪ B₂ ∪ B₃) A

/-- Every `κ`-amalgamation base (`IsAmalgamationBase`) in a simple forking system satisfies
**3-amalgamation** (`HasIndependentTripleAmalgamation`) when `ℵ₀ ≤ κ`. -/
theorem isAmalgamationBase_hasIndependentTripleAmalgamation {M : Type w}
    {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G] [MulAction G M]
    {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ)
    {A : Set M} (hA : IsAmalgamationBase Ind G κ A) :
    HasIndependentTripleAmalgamation Ind G κ A := by
  intro B₁ B₂ B₃ a₁ a₂ a₃ hB₁ hB₂ hB₃ ha₁ ha₂ ha₃ hB₁₂ hB₁₂₃ ha₁B ha₂B ha₃B
    ⟨g₁₂, hg₁₂fix, hg₁₂a⟩ ⟨g₂₃, hg₂₃fix, hg₂₃a⟩
  obtain ⟨a₁₂, g₁, g₂, hg₁fix, hg₂fix, hg₁a, hg₂a, ha₁₂Ind⟩ :=
    hA B₁ B₂ a₁ a₂ hB₁ hB₂ ha₁ ha₂ hB₁₂ ha₁B ha₂B ⟨g₁₂, hg₁₂fix, hg₁₂a⟩
  have hB₁₂_card : #((B₁ ∪ B₂ : Set M)) < κ :=
    (Cardinal.mk_union_le B₁ B₂).trans_lt (Cardinal.add_lt_of_lt hκ hB₁ hB₂)
  have ha₁₂_card : #a₁₂ < κ := by
    rw [← hg₁a]; exact Cardinal.mk_image_le.trans_lt ha₁
  have hg₁₂₃ : ∃ g : G, FixesPointwise g A ∧ (g • ·) '' a₁₂ = a₃ := by
    refine ⟨g₂₃ * g₂⁻¹, fun c hc ↦ ?_, ?_⟩
    · rw [mul_smul, hg₂fix.inv.apply (Set.mem_union_left B₂ hc), hg₂₃fix.apply hc]
    · have himg : (g₂⁻¹ • ·) '' a₁₂ = a₂ := by
        rw [← hg₂a]; ext y; simp [Set.mem_image]
      rw [show ((g₂₃ * g₂⁻¹) • ·) '' a₁₂ = (g₂₃ • ·) '' ((g₂⁻¹ • ·) '' a₁₂) from by
        ext y; simp [mul_smul, Set.mem_image], himg, hg₂₃a]
  obtain ⟨a_star, k₁₂, k₃, hk₁₂fix, hk₃fix, hk₁₂a, hk₃a, ha_star_Ind⟩ :=
    hA (B₁ ∪ B₂) B₃ a₁₂ a₃ hB₁₂_card hB₃ ha₁₂_card ha₃ hB₁₂₃ ha₁₂Ind ha₃B hg₁₂₃
  refine ⟨a_star, k₁₂ * g₁, k₁₂ * g₂, k₃, ?_, ?_, hk₃fix, ?_, ?_, hk₃a, ha_star_Ind⟩
  · intro c hc
    have hc' : c ∈ A ∪ (B₁ ∪ B₂) := hc.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    rw [mul_smul, hg₁fix.apply hc, hk₁₂fix.apply hc']
  · intro c hc
    have hc' : c ∈ A ∪ (B₁ ∪ B₂) := hc.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
    rw [mul_smul, hg₂fix.apply hc, hk₁₂fix.apply hc']
  · rw [show ((k₁₂ * g₁) • ·) '' a₁ = (k₁₂ • ·) '' ((g₁ • ·) '' a₁) from by
      ext y; simp [mul_smul, Set.mem_image], hg₁a, hk₁₂a]
  · rw [show ((k₁₂ * g₂) • ·) '' a₂ = (k₁₂ • ·) '' ((g₂ • ·) '' a₂) from by
      ext y; simp [mul_smul, Set.mem_image], hg₂a, hk₁₂a]

private lemma radoGraph_isUltrahomogeneous :
    @Language.IsUltrahomogeneous Language.graph ℕ TauCeti.radoGraph.structure := by
  let _ := TauCeti.radoGraph.structure
  rw [isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable]
  exact @SimpleGraph.HasExtensionProperty.isExtensionPair ℕ ℕ
    TauCeti.radoGraph TauCeti.radoGraph TauCeti.hasExtensionProperty_radoGraph

/-- Every finite subset of the countable Rado random graph `(ℕ, TauCeti.radoGraph.structure)` is an
`ℵ₀`-amalgamation base for `disjointIndependence` under the graph automorphism group
`autSubgroup Language.graph ℕ`. -/
theorem isAmalgamationBase_disjoint_radoGraph {A : Set ℕ} (hA : A.Finite) :
    IsAmalgamationBase (disjointIndependence (U := ℕ))
      (@autSubgroup Language.graph ℕ TauCeti.radoGraph.structure) Cardinal.aleph0 A := by
  classical
  let _ := TauCeti.radoGraph.structure
  intro B C a₁ a₂ hB hC ha₁ ha₂ hBC ha₁B ha₂C ⟨g, hgfix, hga⟩
  have hBfin : B.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hB)
  have hCfin : C.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hC)
  have ha₁fin : a₁.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp ha₁)
  have ha₂fin : a₂.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp ha₂)
  let g_aut : ℕ ≃[Language.graph] ℕ := autSubgroupMulEquiv Language.graph ℕ g
  have hg_adj : ∀ x y : ℕ, TauCeti.radoGraph.Adj (g_aut x) (g_aut y) ↔
      TauCeti.radoGraph.Adj x y := fun x y ↦ g_aut.map_rel Language.adj ![x, y]
  have hBC_disj : B ∩ C ⊆ A := hBC
  have hDiff_fin : (a₁ \ A).Finite := ha₁fin.subset Set.sdiff_subset
  let A₁' : Finset ℕ := hDiff_fin.toFinset
  let A_fin : Finset ℕ := hA.toFinset
  let B_fin : Finset ℕ := hBfin.toFinset
  let C_fin : Finset ℕ := hCfin.toFinset
  let avoid : Finset ℕ := A_fin ∪ B_fin ∪ C_fin
  let eA : Fin A₁'.card ≃ A₁' := (Fintype.equivFinOfCardEq (Fintype.card_coe A₁')).symm
  have hbuild : ∀ (k : ℕ) (hk : k ≤ A₁'.card), ∃ t : Fin k → ℕ,
      Function.Injective t ∧
      (∀ i, t i ∉ avoid) ∧
      (∀ (i : Fin k) (y : ℕ), y ∈ A ∪ B →
        (TauCeti.radoGraph.Adj (t i) y ↔
          TauCeti.radoGraph.Adj (eA ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).1 y)) ∧
      (∀ (i : Fin k) (y : ℕ), y ∈ C \ (A ∪ B) →
        (TauCeti.radoGraph.Adj (t i) y ↔
          TauCeti.radoGraph.Adj (g_aut (eA ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).1) y)) ∧
      (∀ i j : Fin k, TauCeti.radoGraph.Adj (t i) (t j) ↔
        TauCeti.radoGraph.Adj (eA ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).1
          (eA ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩).1) := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨t, ht_inj, ht_avoid, ht_AB, ht_C, ht_pair⟩ := ih (Nat.le_of_succ_le hk)
      let xk : ℕ := (eA ⟨k, hk⟩).1
      let AB_fin : Finset ℕ := A_fin ∪ B_fin
      let C_only : Finset ℕ := C_fin \ AB_fin
      let Idx := ↥AB_fin ⊕ ↥C_only ⊕ Fin k
      let eI : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
      let vals : Fin (Fintype.card Idx) → ℕ := fun u ↦ match eI u with
        | Sum.inl y => y.1
        | Sum.inr (Sum.inl z) => z.1
        | Sum.inr (Sum.inr i) => t i
      let req : Fin (Fintype.card Idx) → Prop := fun u ↦ match eI u with
        | Sum.inl y => TauCeti.radoGraph.Adj xk y.1
        | Sum.inr (Sum.inl z) => TauCeti.radoGraph.Adj (g_aut xk) z.1
        | Sum.inr (Sum.inr i) =>
          TauCeti.radoGraph.Adj xk (eA ⟨i.val, Nat.lt_trans i.isLt hk⟩).1
      have hcompat : ∀ u₁ u₂, vals u₁ = vals u₂ → (req u₁ ↔ req u₂) := by
        intro u₁ u₂ hval; dsimp only [vals, req] at hval ⊢
        rcases h1 : eI u₁ with y₁ | z₁ | i₁ <;> rcases h2 : eI u₂ with y₂ | z₂ | i₂ <;>
          rw [h1, h2] at hval <;> dsimp only at hval ⊢
        · rw [hval]
        · exact absurd (hval ▸ y₁.2) (Finset.mem_sdiff.mp z₂.2).2
        · exact absurd (hval ▸ Finset.mem_union_left C_fin y₁.2) (ht_avoid i₂)
        · exact absurd (hval.symm ▸ y₂.2) (Finset.mem_sdiff.mp z₁.2).2
        · rw [hval]
        · exact absurd (hval ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mp z₁.2).1)
            (ht_avoid i₂)
        · exact absurd (hval.symm ▸ Finset.mem_union_left C_fin y₂.2) (ht_avoid i₁)
        · exact absurd (hval.symm ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mp z₂.2).1)
            (ht_avoid i₁)
        · rw [ht_inj hval]
      obtain ⟨w, hw_ne, hw_adj⟩ := TauCeti.hasExtensionProperty_radoGraph.exists_adj_iff
        vals req hcompat
      have hw_avoid : w ∉ avoid := fun hw ↦ by
        rcases Finset.mem_union.mp hw with hwAB | hwC
        · exact hw_ne (eI.symm (Sum.inl ⟨w, hwAB⟩)) (by simp [vals])
        · by_cases hwAB : w ∈ AB_fin
          · exact hw_ne (eI.symm (Sum.inl ⟨w, hwAB⟩)) (by simp [vals])
          · exact hw_ne (eI.symm (Sum.inr (Sum.inl ⟨w, Finset.mem_sdiff.mpr ⟨hwC, hwAB⟩⟩)))
              (by simp [vals])
      have hw_t : ∀ i : Fin k, w ≠ t i := fun i ↦ by
        simpa [vals] using hw_ne (eI.symm (Sum.inr (Sum.inr i)))
      refine ⟨Fin.snoc (α := fun _ ↦ ℕ) t w, fun i j ↦ ?_, fun i ↦ ?_, fun i y hy ↦ ?_,
        fun i y hy ↦ ?_, fun i j ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
          intro hij
        · rfl
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd hij (hw_t j')
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd hij.symm (hw_t i')
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij; exact congrArg _ (ht_inj hij)
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · rw [Fin.snoc_last]; exact hw_avoid
        · rw [Fin.snoc_castSucc]; exact ht_avoid i'
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · rw [Fin.snoc_last]
          have hyAB : y ∈ AB_fin := Finset.mem_union.mpr
            (hy.elim (fun ha ↦ Or.inl (hA.mem_toFinset.mpr ha))
              (fun hb ↦ Or.inr (hBfin.mem_toFinset.mpr hb)))
          simpa [vals, req, xk] using hw_adj (eI.symm (Sum.inl ⟨y, hyAB⟩))
        · rw [Fin.snoc_castSucc]; exact ht_AB i' y hy
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · rw [Fin.snoc_last]
          have hyC : y ∈ C_only := Finset.mem_sdiff.mpr
            ⟨hCfin.mem_toFinset.mpr hy.1, fun hmem ↦ hy.2 (by
              rcases Finset.mem_union.mp hmem with ha | hb
              · exact Or.inl (hA.mem_toFinset.mp ha)
              · exact Or.inr (hBfin.mem_toFinset.mp hb))⟩
          simpa [vals, req, xk] using hw_adj (eI.symm (Sum.inr (Sum.inl ⟨y, hyC⟩)))
        · rw [Fin.snoc_castSucc]; exact ht_C i' y hy
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp
        · rw [Fin.snoc_last, Fin.snoc_castSucc]
          simpa [vals, req, xk] using hw_adj (eI.symm (Sum.inr (Sum.inr j')))
        · rw [Fin.snoc_last, Fin.snoc_castSucc]
          have hstep := hw_adj (eI.symm (Sum.inr (Sum.inr i')))
          simp only [vals, req, Equiv.apply_symm_apply] at hstep
          have hrhs : (eA ⟨(Fin.last k : Fin (k + 1)).val,
              Nat.lt_of_lt_of_le (Fin.last k).isLt hk⟩).1 = xk := rfl
          have hlhs : (eA ⟨i'.castSucc.val, Nat.lt_of_lt_of_le i'.castSucc.isLt hk⟩).1 =
              (eA ⟨i'.val, Nat.lt_trans i'.isLt hk⟩).1 := rfl
          rw [TauCeti.radoGraph.adj_comm (t i') w, hrhs, hlhs, TauCeti.radoGraph.adj_comm _ xk]
          exact hstep
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact ht_pair i' j'
  obtain ⟨t, ht_inj, ht_avoid, ht_AB, ht_C, ht_pair⟩ := hbuild A₁'.card le_rfl
  let map₁ (x : ℕ) : ℕ := if hx : x ∈ A₁' then t (eA.symm ⟨x, hx⟩) else x
  let dom₁ : Finset ℕ := (A_fin ∪ B_fin) ∪ A₁'
  let Sub₁ : Language.graph.Substructure ℕ :=
    { carrier := (dom₁ : Set ℕ)
      fun_mem := fun {l} f _ _ ↦ Empty.elim f }
  have hSub₁_fg : Sub₁.FG := ⟨dom₁, SetLike.ext fun x ↦ ⟨fun hx ↦
    Language.Substructure.closure_le.mpr (show (dom₁ : Set ℕ) ⊆ Sub₁ from le_rfl) hx,
    fun hx ↦ Language.Substructure.subset_closure hx⟩⟩
  have hmap₁_inj : Function.Injective (fun x : Sub₁ ↦ map₁ x.1) := fun x y hxy ↦ by
    dsimp only [map₁] at hxy
    by_cases hx : x.1 ∈ A₁' <;> by_cases hy : y.1 ∈ A₁'
    · rw [dite_eq_left hx, dite_eq_left hy] at hxy
      exact Subtype.ext (congrArg (Subtype.val : ↥A₁' → ℕ) (eA.symm.injective (ht_inj hxy)))
    · rw [dite_eq_left hx, dite_eq_right hy] at hxy
      have hyAB : y.1 ∈ avoid := Finset.mem_union_left C_fin
        ((Finset.mem_union.mp y.2).resolve_right hy)
      exact absurd (hxy.symm ▸ hyAB) (ht_avoid _)
    · rw [dite_eq_right hx, dite_eq_left hy] at hxy
      have hxAB : x.1 ∈ avoid := Finset.mem_union_left C_fin
        ((Finset.mem_union.mp x.2).resolve_right hx)
      exact absurd (hxy ▸ hxAB) (ht_avoid _)
    · rw [dite_eq_right hx, dite_eq_right hy] at hxy; exact Subtype.ext hxy
  let emb₁ : Sub₁ ↪[Language.graph] ℕ :=
    { toFun := fun x ↦ map₁ x.1
      inj' := hmap₁_inj
      map_fun' := fun {l} f _ ↦ Empty.elim f
      map_rel' := fun {l} r xs ↦ by
        cases r
        change TauCeti.radoGraph.Adj (map₁ (xs 0).1) (map₁ (xs 1).1) ↔
          TauCeti.radoGraph.Adj (xs 0).1 (xs 1).1
        dsimp only [map₁]
        by_cases h0 : (xs 0).1 ∈ A₁' <;> by_cases h1 : (xs 1).1 ∈ A₁'
        · rw [dite_eq_left h0, dite_eq_left h1]
          simpa using ht_pair (eA.symm ⟨(xs 0).1, h0⟩) (eA.symm ⟨(xs 1).1, h1⟩)
        · rw [dite_eq_left h0, dite_eq_right h1]
          have h1AB : (xs 1).1 ∈ A ∪ B := by
            rcases Finset.mem_union.mp ((Finset.mem_union.mp (xs 1).2).resolve_right h1) with
              ha | hb
            · exact Or.inl (hA.mem_toFinset.mp ha)
            · exact Or.inr (hBfin.mem_toFinset.mp hb)
          simpa using ht_AB (eA.symm ⟨(xs 0).1, h0⟩) (xs 1).1 h1AB
        · rw [dite_eq_right h0, dite_eq_left h1, TauCeti.radoGraph.adj_comm,
            TauCeti.radoGraph.adj_comm (xs 0).1]
          have h0AB : (xs 0).1 ∈ A ∪ B := by
            rcases Finset.mem_union.mp ((Finset.mem_union.mp (xs 0).2).resolve_right h0) with
              ha | hb
            · exact Or.inl (hA.mem_toFinset.mp ha)
            · exact Or.inr (hBfin.mem_toFinset.mp hb)
          simpa using ht_AB (eA.symm ⟨(xs 1).1, h1⟩) (xs 0).1 h0AB
        · rw [dite_eq_right h0, dite_eq_right h1] }
  obtain ⟨σ₁, hσ₁⟩ := radoGraph_isUltrahomogeneous Sub₁ hSub₁_fg emb₁
  have hDiff₂_fin : (a₂ \ A).Finite := ha₂fin.subset Set.sdiff_subset
  let A₂' : Finset ℕ := hDiff₂_fin.toFinset
  have hginv_mem : ∀ y ∈ A₂', g_aut.symm y ∈ A₁' := fun y hy ↦ by
    have hy' := hDiff₂_fin.mem_toFinset.mp hy
    have hy_img : y ∈ g_aut '' a₁ := hga ▸ hy'.1
    rcases hy_img with ⟨x, hx₁, hgx⟩
    have hxg : g_aut.symm y = x := by rw [← hgx, g_aut.symm_apply_apply]
    refine hDiff_fin.mem_toFinset.mpr ⟨hxg ▸ hx₁, fun hxA ↦ ?_⟩
    have hfix : g_aut (g_aut.symm y) = g_aut.symm y := hgfix.apply hxA
    rw [g_aut.apply_symm_apply] at hfix
    exact hy'.2 (hfix ▸ hxA)
  let map₂ (y : ℕ) : ℕ :=
    if hy : y ∈ A₂' then t (eA.symm ⟨g_aut.symm y, hginv_mem y hy⟩) else y
  let dom₂ : Finset ℕ := (A_fin ∪ C_fin) ∪ A₂'
  let Sub₂ : Language.graph.Substructure ℕ :=
    { carrier := (dom₂ : Set ℕ)
      fun_mem := fun {l} f _ _ ↦ Empty.elim f }
  have hSub₂_fg : Sub₂.FG := ⟨dom₂, SetLike.ext fun x ↦ ⟨fun hx ↦
    Language.Substructure.closure_le.mpr (show (dom₂ : Set ℕ) ⊆ Sub₂ from le_rfl) hx,
    fun hx ↦ Language.Substructure.subset_closure hx⟩⟩
  have hmap₂_inj : Function.Injective (fun x : Sub₂ ↦ map₂ x.1) := fun x y hxy ↦ by
    dsimp only [map₂] at hxy
    by_cases hx : x.1 ∈ A₂' <;> by_cases hy : y.1 ∈ A₂'
    · rw [dite_eq_left hx, dite_eq_left hy] at hxy
      exact Subtype.ext (g_aut.symm.injective
        (congrArg (Subtype.val : ↥A₁' → ℕ) (eA.symm.injective (ht_inj hxy))))
    · rw [dite_eq_left hx, dite_eq_right hy] at hxy
      have hyAC : y.1 ∈ avoid := by
        rcases Finset.mem_union.mp ((Finset.mem_union.mp y.2).resolve_right hy) with ha | hc
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        · exact Finset.mem_union_right _ hc
      exact absurd (hxy.symm ▸ hyAC) (ht_avoid _)
    · rw [dite_eq_right hx, dite_eq_left hy] at hxy
      have hxAC : x.1 ∈ avoid := by
        rcases Finset.mem_union.mp ((Finset.mem_union.mp x.2).resolve_right hx) with ha | hc
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        · exact Finset.mem_union_right _ hc
      exact absurd (hxy ▸ hxAC) (ht_avoid _)
    · rw [dite_eq_right hx, dite_eq_right hy] at hxy; exact Subtype.ext hxy
  have heA_eq : ∀ {y : ℕ} (hy : y ∈ A₂'),
      (eA ⟨(eA.symm ⟨g_aut.symm y, hginv_mem y hy⟩).val,
        (eA.symm ⟨g_aut.symm y, hginv_mem y hy⟩).isLt⟩).1 = g_aut.symm y := fun {y} hy ↦ by
    exact congrArg Subtype.val (eA.apply_symm_apply ⟨g_aut.symm y, hginv_mem y hy⟩)
  let emb₂ : Sub₂ ↪[Language.graph] ℕ :=
    { toFun := fun x ↦ map₂ x.1
      inj' := hmap₂_inj
      map_fun' := fun {l} f _ ↦ Empty.elim f
      map_rel' := fun {l} r xs ↦ by
        cases r
        change TauCeti.radoGraph.Adj (map₂ (xs 0).1) (map₂ (xs 1).1) ↔
          TauCeti.radoGraph.Adj (xs 0).1 (xs 1).1
        dsimp only [map₂]
        by_cases h0 : (xs 0).1 ∈ A₂' <;> by_cases h1 : (xs 1).1 ∈ A₂'
        · rw [dite_eq_left h0, dite_eq_left h1]
          have hstep := ht_pair (eA.symm ⟨g_aut.symm (xs 0).1, hginv_mem _ h0⟩)
            (eA.symm ⟨g_aut.symm (xs 1).1, hginv_mem _ h1⟩)
          rw [heA_eq h0, heA_eq h1] at hstep
          have hgstep := hg_adj (g_aut.symm (xs 0).1) (g_aut.symm (xs 1).1)
          simp only [g_aut.apply_symm_apply] at hgstep
          exact hstep.trans hgstep.symm
        · rw [dite_eq_left h0, dite_eq_right h1]
          rcases Finset.mem_union.mp ((Finset.mem_union.mp (xs 1).2).resolve_right h1) with
            ha | hc
          · have haA := hA.mem_toFinset.mp ha
            have hstep := ht_AB (eA.symm ⟨g_aut.symm (xs 0).1, hginv_mem _ h0⟩)
              (xs 1).1 (Or.inl haA)
            rw [heA_eq h0] at hstep
            have hfix1 : g_aut (xs 1).1 = (xs 1).1 := hgfix.apply haA
            have hgstep := (hg_adj (g_aut.symm (xs 0).1) (xs 1).1).symm
            simp only [g_aut.apply_symm_apply, hfix1] at hgstep
            exact hstep.trans hgstep
          · have hcC := hCfin.mem_toFinset.mp hc
            by_cases hcAB : (xs 1).1 ∈ A ∪ B
            · have haA := hcAB.elim id fun hb ↦ hBC_disj ⟨hb, hcC⟩
              have hstep := ht_AB (eA.symm ⟨g_aut.symm (xs 0).1, hginv_mem _ h0⟩)
                (xs 1).1 (Or.inl haA)
              rw [heA_eq h0] at hstep
              have hfix1 : g_aut (xs 1).1 = (xs 1).1 := hgfix.apply haA
              have hgstep := (hg_adj (g_aut.symm (xs 0).1) (xs 1).1).symm
              simp only [g_aut.apply_symm_apply, hfix1] at hgstep
              exact hstep.trans hgstep
            · have hstep := ht_C (eA.symm ⟨g_aut.symm (xs 0).1, hginv_mem _ h0⟩)
                (xs 1).1 ⟨hcC, hcAB⟩
              rw [heA_eq h0, g_aut.apply_symm_apply] at hstep
              exact hstep
        · rw [dite_eq_right h0, dite_eq_left h1, TauCeti.radoGraph.adj_comm,
            TauCeti.radoGraph.adj_comm (xs 0).1]
          rcases Finset.mem_union.mp ((Finset.mem_union.mp (xs 0).2).resolve_right h0) with
            ha | hc
          · have haA := hA.mem_toFinset.mp ha
            have hstep := ht_AB (eA.symm ⟨g_aut.symm (xs 1).1, hginv_mem _ h1⟩)
              (xs 0).1 (Or.inl haA)
            rw [heA_eq h1] at hstep
            have hfix0 : g_aut (xs 0).1 = (xs 0).1 := hgfix.apply haA
            have hgstep := (hg_adj (g_aut.symm (xs 1).1) (xs 0).1).symm
            simp only [g_aut.apply_symm_apply, hfix0] at hgstep
            exact hstep.trans hgstep
          · have hcC := hCfin.mem_toFinset.mp hc
            by_cases hcAB : (xs 0).1 ∈ A ∪ B
            · have haA := hcAB.elim id fun hb ↦ hBC_disj ⟨hb, hcC⟩
              have hstep := ht_AB (eA.symm ⟨g_aut.symm (xs 1).1, hginv_mem _ h1⟩)
                (xs 0).1 (Or.inl haA)
              rw [heA_eq h1] at hstep
              have hfix0 : g_aut (xs 0).1 = (xs 0).1 := hgfix.apply haA
              have hgstep := (hg_adj (g_aut.symm (xs 1).1) (xs 0).1).symm
              simp only [g_aut.apply_symm_apply, hfix0] at hgstep
              exact hstep.trans hgstep
            · have hstep := ht_C (eA.symm ⟨g_aut.symm (xs 1).1, hginv_mem _ h1⟩)
                (xs 0).1 ⟨hcC, hcAB⟩
              rw [heA_eq h1, g_aut.apply_symm_apply] at hstep
              exact hstep
        · rw [dite_eq_right h0, dite_eq_right h1] }
  obtain ⟨σ₂, hσ₂⟩ := radoGraph_isUltrahomogeneous Sub₂ hSub₂_fg emb₂
  have hσ₁_eq : ∀ x ∈ dom₁, σ₁ x = map₁ x := fun x hx ↦
    (congrArg (fun f : Sub₁ ↪[Language.graph] ℕ ↦ f ⟨x, hx⟩) hσ₁).symm
  have hσ₂_eq : ∀ y ∈ dom₂, σ₂ y = map₂ y := fun y hy ↦
    (congrArg (fun f : Sub₂ ↪[Language.graph] ℕ ↦ f ⟨y, hy⟩) hσ₂).symm
  refine ⟨(a₁ ∩ A) ∪ Set.range t, (autSubgroupMulEquiv Language.graph ℕ).symm σ₁,
    (autSubgroupMulEquiv Language.graph ℕ).symm σ₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hdom : x ∈ dom₁ := Finset.mem_union_left _
      (hx.elim (fun ha ↦ Finset.mem_union_left _ (hA.mem_toFinset.mpr ha))
        (fun hb ↦ Finset.mem_union_right _ (hBfin.mem_toFinset.mpr hb)))
    have hnot : x ∉ A₁' := fun h ↦ by
      have h' := hDiff_fin.mem_toFinset.mp h
      exact hx.elim h'.2 (fun hb ↦ h'.2 (ha₁B ⟨h'.1, hb⟩))
    change σ₁ x = x
    rw [hσ₁_eq x hdom]; dsimp only [map₁]; exact dite_eq_right hnot
  · intro y hy
    have hdom : y ∈ dom₂ := Finset.mem_union_left _
      (hy.elim (fun ha ↦ Finset.mem_union_left _ (hA.mem_toFinset.mpr ha))
        (fun hc ↦ Finset.mem_union_right _ (hCfin.mem_toFinset.mpr hc)))
    have hnot : y ∉ A₂' := fun h ↦ by
      have h' := hDiff₂_fin.mem_toFinset.mp h
      exact hy.elim h'.2 (fun hc ↦ h'.2 (ha₂C ⟨h'.1, hc⟩))
    change σ₂ y = y
    rw [hσ₂_eq y hdom]; dsimp only [map₂]; exact dite_eq_right hnot
  · ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx₁, rfl⟩
      by_cases hxA : x ∈ A
      · have hdom : x ∈ dom₁ := Finset.mem_union_left _
          (Finset.mem_union_left _ (hA.mem_toFinset.mpr hxA))
        have hnot : x ∉ A₁' := fun h ↦ (hDiff_fin.mem_toFinset.mp h).2 hxA
        change σ₁ x ∈ (a₁ ∩ A) ∪ Set.range t
        rw [hσ₁_eq x hdom]; dsimp only [map₁]; rw [dite_eq_right hnot]
        exact Or.inl ⟨hx₁, hxA⟩
      · have hxA₁' : x ∈ A₁' := hDiff_fin.mem_toFinset.mpr ⟨hx₁, hxA⟩
        change σ₁ x ∈ (a₁ ∩ A) ∪ Set.range t
        rw [hσ₁_eq x (Finset.mem_union_right _ hxA₁')]; dsimp only [map₁]; rw [dite_eq_left hxA₁']
        exact Or.inr ⟨eA.symm ⟨x, hxA₁'⟩, rfl⟩
    · rintro (⟨hx₁, hxA⟩ | ⟨i, rfl⟩)
      · refine ⟨z, hx₁, ?_⟩
        have hdom : z ∈ dom₁ := Finset.mem_union_left _
          (Finset.mem_union_left _ (hA.mem_toFinset.mpr hxA))
        have hnot : z ∉ A₁' := fun h ↦ (hDiff_fin.mem_toFinset.mp h).2 hxA
        change σ₁ z = z
        rw [hσ₁_eq z hdom]; dsimp only [map₁]; exact dite_eq_right hnot
      · refine ⟨(eA i).1, (hDiff_fin.mem_toFinset.mp (eA i).2).1, ?_⟩
        change σ₁ (eA i).1 = t i
        rw [hσ₁_eq _ (Finset.mem_union_right _ (eA i).2)]; dsimp only [map₁]
        rw [dite_eq_left (eA i).2, eA.symm_apply_apply]
  · ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy₂, rfl⟩
      by_cases hyA : y ∈ A
      · have hdom : y ∈ dom₂ := Finset.mem_union_left _
          (Finset.mem_union_left _ (hA.mem_toFinset.mpr hyA))
        have hnot : y ∉ A₂' := fun h ↦ (hDiff₂_fin.mem_toFinset.mp h).2 hyA
        change σ₂ y ∈ (a₁ ∩ A) ∪ Set.range t
        rw [hσ₂_eq y hdom]; dsimp only [map₂]; rw [dite_eq_right hnot]
        rcases hga ▸ hy₂ with ⟨x, hx₁, hgx⟩
        have hxA : x = y := by
          have hfix : g_aut y = y := hgfix.apply hyA
          exact g_aut.injective (hgx.trans hfix.symm)
        exact Or.inl ⟨hxA ▸ hx₁, hyA⟩
      · have hyA₂' : y ∈ A₂' := hDiff₂_fin.mem_toFinset.mpr ⟨hy₂, hyA⟩
        change σ₂ y ∈ (a₁ ∩ A) ∪ Set.range t
        rw [hσ₂_eq y (Finset.mem_union_right _ hyA₂')]; dsimp only [map₂]; rw [dite_eq_left hyA₂']
        exact Or.inr ⟨_, rfl⟩
    · rintro (⟨hx₁, hxA⟩ | ⟨i, rfl⟩)
      · have hfix : g_aut z = z := hgfix.apply hxA
        have hz₂ : z ∈ a₂ := hga ▸ ⟨z, hx₁, hfix⟩
        refine ⟨z, hz₂, ?_⟩
        have hdom : z ∈ dom₂ := Finset.mem_union_left _
          (Finset.mem_union_left _ (hA.mem_toFinset.mpr hxA))
        have hnot : z ∉ A₂' := fun h ↦ (hDiff₂_fin.mem_toFinset.mp h).2 hxA
        change σ₂ z = z
        rw [hσ₂_eq z hdom]; dsimp only [map₂]; exact dite_eq_right hnot
      · have hmem := hDiff_fin.mem_toFinset.mp (eA i).2
        let y := g_aut (eA i).1
        have hy₂ : y ∈ a₂ := hga ▸ ⟨(eA i).1, hmem.1, rfl⟩
        have hyA : y ∉ A := fun hyA ↦ hmem.2 (by
          have hfix : g_aut y = y := hgfix.apply hyA
          exact g_aut.injective hfix ▸ hyA)
        have hyA₂' : y ∈ A₂' := hDiff₂_fin.mem_toFinset.mpr ⟨hy₂, hyA⟩
        refine ⟨y, hy₂, ?_⟩
        change σ₂ y = t i
        rw [hσ₂_eq y (Finset.mem_union_right _ hyA₂')]; dsimp only [map₂]; rw [dite_eq_left hyA₂']
        have hsub : (⟨g_aut.symm y, hginv_mem y hyA₂'⟩ : A₁') = eA i :=
          Subtype.ext (g_aut.symm_apply_apply (eA i).1)
        rw [hsub, eA.symm_apply_apply]
  · rintro z ⟨⟨_, hzA⟩ | ⟨i, rfl⟩, hzBC⟩
    · exact hzA
    · exfalso
      exact ht_avoid i (hzBC.elim
        (fun hb ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (hBfin.mem_toFinset.mpr hb)))
        (fun hc ↦ Finset.mem_union_right _ (hCfin.mem_toFinset.mpr hc)))

/-- The countable Rado random graph `(ℕ, TauCeti.radoGraph.structure)` with its automorphism
group `autSubgroup Language.graph ℕ` and `disjointIndependence` forms a supersimple
`IsSimpleForkingSystem` and `IsKimPillaySystem` over `ℵ₀`. -/
theorem isSimpleForkingSystem_disjoint_radoGraph :
    IsKimPillaySystem (disjointIndependence (U := ℕ))
      (@autSubgroup Language.graph ℕ TauCeti.radoGraph.structure) Cardinal.aleph0 ∧
    IsSupersimple (disjointIndependence (U := ℕ)) := by
  let _ := TauCeti.radoGraph.structure
  have hsys := isSimpleForkingSystem_disjointIndependence (U := ℕ)
  obtain ⟨_, _, _, hExt, hLoc⟩ :=
    isAdlerKimPillayIndependence_iff.mp isAdlerKimPillayIndependence_disjoint_radoGraph
  refine ⟨⟨⟨hsys.aleph0_le, hsys.isAbstractIndependence, hsys.isNormal,
    fun g A B C ↦ hsys.isGroupInvariant (g : Equiv.Perm ℕ) A B C,
    fun A₀ B C hA₀ hB hC ↦ ?_, fun B hB ↦ ?_⟩, hLoc⟩, isSupersimple_disjointIndependence⟩
  · have hBfin : B.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hB)
    have hCfin : C.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hC)
    obtain ⟨σ, hfix, hInd⟩ := (hasFiniteExtension_iff.mp hExt) hA₀ Set.finite_empty hCfin hBfin
      (Set.empty_subset B) (hsys.isAbstractIndependence.empty_right A₀ C)
    exact ⟨(autSubgroupMulEquiv Language.graph ℕ).symm σ, fun c hc ↦ hfix c (Or.inr hc), hInd⟩
  · have hBfin : B.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hB)
    exact ⟨B, subset_rfl, hB, isAmalgamationBase_disjoint_radoGraph hBfin⟩

/-- **Type Amalgamation (3-Amalgamation) & Lascar Inequality Package**:
1. Every `IsSimpleForkingSystem` yields 3-amalgamation over all amalgamation bases and satisfies
   Lascar's `SU`-rank symmetry/monotonicity and ordinal addition sandwich inequality.
2. The countable Rado random graph `(ℕ, TauCeti.radoGraph.structure)` realizes `IsSimpleTheory`,
   `IsKimPillaySystem` over `autSubgroup Language.graph ℕ`, and `HasIndependentTripleAmalgamation`
   over every finite base, whereas `Language.order.dlo` is not simple. -/
theorem typeAmalgamation_threeAmalgamation_lascar :
    (∀ {M : Type w} {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G] [MulAction G M]
      {κ : Cardinal.{w}}, IsSimpleForkingSystem Ind G κ → ∀ A : Set M,
        IsAmalgamationBase Ind G κ A → HasIndependentTripleAmalgamation Ind G κ A) ∧
    (∀ {M : Type w} {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G] [MulAction G M]
      {κ : Cardinal.{w}}, IsSimpleForkingSystem Ind G κ → ∀ {a b A : Set M},
      #a < κ → #b < κ → #A < κ → ∀ {α β γ α' : Ordinal.{w}},
      HasSURank Ind b A α → HasSURank Ind a (b ∪ A) β →
      HasSURank Ind (a ∪ b) A γ → HasSURank Ind a A α' →
      (β + α ≤ γ ∧ γ ≤ Ordinal.nadd β α) ∧ (Ind a b A → γ = Ordinal.nadd α' α)) ∧
    (@IsSimpleTheory Language.graph (@Language.completeTheory Language.graph ℕ
      TauCeti.radoGraph.structure) ∧
      (∀ A : Set ℕ, A.Finite →
        HasIndependentTripleAmalgamation (disjointIndependence (U := ℕ))
          (@autSubgroup Language.graph ℕ TauCeti.radoGraph.structure) Cardinal.aleph0 A) ∧
      ¬ IsSimpleTheory Language.order.dlo) := by
  refine ⟨fun hsys _ hbase ↦
      isAmalgamationBase_hasIndependentTripleAmalgamation hsys.aleph0_le hbase,
    ?_, isSimpleTheory_radoGraph, fun A hA ↦
      isAmalgamationBase_hasIndependentTripleAmalgamation le_rfl
        (isAmalgamationBase_disjoint_radoGraph hA),
    not_isSimpleTheory_dlo⟩
  intro M Ind G _ _ κ hsys a b A ha hb hA α β γ α' hα hβ hγ hα'
  exact ⟨(lascarInequality_ordinalPlus_suRankSandwich hsys ha hb hA hα hβ hγ hα').1,
    (lascarInequality_ordinalPlus_suRankSandwich hsys ha hb hA hα hβ hγ hα').2.1⟩

/- Non-vacuity and separation witnesses for `SimpleIndependence`. -/

example :
    HasIndependentTripleAmalgamation (disjointIndependence (U := ℕ))
      (@autSubgroup Language.graph ℕ TauCeti.radoGraph.structure)
      Cardinal.aleph0 ({0} : Set ℕ) ∧
    (∀ A B C : Set ℕ, C.Finite →
      (disjointIndependence A B C ↔ disjointIndependence B A C)) :=
  ⟨isAmalgamationBase_hasIndependentTripleAmalgamation le_rfl
      (isAmalgamationBase_disjoint_radoGraph (Set.finite_singleton 0)),
    fun _ _ _ _ ↦ isAbstractIndependence_disjointIndependence.comm⟩

example : ¬ IsSimpleTheory Language.order.dlo ∧
    @IsSimpleTheory Language.graph (@Language.completeTheory Language.graph ℕ
      TauCeti.radoGraph.structure) :=
  ⟨not_isSimpleTheory_dlo, isSimpleTheory_radoGraph⟩

end ThreeAmalgamationAndRado

end PaperLib.ModelTheory.NIPSimpleImaginaries

