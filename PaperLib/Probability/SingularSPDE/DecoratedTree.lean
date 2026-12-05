module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Decorated Rooted Trees and the Free Tree Algebra for Singular SPDEs

This module develops unordered rooted decorated trees `ProbabilityTheory.DecoratedTree D E` with
vertex decorations in `D` and edge decorations in `E`, their root-amalgamation commutative monoid
structure, edge-planting operators $\mathcal{I}_a$, additive homogeneities, combinatorial symmetry
factors $S(\tau)$, the free commutative tree algebra `ProbabilityTheory.TreeAlgebra R D E`, its
universal multiplicative extension, and the symmetry-factor inner product, all proved under
standard Lean axioms.

## Main declarations

* `ProbabilityTheory.DecoratedTree`, `ProbabilityTheory.DecoratedTree.node`,
  `ProbabilityTheory.DecoratedTree.rootDec`, `ProbabilityTheory.DecoratedTree.branches`,
  `ProbabilityTheory.decoratedTreeEquiv`, `ProbabilityTheory.DecoratedTree.inductionOn`,
  `ProbabilityTheory.DecoratedTree.vertexCount`, `ProbabilityTheory.instDecidableEqDecoratedTree`:
  unordered rooted decorated trees, canonical decomposition, induction, vertex count, and
  decidable equality.
* `ProbabilityTheory.instCommMonoidDecoratedTree`, `ProbabilityTheory.pureRoot`,
  `ProbabilityTheory.plant`, `ProbabilityTheory.IsPlanted`,
  `ProbabilityTheory.eq_pureRoot_mul_prod_plant`, `ProbabilityTheory.treeDeg`:
  root-amalgamation monoid, pure root decorations $X^d$, planting $\mathcal{I}_a$, unique
  factorization, and additive homogeneities.
* `ProbabilityTheory.symmFactor`, `ProbabilityTheory.symmFactor_pos`,
  `ProbabilityTheory.symmFactor_cherry_eq_two`,
  `ProbabilityTheory.symmFactor_plant_mul_plant_of_ne`,
  `ProbabilityTheory.TreeAlgebra`, `ProbabilityTheory.treeBasis`, `ProbabilityTheory.evalTreeMul`,
  `ProbabilityTheory.liftTreeAlgHom`, `ProbabilityTheory.symmPairing`,
  `ProbabilityTheory.eq_sum_symmPairing_div_symmFactor`:
  symmetry factors $S(\tau)$, free tree algebra, universal multiplicative extension, and
  symmetry-factor inner product.

## Source correspondence

* Martin Hairer, *A theory of regularity structures*, Invent. Math. **198** (2014), no. 2,
  269--504; Yvain Bruned, Martin Hairer, and Lorenzo Zambotti, *Algebraic renormalisation of
  regularity structures*, Invent. Math. **215** (2019), no. 3, 1039--1156.
* Blueprint labels (`\label{sec:dectree-overview}`): `\label{def:dectree-decorated-tree}`,
  `\label{thm:dectree-canonical-decomp}`, `\label{def:dectree-amalgamation-monoid}`,
  `\label{thm:dectree-unique-factorization}`, `\label{def:dectree-homogeneity}`,
  `\label{def:dectree-symmetry-factor}`, `\label{prop:dectree-symmetry-properties}`,
  `\label{def:dectree-tree-algebra}`, `\label{thm:dectree-universal-property}`,
  `\label{def:dectree-symm-pairing}`, `\label{thm:dectree-pairing-orthogonality}`.
-/

public section

namespace ProbabilityTheory

universe u v w

/-! ### Internal ordered tree representation and recursive permutation quotient -/

private lemma list_perm_iff_exists_fin_equiv {α : Type*} {l₁ l₂ : List α} :
    l₁.Perm l₂ ↔
      ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[σ i] := by
  constructor
  · intro h; induction h with
    | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
    | @cons _ l₁ l₂ _ ih =>
      rcases ih with ⟨σ, hσ⟩
      exact ⟨{ toFun := Fin.cases 0 fun i ↦ (σ i).succ
               invFun := Fin.cases 0 fun j ↦ (σ.symm j).succ
               left_inv := fun i ↦ Fin.cases rfl (fun i ↦ by simp) i
               right_inv := fun j ↦ Fin.cases rfl (fun j ↦ by simp) j },
        fun i ↦ Fin.cases rfl (fun i ↦ hσ i) i⟩
    | swap _ _ l =>
      let sw : Fin (l.length + 2) → Fin (l.length + 2) :=
        Fin.cases 1 (Fin.cases 0 fun k ↦ k.succ.succ)
      exact ⟨{ toFun := sw, invFun := sw
               left_inv := fun i ↦ Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl) i
               right_inv := fun i ↦ Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl) i },
        fun i ↦ Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl) i⟩
    | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨σ₁, h₁⟩; rcases ih₂ with ⟨σ₂, h₂⟩
      exact ⟨σ₁.trans σ₂, fun i ↦ (h₁ i).trans (h₂ (σ₁ i))⟩
  · rintro ⟨σ, hσ⟩
    have hl₁ : l₁ = (List.finRange l₁.length).map fun i ↦ l₁[i] :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    have hl₂ : l₂ = (List.finRange l₂.length).map fun j ↦ l₂[j] :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    have hmap : (List.finRange l₁.length).map (fun i ↦ l₁[i]) =
        ((List.finRange l₁.length).map σ).map fun j ↦ l₂[j] := by
      simp only [List.map_map]; exact List.map_congr_left fun i _ ↦ hσ i
    have hIdx : ((List.finRange l₁.length).map σ).Perm (List.finRange l₂.length) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
        (List.nodup_finRange _)]
      exact fun j ↦ by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨σ.symm j, σ.apply_symm_apply j⟩
    rw [hl₁, hmap]; conv_rhs => rw [hl₂]
    exact hIdx.map fun j ↦ l₂[j]

private lemma list_map_perm_iff_fin_equiv {α β : Type*} {l₁ l₂ : List α} (f : α → β) :
    (l₁.map f).Perm (l₂.map f) ↔
      ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, f l₁[i] = f l₂[σ i] := by
  rw [list_perm_iff_exists_fin_equiv]
  let e₁ : Fin (l₁.map f).length ≃ Fin l₁.length := finCongr (List.length_map f)
  let e₂ : Fin (l₂.map f).length ≃ Fin l₂.length := finCongr (List.length_map f)
  exact ⟨fun ⟨σ, hσ⟩ ↦
      ⟨e₁.symm.trans (σ.trans e₂), fun i ↦ by simpa [e₁, e₂] using hσ (e₁.symm i)⟩,
    fun ⟨σ, hσ⟩ ↦
      ⟨e₁.trans (σ.trans e₂.symm), fun i ↦ by simpa [e₁, e₂] using hσ (e₁ i)⟩⟩

private inductive RawTree (D : Type u) (E : Type v) : Type (max u v)
  | mk (dec : D) (children : List (E × RawTree D E))

private def RawTree.size {D : Type u} {E : Type v} : RawTree D E → ℕ
  | .mk _ cs => 1 + sizeList cs
where
  sizeList : List (E × RawTree D E) → ℕ
    | [] => 0
    | (_, t) :: rest => t.size + sizeList rest

private lemma RawTree.sizeList_eq_sum {D : Type u} {E : Type v} :
    ∀ cs : List (E × RawTree D E), RawTree.size.sizeList cs = (cs.map fun p ↦ p.2.size).sum
  | [] => rfl
  | (_, _) :: rest => by simp [RawTree.size.sizeList, RawTree.sizeList_eq_sum rest]

private lemma RawTree.mem_size_lt {D : Type u} {E : Type v} {d : D}
    {cs : List (E × RawTree D E)} {p : E × RawTree D E} (hp : p ∈ cs) :
    p.2.size < (RawTree.mk d cs).size := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun q ↦ q.2.size) hp)
  simp only [RawTree.size, RawTree.sizeList_eq_sum]; omega

private inductive RawTree.Rel {D : Type u} {E : Type v} : RawTree D E → RawTree D E → Prop
  | mk {d : D} {cs₁ cs₂ : List (E × RawTree D E)} (σ : Fin cs₁.length ≃ Fin cs₂.length)
      (he : ∀ i : Fin cs₁.length, (cs₁[i]).1 = (cs₂[σ i]).1)
      (ht : ∀ i : Fin cs₁.length, RawTree.Rel (cs₁[i]).2 (cs₂[σ i]).2) :
      RawTree.Rel (.mk d cs₁) (.mk d cs₂)

private lemma RawTree.Rel.refl {D : Type u} {E : Type v} (t : RawTree D E) : RawTree.Rel t t := by
  suffices ∀ n (t : RawTree D E), t.size ≤ n → RawTree.Rel t t from this t.size t le_rfl
  intro n; induction n with
  | zero => intro t ht; cases t with | mk _ _ => simp [RawTree.size] at ht
  | succ n ih =>
    intro t ht; cases t with | mk d cs =>
      refine RawTree.Rel.mk (Equiv.refl _) (fun _ ↦ rfl) fun i ↦ ih (cs[i]).2 ?_
      have hlt : (cs[i]).2.size < (RawTree.mk d cs).size :=
        RawTree.mem_size_lt (List.getElem_mem _)
      omega

private lemma RawTree.Rel.symm {D : Type u} {E : Type v} {t₁ t₂ : RawTree D E}
    (h : RawTree.Rel t₁ t₂) : RawTree.Rel t₂ t₁ := by
  induction h with | mk σ he _ ih =>
    exact RawTree.Rel.mk σ.symm (fun j ↦ by simpa using (he (σ.symm j)).symm)
      (fun j ↦ by simpa using ih (σ.symm j))

private lemma RawTree.Rel.trans {D : Type u} {E : Type v} {t₁ t₂ t₃ : RawTree D E}
    (h₁₂ : RawTree.Rel t₁ t₂) (h₂₃ : RawTree.Rel t₂ t₃) : RawTree.Rel t₁ t₃ := by
  induction h₁₂ generalizing t₃ with | mk σ₁ he₁ _ ih =>
    cases h₂₃ with | mk σ₂ he₂ ht₂ =>
      exact RawTree.Rel.mk (σ₁.trans σ₂)
        (fun i ↦ (he₁ i).trans (he₂ (σ₁ i))) (fun i ↦ ih i (ht₂ (σ₁ i)))

private def RawTree.setoid (D : Type u) (E : Type v) : Setoid (RawTree D E) where
  r := RawTree.Rel
  iseqv := ⟨RawTree.Rel.refl, RawTree.Rel.symm, RawTree.Rel.trans⟩

private lemma RawTree.Rel.size_eq {D : Type u} {E : Type v} {t₁ t₂ : RawTree D E}
    (h : RawTree.Rel t₁ t₂) : t₁.size = t₂.size := by
  induction h with | mk σ _ _ ih =>
    simp only [RawTree.size, RawTree.sizeList_eq_sum]; congr 1
    exact List.Perm.sum_eq ((list_map_perm_iff_fin_equiv _).mpr ⟨σ, ih⟩)

/-! ### Unordered rooted decorated trees -/

/-- An unordered finite rooted tree with vertex decorations in `D` and edge decorations in `E`. -/
def DecoratedTree (D : Type u) (E : Type v) : Type (max u v) :=
  Quotient (RawTree.setoid D E)

namespace DecoratedTree
section Structure
variable {D : Type u} {E : Type v}

private abbrev ofRaw (t : RawTree D E) : DecoratedTree D E := Quotient.mk (RawTree.setoid D E) t

private lemma rel_iff_eq_and_perm {d₁ d₂ : D} {cs₁ cs₂ : List (E × RawTree D E)} :
    RawTree.Rel (.mk d₁ cs₁) (.mk d₂ cs₂) ↔
      d₁ = d₂ ∧ (cs₁.map fun p ↦ (p.1, ofRaw p.2)).Perm (cs₂.map fun p ↦ (p.1, ofRaw p.2)) := by
  rw [list_map_perm_iff_fin_equiv]
  exact ⟨fun h ↦ by cases h with | mk σ he ht =>
      exact ⟨rfl, σ, fun i ↦ Prod.ext (he i) (Quotient.sound (ht i))⟩,
    fun ⟨hd, σ, hσ⟩ ↦ hd ▸ RawTree.Rel.mk σ (fun i ↦ (Prod.mk.inj (hσ i)).1)
      (fun i ↦ Quotient.exact (Prod.mk.inj (hσ i)).2)⟩

/-- The decoration attached to the root vertex of a decorated tree `τ`. -/
def rootDec (τ : DecoratedTree D E) : D :=
  Quotient.liftOn τ (fun | .mk d _ => d) fun _ _ h ↦ by cases h; rfl

/-- The unordered multiset of `(edgeDecoration, subtree)` branches attached to the root of `τ`. -/
def branches (τ : DecoratedTree D E) : Multiset (E × DecoratedTree D E) :=
  Quotient.liftOn τ (fun | .mk _ cs => Multiset.ofList (cs.map fun p ↦ (p.1, ofRaw p.2)))
    fun t₁ t₂ h ↦ by
      cases t₁ with | mk d₁ cs₁ => cases t₂ with | mk d₂ cs₂ =>
        exact Multiset.coe_eq_coe.mpr (rel_iff_eq_and_perm.mp h).2

private def consBranch (p : E × DecoratedTree D E) (acc : DecoratedTree D E) :
    DecoratedTree D E :=
  Quotient.liftOn₂ p.2 acc (fun t a ↦ match a with | .mk d cs => ofRaw (.mk d ((p.1, t) :: cs)))
    fun t₁ a₁ t₂ a₂ ht ha ↦ by
      cases a₁ with | mk d₁ cs₁ => cases a₂ with | mk d₂ cs₂ =>
        rcases rel_iff_eq_and_perm.mp ha with ⟨rfl, hperm⟩
        apply Quotient.sound; change RawTree.Rel _ _; rw [rel_iff_eq_and_perm]
        refine ⟨rfl, ?_⟩; simp only [List.map_cons]
        have heq : (p.1, ofRaw t₁) = (p.1, ofRaw t₂) := Prod.ext rfl (Quotient.sound ht)
        rw [heq]; exact hperm.cons _

private lemma consBranch_left_comm (p₁ p₂ : E × DecoratedTree D E) (acc : DecoratedTree D E) :
    consBranch p₁ (consBranch p₂ acc) = consBranch p₂ (consBranch p₁ acc) := by
  rcases p₁ with ⟨_, τ₁⟩; rcases p₂ with ⟨_, τ₂⟩
  refine Quotient.inductionOn₃ τ₁ τ₂ acc fun _ _ a ↦ ?_
  cases a with | mk _ _ =>
    apply Quotient.sound; change RawTree.Rel _ _
    exact rel_iff_eq_and_perm.mpr ⟨rfl, List.Perm.swap _ _ _⟩

/-- Construct a decorated rooted tree from a root decoration `d : D` and branch multiset `B`. -/
def node (d : D) (B : Multiset (E × DecoratedTree D E)) : DecoratedTree D E :=
  have : LeftCommutative (consBranch (D := D) (E := E)) := ⟨consBranch_left_comm⟩
  Multiset.foldr consBranch (ofRaw (.mk d [])) B

private lemma node_cons (d : D) (p : E × DecoratedTree D E)
    (B : Multiset (E × DecoratedTree D E)) : node d (p ::ₘ B) = consBranch p (node d B) := by
  have : LeftCommutative (consBranch (D := D) (E := E)) := ⟨consBranch_left_comm⟩
  exact Multiset.foldr_cons _ _ _ _

private lemma rootDec_consBranch (p : E × DecoratedTree D E) (acc : DecoratedTree D E) :
    (consBranch p acc).rootDec = acc.rootDec := by
  rcases p with ⟨_, τ⟩; refine Quotient.inductionOn₂ τ acc fun _ a ↦ ?_; cases a; rfl

private lemma branches_consBranch (p : E × DecoratedTree D E) (acc : DecoratedTree D E) :
    (consBranch p acc).branches = p ::ₘ acc.branches := by
  rcases p with ⟨_, τ⟩; refine Quotient.inductionOn₂ τ acc fun _ a ↦ ?_; cases a; rfl

@[simp] theorem rootDec_node (d : D) (B : Multiset (E × DecoratedTree D E)) :
    (node d B).rootDec = d := by
  induction B using Multiset.induction_on with
  | empty => rfl | cons p B ih => rw [node_cons, rootDec_consBranch, ih]

@[simp] theorem branches_node (d : D) (B : Multiset (E × DecoratedTree D E)) :
    (node d B).branches = B := by
  induction B using Multiset.induction_on with
  | empty => rfl | cons p B ih => rw [node_cons, branches_consBranch, ih]

/-- Two decorated rooted trees are equal if they have equal root decorations and branch multisets.
-/
@[ext] theorem ext {τ₁ τ₂ : DecoratedTree D E} (hd : τ₁.rootDec = τ₂.rootDec)
    (hb : τ₁.branches = τ₂.branches) : τ₁ = τ₂ := by
  refine Quotient.inductionOn₂ τ₁ τ₂ (fun t₁ t₂ hd hb ↦ ?_) hd hb
  cases t₁ with | mk d₁ cs₁ => cases t₂ with | mk d₂ cs₂ =>
    exact Quotient.sound (rel_iff_eq_and_perm.mpr ⟨hd, Multiset.coe_eq_coe.mp hb⟩)

@[simp] theorem node_rootDec_branches (τ : DecoratedTree D E) : node τ.rootDec τ.branches = τ :=
  ext (rootDec_node _ _) (branches_node _ _)

/-- The canonical constructor `DecoratedTree.node` is injective in both arguments. -/
theorem node_inj {d₁ d₂ : D} {B₁ B₂ : Multiset (E × DecoratedTree D E)} :
    node d₁ B₁ = node d₂ B₂ ↔ d₁ = d₂ ∧ B₁ = B₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg rootDec h, by simpa using congrArg branches h⟩,
    fun ⟨hd, hb⟩ ↦ hd ▸ hb ▸ rfl⟩

/-- Number of vertices of a decorated rooted tree `τ`. -/
def vertexCount (τ : DecoratedTree D E) : ℕ :=
  Quotient.liftOn τ RawTree.size fun _ _ h ↦ RawTree.Rel.size_eq h

private lemma vertexCount_consBranch (p : E × DecoratedTree D E) (acc : DecoratedTree D E) :
    (consBranch p acc).vertexCount = p.2.vertexCount + acc.vertexCount := by
  rcases p with ⟨_, τ⟩; refine Quotient.inductionOn₂ τ acc fun t a ↦ ?_
  cases a with | mk _ cs =>
    change 1 + (t.size + RawTree.size.sizeList cs) = t.size + (1 + RawTree.size.sizeList cs)
    omega

@[simp] theorem vertexCount_node (d : D) (B : Multiset (E × DecoratedTree D E)) :
    (node d B).vertexCount = 1 + (B.map fun p ↦ p.2.vertexCount).sum := by
  induction B using Multiset.induction_on with
  | empty => rfl
  | cons p B ih =>
    rw [node_cons, vertexCount_consBranch, ih, Multiset.map_cons, Multiset.sum_cons]; omega

/-- Every decorated rooted tree has at least one vertex (its root). -/
theorem vertexCount_pos (τ : DecoratedTree D E) : 0 < τ.vertexCount := by
  rw [← τ.node_rootDec_branches, vertexCount_node]; omega

/-- Every subtree attached to a branch of `τ` has strictly fewer vertices than `τ`. -/
theorem vertexCount_mem_branches_lt {τ : DecoratedTree D E} {p : E × DecoratedTree D E}
    (hp : p ∈ τ.branches) : p.2.vertexCount < τ.vertexCount := by
  rcases Multiset.exists_cons_of_mem (Multiset.mem_map_of_mem (fun q ↦ q.2.vertexCount) hp) with
    ⟨t, ht⟩
  conv_rhs => rw [← τ.node_rootDec_branches, vertexCount_node]
  rw [ht, Multiset.sum_cons]; omega

/-- Structural induction principle for unordered rooted decorated trees. -/
theorem inductionOn {motive : DecoratedTree D E → Prop} (τ : DecoratedTree D E)
    (h : ∀ (d : D) (B : Multiset (E × DecoratedTree D E)),
      (∀ p ∈ B, motive p.2) → motive (node d B)) : motive τ := by
  suffices ∀ n (σ : DecoratedTree D E), σ.vertexCount = n → motive σ from this τ.vertexCount τ rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro σ hσ; rw [← σ.node_rootDec_branches]
    exact h σ.rootDec σ.branches fun p hp ↦
      ih p.2.vertexCount (hσ ▸ vertexCount_mem_branches_lt hp) p.2 rfl

/-- Recursive decision procedure for equality of decorated rooted trees. -/
def decEq [DecidableEq D] [DecidableEq E] (τ₁ τ₂ : DecoratedTree D E) : Decidable (τ₁ = τ₂) :=
  if hcnt : τ₁.vertexCount = τ₂.vertexCount then
    if hd : τ₁.rootDec = τ₂.rootDec then
      have : DecidableEq {σ : DecoratedTree D E // σ.vertexCount < τ₁.vertexCount} :=
        fun ⟨σ₁, _⟩ ⟨σ₂, _⟩ ↦
          have : σ₁.vertexCount + σ₂.vertexCount < τ₁.vertexCount + τ₂.vertexCount := by omega
          match decEq σ₁ σ₂ with
          | isTrue h => isTrue (Subtype.ext h)
          | isFalse h => isFalse fun heq ↦ h (congrArg Subtype.val heq)
      let liftB (B : Multiset (E × DecoratedTree D E))
          (hB : ∀ p ∈ B, p.2.vertexCount < τ₁.vertexCount) :
          Multiset (E × {σ : DecoratedTree D E // σ.vertexCount < τ₁.vertexCount}) :=
        B.pmap (fun p hp ↦ (p.1, ⟨p.2, hp⟩)) hB
      let hB₁ := fun (_ : E × DecoratedTree D E) hp ↦ vertexCount_mem_branches_lt hp
      let hB₂ := fun (_ : E × DecoratedTree D E) hp ↦ hcnt ▸ vertexCount_mem_branches_lt hp
      if hb : liftB τ₁.branches hB₁ = liftB τ₂.branches hB₂ then
        isTrue <| ext hd <| by
          have hmap : ∀ B hB, (liftB B hB).map (fun q ↦ (q.1, q.2.1)) = B := fun B _ ↦ by
            simp [liftB, Multiset.map_pmap, Multiset.pmap_eq_map]
          rw [← hmap τ₁.branches hB₁, ← hmap τ₂.branches hB₂]
          exact congrArg (Multiset.map fun q ↦ (q.1, q.2.1)) hb
      else isFalse fun h ↦ by subst h; exact hb rfl
    else isFalse fun h ↦ hd (congrArg rootDec h)
  else isFalse fun h ↦ hcnt (congrArg vertexCount h)
termination_by τ₁.vertexCount + τ₂.vertexCount

end Structure
end DecoratedTree

/-- Canonical equivalence identifying `DecoratedTree D E` with a root decoration and a multiset of
edge-decorated subtrees. -/
def decoratedTreeEquiv (D : Type u) (E : Type v) :
    (D × Multiset (E × DecoratedTree D E)) ≃ DecoratedTree D E where
  toFun x := DecoratedTree.node x.1 x.2
  invFun τ := (τ.rootDec, τ.branches)
  left_inv x := Prod.ext (DecoratedTree.rootDec_node x.1 x.2)
    (DecoratedTree.branches_node x.1 x.2)
  right_inv τ := DecoratedTree.node_rootDec_branches τ

@[simp] theorem decoratedTreeEquiv_apply {D : Type u} {E : Type v}
    (x : D × Multiset (E × DecoratedTree D E)) :
    decoratedTreeEquiv D E x = DecoratedTree.node x.1 x.2 := by rfl

@[simp] theorem decoratedTreeEquiv_symm_apply {D : Type u} {E : Type v} (τ : DecoratedTree D E) :
    (decoratedTreeEquiv D E).symm τ = (τ.rootDec, τ.branches) := by rfl

/-- Decidable equality on `DecoratedTree D E` from decidable equality on `D` and `E`. -/
instance instDecidableEqDecoratedTree {D : Type u} {E : Type v}
    [DecidableEq D] [DecidableEq E] : DecidableEq (DecoratedTree D E) :=
  DecoratedTree.decEq

/-! ### Root amalgamation monoid, planting $\mathcal{I}_a$, and additive homogeneity -/

/-- Commutative monoid structure on `DecoratedTree D E` given by root amalgamation. -/
instance instCommMonoidDecoratedTree {D : Type u} {E : Type v} [AddCommMonoid D] :
    CommMonoid (DecoratedTree D E) :=
  let mul (τ₁ τ₂ : DecoratedTree D E) : DecoratedTree D E :=
    DecoratedTree.node (τ₁.rootDec + τ₂.rootDec) (τ₁.branches + τ₂.branches)
  { one := DecoratedTree.node 0 0, mul := mul
    mul_assoc := fun a b c ↦ show mul (mul a b) c = mul a (mul b c) by
      apply DecoratedTree.ext <;> simp [mul, add_assoc]
    one_mul := fun a ↦ show mul (DecoratedTree.node 0 0) a = a by
      apply DecoratedTree.ext <;> simp [mul]
    mul_one := fun a ↦ show mul a (DecoratedTree.node 0 0) = a by
      apply DecoratedTree.ext <;> simp [mul]
    mul_comm := fun a b ↦ show mul a b = mul b a by
      apply DecoratedTree.ext <;> simp [mul, add_comm] }

namespace DecoratedTree
section MonoidAPI
variable {D : Type u} {E : Type v} [AddCommMonoid D]
theorem one_def : (1 : DecoratedTree D E) = node 0 0 := by rfl

@[simp] theorem rootDec_one : (1 : DecoratedTree D E).rootDec = 0 := rootDec_node 0 0

@[simp] theorem branches_one : (1 : DecoratedTree D E).branches = 0 := branches_node 0 0

theorem mul_def (τ₁ τ₂ : DecoratedTree D E) :
    τ₁ * τ₂ = node (τ₁.rootDec + τ₂.rootDec) (τ₁.branches + τ₂.branches) := by rfl

@[simp] theorem rootDec_mul (τ₁ τ₂ : DecoratedTree D E) :
    (τ₁ * τ₂).rootDec = τ₁.rootDec + τ₂.rootDec := rootDec_node _ _

@[simp] theorem branches_mul (τ₁ τ₂ : DecoratedTree D E) :
    (τ₁ * τ₂).branches = τ₁.branches + τ₂.branches := branches_node _ _

@[simp] theorem node_mul_node (d₁ d₂ : D) (B₁ B₂ : Multiset (E × DecoratedTree D E)) :
    node d₁ B₁ * node d₂ B₂ = node (d₁ + d₂) (B₁ + B₂) := by apply ext <;> simp

@[simp] theorem rootDec_multiset_prod (s : Multiset (DecoratedTree D E)) :
    s.prod.rootDec = (s.map rootDec).sum := by
  induction s using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]

@[simp] theorem branches_multiset_prod (s : Multiset (DecoratedTree D E)) :
    s.prod.branches = (s.map branches).sum := by
  induction s using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]
end MonoidAPI
end DecoratedTree

section PureRootAndPlanting
variable {D : Type u} {E : Type v}

/-- Single-vertex tree $X^d$ with root decoration `d` and no outgoing branches. -/
def pureRoot (d : D) : DecoratedTree D E := DecoratedTree.node d 0

theorem pureRoot_def (d : D) : (pureRoot d : DecoratedTree D E) = DecoratedTree.node d 0 := by rfl

@[simp] theorem rootDec_pureRoot (d : D) : (pureRoot d : DecoratedTree D E).rootDec = d :=
  DecoratedTree.rootDec_node d 0

@[simp] theorem branches_pureRoot (d : D) : (pureRoot d : DecoratedTree D E).branches = 0 :=
  DecoratedTree.branches_node d 0

@[simp] theorem vertexCount_pureRoot (d : D) : (pureRoot d : DecoratedTree D E).vertexCount = 1 :=
  by simp [pureRoot_def]

@[simp] theorem pureRoot_zero [AddCommMonoid D] : (pureRoot (0 : D) : DecoratedTree D E) = 1 := by
  rfl

/-- Addition of root decorations corresponds to tree multiplication of pure-root trees. -/
theorem pureRoot_add [AddCommMonoid D] (d₁ d₂ : D) :
    (pureRoot (d₁ + d₂) : DecoratedTree D E) = pureRoot d₁ * pureRoot d₂ := by
  apply DecoratedTree.ext <;> simp

/-- The planting operator $\mathcal{I}_a(\tau)$ attaching `τ` to a new zero-decorated root via an
edge decorated by `a : E`. -/
def plant [Zero D] (a : E) (τ : DecoratedTree D E) : DecoratedTree D E :=
  DecoratedTree.node 0 {(a, τ)}

theorem plant_def [Zero D] (a : E) (τ : DecoratedTree D E) :
    plant a τ = DecoratedTree.node 0 {(a, τ)} := by rfl

@[simp] theorem rootDec_plant [Zero D] (a : E) (τ : DecoratedTree D E) :
    (plant a τ).rootDec = 0 := DecoratedTree.rootDec_node 0 {(a, τ)}

@[simp] theorem branches_plant [Zero D] (a : E) (τ : DecoratedTree D E) :
    (plant a τ).branches = {(a, τ)} := DecoratedTree.branches_node 0 {(a, τ)}

@[simp] theorem vertexCount_plant [Zero D] (a : E) (τ : DecoratedTree D E) :
    (plant a τ).vertexCount = 1 + τ.vertexCount := by simp [plant_def]

@[simp] theorem plant_inj [Zero D] {a₁ a₂ : E} {τ₁ τ₂ : DecoratedTree D E} :
    plant a₁ τ₁ = plant a₂ τ₂ ↔ a₁ = a₂ ∧ τ₁ = τ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hτ⟩ ↦ ha ▸ hτ ▸ rfl⟩
  have hb : ({(a₁, τ₁)} : Multiset (E × DecoratedTree D E)) = {(a₂, τ₂)} := by
    simpa using congrArg DecoratedTree.branches h
  simpa using Multiset.singleton_inj.mp hb

/-- For each edge label `a`, the planting operator `plant a` is injective. -/
theorem plant_injective [Zero D] (a : E) :
    Function.Injective (plant a : DecoratedTree D E → DecoratedTree D E) :=
  fun _ _ h ↦ (plant_inj.mp h).2

/-- A decorated tree is planted if it equals $\mathcal{I}_a(\sigma)$ for some `a` and `σ`. -/
def IsPlanted [Zero D] (τ : DecoratedTree D E) : Prop :=
  ∃ (a : E) (σ : DecoratedTree D E), τ = plant a σ

theorem isPlanted_def [Zero D] (τ : DecoratedTree D E) :
    IsPlanted τ ↔ ∃ (a : E) (σ : DecoratedTree D E), τ = plant a σ := by rfl

/-- A decorated tree is planted iff its root decoration is `0` and it has one root branch. -/
theorem isPlanted_iff [Zero D] (τ : DecoratedTree D E) :
    IsPlanted τ ↔ τ.rootDec = 0 ∧ τ.branches.card = 1 := by
  refine ⟨fun ⟨a, σ, h⟩ ↦ by subst h; simp, fun ⟨hd, hc⟩ ↦ ?_⟩
  rcases Multiset.card_eq_one.mp hc with ⟨⟨a, σ⟩, hb⟩
  exact ⟨a, σ, DecoratedTree.ext (by simp [hd]) (by simp [hb])⟩

@[simp] theorem isPlanted_plant [Zero D] (a : E) (τ : DecoratedTree D E) :
    IsPlanted (plant a τ) := ⟨a, τ, rfl⟩

@[simp] theorem not_isPlanted_one [AddCommMonoid D] : ¬ IsPlanted (1 : DecoratedTree D E) := by
  rw [isPlanted_iff]; simp

/-- Unique factorization of `τ` into its pure root decoration and planted root branches. -/
theorem eq_pureRoot_mul_prod_plant [AddCommMonoid D] (τ : DecoratedTree D E) :
    τ = pureRoot τ.rootDec * (τ.branches.map fun p ↦ plant p.1 p.2).prod := by
  apply DecoratedTree.ext <;> simp [Multiset.map_map]

end PureRootAndPlanting

section Homogeneity
variable {D : Type u} {E : Type v} {M : Type w} [AddCommMonoid M]

private def RawTree.deg (wD : D → M) (wE : E → M) : RawTree D E → M
  | .mk d cs => wD d + degList cs
where
  degList : List (E × RawTree D E) → M
    | [] => 0
    | (e, t) :: rest => (wE e + RawTree.deg wD wE t) + degList rest

private lemma RawTree.degList_eq_sum (wD : D → M) (wE : E → M) :
    ∀ cs : List (E × RawTree D E),
      RawTree.deg.degList wD wE cs = (cs.map fun p ↦ wE p.1 + RawTree.deg wD wE p.2).sum
  | [] => rfl
  | (_, _) :: rest => by simp [RawTree.deg.degList, RawTree.degList_eq_sum wD wE rest]

private lemma RawTree.Rel.deg_eq (wD : D → M) (wE : E → M) {t₁ t₂ : RawTree D E}
    (h : RawTree.Rel t₁ t₂) : RawTree.deg wD wE t₁ = RawTree.deg wD wE t₂ := by
  induction h with | @mk d cs₁ cs₂ σ he _ ih =>
    simp only [RawTree.deg, RawTree.degList_eq_sum]; congr 1
    exact List.Perm.sum_eq ((list_map_perm_iff_fin_equiv _).mpr
      ⟨σ, fun i ↦ congrArg₂ (· + ·) (congrArg wE (he i)) (ih i)⟩)

/-- Additive degree (homogeneity) of `τ`, summing `wD` over vertices and `wE` over edges. -/
def treeDeg (wD : D → M) (wE : E → M) (τ : DecoratedTree D E) : M :=
  Quotient.liftOn τ (RawTree.deg wD wE) fun _ _ h ↦ RawTree.Rel.deg_eq wD wE h

private lemma treeDeg_consBranch (wD : D → M) (wE : E → M) (p : E × DecoratedTree D E)
    (acc : DecoratedTree D E) :
    treeDeg wD wE (DecoratedTree.consBranch p acc) =
      (wE p.1 + treeDeg wD wE p.2) + treeDeg wD wE acc := by
  rcases p with ⟨e, τ⟩; refine Quotient.inductionOn₂ τ acc fun t a ↦ ?_
  cases a with | mk d cs =>
    change wD d + ((wE e + RawTree.deg wD wE t) + RawTree.deg.degList wD wE cs) =
      (wE e + RawTree.deg wD wE t) + (wD d + RawTree.deg.degList wD wE cs)
    abel

@[simp] theorem treeDeg_node (wD : D → M) (wE : E → M) (d : D)
    (B : Multiset (E × DecoratedTree D E)) :
    treeDeg wD wE (DecoratedTree.node d B) =
      wD d + (B.map fun p ↦ wE p.1 + treeDeg wD wE p.2).sum := by
  induction B using Multiset.induction_on with
  | empty =>
    change RawTree.deg wD wE (.mk d []) = wD d + 0; simp [RawTree.deg, RawTree.deg.degList]
  | cons p B ih =>
    rw [DecoratedTree.node_cons, treeDeg_consBranch, ih, Multiset.map_cons, Multiset.sum_cons]
    abel

@[simp] theorem treeDeg_pureRoot (wD : D → M) (wE : E → M) (d : D) :
    treeDeg wD wE (pureRoot d : DecoratedTree D E) = wD d := by simp [pureRoot_def]

@[simp] theorem treeDeg_one [AddCommMonoid D] (wD : D →+ M) (wE : E → M) :
    treeDeg wD wE (1 : DecoratedTree D E) = 0 := by simp [DecoratedTree.one_def]

@[simp] theorem treeDeg_plant [AddCommMonoid D] (wD : D →+ M) (wE : E → M)
    (a : E) (τ : DecoratedTree D E) :
    treeDeg wD wE (plant a τ) = wE a + treeDeg wD wE τ := by simp [plant_def]

@[simp] theorem treeDeg_mul [AddCommMonoid D] (wD : D →+ M) (wE : E → M)
    (τ₁ τ₂ : DecoratedTree D E) :
    treeDeg wD wE (τ₁ * τ₂) = treeDeg wD wE τ₁ + treeDeg wD wE τ₂ := by
  conv_rhs => rw [← τ₁.node_rootDec_branches, ← τ₂.node_rootDec_branches]
  rw [DecoratedTree.mul_def, treeDeg_node, treeDeg_node, treeDeg_node, map_add, Multiset.map_add,
    Multiset.sum_add]
  abel

end Homogeneity

/-! ### Combinatorial symmetry factor $S(\tau)$ -/

section SymmetryFactor
variable {D : Type u} {E : Type v} [DecidableEq D] [DecidableEq E]

/-- Combinatorial symmetry factor $S(\tau)$ parameterized by local root weight `rootSymm`. -/
def symmFactor (rootSymm : D → ℕ) (τ : DecoratedTree D E) : ℕ :=
  rootSymm τ.rootDec *
    (τ.branches.toFinset.attach.prod fun ⟨p, hp⟩ ↦
      have : p.2.vertexCount < τ.vertexCount :=
        DecoratedTree.vertexCount_mem_branches_lt (Multiset.mem_toFinset.mp hp)
      symmFactor rootSymm p.2 ^ τ.branches.count p * (τ.branches.count p).factorial)
termination_by τ.vertexCount

@[simp] theorem symmFactor_node (rootSymm : D → ℕ) (d : D)
    (B : Multiset (E × DecoratedTree D E)) :
    symmFactor rootSymm (DecoratedTree.node d B) =
      rootSymm d * B.toFinset.prod fun p ↦
        symmFactor rootSymm p.2 ^ B.count p * (B.count p).factorial := by
  conv_lhs => rw [symmFactor]
  rw [Finset.prod_attach (f := fun p ↦
    symmFactor rootSymm p.2 ^ (DecoratedTree.node d B).branches.count p *
      ((DecoratedTree.node d B).branches.count p).factorial)]
  simp only [DecoratedTree.rootDec_node, DecoratedTree.branches_node]

/-- Positivity of `symmFactor rootSymm τ` whenever `rootSymm` is everywhere positive. -/
theorem symmFactor_pos {rootSymm : D → ℕ} (hpos : ∀ d, 0 < rootSymm d)
    (τ : DecoratedTree D E) : 0 < symmFactor rootSymm τ := by
  induction τ using DecoratedTree.inductionOn with | h d B ih =>
    rw [symmFactor_node]
    refine Nat.mul_pos (hpos d) (Finset.prod_induction _ (0 < ·) (fun _ _ ↦ Nat.mul_pos)
      zero_lt_one fun p hp ↦ ?_)
    exact Nat.mul_pos (pow_pos (ih p (Multiset.mem_toFinset.mp hp)) _) (Nat.factorial_pos _)

@[simp] theorem symmFactor_pureRoot (rootSymm : D → ℕ) (d : D) :
    symmFactor rootSymm (pureRoot d : DecoratedTree D E) = rootSymm d := by simp [pureRoot_def]

theorem symmFactor_one_eq [AddCommMonoid D] (rootSymm : D → ℕ) :
    symmFactor rootSymm (1 : DecoratedTree D E) = rootSymm 0 := by simp [DecoratedTree.one_def]

@[simp] theorem symmFactor_one [AddCommMonoid D] {rootSymm : D → ℕ} (h0 : rootSymm 0 = 1) :
    symmFactor rootSymm (1 : DecoratedTree D E) = 1 := by simp [symmFactor_one_eq, h0]

theorem symmFactor_plant_eq [Zero D] (rootSymm : D → ℕ) (a : E) (τ : DecoratedTree D E) :
    symmFactor rootSymm (plant a τ) = rootSymm 0 * symmFactor rootSymm τ := by simp [plant_def]

@[simp] theorem symmFactor_plant [Zero D] {rootSymm : D → ℕ} (h0 : rootSymm 0 = 1)
    (a : E) (τ : DecoratedTree D E) :
    symmFactor rootSymm (plant a τ) = symmFactor rootSymm τ := by simp [symmFactor_plant_eq, h0]

/-- Squaring a planted branch $\mathcal{I}_a(\tau)$ gives symmetry factor $2 \, S(\tau)^2$. -/
theorem symmFactor_plant_mul_plant_self [AddCommMonoid D] {rootSymm : D → ℕ}
    (h0 : rootSymm 0 = 1) (a : E) (τ : DecoratedTree D E) :
    symmFactor rootSymm (plant a τ * plant a τ) = 2 * symmFactor rootSymm τ ^ 2 := by
  have hb : ({(a, τ)} + {(a, τ)} : Multiset (E × DecoratedTree D E)) = {(a, τ), (a, τ)} := rfl
  rw [plant_def, DecoratedTree.node_mul_node, add_zero, hb, symmFactor_node, h0, one_mul]
  have hfin : ({(a, τ), (a, τ)} : Multiset (E × DecoratedTree D E)).toFinset = {(a, τ)} := by
    ext x; simp
  have hcnt : ({(a, τ), (a, τ)} : Multiset (E × DecoratedTree D E)).count (a, τ) = 2 := by simp
  rw [hfin, Finset.prod_singleton, hcnt]; dsimp; ring

/-- Symmetric cherry tree $\mathcal{I}_a(\mathbf{1}) \mathcal{I}_a(\mathbf{1})$ has $S = 2$. -/
theorem symmFactor_cherry_eq_two [AddCommMonoid D] {rootSymm : D → ℕ}
    (h0 : rootSymm 0 = 1) (a : E) :
    symmFactor rootSymm (plant a (1 : DecoratedTree D E) * plant a 1) = 2 := by
  rw [symmFactor_plant_mul_plant_self h0, symmFactor_one h0]; rfl

/-- Asymmetric cherry tree $\mathcal{I}_{a_1}(\mathbf{1}) \mathcal{I}_{a_2}(\mathbf{1})$
($a_1 \ne a_2$) has $S = 1$. -/
theorem symmFactor_plant_mul_plant_of_ne [AddCommMonoid D] {rootSymm : D → ℕ}
    (h0 : rootSymm 0 = 1) {a₁ a₂ : E} (hne : a₁ ≠ a₂) :
    symmFactor rootSymm (plant a₁ (1 : DecoratedTree D E) * plant a₂ 1) = 1 := by
  let p₁ : E × DecoratedTree D E := (a₁, 1); let p₂ : E × DecoratedTree D E := (a₂, 1)
  have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg Prod.fst h)
  have hb : ({p₁} + {p₂} : Multiset (E × DecoratedTree D E)) = {p₁, p₂} := rfl
  rw [plant_def, plant_def, DecoratedTree.node_mul_node, add_zero, hb, symmFactor_node, h0,
    one_mul]
  have hfin : ({p₁, p₂} : Multiset (E × DecoratedTree D E)).toFinset = {p₁, p₂} := by ext x; simp
  have hc₁ : ({p₁, p₂} : Multiset (E × DecoratedTree D E)).count p₁ = 1 := by simp [hpne]
  have hc₂ : ({p₁, p₂} : Multiset (E × DecoratedTree D E)).count p₂ = 1 := by simp [hpne.symm]
  rw [hfin, Finset.prod_pair hpne, hc₁, hc₂]; simp [p₁, p₂, h0]

end SymmetryFactor

/-! ### Free commutative tree algebra and universal multiplicative extension -/

/-- The free commutative algebra generated by decorated rooted trees under root amalgamation. -/
abbrev TreeAlgebra (R : Type w) (D : Type u) (E : Type v) [CommSemiring R] :=
  MonoidAlgebra R (DecoratedTree D E)

section TreeBasis
variable (R : Type w) (D : Type u) (E : Type v) [CommSemiring R] [AddCommMonoid D]

/-- Canonical basis element $\mathbf{1}_\tau$ of `τ` in `MonoidAlgebra R (DecoratedTree D E)`. -/
noncomputable def treeBasis (τ : DecoratedTree D E) : MonoidAlgebra R (DecoratedTree D E) :=
  MonoidAlgebra.of R (DecoratedTree D E) τ

theorem treeBasis_def (τ : DecoratedTree D E) :
    treeBasis R D E τ = MonoidAlgebra.of R (DecoratedTree D E) τ := by rfl

theorem treeBasis_eq_single (τ : DecoratedTree D E) :
    treeBasis R D E τ = MonoidAlgebra.single τ 1 := by simp [treeBasis_def]

theorem coeff_treeBasis (τ : DecoratedTree D E) :
    (treeBasis R D E τ).coeff = Finsupp.single τ 1 := by simp [treeBasis_eq_single]

@[simp] theorem treeBasis_one : treeBasis R D E 1 = 1 :=
  map_one (MonoidAlgebra.of R (DecoratedTree D E))

@[simp] theorem treeBasis_mul (τ₁ τ₂ : DecoratedTree D E) :
    treeBasis R D E (τ₁ * τ₂) = treeBasis R D E τ₁ * treeBasis R D E τ₂ :=
  map_mul (MonoidAlgebra.of R (DecoratedTree D E)) τ₁ τ₂

theorem smul_treeBasis (r : R) (τ : DecoratedTree D E) :
    r • treeBasis R D E τ = MonoidAlgebra.single τ r := by simp [treeBasis_def]

/-- The basis elements `treeBasis R D E` are `R`-linearly independent in `TreeAlgebra R D E`. -/
theorem linearIndependent_treeBasis : LinearIndependent R (treeBasis R D E) := by
  have h : treeBasis R D E = MonoidAlgebra.basis (DecoratedTree D E) R := by
    ext τ; simp [treeBasis_eq_single]
  rw [h]; exact (MonoidAlgebra.basis (DecoratedTree D E) R).linearIndependent

end TreeBasis

section EvalTreeMul
variable {D : Type u} {E : Type v} {A : Type*} [AddCommMonoid D] [CommMonoid A]

/-- Multiplicative evaluation `DecoratedTree D E →* A` determined by `fRoot` and `fBranch`. -/
def evalTreeMul (fRoot : D → A) (hf0 : fRoot 0 = 1)
    (hfadd : ∀ d₁ d₂, fRoot (d₁ + d₂) = fRoot d₁ * fRoot d₂)
    (fBranch : E → DecoratedTree D E → A) : DecoratedTree D E →* A where
  toFun τ := fRoot τ.rootDec * (τ.branches.map fun p ↦ fBranch p.1 p.2).prod
  map_one' := by simp [hf0]
  map_mul' _ _ := by
    simp only [DecoratedTree.rootDec_mul, DecoratedTree.branches_mul, hfadd, Multiset.map_add,
      Multiset.prod_add]
    ac_rfl

section EvalAPI
variable (fRoot : D → A) (hf0 : fRoot 0 = 1)
  (hfadd : ∀ d₁ d₂, fRoot (d₁ + d₂) = fRoot d₁ * fRoot d₂) (fBranch : E → DecoratedTree D E → A)
theorem evalTreeMul_apply (τ : DecoratedTree D E) :
    evalTreeMul fRoot hf0 hfadd fBranch τ =
      fRoot τ.rootDec * (τ.branches.map fun p ↦ fBranch p.1 p.2).prod := by rfl

@[simp] theorem evalTreeMul_node (d : D) (B : Multiset (E × DecoratedTree D E)) :
    evalTreeMul fRoot hf0 hfadd fBranch (DecoratedTree.node d B) =
      fRoot d * (B.map fun p ↦ fBranch p.1 p.2).prod := by simp [evalTreeMul_apply]

@[simp] theorem evalTreeMul_pureRoot (d : D) :
    evalTreeMul fRoot hf0 hfadd fBranch (pureRoot d) = fRoot d := by simp [evalTreeMul_apply]

@[simp] theorem evalTreeMul_plant (a : E) (τ : DecoratedTree D E) :
    evalTreeMul fRoot hf0 hfadd fBranch (plant a τ) = fBranch a τ := by
  simp [evalTreeMul_apply, hf0]
end EvalAPI

/-- Uniqueness of `evalTreeMul` among monoid homomorphisms matching `fRoot` and `fBranch`. -/
theorem evalTreeMul_unique {fRoot : D → A} (hf0 : fRoot 0 = 1)
    (hfadd : ∀ d₁ d₂, fRoot (d₁ + d₂) = fRoot d₁ * fRoot d₂)
    {fBranch : E → DecoratedTree D E → A} {G : DecoratedTree D E →* A}
    (hRoot : ∀ d, G (pureRoot d) = fRoot d) (hBranch : ∀ a σ, G (plant a σ) = fBranch a σ) :
    G = evalTreeMul fRoot hf0 hfadd fBranch := by
  ext τ; conv_lhs => rw [eq_pureRoot_mul_prod_plant τ]
  rw [map_mul, hRoot, map_multiset_prod, evalTreeMul_apply]; congr 1; rw [Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun p _ ↦ hBranch p.1 p.2)

end EvalTreeMul

section LiftTreeAlgHom
variable (R : Type w) {D : Type u} {E : Type v} {A : Type*}
  [CommSemiring R] [AddCommMonoid D] [CommSemiring A] [Algebra R A]

/-- Universal `R`-algebra homomorphism out of `MonoidAlgebra R (DecoratedTree D E)` extending a
multiplicative root assignment `fRoot` and planted-branch map `fBranch`. -/
noncomputable def liftTreeAlgHom (fRoot : D → A) (hf0 : fRoot 0 = 1)
    (hfadd : ∀ d₁ d₂, fRoot (d₁ + d₂) = fRoot d₁ * fRoot d₂)
    (fBranch : E → DecoratedTree D E → A) : MonoidAlgebra R (DecoratedTree D E) →ₐ[R] A :=
  MonoidAlgebra.lift R A (DecoratedTree D E) (evalTreeMul fRoot hf0 hfadd fBranch)

section LiftAPI
variable (fRoot : D → A) (hf0 : fRoot 0 = 1)
  (hfadd : ∀ d₁ d₂, fRoot (d₁ + d₂) = fRoot d₁ * fRoot d₂) (fBranch : E → DecoratedTree D E → A)
@[simp] theorem liftTreeAlgHom_single (τ : DecoratedTree D E) (r : R) :
    liftTreeAlgHom R fRoot hf0 hfadd fBranch (MonoidAlgebra.single τ r) =
      r • evalTreeMul fRoot hf0 hfadd fBranch τ := MonoidAlgebra.lift_single _ τ r

@[simp] theorem liftTreeAlgHom_treeBasis (τ : DecoratedTree D E) :
    liftTreeAlgHom R fRoot hf0 hfadd fBranch (treeBasis R D E τ) =
      evalTreeMul fRoot hf0 hfadd fBranch τ := by simp [treeBasis_eq_single]
end LiftAPI

/-- Universal property of `liftTreeAlgHom` on pure-root and planted generators. -/
theorem liftTreeAlgHom_unique {fRoot : D → A} (hf0 : fRoot 0 = 1)
    (hfadd : ∀ d₁ d₂, fRoot (d₁ + d₂) = fRoot d₁ * fRoot d₂)
    {fBranch : E → DecoratedTree D E → A} {Φ : MonoidAlgebra R (DecoratedTree D E) →ₐ[R] A}
    (hRoot : ∀ d, Φ (treeBasis R D E (pureRoot d)) = fRoot d)
    (hBranch : ∀ a σ, Φ (treeBasis R D E (plant a σ)) = fBranch a σ) :
    Φ = liftTreeAlgHom R fRoot hf0 hfadd fBranch := by
  rw [MonoidAlgebra.lift_unique' Φ, liftTreeAlgHom]; congr 1
  exact evalTreeMul_unique hf0 hfadd hRoot hBranch

end LiftTreeAlgHom

/-! ### Symmetry-factor bilinear pairing and coordinate expansion -/

section SymmPairing
variable {D : Type u} {E : Type v} [DecidableEq D] [DecidableEq E]

/-- Symmetric $\mathbb{R}$-bilinear pairing on `MonoidAlgebra ℝ (DecoratedTree D E)` in which
distinct trees are orthogonal and $\langle \mathbf{1}_\tau, \mathbf{1}_\tau \rangle = S(\tau)$. -/
noncomputable def symmPairing (rootSymm : D → ℕ) :
    MonoidAlgebra ℝ (DecoratedTree D E) →ₗ[ℝ]
      MonoidAlgebra ℝ (DecoratedTree D E) →ₗ[ℝ] ℝ :=
  (Finsupp.lsum ℝ fun σ : DecoratedTree D E ↦
    (LinearMap.ringLmapEquivSelf ℝ ℝ (MonoidAlgebra ℝ (DecoratedTree D E) →ₗ[ℝ] ℝ)).symm
      ((symmFactor rootSymm σ : ℝ) •
        (Finsupp.lapply σ ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

theorem symmPairing_single_left (rootSymm : D → ℕ) (σ : DecoratedTree D E) (a : ℝ)
    (y : MonoidAlgebra ℝ (DecoratedTree D E)) :
    symmPairing rootSymm (MonoidAlgebra.single σ a) y =
      a * y.coeff σ * (symmFactor rootSymm σ : ℝ) := by
  simp only [symmPairing, LinearMap.coe_comp, Function.comp_apply]
  have hc : (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap (MonoidAlgebra.single σ a) =
      Finsupp.single σ a := rfl
  rw [hc, Finsupp.lsum_single]; simp only [LinearMap.ringLmapEquivSelf_symm_apply]
  change a * ((symmFactor rootSymm σ : ℝ) * y.coeff σ) =
    a * y.coeff σ * (symmFactor rootSymm σ : ℝ)
  ring

@[simp] theorem symmPairing_single_single (rootSymm : D → ℕ)
    (σ τ : DecoratedTree D E) (a b : ℝ) :
    symmPairing rootSymm (MonoidAlgebra.single σ a) (MonoidAlgebra.single τ b) =
      if σ = τ then a * b * (symmFactor rootSymm τ : ℝ) else 0 := by
  rw [symmPairing_single_left]
  have hc : (MonoidAlgebra.single τ b).coeff σ = if τ = σ then b else 0 := by
    simp [Finsupp.single_apply]
  rw [hc]; split_ifs with h₁ h₂
  · subst h₁; rfl
  · exact absurd h₁.symm h₂
  · exact absurd ‹σ = τ›.symm h₁
  · ring

/-- The symmetry-factor pairing is symmetric. -/
theorem symmPairing_comm (rootSymm : D → ℕ)
    (x y : MonoidAlgebra ℝ (DecoratedTree D E)) :
    symmPairing rootSymm x y = symmPairing rootSymm y x := by
  let swapped : MonoidAlgebra ℝ (DecoratedTree D E) →ₗ[ℝ]
      MonoidAlgebra ℝ (DecoratedTree D E) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ { toFun := fun v ↦ symmPairing rootSymm v u
                         map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  suffices h : symmPairing rootSymm = swapped from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  ext σ τ
  change symmPairing rootSymm (MonoidAlgebra.single σ 1) (MonoidAlgebra.single τ 1) =
    symmPairing rootSymm (MonoidAlgebra.single τ 1) (MonoidAlgebra.single σ 1)
  simp only [symmPairing_single_single]; split_ifs with h₁ h₂
  · subst h₁; rfl
  · exact absurd h₁.symm h₂
  · exact absurd ‹τ = σ›.symm h₁
  · rfl

theorem symmPairing_single_right (rootSymm : D → ℕ)
    (x : MonoidAlgebra ℝ (DecoratedTree D E)) (τ : DecoratedTree D E) (b : ℝ) :
    symmPairing rootSymm x (MonoidAlgebra.single τ b) =
      x.coeff τ * b * (symmFactor rootSymm τ : ℝ) := by
  rw [symmPairing_comm, symmPairing_single_left]; ring

/-- Left non-degeneracy of `symmPairing` when `rootSymm` is everywhere positive. -/
theorem symmPairing_eq_zero_iff_left {rootSymm : D → ℕ} (hpos : ∀ d, 0 < rootSymm d)
    (x : MonoidAlgebra ℝ (DecoratedTree D E)) :
    (∀ y, symmPairing rootSymm x y = 0) ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx y ↦ by simp [hx]⟩
  ext τ; have hτ := hx (MonoidAlgebra.single τ 1); rw [symmPairing_single_right, mul_one] at hτ
  have hne : (symmFactor rootSymm τ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (symmFactor_pos hpos τ).ne'
  simpa [hne] using hτ

/-- Right non-degeneracy of `symmPairing` when `rootSymm` is everywhere positive. -/
theorem symmPairing_eq_zero_iff_right {rootSymm : D → ℕ} (hpos : ∀ d, 0 < rootSymm d)
    (y : MonoidAlgebra ℝ (DecoratedTree D E)) :
    (∀ x, symmPairing rootSymm x y = 0) ↔ y = 0 := by
  simpa only [symmPairing_comm _ _ y] using symmPairing_eq_zero_iff_left hpos y

/-- Orthogonal coordinate expansion of `x` over a finite superset `S` of its support. -/
theorem eq_sum_symmPairing_div_symmFactor {rootSymm : D → ℕ} (hpos : ∀ d, 0 < rootSymm d)
    (x : MonoidAlgebra ℝ (DecoratedTree D E)) {S : Finset (DecoratedTree D E)}
    (hS : x.coeff.support ⊆ S) :
    x = ∑ τ ∈ S,
      (symmPairing rootSymm x (MonoidAlgebra.single τ 1) /
        (symmFactor rootSymm τ : ℝ)) • MonoidAlgebra.single τ (1 : ℝ) := by
  have hterm : ∀ τ : DecoratedTree D E,
      (symmPairing rootSymm x (MonoidAlgebra.single τ 1) /
        (symmFactor rootSymm τ : ℝ)) • MonoidAlgebra.single τ (1 : ℝ) =
        MonoidAlgebra.single τ (x.coeff τ) := fun τ ↦ by
    have hne : (symmFactor rootSymm τ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (symmFactor_pos hpos τ).ne'
    rw [symmPairing_single_right, mul_one, mul_div_cancel_right₀ _ hne,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  simp_rw [hterm]
  have hsub : ∑ τ ∈ x.coeff.support, MonoidAlgebra.single τ (x.coeff τ) =
      ∑ τ ∈ S, MonoidAlgebra.single τ (x.coeff τ) :=
    Finset.sum_subset hS fun τ _ hnotmem ↦ by
      rw [Finsupp.notMem_support_iff.mp hnotmem, MonoidAlgebra.single_zero]
  rw [← hsub]; exact (MonoidAlgebra.sum_coeff_single x).symm

end SymmPairing

end ProbabilityTheory
