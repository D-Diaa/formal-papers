module

public import PaperLib.Logic.ProofTheory.DisplayCalculus.AlgebraicSemantics

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Pairing

/-!
# Analytic Inductive Inequalities: Syntax, Skeleton Trees, and Extended Metastructures

This module defines the strictly two-layer syntactic class of analytic inductive lattice-expansion
inequalities over an arbitrary signature `LESig.{u}`, together with the syntactic tree and
extended-metastructure machinery supporting constructive ALBA reduction:

1. **Analytic inductive LE-inequalities** (`DisplayCalculus.Formula.IsNonCritPIA`,
   `DisplayCalculus.Formula.IsAnalyticPIA`, `DisplayCalculus.Formula.IsAnalyticSkeleton`,
   `DisplayCalculus.IsAnalyticInductive`, `DisplayCalculus.AnalyticInductiveIneq`).
2. **List-indexed lattice bounds and pure Skeleton splitting** (`DisplayCalculus.listPi`,
   `DisplayCalculus.listBound`, `DisplayCalculus.SkelTree`, `DisplayCalculus.splitSkel`,
   `DisplayCalculus.assignSkel`).
3. **Extended metastructures and non-critical PIA expansion** (`DisplayCalculus.MStruct'`,
   `DisplayCalculus.piaToTerms`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `DisplayCalculus.Formula.IsNonCritPIA`, `DisplayCalculus.Formula.IsAnalyticPIA`,
  `DisplayCalculus.Formula.IsAnalyticSkeleton`, `DisplayCalculus.IsAnalyticInductive`,
  `DisplayCalculus.AnalyticInductiveIneq`.
- `DisplayCalculus.SkelTree`, `DisplayCalculus.splitSkel`, `DisplayCalculus.assignSkel`.
- `DisplayCalculus.MStruct'`, `DisplayCalculus.piaToTerms`.
-/

public section

universe u v w

namespace DisplayCalculus

/-! ### Part 1: Analytic Inductive LE-Inequalities -/

namespace Formula

variable {sig : LESig.{u}} {α : Type w}

/-- Purely non-critical PIA subformula at sort `s` relative to `critSort`: every connective is a
PIA connective at its sort and every atomic variable occurs at its non-critical sort. -/
inductive IsNonCritPIA (critSort : α → SortTag) : SortTag → Formula sig α → Prop
  /-- An atomic variable at its non-critical sort. -/
  | atom {s : SortTag} {a : α} (h : critSort a = s.flip) : IsNonCritPIA critSort s (.atom a)
  /-- Top is a PIA constant at `.fSort`. -/
  | top : IsNonCritPIA critSort .fSort .top
  /-- Bottom is a PIA constant at `.gSort`. -/
  | bot : IsNonCritPIA critSort .gSort .bot
  /-- Conjunction is a PIA connective at `.fSort`. -/
  | and {φ ψ : Formula sig α} :
      IsNonCritPIA critSort .fSort φ → IsNonCritPIA critSort .fSort ψ →
      IsNonCritPIA critSort .fSort (.and φ ψ)
  /-- Disjunction is a PIA connective at `.gSort`. -/
  | or {φ ψ : Formula sig α} :
      IsNonCritPIA critSort .gSort φ → IsNonCritPIA critSort .gSort ψ →
      IsNonCritPIA critSort .gSort (.or φ ψ)
  /-- Primitive PIA connective `o : sig.Op s.flip` with all non-critical PIA children. -/
  | app {s : SortTag} (o : sig.Op s.flip) (args : Fin (sig.arity o) → Formula sig α) :
      (∀ i, IsNonCritPIA critSort (s.act (sig.ot o i)) (args i)) →
      IsNonCritPIA critSort s (.app o args)

/-- Analytic PIA subformula at sort `s` relative to `critSort` and acyclic dependency ranking
`rank`: every connective is PIA, every primitive PIA connective has at most one critical child `k`
with non-critical side children `j ≠ k`, and every side variable `b` satisfies `rank b < rank a`
for every critical variable `a` occurring in child `k`. -/
inductive IsAnalyticPIA (critSort : α → SortTag) (rank : α → ℕ) :
    SortTag → Formula sig α → Prop
  /-- Any purely non-critical PIA formula is an analytic PIA formula. -/
  | nonCrit {s : SortTag} {φ : Formula sig α} :
      IsNonCritPIA critSort s φ → IsAnalyticPIA critSort rank s φ
  /-- An atomic variable occurring at its critical sort. -/
  | critAtom {s : SortTag} {a : α} (h : critSort a = s) :
      IsAnalyticPIA critSort rank s (.atom a)
  /-- Splitting PIA conjunction at `.fSort`. -/
  | and {φ ψ : Formula sig α} :
      IsAnalyticPIA critSort rank .fSort φ → IsAnalyticPIA critSort rank .fSort ψ →
      IsAnalyticPIA critSort rank .fSort (.and φ ψ)
  /-- Splitting PIA disjunction at `.gSort`. -/
  | or {φ ψ : Formula sig α} :
      IsAnalyticPIA critSort rank .gSort φ → IsAnalyticPIA critSort rank .gSort ψ →
      IsAnalyticPIA critSort rank .gSort (.or φ ψ)
  /-- Residuating PIA connective `o : sig.Op s.flip` with unique critical coordinate `k`. -/
  | app {s : SortTag} (o : sig.Op s.flip) (args : Fin (sig.arity o) → Formula sig α)
      (k : Fin (sig.arity o)) :
      IsAnalyticPIA critSort rank (s.act (sig.ot o k)) (args k) →
      (∀ j, j ≠ k → IsNonCritPIA critSort (s.act (sig.ot o j)) (args j)) →
      (∀ j, j ≠ k →
        ∀ b ∈ (args j).vars .pos ∪ (args j).vars .dual,
        ∀ a ∈ (args k).vars (SortTag.diff (s.act (sig.ot o k)) (critSort a)),
          rank b < rank a) →
      IsAnalyticPIA critSort rank s (.app o args)

/-- Analytic Skeleton formula at sort `s` over analytic PIA leaves: strictly two-layer
Skeleton-over-PIA structure. -/
inductive IsAnalyticSkeleton (critSort : α → SortTag) (rank : α → ℕ) :
    SortTag → Formula sig α → Prop
  /-- Every analytic PIA subformula is a leaf of the Skeleton layer. -/
  | pia {s : SortTag} {φ : Formula sig α} :
      IsAnalyticPIA critSort rank s φ → IsAnalyticSkeleton critSort rank s φ
  /-- Bottom is a Skeleton constant at `.fSort`. -/
  | bot : IsAnalyticSkeleton critSort rank .fSort .bot
  /-- Top is a Skeleton constant at `.gSort`. -/
  | top : IsAnalyticSkeleton critSort rank .gSort .top
  /-- Disjunction is a Skeleton connective at `.fSort`. -/
  | or {φ ψ : Formula sig α} :
      IsAnalyticSkeleton critSort rank .fSort φ → IsAnalyticSkeleton critSort rank .fSort ψ →
      IsAnalyticSkeleton critSort rank .fSort (.or φ ψ)
  /-- Conjunction is a Skeleton connective at `.gSort`. -/
  | and {φ ψ : Formula sig α} :
      IsAnalyticSkeleton critSort rank .gSort φ → IsAnalyticSkeleton critSort rank .gSort ψ →
      IsAnalyticSkeleton critSort rank .gSort (.and φ ψ)
  /-- Primitive Skeleton connective `o : sig.Op s` applied to Skeleton children. -/
  | app {s : SortTag} (o : sig.Op s) (args : Fin (sig.arity o) → Formula sig α) :
      (∀ i, IsAnalyticSkeleton critSort rank (s.act (sig.ot o i)) (args i)) →
      IsAnalyticSkeleton critSort rank s (.app o args)

/-- Any variable occurring (positively or dually) in a child `args j` occurs in `.app o args`. -/
theorem mem_vars_union_app {s : SortTag} (o : sig.Op s)
    (args : Fin (sig.arity o) → Formula sig α) (j : Fin (sig.arity o)) {a : α}
    (ha : a ∈ (args j).vars .pos ∪ (args j).vars .dual) :
    a ∈ (Formula.app o args).vars .pos ∪ (Formula.app o args).vars .dual := by
  simp only [Set.mem_union, Formula.vars_app, Set.mem_iUnion] at ha ⊢
  cases hot : sig.ot o j with
  | pos =>
      exact ha.imp (fun h => ⟨j, by simpa [hot] using h⟩)
        (fun h => ⟨j, by simpa [hot] using h⟩)
  | dual =>
      exact ha.symm.imp (fun h => ⟨j, by simpa [hot] using h⟩)
        (fun h => ⟨j, by simpa [hot] using h⟩)

end Formula

/-- Predicate holding when `φ ≤ ψ` is an analytic inductive LE-inequality: there exist `critSort`
and `rank` such that `φ` is an analytic Skeleton formula at `.fSort` and `ψ` at `.gSort`. -/
def IsAnalyticInductive {sig : LESig.{u}} {α : Type w} (φ ψ : Formula sig α) : Prop :=
  ∃ (critSort : α → SortTag) (rank : α → ℕ),
    Formula.IsAnalyticSkeleton critSort rank .fSort φ ∧
    Formula.IsAnalyticSkeleton critSort rank .gSort ψ

/-- Definitional unfolding of `IsAnalyticInductive`. -/
theorem isAnalyticInductive_def {sig : LESig.{u}} {α : Type w} (φ ψ : Formula sig α) :
    IsAnalyticInductive φ ψ =
      ∃ (critSort : α → SortTag) (rank : α → ℕ),
        Formula.IsAnalyticSkeleton critSort rank .fSort φ ∧
        Formula.IsAnalyticSkeleton critSort rank .gSort ψ := by rfl

/-- Characterization of `IsAnalyticInductive`. -/
@[simp] theorem isAnalyticInductive_iff {sig : LESig.{u}} {α : Type w} {φ ψ : Formula sig α} :
    IsAnalyticInductive φ ψ ↔
      ∃ (critSort : α → SortTag) (rank : α → ℕ),
        Formula.IsAnalyticSkeleton critSort rank .fSort φ ∧
        Formula.IsAnalyticSkeleton critSort rank .gSort ψ := by rfl

/-- A bundled analytic inductive LE-inequality `lhs ≤ rhs` over `sig` with atoms in `α`. -/
structure AnalyticInductiveIneq (sig : LESig.{u}) (α : Type w) : Type (max u w) where
  /-- Left-hand side formula of the inequality. -/
  lhs : Formula sig α
  /-- Right-hand side formula of the inequality. -/
  rhs : Formula sig α
  /-- Witness that `lhs ≤ rhs` is analytic inductive. -/
  isAnalyticInductive : IsAnalyticInductive lhs rhs

/-! ### Part 2: List-Indexed Lattice Bounds -/

section LatticeBounds

private theorem evalFC_atom {sig : LESig.{u}} {α : Type w} (C : CompleteLEAlgebra.{u, v} sig)
    (val : α → C.Carrier) (a : α) : evalFormula C.toLEAlgebra val (.atom a) = val a :=
  evalFormula_atom C.toLEAlgebra val a

private theorem evalFC_bot {sig : LESig.{u}} {α : Type w} (C : CompleteLEAlgebra.{u, v} sig)
    (val : α → C.Carrier) : evalFormula C.toLEAlgebra val .bot = (⊥ : C.Carrier) :=
  evalFormula_bot C.toLEAlgebra val

private theorem evalFC_top {sig : LESig.{u}} {α : Type w} (C : CompleteLEAlgebra.{u, v} sig)
    (val : α → C.Carrier) : evalFormula C.toLEAlgebra val .top = (⊤ : C.Carrier) :=
  evalFormula_top C.toLEAlgebra val

private theorem evalFC_and {sig : LESig.{u}} {α : Type w} (C : CompleteLEAlgebra.{u, v} sig)
    (val : α → C.Carrier) (φ ψ : Formula sig α) :
    evalFormula C.toLEAlgebra val (.and φ ψ) =
      evalFormula C.toLEAlgebra val φ ⊓ evalFormula C.toLEAlgebra val ψ :=
  evalFormula_and C.toLEAlgebra val φ ψ

private theorem evalFC_or {sig : LESig.{u}} {α : Type w} (C : CompleteLEAlgebra.{u, v} sig)
    (val : α → C.Carrier) (φ ψ : Formula sig α) :
    evalFormula C.toLEAlgebra val (.or φ ψ) =
      evalFormula C.toLEAlgebra val φ ⊔ evalFormula C.toLEAlgebra val ψ :=
  evalFormula_or C.toLEAlgebra val φ ψ

private theorem evalFC_app {sig : LESig.{u}} {α : Type w} (C : CompleteLEAlgebra.{u, v} sig)
    (val : α → C.Carrier) {s : SortTag} (o : sig.Op s)
    (args : Fin (sig.arity o) → Formula sig α) :
    evalFormula C.toLEAlgebra val (.app o args) =
      C.interp o (fun i => evalFormula C.toLEAlgebra val (args i)) :=
  evalFormula_app C.toLEAlgebra val o args

variable {L : Type v}
private theorem orientedLe_refl [Preorder L] (s : SortTag) (x : L) : orientedLe s x x := by
  cases s <;> simp

private theorem orientedLe_trans [Preorder L] {s : SortTag} {x y z : L}
    (h₁ : orientedLe s x y) (h₂ : orientedLe s y z) : orientedLe s x z := by
  cases s <;> simp only [orientedLe_fSort, orientedLe_gSort] at h₁ h₂ ⊢
  · exact le_trans h₁ h₂
  · exact le_trans h₂ h₁

private theorem eq_of_orientedLe_iff [PartialOrder L] (s : SortTag) {a b : L}
    (h : ∀ z, orientedLe s a z ↔ orientedLe s b z) : a = b := by
  cases s <;> simp only [orientedLe_fSort, orientedLe_gSort] at h
  · exact le_antisymm ((h b).mpr le_rfl) ((h a).mp le_rfl)
  · exact le_antisymm ((h a).mp le_rfl) ((h b).mpr le_rfl)

private noncomputable def setBound [CompleteLattice L] : SortTag → Set L → L
  | .fSort, S => sSup S | .gSort, S => sInf S

private noncomputable def iBound [CompleteLattice L] : SortTag → Set L → (L → L) → L
  | .fSort, S, f => ⨆ x ∈ S, f x | .gSort, S, f => ⨅ x ∈ S, f x

private theorem orientedLe_iBound_iff [CompleteLattice L] (s : SortTag) (S : Set L)
    (f : L → L) (z : L) : orientedLe s (iBound s S f) z ↔ ∀ x ∈ S, orientedLe s (f x) z := by
  cases s <;> simp [iBound]

/-- Dependent Cartesian product of a `Fin n`-indexed family of lists. -/
def listPi : ∀ {n : ℕ} {β : Fin n → Type*},
    ((i : Fin n) → List (β i)) → List ((i : Fin n) → β i)
  | 0, _, _ => [fun i => i.elim0]
  | _ + 1, _, ls =>
    (ls 0).flatMap fun x => (listPi (fun i => ls i.succ)).map fun xs => Fin.cons x xs

/-- Membership characterization for `listPi`. -/
theorem mem_listPi {n : ℕ} {β : Fin n → Type*}
    (ls : (i : Fin n) → List (β i)) (f : (i : Fin n) → β i) :
    f ∈ listPi ls ↔ ∀ i, f i ∈ ls i := by
  induction n with
  | zero =>
    simp only [listPi, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | succ n ih =>
    simp only [listPi, List.mem_flatMap, List.mem_map]
    exact ⟨fun ⟨x, hx, xs, hxs, hEq⟩ i => hEq ▸ Fin.cases (by simpa using hx)
        (fun j => by simpa using (ih (fun k => ls k.succ) xs).mp hxs j) i,
      fun hf => ⟨f 0, hf 0, fun j => f j.succ,
        (ih (fun k => ls k.succ) _).mpr fun j => hf j.succ,
        funext fun i => Fin.cases rfl (fun _ => rfl) i⟩⟩

/-- Oriented finite supremum (at `.fSort`) or infimum (at `.gSort`) of a list in a complete
lattice. -/
noncomputable def listBound [CompleteLattice L] (s : SortTag) (xs : List L) : L :=
  setBound s {x | x ∈ xs}

/-- `listBound` of a singleton list is its unique element. -/
theorem listBound_singleton [CompleteLattice L] (s : SortTag) (x : L) :
    listBound s [x] = x := by cases s <;> simp [listBound, setBound]

private theorem listBound_nil_fSort [CompleteLattice L] : listBound .fSort ([] : List L) = ⊥ := by
  simp [listBound, setBound, Set.ofPred_false]

private theorem listBound_nil_gSort [CompleteLattice L] : listBound .gSort ([] : List L) = ⊤ := by
  simp [listBound, setBound, Set.ofPred_false]

private theorem listBound_flip_fSort [CompleteLattice L] (xs : List L) :
    listBound SortTag.fSort.flip xs = listBound .gSort xs := by rw [SortTag.flip_fSort]

private theorem listBound_flip_gSort [CompleteLattice L] (xs : List L) :
    listBound SortTag.gSort.flip xs = listBound .fSort xs := by rw [SortTag.flip_gSort]

/-- Universal property of `listBound` with respect to `orientedLe`. -/
theorem orientedLe_listBound_iff [CompleteLattice L] (s : SortTag) (xs : List L) (y : L) :
    orientedLe s (listBound s xs) y ↔ ∀ x ∈ xs, orientedLe s x y := by
  cases s <;> simp [listBound, setBound, sSup_le_iff, le_sInf_iff]

/-- Comparison between an `.fSort` join and a `.gSort` meet of mapped lists. -/
theorem listBound_le_listBound_iff [CompleteLattice L] {β γ : Type*}
    (xs : List β) (ys : List γ) (f : β → L) (g : γ → L) :
    listBound .fSort (xs.map f) ≤ listBound .gSort (ys.map g) ↔
      ∀ x ∈ xs, ∀ y ∈ ys, f x ≤ g y := by
  have h1 := orientedLe_listBound_iff .fSort (xs.map f) (listBound .gSort (ys.map g))
  simp only [orientedLe_fSort, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h1
  refine h1.trans (forall₂_congr fun x _ => ?_)
  simpa only [orientedLe_gSort, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] using orientedLe_listBound_iff .gSort (ys.map g) (f x)

private theorem listBound_pair_of_orientedLe [CompleteLattice L] {s : SortTag} {x y : L}
    (h : orientedLe s x y) : listBound s [x, y] = y :=
  eq_of_orientedLe_iff s fun z => by
    rw [orientedLe_listBound_iff]
    exact ⟨fun H => H y (by simp), fun Hy w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      exact hw.elim (fun e => e ▸ orientedLe_trans h Hy) (fun e => e ▸ Hy)⟩

private theorem listBound_append_fSort [CompleteLattice L] (xs ys : List L) :
    listBound .fSort (xs ++ ys) = listBound .fSort xs ⊔ listBound .fSort ys :=
  eq_of_orientedLe_iff .fSort fun z => by
    rw [orientedLe_listBound_iff, orientedLe_fSort, sup_le_iff, ← orientedLe_fSort,
      orientedLe_listBound_iff, ← orientedLe_fSort, orientedLe_listBound_iff]
    simp only [orientedLe_fSort, List.mem_append, or_imp, forall_and]

private theorem listBound_append_gSort [CompleteLattice L] (xs ys : List L) :
    listBound .gSort (xs ++ ys) = listBound .gSort xs ⊓ listBound .gSort ys :=
  eq_of_orientedLe_iff .gSort fun z => by
    rw [orientedLe_listBound_iff, orientedLe_gSort, le_inf_iff, ← orientedLe_gSort,
      orientedLe_listBound_iff, ← orientedLe_gSort, orientedLe_listBound_iff]
    simp only [orientedLe_gSort, List.mem_append, or_imp, forall_and]

private theorem op_listBound_fin [CompleteLattice L] (s : SortTag) :
    ∀ {n : ℕ} (ot : Fin n → OrderType) (F : (Fin n → L) → L)
      (_ : ∀ (j : Fin n) (v : Fin n → L) (S : Set L),
        F (Function.update v j (setBound (s.act (ot j)) S)) =
          iBound s S fun x => F (Function.update v j x))
      {β : Fin n → Type*} (ls : (i : Fin n) → List (β i)) (ev : (i : Fin n) → β i → L),
      F (fun i => listBound (s.act (ot i)) ((ls i).map (ev i))) =
        listBound s ((listPi ls).map fun f => F (fun i => ev i (f i)))
  | 0, ot, F, _, _, ls, ev => by
    have hfun : (fun i : Fin 0 => listBound (s.act (ot i)) ((ls i).map (ev i))) =
        (fun i : Fin 0 => ev i i.elim0) := funext fun i => i.elim0
    simp only [listPi, List.map_singleton, listBound_singleton, hfun]
  | n + 1, ot, F, hF, _, ls, ev => by
    let v : Fin (n + 1) → L := fun i => listBound (s.act (ot i)) ((ls i).map (ev i))
    have hv0 : v = Function.update v 0 (setBound (s.act (ot 0)) {x | x ∈ (ls 0).map (ev 0)}) :=
      funext fun i => Fin.cases (by simp [v, listBound]) (fun j => by simp) i
    have h0 := hF 0 v {x | x ∈ (ls 0).map (ev 0)}; rw [← hv0] at h0; rw [h0]
    have hstep : ∀ x : L, F (Function.update v 0 x) =
        listBound s ((listPi (fun i => ls i.succ)).map fun xs =>
          F (Fin.cons x (fun i => ev i.succ (xs i)))) := fun x => by
      let F' : (Fin n → L) → L := fun w => F (Fin.cons x w)
      have hF' : ∀ (j : Fin n) (w : Fin n → L) (S : Set L),
          F' (Function.update w j (setBound (s.act (ot j.succ)) S)) =
            iBound s S fun y => F' (Function.update w j y) := fun j w S => by
        have hcons : ∀ y : L, Fin.cons x (Function.update w j y) =
            Function.update (Fin.cons (α := fun _ => L) x w) j.succ y := fun y =>
          funext fun i => Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm])
            (fun k => if hk : k = j then by subst hk; simp else by simp [hk, Fin.succ_inj]) i
        simp only [F', hcons]; exact hF j.succ (Fin.cons x w) S
      rw [show Function.update v 0 x = Fin.cons x (fun i => v i.succ) from
        funext fun i => Fin.cases (by simp) (fun _ => by simp) i]
      exact op_listBound_fin s (fun i => ot i.succ) F' hF' (fun i => ls i.succ) (fun i => ev i.succ)
    refine eq_of_orientedLe_iff s fun z => ?_
    rw [orientedLe_iBound_iff, orientedLe_listBound_iff]
    constructor
    · intro h y hy; rcases List.mem_map.mp hy with ⟨f, hf, rfl⟩
      have hf' := (mem_listPi ls f).mp hf
      have h1 := h (ev 0 (f 0)) (List.mem_map.mpr ⟨f 0, hf' 0, rfl⟩)
      rw [hstep (ev 0 (f 0)), orientedLe_listBound_iff] at h1
      have h2 := h1 _ (List.mem_map.mpr
        ⟨fun i => f i.succ, (mem_listPi _ _).mpr fun i => hf' i.succ, rfl⟩)
      rwa [show Fin.cons (ev 0 (f 0)) (fun i => ev i.succ (f i.succ)) = fun i => ev i (f i) from
        funext fun i => Fin.cases rfl (fun _ => rfl) i] at h2
    · intro h x hx; rcases List.mem_map.mp (Set.mem_ofPred_eq.mp hx) with ⟨a, ha, rfl⟩
      rw [hstep (ev 0 a), orientedLe_listBound_iff]
      intro y hy; rcases List.mem_map.mp hy with ⟨xs, hxs, rfl⟩
      have hmem : Fin.cons a xs ∈ listPi ls := (mem_listPi ls _).mpr fun i =>
        Fin.cases (by simpa using ha) (fun j => by simpa using (mem_listPi _ _).mp hxs j) i
      rw [show Fin.cons (ev 0 a) (fun i => ev i.succ (xs i)) =
          fun i => ev i (Fin.cons a xs i) from funext fun i => Fin.cases rfl (fun _ => rfl) i]
      exact h _ (List.mem_map.mpr ⟨Fin.cons a xs, hmem, rfl⟩)

variable {sig : LESig.{u}} {α : Type w}

/-- Distributivity of structural operations over coordinatewise `listBound`s in a
`CompleteLEAlgebra`. -/
theorem interpStructOp_listBound (C : CompleteLEAlgebra.{u, v} sig)
    {s : SortTag} (so : StructOp sig s) {β : Fin so.arity → Type*}
    (ls : (i : Fin so.arity) → List (β i)) (ev : (i : Fin so.arity) → β i → C.Carrier) :
    C.interpStructOp so (fun i => listBound (s.act (so.ot i)) ((ls i).map (ev i))) =
      listBound s ((listPi ls).map fun f => C.interpStructOp so (fun i => ev i (f i))) := by
  refine op_listBound_fin s so.ot (C.interpStructOp so) (fun j w S => ?_) ls ev
  have hc := C.interpStructOp_complete so j w S
  cases s with
  | fSort => cases hot : so.ot j <;> simpa [hot, setBound, iBound] using hc.1 rfl
  | gSort => cases hot : so.ot j <;> simpa [hot, setBound, iBound] using hc.2 rfl

/-- Distributivity of primitive operations over coordinatewise `listBound`s in a
`CompleteLEAlgebra`. -/
theorem interp_listBound (C : CompleteLEAlgebra.{u, v} sig)
    {s : SortTag} (o : sig.Op s) {β : Fin (sig.arity o) → Type*}
    (ls : (i : Fin (sig.arity o)) → List (β i))
    (ev : (i : Fin (sig.arity o)) → β i → C.Carrier) :
    C.interp o (fun i => listBound (s.act (sig.ot o i)) ((ls i).map (ev i))) =
      listBound s ((listPi ls).map fun f => C.interp o (fun i => ev i (f i))) := by
  refine op_listBound_fin s (sig.ot o) (C.interp o) (fun j w S => ?_) ls ev
  cases s with
  | fSort => cases hot : sig.ot o j <;> simpa [hot, setBound, iBound] using C.completeF o j w S
  | gSort => cases hot : sig.ot o j <;> simpa [hot, setBound, iBound] using C.completeG o j w S

private theorem interpStructOp_mono_all (C : CompleteLEAlgebra.{u, v} sig)
    {s : SortTag} (so : StructOp sig s) {v₁ v₂ : Fin so.arity → C.Carrier}
    (h : ∀ i, orientedLe (s.act (so.ot i)) (v₁ i) (v₂ i)) :
    orientedLe s (C.interpStructOp so v₁) (C.interpStructOp so v₂) := by
  have hv₂ : v₂ = fun i => listBound (s.act (so.ot i)) (([v₁ i, v₂ i]).map id) := funext fun i =>
    by simpa using (listBound_pair_of_orientedLe (h i)).symm
  rw [hv₂, interpStructOp_listBound C so (fun i => [v₁ i, v₂ i]) (fun _ => id)]
  exact (orientedLe_listBound_iff s _ _).mp (orientedLe_refl s _) _
    (List.mem_map.mpr ⟨v₁, (mem_listPi _ _).mpr fun _ => by simp, rfl⟩)

end LatticeBounds

/-! ### Part 3: Pure Skeleton Trees, Splitting, and Path-Indexed Linear Assignment -/

section SkeletonTrees

variable {sig : LESig.{u}} {α : Type w}

/-- Pure Skeleton tree of primitive Skeleton connectives over formula leaves at sort `s`. -/
inductive SkelTree (sig : LESig.{u}) (α : Type w) : SortTag → Type (max u w)
  /-- A leaf carrying a formula at sort `s`. -/
  | leaf {s : SortTag} (φ : Formula sig α) : SkelTree sig α s
  /-- A primitive Skeleton connective `o : sig.Op s` applied to child Skeleton trees. -/
  | app {s : SortTag} (o : sig.Op s)
      (args : (i : Fin (sig.arity o)) → SkelTree sig α (s.act (sig.ot o i))) :
      SkelTree sig α s

/-- Algebraic evaluation of a `SkelTree` in a `CompleteLEAlgebra`. -/
def SkelTree.eval (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier) :
    {s : SortTag} → SkelTree sig α s → C.Carrier
  | _, .leaf φ => evalFormula C.toLEAlgebra val φ
  | _, .app o args => C.interp o (fun i => (args i).eval C val)

/-- Evaluation of a leaf `SkelTree`. -/
@[simp] theorem SkelTree.eval_leaf (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    {s : SortTag} (φ : Formula sig α) :
    (SkelTree.leaf (s := s) φ).eval C val = evalFormula C.toLEAlgebra val φ := by rfl

/-- Evaluation of a compound `SkelTree`. -/
@[simp] theorem SkelTree.eval_app (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    {s : SortTag} (o : sig.Op s)
    (args : (i : Fin (sig.arity o)) → SkelTree sig α (s.act (sig.ot o i))) :
    (SkelTree.app o args).eval C val = C.interp o (fun i => (args i).eval C val) := by rfl

/-- Predicate asserting that every leaf `(s, φ)` of a `SkelTree` satisfies `P s φ`. -/
def SkelTree.AllLeaves (P : SortTag → Formula sig α → Prop) :
    {s : SortTag} → SkelTree sig α s → Prop
  | s, .leaf φ => P s φ
  | _, .app _ args => ∀ i, (args i).AllLeaves P

/-- `AllLeaves` on a leaf `SkelTree`. -/
@[simp] theorem SkelTree.allLeaves_leaf (P : SortTag → Formula sig α → Prop) {s : SortTag}
    (φ : Formula sig α) : (SkelTree.leaf (s := s) φ).AllLeaves P ↔ P s φ := by rfl

/-- `AllLeaves` on a compound `SkelTree`. -/
@[simp] theorem SkelTree.allLeaves_app (P : SortTag → Formula sig α → Prop) {s : SortTag}
    (o : sig.Op s) (args : (i : Fin (sig.arity o)) → SkelTree sig α (s.act (sig.ot o i))) :
    (SkelTree.app o args).AllLeaves P ↔ ∀ i, (args i).AllLeaves P := by rfl

/-- Splits an analytic Skeleton formula into a finite list of pure `SkelTree`s over analytic PIA
leaves by distributing Skeleton joins/meets through primitive Skeleton connectives. -/
noncomputable def splitSkel (critSort : α → SortTag) (rank : α → ℕ)
    (s : SortTag) (φ : Formula sig α) : List (SkelTree sig α s) :=
  let _ := Classical.propDecidable
  if Formula.IsAnalyticPIA critSort rank s φ then [.leaf φ]
  else match s, φ with
    | .fSort, .bot | .gSort, .top => []
    | .fSort, .or φ₁ φ₂ =>
        splitSkel critSort rank .fSort φ₁ ++ splitSkel critSort rank .fSort φ₂
    | .gSort, .and φ₁ φ₂ =>
        splitSkel critSort rank .gSort φ₁ ++ splitSkel critSort rank .gSort φ₂
    | .fSort, .app (s := .fSort) o args =>
        (listPi fun i => splitSkel critSort rank (SortTag.fSort.act (sig.ot o i)) (args i)).map
          (.app o)
    | .gSort, .app (s := .gSort) o args =>
        (listPi fun i => splitSkel critSort rank (SortTag.gSort.act (sig.ot o i)) (args i)).map
          (.app o)
    | _, _ => []

private theorem not_isAnalyticPIA_fSort_bot (c : α → SortTag) (r : α → ℕ) :
    ¬ Formula.IsAnalyticPIA (sig := sig) c r .fSort .bot := by rintro ⟨⟨⟩⟩

private theorem not_isAnalyticPIA_gSort_top (c : α → SortTag) (r : α → ℕ) :
    ¬ Formula.IsAnalyticPIA (sig := sig) c r .gSort .top := by rintro ⟨⟨⟩⟩

private theorem not_isAnalyticPIA_fSort_or (c : α → SortTag) (r : α → ℕ) (φ₁ φ₂ : Formula sig α) :
    ¬ Formula.IsAnalyticPIA c r .fSort (.or φ₁ φ₂) := by rintro ⟨⟨⟩⟩

private theorem not_isAnalyticPIA_gSort_and (c : α → SortTag) (r : α → ℕ) (φ₁ φ₂ : Formula sig α) :
    ¬ Formula.IsAnalyticPIA c r .gSort (.and φ₁ φ₂) := by rintro ⟨⟨⟩⟩

private theorem not_isAnalyticPIA_app_self (critSort : α → SortTag) (rank : α → ℕ)
    {s : SortTag} (o : sig.Op s) (args : Fin (sig.arity o) → Formula sig α) :
    ¬ Formula.IsAnalyticPIA critSort rank s (.app o args) := by
  have hflip : s.flip ≠ s := by cases s <;> decide
  intro h; generalize hφ : Formula.app o args = φ at h
  cases h with
  | nonCrit hnc => cases hnc with
    | app _ _ _ => injection hφ with hs; exact hflip hs.symm
    | _ => cases hφ
  | app _ _ _ _ _ _ => injection hφ with hs; exact hflip hs.symm
  | _ => cases hφ

private theorem splitSkel_app_eq (critSort : α → SortTag) (rank : α → ℕ)
    {s : SortTag} (o : sig.Op s) (args : Fin (sig.arity o) → Formula sig α) :
    splitSkel critSort rank s (.app o args) =
      (listPi fun i => splitSkel critSort rank (s.act (sig.ot o i)) (args i)).map (.app o) := by
  have hnot := not_isAnalyticPIA_app_self critSort rank o args
  cases s <;> (rw [splitSkel.eq_def]; simp [hnot])

/-- Every `SkelTree` produced by `splitSkel` from an analytic Skeleton formula has analytic PIA
leaves. -/
theorem splitSkel_allLeaves (critSort : α → SortTag) (rank : α → ℕ)
    {s : SortTag} {φ : Formula sig α} (h : Formula.IsAnalyticSkeleton critSort rank s φ) :
    ∀ T ∈ splitSkel critSort rank s φ, T.AllLeaves (Formula.IsAnalyticPIA critSort rank) := by
  induction h with
  | @pia s φ hpia =>
    rw [splitSkel.eq_def]; intro _ hT
    simp only [hpia, ↓reduceIte, List.mem_singleton] at hT; exact hT ▸ hpia
  | bot =>
    rw [splitSkel.eq_def]; simp [not_isAnalyticPIA_fSort_bot (sig := sig) critSort rank]
  | top =>
    rw [splitSkel.eq_def]; simp [not_isAnalyticPIA_gSort_top (sig := sig) critSort rank]
  | @or φ₁ φ₂ _ _ ih₁ ih₂ =>
    rw [splitSkel.eq_def]; intro T hT
    simp only [not_isAnalyticPIA_fSort_or critSort rank φ₁ φ₂, ↓reduceIte,
      List.mem_append] at hT
    exact hT.elim (ih₁ T) (ih₂ T)
  | @and φ₁ φ₂ _ _ ih₁ ih₂ =>
    rw [splitSkel.eq_def]; intro T hT
    simp only [not_isAnalyticPIA_gSort_and critSort rank φ₁ φ₂, ↓reduceIte,
      List.mem_append] at hT
    exact hT.elim (ih₁ T) (ih₂ T)
  | @app s o args _ ih =>
    rw [splitSkel_app_eq]; intro T hT; rcases List.mem_map.mp hT with ⟨f, hf, rfl⟩
    exact fun i => ih i (f i) ((mem_listPi _ _).mp hf i)

/-- Semantic soundness of `splitSkel`: the oriented `listBound` of the split trees equals the
evaluation of the original analytic Skeleton formula. -/
theorem splitSkel_eval (critSort : α → SortTag) (rank : α → ℕ)
    {s : SortTag} {φ : Formula sig α} (h : Formula.IsAnalyticSkeleton critSort rank s φ)
    (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier) :
    listBound s ((splitSkel critSort rank s φ).map (SkelTree.eval C val)) =
      evalFormula C.toLEAlgebra val φ := by
  induction h with
  | @pia s φ hpia =>
    rw [splitSkel.eq_def]
    simp only [hpia, ↓reduceIte, List.map_singleton, listBound_singleton]; rfl
  | bot =>
    rw [splitSkel.eq_def]
    simp only [not_isAnalyticPIA_fSort_bot (sig := sig) critSort rank, ↓reduceIte, List.map_nil,
      listBound_nil_fSort, evalFC_bot]
  | top =>
    rw [splitSkel.eq_def]
    simp only [not_isAnalyticPIA_gSort_top (sig := sig) critSort rank, ↓reduceIte, List.map_nil,
      listBound_nil_gSort, evalFC_top]
  | @or φ₁ φ₂ _ _ ih₁ ih₂ =>
    rw [splitSkel.eq_def]
    simp only [not_isAnalyticPIA_fSort_or critSort rank φ₁ φ₂, ↓reduceIte, List.map_append,
      listBound_append_fSort, ih₁, ih₂, evalFC_or]; rfl
  | @and φ₁ φ₂ _ _ ih₁ ih₂ =>
    rw [splitSkel.eq_def]
    simp only [not_isAnalyticPIA_gSort_and critSort rank φ₁ φ₂, ↓reduceIte, List.map_append,
      listBound_append_gSort, ih₁, ih₂, evalFC_and]; rfl
  | @app s o args _ ih =>
    rw [splitSkel_app_eq, evalFC_app, List.map_map]
    exact (interp_listBound C o (fun i => splitSkel critSort rank (s.act (sig.ot o i)) (args i))
      (fun _ T => T.eval C val)).symm.trans (congrArg (C.interp o) (funext fun i => ih i))

/-- Injective encoding of tree paths `List ℕ` into `ℕ` via Cantor pairing. -/
def encodePath : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (encodePath l) + 1

/-- `encodePath` is injective. -/
theorem encodePath_injective : Function.Injective encodePath := by
  intro l₁; induction l₁ with
  | nil => rintro (_ | ⟨_, _⟩) h <;> simp [encodePath] at h ⊢
  | cons a l₁ ih =>
    rintro (_ | ⟨b, l₂⟩) h
    · simp [encodePath] at h
    · simp only [encodePath, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

/-- A leaf entry recording a sort tag, fresh metavariable identifier, and PIA leaf formula. -/
abbrev LeafEntry (sig : LESig.{u}) (α : Type w) : Type (max u w) :=
  Σ _ : SortTag, ℕ × Formula sig α

/-- Assigns pairwise-distinct path-encoded metavariables to the leaves of a `SkelTree`, returning
the resulting linear primitive `MStruct` and its list of `LeafEntry` records. -/
def assignSkel (pre : List ℕ) :
    {s : SortTag} → SkelTree sig α s → MStruct sig s × List (LeafEntry sig α)
  | s, .leaf φ => (.mvar s (encodePath pre), [⟨s, encodePath pre, φ⟩])
  | _, .app o args =>
    (.op (.prim o) (fun i => (assignSkel (pre ++ [i.1]) (args i)).1),
      (List.finRange _).flatMap fun i => (assignSkel (pre ++ [i.1]) (args i)).2)

/-- Syntactic invariants of `assignSkel`: path prefix confinement, linearity, leaf occurrence,
primitivity, leaf predicate preservation, and identifier uniqueness. -/
theorem assignSkel_syn {s : SortTag} (pre : List ℕ) (T : SkelTree sig α s) :
    (∀ t id, 0 < (assignSkel pre T).1.occCount t id → ∃ l, id = encodePath (pre ++ l)) ∧
    (∀ t id, (assignSkel pre T).1.occCount t id ≤ 1) ∧
    (∀ e ∈ (assignSkel pre T).2,
      0 < (assignSkel pre T).1.occCount e.1 e.2.1 ∧ ∃ l, e.2.1 = encodePath (pre ++ l)) ∧
    (assignSkel pre T).1.AllPrim ∧
    (∀ (P : SortTag → Formula sig α → Prop), T.AllLeaves P →
      ∀ e ∈ (assignSkel pre T).2, P e.1 e.2.2) ∧
    (∀ e₁ ∈ (assignSkel pre T).2, ∀ e₂ ∈ (assignSkel pre T).2,
      e₁.2.1 = e₂.2.1 → e₁ = e₂) := by
  induction T generalizing pre with
  | @leaf s φ =>
    refine ⟨fun t id h => ?_,
      fun t id => by simp only [assignSkel, MStruct.occCount_mvar]; split_ifs <;> omega,
      fun e he => by
        simp only [assignSkel, List.mem_singleton] at he; subst he
        exact ⟨by simp [assignSkel, MStruct.occCount_mvar], [], by simp⟩,
      MStruct.allPrim_mvar _ _,
      fun P hP e he => by simp only [assignSkel, List.mem_singleton] at he; exact he ▸ hP,
      fun e₁ h₁ e₂ h₂ _ => by
        simp only [assignSkel, List.mem_singleton] at h₁ h₂; exact h₁.trans h₂.symm⟩
    simp only [assignSkel, MStruct.occCount_mvar] at h
    split_ifs at h with hEq
    · exact ⟨[], by simp [hEq.2]⟩
    · omega
  | @app s o args ih =>
    let f := fun i => (assignSkel (pre ++ [i.1]) (args i)).1
    have hocc : ∀ t id, (assignSkel pre (.app o args)).1.occCount t id = ∑ i, (f i).occCount t id :=
      fun t id => MStruct.occCount_op t id (.prim o) f
    have hdisj : ∀ {i j : Fin (sig.arity o)} {l₁ l₂ : List ℕ},
        encodePath (pre ++ [i.1] ++ l₁) = encodePath (pre ++ [j.1] ++ l₂) → i = j := fun h =>
      Fin.ext (by simpa [List.append_assoc] using encodePath_injective h : _ ∧ _).1
    refine ⟨fun t id h => ?_, fun t id => ?_, fun e he => ?_,
      (MStruct.allPrim_op (.prim o) f).mpr ⟨StructOp.isPrim_prim o, fun i => (ih i _).2.2.2.1⟩,
      fun P hP e he => by
        simp only [assignSkel, List.mem_flatMap, List.mem_finRange, true_and] at he
        rcases he with ⟨i, hi⟩; exact (ih i _).2.2.2.2.1 P (hP i) e hi,
      fun e₁ h₁ e₂ h₂ hEq => by
        simp only [assignSkel, List.mem_flatMap, List.mem_finRange, true_and] at h₁ h₂
        rcases h₁ with ⟨i, hi⟩; rcases h₂ with ⟨j, hj⟩
        rcases (ih i _).2.2.1 e₁ hi with ⟨_, l₁, hl₁⟩
        rcases (ih j _).2.2.1 e₂ hj with ⟨_, l₂, hl₂⟩
        have hij : i = j := hdisj (hl₁.symm.trans (hEq.trans hl₂))
        subst hij; exact (ih i _).2.2.2.2.2 e₁ hi e₂ hj hEq⟩
    · rw [hocc] at h
      have ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h)
      rcases (ih i _).1 t id (Nat.pos_of_ne_zero hi) with ⟨l, rfl⟩
      exact ⟨i.1 :: l, by simp [List.append_assoc]⟩
    · rw [hocc]
      by_cases hex : ∃ i, 0 < (f i).occCount t id
      · rcases hex with ⟨i, hi⟩
        have hzero : ∀ j ∈ Finset.univ, j ≠ i → (f j).occCount t id = 0 := fun j _ hji => by
          by_contra hne
          rcases (ih i _).1 t id hi with ⟨l₁, hl₁⟩
          rcases (ih j _).1 t id (Nat.pos_of_ne_zero hne) with ⟨l₂, hl₂⟩
          exact hji (hdisj (hl₁.symm.trans hl₂)).symm
        rw [Finset.sum_eq_single i hzero (fun h => (h (Finset.mem_univ i)).elim)]
        exact (ih i _).2.1 t id
      · push Not at hex; rw [Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hex i)]; omega
    · simp only [assignSkel, List.mem_flatMap, List.mem_finRange, true_and] at he
      rcases he with ⟨i, hi⟩; rcases (ih i _).2.2.1 e hi with ⟨hpos, l, hl⟩
      have hpos' : 0 < (f i).occCount e.1 e.2.1 := hpos
      rw [hocc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact ⟨by omega, i.1 :: l, by simpa [List.append_assoc] using hl⟩

/-- Semantic correspondence for `assignSkel`: monotonicity and exact agreement when metavariables
are bounded by or equal to the leaf formula evaluations. -/
theorem assignSkel_sem {s : SortTag} (pre : List ℕ) (T : SkelTree sig α s)
    (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier) (ρ : (t : SortTag) → ℕ → C.Carrier) :
    ((∀ e ∈ (assignSkel pre T).2,
        orientedLe e.1 (ρ e.1 e.2.1) (evalFormula C.toLEAlgebra val e.2.2)) →
      orientedLe s (evalMStruct C ρ (assignSkel pre T).1) (T.eval C val)) ∧
    ((∀ e ∈ (assignSkel pre T).2, ρ e.1 e.2.1 = evalFormula C.toLEAlgebra val e.2.2) →
      evalMStruct C ρ (assignSkel pre T).1 = T.eval C val) := by
  induction T generalizing pre with
  | @leaf s φ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 := h ⟨s, encodePath pre, φ⟩ (by simp [assignSkel])
      simpa [assignSkel, evalMStruct_mvar, SkelTree.eval] using h0
    · have h0 := h ⟨s, encodePath pre, φ⟩ (by simp [assignSkel])
      simpa [assignSkel, evalMStruct_mvar, SkelTree.eval] using h0
  | @app s o args ih =>
    let f := fun i => (assignSkel (pre ++ [i.1]) (args i)).1
    have h1 : evalMStruct C ρ (.op (.prim o) f) = C.interp o (fun i => evalMStruct C ρ (f i)) :=
      (evalMStruct_op C ρ (.prim o) f).trans (C.interpStructOp_prim o _)
    have hmem : ∀ i e, e ∈ (assignSkel (pre ++ [i.1]) (args i)).2 →
        e ∈ (assignSkel pre (.app o args)).2 := fun i e he =>
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩
    refine ⟨fun hle => ?_, fun heq => h1.trans (congrArg (C.interp o) (funext fun i =>
      (ih i _).2 fun e he => heq e (hmem i e he)))⟩
    rw [show (assignSkel pre (.app o args)).1 = .op (.prim o) f from rfl, h1, SkelTree.eval_app,
      ← C.interpStructOp_prim o, ← C.interpStructOp_prim o]
    exact interpStructOp_mono_all C (.prim o) fun i => (ih i _).1 fun e he => hle e (hmem i e he)

end SkeletonTrees

/-! ### Part 4: Extended Metastructures and Non-Critical PIA Term Expansion -/

section ExtendedMetastructures

variable {sig : LESig.{u}} {α : Type w}

/-- Extended metastructure built from structural connectives, metavariables, and propositional
variables at sort `s`. -/
inductive MStruct' (sig : LESig.{u}) (α : Type w) : SortTag → Type (max u w)
  /-- A structural metavariable at sort `s`. -/
  | mvar (s : SortTag) (id : ℕ) : MStruct' sig α s
  /-- A propositional variable at sort `s`. -/
  | pvar (s : SortTag) (a : α) : MStruct' sig α s
  /-- A structural connective applied to extended-metastructure arguments. -/
  | op {s : SortTag} (o : StructOp sig s)
      (args : (i : Fin o.arity) → MStruct' sig α (s.act (o.ot i))) : MStruct' sig α s

/-- Transport an `MStruct'` along a sort equality. -/
abbrev MStruct'.cast {s₁ s₂ : SortTag} (h : s₁ = s₂) (M : MStruct' sig α s₁) :
    MStruct' sig α s₂ := _root_.cast (congrArg (MStruct' sig α) h) M

private theorem act_flip_eq (s : SortTag) (ot : OrderType) : (s.act ot).flip = s.flip.act ot :=
  (SortTag.act_flip s ot).trans (SortTag.flip_act s ot).symm

/-- Algebraic evaluation of an `MStruct'` under metavariable valuation `ρ` and atomic valuation
`val`. -/
def MStruct'.eval (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) :
    {s : SortTag} → MStruct' sig α s → C.Carrier
  | _, .mvar s id => ρ s id
  | _, .pvar _ a => val a
  | _, .op o args => C.interpStructOp o (fun i => (args i).eval C ρ val)

/-- Evaluation of a metavariable in `MStruct'`. -/
@[simp] theorem MStruct'.eval_mvar (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) (s : SortTag) (id : ℕ) :
    (MStruct'.mvar (sig := sig) (α := α) s id).eval C ρ val = ρ s id := by rfl

/-- Evaluation of a propositional variable in `MStruct'`. -/
@[simp] theorem MStruct'.eval_pvar (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) (s : SortTag) (a : α) :
    (MStruct'.pvar (sig := sig) s a).eval C ρ val = val a := by rfl

/-- Evaluation of a structural connective application in `MStruct'`. -/
@[simp] theorem MStruct'.eval_op (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) {s : SortTag} (o : StructOp sig s)
    (args : (i : Fin o.arity) → MStruct' sig α (s.act (o.ot i))) :
    (MStruct'.op o args).eval C ρ val = C.interpStructOp o (fun i => (args i).eval C ρ val) := by
  rfl

/-- Evaluation commutes with `MStruct'.cast`. -/
@[simp] theorem MStruct'.eval_cast (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) {s₁ s₂ : SortTag} (h : s₁ = s₂)
    (M : MStruct' sig α s₁) : (M.cast h).eval C ρ val = M.eval C ρ val := by subst h; rfl

/-- Predicate checking `Pm` on every metavariable and `Pp` on every propositional variable in an
`MStruct'`. -/
def MStruct'.AllVars (Pm : SortTag → ℕ → Prop) (Pp : SortTag → α → Prop) :
    {s : SortTag} → MStruct' sig α s → Prop
  | s, .mvar _ id => Pm s id
  | s, .pvar _ a => Pp s a
  | _, .op _ args => ∀ i, (args i).AllVars Pm Pp

/-- `AllVars` on a metavariable. -/
@[simp] theorem MStruct'.allVars_mvar (Pm : SortTag → ℕ → Prop) (Pp : SortTag → α → Prop)
    (s : SortTag) (id : ℕ) : (MStruct'.mvar (sig := sig) (α := α) s id).AllVars Pm Pp ↔ Pm s id :=
  by rfl

/-- `AllVars` on a propositional variable. -/
@[simp] theorem MStruct'.allVars_pvar (Pm : SortTag → ℕ → Prop) (Pp : SortTag → α → Prop)
    (s : SortTag) (a : α) : (MStruct'.pvar (sig := sig) s a).AllVars Pm Pp ↔ Pp s a := by rfl

/-- `AllVars` on a structural connective application. -/
@[simp] theorem MStruct'.allVars_op (Pm : SortTag → ℕ → Prop) (Pp : SortTag → α → Prop)
    {s : SortTag} (o : StructOp sig s)
    (args : (i : Fin o.arity) → MStruct' sig α (s.act (o.ot i))) :
    (MStruct'.op o args).AllVars Pm Pp ↔ ∀ i, (args i).AllVars Pm Pp := by rfl

/-- `AllVars` is invariant under `MStruct'.cast`. -/
@[simp] theorem MStruct'.allVars_cast (Pm : SortTag → ℕ → Prop) (Pp : SortTag → α → Prop)
    {s₁ s₂ : SortTag} (h : s₁ = s₂) (M : MStruct' sig α s₁) :
    (M.cast h).AllVars Pm Pp ↔ M.AllVars Pm Pp := by subst h; rfl

/-- Monotonicity of `MStruct'.AllVars` in both variable predicates. -/
theorem MStruct'.AllVars.mono {Pm Qm : SortTag → ℕ → Prop} {Pp Qp : SortTag → α → Prop}
    {s : SortTag} {M : MStruct' sig α s} (hM : M.AllVars Pm Pp)
    (hm : ∀ s id, Pm s id → Qm s id) (hp : ∀ s a, Pp s a → Qp s a) : M.AllVars Qm Qp := by
  induction M with
  | mvar s id => exact hm s id hM
  | pvar s a => exact hp s a hM
  | op _ _ ih => exact fun i => ih i (hM i)

/-- Erasure of a propositional-variable-free `MStruct'` to an ordinary `MStruct`. -/
def MStruct'.toMStruct {Pm : SortTag → ℕ → Prop} :
    {s : SortTag} → (M : MStruct' sig α s) → M.AllVars Pm (fun _ _ => False) → MStruct sig s
  | _, .mvar s id, _ => .mvar s id
  | _, .pvar _ _, h => False.elim h
  | _, .op o args, h => .op o (fun i => (args i).toMStruct (h i))

/-- Evaluation of `M.toMStruct` agrees with `M.eval`. -/
theorem MStruct'.eval_toMStruct {Pm : SortTag → ℕ → Prop} (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) {s : SortTag}
    (M : MStruct' sig α s) (h : M.AllVars Pm (fun _ _ => False)) :
    evalMStruct C ρ (M.toMStruct h) = M.eval C ρ val := by
  induction M with
  | mvar _ _ => simp [toMStruct, evalMStruct_mvar, eval]
  | pvar _ _ => exact False.elim h
  | op _ _ ih =>
    simp only [toMStruct, evalMStruct_op, eval]; exact congrArg _ (funext fun i => ih i (h i))

/-- Every metavariable occurring in `M.toMStruct h` satisfies the metavariable predicate `Pm`. -/
theorem MStruct'.occCount_toMStruct_pos {Pm : SortTag → ℕ → Prop} {s : SortTag}
    (M : MStruct' sig α s) (h : M.AllVars Pm (fun _ _ => False))
    (t : SortTag) (id : ℕ) (hpos : 0 < (M.toMStruct h).occCount t id) : Pm t id := by
  induction M with
  | mvar s' j =>
    simp only [toMStruct, MStruct.occCount_mvar] at hpos
    split_ifs at hpos with hEq
    · rcases hEq with ⟨rfl, rfl⟩; exact h
    · omega
  | pvar _ _ => exact False.elim h
  | op o args ih =>
    simp only [toMStruct, MStruct.occCount_op] at hpos
    have ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    exact ih i (h i) (Nat.pos_of_ne_zero hi)

/-- Congruence of `MStruct'.eval` with respect to atomic valuations agreeing on all occurring
propositional variables. -/
theorem MStruct'.eval_congr_val {Pm : SortTag → ℕ → Prop} (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) {val₁ val₂ : α → C.Carrier} {s : SortTag}
    (M : MStruct' sig α s) (h : M.AllVars Pm (fun _ a => val₁ a = val₂ a)) :
    M.eval C ρ val₁ = M.eval C ρ val₂ := by
  induction M with
  | mvar _ _ => rfl
  | pvar _ _ => exact h
  | op _ _ ih => exact congrArg _ (funext fun i => ih i (h i))

/-- Monotonicity of `MStruct'.eval` with respect to sort-oriented comparisons of atomic
valuations. -/
theorem MStruct'.eval_mono_val {Pm : SortTag → ℕ → Prop} (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) {val₁ val₂ : α → C.Carrier} {s : SortTag}
    (M : MStruct' sig α s) (h : M.AllVars Pm (fun t a => orientedLe t (val₁ a) (val₂ a))) :
    orientedLe s (M.eval C ρ val₁) (M.eval C ρ val₂) := by
  induction M with
  | mvar s' _ => exact orientedLe_refl s' _
  | pvar _ _ => exact h
  | op o _ ih => exact interpStructOp_mono_all C o fun i => ih i (h i)

/-- Expands a purely non-critical PIA formula at sort `s` into a finite list of `MStruct'` terms
at sort `s.flip` whose oriented `listBound` equals the formula's evaluation. -/
def piaToTerms : (s : SortTag) → Formula sig α → List (MStruct' sig α s.flip)
  | s, .atom a => [.pvar s.flip a]
  | .fSort, .top | .gSort, .bot => []
  | .fSort, .and φ ψ => piaToTerms .fSort φ ++ piaToTerms .fSort ψ
  | .gSort, .or φ ψ => piaToTerms .gSort φ ++ piaToTerms .gSort ψ
  | .fSort, .app (s := .gSort) o args =>
    (listPi fun i => piaToTerms (SortTag.fSort.act (sig.ot o i)) (args i)).map fun f =>
      .op (.prim o) fun i => (f i).cast (act_flip_eq .fSort (sig.ot o i))
  | .gSort, .app (s := .fSort) o args =>
    (listPi fun i => piaToTerms (SortTag.gSort.act (sig.ot o i)) (args i)).map fun f =>
      .op (.prim o) fun i => (f i).cast (act_flip_eq .gSort (sig.ot o i))
  | _, _ => []

private theorem piaToTerms_app_eq {s : SortTag} (o : sig.Op s.flip)
    (args : Fin (sig.arity o) → Formula sig α) :
    piaToTerms s (.app o args) =
      (listPi fun i => piaToTerms (s.act (sig.ot o i)) (args i)).map fun f =>
        .op (.prim o) fun i => (f i).cast (act_flip_eq s (sig.ot o i)) := by cases s <;> rfl

/-- Syntactic variable invariant for `piaToTerms`: no metavariables occur, and every propositional
variable occurs at its critical sort and belongs to the formula's variables. -/
theorem piaToTerms_syn (critSort : α → SortTag) {s : SortTag} {φ : Formula sig α}
    (h : Formula.IsNonCritPIA critSort s φ) :
    ∀ M ∈ piaToTerms s φ,
      M.AllVars (fun _ _ => False) (fun t a =>
        t = critSort a ∧ a ∈ φ.vars .pos ∪ φ.vars .dual) := by
  induction h with
  | @atom s a ha =>
    intro M hM; simp only [piaToTerms, List.mem_singleton] at hM; subst hM
    exact ⟨ha.symm, Or.inl (by simp)⟩
  | top | bot => intro M hM; cases hM
  | @and φ ψ _ _ ih₁ ih₂ | @or φ ψ _ _ ih₁ ih₂ =>
    intro M hM
    exact (List.mem_append.mp hM).elim
      (fun h => (ih₁ M h).mono (fun _ _ => id) fun _ _ ⟨ht, hv⟩ =>
        ⟨ht, by simp only [Set.mem_union, Formula.vars_and, Formula.vars_or] at hv ⊢; tauto⟩)
      (fun h => (ih₂ M h).mono (fun _ _ => id) fun _ _ ⟨ht, hv⟩ =>
        ⟨ht, by simp only [Set.mem_union, Formula.vars_and, Formula.vars_or] at hv ⊢; tauto⟩)
  | @app s o args _ ih =>
    rw [piaToTerms_app_eq]; intro M hM; rcases List.mem_map.mp hM with ⟨f, hf, rfl⟩
    exact fun i => (MStruct'.allVars_cast _ _ _ (f i)).mpr
      ((ih i (f i) ((mem_listPi _ _).mp hf i)).mono (fun _ _ => id) fun _ _ ⟨ht, hv⟩ =>
        ⟨ht, Formula.mem_vars_union_app o args i hv⟩)

/-- Semantic soundness of `piaToTerms`: the `s.flip`-oriented `listBound` of `piaToTerms s φ`
equals the evaluation of `φ`. -/
theorem piaToTerms_eval (critSort : α → SortTag) {s : SortTag} {φ : Formula sig α}
    (h : Formula.IsNonCritPIA critSort s φ) (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) :
    listBound s.flip ((piaToTerms s φ).map (MStruct'.eval C ρ val)) =
      evalFormula C.toLEAlgebra val φ := by
  induction h with
  | atom _ => simp [piaToTerms, listBound_singleton, evalFC_atom]
  | top => simp [piaToTerms, listBound_nil_gSort, evalFC_top]
  | bot => simp [piaToTerms, listBound_nil_fSort, evalFC_bot]
  | and _ _ ih₁ ih₂ =>
    rw [piaToTerms, List.map_append, listBound_flip_fSort, listBound_append_gSort,
      ← listBound_flip_fSort, ← listBound_flip_fSort, ih₁, ih₂, evalFC_and]; rfl
  | or _ _ ih₁ ih₂ =>
    rw [piaToTerms, List.map_append, listBound_flip_gSort, listBound_append_fSort,
      ← listBound_flip_gSort, ← listBound_flip_gSort, ih₁, ih₂, evalFC_or]; rfl
  | @app s o args _ ih =>
    rw [piaToTerms_app_eq, evalFC_app, List.map_map]
    have harg : (fun i => (evalFormula C.toLEAlgebra val (args i) : C.Carrier)) =
        (fun i => listBound (s.flip.act (sig.ot o i))
          ((piaToTerms (s.act (sig.ot o i)) (args i)).map (MStruct'.eval C ρ val))) :=
      funext fun i => by rw [SortTag.flip_act, ← SortTag.act_flip]; exact (ih i).symm
    rw [harg, interp_listBound C o
      (fun i => piaToTerms (s.act (sig.ot o i)) (args i)) (fun _ M => M.eval C ρ val)]
    congr 1; apply List.map_congr_left; intro f _
    simp only [Function.comp_def, MStruct'.eval]
    exact (C.interpStructOp_prim o _).trans
      (congrArg (C.interp o) (funext fun i => MStruct'.eval_cast C ρ val _ (f i)))

end ExtendedMetastructures

end DisplayCalculus
