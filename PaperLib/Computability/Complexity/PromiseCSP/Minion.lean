module

public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.ModelTheory.Basic
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.Promise.Oracle
public import PaperLib.GroupTheory.Monoid.RegularElement
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime

/-!
# Promise Constraint Satisfaction Problems, Polymorphism Minions, and Monoidal Minions

This module defines finite-template Promise Constraint Satisfaction Problems (PCSPs) over
`Cslib.Logic.Vocabulary` and `Cslib.Complexity.PromiseProblem`, abstract minions and minion
homomorphisms/isomorphisms, polymorphism minions of relational templates, alternating and
$2$-block-symmetric minion elements, and monoidal minions $\mathscr{M}_{M, a}$, all proved under
standard Lean axioms.

## Main definitions

- `PaperLib.Computability.PCSP.pcspProblem`: the promise problem
  $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ over `Cslib.Logic.EncodedStructure`.
- `PaperLib.Computability.PCSP.Minion`, `MinionHom`, `MinionEquiv`, `HomEquiv`: abstract minions,
  homomorphisms, isomorphisms, and homomorphic equivalence.
- `PaperLib.Computability.PCSP.Polymorphism` and `polymorphismMinion`: $n$-ary polymorphisms of a
  relational template $(\mathbf{A}, \mathbf{B})$ and its polymorphism minion
  $\mathrm{Pol}(\mathbf{A}, \mathbf{B})$.
- `PaperLib.Computability.PCSP.Minion.IsAlternating` and `IsTwoBlockSymmetric`: alternating and
  $2$-block-symmetric elements of odd arity in a minion.
- `PaperLib.Computability.PCSP.monoidalMinion`: the monoidal minion $\mathscr{M}_{M, a}$ of
  pairwise commuting tuples in a monoid $M$ multiplying to $a$.

## Main results

- `PaperLib.Computability.PCSP.MinionHom.isAlternating` and `isTwoBlockSymmetric`: minion
  homomorphisms preserve alternating and $2$-block-symmetric elements.
- `PaperLib.Computability.PCSP.monoidalMinion_exists_twoBlockSymmetric_of_isRegular`: if $a$ is
  regular in $M$, then $\mathscr{M}_{M, a}$ contains $2$-block-symmetric elements of all odd
  arities.
- `PaperLib.Computability.PCSP.monoidalMinion_relevantCoords_selection`: if $a$ is not regular in
  a finite monoid $M$, the set of relevant coordinates of a tuple in $\mathscr{M}_{M, a}$ has
  cardinality at most $|M|$, is nonempty, and is preserved by minors.

## References

- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68(4), Article 28, 2021, doi:10.1145/3457606.
- J. Brakensiek, V. Guruswami, M. Wrochna, and S. Živný, *The power of the combined basic LP and
  affine relaxation for promise CSPs*, SIAM J. Comput. 49(6), 1232–1248, 2020,
  doi:10.1137/20M1312745.
- A. Larrauri and S. Živný, *Solving promise equations over monoids and groups*, ACM Trans.
  Comput. Logic 26(1), Article 3, 2024, doi:10.1145/3698106.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

open FirstOrder Language Structure Function Cslib.Logic Cslib.Complexity

/-- The decision version of the **Promise Constraint Satisfaction Problem**
$\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ for a template $(\mathbf{A}, \mathbf{B})$ over a
relational vocabulary `v`: yes-instances are well-formed structures mapping homomorphically to `A`,
and no-instances are well-formed structures admitting no homomorphism to `B`. -/
def pcspProblem {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (A B : Type) [L.Structure A] [L.Structure B] (hAB : Nonempty (A →[L] B)) :
    PromiseProblem EncodedStructure where
  yes := {a | v.WellFormed a ∧ let := v.decode a; Nonempty (Fin a.1 →[L] A)}
  no := {a | v.WellFormed a ∧ let := v.decode a; IsEmpty (Fin a.1 →[L] B)}
  disjoint := Set.disjoint_left.2 fun a ⟨_, ⟨f⟩⟩ ⟨_, hno⟩ => by
    let := v.decode a
    rcases hAB with ⟨g⟩
    exact hno.false (g.comp f)

theorem mem_yes_pcspProblem {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    {A B : Type} [L.Structure A] [L.Structure B] (hAB : Nonempty (A →[L] B))
    {a : EncodedStructure} :
    a ∈ (pcspProblem v A B hAB).yes ↔
      v.WellFormed a ∧ let := v.decode a; Nonempty (Fin a.1 →[L] A) :=
  Iff.rfl

theorem mem_no_pcspProblem {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    {A B : Type} [L.Structure A] [L.Structure B] (hAB : Nonempty (A →[L] B))
    {a : EncodedStructure} :
    a ∈ (pcspProblem v A B hAB).no ↔
      v.WellFormed a ∧ let := v.decode a; IsEmpty (Fin a.1 →[L] B) :=
  Iff.rfl

/-- Two promise problems are **polynomial-time Karp equivalent** if each reduces to the other in
polynomial time. -/
@[expose] def PolyTimeEquiv {α β : Type*} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (X : PromiseProblem α) (Y : PromiseProblem β) : Prop :=
  PromiseProblem.PolyTimeReducible encA encB X Y ∧
    PromiseProblem.PolyTimeReducible encB encA Y X

/-- Two promise problems are **polynomial-time Turing equivalent** if each Cook-reduces to the
other in polynomial time. -/
@[expose] def PolyTimeTuringEquiv {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (X : PromiseProblem α) (Y : PromiseProblem β) : Prop :=
  PromiseProblem.PolyTimeTuringReducible encA encB X Y ∧
    PromiseProblem.PolyTimeTuringReducible encB encA Y X

/-- A **minion** assigns a set of `n`-ary elements to each positive arity `n : ℕ` (with
`[NeZero n]`) and functorial minor operations along maps `Fin n → Fin m`. -/
structure Minion where
  /-- The carrier of `n`-ary elements for each positive arity `n`. -/
  carrier : (n : ℕ) → [NeZero n] → Type*
  /-- Minor operation along `π : Fin n → Fin m`. -/
  minor : ∀ {n m : ℕ} [NeZero n] [NeZero m], (Fin n → Fin m) → carrier n → carrier m
  /-- Functorial identity law. -/
  minor_id : ∀ {n : ℕ} [NeZero n] (p : carrier n), minor id p = p
  /-- Functorial composition law: `(p^(τ))^(π) = p^(π ∘ τ)`. -/
  minor_comp : ∀ {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]
    (π : Fin m → Fin k) (τ : Fin n → Fin m) (p : carrier n),
    minor π (minor τ p) = minor (π ∘ τ) p

/-- A **minion homomorphism** preserves arities and minor operations. -/
@[ext]
structure MinionHom (M N : Minion) where
  /-- The underlying map on each positive arity. -/
  toFun : ∀ {n : ℕ} [NeZero n], M.carrier n → N.carrier n
  /-- Preservation of minors. -/
  map_minor : ∀ {n m : ℕ} [NeZero n] [NeZero m] (π : Fin n → Fin m) (p : M.carrier n),
    toFun (M.minor π p) = N.minor π (toFun p)

/-- Two minions are **homomorphically equivalent** if there are minion homomorphisms in both
directions. -/
@[expose] def Minion.HomEquiv (M N : Minion) : Prop :=
  Nonempty (MinionHom M N) ∧ Nonempty (MinionHom N M)

/-- A **minion isomorphism** is a bijective minion homomorphism (bundled with its inverse). -/
@[ext]
structure MinionEquiv (M N : Minion) extends MinionHom M N where
  /-- The inverse map on each positive arity. -/
  invFun : ∀ {n : ℕ} [NeZero n], N.carrier n → M.carrier n
  /-- Left inverse law. -/
  left_inv : ∀ {n : ℕ} [NeZero n] (p : M.carrier n), invFun (toFun p) = p
  /-- Right inverse law. -/
  right_inv : ∀ {n : ℕ} [NeZero n] (q : N.carrier n), toFun (invFun q) = q

/-- Composing two minion homomorphisms. -/
@[expose] def MinionHom.comp {M N K : Minion} (g : MinionHom N K) (f : MinionHom M N) :
    MinionHom M K where
  toFun p := g.toFun (f.toFun p)
  map_minor π p := by rw [f.map_minor, g.map_minor]

/-- Identity minion homomorphism. -/
@[expose] def MinionHom.id (M : Minion) : MinionHom M M where
  toFun p := p
  map_minor _ _ := rfl

/-- The inverse of a minion isomorphism is a minion homomorphism. -/
@[expose] def MinionEquiv.symm {M N : Minion} (e : MinionEquiv M N) : MinionEquiv N M where
  toFun := e.invFun
  map_minor π q := by
    have h := e.map_minor π (e.invFun q)
    rw [e.right_inv] at h
    have h' := congrArg e.invFun h
    rw [e.left_inv] at h'
    exact h'.symm
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

theorem MinionEquiv.toHomEquiv {M N : Minion} (e : MinionEquiv M N) : M.HomEquiv N :=
  ⟨⟨e.toMinionHom⟩, ⟨e.symm.toMinionHom⟩⟩

/-- An `n`-ary **polymorphism** of a relational template `(A, B)` over `L`: a map
`p : (Fin n → A) → B` that preserves every relation `R` of `L` row-wise on matrices whose columns
lie in `R^A`. -/
@[ext]
structure Polymorphism {L : FirstOrder.Language} (A B : Type*) [L.Structure A] [L.Structure B]
    (n : ℕ) where
  /-- The underlying `n`-ary function. -/
  toFun : (Fin n → A) → B
  /-- Preservation of every relation of `L`. -/
  map_rel : ∀ {k : ℕ} (r : L.Relations k) (M : Fin k → Fin n → A),
    (∀ j : Fin n, RelMap r (fun i => M i j)) → RelMap r (fun i => toFun (M i))

/-- The **polymorphism minion** $\mathrm{Pol}(\mathbf{A}, \mathbf{B})$ of a relational template
$(\mathbf{A}, \mathbf{B})$. -/
@[expose]
def polymorphismMinion {L : FirstOrder.Language} (A B : Type*) [L.Structure A] [L.Structure B] :
    Minion where
  carrier n := Polymorphism (L := L) A B n
  minor π p :=
    { toFun := fun a => p.toFun (fun i => a (π i))
      map_rel := fun r M hM => p.map_rel r (fun i j => M i (π j)) (fun j => hM (π j)) }
  minor_id p := by ext a; rfl
  minor_comp π τ p := by ext a; rfl

@[simp] theorem polymorphismMinion_minor_toFun {L : FirstOrder.Language} {A B : Type*}
    [L.Structure A] [L.Structure B] {n m : ℕ} [NeZero n] [NeZero m] (π : Fin n → Fin m)
    (p : Polymorphism (L := L) A B n) (a : Fin m → A) :
    ((polymorphismMinion (L := L) A B).minor π p).toFun a = p.toFun (fun i => a (π i)) := rfl

/-- An element `p` of arity `2 * k + 1` in a minion `M` is **alternating** if `p` is invariant
under every parity-preserving permutation of `Fin (2 * k + 1)`, and (for `k ≥ 1`) its minors along
the two maps identifying coordinates `0` and `1` (at `0` vs at `1`) coincide. -/
def Minion.IsAlternating (M : Minion) {k : ℕ} (p : M.carrier (2 * k + 1)) : Prop :=
  (∀ π : Equiv.Perm (Fin (2 * k + 1)),
      (∀ i : Fin (2 * k + 1), (π i).val % 2 = i.val % 2) → M.minor (fun i => π i) p = p) ∧
    (∀ hk : 0 < k,
      let i0 : Fin (2 * k + 1) := ⟨0, by omega⟩
      let i1 : Fin (2 * k + 1) := ⟨1, by omega⟩
      let π0 : Fin (2 * k + 1) → Fin (2 * k + 1) := fun j => if j = i1 then i0 else j
      let π1 : Fin (2 * k + 1) → Fin (2 * k + 1) := fun j => if j = i0 then i1 else j
      M.minor π0 p = M.minor π1 p)

/-- An element `p` of arity `2 * k + 1` in a minion `M` is **$2$-block-symmetric** if
`Fin (2 * k + 1)` can be partitioned into two blocks of sizes `k + 1` and `k` such that `p` is
invariant under every permutation preserving the blocks. -/
def Minion.IsTwoBlockSymmetric (M : Minion) {k : ℕ} (p : M.carrier (2 * k + 1)) : Prop :=
  ∃ B₁ : Finset (Fin (2 * k + 1)),
    B₁.card = k + 1 ∧
    ∀ π : Equiv.Perm (Fin (2 * k + 1)),
      (∀ i : Fin (2 * k + 1), π i ∈ B₁ ↔ i ∈ B₁) → M.minor (fun i => π i) p = p

theorem Minion.isAlternating_iff (M : Minion) {k : ℕ} (p : M.carrier (2 * k + 1)) :
    M.IsAlternating p ↔
      (∀ π : Equiv.Perm (Fin (2 * k + 1)),
          (∀ i : Fin (2 * k + 1), (π i).val % 2 = i.val % 2) → M.minor (fun i => π i) p = p) ∧
        (∀ hk : 0 < k,
          let i0 : Fin (2 * k + 1) := ⟨0, by omega⟩
          let i1 : Fin (2 * k + 1) := ⟨1, by omega⟩
          let π0 : Fin (2 * k + 1) → Fin (2 * k + 1) := fun j => if j = i1 then i0 else j
          let π1 : Fin (2 * k + 1) → Fin (2 * k + 1) := fun j => if j = i0 then i1 else j
          M.minor π0 p = M.minor π1 p) :=
  Iff.rfl

theorem Minion.isTwoBlockSymmetric_iff (M : Minion) {k : ℕ} (p : M.carrier (2 * k + 1)) :
    M.IsTwoBlockSymmetric p ↔
      ∃ B₁ : Finset (Fin (2 * k + 1)),
        B₁.card = k + 1 ∧
        ∀ π : Equiv.Perm (Fin (2 * k + 1)),
          (∀ i : Fin (2 * k + 1), π i ∈ B₁ ↔ i ∈ B₁) → M.minor (fun i => π i) p = p :=
  Iff.rfl

theorem MinionHom.isAlternating {M N : Minion} (ξ : MinionHom M N) {k : ℕ}
    {p : M.carrier (2 * k + 1)} (hp : M.IsAlternating p) : N.IsAlternating (ξ.toFun p) := by
  refine ⟨fun π hπ => ?_, fun hk => ?_⟩
  · rw [← ξ.map_minor, hp.1 π hπ]
  · dsimp only
    rw [← ξ.map_minor, ← ξ.map_minor, hp.2 hk]

theorem MinionHom.isTwoBlockSymmetric {M N : Minion} (ξ : MinionHom M N) {k : ℕ}
    {p : M.carrier (2 * k + 1)} (hp : M.IsTwoBlockSymmetric p) :
    N.IsTwoBlockSymmetric (ξ.toFun p) := by
  rcases hp with ⟨B₁, hcard, hperm⟩
  exact ⟨B₁, hcard, fun π hπ => by rw [← ξ.map_minor, hperm π hπ]⟩

/-- Every alternating element of a minion is $2$-block-symmetric (using the even-indexed block of
size `k + 1` and the odd-indexed block of size `k`). -/
theorem Minion.IsAlternating.isTwoBlockSymmetric {M : Minion} {k : ℕ}
    {p : M.carrier (2 * k + 1)} (hp : M.IsAlternating p) : M.IsTwoBlockSymmetric p := by
  let B₁ : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun i => i.val % 2 = 0
  refine ⟨B₁, ?_, fun π hπ => hp.1 π fun i => ?_⟩
  · have hbij : B₁ = Finset.univ.image (fun j : Fin (k + 1) => (⟨2 * j.val, by omega⟩ :
        Fin (2 * k + 1))) := by
      ext i
      simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        refine ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩
        dsimp
        omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hval := congrArg Fin.val hab
      dsimp at hval
      exact Fin.ext (by omega)
  · have hi := hπ i
    simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hlt1 : (π i).val % 2 < 2 := Nat.mod_lt _ (by omega)
    have hlt2 : i.val % 2 < 2 := Nat.mod_lt _ (by omega)
    omega

/-- An element of the **monoidal minion** $\mathscr{M}_{M, a}$ of arity `n`: a pairwise commuting
tuple `b : Fin n → M` whose product equals `a`. -/
@[ext]
structure MonoidalOp {M : Type*} [Monoid M] (a : M) (n : ℕ) where
  /-- The underlying `n`-tuple of elements of `M`. -/
  val : Fin n → M
  /-- Pairwise commutativity of the entries. -/
  comm : ∀ i j : Fin n, Commute (val i) (val j)
  /-- The product of the entries equals `a`. -/
  prod_eq : Finset.univ.noncommProd val (fun i _ j _ _ => comm i j) = a

private theorem pairwise_commute {M ι : Type*} [Monoid M] {f : ι → M}
    (hf : ∀ i j : ι, Commute (f i) (f j)) (s : Finset ι) :
    (s : Set ι).Pairwise (Commute on f) :=
  fun i _ j _ _ => hf i j

private theorem noncommProd_eq_of_eq {M ι : Type*} [Monoid M] {s t : Finset ι} (h : s = t)
    (f : ι → M) (hf : ∀ i j : ι, Commute (f i) (f j)) :
    s.noncommProd f (pairwise_commute hf s) = t.noncommProd f (pairwise_commute hf t) := by
  subst h
  rfl

/-- Helper: products over subsets of pairwise commuting elements commute. -/
theorem commute_noncommProd_of_pairwise {M ι α : Type*} [Monoid M]
    (s : Finset ι) (t : Finset α) (f : ι → M) (g : α → M)
    (hf : (s : Set ι).Pairwise (Commute on f))
    (hg : (t : Set α).Pairwise (Commute on g))
    (hfg : ∀ i ∈ s, ∀ j ∈ t, Commute (f i) (g j)) :
    Commute (s.noncommProd f hf) (t.noncommProd g hg) :=
  (Finset.noncommProd_commute s f hf _ fun i hi =>
    (Finset.noncommProd_commute t g hg _ fun j hj => (hfg i hi j hj)).symm).symm

private theorem noncommProd_const_eq_pow {M ι : Type*} [Monoid M]
    (s : Finset ι) (c : M) :
    s.noncommProd (fun _ => c) (pairwise_commute (fun _ _ => Commute.refl c) s) = c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, Finset.card_empty, pow_zero]
  | @insert x s hx ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hx, ih, Finset.card_insert_of_notMem hx,
      pow_succ']

private theorem noncommProd_biUnion_eq {M ι α : Type*} [Monoid M] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → M)
    (hdisj : (s : Set ι).PairwiseDisjoint t)
    (hcomm : ∀ x y : α, Commute (f x) (f y)) :
    s.noncommProd (fun i => (t i).noncommProd f (pairwise_commute hcomm (t i)))
      (pairwise_commute (fun _ _ => commute_noncommProd_of_pairwise _ _ _ _ _ _ fun x _ y _ =>
        hcomm x y) s) =
      (s.biUnion t).noncommProd f (pairwise_commute hcomm (s.biUnion t)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, noncommProd_eq_of_eq (Finset.biUnion_empty) f hcomm,
      Finset.noncommProd_empty]
  | @insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint t :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hdisj_at : Disjoint (t a) (s.biUnion t) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih hdisj_s,
      noncommProd_eq_of_eq (Finset.biUnion_insert (s := s) (a := a) (t := t)) f hcomm,
      Finset.noncommProd_union_of_disjoint hdisj_at]

private theorem noncommProd_erase_mul_self {M ι : Type*} [Monoid M] [DecidableEq ι]
    (s : Finset ι) (j : ι) (hj : j ∈ s) (f : ι → M)
    (hf : ∀ i k : ι, Commute (f i) (f k)) :
    (s.erase j).noncommProd f (pairwise_commute hf (s.erase j)) * f j =
      s.noncommProd f (pairwise_commute hf s) := by
  have h1 := Finset.noncommProd_insert_of_notMem (s.erase j) j f
    (pairwise_commute hf _) (Finset.notMem_erase j s)
  have hcomm : Commute (f j) ((s.erase j).noncommProd f (pairwise_commute hf (s.erase j))) :=
    Finset.noncommProd_commute (s.erase j) f _ (f j) (fun i _ => hf j i)
  rw [← hcomm.eq, ← h1]
  exact Finset.noncommProd_congr (Finset.insert_erase hj) (fun _ _ => rfl) _

/-- The **monoidal minion** $\mathscr{M}_{M, a}$ associated with a monoid $M$ and $a \in M$. -/
@[expose]
def monoidalMinion {M : Type*} [Monoid M] (a : M) : Minion where
  carrier n := MonoidalOp a n
  minor {n m} _ _ π b :=
    { val := fun j =>
        (Finset.univ.filter fun i : Fin n => π i = j).noncommProd b.val
          (fun i _ k _ _ => b.comm i k)
      comm := fun j₁ j₂ =>
        commute_noncommProd_of_pairwise _ _ _ _ _ _ (fun i _ k _ => b.comm i k)
      prod_eq := by
        have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
            (fun j => Finset.univ.filter fun i : Fin n => π i = j) := by
          intro j₁ _ j₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro i hi₁ hi₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          exact hne (hi₁.symm.trans hi₂)
        have hbi : (Finset.univ : Finset (Fin m)).biUnion
            (fun j => Finset.univ.filter fun i : Fin n => π i = j) = Finset.univ := by
          ext i; simp
        rw [noncommProd_biUnion_eq _ _ b.val hdisj b.comm]
        exact (Finset.noncommProd_congr hbi (fun _ _ => rfl) _).trans b.prod_eq }
  minor_id b := by
    ext j
    dsimp only
    have hfilt : (Finset.univ.filter fun i : Fin _ => id i = j) = {j} := by ext i; simp
    exact (Finset.noncommProd_congr hfilt (fun _ _ => rfl) _).trans (by simp)
  minor_comp {n m k} _ _ _ π τ b := by
    ext j
    dsimp only
    have hdisj : ((Finset.univ.filter fun r : Fin m => π r = j) : Set (Fin m)).PairwiseDisjoint
        (fun r => Finset.univ.filter fun i : Fin n => τ i = r) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (hi₁.symm.trans hi₂)
    have hbi : (Finset.univ.filter fun r : Fin m => π r = j).biUnion
        (fun r => Finset.univ.filter fun i : Fin n => τ i = r) =
        Finset.univ.filter fun i : Fin n => (π ∘ τ) i = j := by
      ext i; simp
    rw [noncommProd_biUnion_eq _ _ b.val hdisj b.comm]
    exact Finset.noncommProd_congr hbi (fun _ _ => rfl) _

/-- If `a` is regular in `M`, then the monoidal minion $\mathscr{M}_{M, a}$ contains
$2$-block-symmetric elements of all odd arities. -/
theorem monoidalMinion_exists_twoBlockSymmetric_of_isRegular {M : Type*} [Monoid M] {a : M}
    (ha : Monoid.IsRegular a) (k : ℕ) :
    ∃ p : (monoidalMinion a).carrier (2 * k + 1), (monoidalMinion a).IsTwoBlockSymmetric p := by
  rw [Monoid.isRegular_iff] at ha
  rcases ha with ⟨b, hab, hba⟩
  have hcomm_ab : Commute a b := hba.symm
  let f : Fin (2 * k + 1) → M := fun i => if i.val ≤ k then a else b
  have hf_comm : ∀ i j : Fin (2 * k + 1), Commute (f i) (f j) := by
    intro i j
    dsimp [f]
    split_ifs
    · exact Commute.refl a
    · exact hcomm_ab
    · exact hcomm_ab.symm
    · exact Commute.refl b
  have hpow : ∀ m : ℕ, a ^ (m + 1) * b ^ m = a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc a ^ (m + 2) * b ^ (m + 1)
          = a ^ m * (a * a * b) * b ^ m := by
            rw [pow_succ, pow_succ, pow_succ']
            simp only [mul_assoc]
        _ = a ^ (m + 1) * b ^ m := by rw [hab, pow_succ]
        _ = a := ih
  let B₁ : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun i => i.val ≤ k
  let B₂ : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun i => ¬ i.val ≤ k
  have hB₁_card : B₁.card = k + 1 := by
    have hbij : B₁ = Finset.univ.image (fun j : Fin (k + 1) => (⟨j.val, by omega⟩ :
        Fin (2 * k + 1))) := by
      ext i
      simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; dsimp; omega
    have hinj : Function.Injective (fun j : Fin (k + 1) => (⟨j.val, by omega⟩ :
        Fin (2 * k + 1))) := fun x y h => Fin.ext (by
      have hv := congrArg Fin.val h
      simpa using hv)
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hB₂_card : B₂.card = k := by
    have hdisj : Disjoint B₁ B₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : B₁ ∪ B₂ = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin, hB₁_card] at hsum
    omega
  have hprod : Finset.univ.noncommProd f (fun i _ j _ _ => hf_comm i j) = a := by
    have hdisj : Disjoint B₁ B₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : B₁ ∪ B₂ = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have h1 : B₁.noncommProd f (fun i _ j _ _ => hf_comm i j) = a ^ (k + 1) := by
      have heq : B₁.noncommProd f (fun i _ j _ _ => hf_comm i j) =
          B₁.noncommProd (fun _ => a) (fun _ _ _ _ _ => Commute.refl a) :=
        Finset.noncommProd_congr rfl (fun i hi => by
          have := (Finset.mem_filter.mp hi).2; simp [f, this]) _
      rw [heq, noncommProd_const_eq_pow, hB₁_card]
    have h2 : B₂.noncommProd f (fun i _ j _ _ => hf_comm i j) = b ^ k := by
      have heq : B₂.noncommProd f (fun i _ j _ _ => hf_comm i j) =
          B₂.noncommProd (fun _ => b) (fun _ _ _ _ _ => Commute.refl b) :=
        Finset.noncommProd_congr rfl (fun i hi => by
          have := (Finset.mem_filter.mp hi).2; simp [f, this]) _
      rw [heq, noncommProd_const_eq_pow, hB₂_card]
    calc Finset.univ.noncommProd f (fun i _ j _ _ => hf_comm i j)
        = (B₁ ∪ B₂).noncommProd f (fun i _ j _ _ => hf_comm i j) :=
          Finset.noncommProd_congr hunion.symm (fun _ _ => rfl) _
      _ = B₁.noncommProd f (fun i _ j _ _ => hf_comm i j) *
            B₂.noncommProd f (fun i _ j _ _ => hf_comm i j) :=
          Finset.noncommProd_union_of_disjoint hdisj _ _
      _ = a ^ (k + 1) * b ^ k := by rw [h1, h2]
      _ = a := hpow k
  let p : MonoidalOp a (2 * k + 1) := ⟨f, hf_comm, hprod⟩
  refine ⟨p, B₁, hB₁_card, fun π hπ => ?_⟩
  apply MonoidalOp.ext
  funext j
  dsimp only [monoidalMinion, p]
  have hfilt : (Finset.univ.filter fun i : Fin (2 * k + 1) => π i = j) = {π.symm j} := by
    ext i
    simp [Equiv.eq_symm_apply, eq_comm]
  refine (Finset.noncommProd_congr hfilt (fun _ _ => rfl) _).trans ?_
  rw [Finset.noncommProd_singleton]
  have hj : (π.symm j).val ≤ k ↔ j.val ≤ k := by
    simpa [B₁, Equiv.apply_symm_apply] using (hπ (π.symm j)).symm
  dsimp [f]
  by_cases h : j.val ≤ k
  · simp [h, hj.mpr h]
  · simp [h, mt hj.mp h]

/-- A coordinate `j : Fin n` is **relevant** in a tuple `b ∈ mathscr{M}_{M, a}(n)` if omitting `b j`
yields an element strictly above `a` in the commuting divisibility relation `⊑ᴬ`. -/
def MonoidalOp.IsRelevant {M : Type*} [Monoid M] {a : M} {n : ℕ}
    (b : MonoidalOp a n) (j : Fin n) : Prop :=
  Monoid.IsAbelianStrictlyBelow a
    ((Finset.univ.erase j).noncommProd b.val (fun i _ k _ _ => b.comm i k))

/-- **Bounded relevant-coordinate selection for non-regular monoidal minions** (Claims 1–3 of
Larrauri–Živný Section 4): if `a` is not regular in a finite monoid `M`, then every tuple
`b ∈ mathscr{M}_{M, a}(n)` has at least one and at most `|M|` relevant coordinates, and minors
preserve relevant coordinates. -/
theorem monoidalMinion_relevantCoords_selection {M : Type*} [Monoid M] [Fintype M] {a : M}
    (ha : ¬ Monoid.IsRegular a) :
    ∃ (I : ∀ {n : ℕ} [NeZero n], MonoidalOp a n → Finset (Fin n)),
      (∀ {n : ℕ} [NeZero n] (b : MonoidalOp a n), (I b).card ≤ Fintype.card M) ∧
      (∀ {n : ℕ} [NeZero n] (b : MonoidalOp a n), (I b).Nonempty) ∧
      (∀ {n m : ℕ} [NeZero n] [NeZero m] (π : Fin n → Fin m) (b : MonoidalOp a n),
        ∀ i ∈ I b, π i ∈ I ((monoidalMinion a).minor π b)) := by
  classical
  let I : ∀ {n : ℕ} [NeZero n], MonoidalOp a n → Finset (Fin n) :=
    fun b => Finset.univ.filter fun j => b.IsRelevant j
  refine ⟨I, ?_, ?_, ?_⟩
  · -- Claim 1: `|I b| ≤ |M|`.
    intro n _ b
    let L : List (Fin n) := (I b).toList
    have hL_nodup : L.Nodup := Finset.nodup_toList _
    have hL_len : L.length = (I b).card := Finset.length_toList _
    let pref : Fin (L.length + 1) → M := fun k =>
      ((L.take k.val).toFinset).noncommProd b.val (fun i _ j _ _ => b.comm i j)
    have hinj : Function.Injective pref := by
      have hmain : ∀ r s : Fin (L.length + 1), pref r = pref s → r < s → False := by
        intro r s hrs hlt
        let idx : Fin n := L[s.val - 1]'(by omega)
        have hidx_mem : idx ∈ I b := (Finset.mem_toList).mp (List.getElem_mem _)
        have hidx_rel : b.IsRelevant idx := (Finset.mem_filter.mp hidx_mem).2
        let S_prev : Finset (Fin n) := (L.take (s.val - 1)).toFinset
        let S_curr : Finset (Fin n) := (L.take s.val).toFinset
        let S_rest : Finset (Fin n) := Finset.univ \ S_curr
        have hidx_not_prev : idx ∉ S_prev := by
          intro hmem
          have hmemL : idx ∈ L.take (s.val - 1) := List.mem_toFinset.mp hmem
          rcases List.mem_iff_getElem.mp hmemL with ⟨t, ht, hEq⟩
          rw [List.length_take] at ht
          have ht_lt : t < L.length := by omega
          have hget : L[t]'ht_lt = idx := by simpa [List.getElem_take] using hEq
          have := (List.Nodup.getElem_inj_iff hL_nodup).mp hget
          omega
        have hS_curr : S_curr = insert idx S_prev := by
          ext x
          simp only [S_curr, S_prev, List.mem_toFinset, Finset.mem_insert]
          have htake : L.take s.val = L.take (s.val - 1) ++ [idx] := by
            have := List.take_succ_eq_append_getElem (l := L) (i := s.val - 1) (by omega)
            simp [show s.val - 1 + 1 = s.val by omega, idx]
          rw [htake, List.mem_append, List.mem_singleton, or_comm]
        have hck : S_curr.noncommProd b.val (pairwise_commute b.comm S_curr) =
            S_prev.noncommProd b.val (pairwise_commute b.comm S_prev) * b.val idx := by
          rw [noncommProd_eq_of_eq hS_curr b.val b.comm,
            Finset.noncommProd_insert_of_notMem S_prev idx b.val _ hidx_not_prev]
          exact (Finset.noncommProd_commute S_prev b.val _ (b.val idx)
            (fun i _ => b.comm idx i)).eq
        have hdisj_erase : Disjoint S_rest S_prev := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx1).2 (by rw [hS_curr]; exact Finset.mem_insert_of_mem hx2)
        have hunion_erase : S_rest ∪ S_prev = Finset.univ.erase idx := by
          ext x
          simp only [S_rest, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_erase]
          rw [hS_curr]
          by_cases hx : x = idx
          · subst hx; simp [hidx_not_prev]
          · simp [hx, Finset.mem_insert]; tauto
        have herase_prod : (Finset.univ.erase idx).noncommProd b.val (pairwise_commute b.comm _) =
            S_rest.noncommProd b.val (pairwise_commute b.comm _) *
              S_prev.noncommProd b.val (pairwise_commute b.comm _) := by
          rw [noncommProd_eq_of_eq hunion_erase.symm b.val b.comm,
            Finset.noncommProd_union_of_disjoint hdisj_erase]
        have ha_prod : S_rest.noncommProd b.val (pairwise_commute b.comm _) *
            S_prev.noncommProd b.val (pairwise_commute b.comm _) * b.val idx = a := by
          rw [← herase_prod, noncommProd_erase_mul_self _ _ (Finset.mem_univ idx) b.val b.comm,
            b.prod_eq]
        have hobs := Monoid.isAbelianStrictlyBelow_mul_right_of_commute
          (commute_noncommProd_of_pairwise S_prev S_rest b.val b.val _ _
            (fun i _ j _ => b.comm i j))
          (Finset.noncommProd_commute S_prev b.val _ (b.val idx) (fun i _ => b.comm idx i)).symm
          (Finset.noncommProd_commute S_rest b.val _ (b.val idx) (fun i _ => b.comm idx i)).symm
          (by
            have hsw : S_prev.noncommProd b.val (pairwise_commute b.comm S_prev) *
                S_rest.noncommProd b.val (pairwise_commute b.comm S_rest) =
                S_rest.noncommProd b.val (pairwise_commute b.comm S_rest) *
                S_prev.noncommProd b.val (pairwise_commute b.comm S_prev) :=
              (commute_noncommProd_of_pairwise S_prev S_rest b.val b.val _ _
                (fun i _ j _ => b.comm i j)).eq
            rw [hsw, ha_prod, ← herase_prod]
            exact hidx_rel)
        let S_r : Finset (Fin n) := (L.take r.val).toFinset
        have hSr_sub : S_r ⊆ S_prev := by
          intro x hx
          exact List.mem_toFinset.mpr
            (List.take_subset_take_left _ (by omega) (List.mem_toFinset.mp hx))
        have hSprev_eq : S_r ∪ (S_prev \ S_r) = S_prev := Finset.union_sdiff_of_subset hSr_sub
        have hSprev_prod : S_prev.noncommProd b.val (pairwise_commute b.comm S_prev) =
            pref s * (S_prev \ S_r).noncommProd b.val (pairwise_commute b.comm _) := by
          rw [← hrs, noncommProd_eq_of_eq hSprev_eq.symm b.val b.comm,
            Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff]
        apply ((Monoid.isAbelianStrictlyBelow_iff _ _).mp hobs).2
        rw [← hck, hSprev_prod]
        exact Monoid.isAbelianBelow_mul_of_commute
          (commute_noncommProd_of_pairwise S_curr (S_prev \ S_r) b.val b.val _ _
            (fun i _ j _ => b.comm i j))
      intro r s hrs
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hmain r s hrs hlt
      · exact hmain s r hrs.symm hlt
    have hcard_le : Fintype.card (Fin (L.length + 1)) ≤ Fintype.card M :=
      Fintype.card_le_of_injective pref hinj
    simp only [Fintype.card_fin] at hcard_le
    change (I b).card ≤ Fintype.card M
    omega
  · -- Claim 3: `(I b).Nonempty`.
    intro n _ b
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnot : ∀ j : Fin n, Monoid.IsAbelianBelow
        ((Finset.univ.erase j).noncommProd b.val (fun i _ k _ _ => b.comm i k)) a := by
      intro j
      have hj : j ∉ I b := by
        change j ∉ (fun {m} [NeZero m] => I (n := m)) b
        rw [hemp]
        exact Finset.notMem_empty j
      have hrel : ¬ b.IsRelevant j := fun hr => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr⟩)
      have hab_below : Monoid.IsAbelianBelow a
          ((Finset.univ.erase j).noncommProd b.val (fun i _ k _ _ => b.comm i k)) := by
        rw [Monoid.isAbelianBelow_iff]
        refine ⟨b.val j,
          (Finset.noncommProd_commute (Finset.univ.erase j) b.val _ (b.val j)
            (fun i _ => b.comm j i)).symm, ?_⟩
        rw [noncommProd_erase_mul_self _ _ (Finset.mem_univ j) b.val b.comm, b.prod_eq]
      exact Classical.byContradiction fun hna =>
        hrel ((Monoid.isAbelianStrictlyBelow_iff _ _).mpr ⟨hab_below, hna⟩)
    have hnot' : ∀ j : Fin n, ∃ c : M, Commute a c ∧
        a * c = (Finset.univ.erase j).noncommProd b.val (fun i _ k _ _ => b.comm i k) :=
      fun j => (Monoid.isAbelianBelow_iff _ _).mp (hnot j)
    choose c hc_comm hc_eq using hnot'
    let cprod : ℕ → M := fun m =>
      ((List.finRange n).drop m).foldr (fun j acc => c j * acc) 1
    have hc_comm_tail : ∀ m : ℕ, Commute a (cprod m) := by
      intro m
      dsimp [cprod]
      induction ((List.finRange n).drop m) with
      | nil => exact Commute.one_right a
      | cons j js ih => exact (hc_comm j).mul_right ih
    have hb_step : ∀ m : ℕ, m ≤ n →
        ((List.finRange n).drop m).toFinset.noncommProd b.val (fun i _ k _ _ => b.comm i k) *
          a * cprod m = a := by
      intro m hm
      have hdesc : ∀ d : ℕ, d ≤ n →
          ((List.finRange n).drop (n - d)).toFinset.noncommProd b.val
            (fun i _ k _ _ => b.comm i k) * a * cprod (n - d) = a := by
        intro d
        induction d with
        | zero =>
          intro _
          have hdrop : (List.finRange n).drop n = [] := List.drop_of_length_le (by simp)
          simp [cprod, hdrop]
        | succ d ih =>
          intro hd
          have hidx_lt : n - (d + 1) < n := by omega
          let j : Fin n := ⟨n - (d + 1), hidx_lt⟩
          have hdrop_cons : (List.finRange n).drop (n - (d + 1)) =
              j :: (List.finRange n).drop (n - d) := by
            have h := List.drop_eq_getElem_cons (l := List.finRange n) (i := n - (d + 1))
              (by simp [hidx_lt])
            simpa [j, show n - (d + 1) + 1 = n - d by omega] using h
          have hj_not_tail : j ∉ ((List.finRange n).drop (n - d)).toFinset := by
            intro hmem
            have hmemL := List.mem_toFinset.mp hmem
            rcases List.mem_iff_getElem.mp hmemL with ⟨t, ht, hEq⟩
            simp only [List.getElem_drop, List.getElem_finRange] at hEq
            have hval := congrArg Fin.val hEq
            dsimp [j] at hval
            omega
          have htail_prod :
              ((List.finRange n).drop (n - (d + 1))).toFinset.noncommProd b.val
                (fun i _ k _ _ => b.comm i k) =
              ((List.finRange n).drop (n - d)).toFinset.noncommProd b.val
                (fun i _ k _ _ => b.comm i k) * b.val j := by
            have hset : ((List.finRange n).drop (n - (d + 1))).toFinset =
                insert j ((List.finRange n).drop (n - d)).toFinset := by
              rw [hdrop_cons, List.toFinset_cons]
            rw [noncommProd_eq_of_eq hset b.val b.comm,
              Finset.noncommProd_insert_of_notMem _ _ _ _ hj_not_tail]
            exact (Finset.noncommProd_commute _ b.val _ (b.val j)
              (fun i _ => b.comm j i)).eq
          have hcprod_cons : cprod (n - (d + 1)) = c j * cprod (n - d) := by
            simp [cprod, hdrop_cons]
          have hbj_erase : b.val j *
              (Finset.univ.erase j).noncommProd b.val (pairwise_commute b.comm _) = a := by
            have hcomm_j : Commute (b.val j)
                ((Finset.univ.erase j).noncommProd b.val (pairwise_commute b.comm _)) :=
              Finset.noncommProd_commute (Finset.univ.erase j) b.val _ (b.val j)
                (fun i _ => b.comm j i)
            rw [hcomm_j.eq, noncommProd_erase_mul_self _ _ (Finset.mem_univ j) b.val b.comm,
              b.prod_eq]
          calc ((List.finRange n).drop (n - (d + 1))).toFinset.noncommProd b.val
                (pairwise_commute b.comm _) * a * cprod (n - (d + 1))
              = ((List.finRange n).drop (n - d)).toFinset.noncommProd b.val
                  (pairwise_commute b.comm _) * b.val j * (a * c j) * cprod (n - d) := by
                rw [htail_prod, hcprod_cons]
                simp only [mul_assoc]
            _ = ((List.finRange n).drop (n - d)).toFinset.noncommProd b.val
                  (pairwise_commute b.comm _) *
                  (b.val j * (Finset.univ.erase j).noncommProd b.val
                    (pairwise_commute b.comm _)) * cprod (n - d) := by
                rw [hc_eq j]
                simp only [mul_assoc]
            _ = ((List.finRange n).drop (n - d)).toFinset.noncommProd b.val
                  (pairwise_commute b.comm _) * a * cprod (n - d) := by
                rw [hbj_erase]
            _ = a := ih (Nat.le_of_succ_le hd)
      simpa [show n - (n - m) = m by omega] using hdesc (n - m) (Nat.sub_le n m)
    have h0 := hb_step 0 (Nat.zero_le n)
    have hfull : ((List.finRange n).drop 0).toFinset = Finset.univ := by
      ext i; simp
    have hfull_prod := Finset.noncommProd_congr hfull (fun _ _ => rfl)
      (pairwise_commute b.comm _)
    rw [hfull_prod, b.prod_eq] at h0
    exact ha ((Monoid.isRegular_iff a).mpr ⟨cprod 0, h0, (hc_comm_tail 0).symm⟩)
  · -- Claim 2: Minors preserve relevant coordinates.
    intro n m _ _ π b i hi
    have hrel_i : b.IsRelevant i := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    let c : MonoidalOp a m := (monoidalMinion a).minor π b
    have hc_erase : (Finset.univ.erase (π i)).noncommProd c.val (fun j _ k _ _ => c.comm j k) =
        (Finset.univ.filter fun k : Fin n => π k ≠ π i).noncommProd b.val
          (fun r _ s _ _ => b.comm r s) := by
      have hdisj : ((Finset.univ.erase (π i) : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
          (fun j => Finset.univ.filter fun k : Fin n => π k = j) := by
        intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        exact hne (hk1.symm.trans hk2)
      have hbi : (Finset.univ.erase (π i)).biUnion
          (fun j => Finset.univ.filter fun k : Fin n => π k = j) =
          Finset.univ.filter fun k : Fin n => π k ≠ π i := by
        ext k; simp [eq_comm]
      change (Finset.univ.erase (π i)).noncommProd
        (fun j => (Finset.univ.filter fun k : Fin n => π k = j).noncommProd b.val
          (pairwise_commute b.comm _)) _ = _
      rw [noncommProd_biUnion_eq _ _ b.val hdisj b.comm]
      exact Finset.noncommProd_congr hbi (fun _ _ => rfl) _
    change Monoid.IsAbelianStrictlyBelow a
      ((Finset.univ.erase (π i)).noncommProd c.val (fun j _ k _ _ => c.comm j k))
    rw [Monoid.isAbelianStrictlyBelow_iff]
    refine ⟨?_, ?_⟩
    · rw [Monoid.isAbelianBelow_iff]
      refine ⟨c.val (π i),
        (Finset.noncommProd_commute (Finset.univ.erase (π i)) c.val _ (c.val (π i))
          (fun j _ => c.comm (π i) j)).symm, ?_⟩
      rw [noncommProd_erase_mul_self _ _ (Finset.mem_univ (π i)) c.val c.comm, c.prod_eq]
    · intro hbelow
      rw [hc_erase] at hbelow
      apply ((Monoid.isAbelianStrictlyBelow_iff _ _).mp hrel_i).2
      let S₁ : Finset (Fin n) := Finset.univ.filter fun k => π k ≠ π i
      let S₂ : Finset (Fin n) := (Finset.univ.filter fun k => π k = π i).erase i
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        exact (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk2)).2
      have hunion : S₁ ∪ S₂ = Finset.univ.erase i := by
        ext k
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]; tauto
      have hcomm_a_S2 : Commute a (S₂.noncommProd b.val (pairwise_commute b.comm S₂)) := by
        have h1 : Commute (Finset.univ.noncommProd b.val (pairwise_commute b.comm Finset.univ))
            (S₂.noncommProd b.val (pairwise_commute b.comm S₂)) :=
          commute_noncommProd_of_pairwise Finset.univ S₂ b.val b.val _ _
            (fun r _ s _ => b.comm r s)
        rwa [b.prod_eq] at h1
      have hprod_erase : (Finset.univ.erase i).noncommProd b.val (pairwise_commute b.comm _) =
          S₁.noncommProd b.val (pairwise_commute b.comm _) *
            S₂.noncommProd b.val (pairwise_commute b.comm _) := by
        rw [noncommProd_eq_of_eq hunion.symm b.val b.comm,
          Finset.noncommProd_union_of_disjoint hdisj]
      rw [hprod_erase]
      exact Monoid.isAbelianBelow_mul_right_of_commute hbelow hcomm_a_S2

end PCSP

end Computability

end PaperLib
