module

public import PaperLib.Algebra.Lie.LieHyperalgebra.Defs
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.List.OfFn

/-!
# Binary Hyperbracket Trees, Formal Hyperterms, and Fundamental Relations

This module formalizes arbitrary parenthesized hyperbracket trees (`BracketTree`), formal scalar
sums of products (`HyperScalarPoly`), formal hyperbracket terms (`HyperTerm`), and the fundamental
Lie and parameterized permutation equivalence relations (`relL`, `relLStar`, `relPerm`,
`relPermStar`, `relA`, `relAStar`) on a `LieHyperalgebra`, together with their scalar-pushing,
ideal-absorption, and one-step compatibility calculi.

## Main declarations
- `BracketTree`, `BracketTree.arity_pos`, `BracketTree.eval`, `BracketTree.eval_nonempty`,
  `BracketTree.eval_mono`, `BracketTree.eval_hsmulRight_update`: binary bracket trees on `m ≥ 1`
  leaves, their set-valued evaluation on `LieHyperalgebra`, and leafwise scalar pushing.
- `BracketTree.evalLie`, `BracketTree.eval_lieAlg`, `BracketTree.evalLie_eq_zero_of_exists_zero`,
  `BracketTree.evalLie_mem_ideal_of_exists_mem`,
  `BracketTree.evalLie_eq_zero_of_two_mem_abelian_ideal`: evaluation of binary bracket trees in a
  classical Lie algebra and vanishing when two leaves lie in an abelian ideal.
- `HyperScalarPoly`, `HyperScalarPoly.Perm`, `HyperScalarPoly.permApply`,
  `HyperScalarPoly.Perm.invPerm`, `HyperScalarPoly.eval`, `HyperScalarPoly.permEval`,
  `HyperScalarPoly.one`, `HyperScalarPoly.mulLeft`, `HyperScalarPoly.Perm.liftMulLeft`: formal
  scalar sums of products with index permutations, inversion symmetry, unit, and left scalar
  multiplication.
- `HyperTerm`, `HyperTerm.Perm`, `HyperTerm.Perm.FixesOutside`, `HyperTerm.permApply`,
  `HyperTerm.Perm.invPerm`, `HyperTerm.eval`, `HyperTerm.ofElem`, `HyperTerm.bracketRight`,
  `HyperTerm.bracketLeft`, `HyperTerm.smulAt`: formal hyperterms with leaf/scalar permutations,
  inversion, restricted support (`FixesOutside`), and algebraic constructors.
- `LieHyperalgebra.relL`, `LieHyperalgebra.relLStar`, `LieHyperalgebra.relPerm`,
  `LieHyperalgebra.relPermStar`, `LieHyperalgebra.relA`, `LieHyperalgebra.relAStar`: fundamental
  Lie and parameterized permutation relations, equivalence closures, monotonicity, and one-step
  compatibility with hyperaddition, scalar action, hyperbracketing, scalar permutations, and
  binary bracket swaps.
-/

public section

namespace PaperLib

/-! ### Section 1: Formal Binary Bracket Trees (`BracketTree`) -/

/-- Formal binary bracket trees indexed by their positive leaf arity `m ≥ 1`. -/
inductive BracketTree : ℕ → Type
  | leaf : BracketTree 1
  | node {m₁ m₂ : ℕ} : BracketTree m₁ → BracketTree m₂ → BracketTree (m₁ + m₂)

namespace BracketTree

/-- Every formal binary bracket tree has strictly positive arity. -/
theorem arity_pos {m : ℕ} (t : BracketTree m) : 0 < m :=
  match t with
  | .leaf => Nat.zero_lt_one
  | .node t₁ _ => Nat.lt_of_lt_of_le t₁.arity_pos (Nat.le_add_right _ _)

/-- Set-valued evaluation of a binary bracket tree `t : BracketTree m` on a family of subsets
`g : Fin m → Set L` via `hbracketSet`. -/
@[expose]
def eval {L : Type*} [HyperBracket L] {m : ℕ} (t : BracketTree m) (g : Fin m → Set L) : Set L :=
  match t with
  | .leaf => g ⟨0, Nat.zero_lt_one⟩
  | .node t₁ t₂ =>
    hbracketSet (t₁.eval (fun i ↦ g (Fin.castAdd _ i)))
      (t₂.eval (fun j ↦ g (Fin.natAdd _ j)))

@[simp, grind =] theorem eval_leaf {L : Type*} [HyperBracket L] (g : Fin 1 → Set L) :
    (BracketTree.leaf : BracketTree 1).eval g = g 0 := rfl

@[simp, grind =] theorem eval_node {L : Type*} [HyperBracket L] {m₁ m₂ : ℕ}
    (t₁ : BracketTree m₁) (t₂ : BracketTree m₂) (g : Fin (m₁ + m₂) → Set L) :
    (BracketTree.node t₁ t₂).eval g =
      hbracketSet (t₁.eval (fun i ↦ g (Fin.castAdd m₂ i)))
        (t₂.eval (fun j ↦ g (Fin.natAdd m₁ j))) := rfl

@[congr] theorem eval_congr {L : Type*} [HyperBracket L] {m : ℕ} (t : BracketTree m)
    {g₁ g₂ : Fin m → Set L} (h : ∀ i, g₁ i = g₂ i) : t.eval g₁ = t.eval g₂ := by
  rw [funext h]

/-- Tree evaluation preserves nonemptiness of leaf subsets in any `LieHyperalgebra`. -/
theorem eval_nonempty (F : Type*) {L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L]
    [LieHyperalgebra F L]
    {m : ℕ} (t : BracketTree m) {g : Fin m → Set L} (hg : ∀ i, (g i).Nonempty) :
    (t.eval g).Nonempty := by
  induction t with
  | leaf => exact hg 0
  | node _ _ ih₁ ih₂ =>
    exact LieHyperalgebra.hbracketSet_nonempty F (ih₁ fun _ ↦ hg _) (ih₂ fun _ ↦ hg _)

/-- Tree evaluation is monotone under pointwise leaf subset inclusion. -/
theorem eval_mono {L : Type*} [HyperBracket L] {m : ℕ} (t : BracketTree m)
    {g₁ g₂ : Fin m → Set L} (hg : ∀ i, g₁ i ⊆ g₂ i) : t.eval g₁ ⊆ t.eval g₂ := by
  induction t with
  | leaf => exact hg 0
  | node _ _ ih₁ ih₂ => exact hbracketSet_mono (ih₁ fun _ ↦ hg _) (ih₂ fun _ ↦ hg _)

private lemma update_castAdd_left {α : Type*} {m₁ m₂ : ℕ} (g : Fin (m₁ + m₂) → α)
    (j₁ : Fin m₁) (v : α) :
    (fun i : Fin m₁ ↦ Function.update g (Fin.castAdd m₂ j₁) v (Fin.castAdd m₂ i)) =
      Function.update (fun i ↦ g (Fin.castAdd m₂ i)) j₁ v := by
  refine funext fun i ↦ ?_
  by_cases hi : i = j₁ <;> simp [hi, Fin.castAdd_inj]

private lemma update_natAdd_left {α : Type*} {m₁ m₂ : ℕ} (g : Fin (m₁ + m₂) → α)
    (j₁ : Fin m₁) (v : α) :
    (fun k : Fin m₂ ↦ Function.update g (Fin.castAdd m₂ j₁) v (Fin.natAdd m₁ k)) =
      fun k ↦ g (Fin.natAdd m₁ k) := by
  refine funext fun k ↦ Function.update_of_ne (fun h ↦ ?_) v g
  have hv := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega

private lemma update_castAdd_right {α : Type*} {m₁ m₂ : ℕ} (g : Fin (m₁ + m₂) → α)
    (j₂ : Fin m₂) (v : α) :
    (fun i : Fin m₁ ↦ Function.update g (Fin.natAdd m₁ j₂) v (Fin.castAdd m₂ i)) =
      fun i ↦ g (Fin.castAdd m₂ i) := by
  refine funext fun i ↦ Function.update_of_ne (fun h ↦ ?_) v g
  have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

private lemma update_natAdd_right {α : Type*} {m₁ m₂ : ℕ} (g : Fin (m₁ + m₂) → α)
    (j₂ : Fin m₂) (v : α) :
    (fun k : Fin m₂ ↦ Function.update g (Fin.natAdd m₁ j₂) v (Fin.natAdd m₁ k)) =
      Function.update (fun k ↦ g (Fin.natAdd m₁ k)) j₂ v := by
  refine funext fun k ↦ ?_
  by_cases hk : k = j₂ <;> simp [hk, Fin.natAdd_inj]

/-- Scalar pushing into any leaf of a binary bracket tree: scaling a single leaf set `g j` by
`c : F` pulls out globally as `hsmulRight c (t.eval g)` without nonemptiness assumptions. -/
theorem eval_hsmulRight_update {F L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L]
    [LieHyperalgebra F L]
    {m : ℕ} (t : BracketTree m) (j : Fin m) (c : F) (g : Fin m → Set L) :
    t.eval (Function.update g j (hsmulRight c (g j))) = hsmulRight c (t.eval g) := by
  induction t with
  | leaf => have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp
  | @node m₁ m₂ t₁ t₂ ih₁ ih₂ =>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · rw [eval_node, update_castAdd_left, update_natAdd_left, ih₁ j₁,
        LieHyperalgebra.hbracketSet_hsmulRight_left, eval_node]
    · rw [eval_node, update_castAdd_right, update_natAdd_right, ih₂ j₂,
        LieHyperalgebra.hbracketSet_hsmulRight_right, eval_node]

/-- Evaluation of a binary bracket tree `t : BracketTree m` in any bracketed carrier `Q`
(in particular any classical Lie algebra). -/
@[expose] def evalLie {Q : Type*} [Bracket Q Q] {m : ℕ} (t : BracketTree m) (v : Fin m → Q) : Q :=
  match t with
  | .leaf => v ⟨0, Nat.zero_lt_one⟩
  | .node t₁ t₂ =>
    ⁅t₁.evalLie (fun i ↦ v (Fin.castAdd _ i)), t₂.evalLie (fun j ↦ v (Fin.natAdd _ j))⁆

@[simp, grind =] theorem evalLie_leaf {Q : Type*} [Bracket Q Q] (v : Fin 1 → Q) :
    (BracketTree.leaf : BracketTree 1).evalLie v = v 0 := rfl

@[simp, grind =] theorem evalLie_node {Q : Type*} [Bracket Q Q] {m₁ m₂ : ℕ}
    (t₁ : BracketTree m₁) (t₂ : BracketTree m₂) (v : Fin (m₁ + m₂) → Q) :
    (BracketTree.node t₁ t₂).evalLie v =
      ⁅t₁.evalLie (fun i ↦ v (Fin.castAdd m₂ i)),
        t₂.evalLie (fun j ↦ v (Fin.natAdd m₁ j))⁆ := rfl

@[congr] theorem evalLie_congr {Q : Type*} [Bracket Q Q] {m : ℕ} (t : BracketTree m)
    {v₁ v₂ : Fin m → Q} (h : ∀ i, v₁ i = v₂ i) : t.evalLie v₁ = t.evalLie v₂ := by
  rw [funext h]

/-- Any map `φ : L → Q` respecting the hyperbracket (`z ∈ [x, y] → φ z = ⁅φ x, φ y⁆`) sends
every element of `t.eval g` to `t.evalLie v` whenever `φ` is constant with value `v i` on `g i`. -/
theorem eval_lieAlg {L Q : Type*} [HyperBracket L] [Bracket Q Q] (φ : L → Q)
    (hφ : ∀ x y z : L, z ∈ HyperBracket.hbracket x y → φ z = ⁅φ x, φ y⁆) {m : ℕ}
    (t : BracketTree m) {g : Fin m → Set L} {v : Fin m → Q}
    (hgv : ∀ i : Fin m, ∀ x ∈ g i, φ x = v i) : ∀ w ∈ t.eval g, φ w = t.evalLie v := by
  induction t with
  | leaf => exact fun w hw ↦ hgv 0 w hw
  | @node m₁ m₂ t₁ t₂ ih₁ ih₂ =>
    intro w hw; rw [eval_node, mem_hbracketSet_iff] at hw
    rcases hw with ⟨x, hx, y, hy, hwxy⟩
    rw [evalLie_node, hφ x y w hwxy, ih₁ (fun i z hz ↦ hgv _ z hz) x hx,
      ih₂ (fun j z hz ↦ hgv _ z hz) y hy]

/-- If at least one leaf of `v` is `0` in a `LieRing`, then `t.evalLie v = 0`. -/
theorem evalLie_eq_zero_of_exists_zero {Q : Type*} [LieRing Q] {m : ℕ} (t : BracketTree m)
    {v : Fin m → Q} (h : ∃ j : Fin m, v j = 0) : t.evalLie v = 0 := by
  induction t with
  | leaf => rcases h with ⟨j, hj⟩; simpa [Subsingleton.elim j 0] using hj
  | @node m₁ m₂ t₁ t₂ ih₁ ih₂ =>
    rcases h with ⟨j, hj⟩
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j hj
    · intro hj₁; rw [evalLie_node, ih₁ ⟨j₁, hj₁⟩, zero_lie]
    · intro hj₂; rw [evalLie_node, ih₂ ⟨j₂, hj₂⟩, lie_zero]

/-- If at least one leaf of `v` belongs to a Lie ideal `I`, then `t.evalLie v ∈ I`. -/
theorem evalLie_mem_ideal_of_exists_mem {K Q : Type*} [CommRing K] [LieRing Q] [LieAlgebra K Q]
    {m : ℕ} (t : BracketTree m) (I : LieIdeal K Q) {v : Fin m → Q}
    (h : ∃ j : Fin m, v j ∈ I) : t.evalLie v ∈ I := by
  induction t with
  | leaf => rcases h with ⟨j, hj⟩; simpa [Subsingleton.elim j 0] using hj
  | @node m₁ m₂ t₁ t₂ ih₁ ih₂ =>
    rcases h with ⟨j, hj⟩
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j hj
    · intro hj₁; exact lie_mem_left K Q I _ _ (ih₁ ⟨j₁, hj₁⟩)
    · intro hj₂; exact I.lie_mem (ih₂ ⟨j₂, hj₂⟩)

/-- If two distinct leaves of `v` lie in an abelian Lie ideal `I`, then `t.evalLie v = 0`. -/
theorem evalLie_eq_zero_of_two_mem_abelian_ideal {K Q : Type*} [CommRing K] [LieRing Q]
    [LieAlgebra K Q] {m : ℕ} (t : BracketTree m) (I : LieIdeal K Q)
    (hAb : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0) {v : Fin m → Q} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (h₁ : v j₁ ∈ I) (h₂ : v j₂ ∈ I) : t.evalLie v = 0 := by
  induction t with
  | leaf => exact absurd (Subsingleton.elim j₁ j₂) hne
  | @node m₁ m₂ t₁ t₂ ih₁ ih₂ =>
    refine Fin.addCases (fun a₁ ↦ ?_) (fun b₁ ↦ ?_) j₁ hne h₁
    · intro hne' ha₁
      refine Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) j₂ hne' h₂
      · intro hne'' ha₂
        rw [evalLie_node, ih₁ (fun h ↦ hne'' (congrArg _ h)) ha₁ ha₂, zero_lie]
      · intro _ hb₂
        exact hAb _ (t₁.evalLie_mem_ideal_of_exists_mem I ⟨a₁, ha₁⟩) _
          (t₂.evalLie_mem_ideal_of_exists_mem I ⟨b₂, hb₂⟩)
    · intro hne' hb₁
      refine Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) j₂ hne' h₂
      · intro _ ha₂
        exact hAb _ (t₁.evalLie_mem_ideal_of_exists_mem I ⟨a₂, ha₂⟩) _
          (t₂.evalLie_mem_ideal_of_exists_mem I ⟨b₁, hb₁⟩)
      · intro hne'' hb₂
        rw [evalLie_node, ih₂ (fun h ↦ hne'' (congrArg _ h)) hb₁ hb₂, lie_zero]

end BracketTree

/-! ### Section 2: Formal Scalar Sums of Products (`HyperScalarPoly`) -/

/-- Formal nonempty finite sum of nonempty finite products of scalars in `F`, representing
`∑_{k=0}^{numTerms} ∏_{r=0}^{len k} factor k r` with strictly positive outer and inner lengths
built into the index types `Fin (numTerms + 1)` and `Fin (len k + 1)`. -/
structure HyperScalarPoly (F : Type*) where
  /-- One less than the number of additive summands (`numTerms + 1 ≥ 1`). -/
  numTerms : ℕ
  /-- One less than the number of multiplicative factors in each summand `k`. -/
  len : Fin (numTerms + 1) → ℕ
  /-- Scalar entries `factor k r` in summand `k`, factor position `r`. -/
  factor : ∀ k : Fin (numTerms + 1), Fin (len k + 1) → F

namespace HyperScalarPoly

/-- A permutation of a `HyperScalarPoly F`, consisting of an outer permutation `sumPerm` of the
summands and an inner permutation `prodPerm k` of the factors within each summand `k`. -/
structure Perm {F : Type*} (P : HyperScalarPoly F) where
  /-- Permutation of the additive summands `Fin (P.numTerms + 1)`. -/
  sumPerm : Equiv.Perm (Fin (P.numTerms + 1))
  /-- Permutation of the multiplicative factors within summand `k`. -/
  prodPerm : ∀ k : Fin (P.numTerms + 1), Equiv.Perm (Fin (P.len k + 1))

/-- The identity permutation on `P : HyperScalarPoly F`. -/
@[expose] def Perm.refl {F : Type*} (P : HyperScalarPoly F) : P.Perm where
  sumPerm := 1
  prodPerm _ := 1

/-- Reindex a formal scalar sum-of-products `P` by a permutation `π : P.Perm`, placing summand
`π.sumPerm i` (with its factors reindexed by `π.prodPerm (π.sumPerm i)`) in position `i`. -/
@[expose] def permApply {F : Type*} (P : HyperScalarPoly F) (π : P.Perm) : HyperScalarPoly F where
  numTerms := P.numTerms
  len i := P.len (π.sumPerm i)
  factor i r := P.factor (π.sumPerm i) (π.prodPerm (π.sumPerm i) r)

@[simp] theorem permApply_numTerms {F : Type*} (P : HyperScalarPoly F) (π : P.Perm) :
    (P.permApply π).numTerms = P.numTerms := rfl

@[simp] theorem permApply_len {F : Type*} (P : HyperScalarPoly F) (π : P.Perm)
    (i : Fin (P.numTerms + 1)) : (P.permApply π).len i = P.len (π.sumPerm i) := rfl

@[simp] theorem permApply_factor {F : Type*} (P : HyperScalarPoly F) (π : P.Perm)
    (i : Fin (P.numTerms + 1)) (r : Fin (P.len (π.sumPerm i) + 1)) :
    (P.permApply π).factor i r = P.factor (π.sumPerm i) (π.prodPerm (π.sumPerm i) r) := rfl

@[simp, grind =] theorem permApply_refl {F : Type*} (P : HyperScalarPoly F) :
    P.permApply (Perm.refl P) = P := rfl

/-- The inverse permutation `π.invPerm : (P.permApply π).Perm` recovering `P` from
`P.permApply π`. -/
def Perm.invPerm {F : Type*} {P : HyperScalarPoly F} (π : P.Perm) : (P.permApply π).Perm where
  sumPerm := π.sumPerm.symm
  prodPerm i := (π.prodPerm (π.sumPerm i)).symm

private lemma mk_eq_of_len {F : Type*} {n : ℕ} {l₁ l₂ : Fin (n + 1) → ℕ}
    {f₁ : ∀ k, Fin (l₁ k + 1) → F} {f₂ : ∀ k, Fin (l₂ k + 1) → F} (hl : l₁ = l₂)
    (hf : ∀ k r, f₁ k r = f₂ k (Fin.cast (congrArg (· + 1) (congrFun hl k)) r)) :
    (⟨n, l₁, f₁⟩ : HyperScalarPoly F) = ⟨n, l₂, f₂⟩ := by
  subst hl; congr 1; funext k r; exact hf k r

private lemma factor_cast_eq {F : Type*} {n : ℕ} (l : Fin (n + 1) → ℕ)
    (f : ∀ k, Fin (l k + 1) → F) {k k' : Fin (n + 1)} (hk : k' = k) (r : Fin (l k' + 1)) :
    f k' r = f k (Fin.cast (congrArg (· + 1) (congrArg l hk)) r) := by
  subst hk; rfl

/-- Applying `π.invPerm` to `P.permApply π` restores `P` exactly. -/
theorem permApply_invPerm {F : Type*} {P : HyperScalarPoly F} (π : P.Perm) :
    (P.permApply π).permApply π.invPerm = P := by
  rcases P with ⟨n, l, f⟩
  dsimp only [permApply, Perm.invPerm]
  refine mk_eq_of_len (funext fun k ↦ congrArg l (Equiv.apply_symm_apply _ k)) fun k r ↦ ?_
  rw [Equiv.apply_symm_apply (π.prodPerm _)]
  exact factor_cast_eq l f (Equiv.apply_symm_apply π.sumPerm k) r

private lemma permApply_cast {F : Type*} {P Q : HyperScalarPoly F} (h : P = Q)
    (π : P.Perm) : Q.permApply (h ▸ π) = P.permApply π := by
  subst h; rfl

/-- Set-valued evaluation of `P : HyperScalarPoly F` in a `GeneralHyperfield F`. -/
@[expose] def eval {F : Type*} [Zero F] [One F] [GeneralHyperfield F]
    (P : HyperScalarPoly F) : Set F :=
  haddListSet (List.ofFn (fun k ↦ hmulList (List.ofFn (P.factor k))))

lemma eval_def {F : Type*} [Zero F] [One F] [GeneralHyperfield F] (P : HyperScalarPoly F) :
    P.eval = haddListSet (List.ofFn (fun k ↦ hmulList (List.ofFn (P.factor k)))) := rfl

/-- Evaluation of any `HyperScalarPoly F` is nonempty in a `GeneralHyperfield F`. -/
theorem eval_nonempty {F : Type*} [Zero F] [One F] [GeneralHyperfield F] (P : HyperScalarPoly F) :
    P.eval.Nonempty := by
  refine haddListSet_nonempty fun A hA ↦ ?_
  rw [List.mem_ofFn] at hA; rcases hA with ⟨k, rfl⟩; exact GeneralHyperring.hmulList_nonempty _

/-- Set-valued evaluation of the `π`-permuted polynomial `P.permApply π`. -/
@[expose]
def permEval {F : Type*} [Zero F] [One F] [GeneralHyperfield F] (P : HyperScalarPoly F)
    (π : P.Perm) : Set F :=
  (P.permApply π).eval

lemma permEval_def {F : Type*} [Zero F] [One F] [GeneralHyperfield F] (P : HyperScalarPoly F)
    (π : P.Perm) :
    P.permEval π = (P.permApply π).eval := rfl

@[simp, grind =] theorem permEval_refl {F : Type*} [Zero F] [One F] [GeneralHyperfield F]
    (P : HyperScalarPoly F) :
    P.permEval (Perm.refl P) = P.eval := rfl

/-- Inversion symmetry for permuted scalar evaluation. -/
theorem permEval_invPerm {F : Type*} [Zero F] [One F] [GeneralHyperfield F] {P : HyperScalarPoly F}
    (π : P.Perm) :
    (P.permApply π).permEval π.invPerm = P.eval := by
  rw [permEval_def, permApply_invPerm]

/-- The unit scalar polynomial `1` with one summand of length one equal to `1 : F`. -/
@[expose] def one (F : Type*) [One F] : HyperScalarPoly F where
  numTerms := 0
  len _ := 0
  factor _ _ := 1

@[simp, grind =] theorem permApply_one {F : Type*} [One F]
    (π : (HyperScalarPoly.one F).Perm) :
    (HyperScalarPoly.one F).permApply π = HyperScalarPoly.one F := rfl

@[simp, grind =] theorem eval_one {F : Type*} [Zero F] [One F] [GeneralHyperfield F] :
    (HyperScalarPoly.one F).eval = ({1} : Set F) := by
  rw [eval_def]
  change haddListSet (List.ofFn fun _ : Fin 1 ↦ hmulList (List.ofFn fun _ : Fin 1 ↦ (1 : F))) =
    {1}
  simp

@[simp, grind =] theorem permEval_one {F : Type*} [Zero F] [One F] [GeneralHyperfield F]
    (π : (HyperScalarPoly.one F).Perm) : (HyperScalarPoly.one F).permEval π = ({1} : Set F) := by
  rw [permEval_def, permApply_one, eval_one]

/-- Left scalar multiplication of a formal scalar polynomial `P` by `c : F`, prepending `c` as
the leading factor of every summand `k`. -/
def mulLeft {F : Type*} (c : F) (P : HyperScalarPoly F) : HyperScalarPoly F where
  numTerms := P.numTerms
  len k := P.len k + 1
  factor k := Fin.cons (α := fun _ ↦ F) c (P.factor k)

/-- Lifting a permutation `π : P.Perm` to `(P.mulLeft c).Perm` by fixing the prepended leading
factor `c` at position `0` in each summand. -/
def Perm.liftMulLeft {F : Type*} {P : HyperScalarPoly F} (π : P.Perm) {c : F} :
    (P.mulLeft c).Perm where
  sumPerm := π.sumPerm
  prodPerm (k : Fin (P.numTerms + 1)) :=
    let consPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun r ↦ (σ r).succ)
        invFun := Fin.cases 0 (fun r ↦ (σ.symm r).succ)
        left_inv := Fin.cases rfl (fun r ↦ by
          change Fin.cases 0 _ (Fin.cases 0 _ r.succ) = r.succ
          rw [Fin.cases_succ, Fin.cases_succ]; simp)
        right_inv := Fin.cases rfl (fun r ↦ by
          change Fin.cases 0 _ (Fin.cases 0 _ r.succ) = r.succ
          rw [Fin.cases_succ, Fin.cases_succ]; simp) }
    consPerm (π.prodPerm k)

/-- Permuting `P.mulLeft c` by `π.liftMulLeft` equals `(P.permApply π).mulLeft c`. -/
theorem permApply_liftMulLeft {F : Type*} {P : HyperScalarPoly F} (π : P.Perm) (c : F) :
    (P.mulLeft c).permApply π.liftMulLeft = (P.permApply π).mulLeft c := by
  dsimp only [permApply, mulLeft, Perm.liftMulLeft]
  refine mk_eq_of_len rfl fun i r ↦ Fin.cases rfl (fun s ↦ ?_) r
  change Fin.cons (α := fun _ ↦ F) c (P.factor (π.sumPerm i))
      (Fin.cases (0 : Fin (P.len (π.sumPerm i) + 1 + 1))
        (fun r ↦ ((π.prodPerm (π.sumPerm i)) r).succ) s.succ) =
    Fin.cons (α := fun _ ↦ F) c
      (fun t ↦ P.factor (π.sumPerm i) ((π.prodPerm (π.sumPerm i)) t)) (Fin.cast rfl s.succ)
  rw [Fin.cases_succ, Fin.cons_succ, Fin.cast_refl, id_eq, Fin.cons_succ]

/-- Left scalar multiplication distributes cleanly over `HyperScalarPoly.eval`. -/
@[simp, grind =] theorem eval_mulLeft {F : Type*} [Zero F] [One F] [GeneralHyperfield F] (c : F)
    (P : HyperScalarPoly F) : (P.mulLeft c).eval = hmulLeft c P.eval := by
  rw [eval_def, eval_def]
  have hlist :
      (List.ofFn fun k ↦ hmulList (List.ofFn ((P.mulLeft c).factor k))) =
        (List.ofFn fun k ↦ hmulList (List.ofFn (P.factor k))).map (hmulLeft c) := by
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun k ↦ ?_)
    change hmulList (List.ofFn (Fin.cons (α := fun _ ↦ F) c (P.factor k))) =
      hmulLeft c (hmulList (List.ofFn (P.factor k)))
    rw [List.ofFn_cons, GeneralHyperfield.hmulList_cons]
  rw [hlist, ← GeneralHyperfield.hmulLeft_haddListSet_of_ne_nil c
    (mt List.ofFn_eq_nil_iff.mp (Nat.succ_ne_zero _))]

/-- Permuted evaluation commutes with left scalar multiplication `mulLeft`. -/
@[simp, grind =] theorem permEval_liftMulLeft {F : Type*} [Zero F] [One F] [GeneralHyperfield F]
    {P : HyperScalarPoly F} (π : P.Perm) (c : F) :
    (P.mulLeft c).permEval π.liftMulLeft = hmulLeft c (P.permEval π) := by
  rw [permEval_def, permApply_liftMulLeft, eval_mulLeft, permEval_def]

end HyperScalarPoly

/-! ### Section 3: Formal Hyperbracket Terms (`HyperTerm`) -/

/-- A formal hyperbracket term in `(F, L)`: a binary bracket tree `tree : BracketTree arity` whose
`arity` leaves are decorated by scalar polynomials `scalar j : HyperScalarPoly F` and vectors
`vec j : L`. -/
structure HyperTerm (F L : Type*) where
  /-- Number of leaves of the underlying binary bracket tree (`0 < arity`). -/
  arity : ℕ
  /-- Underlying binary bracket tree on `arity` leaves. -/
  tree : BracketTree arity
  /-- Formal scalar sum-of-products coefficient attached to each leaf `j`. -/
  scalar : Fin arity → HyperScalarPoly F
  /-- Ambient vector attached to each leaf `j`. -/
  vec : Fin arity → L

namespace HyperTerm

/-- Every formal hyperterm has strictly positive arity. -/
theorem arity_pos {F L : Type*} (T : HyperTerm F L) : 0 < T.arity := T.tree.arity_pos

/-- A permutation of a formal hyperterm `T`, consisting of a leaf permutation `leafPerm` and a
scalar-polynomial permutation `scalarPerm j` at each leaf `j`. -/
structure Perm {F L : Type*} (T : HyperTerm F L) where
  /-- Permutation of the leaf indices `Fin T.arity`. -/
  leafPerm : Equiv.Perm (Fin T.arity)
  /-- Permutation of the formal scalar polynomial at each leaf `j`. -/
  scalarPerm : ∀ j : Fin T.arity, (T.scalar j).Perm

/-- Identity permutation on `T : HyperTerm F L`. -/
@[expose] def Perm.refl {F L : Type*} (T : HyperTerm F L) : T.Perm where
  leafPerm := 1
  scalarPerm j := HyperScalarPoly.Perm.refl (T.scalar j)

/-- Predicate asserting that `π.leafPerm` fixes every leaf index `j` whose vector `T.vec j` does
not satisfy `P`. -/
@[expose]
def Perm.FixesOutside {F L : Type*} (P : L → Prop) {T : HyperTerm F L} (π : T.Perm) : Prop :=
  ∀ j : Fin T.arity, ¬ P (T.vec j) → π.leafPerm j = j

lemma Perm.fixesOutside_def {F L : Type*} (P : L → Prop) {T : HyperTerm F L} (π : T.Perm) :
    π.FixesOutside P = ∀ j : Fin T.arity, ¬ P (T.vec j) → π.leafPerm j = j := rfl

@[grind =] lemma Perm.fixesOutside_iff {F L : Type*} (P : L → Prop) {T : HyperTerm F L}
    (π : T.Perm) : π.FixesOutside P ↔ ∀ j : Fin T.arity, ¬ P (T.vec j) → π.leafPerm j = j :=
  Iff.rfl

/-- The identity permutation satisfies `FixesOutside P` for every predicate `P`. -/
theorem Perm.fixesOutside_refl {F L : Type*} (P : L → Prop) (T : HyperTerm F L) :
    (Perm.refl T).FixesOutside P := fun _ _ ↦ rfl

/-- `FixesOutside` is monotone in the support predicate `P`. -/
theorem Perm.fixesOutside_mono {F L : Type*} {P₁ P₂ : L → Prop} (hP : ∀ x, P₁ x → P₂ x)
    {T : HyperTerm F L} {π : T.Perm} (h : π.FixesOutside P₁) : π.FixesOutside P₂ :=
  fun j hj ↦ h j fun hp ↦ hj (hP _ hp)

/-- Reindex a formal hyperterm `T` by a permutation `π : T.Perm`. -/
@[expose] def permApply {F L : Type*} (T : HyperTerm F L) (π : T.Perm) : HyperTerm F L where
  arity := T.arity
  tree := T.tree
  scalar j := (T.scalar (π.leafPerm j)).permApply (π.scalarPerm (π.leafPerm j))
  vec j := T.vec (π.leafPerm j)

@[simp, grind =] theorem permApply_refl {F L : Type*} (T : HyperTerm F L) :
    T.permApply (Perm.refl T) = T := by
  cases T; rfl

/-- Inverse permutation `π.invPerm : (T.permApply π).Perm`. -/
def Perm.invPerm {F L : Type*} {T : HyperTerm F L} (π : T.Perm) : (T.permApply π).Perm where
  leafPerm := π.leafPerm.symm
  scalarPerm j := (π.scalarPerm (π.leafPerm j)).invPerm

/-- Applying `π.invPerm` to `T.permApply π` restores `T` exactly. -/
theorem permApply_invPerm {F L : Type*} {T : HyperTerm F L} (π : T.Perm) :
    (T.permApply π).permApply π.invPerm = T := by
  rcases T with ⟨arity, tree, scalar, vec⟩
  dsimp only [permApply, Perm.invPerm]
  congr 1
  · funext j; rw [HyperScalarPoly.permApply_invPerm]
    exact congrArg scalar (Equiv.apply_symm_apply _ j)
  · funext j; exact congrArg vec (Equiv.apply_symm_apply _ j)

/-- Inversion preserves the restricted-support property `FixesOutside P`. -/
theorem Perm.fixesOutside_invPerm {F L : Type*} {P : L → Prop} {T : HyperTerm F L} {π : T.Perm}
    (h : π.FixesOutside P) : π.invPerm.FixesOutside P := fun j hj ↦
  (Equiv.symm_apply_eq π.leafPerm).mpr (π.leafPerm.injective (h (π.leafPerm j) hj)).symm

/-- Set-valued evaluation of a formal hyperterm `T : HyperTerm F L` in a `LieHyperalgebra`. -/
@[expose]
def eval {F L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L] [LieHyperalgebra F L]
    (T : HyperTerm F L) : Set L :=
  T.tree.eval (fun j ↦ hsmulLeft (T.scalar j).eval (T.vec j))

lemma eval_def {F L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L] [LieHyperalgebra F L]
    (T : HyperTerm F L) :
    T.eval = T.tree.eval (fun j ↦ hsmulLeft (T.scalar j).eval (T.vec j)) := rfl

/-- Evaluation of any formal hyperterm is nonempty in a `LieHyperalgebra`. -/
theorem eval_nonempty {F L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L]
    [LieHyperalgebra F L]
    (T : HyperTerm F L) : T.eval.Nonempty :=
  T.tree.eval_nonempty F fun j ↦
    HyperModule.hsmulLeft_nonempty (T.scalar j).eval_nonempty (T.vec j)

/-- Singleton formal hyperterm representing an element `x : L` as `1 · x` on a single leaf. -/
@[expose] def ofElem (F : Type*) {L : Type*} [One F] (x : L) : HyperTerm F L where
  arity := 1
  tree := .leaf
  scalar _ := HyperScalarPoly.one F
  vec _ := x

@[simp, grind =] theorem permApply_ofElem {F L : Type*} [One F] (x : L)
    (π : (ofElem F x).Perm) : (ofElem F x).permApply π = ofElem F x := rfl

@[simp, grind =] theorem eval_ofElem {F L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L]
    [LieHyperalgebra F L]
    (x : L) : (ofElem F x).eval = {x} := by
  rw [eval_def]
  change (BracketTree.leaf : BracketTree 1).eval
    (fun _ ↦ hsmulLeft (HyperScalarPoly.one F).eval x) = {x}
  simp

/-- Right-bracketing constructor attaching `1 · a` on the right of a formal hyperterm `T`. -/
def bracketRight {F L : Type*} [One F] (T : HyperTerm F L) (a : L) : HyperTerm F L where
  arity := T.arity + 1
  tree := .node T.tree .leaf
  scalar := Fin.append T.scalar (fun _ ↦ HyperScalarPoly.one F)
  vec := Fin.append T.vec (fun _ ↦ a)

/-- Lift a permutation `π : T.Perm` to `(T.bracketRight a).Perm`, fixing the appended leaf `a`. -/
def Perm.liftBracketRight {F L : Type*} [One F] {T : HyperTerm F L} (π : T.Perm) (a : L) :
    (T.bracketRight a).Perm where
  leafPerm :=
    let appendRight {m n : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + n)) :=
      { toFun := Fin.addCases (fun i ↦ Fin.castAdd n (σ i)) (fun j ↦ Fin.natAdd m j)
        invFun := Fin.addCases (fun i ↦ Fin.castAdd n (σ.symm i)) (fun j ↦ Fin.natAdd m j)
        left_inv := Fin.addCases
          (fun i ↦ by
            change Fin.addCases _ _ (Fin.addCases _ _ (Fin.castAdd n i)) = Fin.castAdd n i
            rw [Fin.addCases_left, Fin.addCases_left]; simp)
          (fun j ↦ by
            change Fin.addCases _ _ (Fin.addCases _ _ (Fin.natAdd m j)) = Fin.natAdd m j
            rw [Fin.addCases_right, Fin.addCases_right])
        right_inv := Fin.addCases
          (fun i ↦ by
            change Fin.addCases _ _ (Fin.addCases _ _ (Fin.castAdd n i)) = Fin.castAdd n i
            rw [Fin.addCases_left, Fin.addCases_left]; simp)
          (fun j ↦ by
            change Fin.addCases _ _ (Fin.addCases _ _ (Fin.natAdd m j)) = Fin.natAdd m j
            rw [Fin.addCases_right, Fin.addCases_right]) }
    appendRight π.leafPerm
  scalarPerm := Fin.addCases
    (motive := fun j ↦ ((Fin.append T.scalar (fun _ ↦ HyperScalarPoly.one F)) j).Perm)
    (fun i ↦ (Fin.append_left T.scalar (fun _ ↦ HyperScalarPoly.one F) i).symm ▸ π.scalarPerm i)
    (fun j ↦ (Fin.append_right T.scalar (fun _ ↦ HyperScalarPoly.one F) j).symm ▸
      HyperScalarPoly.Perm.refl (HyperScalarPoly.one F))

private lemma leafPerm_liftBracketRight_left {F L : Type*} [One F] {T : HyperTerm F L}
    (π : T.Perm) (a : L) (i : Fin T.arity) :
    (π.liftBracketRight a).leafPerm (Fin.castAdd 1 i) = Fin.castAdd 1 (π.leafPerm i) := by
  dsimp only [Perm.liftBracketRight]
  change Fin.addCases (motive := fun _ ↦ Fin (T.arity + 1))
      (fun i ↦ Fin.castAdd 1 (π.leafPerm i)) (fun j ↦ Fin.natAdd T.arity j) (Fin.castAdd 1 i) = _
  rw [Fin.addCases_left]

private lemma leafPerm_liftBracketRight_right {F L : Type*} [One F] {T : HyperTerm F L}
    (π : T.Perm) (a : L) (j : Fin 1) :
    (π.liftBracketRight a).leafPerm (Fin.natAdd T.arity j) = Fin.natAdd T.arity j := by
  dsimp only [Perm.liftBracketRight]
  change Fin.addCases (motive := fun _ ↦ Fin (T.arity + 1))
      (fun i ↦ Fin.castAdd 1 (π.leafPerm i)) (fun j ↦ Fin.natAdd T.arity j)
      (Fin.natAdd T.arity j) = _
  rw [Fin.addCases_right]

/-- `liftBracketRight` preserves `FixesOutside P` regardless of whether `P a` holds. -/
theorem Perm.fixesOutside_liftBracketRight {F L : Type*} [One F] {P : L → Prop}
    {T : HyperTerm F L} {π : T.Perm} (h : π.FixesOutside P) (a : L) :
    (π.liftBracketRight a).FixesOutside P := by
  refine Fin.addCases (fun i hi ↦ ?_) (fun j _ ↦ leafPerm_liftBracketRight_right π a j)
  change ¬ P (Fin.append T.vec (fun _ ↦ a) (Fin.castAdd 1 i)) at hi
  rw [Fin.append_left] at hi; rw [leafPerm_liftBracketRight_left, h i hi]

/-- Permuting `T.bracketRight a` with `π.liftBracketRight a` yields
`(T.permApply π).bracketRight a`. -/
theorem permApply_liftBracketRight {F L : Type*} [One F] {T : HyperTerm F L} (π : T.Perm)
    (a : L) :
    (T.bracketRight a).permApply (π.liftBracketRight a) = (T.permApply π).bracketRight a := by
  dsimp only [permApply]
  refine congrArg₂ (HyperTerm.mk (T.arity + 1) (.node T.tree .leaf)) ?_ ?_
  · refine funext (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_))
    · rw [leafPerm_liftBracketRight_left]; dsimp only [bracketRight, Perm.liftBracketRight]
      rw [Fin.addCases_left, HyperScalarPoly.permApply_cast, Fin.append_left]
    · rw [leafPerm_liftBracketRight_right]; dsimp only [bracketRight, Perm.liftBracketRight]
      rw [Fin.addCases_right, HyperScalarPoly.permApply_cast, Fin.append_right]; rfl
  · refine funext (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_))
    · rw [leafPerm_liftBracketRight_left]; dsimp only [bracketRight]
      rw [Fin.append_left, Fin.append_left]
    · rw [leafPerm_liftBracketRight_right]; dsimp only [bracketRight]
      rw [Fin.append_right, Fin.append_right]

@[simp, grind =] theorem eval_bracketRight {F L : Type*} [Zero F] [One F] [GeneralHyperfield F]
    [Zero L] [LieHyperalgebra F L] (T : HyperTerm F L) (a : L) :
    (T.bracketRight a).eval = hbracketLeft T.eval a := by
  rw [eval_def, eval_def]
  change (BracketTree.node T.tree .leaf).eval
      (fun j ↦ hsmulLeft ((Fin.append T.scalar (fun _ ↦ HyperScalarPoly.one F)) j).eval
        ((Fin.append T.vec (fun _ ↦ a)) j)) =
    hbracketLeft (T.tree.eval (fun i ↦ hsmulLeft (T.scalar i).eval (T.vec i))) a
  rw [BracketTree.eval_node]
  simp only [Fin.append_left, BracketTree.eval_leaf, Fin.append_right, HyperScalarPoly.eval_one,
    hsmulLeft_singleton, HyperVectorSpace.one_hsmul, hbracketSet_singleton_right]

/-- Left-bracketing constructor attaching `1 · a` on the left of a formal hyperterm `T`. -/
def bracketLeft {F L : Type*} [One F] (a : L) (T : HyperTerm F L) : HyperTerm F L where
  arity := 1 + T.arity
  tree := .node .leaf T.tree
  scalar := Fin.append (fun _ ↦ HyperScalarPoly.one F) T.scalar
  vec := Fin.append (fun _ ↦ a) T.vec

/-- Lift a permutation `π : T.Perm` to `(bracketLeft a T).Perm`, fixing the prepended leaf `a`. -/
def Perm.liftBracketLeft {F L : Type*} [One F] {T : HyperTerm F L} (π : T.Perm) (a : L) :
    (bracketLeft a T).Perm where
  leafPerm :=
    let appendLeft {m n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m + n)) :=
      { toFun := Fin.addCases (fun i ↦ Fin.castAdd n i) (fun j ↦ Fin.natAdd m (σ j))
        invFun := Fin.addCases (fun i ↦ Fin.castAdd n i) (fun j ↦ Fin.natAdd m (σ.symm j))
        left_inv := Fin.addCases
          (fun i ↦ by
            change Fin.addCases _ _ (Fin.addCases _ _ (Fin.castAdd n i)) = Fin.castAdd n i
            rw [Fin.addCases_left, Fin.addCases_left])
          (fun j ↦ by
            change Fin.addCases _ _ (Fin.addCases _ _ (Fin.natAdd m j)) = Fin.natAdd m j
            rw [Fin.addCases_right, Fin.addCases_right]; simp)
        right_inv := Fin.addCases
          (fun i ↦ by
            change Fin.addCases _ _ (Fin.addCases _ _ (Fin.castAdd n i)) = Fin.castAdd n i
            rw [Fin.addCases_left, Fin.addCases_left])
          (fun j ↦ by
            change Fin.addCases _ _ (Fin.addCases _ _ (Fin.natAdd m j)) = Fin.natAdd m j
            rw [Fin.addCases_right, Fin.addCases_right]; simp) }
    appendLeft π.leafPerm
  scalarPerm := Fin.addCases
    (motive := fun j ↦ ((Fin.append (fun _ ↦ HyperScalarPoly.one F) T.scalar) j).Perm)
    (fun i ↦ (Fin.append_left (fun _ ↦ HyperScalarPoly.one F) T.scalar i).symm ▸
      HyperScalarPoly.Perm.refl (HyperScalarPoly.one F))
    (fun j ↦ (Fin.append_right (fun _ ↦ HyperScalarPoly.one F) T.scalar j).symm ▸
      π.scalarPerm j)

private lemma leafPerm_liftBracketLeft_left {F L : Type*} [One F] {T : HyperTerm F L}
    (π : T.Perm) (a : L) (i : Fin 1) :
    (π.liftBracketLeft a).leafPerm (Fin.castAdd T.arity i) = Fin.castAdd T.arity i := by
  dsimp only [Perm.liftBracketLeft]
  change Fin.addCases (motive := fun _ ↦ Fin (1 + T.arity))
      (fun i ↦ Fin.castAdd T.arity i) (fun j ↦ Fin.natAdd 1 (π.leafPerm j))
      (Fin.castAdd T.arity i) = _
  rw [Fin.addCases_left]

private lemma leafPerm_liftBracketLeft_right {F L : Type*} [One F] {T : HyperTerm F L}
    (π : T.Perm) (a : L) (j : Fin T.arity) :
    (π.liftBracketLeft a).leafPerm (Fin.natAdd 1 j) = Fin.natAdd 1 (π.leafPerm j) := by
  dsimp only [Perm.liftBracketLeft]
  change Fin.addCases (motive := fun _ ↦ Fin (1 + T.arity))
      (fun i ↦ Fin.castAdd T.arity i) (fun j ↦ Fin.natAdd 1 (π.leafPerm j)) (Fin.natAdd 1 j) = _
  rw [Fin.addCases_right]

/-- `liftBracketLeft` preserves `FixesOutside P` regardless of whether `P a` holds. -/
theorem Perm.fixesOutside_liftBracketLeft {F L : Type*} [One F] {P : L → Prop}
    {T : HyperTerm F L} {π : T.Perm} (h : π.FixesOutside P) (a : L) :
    (π.liftBracketLeft a).FixesOutside P := by
  refine Fin.addCases (fun i _ ↦ leafPerm_liftBracketLeft_left π a i) (fun j hj ↦ ?_)
  change ¬ P (Fin.append (fun _ ↦ a) T.vec (Fin.natAdd 1 j)) at hj
  rw [Fin.append_right] at hj; rw [leafPerm_liftBracketLeft_right, h j hj]

/-- Permuting `bracketLeft a T` by `π.liftBracketLeft a` equals `bracketLeft a (T.permApply π)`. -/
theorem permApply_liftBracketLeft {F L : Type*} [One F] {T : HyperTerm F L} (π : T.Perm)
    (a : L) :
    (bracketLeft a T).permApply (π.liftBracketLeft a) = bracketLeft a (T.permApply π) := by
  dsimp only [permApply]
  refine congrArg₂ (HyperTerm.mk (1 + T.arity) (.node .leaf T.tree)) ?_ ?_
  · refine funext (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_))
    · rw [leafPerm_liftBracketLeft_left]; dsimp only [bracketLeft, Perm.liftBracketLeft]
      rw [Fin.addCases_left, HyperScalarPoly.permApply_cast, Fin.append_left]; rfl
    · rw [leafPerm_liftBracketLeft_right]; dsimp only [bracketLeft, Perm.liftBracketLeft]
      rw [Fin.addCases_right, HyperScalarPoly.permApply_cast, Fin.append_right]
  · refine funext (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_))
    · rw [leafPerm_liftBracketLeft_left]; dsimp only [bracketLeft]
      rw [Fin.append_left, Fin.append_left]
    · rw [leafPerm_liftBracketLeft_right]; dsimp only [bracketLeft]
      rw [Fin.append_right, Fin.append_right]

@[simp, grind =] theorem eval_bracketLeft {F L : Type*} [Zero F] [One F] [GeneralHyperfield F]
    [Zero L] [LieHyperalgebra F L] (a : L) (T : HyperTerm F L) :
    (bracketLeft a T).eval = hbracketRight a T.eval := by
  rw [eval_def, eval_def]
  change (BracketTree.node .leaf T.tree).eval
      (fun j ↦ hsmulLeft ((Fin.append (fun _ ↦ HyperScalarPoly.one F) T.scalar) j).eval
        ((Fin.append (fun _ ↦ a) T.vec) j)) =
    hbracketRight a (T.tree.eval (fun i ↦ hsmulLeft (T.scalar i).eval (T.vec i)))
  rw [BracketTree.eval_node]
  simp only [BracketTree.eval_leaf, Fin.append_left, Fin.append_right, HyperScalarPoly.eval_one,
    hsmulLeft_singleton, HyperVectorSpace.one_hsmul, hbracketSet_singleton_left]

/-- Left-multiply the formal scalar coefficient at leaf `j` of `T` by `c : F`. -/
def smulAt {F L : Type*} (T : HyperTerm F L) (j : Fin T.arity) (c : F) : HyperTerm F L where
  arity := T.arity
  tree := T.tree
  scalar := Function.update T.scalar j ((T.scalar j).mulLeft c)
  vec := T.vec

/-- Lift a permutation `π : T.Perm` to `(T.smulAt j c).Perm`, fixing the prepended scalar `c` at
leaf `j`. -/
def Perm.liftSmulAt {F L : Type*} {T : HyperTerm F L} (π : T.Perm) (j : Fin T.arity) (c : F) :
    (T.smulAt j c).Perm where
  leafPerm := π.leafPerm
  scalarPerm (k : Fin T.arity) :=
    if hk : k = j then
      (by simp [smulAt, hk] : (T.scalar j).mulLeft c = (T.smulAt j c).scalar k) ▸
        ((π.scalarPerm j).liftMulLeft (c := c))
    else
      (by simp [smulAt, hk] : T.scalar k = (T.smulAt j c).scalar k) ▸ π.scalarPerm k

/-- `liftSmulAt` preserves `FixesOutside P` since `leafPerm` and `vec` are unchanged. -/
theorem Perm.fixesOutside_liftSmulAt {F L : Type*} {P : L → Prop} {T : HyperTerm F L} {π : T.Perm}
    (h : π.FixesOutside P) (j : Fin T.arity) (c : F) :
    (π.liftSmulAt j c).FixesOutside P := h

/-- Permuting `T.smulAt j c` by `π.liftSmulAt j c` pushes the scalar factor `c` to leaf
`π.leafPerm⁻¹ j` of `T.permApply π`. -/
theorem permApply_liftSmulAt {F L : Type*} {T : HyperTerm F L} (π : T.Perm) (j : Fin T.arity)
    (c : F) :
    (T.smulAt j c).permApply (π.liftSmulAt j c) =
      (T.permApply π).smulAt (π.leafPerm⁻¹ j) c := by
  dsimp only [permApply, smulAt, Perm.liftSmulAt]
  congr 1; funext (k : Fin T.arity)
  split_ifs with hpk
  · have hk : k = π.leafPerm⁻¹ j := Equiv.Perm.eq_inv_iff_eq.mpr hpk; subst hk
    have heq : (T.scalar j).mulLeft c =
        Function.update T.scalar j ((T.scalar j).mulLeft c) (π.leafPerm (π.leafPerm⁻¹ j)) := by
      simp [Equiv.Perm.inv_def]
    rw [HyperScalarPoly.permApply_cast heq ((π.scalarPerm j).liftMulLeft (c := c)),
      HyperScalarPoly.permApply_liftMulLeft, Function.update_self]
    have hq : ∀ q, q = j →
        HyperScalarPoly.mulLeft c ((T.scalar j).permApply (π.scalarPerm j)) =
          HyperScalarPoly.mulLeft c ((T.scalar q).permApply (π.scalarPerm q)) := by
      intro q hqj; subst hqj; rfl
    exact hq _ (by simp [Equiv.Perm.inv_def])
  · have hk : k ≠ π.leafPerm⁻¹ j := fun h ↦ hpk (by simp [h, Equiv.Perm.inv_def])
    have heq : T.scalar (π.leafPerm k) =
        Function.update T.scalar j ((T.scalar j).mulLeft c) (π.leafPerm k) := by simp [hpk]
    rw [HyperScalarPoly.permApply_cast heq (π.scalarPerm (π.leafPerm k)), Function.update_of_ne hk]

@[simp, grind =] theorem eval_smulAt {F L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L]
    [LieHyperalgebra F L]
    (T : HyperTerm F L) (j : Fin T.arity) (c : F) : (T.smulAt j c).eval = hsmulRight c T.eval := by
  rw [eval_def, eval_def]
  change T.tree.eval (fun k : Fin T.arity ↦
      hsmulLeft (Function.update T.scalar j ((T.scalar j).mulLeft c) k).eval (T.vec k)) =
    hsmulRight c (T.tree.eval (fun k ↦ hsmulLeft (T.scalar k).eval (T.vec k)))
  have hup :
      (fun k : Fin T.arity ↦
          hsmulLeft (Function.update T.scalar j ((T.scalar j).mulLeft c) k).eval (T.vec k)) =
        Function.update (fun k ↦ hsmulLeft (T.scalar k).eval (T.vec k)) j
          (hsmulRight c (hsmulLeft (T.scalar j).eval (T.vec j))) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [HyperModule.hmulLeft_hsmulLeft]
    · simp [hk]
  rw [hup, BracketTree.eval_hsmulRight_update]

end HyperTerm

/-! ### Section 4: Fundamental Relations `relL`, `relPerm`, `relA` and Their Closures -/

namespace LieHyperalgebra

section Relations
variable (F : Type*) [Zero F] [One F] [GeneralHyperfield F] {L : Type*} [Zero L]
  [LieHyperalgebra F L]

/-- The one-step fundamental Lie relation `relL F x y` on a `LieHyperalgebra`: `x` and `y` both
belong to a finite nonempty hypersum of formal hyperterms. -/
@[expose] def relL (x y : L) : Prop :=
  ∃ (t : ℕ) (terms : Fin (t + 1) → HyperTerm F L),
    x ∈ haddListSet (List.ofFn (fun i ↦ (terms i).eval)) ∧
      y ∈ haddListSet (List.ofFn (fun i ↦ (terms i).eval))

lemma relL_def (x y : L) :
    relL F x y =
      ∃ (t : ℕ) (terms : Fin (t + 1) → HyperTerm F L),
        x ∈ haddListSet (List.ofFn (fun i ↦ (terms i).eval)) ∧
          y ∈ haddListSet (List.ofFn (fun i ↦ (terms i).eval)) := rfl

/-- The fundamental Lie equivalence relation `relLStar F` (transitive closure of `relL F`). -/
@[expose] def relLStar : L → L → Prop := Relation.TransGen (relL F)

lemma relLStar_def : relLStar F (L := L) = Relation.TransGen (relL F) := rfl

/-- The parameterized one-step permutation relation `relPerm F P x y`: `x` belongs to a finite
nonempty hypersum of formal hyperterms and `y` belongs to the hypersum obtained after permuting
the summands by `σ` and permuting each term's leaves and scalar entries by `π (σ i)` while fixing
all leaves outside `P`. -/
@[expose] def relPerm (P : L → Prop) (x y : L) : Prop :=
  ∃ (t : ℕ) (σ : Equiv.Perm (Fin (t + 1))) (terms : Fin (t + 1) → HyperTerm F L)
    (π : ∀ i, (terms i).Perm),
    (∀ i, (π i).FixesOutside P) ∧
      x ∈ haddListSet (List.ofFn (fun i ↦ (terms i).eval)) ∧
      y ∈ haddListSet (List.ofFn (fun i ↦ ((terms (σ i)).permApply (π (σ i))).eval))

lemma relPerm_def (P : L → Prop) (x y : L) :
    relPerm F P x y =
      ∃ (t : ℕ) (σ : Equiv.Perm (Fin (t + 1))) (terms : Fin (t + 1) → HyperTerm F L)
        (π : ∀ i, (terms i).Perm),
        (∀ i, (π i).FixesOutside P) ∧
          x ∈ haddListSet (List.ofFn (fun i ↦ (terms i).eval)) ∧
          y ∈ haddListSet (List.ofFn (fun i ↦ ((terms (σ i)).permApply (π (σ i))).eval)) := rfl

/-- The transitive closure `relPermStar F P` of `relPerm F P`. -/
@[expose] def relPermStar (P : L → Prop) : L → L → Prop := Relation.TransGen (relPerm F P)

lemma relPermStar_def (P : L → Prop) :
    relPermStar F (L := L) P = Relation.TransGen (relPerm F P) := rfl

/-- The one-step fundamental abelianization relation `relA F`, permitting arbitrary permutations on
all leaves (`P := fun _ ↦ True`). -/
@[expose] def relA : L → L → Prop := relPerm F (fun _ ↦ True)

lemma relA_def : relA F (L := L) = relPerm F (fun _ ↦ True) := rfl

/-- The fundamental abelianization equivalence relation `relAStar F` (transitive closure of
`relA F`). -/
@[expose] def relAStar : L → L → Prop := Relation.TransGen (relA F)

lemma relAStar_def : relAStar F (L := L) = Relation.TransGen (relA F) := rfl

/-- `relAStar F` coincides definitionally with `relPermStar F (fun _ ↦ True)`. -/
theorem relAStar_eq_relPermStar :
    relAStar F (L := L) = relPermStar F (fun _ ↦ True) := rfl

end Relations

/-! #### Equivalence Properties and Monotonicity -/

section EquivalenceAndMono
variable (F : Type*) [Zero F] [One F] [GeneralHyperfield F] {L : Type*} [Zero L]
  [LieHyperalgebra F L]

/-- `relL F` is reflexive via the single-leaf term `HyperTerm.ofElem F x`. -/
theorem relL_refl (x : L) : relL F x x := by
  refine ⟨0, fun _ ↦ HyperTerm.ofElem F x, ?_, ?_⟩ <;> simp [List.ofFn_succ, List.ofFn_zero]

/-- `relL F` is symmetric. -/
theorem relL_symm {x y : L} (h : relL F x y) : relL F y x := by
  rcases h with ⟨t, terms, hx, hy⟩; exact ⟨t, terms, hy, hx⟩

/-- `relLStar F` is an equivalence relation on `L`. -/
theorem relLStar_equivalence : Equivalence (relLStar F (L := L)) where
  refl x := Relation.TransGen.single (relL_refl F x)
  symm {x y} h := by
    induction h with
    | single hxy => exact Relation.TransGen.single (relL_symm F hxy)
    | tail _ hbc ih => exact ih.head (relL_symm F hbc)
  trans h₁ h₂ := h₁.trans h₂

/-- `relPerm F P` is reflexive for every predicate `P`. -/
theorem relPerm_refl (P : L → Prop) (x : L) : relPerm F P x x := by
  refine ⟨0, 1, fun _ ↦ HyperTerm.ofElem F x, fun _ ↦ HyperTerm.Perm.refl _,
    fun _ ↦ HyperTerm.Perm.fixesOutside_refl P _, ?_, ?_⟩ <;> simp [List.ofFn_succ, List.ofFn_zero]

/-- `relPerm F P` is symmetric for every predicate `P`. -/
theorem relPerm_symm {P : L → Prop} {x y : L} (h : relPerm F P x y) : relPerm F P y x := by
  rcases h with ⟨t, σ, terms, π, hfix, hx, hy⟩
  refine ⟨t, σ⁻¹, fun i ↦ (terms (σ i)).permApply (π (σ i)),
    fun i ↦ (π (σ i)).invPerm,
    fun i ↦ HyperTerm.Perm.fixesOutside_invPerm (hfix (σ i)), hy, ?_⟩
  have heq :
      (fun i ↦ (((terms (σ (σ⁻¹ i))).permApply (π (σ (σ⁻¹ i)))).permApply
          (π (σ (σ⁻¹ i))).invPerm).eval) = fun i ↦ (terms i).eval := by
    funext i; rw [HyperTerm.permApply_invPerm]; simp [Equiv.Perm.inv_def]
  simpa only [heq] using hx

/-- `relPermStar F P` is an equivalence relation on `L` for every predicate `P`. -/
theorem relPermStar_equivalence (P : L → Prop) : Equivalence (relPermStar F (L := L) P) where
  refl x := Relation.TransGen.single (relPerm_refl F P x)
  symm {x y} h := by
    induction h with
    | single hxy => exact Relation.TransGen.single (relPerm_symm F hxy)
    | tail _ hbc ih => exact ih.head (relPerm_symm F hbc)
  trans h₁ h₂ := h₁.trans h₂

/-- The fundamental Lie relation `relL F` refines `relPerm F P` for every predicate `P`. -/
theorem relL_le_relPerm (P : L → Prop) {x y : L} (h : relL F x y) : relPerm F P x y := by
  rcases h with ⟨t, terms, hx, hy⟩
  exact ⟨t, 1, terms, fun i ↦ HyperTerm.Perm.refl (terms i),
    fun i ↦ HyperTerm.Perm.fixesOutside_refl P (terms i), hx, by simpa using hy⟩

/-- `relPerm F` is monotone in the support predicate `P`. -/
theorem relPerm_mono {P₁ P₂ : L → Prop} (hP : ∀ z, P₁ z → P₂ z) {x y : L}
    (h : relPerm F P₁ x y) : relPerm F P₂ x y := by
  rcases h with ⟨t, σ, terms, π, hfix, hx, hy⟩
  exact ⟨t, σ, terms, π, fun i ↦ HyperTerm.Perm.fixesOutside_mono hP (hfix i), hx, hy⟩

/-- `relLStar F` refines `relPermStar F P` for every predicate `P`. -/
theorem relLStar_le_relPermStar (P : L → Prop) {x y : L} (h : relLStar F x y) :
    relPermStar F P x y :=
  Relation.TransGen.mono (fun _ _ hxy ↦ relL_le_relPerm F P hxy) _ _ h

/-- `relPermStar F` is monotone in the support predicate `P`. -/
theorem relPermStar_mono {P₁ P₂ : L → Prop} (hP : ∀ z, P₁ z → P₂ z) {x y : L}
    (h : relPermStar F P₁ x y) : relPermStar F P₂ x y :=
  Relation.TransGen.mono (fun _ _ hxy ↦ relPerm_mono F hP hxy) _ _ h

/-- `relA F` is reflexive. -/
theorem relA_refl (x : L) : relA F x x := relPerm_refl F (fun _ ↦ True) x

/-- `relA F` is symmetric. -/
theorem relA_symm {x y : L} (h : relA F x y) : relA F y x := relPerm_symm F h

/-- `relAStar F` is an equivalence relation on `L`. -/
theorem relAStar_equivalence : Equivalence (relAStar F (L := L)) :=
  relPermStar_equivalence F (fun _ ↦ True)

/-- `relL F` refines `relA F`. -/
theorem relL_le_relA {x y : L} (h : relL F x y) : relA F x y :=
  relL_le_relPerm F (fun _ ↦ True) h

/-- `relLStar F` refines `relAStar F`. -/
theorem relLStar_le_relAStar {x y : L} (h : relLStar F x y) : relAStar F x y :=
  relLStar_le_relPermStar F (fun _ ↦ True) h

/-- Binary bracket swap for `relPerm F P`: whenever both `x₁` and `x₂` satisfy `P`, every element
of `[x₁, x₂]` is `relPerm F P`-related to every element of `[x₂, x₁]`. -/
theorem relPerm_hbracket_swap (P : L → Prop) {x₁ x₂ : L} (hx₁ : P x₁) (hx₂ : P x₂) :
    ∀ u ∈ HyperBracket.hbracket x₁ x₂, ∀ v ∈ HyperBracket.hbracket x₂ x₁, relPerm F P u v := by
  intro u hu v hv
  let vec₂ : Fin 2 → L := Fin.cons (α := fun _ ↦ L) x₁ (fun _ ↦ x₂)
  let T : HyperTerm F L := ⟨2, .node .leaf .leaf, fun _ ↦ HyperScalarPoly.one F, vec₂⟩
  let π : T.Perm := ⟨Equiv.swap 0 1, fun _ ↦ HyperScalarPoly.Perm.refl (HyperScalarPoly.one F)⟩
  refine ⟨0, 1, fun _ ↦ T, fun _ ↦ π, ?_, ?_, ?_⟩
  · intro _ j hj
    refine Fin.cases ?_ (fun k ↦ ?_) j hj
    · exact absurd hx₁
    · exact absurd (by simpa [T, vec₂, Subsingleton.elim k 0] using hx₂)
  · rw [List.ofFn_succ, List.ofFn_zero, haddListSet_singleton, HyperTerm.eval_def]
    simpa [T, vec₂] using hu
  · rw [List.ofFn_succ, List.ofFn_zero, haddListSet_singleton, HyperTerm.eval_def]
    simpa [T, HyperTerm.permApply, π, vec₂] using hv

end EquivalenceAndMono

/-! #### Private Helpers and One-Step Compatibility -/

private def permConsZero {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv := Fin.cases rfl (fun i ↦ by
    change Fin.cases 0 _ (Fin.cases 0 _ i.succ) = i.succ
    rw [Fin.cases_succ, Fin.cases_succ]; simp)
  right_inv := Fin.cases rfl (fun i ↦ by
    change Fin.cases 0 _ (Fin.cases 0 _ i.succ) = i.succ
    rw [Fin.cases_succ, Fin.cases_succ]; simp)

private def permSnocLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ.symm i).castSucc)
  left_inv := Fin.lastCases
    (by change Fin.lastCases _ _ (Fin.lastCases _ _ (Fin.last n)) = Fin.last n
        rw [Fin.lastCases_last, Fin.lastCases_last])
    (fun i ↦ by
        change Fin.lastCases _ _ (Fin.lastCases _ _ i.castSucc) = i.castSucc
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; simp)
  right_inv := Fin.lastCases
    (by change Fin.lastCases _ _ (Fin.lastCases _ _ (Fin.last n)) = Fin.last n
        rw [Fin.lastCases_last, Fin.lastCases_last])
    (fun i ↦ by
        change Fin.lastCases _ _ (Fin.lastCases _ _ i.castSucc) = i.castSucc
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; simp)

private def consTerm {F L : Type*} {t : ℕ} [One F] (a : L)
    (terms : Fin (t + 1) → HyperTerm F L) : Fin (t + 2) → HyperTerm F L :=
  Fin.cases (HyperTerm.ofElem F a) terms

private def snocTerm {F L : Type*} {t : ℕ} [One F] (terms : Fin (t + 1) → HyperTerm F L)
    (a : L) : Fin (t + 2) → HyperTerm F L :=
  Fin.lastCases (HyperTerm.ofElem F a) terms

private lemma permApply_termCast {F L : Type*} {T₁ T₂ : HyperTerm F L} (h : T₁ = T₂)
    (π : T₁.Perm) : T₂.permApply (h ▸ π) = T₁.permApply π := by
  subst h; rfl

private lemma fixesOutside_termCast {F L : Type*} {P : L → Prop} {T₁ T₂ : HyperTerm F L}
    (h : T₁ = T₂) (π : T₁.Perm) : (h ▸ π : T₂.Perm).FixesOutside P ↔ π.FixesOutside P := by
  subst h; rfl

section OneStepCompatibility
variable {F L : Type*} [Zero F] [One F] [GeneralHyperfield F] [Zero L] [LieHyperalgebra F L]

private lemma haddListSet_ofFn_consTerm {t : ℕ} (a : L)
    (terms : Fin (t + 1) → HyperTerm F L) :
    haddListSet (List.ofFn fun j ↦ (consTerm a terms j).eval) =
      haddLeft a (haddListSet (List.ofFn fun i ↦ (terms i).eval)) := by
  have hmap : (List.ofFn fun j ↦ (consTerm a terms j).eval) =
      ({a} : Set L) :: List.ofFn fun i ↦ (terms i).eval := by
    rw [List.ofFn_succ]; simp [consTerm]
  rw [hmap, HyperVectorSpace.haddListSet_cons F, haddSet_singleton_left]

private lemma haddListSet_ofFn_snocTerm {t : ℕ} (terms : Fin (t + 1) → HyperTerm F L) (a : L) :
    haddListSet (List.ofFn fun j ↦ (snocTerm terms a j).eval) =
      haddRight (haddListSet (List.ofFn fun i ↦ (terms i).eval)) a := by
  have hmap : (List.ofFn fun j ↦ (snocTerm terms a j).eval) =
      (List.ofFn fun i ↦ (terms i).eval) ++ [({a} : Set L)] := by
    rw [List.ofFn_succ', List.concat_eq_append]; simp [snocTerm]
  rw [hmap, HyperVectorSpace.haddListSet_append F, haddListSet_singleton, haddSet_singleton_right]

private lemma haddListSet_ofFn_smulAt {t : ℕ} (c : F) (terms : Fin (t + 1) → HyperTerm F L)
    (idx : ∀ i : Fin (t + 1), Fin (terms i).arity) :
    haddListSet (List.ofFn fun i ↦ ((terms i).smulAt (idx i) c).eval) =
      hsmulRight c (haddListSet (List.ofFn fun i ↦ (terms i).eval)) := by
  have hmap : (List.ofFn fun i ↦ ((terms i).smulAt (idx i) c).eval) =
      (List.ofFn fun i ↦ (terms i).eval).map (hsmulRight c) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i ↦ HyperTerm.eval_smulAt (terms i) (idx i) c)
  rw [hmap, HyperVectorSpace.hsmulRight_haddListSet c
    (mt List.ofFn_eq_nil_iff.mp (Nat.succ_ne_zero _))]

private lemma haddListSet_ofFn_bracketLeft {t : ℕ} (a : L)
    (terms : Fin (t + 1) → HyperTerm F L) :
    haddListSet (List.ofFn fun i ↦ (HyperTerm.bracketLeft a (terms i)).eval) =
      hbracketRight a (haddListSet (List.ofFn fun i ↦ (terms i).eval)) := by
  have hmap : (List.ofFn fun i ↦ (HyperTerm.bracketLeft a (terms i)).eval) =
      (List.ofFn fun i ↦ (terms i).eval).map (hbracketRight a) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i ↦ HyperTerm.eval_bracketLeft a (terms i))
  rw [hmap, LieHyperalgebra.hbracketRight_haddListSet F a]

private lemma haddListSet_ofFn_bracketRight {t : ℕ} (terms : Fin (t + 1) → HyperTerm F L)
    (a : L) :
    haddListSet (List.ofFn fun i ↦ ((terms i).bracketRight a).eval) =
      hbracketLeft (haddListSet (List.ofFn fun i ↦ (terms i).eval)) a := by
  have hmap : (List.ofFn fun i ↦ ((terms i).bracketRight a).eval) =
      (List.ofFn fun i ↦ (terms i).eval).map (fun A ↦ hbracketLeft A a) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i ↦ HyperTerm.eval_bracketRight (terms i) a)
  rw [hmap, LieHyperalgebra.hbracketLeft_haddListSet F]

/-- One-step left-addition compatibility for `relPerm F P`. -/
theorem relPerm_hadd_left {P : L → Prop} {x y : L} (h : relPerm F P x y) (a : L) :
    ∀ u ∈ HyperAdd.hadd a x, ∀ v ∈ HyperAdd.hadd a y, relPerm F P u v := by
  intro u hu v hv
  rcases h with ⟨t, σ, terms, π, hfix, hx, hy⟩
  let terms' := consTerm a terms
  let hzero : HyperTerm.ofElem F a = terms' 0 := by
    dsimp only [terms', consTerm]; rw [Fin.cases_zero]
  let hsucc : ∀ i : Fin (t + 1), terms i = terms' i.succ := fun i ↦ by
    dsimp only [terms', consTerm]; rw [Fin.cases_succ]
  let π' : ∀ j : Fin (t + 2), (terms' j).Perm :=
    Fin.cases (hzero ▸ HyperTerm.Perm.refl (HyperTerm.ofElem F a)) (fun i ↦ hsucc i ▸ π i)
  refine ⟨t + 1, permConsZero σ, terms', π', ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i ↦ ?_)
    · simp only [π', Fin.cases_zero]
      exact (fixesOutside_termCast hzero _).mpr (HyperTerm.Perm.fixesOutside_refl P _)
    · simp only [π', Fin.cases_succ]; exact (fixesOutside_termCast (hsucc i) _).mpr (hfix i)
  · rw [haddListSet_ofFn_consTerm a terms]; exact mem_haddLeft_iff.mpr ⟨x, hx, hu⟩
  · have hy' :
        (List.ofFn fun j ↦ ((terms' (permConsZero σ j)).permApply (π' (permConsZero σ j))).eval) =
          ({a} : Set L) :: List.ofFn fun i ↦ ((terms (σ i)).permApply (π (σ i))).eval := by
      rw [List.ofFn_succ]; congr 1
      have h0 : permConsZero σ 0 = 0 := rfl
      rw [h0]; simp only [π', Fin.cases_zero]
      rw [permApply_termCast hzero, HyperTerm.permApply_ofElem, HyperTerm.eval_ofElem]
    rw [hy', HyperVectorSpace.haddListSet_cons F, haddSet_singleton_left]
    exact mem_haddLeft_iff.mpr ⟨y, hy, hv⟩

/-- One-step right-addition compatibility for `relPerm F P`. -/
theorem relPerm_hadd_right {P : L → Prop} {x y : L} (h : relPerm F P x y) (a : L) :
    ∀ u ∈ HyperAdd.hadd x a, ∀ v ∈ HyperAdd.hadd y a, relPerm F P u v := by
  intro u hu v hv
  rcases h with ⟨t, σ, terms, π, hfix, hx, hy⟩
  let terms' := snocTerm terms a
  let hlast : HyperTerm.ofElem F a = terms' (Fin.last (t + 1)) := by
    dsimp only [terms', snocTerm]; rw [Fin.lastCases_last]
  let hcast : ∀ i : Fin (t + 1), terms i = terms' i.castSucc := fun i ↦ by
    dsimp only [terms', snocTerm]; rw [Fin.lastCases_castSucc]
  let π' : ∀ j : Fin (t + 2), (terms' j).Perm :=
    Fin.lastCases (hlast ▸ HyperTerm.Perm.refl (HyperTerm.ofElem F a)) (fun i ↦ hcast i ▸ π i)
  refine ⟨t + 1, permSnocLast σ, terms', π', ?_, ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_)
    · simp only [π', Fin.lastCases_last]
      exact (fixesOutside_termCast hlast _).mpr (HyperTerm.Perm.fixesOutside_refl P _)
    · simp only [π', Fin.lastCases_castSucc]; exact (fixesOutside_termCast (hcast i) _).mpr (hfix i)
  · rw [haddListSet_ofFn_snocTerm terms a]; exact mem_haddRight_iff.mpr ⟨x, hx, hu⟩
  · have hy' :
        (List.ofFn fun j ↦ ((terms' (permSnocLast σ j)).permApply (π' (permSnocLast σ j))).eval) =
          (List.ofFn fun i ↦ ((terms (σ i)).permApply (π (σ i))).eval) ++ [({a} : Set L)] := by
      rw [List.ofFn_succ', List.concat_eq_append]; congr 1
      · refine congrArg List.ofFn (funext fun i ↦ ?_)
        have h1 : permSnocLast σ i.castSucc = (σ i).castSucc := by
          dsimp only [permSnocLast, Equiv.coe_fn_mk]; rw [Fin.lastCases_castSucc]
        rw [h1]; simp only [π', Fin.lastCases_castSucc, permApply_termCast (hcast (σ i))]
      · refine congrArg (· :: []) ?_
        have h1 : permSnocLast σ (Fin.last (t + 1)) = Fin.last (t + 1) := by
          dsimp only [permSnocLast, Equiv.coe_fn_mk]; rw [Fin.lastCases_last]
        rw [h1]; simp only [π', Fin.lastCases_last]
        rw [permApply_termCast hlast, HyperTerm.permApply_ofElem, HyperTerm.eval_ofElem]
    rw [hy', HyperVectorSpace.haddListSet_append F, haddListSet_singleton, haddSet_singleton_right]
    exact mem_haddRight_iff.mpr ⟨y, hy, hv⟩

/-- One-step scalar-multiplication compatibility for `relPerm F P`. -/
theorem relPerm_hsmul {P : L → Prop} {x y : L} (h : relPerm F P x y) (c : F) :
    ∀ u ∈ HyperSMul.hsmul c x, ∀ v ∈ HyperSMul.hsmul c y, relPerm F P u v := by
  intro u hu v hv
  rcases h with ⟨t, σ, terms, π, hfix, hx, hy⟩
  let j₀ : ∀ i : Fin (t + 1), Fin (terms i).arity := fun i ↦ ⟨0, (terms i).arity_pos⟩
  refine ⟨t, σ, fun i ↦ (terms i).smulAt (j₀ i) c, fun i ↦ (π i).liftSmulAt (j₀ i) c,
    fun i ↦ HyperTerm.Perm.fixesOutside_liftSmulAt (hfix i) (j₀ i) c, ?_, ?_⟩
  · rw [haddListSet_ofFn_smulAt c terms j₀]; exact mem_hsmulRight_iff.mpr ⟨x, hx, hu⟩
  · have hy' :
        (fun i ↦ (((terms (σ i)).smulAt (j₀ (σ i)) c).permApply
            ((π (σ i)).liftSmulAt (j₀ (σ i)) c)).eval) =
          fun i ↦ (((terms (σ i)).permApply (π (σ i))).smulAt
            ((π (σ i)).leafPerm⁻¹ (j₀ (σ i))) c).eval :=
      funext fun i ↦ by rw [HyperTerm.permApply_liftSmulAt]
    rw [hy', haddListSet_ofFn_smulAt c (fun i ↦ (terms (σ i)).permApply (π (σ i)))
      (fun i ↦ (π (σ i)).leafPerm⁻¹ (j₀ (σ i)))]
    exact mem_hsmulRight_iff.mpr ⟨y, hy, hv⟩

/-- One-step left-hyperbracket compatibility for `relPerm F P`. -/
theorem relPerm_hbracket_left {P : L → Prop} {x y : L} (h : relPerm F P x y) (a : L) :
    ∀ u ∈ HyperBracket.hbracket a x, ∀ v ∈ HyperBracket.hbracket a y, relPerm F P u v := by
  intro u hu v hv
  rcases h with ⟨t, σ, terms, π, hfix, hx, hy⟩
  refine ⟨t, σ, fun i ↦ HyperTerm.bracketLeft a (terms i), fun i ↦ (π i).liftBracketLeft a,
    fun i ↦ HyperTerm.Perm.fixesOutside_liftBracketLeft (hfix i) a, ?_, ?_⟩
  · rw [haddListSet_ofFn_bracketLeft a terms]; exact mem_hbracketRight_iff.mpr ⟨x, hx, hu⟩
  · have hy' :
        (fun i ↦ ((HyperTerm.bracketLeft a (terms (σ i))).permApply
            ((π (σ i)).liftBracketLeft a)).eval) =
          fun i ↦ (HyperTerm.bracketLeft a ((terms (σ i)).permApply (π (σ i)))).eval :=
      funext fun i ↦ by rw [HyperTerm.permApply_liftBracketLeft]
    rw [hy', haddListSet_ofFn_bracketLeft a (fun i ↦ (terms (σ i)).permApply (π (σ i)))]
    exact mem_hbracketRight_iff.mpr ⟨y, hy, hv⟩

/-- One-step right-hyperbracket compatibility for `relPerm F P`. -/
theorem relPerm_hbracket_right {P : L → Prop} {x y : L} (h : relPerm F P x y) (a : L) :
    ∀ u ∈ HyperBracket.hbracket x a, ∀ v ∈ HyperBracket.hbracket y a, relPerm F P u v := by
  intro u hu v hv
  rcases h with ⟨t, σ, terms, π, hfix, hx, hy⟩
  refine ⟨t, σ, fun i ↦ (terms i).bracketRight a, fun i ↦ (π i).liftBracketRight a,
    fun i ↦ HyperTerm.Perm.fixesOutside_liftBracketRight (hfix i) a, ?_, ?_⟩
  · rw [haddListSet_ofFn_bracketRight terms a]; exact mem_hbracketLeft_iff.mpr ⟨x, hx, hu⟩
  · have hy' :
        (fun i ↦ (((terms (σ i)).bracketRight a).permApply
            ((π (σ i)).liftBracketRight a)).eval) =
          fun i ↦ (((terms (σ i)).permApply (π (σ i))).bracketRight a).eval :=
      funext fun i ↦ by rw [HyperTerm.permApply_liftBracketRight]
    rw [hy', haddListSet_ofFn_bracketRight (fun i ↦ (terms (σ i)).permApply (π (σ i))) a]
    exact mem_hbracketLeft_iff.mpr ⟨y, hy, hv⟩

/-- Scalar-`α` one-step compatibility for `relPerm F P`: any two scalars related by a permutation of
a `HyperScalarPoly F` act compatibly on every `x : L`, regardless of `P`. -/
theorem relPerm_hsmul_scalar (P : L → Prop) {P_sc : HyperScalarPoly F} (π_sc : P_sc.Perm)
    {c₁ c₂ : F} (hc₁ : c₁ ∈ P_sc.eval) (hc₂ : c₂ ∈ (P_sc.permApply π_sc).eval) (x : L) :
    ∀ u ∈ HyperSMul.hsmul c₁ x, ∀ v ∈ HyperSMul.hsmul c₂ x, relPerm F P u v := by
  intro u hu v hv
  let T : HyperTerm F L := ⟨1, .leaf, fun _ ↦ P_sc, fun _ ↦ x⟩
  refine ⟨0, 1, fun _ ↦ T, fun _ ↦ ⟨1, fun _ ↦ π_sc⟩, fun _ _ _ ↦ rfl, ?_, ?_⟩
  · rw [List.ofFn_succ, List.ofFn_zero, haddListSet_singleton, HyperTerm.eval_def]
    exact mem_hsmulLeft_iff.mpr ⟨c₁, hc₁, hu⟩
  · rw [List.ofFn_succ, List.ofFn_zero, haddListSet_singleton, HyperTerm.eval_def]
    exact mem_hsmulLeft_iff.mpr ⟨c₂, hc₂, hv⟩

/-- One-step left-addition compatibility for `relL F`. -/
theorem relL_hadd_left {x y : L} (h : relL F x y) (a : L) :
    ∀ u ∈ HyperAdd.hadd a x, ∀ v ∈ HyperAdd.hadd a y, relL F u v := by
  intro u hu v hv; rcases h with ⟨t, terms, hx, hy⟩
  refine ⟨t + 1, consTerm a terms, ?_, ?_⟩ <;> rw [haddListSet_ofFn_consTerm a terms]
  · exact mem_haddLeft_iff.mpr ⟨x, hx, hu⟩
  · exact mem_haddLeft_iff.mpr ⟨y, hy, hv⟩

/-- One-step right-addition compatibility for `relL F`. -/
theorem relL_hadd_right {x y : L} (h : relL F x y) (a : L) :
    ∀ u ∈ HyperAdd.hadd x a, ∀ v ∈ HyperAdd.hadd y a, relL F u v := by
  intro u hu v hv; rcases h with ⟨t, terms, hx, hy⟩
  refine ⟨t + 1, snocTerm terms a, ?_, ?_⟩ <;> rw [haddListSet_ofFn_snocTerm terms a]
  · exact mem_haddRight_iff.mpr ⟨x, hx, hu⟩
  · exact mem_haddRight_iff.mpr ⟨y, hy, hv⟩

/-- One-step scalar-multiplication compatibility for `relL F`. -/
theorem relL_hsmul {x y : L} (h : relL F x y) (c : F) :
    ∀ u ∈ HyperSMul.hsmul c x, ∀ v ∈ HyperSMul.hsmul c y, relL F u v := by
  intro u hu v hv; rcases h with ⟨t, terms, hx, hy⟩
  let j₀ : ∀ i : Fin (t + 1), Fin (terms i).arity := fun i ↦ ⟨0, (terms i).arity_pos⟩
  refine ⟨t, fun i ↦ (terms i).smulAt (j₀ i) c, ?_, ?_⟩ <;>
    rw [haddListSet_ofFn_smulAt c terms j₀]
  · exact mem_hsmulRight_iff.mpr ⟨x, hx, hu⟩
  · exact mem_hsmulRight_iff.mpr ⟨y, hy, hv⟩

/-- One-step left-hyperbracket compatibility for `relL F`. -/
theorem relL_hbracket_left {x y : L} (h : relL F x y) (a : L) :
    ∀ u ∈ HyperBracket.hbracket a x, ∀ v ∈ HyperBracket.hbracket a y, relL F u v := by
  intro u hu v hv; rcases h with ⟨t, terms, hx, hy⟩
  refine ⟨t, fun i ↦ HyperTerm.bracketLeft a (terms i), ?_, ?_⟩ <;>
    rw [haddListSet_ofFn_bracketLeft a terms]
  · exact mem_hbracketRight_iff.mpr ⟨x, hx, hu⟩
  · exact mem_hbracketRight_iff.mpr ⟨y, hy, hv⟩

/-- One-step right-hyperbracket compatibility for `relL F`. -/
theorem relL_hbracket_right {x y : L} (h : relL F x y) (a : L) :
    ∀ u ∈ HyperBracket.hbracket x a, ∀ v ∈ HyperBracket.hbracket y a, relL F u v := by
  intro u hu v hv; rcases h with ⟨t, terms, hx, hy⟩
  refine ⟨t, fun i ↦ (terms i).bracketRight a, ?_, ?_⟩ <;>
    rw [haddListSet_ofFn_bracketRight terms a]
  · exact mem_hbracketLeft_iff.mpr ⟨x, hx, hu⟩
  · exact mem_hbracketLeft_iff.mpr ⟨y, hy, hv⟩

/-- Scalar-`γ` one-step compatibility for `relL F`: any two scalars `c₁, c₂ ∈ P_sc.eval` act
compatibly on every `x : L`. -/
theorem relL_hsmul_scalar {P_sc : HyperScalarPoly F} {c₁ c₂ : F} (hc₁ : c₁ ∈ P_sc.eval)
    (hc₂ : c₂ ∈ P_sc.eval) (x : L) :
    ∀ u ∈ HyperSMul.hsmul c₁ x, ∀ v ∈ HyperSMul.hsmul c₂ x, relL F u v := by
  intro u hu v hv
  let T : HyperTerm F L := ⟨1, .leaf, fun _ ↦ P_sc, fun _ ↦ x⟩
  refine ⟨0, fun _ ↦ T, ?_, ?_⟩ <;>
    rw [List.ofFn_succ, List.ofFn_zero, haddListSet_singleton, HyperTerm.eval_def]
  · exact mem_hsmulLeft_iff.mpr ⟨c₁, hc₁, hu⟩
  · exact mem_hsmulLeft_iff.mpr ⟨c₂, hc₂, hv⟩

end OneStepCompatibility

end LieHyperalgebra

end PaperLib

end
