module

public import PaperLib.Combinatorics.Words.DynkinElement
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.GroupTheory.Perm.Fin

/-!
# Unshuffling Coproducts and Reutenauer's Primitive-Product Action Formula

This module develops the $q$-fold unshuffling algebra homomorphism on the free associative algebra
`MonoidAlgebra R (FreeMonoid (Fin n))`, multi-primitive elements, multidegree
projection-concatenation, and Reutenauer's action formula for sums of block-increasing
permutations acting on products of homogeneous multi-primitive elements and block Dynkin elements
under standard Lean axioms.

## Main declarations

- `DescentAlgebra.unshuffleHom`, `DescentAlgebra.slotEmbed`, `DescentAlgebra.slotEmbed_commute`,
  `DescentAlgebra.IsMultiPrimitive`, `DescentAlgebra.isMultiPrimitive_wordGen`,
  `DescentAlgebra.isMultiPrimitive_commutator`, `DescentAlgebra.isMultiPrimitive_dynkinElem`.
- `DescentAlgebra.projMul`, `DescentAlgebra.projMul_unshuffleHom_eq_rightAct`,
  `DescentAlgebra.OrderedBlockPartition`, `DescentAlgebra.instFintypeOrderedBlockPartition`,
  `DescentAlgebra.dynkinSubsetProd`.
- `DescentAlgebra.multiPrimitiveProd_rightAct_incBlocks`,
  `DescentAlgebra.dynkinProd_rightAct_incBlocks`.
-/

public section

namespace DescentAlgebra

open Finset

/-! ### Unshuffling coproduct and multi-primitive elements -/

section UnshuffleAndPrimitive

/-- Unshuffling algebra homomorphism `R⟨0, …, n - 1⟩ →ₐ[R] R[Fin q → FreeMonoid (Fin n)]`,
sending `wordGen R a` to `∑ j : Fin q, single (Pi.mulSingle j (FreeMonoid.of a)) 1`. -/
noncomputable def unshuffleHom (R : Type*) [CommRing R] (n q : ℕ) :
    MonoidAlgebra R (FreeMonoid (Fin n)) →ₐ[R] MonoidAlgebra R (Fin q → FreeMonoid (Fin n)) :=
  MonoidAlgebra.lift R (MonoidAlgebra R (Fin q → FreeMonoid (Fin n))) (FreeMonoid (Fin n))
    (FreeMonoid.lift fun a : Fin n ↦
      ∑ j : Fin q, MonoidAlgebra.single (Pi.mulSingle j (FreeMonoid.of a)) 1)

/-- Explicit definition of `unshuffleHom`. -/
theorem unshuffleHom_def (R : Type*) [CommRing R] (n q : ℕ) : unshuffleHom R n q =
    MonoidAlgebra.lift R (MonoidAlgebra R (Fin q → FreeMonoid (Fin n))) (FreeMonoid (Fin n))
      (FreeMonoid.lift fun a : Fin n ↦
        ∑ j : Fin q, MonoidAlgebra.single (Pi.mulSingle j (FreeMonoid.of a)) 1) := by rfl

/-- Evaluation of `unshuffleHom` on a letter generator `wordGen R a`. -/
@[simp]
theorem unshuffleHom_wordGen (R : Type*) [CommRing R] (n q : ℕ) (a : Fin n) :
    unshuffleHom R n q (wordGen R a) =
      ∑ j : Fin q, MonoidAlgebra.single (Pi.mulSingle j (FreeMonoid.of a)) 1 := by
  rw [wordGen_def, unshuffleHom_def, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_eval_of]

/-- Embedding of the free algebra into slot `j : Fin q` of `R[Fin q → FreeMonoid (Fin n)]`. -/
noncomputable def slotEmbed (R : Type*) [CommRing R] (n q : ℕ) (j : Fin q) :
    MonoidAlgebra R (FreeMonoid (Fin n)) →ₐ[R] MonoidAlgebra R (Fin q → FreeMonoid (Fin n)) :=
  MonoidAlgebra.mapDomainAlgHom R R (MonoidHom.mulSingle (fun _ : Fin q ↦ FreeMonoid (Fin n)) j)

/-- Explicit definition of `slotEmbed`. -/
theorem slotEmbed_def (R : Type*) [CommRing R] (n q : ℕ) (j : Fin q) : slotEmbed R n q j =
    MonoidAlgebra.mapDomainAlgHom R R
      (MonoidHom.mulSingle (fun _ : Fin q ↦ FreeMonoid (Fin n)) j) := by rfl

/-- Action of `slotEmbed` on a single monomial. -/
@[simp]
theorem slotEmbed_single (R : Type*) [CommRing R] (n q : ℕ) (j : Fin q)
    (w : FreeMonoid (Fin n)) (r : R) :
    slotEmbed R n q j (MonoidAlgebra.single w r) = MonoidAlgebra.single (Pi.mulSingle j w) r := by
  simp [slotEmbed_def]

/-- Action of `slotEmbed` on a letter generator `wordGen R a`. -/
@[simp]
theorem slotEmbed_wordGen (R : Type*) [CommRing R] (n q : ℕ) (j : Fin q) (a : Fin n) :
    slotEmbed R n q j (wordGen R a) =
      MonoidAlgebra.single (Pi.mulSingle j (FreeMonoid.of a)) 1 := by
  rw [wordGen_def, slotEmbed_single]

/-- Elements embedded into distinct tensor slots `j₁ ≠ j₂` commute. -/
theorem slotEmbed_commute (R : Type*) [CommRing R] (n q : ℕ) {j₁ j₂ : Fin q} (h : j₁ ≠ j₂)
    (x y : MonoidAlgebra R (FreeMonoid (Fin n))) :
    Commute (slotEmbed R n q j₁ x) (slotEmbed R n q j₂ y) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | single w₁ r₁ =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | single w₂ r₂ =>
      rw [slotEmbed_single, slotEmbed_single]
      exact MonoidAlgebra.single_commute_single
        (Pi.mulSingle_commute (f := fun _ : Fin q ↦ FreeMonoid (Fin n)) h w₁ w₂)
        (Commute.all r₁ r₂)

/-- An element `x : MonoidAlgebra R (FreeMonoid (Fin n))` is `q`-fold **multi-primitive** if
`unshuffleHom R n q x = ∑ j : Fin q, slotEmbed R n q j x`. -/
def IsMultiPrimitive (R : Type*) [CommRing R] {n q : ℕ}
    (x : MonoidAlgebra R (FreeMonoid (Fin n))) : Prop :=
  unshuffleHom R n q x = ∑ j : Fin q, slotEmbed R n q j x

/-- Unfolding characterization of `IsMultiPrimitive`. -/
theorem isMultiPrimitive_def (R : Type*) [CommRing R] {n q : ℕ}
    (x : MonoidAlgebra R (FreeMonoid (Fin n))) :
    IsMultiPrimitive R (q := q) x ↔ unshuffleHom R n q x = ∑ j : Fin q, slotEmbed R n q j x := by
  rfl

/-- Every letter generator `wordGen R a` is `q`-fold multi-primitive. -/
theorem isMultiPrimitive_wordGen (R : Type*) [CommRing R] (n q : ℕ) (a : Fin n) :
    IsMultiPrimitive R (q := q) (wordGen R a) := by
  rw [isMultiPrimitive_def, unshuffleHom_wordGen]
  exact Finset.sum_congr rfl fun j _ ↦ (slotEmbed_wordGen R n q j a).symm

/-- Commutators of `q`-fold multi-primitive elements are `q`-fold multi-primitive. -/
theorem isMultiPrimitive_commutator (R : Type*) [CommRing R] {n q : ℕ}
    {x y : MonoidAlgebra R (FreeMonoid (Fin n))}
    (hx : IsMultiPrimitive R (q := q) x) (hy : IsMultiPrimitive R (q := q) y) :
    IsMultiPrimitive R (q := q) (x * y - y * x) := by
  rw [isMultiPrimitive_def] at hx hy ⊢
  rw [map_sub, map_mul, map_mul, hx, hy, Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j₁ j₂ ↦ slotEmbed R n q j₁ y * slotEmbed R n q j₂ x), ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hdiag : ∀ j₁ : Fin q, (∑ j₂ : Fin q, (slotEmbed R n q j₁ x * slotEmbed R n q j₂ y -
      slotEmbed R n q j₂ y * slotEmbed R n q j₁ x)) =
      slotEmbed R n q j₁ x * slotEmbed R n q j₁ y -
        slotEmbed R n q j₁ y * slotEmbed R n q j₁ x := fun j₁ ↦
    Finset.sum_eq_single j₁
      (fun j₂ _ hne ↦ by rw [(slotEmbed_commute R n q hne.symm x y).eq, sub_self])
      (fun h ↦ absurd (Finset.mem_univ j₁) h)
  rw [Finset.sum_congr rfl fun j₁ _ ↦ hdiag j₁]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, map_mul, map_mul]

/-- Every left-nested commutator fold `dynkinList R l` is `q`-fold multi-primitive. -/
theorem isMultiPrimitive_dynkinList (R : Type*) [CommRing R] (n q : ℕ) (l : List (Fin n)) :
    IsMultiPrimitive R (q := q) (dynkinList R l) := by
  induction l using List.reverseRecOn with
  | nil => rw [dynkinList_nil, isMultiPrimitive_def, map_zero]; simp
  | append_singleton l a ih =>
    rcases l with _ | ⟨hd, tl⟩
    · simp only [List.nil_append, dynkinList_singleton]; exact isMultiPrimitive_wordGen R n q a
    · rw [dynkinList_append_singleton R (List.cons_ne_nil hd tl)]
      exact isMultiPrimitive_commutator R ih (isMultiPrimitive_wordGen R n q a)

/-- Every Dynkin element `dynkinElem R S` is `q`-fold multi-primitive. -/
theorem isMultiPrimitive_dynkinElem (R : Type*) [CommRing R] {n : ℕ} (q : ℕ)
    (S : Finset (Fin n)) : IsMultiPrimitive R (q := q) (dynkinElem R S) := by
  rw [dynkinElem_def]; exact isMultiPrimitive_dynkinList R n q (S.sort (· ≤ ·))

end UnshuffleAndPrimitive

/-! ### Multidegree projection, ordered block partitions, and unshuffle action -/

section ProjectionAndPartitions

/-- Multidegree projection and concatenation `R[Fin γ.length → FreeMonoid (Fin n)] →ₗ[R]
R⟨0, …, n - 1⟩`: retains tuples `u` with `(u j).toList.length = γ.blocksFun j` for all `j`,
multiplying their entries in order `0, …, γ.length - 1`, and annihilates all other tuples. -/
noncomputable def projMul (R : Type*) [Semiring R] {n : ℕ} (γ : Composition n) :
    MonoidAlgebra R (Fin γ.length → FreeMonoid (Fin n)) →ₗ[R]
      MonoidAlgebra R (FreeMonoid (Fin n)) where
  toFun f := f.coeff.sum fun u r ↦ if ∀ j, (u j).toList.length = γ.blocksFun j then
    MonoidAlgebra.single ((List.finRange γ.length).map u).prod r else 0
  map_add' f g := by
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro u; split_ifs <;> simp
    · intro u r₁ r₂; split_ifs <;> simp [MonoidAlgebra.single_add]
  map_smul' r f := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ by split_ifs <;> simp),
      RingHom.id_apply, Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only; split_ifs <;> simp [MonoidAlgebra.smul_single]

/-- Explicit coefficient-sum formula for `projMul`. -/
theorem projMul_apply (R : Type*) [Semiring R] {n : ℕ} (γ : Composition n)
    (f : MonoidAlgebra R (Fin γ.length → FreeMonoid (Fin n))) :
    projMul R γ f = f.coeff.sum fun u r ↦ if ∀ j, (u j).toList.length = γ.blocksFun j then
      MonoidAlgebra.single ((List.finRange γ.length).map u).prod r else 0 := by rfl

/-- Evaluation of `projMul` on a single tuple monomial. -/
@[simp]
theorem projMul_single (R : Type*) [Semiring R] {n : ℕ} (γ : Composition n)
    (u : Fin γ.length → FreeMonoid (Fin n)) (r : R) :
    projMul R γ (MonoidAlgebra.single u r) = if ∀ j, (u j).toList.length = γ.blocksFun j then
      MonoidAlgebra.single ((List.finRange γ.length).map u).prod r else 0 := by
  rw [projMul_apply, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by split_ifs <;> simp)]

/-- On a tuple `u` matching multidegree `γ`, `projMul` concatenates the factors of `u`. -/
theorem projMul_single_of_eq (R : Type*) [Semiring R] {n : ℕ} {γ : Composition n}
    {u : Fin γ.length → FreeMonoid (Fin n)} (hu : ∀ j, (u j).toList.length = γ.blocksFun j)
    (r : R) : projMul R γ (MonoidAlgebra.single u r) =
      MonoidAlgebra.single ((List.finRange γ.length).map u).prod r := by
  rw [projMul_single, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]

/-- Tuples `u` not matching multidegree `γ` are annihilated by `projMul`. -/
theorem projMul_single_of_ne (R : Type*) [Semiring R] {n : ℕ} {γ : Composition n}
    {u : Fin γ.length → FreeMonoid (Fin n)} (hu : ¬ ∀ j, (u j).toList.length = γ.blocksFun j)
    (r : R) : projMul R γ (MonoidAlgebra.single u r) = 0 := by
  rw [projMul_single, ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]

/-- Ordered block partitions `T : Fin γ.length → Finset (Fin β.length)` refining the block
sizes of `γ` into unions of `β`-blocks. -/
@[ext]
structure OrderedBlockPartition {n : ℕ} (β γ : Composition n) where
  /-- The `j`-th part of `{0, …, β.length - 1}` assigned to block `j` of `γ`. -/
  blocks : Fin γ.length → Finset (Fin β.length)
  /-- Distinct parts of the ordered partition are disjoint. -/
  disjoint' : ∀ ⦃j₁ j₂ : Fin γ.length⦄, j₁ ≠ j₂ → Disjoint (blocks j₁) (blocks j₂)
  /-- The parts cover all block indices `Fin β.length`. -/
  cover' : Finset.univ.biUnion blocks = Finset.univ
  /-- The total `β`-block size in part `j` equals `γ.blocksFun j`. -/
  sum_blocksFun' : ∀ j, ∑ i ∈ blocks j, β.blocksFun i = γ.blocksFun j
  deriving DecidableEq

/-- Computable `Fintype` instance on `OrderedBlockPartition β γ`. -/
instance instFintypeOrderedBlockPartition {n : ℕ} (β γ : Composition n) :
    Fintype (OrderedBlockPartition β γ) :=
  Fintype.ofEquiv
    { T : Fin γ.length → Finset (Fin β.length) //
      (∀ j₁ j₂ : Fin γ.length, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
        Finset.univ.biUnion T = Finset.univ ∧ ∀ j, ∑ i ∈ T j, β.blocksFun i = γ.blocksFun j }
    { toFun := fun ⟨T, hd, hc, hs⟩ ↦ ⟨T, fun _ _ h ↦ hd _ _ h, hc, hs⟩
      invFun := fun T ↦ ⟨T.blocks, fun _ _ h ↦ T.disjoint' h, T.cover', T.sum_blocksFun'⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Ordered product `∏_{i ∈ U} V^{\mathrm{Block}(\beta)_i}` of block Dynkin elements along a
subset `U : Finset (Fin β.length)` in increasing index order. -/
noncomputable def dynkinSubsetProd (R : Type*) [Ring R] {n : ℕ} (β : Composition n)
    (U : Finset (Fin β.length)) : MonoidAlgebra R (FreeMonoid (Fin n)) :=
  ((U.sort (· ≤ ·)).map fun i ↦ dynkinElem R (Finset.univ.image (β.embedding i))).prod

/-- Explicit definition of `dynkinSubsetProd`. -/
theorem dynkinSubsetProd_def (R : Type*) [Ring R] {n : ℕ} (β : Composition n)
    (U : Finset (Fin β.length)) : dynkinSubsetProd R β U =
      ((U.sort (· ≤ ·)).map fun i ↦ dynkinElem R (Finset.univ.image (β.embedding i))).prod := by
  rfl

private lemma filterMap_ite_eq_map_filter {α β : Type*} (p : α → Prop) [DecidablePred p]
    (f : α → β) (l : List α) : (l.filterMap fun a ↦ if p a then some (f a) else none) =
      (l.filter fun a ↦ decide (p a)).map f := by
  induction l with
  | nil => rfl
  | cons a ls ih => by_cases ha : p a <;> simp [ha, ih]

private lemma unshuffleHom_single_list (R : Type*) [CommRing R] {n q : ℕ} (l : List (Fin n)) :
    unshuffleHom R n q (MonoidAlgebra.single (FreeMonoid.ofList l) 1) =
      ∑ c : Fin l.length → Fin q, MonoidAlgebra.single
        (fun j ↦ FreeMonoid.ofList ((List.finRange l.length).filterMap
          fun k ↦ if c k = j then some (l.get k) else none)) (1 : R) := by
  induction l using List.reverseRecOn with
  | nil => simp [← MonoidAlgebra.one_def]; rfl
  | append_singleton l a ih =>
    have hmul : MonoidAlgebra.single (FreeMonoid.ofList (l ++ [a])) (1 : R) =
        MonoidAlgebra.single (FreeMonoid.ofList l) (1 : R) * wordGen R a := by
      rw [wordGen_def, MonoidAlgebra.single_mul_single, one_mul, FreeMonoid.ofList_append,
        FreeMonoid.ofList_singleton]
    rw [hmul, map_mul, ih, unshuffleHom_wordGen, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
    let e : (Fin l.length → Fin q) × Fin q ≃ (Fin (l ++ [a]).length → Fin q) :=
      { toFun := fun p k ↦ if hk : k.val < l.length then p.1 ⟨k.val, hk⟩ else p.2
        invFun := fun c' ↦ (fun k ↦ c' ⟨k.val, by simp⟩, c' ⟨l.length, by simp⟩)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun k ↦ by simp [k.isLt]) (by simp)
        right_inv := fun c' ↦ funext fun k ↦ by
          dsimp only; split_ifs with hk
          · rfl
          · have hk_lt : k.val < l.length + 1 := by simpa using k.isLt
            exact congrArg c' (Fin.ext (by dsimp; omega)) }
    rw [← Fintype.sum_prod_type']
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨c, j₀⟩ _ ↦ ?_
    congr 1; funext j
    have hfr : List.finRange (l ++ [a]).length =
        (List.finRange l.length).map (fun k : Fin l.length ↦ ⟨k.val, by simp⟩) ++
          [⟨l.length, by simp⟩] := by
      refine List.ext_get (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.get_eq_getElem, List.getElem_finRange, List.length_append,
        List.length_singleton, List.length_finRange] at hi₁ ⊢
      by_cases hil : i < l.length
      · rw [List.getElem_append_left (by simpa using hil), List.getElem_map]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp [show i = l.length by omega]
    rw [hfr, List.filterMap_append, List.filterMap_map]
    have hpref : ((fun k : Fin (l ++ [a]).length ↦
          if e (c, j₀) k = j then some ((l ++ [a]).get k) else none) ∘
          fun k : Fin l.length ↦ ⟨k.val, by simp⟩) =
        fun k : Fin l.length ↦ if c k = j then some (l.get k) else none := by
      funext k; simp [Function.comp_apply, e, k.isLt, List.getElem_append_left k.isLt]
    rw [hpref]
    by_cases hj : j₀ = j
    · subst hj; simp [e, FreeMonoid.ofList_append, Pi.mulSingle_eq_same]
    · simp [e, hj]

private lemma perm_cast_embedding_inv {n : ℕ} {γ : Composition n} {j : Fin γ.length}
    {x : Fin n} (hx : γ.index x = j) :
    γ.embedding j (Fin.cast (congrArg γ.blocksFun hx) (γ.invEmbedding x)) = x := by
  have h : ∀ (j' : Fin γ.length) (hj : j' = j) (t : Fin (γ.blocksFun j')),
      γ.embedding j (Fin.cast (congrArg γ.blocksFun hj) t) = γ.embedding j' t := by
    rintro _ rfl t; rfl
  rw [h _ hx, γ.embedding_comp_inv]

private lemma incBlocks_coloring_bijective {n m : ℕ} (γ : Composition n) (hw : m = n) :
    let P := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
      ∀ j : Fin γ.length, StrictMono (fun t : Fin (γ.blocksFun j) ↦ σ (γ.embedding j t)))
    let C := Finset.univ.filter (fun c : Fin m → Fin γ.length ↦
      ∀ j : Fin γ.length, (Finset.univ.filter fun k ↦ c k = j).card = γ.blocksFun j)
    ∃ e : P ≃ C, ∀ σ : P, (e σ).1 = fun k ↦ γ.index (σ.1⁻¹ (k.cast hw)) := by
  subst hw; classical
  let P := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦
    ∀ j : Fin γ.length, StrictMono (fun t : Fin (γ.blocksFun j) ↦ σ (γ.embedding j t)))
  let C := Finset.univ.filter (fun c : Fin m → Fin γ.length ↦
    ∀ j : Fin γ.length, (Finset.univ.filter fun k ↦ c k = j).card = γ.blocksFun j)
  let toC : Equiv.Perm (Fin m) → (Fin m → Fin γ.length) := fun σ k ↦ γ.index (σ⁻¹ k)
  have hmemC : ∀ σ ∈ P, toC σ ∈ C := fun σ _ ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun j ↦ (Finset.card_bij
      (fun k hk ↦ Fin.cast (congrArg γ.blocksFun (Finset.mem_filter.mp hk).2)
        (γ.invEmbedding (σ⁻¹ k)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ σ⁻¹.injective <| by
        rw [← perm_cast_embedding_inv (Finset.mem_filter.mp hk₁).2,
          ← perm_cast_embedding_inv (Finset.mem_filter.mp hk₂).2, heq])
      (fun t _ ↦ ⟨σ (γ.embedding j t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Fin.ext (by simp)⟩)).trans (by simp)⟩
  let e : P → C := fun σ ↦ ⟨toC σ.1, hmemC σ.1 σ.2⟩
  have he_inj : Function.Injective e := by
    rintro ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ heq; apply Subtype.ext
    have hce : toC σ₁ = toC σ₂ := congrArg Subtype.val heq
    have hP₁ := (Finset.mem_filter.mp hσ₁).2; have hP₂ := (Finset.mem_filter.mp hσ₂).2
    have hsub : ∀ (τ₁ τ₂ : Equiv.Perm (Fin m)), toC τ₁ = toC τ₂ → ∀ j : Fin γ.length,
        Finset.univ.image (fun t : Fin (γ.blocksFun j) ↦ τ₁ (γ.embedding j t)) ⊆
        Finset.univ.image (fun t : Fin (γ.blocksFun j) ↦ τ₂ (γ.embedding j t)) :=
      fun τ₁ τ₂ hτ j x hx ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
        have hidx : γ.index (τ₂⁻¹ (τ₁ (γ.embedding j t))) = j :=
          (congrFun hτ _).symm.trans (by simp [toC])
        exact Finset.mem_image.mpr
          ⟨Fin.cast (congrArg γ.blocksFun hidx) (γ.invEmbedding (τ₂⁻¹ (τ₁ (γ.embedding j t)))),
            Finset.mem_univ _, by rw [perm_cast_embedding_inv hidx]; simp⟩
    have hblock : ∀ j t, σ₁ (γ.embedding j t) = σ₂ (γ.embedding j t) := fun j t ↦ by
      have himg := Finset.Subset.antisymm (hsub σ₁ σ₂ hce j) (hsub σ₂ σ₁ hce.symm j)
      have hs1 : (Finset.univ.image fun u ↦ σ₁ (γ.embedding j u)).card = γ.blocksFun j := by
        rw [card_image_of_injective _ (hP₁ j).injective, card_univ, Fintype.card_fin]
      have hu1 := Finset.orderEmbOfFin_unique hs1
        (fun u ↦ Finset.mem_image_of_mem _ (Finset.mem_univ u)) (hP₁ j)
      have hu2 := Finset.orderEmbOfFin_unique hs1
        (fun u ↦ himg.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u)) (hP₂ j)
      exact congrFun (hu1.trans hu2.symm) t
    exact Equiv.ext fun x ↦ by rw [← γ.embedding_comp_inv x]; exact hblock _ _
  have he_surj : Function.Surjective e := by
    rintro ⟨c, hc⟩
    have hc' := (Finset.mem_filter.mp hc).2
    let s : Fin γ.length → Finset (Fin m) := fun j ↦ Finset.univ.filter (fun k ↦ c k = j)
    let embFib : ∀ j : Fin γ.length, Fin (γ.blocksFun j) → Fin m :=
      fun j t ↦ (s j).orderEmbOfFin (hc' j) t
    have hembFib_mem : ∀ j t, c (embFib j t) = j := fun j t ↦
      (Finset.mem_filter.mp ((s j).orderEmbOfFin_mem (hc' j) t)).2
    let σ_fun : Fin m → Fin m := fun x ↦ embFib (γ.index x) (γ.invEmbedding x)
    have hσ_inj : Function.Injective σ_fun := fun x₁ x₂ heq ↦ by
      have hidx : γ.index x₁ = γ.index x₂ := by
        rw [← hembFib_mem (γ.index x₁) (γ.invEmbedding x₁),
          ← hembFib_mem (γ.index x₂) (γ.invEmbedding x₂)]; exact congrArg c heq
      have aux : ∀ (j₁ j₂ : Fin γ.length) (hj : j₁ = j₂) (t : Fin (γ.blocksFun j₂)),
          embFib j₁ (Fin.cast (congrArg γ.blocksFun hj.symm) t) = embFib j₂ t := by
        rintro _ _ rfl _; rfl
      have ht_eq := ((s (γ.index x₁)).orderEmbOfFin (hc' (γ.index x₁))).injective
        (heq.trans (aux _ _ hidx _).symm)
      rw [← γ.embedding_comp_inv x₁, ht_eq, perm_cast_embedding_inv hidx.symm]
    let σ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
    have hfib : ∀ j (t : Fin (γ.blocksFun j)),
        embFib (γ.index (γ.embedding j t)) (γ.invEmbedding (γ.embedding j t)) = embFib j t :=
      fun j t ↦ by
        have aux : ∀ (j' : Fin γ.length) (_ : j' = j) (u : Fin (γ.blocksFun j')),
            u.val = t.val → embFib j' u = embFib j t := by
          rintro _ rfl u hu; exact congrArg (embFib _) (Fin.ext hu)
        exact aux _ (γ.index_embedding j t) _ (γ.invEmbedding_comp j t)
    have hσ_mem : σ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j t₁ t₂ ht ↦ by
      change embFib _ _ < embFib _ _; rw [hfib j t₁, hfib j t₂]
      exact ((s j).orderEmbOfFin (hc' j)).strictMono ht⟩
    refine ⟨⟨σ, hσ_mem⟩, Subtype.ext (funext fun k ↦ ?_)⟩
    change γ.index (σ⁻¹ k) = c k
    let k_sub : s (c k) := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let t₀ : Fin (γ.blocksFun (c k)) := ((s (c k)).orderIsoOfFin (hc' (c k))).symm k_sub
    have h_eq : σ (γ.embedding (c k) t₀) = k := by
      change embFib _ _ = k; rw [hfib (c k) t₀]
      exact congrArg Subtype.val (((s (c k)).orderIsoOfFin (hc' (c k))).apply_symm_apply k_sub)
    rw [show σ⁻¹ k = γ.embedding (c k) t₀ from σ.injective (by simp [h_eq]), γ.index_embedding]
  exact ⟨Equiv.ofBijective e ⟨he_inj, he_surj⟩, fun _ ↦ rfl⟩

private lemma filterMap_blocks_eq_permActWord {n : ℕ} (γ : Composition n) {w : FreeMonoid (Fin n)}
    (hw : w.toList.length = n) {σ : Equiv.Perm (Fin n)}
    (hP_σ : ∀ j : Fin γ.length, StrictMono (fun t : Fin (γ.blocksFun j) ↦ σ (γ.embedding j t))) :
    ((List.finRange γ.length).map fun j ↦
      FreeMonoid.ofList ((List.finRange w.toList.length).filterMap
        fun k ↦ if γ.index (σ⁻¹ (k.cast hw)) = j then some (w.toList.get k) else none)).prod =
      permActWord w σ := by
  let toC : Fin w.toList.length → Fin γ.length := fun k ↦ γ.index (σ⁻¹ (k.cast hw))
  apply FreeMonoid.ext
  conv_lhs => rw [FreeMonoid.toList_prod, List.map_map]
  conv_rhs => rw [permActWord_of_length hw, FreeMonoid.toList_ofList]
  let big := List.ofFn (fun x : Fin n ↦ w.toList.get ((σ x).cast hw.symm))
  have hsum_big : γ.blocks.sum = big.length := γ.blocks_sum.trans List.length_ofFn.symm
  have hmap_split : big.splitWrtComposition γ = (List.finRange γ.length).map fun j ↦
      List.ofFn fun t : Fin (γ.blocksFun j) ↦
        w.toList.get ((σ (γ.embedding j t)).cast hw.symm) := by
    refine List.ext_get (by simp) fun idx h1 h2 ↦ ?_
    have hidx : idx < γ.length := by simpa using h1
    have hlen_s : (big.splitWrtComposition γ)[idx].length = γ.blocksFun ⟨idx, hidx⟩ := by
      have hml := List.getElem_of_eq (List.map_length_splitWrtCompositionAux hsum_big.le)
        (by simpa [List.splitWrtComposition] using h1)
      simpa [List.splitWrtComposition, Composition.blocksFun] using hml
    simp only [List.get_eq_getElem]; rw [big.getElem_splitWrtComposition γ idx h1] at hlen_s ⊢
    refine List.ext_get (by simpa using hlen_s) fun t ht1 ht2 ↦ ?_
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange,
      List.getElem_drop, List.getElem_take, List.getElem_ofFn, big]
    congr 2; exact Fin.ext (congrArg (Fin.val ∘ σ) (Fin.ext (by simp)))
  change ((List.finRange γ.length).map _).flatten = big
  rw [← List.flatten_splitWrtCompositionAux hsum_big]
  change _ = (big.splitWrtComposition γ).flatten; rw [hmap_split]
  congr 1; refine List.map_congr_left fun j _ ↦ ?_
  dsimp only [Function.comp_apply, FreeMonoid.toList_ofList]
  have hpair : ((List.finRange w.toList.length).filter fun k ↦ decide (toC k = j)) =
      List.ofFn (fun t : Fin (γ.blocksFun j) ↦ (σ (γ.embedding j t)).cast hw.symm) := by
    have hnod1 := (List.nodup_finRange w.toList.length).filter (fun k ↦ decide (toC k = j))
    have hnod2 : (List.ofFn (fun t : Fin (γ.blocksFun j) ↦
        (σ (γ.embedding j t)).cast hw.symm)).Nodup :=
      List.nodup_ofFn.mpr fun t₁ t₂ heq ↦
        (γ.embedding j).injective (σ.injective (Fin.ext (by simpa using congrArg Fin.val heq)))
    have hperm_f : ((List.finRange w.toList.length).filter fun k ↦ decide (toC k = j)).Perm
        (List.ofFn (fun t : Fin (γ.blocksFun j) ↦ (σ (γ.embedding j t)).cast hw.symm)) := by
      rw [List.perm_ext_iff_of_nodup hnod1 hnod2]; intro k
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        List.mem_ofFn, toC]
      refine ⟨fun hk ↦ ⟨(γ.invEmbedding (σ⁻¹ (k.cast hw))).cast (congrArg _ hk), ?_⟩,
        fun ⟨t, ht⟩ ↦ ?_⟩
      · apply Fin.ext; dsimp only [Fin.val_cast]; rw [perm_cast_embedding_inv hk]; simp
      · subst ht; simp [show ((σ (γ.embedding j t)).cast hw.symm).cast hw =
          σ (γ.embedding j t) from Fin.ext rfl]
    exact hperm_f.eq_of_pairwise'
      (((List.pairwise_lt_finRange w.toList.length).filter _).imp fun h ↦ h.le)
      ((List.pairwise_ofFn.mpr fun t₁ t₂ ht ↦ show (σ (γ.embedding j t₁)).cast hw.symm <
        (σ (γ.embedding j t₂)).cast hw.symm from Fin.lt_def.mpr (hP_σ j ht)).imp fun h ↦ h.le)
  change ((List.finRange w.toList.length).filterMap
      fun k ↦ if toC k = j then some (w.toList.get k) else none) = _
  rw [filterMap_ite_eq_map_filter (fun k ↦ toC k = j) w.toList.get, hpair, List.map_ofFn]; rfl

private lemma projMul_unshuffle_single_len {R : Type*} [CommRing R] {n : ℕ} (γ : Composition n)
    {w : FreeMonoid (Fin n)} (hw : w.toList.length = n) :
    projMul R γ (unshuffleHom R n γ.length (MonoidAlgebra.single w 1)) =
      rightAct R (MonoidAlgebra.single w 1)
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          ∀ j : Fin γ.length, StrictMono (fun t : Fin (γ.blocksFun j) ↦ σ (γ.embedding j t))),
          MonoidAlgebra.single σ 1) := by
  classical
  let P := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
    ∀ j : Fin γ.length, StrictMono (fun t : Fin (γ.blocksFun j) ↦ σ (γ.embedding j t)))
  let C := Finset.univ.filter (fun c : Fin w.toList.length → Fin γ.length ↦
    ∀ j : Fin γ.length, (Finset.univ.filter fun k ↦ c k = j).card = γ.blocksFun j)
  rw [rightAct_sum_right]; simp_rw [rightAct_single_one, rightActPerm_single_of_length R _ hw]
  conv_lhs => rw [← FreeMonoid.ofList_toList w, unshuffleHom_single_list]
  rw [map_sum]
  have hlen_fm : ∀ (c : Fin w.toList.length → Fin γ.length) (j : Fin γ.length),
      ((List.finRange w.toList.length).filterMap
        fun k ↦ if c k = j then some (w.toList.get k) else none).length =
      (Finset.univ.filter fun k ↦ c k = j).card := fun c j ↦ by
    rw [filterMap_ite_eq_map_filter (fun k ↦ c k = j) w.toList.get, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange w.toList.length).filter _)]
    congr 1; ext k; simp
  rw [← Finset.sum_filter_of_ne (p := fun c ↦ c ∈ C) (s := Finset.univ)]
  swap
  · intro c _ hne; by_contra hc_not; rw [Finset.mem_filter] at hc_not
    exact hne (projMul_single_of_ne R (fun hall ↦ hc_not ⟨Finset.mem_univ c, fun j ↦ by
      have hj := hall j; rwa [FreeMonoid.toList_ofList, hlen_fm] at hj⟩) 1)
  have hC_eq : Finset.univ.filter (fun c ↦ c ∈ C) = C := by ext c; simp
  rw [Finset.sum_congr hC_eq fun c hc ↦ projMul_single_of_eq R (fun j ↦ by
    rw [FreeMonoid.toList_ofList, hlen_fm]; exact (Finset.mem_filter.mp hc).2 j) 1]
  obtain ⟨eEquiv, he_val⟩ := incBlocks_coloring_bijective γ hw
  rw [← Finset.sum_coe_sort P, ← Finset.sum_coe_sort C, ← eEquiv.sum_comp]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [he_val σ, filterMap_blocks_eq_permActWord γ hw (Finset.mem_filter.mp σ.2).2]

/-- For any `f` homogeneous of degree `n`, projecting `unshuffleHom R n γ.length f` onto
multidegree `γ` and multiplying factors agrees with `rightAct R f (∑ σ, single σ 1)` summed
over permutations `σ` strictly increasing on every `γ`-block. -/
theorem projMul_unshuffleHom_eq_rightAct (R : Type*) [CommRing R] {n : ℕ} (γ : Composition n)
    {f : MonoidAlgebra R (FreeMonoid (Fin n))}
    (hf : ∀ w ∈ f.coeff.support, w.toList.length = n) :
    projMul R γ (unshuffleHom R n γ.length f) =
      rightAct R f (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin γ.length, StrictMono (fun t : Fin (γ.blocksFun j) ↦ σ (γ.embedding j t))),
        MonoidAlgebra.single σ 1) := by
  conv_lhs => rw [← f.sum_coeff_single, Finsupp.sum, map_sum, map_sum]
  conv_rhs => rw [← f.sum_coeff_single, Finsupp.sum, rightAct_sum_left]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hsm : MonoidAlgebra.single w (f.coeff w) = f.coeff w • MonoidAlgebra.single w (1 : R) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsm, map_smul, map_smul, rightAct_smul_left, projMul_unshuffle_single_len γ (hf w hw)]

end ProjectionAndPartitions

/-! ### Reutenauer's action formula for primitive products and Dynkin products -/

section ReutenauerTheorem

private lemma finRange_prod_sum {A : Type*} [Semiring A] :
    ∀ (m : ℕ) (κ : Fin m → Type*) [∀ j, Fintype (κ j)] (F : ∀ j : Fin m, κ j → A),
    ((List.finRange m).map fun j ↦ ∑ x : κ j, F j x).prod =
      ∑ u : (∀ j : Fin m, κ j), ((List.finRange m).map fun j ↦ F j (u j)).prod
  | 0, _, _, _ => by simp
  | m + 1, κ, _, F => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have ih := finRange_prod_sum m (fun j ↦ κ j.succ) (fun j x ↦ F j.succ x)
    rw [show List.map ((fun j ↦ ∑ x : κ j, F j x) ∘ Fin.succ) (List.finRange m) =
        (List.finRange m).map (fun j ↦ ∑ x : κ j.succ, F j.succ x) from rfl, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let e : κ 0 × (∀ j : Fin m, κ j.succ) ≃ (∀ j : Fin (m + 1), κ j) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun u ↦ (u 0, fun j ↦ u j.succ)
        left_inv := fun ⟨x, u⟩ ↦ Prod.ext (Fin.cons_zero x u) (funext (Fin.cons_succ x u))
        right_inv := fun u ↦
          funext fun j ↦ Fin.cases (Fin.cons_zero _ _) (fun i ↦ Fin.cons_succ _ _ i) j }
    rw [← Fintype.sum_prod_type']
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨x, u⟩ _ ↦ ?_
    rw [List.map_cons, List.prod_cons, List.map_map]; simp [e, Function.comp_def]

private lemma list_prod_single {R M : Type*} [CommSemiring R] [Monoid M] {ι : Type*}
    (ls : List ι) (w : ι → M) (r : ι → R) :
    (ls.map fun i ↦ MonoidAlgebra.single (w i) (r i)).prod =
      MonoidAlgebra.single (ls.map w).prod (ls.map r).prod := by
  induction ls with
  | nil => simp [MonoidAlgebra.one_def]
  | cons i ls ih => simp [List.map_cons, List.prod_cons, ih, MonoidAlgebra.single_mul_single]

private lemma finRange_prod_mulSingle {M : Type*} [Monoid M] {q : ℕ} (u : Fin q → M) :
    ((List.finRange q).map fun j ↦ Pi.mulSingle j (u j)).prod = u := by
  have hsub : ∀ (js : List (Fin q)), js.Nodup → ∀ k : Fin q,
      (js.map fun j ↦ Pi.mulSingle j (u j)).prod k = if k ∈ js then u k else 1 := by
    intro js hnod k; induction js with
    | nil => simp
    | cons j₀ js ih =>
      rw [List.nodup_cons] at hnod; rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hnod.2]
      by_cases hk : k = j₀
      · subst hk; simp [hnod.1]
      · simp [hk]
  funext k; simpa [List.mem_finRange k] using hsub (List.finRange q) (List.nodup_finRange q) k

private lemma prod_slotEmbed_eq_projMul {R : Type*} [CommRing R] {n : ℕ} (γ : Composition n)
    (g : Fin γ.length → MonoidAlgebra R (FreeMonoid (Fin n))) (d : Fin γ.length → ℕ)
    (hg : ∀ j (w : FreeMonoid (Fin n)), w ∈ (g j).coeff.support → w.toList.length = d j) :
    projMul R γ ((List.finRange γ.length).map fun j ↦ slotEmbed R n γ.length j (g j)).prod =
      if ∀ j, d j = γ.blocksFun j then ((List.finRange γ.length).map g).prod else 0 := by
  classical
  have hg_sum : ∀ j, g j =
      ∑ w : ↥((g j).coeff.support), MonoidAlgebra.single w.1 ((g j).coeff w.1) := fun j ↦ by
    conv_lhs => rw [← (g j).sum_coeff_single, Finsupp.sum, ← Finset.sum_coe_sort]
  have hslot_sum : ∀ j, slotEmbed R n γ.length j (g j) = ∑ w : ↥((g j).coeff.support),
      MonoidAlgebra.single (Pi.mulSingle j w.1) ((g j).coeff w.1) := fun j ↦ by
    conv_lhs => rw [hg_sum j, map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ slotEmbed_single R n γ.length j w.1 _
  have hprod_slot : ((List.finRange γ.length).map fun j ↦ slotEmbed R n γ.length j (g j)).prod =
      ∑ u : (∀ j, ↥((g j).coeff.support)), MonoidAlgebra.single (fun j ↦ (u j).1)
        ((List.finRange γ.length).map fun j ↦ (g j).coeff (u j).1).prod := by
    simp_rw [hslot_sum]; rw [finRange_prod_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [list_prod_single, finRange_prod_mulSingle]
  have hprod_g : ((List.finRange γ.length).map g).prod = ∑ u : (∀ j, ↥((g j).coeff.support)),
      MonoidAlgebra.single ((List.finRange γ.length).map fun j ↦ (u j).1).prod
        ((List.finRange γ.length).map fun j ↦ (g j).coeff (u j).1).prod := by
    conv_lhs => rw [show List.map g (List.finRange γ.length) = (List.finRange γ.length).map
      (fun j ↦ ∑ w : ↥((g j).coeff.support), MonoidAlgebra.single w.1 ((g j).coeff w.1)) from
      List.map_congr_left fun j _ ↦ hg_sum j]
    rw [finRange_prod_sum]; exact Finset.sum_congr rfl fun u _ ↦ list_prod_single _ _ _
  rw [hprod_slot, map_sum]
  by_cases hd : ∀ j, d j = γ.blocksFun j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), hprod_g]
    exact Finset.sum_congr rfl fun u _ ↦ projMul_single_of_eq R
      (fun j ↦ by rw [hg j (u j).1 (u j).2, hd j]) _
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd), Finset.sum_eq_zero]
    exact fun u _ ↦ projMul_single_of_ne R
      (fun hall ↦ hd fun j ↦ (hg j (u j).1 (u j).2).symm.trans (hall j)) _

private lemma length_eq_of_mem_support_prod_family {R : Type*} [Ring R] {n m : ℕ}
    (P : Fin m → MonoidAlgebra R (FreeMonoid (Fin n))) (d : Fin m → ℕ)
    (hlen : ∀ i, ∀ w ∈ (P i).coeff.support, w.toList.length = d i) (ls : List (Fin m)) :
    ∀ w ∈ (ls.map P).prod.coeff.support, w.toList.length = (ls.map d).sum := by
  classical
  induction ls with
  | nil =>
    intro w hw; simp only [List.map_nil, List.prod_nil] at hw
    have hw1 := MonoidAlgebra.support_coeff_one_subset hw; rw [Finset.mem_one] at hw1; simp [hw1]
  | cons i ls ih =>
    intro w hw; simp only [List.map_cons, List.prod_cons, List.sum_cons] at hw ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hw)
    rw [FreeMonoid.toList_mul, List.length_append, hlen i u hu, ih v hv]

private lemma collect_slotEmbed_prod {R : Type*} [CommRing R] {n m q : ℕ}
    (P : Fin m → MonoidAlgebra R (FreeMonoid (Fin n))) (c : Fin m → Fin q) :
    ((List.finRange m).map fun i ↦ slotEmbed R n q (c i) (P i)).prod =
      ((List.finRange q).map fun j ↦ slotEmbed R n q j
        ((((Finset.univ.filter fun i ↦ c i = j).sort (· ≤ ·)).map P).prod)).prod := by
  have hcollect : ∀ (ls : List (Fin m)),
      (ls.map fun i ↦ slotEmbed R n q (c i) (P i)).prod =
      ((List.finRange q).map fun j ↦
        slotEmbed R n q j (((ls.filter fun i ↦ decide (c i = j)).map P).prod)).prod := by
    intro ls; induction ls with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.filter_nil, map_one]
      exact (List.prod_eq_one (by simp)).symm
    | cons i ls ih =>
      rw [List.map_cons, List.prod_cons, ih]
      have hinsert : ∀ j₀ (js : List (Fin q)), j₀ ∈ js → js.Pairwise (· < ·) →
          slotEmbed R n q j₀ (P i) * (js.map fun j ↦ slotEmbed R n q j
            (((ls.filter fun i' ↦ decide (c i' = j)).map P).prod)).prod =
          (js.map fun j ↦ slotEmbed R n q j
            (if j = j₀ then P i * ((ls.filter fun i' ↦ decide (c i' = j)).map P).prod
              else ((ls.filter fun i' ↦ decide (c i' = j)).map P).prod)).prod := by
        intro j₀ js hmem hjp; induction js with
        | nil => exact absurd hmem List.not_mem_nil
        | cons j₁ js ih_js =>
          rw [List.pairwise_cons] at hjp
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have hjs_eq : (js.map fun j ↦ slotEmbed R n q j
                (if j = j₀ then P i * ((ls.filter fun i' ↦ decide (c i' = j)).map P).prod
                  else ((ls.filter fun i' ↦ decide (c i' = j)).map P).prod)) =
                (js.map fun j ↦ slotEmbed R n q j
                  (((ls.filter fun i' ↦ decide (c i' = j)).map P).prod)) :=
              List.map_congr_left fun j hj ↦ by simp [(hjp.1 j hj).ne.symm]
            rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_mul, mul_assoc, hjs_eq]
          · have hne : j₁ ≠ j₀ := (hjp.1 j₀ hmem').ne
            rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ← mul_assoc,
              (slotEmbed_commute R n q hne.symm _ _).eq, mul_assoc, ih_js hmem' hjp.2]
      rw [hinsert (c i) (List.finRange q) (List.mem_finRange _) (List.pairwise_lt_finRange _)]
      congr 1; refine List.map_congr_left fun j _ ↦ ?_; congr 1
      by_cases hj : c i = j
      · subst hj; simp
      · simp [hj, Ne.symm hj]
  rw [hcollect (List.finRange m)]; congr 1; refine List.map_congr_left fun j _ ↦ ?_; congr 3
  have hnod1 := (List.nodup_finRange m).filter (fun i ↦ decide (c i = j))
  have hnod2 := (Finset.univ.filter fun i ↦ c i = j).sort_nodup (· ≤ ·)
  have hperm_f : ((List.finRange m).filter fun i ↦ decide (c i = j)).Perm
      ((Finset.univ.filter fun i ↦ c i = j).sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup hnod1 hnod2]; intro i; simp [List.mem_finRange]
  exact hperm_f.eq_of_pairwise'
    (((List.pairwise_lt_finRange m).filter _).imp fun h ↦ h.le)
    ((Finset.univ.filter fun i ↦ c i = j).sortedLT_sort.pairwise.imp fun h ↦ h.le)

/-- **Reutenauer's primitive-product action theorem**:
for any `CommRing R`, compositions `β γ : Composition n`, and family
`P : Fin β.length → MonoidAlgebra R (FreeMonoid (Fin n))` of `γ.length`-fold multi-primitive
elements homogeneous of degrees `β.blocksFun i`, the right action on `∏ i, P i` of the sum of
all permutations strictly increasing on every `γ`-block expands over all
`T : OrderedBlockPartition β γ` as `∑ T, ∏ j, ∏_{i ∈ T_j} P i`. -/
theorem multiPrimitiveProd_rightAct_incBlocks (R : Type*) [CommRing R] {n : ℕ}
    (β γ : Composition n) (P : Fin β.length → MonoidAlgebra R (FreeMonoid (Fin n)))
    (hprim : ∀ i, IsMultiPrimitive R (q := γ.length) (P i))
    (hlen : ∀ i, ∀ w ∈ (P i).coeff.support, w.toList.length = β.blocksFun i) :
    rightAct R (((List.finRange β.length).map P).prod)
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin γ.length, StrictMono (fun t : Fin (γ.blocksFun j) ↦ σ (γ.embedding j t))),
        MonoidAlgebra.single σ 1) =
      ∑ T : OrderedBlockPartition β γ, ((List.finRange γ.length).map fun j ↦
        (((T.blocks j).sort (· ≤ ·)).map P).prod).prod := by
  classical
  have hhom : ∀ w ∈ ((List.finRange β.length).map P).prod.coeff.support, w.toList.length = n := by
    intro w hw
    have hw' := length_eq_of_mem_support_prod_family P β.blocksFun hlen (List.finRange β.length)
      w hw
    simpa [← List.ofFn_eq_map, List.sum_ofFn, β.sum_blocksFun] using hw'
  rw [← projMul_unshuffleHom_eq_rightAct R γ hhom]
  have hmap_unsh : unshuffleHom R n γ.length ((List.finRange β.length).map P).prod =
      ((List.finRange β.length).map fun i ↦
        ∑ j : Fin γ.length, slotEmbed R n γ.length j (P i)).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod
      (List.map_congr_left fun i _ ↦ (isMultiPrimitive_def R (P i)).mp (hprim i))
  rw [hmap_unsh, finRange_prod_sum, map_sum]; simp_rw [collect_slotEmbed_prod P]
  have hterm_proj : ∀ c : Fin β.length → Fin γ.length,
      projMul R γ ((List.finRange γ.length).map fun j ↦ slotEmbed R n γ.length j
        ((((Finset.univ.filter fun i ↦ c i = j).sort (· ≤ ·)).map P).prod)).prod =
      if ∀ j, ∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), β.blocksFun i = γ.blocksFun j then
        ((List.finRange γ.length).map fun j ↦
          ((((Finset.univ.filter fun i ↦ c i = j).sort (· ≤ ·)).map P).prod)).prod
      else 0 := fun c ↦
    prod_slotEmbed_eq_projMul γ
      (fun j ↦ (((Finset.univ.filter fun i ↦ c i = j).sort (· ≤ ·)).map P).prod)
      (fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), β.blocksFun i) fun j w hw ↦ by
        have hl := length_eq_of_mem_support_prod_family P β.blocksFun hlen
          ((Finset.univ.filter fun i ↦ c i = j).sort (· ≤ ·)) w hw
        rw [hl, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
  simp_rw [hterm_proj]
  let C_part := Finset.univ.filter fun c : Fin β.length → Fin γ.length ↦
    ∀ j, ∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), β.blocksFun i = γ.blocksFun j
  rw [← Finset.sum_filter_of_ne (p := fun c ↦ c ∈ C_part) (s := Finset.univ)]
  swap
  · intro c _ hne; by_contra hnot; rw [Finset.mem_filter] at hnot
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd ⟨Finset.mem_univ c, h⟩ hnot)] at hne
    exact absurd rfl hne
  have hC_eq : Finset.univ.filter (fun c ↦ c ∈ C_part) = C_part := by ext c; simp
  rw [Finset.sum_congr hC_eq fun c hc ↦
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hc).2 h)]
  let φ : C_part → OrderedBlockPartition β γ := fun ⟨c, hc⟩ ↦
    { blocks := fun j ↦ Finset.univ.filter fun i ↦ c i = j
      disjoint' := fun _ _ hne ↦ Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
        hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
      cover' := by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
          iff_true]; exact ⟨c i, rfl⟩
      sum_blocksFun' := (Finset.mem_filter.mp hc).2 }
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, fun T ↦ ?_⟩
    · rintro ⟨c₁, hc₁⟩ ⟨c₂, _⟩ heq; apply Subtype.ext; funext i
      have hi1 : i ∈ (φ ⟨c₁, hc₁⟩).blocks (c₁ i) := by simp [φ]
      rw [congrArg (fun T : OrderedBlockPartition β γ ↦ T.blocks (c₁ i)) heq] at hi1
      exact (Finset.mem_filter.mp hi1).2.symm
    · have hex : ∀ i : Fin β.length, ∃ j : Fin γ.length, i ∈ T.blocks j := fun i ↦ by
        have hi : i ∈ Finset.univ.biUnion T.blocks := by rw [T.cover']; exact Finset.mem_univ i
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi; exact ⟨j, hj⟩
      let c : Fin β.length → Fin γ.length := fun i ↦ (hex i).choose
      have hc_iff : ∀ j i, c i = j ↔ i ∈ T.blocks j := fun j i ↦
        ⟨fun h ↦ h ▸ (hex i).choose_spec, fun hi ↦ by
          by_contra hne
          exact Finset.disjoint_left.mp (T.disjoint' hne) (hex i).choose_spec hi⟩
      have hc_mem : c ∈ C_part := Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun j ↦ by
        rw [show Finset.univ.filter (fun i ↦ c i = j) = T.blocks j by ext i; simp [hc_iff j i]]
        exact T.sum_blocksFun' j⟩
      exact ⟨⟨c, hc_mem⟩, by ext j i; simp [φ, hc_iff j i]⟩
  rw [← Finset.sum_coe_sort C_part]
  exact (Equiv.ofBijective φ hφ_bij).sum_comp fun T : OrderedBlockPartition β γ ↦
    ((List.finRange γ.length).map fun j ↦ (((T.blocks j).sort (· ≤ ·)).map P).prod).prod

/-- **Reutenauer's action formula for block Dynkin products**:
for any `CommRing R`, `n : ℕ`, and compositions `β γ : Composition n`, the right action on
`dynkinProd R β` of the sum of permutations strictly increasing on every `γ`-block expands over
all `T : OrderedBlockPartition β γ` as `∑ T, ∏ j, dynkinSubsetProd R β (T.blocks j)`. -/
theorem dynkinProd_rightAct_incBlocks (R : Type*) [CommRing R] {n : ℕ} (β γ : Composition n) :
    rightAct R (dynkinProd R β)
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin γ.length, StrictMono (fun t : Fin (γ.blocksFun j) ↦ σ (γ.embedding j t))),
        MonoidAlgebra.single σ 1) =
      ∑ T : OrderedBlockPartition β γ,
        ((List.finRange γ.length).map fun j ↦ dynkinSubsetProd R β (T.blocks j)).prod := by
  rw [dynkinProd_def, multiPrimitiveProd_rightAct_incBlocks R β γ
    (fun i ↦ dynkinElem R (Finset.univ.image (β.embedding i)))
    (fun i ↦ isMultiPrimitive_dynkinElem R γ.length _)
    (fun i w hw ↦ by
      have hl := length_eq_of_mem_support_dynkinElem hw
      rwa [Finset.card_image_of_injective _ (β.embedding i).injective, Finset.card_univ,
        Fintype.card_fin] at hl)]
  refine Finset.sum_congr rfl fun T _ ↦ congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
  rw [dynkinSubsetProd_def]

end ReutenauerTheorem

end DescentAlgebra
