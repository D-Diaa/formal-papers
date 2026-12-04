module

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.CentralSet.OrderedWord
public import PaperLib.Combinatorics.Ramsey.PolynomialIP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Strong Central Sets, C-Sets, and Polynomial IP Recurrence

Develops $K(\beta S) \subseteq CR(S) \subseteq J(S)$, the De--Hindman--Strauss Strong Central
Sets Theorem in arbitrary and commutative semigroups (`Set.IsCentralSet.strongCentral`,
`Set.IsAddCentralSet.strongAddCentral`), $C$-sets (`Set.IsCSet`), the Hindman--Strauss
finite-product theorem (`Set.IsCentralSet.exists_fp_combWord_le`), $\mathbb{N}_+ \to \mathbb{Z}$
central transport (`Set.isAddCentralSet_coe_int_of_pnat`), multidimensional polynomial IP
recurrence for additively piecewise syndetic and additively central sets, and concrete
noncommutative (`FreeGroup (Fin 2)`) and additive (`ℤ`) witnesses in Lean with standard Lean
axioms.

## Main declarations

- `Ultrafilter.isTwoSidedIdeal_crUltrafilters`, `Ultrafilter.minimalIdeal_subset_crUltrafilters`,
  `Ultrafilter.minimalIdeal_subset_jUltrafilters`: kernel inclusion $K(\beta S) \subseteq CR(S)
  \subseteq J(S)$.
- `Set.IsCentralSet.isJSet`, `Set.IsAddCentralSet.isAddJSet`, `Set.IsJSet.exists_combWord_gt`,
  `Set.IsAddJSet.exists_nonemptyAddSum_gt`, `Set.IsCSet`, `Set.isCSet_def`, `Set.isCSet_iff`,
  `Set.IsCSet.mono`, `Set.IsCSet.isJSet`, `Set.IsCentralSet.exists_betaStar_strongCentral`,
  `Set.IsCentralSet.strongCentral`, `Set.IsCentralSet.isCSet`,
  `Set.IsAddCentralSet.strongAddCentral`, `Set.IsCentralSet.exists_fp_combWord_le`,
  `Set.isAddCentralSet_coe_int_of_pnat`: strong central sets, $C$-sets, and $\mathbb{N}_+ \to
  \mathbb{Z}$ transport.
- `Set.IsAddPiecewiseSyndeticSet.exists_poly_mem_finset_sum`,
  `Set.IsAddPiecewiseSyndeticSet.exists_poly_mem_finset_sum_gt`,
  `Set.IsAddCentralSet.exists_poly_mem_finset_sum`,
  `Set.IsAddCentralSet.exists_poly_mem_finset_sum_gt`: multidimensional polynomial IP recurrence
  for additively piecewise syndetic and additively central sets.
- `Set.exists_noncomm_freeGroup_central_witness`,
  `Set.exists_int_even_central_poly_witness`: concrete noncommutative (`FreeGroup (Fin 2)`) and
  additive (`ℤ`) witnesses.
-/

@[expose] public section

/-! ### 1. Minimal Kernel in $J(S)$ -/

namespace Ultrafilter

section MinimalKernelInclusion

open scoped PaperLib.UltrafilterSemigroup

private lemma ultraMul_eq_mul {S : Type*} [Mul S] (p q : Ultrafilter S) : ultraMul p q = p * q :=
  Ultrafilter.ext fun _ ↦ Iff.rfl

/-- `Ultrafilter.crUltrafilters S` is a two-sided ideal of `Ultrafilter S` under scoped `*`. -/
theorem isTwoSidedIdeal_crUltrafilters (S : Type*) [Semigroup S] :
    Semigroup.IsTwoSidedIdeal (crUltrafilters S) :=
  have h := (isUltraMulTwoSidedIdeal_iff).mp (isUltraMulTwoSidedIdeal_crUltrafilters S)
  Semigroup.isTwoSidedIdeal_iff.mpr
    ⟨fun p q hq ↦ by simpa only [ultraMul_eq_mul] using h.1 p q hq,
     fun p q hp ↦ by simpa only [ultraMul_eq_mul] using h.2 p q hp⟩

/-- The minimal kernel `K(β S)` is contained in `Ultrafilter.crUltrafilters S`. -/
theorem minimalIdeal_subset_crUltrafilters (S : Type*) [Semigroup S] [Nonempty S] :
    Semigroup.minimalIdeal (Ultrafilter S) ⊆ crUltrafilters S :=
  Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal
    (isTwoSidedIdeal_crUltrafilters S) (crUltrafilters_nonempty S)

/-- The minimal kernel `K(β S)` is contained in `Ultrafilter.jUltrafilters S`. -/
theorem minimalIdeal_subset_jUltrafilters (S : Type*) [Semigroup S] [Nonempty S] :
    Semigroup.minimalIdeal (Ultrafilter S) ⊆ jUltrafilters S :=
  (minimalIdeal_subset_crUltrafilters S).trans (crUltrafilters_subset_jUltrafilters S)

end MinimalKernelInclusion

end Ultrafilter

/-! ### 2. Strong Central Sets, $C$-Sets, Hindman--Strauss FP, and $\mathbb{N}_+ \to \mathbb{Z}$
-/

namespace Set

open PaperLib.Set (IsCentralSet isCentralSet_def isCentralSet_iff_exists_mem_minimalIdeal_idempotent
  IsAddCentralSet isAddCentralSet_def isAddCentralSet_multiplicative_iff isAddCentralSet_even_pnat)

section JSetAndCSet

open scoped PaperLib.UltrafilterSemigroup

/-- Every central subset of a semigroup $S$ is a $J$-set. -/
theorem IsCentralSet.isJSet {S : Type*} [Semigroup S] {A : Set S} (hA : IsCentralSet A) :
    IsJSet A := by
  obtain ⟨p, hpK, _, hAp⟩ := isCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hA
  have _ : Nonempty S := ⟨(Ultrafilter.nonempty_of_mem hAp).some⟩
  exact Ultrafilter.minimalIdeal_subset_jUltrafilters S hpK A hAp

/-- Every additively central subset of `[AddCommSemigroup S]` is an additive $J$-set. -/
theorem IsAddCentralSet.isAddJSet {S : Type*} [AddCommSemigroup S] {A : Set S}
    (hA : IsAddCentralSet A) : IsAddJSet A :=
  isJSet_multiplicative_iff_isAddJSet.mp
    (IsCentralSet.isJSet (isAddCentralSet_multiplicative_iff.mpr hA))

private lemma combWord_comp {S α β : Type*} [Semigroup S] (m : ℕ) (a : Fin (m + 1) → S)
    (t : Fin m → α) (φ : α → β) (f : β → S) :
    Semigroup.combWord m a (fun j ↦ φ (t j)) f = Semigroup.combWord m a t (fun x ↦ f (φ x)) := by
  induction m with
  | zero => rfl
  | succ _ ih =>
    rw [Semigroup.combWord_succ, Semigroup.combWord_succ]
    exact congrArg (a 0 * f (φ (t 0)) * ·) (ih (Fin.tail a) (Fin.tail t))

/-- Any $J$-set admits combinatorial words with all indices strictly exceeding $m \in \mathbb{N}$.
-/
theorem IsJSet.exists_combWord_gt {S : Type*} [Semigroup S] {A : Set S} (hA : IsJSet A)
    {F : Finset (ℕ+ → S)} (hF : F.Nonempty) (m : ℕ) :
    ∃ (k : ℕ+) (a : Fin (k + 1) → S) (t : Fin k → ℕ+),
      StrictMono t ∧ (∀ j, m < (t j : ℕ)) ∧ ∀ f ∈ F, Semigroup.combWord k a t f ∈ A := by
  classical
  let φ : ℕ+ → ℕ+ := fun n ↦ ⟨(n : ℕ) + m, Nat.add_pos_left n.pos m⟩
  let shift : (ℕ+ → S) → (ℕ+ → S) := fun f n ↦ f (φ n)
  obtain ⟨k, a, t₀, ht₀, hmem⟩ := hA (F.image shift) (hF.image shift)
  refine ⟨k, a, fun j ↦ φ (t₀ j), fun _ _ hij ↦ (PNat.coe_lt_coe _ _).mp
    (Nat.add_lt_add_right (ht₀ hij) m), fun j ↦ Nat.lt_add_of_pos_left (t₀ j).pos, fun f hf ↦ ?_⟩
  rw [combWord_comp]; exact hmem (shift f) (Finset.mem_image_of_mem shift hf)

private lemma exists_combWord_gt_succ {S : Type*} [Semigroup S] {A : Set S} (hA : IsJSet A)
    {F : Finset (ℕ+ → S)} (hF : F.Nonempty) (m : ℕ) :
    ∃ (k : ℕ) (a : Fin (k + 2) → S) (t : Fin (k + 1) → ℕ+),
      StrictMono t ∧ (∀ j, m < (t j : ℕ)) ∧ ∀ f ∈ F, Semigroup.combWord (k + 1) a t f ∈ A := by
  obtain ⟨k, a, t, ht, hgt, hmem⟩ := hA.exists_combWord_gt hF m
  have hk : (k - 1) + 1 = (k : ℕ) := by have := k.pos; omega
  refine ⟨k - 1, a ∘ Fin.cast (by omega), t ∘ Fin.cast hk,
    ht.comp (Fin.castOrderIso hk).strictMono, fun j ↦ hgt (Fin.cast hk j), fun f hf ↦ ?_⟩
  have hc : ∀ (m₀ m₁ : ℕ) (hm : m₀ = m₁) (aa : Fin (m₁ + 1) → S) (tt : Fin m₁ → ℕ+),
      Semigroup.combWord m₀ (aa ∘ Fin.cast (by omega)) (tt ∘ Fin.cast hm) f =
        Semigroup.combWord m₁ aa tt f := by intro _ _ hm _ _; subst hm; rfl
  rw [hc _ k hk a t]; exact hmem f hf

/-- Any additive $J$-set in `[AddCommSemigroup S]` admits translated nonempty sums with all
indices strictly exceeding $m \in \mathbb{N}$. -/
theorem IsAddJSet.exists_nonemptyAddSum_gt {S : Type*} [AddCommSemigroup S] {A : Set S}
    (hA : IsAddJSet A) {F : Finset (ℕ+ → S)} (hF : F.Nonempty) (m : ℕ) :
    ∃ (a : S) (H : Finset ℕ+), ∃ hH : H.Nonempty,
      (∀ t ∈ H, m < (t : ℕ)) ∧ ∀ f ∈ F, a + H.nonemptyAddSum hH f ∈ A := by
  classical
  let e : ℕ+ ↪ ℕ+ := ⟨fun n ↦ ⟨(n : ℕ) + m, Nat.add_pos_left n.pos m⟩, fun _ _ h ↦
    PNat.eq (by have := congrArg PNat.val h; dsimp at this; omega)⟩
  let shift : (ℕ+ → S) → (ℕ+ → S) := fun f n ↦ f (e n)
  obtain ⟨a, H₀, hH₀, hmem⟩ := hA (F.image shift) (hF.image shift)
  refine ⟨a, H₀.map e, hH₀.map, fun t ht ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp ht; exact Nat.lt_add_of_pos_left n.pos
  · rw [Finset.nonemptyAddSum_map H₀ hH₀ e hH₀.map]
    exact hmem (shift f) (Finset.mem_image_of_mem shift hf)

/-- De--Hindman--Strauss $C$-set predicate on subsets of a semigroup $S$. -/
def IsCSet {S : Type*} [Semigroup S] (A : Set S) : Prop :=
  ∃ (k : {F : Finset (ℕ+ → S) // F.Nonempty} → ℕ) (a : ∀ F, Fin (k F + 2) → S)
    (τ : ∀ F, Fin (k F + 1) → Finset ℕ+) (hτ : ∀ F j, (τ F j).Nonempty),
    (∀ F, ∀ ⦃i j : Fin (k F + 1)⦄, i < j → (τ F i).BlockLt (τ F j)) ∧
    (∀ ⦃F G : {F : Finset (ℕ+ → S) // F.Nonempty}⦄, F.1 ⊂ G.1 →
      (τ F (Fin.last (k F))).BlockLt (τ G 0)) ∧
    ∀ (n : ℕ+) (G : Fin n → {F : Finset (ℕ+ → S) // F.Nonempty}) (f : Fin n → ℕ+ → S),
      StrictMono (fun i ↦ (G i).1) → (∀ i, f i ∈ (G i).1) → Semigroup.orderedProd (fun i : Fin n ↦
        Semigroup.blockWord (k (G i) + 1) (a (G i)) (τ (G i)) (hτ (G i)) (f i))
        Finset.univ ⟨⟨0, n.pos⟩, Finset.mem_univ _⟩ ∈ A

/-- Definitional unfolding of `Set.IsCSet`. -/
theorem isCSet_def {S : Type*} [Semigroup S] (A : Set S) : IsCSet A =
    (∃ (k : {F : Finset (ℕ+ → S) // F.Nonempty} → ℕ) (a : ∀ F, Fin (k F + 2) → S)
      (τ : ∀ F, Fin (k F + 1) → Finset ℕ+) (hτ : ∀ F j, (τ F j).Nonempty),
      (∀ F, ∀ ⦃i j : Fin (k F + 1)⦄, i < j → (τ F i).BlockLt (τ F j)) ∧
      (∀ ⦃F G : {F : Finset (ℕ+ → S) // F.Nonempty}⦄, F.1 ⊂ G.1 →
        (τ F (Fin.last (k F))).BlockLt (τ G 0)) ∧
      ∀ (n : ℕ+) (G : Fin n → {F : Finset (ℕ+ → S) // F.Nonempty}) (f : Fin n → ℕ+ → S),
        StrictMono (fun i ↦ (G i).1) → (∀ i, f i ∈ (G i).1) → Semigroup.orderedProd (fun i : Fin n ↦
          Semigroup.blockWord (k (G i) + 1) (a (G i)) (τ (G i)) (hτ (G i)) (f i))
          Finset.univ ⟨⟨0, n.pos⟩, Finset.mem_univ _⟩ ∈ A) := rfl

/-- Unfolding equivalence for `Set.IsCSet`. -/
@[simp, grind =] theorem isCSet_iff {S : Type*} [Semigroup S] {A : Set S} : IsCSet A ↔
    ∃ (k : {F : Finset (ℕ+ → S) // F.Nonempty} → ℕ) (a : ∀ F, Fin (k F + 2) → S)
      (τ : ∀ F, Fin (k F + 1) → Finset ℕ+) (hτ : ∀ F j, (τ F j).Nonempty),
      (∀ F, ∀ ⦃i j : Fin (k F + 1)⦄, i < j → (τ F i).BlockLt (τ F j)) ∧
      (∀ ⦃F G : {F : Finset (ℕ+ → S) // F.Nonempty}⦄, F.1 ⊂ G.1 →
        (τ F (Fin.last (k F))).BlockLt (τ G 0)) ∧
      ∀ (n : ℕ+) (G : Fin n → {F : Finset (ℕ+ → S) // F.Nonempty}) (f : Fin n → ℕ+ → S),
        StrictMono (fun i ↦ (G i).1) → (∀ i, f i ∈ (G i).1) → Semigroup.orderedProd (fun i : Fin n ↦
          Semigroup.blockWord (k (G i) + 1) (a (G i)) (τ (G i)) (hτ (G i)) (f i))
          Finset.univ ⟨⟨0, n.pos⟩, Finset.mem_univ _⟩ ∈ A := Iff.rfl

/-- Any superset of a $C$-set is a $C$-set. -/
theorem IsCSet.mono {S : Type*} [Semigroup S] {A B : Set S} (hA : IsCSet A) (hAB : A ⊆ B) :
    IsCSet B := let ⟨k, a, τ, hτ, hτ_lt, hFG, hmem⟩ := hA
  ⟨k, a, τ, hτ, hτ_lt, hFG, fun n G f hG hf ↦ hAB (hmem n G f hG hf)⟩

private def nonemptyListProd {S α : Type*} [Semigroup S] (f : α → S) :
    (l : List α) → l ≠ [] → S
  | [], h => absurd rfl h | [a], _ => f a
  | a :: b :: t, _ => f a * nonemptyListProd f (b :: t) (List.cons_ne_nil b t)

private lemma coe_nonemptyListProd {S α : Type*} [Semigroup S] (f : α → S) :
    ∀ {l : List α} (hl : l ≠ []), (WithOne.coe (nonemptyListProd f l hl) : WithOne S) =
      (l.map (fun a ↦ (WithOne.coe (f a) : WithOne S))).prod
  | [], h => absurd rfl h | [a], _ => by simp [nonemptyListProd]
  | a :: b :: t, _ => by
    rw [nonemptyListProd, WithOne.coe_mul, coe_nonemptyListProd f (List.cons_ne_nil b t)]
    conv_rhs => rw [List.map_cons, List.prod_cons]

private lemma orderedProd_eq_nonemptyListProd {S α : Type*} [Semigroup S] [LinearOrder α]
    (f : α → S) (H : Finset α) (hH : H.Nonempty) :
    Semigroup.orderedProd f H hH = nonemptyListProd f (H.sort (· ≤ ·))
      (List.ne_nil_of_mem ((H.mem_sort _).mpr hH.choose_spec)) :=
  WithOne.coe_injective ((Semigroup.coe_orderedProd f H hH).trans (coe_nonemptyListProd f _).symm)

private lemma nonemptyListProd_shift_mul_combWord {S : Type*} [Semigroup S] (s₀ : S) :
    ∀ {l : List ℕ+} (hl : l ≠ []), l.Pairwise (· < ·) →
      ∀ (M : ℕ) (b : Fin (M + 1) → S) (u : Fin M → ℕ+), StrictMono u → (∀ a ∈ l, ∀ j, a < u j) →
        ∃ (b' : Fin (M + l.length + 1) → S) (u' : Fin (M + l.length) → ℕ+),
          b' 0 = s₀ ∧ StrictMono u' ∧ (∀ j, u' j ∈ l ∨ ∃ j₀, u' j = u j₀) ∧
          ∀ f : ℕ+ → S, nonemptyListProd (fun n ↦ s₀ * f n) l hl * Semigroup.combWord M b u f =
            Semigroup.combWord (M + l.length) b' u' f
  | [], h, _, _, _, _, _, _ => absurd rfl h
  | [a], _, _, M, b, u, hu, hlt =>
    ⟨Fin.cons s₀ b, Fin.cons a u, rfl, fun i j hij ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨_, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j₀, rfl⟩
      · exact absurd hij (lt_irrefl 0)
      · exact hlt a (List.mem_singleton.mpr rfl) j₀
      · exact absurd hij (Nat.not_lt_zero _)
      · exact hu (Fin.succ_lt_succ_iff.mp hij), fun j ↦
      (Fin.eq_zero_or_eq_succ j).elim (fun hj ↦ hj ▸ Or.inl (List.mem_singleton.mpr rfl))
        fun ⟨j₀, hj⟩ ↦ hj ▸ Or.inr ⟨j₀, rfl⟩, fun f ↦ by
      rw [nonemptyListProd, mul_assoc]
      change s₀ * (f a * Semigroup.combWord M b u f) =
        Semigroup.combWord (M + 1) (Fin.cons s₀ b) (Fin.cons a u) f
      rw [Semigroup.combWord_succ]; simp [mul_assoc]⟩
  | a :: c :: t, _, hpw, M, b, u, hu, hlt => by
    obtain ⟨b₁, u₁, _, hu₁, hmem₁, heval₁⟩ := nonemptyListProd_shift_mul_combWord s₀
      (List.cons_ne_nil c t) (List.pairwise_cons.mp hpw).2 M b u hu
      (fun x hx j ↦ hlt x (List.mem_cons_of_mem a hx) j)
    refine ⟨Fin.cons s₀ b₁, Fin.cons a u₁, rfl, fun i j hij ↦ ?_, fun j ↦ ?_, fun f ↦ ?_⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨_, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j₀, rfl⟩
      · exact absurd hij (lt_irrefl 0)
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rcases hmem₁ j₀ with hm | ⟨j', hj'⟩
        · exact (List.pairwise_cons.mp hpw).1 _ hm
        · rw [hj']; exact hlt a List.mem_cons_self j'
      · exact absurd hij (Nat.not_lt_zero _)
      · exact hu₁ (Fin.succ_lt_succ_iff.mp hij)
    · exact (Fin.eq_zero_or_eq_succ j).elim (fun hj ↦ hj ▸ Or.inl List.mem_cons_self)
        fun ⟨j₀, hj⟩ ↦ hj ▸ (hmem₁ j₀).imp (List.mem_cons_of_mem a) id
    · rw [nonemptyListProd, mul_assoc (s₀ * f a), heval₁ f, mul_assoc]
      change s₀ * (f a * Semigroup.combWord (M + (c :: t).length) b₁ u₁ f) =
        Semigroup.combWord ((M + (c :: t).length) + 1) (Fin.cons s₀ b₁) (Fin.cons a u₁) f
      rw [Semigroup.combWord_succ]; simp [mul_assoc]

private lemma blockWord_shift_eq_combWord {S : Type*} [Semigroup S] (s₀ : S) :
    ∀ (m : ℕ) (a : Fin (m + 1) → S) (H : Fin m → Finset ℕ+) (hH : ∀ j, (H j).Nonempty),
      (∀ ⦃i j : Fin m⦄, i < j → (H i).BlockLt (H j)) →
      ∃ (M : ℕ) (b : Fin (M + 1) → S) (u : Fin M → ℕ+),
        (0 < m → 0 < M) ∧ StrictMono u ∧ (∀ j, ∃ i : Fin m, u j ∈ H i) ∧ ∀ f : ℕ+ → S,
          Semigroup.blockWord m a H hH (fun n ↦ s₀ * f n) = Semigroup.combWord M b u f
  | 0, a, _, _, _ => ⟨0, a, Fin.elim0, fun h ↦ absurd h (lt_irrefl 0),
      fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun _ ↦ rfl⟩
  | m + 1, a, H, hH, hHlt => by
    obtain ⟨M', b', u', _, hu', hmem', heval'⟩ :=
      blockWord_shift_eq_combWord s₀ m (Fin.tail a) (Fin.tail H) (fun j ↦ hH j.succ)
        (fun i j hij ↦ hHlt (Fin.succ_lt_succ_iff.mpr hij))
    let l := (H 0).sort (· ≤ ·)
    have hl : l ≠ [] := List.ne_nil_of_mem (((H 0).mem_sort _).mpr (hH 0).choose_spec)
    obtain ⟨b₀, u, _, hu, hmem_u, heval⟩ := nonemptyListProd_shift_mul_combWord s₀ hl
      (H 0).sortedLT_sort.pairwise M' b' u' hu' fun x hx j ↦
        let ⟨i, hi⟩ := hmem' j; hHlt (Fin.succ_pos i) x (((H 0).mem_sort _).mp hx) (u' j) hi
    refine ⟨M' + l.length, Fin.cons (a 0 * b₀ 0) (Fin.tail b₀), u,
      fun _ ↦ Nat.add_pos_right M' (List.length_pos_iff.mpr hl), hu, fun j ↦ ?_, fun f ↦ ?_⟩
    · rcases hmem_u j with hj_l | ⟨j₀, hj₀⟩
      · exact ⟨0, ((H 0).mem_sort _).mp hj_l⟩
      · obtain ⟨i, hi⟩ := hmem' j₀; exact ⟨i.succ, hj₀ ▸ hi⟩
    · rw [Semigroup.blockWord_succ, orderedProd_eq_nonemptyListProd, heval' f, mul_assoc,
        heval f, Semigroup.mul_combWord]

/-- Every $C$-set in a semigroup $S$ is a $J$-set. -/
theorem IsCSet.isJSet {S : Type*} [Semigroup S] {A : Set S} (hA : IsCSet A) : IsJSet A := by
  classical
  rcases hA with ⟨k, a, τ, hτ, hτ_lt, _, hmem⟩; intro F hF
  let s₀ : S := hF.choose 1; let shift : (ℕ+ → S) → (ℕ+ → S) := fun f n ↦ s₀ * f n
  let F' : {F' : Finset (ℕ+ → S) // F'.Nonempty} := ⟨F.image shift, hF.image shift⟩
  obtain ⟨M, b, u, hMpos, hu, _, heval⟩ :=
    blockWord_shift_eq_combWord s₀ (k F' + 1) (a F') (τ F') (hτ F') (hτ_lt F')
  refine ⟨⟨M, hMpos (Nat.succ_pos _)⟩, b, u, hu, fun f hf ↦ ?_⟩
  change Semigroup.combWord M b u f ∈ A; rw [← heval f]
  have h1 := hmem 1 (fun _ ↦ F') (fun _ ↦ shift f) (fun i j hij ↦ by
    have hi : i.1 < 1 := by simpa only [PNat.one_coe] using i.2
    have hj : j.1 < 1 := by simpa only [PNat.one_coe] using j.2
    exact absurd (Fin.ext (by omega)) hij.ne) (fun _ ↦ Finset.mem_image_of_mem shift hf)
  exact (Semigroup.orderedProd_univ_fin_pnat_one (fun _ : Fin (1 : ℕ+) ↦ Semigroup.blockWord
    (k F' + 1) (a F') (τ F') (hτ F') (shift f)) ⟨⟨0, (1 : ℕ+).pos⟩, Finset.mem_univ _⟩) ▸ h1

private noncomputable def strongCentralStep {S : Type*} [Semigroup S] (p : Ultrafilter S)
    (A : Set S) (hs₀ : Nonempty S) (hJ : ∀ B ∈ p, IsJSet B)
    (F : {F : Finset (ℕ+ → S) // F.Nonempty})
    (prev : ∀ E : {E : Finset (ℕ+ → S) // E.Nonempty},
      E.1.card < F.1.card → Σ k : ℕ, (Fin (k + 2) → S) × (Fin (k + 1) → ℕ+)) :
    Σ k : ℕ, (Fin (k + 2) → S) × (Fin (k + 1) → ℕ+) := by
  classical
  let B₀ := Ultrafilter.betaStar p A
  let subFinset := F.1.powerset.filter (fun E ↦ E.Nonempty ∧ E ⊂ F.1)
  let mF : ℕ := subFinset.attach.sup fun E ↦
    let res := prev ⟨E.1, (Finset.mem_filter.mp E.2).2.1⟩
      (Finset.card_lt_card (Finset.mem_filter.mp E.2).2.2); (res.2.2 (Fin.last res.1) : ℕ)
  let chainCodes := Finset.univ.filter
    (fun c : Σ r : Fin F.1.card, (Fin (r.1 + 1) → ↥subFinset) × (Fin (r.1 + 1) → ↥F.1) ↦
      StrictMono (fun i ↦ (c.2.1 i).1) ∧ ∀ i, (c.2.2 i).1 ∈ (c.2.1 i).1)
  let P_F : Finset S := chainCodes.image fun c ↦ Semigroup.orderedProd (fun i : Fin (c.1.1 + 1) ↦
      let res := prev ⟨(c.2.1 i).1, (Finset.mem_filter.mp (c.2.1 i).2).2.1⟩
        (Finset.card_lt_card (Finset.mem_filter.mp (c.2.1 i).2).2.2)
      Semigroup.combWord (res.1 + 1) res.2.1 res.2.2 (c.2.2 i).1) Finset.univ Finset.univ_nonempty
  exact if hC : B₀ ∩ ⋂ x ∈ P_F, leftPreimageSet x B₀ ∈ p then
    let hEx := exists_combWord_gt_succ (hJ _ hC) F.2 mF
    ⟨Classical.choose hEx, Classical.choose (Classical.choose_spec hEx),
      Classical.choose (Classical.choose_spec (Classical.choose_spec hEx))⟩
  else ⟨0, fun _ ↦ hs₀.some, fun _ ↦ 1⟩

private noncomputable def strongCentralData {S : Type*} [Semigroup S] (p : Ultrafilter S)
    (A : Set S) (hs₀ : Nonempty S) (hJ : ∀ B ∈ p, IsJSet B)
    (F : {F : Finset (ℕ+ → S) // F.Nonempty}) :
    Σ k : ℕ, (Fin (k + 2) → S) × (Fin (k + 1) → ℕ+) :=
  (InvImage.wf (fun F : {F : Finset (ℕ+ → S) // F.Nonempty} ↦ F.1.card)
    Nat.lt_wfRel.wf).fix (strongCentralStep p A hs₀ hJ) F

private lemma comb_sigma_eq {S : Type*} [Semigroup S] (m : ℕ)
    (d₁ : Σ k : ℕ, (Fin (k + 2) → S) × (Fin (k + 1) → ℕ+))
    {k₂ : ℕ} {x₂ : (Fin (k₂ + 2) → S) × (Fin (k₂ + 1) → ℕ+)} (h : d₁ = ⟨k₂, x₂⟩) :
    StrictMono x₂.2 → (∀ j : Fin (k₂ + 1), m < (x₂.2 j : ℕ)) → StrictMono d₁.2.2 ∧
      m < (d₁.2.2 0 : ℕ) ∧ (∀ f,
        Semigroup.combWord (d₁.1 + 1) d₁.2.1 d₁.2.2 f = Semigroup.combWord (k₂ + 1) x₂.1 x₂.2 f) :=
  by cases h; exact fun ht hgt ↦ ⟨ht, hgt 0, fun _ ↦ rfl⟩

/-- **Star-set Strong Central Sets Theorem** (De--Hindman--Strauss): for any minimal idempotent
ultrafilter `p` in `β S` and `A ∈ p`, there exist combinatorial word witnesses whose finite
strict-chain products all belong to `Ultrafilter.betaStar p A`. -/
theorem IsCentralSet.exists_betaStar_strongCentral {S : Type*} [Semigroup S]
    {p : Ultrafilter S} {A : Set S} (hp : Semigroup.IsMinimalIdempotentElem p) (hAp : A ∈ p) :
    ∃ (k : {F : Finset (ℕ+ → S) // F.Nonempty} → ℕ)
      (a : ∀ F, Fin (k F + 2) → S) (t : ∀ F, Fin (k F + 1) → ℕ+), (∀ F, StrictMono (t F)) ∧
      (∀ ⦃F G : {F : Finset (ℕ+ → S) // F.Nonempty}⦄, F.1 ⊂ G.1 → t F (Fin.last (k F)) < t G 0) ∧
      ∀ (n : ℕ+) (G : Fin n → {F : Finset (ℕ+ → S) // F.Nonempty}) (f : Fin n → ℕ+ → S),
        StrictMono (fun i ↦ (G i).1) → (∀ i, f i ∈ (G i).1) → Semigroup.orderedProd (fun i : Fin n ↦
          Semigroup.combWord (k (G i) + 1) (a (G i)) (t (G i)) (f i))
          Finset.univ ⟨⟨0, n.pos⟩, Finset.mem_univ _⟩ ∈ Ultrafilter.betaStar p A := by
  classical
  have hp_idem : p * p = p := hp.isIdempotentElem.eq
  have hpK : p ∈ Semigroup.minimalIdeal (Ultrafilter S) :=
    (Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp).1
  have hs₀ : Nonempty S := ⟨(Ultrafilter.nonempty_of_mem hAp).some⟩
  have hJ : ∀ B ∈ p, IsJSet B := fun B hBp ↦
    Ultrafilter.minimalIdeal_subset_jUltrafilters S hpK B hBp
  have hB₀ : Ultrafilter.betaStar p A ∈ p :=
    Ultrafilter.betaStar_mem_of_isIdempotentElem hp_idem hAp
  let B₀ := Ultrafilter.betaStar p A; let data := strongCentralData p A hs₀ hJ
  let k : {F : Finset (ℕ+ → S) // F.Nonempty} → ℕ := fun F ↦ (data F).1
  let a : ∀ F, Fin (k F + 2) → S := fun F ↦ (data F).2.1
  let t : ∀ F, Fin (k F + 1) → ℕ+ := fun F ↦ (data F).2.2
  have hInv : ∀ N : ℕ, ∀ F : {F : Finset (ℕ+ → S) // F.Nonempty}, F.1.card ≤ N →
      StrictMono (t F) ∧
      (∀ ⦃E : {E : Finset (ℕ+ → S) // E.Nonempty}⦄, E.1 ⊂ F.1 → t E (Fin.last (k E)) < t F 0) ∧
      (∀ (m : ℕ+) (G : Fin m → {F : Finset (ℕ+ → S) // F.Nonempty}) (f : Fin m → ℕ+ → S),
        StrictMono (fun i ↦ (G i).1) → (∀ i, f i ∈ (G i).1) →
        G ⟨(m : ℕ) - 1, Nat.sub_lt m.pos Nat.zero_lt_one⟩ = F →
        Semigroup.orderedProd (fun i : Fin m ↦
          Semigroup.combWord (k (G i) + 1) (a (G i)) (t (G i)) (f i))
          Finset.univ ⟨⟨0, m.pos⟩, Finset.mem_univ _⟩ ∈ B₀) := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro F hFcard
      let subFinset := F.1.powerset.filter (fun E ↦ E.Nonempty ∧ E ⊂ F.1)
      let mF : ℕ := subFinset.attach.sup fun E ↦
        let res := data ⟨E.1, (Finset.mem_filter.mp E.2).2.1⟩; (res.2.2 (Fin.last res.1) : ℕ)
      let chainCodes := Finset.univ.filter
        (fun c : Σ r : Fin F.1.card, (Fin (r.1 + 1) → ↥subFinset) × (Fin (r.1 + 1) → ↥F.1) ↦
          StrictMono (fun i ↦ (c.2.1 i).1) ∧ ∀ i, (c.2.2 i).1 ∈ (c.2.1 i).1)
      let P_F : Finset S := chainCodes.image fun c ↦
        Semigroup.orderedProd (fun i : Fin (c.1.1 + 1) ↦
          let E' : {E : Finset (ℕ+ → S) // E.Nonempty} :=
            ⟨(c.2.1 i).1, (Finset.mem_filter.mp (c.2.1 i).2).2.1⟩
          Semigroup.combWord (k E' + 1) (a E') (t E') (c.2.2 i).1) Finset.univ Finset.univ_nonempty
      have hP_sub : ∀ x ∈ P_F, x ∈ B₀ := fun x hxP ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hxP
        obtain ⟨hc_mono, hc_mem⟩ := (Finset.mem_filter.mp hc).2
        let r_pnat : ℕ+ := ⟨c.1.1 + 1, Nat.succ_pos c.1.1⟩
        let G' : Fin r_pnat → {E : Finset (ℕ+ → S) // E.Nonempty} :=
          fun i ↦ ⟨(c.2.1 i).1, (Finset.mem_filter.mp (c.2.1 i).2).2.1⟩
        let lastE := G' ⟨(r_pnat : ℕ) - 1, Nat.sub_lt r_pnat.pos Nat.zero_lt_one⟩
        have hlast_ssub : lastE.1 ⊂ F.1 :=
          (Finset.mem_filter.mp (c.2.1 ⟨c.1.1, Nat.lt_succ_self _⟩).2).2.2
        exact (ih lastE.1.card (lt_of_lt_of_le (Finset.card_lt_card hlast_ssub) hFcard)
          lastE le_rfl).2.2 r_pnat G' (fun i ↦ (c.2.2 i).1) hc_mono hc_mem rfl
      let C_F : Set S := B₀ ∩ ⋂ x ∈ P_F, leftPreimageSet x B₀
      have hC_mem : C_F ∈ p := Filter.inter_mem hB₀ ((Filter.biInter_finset_mem P_F).mpr
        fun x hxP ↦ Ultrafilter.leftPreimageSet_betaStar_mem hp_idem (hP_sub x hxP))
      have hdata_eq : data F =
          let hEx := exists_combWord_gt_succ (hJ C_F hC_mem) F.2 mF
          ⟨Classical.choose hEx, Classical.choose (Classical.choose_spec hEx),
            Classical.choose (Classical.choose_spec (Classical.choose_spec hEx))⟩ := by
        dsimp only [data, strongCentralData]; rw [WellFounded.fix_eq]
        exact dite_eq_left hC_mem
      have hEx := exists_combWord_gt_succ (hJ C_F hC_mem) F.2 mF
      obtain ⟨ht'_mono, ht'_gt, hword_mem⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))
      have hsig := comb_sigma_eq mF (data F) hdata_eq ht'_mono ht'_gt
      have hE_lt : ∀ ⦃E : {E : Finset (ℕ+ → S) // E.Nonempty}⦄, E.1 ⊂ F.1 →
          t E (Fin.last (k E)) < t F 0 := fun E hEF ↦ by
        have hle : (t E (Fin.last (k E)) : ℕ) ≤ mF := Finset.le_sup (f := fun X : ↥subFinset ↦
            let res := data ⟨X.1, (Finset.mem_filter.mp X.2).2.1⟩; (res.2.2 (Fin.last res.1) : ℕ))
          (Finset.mem_attach subFinset ⟨E.1, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hEF.subset, E.2, hEF⟩⟩)
        exact (PNat.coe_lt_coe _ _).mp (lt_of_le_of_lt hle hsig.2.1)
      refine ⟨hsig.1, hE_lt, fun m G f hG hf hG_last ↦ ?_⟩
      by_cases hm1 : (m : ℕ) = 1
      · obtain rfl : m = 1 := PNat.eq hm1
        have h1 := Semigroup.orderedProd_univ_fin_pnat_one
          (fun i : Fin (1 : ℕ+) ↦ Semigroup.combWord (k (G i) + 1) (a (G i)) (t (G i)) (f i))
          ⟨⟨0, (1 : ℕ+).pos⟩, Finset.mem_univ _⟩
        rw [h1, show G 0 = F from hG_last, hsig.2.2]; exact (hword_mem _ (hG_last ▸ hf _)).1
      · obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, (m : ℕ) = m₀ + 2 := ⟨(m : ℕ) - 2, by have := m.pos; omega⟩
        let castFin : Fin (m₀ + 2) ≃o Fin m := Fin.castOrderIso hm₀.symm
        let f_cast : Fin (m₀ + 2) → S := fun i ↦ Semigroup.combWord (k (G (castFin i)) + 1)
          (a (G (castFin i))) (t (G (castFin i))) (f (castFin i))
        have hmap_u : (Finset.univ : Finset (Fin (m₀ + 2))).map
            castFin.toOrderEmbedding.toEmbedding = Finset.univ := by
          ext x; exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_map.mpr
            ⟨castFin.symm x, Finset.mem_univ _, castFin.apply_symm_apply x⟩⟩
        have hord_eq : Semigroup.orderedProd
            (fun i : Fin m ↦ Semigroup.combWord (k (G i) + 1) (a (G i)) (t (G i)) (f i))
            Finset.univ ⟨⟨0, m.pos⟩, Finset.mem_univ _⟩ =
            Semigroup.orderedProd f_cast Finset.univ Finset.univ_nonempty :=
          (Semigroup.orderedProd_congr hmap_u (fun _ _ ↦ rfl)).symm.trans (Semigroup.orderedProd_map
            (fun i : Fin m ↦ Semigroup.combWord (k (G i) + 1) (a (G i)) (t (G i)) (f i))
            Finset.univ Finset.univ_nonempty castFin.toOrderEmbedding (by simp))
        rw [hord_eq, Semigroup.orderedProd_univ_fin_succ_right m₀ f_cast Finset.univ_nonempty]
        have hlast_idx : castFin (Fin.last (m₀ + 1)) =
            ⟨(m : ℕ) - 1, Nat.sub_lt m.pos Nat.zero_lt_one⟩ := by ext; simp [castFin, hm₀]
        have hy_mem : f_cast (Fin.last (m₀ + 1)) ∈ C_F := by
          dsimp only [f_cast]; rw [hlast_idx, hG_last, hsig.2.2]; exact hword_mem _ (hG_last ▸ hf _)
        have hprefix_mem : Semigroup.orderedProd (fun j : Fin (m₀ + 1) ↦ f_cast j.castSucc)
            Finset.univ Finset.univ_nonempty ∈ P_F := by
          have hm₀_lt : m₀ < F.1.card := by
            have hcard_chain : ∀ i : Fin (m₀ + 2), i.1 + 1 ≤ (G (castFin i)).1.card := fun i ↦ by
              induction i using Fin.induction with
              | zero => exact (G (castFin 0)).2.card_pos
              | succ j ihj =>
                have hclt := Finset.card_lt_card
                  (hG (castFin.strictMono (Fin.castSucc_lt_succ (i := j))))
                dsimp only at hclt; simp only [Fin.val_succ, Fin.val_castSucc] at ihj hclt ⊢; omega
            have hlt_last : (G (castFin (Fin.last m₀).castSucc)).1 ⊂ F.1 := by
              rw [← hG_last, ← hlast_idx]
              exact hG (castFin.strictMono (Fin.castSucc_lt_last (Fin.last m₀)))
            have h1 := hcard_chain (Fin.last m₀).castSucc; have h2 := Finset.card_lt_card hlt_last
            simp only [Fin.val_castSucc, Fin.val_last] at h1; omega
          let G_sub : Fin (m₀ + 1) → ↥subFinset := fun j ↦
            have hss : (G (castFin j.castSucc)).1 ⊂ F.1 := by
              rw [← hG_last, ← hlast_idx]; exact hG (castFin.strictMono (Fin.castSucc_lt_last j))
            ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hss.subset, (G _).2, hss⟩⟩
          let f_sub : Fin (m₀ + 1) → ↥F.1 := fun j ↦ ⟨f (castFin j.castSucc),
            (Finset.mem_filter.mp (G_sub j).2).2.2.subset (hf (castFin j.castSucc))⟩
          refine Finset.mem_image.mpr ⟨⟨⟨m₀, hm₀_lt⟩, G_sub, f_sub⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun i j hij ↦ hG (castFin.strictMono
              (Fin.castSucc_lt_castSucc_iff.mpr hij)), fun i ↦ hf (castFin i.castSucc)⟩, rfl⟩
        exact Set.mem_iInter₂.mp hy_mem.2 _ hprefix_mem
  refine ⟨k, a, t, fun F ↦ (hInv F.1.card F le_rfl).1, fun F G hFG ↦ (hInv G.1.card G le_rfl).2.1
    hFG, fun n G f hG hf ↦ (hInv (G ⟨(n : ℕ) - 1, Nat.sub_lt n.pos Nat.zero_lt_one⟩).1.card _
      le_rfl).2.2 n G f hG hf rfl⟩

/-- **De--Hindman--Strauss Strong Central Sets Theorem** (multiplicative semigroup form): every
central set `A` in `S` contains all finite strict-chain products of combinatorial words
simultaneously indexed over nonempty finite subsets of `ℕ+ → S`. -/
theorem IsCentralSet.strongCentral {S : Type*} [Semigroup S] {A : Set S} (hA : IsCentralSet A) :
    ∃ (k : {F : Finset (ℕ+ → S) // F.Nonempty} → ℕ)
      (a : ∀ F, Fin (k F + 2) → S) (t : ∀ F, Fin (k F + 1) → ℕ+), (∀ F, StrictMono (t F)) ∧
      (∀ ⦃F G : {F : Finset (ℕ+ → S) // F.Nonempty}⦄, F.1 ⊂ G.1 → t F (Fin.last (k F)) < t G 0) ∧
      ∀ (n : ℕ+) (G : Fin n → {F : Finset (ℕ+ → S) // F.Nonempty}) (f : Fin n → ℕ+ → S),
        StrictMono (fun i ↦ (G i).1) → (∀ i, f i ∈ (G i).1) → Semigroup.orderedProd (fun i : Fin n ↦
          Semigroup.combWord (k (G i) + 1) (a (G i)) (t (G i)) (f i))
          Finset.univ ⟨⟨0, n.pos⟩, Finset.mem_univ _⟩ ∈ A := by
  rw [isCentralSet_def] at hA; obtain ⟨p, hp, hAp⟩ := hA
  obtain ⟨k, a, t, h1, h2, h3⟩ := IsCentralSet.exists_betaStar_strongCentral hp hAp
  exact ⟨k, a, t, h1, h2, fun n G f hG hf ↦ Ultrafilter.betaStar_subset p A (h3 n G f hG hf)⟩

/-- Every central set in a semigroup $S$ is a $C$-set (`Set.IsCSet`). -/
theorem IsCentralSet.isCSet {S : Type*} [Semigroup S] {A : Set S} (hA : IsCentralSet A) :
    IsCSet A := by
  obtain ⟨k, a, t, hmono, hFG, hmem⟩ := IsCentralSet.strongCentral hA
  refine ⟨k, a, fun F j ↦ {t F j}, fun F j ↦ Finset.singleton_nonempty (t F j),
    fun F _ _ hij ↦ Finset.blockLt_singleton.mpr (hmono F hij),
    fun F G hsub ↦ Finset.blockLt_singleton.mpr (hFG hsub), fun n G f hG hf ↦ ?_⟩
  simpa only [Semigroup.blockWord_eq_combWord_singleton] using hmem n G f hG hf

private lemma prod_fin_succ_comb {M : Type*} [CommMonoid M] (m : ℕ) (g : Fin (m + 1) → M) :
    (∏ i : Fin (m + 1), g i) = g 0 * ∏ i : Fin m, g i.succ := by
  have hu : (Finset.univ : Finset (Fin (m + 1))) =
      ((Finset.univ : Finset (Fin m)).map (Fin.succEmb m)).cons 0 (by simp [Fin.succ_ne_zero]) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_cons, Finset.mem_map, Fin.coe_succEmb, true_and,
      true_iff]; exact (Fin.eq_zero_or_eq_succ i).imp id fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩
  rw [hu, Finset.prod_cons, Finset.prod_map]; rfl

private lemma coe_combWord_eq_prod_comm {S α : Type*} [AddCommSemigroup S] :
    ∀ (m : ℕ) (a : Fin (m + 1) → Multiplicative S) (t : Fin m → α) (f : α → Multiplicative S),
      WithOne.coe (Semigroup.combWord m a t f) =
        (∏ i : Fin (m + 1), WithOne.coe (a i)) * (∏ i : Fin m, WithOne.coe (f (t i)))
  | 0, _, _, _ => by simp
  | m + 1, a, t, f => by
    rw [Semigroup.combWord_succ, WithOne.coe_mul, WithOne.coe_mul,
      coe_combWord_eq_prod_comm m (Fin.tail a) (Fin.tail t) f,
      prod_fin_succ_comb (m + 1), prod_fin_succ_comb m (fun i ↦ WithOne.coe (f (t i)))]
    dsimp only [Fin.tail]; ac_rfl

private lemma toAdd_combWord_eq_nonemptyAddSum_comm {S α : Type*} [AddCommSemigroup S] (m : ℕ)
    (hm : (Finset.univ : Finset (Fin m)).Nonempty) (a : Fin (m + 1) → Multiplicative S)
    (t : Fin m → α) (f : α → Multiplicative S) :
    Multiplicative.toAdd (Semigroup.combWord m a t f) =
      (Finset.univ : Finset (Fin (m + 1))).nonemptyAddSum Finset.univ_nonempty
        (fun i ↦ Multiplicative.toAdd (a i)) +
      (Finset.univ : Finset (Fin m)).nonemptyAddSum hm
        (fun i ↦ Multiplicative.toAdd (f (t i))) := by
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_injective
  rw [ofAdd_toAdd, ofAdd_add, WithOne.coe_mul, Finset.coe_ofAdd_nonemptyAddSum,
    Finset.coe_ofAdd_nonemptyAddSum, coe_combWord_eq_prod_comm]; simp only [ofAdd_toAdd]

private lemma toAdd_orderedProd_eq_nonemptyAddSum {S α : Type*} [AddCommSemigroup S]
    [LinearOrder α] (u : α → Multiplicative S) (H : Finset α) (hH : H.Nonempty) :
    Multiplicative.toAdd (Semigroup.orderedProd u H hH) =
      H.nonemptyAddSum hH (fun i ↦ Multiplicative.toAdd (u i)) := by
  have h1 : Semigroup.orderedProd u H hH =
      Semigroup.orderedProd (fun i ↦ Multiplicative.ofAdd (Multiplicative.toAdd (u i))) H hH := rfl
  rw [h1, ← AddSemigroup.orderedAddProd_def, AddSemigroup.orderedAddProd_eq_nonemptyAddSum]

/-- **De--Hindman--Strauss Strong Central Sets Theorem** (additive commutative semigroup form):
every additively central set `A` in `[AddCommSemigroup S]` admits `α` and block-ordered finite sets
`H` indexed by nonempty `F : Finset (ℕ+ → S)` whose finite strict-chain sums all lie in `A`. -/
theorem IsAddCentralSet.strongAddCentral {S : Type*} [AddCommSemigroup S] {A : Set S}
    (hA : IsAddCentralSet A) :
    ∃ (α : {F : Finset (ℕ+ → S) // F.Nonempty} → S)
      (H : {F : Finset (ℕ+ → S) // F.Nonempty} → Finset ℕ+) (hH : ∀ F, (H F).Nonempty),
      (∀ ⦃F G : {F : Finset (ℕ+ → S) // F.Nonempty}⦄, F.1 ⊂ G.1 → (H F).BlockLt (H G)) ∧
      ∀ (n : ℕ+) (G : Fin n → {F : Finset (ℕ+ → S) // F.Nonempty}) (f : Fin n → ℕ+ → S),
        StrictMono (fun i ↦ (G i).1) → (∀ i, f i ∈ (G i).1) →
          (Finset.univ : Finset (Fin n)).nonemptyAddSum ⟨⟨0, n.pos⟩, Finset.mem_univ _⟩
            (fun i ↦ α (G i) + (H (G i)).nonemptyAddSum (hH (G i)) (f i)) ∈ A := by
  classical
  obtain ⟨k, a, t, ht_mono, hFG, hmem⟩ :=
    IsCentralSet.strongCentral (isAddCentralSet_multiplicative_iff.mpr hA)
  let toMul : (ℕ+ → S) ↪ (ℕ+ → Multiplicative S) := ⟨fun f n ↦ Multiplicative.ofAdd (f n),
    fun _ _ h ↦ funext fun n ↦ Multiplicative.ofAdd.injective (congrFun h n)⟩
  let lift : {F : Finset (ℕ+ → S) // F.Nonempty} →
      {F' : Finset (ℕ+ → Multiplicative S) // F'.Nonempty} := fun F ↦ ⟨F.1.map toMul, F.2.map⟩
  let α : {F : Finset (ℕ+ → S) // F.Nonempty} → S := fun F ↦
    (Finset.univ : Finset (Fin (k (lift F) + 2))).nonemptyAddSum Finset.univ_nonempty
      (fun i ↦ Multiplicative.toAdd (a (lift F) i))
  let H : {F : Finset (ℕ+ → S) // F.Nonempty} → Finset ℕ+ := fun F ↦
    (Finset.univ : Finset (Fin (k (lift F) + 1))).map ⟨t (lift F), (ht_mono (lift F)).injective⟩
  refine ⟨α, H, fun _ ↦ Finset.univ_nonempty.map, fun F G hsub x hx y hy ↦ ?_,
    fun n G f hG hf ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact lt_of_le_of_lt ((ht_mono (lift F)).monotone (Fin.le_last i)) (lt_of_lt_of_le
      (hFG (Finset.map_ssubset_map.mpr hsub)) ((ht_mono (lift G)).monotone (Fin.zero_le j)))
  · have hmem' := hmem n (fun i ↦ lift (G i)) (fun i ↦ toMul (f i))
      (fun i j hij ↦ Finset.map_ssubset_map.mpr (hG hij))
      (fun i ↦ Finset.mem_map_of_mem toMul (hf i))
    rw [Set.mem_preimage] at hmem'
    have hsum_eq : Multiplicative.toAdd (Semigroup.orderedProd (fun i : Fin n ↦
          Semigroup.combWord (k (lift (G i)) + 1) (a (lift (G i))) (t (lift (G i))) (toMul (f i)))
          Finset.univ ⟨⟨0, n.pos⟩, Finset.mem_univ _⟩) =
        (Finset.univ : Finset (Fin n)).nonemptyAddSum ⟨⟨0, n.pos⟩, Finset.mem_univ _⟩
          (fun i ↦ α (G i) + (H (G i)).nonemptyAddSum Finset.univ_nonempty.map (f i)) := by
      refine (toAdd_orderedProd_eq_nonemptyAddSum _ Finset.univ _).trans
        (Finset.nonemptyAddSum_congr rfl fun i _ ↦ ?_)
      rw [toAdd_combWord_eq_nonemptyAddSum_comm _ Finset.univ_nonempty]
      dsimp only [α, H]; rw [Finset.nonemptyAddSum_map _ Finset.univ_nonempty]; rfl
    rwa [← hsum_eq]

/-- **Hindman--Strauss Central Sets Theorem** (noncommutative semigroup sequence form): for any
central set `A` in `S` and sequence `y : ℕ → ℕ+ → S`, there exist combinatorial word sequences
whose finite ordered products choosing `y (f n)` with `f n ≤ n` all lie in `A`. -/
theorem IsCentralSet.exists_fp_combWord_le {S : Type*} [Semigroup S] {A : Set S}
    (hA : IsCentralSet A) (y : ℕ → ℕ+ → S) :
    ∃ (k : ℕ → ℕ) (a : ∀ n, Fin (k n + 2) → S) (t : ∀ n, Fin (k n + 1) → ℕ+),
      (∀ n, StrictMono (t n)) ∧ (∀ ⦃m n : ℕ⦄, m < n → t m (Fin.last (k m)) < t n 0) ∧
      ∀ (H : Finset ℕ) (hH : H.Nonempty) (f : ℕ → ℕ), (∀ n ∈ H, f n ≤ n) →
        Semigroup.orderedProd
          (fun n ↦ Semigroup.combWord (k n + 1) (a n) (t n) (y (f n))) H hH ∈ A := by
  classical
  by_cases hnt : Nontrivial S
  · obtain ⟨s₀, s₁, hsne⟩ := hnt
    have hinf : (Set.univ : Set (ℕ+ → S)).Infinite := by
      have : Infinite (ℕ+ → S) := Infinite.of_injective
        (fun k : ℕ+ ↦ fun n : ℕ+ ↦ if n = k then s₁ else s₀) fun m n h ↦ by
          have h1 := congrFun h m; simp only [↓reduceIte] at h1
          by_contra hne; split_ifs at h1 with heq <;> [exact absurd heq hne; exact hsne h1.symm]
      exact Set.infinite_univ
    let Fseq : ℕ → {F : Finset (ℕ+ → S) // F.Nonempty} := Nat.rec
      ⟨{y 0}, Finset.singleton_nonempty (y 0)⟩ fun n prev ↦
        let base := prev.1 ∪ (Finset.range (n + 2)).image y
        ⟨insert (Classical.choose (hinf.exists_notMem_finset base)) base,
          Finset.insert_nonempty _ base⟩
    have hF_ssub : ∀ n, (Fseq n).1 ⊂ (Fseq (n + 1)).1 := fun n ↦ by
      let base := (Fseq n).1 ∪ (Finset.range (n + 2)).image y
      have hfresh := (Classical.choose_spec (hinf.exists_notMem_finset base)).2
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left.trans (Finset.subset_insert _ _), fun heq ↦ hfresh ?_⟩
      have hmem : Classical.choose (hinf.exists_notMem_finset base) ∈ (Fseq (n + 1)).1 :=
        Finset.mem_insert_self _ base
      rw [← heq] at hmem; exact Finset.mem_union_left _ hmem
    have hF_mono : StrictMono (fun n ↦ (Fseq n).1) := strictMono_nat_of_lt_succ hF_ssub
    have hy_mem : ∀ k n : ℕ, k ≤ n → y k ∈ (Fseq n).1 := fun k n hkn ↦ by
      rcases n with _ | n
      · obtain rfl : k = 0 := by omega
        exact Finset.mem_singleton.mpr rfl
      · exact Finset.mem_insert_of_mem <| Finset.mem_union_right _ <|
          Finset.mem_image_of_mem y (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
    obtain ⟨k₀, a₀, t₀, ht₀, hFG, hmem⟩ := IsCentralSet.strongCentral hA
    refine ⟨fun n ↦ k₀ (Fseq n), fun n ↦ a₀ (Fseq n), fun n ↦ t₀ (Fseq n),
      fun n ↦ ht₀ (Fseq n), fun m n hmn ↦ hFG (hF_mono hmn), fun H hH f hf ↦ ?_⟩
    let r : ℕ+ := ⟨H.card, Finset.card_pos.mpr hH⟩; let emb : Fin r ↪o ℕ := H.orderEmbOfFin rfl
    have hmap : (Finset.univ : Finset (Fin r)).map emb.toEmbedding = H :=
      Finset.map_orderEmbOfFin_univ H rfl
    have h1 := hmem r (fun i ↦ Fseq (emb i)) (fun i ↦ y (f (emb i)))
      (fun i j hij ↦ hF_mono (emb.strictMono hij))
      (fun i ↦ hy_mem (f (emb i)) (emb i) (hf (emb i) (Finset.orderEmbOfFin_mem H rfl i)))
    have hord := Semigroup.orderedProd_map
      (fun n ↦ Semigroup.combWord (k₀ (Fseq n) + 1) (a₀ (Fseq n)) (t₀ (Fseq n)) (y (f n)))
      Finset.univ ⟨⟨0, r.pos⟩, Finset.mem_univ _⟩ emb (by simp [hmap, hH])
    rw [Semigroup.orderedProd_congr hmap (fun _ _ ↦ rfl)] at hord; exact hord ▸ h1
  · rw [not_nontrivial_iff_subsingleton] at hnt; rw [isCentralSet_def] at hA
    obtain ⟨p, _, hAp⟩ := hA; obtain ⟨s₀, hs₀⟩ := Ultrafilter.nonempty_of_mem hAp
    refine ⟨fun _ ↦ 0, fun _ _ ↦ s₀, fun n _ ↦ ⟨n + 1, Nat.succ_pos n⟩,
      fun _ _ _ hij ↦ absurd (Subsingleton.elim (α := Fin 1) _ _) hij.ne,
      fun m n hmn ↦ (PNat.coe_lt_coe _ _).mp (by dsimp only; rw [PNat.mk_coe, PNat.mk_coe]; omega),
      fun _ _ _ _ ↦ ?_⟩; convert hs₀

/-- Image of an additively central subset of `ℕ+` under `ℕ+ → ℤ` is additively central in `ℤ`.
-/
theorem isAddCentralSet_coe_int_of_pnat {C : Set ℕ+} (hC : IsAddCentralSet C) :
    IsAddCentralSet ((fun n : ℕ+ ↦ (n : ℤ)) '' C) := by
  classical
  let ι : ℕ+ → ℤ := fun n ↦ (n : ℤ)
  have hι_inj : Function.Injective ι := fun a b h ↦ PNat.coe_injective (Int.ofNat.inj h)
  rw [isAddCentralSet_def] at hC; obtain ⟨p₀, hp₀_min, hCp₀⟩ := hC
  have hp₀_rem : p₀ ∈ Ultrafilter.remainderSet ℕ+ :=
    Ultrafilter.addMinimalIdeal_subset_remainderSet_of_isCancelAdd
      (AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp₀_min).1
  let p : Ultrafilter ℤ := p₀.map ι
  have hmap_add : ∀ q₁ q₂ : Ultrafilter ℕ+, (q₁ + q₂).map ι = q₁.map ι + q₂.map ι := fun q₁ q₂ ↦ by
    refine Ultrafilter.ext fun B ↦ ?_
    change (∀ᶠ x in ↑(q₁ + q₂), ι x ∈ B) ↔ (∀ᶠ z in ↑(q₁.map ι + q₂.map ι), z ∈ B)
    simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, Filter.eventually_map]
    exact ⟨fun h ↦ h.mono fun a ha ↦ ha.mono fun b hb ↦ by simpa [ι, PNat.add_coe] using hb,
      fun h ↦ h.mono fun a ha ↦ ha.mono fun b hb ↦ by simpa [ι, PNat.add_coe] using hb⟩
  have hpp : p + p = p := by dsimp only [p]; rw [← hmap_add p₀ p₀, hp₀_min.add_self]
  have hrange_left : ∀ r : Ultrafilter ℤ, Set.range ι ∈ r + p := fun r ↦ by
    rw [Ultrafilter.mem_add_iff_leftAddPreimageSet]
    have huniv : {x : ℤ | leftAddPreimageSet x (Set.range ι) ∈ p} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      change ι ⁻¹' leftAddPreimageSet x (Set.range ι) ∈ p₀
      let bad : Finset ℕ+ := (Finset.range (Int.toNat (1 - x) + 1)).image Nat.succPNat
      have hcompl : (bad : Set ℕ+)ᶜ ∈ p₀ := Ultrafilter.compl_mem_iff_notMem.mpr
        (Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hp₀_rem _ bad.finite_toSet)
      refine Filter.mem_of_superset hcompl fun n hn ↦ ?_
      rw [Set.mem_compl_iff, Finset.mem_coe] at hn
      rw [Set.mem_preimage, mem_leftAddPreimageSet_iff]
      have hge : 1 ≤ x + (n : ℤ) := by
        by_contra hlt; apply hn; refine Finset.mem_image.mpr ⟨(n : ℕ) - 1, Finset.mem_range.mpr
          (by have := n.pos; omega), PNat.eq (by rw [Nat.succPNat_coe]; have := n.pos; omega)⟩
      exact ⟨⟨Int.toNat (x + (n : ℤ)), by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    rw [huniv]; exact Filter.univ_mem
  have _ : T2Space (Multiplicative (Ultrafilter ℤ)) :=
    (Homeomorph.ofAdd (X := Ultrafilter ℤ)).symm.isEmbedding.t2Space
  let pM := Ultrafilter.multiplicativeHomeomorph ℤ p
  have hpM_idem : IsIdempotentElem pM := by
    rw [isIdempotentElem_iff, ← Ultrafilter.multiplicativeHomeomorph_map_add, hpp]
  obtain ⟨qM, hqM_min, hqM_le⟩ := Semigroup.exists_isMinimalIdempotentElem_idempotentLE hpM_idem
  let q : Ultrafilter ℤ := (Ultrafilter.multiplicativeHomeomorph ℤ).symm qM
  have hq_hom : Ultrafilter.multiplicativeHomeomorph ℤ q = qM :=
    (Ultrafilter.multiplicativeHomeomorph ℤ).apply_symm_apply qM
  have hq_min : AddSemigroup.IsMinimalIdempotentElem q :=
    Ultrafilter.isMinimalIdempotentElem_multiplicativeHomeomorph_iff.mpr (hq_hom.symm ▸ hqM_min)
  have hqp : q + p = q := (Ultrafilter.multiplicativeHomeomorph ℤ).injective <| by
    rw [Ultrafilter.multiplicativeHomeomorph_map_add, hq_hom]; exact hqM_le.1
  have hpq : p + q = q := (Ultrafilter.multiplicativeHomeomorph ℤ).injective <| by
    rw [Ultrafilter.multiplicativeHomeomorph_map_add, hq_hom]; exact hqM_le.2
  have hq_range : Set.range ι ∈ q := hqp ▸ hrange_left q
  let q₀ : Ultrafilter ℕ+ := q.comap hι_inj hq_range
  have hq₀_map : q₀.map ι = q := Ultrafilter.ext fun B ↦ by
    rw [Ultrafilter.mem_map, Ultrafilter.mem_comap, Set.image_preimage_eq_inter_range]
    exact ⟨fun h ↦ Filter.mem_of_superset h Set.inter_subset_left,
      fun h ↦ Filter.inter_mem h hq_range⟩
  have hmap_inj : Function.Injective (Ultrafilter.map ι) := fun u₁ u₂ hu ↦ by
    ext s; rw [← Set.preimage_image_eq s hι_inj, ← Ultrafilter.mem_map, hu, Ultrafilter.mem_map]
  have hq₀_eq : q₀ = p₀ := hp₀_min.eq_of_add_eq
    (hmap_inj (by rw [hmap_add, hq₀_map, hq_min.add_self]))
    (hmap_inj (by rw [hmap_add, hq₀_map, hqp])) (hmap_inj (by rw [hmap_add, hq₀_map, hpq]))
  have hp_min : AddSemigroup.IsMinimalIdempotentElem p :=
    (show p = q by dsimp only [p]; rw [← hq₀_eq, hq₀_map]) ▸ hq_min
  rw [isAddCentralSet_def]; refine ⟨p, hp_min, ?_⟩
  change ι ⁻¹' (ι '' C) ∈ p₀; rwa [Set.preimage_image_eq C hι_inj]

end JSetAndCSet

/-! ### 3. Polynomial IP Recurrence for Piecewise Syndetic and Central Sets -/

section PolynomialIPBridge

/-- Every additively piecewise syndetic set $A \subseteq H$ in an abelian group contains shifted
zero-constant group-polynomial images `a + P (∑ t ∈ H_idx, f t)` simultaneously across arbitrary
finite families `F` of sequences and `T` of zero-constant group polynomials. -/
theorem IsAddPiecewiseSyndeticSet.exists_poly_mem_finset_sum
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {A : Set H} (hA : IsAddPiecewiseSyndeticSet A)
    (F : Finset (ℕ+ → G)) (T : Finset (G → H))
    (hT : ∀ P ∈ T, GroupPolynomial.IsGroupPolynomial P ∧ P 0 = 0) :
    ∃ (a : H) (H_idx : Finset ℕ+), H_idx.Nonempty ∧
      ∀ f ∈ F, ∀ P ∈ T, a + P (∑ t ∈ H_idx, f t) ∈ A := by
  obtain ⟨S₀, _, hW⟩ := isAddPiecewiseSyndeticSet_iff.mp hA
  exact Combinatorics.exists_poly_mem_finset_sum_of_isAddThickSet_iUnion hW F T hT

/-- Shifted index-bound variant of `Set.IsAddPiecewiseSyndeticSet.exists_poly_mem_finset_sum`:
every element of `H_idx` can be chosen strictly greater than a given threshold `m : ℕ`. -/
theorem IsAddPiecewiseSyndeticSet.exists_poly_mem_finset_sum_gt
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {A : Set H} (hA : IsAddPiecewiseSyndeticSet A)
    (F : Finset (ℕ+ → G)) (T : Finset (G → H))
    (hT : ∀ P ∈ T, GroupPolynomial.IsGroupPolynomial P ∧ P 0 = 0) (m : ℕ) :
    ∃ (a : H) (H_idx : Finset ℕ+), H_idx.Nonempty ∧ (∀ t ∈ H_idx, m < (t : ℕ)) ∧
      ∀ f ∈ F, ∀ P ∈ T, a + P (∑ t ∈ H_idx, f t) ∈ A := by
  obtain ⟨S₀, _, hW⟩ := isAddPiecewiseSyndeticSet_iff.mp hA
  exact Combinatorics.exists_poly_mem_finset_sum_gt_of_isAddThickSet_iUnion hW F T hT m

/-- Every additively central set $A \subseteq H$ in an abelian group contains shifted zero-constant
group-polynomial images `a + P (∑ t ∈ H_idx, f t)` simultaneously across arbitrary finite
families `F` of sequences and `T` of zero-constant group polynomials. -/
theorem IsAddCentralSet.exists_poly_mem_finset_sum
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {A : Set H} (hA : IsAddCentralSet A)
    (F : Finset (ℕ+ → G)) (T : Finset (G → H))
    (hT : ∀ P ∈ T, GroupPolynomial.IsGroupPolynomial P ∧ P 0 = 0) :
    ∃ (a : H) (H_idx : Finset ℕ+), H_idx.Nonempty ∧
      ∀ f ∈ F, ∀ P ∈ T, a + P (∑ t ∈ H_idx, f t) ∈ A :=
  hA.isAddPiecewiseSyndeticSet.exists_poly_mem_finset_sum F T hT

/-- Shifted index-bound variant of `Set.IsAddCentralSet.exists_poly_mem_finset_sum`: every
element of `H_idx` can be chosen strictly greater than a given threshold `m : ℕ`. -/
theorem IsAddCentralSet.exists_poly_mem_finset_sum_gt
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {A : Set H} (hA : IsAddCentralSet A)
    (F : Finset (ℕ+ → G)) (T : Finset (G → H))
    (hT : ∀ P ∈ T, GroupPolynomial.IsGroupPolynomial P ∧ P 0 = 0) (m : ℕ) :
    ∃ (a : H) (H_idx : Finset ℕ+), H_idx.Nonempty ∧ (∀ t ∈ H_idx, m < (t : ℕ)) ∧
      ∀ f ∈ F, ∀ P ∈ T, a + P (∑ t ∈ H_idx, f t) ∈ A :=
  hA.isAddPiecewiseSyndeticSet.exists_poly_mem_finset_sum_gt F T hT m

end PolynomialIPBridge

/-! ### 4. Concrete Noncommutative and Additive Witnesses -/

section ConcreteWitnesses

open scoped PaperLib.UltrafilterSemigroup

private def freeGroupParityHom : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
  FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2))

private lemma freeGroup_zpow_inj :
    Function.Injective (fun n : ℤ ↦ FreeGroup.of (0 : Fin 2) ^ n) := by
  let φ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
  have hφ : ∀ k : ℤ, φ (FreeGroup.of (0 : Fin 2) ^ k) = Multiplicative.ofAdd k := fun k ↦ by
    rw [map_zpow, FreeGroup.lift_apply_of, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one]
  intro m n h
  have h1 := congrArg φ h
  dsimp only at h1
  rw [hφ m, hφ n] at h1
  exact Multiplicative.ofAdd.injective h1

/-- Concrete noncommutative infinite cancellative witness on `FreeGroup (Fin 2)`: exhibits
noncommutativity `FreeGroup.of 0 * FreeGroup.of 1 ≠ FreeGroup.of 1 * FreeGroup.of 0`, a proper
central subset (hence a $C$-set), a nonprincipal minimal idempotent in `Ultrafilter.remainderSet`,
and the singleton `{FreeGroup.of 0}` as a non-central set. -/
theorem exists_noncomm_freeGroup_central_witness :
    ∃ A : Set (FreeGroup (Fin 2)),
      (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ≠ FreeGroup.of 1 * FreeGroup.of 0) ∧
      IsCentralSet A ∧ A ≠ Set.univ ∧ IsCSet A ∧
      ¬ IsCentralSet ({FreeGroup.of (0 : Fin 2)} : Set (FreeGroup (Fin 2))) ∧
      (∃ e : Ultrafilter (FreeGroup (Fin 2)),
        let _ := Ultrafilter.semigroup (M := FreeGroup (Fin 2))
        Semigroup.IsMinimalIdempotentElem e ∧
          e ∈ Ultrafilter.remainderSet (FreeGroup (Fin 2))) := by
  have hnoncomm : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ≠
      FreeGroup.of 1 * FreeGroup.of 0 := by
    let ψ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift (fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2)
    intro h
    have h1 := congrArg (fun g ↦ ψ g 0) h
    have hev : Equiv.swap (0 : Fin 3) 1 ((Equiv.swap 1 2) 0) =
        Equiv.swap 1 2 ((Equiv.swap 0 1) 0) := by
      simpa [ψ, Equiv.Perm.mul_apply] using h1
    revert hev; decide
  have _ : Infinite (FreeGroup (Fin 2)) := Infinite.of_injective _ freeGroup_zpow_inj
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have _ : IsRightTopologicalSemigroup (Multiplicative (ZMod 2)) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let A : Set (FreeGroup (Fin 2)) := {g | freeGroupParityHom g = 1}
  obtain ⟨e, he⟩ := Semigroup.exists_isMinimalIdempotentElem (S := Ultrafilter (FreeGroup (Fin 2)))
  have heK : e ∈ Semigroup.minimalIdeal (Ultrafilter (FreeGroup (Fin 2))) :=
    (Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp he).1
  have he_rem : e ∈ Ultrafilter.remainderSet (FreeGroup (Fin 2)) :=
    Ultrafilter.minimalIdeal_subset_remainderSet_of_isCancelMul heK
  have htc : ∀ s : FreeGroup (Fin 2),
      freeGroupParityHom s ∈ topologicalCentre (Multiplicative (ZMod 2)) :=
    fun _ ↦ _root_.mem_topologicalCentre_iff.mpr continuous_of_discreteTopology
  let φ : FreeGroup (Fin 2) →ₙ* Multiplicative (ZMod 2) := freeGroupParityHom.toMulHom
  have hext : Ultrafilter.extend φ e * Ultrafilter.extend φ e = Ultrafilter.extend φ e := by
    rw [← Ultrafilter.extend_mul_of_mem_topologicalCentre φ htc e e, he.isIdempotentElem.eq]
  have hext1 : Ultrafilter.extend φ e = 1 :=
    mul_left_cancel (hext.trans (mul_one _).symm)
  have hle : (↑(e.map φ) : Filter (Multiplicative (ZMod 2))) ≤ pure 1 := by
    simpa [nhds_discrete] using ultrafilter_extend_eq_iff.mp hext1
  have hAe : A ∈ e := by
    have hpre : φ ⁻¹' {(1 : Multiplicative (ZMod 2))} ∈ e := Filter.le_pure_iff.mp hle
    exact Filter.mem_of_superset hpre fun g hg ↦ hg
  have hAc : IsCentralSet A := by
    rw [isCentralSet_def]; exact ⟨e, he, hAe⟩
  have hAne : A ≠ Set.univ := fun h ↦ by
    have h0 : FreeGroup.of (0 : Fin 2) ∈ A := h ▸ Set.mem_univ _
    simp [A, freeGroupParityHom] at h0
  have hnot_sing : ¬ IsCentralSet ({FreeGroup.of (0 : Fin 2)} : Set (FreeGroup (Fin 2))) := by
    intro hsing
    obtain ⟨s, hs⟩ := hsing.exists_FP
    have hs0 : s.get 0 = FreeGroup.of (0 : Fin 2) := hs _ (Hindman.FP.singleton s 0)
    have hs1 : s.get 1 = FreeGroup.of (0 : Fin 2) := hs _ (Hindman.FP.singleton s 1)
    have hs01 : s.get 0 * s.get 1 = FreeGroup.of (0 : Fin 2) :=
      hs _ (Hindman.FP.mul_two s 0 1 Nat.zero_lt_one)
    rw [hs0, hs1] at hs01
    have hunit : FreeGroup.of (0 : Fin 2) = 1 := mul_right_cancel (hs01.trans (one_mul _).symm)
    have h01 : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 = FreeGroup.of 1 * FreeGroup.of 0 := by
      rw [hunit, one_mul, mul_one]
    exact hnoncomm h01
  exact ⟨A, hnoncomm, hAc, hAne, IsCentralSet.isCSet hAc, hnot_sing, ⟨e, he, he_rem⟩⟩

/-- Concrete additive witness on `ℤ`: the even integers `2ℤ` form a proper additively central
subset (via `isAddCentralSet_coe_int_of_pnat`), the odd integers are not additively central, and
for any finite family of sequences `ℕ+ → ℤ` and threshold `m : ℕ`, `2ℤ` contains shifted quadratic
values `a + ((∑ t ∈ H_idx, f t) ^ 2 - ∑ t ∈ H_idx, f t)` with all indices `> m`. -/
theorem exists_int_even_central_poly_witness (F : Finset (ℕ+ → ℤ)) (m : ℕ) :
    IsAddCentralSet ({x : ℤ | x % 2 = 0}) ∧ ({x : ℤ | x % 2 = 0}) ≠ Set.univ ∧
      ¬ IsAddCentralSet ({x : ℤ | x % 2 ≠ 0}) ∧
      ∃ (a : ℤ) (H_idx : Finset ℕ+), H_idx.Nonempty ∧ (∀ t ∈ H_idx, m < (t : ℕ)) ∧
        ∀ f ∈ F, a + ((∑ t ∈ H_idx, f t) ^ 2 - ∑ t ∈ H_idx, f t) ∈ ({x : ℤ | x % 2 = 0}) := by
  have heven : IsAddCentralSet ({x : ℤ | x % 2 = 0}) := by
    refine (isAddCentralSet_coe_int_of_pnat isAddCentralSet_even_pnat.1).mono ?_
    rintro x ⟨n, hn, rfl⟩
    rw [Set.mem_ofPred_eq] at hn ⊢
    obtain ⟨k, hk⟩ := hn
    dsimp only
    rw [hk, Nat.cast_add]
    omega
  have heven_ne : ({x : ℤ | x % 2 = 0} : Set ℤ) ≠ Set.univ := fun h ↦ by
    have h1 : (1 : ℤ) ∈ ({x : ℤ | x % 2 = 0} : Set ℤ) := h ▸ Set.mem_univ 1
    rw [Set.mem_ofPred_eq] at h1
    omega
  have hodd : ¬ IsAddCentralSet ({x : ℤ | x % 2 ≠ 0} : Set ℤ) := by
    intro h
    obtain ⟨s, hs⟩ := h.exists_FS
    have hs0 := hs _ (Hindman.FS.singleton s 0)
    have hs1 := hs _ (Hindman.FS.singleton s 1)
    have hs01 := hs _ (Hindman.FS.add_two s 0 1 Nat.zero_lt_one)
    rw [Set.mem_ofPred_eq] at hs0 hs1 hs01
    omega
  let P : ℤ → ℤ := fun x ↦ x ^ 2 - x
  have hP : GroupPolynomial.IsGroupPolynomial P ∧ P 0 = 0 :=
    ⟨GroupPolynomial.isGroupPolynomial_sq_int.sub
      (GroupPolynomial.isGroupPolynomial_of_addMonoidHomClass (AddMonoidHom.id ℤ)), by simp [P]⟩
  obtain ⟨a, H_idx, hne, hgt, hmem⟩ := IsAddCentralSet.exists_poly_mem_finset_sum_gt heven F {P}
    (fun Q hQ ↦ (Finset.mem_singleton.mp hQ) ▸ hP) m
  exact ⟨heven, heven_ne, hodd, a, H_idx, hne, hgt,
    fun f hf ↦ hmem f hf P (Finset.mem_singleton_self P)⟩

end ConcreteWitnesses

end Set
