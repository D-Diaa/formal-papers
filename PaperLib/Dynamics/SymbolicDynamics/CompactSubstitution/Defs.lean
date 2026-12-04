module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Continuous Substitutions on Topological Alphabets

Defines continuous substitutions `Dynamics.CompactSubstitution` on an arbitrary topological
alphabet `A`, word iteration, constant-length and primitivity predicates, and concrete examples
(`Dynamics.fibonacciSubst` and `Dynamics.unitIdSubst`).

## Main declarations

* `Dynamics.CompactSubstitution`: continuous substitution assigning a nonempty finite word to
  each letter of a topological space `A`, with `CompactSubstitution.ext`,
  `CompactSubstitution.ofDiscrete`, local constancy of word length
  (`CompactSubstitution.isLocallyConstant_word_length`), continuity of word sums
  (`CompactSubstitution.continuous_sum_map_word`), and compactness length bound
  (`CompactSubstitution.exists_word_length_le`).
* `Dynamics.CompactSubstitution.wordIter`, `Dynamics.CompactSubstitution.iter`: `n`-fold word
  iteration as a continuous substitution on `A`.
* `Dynamics.CompactSubstitution.IsConstantLength`, `Dynamics.CompactSubstitution.IsPrimitive`:
  constant-length and primitivity predicates, including existence of a word of length at least `2`
  on nontrivial Hausdorff primitive alphabets
  (`CompactSubstitution.IsPrimitive.exists_two_le_word_length`) and uniform expansion of some
  iterate (`CompactSubstitution.IsPrimitive.exists_iter_two_le_length`).
* `Dynamics.fibonacciSubst`, `Dynamics.unitIdSubst`: primitive non-constant-length and
  one-point constant-length examples.
-/

public section

open Filter Topology

namespace Dynamics

/-- A continuous substitution on a topological alphabet `A`, assigning a nonempty finite word
`word b : List A` to each letter `b : A` continuously with respect to the disjoint-union product
topology on `Σ m : ℕ, Fin m → A`. -/
structure CompactSubstitution (A : Type*) [TopologicalSpace A] where
  /-- The nonempty word assigned to each letter `b : A`. -/
  word : A → List A
  /-- Every substituted word is nonempty. -/
  word_ne_nil : ∀ b : A, word b ≠ []
  /-- Continuity of the map sending `b` to `(length, get)` in `Σ m : ℕ, Fin m → A`. -/
  continuous_toSigma :
    Continuous (fun b : A ↦ (⟨(word b).length, (word b).get⟩ : Σ m : ℕ, Fin m → A))

namespace CompactSubstitution

section Basic

variable {A : Type*} [TopologicalSpace A]

@[ext]
theorem ext {ϱ₁ ϱ₂ : CompactSubstitution A} (h : ∀ b : A, ϱ₁.word b = ϱ₂.word b) :
    ϱ₁ = ϱ₂ := by
  cases ϱ₁
  cases ϱ₂
  simp only [mk.injEq]
  exact funext h

/-- Every substituted word has strictly positive length. -/
theorem word_length_pos (ϱ : CompactSubstitution A) (b : A) : 0 < (ϱ.word b).length :=
  List.length_pos_iff.mpr (ϱ.word_ne_nil b)

/-- The word-length function `b ↦ (ϱ.word b).length` is locally constant on `A`. -/
theorem isLocallyConstant_word_length (ϱ : CompactSubstitution A) :
    IsLocallyConstant (fun b : A ↦ (ϱ.word b).length) :=
  IsLocallyConstant.iff_isOpen_fiber.2 fun m ↦
    (isOpen_sigma_fst_preimage {m}).preimage ϱ.continuous_toSigma

/-- Around any letter `b₀`, the set of letters having the same substituted word length is open. -/
theorem isOpen_word_length_eq (ϱ : CompactSubstitution A) (b₀ : A) :
    IsOpen {b : A | (ϱ.word b).length = (ϱ.word b₀).length} :=
  ϱ.isLocallyConstant_word_length.isOpen_fiber _

/-- Summing a continuous function `f : A → M` over the letters of `ϱ.word b` yields a continuous
function of `b : A` whenever `M` is a topological additive commutative monoid. -/
theorem continuous_sum_map_word {M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (ϱ : CompactSubstitution A) {f : A → M} (hf : Continuous f) :
    Continuous (fun b : A ↦ ((ϱ.word b).map f).sum) := by
  let toSigmaSum : (Σ m : ℕ, Fin m → A) → M :=
    fun p ↦ (List.ofFn fun i : Fin p.1 ↦ f (p.2 i)).sum
  have hSigma : Continuous toSigmaSum := by
    refine continuous_sigma_iff.2 fun m ↦ ?_
    have heq : (fun g : Fin m → A ↦ toSigmaSum ⟨m, g⟩) =
        fun g : Fin m → A ↦ ((List.finRange m).map fun i ↦ f (g i)).sum := by
      ext g
      simp only [toSigmaSum, List.ofFn_eq_map]
    rw [heq]
    exact continuous_list_sum (List.finRange m) fun i _ ↦ hf.comp (continuous_apply i)
  have hcomp : (fun b : A ↦ ((ϱ.word b).map f).sum) =
      toSigmaSum ∘ (fun b : A ↦ (⟨(ϱ.word b).length, (ϱ.word b).get⟩ : Σ m : ℕ, Fin m → A)) := by
    ext b
    dsimp only [Function.comp_apply, toSigmaSum]
    change ((ϱ.word b).map f).sum = (List.ofFn (f ∘ (ϱ.word b).get)).sum
    rw [← List.map_ofFn, List.ofFn_get]
  rw [hcomp]
  exact hSigma.comp ϱ.continuous_toSigma

/-- On a compact alphabet `A`, substituted word lengths are uniformly bounded. -/
theorem exists_word_length_le [CompactSpace A] (ϱ : CompactSubstitution A) :
    ∃ L : ℕ, ∀ b : A, (ϱ.word b).length ≤ L := by
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image
    (ϱ.isLocallyConstant_word_length.continuous.continuousOn)
  exact ⟨L, fun b ↦ hL ⟨b, Set.mem_univ b, rfl⟩⟩

/-- Construct a `CompactSubstitution` from any nonempty-word rule on a discrete alphabet. -/
def ofDiscrete [DiscreteTopology A] (word : A → List A) (hne : ∀ b : A, word b ≠ []) :
    CompactSubstitution A where
  word := word
  word_ne_nil := hne
  continuous_toSigma := continuous_of_discreteTopology

@[simp, grind =]
theorem ofDiscrete_word [DiscreteTopology A] (word : A → List A) (hne : ∀ b : A, word b ≠ [])
    (b : A) : (ofDiscrete word hne).word b = word b := by rfl

end Basic

section Iteration

variable {A : Type*} [TopologicalSpace A]

/-- The `n`-fold word iterate of a continuous substitution `ϱ`. -/
@[expose] def wordIter (ϱ : CompactSubstitution A) : ℕ → A → List A
  | 0, b => [b]
  | n + 1, b => (wordIter ϱ n b).flatMap ϱ.word

theorem wordIter_def (ϱ : CompactSubstitution A) (n : ℕ) (b : A) :
    ϱ.wordIter n b = Nat.rec [b] (fun _ ih ↦ ih.flatMap ϱ.word) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordIter, ih]

@[simp, grind =]
theorem wordIter_zero (ϱ : CompactSubstitution A) (b : A) : ϱ.wordIter 0 b = [b] := by rfl

@[simp, grind =]
theorem wordIter_one (ϱ : CompactSubstitution A) (b : A) : ϱ.wordIter 1 b = ϱ.word b := by
  simp [wordIter]

/-- Inductive step for `ϱ.wordIter` (`n + 1`-fold iterate via `flatMap ϱ.word`). -/
theorem wordIter_succ (ϱ : CompactSubstitution A) (n : ℕ) (b : A) :
    ϱ.wordIter (n + 1) b = (ϱ.wordIter n b).flatMap ϱ.word := by rfl

/-- Semigroup law `ϱ.wordIter (m + n) b = (ϱ.wordIter m b).flatMap (ϱ.wordIter n)`. -/
theorem wordIter_add (ϱ : CompactSubstitution A) (m n : ℕ) (b : A) :
    ϱ.wordIter (m + n) b = (ϱ.wordIter m b).flatMap (ϱ.wordIter n) := by
  induction n generalizing b with
  | zero =>
    change ϱ.wordIter m b = (ϱ.wordIter m b).flatMap fun c ↦ [c]
    simp
  | succ n ih =>
    rw [← add_assoc, wordIter_succ, ih, List.flatMap_assoc]
    rfl

/-- Reverse inductive step `ϱ.wordIter (n + 1) b = (ϱ.word b).flatMap (ϱ.wordIter n)`. -/
theorem wordIter_succ' (ϱ : CompactSubstitution A) (n : ℕ) (b : A) :
    ϱ.wordIter (n + 1) b = (ϱ.word b).flatMap (ϱ.wordIter n) := by
  rw [Nat.add_comm, wordIter_add, wordIter_one]

/-- Every iterated substituted word is nonempty. -/
theorem wordIter_ne_nil (ϱ : CompactSubstitution A) (n : ℕ) (b : A) :
    ϱ.wordIter n b ≠ [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordIter_succ]
    intro h
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ ih
    exact ϱ.word_ne_nil c (List.flatMap_eq_nil_iff.mp h c hc)

/-- Every iterated substituted word has length at least `1`. -/
theorem one_le_length_wordIter (ϱ : CompactSubstitution A) (n : ℕ) (b : A) :
    1 ≤ (ϱ.wordIter n b).length :=
  List.length_pos_iff.mpr (ϱ.wordIter_ne_nil n b)

private noncomputable def toSigmaList {B : Type*} (l : List B) : Σ m : ℕ, Fin m → B :=
  ⟨l.length, l.get⟩

private lemma length_flatten_ofFn {B : Type*} {m : ℕ} (k : Fin m → ℕ)
    (F : ∀ i : Fin m, Fin (k i) → B) :
    ((List.ofFn fun i : Fin m ↦ List.ofFn (F i)).flatten).length = ∑ i : Fin m, k i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, Fin.sum_univ_succ]
    congr 1
    exact ih (fun i ↦ k i.succ) (fun i ↦ F i.succ)

private lemma continuous_flattenFixed_get {B : Type*} [TopologicalSpace B] {m : ℕ} (k : Fin m → ℕ)
    (r : Fin (∑ i : Fin m, k i)) :
    Continuous (fun F : (∀ i : Fin m, Fin (k i) → B) ↦
      ((List.ofFn fun i : Fin m ↦ List.ofFn (F i)).flatten).get
        (r.cast (length_flatten_ofFn k F).symm)) := by
  induction m with
  | zero => exact r.elim0
  | succ m ih =>
    by_cases hr : (r : ℕ) < k 0
    · have hcoord : (fun F : ∀ i : Fin (m + 1), Fin (k i) → B ↦
          ((List.ofFn fun i : Fin (m + 1) ↦ List.ofFn (F i)).flatten).get
            (r.cast (length_flatten_ofFn k F).symm)) = fun F ↦ F 0 ⟨r, hr⟩ := by
        ext F
        simp only [List.ofFn_succ, List.flatten_cons, List.get_eq_getElem, Fin.val_cast]
        rw [List.getElem_append_left (by simp [hr]), List.getElem_ofFn]
      rw [hcoord]
      exact (continuous_apply (⟨r, hr⟩ : Fin (k 0))).comp (continuous_apply 0)
    · have hlt : (r : ℕ) - k 0 < ∑ i : Fin m, k i.succ := by
        have hsum : ∑ i : Fin (m + 1), k i = k 0 + ∑ i : Fin m, k i.succ := Fin.sum_univ_succ k
        have h := r.isLt
        omega
      let idx : Fin (∑ i : Fin m, k i.succ) := ⟨(r : ℕ) - k 0, hlt⟩
      have hcoord : (fun F : ∀ i : Fin (m + 1), Fin (k i) → B ↦
          ((List.ofFn fun i : Fin (m + 1) ↦ List.ofFn (F i)).flatten).get
            (r.cast (length_flatten_ofFn k F).symm)) =
          (fun G : (∀ i : Fin m, Fin (k i.succ) → B) ↦
            ((List.ofFn fun i : Fin m ↦ List.ofFn (G i)).flatten).get
              (idx.cast (length_flatten_ofFn (fun i ↦ k i.succ) G).symm)) ∘
            fun F i ↦ F i.succ := by
        ext F
        simp only [Function.comp_apply, List.ofFn_succ, List.flatten_cons, List.get_eq_getElem,
          Fin.val_cast]
        rw [List.getElem_append_right (by simp; omega)]
        simp [idx]
      rw [hcoord]
      exact (ih (fun i ↦ k i.succ) idx).comp (continuous_pi fun i ↦ continuous_apply i.succ)

private lemma sigmaList_cast_eq {B : Type*} (L : List B) {N : ℕ} (hLN : L.length = N) :
    (⟨N, fun r : Fin N ↦ L.get (r.cast hLN.symm)⟩ : Σ n : ℕ, Fin n → B) = ⟨L.length, L.get⟩ := by
  subst hLN
  rfl

private lemma ofFn_fin_cast_eq {B : Type*} {k₁ k₂ : ℕ} (hk : k₁ = k₂) (fk : Fin k₁ → B) :
    List.ofFn (fun j : Fin k₂ ↦ fk (j.cast hk.symm)) = List.ofFn fk := by
  subst hk
  rfl

private lemma continuous_toSigma_flatMap {u v : A → List A}
    (hu : Continuous (fun b : A ↦ toSigmaList (u b)))
    (hv : Continuous (fun b : A ↦ toSigmaList (v b))) :
    Continuous (fun b : A ↦ toSigmaList ((u b).flatMap v)) := by
  let lift : (Σ m : ℕ, Fin m → A) → (Σ m : ℕ, Fin m → Σ k : ℕ, Fin k → A) :=
    fun ⟨m, g⟩ ↦ ⟨m, fun i ↦ toSigmaList (v (g i))⟩
  have hLift : Continuous lift :=
    continuous_sigma_iff.2 fun m ↦
      continuous_sigmaMk.comp (continuous_pi fun i ↦ hv.comp (continuous_apply i))
  let flattenSigma : (Σ m : ℕ, Fin m → Σ k : ℕ, Fin k → A) → (Σ N : ℕ, Fin N → A) :=
    fun ⟨m, G⟩ ↦ toSigmaList ((List.ofFn fun i : Fin m ↦ List.ofFn (G i).2).flatten)
  have hFlat : Continuous flattenSigma := by
    refine continuous_sigma_iff.2 fun m ↦ continuous_iff_continuousAt.2 fun G₀ ↦ ?_
    let k₀ : Fin m → ℕ := fun i ↦ (G₀ i).1
    let N₀ : ℕ := ∑ i : Fin m, k₀ i
    let U : Set (Fin m → Σ k : ℕ, Fin k → A) :=
      ⋂ i : Fin m, (fun G : Fin m → Σ k : ℕ, Fin k → A ↦ G i) ⁻¹'
        (Sigma.fst ⁻¹' ({k₀ i} : Set ℕ))
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
      (isOpen_sigma_fst_preimage {k₀ i}).preimage (continuous_apply i)
    have hG₀_mem : G₀ ∈ U := Set.mem_iInter.mpr fun _ ↦ rfl
    let proj (G : Fin m → Σ k : ℕ, Fin k → A) (i : Fin m) (j : Fin (k₀ i)) : A :=
      if h : (G i).1 = k₀ i then (G i).2 (j.cast h.symm) else (G₀ i).2 j
    have hproj_cont (i : Fin m) (j : Fin (k₀ i)) : ContinuousAt (fun G ↦ proj G i j) G₀ := by
      let Φ (p : Σ k : ℕ, Fin k → A) : A :=
        if h : p.1 = k₀ i then p.2 (j.cast h.symm) else (G₀ i).2 j
      have hΦ : ContinuousAt Φ (G₀ i) := by
        have hGi0 : G₀ i = ⟨k₀ i, (G₀ i).2⟩ := rfl
        rw [hGi0, ContinuousAt, Sigma.nhds_mk]
        have hcomp : Φ ∘ Sigma.mk (k₀ i) = fun g : Fin (k₀ i) → A ↦ g j := by
          ext g
          simp [Φ]
        rw [Filter.tendsto_map'_iff, hcomp]
        have hf_eq : Φ ⟨k₀ i, (G₀ i).2⟩ = (G₀ i).2 j := by simp [Φ]
        rw [hf_eq]
        exact (continuous_apply j).continuousAt
      exact ContinuousAt.comp (g := Φ) (f := fun G : Fin m → Σ k : ℕ, Fin k → A ↦ G i)
        hΦ (continuous_apply i).continuousAt
    have hproj_at : ContinuousAt proj G₀ :=
      continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ hproj_cont i j
    let approx : (Fin m → Σ k : ℕ, Fin k → A) → (Σ N : ℕ, Fin N → A) := fun G ↦
      ⟨N₀, fun r ↦ ((List.ofFn fun i : Fin m ↦ List.ofFn (proj G i)).flatten).get
        (r.cast (length_flatten_ofFn k₀ (proj G)).symm)⟩
    have happrox_cont : ContinuousAt approx G₀ := by
      have hinner : Continuous (fun F : (∀ i : Fin m, Fin (k₀ i) → A) ↦
          (⟨N₀, fun r ↦ ((List.ofFn fun i : Fin m ↦ List.ofFn (F i)).flatten).get
            (r.cast (length_flatten_ofFn k₀ F).symm)⟩ : Σ N : ℕ, Fin N → A)) :=
        continuous_sigmaMk.comp (continuous_pi fun r ↦ continuous_flattenFixed_get k₀ r)
      exact hinner.continuousAt.comp hproj_at
    refine happrox_cont.congr ?_
    filter_upwards [hU_open.mem_nhds hG₀_mem] with G hG
    have hF_eq : (List.ofFn fun i : Fin m ↦ List.ofFn (proj G i)) =
        List.ofFn fun i : Fin m ↦ List.ofFn (G i).2 := by
      congr 1
      ext i : 1
      have hi : (G i).1 = k₀ i := Set.mem_iInter.mp hG i
      have hproj_i : proj G i = fun j : Fin (k₀ i) ↦ (G i).2 (j.cast hi.symm) := by
        ext j
        exact dite_eq_left hi
      rw [hproj_i]
      exact ofFn_fin_cast_eq hi (G i).2
    change approx G = toSigmaList ((List.ofFn fun i : Fin m ↦ List.ofFn (G i).2).flatten)
    dsimp only [approx, toSigmaList]
    rw [← hF_eq]
    exact sigmaList_cast_eq ((List.ofFn fun i : Fin m ↦ List.ofFn (proj G i)).flatten)
      (length_flatten_ofFn k₀ (proj G))
  have hcomp : (fun b : A ↦ toSigmaList ((u b).flatMap v)) =
      flattenSigma ∘ lift ∘ (fun b : A ↦ toSigmaList (u b)) := by
    ext b : 1
    dsimp only [Function.comp_apply, flattenSigma, lift, toSigmaList]
    have hlist : (u b).flatMap v =
        (List.ofFn fun i : Fin (u b).length ↦ List.ofFn (v ((u b).get i)).get).flatten := by
      rw [List.flatMap_def]
      congr 1
      conv_lhs => rw [← List.ofFn_get (u b)]
      rw [List.map_ofFn]
      congr 1
      ext i : 1
      exact (List.ofFn_get (v ((u b).get i))).symm
    rw [hlist]
  rw [hcomp]
  exact hFlat.comp (hLift.comp hu)

/-- The `n`-th iterate `ϱ.iter n` of a continuous substitution as a `CompactSubstitution A`. -/
def iter (ϱ : CompactSubstitution A) (n : ℕ) : CompactSubstitution A where
  word := ϱ.wordIter n
  word_ne_nil := ϱ.wordIter_ne_nil n
  continuous_toSigma := by
    induction n with
    | zero =>
      have h : (fun b : A ↦ (⟨(ϱ.wordIter 0 b).length, (ϱ.wordIter 0 b).get⟩ :
          Σ m : ℕ, Fin m → A)) = fun b ↦ ⟨1, fun _ ↦ b⟩ := by
        funext b
        refine Sigma.ext rfl ?_
        refine heq_of_eqRec_eq rfl ?_
        ext i
        fin_cases i
        rfl
      rw [h]
      exact continuous_sigmaMk.comp (continuous_pi fun _ ↦ continuous_id)
    | succ n ih =>
      have hsucc : (fun b : A ↦ (⟨(ϱ.wordIter (n + 1) b).length, (ϱ.wordIter (n + 1) b).get⟩ :
          Σ m : ℕ, Fin m → A)) =
          fun b : A ↦ toSigmaList ((ϱ.wordIter n b).flatMap ϱ.word) := by
        funext b
        rfl
      rw [hsucc]
      exact continuous_toSigma_flatMap (u := ϱ.wordIter n) (v := ϱ.word) ih ϱ.continuous_toSigma

@[simp, grind =]
theorem iter_word (ϱ : CompactSubstitution A) (n : ℕ) (b : A) :
    (ϱ.iter n).word b = ϱ.wordIter n b := by rfl

@[simp]
theorem iter_one (ϱ : CompactSubstitution A) : ϱ.iter 1 = ϱ := by
  ext b
  simp

end Iteration

section ConstantLengthAndPrimitivity

variable {A : Type*} [TopologicalSpace A]

/-- A substitution has constant length if all substituted words have the same length `c`. -/
def IsConstantLength (ϱ : CompactSubstitution A) : Prop :=
  ∃ c : ℕ, ∀ b : A, (ϱ.word b).length = c

theorem isConstantLength_def (ϱ : CompactSubstitution A) :
    ϱ.IsConstantLength = ∃ c : ℕ, ∀ b : A, (ϱ.word b).length = c := by rfl

/-- Equivalence unfolding of `CompactSubstitution.IsConstantLength`. -/
theorem isConstantLength_iff (ϱ : CompactSubstitution A) :
    ϱ.IsConstantLength ↔ ∃ c : ℕ, ∀ b : A, (ϱ.word b).length = c := by rfl

/-- A continuous substitution `ϱ` is primitive if for every nonempty open set `U ⊆ A`, there is
`n : ℕ` such that `ϱ.wordIter n b` contains an element of `U` for every `b : A`. -/
def IsPrimitive (ϱ : CompactSubstitution A) : Prop :=
  ∀ U : Set A, IsOpen U → U.Nonempty → ∃ n : ℕ, ∀ b : A, ∃ c ∈ ϱ.wordIter n b, c ∈ U

theorem isPrimitive_def (ϱ : CompactSubstitution A) :
    ϱ.IsPrimitive =
      ∀ U : Set A, IsOpen U → U.Nonempty → ∃ n : ℕ, ∀ b : A, ∃ c ∈ ϱ.wordIter n b, c ∈ U := by rfl

/-- Equivalence unfolding of `CompactSubstitution.IsPrimitive`. -/
theorem isPrimitive_iff (ϱ : CompactSubstitution A) :
    ϱ.IsPrimitive ↔
      ∀ U : Set A, IsOpen U → U.Nonempty → ∃ n : ℕ, ∀ b : A, ∃ c ∈ ϱ.wordIter n b, c ∈ U := by rfl

/-- If every `ϱ.wordIter n₀ b` intersects `U`, then every `ϱ.wordIter n b` with `n ≥ n₀` also
intersects `U`. -/
theorem IsPrimitive.forall_ge {ϱ : CompactSubstitution A} {U : Set A} {n₀ : ℕ}
    (hn₀ : ∀ b : A, ∃ c ∈ ϱ.wordIter n₀ b, c ∈ U) {n : ℕ} (hn : n₀ ≤ n) :
    ∀ b : A, ∃ c ∈ ϱ.wordIter n b, c ∈ U := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => simpa using hn₀
  | succ k ih =>
    intro b
    rw [← add_assoc, wordIter_succ']
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (ϱ.word_ne_nil b)
    obtain ⟨c, hc_mem, hcU⟩ := ih d
    exact ⟨c, List.mem_flatMap.mpr ⟨d, hd, hc_mem⟩, hcU⟩

/-- For any nonempty open set `U`, a primitive substitution has a witness `n ≥ 1`. -/
theorem IsPrimitive.exists_pos {ϱ : CompactSubstitution A} (hϱ : ϱ.IsPrimitive) {U : Set A}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ n ≥ 1, ∀ b : A, ∃ c ∈ ϱ.wordIter n b, c ∈ U := by
  obtain ⟨n₀, hn₀⟩ := hϱ U hU hne
  exact ⟨max n₀ 1, le_max_right _ _, IsPrimitive.forall_ge hn₀ (le_max_left _ _)⟩

/-- A primitive substitution on a nontrivial Hausdorff alphabet must send at least one letter to a
word of length at least `2`. -/
theorem IsPrimitive.exists_two_le_word_length [T2Space A] [Nontrivial A]
    {ϱ : CompactSubstitution A} (hϱ : ϱ.IsPrimitive) :
    ∃ b : A, 2 ≤ (ϱ.word b).length := by
  by_contra! hle
  have hlen1 : ∀ b : A, (ϱ.word b).length = 1 := fun b ↦
    le_antisymm (Nat.lt_succ_iff.mp (hle b)) (ϱ.word_length_pos b)
  have hiter1 : ∀ n : ℕ, ∀ b : A, (ϱ.wordIter n b).length = 1 := by
    intro n
    induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b
      rw [wordIter_succ, List.length_flatMap]
      have hmap : ((ϱ.wordIter n b).map fun c ↦ (ϱ.word c).length) =
          List.replicate (ϱ.wordIter n b).length 1 := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp [hlen1]
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_one, ih b]
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, hyU₂, hdisj⟩ := t2_separation hxy
  obtain ⟨n₁, hn₁⟩ := hϱ U₁ hU₁ ⟨x, hxU₁⟩
  obtain ⟨n₂, hn₂⟩ := hϱ U₂ hU₂ ⟨y, hyU₂⟩
  have hin₁ : ∀ a : A, ∀ c ∈ ϱ.wordIter n₁ a, c ∈ U₁ := by
    intro a c hc
    obtain ⟨c', hc', hc'U₁⟩ := hn₁ a
    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp (hiter1 n₁ a)
    rw [he] at hc hc'
    simp only [List.mem_singleton] at hc hc'
    rwa [hc, ← hc']
  have hin₂ : ∀ a : A, ∀ c ∈ ϱ.wordIter n₂ a, c ∈ U₂ := by
    intro a c hc
    obtain ⟨c', hc', hc'U₂⟩ := hn₂ a
    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp (hiter1 n₂ a)
    rw [he] at hc hc'
    simp only [List.mem_singleton] at hc hc'
    rwa [hc, ← hc']
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (ϱ.wordIter_ne_nil (n₁ + n₂) x)
  have hz₁ : z ∈ U₁ := by
    have hz' := hz
    rw [add_comm, wordIter_add, List.mem_flatMap] at hz'
    obtain ⟨d, _, hzd⟩ := hz'
    exact hin₁ d z hzd
  have hz₂ : z ∈ U₂ := by
    have hz' := hz
    rw [wordIter_add, List.mem_flatMap] at hz'
    obtain ⟨d, _, hzd⟩ := hz'
    exact hin₂ d z hzd
  exact Set.disjoint_left.mp hdisj hz₁ hz₂

/-- For a primitive substitution having some word of length at least `2`,
some positive iterate maps every letter to a word of length at least `2`. -/
theorem IsPrimitive.exists_iter_two_le_length {ϱ : CompactSubstitution A}
    (hϱ : ϱ.IsPrimitive) (h₂ : ∃ b₀ : A, 2 ≤ (ϱ.word b₀).length) :
    ∃ m ≥ 1, ∀ b : A, 2 ≤ (ϱ.wordIter m b).length := by
  let V : Set A := {b : A | 2 ≤ (ϱ.word b).length}
  have hV_open : IsOpen V := by
    rw [isOpen_iff_forall_mem_open]
    intro b hb
    refine ⟨{c : A | (ϱ.word c).length = (ϱ.word b).length}, fun c hc ↦ ?_,
      ϱ.isOpen_word_length_eq b, rfl⟩
    change 2 ≤ (ϱ.word c).length
    have hb2 : 2 ≤ (ϱ.word b).length := hb
    have hcb : (ϱ.word c).length = (ϱ.word b).length := hc
    omega
  obtain ⟨n, hn⟩ := hϱ V hV_open h₂
  refine ⟨n + 1, Nat.succ_pos n, fun b ↦ ?_⟩
  obtain ⟨c, hc_mem, hcV⟩ := hn b
  rw [wordIter_succ, List.length_flatMap]
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hc_mem
  rw [hsplit, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  have hc2 : 2 ≤ (ϱ.word c).length := hcV
  omega

end ConstantLengthAndPrimitivity

end CompactSubstitution

section Examples

/-- The Fibonacci substitution on `Bool`: `false ↦ [false, true]`, `true ↦ [false]`. -/
def fibonacciSubst : CompactSubstitution Bool :=
  CompactSubstitution.ofDiscrete (fun b ↦ if b then [false] else [false, true])
    (fun b ↦ by cases b <;> simp)

@[simp]
theorem fibonacciSubst_word_false : fibonacciSubst.word false = [false, true] := by rfl

@[simp]
theorem fibonacciSubst_word_true : fibonacciSubst.word true = [false] := by rfl

/-- The Fibonacci substitution is primitive. -/
theorem fibonacciSubst_isPrimitive : fibonacciSubst.IsPrimitive := by
  rw [CompactSubstitution.isPrimitive_iff]
  intro U _ ⟨x, hx⟩
  refine ⟨2, fun b ↦ ?_⟩
  cases b <;> cases x
  · exact ⟨false, by simp [CompactSubstitution.wordIter_succ], hx⟩
  · exact ⟨true, by simp [CompactSubstitution.wordIter_succ], hx⟩
  · exact ⟨false, by simp [CompactSubstitution.wordIter_succ], hx⟩
  · exact ⟨true, by simp [CompactSubstitution.wordIter_succ], hx⟩

/-- The Fibonacci substitution does not have constant length. -/
theorem not_fibonacciSubst_isConstantLength : ¬ fibonacciSubst.IsConstantLength := by
  rintro ⟨c, hc⟩
  have hf := hc false
  have ht := hc true
  simp at hf ht
  omega

/-- The identity substitution on the one-point space `Unit`: `() ↦ [()]`. -/
def unitIdSubst : CompactSubstitution Unit :=
  CompactSubstitution.ofDiscrete (fun _ ↦ [()]) (fun _ ↦ by simp)

@[simp]
theorem unitIdSubst_word (u : Unit) : unitIdSubst.word u = [()] := by rfl

/-- The identity substitution on `Unit` is primitive. -/
theorem unitIdSubst_isPrimitive : unitIdSubst.IsPrimitive := by
  rw [CompactSubstitution.isPrimitive_iff]
  intro U _ ⟨x, hx⟩
  refine ⟨0, fun b ↦ ⟨b, by simp, ?_⟩⟩
  cases b
  cases x
  exact hx

/-- The identity substitution on `Unit` has constant length `1`. -/
theorem unitIdSubst_isConstantLength : unitIdSubst.IsConstantLength :=
  ⟨1, fun b ↦ by simp⟩

end Examples

end Dynamics
