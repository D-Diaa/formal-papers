module

public import PaperLib.GroupTheory.Semigroup.PlanarMap
public import Mathlib.GroupTheory.FreeGroup.Reduce

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Fin

/-!
# Planar `R`-Diagram Construction and Free-Reduction Surgery

This module constructs planar `R`-diagrams for elements of the normal closure of the group
relators `SemigroupPresentation.groupRels R`, together with combinatorial map surgery operations
used in Remmers' (1980) geometric proof of Adian's Embedding Theorem.

## Main declarations

- `PresentedSemigroup.PlanarMap.IsRelDiagram`: connected genus-0 combinatorial map with a marked
  outer dart whose inner faces are all `R`-relator faces.
- `PresentedSemigroup.PlanarMap.mirrorMap`: mirror dual of a combinatorial map reversing face
  orientation and dart directions.
- `PresentedSemigroup.PlanarMap.deleteSpur`: deletion of a non-isolated spur edge preserving
  planarity and inducing `firstReturn` on the face permutation.
- `PresentedSemigroup.PlanarMap.foldMidMap`: edge re-pairing along two consecutive inverse darts
  on a face, keeping `φ` and global genus-0 equality intact.
- `PresentedSemigroup.PlanarMap.deleteEdge`: deletion of a non-spur edge handling face merging
  and bridge splitting.
- `PresentedSemigroup.PlanarMap.fold_drop2_step`: planar folding step that drops two adjacent
  inverse letters from a face of length at least 3 while strictly reducing the dart count.
- `PresentedSemigroup.PlanarMap.exists_relDiagram_of_mem_normalClosure`: realizes every nonempty
  freely-reduced word in `Subgroup.normalClosure (SemigroupPresentation.groupRels R)` as the
  exact outer `faceWord` of a planar `R`-diagram.
-/

@[expose] public section

universe u

namespace PresentedSemigroup.PlanarMap

/-! ### 1. Word, Cycle, and Face-Word Helpers -/

section Helpers

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}

private lemma invRev_posWord (w : FreeSemigroup X) : FreeGroup.invRev (posWord w) = negWord w := by
  change ((w.toList.map fun x ↦ (x, true)).map fun p ↦ (p.1, !p.2)).reverse = _
  rw [List.map_map]; rfl

private lemma invRev_negWord (w : FreeSemigroup X) : FreeGroup.invRev (negWord w) = posWord w := by
  rw [← invRev_posWord w, FreeGroup.invRev_invRev]

private lemma pow_conj {D₁ D₂ : Type} (f : Equiv.Perm D₁) (g : Equiv.Perm D₂) (ψ : D₁ → D₂)
    (h : ∀ x, ψ (f x) = g (ψ x)) (k : ℕ) (x : D₁) : ψ ((f ^ k) x) = (g ^ k) (ψ x) := by
  induction k with
  | zero => rfl
  | succ k' ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih, pow_succ', Equiv.Perm.mul_apply]

/-- The length of `posWord w` equals `w.length`. -/
@[simp]
lemma posWord_length (w : FreeSemigroup X) : (posWord w).length = w.length := by
  change (w.toList.map fun x ↦ (x, true)).length = w.length
  rw [List.length_map, FreeSemigroup.length_toList]

/-- The length of `negWord w` equals `w.length`. -/
@[simp]
lemma negWord_length (w : FreeSemigroup X) : (negWord w).length = w.length := by
  change ((w.toList.map fun x ↦ (x, false)).reverse).length = w.length
  rw [List.length_reverse, List.length_map, FreeSemigroup.length_toList]

/-- Indexing into `posWord w` yields the corresponding positive letter `(w.toList[i], true)`. -/
lemma posWord_getElem (w : FreeSemigroup X) (i : ℕ) (hi : i < (posWord w).length) :
    (posWord w)[i] =
      (w.toList[i]'(by rwa [posWord_length, ← FreeSemigroup.length_toList] at hi), true) :=
  List.getElem_map (f := fun x ↦ (x, true)) (l := w.toList) (i := i) (h := hi)

/-- Indexing into `negWord w` yields the reversed negative letter. -/
lemma negWord_getElem (w : FreeSemigroup X) (i : ℕ) (hi : i < (negWord w).length) :
    (negWord w)[i] = (w.toList[w.length - 1 - i]'(by
        rw [negWord_length] at hi; rw [FreeSemigroup.length_toList]; omega), false) := by
  refine (List.getElem_reverse (l := w.toList.map fun x ↦ (x, false)) (i := i) (h := hi)).trans ?_
  rw [List.getElem_map]; congr 1; simp only [List.length_map, FreeSemigroup.length_toList]

/-- Every positive word `posWord w` is freely reduced. -/
lemma isReduced_posWord [DecidableEq X] (w : FreeSemigroup X) :
    FreeGroup.reduce (posWord w) = posWord w := by
  rw [← FreeGroup.isReduced_iff_reduce_eq, FreeGroup.IsReduced]
  change (w.toList.map fun x ↦ (x, true)).IsChain _
  rw [List.isChain_iff_getElem]; intro i hi; simp only [List.getElem_map, implies_true]

/-- Concatenating `posWord u` and `negWord v` is freely reduced whenever `u` and `v` have distinct
last letters. -/
lemma isReduced_posWord_append_negWord [DecidableEq X] {u v : FreeSemigroup X}
    (hlast : u.lastLetter ≠ v.lastLetter) :
    FreeGroup.reduce (posWord u ++ negWord v) = posWord u ++ negWord v := by
  rw [← FreeGroup.isReduced_iff_reduce_eq, FreeGroup.IsReduced, List.isChain_iff_getElem]
  intro i hi
  by_cases h1 : i + 1 < (posWord u).length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1,
      posWord_getElem, posWord_getElem]; simp
  · by_cases h2 : i < (posWord u).length
    · rw [List.getElem_append_left h2, List.getElem_append_right (by omega),
        posWord_getElem, negWord_getElem]
      intro hxeq; exfalso; apply hlast
      rw [FreeSemigroup.lastLetter_eq_toList_getLast, FreeSemigroup.lastLetter_eq_toList_getLast,
        List.getLast_eq_getElem, List.getLast_eq_getElem]
      have hl1 : u.toList.length - 1 = i := by
        rw [FreeSemigroup.length_toList]; rw [posWord_length] at h1 h2; omega
      have hl2 : v.toList.length - 1 = v.length - 1 - (i + 1 - (posWord u).length) := by
        rw [FreeSemigroup.length_toList]; rw [posWord_length] at h1 h2 ⊢; omega
      simpa only [hl1, hl2] using hxeq
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        negWord_getElem, negWord_getElem]; simp

/-- A word in `FreeSemigroup X` is either a single generator or splits off its last generator. -/
lemma split_last_word (w : FreeSemigroup X) :
    (∃ x : X, w = FreeSemigroup.of x) ∨
      ∃ (w' : FreeSemigroup X) (x : X), w = w' * FreeSemigroup.of x ∧ w'.length + 1 = w.length := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => exact Or.inl ⟨x, rfl⟩
  | ih2 x w' _ ih =>
    rcases ih with ⟨y, rfl⟩ | ⟨w'', y, rfl, hlen⟩
    · exact Or.inr ⟨FreeSemigroup.of x, y, rfl, rfl⟩
    · refine Or.inr ⟨FreeSemigroup.of x * w'', y, by rw [mul_assoc], ?_⟩
      simp only [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hlen ⊢; omega

/-- Every word in `FreeSemigroup X` has positive length. -/
lemma freeSemigroup_length_pos (w : FreeSemigroup X) : 0 < w.length := by
  cases w; exact Nat.succ_pos _

/-- Construct a `FreeSemigroup X` element from a nonempty list of generators. -/
def freeSemigroupOfList : (l : List X) → l ≠ [] → FreeSemigroup X
  | x :: xs, _ => FreeSemigroup.mk x xs
  | [], h => False.elim (h rfl)

/-- Converting `freeSemigroupOfList l hl` back to a list recovers `l`. -/
@[simp]
lemma toList_freeSemigroupOfList (l : List X) (hl : l ≠ []) :
    (freeSemigroupOfList l hl).toList = l := by
  cases l with | nil => exact False.elim (hl rfl) | cons _ _ => rfl

private lemma pow_conj_orbit {D₁ D₂ : Type} (f : Equiv.Perm D₁) (g : Equiv.Perm D₂) (ψ : D₁ → D₂)
    (d : D₁) (h : ∀ e, f.SameCycle d e → ψ (f e) = g (ψ e)) (k : ℕ) :
    ψ ((f ^ k) d) = (g ^ k) (ψ d) := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, h _ ⟨(k' : ℕ), by simp⟩, ih, pow_succ',
      Equiv.Perm.mul_apply]

/-- Elements in the same `τ`-cycle have equal cycle length. -/
lemma cycleLen_eq_of_sameCycle {D : Type} [Finite D] (τ : Equiv.Perm D) {d e : D}
    (h : τ.SameCycle d e) : cycleLen τ d = cycleLen τ e := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  have hcomm : ∀ n : ℕ, (τ ^ n) ((τ ^ k) d) = (τ ^ k) ((τ ^ n) d) := fun n ↦ by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
  apply le_antisymm <;> (by_contra hlt; push Not at hlt)
  · exact pow_ne_of_lt_cycleLen τ d (cycleLen_pos _ _) (by omega)
      ((τ ^ k).injective (by rw [← hcomm, pow_cycleLen]))
  · exact pow_ne_of_lt_cycleLen τ ((τ ^ k) d) (cycleLen_pos _ _) (by omega)
      (by rw [hcomm, pow_cycleLen])

/-- The cycle length of `d` under `τ⁻¹` equals its cycle length under `τ`. -/
@[simp]
lemma cycleLen_inv {D : Type} [Finite D] (τ : Equiv.Perm D) (d : D) :
    cycleLen τ⁻¹ d = cycleLen τ d := by
  have heq : ∀ k : ℕ, (τ ^ k) d = d ↔ ((τ⁻¹) ^ k) d = d := fun k ↦
    ⟨fun h ↦ (τ ^ k).injective (by
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply, h]),
     fun h ↦ ((τ⁻¹) ^ k).injective (by
      rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply, ← inv_pow, h])⟩
  apply le_antisymm <;> (by_contra hlt; push Not at hlt)
  · exact pow_ne_of_lt_cycleLen τ⁻¹ d (cycleLen_pos τ d) (by omega) ((heq _).mp (pow_cycleLen τ d))
  · exact pow_ne_of_lt_cycleLen τ d (cycleLen_pos τ⁻¹ d) (by omega)
      ((heq _).mpr (pow_cycleLen τ⁻¹ d))

/-- Stepping `k ≤ cycleLen τ d` times backwards along `τ` equals stepping `cycleLen τ d - k`
times forwards. -/
lemma pow_inv_eq_pow_sub {D : Type} [Finite D] (τ : Equiv.Perm D) (d : D)
    {k : ℕ} (hk : k ≤ cycleLen τ d) : ((τ⁻¹) ^ k) d = (τ ^ (cycleLen τ d - k)) d :=
  (τ ^ k).injective (by
    rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply,
      ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hk, pow_cycleLen])

/-- Inverting a permutation preserves its cycle count. -/
@[simp]
lemma numCycles_inv {D : Type} [Fintype D] (τ : Equiv.Perm D) :
    numCycles τ⁻¹ = numCycles τ := by
  classical
  exact Fintype.card_congr (Quotient.congr (Equiv.refl D) fun _ _ ↦ Equiv.Perm.sameCycle_inv)

private lemma numCycles_eq_card_of_map {D A : Type} [Fintype D] [Fintype A]
    (τ : Equiv.Perm D) (f : D → A) (hiff : ∀ x y, τ.SameCycle x y ↔ f x = f y)
    (hsurj : Function.Surjective f) : numCycles τ = Fintype.card A := by
  classical
  refine Fintype.card_congr (Equiv.ofBijective
    (Quotient.lift f fun _ _ h ↦ (hiff _ _).mp h) ⟨fun c₁ c₂ h ↦ ?_, fun a ↦ ?_⟩)
  · induction c₁ using Quotient.ind with | _ x =>
    induction c₂ using Quotient.ind with | _ y => exact Quotient.sound ((hiff x y).mpr h)
  · obtain ⟨x, rfl⟩ := hsurj a; exact ⟨Quotient.mk _ x, rfl⟩

/-- Elements in the same `σ`-cycle belong to the same connected component of `(α, σ)`. -/
lemma mapRel_of_sameCycle {D : Type} [Finite D] {α σ : Equiv.Perm D} {x y : D}
    (h : σ.SameCycle x y) : MapRel α σ x y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq; clear h
  induction k with
  | zero => exact .refl _
  | succ k' ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans _ _ _ (.rel _ _ (Or.inr rfl))

/-- When `numComponents α σ = 1`, any two darts are connected by `MapRel α σ`. -/
lemma mapRel_all_of_numComponents_eq_one {D : Type} [Fintype D] {α σ : Equiv.Perm D}
    (hc : numComponents α σ = 1) (x y : D) : MapRel α σ x y := by
  classical
  have := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hc)
  exact Quotient.exact (Subsingleton.elim (Quotient.mk (mapSetoid α σ) x) (Quotient.mk _ y))

/-- If every dart reaches `d₀` under `MapRel α σ`, then `numComponents α σ = 1`. -/
lemma numComponents_eq_one_of_reach {D : Type} [Fintype D] {α σ : Equiv.Perm D} (d₀ : D)
    (h : ∀ x : D, MapRel α σ x d₀) : numComponents α σ = 1 := by
  classical
  have : Unique (Quotient (mapSetoid α σ)) :=
    ⟨⟨Quotient.mk _ d₀⟩, fun c ↦ by
      induction c using Quotient.ind with | _ x => exact Quotient.sound (h x)⟩
  exact Fintype.card_unique

/-- If every dart reaches either `d₁` or `d₂` under `MapRel α σ`, then `numComponents α σ ≤ 2`. -/
lemma numComponents_le_two_of_reach {D : Type} [Fintype D] {α σ : Equiv.Perm D}
    (d₁ d₂ : D) (h : ∀ x : D, MapRel α σ x d₁ ∨ MapRel α σ x d₂) : numComponents α σ ≤ 2 := by
  classical
  refine (Fintype.card_le_of_surjective
    (fun c : Bool ↦ if c then Quotient.mk (mapSetoid α σ) d₁ else Quotient.mk _ d₂) fun q ↦ by
      induction q using Quotient.ind with | _ x =>
      exact (h x).elim (fun h1 ↦ ⟨true, Quotient.sound h1.symm⟩)
        (fun h2 ↦ ⟨false, Quotient.sound h2.symm⟩)).trans (by decide)

/-- Elements in the same face cycle `M.φ` lie in the same connected component of `M`. -/
lemma mapRel_of_φ_sameCycle {M : CMap X} {x y : M.D} (h : M.φ.SameCycle x y) :
    MapRel M.α M.σ x y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq; clear h
  induction k with
  | zero => exact .refl _
  | succ k' ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (ih.trans _ _ _ (.rel _ _ (Or.inl rfl))).trans _ _ _ (.rel _ _ (Or.inr rfl))

private lemma sumCongr_zpow {D₁ D₂ : Type} (f : Equiv.Perm D₁) (g : Equiv.Perm D₂) (k : ℤ)
    (x : D₁ ⊕ D₂) : ((Equiv.Perm.sumCongr f g) ^ k) x = Sum.map (f ^ k) (g ^ k) x := by
  let ψ : Equiv.Perm D₁ × Equiv.Perm D₂ →* Equiv.Perm (D₁ ⊕ D₂) :=
    ⟨⟨fun p ↦ Equiv.Perm.sumCongr p.1 p.2, by ext z; cases z <;> rfl⟩,
      fun _ _ ↦ by ext z; cases z <;> rfl⟩
  change (ψ (f, g) ^ k) x = _; rw [← map_zpow ψ]; cases x <;> rfl

private lemma numCycles_sumCongr {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (f : Equiv.Perm D₁) (g : Equiv.Perm D₂) :
    numCycles (Equiv.Perm.sumCongr f g) = numCycles f + numCycles g := by
  classical
  refine (numCycles_eq_card_of_map (Equiv.Perm.sumCongr f g)
    (Sum.elim (fun a ↦ Sum.inl (Quotient.mk (Equiv.Perm.SameCycle.setoid f) a))
      (fun b ↦ Sum.inr (Quotient.mk (Equiv.Perm.SameCycle.setoid g) b)))
    (fun x y ↦ ?_) (fun q ↦ ?_)).trans Fintype.card_sum
  · cases x <;> cases y <;> constructor <;> intro h
    · obtain ⟨k, hk⟩ := h; rw [sumCongr_zpow] at hk
      exact congrArg Sum.inl (Quotient.sound ⟨k, Sum.inl.inj hk⟩)
    · obtain ⟨k, hk⟩ := Quotient.exact (Sum.inl.inj h); exact ⟨k, by rw [sumCongr_zpow]; simp [hk]⟩
    · obtain ⟨k, hk⟩ := h; rw [sumCongr_zpow] at hk; exact nomatch hk
    · exact nomatch h
    · obtain ⟨k, hk⟩ := h; rw [sumCongr_zpow] at hk; exact nomatch hk
    · exact nomatch h
    · obtain ⟨k, hk⟩ := h; rw [sumCongr_zpow] at hk
      exact congrArg Sum.inr (Quotient.sound ⟨k, Sum.inr.inj hk⟩)
    · obtain ⟨k, hk⟩ := Quotient.exact (Sum.inr.inj h); exact ⟨k, by rw [sumCongr_zpow]; simp [hk]⟩
  · rcases q with c | c <;> induction c using Quotient.ind with
    | _ x => first | exact ⟨Sum.inl x, rfl⟩ | exact ⟨Sum.inr x, rfl⟩

/-- Definitional unfolding of `faceWord M d`. -/
lemma faceWord_def (M : CMap X) (d : M.D) :
    faceWord M d = (cycleList M.φ d).map fun e ↦ (M.lbl e, M.dir e) :=
  rfl

/-- The length of `faceWord M d` equals `cycleLen M.φ d`. -/
@[simp]
lemma faceWord_length (M : CMap X) (d : M.D) : (faceWord M d).length = cycleLen M.φ d := by
  change ((List.ofFn fun i : Fin (cycleLen M.φ d) ↦ (M.φ ^ i.1) d).map _).length = _
  rw [List.length_map, List.length_ofFn]

/-- The `i`-th entry of `faceWord M d` is the label and direction of `(M.φ ^ i) d`. -/
lemma faceWord_getElem (M : CMap X) (d : M.D) (i : ℕ) (hi : i < (faceWord M d).length) :
    (faceWord M d)[i] = (M.lbl ((M.φ ^ i) d), M.dir ((M.φ ^ i) d)) :=
  (List.getElem_map (f := fun e ↦ (M.lbl e, M.dir e))
    (l := List.ofFn fun j : Fin (cycleLen M.φ d) ↦ (M.φ ^ j.1) d) (i := i) (h := hi)).trans
    (by rw [List.getElem_ofFn])

/-- Rotating the starting dart of `faceWord M d` by `k` steps rotates the word by `k`. -/
lemma faceWord_rotate (M : CMap X) (d : M.D) (k : ℕ) :
    faceWord M ((M.φ ^ k) d) = (faceWord M d).rotate k := by
  have hlen : cycleLen M.φ ((M.φ ^ k) d) = cycleLen M.φ d :=
    (cycleLen_eq_of_sameCycle M.φ ⟨(k : ℕ), by simp⟩).symm
  refine List.ext_getElem (by rw [faceWord_length, hlen, List.length_rotate, faceWord_length])
    fun i hi1 _ ↦ ?_
  rw [faceWord_length, hlen] at hi1
  rw [faceWord_getElem, List.getElem_rotate, faceWord_getElem, faceWord_length, pow_mod_cycleLen,
    ← Equiv.Perm.mul_apply, ← pow_add]

/-- An injective map preserving `φ`, `lbl`, and `dir` along the `φ`-orbit of `d` preserves
`faceWord`. -/
lemma faceWord_eq_of_orbit_map {M₁ M₂ : CMap X} (f : M₁.D → M₂.D)
    (hf_inj : Function.Injective f) (d : M₁.D)
    (hφ : ∀ e, M₁.φ.SameCycle d e → f (M₁.φ e) = M₂.φ (f e))
    (hlbl : ∀ e, M₁.φ.SameCycle d e → M₂.lbl (f e) = M₁.lbl e)
    (hdir : ∀ e, M₁.φ.SameCycle d e → M₂.dir (f e) = M₁.dir e) :
    faceWord M₂ (f d) = faceWord M₁ d := by
  have hpow := pow_conj_orbit M₁.φ M₂.φ f d hφ
  have hlen : cycleLen M₂.φ (f d) = cycleLen M₁.φ d := by
    apply le_antisymm <;> (by_contra hlt; push Not at hlt)
    · exact pow_ne_of_lt_cycleLen M₂.φ (f d) (cycleLen_pos _ _) (by omega)
        (by rw [← hpow, pow_cycleLen])
    · exact pow_ne_of_lt_cycleLen M₁.φ d (cycleLen_pos _ _) (by omega)
        (hf_inj (by rw [hpow, pow_cycleLen]))
  refine List.ext_getElem (by rw [faceWord_length, faceWord_length, hlen]) fun i _ _ ↦ ?_
  rw [faceWord_getElem, faceWord_getElem, ← hpow, hlbl _ ⟨(i : ℕ), by simp⟩,
    hdir _ ⟨(i : ℕ), by simp⟩]

/-- An injective map preserving `φ`, `lbl`, and `dir` along a `φ`-orbit preserves `IsRelFace`. -/
lemma isRelFace_of_orbit_map {M₁ M₂ : CMap X} (f : M₁.D → M₂.D)
    (hf_inj : Function.Injective f) {d : M₁.D} (hrel : IsRelFace R M₁ d)
    (hφ : ∀ e, M₁.φ.SameCycle d e → f (M₁.φ e) = M₂.φ (f e))
    (hlbl : ∀ e, M₁.φ.SameCycle d e → M₂.lbl (f e) = M₁.lbl e)
    (hdir : ∀ e, M₁.φ.SameCycle d e → M₂.dir (f e) = M₁.dir e) :
    IsRelFace R M₂ (f d) := by
  obtain ⟨s, hds, p, q, hpq, hfw⟩ := hrel
  have hpow := pow_conj_orbit M₁.φ M₂.φ f d hφ
  obtain ⟨k, rfl⟩ := hds.exists_nat_pow_eq
  refine ⟨f ((M₁.φ ^ k) d), ⟨(k : ℕ), by simp [hpow]⟩, p, q, hpq, ?_⟩
  rw [faceWord_eq_of_orbit_map f hf_inj _ (fun e he ↦ hφ e (hds.trans he))
    (fun e he ↦ hlbl e (hds.trans he)) (fun e he ↦ hdir e (hds.trans he)), hfw]

/-- If `f x` and `f (f x)` lie outside `P` while `f (f (f x))` lies in `P`, then `firstReturn f P`
sends `x` to `f (f (f x))`. -/
lemma firstReturn_apply_of_two_not_mem {D : Type} [Finite D] (f : Equiv.Perm D)
    {P : D → Prop} {x : {d : D // P d}} (h1 : ¬ P (f x.1)) (h2 : ¬ P (f (f x.1)))
    (h3 : P (f (f (f x.1)))) : (firstReturn f P x).1 = f (f (f x.1)) := by
  classical
  have h3' : P ((f ^ 3) x.1) := by
    simpa only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h3
  have hex : ∃ k : ℕ, 0 < k ∧ P ((f ^ k) x.1) := ⟨3, by omega, h3'⟩
  have hfind : Nat.find hex = 3 := by
    apply le_antisymm (Nat.find_min' hex ⟨by omega, h3'⟩)
    by_contra hlt; push Not at hlt; have hsp := Nat.find_spec hex
    rcases (show Nat.find hex = 1 ∨ Nat.find hex = 2 by omega) with hc | hc
    · rw [hc, pow_one] at hsp; exact h1 hsp.2
    · rw [hc, pow_two, Equiv.Perm.mul_apply] at hsp; exact h2 hsp.2
  change (f ^ Nat.find hex) x.1 = _
  rw [hfind]; simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]

end Helpers

/-! ### 2. Planar `R`-Diagram Constructors -/

section DiagramConstructors

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}

/-- A connected genus-0 combinatorial map `M` with marked outer dart `d₀` whose every inner face
(`¬ M.φ.SameCycle d₀ d`) is an `R`-relator face. -/
def IsRelDiagram (R : Set (FreeSemigroup X × FreeSemigroup X))
    (M : CMap X) (d₀ : M.D) : Prop :=
  M.IsPlanar ∧ ∀ d : M.D, ¬ M.φ.SameCycle d₀ d → IsRelFace R M d

/-- Definitional unfolding of `IsRelDiagram`. -/
lemma isRelDiagram_def (R : Set (FreeSemigroup X × FreeSemigroup X))
    (M : CMap X) (d₀ : M.D) :
    IsRelDiagram R M d₀ ↔ M.IsPlanar ∧ ∀ d : M.D, ¬ M.φ.SameCycle d₀ d → IsRelFace R M d :=
  Iff.rfl

/-- Mirror of a combinatorial map `M`: keeps `α`, replaces `σ` by `α * σ⁻¹ * α` (`φ ↦ φ⁻¹`), and
flips `dir`. -/
abbrev mirrorMap (M : CMap X) : CMap X :=
  { D := M.D, α := M.α, σ := M.α * M.σ⁻¹ * M.α, dir := fun d ↦ !M.dir d, lbl := M.lbl
    hα2 := M.hα2, hαf := M.hαf, hdir := fun d ↦ by simp [M.hdir d], hlbl := M.hlbl }

/-- The face permutation of `mirrorMap M` is `M.φ⁻¹`. -/
@[simp]
lemma mirrorMap_φ (M : CMap X) : (mirrorMap M).φ = M.φ⁻¹ := by
  change (M.α * M.σ⁻¹ * M.α) * M.α = (M.σ * M.α)⁻¹
  rw [mul_assoc, M.hα2, mul_one, mul_inv_rev, M.α_inv]

/-- Mirroring preserves planarity of a combinatorial map. -/
lemma mirrorMap_isPlanar {M : CMap X} (h : M.IsPlanar) : (mirrorMap M).IsPlanar := by
  have hcomp : numComponents (mirrorMap M).α (mirrorMap M).σ = numComponents M.α M.σ := by
    classical
    refine Fintype.card_congr (Quotient.congr (Equiv.refl M.D) fun a b ↦ ?_)
    change MapRel M.α (M.α * M.σ⁻¹ * M.α) a b ↔ MapRel M.α M.σ a b
    constructor <;> (intro hab; induction hab with
      | refl => exact .refl _ | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂ | rel u v huv => ?_)
    · rcases huv with rfl | rfl
      · exact .rel _ _ (Or.inl rfl)
      · exact ((Relation.EqvGen.rel u (M.α u) (Or.inl rfl)).trans _ _ _
          (Relation.EqvGen.symm _ _ (.rel _ _ (Or.inr (by simp))))).trans _ _ _
          (.rel _ _ (Or.inl rfl))
    · rcases huv with rfl | rfl
      · exact .rel _ _ (Or.inl rfl)
      · refine ((Relation.EqvGen.rel u (M.α u) (Or.inl rfl)).trans _ _ _
          (Relation.EqvGen.symm _ _ (.rel (M.α (M.σ u)) (M.α u)
            (Or.inr (by simp [M.α_apply_α]))))).trans _ _ _ ?_
        simpa only [M.α_apply_α] using Relation.EqvGen.rel (M.α (M.σ u)) (M.α (M.α (M.σ u)))
          (Or.inl rfl) (r := fun x y ↦ y = M.α x ∨ y = (M.α * M.σ⁻¹ * M.α) x)
  have hV : numCycles (mirrorMap M).σ = numCycles M.σ := by
    change numCycles (M.α * M.σ⁻¹ * M.α) = numCycles M.σ
    rw [show M.α * M.σ⁻¹ * M.α = M.α * M.σ⁻¹ * M.α⁻¹ by rw [M.α_inv], numCycles_conj, numCycles_inv]
  exact ⟨hcomp.trans h.1, by rw [hV, mirrorMap_φ, numCycles_inv]; exact h.2⟩

/-- Reading the face of `M.φ⁻¹ d` in `mirrorMap M` produces `FreeGroup.invRev (faceWord M d)`. -/
lemma mirrorMap_faceWord (M : CMap X) (d : M.D) :
    faceWord (mirrorMap M) (M.φ⁻¹ d) = FreeGroup.invRev (faceWord M d) := by
  have hlen : cycleLen (mirrorMap M).φ (M.φ⁻¹ d) = cycleLen M.φ d := by
    rw [mirrorMap_φ, cycleLen_inv]; exact cycleLen_eq_of_sameCycle M.φ ⟨1, by simp⟩
  refine List.ext_getElem (by
    rw [faceWord_length, hlen, FreeGroup.invRev, List.length_reverse, List.length_map,
      faceWord_length]) fun i hi1 hi2 ↦ ?_
  rw [faceWord_length, hlen] at hi1; rw [faceWord_getElem]
  refine Eq.trans ?_ (List.getElem_reverse
    (l := (faceWord M d).map fun p : X × Bool ↦ (p.1, !p.2)) (i := i) (h := hi2)).symm
  rw [List.getElem_map, faceWord_getElem]
  have hpow : ((mirrorMap M).φ ^ i) (M.φ⁻¹ d) = (M.φ ^ (cycleLen M.φ d - 1 - i)) d := by
    rw [mirrorMap_φ, show ((M.φ⁻¹) ^ i) (M.φ⁻¹ d) = ((M.φ⁻¹) ^ (i + 1)) d by
      rw [pow_succ, Equiv.Perm.mul_apply], pow_inv_eq_pow_sub M.φ d (by omega)]
    congr 2; omega
  change (M.lbl (((mirrorMap M).φ ^ i) _), !M.dir (((mirrorMap M).φ ^ i) _)) = _
  rw [hpow]; congr 2 <;> simp [faceWord_length]

/-- Mirroring a planar `R`-diagram produces a planar `R`-diagram rooted at `M.φ⁻¹ d₀`. -/
lemma mirrorMap_isRelDiagram {M : CMap X} {d₀ : M.D} (h : IsRelDiagram R M d₀) :
    IsRelDiagram R (mirrorMap M) (M.φ⁻¹ d₀) := by
  refine ⟨mirrorMap_isPlanar h.1, fun d hd ↦ ?_⟩
  rw [mirrorMap_φ, Equiv.Perm.sameCycle_inv] at hd
  obtain ⟨s, hds, p, q, hpq, hfw⟩ :=
    h.2 d fun h' ↦ hd ((show M.φ.SameCycle (M.φ⁻¹ d₀) d₀ from ⟨1, by simp⟩).trans h')
  refine ⟨M.φ⁻¹ s, by rw [mirrorMap_φ, Equiv.Perm.sameCycle_inv]; exact hds.trans ⟨-1, rfl⟩,
    q, p, symRel_symm hpq, ?_⟩
  rw [mirrorMap_faceWord, hfw, FreeGroup.invRev_append, invRev_negWord, invRev_posWord]

/-- Single-face planar `R`-diagram with outer face `posWord p ++ negWord q`. -/
private lemma exists_relFace_diagram {p q : FreeSemigroup X} (hpq : SymRel R p q) :
    ∃ (M : CMap X) (d₀ : M.D), IsRelDiagram R M d₀ ∧ faceWord M d₀ = posWord p ++ negWord q := by
  set w := posWord q ++ negWord p; set L := w.length
  have hL : 0 < L := by
    have := posWord_length q; have := freeSemigroup_length_pos q
    simp only [L, w, List.length_append]; omega
  let step : Equiv.Perm (Fin L) := finRotate L
  have hstep_val : ∀ i : Fin L, (step i).1 = (i.1 + 1) % L := by
    have hgen : ∀ (m : ℕ) (i : Fin m), (finRotate m i).1 = (i.1 + 1) % m := fun m i ↦ by
      cases m with
      | zero => exact Fin.elim0 i
      | succ n =>
        rw [coe_finRotate]; split_ifs with h
        · rw [h, Fin.val_last, Nat.mod_self]
        · exact (Nat.mod_eq_of_lt (by have : i.1 ≠ n := fun e ↦ h (Fin.ext e); omega)).symm
    exact hgen L
  let M : CMap X :=
    { D := Fin L × Bool
      α := ⟨fun x ↦ (x.1, !x.2), fun x ↦ (x.1, !x.2),
        fun ⟨_, b⟩ ↦ by cases b <;> rfl, fun ⟨_, b⟩ ↦ by cases b <;> rfl⟩
      σ := ⟨fun x ↦ if x.2 then (step⁻¹ x.1, false) else (step x.1, true),
        fun x ↦ if x.2 then (step⁻¹ x.1, false) else (step x.1, true),
        fun ⟨_, b⟩ ↦ by cases b <;> simp, fun ⟨_, b⟩ ↦ by cases b <;> simp⟩
      dir := fun x ↦ if x.2 then (w[x.1]).2 else !(w[x.1]).2, lbl := fun x ↦ (w[x.1]).1
      hα2 := by ext ⟨_, b⟩ <;> cases b <;> rfl, hαf := fun ⟨_, b⟩ h ↦ by cases b <;> simp at h
      hdir := fun ⟨_, b⟩ ↦ by cases b <;> simp, hlbl := fun _ ↦ rfl }
  let d₀ : M.D := (⟨L - 1, by omega⟩, false)
  have hstep_pow : ∀ (k : ℕ) (i : Fin L), ((step ^ k) i).1 = (i.1 + k) % L := fun k i ↦ by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt i.2]
    | succ k' ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hstep_val, ih, Nat.mod_add_mod, Nat.add_assoc]
  have hφ_pow_t : ∀ (k : ℕ) (i : Fin L), (M.φ ^ k) (i, true) = ((step ^ k) i, true) :=
    fun k i ↦ (pow_conj step M.φ (fun j ↦ (j, true)) (fun _ ↦ rfl) k i).symm
  have hφ_pow_f : ∀ (k : ℕ) (i : Fin L), (M.φ ^ k) (i, false) = (((step⁻¹) ^ k) i, false) :=
    fun k i ↦ (pow_conj step⁻¹ M.φ (fun j ↦ (j, false)) (fun _ ↦ rfl) k i).symm
  have hstep_inv : ∀ (k : ℕ) (hk : k < L),
      ((step⁻¹) ^ k) ⟨L - 1, by omega⟩ = ⟨L - 1 - k, by omega⟩ := fun k hk ↦
    (step ^ k).injective (by
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
      exact Fin.ext (by rw [hstep_pow, show L - 1 - k + k = L - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]))
  have hφ_same : ∀ a b : Fin L × Bool, M.φ.SameCycle a b ↔ a.2 = b.2 := fun ⟨i, b₁⟩ ⟨j, b₂⟩ ↦ by
    refine ⟨fun h ↦ ?_, fun hb ↦ ?_⟩
    · obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
      cases b₁ <;> [rw [hφ_pow_f] at hm; rw [hφ_pow_t] at hm] <;> exact (Prod.mk.inj hm).2
    · subst hb; cases b₁
      · refine ⟨((L - j.1 + i.1) % L : ℕ), ?_⟩; rw [zpow_natCast, hφ_pow_f]
        refine Prod.ext ((step ^ ((L - j.1 + i.1) % L)).injective ?_) rfl
        rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
        exact Fin.ext (by rw [hstep_pow, Nat.add_mod_mod,
          show j.1 + (L - j.1 + i.1) = i.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
      · refine ⟨((L - i.1 + j.1) % L : ℕ), ?_⟩; rw [zpow_natCast, hφ_pow_t]
        exact Prod.ext (Fin.ext (by rw [hstep_pow, Nat.add_mod_mod,
          show i.1 + (L - i.1 + j.1) = j.1 + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2])) rfl
  have hF : numCycles M.φ = 2 :=
    (numCycles_eq_card_of_map M.φ Prod.snd hφ_same fun b ↦ ⟨(⟨0, hL⟩, b), rfl⟩).trans rfl
  have hσ_same : ∀ a b : Fin L × Bool,
      M.σ.SameCycle a b ↔ (if a.2 then a.1 else step a.1) = (if b.2 then b.1 else step b.1) := by
    have hσ2 : M.σ * M.σ = 1 := by ext ⟨_, b⟩ <;> cases b <;> simp [M]
    intro ⟨i, b₁⟩ ⟨j, b₂⟩
    have hpair : ∀ x y : M.D, M.σ.SameCycle x y ↔ y = x ∨ y = M.σ x := fun x y ↦
      ⟨fun h ↦ by
          obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq; clear h
          induction k with
          | zero => exact Or.inl rfl
          | succ k' ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact ih.elim (fun h' ↦ Or.inr (by rw [h'])) fun h' ↦ Or.inl (by
              rw [h']; simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
                Equiv.Perm.congr_fun hσ2 x),
       fun h ↦ h.elim (· ▸ .rfl) (· ▸ ⟨1, rfl⟩)⟩
    rw [hpair]; cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, M, Equiv.coe_fn_mk, Prod.mk.injEq, and_true,
        and_false, or_false, step.injective.eq_iff, eq_comm]
    · simp only [Bool.false_eq_true, ↓reduceIte, M, Equiv.coe_fn_mk, Prod.mk.injEq,
        and_false, false_or, and_true, eq_comm]
    · simp only [↓reduceIte, Bool.false_eq_true, M, Equiv.coe_fn_mk, Prod.mk.injEq,
        and_false, false_or, and_true]
      exact ⟨fun h ↦ by rw [h]; exact (Equiv.apply_symm_apply step i).symm,
        fun h ↦ by rw [h]; exact (Equiv.symm_apply_apply step j).symm⟩
    · simp only [↓reduceIte, Bool.false_eq_true, M, Equiv.coe_fn_mk, Prod.mk.injEq, and_true,
        and_false, or_false, eq_comm]
  have hV : numCycles M.σ = L :=
    (numCycles_eq_card_of_map M.σ (fun x : Fin L × Bool ↦ if x.2 then x.1 else step x.1)
      hσ_same fun i ↦ ⟨(i, true), rfl⟩).trans (Fintype.card_fin L)
  have hC : numComponents M.α M.σ = 1 :=
    numComponents_eq_one_of_reach (⟨0, hL⟩, true) fun ⟨i, b⟩ ↦ by
      have hi : MapRel M.α M.σ (⟨0, hL⟩, true) (i, true) :=
        mapRel_of_φ_sameCycle ((hφ_same _ _).mpr rfl)
      cases b with
      | false => exact (hi.trans _ _ _ (.rel _ _ (Or.inl rfl))).symm
      | true => exact hi.symm
  have hcard : Fintype.card M.D = 2 * L := by
    change Fintype.card (Fin L × Bool) = 2 * L
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hcl_t : cycleLen M.φ (⟨0, hL⟩, true) = L := by
    apply le_antisymm <;> (by_contra hlt; push Not at hlt)
    · exact pow_ne_of_lt_cycleLen M.φ _ hL (by omega)
        (by rw [hφ_pow_t]; ext <;> simp [hstep_pow])
    · have h1 := congrArg (fun x : Fin L × Bool ↦ x.1.1) (pow_cycleLen M.φ (⟨0, hL⟩, true))
      rw [hφ_pow_t, hstep_pow, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h1
      have := cycleLen_pos M.φ (⟨0, hL⟩, true); dsimp at h1; omega
  have hcl_f : cycleLen M.φ d₀ = L := by
    apply le_antisymm <;> (by_contra hlt; push Not at hlt)
    · refine pow_ne_of_lt_cycleLen M.φ d₀ hL (by omega) (by
        rw [hφ_pow_f]; refine Prod.ext ((step ^ L).injective ?_) rfl
        rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
        exact Fin.ext (by rw [hstep_pow, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
    · have h1 := congrArg (fun x : Fin L × Bool ↦ x.1.1) (pow_cycleLen M.φ d₀)
      rw [hφ_pow_f, hstep_inv _ hlt] at h1
      have := cycleLen_pos M.φ d₀; change L - 1 - cycleLen M.φ d₀ = L - 1 at h1; omega
  refine ⟨M, d₀, ⟨⟨hC, by rw [hV, hF, hcard]⟩, fun d hd ↦ ?_⟩, ?_⟩
  · have hdt : d.2 = true := by
      cases hb : d.2 with
      | false => exact False.elim (hd ((hφ_same d₀ d).mpr hb.symm))
      | true => rfl
    refine ⟨(⟨0, hL⟩, true), (hφ_same d _).mpr hdt, q, p, symRel_symm hpq,
      List.ext_getElem (by rw [faceWord_length, hcl_t]) fun i hi1 _ ↦ ?_⟩
    rw [faceWord_length, hcl_t] at hi1; rw [faceWord_getElem, hφ_pow_t]
    have hidx : (step ^ i) ⟨0, hL⟩ = ⟨i, hi1⟩ :=
      Fin.ext (by rw [hstep_pow, Nat.zero_add, Nat.mod_eq_of_lt hi1])
    simp only [M, ↓reduceIte, hidx]; rfl
  · rw [show posWord p ++ negWord q = FreeGroup.invRev w by
      simp only [w, FreeGroup.invRev_append, invRev_negWord, invRev_posWord]]
    refine List.ext_getElem (by
      rw [faceWord_length, hcl_f, FreeGroup.invRev, List.length_reverse, List.length_map])
      fun i hi1 hi2 ↦ ?_
    rw [faceWord_length, hcl_f] at hi1; rw [faceWord_getElem, hφ_pow_f, hstep_inv i hi1]
    refine Eq.trans ?_ (List.getElem_reverse
      (l := w.map fun x : X × Bool ↦ (x.1, !x.2)) (i := i) (h := hi2)).symm
    rw [List.getElem_map]; simp only [M, Bool.false_eq_true, ↓reduceIte, List.length_map]; rfl

/-- Wedge sum of two planar `R`-diagrams, concatenating their outer face words. -/
private lemma exists_wedge_diagram {M₁ : CMap X} {d₁ : M₁.D} {M₂ : CMap X} {d₂ : M₂.D}
    (h₁ : IsRelDiagram R M₁ d₁) (h₂ : IsRelDiagram R M₂ d₂) :
    ∃ (M' : CMap X) (d' : M'.D), IsRelDiagram R M' d' ∧
      faceWord M' d' = faceWord M₁ d₁ ++ faceWord M₂ d₂ := by
  classical
  let σ₀ := Equiv.Perm.sumCongr M₁.σ M₂.σ; let φ₀ := Equiv.Perm.sumCongr M₁.φ M₂.φ
  let M' : CMap X :=
    { D := M₁.D ⊕ M₂.D, α := Equiv.Perm.sumCongr M₁.α M₂.α
      σ := Equiv.swap (Sum.inl d₁) (Sum.inr d₂) * σ₀
      dir := Sum.elim M₁.dir M₂.dir, lbl := Sum.elim M₁.lbl M₂.lbl
      hα2 := by ext d; cases d <;> simp [M₁.α_apply_α, M₂.α_apply_α]
      hαf := fun d h ↦ by cases d <;> simp_all [M₁.hαf, M₂.hαf]
      hdir := fun d ↦ by cases d with | inl a => exact M₁.hdir a | inr b => exact M₂.hdir b
      hlbl := fun d ↦ by cases d with | inl a => exact M₁.hlbl a | inr b => exact M₂.hlbl b }
  have hφ_eq : M'.φ = Equiv.swap (Sum.inl d₁) (Sum.inr d₂) * φ₀ := by ext d; cases d <;> rfl
  have hns : ∀ (f : Equiv.Perm M₁.D) (g : Equiv.Perm M₂.D),
      ¬ (Equiv.Perm.sumCongr f g).SameCycle (Sum.inl d₁) (Sum.inr d₂) := fun f g ⟨k, hk⟩ ↦ by
    rw [sumCongr_zpow] at hk; exact nomatch hk
  have hV : numCycles M'.σ + 1 = numCycles M₁.σ + numCycles M₂.σ := by
    have h := (numCycles_swap_mul σ₀
      (by simp : (Sum.inl d₁ : M₁.D ⊕ M₂.D) ≠ Sum.inr d₂)).2 (hns M₁.σ M₂.σ)
    simpa only [σ₀, numCycles_sumCongr] using h
  have hF : numCycles M'.φ + 1 = numCycles M₁.φ + numCycles M₂.φ := by
    have h := (numCycles_swap_mul φ₀
      (by simp : (Sum.inl d₁ : M₁.D ⊕ M₂.D) ≠ Sum.inr d₂)).2 (hns M₁.φ M₂.φ)
    rw [hφ_eq]; simpa only [φ₀, numCycles_sumCongr] using h
  have hC : numComponents M'.α M'.σ = 1 := by
    have hiff := sameCycle_swap_mul_of_not_sameCycle σ₀ (hns M₁.σ M₂.σ)
    have hlift : ∀ {A : Type} (αA σA : Equiv.Perm A) (ι : A → M'.D),
        (∀ u, M'.α (ι u) = ι (αA u)) → (∀ u, σ₀ (ι u) = ι (σA u)) →
        ∀ u v, MapRel αA σA u v → MapRel M'.α M'.σ (ι u) (ι v) :=
      fun αA σA ι hα hσ u v hab ↦ by
        induction hab with
        | rel _ _ h =>
          exact h.elim (fun h' ↦ .rel _ _ (Or.inl (h' ▸ (hα _).symm)))
            (fun h' ↦ mapRel_of_sameCycle ((hiff _ _).mpr (Or.inl ⟨1, h' ▸ hσ _⟩)))
        | refl => exact .refl _ | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ i1 i2 => exact i1.trans _ _ _ i2
    have hjoin : MapRel M'.α M'.σ (Sum.inr d₂) (Sum.inl d₁) :=
      mapRel_of_sameCycle ((hiff _ _).mpr (Or.inr ⟨Or.inr .rfl, Or.inl .rfl⟩))
    refine numComponents_eq_one_of_reach (Sum.inl d₁) fun z ↦ ?_
    cases z with
    | inl a =>
      exact hlift M₁.α M₁.σ Sum.inl (fun _ ↦ rfl) (fun _ ↦ rfl) a d₁
        (mapRel_all_of_numComponents_eq_one h₁.1.1 a d₁)
    | inr b =>
      exact (hlift M₂.α M₂.σ Sum.inr (fun _ ↦ rfl) (fun _ ↦ rfl) b d₂
        (mapRel_all_of_numComponents_eq_one h₂.1.1 b d₂)).trans _ _ _ hjoin
  have hplan : M'.IsPlanar := by
    have hcard : Fintype.card M'.D = Fintype.card M₁.D + Fintype.card M₂.D := Fintype.card_sum
    have := h₁.1.2; have := h₂.1.2; exact ⟨hC, by omega⟩
  have hφ_inl : ∀ a : M₁.D,
      M'.φ (Sum.inl a) = if M₁.φ a = d₁ then Sum.inr d₂ else Sum.inl (M₁.φ a) := fun a ↦ by
    rw [hφ_eq]; change Equiv.swap (Sum.inl d₁) (Sum.inr d₂) (Sum.inl (M₁.φ a)) = _
    by_cases ha : M₁.φ a = d₁ <;> simp [ha, Equiv.swap_apply_of_ne_of_ne]
  have hφ_inr : ∀ b : M₂.D,
      M'.φ (Sum.inr b) = if M₂.φ b = d₂ then Sum.inl d₁ else Sum.inr (M₂.φ b) := fun b ↦ by
    rw [hφ_eq]; change Equiv.swap (Sum.inl d₁) (Sum.inr d₂) (Sum.inr (M₂.φ b)) = _
    by_cases hb : M₂.φ b = d₂ <;> simp [hb, Equiv.swap_apply_of_ne_of_ne]
  set L₁ := cycleLen M₁.φ d₁; set L₂ := cycleLen M₂.φ d₂
  have hpow₁ : ∀ k < L₁, (M'.φ ^ k) (Sum.inl d₁) = Sum.inl ((M₁.φ ^ k) d₁) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k' ih =>
      intro hk; rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hφ_inl]
      have hne : M₁.φ ((M₁.φ ^ k') d₁) ≠ d₁ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        exact pow_ne_of_lt_cycleLen M₁.φ d₁ (Nat.succ_pos _) hk
      simp [hne, pow_succ', Equiv.Perm.mul_apply]
  have hpow_mid : (M'.φ ^ L₁) (Sum.inl d₁) = Sum.inr d₂ := by
    have hpos := cycleLen_pos M₁.φ d₁
    rw [show L₁ = (L₁ - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
      hpow₁ (L₁ - 1) (by omega), hφ_inl, show M₁.φ ((M₁.φ ^ (L₁ - 1)) d₁) = d₁ by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, pow_cycleLen]]; simp
  have hpow₂ : ∀ k < L₂, (M'.φ ^ (L₁ + k)) (Sum.inl d₁) = Sum.inr ((M₂.φ ^ k) d₂) := fun k ↦ by
    induction k with
    | zero => intro _; simpa using hpow_mid
    | succ k' ih =>
      intro hk; rw [show L₁ + (k' + 1) = (L₁ + k') + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
        ih (by omega), hφ_inr]
      have hne : M₂.φ ((M₂.φ ^ k') d₂) ≠ d₂ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        exact pow_ne_of_lt_cycleLen M₂.φ d₂ (Nat.succ_pos _) hk
      simp [hne, pow_succ', Equiv.Perm.mul_apply]
  have hcl : cycleLen M'.φ (Sum.inl d₁) = L₁ + L₂ := by
    apply le_antisymm <;> (by_contra hlt; push Not at hlt)
    · have hpos2 := cycleLen_pos M₂.φ d₂
      refine pow_ne_of_lt_cycleLen M'.φ (Sum.inl d₁)
        (by have := cycleLen_pos M₁.φ d₁; omega) hlt ?_
      rw [show L₁ + L₂ = (L₁ + (L₂ - 1)) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
        hpow₂ (L₂ - 1) (by omega), hφ_inr, show M₂.φ ((M₂.φ ^ (L₂ - 1)) d₂) = d₂ by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos2, pow_cycleLen]]; simp
    · have h1 := pow_cycleLen M'.φ (Sum.inl d₁)
      by_cases hlt1 : cycleLen M'.φ (Sum.inl d₁) < L₁
      · rw [hpow₁ _ hlt1] at h1
        exact pow_ne_of_lt_cycleLen M₁.φ d₁ (cycleLen_pos _ _) hlt1 (Sum.inl.inj h1)
      · rw [show cycleLen M'.φ (Sum.inl d₁) = L₁ + (cycleLen M'.φ (Sum.inl d₁) - L₁) by omega,
          hpow₂ _ (by omega)] at h1; exact nomatch h1
  refine ⟨M', Sum.inl d₁, ⟨hplan, fun d hd ↦ ?_⟩, List.ext_getElem
    (by rw [faceWord_length, hcl, List.length_append, faceWord_length, faceWord_length])
    fun i hi1 _ ↦ ?_⟩
  · cases d with
    | inl a =>
      have ha_not : ¬ M₁.φ.SameCycle d₁ a := fun hsa ↦ by
        obtain ⟨i, rfl⟩ := (sameCycle_iff_exists_fin_cycleLen M₁.φ d₁ a).mp hsa
        exact hd ⟨(i.1 : ℕ), by rw [zpow_natCast, hpow₁ i.1 i.2]⟩
      refine isRelFace_of_orbit_map (M₁ := M₁) (M₂ := M') Sum.inl Sum.inl_injective (h₁.2 a ha_not)
        (fun e hae ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [hφ_inl]; simp [show M₁.φ e ≠ d₁ from fun heq ↦
        ha_not ((show M₁.φ.SameCycle d₁ e from heq ▸ ⟨-1, by simp⟩).trans hae.symm)]
    | inr b =>
      have hb_not : ¬ M₂.φ.SameCycle d₂ b := fun hsb ↦ by
        obtain ⟨i, rfl⟩ := (sameCycle_iff_exists_fin_cycleLen M₂.φ d₂ b).mp hsb
        exact hd ⟨(L₁ + i.1 : ℕ), by rw [zpow_natCast, hpow₂ i.1 i.2]⟩
      refine isRelFace_of_orbit_map (M₁ := M₂) (M₂ := M') Sum.inr Sum.inr_injective (h₂.2 b hb_not)
        (fun e hbe ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [hφ_inr]; simp [show M₂.φ e ≠ d₂ from fun heq ↦
        hb_not ((show M₂.φ.SameCycle d₂ e from heq ▸ ⟨-1, by simp⟩).trans hbe.symm)]
  · rw [faceWord_length, hcl] at hi1; rw [faceWord_getElem]
    by_cases hi : i < L₁
    · rw [hpow₁ i hi, List.getElem_append_left (by rw [faceWord_length]; exact hi),
        faceWord_getElem]; rfl
    · have hpi : (M'.φ ^ i) (Sum.inl d₁) = Sum.inr ((M₂.φ ^ (i - L₁)) d₂) := by
        simpa only [Nat.add_sub_cancel' (Nat.le_of_not_lt hi)] using hpow₂ (i - L₁) (by omega)
      rw [hpi, List.getElem_append_right (by rw [faceWord_length]; omega), faceWord_getElem]
      simp only [faceWord_length, L₁]; rfl

/-- Single-edge planar map with 1 face spelling `[(x, !b), (x, b)]`. -/
private lemma exists_edge_diagram (x : X) (b : Bool) :
    ∃ (M : CMap X) (d₀ : M.D), IsRelDiagram R M d₀ ∧ faceWord M d₀ = [(x, !b), (x, b)] := by
  let M : CMap X :=
    { D := Bool, α := Equiv.swap true false, σ := 1
      dir := fun c ↦ if c then b else !b, lbl := fun _ ↦ x
      hα2 := Equiv.swap_mul_self true false, hαf := fun c ↦ by cases c <;> decide
      hdir := fun c ↦ by cases c <;> simp, hlbl := fun _ ↦ rfl }
  have hφ : M.φ = Equiv.swap true false := one_mul _
  have hsame : ∀ c₁ c₂ : Bool, M.φ.SameCycle c₁ c₂ := fun c₁ c₂ ↦ by
    rw [hφ]; cases c₁ <;> cases c₂ <;> [exact .rfl; exact ⟨1, rfl⟩; exact ⟨1, rfl⟩; exact .rfl]
  have hV : numCycles M.σ = 2 :=
    (numCycles_eq_card_of_map (1 : Equiv.Perm Bool) id
      (fun a b ↦ ⟨fun ⟨_, hk⟩ ↦ by simpa using hk, fun h ↦ by cases h; exact .rfl⟩)
      Function.surjective_id).trans rfl
  have hF : numCycles M.φ = 1 :=
    (numCycles_eq_card_of_map M.φ (fun _ : Bool ↦ ())
      (fun c₁ c₂ ↦ ⟨fun _ ↦ rfl, fun _ ↦ hsame c₁ c₂⟩) fun _ ↦ ⟨false, rfl⟩).trans rfl
  have hC : numComponents M.α M.σ = 1 := numComponents_eq_one_of_reach false fun c ↦ by
    cases c with | false => exact .refl _ | true => exact .rel _ _ (Or.inl rfl)
  have hcl : cycleLen M.φ false = 2 := by
    apply le_antisymm <;> (by_contra hlt; push Not at hlt)
    · exact pow_ne_of_lt_cycleLen M.φ false (by omega) hlt (by rw [hφ, pow_two]; simp)
    · have hpos := cycleLen_pos M.φ false; have h2 := pow_cycleLen M.φ false
      rw [show cycleLen M.φ false = 1 by omega, pow_one, hφ] at h2; simp at h2
  refine ⟨M, false, ⟨⟨hC, by rw [hV, hF]; exact rfl⟩, fun d hd ↦ False.elim (hd (hsame false d))⟩,
    List.ext_getElem (by rw [faceWord_length, hcl]; rfl) fun i hi1 _ ↦ ?_⟩
  rw [faceWord_length, hcl] at hi1; rw [faceWord_getElem]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [M, hφ]

/-- Every non-identity element of `Subgroup.normalClosure (groupRels R)` is realized as
`FreeGroup.mk (faceWord M d₀)` for some planar `R`-diagram `(M, d₀)`. -/
private lemma exists_raw_relDiagram {g : FreeGroup X}
    (hg : g ∈ Subgroup.normalClosure (SemigroupPresentation.groupRels R)) :
    g = 1 ∨ ∃ (M : CMap X) (d₀ : M.D), IsRelDiagram R M d₀ ∧ FreeGroup.mk (faceWord M d₀) = g := by
  classical
  have hconj : ∀ (L : List (X × Bool)) (M : CMap X) (d₀ : M.D), IsRelDiagram R M d₀ →
      ∃ (M' : CMap X) (d₀' : M'.D), IsRelDiagram R M' d₀' ∧
        FreeGroup.mk (faceWord M' d₀') =
          FreeGroup.mk L * FreeGroup.mk (faceWord M d₀) * (FreeGroup.mk L)⁻¹ := fun L ↦ by
    induction L with
    | nil => intro M d₀ hM; refine ⟨M, d₀, hM, ?_⟩; change _ = 1 * _ * 1⁻¹; simp
    | cons p tl ih =>
      intro M d₀ hM
      obtain ⟨M₁, d₁, hM₁, hmk₁⟩ := ih M d₀ hM
      obtain ⟨Me, de, hMe, hfwe⟩ := exists_edge_diagram (R := R) p.1 p.2
      obtain ⟨M₂, d₂, hM₂, hfw₂⟩ := exists_wedge_diagram hMe hM₁
      have hrot : faceWord M₂ (M₂.φ d₂) = (p.1, p.2) :: faceWord M₁ d₁ ++ [(p.1, !p.2)] := by
        simpa [hfw₂, hfwe, List.rotate_cons_succ] using faceWord_rotate M₂ d₂ 1
      refine ⟨M₂, M₂.φ d₂, ⟨hM₂.1, fun d hd ↦ hM₂.2 d fun h' ↦
        hd ((show M₂.φ.SameCycle (M₂.φ d₂) d₂ from ⟨-1, by simp⟩).trans h')⟩, ?_⟩
      rw [hrot, show FreeGroup.mk ((p.1, p.2) :: faceWord M₁ d₁ ++ [(p.1, !p.2)]) =
          FreeGroup.mk [p] * FreeGroup.mk (faceWord M₁ d₁) * (FreeGroup.mk [p])⁻¹ by
          rw [show (FreeGroup.mk [p])⁻¹ = FreeGroup.mk [(p.1, !p.2)] by rw [FreeGroup.inv_mk]; rfl,
            FreeGroup.mul_mk, FreeGroup.mul_mk]; simp,
        hmk₁, show FreeGroup.mk (p :: tl) = FreeGroup.mk [p] * FreeGroup.mk tl from rfl]; group
  refine Subgroup.closure_induction (fun y hy ↦ ?_) (Or.inl rfl)
    (fun _ _ _ _ ih₁ ih₂ ↦ ?_) (fun _ _ ih ↦ ?_) hg
  · obtain ⟨r, hr, hconj_r⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨c, hcr⟩ := isConj_iff.mp hconj_r; rcases hr with ⟨u, v, huv, rfl⟩
    obtain ⟨M, d₀, hM, hfw⟩ := exists_relFace_diagram (Or.inl huv)
    obtain ⟨M', d₀', hM', hmk'⟩ := hconj c.toWord M d₀ hM
    exact Or.inr ⟨M', d₀', hM', by
      rw [hmk', hfw, FreeGroup.mk_toWord, ← FreeGroup.mul_mk, freeGroup_mk_posWord,
        freeGroup_mk_negWord]; exact hcr⟩
  · rcases ih₁ with rfl | ⟨M₁, d₁, hM₁, hmk₁⟩
    · simpa only [one_mul] using ih₂
    · rcases ih₂ with rfl | ⟨M₂, d₂, hM₂, hmk₂⟩
      · exact Or.inr ⟨M₁, d₁, hM₁, by simpa only [mul_one] using hmk₁⟩
      · obtain ⟨M', d', hM', hfw'⟩ := exists_wedge_diagram hM₁ hM₂
        exact Or.inr ⟨M', d', hM', by rw [hfw', ← FreeGroup.mul_mk, hmk₁, hmk₂]⟩
  · rcases ih with rfl | ⟨M, d₀, hM, hmk⟩
    · exact Or.inl inv_one
    · exact Or.inr ⟨mirrorMap M, M.φ⁻¹ d₀, mirrorMap_isRelDiagram hM, by
        rw [mirrorMap_faceWord, ← FreeGroup.inv_mk, hmk]⟩

end DiagramConstructors

/-! ### 3. Surgery Lemmas and Outer-Face Free Reduction -/

section Surgery

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}

/-- Removing two distinct elements from a finite type reduces its cardinality by 2. -/
lemma card_subtype_ne_two {D : Type} [Fintype D] [DecidableEq D] {a b : D} (hab : a ≠ b) :
    Fintype.card {d : D // d ≠ a ∧ d ≠ b} + 2 = Fintype.card D := by
  classical
  have h1 := Fintype.card_subtype_compl (fun d : D ↦ d = a ∨ d = b)
  have h2 : Fintype.card {d : D // d = a ∨ d = b} = 2 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun d : D ↦ d = a ∨ d = b) = {a, b} by
      ext d; simp, Finset.card_pair hab]
  have hle : 2 ≤ Fintype.card D := by rw [← h2]; exact Fintype.card_subtype_le _
  have heq : Fintype.card {d : D // d ≠ a ∧ d ≠ b} = Fintype.card {d : D // ¬ (d = a ∨ d = b)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_or.symm)
  omega

/-- Restricting a global genus-0 map to the connected component of `d₀` yields a planar map `M₁`
of size `≤ |D|` embedded via `ι : M₁.D → M.D` preserving `faceWord`, `φ`-cycles, `σ`, `α`, and
`IsRelFace`. -/
lemma restrict_component_map {M : CMap X} (d₀ : M.D)
    (hgen : 2 * numCycles M.σ + 2 * numCycles M.φ =
      Fintype.card M.D + 4 * numComponents M.α M.σ) :
    ∃ (M₁ : CMap X) (ι : M₁.D → M.D) (d₁ : M₁.D),
      Function.Injective ι ∧ ι d₁ = d₀ ∧ M₁.IsPlanar ∧ Fintype.card M₁.D ≤ Fintype.card M.D ∧
      (∀ x : M₁.D, ι (M₁.α x) = M.α (ι x)) ∧ (∀ x : M₁.D, ι (M₁.σ x) = M.σ (ι x)) ∧
      (∀ x : M₁.D, ι (M₁.φ x) = M.φ (ι x)) ∧
      (∀ x : M₁.D, faceWord M₁ x = faceWord M (ι x)) ∧
      (∀ x y : M₁.D, M₁.φ.SameCycle x y ↔ M.φ.SameCycle (ι x) (ι y)) ∧
      (∀ x : M₁.D, IsRelFace R M (ι x) → IsRelFace R M₁ x) ∧
      (∀ e : M.D, MapRel M.α M.σ d₀ e → ∃ x : M₁.D, ι x = e) ∧
      (∀ x : M₁.D, MapRel M.α M.σ d₀ (ι x)) := by
  classical
  set P : M.D → Prop := MapRel M.α M.σ d₀
  have hαP : ∀ d, P d → P (M.α d) := fun _ h ↦ h.trans _ _ _ (.rel _ _ (Or.inl rfl))
  have hσP : ∀ d, P d → P (M.σ d) := fun _ h ↦ h.trans _ _ _ (.rel _ _ (Or.inr rfl))
  set M₁ := M.restrict P hαP
  have hφ_val : ∀ x : M₁.D, (M₁.φ x).1 = M.φ x.1 := fun x ↦ M.restrict_φ_apply P hαP hσP x
  have hφ_same : ∀ x y : M₁.D, M₁.φ.SameCycle x y ↔ M.φ.SameCycle x.1 y.1 := by
    have hM1φ : M₁.φ = firstReturn M.φ P := by
      ext x; exact Subtype.ext ((hφ_val x).trans
        (firstReturn_apply_of_mem M.φ (hσP _ (hαP _ x.2))).symm)
    intro x y; rw [hM1φ]; exact sameCycle_firstReturn_iff M.φ P x y
  have hfw : ∀ x : M₁.D, faceWord M₁ x = faceWord M x.1 := fun x ↦
    (faceWord_eq_of_orbit_map (M₁ := M₁) (M₂ := M) Subtype.val Subtype.val_injective x
      (fun e _ ↦ hφ_val e) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
  refine ⟨M₁, Subtype.val, ⟨d₀, .refl _⟩, Subtype.val_injective, rfl,
    M.restrict_component_isPlanar d₀ hgen, Fintype.card_subtype_le P,
    fun _ ↦ rfl, fun x ↦ M.restrict_σ_apply P hαP hσP x, hφ_val,
    hfw, hφ_same, ?_, fun e he ↦ ⟨⟨e, he⟩, rfl⟩, fun x ↦ x.2⟩
  intro x ⟨s, hxs, p, q, hpq, hfws⟩
  have hsP : P s := x.2.trans _ _ _ (mapRel_of_φ_sameCycle hxs)
  exact ⟨⟨s, hsP⟩, (hφ_same x ⟨s, hsP⟩).mpr hxs, p, q, hpq, (hfw ⟨s, hsP⟩).trans hfws⟩

/-- Face-word effect of `firstReturn M.φ (· ∉ {a, M.φ a})`: untouched faces keep the same
`faceWord` and `IsRelFace`, and a face starting at `a` with length `≥ 3` (`M.φ (M.φ a) ≠ a`) drops
its first two letters. -/
lemma faceWord_firstReturn_drop2 {M M' : CMap X} {a : M.D} (hab : a ≠ M.φ a)
    (eqv : M'.D ≃ {d : M.D // d ≠ a ∧ d ≠ M.φ a})
    (hφ : ∀ x : M'.D, eqv (M'.φ x) = firstReturn M.φ (fun d ↦ d ≠ a ∧ d ≠ M.φ a) (eqv x))
    (hlbl : ∀ x : M'.D, M'.lbl x = M.lbl (eqv x).1)
    (hdir : ∀ x : M'.D, M'.dir x = M.dir (eqv x).1) :
    (∀ x y : M'.D, M'.φ.SameCycle x y ↔ M.φ.SameCycle (eqv x).1 (eqv y).1) ∧
    (∀ x : M'.D, ¬ M.φ.SameCycle a (eqv x).1 →
      faceWord M' x = faceWord M (eqv x).1 ∧ (IsRelFace R M (eqv x).1 → IsRelFace R M' x)) ∧
    (∀ (h3 : M.φ (M.φ a) ≠ a),
      have hP2 : M.φ (M.φ a) ≠ a ∧ M.φ (M.φ a) ≠ M.φ a :=
        ⟨h3, fun h ↦ hab (M.φ.injective h).symm⟩
      faceWord M' (eqv.symm ⟨M.φ (M.φ a), hP2⟩) = (faceWord M a).drop 2) := by
  let P : M.D → Prop := fun d ↦ d ≠ a ∧ d ≠ M.φ a
  have hpow_eqv : ∀ (n : ℤ) (x : M'.D),
      eqv ((M'.φ ^ n) x) = ((firstReturn M.φ P) ^ n) (eqv x) := fun n ↦ by
    let ψ : Equiv.Perm M'.D →* Equiv.Perm {d // P d} :=
      ⟨⟨eqv.permCongr, by ext; simp⟩, fun _ _ ↦ by ext; simp [Equiv.permCongr_apply]⟩
    have hconj : ψ M'.φ = firstReturn M.φ P := by
      ext y; exact congrArg Subtype.val (by simpa [ψ, Equiv.permCongr_apply] using hφ (eqv.symm y))
    intro x; rw [← hconj, ← map_zpow ψ]
    change eqv ((M'.φ ^ n) x) = eqv.permCongr (M'.φ ^ n) (eqv x)
    simp [Equiv.permCongr_apply]
  have hsame : ∀ x y : M'.D, M'.φ.SameCycle x y ↔ M.φ.SameCycle (eqv x).1 (eqv y).1 := fun x y ↦ by
    rw [← sameCycle_firstReturn_iff M.φ P (eqv x) (eqv y)]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hpow_eqv, hk]⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, eqv.injective (by rw [hpow_eqv, hk])⟩⟩
  refine ⟨hsame, ?_, ?_⟩
  · intro x hnot
    have hstep : ∀ e : M.D, M.φ.SameCycle (eqv x).1 e → P e := fun e hde ↦
      ⟨fun h ↦ hnot (h ▸ hde.symm),
       fun h ↦ hnot (Equiv.Perm.SameCycle.trans (⟨1, rfl⟩ : M.φ.SameCycle a (M.φ a))
         (h ▸ hde.symm))⟩
    have hmap_φ : ∀ e : M'.D, M'.φ.SameCycle x e → (eqv (M'.φ e)).1 = M.φ (eqv e).1 := fun e he ↦ by
      rw [hφ]; exact firstReturn_apply_of_mem M.φ
        (hstep (M.φ (eqv e).1) (((hsame x e).mp he).trans ⟨1, rfl⟩))
    have hinj : Function.Injective (fun z : M'.D ↦ (eqv z).1) :=
      Subtype.val_injective.comp eqv.injective
    have hfw : ∀ z : M'.D, M'.φ.SameCycle x z → faceWord M' z = faceWord M (eqv z).1 := fun z hz ↦
      (faceWord_eq_of_orbit_map (M₁ := M') (M₂ := M) (fun w ↦ (eqv w).1) hinj z
        (fun e he ↦ hmap_φ e (hz.trans he)) (fun e _ ↦ (hlbl e).symm)
        (fun e _ ↦ (hdir e).symm)).symm
    refine ⟨hfw x .rfl, fun ⟨s, hds, p, q, hpq, hfws⟩ ↦ ?_⟩
    have hsx : M'.φ.SameCycle x (eqv.symm ⟨s, hstep s hds⟩) :=
      (hsame x _).mpr (by simpa using hds)
    exact ⟨_, hsx, p, q, hpq, (hfw _ hsx).trans (by simpa using hfws)⟩
  · intro h3
    have hP2 : P (M.φ (M.φ a)) := ⟨h3, fun h ↦ hab (M.φ.injective h).symm⟩
    have hL3 : 3 ≤ cycleLen M.φ a := by
      have hpos := cycleLen_pos M.φ a; by_contra hlt; push Not at hlt
      rcases (show cycleLen M.φ a = 1 ∨ cycleLen M.φ a = 2 by omega) with h1 | h2
      · have := pow_cycleLen M.φ a; rw [h1, pow_one] at this; exact hab this.symm
      · have := pow_cycleLen M.φ a; rw [h2, pow_two, Equiv.Perm.mul_apply] at this; exact h3 this
    have hinj := pow_inj_on_fin_cycleLen M.φ a
    have hP_ge2 : ∀ k, 2 ≤ k → k < cycleLen M.φ a → P ((M.φ ^ k) a) := fun k hk1 hk2 ↦
      have hne (j : ℕ) (hj : j < 2) (h : (M.φ ^ k) a = (M.φ ^ j) a) : False := by
        have := congrArg Fin.val (@hinj ⟨k, hk2⟩ ⟨j, by omega⟩ h); dsimp at this; omega
      ⟨fun h ↦ hne 0 (by omega) (by simpa using h), fun h ↦ hne 1 (by omega) (by simpa using h)⟩
    let d' : M'.D := eqv.symm ⟨M.φ (M.φ a), hP2⟩
    have hpow : ∀ k < cycleLen M.φ a - 2, (eqv ((M'.φ ^ k) d')).1 = (M.φ ^ (k + 2)) a := fun k ↦ by
      induction k with
      | zero => intro _; simp [d', pow_two, Equiv.Perm.mul_apply]
      | succ k' ih =>
        intro hk; rw [pow_succ', Equiv.Perm.mul_apply, hφ]
        have hstep : M.φ (eqv ((M'.φ ^ k') d')).1 = (M.φ ^ (k' + 3)) a := by
          rw [ih (by omega), ← Equiv.Perm.mul_apply, ← pow_succ']
        rw [firstReturn_apply_of_mem M.φ
          (by rw [hstep]; exact hP_ge2 (k' + 3) (by omega) (by omega)), hstep]
    have hcl : cycleLen M'.φ d' = cycleLen M.φ a - 2 := by
      apply le_antisymm <;> (by_contra hlt; push Not at hlt)
      · refine pow_ne_of_lt_cycleLen M'.φ d' (by omega) hlt (eqv.injective (Subtype.ext ?_))
        rw [show cycleLen M.φ a - 2 = (cycleLen M.φ a - 3) + 1 by omega, pow_succ',
          Equiv.Perm.mul_apply, hφ]
        have hlast : M.φ (eqv ((M'.φ ^ (cycleLen M.φ a - 3)) d')).1 = a := by
          rw [hpow (cycleLen M.φ a - 3) (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
            show cycleLen M.φ a - 3 + 2 + 1 = cycleLen M.φ a by omega, pow_cycleLen]
        rw [firstReturn_apply_of_two_not_mem M.φ (by rw [hlast]; exact fun h ↦ h.1 rfl)
          (by rw [hlast]; exact fun h ↦ h.2 rfl) (by rw [hlast]; exact hP2), hlast]; simp [d']
      · have h1 := congrArg (fun z : M'.D ↦ (eqv z).1) (pow_cycleLen M'.φ d')
        rw [hpow _ hlt] at h1; have hpos' := cycleLen_pos M'.φ d'
        have heq := congrArg Fin.val (@hinj ⟨cycleLen M'.φ d' + 2, by omega⟩ ⟨2, by omega⟩
          (by simpa [d', pow_two, Equiv.Perm.mul_apply] using h1))
        dsimp at heq; omega
    refine List.ext_getElem (by rw [faceWord_length, show cycleLen M'.φ (eqv.symm
        ⟨M.φ (M.φ a), hP2⟩) = cycleLen M.φ a - 2 from hcl, List.length_drop, faceWord_length])
      fun i hi1 _ ↦ ?_
    have hi1' : i < cycleLen M.φ a - 2 := by rw [faceWord_length] at hi1; exact hcl ▸ hi1
    rw [faceWord_getElem, hlbl, hdir, hpow i hi1', List.getElem_drop, faceWord_getElem]
    simp only [Nat.add_comm]

private lemma mapRel_iff_of_step {D : Type} {α σ : Equiv.Perm D} {Q : D → Prop}
    (hstep : ∀ u v : D, (v = α u ∨ v = σ u) → (Q u ↔ Q v)) {u v : D} (h : MapRel α σ u v) :
    Q u ↔ Q v := by
  induction h with
  | refl => exact Iff.rfl | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2 | rel _ _ h' => exact hstep _ _ h'

private lemma numComponents_pos {D : Type} [Fintype D] (α σ : Equiv.Perm D) (d : D) :
    0 < numComponents α σ := by
  classical
  exact Fintype.card_pos_iff.mpr ⟨Quotient.mk (mapSetoid α σ) d⟩

private lemma α_closed_ne_pair {M : CMap X} (a : M.D) :
    ∀ d, (d ≠ a ∧ d ≠ M.α a) → (M.α d ≠ a ∧ M.α d ≠ M.α a) := fun d ⟨h1, h2⟩ ↦
  ⟨fun h ↦ h2 (by rw [← M.α_apply_α d, h]), fun h ↦ h1 (M.α.injective h)⟩

/-- Deleting a non-isolated spur `{a, α a}` (`M.φ a = M.α a`, `M.σ a ≠ a`) preserves `IsPlanar`,
reduces `|D|` by `2`, and induces `firstReturn M.φ (· ∉ {a, M.α a})`. -/
lemma deleteSpur {M : CMap X} {a : M.D} (hplan : M.IsPlanar)
    (hspur : M.φ a = M.α a) (hσa : M.σ a ≠ a) :
    ∃ (M' : CMap X) (eqv : M'.D ≃ {d : M.D // d ≠ a ∧ d ≠ M.α a}),
      M'.IsPlanar ∧ Fintype.card M'.D + 2 = Fintype.card M.D ∧
      (∀ x : M'.D, eqv (M'.φ x) = firstReturn M.φ (fun d ↦ d ≠ a ∧ d ≠ M.α a) (eqv x)) ∧
      (∀ x : M'.D, M'.lbl x = M.lbl (eqv x).1) ∧
      (∀ x : M'.D, M'.dir x = M.dir (eqv x).1) := by
  classical
  let P : M.D → Prop := fun d ↦ d ≠ a ∧ d ≠ M.α a
  have hαP := α_closed_ne_pair (M := M) a; let M' := M.restrict P hαP
  have hcard : Fintype.card M'.D + 2 = Fintype.card M.D := card_subtype_ne_two (M.hαf a).symm
  have hσα_fix : M.σ (M.α a) = M.α a := hspur
  have hσa_P : P (M.σ a) := ⟨hσa, fun h ↦ M.hαf a (M.σ.injective (h.trans hσα_fix.symm)).symm⟩
  have hφ_αa : M.φ (M.α a) = M.σ a := by change M.σ (M.α (M.α a)) = M.σ a; rw [M.α_apply_α]
  have hV : numCycles M'.σ + 1 = numCycles M.σ := by
    refine numCycles_firstReturn_of_one_missed M.σ P (M.α a) (fun d hd ↦ ?_) fun d hd ↦ ?_
    · obtain ⟨k, rfl⟩ := hd.symm.exists_nat_pow_eq
      have hfix : ∀ n : ℕ, (M.σ ^ n) (M.α a) = M.α a := fun n ↦ by
        induction n with
        | zero => rfl | succ n' ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hσα_fix]
      rw [hfix k]; exact fun h ↦ h.2 rfl
    · by_cases hda : d = a
      · rw [hda]; exact ⟨⟨M.σ a, hσa_P⟩, ⟨1, rfl⟩⟩
      · exact ⟨⟨d, hda, fun h ↦ hd (h ▸ .rfl)⟩, .rfl⟩
  have hM'φ : M'.φ = firstReturn M.φ P := by
    ext ⟨x, hx⟩; apply Subtype.ext
    change (firstReturn M.σ P ⟨M.α x, hαP x hx⟩).1 = (firstReturn M.φ P ⟨x, hx⟩).1
    by_cases hxa : M.φ x = a
    · rw [firstReturn_apply_of_not_mem M.σ (x := ⟨M.α x, hαP x hx⟩) (fun h ↦ h.1 hxa)
          (by change P (M.σ (M.φ x)); rw [hxa]; exact hσa_P),
        firstReturn_apply_of_two_not_mem M.φ (x := ⟨x, hx⟩) (fun h ↦ h.1 hxa)
          (by rw [hxa, hspur]; exact fun h ↦ h.2 rfl) (by rw [hxa, hspur, hφ_αa]; exact hσa_P)]
      change M.σ (M.φ x) = _; rw [hxa, hspur, hφ_αa]
    · have hPφ : P (M.φ x) :=
        ⟨hxa, fun h ↦ hx.1 (M.α.injective (M.σ.injective (h.trans hσα_fix.symm)))⟩
      rw [firstReturn_apply_of_mem M.σ hPφ, firstReturn_apply_of_mem M.φ hPφ]; rfl
  have hF : numCycles M'.φ = numCycles M.φ := by
    rw [hM'φ]; refine numCycles_firstReturn_of_hits M.φ P fun d ↦ ?_
    by_cases hdP : P d; · exact ⟨⟨d, hdP⟩, .rfl⟩
    · rcases (show d = a ∨ d = M.α a by by_contra h; push Not at h; exact hdP h) with hd1 | hd2
      · rw [hd1]; exact ⟨⟨M.σ a, hσa_P⟩, ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply, hspur, hφ_αa]⟩⟩
      · rw [hd2]; exact ⟨⟨M.σ a, hσa_P⟩, ⟨1, hφ_αa⟩⟩
  have hC : numComponents M'.α M'.σ = 1 := by
    let proj : M.D → M'.D := fun d ↦ if hd : P d then ⟨d, hd⟩ else ⟨M.σ a, hσa_P⟩
    have hproj_rel : ∀ u v : M.D, MapRel M.α M.σ u v → MapRel M'.α M'.σ (proj u) (proj v) := by
      intro u v hab; induction hab with
      | refl => exact .refl _ | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i1 i2 => exact i1.trans _ _ _ i2
      | rel u v huv =>
        by_cases hu : P u <;> by_cases hv : P v <;> simp only [proj, hu, hv, ↓reduceDIte]
        · rcases huv with rfl | rfl
          · exact .rel _ _ (Or.inl rfl)
          · exact mapRel_of_sameCycle
              ((sameCycle_firstReturn_iff M.σ P ⟨u, hu⟩ ⟨M.σ u, hv⟩).mpr ⟨1, rfl⟩)
        · rcases huv with rfl | rfl; · exact False.elim (hv (hαP u hu))
          · rcases (show M.σ u = a ∨ M.σ u = M.α a by by_contra h; push Not at h; exact hv h) with
              h1 | h2
            · exact mapRel_of_sameCycle ((sameCycle_firstReturn_iff M.σ P ⟨u, hu⟩
                ⟨M.σ a, hσa_P⟩).mpr ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply, h1]⟩)
            · exact False.elim (hu.2 (M.σ.injective (h2.trans hσα_fix.symm)))
        · rcases huv with rfl | rfl
          · exact False.elim (hu (by simpa only [M.α_apply_α] using hαP (M.α u) hv))
          · rcases (show u = a ∨ u = M.α a by by_contra h; push Not at h; exact hu h) with hu1 | h2
            · exact (show (⟨M.σ a, hσa_P⟩ : M'.D) = ⟨M.σ u, hv⟩ from
                Subtype.ext (congrArg M.σ hu1.symm)) ▸ .refl _
            · rw [h2, hσα_fix] at hv; exact False.elim (hv.2 rfl)
        · exact .refl _
    refine numComponents_eq_one_of_reach ⟨M.σ a, hσa_P⟩ fun ⟨x, hx⟩ ↦ ?_
    simpa only [proj, hx, hσa_P, ↓reduceDIte] using
      hproj_rel x (M.σ a) (mapRel_all_of_numComponents_eq_one hplan.1 x (M.σ a))
  exact ⟨M', Equiv.refl _, ⟨hC, by have := hplan.2; omega⟩, hcard,
    fun x ↦ congrArg (fun f : Equiv.Perm {d // P d} ↦ f x) hM'φ, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Re-pairing `M` along two consecutive inverse darts `a` and `b = M.φ a` (`b ≠ M.α a`) turns
`{a, b}` into an edge while keeping `φ`, `dir`, `lbl`, and global genus-0 equality intact. -/
lemma foldMidMap {M : CMap X} {a : M.D} (hplan : M.IsPlanar)
    (hb_ne : M.φ a ≠ M.α a) (hlbl : M.lbl a = M.lbl (M.φ a))
    (hdir : M.dir a = !M.dir (M.φ a)) :
    ∃ (M₁ : CMap X) (eqv : M₁.D ≃ M.D),
      Fintype.card M₁.D = Fintype.card M.D ∧
      eqv (M₁.α (eqv.symm a)) = M.φ a ∧
      (∀ x : M₁.D, eqv (M₁.φ x) = M.φ (eqv x)) ∧
      (∀ x : M₁.D, M₁.lbl x = M.lbl (eqv x)) ∧
      (∀ x : M₁.D, M₁.dir x = M.dir (eqv x)) ∧
      2 * numCycles M₁.σ + 2 * numCycles M₁.φ =
        Fintype.card M₁.D + 4 * numComponents M₁.α M₁.σ ∧
      (M.φ (M.φ a) = a → M₁.IsPlanar ∨ numComponents M₁.α M₁.σ = 2) := by
  classical
  set b := M.φ a
  have hab : a ≠ b := fun h ↦ by
    have := hdir; rw [← h] at this; cases h' : M.dir a <;> simp [h'] at this
  have hαa_ne_αb : M.α a ≠ M.α b := fun h ↦ hab (M.α.injective h)
  have hαb_ne_a : M.α b ≠ a := fun h ↦ hb_ne (by rw [← M.α_apply_α b, h])
  let t := Equiv.swap (M.α a) b; let α₁ := t * M.α * t
  let σ_mid := M.σ * Equiv.swap a (M.α b); let σ₁ := σ_mid * t
  have hα₁_apply : ∀ d : M.D, α₁ d =
      if d = a then b else if d = b then a else if d = M.α a then M.α b
      else if d = M.α b then M.α a else M.α d := fun d ↦ by
    have h1 : t a = a := Equiv.swap_apply_of_ne_of_ne (M.hαf a).symm hab
    have h2 : t (M.α b) = M.α b := Equiv.swap_apply_of_ne_of_ne hαa_ne_αb.symm (M.hαf b)
    change t (M.α (t d)) = _
    by_cases hda : d = a; · subst hda; simp [h1, t]
    by_cases hdb : d = b; · subst hdb; simp [hda, t, M.α_apply_α, h1]
    by_cases hdαa : d = M.α a; · subst hdαa; simp [hda, hdb, t, h2]
    by_cases hdαb : d = M.α b; · subst hdαb; simp [hda, hdb, hdαa, h2, M.α_apply_α, t]
    have htd : t d = d := Equiv.swap_apply_of_ne_of_ne hdαa hdb
    simp only [hda, hdb, hdαa, hdαb, ↓reduceIte, htd]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hda (M.α.injective h))
      (fun h ↦ hdαb (by rw [← M.α_apply_α d, h]))
  have hα₁_inv : α₁ * α₁ = 1 := by ext d; simp [α₁, t, M.α_apply_α]
  let M₁ : CMap X :=
    { D := M.D, α := α₁, σ := σ₁, dir := M.dir, lbl := M.lbl, hα2 := hα₁_inv
      hαf := fun d hd ↦ by
        rw [hα₁_apply] at hd; split_ifs at hd with h1 h2 h3 h4
        · exact hab (h1.symm.trans hd.symm)
        · exact hab (hd.trans h2)
        · exact hαa_ne_αb (h3.symm.trans hd.symm)
        · exact hαa_ne_αb (hd.trans h4)
        · exact M.hαf d hd
      hdir := fun d ↦ by rw [hα₁_apply]; split_ifs <;> simp_all only [M.hdir, Bool.not_not]
      hlbl := fun d ↦ by rw [hα₁_apply]; split_ifs <;> simp_all only [M.hlbl] }
  have hφ₁ : M₁.φ = M.φ := by
    ext d; change M.σ (Equiv.swap a (M.α b) (t (α₁ d))) = M.σ (M.α d)
    rw [show t (α₁ d) = M.α (t d) by simp [α₁, t]]; congr 1
    by_cases h1 : d = M.α a; · subst h1; simp [t, M.α_apply_α]
    by_cases h2 : d = b; · subst h2; simp [t, M.α_apply_α]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (by rw [← M.α_apply_α d, h]))
      (fun h ↦ h2 (M.α.injective h))
  have hσ_mid_αa : σ_mid (M.α a) = b := by
    change M.σ (Equiv.swap a (M.α b) (M.α a)) = M.σ (M.α a)
    rw [Equiv.swap_apply_of_ne_of_ne (M.hαf a) hαa_ne_αb]
  have hσ₁_apply : ∀ d : M.D, σ₁ d =
      if d = a then M.σ (M.α b) else if d = M.α b then M.σ a
      else if d = M.α a then M.σ b else if d = b then b else M.σ d := fun d ↦ by
    change σ_mid (t d) = _
    by_cases h1 : d = a
    · rw [h1, Equiv.swap_apply_of_ne_of_ne (M.hαf a).symm hab]; simp [σ_mid]
    by_cases h2 : d = M.α b
    · rw [h2, Equiv.swap_apply_of_ne_of_ne hαa_ne_αb.symm (M.hαf b)]; simp [hαb_ne_a, σ_mid]
    by_cases h3 : d = M.α a
    · subst h3; simp only [h1, h2, ↓reduceIte, t, Equiv.swap_apply_left]
      exact congrArg M.σ (Equiv.swap_apply_of_ne_of_ne hab.symm (M.hαf b).symm)
    by_cases h4 : d = b
    · subst h4; simp only [h1, h2, h3, ↓reduceIte, t, Equiv.swap_apply_right, hσ_mid_αa]
    simp only [h1, h2, h3, h4, ↓reduceIte, t, Equiv.swap_apply_of_ne_of_ne h3 h4]
    exact congrArg M.σ (Equiv.swap_apply_of_ne_of_ne h1 h2)
  have hreach : ∀ d : M.D, MapRel M₁.α M₁.σ d a ∨ MapRel M₁.α M₁.σ d (M.α b) := by
    let inC (w : M.D) : Prop := MapRel M₁.α M₁.σ w a ∨ MapRel M₁.α M₁.σ w (M.α b)
    have hα_ba : MapRel M₁.α M₁.σ b a :=
      .rel _ _ (Or.inl (by change a = α₁ b; rw [hα₁_apply]; simp [hab.symm]))
    have hα_ab : MapRel M₁.α M₁.σ (M.α a) (M.α b) :=
      .rel _ _ (Or.inl (by change M.α b = α₁ (M.α a); rw [hα₁_apply]; simp [M.hαf a, hb_ne.symm]))
    have hcongr : ∀ {u v : M.D}, MapRel M₁.α M₁.σ u v → (inC u ↔ inC v) := fun hr ↦
      ⟨fun h ↦ h.imp (hr.symm.trans _ _ _) (hr.symm.trans _ _ _),
       fun h ↦ h.imp (hr.trans _ _ _) (hr.trans _ _ _)⟩
    refine fun d ↦ (mapRel_iff_of_step (Q := inC) (fun u v huv ↦ ?_)
      (mapRel_all_of_numComponents_eq_one hplan.1 d a)).mpr (Or.inl (.refl _))
    rcases huv with rfl | rfl
    · by_cases h1 : u = a; · rw [h1]; exact ⟨fun _ ↦ Or.inr hα_ab, fun _ ↦ Or.inl (.refl _)⟩
      by_cases h2 : u = b; · rw [h2]; exact ⟨fun _ ↦ Or.inr (.refl _), fun _ ↦ Or.inl hα_ba⟩
      by_cases h3 : u = M.α a
      · rw [h3, M.α_apply_α]; exact ⟨fun _ ↦ Or.inl (.refl _), fun _ ↦ Or.inr hα_ab⟩
      by_cases h4 : u = M.α b
      · rw [h4, M.α_apply_α]; exact ⟨fun _ ↦ Or.inl hα_ba, fun _ ↦ Or.inr (.refl _)⟩
      exact hcongr (.rel _ _ (Or.inl (by
        change M.α u = α₁ u; rw [hα₁_apply]; simp [h1, h2, h3, h4])))
    · by_cases h1 : u = a
      · rw [h1]; have hr : MapRel M₁.α M₁.σ (M.α b) (M.σ a) :=
          .rel _ _ (Or.inr (by change M.σ a = σ₁ (M.α b); rw [hσ₁_apply]; simp [hαb_ne_a]))
        exact ⟨fun _ ↦ Or.inr hr.symm, fun _ ↦ Or.inl (.refl _)⟩
      by_cases h2 : u = M.α b
      · rw [h2]; have hr : MapRel M₁.α M₁.σ a (M.σ (M.α b)) :=
          .rel _ _ (Or.inr (by change M.σ (M.α b) = σ₁ a; rw [hσ₁_apply]; simp))
        exact ⟨fun _ ↦ Or.inl hr.symm, fun _ ↦ Or.inr (.refl _)⟩
      by_cases h3 : u = M.α a; · rw [h3]; exact ⟨fun _ ↦ Or.inl hα_ba, fun _ ↦ Or.inr hα_ab⟩
      by_cases h4 : u = b
      · rw [h4]; have hr : MapRel M₁.α M₁.σ (M.α a) (M.σ b) := .rel _ _ (Or.inr (by
          change M.σ b = σ₁ (M.α a); rw [hσ₁_apply]; simp [M.hαf a, hαa_ne_αb]))
        exact ⟨fun _ ↦ Or.inr (hr.symm.trans _ _ _ hα_ab), fun _ ↦ Or.inl hα_ba⟩
      exact hcongr (.rel _ _ (Or.inr (by
        change M.σ u = σ₁ u; rw [hσ₁_apply]; simp [h1, h2, h3, h4])))
  have hle2 : numComponents M₁.α M₁.σ ≤ 2 := numComponents_le_two_of_reach a (M.α b) hreach
  have hpos : 0 < numComponents M₁.α M₁.σ := numComponents_pos M₁.α M₁.σ a
  have hgen : 2 * numCycles M₁.σ + 2 * numCycles M₁.φ =
      Fintype.card M₁.D + 4 * numComponents M₁.α M₁.σ := by
    have heul : 2 * numCycles M₁.σ + 2 * numCycles M₁.φ ≤
        Fintype.card M₁.D + 4 * numComponents M₁.α M₁.σ := euler_ineq M₁.α M₁.σ M₁.hα2 M₁.hαf
    have hF : numCycles M₁.φ = numCycles M.φ := by rw [hφ₁]
    have hcard : Fintype.card M₁.D = Fintype.card M.D := rfl
    have hV_step2 : numCycles M₁.σ = numCycles σ_mid + 1 :=
      (numCycles_mul_swap σ_mid hb_ne.symm).1 ⟨1, by simp [hσ_mid_αa]⟩
    by_cases hsc : M.σ.SameCycle a (M.α b)
    · have hV1 : numCycles σ_mid = numCycles M.σ + 1 :=
        (numCycles_mul_swap M.σ hαb_ne_a.symm).1 hsc
      have := hplan.2; omega
    · have hV1 : numCycles σ_mid + 1 = numCycles M.σ :=
        (numCycles_mul_swap M.σ hαb_ne_a.symm).2 hsc
      have hjoin : MapRel M₁.α M₁.σ (M.α b) a := by
        have hconj : σ_mid.SameCycle (M.σ a) (M.σ (M.α b)) := by
          obtain ⟨k, hk⟩ := (sameCycle_swap_mul_of_not_sameCycle M.σ hsc a (M.α b)).mpr
            (Or.inr ⟨Or.inl .rfl, Or.inr .rfl⟩)
          refine ⟨k, ?_⟩
          rw [show σ_mid = M.σ * (Equiv.swap a (M.α b) * M.σ) * M.σ⁻¹ by simp [σ_mid, mul_assoc],
            conj_zpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            show M.σ⁻¹ (M.σ a) = a by rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl, hk]
        have h_ab_mid : σ_mid.SameCycle (M.α b) a :=
          Equiv.Perm.SameCycle.trans
            (Equiv.Perm.SameCycle.trans (⟨1, by simp [σ_mid]⟩ : σ_mid.SameCycle (M.α b) (M.σ a))
              hconj)
            (Equiv.Perm.SameCycle.symm (⟨1, by simp [σ_mid]⟩ : σ_mid.SameCycle a (M.σ (M.α b))))
        obtain ⟨k, hk⟩ :=
          ((sameCycle_firstReturn_iff σ_mid (· ≠ b) ⟨M.α b, M.hαf b⟩ ⟨a, hab⟩).mpr
            h_ab_mid).exists_nat_pow_eq
        have hfr_eq : ∀ x : {d : M.D // d ≠ b}, (firstReturn σ_mid (· ≠ b) x).1 = σ₁ x.1 :=
          fun ⟨u, hub⟩ ↦ by
            by_cases h1b : σ_mid u = b
            · have huα : u = M.α a := σ_mid.injective (h1b.trans hσ_mid_αa.symm)
              rw [firstReturn_apply_of_not_mem σ_mid (fun h ↦ h h1b) (by
                rw [h1b]; exact fun h ↦ hb_ne (σ_mid.injective (h.trans hσ_mid_αa.symm))), h1b]
              change σ_mid b = σ_mid (t u); rw [huα]; simp [t]
            · rw [firstReturn_apply_of_mem σ_mid h1b]; change σ_mid u = σ_mid (t u)
              rw [Equiv.swap_apply_of_ne_of_ne (fun h : u = M.α a ↦ h1b (by rw [h, hσ_mid_αa])) hub]
        have hpow_fr :=
          pow_conj (firstReturn σ_mid (· ≠ b)) σ₁ Subtype.val hfr_eq k ⟨M.α b, M.hαf b⟩
        exact mapRel_of_sameCycle ⟨(k : ℕ), by rw [zpow_natCast, ← hpow_fr, hk]⟩
      have hC1 : numComponents M₁.α M₁.σ = 1 := numComponents_eq_one_of_reach a fun d ↦
        (hreach d).elim id fun h ↦ h.trans _ _ _ hjoin
      have := hplan.2; omega
  refine ⟨M₁, Equiv.refl _, rfl, by change α₁ a = b; rw [hα₁_apply]; simp,
    fun x ↦ congrArg (fun f : Equiv.Perm M.D ↦ f x) hφ₁, fun _ ↦ rfl, fun _ ↦ rfl, hgen, fun _ ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hle2 with h2 | hlt
  · exact Or.inr h2
  · have h1 : numComponents M₁.α M₁.σ = 1 := by omega
    exact Or.inl ⟨h1, by rw [h1] at hgen; exact hgen⟩

/-- Deleting an edge `{e, α e}` where both `M.σ e` and `M.σ (α e)` lie outside `{e, α e}` gives
`M'` on `{d // d ≠ e ∧ d ≠ α e}` with `|D'| = |D| - 2`, pointwise spliced `M'.φ`, `M'.IsPlanar`
when `¬ M.φ.SameCycle e (α e)` (face merge), and global genus-0 equality when
`M.φ.SameCycle e (α e)` (bridge split). -/
lemma deleteEdge {M : CMap X} {e : M.D} (hplan : M.IsPlanar)
    (hσe : M.σ e ≠ e ∧ M.σ e ≠ M.α e) (hσαe : M.σ (M.α e) ≠ e ∧ M.σ (M.α e) ≠ M.α e) :
    ∃ (M' : CMap X) (eqv : M'.D ≃ {d : M.D // d ≠ e ∧ d ≠ M.α e}),
      Fintype.card M'.D + 2 = Fintype.card M.D ∧
      (∀ x : M'.D, M.φ (eqv x).1 = e → (eqv (M'.φ x)).1 = M.φ (M.α e)) ∧
      (∀ x : M'.D, M.φ (eqv x).1 = M.α e → (eqv (M'.φ x)).1 = M.φ e) ∧
      (∀ x : M'.D, M.φ (eqv x).1 ≠ e → M.φ (eqv x).1 ≠ M.α e → (eqv (M'.φ x)).1 = M.φ (eqv x).1) ∧
      (∀ x : M'.D, M'.lbl x = M.lbl (eqv x).1) ∧
      (∀ x : M'.D, M'.dir x = M.dir (eqv x).1) ∧
      (¬ M.φ.SameCycle e (M.α e) → M'.IsPlanar) ∧
      (M.φ.SameCycle e (M.α e) → 2 * numCycles M'.σ + 2 * numCycles M'.φ =
        Fintype.card M'.D + 4 * numComponents M'.α M'.σ) := by
  classical
  let P : M.D → Prop := fun d ↦ d ≠ e ∧ d ≠ M.α e
  have hαP := α_closed_ne_pair (M := M) e
  let M' := M.restrict P hαP; let φ₁ := Equiv.swap e (M.α e) * M.φ
  have hcard : Fintype.card M'.D + 2 = Fintype.card M.D := card_subtype_ne_two (M.hαf e).symm
  have hV : numCycles M'.σ = numCycles M.σ := numCycles_firstReturn_of_hits M.σ P fun d ↦ by
    by_cases h1 : d = e; · rw [h1]; exact ⟨⟨M.σ e, hσe⟩, ⟨1, rfl⟩⟩
    by_cases h2 : d = M.α e; · rw [h2]; exact ⟨⟨M.σ (M.α e), hσαe⟩, ⟨1, rfl⟩⟩
    exact ⟨⟨d, h1, h2⟩, .rfl⟩
  have hφ_e_eq : M.φ e = M.σ (M.α e) := rfl
  have hφ_αe_eq : M.φ (M.α e) = M.σ e := by change M.σ (M.α (M.α e)) = M.σ e; rw [M.α_apply_α]
  have hφ_e : φ₁ e = M.σ (M.α e) := Equiv.swap_apply_of_ne_of_ne hσαe.1 hσαe.2
  have hφ_αe : φ₁ (M.α e) = M.σ e := by
    change Equiv.swap e (M.α e) (M.φ (M.α e)) = M.σ e
    rw [hφ_αe_eq]; exact Equiv.swap_apply_of_ne_of_ne hσe.1 hσe.2
  have hM'φ : M'.φ = firstReturn φ₁ P := by
    ext ⟨x, hx⟩; apply Subtype.ext
    change (firstReturn M.σ P ⟨M.α x, hαP x hx⟩).1 = (firstReturn φ₁ P ⟨x, hx⟩).1
    by_cases h1 : M.φ x = e
    · have hφ1 : φ₁ x = M.α e := by change Equiv.swap e (M.α e) (M.φ x) = _; rw [h1]; simp
      rw [firstReturn_apply_of_not_mem M.σ (x := ⟨M.α x, hαP x hx⟩) (fun h ↦ h.1 h1)
          (by change P (M.σ (M.φ x)); rw [h1]; exact hσe),
        firstReturn_apply_of_not_mem φ₁ (x := ⟨x, hx⟩) (by rw [hφ1]; exact fun h ↦ h.2 rfl)
          (by rw [hφ1, hφ_αe]; exact hσe)]
      change M.σ (M.φ x) = _; rw [h1, hφ1, hφ_αe]
    · by_cases h2 : M.φ x = M.α e
      · have hφ1 : φ₁ x = e := by change Equiv.swap e (M.α e) (M.φ x) = _; rw [h2]; simp
        rw [firstReturn_apply_of_not_mem M.σ (x := ⟨M.α x, hαP x hx⟩) (fun h ↦ h.2 h2)
            (by change P (M.σ (M.φ x)); rw [h2]; exact hσαe),
          firstReturn_apply_of_not_mem φ₁ (x := ⟨x, hx⟩) (by rw [hφ1]; exact fun h ↦ h.1 rfl)
            (by rw [hφ1, hφ_e]; exact hσαe)]
        change M.σ (M.φ x) = _; rw [h2, hφ1, hφ_e]
      · have hφ1 : φ₁ x = M.φ x := Equiv.swap_apply_of_ne_of_ne h1 h2
        rw [firstReturn_apply_of_mem M.σ (x := ⟨M.α x, hαP x hx⟩) (show P (M.φ x) from ⟨h1, h2⟩),
          firstReturn_apply_of_mem φ₁ (x := ⟨x, hx⟩) (by rw [hφ1]; exact ⟨h1, h2⟩)]
        exact hφ1.symm
  have hF_hits : numCycles M'.φ = numCycles φ₁ := by
    rw [hM'φ]; refine numCycles_firstReturn_of_hits φ₁ P fun d ↦ ?_
    by_cases h1 : d = e; · rw [h1]; exact ⟨⟨M.σ (M.α e), hσαe⟩, ⟨1, hφ_e⟩⟩
    by_cases h2 : d = M.α e; · rw [h2]; exact ⟨⟨M.σ e, hσe⟩, ⟨1, hφ_αe⟩⟩
    exact ⟨⟨d, h1, h2⟩, .rfl⟩
  have hreach : ∀ x : M'.D,
      MapRel M'.α M'.σ x ⟨M.σ e, hσe⟩ ∨ MapRel M'.α M'.σ x ⟨M.σ (M.α e), hσαe⟩ := fun x ↦ by
    let inC (w : M'.D) : Prop :=
      MapRel M'.α M'.σ w ⟨M.σ e, hσe⟩ ∨ MapRel M'.α M'.σ w ⟨M.σ (M.α e), hσαe⟩
    refine (mapRel_iff_of_step (Q := fun u ↦ ∀ hu : P u, inC ⟨u, hu⟩) (fun u v huv ↦ ?_)
      (mapRel_all_of_numComponents_eq_one hplan.1 x.1 (M.σ e))).mpr (fun _ ↦ Or.inl (.refl _)) x.2
    rcases huv with rfl | rfl
    · refine ⟨fun h hv ↦ ?_, fun h hu ↦ ?_⟩
      · have hu : P u := by simpa only [M.α_apply_α] using hαP (M.α u) hv
        have hr : MapRel M'.α M'.σ ⟨M.α u, hv⟩ ⟨u, hu⟩ :=
          .rel _ _ (Or.inl (Subtype.ext (M.α_apply_α u).symm))
        exact (h hu).imp (hr.trans _ _ _) (hr.trans _ _ _)
      · have hr : MapRel M'.α M'.σ ⟨u, hu⟩ ⟨M.α u, hαP u hu⟩ := .rel _ _ (Or.inl rfl)
        exact (h (hαP u hu)).imp (hr.trans _ _ _) (hr.trans _ _ _)
    · refine ⟨fun h hv ↦ ?_, fun h hu ↦ ?_⟩
      · by_cases hu : P u
        · have hr : MapRel M'.α M'.σ ⟨M.σ u, hv⟩ ⟨u, hu⟩ := (mapRel_of_sameCycle
            ((sameCycle_firstReturn_iff M.σ P ⟨u, hu⟩ ⟨M.σ u, hv⟩).mpr ⟨1, rfl⟩)).symm
          exact (h hu).imp (hr.trans _ _ _) (hr.trans _ _ _)
        · rcases (show u = e ∨ u = M.α e by by_contra h'; push Not at h'; exact hu h') with
            h1 | h2
          · exact Or.inl ((show (⟨M.σ u, hv⟩ : M'.D) = ⟨M.σ e, hσe⟩ from
              Subtype.ext (congrArg M.σ h1)) ▸ .refl _)
          · exact Or.inr ((show (⟨M.σ u, hv⟩ : M'.D) = ⟨M.σ (M.α e), hσαe⟩ from
              Subtype.ext (congrArg M.σ h2)) ▸ .refl _)
      · by_cases hv : P (M.σ u)
        · have hr : MapRel M'.α M'.σ ⟨u, hu⟩ ⟨M.σ u, hv⟩ := mapRel_of_sameCycle
            ((sameCycle_firstReturn_iff M.σ P ⟨u, hu⟩ ⟨M.σ u, hv⟩).mpr ⟨1, rfl⟩)
          exact (h hv).imp (hr.trans _ _ _) (hr.trans _ _ _)
        · rcases (show M.σ u = e ∨ M.σ u = M.α e by by_contra h'; push Not at h'; exact hv h')
            with h1 | h2
          · exact Or.inl (mapRel_of_sameCycle ((sameCycle_firstReturn_iff M.σ P ⟨u, hu⟩
              ⟨M.σ e, hσe⟩).mpr ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply, h1]⟩))
          · exact Or.inr (mapRel_of_sameCycle ((sameCycle_firstReturn_iff M.σ P ⟨u, hu⟩
              ⟨M.σ (M.α e), hσαe⟩).mpr ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply, h2]⟩))
  refine ⟨M', Equiv.refl _, hcard, ?_, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · intro ⟨x, hx⟩ h1; change M.φ x = e at h1
    change (firstReturn M.σ P ⟨M.α x, hαP x hx⟩).1 = M.φ (M.α e)
    rw [firstReturn_apply_of_not_mem M.σ (fun h ↦ h.1 h1)
      (by change P (M.σ (M.φ x)); rw [h1]; exact hσe)]
    change M.σ (M.φ x) = M.φ (M.α e); rw [h1, hφ_αe_eq]
  · intro ⟨x, hx⟩ h2; change M.φ x = M.α e at h2
    change (firstReturn M.σ P ⟨M.α x, hαP x hx⟩).1 = M.φ e
    rw [firstReturn_apply_of_not_mem M.σ (fun h ↦ h.2 h2)
      (by change P (M.σ (M.φ x)); rw [h2]; exact hσαe)]
    change M.σ (M.φ x) = M.φ e; rw [h2, hφ_e_eq]
  · intro ⟨x, hx⟩ h1 h2; change (firstReturn M.σ P ⟨M.α x, hαP x hx⟩).1 = M.φ x
    rw [firstReturn_apply_of_mem M.σ (show P (M.φ x) from ⟨h1, h2⟩)]; rfl
  · intro hns
    have hF1 : numCycles φ₁ + 1 = numCycles M.φ := (numCycles_swap_mul M.φ (M.hαf e).symm).2 hns
    have hjoin : MapRel M'.α M'.σ ⟨M.σ (M.α e), hσαe⟩ ⟨M.σ e, hσe⟩ := mapRel_of_φ_sameCycle (by
      have h1 : (firstReturn φ₁ P).SameCycle ⟨M.σ (M.α e), hσαe⟩ ⟨M.σ e, hσe⟩ :=
        (sameCycle_firstReturn_iff φ₁ P ⟨M.σ (M.α e), hσαe⟩ ⟨M.σ e, hσe⟩).mpr
          ((sameCycle_swap_mul_of_not_sameCycle M.φ hns (M.σ (M.α e)) (M.σ e)).mpr
            (Or.inr ⟨Or.inl ⟨-1, by apply M.φ.injective; simp [hφ_e_eq]⟩,
              Or.inr ⟨-1, by apply M.φ.injective; simp [hφ_αe_eq]⟩⟩))
      exact hM'φ.symm ▸ h1)
    have hC1 : numComponents M'.α M'.σ = 1 :=
      numComponents_eq_one_of_reach ⟨M.σ e, hσe⟩ fun x ↦
        (hreach x).elim id fun h ↦ h.trans _ _ _ hjoin
    exact ⟨hC1, by have := hplan.2; omega⟩
  · intro hsc
    have hF1 : numCycles φ₁ = numCycles M.φ + 1 := (numCycles_swap_mul M.φ (M.hαf e).symm).1 hsc
    have hle2 : numComponents M'.α M'.σ ≤ 2 :=
      numComponents_le_two_of_reach (⟨M.σ e, hσe⟩ : M'.D) ⟨M.σ (M.α e), hσαe⟩ hreach
    have heul : 2 * numCycles M'.σ + 2 * numCycles M'.φ ≤
        Fintype.card M'.D + 4 * numComponents M'.α M'.σ := euler_ineq M'.α M'.σ M'.hα2 M'.hαf
    have hpos : 0 < numComponents M'.α M'.σ := numComponents_pos M'.α M'.σ ⟨M.σ e, hσe⟩
    have := hplan.2; omega

/-- Folding a consecutive inverse pair `a, b = M.φ a` on any face of a planar `R`-diagram when
`M.φ b ≠ a` (face length `≥ 3`): yields a strictly smaller planar `R`-diagram where the face of
`a` loses its first two letters (`(faceWord M a).drop 2`), and every surviving face outside
`face(a)` keeps its `faceWord` and `IsRelFace`. -/
lemma fold_drop2_step {M : CMap X} {a : M.D} (hplan : M.IsPlanar)
    (hlbl : M.lbl a = M.lbl (M.φ a)) (hdir : M.dir a = !M.dir (M.φ a))
    (h3 : M.φ (M.φ a) ≠ a) :
    ∃ (M' : CMap X) (d' : M'.D) (κ : M'.D → M.D),
      Function.Injective κ ∧ κ d' = M.φ (M.φ a) ∧ M'.IsPlanar ∧
      Fintype.card M'.D < Fintype.card M.D ∧
      faceWord M' d' = (faceWord M a).drop 2 ∧
      (∀ y : M'.D, ¬ M'.φ.SameCycle d' y →
        ¬ M.φ.SameCycle a (κ y) ∧ faceWord M' y = faceWord M (κ y) ∧
        (IsRelFace R M (κ y) → IsRelFace R M' y)) := by
  classical
  have hab : a ≠ M.φ a := fun h ↦ by
    have := hdir; rw [← h] at this; cases h' : M.dir a <;> simp [h'] at this
  have hspur_drop : ∀ (M₂ : CMap X) (d₂ : M₂.D) (ψ : M₂.D → M.D),
      Function.Injective ψ → ψ d₂ = a → M₂.IsPlanar → Fintype.card M₂.D ≤ Fintype.card M.D →
      M₂.φ d₂ = M₂.α d₂ → (∀ x, ψ (M₂.φ x) = M.φ (ψ x)) →
      (∀ x, faceWord M₂ x = faceWord M (ψ x)) →
      (∀ x y, M₂.φ.SameCycle x y ↔ M.φ.SameCycle (ψ x) (ψ y)) →
      (∀ x, IsRelFace R M (ψ x) → IsRelFace R M₂ x) →
      ∃ (M' : CMap X) (d' : M'.D) (κ : M'.D → M.D),
        Function.Injective κ ∧ κ d' = M.φ (M.φ a) ∧ M'.IsPlanar ∧
        Fintype.card M'.D < Fintype.card M.D ∧ faceWord M' d' = (faceWord M a).drop 2 ∧
        (∀ y : M'.D, ¬ M'.φ.SameCycle d' y →
          ¬ M.φ.SameCycle a (κ y) ∧ faceWord M' y = faceWord M (κ y) ∧
          (IsRelFace R M (κ y) → IsRelFace R M' y)) := by
    intro M₂ d₂ ψ hψ_inj hd₂ hplan₂ hcard₂ hspur₂ hψφ hfw_map hsc_map hrel_back
    have hhab₂ : d₂ ≠ M₂.φ d₂ := fun h ↦ hab (by have := congrArg ψ h; rwa [hψφ, hd₂] at this)
    have h3₂ : M₂.φ (M₂.φ d₂) ≠ d₂ := fun h ↦
      h3 (by have := congrArg ψ h; rwa [hψφ, hψφ, hd₂] at this)
    have hσ₂ : M₂.σ d₂ ≠ d₂ := fun h ↦ h3₂ (by
      change M₂.σ (M₂.α (M₂.φ d₂)) = d₂; rw [hspur₂, M₂.α_apply_α, h])
    obtain ⟨M', eqv₂, hplan', hcard', hφ', hlbl', hdir'⟩ := deleteSpur hplan₂ hspur₂ hσ₂
    let eqv₂' : M'.D ≃ {d : M₂.D // d ≠ d₂ ∧ d ≠ M₂.φ d₂} :=
      eqv₂.trans (Equiv.subtypeEquivRight fun d ↦ by rw [hspur₂])
    have hφ₂' : ∀ z : M'.D, eqv₂' (M'.φ z) =
        firstReturn M₂.φ (fun d ↦ d ≠ d₂ ∧ d ≠ M₂.φ d₂) (eqv₂' z) := fun z ↦ Subtype.ext (by
      have hfr : ∀ (P Q : M₂.D → Prop) (hPQ : P = Q) (w : {d // P d}),
          (firstReturn M₂.φ P w).1 = (firstReturn M₂.φ Q ⟨w.1, hPQ ▸ w.2⟩).1 := by
        rintro P _ rfl _; rfl
      exact (congrArg Subtype.val (hφ' z)).trans
        (hfr _ _ (funext fun d ↦ by rw [hspur₂]) (eqv₂ z)))
    have hdrop₂ := faceWord_firstReturn_drop2 (R := R) hhab₂ eqv₂' hφ₂' hlbl' hdir'
    have hP2₂ : M₂.φ (M₂.φ d₂) ≠ d₂ ∧ M₂.φ (M₂.φ d₂) ≠ M₂.φ d₂ :=
      ⟨h3₂, fun h ↦ hhab₂ (M₂.φ.injective h).symm⟩
    let d' : M'.D := eqv₂'.symm ⟨M₂.φ (M₂.φ d₂), hP2₂⟩
    let κ : M'.D → M.D := fun z ↦ ψ (eqv₂' z).1
    refine ⟨M', d', κ, hψ_inj.comp (Subtype.val_injective.comp eqv₂'.injective),
      by simp only [κ, d', Equiv.apply_symm_apply, hψφ, hd₂], hplan', by omega,
      by rw [hdrop₂.2.2 h3₂, hfw_map d₂, hd₂], fun y hy ↦ ?_⟩
    have hnot₂ : ¬ M₂.φ.SameCycle d₂ (eqv₂' y).1 := fun hs ↦ hy ((hdrop₂.1 d' y).mpr (by
      have h2 : M₂.φ.SameCycle d₂ (M₂.φ (M₂.φ d₂)) := ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply]⟩
      simpa [d'] using h2.symm.trans hs))
    have hnot : ¬ M.φ.SameCycle a (κ y) := fun hs ↦
      hnot₂ ((hsc_map d₂ (eqv₂' y).1).mpr (by simpa only [hd₂] using hs))
    have hdp := hdrop₂.2.1 y hnot₂
    exact ⟨hnot, hdp.1.trans (hfw_map _), fun hrel ↦ hdp.2 (hrel_back _ hrel)⟩
  by_cases hspur : M.φ a = M.α a
  · exact hspur_drop M a id Function.injective_id rfl hplan le_rfl hspur
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ h ↦ h)
  · obtain ⟨M₁, eqv₁, hcard₁, hα₁, hφ₁, hlbl₁, hdir₁, hgen₁, _⟩ :=
      foldMidMap hplan hspur hlbl hdir
    obtain ⟨M₂, ι, d₂, hι_inj, hd₂, hplan₂, hcard₂, hια, _, hιφ,
      hιfw, _, _, hreach, hmem⟩ := restrict_component_map (R := R) (eqv₁.symm a) hgen₁
    have hspur₂ : M₂.φ d₂ = M₂.α d₂ := hι_inj (by
      rw [hιφ, hια, hd₂]; apply eqv₁.injective; rw [hφ₁, hα₁, Equiv.apply_symm_apply])
    have hψ_inj : Function.Injective (fun z : M₂.D ↦ eqv₁ (ι z)) := eqv₁.injective.comp hι_inj
    have hψφ : ∀ z : M₂.D, eqv₁ (ι (M₂.φ z)) = M.φ (eqv₁ (ι z)) := fun z ↦ by rw [hιφ, hφ₁]
    have hpow := pow_conj M₂.φ M.φ (fun z ↦ eqv₁ (ι z)) hψφ
    have hsc_map : ∀ u v : M₂.D, M₂.φ.SameCycle u v ↔ M.φ.SameCycle (eqv₁ (ι u)) (eqv₁ (ι v)) :=
      fun u v ↦ ⟨fun h ↦ by obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq; exact ⟨(k : ℕ), by simp [hpow]⟩,
        fun h ↦ by
          obtain ⟨k, hk⟩ := h.exists_nat_pow_eq; refine ⟨(k : ℕ), hψ_inj ?_⟩
          change eqv₁ (ι ((M₂.φ ^ (k : ℤ)) u)) = eqv₁ (ι v); rw [zpow_natCast, hpow, hk]⟩
    have hfw_map : ∀ z : M₂.D, faceWord M₂ z = faceWord M (eqv₁ (ι z)) := fun z ↦
      (hιfw z).trans (faceWord_eq_of_orbit_map (M₁ := M₁) (M₂ := M) eqv₁ eqv₁.injective (ι z)
        (fun e _ ↦ hφ₁ e) (fun e _ ↦ (hlbl₁ e).symm) (fun e _ ↦ (hdir₁ e).symm)).symm
    refine hspur_drop M₂ d₂ (fun z ↦ eqv₁ (ι z)) hψ_inj (by rw [hd₂, Equiv.apply_symm_apply])
      hplan₂ (hcard₂.trans (le_of_eq hcard₁)) hspur₂ hψφ hfw_map
      hsc_map fun y ⟨s, hys, p, q, hpq, hfws⟩ ↦ ?_
    obtain ⟨k, hk⟩ := hys.exists_nat_pow_eq
    obtain ⟨s₂, hs₂⟩ := hreach (eqv₁.symm s) ((hmem y).trans _ _ _ (mapRel_of_φ_sameCycle
      ⟨(k : ℕ), eqv₁.injective (by
        rw [zpow_natCast, pow_conj M₁.φ M.φ eqv₁ hφ₁, Equiv.apply_symm_apply]; exact hk)⟩))
    exact ⟨s₂, (hsc_map _ s₂).mpr (by rw [hs₂, Equiv.apply_symm_apply]; exact hys),
      p, q, hpq, (hfw_map s₂).trans (by rw [hs₂, Equiv.apply_symm_apply]; exact hfws)⟩

/-- One linear free-reduction step `FreeGroup.Red.Step` on the outer face of a planar `R`-diagram
yielding a strictly smaller planar `R`-diagram (provided the reduced word is nonempty). -/
private lemma reduce_outer_step {M : CMap X} {d₀ : M.D} (hM : IsRelDiagram R M d₀)
    {W' : List (X × Bool)} (hstep : FreeGroup.Red.Step (faceWord M d₀) W') (hne : W' ≠ []) :
    ∃ (M' : CMap X) (d₀' : M'.D), IsRelDiagram R M' d₀' ∧ faceWord M' d₀' = W' ∧
      Fintype.card M'.D < Fintype.card M.D := by
  classical
  generalize hW : faceWord M d₀ = W at hstep
  cases hstep with
  | @not pre suf x b =>
    have hrot_pre : faceWord M ((M.φ ^ pre.length) d₀) = (x, b) :: (x, !b) :: (suf ++ pre) := by
      have h := faceWord_rotate M d₀ pre.length
      rw [hW, List.rotate_append_length_eq] at h; simpa only [List.cons_append] using h
    set a := (M.φ ^ pre.length) d₀
    have hlen_a : cycleLen M.φ a = suf.length + pre.length + 2 := by
      have := congrArg List.length hrot_pre; rw [faceWord_length] at this
      simp only [List.length_cons, List.length_append] at this; omega
    have hsp_pos : 0 < suf.length + pre.length := by
      have h := List.length_pos_of_ne_nil hne; rw [List.length_append] at h; omega
    have ha0 : (M.lbl a, M.dir a) = (x, b) := by
      simpa [hrot_pre] using (faceWord_getElem M a 0 (by rw [faceWord_length]; omega)).symm
    have ha1 : (M.lbl (M.φ a), M.dir (M.φ a)) = (x, !b) := by
      simpa [hrot_pre] using (faceWord_getElem M a 1 (by rw [faceWord_length]; omega)).symm
    have h3 : M.φ (M.φ a) ≠ a := fun h ↦
      pow_ne_of_lt_cycleLen M.φ a (by omega) (show 2 < cycleLen M.φ a by omega)
        (by rw [pow_two, Equiv.Perm.mul_apply]; exact h)
    obtain ⟨M', d₁, κ, _, _, hplan', hcard', hfw', hother⟩ :=
      fold_drop2_step (R := R) hM.1 (by rw [(Prod.mk.inj ha0).1, (Prod.mk.inj ha1).1])
        (by rw [(Prod.mk.inj ha0).2, (Prod.mk.inj ha1).2]; cases b <;> rfl) h3
    refine ⟨M', (M'.φ ^ suf.length) d₁, ⟨hplan', fun y hy ↦ ?_⟩, ?_, hcard'⟩
    · have hsc_d1 : M'.φ.SameCycle d₁ ((M'.φ ^ suf.length) d₁) := ⟨(suf.length : ℕ), by simp⟩
      have hda : M.φ.SameCycle d₀ a := ⟨(pre.length : ℕ), by simp [a]⟩
      have ⟨hnot, _, hrel⟩ := hother y fun hs ↦ hy (hsc_d1.symm.trans hs)
      exact hrel (hM.2 (κ y) fun hs ↦ hnot (hda.symm.trans hs))
    · rw [faceWord_rotate, hfw', hrot_pre]; exact List.rotate_append_length_eq suf pre

/-- Any nonempty freely-reduced word `W₀` with `FreeGroup.mk W₀ ∈ normalClosure (groupRels R)` is
the exact outer `faceWord` of a planar `R`-diagram `(M, d₀)`. -/
lemma exists_relDiagram_of_mem_normalClosure [DecidableEq X] {W₀ : List (X × Bool)}
    (hne : W₀ ≠ []) (hred : FreeGroup.reduce W₀ = W₀)
    (hmem : FreeGroup.mk W₀ ∈ Subgroup.normalClosure (SemigroupPresentation.groupRels R)) :
    ∃ (M : CMap X) (d₀ : M.D), IsRelDiagram R M d₀ ∧ faceWord M d₀ = W₀ := by
  have hne1 : FreeGroup.mk W₀ ≠ 1 := fun h ↦ by
    have := FreeGroup.reduce.sound h; rw [hred] at this; exact hne this
  rcases exists_raw_relDiagram hmem with h1 | ⟨M, d₀, hM, hmk⟩
  · exact False.elim (hne1 h1)
  · have hredW : FreeGroup.Red (faceWord M d₀) W₀ :=
      ((FreeGroup.reduce.sound hmk).trans hred) ▸ FreeGroup.reduce.red
    suffices h : ∀ W₁ W₂ : List (X × Bool), FreeGroup.Red W₁ W₂ → W₂ ≠ [] →
        ∀ (M' : CMap X) (d' : M'.D), IsRelDiagram R M' d' → faceWord M' d' = W₁ →
        ∃ (M₂ : CMap X) (d₂ : M₂.D), IsRelDiagram R M₂ d₂ ∧ faceWord M₂ d₂ = W₂ from
      h (faceWord M d₀) W₀ hredW hne M d₀ hM rfl
    intro W₁ W₂ hRW; induction hRW with
    | refl => intro _ M' d' hM' hfw; exact ⟨M', d', hM', hfw⟩
    | @tail L₁ L₂ _ hst ih =>
      intro hL₂ M' d' hM' hfw
      obtain ⟨M₁, d₁, hM₁, hfw₁⟩ := ih (by cases hst with | not => simp) M' d' hM' hfw
      obtain ⟨M₂, d₂, hM₂, hfw₂, _⟩ := reduce_outer_step hM₁ (hfw₁ ▸ hst) hL₂
      exact ⟨M₂, d₂, hM₂, hfw₂⟩

end Surgery

end PresentedSemigroup.PlanarMap
