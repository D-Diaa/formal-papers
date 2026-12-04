module

public import PaperLib.KnotTheory.GaussCode.FreeKnot.Basic

/-!
# Reidemeister Moves and Gaussian Parity Invariance for Free Knots

Combinatorial theory of the three Reidemeister moves (R1, R2, R3) on linear free-knot chord
diagrams (`TauCeti.PerfectMatching (Fin (2 * n))`) and their fundamental Gaussian chord-parity
and chord-linking invariance properties:

1. **First Reidemeister move (`PaperLib.KnotTheory.R1Step`)**: inserting or deleting an isolated
   adjacent chord `{k, k + 1}` (not crossing infinity). Every R1 chord is even, unlinked with all
   surviving chords, and preserves pairwise linking, chord parity, and endpoint parity modulo `2`
   of all surviving chords.
2. **Second Reidemeister move (`PaperLib.KnotTheory.R2Step`)**: inserting or deleting a parallel or
   antiparallel pair of adjacent chords connecting disjoint adjacent pairs `{u, u + 1}` and
   `{v, v + 1}`. The two cancelled chords always have the same parity, every surviving chord links
   with one iff it links with the other, and all surviving chords preserve linking, parity, and
   endpoint parity modulo `2`.
3. **Third Reidemeister move (`PaperLib.KnotTheory.R3Step`)**: reversing all three
   pairwise-disjoint adjacent visit pairs `{i, i + 1}`, `{j, j + 1}`, `{k, k + 1}` of a
   three-chord triangle across all eight strand-orientation combinations. Every chord preserves
   its parity across the move, the three active chords are either all even or two odd and one
   even, every outside chord preserves linking with all chords, and every pair of distinct active
   chords flips its pairwise linking.

## Main declarations

* `PaperLib.KnotTheory.LongFreeKnotDiagram`, `PaperLib.KnotTheory.LongFreeKnotDiagram.empty`,
  `PaperLib.KnotTheory.LongFreeKnotDiagram.append`,
  `PaperLib.KnotTheory.LongFreeKnotDiagram.reverse`,
  `PaperLib.KnotTheory.LongFreeKnotDiagram.cyclicShift`,
  `PaperLib.KnotTheory.LongFreeKnotDiagram.reverse_append`.
* `PaperLib.KnotTheory.r1Emb`, `PaperLib.KnotTheory.R1Step`,
  `PaperLib.KnotTheory.r1Step_iff_forgetPair`, `PaperLib.KnotTheory.isEvenChord_of_val_succ`,
  `PaperLib.KnotTheory.not_chordLinked_r1Emb`, `PaperLib.KnotTheory.chordLinked_r1Emb_iff`,
  `PaperLib.KnotTheory.isOddChord_r1Emb_iff`.
* `PaperLib.KnotTheory.r2Emb`, `PaperLib.KnotTheory.R2Step`,
  `PaperLib.KnotTheory.r2Step_iff_forgetPair`, `PaperLib.KnotTheory.isOddChord_r2_pair_iff`,
  `PaperLib.KnotTheory.chordLinked_r2_pair_r2Emb_iff`,
  `PaperLib.KnotTheory.chordLinked_r2Emb_iff`, `PaperLib.KnotTheory.isOddChord_r2Emb_iff`.
* `PaperLib.KnotTheory.r3Perm`, `PaperLib.KnotTheory.R3Step`, `PaperLib.KnotTheory.R3Step.symm`,
  `PaperLib.KnotTheory.isOddChord_r3Perm_iff`, `PaperLib.KnotTheory.r3_active_parity_dichotomy`,
  `PaperLib.KnotTheory.chordLinked_r3Perm_of_not_mem`,
  `PaperLib.KnotTheory.chordLinked_r3Perm_active`.
-/

public section

namespace PaperLib.KnotTheory

open TauCeti FreeKnotMatching

/-- Graded carrier of oriented long free-knot chord diagrams (`n` crossings paired along the
oriented linear order `Fin (2 * n)`). -/
abbrev LongFreeKnotDiagram : Type := Σ n : ℕ, PerfectMatching (Fin (2 * n))

namespace LongFreeKnotDiagram

/-- The empty (`0`-crossing) long free-knot chord diagram. -/
def empty : LongFreeKnotDiagram := ⟨0, FreeKnotMatching.empty⟩

theorem empty_eq : empty = ⟨0, FreeKnotMatching.empty⟩ := by rfl

/-- Linear concatenation (connected sum) of two long free-knot chord diagrams. -/
def append (d₁ d₂ : LongFreeKnotDiagram) : LongFreeKnotDiagram :=
  ⟨d₁.1 + d₂.1, FreeKnotMatching.append d₁.2 d₂.2⟩

@[simp]
theorem append_mk {n m : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) :
    append ⟨n, p⟩ ⟨m, q⟩ = ⟨n + m, FreeKnotMatching.append p q⟩ := by rfl

/-- Orientation reversal of a long free-knot chord diagram. -/
def reverse (d : LongFreeKnotDiagram) : LongFreeKnotDiagram :=
  ⟨d.1, FreeKnotMatching.reverse d.2⟩

@[simp]
theorem reverse_mk {n : ℕ} (p : PerfectMatching (Fin (2 * n))) :
    reverse ⟨n, p⟩ = ⟨n, FreeKnotMatching.reverse p⟩ := by rfl

/-- Forward cyclic shift of a long free-knot chord diagram. -/
def cyclicShift (d : LongFreeKnotDiagram) : LongFreeKnotDiagram :=
  ⟨d.1, d.2.cyclicShift⟩

@[simp]
theorem cyclicShift_mk {n : ℕ} (p : PerfectMatching (Fin (2 * n))) :
    cyclicShift ⟨n, p⟩ = ⟨n, p.cyclicShift⟩ := by rfl

@[simp]
theorem empty_append (d : LongFreeKnotDiagram) : empty.append d = d :=
  FreeKnotMatching.sigma_empty_append d.2

@[simp]
theorem append_empty (d : LongFreeKnotDiagram) : d.append empty = d :=
  FreeKnotMatching.sigma_append_empty d.2

theorem append_assoc (d₁ d₂ d₃ : LongFreeKnotDiagram) :
    (d₁.append d₂).append d₃ = d₁.append (d₂.append d₃) :=
  FreeKnotMatching.sigma_append_assoc d₁.2 d₂.2 d₃.2

@[simp]
theorem reverse_reverse (d : LongFreeKnotDiagram) : d.reverse.reverse = d := by
  rcases d with ⟨n, p⟩
  simp [reverse]

private theorem sigma_mk_eq_of_val {a b : ℕ} (h : a = b)
    {p : PerfectMatching (Fin (2 * a))} {q : PerfectMatching (Fin (2 * b))}
    (hval : ∀ k : Fin (2 * a), (p.val k).val = (q.val (Fin.cast (by omega) k)).val) :
    (⟨a, p⟩ : LongFreeKnotDiagram) = ⟨b, q⟩ := by
  subst h
  congr 1
  exact Subtype.ext (Equiv.ext fun k ↦ Fin.ext (hval k))

/-- Reversing the concatenation of two long diagrams swaps their order and reverses each factor. -/
theorem reverse_append (d₁ d₂ : LongFreeKnotDiagram) :
    (d₁.append d₂).reverse = d₂.reverse.append d₁.reverse := by
  rcases d₁ with ⟨n, p⟩
  rcases d₂ with ⟨m, q⟩
  refine sigma_mk_eq_of_val (Nat.add_comm n m) fun k ↦ ?_
  dsimp only [append, reverse]
  obtain ⟨j | i, hj⟩ :=
    (BasedOrientedGaussCode.visitAppendEquiv m n).surjective (Fin.cast (by omega) k)
  · have hkval : k.val = j.val := by
      have := congrArg Fin.val hj
      simpa using this.symm
    have hrev_k : Fin.rev k = BasedOrientedGaussCode.visitAppendEquiv n m (.inr (Fin.rev j)) := by
      apply Fin.ext
      simp only [Fin.val_rev, BasedOrientedGaussCode.visitAppendEquiv_apply_inr_val, hkval]
      omega
    rw [FreeKnotMatching.reverse_val_apply, hrev_k, FreeKnotMatching.append_val_inr, ← hj,
      FreeKnotMatching.append_val_inl, FreeKnotMatching.reverse_val_apply]
    simp only [Fin.val_rev, BasedOrientedGaussCode.visitAppendEquiv_apply_inr_val,
      BasedOrientedGaussCode.visitAppendEquiv_apply_inl_val]
    omega
  · have hkval : k.val = 2 * m + i.val := by
      have := congrArg Fin.val hj
      simpa using this.symm
    have hrev_k : Fin.rev k = BasedOrientedGaussCode.visitAppendEquiv n m (.inl (Fin.rev i)) := by
      apply Fin.ext
      simp only [Fin.val_rev, BasedOrientedGaussCode.visitAppendEquiv_apply_inl_val, hkval]
      omega
    rw [FreeKnotMatching.reverse_val_apply, hrev_k, FreeKnotMatching.append_val_inl, ← hj,
      FreeKnotMatching.append_val_inr, FreeKnotMatching.reverse_val_apply]
    simp only [Fin.val_rev, BasedOrientedGaussCode.visitAppendEquiv_apply_inl_val,
      BasedOrientedGaussCode.visitAppendEquiv_apply_inr_val]
    omega

end LongFreeKnotDiagram

/-! ### 1. First Reidemeister Move (R1) -/

section Reidemeister1

/-- Order-preserving embedding `Fin (2 * n) ↪o Fin (2 * (n + 1))` skipping the adjacent pair
`{k, k + 1}` (for `k + 1 < 2 * (n + 1)`). -/
def r1Emb (n k : ℕ) : Fin (2 * n) ↪o Fin (2 * (n + 1)) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ if i.val < k then ⟨i.val, by omega⟩ else ⟨i.val + 2, by omega⟩)
    (fun i j hij ↦ by
      rw [Fin.lt_def] at hij
      dsimp only
      split_ifs <;> simp only [Fin.lt_def] <;> omega)

@[simp]
theorem r1Emb_val (n k : ℕ) (i : Fin (2 * n)) :
    (r1Emb n k i).val = if i.val < k then i.val else i.val + 2 := by
  change (if i.val < k then (⟨i.val, by omega⟩ : Fin (2 * (n + 1)))
    else ⟨i.val + 2, by omega⟩).val = _
  split_ifs <;> rfl

theorem r1Emb_mod_two (n k : ℕ) (i : Fin (2 * n)) :
    (r1Emb n k i).val % 2 = i.val % 2 := by
  rw [r1Emb_val]
  split_ifs <;> omega

theorem r1Emb_ne_left (n k : ℕ) (hk : k + 1 < 2 * (n + 1)) (i : Fin (2 * n)) :
    r1Emb n k i ≠ ⟨k, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  rw [r1Emb_val] at hv
  dsimp only at hv
  split_ifs at hv <;> omega

theorem r1Emb_ne_right (n k : ℕ) (hk : k + 1 < 2 * (n + 1)) (i : Fin (2 * n)) :
    r1Emb n k i ≠ ⟨k + 1, hk⟩ := by
  intro h
  have hv := congrArg Fin.val h
  rw [r1Emb_val] at hv
  dsimp only at hv
  split_ifs at hv <;> omega

/-- The range of `r1Emb n k` is the complement of `{k, k + 1}` in `Fin (2 * (n + 1))`. -/
theorem mem_range_r1Emb_iff (n k : ℕ) (hk : k + 1 < 2 * (n + 1)) (x : Fin (2 * (n + 1))) :
    x ∈ Set.range (r1Emb n k) ↔ x ≠ ⟨k, by omega⟩ ∧ x ≠ ⟨k + 1, hk⟩ := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨r1Emb_ne_left n k hk i, r1Emb_ne_right n k hk i⟩
  · rintro ⟨h₁, h₂⟩
    have hx₁ : x.val ≠ k := fun h ↦ h₁ (Fin.ext h)
    have hx₂ : x.val ≠ k + 1 := fun h ↦ h₂ (Fin.ext h)
    by_cases hlt : x.val < k
    · refine ⟨⟨x.val, by omega⟩, Fin.ext ?_⟩
      rw [r1Emb_val]; simp [hlt]
    · refine ⟨⟨x.val - 2, by omega⟩, Fin.ext ?_⟩
      rw [r1Emb_val]
      have hge : ¬ x.val - 2 < k := by omega
      simp [hge]; omega

/-- When `q` pairs `k` with `k + 1`, the complement order embedding `q.complPairOrderEmb ⟨k, _⟩`
coincides with `r1Emb n k`. -/
theorem complPairOrderEmb_eq_r1Emb {n k : ℕ} (hk : k + 1 < 2 * (n + 1))
    {q : PerfectMatching (Fin (2 * (n + 1)))} (hq : q.val ⟨k, by omega⟩ = ⟨k + 1, hk⟩) :
    q.complPairOrderEmb ⟨k, by omega⟩ = r1Emb n k := by
  ext i
  have hrange :
      Set.range (q.complPairOrderEmb ⟨k, by omega⟩) = Set.range (r1Emb n k) := by
    ext x
    rw [mem_range_r1Emb_iff n k hk]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨q.complPairOrderEmb_ne_self _ j, hq ▸ q.complPairOrderEmb_ne_partner _ j⟩
    · rintro ⟨h₁, h₂⟩
      have hmem : x ∈ ({⟨k, by omega⟩, q.val ⟨k, by omega⟩}ᶜ : Finset (Fin (2 * (n + 1)))) := by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, hq]
        exact ⟨h₁, h₂⟩
      refine ⟨(q.complPairOrderIso ⟨k, by omega⟩).symm ⟨x, hmem⟩, ?_⟩
      rw [← q.coe_complPairOrderIso, OrderIso.apply_symm_apply]
  have hfun :
      (q.complPairOrderEmb ⟨k, by omega⟩ : Fin (2 * n) → Fin (2 * (n + 1))) = r1Emb n k :=
    ((q.complPairOrderEmb ⟨k, by omega⟩).strictMono.range_inj_of_wellFoundedLT
      (r1Emb n k).strictMono).mp hrange
  exact congrArg Fin.val (congrFun hfun i)

/-- Elementary first Reidemeister move inserting an isolated adjacent chord `{k, k + 1}` (not
crossing infinity) into `p` to obtain `q`. -/
def R1Step {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * (n + 1)))) : Prop :=
  ∃ (k : ℕ) (hk : k + 1 < 2 * (n + 1)),
    q.val ⟨k, by omega⟩ = ⟨k + 1, hk⟩ ∧
      ∀ i : Fin (2 * n), q.val (r1Emb n k i) = r1Emb n k (p.val i)

theorem r1Step_def {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * (n + 1)))) :
    R1Step p q ↔
      ∃ (k : ℕ) (hk : k + 1 < 2 * (n + 1)),
        q.val ⟨k, by omega⟩ = ⟨k + 1, hk⟩ ∧
          ∀ i : Fin (2 * n), q.val (r1Emb n k i) = r1Emb n k (p.val i) :=
  Iff.rfl

/-- Characterization of `R1Step` via `TauCeti.PerfectMatching.forgetPair`. -/
theorem r1Step_iff_forgetPair {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * (n + 1)))) :
    R1Step p q ↔
      ∃ (k : ℕ) (hk : k + 1 < 2 * (n + 1)),
        q.val ⟨k, by omega⟩ = ⟨k + 1, hk⟩ ∧ q.forgetPair ⟨k, by omega⟩ = p := by
  constructor
  · rintro ⟨k, hk, hpair, hcomm⟩
    refine ⟨k, hk, hpair, Subtype.ext (Equiv.ext fun i ↦ ?_)⟩
    apply (r1Emb n k).injective
    rw [← complPairOrderEmb_eq_r1Emb hk hpair, q.complPairOrderEmb_forgetPair_val,
      complPairOrderEmb_eq_r1Emb hk hpair, hcomm]
  · rintro ⟨k, hk, hpair, rfl⟩
    refine ⟨k, hk, hpair, fun i ↦ ?_⟩
    rw [← complPairOrderEmb_eq_r1Emb hk hpair, q.complPairOrderEmb_forgetPair_val]

/-- Every chord taking part in a first Reidemeister move (an adjacent pair `{k, k + 1}`) is even. -/
theorem isEvenChord_of_val_succ {n k : ℕ} (hk : k + 1 < 2 * (n + 1))
    {q : PerfectMatching (Fin (2 * (n + 1)))} (hq : q.val ⟨k, by omega⟩ = ⟨k + 1, hk⟩) :
    IsEvenChord q ⟨k, by omega⟩ := by
  rw [isEvenChord_iff_mod_two_ne, hq]
  dsimp only
  omega

/-- The isolated adjacent chord `{k, k + 1}` of an R1 move is unlinked with every surviving
chord. -/
theorem not_chordLinked_r1Emb {n k : ℕ} (hk : k + 1 < 2 * (n + 1))
    {q : PerfectMatching (Fin (2 * (n + 1)))} (hq : q.val ⟨k, by omega⟩ = ⟨k + 1, hk⟩)
    (i : Fin (2 * n)) : ¬ ChordLinked q ⟨k, by omega⟩ (r1Emb n k i) := by
  rw [chordLinked_iff_card_filter_Ioo_eq_one, hq]
  have hmin : min (⟨k, by omega⟩ : Fin (2 * (n + 1))) ⟨k + 1, hk⟩ = ⟨k, by omega⟩ :=
    min_eq_left (Fin.le_def.mpr (show k ≤ k + 1 by omega))
  have hmax : max (⟨k, by omega⟩ : Fin (2 * (n + 1))) ⟨k + 1, hk⟩ = ⟨k + 1, hk⟩ :=
    max_eq_right (Fin.le_def.mpr (show k ≤ k + 1 by omega))
  rw [hmin, hmax]
  have hempty :
      ({x : Fin (2 * (n + 1)) | (⟨k, by omega⟩ : Fin (2 * (n + 1))) < x ∧
          x < ⟨k + 1, hk⟩ ∧ chordOf q x = chordOf q (r1Emb n k i)} :
          Finset (Fin (2 * (n + 1)))) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and, Fin.lt_def]
    intro h1 h2
    omega
  rw [hempty, Finset.card_empty]
  decide

private lemma chordLinked_orderEmb_congr {a b : ℕ} {p : PerfectMatching (Fin (2 * a))}
    {q : PerfectMatching (Fin (2 * b))} (e : Fin (2 * a) ↪o Fin (2 * b))
    (hval : ∀ x, q.val (e x) = e (p.val x)) (i j : Fin (2 * a)) :
    ChordLinked q (e i) (e j) ↔ ChordLinked p i j := by
  have hmin (x : Fin (2 * a)) : min (e x) (q.val (e x)) = e (min x (p.val x)) := by
    rw [hval x]; exact e.monotone.map_min.symm
  have hmax (x : Fin (2 * a)) : max (e x) (q.val (e x)) = e (max x (p.val x)) := by
    rw [hval x]; exact e.monotone.map_max.symm
  simp only [chordLinked_def, hmin, hmax, e.lt_iff_lt]

/-- Surviving chords under an R1 move preserve pairwise linking. -/
theorem chordLinked_r1Emb_iff {n k : ℕ}
    {p : PerfectMatching (Fin (2 * n))} {q : PerfectMatching (Fin (2 * (n + 1)))}
    (hcomm : ∀ i : Fin (2 * n), q.val (r1Emb n k i) = r1Emb n k (p.val i))
    (i j : Fin (2 * n)) :
    ChordLinked q (r1Emb n k i) (r1Emb n k j) ↔ ChordLinked p i j :=
  chordLinked_orderEmb_congr (r1Emb n k) hcomm i j

/-- Surviving chords under an R1 move preserve chord oddness. -/
theorem isOddChord_r1Emb_iff {n k : ℕ}
    {p : PerfectMatching (Fin (2 * n))} {q : PerfectMatching (Fin (2 * (n + 1)))}
    (hcomm : ∀ i : Fin (2 * n), q.val (r1Emb n k i) = r1Emb n k (p.val i))
    (i : Fin (2 * n)) :
    IsOddChord q (r1Emb n k i) ↔ IsOddChord p i := by
  rw [isOddChord_iff_mod_two_eq, isOddChord_iff_mod_two_eq,
    hcomm, r1Emb_mod_two, r1Emb_mod_two]

/-- Surviving chords under an R1 move preserve chord evenness. -/
theorem isEvenChord_r1Emb_iff {n k : ℕ}
    {p : PerfectMatching (Fin (2 * n))} {q : PerfectMatching (Fin (2 * (n + 1)))}
    (hcomm : ∀ i : Fin (2 * n), q.val (r1Emb n k i) = r1Emb n k (p.val i))
    (i : Fin (2 * n)) :
    IsEvenChord q (r1Emb n k i) ↔ IsEvenChord p i := by
  rw [isEvenChord_iff_not_isOddChord, isEvenChord_iff_not_isOddChord,
    isOddChord_r1Emb_iff hcomm]

end Reidemeister1

/-! ### 2. Second Reidemeister Move (R2) -/

section Reidemeister2

/-- Order-preserving embedding `Fin (2 * n) ↪o Fin (2 * (n + 2))` skipping the two disjoint
adjacent pairs `{u, u + 1}` and `{v, v + 1}` (for `u + 1 < v` and `v + 1 < 2 * (n + 2)`). -/
def r2Emb (n u v : ℕ) : Fin (2 * n) ↪o Fin (2 * (n + 2)) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦
      if i.val < u then ⟨i.val, by omega⟩
      else if i.val + 2 < v then ⟨i.val + 2, by omega⟩
      else ⟨i.val + 4, by omega⟩)
    (fun i j hij ↦ by
      rw [Fin.lt_def] at hij
      dsimp only
      split_ifs <;> simp only [Fin.lt_def] <;> omega)

@[simp]
theorem r2Emb_val (n u v : ℕ) (i : Fin (2 * n)) :
    (r2Emb n u v i).val =
      if i.val < u then i.val else if i.val + 2 < v then i.val + 2 else i.val + 4 := by
  change (if i.val < u then (⟨i.val, by omega⟩ : Fin (2 * (n + 2)))
    else if i.val + 2 < v then ⟨i.val + 2, by omega⟩ else ⟨i.val + 4, by omega⟩).val = _
  split_ifs <;> rfl

theorem r2Emb_mod_two (n u v : ℕ) (i : Fin (2 * n)) :
    (r2Emb n u v i).val % 2 = i.val % 2 := by
  rw [r2Emb_val]
  split_ifs <;> omega

theorem r2Emb_ne_u0 (n u v : ℕ) (huv : u + 1 < v) (hv : v + 1 < 2 * (n + 2)) (i : Fin (2 * n)) :
    r2Emb n u v i ≠ ⟨u, by omega⟩ := by
  intro h; have := congrArg Fin.val h; rw [r2Emb_val] at this; dsimp at this
  split_ifs at this <;> omega

theorem r2Emb_ne_u1 (n u v : ℕ) (huv : u + 1 < v) (hv : v + 1 < 2 * (n + 2)) (i : Fin (2 * n)) :
    r2Emb n u v i ≠ ⟨u + 1, by omega⟩ := by
  intro h; have := congrArg Fin.val h; rw [r2Emb_val] at this; dsimp at this
  split_ifs at this <;> omega

theorem r2Emb_ne_v0 (n u v : ℕ) (huv : u + 1 < v) (hv : v + 1 < 2 * (n + 2)) (i : Fin (2 * n)) :
    r2Emb n u v i ≠ ⟨v, by omega⟩ := by
  intro h; have := congrArg Fin.val h; rw [r2Emb_val] at this; dsimp at this
  split_ifs at this <;> omega

theorem r2Emb_ne_v1 (n u v : ℕ) (huv : u + 1 < v) (hv : v + 1 < 2 * (n + 2)) (i : Fin (2 * n)) :
    r2Emb n u v i ≠ ⟨v + 1, hv⟩ := by
  intro h; have := congrArg Fin.val h; rw [r2Emb_val] at this; dsimp at this
  split_ifs at this <;> omega

/-- The range of `r2Emb` is precisely the complement of `{u, u + 1, v, v + 1}`. -/
theorem mem_range_r2Emb_iff (n u v : ℕ) (huv : u + 1 < v) (hv : v + 1 < 2 * (n + 2))
    (x : Fin (2 * (n + 2))) :
    x ∈ Set.range (r2Emb n u v) ↔
      x ≠ ⟨u, by omega⟩ ∧ x ≠ ⟨u + 1, by omega⟩ ∧ x ≠ ⟨v, by omega⟩ ∧ x ≠ ⟨v + 1, hv⟩ := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨r2Emb_ne_u0 n u v huv hv i, r2Emb_ne_u1 n u v huv hv i,
      r2Emb_ne_v0 n u v huv hv i, r2Emb_ne_v1 n u v huv hv i⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hx1 : x.val ≠ u := fun h ↦ h1 (Fin.ext h)
    have hx2 : x.val ≠ u + 1 := fun h ↦ h2 (Fin.ext h)
    have hx3 : x.val ≠ v := fun h ↦ h3 (Fin.ext h)
    have hx4 : x.val ≠ v + 1 := fun h ↦ h4 (Fin.ext h)
    by_cases hlt1 : x.val < u
    · refine ⟨⟨x.val, by omega⟩, Fin.ext ?_⟩
      rw [r2Emb_val]; simp [hlt1]
    · by_cases hlt2 : x.val < v
      · refine ⟨⟨x.val - 2, by omega⟩, Fin.ext ?_⟩
        rw [r2Emb_val]
        have ha : ¬ x.val - 2 < u := by omega
        have hb : x.val - 2 + 2 < v := by omega
        simp [ha, hb]; omega
      · refine ⟨⟨x.val - 4, by omega⟩, Fin.ext ?_⟩
        rw [r2Emb_val]
        have ha : ¬ x.val - 4 < u := by omega
        have hb : ¬ x.val - 4 + 2 < v := by omega
        simp [ha, hb]; omega

/-- Elementary second Reidemeister move inserting a parallel or antiparallel pair of adjacent
chords connecting `{u, u + 1}` to `{v, v + 1}` (`u + 1 < v`) into `p` to obtain `q`. -/
def R2Step {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * (n + 2)))) : Prop :=
  ∃ (u v : ℕ) (huv : u + 1 < v) (hv : v + 1 < 2 * (n + 2)),
    ((q.val ⟨u, by omega⟩ = ⟨v, by omega⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v + 1, hv⟩) ∨
      (q.val ⟨u, by omega⟩ = ⟨v + 1, hv⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v, by omega⟩)) ∧
      ∀ i : Fin (2 * n), q.val (r2Emb n u v i) = r2Emb n u v (p.val i)

theorem r2Step_def {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * (n + 2)))) :
    R2Step p q ↔
      ∃ (u v : ℕ) (huv : u + 1 < v) (hv : v + 1 < 2 * (n + 2)),
        ((q.val ⟨u, by omega⟩ = ⟨v, by omega⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v + 1, hv⟩) ∨
          (q.val ⟨u, by omega⟩ = ⟨v + 1, hv⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v, by omega⟩)) ∧
          ∀ i : Fin (2 * n), q.val (r2Emb n u v i) = r2Emb n u v (p.val i) :=
  Iff.rfl

private lemma r2_comp_complPairOrderEmb_eq {n u v : ℕ} (huv : u + 1 < v) (hv : v + 1 < 2 * (n + 2))
    {q : PerfectMatching (Fin (2 * (n + 2)))}
    (hpair : (q.val ⟨u, by omega⟩ = ⟨v, by omega⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v + 1, hv⟩) ∨
      (q.val ⟨u, by omega⟩ = ⟨v + 1, hv⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v, by omega⟩)) :
    ((q.forgetPair ⟨u, by omega⟩).complPairOrderEmb ⟨u, by omega⟩).trans
        (q.complPairOrderEmb ⟨u, by omega⟩) =
      r2Emb n u v := by
  let u₀ : Fin (2 * (n + 2)) := ⟨u, by omega⟩
  let u₁ : Fin (2 * (n + 2)) := ⟨u + 1, by omega⟩
  let u' : Fin (2 * (n + 1)) := ⟨u, by omega⟩
  have hcompl_u0 : q.complPairOrderEmb u₀ u' = u₁ := by
    let g : Fin (2 * (n + 1)) → Fin (2 * (n + 2)) := fun i ↦
      if i.val < u then ⟨i.val, by omega⟩
      else if i.val + 1 < (q.val u₀).val then ⟨i.val + 1, by omega⟩
      else ⟨i.val + 2, by omega⟩
    have hqval : (q.val u₀).val = v ∨ (q.val u₀).val = v + 1 := by
      rcases hpair with ⟨h, _⟩ | ⟨h, _⟩
      · left; exact congrArg Fin.val h
      · right; exact congrArg Fin.val h
    have huq : u + 1 < (q.val u₀).val := by rcases hqval with h | h <;> omega
    have hg_mono : StrictMono g := by
      intro i j hij
      rw [Fin.lt_def] at hij
      dsimp only [g]
      split_ifs <;> simp only [Fin.lt_def] <;> omega
    have hrange : Set.range (q.complPairOrderEmb u₀) = Set.range g := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        have h1 : (q.complPairOrderEmb u₀ j).val ≠ u :=
          fun h ↦ q.complPairOrderEmb_ne_self u₀ j (Fin.ext h)
        have h2 : (q.complPairOrderEmb u₀ j).val ≠ (q.val u₀).val :=
          fun h ↦ q.complPairOrderEmb_ne_partner u₀ j (Fin.ext h)
        set y := q.complPairOrderEmb u₀ j
        by_cases hlt1 : y.val < u
        · refine ⟨⟨y.val, by omega⟩, Fin.ext ?_⟩; dsimp only [g]; simp [hlt1]
        · by_cases hlt2 : y.val < (q.val u₀).val
          · refine ⟨⟨y.val - 1, by omega⟩, Fin.ext ?_⟩
            dsimp only [g]
            have ha : ¬ y.val - 1 < u := by omega
            have hb : y.val - 1 + 1 < (q.val u₀).val := by omega
            simp [ha, hb]; omega
          · refine ⟨⟨y.val - 2, by omega⟩, Fin.ext ?_⟩
            dsimp only [g]
            have ha : ¬ y.val - 2 < u := by omega
            have hb : ¬ y.val - 2 + 1 < (q.val u₀).val := by omega
            simp [ha, hb]; omega
      · rintro ⟨i, rfl⟩
        have hgval : (g i).val =
            if i.val < u then i.val
            else if i.val + 1 < (q.val u₀).val then i.val + 1
            else i.val + 2 := by
          dsimp only [g]
          split_ifs <;> rfl
        have hmem : g i ∈ ({u₀, q.val u₀}ᶜ : Finset (Fin (2 * (n + 2)))) := by
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · intro heq
            have hv' : (g i).val = u := congrArg Fin.val heq
            rw [hgval] at hv'
            split_ifs at hv' <;> omega
          · intro heq
            have hv' : (g i).val = (q.val u₀).val := congrArg Fin.val heq
            rw [hgval] at hv'
            split_ifs at hv' <;> omega
        refine ⟨(q.complPairOrderIso u₀).symm ⟨g i, hmem⟩, ?_⟩
        rw [← q.coe_complPairOrderIso, OrderIso.apply_symm_apply]
    have heq := ((q.complPairOrderEmb u₀).strictMono.range_inj_of_wellFoundedLT hg_mono).mp hrange
    rw [congrFun heq u']
    apply Fin.ext
    dsimp only [g, u', u₁]
    simp [huq]
  have hrange2 :
      Set.range (((q.forgetPair u₀).complPairOrderEmb u').trans (q.complPairOrderEmb u₀)) =
        Set.range (r2Emb n u v) := by
    ext x
    rw [mem_range_r2Emb_iff n u v huv hv]
    constructor
    · rintro ⟨i, rfl⟩
      simp only [RelEmbedding.trans_apply]
      have hne1 := q.complPairOrderEmb_ne_self u₀ ((q.forgetPair u₀).complPairOrderEmb u' i)
      have hne2 := q.complPairOrderEmb_ne_partner u₀ ((q.forgetPair u₀).complPairOrderEmb u' i)
      have hne3 : q.complPairOrderEmb u₀ ((q.forgetPair u₀).complPairOrderEmb u' i) ≠ u₁ := by
        rw [← hcompl_u0]
        exact (q.complPairOrderEmb u₀).injective.ne
          ((q.forgetPair u₀).complPairOrderEmb_ne_self u' i)
      have hne4 : q.complPairOrderEmb u₀ ((q.forgetPair u₀).complPairOrderEmb u' i) ≠ q.val u₁ := by
        rw [← hcompl_u0, ← q.complPairOrderEmb_forgetPair_val u₀ u']
        exact (q.complPairOrderEmb u₀).injective.ne
          ((q.forgetPair u₀).complPairOrderEmb_ne_partner u' i)
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨hne1, hne3, ha ▸ hne2, hb ▸ hne4⟩
      · exact ⟨hne1, hne3, hb ▸ hne4, ha ▸ hne2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have hmem1 : x ∈ ({u₀, q.val u₀}ᶜ : Finset (Fin (2 * (n + 2)))) := by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        rcases hpair with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact ⟨h1, ha ▸ h3⟩
        · exact ⟨h1, ha ▸ h4⟩
      let y : Fin (2 * (n + 1)) := (q.complPairOrderIso u₀).symm ⟨x, hmem1⟩
      have hy : q.complPairOrderEmb u₀ y = x := by
        rw [← q.coe_complPairOrderIso, OrderIso.apply_symm_apply]
      have hy1 : y ≠ u' := fun h ↦ h2 (by rw [← hy, h, hcompl_u0])
      have hy2 : y ≠ (q.forgetPair u₀).val u' := by
        intro h
        have hq1 : x = q.val u₁ := by
          rw [← hy, h, q.complPairOrderEmb_forgetPair_val, hcompl_u0]
        rcases hpair with ⟨_, hb⟩ | ⟨_, hb⟩
        · exact h4 (hq1.trans hb)
        · exact h3 (hq1.trans hb)
      have hmem2 : y ∈ ({u', (q.forgetPair u₀).val u'}ᶜ : Finset (Fin (2 * (n + 1)))) := by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hy1, hy2⟩
      refine ⟨((q.forgetPair u₀).complPairOrderIso u').symm ⟨y, hmem2⟩, ?_⟩
      simp only [RelEmbedding.trans_apply]
      rw [← (q.forgetPair u₀).coe_complPairOrderIso, OrderIso.apply_symm_apply, hy]
  have hmono : StrictMono
      ((((q.forgetPair u₀).complPairOrderEmb u').trans (q.complPairOrderEmb u₀)) :
        Fin (2 * n) → Fin (2 * (n + 2))) :=
    (q.complPairOrderEmb u₀).strictMono.comp ((q.forgetPair u₀).complPairOrderEmb u').strictMono
  ext i
  have hfun := (hmono.range_inj_of_wellFoundedLT (r2Emb n u v).strictMono).mp hrange2
  exact congrArg Fin.val (congrFun hfun i)

/-- Characterization of `R2Step` via two applications of `TauCeti.PerfectMatching.forgetPair`. -/
theorem r2Step_iff_forgetPair {n : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * (n + 2)))) :
    R2Step p q ↔
      ∃ (u v : ℕ) (huv : u + 1 < v) (hv : v + 1 < 2 * (n + 2)),
        ((q.val ⟨u, by omega⟩ = ⟨v, by omega⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v + 1, hv⟩) ∨
          (q.val ⟨u, by omega⟩ = ⟨v + 1, hv⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v, by omega⟩)) ∧
          (q.forgetPair ⟨u, by omega⟩).forgetPair ⟨u, by omega⟩ = p := by
  constructor
  · rintro ⟨u, v, huv, hv, hpair, hcomm⟩
    refine ⟨u, v, huv, hv, hpair, Subtype.ext (Equiv.ext fun i ↦ ?_)⟩
    apply (r2Emb n u v).injective
    have hcomp := r2_comp_complPairOrderEmb_eq huv hv hpair
    have hL : r2Emb n u v (((q.forgetPair ⟨u, by omega⟩).forgetPair ⟨u, by omega⟩).val i) =
        q.val (r2Emb n u v i) := by
      rw [← hcomp]
      simp only [RelEmbedding.trans_apply, PerfectMatching.complPairOrderEmb_forgetPair_val]
    exact hL.trans (hcomm i)
  · rintro ⟨u, v, huv, hv, hpair, rfl⟩
    refine ⟨u, v, huv, hv, hpair, fun i ↦ ?_⟩
    rw [← r2_comp_complPairOrderEmb_eq huv hv hpair]
    simp only [RelEmbedding.trans_apply, PerfectMatching.complPairOrderEmb_forgetPair_val]

/-- The two chords cancelled by a second Reidemeister move always have the same parity. -/
theorem isOddChord_r2_pair_iff {n u v : ℕ} (huv : u + 1 < v) (hv : v + 1 < 2 * (n + 2))
    {q : PerfectMatching (Fin (2 * (n + 2)))}
    (hpair : (q.val ⟨u, by omega⟩ = ⟨v, by omega⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v + 1, hv⟩) ∨
      (q.val ⟨u, by omega⟩ = ⟨v + 1, hv⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v, by omega⟩)) :
    IsOddChord q ⟨u, by omega⟩ ↔ IsOddChord q ⟨u + 1, by omega⟩ := by
  rw [isOddChord_iff_mod_two_eq, isOddChord_iff_mod_two_eq]
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> dsimp only <;> omega

/-- Every surviving chord links with the first chord of an R2 pair iff it links with the second. -/
theorem chordLinked_r2_pair_r2Emb_iff {n u v : ℕ} (huv : u + 1 < v) (hv : v + 1 < 2 * (n + 2))
    {p : PerfectMatching (Fin (2 * n))} {q : PerfectMatching (Fin (2 * (n + 2)))}
    (hpair : (q.val ⟨u, by omega⟩ = ⟨v, by omega⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v + 1, hv⟩) ∨
      (q.val ⟨u, by omega⟩ = ⟨v + 1, hv⟩ ∧ q.val ⟨u + 1, by omega⟩ = ⟨v, by omega⟩))
    (hcomm : ∀ i : Fin (2 * n), q.val (r2Emb n u v i) = r2Emb n u v (p.val i))
    (i : Fin (2 * n)) :
    ChordLinked q ⟨u, by omega⟩ (r2Emb n u v i) ↔
      ChordLinked q ⟨u + 1, by omega⟩ (r2Emb n u v i) := by
  let a := min (r2Emb n u v i) (q.val (r2Emb n u v i))
  let b := max (r2Emb n u v i) (q.val (r2Emb n u v i))
  have ha_ne : a ≠ ⟨u, by omega⟩ ∧ a ≠ ⟨u + 1, by omega⟩ ∧ a ≠ ⟨v, by omega⟩ ∧ a ≠ ⟨v + 1, hv⟩ := by
    rw [← mem_range_r2Emb_iff n u v huv hv]
    dsimp only [a]; rw [hcomm]
    rcases min_choice (r2Emb n u v i) (r2Emb n u v (p.val i)) with h | h <;>
      rw [h] <;> exact ⟨_, rfl⟩
  have hb_ne : b ≠ ⟨u, by omega⟩ ∧ b ≠ ⟨u + 1, by omega⟩ ∧ b ≠ ⟨v, by omega⟩ ∧ b ≠ ⟨v + 1, hv⟩ := by
    rw [← mem_range_r2Emb_iff n u v huv hv]
    dsimp only [b]; rw [hcomm]
    rcases max_choice (r2Emb n u v i) (r2Emb n u v (p.val i)) with h | h <;>
      rw [h] <;> exact ⟨_, rfl⟩
  have hav : a.val ≠ u ∧ a.val ≠ u + 1 ∧ a.val ≠ v ∧ a.val ≠ v + 1 :=
    ⟨fun h ↦ ha_ne.1 (Fin.ext h), fun h ↦ ha_ne.2.1 (Fin.ext h),
      fun h ↦ ha_ne.2.2.1 (Fin.ext h), fun h ↦ ha_ne.2.2.2 (Fin.ext h)⟩
  have hbv : b.val ≠ u ∧ b.val ≠ u + 1 ∧ b.val ≠ v ∧ b.val ≠ v + 1 :=
    ⟨fun h ↦ hb_ne.1 (Fin.ext h), fun h ↦ hb_ne.2.1 (Fin.ext h),
      fun h ↦ hb_ne.2.2.1 (Fin.ext h), fun h ↦ hb_ne.2.2.2 (Fin.ext h)⟩
  rw [chordLinked_def, chordLinked_def]
  change ((min ⟨u, _⟩ (q.val ⟨u, _⟩) < a ∧ a < max ⟨u, _⟩ (q.val ⟨u, _⟩) ∧
      max ⟨u, _⟩ (q.val ⟨u, _⟩) < b) ∨
      (a < min ⟨u, _⟩ (q.val ⟨u, _⟩) ∧ min ⟨u, _⟩ (q.val ⟨u, _⟩) < b ∧
        b < max ⟨u, _⟩ (q.val ⟨u, _⟩))) ↔
    ((min ⟨u + 1, _⟩ (q.val ⟨u + 1, _⟩) < a ∧ a < max ⟨u + 1, _⟩ (q.val ⟨u + 1, _⟩) ∧
      max ⟨u + 1, _⟩ (q.val ⟨u + 1, _⟩) < b) ∨
      (a < min ⟨u + 1, _⟩ (q.val ⟨u + 1, _⟩) ∧ min ⟨u + 1, _⟩ (q.val ⟨u + 1, _⟩) < b ∧
        b < max ⟨u + 1, _⟩ (q.val ⟨u + 1, _⟩)))
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [min_eq_left (Fin.le_def.mpr (show u ≤ v by omega)),
      max_eq_right (Fin.le_def.mpr (show u ≤ v by omega)),
      min_eq_left (Fin.le_def.mpr (show u + 1 ≤ v + 1 by omega)),
      max_eq_right (Fin.le_def.mpr (show u + 1 ≤ v + 1 by omega))]
    simp only [Fin.lt_def]; omega
  · rw [min_eq_left (Fin.le_def.mpr (show u ≤ v + 1 by omega)),
      max_eq_right (Fin.le_def.mpr (show u ≤ v + 1 by omega)),
      min_eq_left (Fin.le_def.mpr (show u + 1 ≤ v by omega)),
      max_eq_right (Fin.le_def.mpr (show u + 1 ≤ v by omega))]
    simp only [Fin.lt_def]; omega

/-- Surviving chords under an R2 move preserve pairwise linking. -/
theorem chordLinked_r2Emb_iff {n u v : ℕ}
    {p : PerfectMatching (Fin (2 * n))} {q : PerfectMatching (Fin (2 * (n + 2)))}
    (hcomm : ∀ i : Fin (2 * n), q.val (r2Emb n u v i) = r2Emb n u v (p.val i))
    (i j : Fin (2 * n)) :
    ChordLinked q (r2Emb n u v i) (r2Emb n u v j) ↔ ChordLinked p i j :=
  chordLinked_orderEmb_congr (r2Emb n u v) hcomm i j

/-- Surviving chords under an R2 move preserve chord oddness. -/
theorem isOddChord_r2Emb_iff {n u v : ℕ}
    {p : PerfectMatching (Fin (2 * n))} {q : PerfectMatching (Fin (2 * (n + 2)))}
    (hcomm : ∀ i : Fin (2 * n), q.val (r2Emb n u v i) = r2Emb n u v (p.val i))
    (i : Fin (2 * n)) :
    IsOddChord q (r2Emb n u v i) ↔ IsOddChord p i := by
  rw [isOddChord_iff_mod_two_eq, isOddChord_iff_mod_two_eq,
    hcomm, r2Emb_mod_two, r2Emb_mod_two]

/-- Surviving chords under an R2 move preserve chord evenness. -/
theorem isEvenChord_r2Emb_iff {n u v : ℕ}
    {p : PerfectMatching (Fin (2 * n))} {q : PerfectMatching (Fin (2 * (n + 2)))}
    (hcomm : ∀ i : Fin (2 * n), q.val (r2Emb n u v i) = r2Emb n u v (p.val i))
    (i : Fin (2 * n)) :
    IsEvenChord q (r2Emb n u v i) ↔ IsEvenChord p i := by
  rw [isEvenChord_iff_not_isOddChord, isEvenChord_iff_not_isOddChord,
    isOddChord_r2Emb_iff hcomm]

end Reidemeister2

/-! ### 3. Third Reidemeister Move (R3) -/

section Reidemeister3

/-- The involutive permutation swapping three pairwise-disjoint adjacent visit pairs
`{i, i + 1}`, `{j, j + 1}`, `{k, k + 1}`. -/
def r3Perm {n : ℕ} (i j k : ℕ) (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n) :
    Equiv.Perm (Fin (2 * n)) :=
  Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ *
    Equiv.swap ⟨j, by omega⟩ ⟨j + 1, by omega⟩ *
    Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩

private lemma fin_ne_of_val_ne {m : ℕ} {a b : Fin m} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq ↦ h (congrArg Fin.val heq)

theorem r3Perm_apply_i0 {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n) :
    r3Perm i j k hij hjk hk ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ := by
  simp only [r3Perm, Equiv.Perm.mul_apply]
  have hk_fix : Equiv.swap (⟨k, by omega⟩ : Fin (2 * n)) ⟨k + 1, hk⟩ ⟨i, by omega⟩ =
      ⟨i, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))
  have hj_fix : Equiv.swap (⟨j, by omega⟩ : Fin (2 * n)) ⟨j + 1, by omega⟩ ⟨i, by omega⟩ =
      ⟨i, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))
  rw [hk_fix, hj_fix, Equiv.swap_apply_left]

theorem r3Perm_apply_i1 {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n) :
    r3Perm i j k hij hjk hk ⟨i + 1, by omega⟩ = ⟨i, by omega⟩ := by
  simp only [r3Perm, Equiv.Perm.mul_apply]
  have hk_fix : Equiv.swap (⟨k, by omega⟩ : Fin (2 * n)) ⟨k + 1, hk⟩ ⟨i + 1, by omega⟩ =
      ⟨i + 1, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))
  have hj_fix : Equiv.swap (⟨j, by omega⟩ : Fin (2 * n)) ⟨j + 1, by omega⟩ ⟨i + 1, by omega⟩ =
      ⟨i + 1, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))
  rw [hk_fix, hj_fix, Equiv.swap_apply_right]

theorem r3Perm_apply_j0 {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n) :
    r3Perm i j k hij hjk hk ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
  simp only [r3Perm, Equiv.Perm.mul_apply]
  have hk_fix : Equiv.swap (⟨k, by omega⟩ : Fin (2 * n)) ⟨k + 1, hk⟩ ⟨j, by omega⟩ =
      ⟨j, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))
  rw [hk_fix, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))]

theorem r3Perm_apply_j1 {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n) :
    r3Perm i j k hij hjk hk ⟨j + 1, by omega⟩ = ⟨j, by omega⟩ := by
  simp only [r3Perm, Equiv.Perm.mul_apply]
  have hk_fix : Equiv.swap (⟨k, by omega⟩ : Fin (2 * n)) ⟨k + 1, hk⟩ ⟨j + 1, by omega⟩ =
      ⟨j + 1, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))
  rw [hk_fix, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))]

theorem r3Perm_apply_k0 {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n) :
    r3Perm i j k hij hjk hk ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  simp only [r3Perm, Equiv.Perm.mul_apply]
  have hj_fix : Equiv.swap (⟨j, by omega⟩ : Fin (2 * n)) ⟨j + 1, by omega⟩ ⟨k + 1, hk⟩ =
      ⟨k + 1, hk⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))
  rw [Equiv.swap_apply_left, hj_fix,
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))]

theorem r3Perm_apply_k1 {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n) :
    r3Perm i j k hij hjk hk ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
  simp only [r3Perm, Equiv.Perm.mul_apply]
  have hj_fix : Equiv.swap (⟨j, by omega⟩ : Fin (2 * n)) ⟨j + 1, by omega⟩ ⟨k, by omega⟩ =
      ⟨k, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))
  rw [Equiv.swap_apply_right, hj_fix,
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne (by dsimp; omega))
      (fin_ne_of_val_ne (by dsimp; omega))]

theorem r3Perm_apply_of_not_mem {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hk : k + 1 < 2 * n) {x : Fin (2 * n)}
    (hx : x.val ≠ i ∧ x.val ≠ i + 1 ∧ x.val ≠ j ∧ x.val ≠ j + 1 ∧ x.val ≠ k ∧ x.val ≠ k + 1) :
    r3Perm i j k hij hjk hk x = x := by
  simp only [r3Perm, Equiv.Perm.mul_apply]
  have hk_fix : Equiv.swap (⟨k, by omega⟩ : Fin (2 * n)) ⟨k + 1, hk⟩ x = x :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne hx.2.2.2.2.1) (fin_ne_of_val_ne hx.2.2.2.2.2)
  have hj_fix : Equiv.swap (⟨j, by omega⟩ : Fin (2 * n)) ⟨j + 1, by omega⟩ x = x :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne hx.2.2.1) (fin_ne_of_val_ne hx.2.2.2.1)
  have hi_fix : Equiv.swap (⟨i, by omega⟩ : Fin (2 * n)) ⟨i + 1, by omega⟩ x = x :=
    Equiv.swap_apply_of_ne_of_ne (fin_ne_of_val_ne hx.1) (fin_ne_of_val_ne hx.2.1)
  rw [hk_fix, hj_fix, hi_fix]

@[simp]
theorem r3Perm_apply_apply {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n)
    (x : Fin (2 * n)) :
    r3Perm i j k hij hjk hk (r3Perm i j k hij hjk hk x) = x := by
  by_cases h1 : x.val = i
  · rw [show x = ⟨i, by omega⟩ from Fin.ext h1, r3Perm_apply_i0, r3Perm_apply_i1]
  · by_cases h2 : x.val = i + 1
    · rw [show x = ⟨i + 1, by omega⟩ from Fin.ext h2, r3Perm_apply_i1, r3Perm_apply_i0]
    · by_cases h3 : x.val = j
      · rw [show x = ⟨j, by omega⟩ from Fin.ext h3, r3Perm_apply_j0, r3Perm_apply_j1]
      · by_cases h4 : x.val = j + 1
        · rw [show x = ⟨j + 1, by omega⟩ from Fin.ext h4, r3Perm_apply_j1, r3Perm_apply_j0]
        · by_cases h5 : x.val = k
          · rw [show x = ⟨k, by omega⟩ from Fin.ext h5, r3Perm_apply_k0, r3Perm_apply_k1]
          · by_cases h6 : x.val = k + 1
            · rw [show x = ⟨k + 1, hk⟩ from Fin.ext h6, r3Perm_apply_k1, r3Perm_apply_k0]
            · rw [r3Perm_apply_of_not_mem hij hjk hk ⟨h1, h2, h3, h4, h5, h6⟩,
                r3Perm_apply_of_not_mem hij hjk hk ⟨h1, h2, h3, h4, h5, h6⟩]

@[simp]
theorem r3Perm_symm {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n) :
    (r3Perm i j k hij hjk hk).symm = r3Perm i j k hij hjk hk :=
  Equiv.ext fun x ↦ by rw [Equiv.symm_apply_eq, r3Perm_apply_apply]

theorem r3Perm_apply_cond {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n)
    (b : Bool) :
    r3Perm i j k hij hjk hk (cond b ⟨i + 1, by omega⟩ ⟨i, by omega⟩) =
        cond (!b) ⟨i + 1, by omega⟩ ⟨i, by omega⟩ ∧
      r3Perm i j k hij hjk hk (cond b ⟨j + 1, by omega⟩ ⟨j, by omega⟩) =
        cond (!b) ⟨j + 1, by omega⟩ ⟨j, by omega⟩ ∧
      r3Perm i j k hij hjk hk (cond b ⟨k + 1, hk⟩ ⟨k, by omega⟩) =
        cond (!b) ⟨k + 1, hk⟩ ⟨k, by omega⟩ := by
  cases b <;> simp [r3Perm_apply_i0, r3Perm_apply_i1, r3Perm_apply_j0, r3Perm_apply_j1,
    r3Perm_apply_k0, r3Perm_apply_k1]

/-- Elementary third Reidemeister move reversing all three pairwise-disjoint adjacent visit pairs
`{i, i + 1}`, `{j, j + 1}`, `{k, k + 1}` of a three-chord triangle across any of the eight
strand-orientation combinations `(α, β, γ)`. -/
def R3Step {n : ℕ} (p q : PerfectMatching (Fin (2 * n))) : Prop :=
  ∃ (i j k : ℕ) (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n) (α β γ : Bool),
    p.val (cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩) = cond β ⟨j + 1, by omega⟩ ⟨j, by omega⟩ ∧
    p.val (cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = cond γ ⟨k + 1, hk⟩ ⟨k, by omega⟩ ∧
    p.val (cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩) = cond γ ⟨k, by omega⟩ ⟨k + 1, hk⟩ ∧
    q = PerfectMatching.congr (r3Perm i j k hij hjk hk) p

theorem r3Step_def {n : ℕ} (p q : PerfectMatching (Fin (2 * n))) :
    R3Step p q ↔
      ∃ (i j k : ℕ) (hij : i + 1 < j) (hjk : j + 1 < k) (hk : k + 1 < 2 * n) (α β γ : Bool),
        p.val (cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩) = cond β ⟨j + 1, by omega⟩ ⟨j, by omega⟩ ∧
        p.val (cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = cond γ ⟨k + 1, hk⟩ ⟨k, by omega⟩ ∧
        p.val (cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩) = cond γ ⟨k, by omega⟩ ⟨k + 1, hk⟩ ∧
        q = PerfectMatching.congr (r3Perm i j k hij hjk hk) p :=
  Iff.rfl

/-- The third Reidemeister move is symmetric. -/
theorem R3Step.symm {n : ℕ} {p q : PerfectMatching (Fin (2 * n))} (h : R3Step p q) :
    R3Step q p := by
  rcases h with ⟨i, j, k, hij, hjk, hk, α, β, γ, h1, h2, h3, rfl⟩
  refine ⟨i, j, k, hij, hjk, hk, !α, !β, !γ, ?_, ?_, ?_, ?_⟩
  · cases α <;> cases β <;>
      simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;>
      simp [r3Perm_apply_i0, r3Perm_apply_i1, r3Perm_apply_j0, r3Perm_apply_j1, h1]
  · cases α <;> cases γ <;>
      simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] at h2 ⊢ <;>
      simp [r3Perm_apply_i0, r3Perm_apply_i1, r3Perm_apply_k0, r3Perm_apply_k1, h2]
  · cases β <;> cases γ <;>
      simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] at h3 ⊢ <;>
      simp [r3Perm_apply_j0, r3Perm_apply_j1, r3Perm_apply_k0, r3Perm_apply_k1, h3]
  · rw [PerfectMatching.congr_trans]
    have hid : (r3Perm i j k hij hjk hk).trans (r3Perm i j k hij hjk hk) = Equiv.refl _ :=
      Equiv.ext fun x ↦ r3Perm_apply_apply hij hjk hk x
    rw [hid, PerfectMatching.congr_refl]

theorem r3Step_comm {n : ℕ} {p q : PerfectMatching (Fin (2 * n))} : R3Step p q ↔ R3Step q p :=
  ⟨R3Step.symm, R3Step.symm⟩

private def IsR3Active {n : ℕ} (i j k : ℕ) (x : Fin (2 * n)) : Prop :=
  x.val = i ∨ x.val = i + 1 ∨ x.val = j ∨ x.val = j + 1 ∨ x.val = k ∨ x.val = k + 1

private lemma isR3Active_partner_iff {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hk : k + 1 < 2 * n) {p : PerfectMatching (Fin (2 * n))} {α β γ : Bool}
    (h1 : p.val (cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩) = cond β ⟨j + 1, by omega⟩ ⟨j, by omega⟩)
    (h2 : p.val (cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = cond γ ⟨k + 1, hk⟩ ⟨k, by omega⟩)
    (h3 : p.val (cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩) = cond γ ⟨k, by omega⟩ ⟨k + 1, hk⟩)
    (x : Fin (2 * n)) : IsR3Active i j k (p.val x) ↔ IsR3Active i j k x := by
  suffices hfwd : ∀ y : Fin (2 * n), IsR3Active i j k y → IsR3Active i j k (p.val y) by
    exact ⟨fun h ↦ by simpa [p.apply_apply] using hfwd (p.val x) h, hfwd x⟩
  intro y hy
  have h1' : p.val (cond β ⟨j + 1, by omega⟩ ⟨j, by omega⟩) =
      cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩ := by rw [← h1, p.apply_apply]
  have h2' : p.val (cond γ ⟨k + 1, hk⟩ ⟨k, by omega⟩) =
      cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by rw [← h2, p.apply_apply]
  have h3' : p.val (cond γ ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
      cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩ := by rw [← h3, p.apply_apply]
  rcases hy with h | h | h | h | h | h
  · rw [show y = ⟨i, by omega⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
      simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
      simp [IsR3Active, h1, h2]
  · rw [show y = ⟨i + 1, by omega⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
      simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
      simp [IsR3Active, h1, h2]
  · rw [show y = ⟨j, by omega⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
      simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
      simp [IsR3Active, h1', h3]
  · rw [show y = ⟨j + 1, by omega⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
      simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
      simp [IsR3Active, h1', h3]
  · rw [show y = ⟨k, by omega⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
      simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
      simp [IsR3Active, h2', h3']
  · rw [show y = ⟨k + 1, hk⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
      simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
      simp [IsR3Active, h2', h3']

private lemma r3Perm_mod_two_of_active {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hk : k + 1 < 2 * n) {x : Fin (2 * n)} (hx : IsR3Active i j k x) :
    (r3Perm i j k hij hjk hk x).val % 2 = (x.val + 1) % 2 := by
  rcases hx with h | h | h | h | h | h
  · rw [show x = ⟨i, by omega⟩ from Fin.ext h, r3Perm_apply_i0]
  · rw [show x = ⟨i + 1, by omega⟩ from Fin.ext h, r3Perm_apply_i1]; dsimp; omega
  · rw [show x = ⟨j, by omega⟩ from Fin.ext h, r3Perm_apply_j0]
  · rw [show x = ⟨j + 1, by omega⟩ from Fin.ext h, r3Perm_apply_j1]; dsimp; omega
  · rw [show x = ⟨k, by omega⟩ from Fin.ext h, r3Perm_apply_k0]
  · rw [show x = ⟨k + 1, hk⟩ from Fin.ext h, r3Perm_apply_k1]; dsimp; omega

/-- Every chord preserves its parity (even or odd) when tracked across a third Reidemeister move. -/
theorem isOddChord_r3Perm_iff {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hk : k + 1 < 2 * n) {p : PerfectMatching (Fin (2 * n))} {α β γ : Bool}
    (h1 : p.val (cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩) = cond β ⟨j + 1, by omega⟩ ⟨j, by omega⟩)
    (h2 : p.val (cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = cond γ ⟨k + 1, hk⟩ ⟨k, by omega⟩)
    (h3 : p.val (cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩) = cond γ ⟨k, by omega⟩ ⟨k + 1, hk⟩)
    (x : Fin (2 * n)) :
    IsOddChord (PerfectMatching.congr (r3Perm i j k hij hjk hk) p) (r3Perm i j k hij hjk hk x) ↔
      IsOddChord p x := by
  rw [isOddChord_iff_mod_two_eq, isOddChord_iff_mod_two_eq,
    PerfectMatching.congr_val_apply, r3Perm_symm, r3Perm_apply_apply]
  by_cases hx : IsR3Active i j k x
  · have hpx : IsR3Active i j k (p.val x) := (isR3Active_partner_iff hij hjk hk h1 h2 h3 x).mpr hx
    rw [r3Perm_mod_two_of_active hij hjk hk hx, r3Perm_mod_two_of_active hij hjk hk hpx]
    omega
  · have hpx : ¬ IsR3Active i j k (p.val x) :=
      fun h ↦ hx ((isR3Active_partner_iff hij hjk hk h1 h2 h3 x).mp h)
    have hnx : x.val ≠ i ∧ x.val ≠ i + 1 ∧ x.val ≠ j ∧ x.val ≠ j + 1 ∧ x.val ≠ k ∧
        x.val ≠ k + 1 := by simp only [IsR3Active, not_or] at hx; tauto
    have hnpx : (p.val x).val ≠ i ∧ (p.val x).val ≠ i + 1 ∧ (p.val x).val ≠ j ∧
        (p.val x).val ≠ j + 1 ∧ (p.val x).val ≠ k ∧ (p.val x).val ≠ k + 1 := by
      simp only [IsR3Active, not_or] at hpx; tauto
    rw [r3Perm_apply_of_not_mem hij hjk hk hnx, r3Perm_apply_of_not_mem hij hjk hk hnpx]

/-- Every chord preserves evenness when tracked across a third Reidemeister move. -/
theorem isEvenChord_r3Perm_iff {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hk : k + 1 < 2 * n) {p : PerfectMatching (Fin (2 * n))} {α β γ : Bool}
    (h1 : p.val (cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩) = cond β ⟨j + 1, by omega⟩ ⟨j, by omega⟩)
    (h2 : p.val (cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = cond γ ⟨k + 1, hk⟩ ⟨k, by omega⟩)
    (h3 : p.val (cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩) = cond γ ⟨k, by omega⟩ ⟨k + 1, hk⟩)
    (x : Fin (2 * n)) :
    IsEvenChord (PerfectMatching.congr (r3Perm i j k hij hjk hk) p) (r3Perm i j k hij hjk hk x) ↔
      IsEvenChord p x := by
  rw [isEvenChord_iff_not_isOddChord, isEvenChord_iff_not_isOddChord,
    isOddChord_r3Perm_iff hij hjk hk h1 h2 h3]

/-- **R3 Parity Dichotomy**: among the three chords of a Reidemeister-3 triangle, either all three
are even, or exactly two are odd and one is even. -/
theorem r3_active_parity_dichotomy {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hk : k + 1 < 2 * n) {p : PerfectMatching (Fin (2 * n))} {α β γ : Bool}
    (h1 : p.val (cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩) = cond β ⟨j + 1, by omega⟩ ⟨j, by omega⟩)
    (h2 : p.val (cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = cond γ ⟨k + 1, hk⟩ ⟨k, by omega⟩)
    (h3 : p.val (cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩) = cond γ ⟨k, by omega⟩ ⟨k + 1, hk⟩) :
    let a₁ : Fin (2 * n) := cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩
    let a₂ : Fin (2 * n) := cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    let b₂ : Fin (2 * n) := cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩
    (IsEvenChord p a₁ ∧ IsEvenChord p a₂ ∧ IsEvenChord p b₂) ∨
      (IsEvenChord p a₁ ∧ IsOddChord p a₂ ∧ IsOddChord p b₂) ∨
      (IsOddChord p a₁ ∧ IsEvenChord p a₂ ∧ IsOddChord p b₂) ∨
      (IsOddChord p a₁ ∧ IsOddChord p a₂ ∧ IsEvenChord p b₂) := by
  dsimp only
  simp only [isEvenChord_iff_mod_two_ne, isOddChord_iff_mod_two_eq, h1, h2, h3]
  cases α <;> cases β <;> cases γ <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

private lemma r3Perm_lt_of_not_mem_left {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hk : k + 1 < 2 * n) {x y : Fin (2 * n)} (hx : ¬ IsR3Active i j k x) :
    r3Perm i j k hij hjk hk x < r3Perm i j k hij hjk hk y ↔ x < y := by
  have hnx : x.val ≠ i ∧ x.val ≠ i + 1 ∧ x.val ≠ j ∧ x.val ≠ j + 1 ∧ x.val ≠ k ∧
      x.val ≠ k + 1 := by simp only [IsR3Active, not_or] at hx; tauto
  rw [r3Perm_apply_of_not_mem hij hjk hk hnx]
  by_cases hy : IsR3Active i j k y
  · rcases hy with h | h | h | h | h | h
    · rw [show y = ⟨i, by omega⟩ from Fin.ext h, r3Perm_apply_i0]; simp only [Fin.lt_def]; omega
    · rw [show y = ⟨i + 1, by omega⟩ from Fin.ext h, r3Perm_apply_i1]; simp only [Fin.lt_def]; omega
    · rw [show y = ⟨j, by omega⟩ from Fin.ext h, r3Perm_apply_j0]; simp only [Fin.lt_def]; omega
    · rw [show y = ⟨j + 1, by omega⟩ from Fin.ext h, r3Perm_apply_j1]; simp only [Fin.lt_def]; omega
    · rw [show y = ⟨k, by omega⟩ from Fin.ext h, r3Perm_apply_k0]; simp only [Fin.lt_def]; omega
    · rw [show y = ⟨k + 1, hk⟩ from Fin.ext h, r3Perm_apply_k1]; simp only [Fin.lt_def]; omega
  · have hny : y.val ≠ i ∧ y.val ≠ i + 1 ∧ y.val ≠ j ∧ y.val ≠ j + 1 ∧ y.val ≠ k ∧
        y.val ≠ k + 1 := by simp only [IsR3Active, not_or] at hy; tauto
    rw [r3Perm_apply_of_not_mem hij hjk hk hny]

private lemma r3Perm_lt_of_not_mem_right {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hk : k + 1 < 2 * n) {x y : Fin (2 * n)} (hy : ¬ IsR3Active i j k y) :
    r3Perm i j k hij hjk hk x < r3Perm i j k hij hjk hk y ↔ x < y := by
  have hny : y.val ≠ i ∧ y.val ≠ i + 1 ∧ y.val ≠ j ∧ y.val ≠ j + 1 ∧ y.val ≠ k ∧
      y.val ≠ k + 1 := by simp only [IsR3Active, not_or] at hy; tauto
  rw [r3Perm_apply_of_not_mem hij hjk hk hny]
  by_cases hx : IsR3Active i j k x
  · rcases hx with h | h | h | h | h | h
    · rw [show x = ⟨i, by omega⟩ from Fin.ext h, r3Perm_apply_i0]; simp only [Fin.lt_def]; omega
    · rw [show x = ⟨i + 1, by omega⟩ from Fin.ext h, r3Perm_apply_i1]; simp only [Fin.lt_def]; omega
    · rw [show x = ⟨j, by omega⟩ from Fin.ext h, r3Perm_apply_j0]; simp only [Fin.lt_def]; omega
    · rw [show x = ⟨j + 1, by omega⟩ from Fin.ext h, r3Perm_apply_j1]; simp only [Fin.lt_def]; omega
    · rw [show x = ⟨k, by omega⟩ from Fin.ext h, r3Perm_apply_k0]; simp only [Fin.lt_def]; omega
    · rw [show x = ⟨k + 1, hk⟩ from Fin.ext h, r3Perm_apply_k1]; simp only [Fin.lt_def]; omega
  · have hnx : x.val ≠ i ∧ x.val ≠ i + 1 ∧ x.val ≠ j ∧ x.val ≠ j + 1 ∧ x.val ≠ k ∧
        x.val ≠ k + 1 := by simp only [IsR3Active, not_or] at hx; tauto
    rw [r3Perm_apply_of_not_mem hij hjk hk hnx]

private lemma r3Perm_min_max_active {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hk : k + 1 < 2 * n) {p : PerfectMatching (Fin (2 * n))} {α β γ : Bool}
    (h1 : p.val (cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩) = cond β ⟨j + 1, by omega⟩ ⟨j, by omega⟩)
    (h2 : p.val (cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = cond γ ⟨k + 1, hk⟩ ⟨k, by omega⟩)
    (h3 : p.val (cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩) = cond γ ⟨k, by omega⟩ ⟨k + 1, hk⟩)
    (y : Fin (2 * n)) :
    let τ := r3Perm i j k hij hjk hk
    let q := PerfectMatching.congr τ p
    min (τ y) (q.val (τ y)) = τ (min y (p.val y)) ∧
      max (τ y) (q.val (τ y)) = τ (max y (p.val y)) := by
  dsimp only
  rw [PerfectMatching.congr_val_apply, r3Perm_symm, r3Perm_apply_apply]
  suffices hord : r3Perm i j k hij hjk hk y < r3Perm i j k hij hjk hk (p.val y) ↔ y < p.val y by
    rcases le_total y (p.val y) with hle | hle
    · have hlt : y < p.val y := lt_of_le_of_ne hle (p.apply_ne y).symm
      have hlt' : r3Perm i j k hij hjk hk y < r3Perm i j k hij hjk hk (p.val y) := hord.mpr hlt
      exact ⟨by rw [min_eq_left hlt'.le, min_eq_left hlt.le],
        by rw [max_eq_right hlt'.le, max_eq_right hlt.le]⟩
    · have hlt : p.val y < y := lt_of_le_of_ne hle (p.apply_ne y)
      have hlt' : r3Perm i j k hij hjk hk (p.val y) < r3Perm i j k hij hjk hk y := by
        have h' := hord.not.mpr (not_lt.mpr hlt.le)
        exact lt_of_le_of_ne (not_lt.mp h')
          ((r3Perm i j k hij hjk hk).injective.ne (p.apply_ne y))
      exact ⟨by rw [min_eq_right hlt'.le, min_eq_right hlt.le],
        by rw [max_eq_left hlt'.le, max_eq_left hlt.le]⟩
  by_cases hy : IsR3Active i j k y
  · have h1' : p.val (cond β ⟨j + 1, by omega⟩ ⟨j, by omega⟩) =
        cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩ := by rw [← h1, p.apply_apply]
    have h2' : p.val (cond γ ⟨k + 1, hk⟩ ⟨k, by omega⟩) =
        cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by rw [← h2, p.apply_apply]
    have h3' : p.val (cond γ ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
        cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩ := by rw [← h3, p.apply_apply]
    rcases hy with h | h | h | h | h | h
    · rw [show y = ⟨i, by omega⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
        simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
        simp only [h1, h2, r3Perm_apply_i0, r3Perm_apply_j0, r3Perm_apply_j1, r3Perm_apply_k0,
          r3Perm_apply_k1, Fin.lt_def] <;> omega
    · rw [show y = ⟨i + 1, by omega⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
        simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
        simp only [h1, h2, r3Perm_apply_i1, r3Perm_apply_j0, r3Perm_apply_j1, r3Perm_apply_k0,
          r3Perm_apply_k1, Fin.lt_def] <;> omega
    · rw [show y = ⟨j, by omega⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
        simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
        simp only [h1', h3, r3Perm_apply_i0, r3Perm_apply_i1, r3Perm_apply_j0, r3Perm_apply_k0,
          r3Perm_apply_k1, Fin.lt_def] <;> omega
    · rw [show y = ⟨j + 1, by omega⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
        simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
        simp only [h1', h3, r3Perm_apply_i0, r3Perm_apply_i1, r3Perm_apply_j1, r3Perm_apply_k0,
          r3Perm_apply_k1, Fin.lt_def] <;> omega
    · rw [show y = ⟨k, by omega⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
        simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
        simp only [h2', h3', r3Perm_apply_i0, r3Perm_apply_i1, r3Perm_apply_j0, r3Perm_apply_j1,
          r3Perm_apply_k0, Fin.lt_def] <;> omega
    · rw [show y = ⟨k + 1, hk⟩ from Fin.ext h]; cases α <;> cases β <;> cases γ <;>
        simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 h1' h2' h3' <;>
        simp only [h2', h3', r3Perm_apply_i0, r3Perm_apply_i1, r3Perm_apply_j0, r3Perm_apply_j1,
          r3Perm_apply_k1, Fin.lt_def] <;> omega
  · exact r3Perm_lt_of_not_mem_left hij hjk hk hy

/-- Any chord outside the R3 triangle preserves its linking with every chord across the R3 move. -/
theorem chordLinked_r3Perm_of_not_mem {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hk : k + 1 < 2 * n) {p : PerfectMatching (Fin (2 * n))} {α β γ : Bool}
    (h1 : p.val (cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩) = cond β ⟨j + 1, by omega⟩ ⟨j, by omega⟩)
    (h2 : p.val (cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = cond γ ⟨k + 1, hk⟩ ⟨k, by omega⟩)
    (h3 : p.val (cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩) = cond γ ⟨k, by omega⟩ ⟨k + 1, hk⟩)
    {x : Fin (2 * n)}
    (hx : x.val ≠ i ∧ x.val ≠ i + 1 ∧ x.val ≠ j ∧ x.val ≠ j + 1 ∧ x.val ≠ k ∧ x.val ≠ k + 1)
    (y : Fin (2 * n)) :
    ChordLinked (PerfectMatching.congr (r3Perm i j k hij hjk hk) p)
        (r3Perm i j k hij hjk hk x) (r3Perm i j k hij hjk hk y) ↔
      ChordLinked p x y := by
  have hx' : ¬ IsR3Active i j k x := by simp only [IsR3Active, not_or]; tauto
  have hpx' : ¬ IsR3Active i j k (p.val x) :=
    fun h ↦ hx' ((isR3Active_partner_iff hij hjk hk h1 h2 h3 x).mp h)
  have hminx : ¬ IsR3Active i j k (min x (p.val x)) := by
    rcases min_choice x (p.val x) with h | h <;> rw [h] <;> assumption
  have hmaxx : ¬ IsR3Active i j k (max x (p.val x)) := by
    rcases max_choice x (p.val x) with h | h <;> rw [h] <;> assumption
  obtain ⟨hmx, hMx⟩ := r3Perm_min_max_active hij hjk hk h1 h2 h3 x
  obtain ⟨hmy, hMy⟩ := r3Perm_min_max_active hij hjk hk h1 h2 h3 y
  simp only [chordLinked_def, hmx, hMx, hmy, hMy,
    r3Perm_lt_of_not_mem_left hij hjk hk hminx, r3Perm_lt_of_not_mem_right hij hjk hk hmaxx,
    r3Perm_lt_of_not_mem_left hij hjk hk hmaxx, r3Perm_lt_of_not_mem_right hij hjk hk hminx]

/-- Any two distinct chords participating in a third Reidemeister triangle flip their pairwise
linking status under the R3 move. -/
theorem chordLinked_r3Perm_active {n i j k : ℕ} (hij : i + 1 < j) (hjk : j + 1 < k)
    (hk : k + 1 < 2 * n) {p : PerfectMatching (Fin (2 * n))} {α β γ : Bool}
    (h1 : p.val (cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩) = cond β ⟨j + 1, by omega⟩ ⟨j, by omega⟩)
    (h2 : p.val (cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = cond γ ⟨k + 1, hk⟩ ⟨k, by omega⟩)
    (h3 : p.val (cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩) = cond γ ⟨k, by omega⟩ ⟨k + 1, hk⟩) :
    let τ := r3Perm i j k hij hjk hk
    let q := PerfectMatching.congr τ p
    let a₁ : Fin (2 * n) := cond α ⟨i + 1, by omega⟩ ⟨i, by omega⟩
    let a₂ : Fin (2 * n) := cond α ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    let b₂ : Fin (2 * n) := cond β ⟨j, by omega⟩ ⟨j + 1, by omega⟩
    (ChordLinked q (τ a₁) (τ a₂) ↔ ¬ ChordLinked p a₁ a₂) ∧
      (ChordLinked q (τ a₁) (τ b₂) ↔ ¬ ChordLinked p a₁ b₂) ∧
      (ChordLinked q (τ a₂) (τ b₂) ↔ ¬ ChordLinked p a₂ b₂) := by
  dsimp only
  simp only [chordLinked_def, PerfectMatching.congr_val_apply, r3Perm_symm, r3Perm_apply_apply]
  cases α <;> cases β <;> cases γ <;>
    simp only [Bool.cond_true, Bool.cond_false] at h1 h2 h3 ⊢ <;>
    simp only [h1, h2, h3, r3Perm_apply_i0, r3Perm_apply_i1, r3Perm_apply_j0, r3Perm_apply_j1,
      r3Perm_apply_k0, r3Perm_apply_k1] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [min_def, max_def, Fin.lt_def, Fin.le_def]
      split_ifs <;> dsimp only <;> omega

end Reidemeister3

end PaperLib.KnotTheory
