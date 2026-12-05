module

public import PaperLib.KnotTheory.GaussCode.Canonical
public import PaperLib.KnotTheory.GaussCode.Interlace
public import PaperLib.KnotTheory.GaussCode.LinearOrbit

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Linear and Compact Free-Knot Chord Diagrams

Reusable combinatorial theory of linear and compact free-knot chord diagrams represented by
perfect matchings `TauCeti.PerfectMatching (Fin (2 * n))`:

1. Empty matching `empty`, canonical chord representatives `chordOf`, `ChordLinked` (matching
   `BasedOrientedGaussCode.Interlaces`), interval-cardinality criteria, `interlaceGraph` on
   `{a : Fin (2 * n) // a < p.val a}`, `interlaceGraphIso`, and chord parity (`IsEvenChord`,
   `IsOddChord`).
2. Interval parity (`isOddChord_iff_mod_two_eq`, `isEvenChord_iff_mod_two_ne`) and handshaking
   parity (`even_card_isOddChord_subtype`, `even_card_isOddChord_filter`) via
   `SimpleGraph.even_card_odd_degree_vertices`.
3. Operations: `reverse` (`congr Fin.revPerm p`), `cyclicShift` invariance, and `append` along
   `BasedOrientedGaussCode.visitAppendEquiv` with monoid laws in
   `Σ r, PerfectMatching (Fin (2 * r))`.
4. Quotients (`orientedCycleSetoid` / `OrientedFreeKnotDiagram`, `dihedralSetoid` /
   `FreeKnotDiagram`), `oddChordCount`, and `2`- and `3`-crossing witnesses.

## Main declarations

* `PaperLib.KnotTheory.FreeKnotMatching.empty`, `eq_empty_fin_zero`, `chordOf`,
  `card_leadingChord_subtype`, `ChordLinked`, `chordLinked_iff_card_filter_Ioo_eq_one`,
  `interlaceGraph`, `interlaceGraphIso`, `IsEvenChord`, `IsOddChord`,
  `isOddChord_iff_mod_two_eq`, `even_card_isOddChord_subtype`, `even_card_isOddChord_filter`.
* `PaperLib.KnotTheory.FreeKnotMatching.reverse`, `reverse_cyclicShift`,
  `chordLinked_reverse_iff`, `chordLinked_cyclicShift_iff`, `append`,
  `chordLinked_append_inl_iff`, `chordLinked_append_inr_iff`, `sigma_empty_append`,
  `sigma_append_empty`, `sigma_append_assoc`.
* `PaperLib.KnotTheory.FreeKnotMatching.orientedCycleSetoid`,
  `PaperLib.KnotTheory.OrientedFreeKnotDiagram`,
  `PaperLib.KnotTheory.FreeKnotMatching.dihedralSetoid`, `PaperLib.KnotTheory.FreeKnotDiagram`,
  `toFreeKnotDiagram`, `PaperLib.KnotTheory.FreeKnotDiagram.oddChordCount`,
  `exists_two_crossing_chord_separation`, `exists_three_crossing_two_odd_one_even`.
-/

public section

namespace PaperLib.KnotTheory.FreeKnotMatching

open TauCeti PerfectMatching

section EmptyAndChordOf

/-- The unique `0`-crossing perfect matching on `Fin (2 * 0)`. -/
def empty : PerfectMatching (Fin (2 * 0)) :=
  PerfectMatching.mk (Equiv.refl (Fin (2 * 0))) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

theorem empty_def : (empty : PerfectMatching (Fin (2 * 0))) =
    PerfectMatching.mk (Equiv.refl (Fin (2 * 0))) (fun i ↦ Fin.elim0 i)
      (fun i ↦ Fin.elim0 i) := by rfl

@[simp] theorem empty_val :
    (empty : PerfectMatching (Fin (2 * 0))).val = Equiv.refl (Fin (2 * 0)) := by simp [empty]

/-- Every perfect matching on `Fin (2 * 0)` equals `PaperLib.KnotTheory.FreeKnotMatching.empty`. -/
theorem eq_empty_fin_zero (p : PerfectMatching (Fin (2 * 0))) : p = empty :=
  Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i)

variable {n : ℕ}
private lemma min_lt_partner_min (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    min i (p.val i) < p.val (min i (p.val i)) := by
  rcases lt_or_gt_of_ne (p.apply_ne i).symm with h | h
  exacts [by rwa [min_eq_left h.le], by rwa [min_eq_right h.le, p.apply_apply]]

/-- Canonical leading-endpoint representative of the chord containing endpoint `i`. -/
def chordOf (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    {a : Fin (2 * n) // a < p.val a} := ⟨min i (p.val i), min_lt_partner_min p i⟩

theorem chordOf_def (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    chordOf p i = ⟨min i (p.val i), by
      rcases lt_or_gt_of_ne (p.apply_ne i).symm with h | h
      exacts [by rwa [min_eq_left h.le], by rwa [min_eq_right h.le, p.apply_apply]]⟩ := by rfl

@[simp, grind =] theorem chordOf_val (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    (chordOf p i).1 = min i (p.val i) := by rfl

@[simp, grind =] theorem chordOf_coe (p : PerfectMatching (Fin (2 * n)))
    (c : {a : Fin (2 * n) // a < p.val a}) : chordOf p c.1 = c :=
  Subtype.ext (by simp [min_eq_left c.2.le])

@[simp, grind =] theorem chordOf_partner (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    chordOf p (p.val i) = chordOf p i := Subtype.ext (by simp [p.apply_apply, min_comm])

theorem chordOf_eq_iff (p : PerfectMatching (Fin (2 * n))) (i j : Fin (2 * n)) :
    chordOf p i = chordOf p j ↔ j = i ∨ j = p.val i := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have hv := congrArg Subtype.val h; simp only [chordOf_val] at hv
  rcases min_choice i (p.val i) with hi | hi <;>
    rcases min_choice j (p.val j) with hj | hj <;> rw [hi, hj] at hv
  exacts [Or.inl hv.symm, Or.inr (by rw [hv, p.apply_apply]), Or.inr hv.symm,
    Or.inl (p.val.injective hv).symm]

/-- Every leading-endpoint chord is represented by `chordOf p`. -/
theorem chordOf_surjective (p : PerfectMatching (Fin (2 * n))) :
    Function.Surjective (chordOf p) :=
  fun c ↦ ⟨c.1, chordOf_coe p c⟩

/-- The subtype `{a : Fin (2 * n) // a < p.val a}` of leading chord endpoints has size `n`. -/
theorem card_leadingChord_subtype (p : PerfectMatching (Fin (2 * n))) :
    Fintype.card {a : Fin (2 * n) // a < p.val a} = n := by
  let s : Finset (Fin (2 * n)) := Finset.univ.filter fun a ↦ a < p.val a
  have hcompl : sᶜ = s.map p.val.toEmbedding := by
    ext a; have hsymm : p.val.symm a = p.val a := (Equiv.symm_apply_eq _).2 (p.apply_apply a).symm
    simp only [s, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      Finset.mem_map_equiv, hsymm, p.apply_apply]
    exact le_iff_lt_or_eq.trans (or_iff_left (p.apply_ne a))
  have hcard := Finset.card_add_card_compl s
  rw [hcompl, Finset.card_map, Fintype.card_fin] at hcard
  rw [Fintype.card_subtype]; change s.card = n; omega

end EmptyAndChordOf

section ChordLinking

variable {n : ℕ}
private lemma min_partner_lt_max_partner (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    min i (p.val i) < max i (p.val i) := by
  rcases lt_or_gt_of_ne (p.apply_ne i).symm with h | h
  · simpa [min_eq_left h.le, max_eq_right h.le] using h
  · simpa [min_eq_right h.le, max_eq_left h.le] using h

private lemma chordOf_eq_chordOf_iff_eq_min_or_max (p : PerfectMatching (Fin (2 * n)))
    (j x : Fin (2 * n)) :
    chordOf p x = chordOf p j ↔ x = min j (p.val j) ∨ x = max j (p.val j) := by
  rw [eq_comm, chordOf_eq_iff p j x]; rcases le_total j (p.val j) with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, or_comm]

private lemma chordOf_min_partner (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    chordOf p (min i (p.val i)) = chordOf p i :=
  (chordOf_eq_chordOf_iff_eq_min_or_max p i _).mpr (Or.inl rfl)

private lemma chordOf_max_partner (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    chordOf p (max i (p.val i)) = chordOf p i :=
  (chordOf_eq_chordOf_iff_eq_min_or_max p i _).mpr (Or.inr rfl)

/-- Two visits `i, j : Fin (2 * n)` belong to **linked** (interlacing) chords of `p` when their
endpoints alternate strictly along `Fin (2 * n)`. -/
def ChordLinked (p : PerfectMatching (Fin (2 * n))) (i j : Fin (2 * n)) : Prop :=
  (min i (p.val i) < min j (p.val j) ∧ min j (p.val j) < max i (p.val i) ∧
      max i (p.val i) < max j (p.val j)) ∨
    (min j (p.val j) < min i (p.val i) ∧ min i (p.val i) < max j (p.val j) ∧
      max j (p.val j) < max i (p.val i))

theorem chordLinked_def (p : PerfectMatching (Fin (2 * n))) (i j : Fin (2 * n)) :
    ChordLinked p i j ↔
      (min i (p.val i) < min j (p.val j) ∧ min j (p.val j) < max i (p.val i) ∧
          max i (p.val i) < max j (p.val j)) ∨
        (min j (p.val j) < min i (p.val i) ∧ min i (p.val i) < max j (p.val j) ∧
          max j (p.val j) < max i (p.val i)) := by rfl

/-- Chord linking in a perfect matching on `Fin (2 * n)` is decidable. -/
instance instDecidableRelChordLinked (p : PerfectMatching (Fin (2 * n))) :
    DecidableRel (ChordLinked p) := fun i j ↦ decidable_of_iff _ (chordLinked_def p i j).symm

theorem ChordLinked.symm {p : PerfectMatching (Fin (2 * n))} {i j : Fin (2 * n)}
    (h : ChordLinked p i j) : ChordLinked p j i := Or.symm h

theorem chordLinked_symm (p : PerfectMatching (Fin (2 * n))) {i j : Fin (2 * n)}
    (h : ChordLinked p i j) : ChordLinked p j i := Or.symm h

/-- Symmetry typeclass instance for `PaperLib.KnotTheory.FreeKnotMatching.ChordLinked`. -/
instance instSymmChordLinked (p : PerfectMatching (Fin (2 * n))) : Std.Symm (ChordLinked p) :=
  ⟨fun _ _ h ↦ h.symm⟩

theorem chordLinked_comm {p : PerfectMatching (Fin (2 * n))} {i j : Fin (2 * n)} :
    ChordLinked p i j ↔ ChordLinked p j i := ⟨ChordLinked.symm, ChordLinked.symm⟩

@[simp, grind .] theorem chordLinked_irrefl (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    ¬ ChordLinked p i i := by rintro (⟨h₁, _⟩ | ⟨h₁, _⟩) <;> exact lt_irrefl _ h₁

/-- Irreflexivity typeclass instance for `PaperLib.KnotTheory.FreeKnotMatching.ChordLinked`. -/
instance instIrreflChordLinked (p : PerfectMatching (Fin (2 * n))) : Std.Irrefl (ChordLinked p) :=
  ⟨chordLinked_irrefl p⟩

@[simp, grind =] theorem chordLinked_partner_left (p : PerfectMatching (Fin (2 * n)))
    (i j : Fin (2 * n)) : ChordLinked p (p.val i) j ↔ ChordLinked p i j := by
  simp only [chordLinked_def, p.apply_apply, min_comm (p.val i) i, max_comm (p.val i) i]

@[simp, grind =] theorem chordLinked_partner_right (p : PerfectMatching (Fin (2 * n)))
    (i j : Fin (2 * n)) : ChordLinked p i (p.val j) ↔ ChordLinked p i j := by
  simp only [chordLinked_def, p.apply_apply, min_comm (p.val j) j, max_comm (p.val j) j]

private lemma chordLinked_min_left (p : PerfectMatching (Fin (2 * n))) (i j : Fin (2 * n)) :
    ChordLinked p (min i (p.val i)) j ↔ ChordLinked p i j := by
  rcases le_total i (p.val i) with h | h <;> simp [h]

private lemma filter_Ioo_chordOf_eq_pair_filter (p : PerfectMatching (Fin (2 * n)))
    (i j : Fin (2 * n)) :
    ({x : Fin (2 * n) | min i (p.val i) < x ∧
        x < max i (p.val i) ∧ chordOf p x = chordOf p j} : Finset (Fin (2 * n))) =
      ({min j (p.val j), max j (p.val j)} : Finset (Fin (2 * n))).filter
        (fun x ↦ min i (p.val i) < x ∧ x < max i (p.val i)) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, chordOf_eq_chordOf_iff_eq_min_or_max p j x]; tauto

theorem card_filter_Ioo_chordOf_self (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    ({x : Fin (2 * n) | min i (p.val i) < x ∧
      x < max i (p.val i) ∧ chordOf p x = chordOf p i} : Finset (Fin (2 * n))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    chordOf_eq_chordOf_iff_eq_min_or_max p i x] at hx
  rcases hx with ⟨h₁, h₂, rfl | rfl⟩; exacts [lt_irrefl _ h₁, lt_irrefl _ h₂]

private lemma card_pair_filter {α : Type*} [DecidableEq α] {u v : α} (huv : u ≠ v)
    (q : α → Prop) [DecidablePred q] :
    (({u, v} : Finset α).filter q).card = (if q u then 1 else 0) + (if q v then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_singleton]; split_ifs with hu hv hv
  · rw [Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
  all_goals simp

private lemma alt_orders_iff_card_one {a b u v : ℕ} (hab : a < b) (huv : u < v)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    ((a < u ∧ u < b ∧ b < v) ∨ (u < a ∧ a < v ∧ v < b)) ↔
      ((if a < u ∧ u < b then 1 else 0) + (if a < v ∧ v < b then 1 else 0) = 1) := by
  split_ifs <;> omega

/-- **Interval Cardinality Criterion**: two chords link iff exactly one endpoint of the second
chord lies strictly between the two endpoints of the first. -/
theorem chordLinked_iff_card_filter_Ioo_eq_one (p : PerfectMatching (Fin (2 * n)))
    (i j : Fin (2 * n)) : ChordLinked p i j ↔
      ({x : Fin (2 * n) | min i (p.val i) < x ∧
        x < max i (p.val i) ∧ chordOf p x = chordOf p j} : Finset (Fin (2 * n))).card = 1 := by
  by_cases hij : chordOf p i = chordOf p j
  · have heq : j = i ∨ j = p.val i := (chordOf_eq_iff p i j).mp hij
    rw [← hij, card_filter_Ioo_chordOf_self p i]; rcases heq with rfl | rfl <;> simp
  · rw [filter_Ioo_chordOf_eq_pair_filter p i j, chordLinked_def p i j,
      card_pair_filter (min_partner_lt_max_partner p j).ne]
    have hne (x y : Fin (2 * n)) (hx : chordOf p x = chordOf p j)
        (hy : chordOf p y = chordOf p i) : x.val ≠ y.val :=
      fun h ↦ hij (hy ▸ hx ▸ congrArg (chordOf p) (Fin.ext h).symm)
    simpa only [Fin.lt_def] using alt_orders_iff_card_one
      (Fin.lt_def.mp (min_partner_lt_max_partner p i))
      (Fin.lt_def.mp (min_partner_lt_max_partner p j))
      (hne _ _ (chordOf_min_partner p j) (chordOf_min_partner p i))
      (hne _ _ (chordOf_min_partner p j) (chordOf_max_partner p i))
      (hne _ _ (chordOf_max_partner p j) (chordOf_min_partner p i))
      (hne _ _ (chordOf_max_partner p j) (chordOf_max_partner p i))

/-- When two chords are not linked, either `0` or `2` endpoints of the second lie strictly between
the endpoints of the first. -/
theorem card_filter_Ioo_eq_zero_or_two_of_not_chordLinked {p : PerfectMatching (Fin (2 * n))}
    {i j : Fin (2 * n)} (h : ¬ ChordLinked p i j) :
    ({x : Fin (2 * n) | min i (p.val i) < x ∧
      x < max i (p.val i) ∧ chordOf p x = chordOf p j} : Finset (Fin (2 * n))).card = 0 ∨
    ({x : Fin (2 * n) | min i (p.val i) < x ∧
      x < max i (p.val i) ∧ chordOf p x = chordOf p j} : Finset (Fin (2 * n))).card = 2 := by
  rw [chordLinked_iff_card_filter_Ioo_eq_one p i j] at h
  rw [filter_Ioo_chordOf_eq_pair_filter p i j,
    card_pair_filter (min_partner_lt_max_partner p j).ne] at h ⊢; split_ifs at h ⊢ <;> omega

theorem even_card_filter_Ioo_iff_not_chordLinked (p : PerfectMatching (Fin (2 * n)))
    (i j : Fin (2 * n)) :
    Even ({x : Fin (2 * n) | min i (p.val i) < x ∧
        x < max i (p.val i) ∧ chordOf p x = chordOf p j} : Finset (Fin (2 * n))).card ↔
      ¬ ChordLinked p i j := by
  by_cases h : ChordLinked p i j
  · rw [(chordLinked_iff_card_filter_Ioo_eq_one p i j).mp h]; simp [h]
  · rcases card_filter_Ioo_eq_zero_or_two_of_not_chordLinked h with hc | hc <;>
      · rw [hc]; simp [h]

end ChordLinking

section InterlaceGraph

variable {n : ℕ}
/-- The chord interlacing graph of `p : PerfectMatching (Fin (2 * n))` on leading endpoints. -/
def interlaceGraph (p : PerfectMatching (Fin (2 * n))) :
    SimpleGraph {a : Fin (2 * n) // a < p.val a} where
  Adj c d := ChordLinked p c.1 d.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ chordLinked_irrefl p _ h⟩

theorem interlaceGraph_def (p : PerfectMatching (Fin (2 * n))) : interlaceGraph p =
    { Adj := fun c d ↦ ChordLinked p c.1 d.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ chordLinked_irrefl p _ h⟩ } := by rfl

@[simp, grind =] theorem interlaceGraph_adj (p : PerfectMatching (Fin (2 * n)))
    (c d : {a : Fin (2 * n) // a < p.val a}) :
    (interlaceGraph p).Adj c d ↔ ChordLinked p c.1 d.1 := by rfl

/-- Adjacency in `PaperLib.KnotTheory.FreeKnotMatching.interlaceGraph` is decidable. -/
instance instDecidableRelInterlaceGraphAdj (p : PerfectMatching (Fin (2 * n))) :
    DecidableRel (interlaceGraph p).Adj :=
  fun c d ↦ decidable_of_iff (ChordLinked p c.1 d.1) (interlaceGraph_adj p c d).symm

end InterlaceGraph

section Parity

variable {n : ℕ}
private lemma degree_congr {V : Type*} {G : SimpleGraph V} {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)] (h : u = v) :
    G.degree u = G.degree v := by subst h; congr!

/-- A chord of `p` at visit `i` is **even** if it is linked with evenly many other chords. -/
def IsEvenChord (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) : Prop :=
  Even ((interlaceGraph p).degree (chordOf p i))

theorem isEvenChord_def (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    IsEvenChord p i ↔ Even ((interlaceGraph p).degree (chordOf p i)) := by rfl

/-- A chord of `p` at visit `i` is **odd** if it is linked with oddly many other chords. -/
def IsOddChord (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) : Prop :=
  Odd ((interlaceGraph p).degree (chordOf p i))

theorem isOddChord_def (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    IsOddChord p i ↔ Odd ((interlaceGraph p).degree (chordOf p i)) := by rfl

theorem isOddChord_iff_not_isEvenChord (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    IsOddChord p i ↔ ¬ IsEvenChord p i := by
  rw [isOddChord_def, isEvenChord_def, Nat.not_even_iff_odd]

theorem isEvenChord_iff_not_isOddChord (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    IsEvenChord p i ↔ ¬ IsOddChord p i := by
  rw [isEvenChord_def, isOddChord_def, Nat.not_odd_iff_even]

@[simp, grind =] theorem isEvenChord_partner_iff (p : PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) : IsEvenChord p (p.val i) ↔ IsEvenChord p i := by
  rw [isEvenChord_def, isEvenChord_def, degree_congr (chordOf_partner p i)]

@[simp, grind =] theorem isOddChord_partner_iff (p : PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) : IsOddChord p (p.val i) ↔ IsOddChord p i := by
  rw [isOddChord_def, isOddChord_def, degree_congr (chordOf_partner p i)]

private lemma card_Ioo_mod_two_eq_degree_mod_two (p : PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) :
    (Finset.Ioo (min i (p.val i)) (max i (p.val i))).card % 2 =
      (interlaceGraph p).degree (chordOf p i) % 2 := by
  set a := min i (p.val i); set b := max i (p.val i)
  let fib (c : {x : Fin (2 * n) // x < p.val x}) :=
    ({x : Fin (2 * n) | a < x ∧ x < b ∧ chordOf p x = chordOf p c.1} : Finset (Fin (2 * n))).card
  have hdecomp : (Finset.Ioo a b).card = ∑ c, fib c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := chordOf p) (t := .univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun c _ ↦ congrArg Finset.card (by ext x; simp [and_assoc])
  have hmod_fib (c : {x : Fin (2 * n) // x < p.val x}) :
      fib c % 2 = if c ∈ (interlaceGraph p).neighborFinset (chordOf p i) then 1 else 0 := by
    split_ifs with hmem
    · rw [show fib c = 1 from (chordLinked_iff_card_filter_Ioo_eq_one p i c.1).mp
        (by simpa [interlaceGraph_adj, chordLinked_min_left] using hmem)]
    · rcases card_filter_Ioo_eq_zero_or_two_of_not_chordLinked (p := p) (i := i) (j := c.1)
          (by simpa [interlaceGraph_adj, chordLinked_min_left] using hmem) with hc | hc <;>
        exact congrArg (· % 2) hc
  rw [hdecomp, Finset.sum_nat_mod, Finset.sum_congr rfl fun c _ ↦ hmod_fib c,
    Finset.sum_boole, Nat.cast_id]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- **Interval Parity Theorem (odd chords)**: a chord is odd iff its two endpoints have the same
parity modulo `2`. -/
theorem isOddChord_iff_mod_two_eq (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    IsOddChord p i ↔ i.val % 2 = (p.val i).val % 2 := by
  have hab := Fin.lt_def.mp (min_partner_lt_max_partner p i)
  have hmod := card_Ioo_mod_two_eq_degree_mod_two p i
  rw [Fin.card_Ioo] at hmod; rw [isOddChord_def, Nat.odd_iff, ← hmod]
  rcases le_total i (p.val i) with h | h <;> simp [h] at hab hmod ⊢ <;> omega

/-- **Interval Parity Theorem (even chords)**: a chord is even iff its two endpoints have opposite
parities modulo `2`. -/
theorem isEvenChord_iff_mod_two_ne (p : PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    IsEvenChord p i ↔ i.val % 2 ≠ (p.val i).val % 2 := by
  rw [isEvenChord_iff_not_isOddChord, isOddChord_iff_mod_two_eq p i]

/-- Evenness of a chord is decidable. -/
instance instDecidablePredIsEvenChord (p : PerfectMatching (Fin (2 * n))) :
    DecidablePred (IsEvenChord p) :=
  fun i ↦ decidable_of_iff (i.val % 2 ≠ (p.val i).val % 2) (isEvenChord_iff_mod_two_ne p i).symm

/-- Oddness of a chord is decidable. -/
instance instDecidablePredIsOddChord (p : PerfectMatching (Fin (2 * n))) :
    DecidablePred (IsOddChord p) :=
  fun i ↦ decidable_of_iff (i.val % 2 = (p.val i).val % 2) (isOddChord_iff_mod_two_eq p i).symm

/-- **Handshaking Parity Theorem (subtype form)**: the number of odd chords in `p` is even. -/
theorem even_card_isOddChord_subtype (p : PerfectMatching (Fin (2 * n))) :
    Even ({c : {a : Fin (2 * n) // a < p.val a} | IsOddChord p c.1} : Finset _).card := by
  have heq : ({c : {a : Fin (2 * n) // a < p.val a} | IsOddChord p c.1} : Finset _) =
      ({c : {a : Fin (2 * n) // a < p.val a} | Odd ((interlaceGraph p).degree c)} : Finset _) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOddChord_def,
      degree_congr (chordOf_coe p c)]
  rw [heq]; exact SimpleGraph.even_card_odd_degree_vertices (interlaceGraph p)

/-- **Handshaking Parity Theorem (filter form)**: the number of leading endpoints belonging to odd
chords in `Fin (2 * n)` is even. -/
theorem even_card_isOddChord_filter (p : PerfectMatching (Fin (2 * n))) :
    Even (Finset.univ.filter fun a : Fin (2 * n) ↦ a < p.val a ∧ IsOddChord p a).card := by
  have hcard : (Finset.univ.filter fun a : Fin (2 * n) ↦ a < p.val a ∧ IsOddChord p a).card =
      ({c : {a : Fin (2 * n) // a < p.val a} | IsOddChord p c.1} : Finset _).card := by
    symm; refine Finset.card_bij (fun c _ ↦ c.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact ⟨c.2, hc⟩
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ⟨⟨a, ha.1⟩, by simpa using ha.2, rfl⟩
  rw [hcard]; exact even_card_isOddChord_subtype p

end Parity

section Operations

variable {m n : ℕ}
/-- Reverse the linear order of a perfect matching on `Fin m` via `Fin.revPerm`. -/
def reverse (p : PerfectMatching (Fin m)) : PerfectMatching (Fin m) := congr Fin.revPerm p

theorem reverse_def (p : PerfectMatching (Fin m)) : reverse p = congr Fin.revPerm p := by rfl

@[simp, grind =] theorem reverse_val_apply (p : PerfectMatching (Fin m)) (i : Fin m) :
    (reverse p).val i = Fin.rev (p.val (Fin.rev i)) := by rw [reverse_def, congr_val_apply]; rfl

@[simp] theorem reverse_reverse (p : PerfectMatching (Fin m)) : reverse (reverse p) = p := by
  rw [reverse_def, reverse_def, congr_trans]
  have hid : Fin.revPerm.trans (Fin.revPerm : Equiv.Perm (Fin m)) = Equiv.refl (Fin m) :=
    Equiv.ext fun _ ↦ Fin.rev_rev _
  rw [hid, congr_refl]

private lemma fin_rev_finRotate_symm (k : ℕ) (i : Fin k) :
    Fin.rev ((finRotate k).symm i) = finRotate k (Fin.rev i) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k => simpa only [finRotate_symm_apply] using Fin.rev_finRotate_symm i

/-- Orientation reversal conjugates forward `cyclicShift` to inverse `cyclicShiftEquiv`. -/
@[simp] theorem reverse_cyclicShift (p : PerfectMatching (Fin m)) :
    reverse p.cyclicShift = (cyclicShiftEquiv m).symm (reverse p) := by
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  rw [reverse_val_apply, cyclicShift_val_apply, cyclicShiftEquiv_symm_apply, congr_val_apply,
    reverse_val_apply, fin_rev_finRotate_symm]
  congr 3; exact (fin_rev_finRotate_symm m i).symm

theorem reverse_cyclicShift_symm (p : PerfectMatching (Fin m)) :
    reverse ((cyclicShiftEquiv m).symm p) = (reverse p).cyclicShift := by
  have h := congrArg reverse (reverse_cyclicShift (reverse p))
  rw [reverse_reverse, reverse_reverse] at h; exact h.symm

@[simp] theorem reverse_cyclicShiftEquiv_zpow (k : ℤ) (p : PerfectMatching (Fin m)) :
    reverse ((cyclicShiftEquiv m ^ k) p) = (cyclicShiftEquiv m ^ (-k)) (reverse p) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ r ih =>
    rw [add_comm (r : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, cyclicShiftEquiv_apply,
      reverse_cyclicShift, ih, show -(1 + (r : ℤ)) = -1 + -(r : ℤ) by omega, zpow_add,
      zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  | pred r ih =>
    rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by omega, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, reverse_cyclicShift_symm, ih, neg_neg,
      show -(-1 + -(r : ℤ)) = 1 + (r : ℤ) by omega, zpow_one_add, Equiv.Perm.mul_apply,
      cyclicShiftEquiv_apply]

private lemma min_rev_eq_rev_max (a b : Fin m) :
    min (Fin.rev a) (Fin.rev b) = Fin.rev (max a b) := by
  rcases le_total a b with h | h <;> simp [h, Fin.rev_le_rev]

private lemma max_rev_eq_rev_min (a b : Fin m) :
    max (Fin.rev a) (Fin.rev b) = Fin.rev (min a b) := by
  rcases le_total a b with h | h <;> simp [h, Fin.rev_le_rev]

@[simp, grind =] theorem chordLinked_reverse_iff (p : PerfectMatching (Fin (2 * n)))
    (i j : Fin (2 * n)) :
    ChordLinked (reverse p) i j ↔ ChordLinked p (Fin.rev i) (Fin.rev j) := by
  have hmin (x : Fin (2 * n)) :
      min x ((reverse p).val x) = Fin.rev (max (Fin.rev x) (p.val (Fin.rev x))) := by
    rw [reverse_val_apply, ← min_rev_eq_rev_max, Fin.rev_rev]
  have hmax (x : Fin (2 * n)) :
      max x ((reverse p).val x) = Fin.rev (min (Fin.rev x) (p.val (Fin.rev x))) := by
    rw [reverse_val_apply, ← max_rev_eq_rev_min, Fin.rev_rev]
  rw [chordLinked_def, chordLinked_def, hmin i, hmax i, hmin j, hmax j]
  simp only [Fin.rev_lt_rev]; tauto

@[simp, grind =] theorem isOddChord_reverse_iff (p : PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) : IsOddChord (reverse p) i ↔ IsOddChord p (Fin.rev i) := by
  rw [isOddChord_iff_mod_two_eq, isOddChord_iff_mod_two_eq, reverse_val_apply]
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact Fin.elim0 i
  · have hi := i.isLt; have hp := (p.val (Fin.rev i)).isLt; simp only [Fin.val_rev]; omega

@[simp, grind =] theorem isEvenChord_reverse_iff (p : PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) : IsEvenChord (reverse p) i ↔ IsEvenChord p (Fin.rev i) := by
  rw [isEvenChord_iff_not_isOddChord, isEvenChord_iff_not_isOddChord, isOddChord_reverse_iff]

private lemma min_max_finRotate_pair (p : PerfectMatching (Fin (2 * n))) (x : Fin (2 * n)) :
    min (finRotate (2 * n) x) (p.val (finRotate (2 * n) x)) =
        min (finRotate (2 * n) (min x (p.cyclicShift.val x)))
          (finRotate (2 * n) (max x (p.cyclicShift.val x))) ∧
      max (finRotate (2 * n) x) (p.val (finRotate (2 * n) x)) =
        max (finRotate (2 * n) (min x (p.cyclicShift.val x)))
          (finRotate (2 * n) (max x (p.cyclicShift.val x))) := by
  have hval : p.val (finRotate (2 * n) x) = finRotate (2 * n) (p.cyclicShift.val x) := by
    rw [cyclicShift_val_apply, Equiv.apply_symm_apply]
  rw [hval]; rcases le_total x (p.cyclicShift.val x) with hx | hx
  · rw [min_eq_left hx, max_eq_right hx]; exact ⟨rfl, rfl⟩
  · rw [min_eq_right hx, max_eq_left hx]; exact ⟨min_comm _ _, max_comm _ _⟩

private lemma chordLinked_of_cyclicShift {p : PerfectMatching (Fin (2 * n))} {i j : Fin (2 * n)}
    (h : ChordLinked p.cyclicShift i j) :
    ChordLinked p (finRotate (2 * n) i) (finRotate (2 * n) j) := by
  suffices hord : ∀ {a b : Fin (2 * n)},
      min a (p.cyclicShift.val a) < min b (p.cyclicShift.val b) →
      min b (p.cyclicShift.val b) < max a (p.cyclicShift.val a) →
      max a (p.cyclicShift.val a) < max b (p.cyclicShift.val b) →
      ChordLinked p (finRotate (2 * n) a) (finRotate (2 * n) b) by
    rcases (chordLinked_def p.cyclicShift i j).mp h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    exacts [hord h₁ h₂ h₃, (hord h₁ h₂ h₃).symm]
  intro a b h₁ h₂ h₃
  set a₁ := min a (p.cyclicShift.val a); set b₁ := max a (p.cyclicShift.val a)
  set a₂ := min b (p.cyclicShift.val b); set b₂ := max b (p.cyclicShift.val b)
  have hb₂lt := b₂.isLt; rw [Fin.lt_def] at h₁ h₂ h₃
  have ha₁ := Fin.coe_finRotate_of_add_one_lt (i := a₁) (by omega)
  have ha₂ := Fin.coe_finRotate_of_add_one_lt (i := a₂) (by omega)
  have hb₁ := Fin.coe_finRotate_of_add_one_lt (i := b₁) (by omega)
  obtain ⟨hma, hMa⟩ := min_max_finRotate_pair p a; obtain ⟨hmb, hMb⟩ := min_max_finRotate_pair p b
  rw [chordLinked_def p, hma, hMa, hmb, hMb]
  by_cases hwrap : b₂.val + 1 = 2 * n
  · have hb₂_rot : (finRotate (2 * n) b₂ : ℕ) = 0 := by rw [Fin.coe_finRotate_eq_ite]; simp [hwrap]
    have hlt1 : finRotate (2 * n) b₂ < finRotate (2 * n) a₁ := Fin.lt_def.mpr (by omega)
    have hlt2 : finRotate (2 * n) a₁ < finRotate (2 * n) a₂ := Fin.lt_def.mpr (by omega)
    have hlt3 : finRotate (2 * n) a₂ < finRotate (2 * n) b₁ := Fin.lt_def.mpr (by omega)
    rw [min_eq_left (hlt2.trans hlt3).le, max_eq_right (hlt2.trans hlt3).le,
      min_eq_right (hlt1.trans hlt2).le, max_eq_left (hlt1.trans hlt2).le]
    exact Or.inr ⟨hlt1, hlt2, hlt3⟩
  · have hb₂_rot := Fin.coe_finRotate_of_add_one_lt (i := b₂) (by omega)
    have hlt1 : finRotate (2 * n) a₁ < finRotate (2 * n) a₂ := Fin.lt_def.mpr (by omega)
    have hlt2 : finRotate (2 * n) a₂ < finRotate (2 * n) b₁ := Fin.lt_def.mpr (by omega)
    have hlt3 : finRotate (2 * n) b₁ < finRotate (2 * n) b₂ := Fin.lt_def.mpr (by omega)
    rw [min_eq_left (hlt1.trans hlt2).le, max_eq_right (hlt1.trans hlt2).le,
      min_eq_left (hlt2.trans hlt3).le, max_eq_right (hlt2.trans hlt3).le]
    exact Or.inl ⟨hlt1, hlt2, hlt3⟩

@[simp, grind =] theorem chordLinked_cyclicShift_iff (p : PerfectMatching (Fin (2 * n)))
    (i j : Fin (2 * n)) :
    ChordLinked p.cyclicShift i j ↔
      ChordLinked p (finRotate (2 * n) i) (finRotate (2 * n) j) := by
  refine ⟨chordLinked_of_cyclicShift, fun h ↦ ?_⟩
  have hrev : reverse (reverse p.cyclicShift).cyclicShift = p := by
    rw [reverse_cyclicShift p, ← cyclicShiftEquiv_apply, Equiv.apply_symm_apply, reverse_reverse]
  rw [← hrev, chordLinked_reverse_iff] at h
  have hstep := chordLinked_of_cyclicShift h
  have hrot (x : Fin (2 * n)) : finRotate (2 * n) (finRotate (2 * n) x).rev = x.rev := by
    simpa only [Fin.rev_rev] using Fin.finRotate_rev_finRotate_rev x.rev
  rw [hrot, hrot] at hstep; rwa [← chordLinked_reverse_iff, reverse_reverse] at hstep

private lemma val_finRotate_mod_two (k : ℕ) (x : Fin (2 * k)) :
    (finRotate (2 * k) x).val % 2 = (x.val + 1) % 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Fin.elim0 x
  · rw [Fin.coe_finRotate_eq_ite]; split_ifs <;> omega

@[simp, grind =] theorem isOddChord_cyclicShift_iff (p : PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) : IsOddChord p.cyclicShift i ↔ IsOddChord p (finRotate (2 * n) i) := by
  rw [isOddChord_iff_mod_two_eq, isOddChord_iff_mod_two_eq, cyclicShift_val_apply]
  have h1 := val_finRotate_mod_two n i
  have h2 := val_finRotate_mod_two n ((finRotate (2 * n)).symm (p.val (finRotate (2 * n) i)))
  rw [Equiv.apply_symm_apply] at h2; omega

@[simp, grind =] theorem isEvenChord_cyclicShift_iff (p : PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) : IsEvenChord p.cyclicShift i ↔ IsEvenChord p (finRotate (2 * n) i) := by
  rw [isEvenChord_iff_not_isOddChord, isEvenChord_iff_not_isOddChord, isOddChord_cyclicShift_iff]

/-- Linear concatenation (connected sum) of two perfect matchings along
`BasedOrientedGaussCode.visitAppendEquiv n m`. -/
def append {m : ℕ} (p : PerfectMatching (Fin (2 * n))) (q : PerfectMatching (Fin (2 * m))) :
    PerfectMatching (Fin (2 * (n + m))) :=
  congr (BasedOrientedGaussCode.visitAppendEquiv n m)
    (PerfectMatching.mk (Equiv.sumCongr p.val q.val)
      (by rintro (i | j) <;> simp) (by rintro (i | j) <;> simp))

theorem append_def {m : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) :
    append p q = congr (BasedOrientedGaussCode.visitAppendEquiv n m)
      (PerfectMatching.mk (Equiv.sumCongr p.val q.val)
        (by rintro (i | j) <;> simp) (by rintro (i | j) <;> simp)) := by rfl

@[simp, grind =] theorem append_val_inl {m : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) (i : Fin (2 * n)) :
    (append p q).val (BasedOrientedGaussCode.visitAppendEquiv n m (.inl i)) =
      BasedOrientedGaussCode.visitAppendEquiv n m (.inl (p.val i)) := by simp [append_def]

@[simp, grind =] theorem append_val_inr {m : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) (j : Fin (2 * m)) :
    (append p q).val (BasedOrientedGaussCode.visitAppendEquiv n m (.inr j)) =
      BasedOrientedGaussCode.visitAppendEquiv n m (.inr (q.val j)) := by simp [append_def]

/-- Chords from the left summand and right summand are never linked in `append p q`. -/
@[simp] theorem not_chordLinked_append_inl_inr {m : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) (i : Fin (2 * n)) (j : Fin (2 * m)) :
    ¬ ChordLinked (append p q) (BasedOrientedGaussCode.visitAppendEquiv n m (.inl i))
      (BasedOrientedGaussCode.visitAppendEquiv n m (.inr j)) := by
  have hmax : max (BasedOrientedGaussCode.visitAppendEquiv n m (.inl i))
        ((append p q).val (BasedOrientedGaussCode.visitAppendEquiv n m (.inl i))) <
      min (BasedOrientedGaussCode.visitAppendEquiv n m (.inr j))
        ((append p q).val (BasedOrientedGaussCode.visitAppendEquiv n m (.inr j))) := by
    rw [append_val_inl, append_val_inr]
    rcases max_choice (BasedOrientedGaussCode.visitAppendEquiv n m (.inl i))
        (BasedOrientedGaussCode.visitAppendEquiv n m (.inl (p.val i))) with hm | hm <;>
      rcases min_choice (BasedOrientedGaussCode.visitAppendEquiv n m (.inr j))
        (BasedOrientedGaussCode.visitAppendEquiv n m (.inr (q.val j))) with hn | hn <;>
      rw [hm, hn] <;> exact BasedOrientedGaussCode.visitAppendEquiv_inl_lt_inr _ _
  rw [chordLinked_def]; rintro (⟨_, h₂, _⟩ | ⟨h₁, _, _⟩)
  exacts [lt_asymm hmax h₂,
    lt_asymm ((min_partner_lt_max_partner (append p q) _).trans hmax) h₁]

private lemma chordLinked_strictMono_congr {a b : ℕ} {p : PerfectMatching (Fin (2 * a))}
    {q : PerfectMatching (Fin (2 * b))} {f : Fin (2 * a) → Fin (2 * b)} (hf : StrictMono f)
    (hval : ∀ x, q.val (f x) = f (p.val x)) (i j : Fin (2 * a)) :
    ChordLinked q (f i) (f j) ↔ ChordLinked p i j := by
  have hmin (x : Fin (2 * a)) : min (f x) (q.val (f x)) = f (min x (p.val x)) := by
    rw [hval x]; exact hf.monotone.map_min.symm
  have hmax (x : Fin (2 * a)) : max (f x) (q.val (f x)) = f (max x (p.val x)) := by
    rw [hval x]; exact hf.monotone.map_max.symm
  simp only [chordLinked_def, hmin, hmax, hf.lt_iff_lt]

@[simp, grind =] theorem chordLinked_append_inl_iff {m : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) (i i' : Fin (2 * n)) :
    ChordLinked (append p q) (BasedOrientedGaussCode.visitAppendEquiv n m (.inl i))
      (BasedOrientedGaussCode.visitAppendEquiv n m (.inl i')) ↔ ChordLinked p i i' :=
  chordLinked_strictMono_congr
    (fun _ _ h ↦ BasedOrientedGaussCode.visitAppendEquiv_inl_lt_inl_iff.mpr h)
    (append_val_inl p q) i i'

@[simp, grind =] theorem chordLinked_append_inr_iff {m : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) (j j' : Fin (2 * m)) :
    ChordLinked (append p q) (BasedOrientedGaussCode.visitAppendEquiv n m (.inr j))
      (BasedOrientedGaussCode.visitAppendEquiv n m (.inr j')) ↔ ChordLinked q j j' :=
  chordLinked_strictMono_congr
    (fun _ _ h ↦ BasedOrientedGaussCode.visitAppendEquiv_inr_lt_inr_iff.mpr h)
    (append_val_inr p q) j j'

@[simp, grind =] theorem isOddChord_append_inl_iff {m : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) (i : Fin (2 * n)) :
    IsOddChord (append p q) (BasedOrientedGaussCode.visitAppendEquiv n m (.inl i)) ↔
      IsOddChord p i := by
  simp only [isOddChord_iff_mod_two_eq, append_val_inl,
    BasedOrientedGaussCode.visitAppendEquiv_apply_inl_val]

@[simp, grind =] theorem isOddChord_append_inr_iff {m : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) (j : Fin (2 * m)) :
    IsOddChord (append p q) (BasedOrientedGaussCode.visitAppendEquiv n m (.inr j)) ↔
      IsOddChord q j := by
  simp only [isOddChord_iff_mod_two_eq, append_val_inr,
    BasedOrientedGaussCode.visitAppendEquiv_apply_inr_val]; omega

@[simp, grind =] theorem isEvenChord_append_inl_iff {m : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) (i : Fin (2 * n)) :
    IsEvenChord (append p q) (BasedOrientedGaussCode.visitAppendEquiv n m (.inl i)) ↔
      IsEvenChord p i := by
  rw [isEvenChord_iff_not_isOddChord, isEvenChord_iff_not_isOddChord, isOddChord_append_inl_iff]

@[simp, grind =] theorem isEvenChord_append_inr_iff {m : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) (j : Fin (2 * m)) :
    IsEvenChord (append p q) (BasedOrientedGaussCode.visitAppendEquiv n m (.inr j)) ↔
      IsEvenChord q j := by
  rw [isEvenChord_iff_not_isOddChord, isEvenChord_iff_not_isOddChord, isOddChord_append_inr_iff]

private theorem sigma_mk_eq_of_val {a b : ℕ} (h : a = b)
    {p : PerfectMatching (Fin (2 * a))} {q : PerfectMatching (Fin (2 * b))}
    (hval : ∀ k : Fin (2 * a), (p.val k).val = (q.val (Fin.cast (by omega) k)).val) :
    (⟨a, p⟩ : Σ r, PerfectMatching (Fin (2 * r))) = ⟨b, q⟩ := by
  subst h; congr 1; exact Subtype.ext (Equiv.ext fun k ↦ Fin.ext (hval k))

private theorem fin_cast_eq {a b : ℕ} (h : a = b) {x : Fin a} (y : Fin b) (hv : x.val = y.val) :
    Fin.cast h x = y := Fin.ext hv

/-- Left identity law for `PaperLib.KnotTheory.FreeKnotMatching.empty` under `append`. -/
theorem sigma_empty_append (p : PerfectMatching (Fin (2 * n))) :
    (⟨0 + n, append empty p⟩ : Σ r, PerfectMatching (Fin (2 * r))) = ⟨n, p⟩ := by
  refine sigma_mk_eq_of_val (Nat.zero_add n) fun k ↦ ?_
  obtain ⟨i | j, rfl⟩ := (BasedOrientedGaussCode.visitAppendEquiv 0 n).surjective k
  · exact Fin.elim0 i
  · rw [append_val_inr, fin_cast_eq _ j (by
      rw [BasedOrientedGaussCode.visitAppendEquiv_apply_inr_val]; omega),
      BasedOrientedGaussCode.visitAppendEquiv_apply_inr_val]; omega

/-- Right identity law for `PaperLib.KnotTheory.FreeKnotMatching.empty` under `append`. -/
theorem sigma_append_empty (p : PerfectMatching (Fin (2 * n))) :
    (⟨n + 0, append p empty⟩ : Σ r, PerfectMatching (Fin (2 * r))) = ⟨n, p⟩ := by
  refine sigma_mk_eq_of_val (Nat.add_zero n) fun k ↦ ?_
  obtain ⟨i | j, rfl⟩ := (BasedOrientedGaussCode.visitAppendEquiv n 0).surjective k
  · rw [append_val_inl, fin_cast_eq _ i
        (BasedOrientedGaussCode.visitAppendEquiv_apply_inl_val _ _ _),
      BasedOrientedGaussCode.visitAppendEquiv_apply_inl_val]
  · exact Fin.elim0 j

/-- Associativity of `PaperLib.KnotTheory.FreeKnotMatching.append` in
`Σ r, PerfectMatching (Fin (2 * r))`. -/
theorem sigma_append_assoc {k : ℕ} (p : PerfectMatching (Fin (2 * n)))
    (q : PerfectMatching (Fin (2 * m))) (r : PerfectMatching (Fin (2 * k))) :
    (⟨(n + m) + k, append (append p q) r⟩ : Σ d, PerfectMatching (Fin (2 * d))) =
      ⟨n + (m + k), append p (append q r)⟩ := by
  refine sigma_mk_eq_of_val (Nat.add_assoc n m k) fun idx ↦ ?_
  obtain ⟨xy | z, rfl⟩ := (BasedOrientedGaussCode.visitAppendEquiv (n + m) k).surjective idx
  · obtain ⟨i | j, rfl⟩ := (BasedOrientedGaussCode.visitAppendEquiv n m).surjective xy
    · rw [append_val_inl, append_val_inl, fin_cast_eq _ (BasedOrientedGaussCode.visitAppendEquiv n
          (m + k) (.inl i)) (by simp), append_val_inl]; simp
    · rw [append_val_inl, append_val_inr, fin_cast_eq _ (BasedOrientedGaussCode.visitAppendEquiv n
          (m + k) (.inr (BasedOrientedGaussCode.visitAppendEquiv m k (.inl j)))) (by simp),
        append_val_inr, append_val_inl]; simp
  · rw [append_val_inr, fin_cast_eq _ (BasedOrientedGaussCode.visitAppendEquiv n (m + k)
        (.inr (BasedOrientedGaussCode.visitAppendEquiv m k (.inr z)))) (by simp; omega),
      append_val_inr, append_val_inr]; simp; omega
end Operations

section Quotients

/-- Cyclic-shift setoid on `PerfectMatching (Fin (2 * n))` (oriented free-knot chord diagrams). -/
def orientedCycleSetoid (n : ℕ) : Setoid (PerfectMatching (Fin (2 * n))) :=
  Equiv.Perm.SameCycle.setoid (cyclicShiftEquiv (2 * n))

theorem orientedCycleSetoid_r_iff {n : ℕ} {p q : PerfectMatching (Fin (2 * n))} :
    (orientedCycleSetoid n).r p q ↔ ∃ k : ℤ, (cyclicShiftEquiv (2 * n) ^ k) p = q := Iff.rfl

/-- Dihedral setoid on `PerfectMatching (Fin (2 * n))` modulo cyclic shifts and reversal. -/
def dihedralSetoid (n : ℕ) : Setoid (PerfectMatching (Fin (2 * n))) where
  r p q := ∃ k : ℤ, (cyclicShiftEquiv (2 * n) ^ k) p = q ∨
    (cyclicShiftEquiv (2 * n) ^ k) p = reverse q
  iseqv := ⟨fun p ↦ ⟨0, Or.inl (by simp)⟩, by
    rintro p q ⟨k, hk | hk⟩
    · exact ⟨-k, Or.inl (by simp [← hk])⟩
    · have hrev : (cyclicShiftEquiv (2 * n) ^ (-k)) (reverse p) = q := by
        simpa using congrArg reverse hk
      exact ⟨k, Or.inr (by simp [← hrev])⟩, by
    rintro p q r ⟨k₁, h₁ | h₁⟩ ⟨k₂, h₂ | h₂⟩
    · exact ⟨k₂ + k₁, Or.inl (by rw [zpow_add, Equiv.Perm.mul_apply, h₁, h₂])⟩
    · exact ⟨k₂ + k₁, Or.inr (by rw [zpow_add, Equiv.Perm.mul_apply, h₁, h₂])⟩
    · have hq : (cyclicShiftEquiv (2 * n) ^ (-k₂)) (reverse q) = reverse r := by
        simpa using congrArg reverse h₂
      exact ⟨-k₂ + k₁, Or.inr (by rw [zpow_add, Equiv.Perm.mul_apply, h₁, hq])⟩
    · have hq : (cyclicShiftEquiv (2 * n) ^ (-k₂)) (reverse q) = r := by
        simpa using congrArg reverse h₂
      exact ⟨-k₂ + k₁, Or.inl (by rw [zpow_add, Equiv.Perm.mul_apply, h₁, hq])⟩⟩

theorem dihedralSetoid_r_iff {n : ℕ} {p q : PerfectMatching (Fin (2 * n))} :
    (dihedralSetoid n).r p q ↔
      ∃ k : ℤ, (cyclicShiftEquiv (2 * n) ^ k) p = q ∨
        (cyclicShiftEquiv (2 * n) ^ k) p = reverse q := Iff.rfl
end Quotients
end PaperLib.KnotTheory.FreeKnotMatching

namespace PaperLib.KnotTheory.FreeKnotMatching

open TauCeti PerfectMatching BasedOrientedGaussCode

variable {n : ℕ}
@[simp, grind =] theorem partner_chordLinked_iff (D : BasedOrientedGaussCode n)
    (i j : Fin (2 * n)) : ChordLinked D.partner i j ↔ D.Interlaces (D.visit i) (D.visit j) := by
  rw [D.interlaces_iff_card_filter_Ioo_eq_one i (D.visit j),
    chordLinked_iff_card_filter_Ioo_eq_one D.partner i j]
  have hfilter :
      ({x : Fin (2 * n) | min i (D.partner.val i) < x ∧
          x < max i (D.partner.val i) ∧ chordOf D.partner x = chordOf D.partner j} :
          Finset (Fin (2 * n))) =
        ({x : Fin (2 * n) | min i (D.partner.val i) < x ∧
          x < max i (D.partner.val i) ∧ D.visit x = D.visit j} :
          Finset (Fin (2 * n))) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      chordOf_eq_iff D.partner, D.visit_eq_iff]
  rw [hfilter]

/-- Canonical graph isomorphism between `D.interlaceGraph` on `Fin n` and
`FreeKnotMatching.interlaceGraph D.partner` on `{a : Fin (2 * n) // a < D.partner.val a}`. -/
noncomputable def interlaceGraphIso (D : BasedOrientedGaussCode n) :
    D.interlaceGraph ≃g FreeKnotMatching.interlaceGraph D.partner where
  toFun c := ⟨D.firstVisit c, by rw [D.partner_firstVisit]; exact D.firstVisit_lt_secondVisit c⟩
  invFun a := D.visit a.1
  left_inv c := D.visit_firstVisit c
  right_inv a := Subtype.ext (by
    dsimp only; rw [← D.min_visit_partner_eq_firstVisit a.1, min_eq_left a.2.le])
  map_rel_iff' := by
    intro c d; simp only [Equiv.coe_fn_mk, FreeKnotMatching.interlaceGraph_adj,
      partner_chordLinked_iff, visit_firstVisit, BasedOrientedGaussCode.interlaceGraph_adj]

@[simp, grind =] theorem interlaceGraphIso_apply_val (D : BasedOrientedGaussCode n) (c : Fin n) :
    (interlaceGraphIso D c : Fin (2 * n)) = D.firstVisit c := by rfl

@[simp, grind =] theorem interlaceGraphIso_symm_apply (D : BasedOrientedGaussCode n)
    (a : {a : Fin (2 * n) // a < D.partner.val a}) :
    (interlaceGraphIso D).symm a = D.visit a.1 := by rfl

@[simp, grind =] theorem interlaceGraphIso_visit (D : BasedOrientedGaussCode n)
    (i : Fin (2 * n)) : interlaceGraphIso D (D.visit i) = chordOf D.partner i :=
  Subtype.ext (by simp [D.min_visit_partner_eq_firstVisit])

@[simp] theorem degree_partner_chordOf (D : BasedOrientedGaussCode n) (i : Fin (2 * n)) :
    (FreeKnotMatching.interlaceGraph D.partner).degree (chordOf D.partner i) =
      D.interlaceGraph.degree (D.visit i) := by
  rw [← interlaceGraphIso_visit D i, (interlaceGraphIso D).degree_eq (D.visit i)]

/-- A based oriented Gauss code is even iff every chord of its partner matching is even. -/
theorem isEven_iff_forall_isEvenChord (D : BasedOrientedGaussCode n) :
    D.IsEven ↔ ∀ i : Fin (2 * n), IsEvenChord D.partner i := by
  rw [D.isEven_iff_mod_two_ne]
  exact forall_congr' fun i ↦ (isEvenChord_iff_mod_two_ne D.partner i).symm

theorem partner_reverse_eq (D : BasedOrientedGaussCode n) :
    D.reverse.partner = FreeKnotMatching.reverse D.partner :=
  Subtype.ext (Equiv.ext fun i ↦ by rw [D.partner_reverse i, reverse_val_apply D.partner])

theorem partner_append {m : ℕ} (D : BasedOrientedGaussCode n)
    (E : BasedOrientedGaussCode m) :
    (D.append E).partner = FreeKnotMatching.append D.partner E.partner := by
  refine Subtype.ext (Equiv.ext fun k ↦ ?_)
  obtain ⟨i | j, rfl⟩ := (visitAppendEquiv n m).surjective k
  exacts [by rw [partner_append_inl, append_val_inl],
    by rw [partner_append_inr, append_val_inr]]
end PaperLib.KnotTheory.FreeKnotMatching

namespace PaperLib.KnotTheory

open TauCeti

/-- Compact oriented free-knot chord diagrams with `n` chords (linear matchings modulo cyclic
basepoint shift). -/
def OrientedFreeKnotDiagram (n : ℕ) : Type := Quotient (FreeKnotMatching.orientedCycleSetoid n)

/-- Compact unoriented free-knot chord diagrams with `n` chords (the dihedral quotient modulo
cyclic shifts and orientation reversal). -/
def FreeKnotDiagram (n : ℕ) : Type := Quotient (FreeKnotMatching.dihedralSetoid n)

end PaperLib.KnotTheory

namespace PaperLib.KnotTheory.FreeKnotMatching

open TauCeti PerfectMatching

variable {n : ℕ}
/-- Project `p : PerfectMatching (Fin (2 * n))` to
`PaperLib.KnotTheory.OrientedFreeKnotDiagram n`. -/
def toOrientedFreeKnotDiagram (p : PerfectMatching (Fin (2 * n))) : OrientedFreeKnotDiagram n :=
  Quotient.mk (orientedCycleSetoid n) p

theorem toOrientedFreeKnotDiagram_eq_iff {p q : PerfectMatching (Fin (2 * n))} :
    toOrientedFreeKnotDiagram p = toOrientedFreeKnotDiagram q ↔
      ∃ k : ℤ, (cyclicShiftEquiv (2 * n) ^ k) p = q := Quotient.eq

@[simp] theorem toOrientedFreeKnotDiagram_cyclicShift (p : PerfectMatching (Fin (2 * n))) :
    toOrientedFreeKnotDiagram p.cyclicShift = toOrientedFreeKnotDiagram p :=
  toOrientedFreeKnotDiagram_eq_iff.mpr ⟨-1, by
    rw [zpow_neg_one, Equiv.Perm.inv_def, ← cyclicShiftEquiv_apply, Equiv.symm_apply_apply]⟩

theorem toOrientedFreeKnotDiagram_cyclicShift_symm (p : PerfectMatching (Fin (2 * n))) :
    toOrientedFreeKnotDiagram ((cyclicShiftEquiv (2 * n)).symm p) =
      toOrientedFreeKnotDiagram p :=
  toOrientedFreeKnotDiagram_eq_iff.mpr ⟨1, by rw [zpow_one, Equiv.apply_symm_apply]⟩

theorem toOrientedFreeKnotDiagram_surjective :
    Function.Surjective (toOrientedFreeKnotDiagram (n := n)) := Quotient.mk_surjective

/-- Project `p : PerfectMatching (Fin (2 * n))` to `PaperLib.KnotTheory.FreeKnotDiagram n`. -/
def toFreeKnotDiagram (p : PerfectMatching (Fin (2 * n))) : FreeKnotDiagram n :=
  Quotient.mk (dihedralSetoid n) p

/-- Equality in `PaperLib.KnotTheory.FreeKnotDiagram n` holds iff two matchings agree up to
cyclic shift and reversal. -/
theorem toFreeKnotDiagram_eq_iff {p q : PerfectMatching (Fin (2 * n))} :
    toFreeKnotDiagram p = toFreeKnotDiagram q ↔
      ∃ k : ℤ, (cyclicShiftEquiv (2 * n) ^ k) p = q ∨
        (cyclicShiftEquiv (2 * n) ^ k) p = reverse q := Quotient.eq

/-- Forward cyclic shift preserves the compact free-knot chord diagram. -/
@[simp] theorem toFreeKnotDiagram_cyclicShift (p : PerfectMatching (Fin (2 * n))) :
    toFreeKnotDiagram p.cyclicShift = toFreeKnotDiagram p :=
  toFreeKnotDiagram_eq_iff.mpr ⟨-1, Or.inl (by
    rw [zpow_neg_one, Equiv.Perm.inv_def, ← cyclicShiftEquiv_apply, Equiv.symm_apply_apply])⟩

theorem toFreeKnotDiagram_cyclicShift_symm (p : PerfectMatching (Fin (2 * n))) :
    toFreeKnotDiagram ((cyclicShiftEquiv (2 * n)).symm p) = toFreeKnotDiagram p :=
  toFreeKnotDiagram_eq_iff.mpr ⟨1, Or.inl (by rw [zpow_one, Equiv.apply_symm_apply])⟩

/-- Orientation reversal preserves the compact free-knot chord diagram. -/
@[simp] theorem toFreeKnotDiagram_reverse (p : PerfectMatching (Fin (2 * n))) :
    toFreeKnotDiagram (reverse p) = toFreeKnotDiagram p :=
  toFreeKnotDiagram_eq_iff.mpr ⟨0, Or.inr (by simp)⟩

theorem toFreeKnotDiagram_surjective :
    Function.Surjective (toFreeKnotDiagram (n := n)) := Quotient.mk_surjective
end PaperLib.KnotTheory.FreeKnotMatching

namespace PaperLib.KnotTheory.OrientedFreeKnotDiagram

open TauCeti

variable {n : ℕ}
/-- Universal descent of cyclic-shift-invariant maps to `OrientedFreeKnotDiagram n`. -/
protected def lift {α : Sort*} (f : PerfectMatching (Fin (2 * n)) → α)
    (hrot : ∀ p, f p.cyclicShift = f p) : OrientedFreeKnotDiagram n → α :=
  Quotient.lift f fun _ _ h ↦ Equiv.Perm.SameCycle.apply_eq_of_apply_eq h fun p ↦ by
    rw [PerfectMatching.cyclicShiftEquiv_apply]; exact hrot p

@[simp] protected theorem lift_toOrientedFreeKnotDiagram {α : Sort*}
    (f : PerfectMatching (Fin (2 * n)) → α) (hrot : ∀ p, f p.cyclicShift = f p)
    (p : PerfectMatching (Fin (2 * n))) :
    OrientedFreeKnotDiagram.lift f hrot (FreeKnotMatching.toOrientedFreeKnotDiagram p) =
      f p := by rfl

/-- Induction principle for `OrientedFreeKnotDiagram` via linear representatives. -/
@[elab_as_elim] protected theorem inductionOn {motive : OrientedFreeKnotDiagram n → Prop}
    (D : OrientedFreeKnotDiagram n)
    (h : ∀ p : PerfectMatching (Fin (2 * n)),
      motive (FreeKnotMatching.toOrientedFreeKnotDiagram p)) : motive D :=
  Quotient.inductionOn D h

/-- Reverse the orientation of an oriented free-knot chord diagram. -/
def reverse (D : OrientedFreeKnotDiagram n) : OrientedFreeKnotDiagram n :=
  Quotient.map' FreeKnotMatching.reverse (fun _ _ h ↦ by
    have hrev : ∀ p : PerfectMatching (Fin (2 * n)),
        FreeKnotMatching.reverse (PerfectMatching.cyclicShiftEquiv (2 * n) p) =
          (PerfectMatching.cyclicShiftEquiv (2 * n)).symm (FreeKnotMatching.reverse p) :=
      fun p ↦ by rw [PerfectMatching.cyclicShiftEquiv_apply, FreeKnotMatching.reverse_cyclicShift]
    exact Equiv.Perm.sameCycle_inv.mp (Equiv.Perm.SameCycle.map h hrev)) D

@[simp] theorem reverse_toOrientedFreeKnotDiagram (p : PerfectMatching (Fin (2 * n))) :
    (FreeKnotMatching.toOrientedFreeKnotDiagram p).reverse =
      FreeKnotMatching.toOrientedFreeKnotDiagram (FreeKnotMatching.reverse p) :=
  Quotient.sound (FreeKnotMatching.orientedCycleSetoid_r_iff.mpr ⟨0, by simp⟩)

@[simp] theorem reverse_reverse (D : OrientedFreeKnotDiagram n) : D.reverse.reverse = D :=
  D.inductionOn fun _ ↦ by simp

/-- Forget the orientation of an oriented free-knot chord diagram. -/
def forgetOrientation (D : OrientedFreeKnotDiagram n) : FreeKnotDiagram n :=
  OrientedFreeKnotDiagram.lift FreeKnotMatching.toFreeKnotDiagram
    FreeKnotMatching.toFreeKnotDiagram_cyclicShift D

@[simp] theorem forgetOrientation_toOrientedFreeKnotDiagram
    (p : PerfectMatching (Fin (2 * n))) :
    (FreeKnotMatching.toOrientedFreeKnotDiagram p).forgetOrientation =
      FreeKnotMatching.toFreeKnotDiagram p :=
  OrientedFreeKnotDiagram.lift_toOrientedFreeKnotDiagram _ _ p

@[simp] theorem forgetOrientation_reverse (D : OrientedFreeKnotDiagram n) :
    D.reverse.forgetOrientation = D.forgetOrientation := D.inductionOn fun _ ↦ by simp

@[simp] theorem forgetOrientation_eq_iff {D₁ D₂ : OrientedFreeKnotDiagram n} :
    D₁.forgetOrientation = D₂.forgetOrientation ↔ D₁ = D₂ ∨ D₁ = D₂.reverse := by
  refine D₁.inductionOn fun p ↦ D₂.inductionOn fun q ↦ ?_
  simp only [forgetOrientation_toOrientedFreeKnotDiagram, FreeKnotMatching.toFreeKnotDiagram_eq_iff,
    reverse_toOrientedFreeKnotDiagram, FreeKnotMatching.toOrientedFreeKnotDiagram_eq_iff, exists_or]

theorem forgetOrientation_surjective :
    Function.Surjective (forgetOrientation (n := n)) := fun q ↦
  let ⟨p, hp⟩ := FreeKnotMatching.toFreeKnotDiagram_surjective q
  ⟨FreeKnotMatching.toOrientedFreeKnotDiagram p,
    hp ▸ forgetOrientation_toOrientedFreeKnotDiagram p⟩
end PaperLib.KnotTheory.OrientedFreeKnotDiagram

namespace PaperLib.KnotTheory.FreeKnotDiagram

open TauCeti

variable {n : ℕ}
/-- Universal descent of cyclic-shift- and reversal-invariant maps to `FreeKnotDiagram n`. -/
protected def lift {α : Sort*} (f : PerfectMatching (Fin (2 * n)) → α)
    (hrot : ∀ p, f p.cyclicShift = f p) (hrev : ∀ p, f (FreeKnotMatching.reverse p) = f p) :
    FreeKnotDiagram n → α :=
  Quotient.lift f fun _ q h ↦ by
    have hrot' : ∀ p, f (PerfectMatching.cyclicShiftEquiv (2 * n) p) = f p := fun p ↦ by
      rw [PerfectMatching.cyclicShiftEquiv_apply]; exact hrot p
    rcases h with ⟨k, hk | hk⟩
    exacts [Equiv.Perm.SameCycle.apply_eq_of_apply_eq ⟨k, hk⟩ hrot',
      (Equiv.Perm.SameCycle.apply_eq_of_apply_eq ⟨k, hk⟩ hrot').trans (hrev q)]

@[simp] protected theorem lift_toFreeKnotDiagram {α : Sort*}
    (f : PerfectMatching (Fin (2 * n)) → α) (hrot : ∀ p, f p.cyclicShift = f p)
    (hrev : ∀ p, f (FreeKnotMatching.reverse p) = f p) (p : PerfectMatching (Fin (2 * n))) :
    FreeKnotDiagram.lift f hrot hrev (FreeKnotMatching.toFreeKnotDiagram p) = f p := by rfl

/-- Induction principle for `FreeKnotDiagram` via linear representatives. -/
@[elab_as_elim] protected theorem inductionOn {motive : FreeKnotDiagram n → Prop}
    (D : FreeKnotDiagram n)
    (h : ∀ p : PerfectMatching (Fin (2 * n)), motive (FreeKnotMatching.toFreeKnotDiagram p)) :
    motive D :=
  Quotient.inductionOn D h
end PaperLib.KnotTheory.FreeKnotDiagram

namespace PaperLib.KnotTheory.FreeKnotMatching

open TauCeti PerfectMatching

section OddChordCount
variable {n : ℕ}
/-- Number of odd chords of a perfect matching `p : PerfectMatching (Fin (2 * n))`. -/
def oddChordCount (p : PerfectMatching (Fin (2 * n))) : ℕ :=
  (Finset.univ.filter fun a : Fin (2 * n) ↦ a < p.val a ∧ IsOddChord p a).card

theorem oddChordCount_def (p : PerfectMatching (Fin (2 * n))) : oddChordCount p =
    (Finset.univ.filter fun a : Fin (2 * n) ↦ a < p.val a ∧ IsOddChord p a).card := by rfl

private lemma two_mul_oddChordCount (p : PerfectMatching (Fin (2 * n))) :
    2 * oddChordCount p = (Finset.univ.filter fun i : Fin (2 * n) ↦ IsOddChord p i).card := by
  have hdisj : Disjoint (Finset.univ.filter fun a : Fin (2 * n) ↦ a < p.val a ∧ IsOddChord p a)
      (Finset.univ.filter fun a : Fin (2 * n) ↦ p.val a < a ∧ IsOddChord p a) :=
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1.1 h2.1
  have hunion : (Finset.univ.filter fun i : Fin (2 * n) ↦ IsOddChord p i) =
      (Finset.univ.filter fun a : Fin (2 * n) ↦ a < p.val a ∧ IsOddChord p a) ∪
        (Finset.univ.filter fun a : Fin (2 * n) ↦ p.val a < a ∧ IsOddChord p a) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne (p.apply_ne i).symm with h | h <;> tauto
  have hswap : (Finset.univ.filter fun a : Fin (2 * n) ↦ p.val a < a ∧ IsOddChord p a).card =
      oddChordCount p := by
    rw [oddChordCount_def]; refine Finset.card_equiv p.val fun a ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p.apply_apply, isOddChord_partner_iff,
      and_comm]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hswap, ← oddChordCount_def, two_mul]

@[simp] theorem oddChordCount_cyclicShift (p : PerfectMatching (Fin (2 * n))) :
    oddChordCount p.cyclicShift = oddChordCount p :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
    rw [two_mul_oddChordCount, two_mul_oddChordCount]
    exact Finset.card_equiv (finRotate (2 * n)) fun _ ↦ by simp)

@[simp] theorem oddChordCount_reverse (p : PerfectMatching (Fin (2 * n))) :
    oddChordCount (reverse p) = oddChordCount p :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
    rw [two_mul_oddChordCount, two_mul_oddChordCount]
    exact Finset.card_equiv Fin.revPerm fun _ ↦ by simp)
end OddChordCount
end PaperLib.KnotTheory.FreeKnotMatching

namespace PaperLib.KnotTheory.FreeKnotDiagram

open TauCeti

variable {n : ℕ}
/-- Number of odd chords of a compact free-knot chord diagram. -/
def oddChordCount (D : FreeKnotDiagram n) : ℕ :=
  FreeKnotDiagram.lift FreeKnotMatching.oddChordCount
    FreeKnotMatching.oddChordCount_cyclicShift FreeKnotMatching.oddChordCount_reverse D

@[simp] theorem oddChordCount_toFreeKnotDiagram (p : PerfectMatching (Fin (2 * n))) :
    (FreeKnotMatching.toFreeKnotDiagram p).oddChordCount = FreeKnotMatching.oddChordCount p := by
  rfl

/-- Every compact free-knot chord diagram has evenly many odd chords. -/
theorem even_oddChordCount (D : FreeKnotDiagram n) : Even D.oddChordCount :=
  D.inductionOn fun p ↦ FreeKnotMatching.even_card_isOddChord_filter p
end PaperLib.KnotTheory.FreeKnotDiagram

namespace PaperLib.KnotTheory.FreeKnotMatching

open TauCeti PerfectMatching

section Witnesses
/-- Concrete `2`-crossing perfect matching `{0, 2}, {1, 3}` consisting of two linked odd
chords. -/
def linkedTwoChord : PerfectMatching (Fin (2 * 2)) :=
  PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)

@[simp] theorem linkedTwoChord_val :
    linkedTwoChord.val = Equiv.swap 0 2 * Equiv.swap 1 3 := by simp [linkedTwoChord]

/-- Concrete `2`-crossing perfect matching `{0, 1}, {2, 3}` consisting of two unlinked even
chords. -/
def unlinkedTwoChord : PerfectMatching (Fin (2 * 2)) :=
  PerfectMatching.mk (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)

@[simp] theorem unlinkedTwoChord_val :
    unlinkedTwoChord.val = Equiv.swap 0 1 * Equiv.swap 2 3 := by simp [unlinkedTwoChord]

/-- Separation witness on `2` crossings: `linkedTwoChord` has two linked odd chords, whereas
`unlinkedTwoChord` has two unlinked even chords, and their compact free-knot diagrams are
distinct. -/
theorem exists_two_crossing_chord_separation :
    ChordLinked linkedTwoChord 0 1 ∧ IsOddChord linkedTwoChord 0 ∧
      IsOddChord linkedTwoChord 1 ∧ oddChordCount linkedTwoChord = 2 ∧
      (∀ i j : Fin (2 * 2), ¬ ChordLinked unlinkedTwoChord i j) ∧
      IsEvenChord unlinkedTwoChord 0 ∧ IsEvenChord unlinkedTwoChord 2 ∧
      oddChordCount unlinkedTwoChord = 0 ∧
      toFreeKnotDiagram linkedTwoChord ≠ toFreeKnotDiagram unlinkedTwoChord := by
  have hl : ChordLinked linkedTwoChord 0 1 ∧ IsOddChord linkedTwoChord 0 ∧
      IsOddChord linkedTwoChord 1 := by
    rw [chordLinked_def, isOddChord_iff_mod_two_eq, isOddChord_iff_mod_two_eq, linkedTwoChord_val]
    decide
  have hlcnt : oddChordCount linkedTwoChord = 2 := by
    rw [oddChordCount_def]; simp only [isOddChord_iff_mod_two_eq, linkedTwoChord_val]; decide
  have hu : ∀ i j : Fin (2 * 2), ¬ ChordLinked unlinkedTwoChord i j := fun i j ↦ by
    rw [chordLinked_def, unlinkedTwoChord_val]; revert i j; decide
  have hue : IsEvenChord unlinkedTwoChord 0 ∧ IsEvenChord unlinkedTwoChord 2 := by
    rw [isEvenChord_iff_mod_two_ne, isEvenChord_iff_mod_two_ne, unlinkedTwoChord_val]; decide
  have hucnt : oddChordCount unlinkedTwoChord = 0 := by
    rw [oddChordCount_def]; simp only [isOddChord_iff_mod_two_eq, unlinkedTwoChord_val]; decide
  have hsep : toFreeKnotDiagram linkedTwoChord ≠ toFreeKnotDiagram unlinkedTwoChord := fun h ↦ by
    have hc := congrArg FreeKnotDiagram.oddChordCount h
    simp only [FreeKnotDiagram.oddChordCount_toFreeKnotDiagram, hlcnt, hucnt] at hc; omega
  exact ⟨hl.1, hl.2.1, hl.2.2, hlcnt, hu, hue.1, hue.2, hucnt, hsep⟩

/-- Non-vacuity witness on `3` crossings: `fin6TypeIIRep` (`{0, 2}, {1, 4}, {3, 5}`) has `2` odd
chords (`{0, 2}` and `{3, 5}`) and `1` even chord (`{1, 4}` of degree `2`). -/
theorem exists_three_crossing_two_odd_one_even :
    let p : PerfectMatching (Fin (2 * 3)) := fin6TypeIIRep
    IsOddChord p 0 ∧ IsEvenChord p 1 ∧ IsOddChord p 3 ∧
      (interlaceGraph p).degree (chordOf p 1) = 2 ∧
      (Finset.univ.filter fun a : Fin (2 * 3) ↦ a < p.val a ∧ IsOddChord p a).card = 2 ∧
      (Finset.univ.filter fun a : Fin (2 * 3) ↦ a < p.val a ∧ IsEvenChord p a).card = 1 := by
  let p : PerfectMatching (Fin (2 * 3)) := fin6TypeIIRep
  have hv : p.val = Equiv.swap (0 : Fin 6) 2 * Equiv.swap 1 4 * Equiv.swap 3 5 := fin6TypeIIRep_val
  have ho0 : IsOddChord p 0 := by rw [isOddChord_iff_mod_two_eq, hv]; decide
  have he1 : IsEvenChord p 1 := by rw [isEvenChord_iff_mod_two_ne, hv]; decide
  have ho3 : IsOddChord p 3 := by rw [isOddChord_iff_mod_two_eq, hv]; decide
  have hdeg1 : (interlaceGraph p).degree (chordOf p 1) = 2 := by
    have hadj (j : Fin (2 * 3)) (hj : j = 0 ∨ j = 3) :
        (interlaceGraph p).Adj (chordOf p 1) (chordOf p j) := by
      rw [interlaceGraph_adj, chordOf_val, chordOf_val, chordLinked_min_left, chordLinked_comm,
        chordLinked_min_left, chordLinked_comm, chordLinked_def, hv]
      rcases hj with rfl | rfl <;> decide
    have hne : chordOf p 0 ≠ chordOf p 3 := fun h ↦ by
      rw [chordOf_eq_iff, hv] at h; revert h; decide
    have ha_cases : ∀ x : Fin 6, x < (Equiv.swap (0 : Fin 6) 2 * Equiv.swap 1 4 *
        Equiv.swap 3 5 : Equiv.Perm (Fin 6)) x → x = 0 ∨ x = 1 ∨ x = 3 := by decide
    have hnb : (interlaceGraph p).neighborFinset (chordOf p 1) = {chordOf p 0, chordOf p 3} := by
      ext c; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun hc ↦ by rcases hc with rfl | rfl <;> exact hadj _ (by simp)⟩
      obtain ⟨a, ha⟩ := c; have hmem : a < _ := hv ▸ ha
      rcases ha_cases a hmem with rfl | rfl | rfl
      · exact Or.inl (chordOf_coe p ⟨0, ha⟩).symm
      · rw [show (⟨1, ha⟩ : {x : Fin (2 * 3) // x < p.val x}) = chordOf p 1 from
          (chordOf_coe p ⟨1, ha⟩).symm] at h
        exact absurd h ((interlaceGraph p).loopless.irrefl _)
      · exact Or.inr (chordOf_coe p ⟨3, ha⟩).symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]
  have hcnt_odd : (Finset.univ.filter fun a : Fin (2 * 3) ↦ a < p.val a ∧ IsOddChord p a).card =
      2 := by
    simp only [isOddChord_iff_mod_two_eq]; rw [show (Finset.univ.filter fun a : Fin (2 * 3) ↦
      a < p.val a ∧ a.val % 2 = (p.val a).val % 2).card = 2 from by
        change (Finset.univ.filter fun a : Fin 6 ↦ _).card = 2; rw [hv]; decide]
  have hcnt_even : (Finset.univ.filter fun a : Fin (2 * 3) ↦ a < p.val a ∧ IsEvenChord p a).card =
      1 := by
    simp only [isEvenChord_iff_mod_two_ne]; rw [show (Finset.univ.filter fun a : Fin (2 * 3) ↦
      a < p.val a ∧ a.val % 2 ≠ (p.val a).val % 2).card = 1 from by
        change (Finset.univ.filter fun a : Fin 6 ↦ _).card = 1; rw [hv]; decide]
  exact ⟨ho0, he1, ho3, hdeg1, hcnt_odd, hcnt_even⟩
end Witnesses
end PaperLib.KnotTheory.FreeKnotMatching
