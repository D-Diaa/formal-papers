module

public import PaperLib.Combinatorics.Words.Christoffel
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-!
# Bulgarian Solitaire Moves, Diagonal Potentials, and Binary Necklaces

Combinatorics of Bulgarian solitaire on `Nat.Partition n` and `YoungDiagram`, together with the
binary necklace algebra on `Cycle Bool` parameterizing recurrent orbits (under standard Lean
axioms):

1. **Binary necklaces (`Cycle`)**: `1`-bead weight `PaperLib.Cycle.countTrue`, concatenation
   powers `PaperLib.Cycle.repeatPow` (`PaperLib.List.IsRotated.flatten_replicate`), primitivity
   `PaperLib.Cycle.IsPrimitive` (`PaperLib.List.IsRotated.isPrimitive_iff`,
   `PaperLib.Cycle.isPrimitive_iff_forall_repeatPow`), complementation
   `PaperLib.Cycle.beadComplement`, non-monochromaticity (`≥ 2`), and size
   `PaperLib.Cycle.necklacePartitionSize`.
2. **Forward solitaire and diagonal potential**: sorted parts
   `PaperLib.Nat.Partition.sortedParts`, forward moves
   `PaperLib.Nat.Partition.bulgarianSolitaire` (`PaperLib.Nat.Partition.bulgarianSolitaire_sum`)
   and `PaperLib.YoungDiagram.bulgarianSolitaire`, row lengths
   `PaperLib.YoungDiagram.rowLen_bulgarianSolitaire`, diagonal potential
   `PaperLib.YoungDiagram.diagWeight` (`PaperLib.YoungDiagram.diagWeight_bulgarianSolitaire_add`),
   and anti-diagonal cyclic shifts when `μ.rowLen 0 ≤ μ.colLen 0 + 1`.
3. **Reverse Bulgarian solitaire**: playable 0-based part indices
   `PaperLib.Nat.Partition.IsPlayablePart`, partial reverse moves
   `PaperLib.Nat.Partition.revBulgarianSolitaire`, sorted-part and part-count formulas,
   right-inversion, coincidence at equal part sizes, and completeness of reverse moves for `n ≠ 0`.

## Main definitions

- `PaperLib.Cycle.countTrue`, `PaperLib.Cycle.repeatPow`, `PaperLib.Cycle.IsPrimitive`,
  `PaperLib.Cycle.beadComplement`, `PaperLib.Cycle.necklacePartitionSize`.
- `PaperLib.Nat.Partition.sortedParts`, `PaperLib.Nat.Partition.bulgarianSolitaire`,
  `PaperLib.YoungDiagram.bulgarianSolitaire`.
- `PaperLib.YoungDiagram.diagWeight`.
- `PaperLib.Nat.Partition.IsPlayablePart`, `PaperLib.Nat.Partition.revBulgarianSolitaire`.

## Main results

- `PaperLib.List.IsRotated.flatten_replicate`, `PaperLib.List.IsRotated.isPrimitive_iff`,
  `PaperLib.Cycle.isPrimitive_iff_forall_repeatPow`, `PaperLib.Cycle.IsPrimitive.countTrue_pos`,
  `PaperLib.Cycle.IsPrimitive.countTrue_lt_length`,
  `PaperLib.Cycle.isPrimitive_beadComplement_iff`.
- `PaperLib.YoungDiagram.bulgarianSolitaire_ofPartition`,
  `PaperLib.YoungDiagram.rowLen_bulgarianSolitaire`,
  `PaperLib.YoungDiagram.diagWeight_eq_sum_rowLen`,
  `PaperLib.YoungDiagram.diagWeight_bulgarianSolitaire_add`,
  `PaperLib.YoungDiagram.diagWeight_bulgarianSolitaire_le`,
  `PaperLib.YoungDiagram.diagWeight_bulgarianSolitaire_eq_iff`,
  `PaperLib.YoungDiagram.mem_bulgarianSolitaire_zero_iff`,
  `PaperLib.YoungDiagram.mem_bulgarianSolitaire_succ_iff`.
- `PaperLib.Nat.Partition.sortedParts_of_revBulgarianSolitaire`,
  `PaperLib.Nat.Partition.card_parts_of_revBulgarianSolitaire`,
  `PaperLib.Nat.Partition.bulgarianSolitaire_of_revBulgarianSolitaire`,
  `PaperLib.Nat.Partition.revBulgarianSolitaire_eq_revBulgarianSolitaire_iff`,
  `PaperLib.Nat.Partition.exists_revBulgarianSolitaire_of_bulgarianSolitaire_eq`.

## References

- Jørgen Brandt, *Cycles of Partitions*, Proc. Amer. Math. Soc. **85** (1982), 483--486,
  doi:10.1090/s0002-9939-1982-0656129-5.
- Ethan Akin and Morton Davis, *Bulgarian Solitaire*, Amer. Math. Monthly **92** (1985),
  237--250.
- George E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  doi:10.1017/cbo9780511608650.
- Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University
  Press, 2012, ISBN 978-1-107-60262-5.
-/

public section

open scoped Finset

/-! ### Binary necklaces, concatenation powers, primitivity, and partition sizes -/

namespace PaperLib.List

private lemma flatten_replicate_succ_append {α : Type*} (u v : List α) :
    ∀ m : ℕ, (List.replicate (m + 1) (u ++ v)).flatten =
      u ++ ((List.replicate m (v ++ u)).flatten ++ v)
  | 0 => by simp
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, flatten_replicate_succ_append u v m,
      List.replicate_succ, List.flatten_cons]
    simp only [List.append_assoc]

/-- Rotational invariance of `k`-fold list concatenation: if `l₁ ~r l₂`, then
`(List.replicate k l₁).flatten ~r (List.replicate k l₂).flatten`. -/
theorem IsRotated.flatten_replicate {α : Type*} {l₁ l₂ : List α} (h : l₁ ~r l₂) (k : ℕ) :
    (List.replicate k l₁).flatten ~r (List.replicate k l₂).flatten := by
  rcases k with _ | m
  · simp
  · rcases eq_or_ne l₁ [] with rfl | hne
    · rw [List.isRotated_nil_iff'] at h; subst h; exact _root_.List.IsRotated.refl _
    · obtain ⟨d, rfl⟩ := h
      have hr : d % l₁.length < l₁.length := Nat.mod_lt d (List.length_pos_of_ne_nil hne)
      set u := l₁.take (d % l₁.length); set v := l₁.drop (d % l₁.length)
      set W := (List.replicate m (v ++ u)).flatten
      have hl₁ : l₁ = u ++ v := (List.take_append_drop _ l₁).symm
      have hl₂ : l₁.rotate d = v ++ u := by
        rw [← List.rotate_mod, List.rotate_eq_drop_append_take hr.le]
      rw [show (List.replicate (m + 1) l₁).flatten = u ++ (W ++ v) by
          rw [hl₁, flatten_replicate_succ_append u v m],
        show (List.replicate (m + 1) (l₁.rotate d)).flatten = (W ++ v) ++ u by
          rw [hl₂, List.replicate_succ', List.flatten_append, List.flatten_singleton,
            ← List.append_assoc]]
      exact List.isRotated_append

private lemma rotate_eq_self_of_isRotated {α : Type*} {l₁ l₂ : List α} (h : l₁ ~r l₂) {d : ℕ}
    (hd : l₁.rotate d = l₁) : l₂.rotate d = l₂ := by
  obtain ⟨k, rfl⟩ := h; rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, hd]

/-- Rotational invariance of word primitivity: cyclic conjugates are simultaneously primitive. -/
theorem IsRotated.isPrimitive_iff {α : Type*} {l₁ l₂ : List α} (h : l₁ ~r l₂) :
    l₁.IsPrimitive ↔ l₂.IsPrimitive := by
  have hlen : l₁.length = l₂.length := h.perm.length_eq
  have hnil : l₁ ≠ [] ↔ l₂ ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, ← List.length_pos_iff_ne_nil, hlen]
  simp only [_root_.List.isPrimitive_iff, hnil, hlen]; exact and_congr_right fun _ ↦
    ⟨fun hp d hd0 hdl hr ↦ hp d hd0 hdl (rotate_eq_self_of_isRotated h.symm hr),
      fun hp d hd0 hdl hr ↦ hp d hd0 hdl (rotate_eq_self_of_isRotated h hr)⟩

end PaperLib.List

namespace PaperLib.Cycle

open _root_.Cycle

/-- Number of `true` beads in a binary necklace `s : Cycle Bool`. -/
def countTrue (s : Cycle Bool) : ℕ :=
  Quot.liftOn s List.countTrue fun l₁ _ h ↦ by
    obtain ⟨k, rfl⟩ := h; exact (List.countTrue_rotate l₁ k).symm

/-- `PaperLib.Cycle.countTrue` expressed as the multiplicity of `true` in `s.toMultiset`. -/
theorem countTrue_def (s : Cycle Bool) : countTrue s = s.toMultiset.count true :=
  Quot.inductionOn s fun l ↦ by
    rw [mk_eq_coe, show countTrue (l : Cycle Bool) = l.countTrue from rfl,
      List.countTrue_def, coe_toMultiset, Multiset.coe_count]

/-- Coercing a binary list `l` to `Cycle Bool` preserves `countTrue`. -/
@[simp, grind =] theorem countTrue_coe (l : List Bool) :
    countTrue (l : Cycle Bool) = l.countTrue := by rfl

/-- The empty binary necklace has zero `true` beads. -/
@[simp, grind =] theorem countTrue_nil :
    countTrue (_root_.Cycle.nil : Cycle Bool) = 0 := by rfl

/-- The number of `true` beads in a binary necklace is at most its length. -/
theorem countTrue_le_length (s : Cycle Bool) : countTrue s ≤ s.length :=
  Quot.inductionOn s List.countTrue_le_length

/-- The `k`-fold concatenation power of a cycle `s : Cycle α`, lifting `k`-fold list repetition. -/
def repeatPow {α : Type*} (s : Cycle α) (k : ℕ) : Cycle α :=
  Quot.map (fun l : List α ↦ (List.replicate k l).flatten)
    (fun _ _ h ↦ PaperLib.List.IsRotated.flatten_replicate h k) s

/-- Unfolded `Quot.map` characterization of `PaperLib.Cycle.repeatPow`. -/
theorem repeatPow_def {α : Type*} (s : Cycle α) (k : ℕ) :
    repeatPow s k = Quot.map (fun l : List α ↦ (List.replicate k l).flatten)
      (fun _ _ h ↦ PaperLib.List.IsRotated.flatten_replicate h k) s := by rfl

/-- Evaluation of `PaperLib.Cycle.repeatPow` on a coerced list `l : List α`. -/
@[simp, grind =] theorem repeatPow_coe {α : Type*} (l : List α) (k : ℕ) :
    repeatPow (l : Cycle α) k = ((List.replicate k l).flatten : Cycle α) := by rfl

/-- The `0`-fold concatenation power of any cycle is `Cycle.nil`. -/
@[simp, grind =] theorem repeatPow_zero {α : Type*} (s : Cycle α) :
    repeatPow s 0 = _root_.Cycle.nil :=
  Quot.inductionOn s fun _ ↦ rfl

/-- The `1`-fold concatenation power of any cycle `s` equals `s`. -/
@[simp, grind =] theorem repeatPow_one {α : Type*} (s : Cycle α) : repeatPow s 1 = s :=
  Quot.inductionOn s fun l ↦ by simp [repeatPow_coe]

/-- Length of the `k`-fold concatenation power `repeatPow s k`. -/
@[simp, grind =] theorem length_repeatPow {α : Type*} (s : Cycle α) (k : ℕ) :
    (repeatPow s k).length = k * s.length :=
  Quot.inductionOn s fun l ↦ by simp [List.length_flatten, List.map_replicate]

private lemma countTrue_flatten_replicate (l : List Bool) :
    ∀ k : ℕ, ((List.replicate k l).flatten).countTrue = k * l.countTrue
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.countTrue_append,
      countTrue_flatten_replicate l k, Nat.succ_mul, Nat.add_comm]

private lemma flatten_replicate_mul {α : Type*} (l : List α) (j : ℕ) :
    ∀ k : ℕ, (List.replicate (j * k) l).flatten =
      (List.replicate k (List.replicate j l).flatten).flatten
  | 0 => by simp
  | k + 1 => by
    rw [Nat.mul_succ, Nat.add_comm, List.replicate_add, List.flatten_append,
      List.replicate_succ, List.flatten_cons, flatten_replicate_mul l j k]

/-- Number of `true` beads in the `k`-fold concatenation power `repeatPow s k`. -/
@[simp, grind =] theorem countTrue_repeatPow (s : Cycle Bool) (k : ℕ) :
    countTrue (repeatPow s k) = k * countTrue s :=
  Quot.inductionOn s fun l ↦ countTrue_flatten_replicate l k

/-- Multiplicative law `repeatPow s (j * k) = repeatPow (repeatPow s j) k` for cycle powers. -/
theorem repeatPow_mul {α : Type*} (s : Cycle α) (j k : ℕ) :
    repeatPow s (j * k) = repeatPow (repeatPow s j) k :=
  Quot.inductionOn s fun l ↦ congrArg ofList (flatten_replicate_mul l j k)

/-- Nested concatenation powers collapse via
`repeatPow (repeatPow s j) k = repeatPow s (j * k)`. -/
@[simp, grind =] theorem repeatPow_repeatPow {α : Type*} (s : Cycle α) (j k : ℕ) :
    repeatPow (repeatPow s j) k = repeatPow s (j * k) := (repeatPow_mul s j k).symm

/-- A cycle `s : Cycle α` is primitive if its underlying cyclic word is nonempty and fixed by no
nontrivial rotation. -/
def IsPrimitive {α : Type*} (s : Cycle α) : Prop :=
  Quot.liftOn s List.IsPrimitive
    fun _ _ h ↦ propext (PaperLib.List.IsRotated.isPrimitive_iff h)

/-- Unfolded characterization of `PaperLib.Cycle.IsPrimitive` via `Quot.liftOn`. -/
theorem isPrimitive_def {α : Type*} (s : Cycle α) :
    IsPrimitive s = Quot.liftOn s List.IsPrimitive
      (fun _ _ h ↦ propext (PaperLib.List.IsRotated.isPrimitive_iff h)) := by rfl

/-- Coercing `l : List α` to `Cycle α` preserves `IsPrimitive`. -/
@[simp, grind =] theorem isPrimitive_coe {α : Type*} {l : List α} :
    IsPrimitive (l : Cycle α) ↔ l.IsPrimitive := by exact Iff.rfl

/-- The empty cycle `Cycle.nil` is not primitive. -/
@[simp] theorem not_isPrimitive_nil {α : Type*} :
    ¬ IsPrimitive (_root_.Cycle.nil : Cycle α) := by
  change ¬ ([] : List α).IsPrimitive; simp

/-- Every primitive cycle is non-empty. -/
theorem IsPrimitive.ne_nil {α : Type*} {s : Cycle α} (hs : IsPrimitive s) :
    s ≠ _root_.Cycle.nil :=
  fun h ↦ not_isPrimitive_nil (h ▸ hs)

/-- Every primitive cycle has strictly positive length. -/
theorem IsPrimitive.length_pos {α : Type*} {s : Cycle α} (hs : IsPrimitive s) : 0 < s.length :=
  Quot.inductionOn s (fun _ hl ↦ List.length_pos_of_ne_nil hl.1) hs

private lemma rotate_flatten_replicate_length {α : Type*} (u : List α) :
    ∀ k : ℕ, ((List.replicate k u).flatten).rotate u.length = (List.replicate k u).flatten
  | 0 => by simp
  | k + 1 =>
    calc ((List.replicate (k + 1) u).flatten).rotate u.length
        = (u ++ (List.replicate k u).flatten).rotate u.length := by
          rw [List.replicate_succ, List.flatten_cons]
      _ = (List.replicate k u).flatten ++ u := List.rotate_append_length_eq u _
      _ = (List.replicate (k + 1) u).flatten := by
          rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]

private lemma rotate_mul_eq_self {α : Type*} {w : List α} {d : ℕ} (h : w.rotate d = w) :
    ∀ k : ℕ, w.rotate (d * k) = w
  | 0 => by simp
  | k + 1 => by rw [Nat.mul_succ, ← List.rotate_rotate, rotate_mul_eq_self h k, h]

private lemma rotate_gcd_eq_self {α : Type*} {w : List α} :
    ∀ a b : ℕ, w.rotate a = w → w.rotate b = w → w.rotate (Nat.gcd a b) = w := fun a ↦
  Nat.strong_induction_on a fun a ih b ha hb ↦ by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simpa using hb
    · rw [Nat.gcd_rec]; refine ih (b % a) (Nat.mod_lt b hpos) a ?_ ha
      calc w.rotate (b % a) = (w.rotate (a * (b / a))).rotate (b % a) := by
            rw [rotate_mul_eq_self ha]
        _ = w.rotate b := by rw [List.rotate_rotate, Nat.div_add_mod]
        _ = w := hb

private lemma getElem_flatten_replicate {α : Type*} {u : List α} (hu : 0 < u.length) :
    ∀ (k i : ℕ) (hi : i < ((List.replicate k u).flatten).length),
      ((List.replicate k u).flatten)[i]'hi = u[i % u.length]'(Nat.mod_lt i hu)
  | 0, _, hi => by simp at hi
  | k + 1, i, hi => by
    simp only [List.replicate_succ, List.flatten_cons] at hi ⊢
    if hiu : i < u.length then rw [List.getElem_append_left hiu]; simp [Nat.mod_eq_of_lt hiu]
    else
      have hle := Nat.le_of_not_lt hiu
      rw [List.getElem_append_right hle,
        getElem_flatten_replicate hu k (i - u.length) (by rw [List.length_append] at hi; omega)]
      congr 1; exact (Nat.mod_eq_sub_mod hle).symm

/-- **Concatenation-power characterization of primitive necklaces**: a cycle `s` is primitive iff
`s` is nonempty and is not a `k`-fold concatenation power `repeatPow q k` for any `k ≥ 2`. -/
theorem isPrimitive_iff_forall_repeatPow {α : Type*} {s : Cycle α} :
    IsPrimitive s ↔
      s ≠ _root_.Cycle.nil ∧ ∀ (q : Cycle α) (k : ℕ), 2 ≤ k → repeatPow q k ≠ s := by
  induction s using Quot.inductionOn with | _ w =>
  simp only [mk_eq_coe, isPrimitive_coe, ne_eq, coe_eq_nil]
  refine ⟨fun hw ↦ ⟨hw.1, fun q k hk heq ↦ ?_⟩, fun ⟨hw, hforall⟩ ↦ ?_⟩
  · induction q using Quot.inductionOn with | _ u =>
    simp only [mk_eq_coe, repeatPow_coe, coe_eq_coe] at heq
    have hu : u ≠ [] := fun h0 ↦ hw.1 <| by subst h0; simpa [List.isRotated_nil_iff'] using heq.symm
    have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
    have hlen : w.length = k * u.length := by
      simpa [List.length_flatten, List.map_replicate] using heq.symm.perm.length_eq
    have hlt : u.length < w.length := by have := Nat.mul_le_mul_right u.length hk; omega
    obtain ⟨r, hr⟩ := heq
    exact hw.2 u.length hu_pos hlt <| by
      rw [← hr, List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate,
        rotate_flatten_replicate_length]
  · rw [List.isPrimitive_iff]; refine ⟨hw, fun d hd0 hdl hrot ↦ ?_⟩
    set g := Nat.gcd d w.length
    have hg_rot : w.rotate g = w := rotate_gcd_eq_self d w.length hrot (List.rotate_length w)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left w.length hd0
    have hg_lt : g < w.length := (Nat.gcd_le_left w.length hd0).trans_lt hdl
    set k := w.length / g
    have hkg : k * g = w.length := Nat.div_mul_cancel (Nat.gcd_dvd_right d w.length)
    have hk2 : 2 ≤ k := by
      by_contra hlt; have : k * g ≤ g := by simpa using Nat.mul_le_mul_right g (by omega : k ≤ 1)
      omega
    set u := w.take g
    have hu_len : u.length = g := List.length_take_of_le hg_lt.le
    have hflat : (List.replicate k u).flatten = w := by
      refine List.ext_getElem (by simp [List.length_flatten, List.map_replicate, hu_len, hkg])
        fun i hi hiw ↦ ?_
      rw [getElem_flatten_replicate (hu_len ▸ hg_pos) k i hi]
      simp only [u, hu_len, List.getElem_take]
      have hrem_lt : i % g < w.length := (Nat.mod_lt i hg_pos).trans hg_lt
      have hget := congrArg (fun l : List α ↦ l[i % g]?) (rotate_mul_eq_self hg_rot (i / g))
      rw [List.getElem?_eq_getElem (by simpa using hrem_lt),
        List.getElem?_eq_getElem hrem_lt, List.getElem_rotate] at hget
      simpa [Nat.mod_add_div, Nat.mod_eq_of_lt hiw] using Option.some.inj hget.symm
    exact hforall (u : Cycle α) k hk2 (by simp [repeatPow_coe, hflat])

/-- Bead complementation on a binary necklace `s : Cycle Bool` via `Bool.not`. -/
def beadComplement (s : Cycle Bool) : Cycle Bool := s.map Bool.not

/-- Unfolded definition of `PaperLib.Cycle.beadComplement` as `s.map Bool.not`. -/
theorem beadComplement_def (s : Cycle Bool) : beadComplement s = s.map Bool.not := by rfl

/-- Evaluation of `PaperLib.Cycle.beadComplement` on a coerced binary list. -/
@[simp, grind =] theorem beadComplement_coe (l : List Bool) :
    beadComplement (l : Cycle Bool) = (l.map Bool.not : Cycle Bool) := by rfl

/-- Bead complementation is an involution on `Cycle Bool`. -/
@[simp, grind =] theorem beadComplement_beadComplement (s : Cycle Bool) :
    beadComplement (beadComplement s) = s := Quotient.inductionOn' s fun l ↦ by
  simp only [mk''_eq_coe, beadComplement_coe, List.map_map]
  rw [show (Bool.not ∘ Bool.not) = id from funext Bool.not_not, List.map_id]

/-- Bead complementation preserves necklace length. -/
@[simp, grind =] theorem length_beadComplement (s : Cycle Bool) :
    (beadComplement s).length = s.length := Quotient.inductionOn' s fun l ↦ by simp [beadComplement]

private lemma countTrue_map_not :
    ∀ l : List Bool, (l.map Bool.not).countTrue = l.length - l.countTrue
  | [] => rfl
  | false :: l => by have := List.countTrue_le_length l; simp [countTrue_map_not l]; omega
  | true :: l => by simp [countTrue_map_not l]

private lemma map_not_flatten_replicate (l : List Bool) :
    ∀ k : ℕ, ((List.replicate k l).flatten).map Bool.not =
      (List.replicate k (l.map Bool.not)).flatten
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.map_append, map_not_flatten_replicate l k,
      List.replicate_succ, List.flatten_cons]

private lemma beadComplement_repeatPow (s : Cycle Bool) (k : ℕ) :
    beadComplement (repeatPow s k) = repeatPow (beadComplement s) k :=
  Quot.inductionOn s fun l ↦ congrArg ofList (map_not_flatten_replicate l k)

private lemma isPrimitive_beadComplement_imp {s : Cycle Bool} (hs : IsPrimitive s) :
    IsPrimitive (beadComplement s) := by
  rw [isPrimitive_iff_forall_repeatPow] at hs ⊢
  refine ⟨fun hnil ↦ hs.1 (by simpa [beadComplement] using hnil), fun q k hk heq ↦ ?_⟩
  have hcomp := congrArg beadComplement heq
  rw [beadComplement_repeatPow, beadComplement_beadComplement] at hcomp
  exact hs.2 (beadComplement q) k hk hcomp

/-- Bead complementation replaces `countTrue s` by `s.length - countTrue s`. -/
@[simp, grind =] theorem countTrue_beadComplement (s : Cycle Bool) :
    countTrue (beadComplement s) = s.length - countTrue s :=
  Quotient.inductionOn' s countTrue_map_not

/-- Bead complementation preserves primitivity of binary necklaces. -/
@[simp, grind =] theorem isPrimitive_beadComplement_iff {s : Cycle Bool} :
    IsPrimitive (beadComplement s) ↔ IsPrimitive s :=
  ⟨fun h ↦ by simpa using isPrimitive_beadComplement_imp h, isPrimitive_beadComplement_imp⟩

private lemma flatten_replicate_singleton {α : Type*} (a : α) :
    ∀ m : ℕ, (List.replicate m [a]).flatten = List.replicate m a
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, flatten_replicate_singleton a m,
      List.replicate_succ, List.singleton_append]

/-- Any primitive binary necklace of length at least `2` contains at least one `true` bead. -/
theorem IsPrimitive.countTrue_pos {s : Cycle Bool} (hs : IsPrimitive s) (hlen : 2 ≤ s.length) :
    0 < countTrue s := by
  induction s using Quot.inductionOn with | _ l =>
  simp only [mk_eq_coe, length_coe, countTrue_coe] at hs hlen ⊢
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [List.countTrue_def, List.count_eq_zero] at h0
  have hl : l = List.replicate l.length false := List.eq_replicate_iff.mpr
    ⟨rfl, fun b hb ↦ by cases b with | false => rfl | true => exact False.elim (h0 hb)⟩
  have hpow : repeatPow ([false] : Cycle Bool) l.length = (l : Cycle Bool) := by
    rw [repeatPow_coe, flatten_replicate_singleton, ← hl]
  exact (isPrimitive_iff_forall_repeatPow.mp hs).2 ([false] : Cycle Bool) l.length hlen hpow

/-- Any primitive binary necklace of length at least `2` contains strictly fewer `true` beads than
its total length (equivalently, at least one `false` bead). -/
theorem IsPrimitive.countTrue_lt_length {s : Cycle Bool} (hs : IsPrimitive s)
    (hlen : 2 ≤ s.length) : countTrue s < s.length := by
  have hpos := IsPrimitive.countTrue_pos (isPrimitive_beadComplement_iff.mpr hs)
    (by simpa using hlen)
  rw [countTrue_beadComplement] at hpos; omega

/-- The integer partition size $\binom{|s|}{2} + |s|_1$ associated to a binary necklace `s`. -/
def necklacePartitionSize (s : Cycle Bool) : ℕ := s.length.choose 2 + countTrue s

/-- Unfolded formula for `PaperLib.Cycle.necklacePartitionSize`. -/
theorem necklacePartitionSize_def (s : Cycle Bool) :
    necklacePartitionSize s = s.length.choose 2 + countTrue s := by rfl

/-- Evaluation of `PaperLib.Cycle.necklacePartitionSize` on a coerced binary list. -/
@[simp, grind =] theorem necklacePartitionSize_coe (l : List Bool) :
    necklacePartitionSize (l : Cycle Bool) = l.length.choose 2 + l.countTrue := by rfl

/-- The empty necklace has partition size `0`. -/
@[simp, grind =] theorem necklacePartitionSize_nil :
    necklacePartitionSize (_root_.Cycle.nil : Cycle Bool) = 0 := by rfl

/-- Partition size of the `k`-fold concatenation power `repeatPow s k` of a binary necklace `s`. -/
@[simp, grind =] theorem necklacePartitionSize_repeatPow (s : Cycle Bool) (k : ℕ) :
    necklacePartitionSize (repeatPow s k) = (k * s.length).choose 2 + k * countTrue s := by
  simp [necklacePartitionSize]

private lemma isPrimitive_coe_iff_forall_fin {α : Type*} (l : List α) :
    IsPrimitive (l : Cycle α) ↔ l ≠ [] ∧ ∀ d : Fin l.length, 0 < d.1 → l.rotate d.1 ≠ l := by
  simp only [isPrimitive_coe, List.isPrimitive_iff, Fin.forall_iff]
  exact and_congr_right fun _ ↦ ⟨fun h d hd h0 ↦ h d h0 hd, fun h d h0 hd ↦ h d hd h0⟩

/-- The single-bead white necklace `([false] : Cycle Bool)` is primitive. -/
theorem isPrimitive_singleton_false : IsPrimitive ([false] : Cycle Bool) := by
  rw [isPrimitive_coe_iff_forall_fin]; decide

/-- The length-`2` alternating necklace `([true, false] : Cycle Bool)` is primitive. -/
theorem isPrimitive_true_false : IsPrimitive ([true, false] : Cycle Bool) := by
  rw [isPrimitive_coe_iff_forall_fin]; decide

/-- The length-`3` necklace `([true, false, false] : Cycle Bool)` is primitive. -/
theorem isPrimitive_true_false_false : IsPrimitive ([true, false, false] : Cycle Bool) := by
  rw [isPrimitive_coe_iff_forall_fin]; decide

/-- The length-`3` necklace `([true, true, false] : Cycle Bool)` is primitive. -/
theorem isPrimitive_true_true_false : IsPrimitive ([true, true, false] : Cycle Bool) := by
  rw [isPrimitive_coe_iff_forall_fin]; decide

/-- The monochromatic necklace `([false, false, false] : Cycle Bool)` is not primitive. -/
theorem not_isPrimitive_replicate_three_false :
    ¬ IsPrimitive ([false, false, false] : Cycle Bool) := by
  rw [isPrimitive_coe_iff_forall_fin]; decide

/-- The repeated necklace `([true, false, true, false] : Cycle Bool)` is not primitive. -/
theorem not_isPrimitive_true_false_true_false :
    ¬ IsPrimitive ([true, false, true, false] : Cycle Bool) := by
  rw [isPrimitive_coe_iff_forall_fin]; decide

end PaperLib.Cycle

/-! ### Sorted parts and forward Bulgarian solitaire on `Nat.Partition` -/

namespace PaperLib.Nat.Partition

/-- The parts of an integer partition `p : n.Partition` arranged as a weakly decreasing list. -/
def sortedParts {n : ℕ} (p : n.Partition) : List ℕ := p.parts.sort (· ≥ ·)

/-- Unfolded definition of `PaperLib.Nat.Partition.sortedParts`. -/
theorem sortedParts_def {n : ℕ} (p : n.Partition) :
    sortedParts p = p.parts.sort (· ≥ ·) := by rfl

/-- The length of `sortedParts p` equals the number of parts `p.parts.card`. -/
@[simp, grind =] theorem length_sortedParts {n : ℕ} (p : n.Partition) :
    (sortedParts p).length = p.parts.card := Multiset.length_sort _

/-- The list `sortedParts p` is pairwise weakly decreasing (`· ≥ ·`). -/
theorem pairwise_ge_sortedParts {n : ℕ} (p : n.Partition) :
    (sortedParts p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort p.parts (· ≥ ·)

/-- Coercing `sortedParts p` back to `Multiset ℕ` recovers `p.parts`. -/
@[simp, grind =] theorem coe_sortedParts {n : ℕ} (p : n.Partition) :
    (sortedParts p : Multiset ℕ) = p.parts := Multiset.sort_eq _ _

/-- The entries of `sortedParts p` sum to `n`. -/
@[simp, grind =] theorem sum_sortedParts {n : ℕ} (p : n.Partition) :
    (sortedParts p).sum = n := by
  rw [← Multiset.sum_coe, coe_sortedParts, p.parts_sum]

/-- Every entry of `sortedParts p` is strictly positive. -/
theorem pos_of_mem_sortedParts {n : ℕ} {p : n.Partition} {x : ℕ} (hx : x ∈ sortedParts p) :
    0 < x := p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)

/-- An integer partition of `n` is uniquely determined by its decreasingly sorted parts. -/
theorem sortedParts_injective {n : ℕ} : Function.Injective (sortedParts (n := n)) :=
  fun p q h ↦ _root_.Nat.Partition.ext <| by
    rw [← coe_sortedParts p, ← coe_sortedParts q, h]

private lemma card_add_sum_map_sub_one :
    ∀ {s : Multiset ℕ}, (∀ x ∈ s, 0 < x) → s.card + (s.map (· - 1)).sum = s.sum := fun {s} ↦
  Multiset.induction_on s (by simp) fun a s ih hpos ↦ by
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]; omega

/-- Size conservation under removing `1` from each part of `p` and inserting `p.parts.card`. -/
theorem bulgarianSolitaire_sum {n : ℕ} (p : n.Partition) :
    (p.parts.card ::ₘ p.parts.map (· - 1)).sum = n := by
  rw [Multiset.sum_cons, card_add_sum_map_sub_one (fun _ hx ↦ p.parts_pos hx), p.parts_sum]

/-- One forward Bulgarian solitaire move on `p : n.Partition`: take `1` from each part of `p`
(discarding depleted parts of size `0`) and form a new part of size `p.parts.card`. -/
def bulgarianSolitaire {n : ℕ} (p : n.Partition) : n.Partition :=
  _root_.Nat.Partition.ofSums n (p.parts.card ::ₘ p.parts.map (· - 1)) (bulgarianSolitaire_sum p)

/-- Unfolded characterization of `PaperLib.Nat.Partition.bulgarianSolitaire` via
`Nat.Partition.ofSums`. -/
theorem bulgarianSolitaire_def {n : ℕ} (p : n.Partition) : bulgarianSolitaire p =
    _root_.Nat.Partition.ofSums n (p.parts.card ::ₘ p.parts.map (· - 1))
      (bulgarianSolitaire_sum p) := by rfl

/-- Bulgarian solitaire fixes the unique partition of `0`. -/
@[simp, grind =] theorem bulgarianSolitaire_zero (p : (0 : ℕ).Partition) :
    bulgarianSolitaire p = p := Subsingleton.elim _ _

/-- For `n ≠ 0`, `(bulgarianSolitaire p).parts` prepends `p.parts.card` to nonzero
`x - 1` parts. -/
@[simp, grind =] theorem parts_bulgarianSolitaire {n : ℕ} (p : n.Partition) (hn : n ≠ 0) :
    (bulgarianSolitaire p).parts = p.parts.card ::ₘ (p.parts.map (· - 1)).filter (· ≠ 0) :=
  Multiset.filter_cons_of_pos (p := (· ≠ 0)) (p.parts.map (· - 1)) fun h0 ↦
    hn (by simpa [Multiset.card_eq_zero.mp h0] using p.parts_sum.symm)

end PaperLib.Nat.Partition

/-! ### Young diagram Bulgarian solitaire, diagonal Lyapunov potential, and cyclic shifts -/

namespace PaperLib.YoungDiagram

open _root_.YoungDiagram

/-- One forward Bulgarian solitaire move on a Young diagram `μ`, removing the leftmost column
(of height `μ.colLen 0`) and reinserting it as a new row in weakly decreasing row-length order. -/
def bulgarianSolitaire (μ : YoungDiagram) : YoungDiagram :=
  ofPartition (PaperLib.Nat.Partition.bulgarianSolitaire (μ.toPartition rfl))

/-- Unfolded characterization of `PaperLib.YoungDiagram.bulgarianSolitaire` via `ofPartition`. -/
theorem bulgarianSolitaire_def (μ : YoungDiagram) :
    bulgarianSolitaire μ =
      ofPartition (PaperLib.Nat.Partition.bulgarianSolitaire (μ.toPartition rfl)) := by rfl

/-- Forward Bulgarian solitaire preserves the number of cells of a Young diagram. -/
@[simp, grind =] theorem card_bulgarianSolitaire (μ : YoungDiagram) :
    (bulgarianSolitaire μ).card = μ.card := card_ofPartition _

/-- `YoungDiagram.ofPartition` intertwines partition and diagram Bulgarian solitaire moves. -/
@[simp, grind =] theorem bulgarianSolitaire_ofPartition {n : ℕ} (p : n.Partition) :
    bulgarianSolitaire (ofPartition p) =
      ofPartition (PaperLib.Nat.Partition.bulgarianSolitaire p) := by
  have hparts : ((ofPartition p).toPartition rfl).parts = p.parts := by
    simp [toPartition, rowLens_ofPartition_eq_sort_parts]
  have hbs : (PaperLib.Nat.Partition.bulgarianSolitaire ((ofPartition p).toPartition rfl)).parts =
      (PaperLib.Nat.Partition.bulgarianSolitaire p).parts := by
    simp only [PaperLib.Nat.Partition.bulgarianSolitaire_def, _root_.Nat.Partition.ofSums_parts,
      hparts]
  exact congrArg (fun q : Multiset ℕ ↦
    ofRowLens (q.sort (· ≥ ·)) (Multiset.pairwise_sort q (· ≥ ·)).sortedGE) hbs

private abbrev insIdx (μ : YoungDiagram) : ℕ :=
  #{k ∈ Finset.range (μ.colLen 0) | μ.colLen 0 + 1 ≤ μ.rowLen k}

private lemma filter_rowLen_ge_eq_range (μ : YoungDiagram) (c : ℕ) :
    {i ∈ Finset.range (μ.colLen 0) | c ≤ μ.rowLen i} =
      Finset.range #{i ∈ Finset.range (μ.colLen 0) | c ≤ μ.rowLen i} := by
  symm; refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) (by simp); by_contra hkS
  have hsub : {i ∈ Finset.range (μ.colLen 0) | c ≤ μ.rowLen i} ⊆ Finset.range k := fun j hj ↦
    Finset.mem_range.mpr <| Nat.lt_of_not_ge fun hkj ↦ hkS <| by
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨hkj.trans_lt hj.1, hj.2.trans (μ.rowLen_anti k j hkj)⟩
  exact Nat.not_lt_of_ge ((Finset.card_le_card hsub).trans_eq (Finset.card_range k))
    (Finset.mem_range.mp hk)

/-- Row index `i` lies below `r₀ = #{k ∈ Finset.range (μ.colLen 0) | μ.colLen 0 + 1 ≤ μ.rowLen k}`
if and only if `μ.colLen 0 + 1 ≤ μ.rowLen i`. -/
theorem lt_card_filter_colLen_lt_rowLen_iff (μ : YoungDiagram) (i : ℕ) :
    i < #{k ∈ Finset.range (μ.colLen 0) | μ.colLen 0 + 1 ≤ μ.rowLen k} ↔
      μ.colLen 0 + 1 ≤ μ.rowLen i := by
  rw [← Finset.mem_range, ← filter_rowLen_ge_eq_range μ, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega)), h⟩⟩

private lemma lt_insIdx_iff (μ : YoungDiagram) (i : ℕ) :
    i < insIdx μ ↔ μ.colLen 0 + 1 ≤ μ.rowLen i := lt_card_filter_colLen_lt_rowLen_iff μ i

private lemma insIdx_le_colLen (μ : YoungDiagram) : insIdx μ ≤ μ.colLen 0 :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

private lemma rowLen_eq_zero_of_colLen_zero_le (μ : YoungDiagram) {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra hne
  exact Nat.not_lt_of_ge hi (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)))

private lemma pos_rowLen_of_lt_colLen_zero (μ : YoungDiagram) {i : ℕ} (hi : i < μ.colLen 0) :
    1 ≤ μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)

private lemma ofRowLens_filter_ne_zero :
    ∀ (w : List ℕ) (hw : w.SortedGE),
      ofRowLens (w.filter (· ≠ 0)) (hw.pairwise.filter _).sortedGE = ofRowLens w hw
  | [], _ => rfl
  | 0 :: ws, hw => by
    have hzero : ∀ x ∈ ws, x = 0 := fun x hx ↦
      Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp hw.pairwise).1 x hx)
    have hnil : ((0 :: ws : List ℕ).filter (· ≠ 0)) = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hxs
      · simp
      · simp [hzero x hxs]
    ext ⟨i, j⟩; simp only [mem_cells, mem_ofRowLens, hnil, List.length_nil, Nat.not_lt_zero,
      IsEmpty.exists_iff, false_iff, not_exists, not_lt]; intro hi; rcases i with _ | k
    · exact Nat.zero_le j
    · have hk := Nat.lt_of_succ_lt_succ hi
      rw [List.getElem_cons_succ, hzero ws[k] (List.getElem_mem hk)]; exact Nat.zero_le j
  | (_ + 1) :: ws, hw => by
    have ih := ofRowLens_filter_ne_zero ws (List.pairwise_cons.mp hw.pairwise).2.sortedGE
    ext ⟨i, j⟩; simp only [mem_cells]; rcases i with _ | k
    · simp [mem_ofRowLens]
    · simp only [mem_ofRowLens, List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      simpa [mem_ofRowLens] using congrArg (fun ν : YoungDiagram ↦ (k, j) ∈ ν) ih

private def bsPaddedRows (μ : YoungDiagram) : List ℕ :=
  (List.range (insIdx μ)).map (fun i ↦ μ.rowLen i - 1) ++ [μ.colLen 0] ++
    (List.range (μ.colLen 0 - insIdx μ)).map (fun k ↦ μ.rowLen (insIdx μ + k) - 1)

private lemma bsPaddedRows_pairwise (μ : YoungDiagram) : (bsPaddedRows μ).Pairwise (· ≥ ·) := by
  have hp1 : ((List.range (insIdx μ)).map (fun i ↦ μ.rowLen i - 1)).Pairwise (· ≥ ·) :=
    List.pairwise_le_range.map _ fun a b hab ↦ Nat.sub_le_sub_right (μ.rowLen_anti a b hab) 1
  have hp2 : ((List.range (μ.colLen 0 - insIdx μ)).map
      (fun k ↦ μ.rowLen (insIdx μ + k) - 1)).Pairwise (· ≥ ·) :=
    List.pairwise_le_range.map _ fun a b hab ↦
      Nat.sub_le_sub_right (μ.rowLen_anti _ _ (Nat.add_le_add_left hab _)) 1
  have hge : ∀ x ∈ (List.range (insIdx μ)).map (fun i ↦ μ.rowLen i - 1), x ≥ μ.colLen 0 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have := (lt_insIdx_iff μ i).mp (List.mem_range.mp hi); omega
  have hle : ∀ y ∈ (List.range (μ.colLen 0 - insIdx μ)).map
      (fun k ↦ μ.rowLen (insIdx μ + k) - 1), μ.colLen 0 ≥ y := by
    intro y hy; rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
    have : ¬ (μ.colLen 0 + 1 ≤ μ.rowLen (insIdx μ + k)) := mt (lt_insIdx_iff μ _).mpr (by omega)
    omega
  rw [bsPaddedRows, List.append_assoc, List.pairwise_append]
  refine ⟨hp1, List.pairwise_cons.mpr ⟨hle, hp2⟩, fun x hx z hz ↦ ?_⟩
  rcases List.mem_cons.mp hz with rfl | hz'
  · exact hge x hx
  · exact (hle z hz').trans (hge x hx)

private lemma bulgarianSolitaire_eq_ofRowLens_bsPaddedRows (μ : YoungDiagram) :
    bulgarianSolitaire μ = ofRowLens (bsPaddedRows μ) (bsPaddedRows_pairwise μ).sortedGE := by
  have hrange : List.range (μ.colLen 0) =
      List.range (insIdx μ) ++ (List.range (μ.colLen 0 - insIdx μ)).map (insIdx μ + ·) := by
    have := insIdx_le_colLen μ
    conv_lhs => rw [show μ.colLen 0 = insIdx μ + (μ.colLen 0 - insIdx μ) by omega, List.range_add]
  have hcoe : (bsPaddedRows μ : Multiset ℕ) =
      μ.colLen 0 ::ₘ (μ.rowLens : Multiset ℕ).map (· - 1) := by
    rw [rowLens, hrange, List.map_append, List.map_map, Multiset.map_coe, List.map_append,
      List.map_map, List.map_map, bsPaddedRows]
    simp only [Function.comp_def, ← Multiset.coe_add, Multiset.coe_singleton,
      ← Multiset.singleton_add]; abel
  have hparts : ((bsPaddedRows μ).filter (· ≠ 0) : Multiset ℕ) =
      (PaperLib.Nat.Partition.bulgarianSolitaire (μ.toPartition rfl)).parts := by
    rw [← Multiset.filter_coe, hcoe, PaperLib.Nat.Partition.bulgarianSolitaire_def,
      _root_.Nat.Partition.ofSums_parts]
    have htp : (μ.toPartition rfl).parts = (μ.rowLens : Multiset ℕ) := rfl
    rw [htp, Multiset.coe_card, length_rowLens]
  have hsort : (PaperLib.Nat.Partition.bulgarianSolitaire (μ.toPartition rfl)).parts.sort (· ≥ ·) =
      (bsPaddedRows μ).filter (· ≠ 0) := by
    rw [← hparts]; simpa using List.mergeSort_eq_self (· ≥ ·) ((bsPaddedRows_pairwise μ).filter _)
  have hEq : ∀ (l₁ l₂ : List ℕ) (h₁ : l₁.SortedGE) (h₂ : l₂.SortedGE),
      l₁ = l₂ → ofRowLens l₁ h₁ = ofRowLens l₂ h₂ := by rintro _ _ _ _ rfl; rfl
  rw [bulgarianSolitaire, ofPartition]
  exact (hEq _ _ _ ((bsPaddedRows_pairwise μ).filter _).sortedGE hsort).trans
    (ofRowLens_filter_ne_zero (bsPaddedRows μ) (bsPaddedRows_pairwise μ).sortedGE)

private lemma length_bsPaddedRows (μ : YoungDiagram) :
    (bsPaddedRows μ).length = μ.colLen 0 + 1 := by
  have := insIdx_le_colLen μ
  simp only [bsPaddedRows, List.length_append, List.length_map, List.length_range,
    List.length_singleton]; omega

/-- Row lengths of `bulgarianSolitaire μ` strictly above `r₀` decrease by `1`. -/
theorem rowLen_bulgarianSolitaire_of_lt (μ : YoungDiagram) {i : ℕ}
    (hi : i < #{k ∈ Finset.range (μ.colLen 0) | μ.colLen 0 + 1 ≤ μ.rowLen k}) :
    (bulgarianSolitaire μ).rowLen i = μ.rowLen i - 1 := by
  change i < insIdx μ at hi
  have hlen : i < (bsPaddedRows μ).length := by
    rw [length_bsPaddedRows]; have := insIdx_le_colLen μ; omega
  rw [bulgarianSolitaire_eq_ofRowLens_bsPaddedRows μ, rowLen_ofRowLens ⟨i, hlen⟩]
  simp only [Fin.getElem_fin, bsPaddedRows, List.append_assoc]
  rw [List.getElem_append_left (by simp [hi])]; simp

/-- At `r₀ = #{k ∈ Finset.range (μ.colLen 0) | μ.colLen 0 + 1 ≤ μ.rowLen k}`, the row length of
`bulgarianSolitaire μ` equals `μ.colLen 0`. -/
theorem rowLen_bulgarianSolitaire_eq (μ : YoungDiagram) :
    (bulgarianSolitaire μ).rowLen #{k ∈ Finset.range (μ.colLen 0) | μ.colLen 0 + 1 ≤ μ.rowLen k} =
      μ.colLen 0 := by
  change (bulgarianSolitaire μ).rowLen (insIdx μ) = μ.colLen 0
  have hlen : insIdx μ < (bsPaddedRows μ).length := by
    rw [length_bsPaddedRows]; have := insIdx_le_colLen μ; omega
  rw [bulgarianSolitaire_eq_ofRowLens_bsPaddedRows μ, rowLen_ofRowLens ⟨insIdx μ, hlen⟩]
  simp only [Fin.getElem_fin, bsPaddedRows, List.append_assoc]
  rw [List.getElem_append_right (by simp)]; simp

/-- For `r ≥ #{k ∈ Finset.range (μ.colLen 0) | μ.colLen 0 + 1 ≤ μ.rowLen k}`, row `r + 1` of
`bulgarianSolitaire μ` has length `μ.rowLen r - 1`. -/
theorem rowLen_bulgarianSolitaire_succ_of_le (μ : YoungDiagram) {r : ℕ}
    (hr : #{k ∈ Finset.range (μ.colLen 0) | μ.colLen 0 + 1 ≤ μ.rowLen k} ≤ r) :
    (bulgarianSolitaire μ).rowLen (r + 1) = μ.rowLen r - 1 := by
  change insIdx μ ≤ r at hr
  if hrℓ : r < μ.colLen 0 then
    have hlen : r + 1 < (bsPaddedRows μ).length := by rw [length_bsPaddedRows]; omega
    rw [bulgarianSolitaire_eq_ofRowLens_bsPaddedRows μ, rowLen_ofRowLens ⟨r + 1, hlen⟩]
    simp only [Fin.getElem_fin, bsPaddedRows]; rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton,
      List.getElem_map, List.getElem_range]; exact congrArg (fun k ↦ μ.rowLen k - 1) (by omega)
  else
    have hzero : (bulgarianSolitaire μ).rowLen (r + 1) = 0 := by
      by_contra hne
      have hmem : (r + 1, 0) ∈ bulgarianSolitaire μ :=
        mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      rw [bulgarianSolitaire_eq_ofRowLens_bsPaddedRows μ, mem_ofRowLens] at hmem
      rcases hmem with ⟨hlt, _⟩; rw [length_bsPaddedRows] at hlt; omega
    rw [hzero, rowLen_eq_zero_of_colLen_zero_le μ (by omega)]

/-- **Piecewise row-length formula for Bulgarian solitaire on Young diagrams**: letting
`ℓ = μ.colLen 0` and `r₀ = #{i ∈ Finset.range ℓ | ℓ + 1 ≤ μ.rowLen i}`, the row lengths of
`bulgarianSolitaire μ` satisfy `(bulgarianSolitaire μ).rowLen i = μ.rowLen i - 1` for `i < r₀`,
`(bulgarianSolitaire μ).rowLen r₀ = ℓ`, and
`(bulgarianSolitaire μ).rowLen (r + 1) = μ.rowLen r - 1` for `r ≥ r₀`. -/
theorem rowLen_bulgarianSolitaire (μ : YoungDiagram) :
    let ℓ := μ.colLen 0; let r₀ := #{i ∈ Finset.range ℓ | ℓ + 1 ≤ μ.rowLen i}
    (∀ i < r₀, (bulgarianSolitaire μ).rowLen i = μ.rowLen i - 1) ∧
      (bulgarianSolitaire μ).rowLen r₀ = ℓ ∧
      ∀ r, r₀ ≤ r → (bulgarianSolitaire μ).rowLen (r + 1) = μ.rowLen r - 1 :=
  ⟨fun _ hi ↦ rowLen_bulgarianSolitaire_of_lt μ hi, rowLen_bulgarianSolitaire_eq μ,
    fun _ hr ↦ rowLen_bulgarianSolitaire_succ_of_le μ hr⟩

/-- Diagonal coordinate-sum potential `∑ c ∈ μ.cells, (c.1 + c.2)` of a Young diagram `μ`. -/
def diagWeight (μ : YoungDiagram) : ℕ := ∑ c ∈ μ.cells, (c.1 + c.2)

/-- Unfolded definition of `PaperLib.YoungDiagram.diagWeight`. -/
theorem diagWeight_def (μ : YoungDiagram) : diagWeight μ = ∑ c ∈ μ.cells, (c.1 + c.2) := by rfl

/-- The empty Young diagram `⊥` has zero diagonal potential. -/
@[simp, grind =] theorem diagWeight_bot : diagWeight (⊥ : YoungDiagram) = 0 := by simp [diagWeight]

private lemma sum_range_id_eq_choose_two : ∀ m : ℕ, ∑ j ∈ Finset.range m, j = m.choose 2
  | 0 => rfl
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_id_eq_choose_two m]
    have hch : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [Nat.choose_one_right] at hch; omega

private lemma diagWeight_eq_sum_range_of_le (μ : YoungDiagram) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    diagWeight μ = ∑ i ∈ Finset.range N, (i * μ.rowLen i + (μ.rowLen i).choose 2) := by
  have hmaps : ∀ c ∈ μ.cells, c.1 ∈ Finset.range N := fun c hc ↦ Finset.mem_range.mpr <|
    (mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) (mem_cells c |>.mp hc))).trans_le hN
  rw [diagWeight, ← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ∑ c ∈ μ.row i, (c.1 + c.2) = i * μ.rowLen i + (μ.rowLen i).choose 2
  rw [row_eq_prod, Finset.sum_product, Finset.sum_singleton, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm, sum_range_id_eq_choose_two]

/-- Row-sum formula for the diagonal potential:
`diagWeight μ = ∑ i ∈ Finset.range (μ.colLen 0), (i * μ.rowLen i + (μ.rowLen i).choose 2)`. -/
theorem diagWeight_eq_sum_rowLen (μ : YoungDiagram) :
    diagWeight μ = ∑ i ∈ Finset.range (μ.colLen 0), (i * μ.rowLen i + (μ.rowLen i).choose 2) :=
  diagWeight_eq_sum_range_of_le μ le_rfl

private lemma choose_two_eq_sub_one_add {a : ℕ} (ha : 1 ≤ a) :
    a.choose 2 = (a - 1).choose 2 + (a - 1) := by
  rcases a with _ | b
  · omega
  · have hch : (b + 1).choose 2 = b.choose 1 + b.choose 2 := Nat.choose_succ_succ b 1
    rw [Nat.choose_one_right] at hch; simp only [Nat.add_sub_cancel]; omega

private lemma colLen_zero_bulgarianSolitaire_le (μ : YoungDiagram) :
    (bulgarianSolitaire μ).colLen 0 ≤ μ.colLen 0 + 1 := by
  by_contra hlt
  have hmem : (μ.colLen 0 + 1, 0) ∈ bulgarianSolitaire μ := by
    by_contra hnot; exact hlt (Nat.find_min' _ hnot)
  have hpos : 0 < (bulgarianSolitaire μ).rowLen (μ.colLen 0 + 1) := mem_iff_lt_rowLen.mp hmem
  rw [rowLen_bulgarianSolitaire_succ_of_le μ (insIdx_le_colLen μ),
    rowLen_eq_zero_of_colLen_zero_le μ le_rfl] at hpos; omega

/-- **Exact Lyapunov drop identity for Bulgarian solitaire**: one forward move decreases
`PaperLib.YoungDiagram.diagWeight` by `∑ i ∈ Finset.range r₀, (μ.rowLen i - 1 - μ.colLen 0)`. -/
theorem diagWeight_bulgarianSolitaire_add (μ : YoungDiagram) :
    diagWeight (bulgarianSolitaire μ) +
        ∑ i ∈ Finset.range #{i ∈ Finset.range (μ.colLen 0) | μ.colLen 0 + 1 ≤ μ.rowLen i},
          (μ.rowLen i - 1 - μ.colLen 0) = diagWeight μ := by
  have hr₀_le := insIdx_le_colLen μ
  let f : ℕ → ℕ := fun k ↦ k * (bulgarianSolitaire μ).rowLen k +
    ((bulgarianSolitaire μ).rowLen k).choose 2
  let g : ℕ → ℕ := fun i ↦ i * (μ.rowLen i - 1) + (μ.rowLen i).choose 2
  have hν : diagWeight (bulgarianSolitaire μ) = (∑ i ∈ Finset.range (insIdx μ), f i) +
      f (insIdx μ) + ∑ k ∈ Finset.Ico (insIdx μ + 1) (μ.colLen 0 + 1), f k := by
    rw [diagWeight_eq_sum_range_of_le (bulgarianSolitaire μ) (colLen_zero_bulgarianSolitaire_le μ),
      ← Finset.sum_range_add_sum_Ico f (Nat.add_le_add_right hr₀_le 1), Finset.sum_range_succ]
  have htop : (∑ i ∈ Finset.range (insIdx μ), f i) + insIdx μ * μ.colLen 0 +
      ∑ i ∈ Finset.range (insIdx μ), (μ.rowLen i - 1 - μ.colLen 0) =
      ∑ i ∈ Finset.range (insIdx μ), g i := by
    rw [show insIdx μ * μ.colLen 0 = ∑ _i ∈ Finset.range (insIdx μ), μ.colLen 0 by simp,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hge := (lt_insIdx_iff μ i).mp (Finset.mem_range.mp hi)
    have hch := choose_two_eq_sub_one_add (by omega : 1 ≤ μ.rowLen i)
    dsimp only [f, g]; rw [rowLen_bulgarianSolitaire_of_lt μ (Finset.mem_range.mp hi)]; omega
  have hmid : f (insIdx μ) = insIdx μ * μ.colLen 0 + (μ.colLen 0).choose 2 := by
    dsimp only [f]; rw [rowLen_bulgarianSolitaire_eq μ]
  have hbot : ∑ k ∈ Finset.Ico (insIdx μ + 1) (μ.colLen 0 + 1), f k =
      ∑ r ∈ Finset.Ico (insIdx μ) (μ.colLen 0), g r := by
    have hbij : ∑ k ∈ Finset.Ico (insIdx μ + 1) (μ.colLen 0 + 1), f k =
        ∑ r ∈ Finset.Ico (insIdx μ) (μ.colLen 0), f (r + 1) :=
      Finset.sum_nbij' (· - 1) (· + 1)
        (fun _ hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
        (fun _ hr ↦ by simp only [Finset.mem_Ico] at hr ⊢; omega)
        (fun _ hk ↦ by simp only [Finset.mem_Ico] at hk; omega) (fun _ _ ↦ by omega)
        (fun _ hk ↦ by simp only [Finset.mem_Ico] at hk; exact congrArg f (by omega))
    rw [hbij]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
    have hch := choose_two_eq_sub_one_add (pos_rowLen_of_lt_colLen_zero μ hr2)
    have hmul := Nat.add_one_mul r (μ.rowLen r - 1)
    dsimp only [f, g]; rw [rowLen_bulgarianSolitaire_succ_of_le μ hr1]; omega
  have hg_split := Finset.sum_range_add_sum_Ico g hr₀_le
  have hg_μ : (∑ i ∈ Finset.range (μ.colLen 0), g i) + (μ.colLen 0).choose 2 = diagWeight μ := by
    rw [← sum_range_id_eq_choose_two (μ.colLen 0), ← Finset.sum_add_distrib,
      diagWeight_eq_sum_rowLen]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have ha := pos_rowLen_of_lt_colLen_zero μ (Finset.mem_range.mp hi)
    have hmul : i * (μ.rowLen i - 1) + i = i * μ.rowLen i := by
      simpa [Nat.mul_sub, Nat.mul_one] using Nat.sub_add_cancel (Nat.le_mul_of_pos_right i ha)
    dsimp only [g]; omega
  change diagWeight (bulgarianSolitaire μ) +
    ∑ i ∈ Finset.range (insIdx μ), (μ.rowLen i - 1 - μ.colLen 0) = diagWeight μ; omega

/-- The diagonal potential `PaperLib.YoungDiagram.diagWeight` is non-increasing along every
forward Bulgarian solitaire move. -/
theorem diagWeight_bulgarianSolitaire_le (μ : YoungDiagram) :
    diagWeight (bulgarianSolitaire μ) ≤ diagWeight μ := by
  have := diagWeight_bulgarianSolitaire_add μ; omega

/-- The diagonal potential `PaperLib.YoungDiagram.diagWeight` is preserved by
`bulgarianSolitaire μ` if and only if `μ.rowLen 0 ≤ μ.colLen 0 + 1`. -/
theorem diagWeight_bulgarianSolitaire_eq_iff (μ : YoungDiagram) :
    diagWeight (bulgarianSolitaire μ) = diagWeight μ ↔ μ.rowLen 0 ≤ μ.colLen 0 + 1 := by
  have hadd : diagWeight (bulgarianSolitaire μ) +
      ∑ i ∈ Finset.range (insIdx μ), (μ.rowLen i - 1 - μ.colLen 0) = diagWeight μ :=
    diagWeight_bulgarianSolitaire_add μ
  have hiff : diagWeight (bulgarianSolitaire μ) = diagWeight μ ↔
      ∑ i ∈ Finset.range (insIdx μ), (μ.rowLen i - 1 - μ.colLen 0) = 0 :=
    ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  rw [hiff, Finset.sum_eq_zero_iff]; refine ⟨fun hzero ↦ ?_, fun _ i _ ↦ ?_⟩
  · by_contra hgt
    have := hzero 0 (by rw [Finset.mem_range, lt_insIdx_iff]; omega); omega
  · have := μ.rowLen_anti 0 i (Nat.zero_le i); omega

private lemma rowLen_bulgarianSolitaire_zero_of_le {μ : YoungDiagram}
    (h : μ.rowLen 0 ≤ μ.colLen 0 + 1) : (bulgarianSolitaire μ).rowLen 0 = μ.colLen 0 := by
  rcases Nat.eq_zero_or_pos (insIdx μ) with hr0 | hrpos
  · have heq : (bulgarianSolitaire μ).rowLen (insIdx μ) = μ.colLen 0 :=
      rowLen_bulgarianSolitaire_eq μ
    rwa [hr0] at heq
  · rw [rowLen_bulgarianSolitaire_of_lt μ hrpos]; have := (lt_insIdx_iff μ 0).mp hrpos; omega

private lemma rowLen_bulgarianSolitaire_succ_of_rowLen_zero_le {μ : YoungDiagram}
    (h : μ.rowLen 0 ≤ μ.colLen 0 + 1) (i : ℕ) :
    (bulgarianSolitaire μ).rowLen (i + 1) = μ.rowLen i - 1 := by
  rcases lt_trichotomy (i + 1) (insIdx μ) with hlt | heq | hgt
  · have h1 := (lt_insIdx_iff μ (i + 1)).mp hlt; have h2 := (lt_insIdx_iff μ i).mp (by omega)
    have ha1 := μ.rowLen_anti 0 (i + 1) (Nat.zero_le _)
    have ha2 := μ.rowLen_anti 0 i (Nat.zero_le _)
    rw [rowLen_bulgarianSolitaire_of_lt μ hlt]; omega
  · have h2 := (lt_insIdx_iff μ i).mp (by omega); have ha2 := μ.rowLen_anti 0 i (Nat.zero_le _)
    have heq' : (bulgarianSolitaire μ).rowLen (insIdx μ) = μ.colLen 0 :=
      rowLen_bulgarianSolitaire_eq μ
    rw [heq, heq']; omega
  · exact rowLen_bulgarianSolitaire_succ_of_le μ (by omega : insIdx μ ≤ i)

/-- **Anti-diagonal cyclic shift (top row)**: when `μ.rowLen 0 ≤ μ.colLen 0 + 1`, cell `(0, d)`
belongs to `bulgarianSolitaire μ` if and only if `(d, 0)` belongs to `μ`. -/
theorem mem_bulgarianSolitaire_zero_iff {μ : YoungDiagram}
    (h : μ.rowLen 0 ≤ μ.colLen 0 + 1) (d : ℕ) :
    (0, d) ∈ bulgarianSolitaire μ ↔ (d, 0) ∈ μ := by
  rw [mem_iff_lt_rowLen, rowLen_bulgarianSolitaire_zero_of_le h, mem_iff_lt_colLen]

/-- **Anti-diagonal cyclic shift (subsequent rows)**: when `μ.rowLen 0 ≤ μ.colLen 0 + 1`, cell
`(i + 1, j)` belongs to `bulgarianSolitaire μ` if and only if `(i, j + 1)` belongs to `μ`. -/
theorem mem_bulgarianSolitaire_succ_iff {μ : YoungDiagram}
    (h : μ.rowLen 0 ≤ μ.colLen 0 + 1) (i j : ℕ) :
    (i + 1, j) ∈ bulgarianSolitaire μ ↔ (i, j + 1) ∈ μ := by
  rw [mem_iff_lt_rowLen, rowLen_bulgarianSolitaire_succ_of_rowLen_zero_le h i, mem_iff_lt_rowLen]
  omega

end PaperLib.YoungDiagram

/-! ### Playable parts and reverse Bulgarian solitaire on `Nat.Partition` -/

namespace PaperLib.Nat.Partition

/-- A 0-based part index `j : ℕ` (referring to the `(j + 1)`-th largest part
`(sortedParts p)[j]`) is playable for reverse Bulgarian solitaire on `p : n.Partition` if
`j < (sortedParts p).length` and `(sortedParts p).length - 1 ≤ (sortedParts p)[j]`. -/
@[expose] def IsPlayablePart {n : ℕ} (p : n.Partition) (j : ℕ) : Prop :=
  ∃ hj : j < (sortedParts p).length, (sortedParts p).length - 1 ≤ (sortedParts p)[j]

/-- Unfolded definition of `PaperLib.Nat.Partition.IsPlayablePart`. -/
theorem isPlayablePart_def {n : ℕ} (p : n.Partition) (j : ℕ) : IsPlayablePart p j =
    (∃ hj : j < (sortedParts p).length, (sortedParts p).length - 1 ≤ (sortedParts p)[j]) :=
  by rfl

/-- Characterization of `PaperLib.Nat.Partition.IsPlayablePart` for a 0-based sorted part index
`j`. -/
@[grind =] theorem isPlayablePart_iff {n : ℕ} {p : n.Partition} {j : ℕ} :
    IsPlayablePart p j ↔
      ∃ hj : j < (sortedParts p).length, (sortedParts p).length - 1 ≤ (sortedParts p)[j] :=
  Iff.rfl

/-- Decidability of `PaperLib.Nat.Partition.IsPlayablePart` for a 0-based part index `j : ℕ`. -/
instance instDecidableIsPlayablePart {n : ℕ} (p : n.Partition) (j : ℕ) :
    Decidable (IsPlayablePart p j) :=
  if hj : j < (sortedParts p).length then
    decidable_of_iff ((sortedParts p).length - 1 ≤ (sortedParts p)[j]) ⟨(⟨hj, ·⟩), (·.2)⟩
  else isFalse fun ⟨h, _⟩ ↦ hj h

private lemma cons_getElem_eraseIdx_perm {α : Type*} :
    ∀ (l : List α) (j : ℕ) (hj : j < l.length), (l[j]'hj :: l.eraseIdx j).Perm l
  | [], _, hj => by simp at hj
  | _ :: _, 0, _ => List.Perm.refl _
  | a :: l, j + 1, hj => (List.Perm.swap a _ _).trans
      ((cons_getElem_eraseIdx_perm l j (Nat.lt_of_succ_lt_succ hj)).cons a)

private lemma coe_cons_getElem_eraseIdx {α : Type*} (l : List α) {j : ℕ} (hj : j < l.length) :
    (l[j]'hj) ::ₘ (l.eraseIdx j : Multiset α) = (l : Multiset α) :=
  Multiset.coe_eq_coe.mpr (cons_getElem_eraseIdx_perm l j hj)

private lemma eraseIdx_sublist {α : Type*} : ∀ (l : List α) (j : ℕ), (l.eraseIdx j).Sublist l
  | [], _ => List.Sublist.slnil
  | _ :: l, 0 => List.sublist_cons_self _ l
  | a :: l, j + 1 => (eraseIdx_sublist l j).cons_cons a

private lemma sum_map_add_one : ∀ u : List ℕ, (u.map (· + 1)).sum = u.sum + u.length
  | [] => rfl
  | _ :: u => by simp [sum_map_add_one u]; omega

/-- Size conservation for the list of parts produced by playing 0-based index `j` on `p`. -/
theorem IsPlayablePart.parts_sum_aux {n : ℕ} {p : n.Partition} {j : ℕ} (hj : IsPlayablePart p j) :
    ((((sortedParts p).eraseIdx j).map (· + 1) ++
      List.replicate ((sortedParts p)[j]'hj.1 - ((sortedParts p).length - 1)) 1 : List ℕ) :
      Multiset ℕ).sum = n := by
  rcases hj with ⟨hj_lt, hj_ge⟩
  have hcons := congrArg Multiset.sum (coe_cons_getElem_eraseIdx (sortedParts p) hj_lt)
  simp only [Multiset.sum_cons, Multiset.sum_coe, sum_sortedParts] at hcons
  simp only [Multiset.sum_coe, List.sum_append, sum_map_add_one, List.length_eraseIdx_of_lt hj_lt,
    List.sum_replicate, smul_eq_mul, Nat.mul_one]; omega

private lemma revParts_pairwise {n : ℕ} (p : n.Partition) {j : ℕ}
    (hj : j < (sortedParts p).length) :
    (((sortedParts p).eraseIdx j).map (· + 1) ++
      List.replicate ((sortedParts p)[j]'hj - ((sortedParts p).length - 1)) 1).Pairwise
        (· ≥ ·) := by
  have hp_map : (((sortedParts p).eraseIdx j).map (· + 1)).Pairwise (· ≥ ·) :=
    ((pairwise_ge_sortedParts p).sublist (eraseIdx_sublist (sortedParts p) j)).map
      (· + 1) fun _ _ h ↦ Nat.add_le_add_right h 1
  rw [List.pairwise_append]
  refine ⟨hp_map, List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy ↦ ?_⟩
  rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; have hy1 := (List.mem_replicate.mp hy).2; omega

/-- Partial reverse Bulgarian solitaire move on `p : n.Partition` at 0-based sorted part index
`j : ℕ` (corresponding to the `(j + 1)`-th largest part `(sortedParts p)[j]`). When `j` is
playable, removes `(sortedParts p)[j]`, increments every remaining part by `1`, and appends
`(sortedParts p)[j] - ((sortedParts p).length - 1)` parts of size `1`; otherwise returns `none`. -/
def revBulgarianSolitaire {n : ℕ} (p : n.Partition) (j : ℕ) : Option n.Partition :=
  if hj : IsPlayablePart p j then
    some <| _root_.Nat.Partition.ofSums n ((((sortedParts p).eraseIdx j).map (· + 1) ++
      List.replicate ((sortedParts p)[j]'hj.1 - ((sortedParts p).length - 1)) 1 : List ℕ) :
      Multiset ℕ) (IsPlayablePart.parts_sum_aux hj)
  else none

/-- Unfolded characterization of `PaperLib.Nat.Partition.revBulgarianSolitaire`. -/
theorem revBulgarianSolitaire_def {n : ℕ} (p : n.Partition) (j : ℕ) :
    revBulgarianSolitaire p j = if hj : IsPlayablePart p j then
      some <| _root_.Nat.Partition.ofSums n ((((sortedParts p).eraseIdx j).map (· + 1) ++
        List.replicate ((sortedParts p)[j]'hj.1 - ((sortedParts p).length - 1)) 1 : List ℕ) :
        Multiset ℕ) (IsPlayablePart.parts_sum_aux hj) else none := by rfl

/-- `revBulgarianSolitaire p j` is `some _` if and only if 0-based index `j` is playable. -/
@[simp, grind =] theorem isSome_revBulgarianSolitaire_iff {n : ℕ} {p : n.Partition} {j : ℕ} :
    (revBulgarianSolitaire p j).isSome ↔ IsPlayablePart p j := by
  by_cases hj : IsPlayablePart p j <;> simp [revBulgarianSolitaire, hj]

/-- When `j` is not playable for `p`, `revBulgarianSolitaire p j` returns `none`. -/
theorem eq_none_of_not_isPlayablePart {n : ℕ} {p : n.Partition} {j : ℕ}
    (h : ¬ IsPlayablePart p j) : revBulgarianSolitaire p j = none :=
  dite_eq_right_iff.mpr fun hj ↦ False.elim (h hj)

/-- Any `some q` returned by `revBulgarianSolitaire p j` witnesses `j < (sortedParts p).length`. -/
theorem lt_length_sortedParts_of_revBulgarianSolitaire {n : ℕ} {p q : n.Partition} {j : ℕ}
    (h : revBulgarianSolitaire p j = some q) : j < (sortedParts p).length :=
  (isSome_revBulgarianSolitaire_iff.mp (h ▸ rfl)).1

/-- Exact decreasingly sorted parts of the reverse Bulgarian solitaire image `q` when
`revBulgarianSolitaire p j = some q` (for 0-based index `j`). -/
theorem sortedParts_of_revBulgarianSolitaire {n : ℕ} {p q : n.Partition} {j : ℕ}
    (h : revBulgarianSolitaire p j = some q) :
    sortedParts q = ((sortedParts p).eraseIdx j).map (· + 1) ++
      List.replicate ((sortedParts p)[j]'(lt_length_sortedParts_of_revBulgarianSolitaire h) -
        ((sortedParts p).length - 1)) 1 := by
  have hj : IsPlayablePart p j := isSome_revBulgarianSolitaire_iff.mp (h ▸ rfl)
  simp only [revBulgarianSolitaire, hj, ↓reduceDIte, Option.some.injEq] at h; subst h
  set w := ((sortedParts p).eraseIdx j).map (· + 1) ++
    List.replicate ((sortedParts p)[j]'hj.1 - ((sortedParts p).length - 1)) 1
  have hfilt : (w : Multiset ℕ).filter (· ≠ 0) = w := Multiset.filter_eq_self.mpr fun x hx ↦ by
    simp only [w, Multiset.mem_coe, List.mem_append, List.mem_map, List.mem_replicate] at hx
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> omega
  rw [sortedParts_def, _root_.Nat.Partition.ofSums_parts, hfilt]
  simpa [w] using List.mergeSort_eq_self (· ≥ ·) (revParts_pairwise p hj.1)

/-- When `revBulgarianSolitaire p j = some q`, `q.parts.card` equals `(sortedParts p)[j]`. -/
theorem card_parts_of_revBulgarianSolitaire {n : ℕ} {p q : n.Partition} {j : ℕ}
    (h : revBulgarianSolitaire p j = some q) :
    q.parts.card = (sortedParts p)[j]'(lt_length_sortedParts_of_revBulgarianSolitaire h) := by
  have ⟨hj_lt, hj_ge⟩ : IsPlayablePart p j := isSome_revBulgarianSolitaire_iff.mp (h ▸ rfl)
  rw [← length_sortedParts q, sortedParts_of_revBulgarianSolitaire h]
  simp only [List.length_append, List.length_map, List.length_eraseIdx_of_lt hj_lt,
    List.length_replicate]; omega

/-- Forward Bulgarian solitaire is a left inverse to every valid reverse move:
if `revBulgarianSolitaire p j = some q`, then `bulgarianSolitaire q = p`. -/
theorem bulgarianSolitaire_of_revBulgarianSolitaire {n : ℕ} {p q : n.Partition} {j : ℕ}
    (h : revBulgarianSolitaire p j = some q) : bulgarianSolitaire q = p := by
  have hj : IsPlayablePart p j := isSome_revBulgarianSolitaire_iff.mp (h ▸ rfl)
  have hpos_j : 0 < (sortedParts p)[j]'hj.1 := pos_of_mem_sortedParts (List.getElem_mem hj.1)
  have hn : n ≠ 0 := by
    have hle := List.le_sum_of_mem (List.getElem_mem hj.1); rw [sum_sortedParts p] at hle; omega
  ext1; rw [parts_bulgarianSolitaire q hn, card_parts_of_revBulgarianSolitaire h,
    ← coe_sortedParts q, sortedParts_of_revBulgarianSolitaire h, Multiset.map_coe,
    Multiset.filter_coe]
  set m := (sortedParts p)[j]'hj.1 - ((sortedParts p).length - 1)
  have h1 : ((((sortedParts p).eraseIdx j).map (· + 1)).map (· - 1)).filter (· ≠ 0) =
      (sortedParts p).eraseIdx j := by
    rw [List.map_map, show ((· - 1) ∘ (· + 1) : ℕ → ℕ) = id by funext; simp, List.map_id]
    exact List.filter_eq_self.mpr fun x hx ↦ bne_iff_ne.mpr
      (pos_of_mem_sortedParts ((eraseIdx_sublist (sortedParts p) j).subset hx)).ne'
  have h2 : ((List.replicate m 1).map (· - 1)).filter (· ≠ 0) = [] := by
    rw [List.map_replicate]; exact List.filter_eq_nil_iff.mpr fun x hx ↦ by
      simp [(List.mem_replicate.mp hx).2]
  rw [List.map_append, List.filter_append, h1, h2, List.append_nil,
    coe_cons_getElem_eraseIdx (sortedParts p) hj.1, coe_sortedParts p]

/-- Two playable 0-based part indices `j₁, j₂` produce the same reverse Bulgarian solitaire
partition if and only if they have the same part size `(sortedParts p)[j₁] = (sortedParts p)[j₂]`.
-/
theorem revBulgarianSolitaire_eq_revBulgarianSolitaire_iff {n : ℕ} {p : n.Partition} {j₁ j₂ : ℕ}
    (hj₁ : IsPlayablePart p j₁) (hj₂ : IsPlayablePart p j₂) :
    revBulgarianSolitaire p j₁ = revBulgarianSolitaire p j₂ ↔
      (sortedParts p)[j₁]'hj₁.1 = (sortedParts p)[j₂]'hj₂.1 := by
  obtain ⟨q₁, hq₁⟩ := Option.isSome_iff_exists.mp (isSome_revBulgarianSolitaire_iff.mpr hj₁)
  obtain ⟨q₂, hq₂⟩ := Option.isSome_iff_exists.mp (isSome_revBulgarianSolitaire_iff.mpr hj₂)
  rw [hq₁, hq₂, Option.some.injEq]; refine ⟨fun hqq ↦ ?_, fun heq ↦ ?_⟩
  · subst hqq
    rw [← card_parts_of_revBulgarianSolitaire hq₁, ← card_parts_of_revBulgarianSolitaire hq₂]
  · have hcons : ((sortedParts p)[j₁]'hj₁.1) ::ₘ ((sortedParts p).eraseIdx j₁ : Multiset ℕ) =
        ((sortedParts p)[j₁]'hj₁.1) ::ₘ ((sortedParts p).eraseIdx j₂ : Multiset ℕ) := by
      rw [coe_cons_getElem_eraseIdx (sortedParts p) hj₁.1, heq,
        coe_cons_getElem_eraseIdx (sortedParts p) hj₂.1]
    have her := Multiset.cons_inj_right _ |>.mp hcons
    ext1; rw [← coe_sortedParts q₁, ← coe_sortedParts q₂,
      sortedParts_of_revBulgarianSolitaire hq₁, sortedParts_of_revBulgarianSolitaire hq₂,
      ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.map_coe, ← Multiset.map_coe, her, heq]

/-- **Completeness of reverse Bulgarian solitaire moves**: for `n ≠ 0`, every forward transition
`bulgarianSolitaire q = p` arises from playing some 0-based part index `j` of `p`. -/
theorem exists_revBulgarianSolitaire_of_bulgarianSolitaire_eq {n : ℕ} {p q : n.Partition}
    (hn : n ≠ 0) (h : bulgarianSolitaire q = p) : ∃ j, revBulgarianSolitaire p j = some q := by
  have hp_parts : p.parts = q.parts.card ::ₘ (q.parts.map (· - 1)).filter (· ≠ 0) :=
    h ▸ parts_bulgarianSolitaire q hn
  set c := q.parts.card; set S := (q.parts.map (· - 1)).filter (· ≠ 0)
  have hc_mem : c ∈ sortedParts p := by
    rw [sortedParts_def, Multiset.mem_sort, hp_parts]; exact Multiset.mem_cons_self c S
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hc_mem
  have hS_card : S.card ≤ c :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (Multiset.card_map _ _)
  have hp_len : (sortedParts p).length = S.card + 1 := by
    rw [length_sortedParts, hp_parts, Multiset.card_cons]
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp
    (isSome_revBulgarianSolitaire_iff.mpr ⟨hj_lt, by omega⟩)
  refine ⟨j, hq'.trans (congrArg some ?_)⟩
  have hcons : c ::ₘ ((sortedParts p).eraseIdx j : Multiset ℕ) = c ::ₘ S :=
    calc c ::ₘ ((sortedParts p).eraseIdx j : Multiset ℕ)
        = ((sortedParts p)[j]'hj_lt) ::ₘ ((sortedParts p).eraseIdx j : Multiset ℕ) := by
          rw [hj_eq]
      _ = p.parts := (coe_cons_getElem_eraseIdx (sortedParts p) hj_lt).trans (coe_sortedParts p)
      _ = c ::ₘ S := hp_parts
  have her : ((sortedParts p).eraseIdx j : Multiset ℕ) = S := Multiset.cons_inj_right c |>.mp hcons
  set Q₁ := q.parts.filter (· = 1); set Q₂ := q.parts.filter (· ≠ 1)
  have hq_split : q.parts = Q₁ + Q₂ := (Multiset.filter_add_not (· = 1) q.parts).symm
  have hQ₁_rep : Q₁ = Multiset.replicate Q₁.card 1 :=
    Multiset.eq_replicate_card.mpr fun _ hx ↦ (Multiset.mem_filter.mp hx).2
  have hS_eq : S = Q₂.map (· - 1) := by
    have h1 : (Q₁.map (· - 1)).filter (· ≠ 0) = 0 := by
      rw [hQ₁_rep, Multiset.map_replicate, Multiset.filter_eq_nil]
      exact fun a ha ↦ by simp [Multiset.eq_of_mem_replicate ha]
    have h2 : (Q₂.map (· - 1)).filter (· ≠ 0) = Q₂.map (· - 1) :=
      Multiset.filter_eq_self.mpr fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        rcases Multiset.mem_filter.mp hx with ⟨hxq, hx1⟩; have := q.parts_pos hxq; omega
    simp only [S, hq_split, Multiset.map_add, Multiset.filter_add, h1, h2, zero_add]
  have hQ₂_eq : (((sortedParts p).eraseIdx j).map (· + 1) : Multiset ℕ) = Q₂ := by
    rw [← Multiset.map_coe, her, hS_eq, Multiset.map_map,
      Multiset.map_congr rfl (g := id) fun x hx ↦ by
        have := q.parts_pos (Multiset.mem_filter.mp hx).1
        simp only [Function.comp_apply, id_eq]; omega, Multiset.map_id]
  have hQ₂_card : Q₂.card = (sortedParts p).length - 1 := by
    have := congrArg Multiset.card her
    rw [Multiset.coe_card, List.length_eraseIdx_of_lt hj_lt, hS_eq, Multiset.card_map] at this
    exact this.symm
  have hQ₁_card : Q₁.card = c - ((sortedParts p).length - 1) := by
    have : c = Q₁.card + Q₂.card := by
      change q.parts.card = Q₁.card + Q₂.card; rw [hq_split, Multiset.card_add]
    omega
  ext1; rw [← coe_sortedParts q', sortedParts_of_revBulgarianSolitaire hq', ← Multiset.coe_add,
    hQ₂_eq, hj_eq, Multiset.coe_replicate, ← hQ₁_card, ← hQ₁_rep, add_comm, ← hq_split]

end PaperLib.Nat.Partition
