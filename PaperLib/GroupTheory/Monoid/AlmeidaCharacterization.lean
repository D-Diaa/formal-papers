module

public import Mathlib.Computability.Language
public import PaperLib.GroupTheory.Monoid.PseudovarietiesDA
import Mathlib.Data.List.Count

/-!
# Almeida and Tesson–Thérien Characterizations of $\mathbf{DS}$ and $\mathbf{DA}$

This module proves Almeida's characterization of finite monoids outside the pseudovariety
$\mathbf{DS}$ via morphic recognition of the binary languages $(ab)^*$ and $(ab + b)^*$, its
aperiodic specialization to $\mathbf{A} \setminus \mathbf{DA}$ (Tesson and Thérien, 2001), and a
single-element acceptance upgrade on balanced binary words, under standard Lean axioms.

## Main definitions

* `PaperLib.Language.altABStar`: the alternating binary language $(ab)^*$ over `Bool` (`false = a`,
  `true = b`).
* `PaperLib.Language.altABBStar`: the binary language $(ab + b)^*$ over `Bool`.

## Main results

* `PaperLib.Language.mem_altABBStar_iff_mem_altABStar_of_count_eq`: on binary words with equally
  many `false` and `true` letters, membership in $(ab + b)^*$ coincides with membership in $(ab)^*$.
* `PaperLib.Monoid.not_isInDS_iff_recognizes_altABStar_or_altABBStar`: Almeida's theorem (1994,
  Exercise 8.1.6): `M ∉ DS` iff some morphism `FreeMonoid Bool →* M` recognizes $(ab)^*$ or
  $(ab + b)^*$.
* `PaperLib.Monoid.not_isInDA_iff_recognizes_altABStar_or_altABBStar`: Tesson and Thérien's lemma
  (2001, Lemma 10) for finite aperiodic monoids.
* `PaperLib.Monoid.exists_singleton_acceptor_altABStar_of_not_isInDS`: for every finite monoid
  `M ∉ DS`, there exist `θ : FreeMonoid Bool →* M` and a single element `m₀ : M` deciding $(ab)^*$
  on all nonempty balanced words (`w.count false = w.count true`).

## References

* J. Almeida, *Finite Semigroups and Universal Algebra*, World Scientific, 1994,
  ISBN 978-981-02-1895-9, Chapter 8, Exercise 8.1.6.
* P. Tesson and D. Thérien, "The computing power of programs over finite monoids", *Journal of
  Automata, Languages and Combinatorics* 7(2) (2001), 247--258.

## Tags

finite monoid, variety DS, variety DA, Almeida characterization, alternating language
-/

public section

namespace PaperLib

namespace Language

/-- The alternating binary language `(ab)^*` over `Bool` (`false` represents `a` and `true`
represents `b`). -/
def altABStar : _root_.Language Bool :=
  KStar.kstar (α := _root_.Language Bool) {[false, true]}

/-- The binary language `(ab + b)^*` over `Bool` (`false` represents `a` and `true` represents
`b`). -/
def altABBStar : _root_.Language Bool :=
  KStar.kstar (α := _root_.Language Bool) {[false, true], [true]}

/-- Explicit characterization of words in `altABStar = (ab)^*`. -/
theorem mem_altABStar_iff {w : List Bool} :
    w ∈ altABStar ↔ ∃ n : ℕ, w = (List.replicate n [false, true]).flatten := by
  rw [altABStar, _root_.Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    congr 1
    exact List.eq_replicate_iff.mpr ⟨rfl, fun u hu ↦ hL u hu⟩
  · rintro ⟨n, rfl⟩
    refine ⟨List.replicate n [false, true], rfl, fun u hu ↦ (List.mem_replicate.mp hu).2⟩

@[simp]
theorem nil_mem_altABStar : [] ∈ altABStar :=
  mem_altABStar_iff.mpr ⟨0, rfl⟩

@[simp]
theorem pair_mem_altABStar : [false, true] ∈ altABStar :=
  mem_altABStar_iff.mpr ⟨1, rfl⟩

/-- Prepending `[false, true]` preserves membership in `altABStar`. -/
theorem cons_false_true_mem_altABStar_iff {w : List Bool} :
    (false :: true :: w) ∈ altABStar ↔ w ∈ altABStar := by
  simp only [mem_altABStar_iff]
  constructor
  · rintro ⟨_ | n, h⟩
    · cases h
    · simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      exact ⟨n, h⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩

@[simp]
theorem nil_mem_altABBStar : [] ∈ altABBStar := by
  rw [altABBStar, _root_.Language.mem_kstar]
  exact ⟨[], rfl, by simp⟩

@[simp]
theorem singleton_true_mem_altABBStar : [true] ∈ altABBStar := by
  rw [altABBStar, _root_.Language.mem_kstar]
  refine ⟨[[true]], rfl, fun u hu ↦ ?_⟩
  rw [List.mem_singleton.mp hu]; exact Or.inr rfl

@[simp]
theorem pair_mem_altABBStar : [false, true] ∈ altABBStar := by
  rw [altABBStar, _root_.Language.mem_kstar]
  refine ⟨[[false, true]], rfl, fun u hu ↦ ?_⟩
  rw [List.mem_singleton.mp hu]; exact Or.inl rfl

/-- Prepending `true` preserves membership in `altABBStar`. -/
theorem cons_true_mem_altABBStar_iff {w : List Bool} :
    (true :: w) ∈ altABBStar ↔ w ∈ altABBStar := by
  rw [altABBStar, _root_.Language.mem_kstar, _root_.Language.mem_kstar]
  constructor
  · rintro ⟨L, hLw, hL⟩
    induction L with
    | nil => cases hLw
    | cons u L ih =>
      have hu : u = [false, true] ∨ u = [true] := hL u List.mem_cons_self
      rcases hu with rfl | rfl
      · cases hLw
      · simp only [List.flatten_cons, List.singleton_append, List.cons.injEq, true_and] at hLw
        exact ⟨L, hLw, fun v hv ↦ hL v (List.mem_cons_of_mem _ hv)⟩
  · rintro ⟨L, rfl, hL⟩
    refine ⟨[true] :: L, rfl, fun v hv ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact Or.inr rfl
    · exact hL v hv'

/-- Prepending `[false, true]` preserves membership in `altABBStar`. -/
theorem cons_false_true_mem_altABBStar_iff {w : List Bool} :
    (false :: true :: w) ∈ altABBStar ↔ w ∈ altABBStar := by
  rw [altABBStar, _root_.Language.mem_kstar, _root_.Language.mem_kstar]
  constructor
  · rintro ⟨L, hLw, hL⟩
    induction L with
    | nil => cases hLw
    | cons u L ih =>
      have hu : u = [false, true] ∨ u = [true] := hL u List.mem_cons_self
      rcases hu with rfl | rfl
      · simp only [List.flatten_cons, List.cons_append, List.nil_append, List.cons.injEq,
          true_and] at hLw
        exact ⟨L, hLw, fun v hv ↦ hL v (List.mem_cons_of_mem _ hv)⟩
      · cases hLw
  · rintro ⟨L, rfl, hL⟩
    refine ⟨[false, true] :: L, rfl, fun v hv ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact Or.inl rfl
    · exact hL v hv'

@[simp]
theorem singleton_false_not_mem_altABBStar : [false] ∉ altABBStar := by
  rw [altABBStar, _root_.Language.mem_kstar]
  rintro ⟨L, hLw, hL⟩
  cases L with
  | nil => cases hLw
  | cons u L =>
    have hu : u = [false, true] ∨ u = [true] := hL u List.mem_cons_self
    rcases hu with rfl | rfl <;> cases hLw

/-- No word starting with `[false, false]` lies in `altABBStar`. -/
theorem cons_false_false_not_mem_altABBStar (w : List Bool) :
    (false :: false :: w) ∉ altABBStar := by
  rw [altABBStar, _root_.Language.mem_kstar]
  rintro ⟨L, hLw, hL⟩
  cases L with
  | nil => cases hLw
  | cons u L =>
    have hu : u = [false, true] ∨ u = [true] := hL u List.mem_cons_self
    rcases hu with rfl | rfl <;> cases hLw

/-- `altABStar` is contained in `altABBStar`. -/
theorem altABStar_subset_altABBStar {w : List Bool} (hw : w ∈ altABStar) : w ∈ altABBStar := by
  obtain ⟨n, rfl⟩ := mem_altABStar_iff.mp hw
  induction n with
  | zero => exact nil_mem_altABBStar
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact cons_false_true_mem_altABBStar_iff.mpr (ih (mem_altABStar_iff.mpr ⟨n, rfl⟩))

/-- Forbidden-factor characterization of `altABBStar`: no `[false, false]` factor and does not end
in `false`. -/
theorem mem_altABBStar_iff_no_ff_no_last_f :
    ∀ w : List Bool,
      w ∈ altABBStar ↔ (¬ [false, false].IsInfix w) ∧ w.getLast? ≠ some false
  | [] => by simp
  | [false] => by simp
  | [true] => by
    refine ⟨fun _ ↦ ⟨?_, by simp⟩, fun _ ↦ singleton_true_mem_altABBStar⟩
    rintro ⟨s, t, h⟩
    have := congrArg List.length h; simp at this; omega
  | true :: x :: xs => by
    rw [cons_true_mem_altABBStar_iff, mem_altABBStar_iff_no_ff_no_last_f (x :: xs)]
    have hinf : [false, false].IsInfix (true :: x :: xs) ↔ [false, false].IsInfix (x :: xs) := by
      simp only [List.IsInfix]
      refine ⟨?_, fun ⟨s, t, h⟩ ↦ ⟨true :: s, t, by simp [h]⟩⟩
      rintro ⟨_ | ⟨_, s⟩, t, h⟩
      · cases h
      · exact ⟨s, t, (List.cons.inj h).2⟩
    rw [hinf]; rfl
  | false :: false :: xs =>
    ⟨fun h ↦ absurd h (cons_false_false_not_mem_altABBStar xs),
      fun ⟨hinf, _⟩ ↦ absurd ⟨[], xs, rfl⟩ hinf⟩
  | false :: true :: xs => by
    rw [cons_false_true_mem_altABBStar_iff, mem_altABBStar_iff_no_ff_no_last_f xs]
    have hinf : [false, false].IsInfix (false :: true :: xs) ↔ [false, false].IsInfix xs := by
      simp only [List.IsInfix]
      refine ⟨?_, fun ⟨s, t, h⟩ ↦ ⟨[false, true] ++ s, t, by simp [h]⟩⟩
      rintro ⟨_ | ⟨_, _ | ⟨_, s⟩⟩, t, h⟩
      · cases h
      · cases h
      · exact ⟨s, t, (List.cons.inj (List.cons.inj h).2).2⟩
    have hlast : (false :: true :: xs).getLast? ≠ some false ↔ xs.getLast? ≠ some false := by
      cases xs <;> simp
    rw [hinf, hlast]

/-- Forbidden-factor characterization of `altABStar`: does not start with `true`, does not end with
`false`, and contains neither `[false, false]` nor `[true, true]`. -/
theorem mem_altABStar_iff_forbidden :
    ∀ w : List Bool,
      w ∈ altABStar ↔
        w.head? ≠ some true ∧ w.getLast? ≠ some false ∧
        ¬ [false, false].IsInfix w ∧ ¬ [true, true].IsInfix w
  | [] => by simp
  | [false] => by
    refine ⟨fun h ↦ ?_, fun ⟨_, hl, _, _⟩ ↦ absurd rfl hl⟩
    obtain ⟨_ | n, hn⟩ := mem_altABStar_iff.mp h <;> cases hn
  | [true] => by
    refine ⟨fun h ↦ ?_, fun ⟨hh, _, _, _⟩ ↦ absurd rfl hh⟩
    obtain ⟨_ | n, hn⟩ := mem_altABStar_iff.mp h <;> cases hn
  | true :: _ :: _ => by
    simp only [List.head?_cons, ne_eq, not_true_eq_false, false_and, iff_false]
    intro h
    obtain ⟨_ | n, hn⟩ := mem_altABStar_iff.mp h <;> cases hn
  | false :: false :: xs => by
    constructor
    · intro h
      obtain ⟨_ | n, hn⟩ := mem_altABStar_iff.mp h <;> cases hn
    · rintro ⟨_, _, hff, _⟩
      exact (hff ⟨[], xs, rfl⟩).elim
  | false :: true :: [] => by
    refine ⟨fun _ ↦ ⟨by simp, by simp, ?_, ?_⟩, fun _ ↦ pair_mem_altABStar⟩
    · rintro ⟨_ | ⟨_, s⟩, t, h⟩
      · cases h
      · have := congrArg List.length h; simp at this; omega
    · rintro ⟨_ | ⟨_, s⟩, t, h⟩
      · cases h
      · have := congrArg List.length h; simp at this; omega
  | false :: true :: true :: xs => by
    constructor
    · intro h
      obtain ⟨_ | n, hn⟩ := mem_altABStar_iff.mp (cons_false_true_mem_altABStar_iff.mp h) <;>
        cases hn
    · rintro ⟨_, _, _, htt⟩
      exact (htt ⟨[false], xs, rfl⟩).elim
  | false :: true :: false :: xs => by
    rw [cons_false_true_mem_altABStar_iff, mem_altABStar_iff_forbidden (false :: xs)]
    have hstep : ∀ b : Bool, [b, b].IsInfix (false :: true :: false :: xs) ↔
        [b, b].IsInfix (false :: xs) := by
      intro b
      simp only [List.IsInfix]
      refine ⟨?_, fun ⟨s, t, h⟩ ↦ ⟨[false, true] ++ s, t, by simp [h]⟩⟩
      rintro ⟨_ | ⟨_, _ | ⟨_, s⟩⟩, t, h⟩
      · cases b <;> cases h
      · cases b <;> cases h
      · exact ⟨s, t, (List.cons.inj (List.cons.inj h).2).2⟩
    have hlast : (false :: true :: false :: xs).getLast? = (false :: xs).getLast? := rfl
    simp [hstep false, hstep true, hlast]

/-- On balanced binary words (`w.count false = w.count true`), membership in `altABBStar` coincides
with membership in `altABStar`. -/
theorem mem_altABBStar_iff_mem_altABStar_of_count_eq :
    ∀ {w : List Bool}, w.count false = w.count true → (w ∈ altABBStar ↔ w ∈ altABStar)
  | [], _ => by simp
  | [false], hc => by simp at hc
  | [true], hc => by simp at hc
  | false :: false :: xs, _ =>
    ⟨fun h ↦ absurd h (cons_false_false_not_mem_altABBStar xs),
      fun h ↦ absurd (altABStar_subset_altABBStar h) (cons_false_false_not_mem_altABBStar xs)⟩
  | false :: true :: xs, hc => by
    have hc' : xs.count false = xs.count true := by
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
        List.count_cons_of_ne (by decide : true ≠ false)] at hc
      omega
    rw [cons_false_true_mem_altABBStar_iff, cons_false_true_mem_altABStar_iff,
      mem_altABBStar_iff_mem_altABStar_of_count_eq hc']
  | true :: xs, hc => by
    have hcount_le : ∀ {u : List Bool}, u ∈ altABBStar → u.count false ≤ u.count true := by
      intro u hu
      rw [altABBStar, _root_.Language.mem_kstar] at hu
      obtain ⟨L, rfl, hL⟩ := hu
      induction L with
      | nil => simp
      | cons v L ih =>
        have hv : v = [false, true] ∨ v = [true] := hL v List.mem_cons_self
        have hih := ih fun z hz ↦ hL z (List.mem_cons_of_mem _ hz)
        rcases hv with rfl | rfl <;>
          · simp only [List.flatten_cons, List.count_append]
            have : [false, true].count false = 1 := rfl
            have : [false, true].count true = 1 := rfl
            have : [true].count false = 0 := rfl
            have : [true].count true = 1 := rfl
            omega
    refine ⟨fun h ↦ ?_, fun h ↦ altABStar_subset_altABBStar h⟩
    have hle := hcount_le (cons_true_mem_altABBStar_iff.mp h)
    have hct : (true :: xs).count true = xs.count true + 1 := List.count_cons_self
    have hcf : (true :: xs).count false = xs.count false :=
      List.count_cons_of_ne (by decide : true ≠ false)
    omega

end Language

namespace Monoid

variable {M : Type*}

private theorem not_isInDS_of_recognizes_altABStar [Monoid M]
    (θ : FreeMonoid Bool →* M) (P : Set M)
    (hP : (θ ∘ FreeMonoid.ofList) ⁻¹' P = (Language.altABStar : Set (List Bool))) :
    ¬ IsInDS M := by
  rintro ⟨ω, hω, hds⟩
  let x := θ (FreeMonoid.of false)
  let y := θ (FreeMonoid.of true)
  let ab : List Bool := [false, true]
  let ba : List Bool := [true, false]
  have hab : θ (FreeMonoid.ofList ab) = x * y := by simp [ab, x, y, FreeMonoid.ofList_cons]
  have hba : θ (FreeMonoid.ofList ba) = y * x := by simp [ba, x, y, FreeMonoid.ofList_cons]
  have hrep : ∀ (u : List Bool) (k : ℕ),
      θ (FreeMonoid.ofList (List.replicate k u).flatten) = θ (FreeMonoid.ofList u) ^ k := by
    intro u k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, FreeMonoid.ofList_append, map_mul, ih, pow_succ']
  let w₁ : List Bool := (List.replicate ω ab).flatten
  have hw₁_in : w₁ ∈ Language.altABStar := Language.mem_altABStar_iff.mpr ⟨ω, rfl⟩
  have hw₁_θ : θ (FreeMonoid.ofList w₁) = (x * y) ^ ω := by rw [hrep, hab]
  let block : List Bool :=
    (List.replicate ω ab).flatten ++ (List.replicate ω ba).flatten ++
      (List.replicate ω ab).flatten
  let w₂ : List Bool := (List.replicate ω block).flatten
  have hw₂_θ : θ (FreeMonoid.ofList w₂) = ((x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω) ^ ω := by
    rw [hrep]; simp only [block, FreeMonoid.ofList_append, map_mul, hrep, hab, hba]
  have hw₂_not : w₂ ∉ Language.altABStar := by
    rw [Language.mem_altABStar_iff_forbidden]
    rintro ⟨_, _, _, htt⟩
    apply htt
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hω.pos.ne'
    have h1 : (List.replicate ω ab).flatten = (List.replicate k ab).flatten ++ [false, true] := by
      rw [hk, List.replicate_succ', List.flatten_append, List.flatten_singleton]
    have h2 : (List.replicate ω ba).flatten = [true, false] ++ (List.replicate k ba).flatten := by
      rw [hk, List.replicate_succ, List.flatten_cons]
    have hblock : [true, true].IsInfix block := by
      refine ⟨(List.replicate k ab).flatten ++ [false],
        [false] ++ (List.replicate k ba).flatten ++ (List.replicate ω ab).flatten, ?_⟩
      change ((List.replicate k ab).flatten ++ [false]) ++ [true, true] ++
          ([false] ++ (List.replicate k ba).flatten ++ (List.replicate ω ab).flatten) =
        (List.replicate ω ab).flatten ++ (List.replicate ω ba).flatten ++
          (List.replicate ω ab).flatten
      conv_rhs =>
        rw [h2]
        congr
        rw [h1]
      simp [List.append_assoc]
    obtain ⟨s, t, hst⟩ := hblock
    refine ⟨s, t ++ (List.replicate k block).flatten, ?_⟩
    calc
      s ++ [true, true] ++ (t ++ (List.replicate k block).flatten)
          = (s ++ [true, true] ++ t) ++ (List.replicate k block).flatten := by
            simp [List.append_assoc]
      _ = w₂ := by rw [hst]; simp [w₂, hk, List.replicate_succ]
  have hmem₁ : (x * y) ^ ω ∈ P := by
    have : w₁ ∈ (θ ∘ FreeMonoid.ofList) ⁻¹' P := hP ▸ hw₁_in
    simpa [hw₁_θ] using this
  have hmem₂ : w₂ ∈ (θ ∘ FreeMonoid.ofList) ⁻¹' P := by
    change θ (FreeMonoid.ofList w₂) ∈ P
    rw [hw₂_θ, hds x y]; exact hmem₁
  exact hw₂_not (hP ▸ hmem₂)

private theorem not_isInDS_of_recognizes_altABBStar [Monoid M]
    (θ : FreeMonoid Bool →* M) (P : Set M)
    (hP : (θ ∘ FreeMonoid.ofList) ⁻¹' P = (Language.altABBStar : Set (List Bool))) :
    ¬ IsInDS M := by
  rintro ⟨ω, hω, hds⟩
  let x := θ (FreeMonoid.of false)
  let y := θ (FreeMonoid.of true)
  let ab : List Bool := [false, true]
  let ba : List Bool := [true, false]
  have hab : θ (FreeMonoid.ofList ab) = x * y := by simp [ab, x, y, FreeMonoid.ofList_cons]
  have hba : θ (FreeMonoid.ofList ba) = y * x := by simp [ba, x, y, FreeMonoid.ofList_cons]
  have hrep : ∀ (u : List Bool) (k : ℕ),
      θ (FreeMonoid.ofList (List.replicate k u).flatten) = θ (FreeMonoid.ofList u) ^ k := by
    intro u k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, FreeMonoid.ofList_append, map_mul, ih, pow_succ']
  let w₁ : List Bool := (List.replicate ω ab).flatten
  have hw₁_in : w₁ ∈ Language.altABBStar :=
    Language.altABStar_subset_altABBStar (Language.mem_altABStar_iff.mpr ⟨ω, rfl⟩)
  have hw₁_θ : θ (FreeMonoid.ofList w₁) = (x * y) ^ ω := by rw [hrep, hab]
  let block : List Bool :=
    (List.replicate ω ab).flatten ++ (List.replicate ω ba).flatten ++
      (List.replicate ω ab).flatten
  let w₂ : List Bool := (List.replicate ω block).flatten
  have hw₂_θ : θ (FreeMonoid.ofList w₂) = ((x * y) ^ ω * (y * x) ^ ω * (x * y) ^ ω) ^ ω := by
    rw [hrep]; simp only [block, FreeMonoid.ofList_append, map_mul, hrep, hab, hba]
  have hw₂_not : w₂ ∉ Language.altABBStar := by
    rw [Language.mem_altABBStar_iff_no_ff_no_last_f]
    rintro ⟨hff, _⟩
    apply hff
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hω.pos.ne'
    have h1 : (List.replicate ω ba).flatten = (List.replicate k ba).flatten ++ [true, false] := by
      rw [hk, List.replicate_succ', List.flatten_append, List.flatten_singleton]
    have h2 : (List.replicate ω ab).flatten = [false, true] ++ (List.replicate k ab).flatten := by
      rw [hk, List.replicate_succ, List.flatten_cons]
    have hblock : [false, false].IsInfix block := by
      refine ⟨(List.replicate ω ab).flatten ++ (List.replicate k ba).flatten ++ [true],
        [true] ++ (List.replicate k ab).flatten, ?_⟩
      change ((List.replicate ω ab).flatten ++ (List.replicate k ba).flatten ++ [true]) ++
          [false, false] ++ ([true] ++ (List.replicate k ab).flatten) =
        (List.replicate ω ab).flatten ++ (List.replicate ω ba).flatten ++
          (List.replicate ω ab).flatten
      conv_rhs =>
        rw [h1]
        rhs
        rw [h2]
      simp [List.append_assoc]
    obtain ⟨s, t, hst⟩ := hblock
    refine ⟨s, t ++ (List.replicate k block).flatten, ?_⟩
    calc
      s ++ [false, false] ++ (t ++ (List.replicate k block).flatten)
          = (s ++ [false, false] ++ t) ++ (List.replicate k block).flatten := by
            simp [List.append_assoc]
      _ = w₂ := by rw [hst]; simp [w₂, hk, List.replicate_succ]
  have hmem₁ : (x * y) ^ ω ∈ P := by
    have : w₁ ∈ (θ ∘ FreeMonoid.ofList) ⁻¹' P := hP ▸ hw₁_in
    simpa [hw₁_θ] using this
  have hmem₂ : w₂ ∈ (θ ∘ FreeMonoid.ofList) ⁻¹' P := by
    change θ (FreeMonoid.ofList w₂) ∈ P
    rw [hw₂_θ, hds x y]; exact hmem₁
  exact hw₂_not (hP ▸ hmem₂)

private theorem split_last_false {w : List Bool} (hl : w.getLast? = some false) :
    ∃ w' : List Bool, w = w' ++ [false] := by
  cases hrev : w.reverse with
  | nil =>
    have : w = [] := by simpa using congrArg List.reverse hrev
    subst this; cases hl
  | cons c rs =>
    have hcat : w = rs.reverse ++ [c] := by simpa using congrArg List.reverse hrev
    rw [hcat, List.getLast?_concat, Option.some.injEq] at hl
    exact ⟨rs.reverse, hl ▸ hcat⟩

private theorem no_ff_and_in_altABBStar_of_append_false {e : M} [Monoid M]
    (θ : FreeMonoid Bool →* M)
    (hxx : θ (FreeMonoid.of false) * θ (FreeMonoid.of false) ∉ jAbove e)
    {w' : List Bool} (hG : θ (FreeMonoid.ofList (w' ++ [false])) ∈ jAbove e) :
    w' ∈ Language.altABBStar := by
  rw [Language.mem_altABBStar_iff_no_ff_no_last_f]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, t, rfl⟩
    simp only [FreeMonoid.ofList_append, map_mul, FreeMonoid.ofList_cons,
      FreeMonoid.ofList_nil, mul_one] at hG
    exact hxx (mem_jAbove_of_mul_right (mem_jAbove_of_mul_left (mem_jAbove_of_mul_left hG)))
  · intro hl'
    obtain ⟨w'', rfl⟩ := split_last_false hl'
    rw [List.append_assoc] at hG
    simp only [FreeMonoid.ofList_append, map_mul, List.singleton_append, FreeMonoid.ofList_cons,
      FreeMonoid.ofList_nil, mul_one] at hG
    exact hxx (mem_jAbove_of_mul_right hG)

private theorem recognizes_altABStar_of_brandt [Monoid M] {e x y : M}
    (he : e * e = e) (hxy : x * y = e) (hex : e * x = x) (hye : y * e = y)
    (hxe : x * e ∉ jAbove e) (hey : e * y ∉ jAbove e) :
    ∃ (θ : FreeMonoid Bool →* M) (P : Set M),
      (θ ∘ FreeMonoid.ofList) ⁻¹' P = (Language.altABStar : Set (List Bool)) := by
  let θ : FreeMonoid Bool →* M := FreeMonoid.lift fun b ↦ if b then y else x
  let P : Set M := {1, e}
  have hP_sub : P ⊆ jAbove e := by
    intro m hm
    rcases hm with h1 | he'
    · rw [h1]; exact one_mem_jAbove he
    · rw [he']; exact self_mem_jAbove e
  have hxx : x * x ∉ jAbove e := fun h ↦
    hxe (mem_jAbove_of_mul_left (show (x * e) * x ∈ jAbove e by rwa [mul_assoc, hex]))
  have hyy : y * y ∉ jAbove e := fun h ↦
    hey (mem_jAbove_of_mul_right (show y * (e * y) ∈ jAbove e by rwa [← mul_assoc, hye]))
  have hab_pos : ∀ n : ℕ, 1 ≤ n →
      θ (FreeMonoid.ofList (List.replicate n [false, true]).flatten) = e := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp [θ, FreeMonoid.ofList_cons, hxy]
      | succ n =>
        rw [List.replicate_succ, List.flatten_cons, FreeMonoid.ofList_append, map_mul,
          ih (Nat.succ_pos n)]
        simp [θ, FreeMonoid.ofList_cons, hxy, he]
  refine ⟨θ, P, ?_⟩
  ext w
  change θ (FreeMonoid.ofList w) ∈ P ↔ w ∈ Language.altABStar
  constructor
  · intro hw
    have hmemG : θ (FreeMonoid.ofList w) ∈ jAbove e := hP_sub hw
    rw [Language.mem_altABStar_iff_forbidden]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hh
      cases w with
      | nil => cases hh
      | cons c ws =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have htw : θ (FreeMonoid.ofList (true :: ws)) = y * θ (FreeMonoid.ofList ws) := by
          simp [θ, FreeMonoid.ofList_cons]
        rcases hw with h1 | he'
        · exact hey ⟨1, θ (FreeMonoid.ofList ws) * e, by
            rw [one_mul, mul_assoc, ← mul_assoc y, ← htw, h1, one_mul, he]⟩
        · exact hey ⟨1, θ (FreeMonoid.ofList ws), by rw [one_mul, mul_assoc, ← htw, he', he]⟩
    · intro hl
      obtain ⟨w', rfl⟩ := split_last_false hl
      have htw : θ (FreeMonoid.ofList (w' ++ [false])) = θ (FreeMonoid.ofList w') * x := by
        simp [θ, FreeMonoid.ofList_append]
      rcases hw with h1 | he'
      · exact hxe ⟨e * θ (FreeMonoid.ofList w'), 1, by
          rw [mul_one, ← mul_assoc, mul_assoc e, ← htw, h1, mul_one, he]⟩
      · exact hxe ⟨θ (FreeMonoid.ofList w'), 1, by rw [mul_one, ← mul_assoc, ← htw, he', he]⟩
    · rintro ⟨s, t, rfl⟩
      simp only [FreeMonoid.ofList_append, map_mul, FreeMonoid.ofList_cons,
        FreeMonoid.ofList_nil, mul_one, θ, FreeMonoid.lift_eval_of, Bool.false_eq_true,
        ↓reduceIte] at hmemG
      exact hxx (mem_jAbove_of_mul_right (mem_jAbove_of_mul_left hmemG))
    · rintro ⟨s, t, rfl⟩
      simp only [FreeMonoid.ofList_append, map_mul, FreeMonoid.ofList_cons,
        FreeMonoid.ofList_nil, mul_one, θ, FreeMonoid.lift_eval_of, ↓reduceIte] at hmemG
      exact hyy (mem_jAbove_of_mul_right (mem_jAbove_of_mul_left hmemG))
  · intro hw
    obtain ⟨_ | n, rfl⟩ := Language.mem_altABStar_iff.mp hw
    · exact Or.inl (by simp)
    · exact Or.inr (hab_pos (n + 1) (Nat.succ_pos n))

private theorem eval_altABBStar_dichotomy [Monoid M] {a b r₁ r₂ : M}
    (θ : FreeMonoid Bool →* M) (hf : θ (FreeMonoid.of false) = a)
    (ht : θ (FreeMonoid.of true) = b) (hr₁ : a * b = r₁) (hr₂ : b = r₂)
    (h11 : r₁ * r₁ = r₁) (h12 : r₁ * r₂ = r₁) (h21 : r₂ * r₁ = r₂) (h22 : r₂ * r₂ = r₂) :
    ∀ {w : List Bool}, w ∈ Language.altABBStar → w ≠ [] →
      θ (FreeMonoid.ofList w) = r₁ ∨ θ (FreeMonoid.ofList w) = r₂ := by
  intro w hw hne
  rw [Language.altABBStar, _root_.Language.mem_kstar] at hw
  obtain ⟨L, rfl, hL⟩ := hw
  induction L with
  | nil => exact absurd rfl hne
  | cons u L ih =>
    have hu : u = [false, true] ∨ u = [true] := hL u List.mem_cons_self
    have hL' : ∀ v ∈ L, v ∈ ({[false, true], [true]} : _root_.Language Bool) :=
      fun v hv ↦ hL v (List.mem_cons_of_mem _ hv)
    rcases hu with rfl | rfl
    · by_cases hnil : L.flatten = []
      · rw [List.flatten_cons, hnil, List.append_nil]
        exact Or.inl (by simp [FreeMonoid.ofList_cons, hf, ht, hr₁])
      · rw [List.flatten_cons, FreeMonoid.ofList_append, map_mul]
        have h0 : θ (FreeMonoid.ofList [false, true]) = r₁ := by
          simp [FreeMonoid.ofList_cons, hf, ht, hr₁]
        rw [h0]
        rcases ih hL' hnil with h | h
        · exact Or.inl (by rw [h, h11])
        · exact Or.inl (by rw [h, h12])
    · by_cases hnil : L.flatten = []
      · rw [List.flatten_cons, hnil, List.append_nil]
        exact Or.inr (by simp [ht, hr₂])
      · rw [List.flatten_cons, FreeMonoid.ofList_append, map_mul]
        have h0 : θ (FreeMonoid.ofList [true]) = r₂ := by simp [ht, hr₂]
        rw [h0]
        rcases ih hL' hnil with h | h
        · exact Or.inr (by rw [h, h21])
        · exact Or.inr (by rw [h, h22])

private theorem preimage_eq_altABBStar_of_jAbove [Monoid M] {e a b r₁ r₂ : M}
    (he : e * e = e) (haa : a * a ∉ jAbove e)
    (heval : ∀ {u : List Bool}, u ∈ Language.altABBStar → u ≠ [] →
      FreeMonoid.lift (fun c : Bool ↦ if c then b else a) (FreeMonoid.ofList u) = r₁ ∨
      FreeMonoid.lift (fun c : Bool ↦ if c then b else a) (FreeMonoid.ofList u) = r₂)
    (hr₁ : r₁ ∈ jAbove e ∧ ∃ z : M, r₁ = z * b)
    (hr₂ : r₂ ∈ jAbove e ∧ ∃ z : M, r₂ = z * b)
    (hlast_contra : ∀ w' : List Bool, w' ∈ Language.altABBStar →
      FreeMonoid.lift (fun c : Bool ↦ if c then b else a)
        (FreeMonoid.ofList (w' ++ [false])) ∈
        ({1} ∪ {m | m ∈ jAbove e ∧ ∃ z : M, m = z * b} : Set M) → False) :
    ((FreeMonoid.lift fun c : Bool ↦ if c then b else a) ∘ FreeMonoid.ofList) ⁻¹'
      ({1} ∪ {m | m ∈ jAbove e ∧ ∃ z : M, m = z * b} : Set M) =
      (Language.altABBStar : Set (List Bool)) := by
  let θ : FreeMonoid Bool →* M := FreeMonoid.lift fun c ↦ if c then b else a
  let P : Set M := {1} ∪ {m | m ∈ jAbove e ∧ ∃ z : M, m = z * b}
  ext w
  change θ (FreeMonoid.ofList w) ∈ P ↔ w ∈ Language.altABBStar
  constructor
  · intro hw
    have hG : θ (FreeMonoid.ofList w) ∈ jAbove e := by
      rcases hw with h1 | ⟨hg, _⟩
      · exact h1 ▸ one_mem_jAbove he
      · exact hg
    rw [Language.mem_altABBStar_iff_no_ff_no_last_f]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, t, rfl⟩
      simp only [FreeMonoid.ofList_append, map_mul, FreeMonoid.ofList_cons, FreeMonoid.ofList_nil,
        mul_one, θ, FreeMonoid.lift_eval_of, Bool.false_eq_true, ↓reduceIte] at hG
      exact haa (mem_jAbove_of_mul_right (mem_jAbove_of_mul_left hG))
    · intro hlast
      obtain ⟨w', rfl⟩ := split_last_false hlast
      exact hlast_contra w' (no_ff_and_in_altABBStar_of_append_false θ haa hG) hw
  · intro hw
    by_cases hnil : w = []
    · subst hnil; exact Or.inl (by simp)
    · rcases heval hw hnil with hr | hr
      · exact Or.inr (hr ▸ hr₁)
      · exact Or.inr (hr ▸ hr₂)

private theorem recognizes_altABBStar_of_left [Monoid M] {e x y : M}
    (he : e * e = e) (hxy : x * y = e) (hyy : y * y = y)
    (hex : e * x = x) (hye : y * e = y) (hey : e * y = e) (hxe : x * e ∉ jAbove e) :
    ∃ (θ : FreeMonoid Bool →* M) (P : Set M),
      (θ ∘ FreeMonoid.ofList) ⁻¹' P = (Language.altABBStar : Set (List Bool)) := by
  let θ : FreeMonoid Bool →* M := FreeMonoid.lift fun b ↦ if b then y else x
  have hxx : x * x ∉ jAbove e := fun h ↦
    hxe (mem_jAbove_of_mul_left (show (x * e) * x ∈ jAbove e by rwa [mul_assoc, hex]))
  have heval {u : List Bool} := eval_altABBStar_dichotomy θ (a := x) (b := y) (r₁ := e) (r₂ := y)
    rfl rfl hxy rfl he hey hye hyy (w := u)
  have hy_mem : y ∈ jAbove e := ⟨x, 1, by simpa using hxy⟩
  refine ⟨θ, {1} ∪ {m | m ∈ jAbove e ∧ ∃ z : M, m = z * y},
    preimage_eq_altABBStar_of_jAbove he hxx (fun hu hn ↦ heval hu hn)
      ⟨self_mem_jAbove e, x, hxy.symm⟩ ⟨hy_mem, y, hyy.symm⟩ fun w' hw'_in hw ↦ ?_⟩
  have hval : θ (FreeMonoid.ofList (w' ++ [false])) = x ∨
      θ (FreeMonoid.ofList (w' ++ [false])) = y * x := by
    by_cases hnil : w' = []
    · subst hnil; exact Or.inl (by simp [θ])
    · rw [FreeMonoid.ofList_append, map_mul]
      rcases heval hw'_in hnil with hr | hr
      · exact Or.inl (by simp [θ, hr, hex])
      · exact Or.inr (by simp [θ, hr])
  rcases hval with hv | hv
  · rcases hv ▸ hw with hx1 | ⟨_, z, hxz⟩
    · exact hxe (by rw [hx1, one_mul]; exact self_mem_jAbove e)
    · have hxeq : x * e = x := by rw [hxz, mul_assoc, hye]
      exact hxe (by rwa [hxeq])
  · rcases hv ▸ hw with hyx1 | ⟨hyx, z, hyxz⟩
    · exact hxe ⟨y, 1, by rw [mul_one, ← mul_assoc, hyx1, one_mul]⟩
    · have hyxe : y * x * e = y * x := by rw [hyxz, mul_assoc, hye]
      have hxeq : x * e = x := by
        calc
          x * e = x * (y * x * e) := by
            conv_lhs => rw [← hex]
            rw [← hxy]; simp only [mul_assoc]
          _ = x := by rw [hyxe, ← mul_assoc, hxy, hex]
      exact hxe (by rw [hxeq]; exact mem_jAbove_of_mul_right hyx)

private theorem recognizes_altABBStar_of_right [Monoid M] {e u y : M}
    (he : e * e = e) (huy : u * y = e) (huu : u * u = u)
    (heu : e * u = u) (hue : u * e = e) (hye : y * e = y) (hey : e * y ∉ jAbove e) :
    ∃ (θ : FreeMonoid Bool →* M) (P : Set M),
      (θ ∘ FreeMonoid.ofList) ⁻¹' P = (Language.altABBStar : Set (List Bool)) := by
  let θ : FreeMonoid Bool →* M := FreeMonoid.lift fun b ↦ if b then u else y
  have hyy : y * y ∉ jAbove e := fun h ↦
    hey (mem_jAbove_of_mul_right (show y * (e * y) ∈ jAbove e by rwa [← mul_assoc, hye]))
  have hyu_idem : (y * u) * (y * u) = y * u := by
    calc
      y * u * (y * u) = y * (u * y) * u := by simp only [mul_assoc]
      _ = y * u := by rw [huy, hye]
  have huyu : u * (y * u) = u := by rw [← mul_assoc, huy, heu]
  have heval {w : List Bool} := eval_altABBStar_dichotomy θ (a := y) (b := u) (r₁ := y * u)
    (r₂ := u) rfl rfl rfl rfl hyu_idem (by rw [mul_assoc, huu]) huyu huu (w := w)
  have hu_mem : u ∈ jAbove e := ⟨1, e, by simpa using hue⟩
  have hyu_mem : y * u ∈ jAbove e := ⟨u, e, by rw [← mul_assoc, huy, heu, hue]⟩
  have hu_ne_e : u ≠ e := fun h ↦ hey ⟨1, 1, by rw [one_mul, mul_one]; exact h ▸ huy⟩
  refine ⟨θ, {1} ∪ {m | m ∈ jAbove e ∧ ∃ z : M, m = z * u},
    preimage_eq_altABBStar_of_jAbove he hyy (fun hu hn ↦ heval hu hn)
      ⟨hyu_mem, y, rfl⟩ ⟨hu_mem, 1, (one_mul u).symm⟩ fun w' hw'_in hw ↦ ?_⟩
  have hval : θ (FreeMonoid.ofList (w' ++ [false])) = y ∨
      θ (FreeMonoid.ofList (w' ++ [false])) = e := by
    by_cases hnil : w' = []
    · subst hnil; exact Or.inl (by simp [θ])
    · rw [FreeMonoid.ofList_append, map_mul]
      rcases heval hw'_in hnil with hr | hr
      · exact Or.inl (by simp [θ, hr, mul_assoc, huy, hye])
      · exact Or.inr (by simp [θ, hr, huy])
  rcases hval with hv | hv
  · rcases hv ▸ hw with hy1 | ⟨_, z, hyz⟩
    · exact hey (by rw [hy1, mul_one]; exact self_mem_jAbove e)
    · exact hu_ne_e (by rw [← huyu, (show y * u = y by rw [hyz, mul_assoc, huu]), huy])
  · rcases hv ▸ hw with he1 | ⟨_, z, hez⟩
    · have he1' : e = 1 := he1
      exact hey ⟨u, 1, by rw [mul_one, he1', one_mul, huy, he1']⟩
    · exact hu_ne_e (by rw [← heu, hez, mul_assoc, huu])

/-- **Almeida's characterization of $\mathbf{DS}$** (1994, Exercise 8.1.6): a finite monoid `M` is
not in `DS` if and only if there exist a morphism `θ : FreeMonoid Bool →* M` and `P ⊆ M` such that
`(θ ∘ FreeMonoid.ofList) ⁻¹' P` equals `(ab)^*` or `(ab + b)^*`. -/
theorem not_isInDS_iff_recognizes_altABStar_or_altABBStar [Monoid M] [Finite M] :
    ¬ IsInDS M ↔
      ∃ (θ : FreeMonoid Bool →* M) (P : Set M),
        (θ ∘ FreeMonoid.ofList) ⁻¹' P = (Language.altABStar : Set (List Bool)) ∨
        (θ ∘ FreeMonoid.ofList) ⁻¹' P = (Language.altABBStar : Set (List Bool)) := by
  constructor
  · intro hnot
    obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
    rw [isInDS_iff_forall_idem] at hnot
    push Not at hnot
    obtain ⟨e, he, hcase⟩ := hnot
    by_cases hA : ∃ s ∈ jAbove e, e * s * e ∉ jAbove e
    · obtain ⟨s, ⟨u₀, v₀, huv₀⟩, hese⟩ := hA
      let u := e * u₀
      let v := v₀ * e
      have huv : u * (s * v) = e := by
        calc
          e * u₀ * (s * (v₀ * e)) = e * (u₀ * s * v₀) * e := by simp only [mul_assoc]
          _ = e := by rw [huv₀, he, he]
      by_cases hes : e * s ∈ jAbove e
      · obtain ⟨u₁, v₁, huv₁⟩ := hes
        let x := e * u₁ * (e * s)
        let y := v₁ * e
        have hxy : x * y = e := by
          calc
            e * u₁ * (e * s) * (v₁ * e) = e * (u₁ * (e * s) * v₁) * e := by simp only [mul_assoc]
            _ = e := by rw [huv₁, he, he]
        have hex : e * x = x := by simp only [x, ← mul_assoc, he]
        have hye : y * e = y := by simp only [y, mul_assoc, he]
        have hxe : x * e ∉ jAbove e := fun hG ↦
          hese (mem_jAbove_of_mul_right ((show x * e = e * u₁ * (e * s * e) by
            simp only [x, mul_assoc]) ▸ hG))
        by_cases hey : e * y ∈ jAbove e
        · have hey_pow : (e * y) ^ ω = e :=
            pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, he])
              (by rw [mul_assoc, hye]) hey
          let y' := y * (e * y) ^ (2 * ω - 1)
          let x' := (e * y) * x
          have h1 : (2 * ω - 1) + 1 = 2 * ω := by have := hω.pos; omega
          have h2 : 2 * ω - 1 = (2 * ω - 2) + 1 := by have := hω.pos; omega
          have hey' : e * y' = e := by
            calc
              e * (y * (e * y) ^ (2 * ω - 1)) = (e * y) * (e * y) ^ (2 * ω - 1) := by
                rw [← mul_assoc]
              _ = (e * y) ^ (2 * ω) := by rw [← pow_succ', h1]
              _ = e := by rw [hω.pow_two_mul, hey_pow]
          have hy'e : y' * e = y' := by
            have heye : (e * y) * e = e * y := by rw [mul_assoc, hye]
            calc
              y * (e * y) ^ (2 * ω - 1) * e
                  = y * ((e * y) ^ (2 * ω - 2) * ((e * y) * e)) := by
                    rw [h2, pow_succ]; simp only [mul_assoc]
              _ = y' := by rw [heye, ← pow_succ, ← h2]
          have hx'y' : x' * y' = e := by
            calc
              (e * y) * x * (y * (e * y) ^ (2 * ω - 1))
                  = (e * y) * (x * y) * (e * y) ^ (2 * ω - 1) := by simp only [mul_assoc]
              _ = (e * y) * (e * y) ^ (2 * ω - 1) := by rw [hxy, mul_assoc e y e, hye]
              _ = (e * y) ^ (2 * ω) := by rw [← pow_succ', h1]
              _ = e := by rw [hω.pow_two_mul, hey_pow]
          have hy'y' : y' * y' = y' := by
            calc
              y' * y' = (y' * e) * y' := by rw [hy'e]
              _ = y' := by rw [mul_assoc, hey', hy'e]
          have hex' : e * x' = x' := by simp only [x', ← mul_assoc, he]
          have hx'e : x' * e ∉ jAbove e := fun hG ↦
            hxe (mem_jAbove_of_mul_right (show (e * y) * (x * e) ∈ jAbove e by
              simpa only [x', mul_assoc] using hG))
          obtain ⟨θ, P, hP⟩ := recognizes_altABBStar_of_left he hx'y' hy'y' hex' hy'e hey' hx'e
          exact ⟨θ, P, Or.inr hP⟩
        · obtain ⟨θ, P, hP⟩ := recognizes_altABStar_of_brandt he hxy hex hye hxe hey
          exact ⟨θ, P, Or.inl hP⟩
      · let y := s * v
        have heu : e * u = u := by simp only [u, ← mul_assoc, he]
        have hye : y * e = y := by simp only [y, v, mul_assoc, he]
        have hey : e * y ∉ jAbove e := fun hG ↦
          hes (mem_jAbove_of_mul_left (by simpa only [y, mul_assoc] using hG))
        by_cases hue : u * e ∈ jAbove e
        · have hue_pow : (u * e) ^ ω = e :=
            pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, heu])
              (by rw [mul_assoc, he]) hue
          let u' := (u * e) ^ (2 * ω - 1) * u
          let y' := y * (u * e)
          have h1 : (2 * ω - 1) + 1 = 2 * ω := by have := hω.pos; omega
          have h2 : 2 * ω - 1 = (2 * ω - 2) + 1 := by have := hω.pos; omega
          have hu'e : u' * e = e := by
            calc
              (u * e) ^ (2 * ω - 1) * u * e = (u * e) ^ (2 * ω - 1) * (u * e) := by
                rw [mul_assoc]
              _ = (u * e) ^ (2 * ω) := by rw [← pow_succ, h1]
              _ = e := by rw [hω.pow_two_mul, hue_pow]
          have heu' : e * u' = u' := by
            have heue : e * (u * e) = u * e := by rw [← mul_assoc, heu]
            calc
              e * ((u * e) ^ (2 * ω - 1) * u)
                  = ((e * (u * e)) * (u * e) ^ (2 * ω - 2)) * u := by
                    rw [h2, pow_succ']; simp only [mul_assoc]
              _ = u' := by rw [heue, ← pow_succ', ← h2]
          have hu'y' : u' * y' = e := by
            calc
              (u * e) ^ (2 * ω - 1) * u * (y * (u * e))
                  = (u * e) ^ (2 * ω - 1) * (u * y) * (u * e) := by simp only [mul_assoc]
              _ = (u * e) ^ (2 * ω - 1) * (u * e) := by rw [huv, mul_assoc _ e, ← mul_assoc e, heu]
              _ = (u * e) ^ (2 * ω) := by rw [← pow_succ, h1]
              _ = e := by rw [hω.pow_two_mul, hue_pow]
          have hu'u' : u' * u' = u' := by
            calc
              u' * u' = u' * (e * u') := by rw [heu']
              _ = u' := by rw [← mul_assoc, hu'e, heu']
          have hy'e : y' * e = y' := by simp only [y', mul_assoc, he]
          have hey' : e * y' ∉ jAbove e := fun hG ↦
            hey (mem_jAbove_of_mul_left (show (e * y) * (u * e) ∈ jAbove e by
              simpa only [y', mul_assoc] using hG))
          obtain ⟨θ, P, hP⟩ := recognizes_altABBStar_of_right he hu'y' hu'u' heu' hu'e hy'e hey'
          exact ⟨θ, P, Or.inr hP⟩
        · obtain ⟨θ, P, hP⟩ := recognizes_altABStar_of_brandt he huv heu hye hue hey
          exact ⟨θ, P, Or.inl hP⟩
    · push Not at hA
      obtain ⟨s, hs, t, ht, hst⟩ := hcase hA
      have hse : (e * s * e) ^ ω = e :=
        pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, ← mul_assoc, he])
          (by rw [mul_assoc, he]) (hA s hs)
      have hte : (e * t * e) ^ ω = e :=
        pow_idem_eq_of_mem_jAbove hω he (by rw [← mul_assoc, ← mul_assoc, he])
          (by rw [mul_assoc, he]) (hA t ht)
      let is := (e * s * e) ^ (2 * ω - 1)
      let it := (e * t * e) ^ (2 * ω - 1)
      have his_r : is * (e * s * e) = e := (localGroup_mul_inv hω hse).2
      have hit_l : (e * t * e) * it = e := (localGroup_mul_inv hω hte).1
      have hite_l : e * it = it := by
        have : 2 * ω - 1 = 1 + (2 * ω - 2) := by have := hω.pos; omega
        simp only [it, this, pow_add, pow_one, ← mul_assoc, he]
      have hite_r : it * e = it := by
        have : 2 * ω - 1 = (2 * ω - 2) + 1 := by have := hω.pos; omega
        simp only [it, this, pow_add, pow_one, mul_assoc, he]
      let h := it * is
      have hmid1 : (e * t * e) * h * (e * s * e) = e := by
        calc
          (e * t * e) * (it * is) * (e * s * e)
              = ((e * t * e) * it) * (is * (e * s * e)) := by simp only [mul_assoc]
          _ = e := by rw [hit_l, his_r, he]
      have hmid2 : h * (e * s * e) * (e * t * e) * h = h := by
        calc
          it * is * (e * s * e) * (e * t * e) * (it * is)
              = it * (is * (e * s * e)) * ((e * t * e) * it) * is := by simp only [mul_assoc]
          _ = it * is := by rw [his_r, hit_l, hite_r, hite_r]
      let a := t * e * h * e * s
      let θ : FreeMonoid Bool →* M := FreeMonoid.lift fun b ↦ if b then e else a
      let P : Set M := {1} ∪ {m | m ∈ jAbove e ∧ ∃ z : M, m = z * e}
      have haa : a * a ∉ jAbove e := fun hG ↦
        hst (mem_jAbove_of_mul_right (mem_jAbove_of_mul_left
          ((show a * a = (t * e * h * e) * (s * t) * (e * h * e * s) by
            simp only [a, mul_assoc]) ▸ hG)))
      have hae_idem : (a * e) * (a * e) = a * e := by
        have h1 : a * e = t * e * h * e * s * (e * e) := by rw [he]
        calc
          (a * e) * (a * e) = (t * e * h * e * s * (e * e)) * (t * e * h * e * s * e) :=
            congrArg (· * (a * e)) h1
          _ = t * e * (h * (e * s * e) * (e * t * e) * h) * e * s * e := by simp only [mul_assoc]
          _ = a * e := by rw [hmid2]
      have heae : e * (a * e) = e := by
        calc
          e * (t * e * h * e * s * e) = (e * t * e) * h * (e * s * e) := by simp only [mul_assoc]
          _ = e := hmid1
      have hae_mem : a * e ∈ jAbove e := ⟨e, 1, by rw [mul_one, heae]⟩
      have heval {u : List Bool} := eval_altABBStar_dichotomy θ (a := a) (b := e) (r₁ := a * e)
        (r₂ := e) rfl rfl rfl rfl hae_idem (by rw [mul_assoc, he]) heae he (w := u)
      refine ⟨θ, P, Or.inr (preimage_eq_altABBStar_of_jAbove he haa (fun hu hn ↦ heval hu hn)
        ⟨hae_mem, a, rfl⟩ ⟨self_mem_jAbove e, e, he.symm⟩ fun w' hw'_in hw ↦ ?_)⟩
      let q := θ (FreeMonoid.ofList (w' ++ [false]))
      have hq_not_mul : q * t ∉ jAbove e := fun hqt ↦ by
        have hqa : q = θ (FreeMonoid.ofList w') * a := by simp [q, θ]
        rw [hqa] at hqt
        exact hst (mem_jAbove_of_mul_right
          ((show θ (FreeMonoid.ofList w') * a * t =
            (θ (FreeMonoid.ofList w') * t * e * h * e) * (s * t) by
              simp only [a, mul_assoc]) ▸ hqt))
      rcases hw with h1 | ⟨_, z, hze⟩
      · exact hq_not_mul (by change q = 1 at h1; rw [h1, one_mul]; exact ht)
      · have hqe : q * e = q := by change q = z * e at hze; rw [hze, mul_assoc, he]
        have heqe : e * (q * e) = e := by
          by_cases hnil : w' = []
          · subst hnil; simpa [q, θ] using heae
          · have hqs : q * e = θ (FreeMonoid.ofList w') * (a * e) := by
              simp [q, θ, mul_assoc]
            rw [hqs]
            rcases heval hw'_in hnil with hr | hr
            · rw [hr, hae_idem, heae]
            · rw [hr, heae, he]
        refine hq_not_mul ⟨e, e * it, ?_⟩
        have hqe2 : q * (e * e) = q := by rw [he, hqe]
        calc
          e * (q * t) * (e * it) = (e * (q * e)) * (e * t * e) * it := by
            conv_lhs => rw [← hqe2]
            simp only [mul_assoc]
          _ = (e * t * e) * it := by rw [heqe, ← mul_assoc e (e * t), ← mul_assoc e e, he]
          _ = e := hit_l
  · rintro ⟨θ, P, hP | hP⟩
    · exact not_isInDS_of_recognizes_altABStar θ P hP
    · exact not_isInDS_of_recognizes_altABBStar θ P hP

/-- **Tesson–Thérien characterization of $\mathbf{A} \setminus \mathbf{DA}$** (2001, Lemma 10): an
aperiodic finite monoid `M` is not in `DA` if and only if there exist a morphism
`θ : FreeMonoid Bool →* M` and `P ⊆ M` recognizing `(ab)^*` or `(ab + b)^*`. -/
theorem not_isInDA_iff_recognizes_altABStar_or_altABBStar [Monoid M] [Finite M]
    (hA : IsAperiodicMonoid M) :
    ¬ IsInDA M ↔
      ∃ (θ : FreeMonoid Bool →* M) (P : Set M),
        (θ ∘ FreeMonoid.ofList) ⁻¹' P = (Language.altABStar : Set (List Bool)) ∨
        (θ ∘ FreeMonoid.ofList) ⁻¹' P = (Language.altABBStar : Set (List Bool)) := by
  rw [← isInDS_and_isAperiodic_iff_isInDA, ← not_isInDS_iff_recognizes_altABStar_or_altABBStar]
  simp [hA]

/-- Single-element acceptance upgrade for `M ∉ DS`: there exist a morphism
`θ' : FreeMonoid Bool →* M` and a *single* element `m₀ : M` deciding `(ab)^*` on all nonempty
balanced words (`w.count false = w.count true`). -/
theorem exists_singleton_acceptor_altABStar_of_not_isInDS [Monoid M] [Finite M]
    (hM : ¬ IsInDS M) :
    ∃ (θ' : FreeMonoid Bool →* M) (m₀ : M),
      ∀ w : List Bool, w ≠ [] → w.count false = w.count true →
        (w ∈ Language.altABStar ↔ θ' (FreeMonoid.ofList w) = m₀) := by
  obtain ⟨θ, P, hP⟩ := not_isInDS_iff_recognizes_altABStar_or_altABBStar.mp hM
  obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
  let x := θ (FreeMonoid.of false)
  let y := θ (FreeMonoid.of true)
  let m₀ : M := (x * y) ^ ω
  let θ' : FreeMonoid Bool →* M :=
    FreeMonoid.lift fun b ↦ if b then y * (x * y) ^ (ω - 1) else x
  have hω1 : (ω - 1) + 1 = ω := by have := hω.pos; omega
  have hab' : θ' (FreeMonoid.ofList [false, true]) = m₀ := by
    change x * (y * (x * y) ^ (ω - 1)) = (x * y) ^ ω
    rw [← mul_assoc, ← pow_succ', hω1]
  have hrep : ∀ k : ℕ,
      θ (FreeMonoid.ofList (List.replicate k [false, true]).flatten) = (x * y) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, FreeMonoid.ofList_append, map_mul, ih, pow_succ']
      simp [x, y, FreeMonoid.ofList_cons]
  let φ : List Bool → List Bool := fun w ↦
    w.flatMap fun b ↦
      if b then true :: (List.replicate (ω - 1) [false, true]).flatten else [false]
  have hθ'_eq : ∀ w : List Bool, θ' (FreeMonoid.ofList w) = θ (FreeMonoid.ofList (φ w)) := by
    intro w
    induction w with
    | nil => simp [φ]
    | cons b w ih =>
      cases b
      · simp [φ, θ', x, FreeMonoid.ofList_cons, ih]
      · have hrt := hrep (ω - 1)
        simp only [φ, θ', List.flatMap_cons, ↓reduceIte, FreeMonoid.ofList_cons,
          FreeMonoid.ofList_append, map_mul, FreeMonoid.lift_eval_of, ih, hrt, y, mul_assoc]
  have hm₀_mem : m₀ ∈ P := by
    have hw : (List.replicate ω [false, true]).flatten ∈ Language.altABStar :=
      Language.mem_altABStar_iff.mpr ⟨ω, rfl⟩
    have hwP : (List.replicate ω [false, true]).flatten ∈ (θ ∘ FreeMonoid.ofList) ⁻¹' P := by
      rcases hP with h1 | h2
      · rw [h1]; exact hw
      · rw [h2]; exact Language.altABStar_subset_altABBStar hw
    simpa [m₀, hrep ω] using hwP
  have hpos : ∀ k : ℕ,
      θ' (FreeMonoid.ofList (List.replicate (k + 1) [false, true]).flatten) = m₀ := by
    intro k
    induction k with
    | zero => simpa using hab'
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, FreeMonoid.ofList_append, map_mul, ih, hab']
      exact hω.mul_self (x * y)
  refine ⟨θ', m₀, fun w hne hcnt ↦ ?_⟩
  constructor
  · intro hw
    obtain ⟨_ | n, rfl⟩ := Language.mem_altABStar_iff.mp hw
    · exact absurd rfl hne
    · exact hpos n
  · intro heq
    by_contra hnot
    have hnot_abb : w ∉ Language.altABBStar := fun habb ↦
      hnot ((Language.mem_altABBStar_iff_mem_altABStar_of_count_eq hcnt).mp habb)
    have hφ_not_abb : φ w ∉ Language.altABBStar := by
      rw [Language.mem_altABBStar_iff_no_ff_no_last_f] at hnot_abb ⊢
      intro ⟨hff, hlast⟩
      refine hnot_abb ⟨fun ⟨s, t, hst⟩ ↦ ?_, fun hwl ↦ ?_⟩
      · subst hst
        exact hff ⟨φ s, φ t, by simp [φ, List.flatMap_append]⟩
      · obtain ⟨w', rfl⟩ := split_last_false hwl
        exact hlast (by simp [φ, List.flatMap_append])
    have hφP : φ w ∈ (θ ∘ FreeMonoid.ofList) ⁻¹' P := by
      change θ (FreeMonoid.ofList (φ w)) ∈ P
      rw [← hθ'_eq w, heq]; exact hm₀_mem
    rcases hP with h1 | h2
    · rw [h1] at hφP; exact hφ_not_abb (Language.altABStar_subset_altABBStar hφP)
    · rw [h2] at hφP; exact hφ_not_abb hφP

end Monoid

end PaperLib
