module

public import PaperLib.Optimization.GameTheory.SocialChoice.Basic
public import PaperLib.Optimization.GameTheory.SocialChoice.Equivalence
public import PaperLib.Optimization.GameTheory.QuasilinearVCG
public import PaperLib.Optimization.GameTheory.MatchingMarket.Optimality
public import TauCeti.Order.Lattice.Submodular

import PaperLib.Optimization.GameTheory.MatchingMarket.UniqueStability
import PaperLib.Optimization.Combinatorial.Submodular
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Option.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Lattice
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Arrow, Gibbard–Satterthwaite, VCG Clarke Pivot, and Gale–Shapley Stable Matching

Develops four pillars of social choice, mechanism design, and matching markets under standard Lean
axioms: (1) Geanakoplos's pivotal-voter proof of **Arrow's Impossibility Theorem**; (2) the
**Gibbard–Satterthwaite Theorem** via Reny/Sen lifting; (3) **VCG Clarke Pivot Mechanisms** and
welfare-submodular monotonicity; and (4) **Gale–Shapley Deferred Acceptance**, Conway's
distributive lattice, proposer strategyproofness, and the **Rural Hospitals Theorem**, plus finite
non-vacuity and sharpness witnesses.
-/

public section

namespace Optimization.ShapleyArrowBandits

/-! ### Section 1: Geanakoplos's Pivotal-Voter Proof of Arrow's Impossibility Theorem -/

section ArrowTheorem

/-- A social welfare function mapping an `N`-voter profile to a linear preference on `A`. -/
abbrev SocialWelfareFunction (A : Type*) (N : ℕ) : Type _ :=
  PaperLib.SocialChoice.Profile A N → PaperLib.SocialChoice.LinearPreference A

/-- Weak Pareto efficiency: unanimous preference for `a` over `b` yields social preference. -/
def IsWeakPareto {A : Type*} {N : ℕ} (F : SocialWelfareFunction A N) : Prop :=
  ∀ (p : PaperLib.SocialChoice.Profile A N) (a b : A),
    (∀ i : Fin N, (p i).rel a b) → (F p).rel a b

/-- Definitional equality for `IsWeakPareto`. -/
theorem isWeakPareto_def {A : Type*} {N : ℕ} (F : SocialWelfareFunction A N) :
    IsWeakPareto F = ∀ (p : PaperLib.SocialChoice.Profile A N) (a b : A),
      (∀ i : Fin N, (p i).rel a b) → (F p).rel a b := by rfl

/-- Characterization of `IsWeakPareto`. -/
@[simp, grind =] theorem isWeakPareto_iff {A : Type*} {N : ℕ} {F : SocialWelfareFunction A N} :
    IsWeakPareto F ↔ ∀ (p : PaperLib.SocialChoice.Profile A N) (a b : A),
      (∀ i : Fin N, (p i).rel a b) → (F p).rel a b := Iff.rfl

/-- Independence of Irrelevant Alternatives (IIA). -/
def IsIIA {A : Type*} {N : ℕ} (F : SocialWelfareFunction A N) : Prop :=
  ∀ (p p' : PaperLib.SocialChoice.Profile A N) (a b : A),
    (∀ i : Fin N, (p i).rel a b ↔ (p' i).rel a b) → ((F p).rel a b ↔ (F p').rel a b)

/-- Definitional equality for `IsIIA`. -/
theorem isIIA_def {A : Type*} {N : ℕ} (F : SocialWelfareFunction A N) :
    IsIIA F = ∀ (p p' : PaperLib.SocialChoice.Profile A N) (a b : A),
      (∀ i : Fin N, (p i).rel a b ↔ (p' i).rel a b) → ((F p).rel a b ↔ (F p').rel a b) := by
  rfl

/-- Characterization of `IsIIA`. -/
@[simp, grind =] theorem isIIA_iff {A : Type*} {N : ℕ} {F : SocialWelfareFunction A N} :
    IsIIA F ↔ ∀ (p p' : PaperLib.SocialChoice.Profile A N) (a b : A),
      (∀ i : Fin N, (p i).rel a b ↔ (p' i).rel a b) → ((F p).rel a b ↔ (F p').rel a b) :=
  Iff.rfl

private lemma pref_rel_iff_not {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A)
    {a b : A} (hab : a ≠ b) : P.rel b a ↔ ¬ P.rel a b :=
  ⟨fun hba h ↦ P.asymm h hba, fun h ↦ (P.trichotomous a b).elim (absurd · h)
    (·.elim (absurd · hab) id)⟩

/-- Two-sided pairwise characterization of `IsIIA`. -/
theorem isIIA_iff_both {A : Type*} {N : ℕ} {F : SocialWelfareFunction A N} :
    IsIIA F ↔ ∀ (p p' : PaperLib.SocialChoice.Profile A N) (a b : A),
      (∀ i : Fin N, ((p i).rel a b ↔ (p' i).rel a b) ∧ ((p i).rel b a ↔ (p' i).rel b a)) →
        ((F p).rel a b ↔ (F p').rel a b) := by
  refine ⟨fun h p p' a b hab ↦ h p p' a b fun i ↦ (hab i).1, fun h p p' a b hab ↦ ?_⟩
  by_cases hEq : a = b
  · subst hEq; simp only [(F p).irrefl, (F p').irrefl]
  · exact h p p' a b fun i ↦
      ⟨hab i, by rw [pref_rel_iff_not (p i) hEq, pref_rel_iff_not (p' i) hEq, hab i]⟩

/-- Dictatorship for a social welfare function `F`. -/
def IsSWFDictatorial {A : Type*} {N : ℕ} (F : SocialWelfareFunction A N) : Prop :=
  ∃ i : Fin N, ∀ p : PaperLib.SocialChoice.Profile A N, F p = p i

/-- Definitional equality for `IsSWFDictatorial`. -/
theorem isSWFDictatorial_def {A : Type*} {N : ℕ} (F : SocialWelfareFunction A N) :
    IsSWFDictatorial F =
      ∃ i : Fin N, ∀ p : PaperLib.SocialChoice.Profile A N, F p = p i := by
  rfl

/-- Characterization of `IsSWFDictatorial`. -/
@[simp, grind =] theorem isSWFDictatorial_iff {A : Type*} {N : ℕ} {F : SocialWelfareFunction A N} :
    IsSWFDictatorial F ↔ ∃ i : Fin N, ∀ p : PaperLib.SocialChoice.Profile A N, F p = p i :=
  Iff.rfl

/-- Pairwise relational characterization of `IsSWFDictatorial`. -/
theorem isSWFDictatorial_iff_rel {A : Type*} {N : ℕ} {F : SocialWelfareFunction A N} :
    IsSWFDictatorial F ↔
      ∃ i : Fin N, ∀ (p : PaperLib.SocialChoice.Profile A N) (a b : A),
        (F p).rel a b ↔ (p i).rel a b :=
  ⟨fun ⟨i, hi⟩ ↦ ⟨i, fun p a b ↦ by rw [hi p]⟩,
   fun ⟨i, hi⟩ ↦ ⟨i, fun p ↦ by ext a b; exact hi p a b⟩⟩

private def liftPred {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A) (p : A → Prop) :
    PaperLib.SocialChoice.LinearPreference A where
  relSet := { xy | (p xy.1 ∧ ¬ p xy.2) ∨ ((p xy.1 ↔ p xy.2) ∧ P.rel xy.1 xy.2) }
  isStrictTotalOrder' := {
    irrefl := fun _ h ↦ h.elim (fun h ↦ h.2 h.1) (fun h ↦ P.irrefl _ h.2)
    trans := fun _ _ _ h1 h2 ↦ by
      rcases h1 with ⟨hx, hy⟩ | ⟨hxy, hp1⟩ <;> rcases h2 with ⟨hy', hz⟩ | ⟨hyz, hp2⟩
      exacts [absurd hy' hy, .inl ⟨hx, fun hz' ↦ hy (hyz.mpr hz')⟩,
        .inl ⟨hxy.mpr hy', hz⟩, .inr ⟨hxy.trans hyz, P.trans hp1 hp2⟩]
    trichotomous := fun x y hxy hyx ↦ by
      have htr (hp : p x ↔ p y) : x = y := (P.trichotomous x y).elim
        (fun h ↦ absurd (.inr ⟨hp, h⟩) hxy) (·.elim id fun h ↦ absurd (.inr ⟨hp.symm, h⟩) hyx)
      rcases Classical.em (p x) with hx | hx <;> rcases Classical.em (p y) with hy | hy
      exacts [htr (iff_of_true hx hy), absurd (.inl ⟨hx, hy⟩) hxy,
        absurd (.inl ⟨hy, hx⟩) hyx, htr (iff_of_false hx hy)] }

/-- Lifts a subset `S : Set A` to the top of `P`, preserving `P.rel` within `S` and `Sᶜ`. -/
def liftSetToTop {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A) (S : Set A) :
    PaperLib.SocialChoice.LinearPreference A := liftPred P (· ∈ S)

/-- Evaluates the strict preference relation of `liftSetToTop P S`. -/
@[simp, grind =] theorem liftSetToTop_rel_iff {A : Type*}
    (P : PaperLib.SocialChoice.LinearPreference A) (S : Set A) (x y : A) :
    (liftSetToTop P S).rel x y ↔ (x ∈ S ∧ y ∉ S) ∨ ((x ∈ S ↔ y ∈ S) ∧ P.rel x y) := Iff.rfl

/-- Symmetry of lifting `{a, b}` to the top. -/
theorem liftSetToTop_pair_comm {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A)
    (a b : A) :
    liftSetToTop P {a, b} = liftSetToTop P {b, a} := by ext x y; simp [Set.pair_comm]

/-- Monotonicity of lifting nested sets to the top. -/
theorem rel_liftSetToTop_of_subset {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A)
    {S T : Set A} (hTS : T ⊆ S) {c x : A} (hc : c ∈ T) (hrel : (liftSetToTop P S).rel c x) :
    (liftSetToTop P T).rel c x := by
  rw [liftSetToTop_rel_iff] at hrel ⊢; by_cases hx : x ∈ T
  · exact .inr ⟨⟨fun _ ↦ hx, fun _ ↦ hc⟩, hrel.elim (fun h ↦ absurd (hTS hx) h.2) (·.2)⟩
  · exact .inl ⟨hc, hx⟩

/-- Demotes alternative `b` to the unique bottom position of `P`. -/
def moveToBottom {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A) (b : A) :
    PaperLib.SocialChoice.LinearPreference A := liftPred P (· ≠ b)

/-- Evaluates the strict preference relation of `moveToBottom P b`. -/
@[simp, grind =] theorem moveToBottom_rel_iff {A : Type*}
    (P : PaperLib.SocialChoice.LinearPreference A) (b x y : A) :
    (moveToBottom P b).rel x y ↔ (x ≠ b ∧ y = b) ∨ (x ≠ b ∧ y ≠ b ∧ P.rel x y) := by
  change ((x ≠ b ∧ ¬ y ≠ b) ∨ ((x ≠ b ↔ y ≠ b) ∧ P.rel x y)) ↔ _
  by_cases hx : x = b <;> by_cases hy : y = b <;> simp [hx, hy]

/-- Every `x ≠ b` is strictly preferred to `b` in `moveToBottom P b`. -/
theorem rel_moveToBottom_of_ne {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A) {b x : A}
    (hx : x ≠ b) : (moveToBottom P b).rel x b := (moveToBottom_rel_iff P b x b).mpr (.inl ⟨hx, rfl⟩)

/-- Nothing is strictly below `b` in `moveToBottom P b`. -/
theorem not_moveToBottom_rel {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A) (b y : A) :
    ¬ (moveToBottom P b).rel b y := by simp

/-- On alternatives distinct from `b`, `moveToBottom P b` agrees with `P`. -/
theorem moveToBottom_rel_iff_of_ne {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A)
    {b x y : A} (hx : x ≠ b) (hy : y ≠ b) : (moveToBottom P b).rel x y ↔ P.rel x y := by
  simp [hx, hy]

/-- Promotes `a` to the top and `b` immediately below `a` (when `a ≠ b`). -/
def movePairToTop {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A) (a b : A) :
    PaperLib.SocialChoice.LinearPreference A := (P.moveToTop b).moveToTop a

/-- Evaluates the strict preference relation of `movePairToTop P a b`. -/
@[simp, grind =] theorem movePairToTop_rel_iff {A : Type*}
    (P : PaperLib.SocialChoice.LinearPreference A) (a b x y : A) :
    (movePairToTop P a b).rel x y ↔ (x = a ∧ y ≠ a) ∨
      (x ≠ a ∧ y ≠ a ∧ ((x = b ∧ y ≠ b) ∨ (x ≠ b ∧ y ≠ b ∧ P.rel x y))) := by
  simp [movePairToTop]

/-- In `movePairToTop P a b`, `a` is strictly preferred to every `y ≠ a`. -/
theorem movePairToTop_fst_rel {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A) (a b : A)
    {y : A} (hy : y ≠ a) : (movePairToTop P a b).rel a y :=
  (movePairToTop_rel_iff P a b a y).mpr (.inl ⟨rfl, hy⟩)

/-- In `movePairToTop P a b`, `b` is strictly preferred to every `y ∉ {a, b}`. -/
theorem movePairToTop_snd_rel {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A) {a b y : A}
    (hba : b ≠ a) (hy : y ≠ a) (hyb : y ≠ b) : (movePairToTop P a b).rel b y :=
  (movePairToTop_rel_iff P a b b y).mpr (.inr ⟨hba, hy, .inl ⟨rfl, hyb⟩⟩)

private def IsExtremalAt {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A) (b : A) :
    Prop :=
  (∀ x ≠ b, P.rel b x) ∨ (∀ x ≠ b, P.rel x b)

private lemma arrow_extremal_lemma {A : Type*} {N : ℕ} (F : SocialWelfareFunction A N)
    (hwp : IsWeakPareto F) (hiia : IsIIA F) (b : A) (p : PaperLib.SocialChoice.Profile A N)
    (hext : ∀ i : Fin N, IsExtremalAt (p i) b) : IsExtremalAt (F p) b := by
  classical
  by_contra hnot; dsimp only [IsExtremalAt] at hnot; push Not at hnot
  obtain ⟨⟨a, hane, hna⟩, ⟨c, hcne, hnc⟩⟩ := hnot
  have hab := (pref_rel_iff_not (F p) hane.symm).mpr hna
  have hbc := (pref_rel_iff_not (F p) hcne).mpr hnc
  have hac_ne : a ≠ c := (F p).ne_of_rel ((F p).trans hab hbc)
  let p' : PaperLib.SocialChoice.Profile A N := fun i ↦ if ∀ x ≠ b, (p i).rel b x
    then movePairToTop (p i) b c else moveToBottom ((p i).moveToTop c) b
  refine (F p').asymm ((F p').trans ((hiia p p' a b fun i ↦ by
      dsimp only [p']; split_ifs with ht
      exacts [iff_of_false (fun h ↦ (p i).asymm (ht a hane) h)
          (fun h ↦ (movePairToTop _ b c).asymm (movePairToTop_fst_rel _ b c hane) h),
        iff_of_true ((hext i).resolve_left ht a hane) (rel_moveToBottom_of_ne _ hane)]).mp hab)
    ((hiia p p' b c fun i ↦ by
      dsimp only [p']; split_ifs with ht
      exacts [iff_of_true (ht c hcne) (movePairToTop_fst_rel _ b c hcne),
        iff_of_false (fun h ↦ (p i).asymm ((hext i).resolve_left ht c hcne) h)
          (not_moveToBottom_rel _ b c)]).mp hbc)) (hwp p' c a fun i ↦ by
    dsimp only [p']; split_ifs
    exacts [movePairToTop_snd_rel (p i) hcne hane hac_ne, (moveToBottom_rel_iff_of_ne _
      hcne hane).mpr (((p i).moveToTop_rel_iff c c a).mpr (.inl ⟨rfl, hac_ne⟩))])

private def switchProfile {A : Type*} {N : ℕ} (p₀ : PaperLib.SocialChoice.Profile A N) (b : A)
    (k : ℕ) : PaperLib.SocialChoice.Profile A N :=
  fun i ↦ if i.1 < k then (p₀ i).moveToTop b else moveToBottom (p₀ i) b

private lemma arrow_pivotal_voter {A : Type*} [Fintype A] (hcard : 2 ≤ Fintype.card A)
    {N : ℕ} (F : SocialWelfareFunction A N) (hwp : IsWeakPareto F) (hiia : IsIIA F) (b : A) :
    ∃ (p₀ : PaperLib.SocialChoice.Profile A N) (i₀ : Fin N),
      (∀ x ≠ b, (F (switchProfile p₀ b i₀.1)).rel x b) ∧
      (∀ x ≠ b, (F (switchProfile p₀ b (i₀.1 + 1))).rel b x) := by
  classical
  obtain ⟨P₀⟩ := PaperLib.SocialChoice.LinearPreference.exists_linearPreference A
  let p₀ : PaperLib.SocialChoice.Profile A N := fun _ ↦ P₀
  have hex : ∃ k : ℕ, k ≤ N ∧ ∀ x ≠ b, (F (switchProfile p₀ b k)).rel b x :=
    ⟨N, le_rfl, fun x hx ↦ hwp _ b x fun i ↦ by simp [switchProfile, i.isLt, hx]⟩
  set k₀ := Nat.find hex; have hk₀ := Nat.find_spec hex
  obtain ⟨x₀, hx₀⟩ := Fintype.exists_ne_of_one_lt_card hcard b
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h ↦ (F (switchProfile p₀ b 0)).asymm
    (hwp _ x₀ b fun _ ↦ by simp [switchProfile, hx₀]) (h ▸ hk₀.2 x₀ hx₀)
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk₀_pos)
  refine ⟨p₀, ⟨m, by omega⟩, (arrow_extremal_lemma F hwp hiia b _ fun i ↦ by
      dsimp only [switchProfile, IsExtremalAt]; split_ifs
      exacts [.inl fun x hx ↦ ((p₀ i).moveToTop_rel_iff b b x).mpr (.inl ⟨rfl, hx⟩),
        .inr fun x hx ↦ rel_moveToBottom_of_ne _ hx]).resolve_left fun htop ↦
      Nat.find_min hex (m := m) (by omega) ⟨by omega, htop⟩,
    fun x hx ↦ by rw [show m + 1 = k₀ from hm_eq.symm]; exact hk₀.2 x hx⟩

private lemma arrow_dictator_avoiding {A : Type*} [Fintype A] (hcard : 2 ≤ Fintype.card A)
    {N : ℕ} (F : SocialWelfareFunction A N) (hwp : IsWeakPareto F) (hiia : IsIIA F) (b : A) :
    ∃ i₀ : Fin N, ∀ (p : PaperLib.SocialChoice.Profile A N) (a c : A),
      a ≠ b → c ≠ b → ((F p).rel a c ↔ (p i₀).rel a c) := by
  classical
  obtain ⟨p₀, i₀, hq0_bot, hq1_top⟩ := arrow_pivotal_voter hcard F hwp hiia b
  suffices hdir : ∀ (q : PaperLib.SocialChoice.Profile A N) (x y : A),
      x ≠ b → y ≠ b → (q i₀).rel x y → (F q).rel x y from
    ⟨i₀, fun p a c hab hcb ↦ ⟨fun hFac ↦ Classical.byContradiction fun hn ↦ by
      rcases (p i₀).trichotomous a c with h | h | h
      exacts [hn h, (F p).irrefl a (h ▸ hFac), (F p).asymm hFac (hdir p c a hcb hab h)],
      hdir p a c hab hcb⟩⟩
  intro q x y hxb hyb hqxy; have hxy_ne : x ≠ y := (q i₀).ne_of_rel hqxy
  let q' : PaperLib.SocialChoice.Profile A N := fun i ↦
    if i.1 < i₀.1 then (q i).moveToTop b
    else if i = i₀ then movePairToTop (moveToBottom (q i) y) x b else moveToBottom (q i) b
  refine (hiia q q' x y fun i ↦ ?_).mpr ((F q').trans ((hiia _ q' x b fun i ↦ ?_).mp
    (hq0_bot x hxb)) ((hiia _ q' b y fun i ↦ ?_).mp (hq1_top y hyb)))
  · dsimp only [q']; split_ifs with hilt heq
    exacts [by simp [hxb, hyb], iff_of_true (heq ▸ hqxy) (movePairToTop_fst_rel _ x b hxy_ne.symm),
      by simp [hxb, hyb]]
  · dsimp only [switchProfile, q']; split_ifs with hilt heq
    · simp [PaperLib.SocialChoice.LinearPreference.moveToTop_rel_iff, hxb]
    exacts [iff_of_true (rel_moveToBottom_of_ne _ hxb) (movePairToTop_fst_rel _ x b hxb.symm),
      iff_of_true (rel_moveToBottom_of_ne _ hxb) (rel_moveToBottom_of_ne _ hxb)]
  · dsimp only [switchProfile, q']; by_cases hilt : i.1 < i₀.1
    · simp [hilt, Nat.lt_succ_of_lt hilt, hyb]
    · by_cases heq : i = i₀
      · subst heq; simpa only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl] using iff_of_true
          (((p₀ i).moveToTop_rel_iff b b y).mpr (.inl ⟨rfl, hyb⟩))
          (movePairToTop_snd_rel _ hxb.symm hxy_ne.symm hyb)
      · simp [hilt, heq, show ¬ (i.1 < i₀.1 + 1) from fun h ↦ heq (Fin.ext (by omega))]

private lemma arrow_dictates_pair_with_b {A : Type*} [Fintype A] (hcard : 3 ≤ Fintype.card A)
    {N : ℕ} (F : SocialWelfareFunction A N) (hwp : IsWeakPareto F) (hiia : IsIIA F)
    {b x : A} (hxb : x ≠ b) {i₀ : Fin N} (hi₀ : ∀ (p : PaperLib.SocialChoice.Profile A N) (u v : A),
      u ≠ b → v ≠ b → ((F p).rel u v ↔ (p i₀).rel u v))
    (p : PaperLib.SocialChoice.Profile A N) : (F p).rel x b ↔ (p i₀).rel x b := by
  classical
  have h2 : 1 < (Finset.univ.erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]; omega
  obtain ⟨c, hc, hcx⟩ := Finset.exists_mem_ne h2 x; have hcb := (Finset.mem_erase.mp hc).1
  obtain ⟨i₁, hi₁⟩ := arrow_dictator_avoiding (by omega) F hwp hiia c
  have hi_eq : i₁ = i₀ := Classical.byContradiction fun hne ↦ by
    obtain ⟨P₀⟩ := PaperLib.SocialChoice.LinearPreference.exists_linearPreference A
    let q : PaperLib.SocialChoice.Profile A N := fun i ↦ if i = i₀
      then movePairToTop (moveToBottom P₀ b) x c else movePairToTop (moveToBottom P₀ x) c b
    exact (F q).asymm ((hi₀ q x c hxb hcb).mpr (by
        simp only [q, ↓reduceIte]; exact movePairToTop_fst_rel _ x c hcx))
      ((F q).trans (hwp q c b fun _ ↦ by
          dsimp only [q]; split_ifs
          exacts [movePairToTop_snd_rel _ hcx hxb.symm hcb.symm,
            movePairToTop_fst_rel _ c b hcb.symm])
        ((hi₁ q b x hcb.symm hcx.symm).mpr (by
          simp only [q, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          exact movePairToTop_snd_rel _ hcb.symm hcx.symm hxb)))
  rw [← hi_eq]; exact hi₁ p x b hcx.symm hcb.symm

/-- **Arrow's Impossibility Theorem (Geanakoplos's Pivotal-Voter Proof)**: for any finite
alternative type `A` with `3 ≤ Fintype.card A` and any `N : ℕ`, every social welfare function
`F : SocialWelfareFunction A N` satisfying Weak Pareto and IIA is dictatorial. -/
theorem arrow_impossibility_dictator_geThree {A : Type*} [Fintype A]
    (hcard : 3 ≤ Fintype.card A) {N : ℕ} (F : SocialWelfareFunction A N)
    (hwp : IsWeakPareto F) (hiia : IsIIA F) : IsSWFDictatorial F := by
  classical
  obtain ⟨b, _, _⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card A)
  obtain ⟨i₀, hi₀⟩ := arrow_dictator_avoiding (by omega) F hwp hiia b
  refine isSWFDictatorial_iff_rel.mpr ⟨i₀, fun p x y ↦ ?_⟩
  by_cases hyb : y = b
  · subst hyb; by_cases hxy : x = y
    exacts [hxy ▸ by simp, arrow_dictates_pair_with_b hcard F hwp hiia hxy hi₀ p]
  · by_cases hxb : x = b
    · subst hxb; rw [pref_rel_iff_not (F p) hyb, pref_rel_iff_not (p i₀) hyb]
      exact (arrow_dictates_pair_with_b hcard F hwp hiia hyb hi₀ p).not
    · exact hi₀ p x y hxb hyb

end ArrowTheorem

/-! ### Section 2: The Gibbard–Satterthwaite Theorem via Reny/Sen Lifting -/

section GibbardSatterthwaite

private def liftSetProfile {A : Type*} {N : ℕ} (p : PaperLib.SocialChoice.Profile A N)
    (S : Set A) : PaperLib.SocialChoice.Profile A N :=
  fun i ↦ liftSetToTop (p i) S

private lemma mem_of_liftSetProfile {A : Type*} [Finite A] [Nonempty A] {N : ℕ}
    {f : PaperLib.SocialChoice.Profile A N → A} (hunan : PaperLib.SocialChoice.IsUnanimous f)
    (hmono : PaperLib.SocialChoice.IsMonotonic f) (p : PaperLib.SocialChoice.Profile A N)
    {S : Set A} (hne : S.Nonempty) : f (liftSetProfile p S) ∈ S :=
  Classical.byContradiction fun hnot ↦ by
  obtain ⟨a, haS⟩ := hne
  have hfq := hmono (liftSetProfile p S) (fun i ↦ (liftSetProfile p S i).moveToTop a) _ rfl
    fun i x hrel ↦ (liftSetProfile p S i).rel_moveToTop_of_rel a _ x hrel fun hxa ↦
      (liftSetProfile p S i).asymm (.inl ⟨haS, hnot⟩) (hxa ▸ hrel)
  rw [← hfq, hunan _ a fun i ↦ (liftSetProfile p S i).top_moveToTop a] at hnot; exact hnot haS

private lemma liftPair_mono {A : Type*} {N : ℕ} {f : PaperLib.SocialChoice.Profile A N → A}
    (hmono : PaperLib.SocialChoice.IsMonotonic f) (p : PaperLib.SocialChoice.Profile A N)
    {S : Set A} {u v w : A} (hu : u ∈ S) (hv : v ∈ S) (hw : w = u ∨ w = v)
    (hfS : f (liftSetProfile p S) = w) : f (liftSetProfile p {u, v}) = w :=
  hmono _ _ w hfS fun i _ ↦ rel_liftSetToTop_of_subset (p i)
    (fun _ h ↦ by rcases h with rfl | rfl <;> assumption) (by rcases hw with rfl | rfl <;> simp)

private noncomputable def renysSWF {A : Type*} [Finite A] [Nonempty A] {N : ℕ}
    (f : PaperLib.SocialChoice.Profile A N → A) (hunan : PaperLib.SocialChoice.IsUnanimous f)
    (hmono : PaperLib.SocialChoice.IsMonotonic f) : SocialWelfareFunction A N := fun p ↦
  { relSet := { ab | ab.1 ≠ ab.2 ∧ f (liftSetProfile p {ab.1, ab.2}) = ab.1 }
    isStrictTotalOrder' :=
      { irrefl := fun _ ha ↦ ha.1 rfl
        trans := fun a b c ⟨hab_ne, hab⟩ ⟨hbc_ne, hbc⟩ ↦ by
          have hac_ne : a ≠ c := fun h ↦ by
            subst h; rw [show liftSetProfile p {b, a} = liftSetProfile p {a, b} from
              funext fun i ↦ liftSetToTop_pair_comm (p i) b a, hab] at hbc; exact hab_ne hbc
          refine ⟨hac_ne, liftPair_mono hmono p (S := {a, b, c}) (by simp) (by simp) (.inl rfl) ?_⟩
          rcases mem_of_liftSetProfile hunan hmono p (S := {a, b, c}) ⟨a, by simp⟩ with h | h | h
          exacts [h,
            absurd (hab.symm.trans (liftPair_mono hmono p (by simp) (by simp) (.inr rfl) h)) hab_ne,
            absurd (hbc.symm.trans (liftPair_mono hmono p (by simp) (by simp) (.inr rfl) h)) hbc_ne]
        trichotomous := fun a b hnab hnba ↦ Classical.byContradiction fun hne ↦ by
          rcases mem_of_liftSetProfile hunan hmono p ⟨a, Set.mem_insert a _⟩ with ha | hb
          exacts [hnab ⟨hne, ha⟩, hnba ⟨Ne.symm hne, (funext fun i ↦ liftSetToTop_pair_comm (p i)
            a b : liftSetProfile p {a, b} = liftSetProfile p {b, a}) ▸ hb⟩] } }

private lemma renysSWF_isWeakPareto {A : Type*} [Finite A] [Nonempty A] {N : ℕ}
    (f : PaperLib.SocialChoice.Profile A N → A) (hunan : PaperLib.SocialChoice.IsUnanimous f)
    (hmono : PaperLib.SocialChoice.IsMonotonic f) (hN : 0 < N) :
    IsWeakPareto (renysSWF f hunan hmono) := fun p a b hall ↦
  ⟨(p ⟨0, hN⟩).ne_of_rel (hall ⟨0, hN⟩), hunan _ a fun i ↦
    PaperLib.SocialChoice.LinearPreference.eq_top_of_forall_rel _ fun x hx ↦ by
      rw [liftSetProfile, liftSetToTop_rel_iff]; by_cases hxb : x = b
      · subst hxb; exact .inr ⟨by simp, hall i⟩
      · exact .inl ⟨by simp, by simp [hx, hxb]⟩⟩

private lemma renysSWF_isIIA_dir {A : Type*} {N : ℕ} {f : PaperLib.SocialChoice.Profile A N → A}
    (hmono : PaperLib.SocialChoice.IsMonotonic f) {p p' : PaperLib.SocialChoice.Profile A N}
    {a b : A} (hab : ∀ i : Fin N, (p i).rel a b → (p' i).rel a b)
    (hfp : f (liftSetProfile p {a, b}) = a) : f (liftSetProfile p' {a, b}) = a := by
  refine hmono (liftSetProfile p {a, b}) (liftSetProfile p' {a, b}) a hfp fun i x hx ↦ ?_
  rw [liftSetProfile, liftSetToTop_rel_iff] at hx ⊢; by_cases hxb : x = b
  · subst hxb; exact hx.elim (fun h ↦ absurd (by simp) h.2) fun h ↦ .inr ⟨by simp, hab i h.2⟩
  · by_cases hxa : x = a
    exacts [absurd (hxa ▸ hx) ((liftSetProfile p {a, b} i).irrefl a),
      .inl ⟨by simp, by simp [hxa, hxb]⟩]

private lemma renysSWF_isIIA {A : Type*} [Finite A] [Nonempty A] {N : ℕ}
    (f : PaperLib.SocialChoice.Profile A N → A) (hunan : PaperLib.SocialChoice.IsUnanimous f)
    (hmono : PaperLib.SocialChoice.IsMonotonic f) : IsIIA (renysSWF f hunan hmono) :=
  fun _ _ _ _ hab ↦
  and_congr Iff.rfl
    ⟨renysSWF_isIIA_dir hmono fun i ↦ (hab i).mp, renysSWF_isIIA_dir hmono fun i ↦ (hab i).mpr⟩

/-- **Gibbard–Satterthwaite Theorem (unanimous form)**: for finite `A` with `3 ≤ Fintype.card A`,
every unanimous and strategy-proof social choice function is dictatorial. -/
theorem gibbardSatterthwaite_strategyproof_dictator {A : Type*} [Fintype A] [Nonempty A]
    (hcard : 3 ≤ Fintype.card A) {N : ℕ} {f : PaperLib.SocialChoice.Profile A N → A}
    (hunan : PaperLib.SocialChoice.IsUnanimous f)
    (hsp : PaperLib.SocialChoice.IsStrategyProof f) :
    PaperLib.SocialChoice.IsDictatorial f := by
  classical
  have hN : 0 < N := by
    by_contra hle; obtain rfl : N = 0 := by omega
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card A)
    exact hab ((hunan Fin.elim0 a fun i ↦ Fin.elim0 i).symm.trans
      (hunan Fin.elim0 b fun i ↦ Fin.elim0 i))
  have hmono : PaperLib.SocialChoice.IsMonotonic f := hsp.isMonotonic
  let F := renysSWF f hunan hmono
  obtain ⟨i, hi⟩ := arrow_impossibility_dictator_geThree hcard F
    (renysSWF_isWeakPareto f hunan hmono hN) (renysSWF_isIIA f hunan hmono)
  refine PaperLib.SocialChoice.isDictatorial_iff.mpr
    ⟨i, fun p ↦ Classical.byContradiction fun hne ↦ ?_⟩
  let a := (p i).top; let b := f p
  let r : PaperLib.SocialChoice.Profile A N := fun j ↦
    if j = i then p j else (p j).moveToTop b
  have hFr : (F r).rel a b := by rw [hi r]; simp only [r, ↓reduceIte]; exact (p i).top_rel_of_ne hne
  refine hne ((hmono p (liftSetProfile r {a, b}) b rfl fun j x hjx ↦ ?_).symm.trans hFr.2)
  have hxb : x ≠ b := ((p j).ne_of_rel hjx).symm; by_cases hji : j = i
  · subst hji; have hxa : x ≠ a := fun h ↦ by rw [h] at hjx; exact (p j).not_rel_top b hjx
    simp only [liftSetProfile, r, ↓reduceIte, liftSetToTop_rel_iff]
    exact .inl ⟨by simp, by simp [hxa, hxb]⟩
  · simp only [liftSetProfile, r, hji, ↓reduceIte, liftSetToTop_rel_iff]; by_cases hxa : x = a
    · rw [hxa]; exact .inr ⟨⟨fun _ ↦ by simp, fun _ ↦ by simp⟩,
        ((p j).moveToTop_rel_iff b b a).mpr (.inl ⟨rfl, Ne.symm hne⟩)⟩
    · exact .inl ⟨by simp, by simp [hxa, hxb]⟩

/-- **Gibbard–Satterthwaite Theorem (surjective form)**: for finite `A` with `3 ≤ Fintype.card A`,
every surjective and strategy-proof social choice function is dictatorial. -/
theorem gibbardSatterthwaite_of_surjective {A : Type*} [Fintype A] [Nonempty A]
    (hcard : 3 ≤ Fintype.card A) {N : ℕ} {f : PaperLib.SocialChoice.Profile A N → A}
    (hsurj : Function.Surjective f) (hsp : PaperLib.SocialChoice.IsStrategyProof f) :
    PaperLib.SocialChoice.IsDictatorial f :=
  gibbardSatterthwaite_strategyproof_dictator hcard
    (PaperLib.SocialChoice.isUnanimous_of_isMonotonic_of_surjective hsp.isMonotonic hsurj) hsp

private def restrictPref {A : Type*} (P : PaperLib.SocialChoice.LinearPreference A) (S : Set A) :
    PaperLib.SocialChoice.LinearPreference S where
  relSet := { xy | P.rel xy.1.1 xy.2.1 }
  isStrictTotalOrder' := {
    irrefl := fun x ↦ P.irrefl x.1
    trans := fun _ _ _ ↦ P.trans
    trichotomous := fun x y h1 h2 ↦
      (P.trichotomous x.1 y.1).elim (absurd · h1) (·.elim (Subtype.ext ·) (absurd · h2)) }

private def extendPref {A : Type*} (S : Set A) (Q : PaperLib.SocialChoice.LinearPreference S)
    (P₀ : PaperLib.SocialChoice.LinearPreference A) :
    PaperLib.SocialChoice.LinearPreference A where
  relSet := { xy | (xy.1 ∈ S ∧ xy.2 ∉ S) ∨
    (∃ hx : xy.1 ∈ S, ∃ hy : xy.2 ∈ S, Q.rel ⟨xy.1, hx⟩ ⟨xy.2, hy⟩) ∨
    (xy.1 ∉ S ∧ xy.2 ∉ S ∧ P₀.rel xy.1 xy.2) }
  isStrictTotalOrder' := {
    irrefl := fun _ hx ↦ hx.elim (fun h ↦ h.2 h.1)
      (·.elim (fun ⟨_, _, h⟩ ↦ Q.irrefl _ h) (fun ⟨_, _, h⟩ ↦ P₀.irrefl _ h))
    trans := fun _ _ _ hxy hyz ↦ by
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, hq⟩ | ⟨hx, hy, hp⟩ <;>
        rcases hyz with ⟨hy', hz⟩ | ⟨hy', hz, hq'⟩ | ⟨hy', hz, hp'⟩ <;> first
        | exact absurd hy' hy | exact absurd hy hy' | exact .inl ⟨hx, hz⟩
        | exact .inr (.inl ⟨hx, hz, Q.trans hq hq'⟩) | exact .inr (.inr ⟨hx, hz, P₀.trans hp hp'⟩)
    trichotomous := fun x y hxy hyx ↦ by
      rcases Classical.em (x ∈ S) with hx | hx <;> rcases Classical.em (y ∈ S) with hy | hy
      · exact (Q.trichotomous ⟨x, hx⟩ ⟨y, hy⟩).elim (fun h ↦ absurd (.inr (.inl ⟨hx, hy, h⟩)) hxy)
          (·.elim (congrArg Subtype.val) fun h ↦ absurd (.inr (.inl ⟨hy, hx, h⟩)) hyx)
      exacts [absurd (.inl ⟨hx, hy⟩) hxy, absurd (.inl ⟨hy, hx⟩) hyx,
        (P₀.trichotomous x y).elim (fun h ↦ absurd (.inr (.inr ⟨hx, hy, h⟩)) hxy)
          (·.elim id fun h ↦ absurd (.inr (.inr ⟨hy, hx, h⟩)) hyx)] }

private lemma extendPref_rel_mem {A : Type*} {S : Set A}
    (Q : PaperLib.SocialChoice.LinearPreference S) (P₀ : PaperLib.SocialChoice.LinearPreference A)
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    (extendPref S Q P₀).rel x y ↔ Q.rel ⟨x, hx⟩ ⟨y, hy⟩ :=
  ⟨(·.elim (fun h ↦ absurd hy h.2) (·.elim (·.2.2) (fun h ↦ absurd hx h.1))),
   fun h ↦ .inr (.inl ⟨hx, hy, h⟩)⟩

private lemma f_eq_of_agree_on_range {A : Type*} {N : ℕ}
    {f : PaperLib.SocialChoice.Profile A N → A} (hsp : PaperLib.SocialChoice.IsStrategyProof f)
    (p p' : PaperLib.SocialChoice.Profile A N)
    (hagree : ∀ (i : Fin N) (x y : Set.range f), (p i).rel x.1 y.1 ↔ (p' i).rel x.1 y.1) :
    f p = f p' := by
  let h : ℕ → PaperLib.SocialChoice.Profile A N := fun k i ↦ if i.1 < k then p' i else p i
  have hprefix : ∀ k ≤ N, f (h k) = f p := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ congrArg f (funext fun i ↦ by simp [h])
    | succ k ih =>
      intro hkN; have ihk := ih (Nat.le_of_succ_le hkN); let i₀ : Fin N := ⟨k, hkN⟩
      have hlt (i : Fin N) (hi : i ≠ i₀) : i.1 < k + 1 ↔ i.1 < k := by
        have : i.1 ≠ k := fun he ↦ hi (Fin.ext he); omega
      have hupd : h (k + 1) = Function.update (h k) i₀ (p' i₀) := funext fun i ↦ by
        rcases eq_or_ne i i₀ with rfl | hi <;> simp [h, i₀, Function.update_of_ne, *]
      have hback : h k = Function.update (h (k + 1)) i₀ (p i₀) := funext fun i ↦ by
        rcases eq_or_ne i i₀ with rfl | hi <;> simp [h, i₀, Function.update_of_ne, *]
      have h1 := hsp i₀ (h k) (p' i₀); have h2 := hsp i₀ (h (k + 1)) (p i₀)
      rw [show h k i₀ = p i₀ by simp [h, i₀], ← hupd] at h1
      rw [show h (k + 1) i₀ = p' i₀ by simp [h, i₀], ← hback] at h2
      exact h1.elim (fun hr1 ↦ h2.elim (fun hr2 ↦ absurd hr2 ((p' i₀).asymm
        ((hagree i₀ ⟨f (h k), h k, rfl⟩ ⟨f (h (k + 1)), h (k + 1), rfl⟩).mp hr1)))
        (·.trans ihk)) (·.symm.trans ihk)
  exact (hprefix N le_rfl).symm.trans ((funext fun i ↦ by simp [h, i.isLt] : h N = p') ▸ rfl)

/-- **Gibbard–Satterthwaite Theorem (range-size `≥ 3` form)**: for finite `A` and strategy-proof
`f : PaperLib.SocialChoice.Profile A N → A` whose range contains at least `3` elements, some voter
dictates `f` over `Set.range f`. -/
theorem gibbardSatterthwaite_of_range_geThree {A : Type*} [Finite A] {N : ℕ}
    {f : PaperLib.SocialChoice.Profile A N → A}
    (hcard : ∃ S : Finset A, 3 ≤ S.card ∧ (S : Set A) ⊆ Set.range f)
    (hsp : PaperLib.SocialChoice.IsStrategyProof f) :
    ∃ i : Fin N, ∀ (p : PaperLib.SocialChoice.Profile A N) (b : Set.range f),
      b.1 ≠ f p → (p i).rel (f p) b.1 := by
  classical
  let R := Set.range f; obtain ⟨S, hS3, hSsub⟩ := hcard
  have hFR : Fintype R := Fintype.ofFinite R
  have hcardR : 3 ≤ Fintype.card R := hS3.trans (Fintype.card_coe S ▸ Fintype.card_le_of_injective
    (fun x : S ↦ (⟨x.1, hSsub x.2⟩ : R)) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  have hne : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨P₀⟩ := PaperLib.SocialChoice.LinearPreference.exists_linearPreference A
  let fR : PaperLib.SocialChoice.Profile R N → R :=
    fun q ↦ ⟨f (fun i ↦ extendPref R (q i) P₀), ⟨_, rfl⟩⟩
  have hsurjR : Function.Surjective fR := fun ⟨_, p, hp⟩ ↦ ⟨fun i ↦ restrictPref (p i) R,
    Subtype.ext ((f_eq_of_agree_on_range hsp _ p
      fun _ x y' ↦ extendPref_rel_mem _ P₀ x.2 y'.2).trans hp)⟩
  have hspR : PaperLib.SocialChoice.IsStrategyProof fR := fun i q q' ↦ by
    have h := hsp i (fun j ↦ extendPref R (q j) P₀) (extendPref R q' P₀)
    rw [show Function.update (fun j ↦ extendPref R (q j) P₀) i (extendPref R q' P₀) =
        fun j ↦ extendPref R (Function.update q i q' j) P₀ from funext fun j ↦ by
      by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]] at h
    exact h.imp (extendPref_rel_mem (q i) P₀ (fR q).2 _).mp Subtype.ext
  obtain ⟨i, hi⟩ := gibbardSatterthwaite_of_surjective hcardR hsurjR hspR
  refine ⟨i, fun p b hne_b ↦ ?_⟩
  let q : PaperLib.SocialChoice.Profile R N := fun j ↦ restrictPref (p j) R
  have heq : (fR q).1 = f p :=
    f_eq_of_agree_on_range hsp _ p fun j x y ↦ extendPref_rel_mem (q j) P₀ x.2 y.2
  have hrel : (q i).rel (q i).top b :=
    (q i).top_rel_of_ne fun hb ↦ hne_b (by rw [hb, ← congrArg Subtype.val (hi q), heq])
  rw [← hi q] at hrel; change (p i).rel (fR q).1 b.1 at hrel; rwa [heq] at hrel

end GibbardSatterthwaite

/-! ### Section 3: VCG Clarke Pivot Mechanisms and Welfare-Submodular Monotonicity -/

section VCGClarkePivot

/-- **VCG Clarke Pivot Mechanism Theorem**: for finite `ι`, finite nonempty `α`, and any
welfare-maximizing rule `f`, pairing `f` with `MechanismDesign.clarkePayment f` yields DSIC,
welfare maximization, nonnegative payments, and ex-post IR for nonnegative valuations. -/
theorem vcgClarkePivot_dominantStrategy_indivRational {ι α : Type*}
    [Fintype ι] [Fintype α] [Nonempty α]
    {f : (ι → α → ℝ) → α} (hf : MechanismDesign.MaximizesWelfare f) :
    MechanismDesign.IsDSIC f (MechanismDesign.clarkePayment f) ∧
      MechanismDesign.MaximizesWelfare f ∧
      (∀ (b : ι → α → ℝ) (i : ι), 0 ≤ MechanismDesign.clarkePayment f b i) ∧
      (∀ v : ι → α → ℝ, (∀ j a, 0 ≤ v j a) → ∀ i : ι,
        0 ≤ MechanismDesign.quasilinearUtility f (MechanismDesign.clarkePayment f) (v i) v i) :=
  ⟨MechanismDesign.isDSIC_clarkePayment hf, hf, MechanismDesign.clarkePayment_nonneg f,
   fun v hv i ↦ (MechanismDesign.isExPostIROn_iff_forall_profile.mp
     (MechanismDesign.isExPostIROn_clarkePayment (hf.maximizesWelfareOn
       (fun _ ↦ {u : α → ℝ | ∀ a, 0 ≤ u a})) fun _ _ hu _ ↦ hu _)) v (fun j ↦ hv j) i⟩

/-- Ex-post individual rationality of `(f, clarkePayment f)` on nonnegative valuations. -/
theorem vcgClarkePivot_isExPostIROn_nonneg {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    {f : (ι → α → ℝ) → α} (hf : MechanismDesign.MaximizesWelfare f) :
    MechanismDesign.IsExPostIROn f (MechanismDesign.clarkePayment f)
      (fun _ ↦ {u : α → ℝ | ∀ a, 0 ≤ u a}) :=
  MechanismDesign.isExPostIROn_clarkePayment (hf.maximizesWelfareOn _) fun _ _ hu _ ↦ hu _

/-- Maximum utilitarian social welfare attainable by coalition `S : Finset ι`. -/
noncomputable def coalitionWelfare {ι α : Type*} [Fintype α] [Nonempty α]
    (v : ι → α → ℝ) (S : Finset ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ i ∈ S, v i a)

/-- Definitional formula for `coalitionWelfare`. -/
theorem coalitionWelfare_def {ι α : Type*} [Fintype α] [Nonempty α] (v : ι → α → ℝ) (S : Finset ι) :
    coalitionWelfare v S = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∑ i ∈ S, v i a) := by rfl

/-- Coalitional welfare of the empty coalition vanishes identically. -/
@[simp, grind =] theorem coalitionWelfare_empty {ι α : Type*} [Fintype α] [Nonempty α]
    (v : ι → α → ℝ) : coalitionWelfare v ∅ = 0 := by simp [coalitionWelfare_def]

/-- Every outcome `a : α` has coalitional welfare at most `coalitionWelfare v S`. -/
theorem sum_le_coalitionWelfare {ι α : Type*} [Fintype α] [Nonempty α]
    (v : ι → α → ℝ) (S : Finset ι) (a : α) : ∑ i ∈ S, v i a ≤ coalitionWelfare v S :=
  Finset.le_sup' (fun x ↦ ∑ i ∈ S, v i x) (Finset.mem_univ a)

/-- Over `Finset.univ`, `coalitionWelfare v Finset.univ` equals `∑ i, v i (f v)`. -/
theorem coalitionWelfare_univ_eq {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    {f : (ι → α → ℝ) → α} (hf : MechanismDesign.MaximizesWelfare f) (v : ι → α → ℝ) :
    coalitionWelfare v Finset.univ = ∑ i : ι, v i (f v) :=
  le_antisymm (Finset.sup'_le _ _ fun a _ ↦ (MechanismDesign.maximizesWelfare_iff.mp hf) v a)
    (sum_le_coalitionWelfare v Finset.univ _)

/-- The Clarke marginal surplus of agent `i` in coalition `S`. -/
noncomputable def clarkeSurplus {ι α : Type*} [DecidableEq ι] [Fintype α] [Nonempty α]
    (v : ι → α → ℝ) (S : Finset ι) (i : ι) : ℝ :=
  coalitionWelfare v S - coalitionWelfare v (S.erase i)

/-- Definitional formula for `clarkeSurplus`. -/
theorem clarkeSurplus_def {ι α : Type*} [DecidableEq ι] [Fintype α] [Nonempty α]
    (v : ι → α → ℝ) (S : Finset ι) (i : ι) :
    clarkeSurplus v S i = coalitionWelfare v S - coalitionWelfare v (S.erase i) := by rfl

/-- If `i ∉ S`, then `clarkeSurplus v S i = 0`. -/
@[simp] theorem clarkeSurplus_of_notMem {ι α : Type*} [DecidableEq ι] [Fintype α] [Nonempty α]
    (v : ι → α → ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S) : clarkeSurplus v S i = 0 := by
  rw [clarkeSurplus_def, Finset.erase_eq_of_notMem hi, sub_self]

/-- Whenever agent `i` has nonnegative valuations, `clarkeSurplus v S i` is nonnegative. -/
theorem clarkeSurplus_nonneg {ι α : Type*} [DecidableEq ι] [Fintype α] [Nonempty α]
    (v : ι → α → ℝ) (S : Finset ι) {i : ι} (hv : ∀ a, 0 ≤ v i a) : 0 ≤ clarkeSurplus v S i := by
  rw [clarkeSurplus_def, sub_nonneg, coalitionWelfare_def]
  refine Finset.sup'_le _ _ fun a _ ↦ le_trans ?_ (sum_le_coalitionWelfare v S a)
  by_cases hi : i ∈ S
  exacts [by rw [← Finset.add_sum_erase S (fun j ↦ v j a) hi]; linarith [hv a],
    by rw [Finset.erase_eq_of_notMem hi]]

/-- Total Clarke pivot revenue extracted from coalition `S`. -/
noncomputable def coalitionClarkeRevenue {ι α : Type*} [DecidableEq ι] [Fintype α] [Nonempty α]
    (v : ι → α → ℝ) (S : Finset ι) : ℝ := coalitionWelfare v S - ∑ i ∈ S, clarkeSurplus v S i

/-- Definitional formula for `coalitionClarkeRevenue`. -/
theorem coalitionClarkeRevenue_def {ι α : Type*} [DecidableEq ι] [Fintype α] [Nonempty α]
    (v : ι → α → ℝ) (S : Finset ι) :
    coalitionClarkeRevenue v S = coalitionWelfare v S - ∑ i ∈ S, clarkeSurplus v S i := by rfl

/-- Coalitional Clarke revenue of the empty coalition is zero. -/
@[simp] theorem coalitionClarkeRevenue_empty {ι α : Type*} [DecidableEq ι] [Fintype α] [Nonempty α]
    (v : ι → α → ℝ) : coalitionClarkeRevenue v ∅ = 0 := by simp [coalitionClarkeRevenue_def]

/-- For any welfare-maximizing `aS`, `coalitionClarkeRevenue v S` equals total Clarke payments. -/
theorem coalitionClarkeRevenue_eq_sum_payments {ι α : Type*} [DecidableEq ι] [Fintype α]
    [Nonempty α] (v : ι → α → ℝ) (S : Finset ι) {aS : α}
    (haS : ∑ i ∈ S, v i aS = coalitionWelfare v S) : coalitionClarkeRevenue v S =
      ∑ i ∈ S, (coalitionWelfare v (S.erase i) - ∑ j ∈ S.erase i, v j aS) := by
  have ht i (hi : i ∈ S) : coalitionWelfare v (S.erase i) - ∑ j ∈ S.erase i, v j aS =
      v i aS - clarkeSurplus v S i := by
    have := Finset.add_sum_erase S (fun j ↦ v j aS) hi; rw [clarkeSurplus_def]; linarith
  rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, haS, coalitionClarkeRevenue_def]

/-- On `Finset.univ`, `coalitionClarkeRevenue v Finset.univ` equals total Clarke payments. -/
theorem coalitionClarkeRevenue_univ_eq_sum_clarkePayment {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] {f : (ι → α → ℝ) → α} (hf : MechanismDesign.MaximizesWelfare f)
    (v : ι → α → ℝ) :
    coalitionClarkeRevenue v Finset.univ = ∑ i : ι, MechanismDesign.clarkePayment f v i := by
  rw [coalitionClarkeRevenue_eq_sum_payments v Finset.univ (coalitionWelfare_univ_eq hf v).symm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [MechanismDesign.clarkePayment_apply, coalitionWelfare_def]

/-- **Welfare-Submodular Monotonicity Theorem for VCG Clarke Pivot Mechanisms**: under submodular
coalitional welfare, Clarke marginal surplus is antitone in the coalition, total Clarke surplus is
bounded above by `coalitionWelfare v S`, and coalitional Clarke revenue is monotone. -/
theorem vcgClarke_welfareSubmodular_monotonicity {ι α : Type*} [DecidableEq ι] [Fintype α]
    [Nonempty α] (v : ι → α → ℝ) (hsub : TauCeti.IsSubmodular (coalitionWelfare v)) :
    (∀ ⦃S T : Finset ι⦄, S ⊆ T → ∀ i ∈ S, clarkeSurplus v T i ≤ clarkeSurplus v S i) ∧
      (∀ S : Finset ι, ∑ i ∈ S, clarkeSurplus v S i ≤ coalitionWelfare v S) ∧
      (∀ ⦃S T : Finset ι⦄, S ⊆ T → coalitionClarkeRevenue v S ≤ coalitionClarkeRevenue v T) := by
  have hanti : ∀ ⦃S T : Finset ι⦄, S ⊆ T → ∀ i ∈ S, clarkeSurplus v T i ≤ clarkeSurplus v S i :=
    fun S T hST i hi ↦ by
      rw [clarkeSurplus_def, clarkeSurplus_def, ← Finset.insert_erase hi,
        ← Finset.insert_erase (hST hi)]
      simpa only [marginalReturn_def, Finset.erase_insert (Finset.notMem_erase i S),
        Finset.erase_insert (Finset.notMem_erase i T)] using
        hsub.marginalReturn_le_of_subset (Finset.erase_subset_erase i hST) (Finset.notMem_erase i T)
  have hdiff S D (hd : Disjoint S D) :
      coalitionClarkeRevenue v S ≤ coalitionClarkeRevenue v (S ∪ D) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert e D' heD ih =>
      obtain ⟨heS, hd'⟩ := Finset.disjoint_insert_right.mp hd; rw [Finset.union_insert]
      have he : e ∉ S ∪ D' := Finset.notMem_union.mpr ⟨heS, heD⟩
      refine (ih hd').trans ?_
      rw [coalitionClarkeRevenue_def, coalitionClarkeRevenue_def, Finset.sum_insert he,
        show clarkeSurplus v (insert e (S ∪ D')) e = coalitionWelfare v (insert e (S ∪ D')) -
          coalitionWelfare v (S ∪ D') from by rw [clarkeSurplus_def, Finset.erase_insert he]]
      linarith [Finset.sum_le_sum fun i hi ↦ hanti (Finset.subset_insert e (S ∪ D')) i hi]
  refine ⟨hanti, fun S ↦ ?_, fun S T hST ↦ by
    simpa only [Finset.union_sdiff_of_subset hST] using hdiff S (T \ S) Finset.disjoint_sdiff⟩
  have h0 := hdiff ∅ S (Finset.disjoint_empty_left S)
  rw [coalitionClarkeRevenue_empty, Finset.empty_union, coalitionClarkeRevenue_def] at h0; linarith

/-- Under submodular coalitional welfare, grand-coalition Clarke payments dominate every
subcoalition's Clarke revenue and are nonnegative. -/
theorem vcgClarke_sum_clarkePayment_ge_coalition {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] {f : (ι → α → ℝ) → α} (hf : MechanismDesign.MaximizesWelfare f)
    {v : ι → α → ℝ} (hsub : TauCeti.IsSubmodular (coalitionWelfare v)) (S : Finset ι) :
    0 ≤ coalitionClarkeRevenue v S ∧
      coalitionClarkeRevenue v S ≤ ∑ i : ι, MechanismDesign.clarkePayment f v i :=
  have hmono := vcgClarke_welfareSubmodular_monotonicity v hsub
  ⟨by rw [coalitionClarkeRevenue_def, sub_nonneg]; exact hmono.2.1 S,
   by rw [← coalitionClarkeRevenue_univ_eq_sum_clarkePayment hf v]
      exact hmono.2.2 (Finset.subset_univ S)⟩

end VCGClarkePivot

/-! ### Section 4: Gale–Shapley Deferred Acceptance, Conway's Distributive Lattice,
    Proposer Strategyproofness, and the Rural Hospitals Theorem -/

section GaleShapleyLatticeAndStrategyproofness
open PaperLib MatchingMarket

/-- The subtype of stable one-to-one marriage matchings in a quota market `mkt`. -/
@[expose] def StableMarriage {M W : Type*} (mkt : QuotaMarket M W) : Type _ :=
  {μ : MarriageMatching M W // μ.IsStable mkt}

private lemma marriageMatching_ext_of_partnerM_eq {M W : Type*}
    {μ ν : MarriageMatching M W} (h : ∀ m : M, μ.partnerM m = ν.partnerM m) :
    μ = ν := by
  refine MarriageMatching.ext_apply fun x ↦ ?_; rcases x with m | w
  · cases hm : μ.partnerM m
    exacts [by rw [(μ.partnerM_eq_none m).mp hm, (ν.partnerM_eq_none m).mp (h m ▸ hm)],
      by rw [(μ.partnerM_eq_some m _).mp hm, (ν.partnerM_eq_some m _).mp (h m ▸ hm)]]
  · cases hw : μ.partnerW w
    · rw [(μ.partnerW_eq_none w).mp hw]; rcases ν.map_inr w with ⟨m, hm⟩ | hs
      exacts [absurd ((μ.partnerM_eq_some_iff_partnerW_eq_some m w).mp ((h m).trans
          ((ν.partnerM_eq_some_iff_partnerW_eq_some m w).mpr ((ν.partnerW_eq_some w m).mpr hm))))
          (by simp [hw]), hs.symm]
    · rw [(μ.partnerW_eq_some w _).mp hw, (ν.partnerW_eq_some w _).mp
        ((ν.partnerM_eq_some_iff_partnerW_eq_some _ w).mp
          ((h _).symm.trans ((μ.partnerM_eq_some_iff_partnerW_eq_some _ w).mpr hw)))]

/-- Proposer-preference preorder on `StableMarriage mkt`. -/
scoped instance instPreorderStableMarriage {M W : Type*} {mkt : QuotaMarket M W} :
    Preorder (StableMarriage mkt) where
  le μ ν := ∀ m : M, (mkt.prefM m).le (μ.1.partnerM m) (ν.1.partnerM m)
  le_refl μ m := (mkt.prefM m).refl _
  le_trans _ _ _ h1 h2 m := (mkt.prefM m).trans (h1 m) (h2 m)

/-- Characterization of the proposer-preference order `≤` on `StableMarriage mkt`. -/
@[simp, grind =] theorem stableMarriage_le_iff {M W : Type*}
    {mkt : QuotaMarket M W} (μ ν : StableMarriage mkt) :
    μ ≤ ν ↔ ∀ m : M, (mkt.prefM m).le (μ.1.partnerM m) (ν.1.partnerM m) := Iff.rfl

/-- Under strict preferences, `≤` on `StableMarriage mkt` is a genuine `PartialOrder`. -/
@[instance_reducible] def stableMarriagePartialOrder {M W : Type*}
    {mkt : QuotaMarket M W} (hstrict : mkt.IsStrict) :
    PartialOrder (StableMarriage mkt) where
  toPreorder := instPreorderStableMarriage
  le_antisymm _ _ h12 h21 :=
    Subtype.ext (marriageMatching_ext_of_partnerM_eq fun m ↦ (hstrict.1 m) (h12 m) (h21 m))

/-- The Gale–Shapley proposer-optimal matching viewed in `StableMarriage mkt`. -/
noncomputable def galeShapleyStable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M]
    [DecidableEq W] (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage) : StableMarriage mkt :=
  ⟨galeShapleyMarriageMatching mkt hmkt, galeShapleyMarriageMatching_isStable mkt hmkt⟩

/-- Underlying `MarriageMatching` of `galeShapleyStable mkt hmkt`. -/
@[simp] theorem galeShapleyStable_coe {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M]
    [DecidableEq W] (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage) :
    (galeShapleyStable mkt hmkt).1 = galeShapleyMarriageMatching mkt hmkt := by rfl

private noncomputable def optJoin {α β : Type*} (p : α → Preference β)
    (u v : α → Option β) (a : α) : Option β :=
  @ite _ ((p a).le (u a) (v a)) (Classical.propDecidable _) (v a) (u a)

private noncomputable def optMeet {α β : Type*} (p : α → Preference β)
    (u v : α → Option β) (a : α) : Option β :=
  @ite _ ((p a).le (u a) (v a)) (Classical.propDecidable _) (u a) (v a)

private lemma pref_lt_of_not_le {α : Type*} {p : Preference α} (hp : p.IsStrict)
    {a b : Option α} (h : ¬ p.le b a) : p.lt a b :=
  hp.lt_iff_le_and_ne.mpr ⟨(p.total a b).resolve_right h, fun heq ↦ h (heq ▸ p.refl _)⟩

private lemma pref_le_of_not_lt {α : Type*} {p : Preference α} (hp : p.IsStrict)
    {a b : Option α} (h : ¬ p.lt b a) : p.le a b :=
  (eq_or_ne b a).elim (· ▸ p.refl _) fun hne ↦
    (p.total a b).resolve_right fun hba ↦ h (hp.lt_iff_le_and_ne.mpr ⟨hba, hne⟩)

private lemma optJoin_symm_iff {α β : Type*} [Finite α] [Finite β]
    {pA : α → Preference β} {pB : β → Preference α}
    (hpA : ∀ a, (pA a).IsStrict) (hpB : ∀ b, (pB b).IsStrict)
    {uA vA : α → Option β} {uB vB : β → Option α}
    (hA : ∀ a, (uA a).isSome = (vA a).isSome) (hB : ∀ b, (uB b).isSome = (vB b).isSome)
    (hu : ∀ a b, uA a = some b ↔ uB b = some a) (hv : ∀ a b, vA a = some b ↔ vB b = some a)
    (hbu : ∀ a b, ¬ ((pA a).lt (uA a) (some b) ∧ (pB b).lt (uB b) (some a)))
    (hbv : ∀ a b, ¬ ((pA a).lt (vA a) (some b) ∧ (pB b).lt (vB b) (some a))) :
    ∀ a b, optJoin pA uA vA a = some b ↔ optMeet pB uB vB b = some a := by
  classical
  have : Fintype α := Fintype.ofFinite α; have : Fintype β := Fintype.ofFinite β
  have himp (a : α) (b : β) (h : optJoin pA uA vA a = some b) : optMeet pB uB vB b = some a := by
    dsimp only [optJoin, optMeet] at h ⊢; split_ifs at h with hle <;> split_ifs with hleb
    · exact Classical.byContradiction fun hn ↦
        hbu a b ⟨(hpA a).lt_iff_le_and_ne.mpr ⟨h ▸ hle, fun hm ↦ hn ((hu a b).mp hm)⟩,
          (hpB b).lt_iff_le_and_ne.mpr ⟨((hv a b).mp h) ▸ hleb, hn⟩⟩
    exacts [(hv a b).mp h, (hu a b).mp h, False.elim (hbv a b ⟨pref_lt_of_not_le (hpA a)
      (h ▸ hle), pref_lt_of_not_le (hpB b) (((hu a b).mp h) ▸ hleb)⟩)]
  have hcA (k : α → Option β) : (Finset.univ.filter fun p : α × β ↦ k p.1 = some p.2).card =
      ∑ a : α, if (k a).isSome then 1 else 0 := (Finset.card_filter _ _).trans
    ((Fintype.sum_prod_type _).trans
      (Finset.sum_congr rfl fun a _ ↦ by cases hk : k a <;> simp [hk]))
  have hcB (k : β → Option α) : (Finset.univ.filter fun p : α × β ↦ k p.2 = some p.1).card =
      ∑ b : β, if (k b).isSome then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun b _ ↦ by cases hk : k b <;> simp [hk]
  have jA a : (optJoin pA uA vA a).isSome = (uA a).isSome := by
    dsimp [optJoin]; split_ifs <;> [exact (hA a).symm; rfl]
  have jB b : (optMeet pB uB vB b).isSome = (uB b).isSome := by
    dsimp [optMeet]; split_ifs <;> [rfl; exact (hB b).symm]
  have hcard : (Finset.univ.filter fun p : α × β ↦ optJoin pA uA vA p.1 = some p.2).card =
      (Finset.univ.filter fun p : α × β ↦ optMeet pB uB vB p.2 = some p.1).card := by
    rw [hcA, hcB]; simp_rw [jA, jB]; rw [← hcA uA, ← hcB uB]
    exact congrArg Finset.card (Finset.filter_congr (s := Finset.univ) fun p _ ↦ hu p.1 p.2)
  exact fun a b ↦ by simpa using Finset.ext_iff.mp (Finset.eq_of_subset_of_card_le (fun ⟨_, _⟩ h ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp _ _ (Finset.mem_filter.mp h).2⟩) hcard.ge) (a, b)

private lemma join_and_meet_symm_iff {M W : Type*} [Finite M] [Finite W]
    {mkt : QuotaMarket M W} (hstrict : mkt.IsStrict)
    {μ ν : MarriageMatching M W} (hμ : μ.IsStable mkt) (hν : ν.IsStable mkt) :
    (∀ m w, optJoin mkt.prefM μ.partnerM ν.partnerM m = some w ↔
        optMeet mkt.prefW μ.partnerW ν.partnerW w = some m) ∧
      (∀ m w, optMeet mkt.prefM μ.partnerM ν.partnerM m = some w ↔
        optJoin mkt.prefW μ.partnerW ν.partnerW w = some m) := by
  classical
  have : Fintype M := Fintype.ofFinite M; have : Fintype W := Fintype.ofFinite W
  let mkt1 : QuotaMarket M W := ⟨mkt.prefM, mkt.prefW, fun _ ↦ 1, fun _ ↦ 1⟩
  have hm1 : mkt1.IsMarriage := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hs1 := (QuotaMarket.isStrict_def mkt1).mpr ((QuotaMarket.isStrict_def mkt).mp hstrict)
  have isSt {χ : MarriageMatching M W} (h : χ.IsStable mkt) : χ.IsStable mkt1 :=
    (MarriageMatching.isStable_def mkt1 χ).mpr ((MarriageMatching.isStable_def mkt χ).mp h)
  have hM (m) : (μ.partnerM m).isSome = (ν.partnerM m).isSome := by
    have := (galeShapleyMarriageMatching_partnerM_ne_none_iff hm1 hs1 (isSt hμ) m).trans
      (galeShapleyMarriageMatching_partnerM_ne_none_iff hm1 hs1 (isSt hν) m).symm
    cases hm : μ.partnerM m <;> cases hn : ν.partnerM m <;> simp_all
  have hW (w) : (μ.partnerW w).isSome = (ν.partnerW w).isSome := by
    have := (galeShapleyMarriageMatching_partnerW_ne_none_iff hm1 hs1 (isSt hμ) w).trans
      (galeShapleyMarriageMatching_partnerW_ne_none_iff hm1 hs1 (isSt hν) w).symm
    cases hw : μ.partnerW w <;> cases hn : ν.partnerW w <;> simp_all
  exact ⟨optJoin_symm_iff hstrict.1 hstrict.2 hM hW μ.partnerM_eq_some_iff_partnerW_eq_some
      ν.partnerM_eq_some_iff_partnerW_eq_some hμ.2.2 hν.2.2,
    fun m w ↦ (optJoin_symm_iff hstrict.2 hstrict.1 hW hM
      (fun w m ↦ (μ.partnerM_eq_some_iff_partnerW_eq_some m w).symm)
      (fun w m ↦ (ν.partnerM_eq_some_iff_partnerW_eq_some m w).symm)
      (fun w m ⟨hw, hm⟩ ↦ hμ.2.2 m w ⟨hm, hw⟩) (fun w m ⟨hw, hm⟩ ↦ hν.2.2 m w ⟨hm, hw⟩)
      w m).symm⟩

private noncomputable def mkMarriageOfPartners {M W : Type*} (f : M → Option W)
    (g : W → Option M) (hsymm : ∀ m w, f m = some w ↔ g w = some m) :
    MatchingMarket.MarriageMatching M W where
  toFun | Sum.inl m => (f m).elim (Sum.inl m) Sum.inr | Sum.inr w => (g w).elim (Sum.inr w) Sum.inl
  map_inl m := by cases hf : f m <;> simp [hf]
  map_inr w := by cases hg : g w <;> simp [hg]
  symm m w := (by cases f m <;> simp [eq_comm] :
      (f m).elim (Sum.inl m) Sum.inr = Sum.inr w ↔ f m = some w).trans ((hsymm m w).trans
    (by cases g w <;> simp [eq_comm] :
      (g w).elim (Sum.inr w) Sum.inl = Sum.inl m ↔ g w = some m).symm)

private lemma mkMarriageOfPartners_partnerM {M W : Type*} (f : M → Option W) (g : W → Option M)
    (hsymm : ∀ m w, f m = some w ↔ g w = some m) (m : M) :
    (mkMarriageOfPartners f g hsymm).partnerM m = f m := by
  let μ := mkMarriageOfPartners f g hsymm
  have hc : μ (Sum.inl m) = (f m).elim (Sum.inl m) Sum.inr := by rw [← μ.toFun_eq_coe]; rfl
  cases hf : f m <;> [exact (μ.partnerM_eq_none m).mpr (by rw [hc, hf]; rfl);
    exact (μ.partnerM_eq_some m _).mpr (by rw [hc, hf]; rfl)]

private lemma mkMarriageOfPartners_partnerW {M W : Type*} (f : M → Option W) (g : W → Option M)
    (hsymm : ∀ m w, f m = some w ↔ g w = some m) (w : W) :
    (mkMarriageOfPartners f g hsymm).partnerW w = g w := by
  let μ := mkMarriageOfPartners f g hsymm
  have hc : μ (Sum.inr w) = (g w).elim (Sum.inr w) Sum.inl := by rw [← μ.toFun_eq_coe]; rfl
  cases hg : g w <;> [exact (μ.partnerW_eq_none w).mpr (by rw [hc, hg]; rfl);
    exact (μ.partnerW_eq_some w _).mpr (by rw [hc, hg]; rfl)]

private lemma optJoin_stable_conds {α β : Type*} {pA : α → MatchingMarket.Preference β}
    {pB : β → MatchingMarket.Preference α} {uA vA : α → Option β} {uB vB : β → Option α}
    (hAu : ∀ a, ¬ (pA a).lt (uA a) none) (hAv : ∀ a, ¬ (pA a).lt (vA a) none)
    (hBu : ∀ b, ¬ (pB b).lt (uB b) none) (hBv : ∀ b, ¬ (pB b).lt (vB b) none)
    (hbu : ∀ a b, ¬ ((pA a).lt (uA a) (some b) ∧ (pB b).lt (uB b) (some a)))
    (hbv : ∀ a b, ¬ ((pA a).lt (vA a) (some b) ∧ (pB b).lt (vB b) (some a))) :
    (∀ a, ¬ (pA a).lt (optJoin pA uA vA a) none) ∧ (∀ b, ¬ (pB b).lt (optMeet pB uB vB b) none) ∧
    (∀ a b, ¬ ((pA a).lt (optJoin pA uA vA a) (some b) ∧
      (pB b).lt (optMeet pB uB vB b) (some a))) := by
  classical
  dsimp only [optJoin, optMeet]
  refine ⟨fun a h ↦ by split_ifs at h <;> [exact hAv a h; exact hAu a h],
    fun b h ↦ by split_ifs at h <;> [exact hBu b h; exact hBv b h], fun a b ⟨hA, hB⟩ ↦ ?_⟩
  split_ifs at hB <;> split_ifs at hA with hle <;> first
    | exact hbu a b ⟨hA, hB⟩ | exact hbv a b ⟨hA, hB⟩
    | exact hbu a b ⟨(pA a).lt_of_le_of_lt hle hA, hB⟩
    | exact hbv a b ⟨(pA a).lt_of_le_of_lt (((pA a).total _ _).resolve_right hle) hA, hB⟩

/-- Conway's proposer-join `μ ∨ ν` of two stable matchings in a strict finite marriage market. -/
noncomputable def stableMarriageJoin {M W : Type*} [Finite M] [Finite W]
    {mkt : MatchingMarket.QuotaMarket M W} (hstrict : mkt.IsStrict)
    (μ ν : StableMarriage mkt) : StableMarriage mkt :=
  ⟨mkMarriageOfPartners (optJoin mkt.prefM μ.1.partnerM ν.1.partnerM)
    (optMeet mkt.prefW μ.1.partnerW ν.1.partnerW) (join_and_meet_symm_iff hstrict μ.2 ν.2).1, by
    rw [MatchingMarket.MarriageMatching.isStable_def]
    simp only [mkMarriageOfPartners_partnerM, mkMarriageOfPartners_partnerW]
    exact optJoin_stable_conds μ.2.1 ν.2.1 μ.2.2.1 ν.2.2.1 μ.2.2.2 ν.2.2.2⟩

/-- Conway's proposer-meet `μ ∧ ν` of two stable matchings in a strict finite marriage market. -/
noncomputable def stableMarriageMeet {M W : Type*} [Finite M] [Finite W]
    {mkt : MatchingMarket.QuotaMarket M W} (hstrict : mkt.IsStrict)
    (μ ν : StableMarriage mkt) : StableMarriage mkt :=
  ⟨mkMarriageOfPartners (optMeet mkt.prefM μ.1.partnerM ν.1.partnerM)
    (optJoin mkt.prefW μ.1.partnerW ν.1.partnerW) (join_and_meet_symm_iff hstrict μ.2 ν.2).2, by
    rw [MatchingMarket.MarriageMatching.isStable_def]
    simp only [mkMarriageOfPartners_partnerM, mkMarriageOfPartners_partnerW]
    have hc := optJoin_stable_conds μ.2.2.1 ν.2.2.1 μ.2.1 ν.2.1
      (fun w m ⟨hw, hm⟩ ↦ μ.2.2.2 m w ⟨hm, hw⟩) (fun w m ⟨hw, hm⟩ ↦ ν.2.2.2 m w ⟨hm, hw⟩)
    exact ⟨hc.2.1, hc.1, fun m w h ↦ hc.2.2 w m h.symm⟩⟩

/-- Partner evaluation of `stableMarriageJoin` for proposers. -/
@[simp] theorem stableMarriageJoin_partnerM {M W : Type*} [Finite M] [Finite W]
    {mkt : MatchingMarket.QuotaMarket M W} (hstrict : mkt.IsStrict) (μ ν : StableMarriage mkt)
    (m : M) : (stableMarriageJoin hstrict μ ν).1.partnerM m =
      @ite _ ((mkt.prefM m).le (μ.1.partnerM m) (ν.1.partnerM m)) (Classical.propDecidable _)
        (ν.1.partnerM m) (μ.1.partnerM m) := by
  dsimp only [stableMarriageJoin]; rw [mkMarriageOfPartners_partnerM]; rfl

/-- Partner evaluation of `stableMarriageMeet` for proposers. -/
@[simp] theorem stableMarriageMeet_partnerM {M W : Type*} [Finite M] [Finite W]
    {mkt : MatchingMarket.QuotaMarket M W} (hstrict : mkt.IsStrict) (μ ν : StableMarriage mkt)
    (m : M) : (stableMarriageMeet hstrict μ ν).1.partnerM m =
      @ite _ ((mkt.prefM m).le (μ.1.partnerM m) (ν.1.partnerM m)) (Classical.propDecidable _)
        (μ.1.partnerM m) (ν.1.partnerM m) := by
  dsimp only [stableMarriageMeet]; rw [mkMarriageOfPartners_partnerM]; rfl

private lemma pref_le_sup_inf {α : Type*} (p : MatchingMarket.Preference α) [DecidableRel p.le]
    (a b c : Option α) : p.le (if p.le (if p.le a b then b else a) (if p.le a c then c else a)
          then (if p.le a b then b else a) else (if p.le a c then c else a))
         (if p.le a (if p.le b c then b else c) then (if p.le b c then b else c) else a) := by
  by_cases hab : p.le a b <;> by_cases hac : p.le a c <;> by_cases hbc : p.le b c <;>
    simp only [hab, hac, hbc, ite_self, ↓reduceIte]
  all_goals first
    | exact p.refl _ | exact absurd (p.trans hab hbc) hac
    | (split_ifs with hba <;> [exact hba; exact p.refl _])

/-- **Conway's Distributive Lattice Theorem**: for any strict finite marriage market,
`StableMarriage` ordered by proposer preference forms a genuine `DistribLattice`. -/
@[instance_reducible] noncomputable def stableMarriageDistribLattice {M W : Type*}
    [Finite M] [Finite W] {mkt : MatchingMarket.QuotaMarket M W} (hstrict : mkt.IsStrict) :
    DistribLattice (StableMarriage mkt) where
  toPartialOrder := stableMarriagePartialOrder hstrict
  sup := stableMarriageJoin hstrict; inf := stableMarriageMeet hstrict
  le_sup_left _ _ m := by rw [stableMarriageJoin_partnerM]; split_ifs with h <;>
    [exact h; exact (mkt.prefM m).refl _]
  le_sup_right _ _ m := by rw [stableMarriageJoin_partnerM]; split_ifs with h <;>
    [exact (mkt.prefM m).refl _; exact ((mkt.prefM m).total _ _).resolve_right h]
  sup_le _ _ _ hμ hν m := by
    rw [stableMarriageJoin_partnerM]; split_ifs <;> [exact hν m; exact hμ m]
  inf_le_left _ _ m := by rw [stableMarriageMeet_partnerM]; split_ifs with h <;>
    [exact (mkt.prefM m).refl _; exact ((mkt.prefM m).total _ _).resolve_right h]
  inf_le_right _ _ m := by rw [stableMarriageMeet_partnerM]; split_ifs with h <;>
    [exact h; exact (mkt.prefM m).refl _]
  le_inf _ _ _ hν hρ m := by
    rw [stableMarriageMeet_partnerM]; split_ifs <;> [exact hν m; exact hρ m]
  le_sup_inf x y z m := by
    classical
    dsimp only [Max.max, Min.min]
    simp only [stableMarriageMeet_partnerM, stableMarriageJoin_partnerM]
    convert pref_le_sup_inf (mkt.prefM m) (x.1.partnerM m) (y.1.partnerM m) (z.1.partnerM m)

/-- The order relation of `stableMarriageDistribLattice` agrees with `≤` on `StableMarriage`. -/
theorem stableMarriageDistribLattice_le_iff {M W : Type*} [Finite M] [Finite W]
    {mkt : MatchingMarket.QuotaMarket M W} (hstrict : mkt.IsStrict) (μ ν : StableMarriage mkt) :
    @LE.le _ (stableMarriageDistribLattice hstrict).toLE μ ν ↔ μ ≤ ν := Iff.rfl

/-- Join operation of `stableMarriageDistribLattice` is `stableMarriageJoin`. -/
@[simp] theorem stableMarriageDistribLattice_sup {M W : Type*} [Finite M] [Finite W]
    {mkt : MatchingMarket.QuotaMarket M W} (hstrict : mkt.IsStrict) (μ ν : StableMarriage mkt) :
    @Max.max _ (stableMarriageDistribLattice hstrict).toMax μ ν =
      stableMarriageJoin hstrict μ ν := by rfl

/-- Meet operation of `stableMarriageDistribLattice` is `stableMarriageMeet`. -/
@[simp] theorem stableMarriageDistribLattice_inf {M W : Type*} [Finite M] [Finite W]
    {mkt : MatchingMarket.QuotaMarket M W} (hstrict : mkt.IsStrict) (μ ν : StableMarriage mkt) :
    @Min.min _ (stableMarriageDistribLattice hstrict).toMin μ ν =
      stableMarriageMeet hstrict μ ν := by rfl

/-- **Gale–Shapley Proposer-Optimality and Conway Distributive Lattice Theorem**: in any finite
strict marriage market, `galeShapleyStable mkt hmkt` is the maximum element of `StableMarriage mkt`
and the worst stable matching for every receiver, and `StableMarriage mkt` carries a genuine
`DistribLattice` whose partial order coincides with proposer preference. -/
theorem galeShapley_proposerOptimal_distributiveLattice {M W : Type*}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    {mkt : MatchingMarket.QuotaMarket M W} (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict) :
    (∀ μ : StableMarriage mkt, μ ≤ galeShapleyStable mkt hmkt) ∧
      (∀ (μ : StableMarriage mkt) (w : W),
        (mkt.prefW w).le ((galeShapleyStable mkt hmkt).1.partnerW w) (μ.1.partnerW w)) ∧
      Nonempty (DistribLattice (StableMarriage mkt)) ∧ (∀ μ ν : StableMarriage mkt,
        @LE.le _ (stableMarriageDistribLattice hstrict).toLE μ ν ↔ μ ≤ ν) :=
  ⟨fun μ m ↦ MatchingMarket.galeShapleyMarriageMatching_manOptimal hmkt hstrict μ.2 m,
   fun μ w ↦ MatchingMarket.galeShapleyMarriageMatching_womanPessimal hmkt hstrict μ.2 w,
   ⟨stableMarriageDistribLattice hstrict⟩, fun _ _ ↦ Iff.rfl⟩

private lemma exists_seq_of_rtc_pgs {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ (n : ℕ) (f : ℕ → α), f 0 = a ∧ f n = b ∧ ∀ k < n, r (f k) (f (k + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun _ hk ↦ by omega⟩
  | @tail c d _ hcd ih =>
    obtain ⟨n, f, hf0, hfn, hstep⟩ := ih
    refine ⟨n + 1, fun k ↦ if k ≤ n then f k else d, by simp [hf0], by simp, fun k hk ↦ ?_⟩
    by_cases hkn : k < n <;> [simpa [hkn.le, show k + 1 ≤ n from hkn] using hstep k hkn;
      simpa [show k = n by omega, show ¬ (n + 1 ≤ n) by omega, hfn] using hcd]

private lemma rtc_of_seq_pgs {α : Type*} {r : α → α → Prop} {f : ℕ → α} {n : ℕ}
    (hstep : ∀ k < n, r (f k) (f (k + 1))) : ∀ k ≤ n, Relation.ReflTransGen r (f 0) (f k)
  | 0, _ => .refl | k + 1, hk => (rtc_of_seq_pgs hstep k (by omega)).tail (hstep k (by omega))

private lemma proposed_not_engaged_step {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M]
    [DecidableEq W] {mkt : MatchingMarket.QuotaMarket M W}
    {s₀ s₁ : MatchingMarket.PolyGSState M W} (hstep : MatchingMarket.PolyGSStep mkt s₀ s₁)
    {m : M} {w : W} (hp : w ∈ s₀.proposed m) :
    w ∈ s₁.proposed m ∧ (m ∉ s₀.engaged w → m ∉ s₁.engaged w) := by
  refine ⟨?_, fun hne ↦ ?_⟩
  · cases hstep with
    | proposeSelf => exact hp
    | proposeAcceptFree m' _ | proposeSwap m' _ _ | proposeReject m' _ =>
      by_cases hm : m = m' <;> [subst hm; skip] <;> simp_all [Function.update]
  · intro hm; cases hstep with
    | proposeSelf | proposeReject => exact hne hm
    | proposeAcceptFree _ _ _ hnp | proposeSwap _ _ _ _ hnp =>
      dsimp only at hm; rw [Function.update_apply] at hm
      split_ifs at hm with hw <;> [subst hw; exact hne hm]
      exact (Finset.mem_insert.mp hm).elim (fun h ↦ hnp (h ▸ hp))
        fun h ↦ hne (by first | exact h | exact Finset.mem_of_mem_erase h)

private lemma not_engaged_add {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M]
    [DecidableEq W] {mkt : MatchingMarket.QuotaMarket M W} {n : ℕ}
    {f : ℕ → MatchingMarket.PolyGSState M W}
    (hs : ∀ k < n, MatchingMarket.PolyGSStep mkt (f k) (f (k + 1))) {k : ℕ} {m : M} {w : W}
    (hp : w ∈ (f k).proposed m) (hn : m ∉ (f k).engaged w) :
    ∀ d, k + d ≤ n → w ∈ (f (k + d)).proposed m ∧ m ∉ (f (k + d)).engaged w
  | 0, _ => ⟨hp, hn⟩
  | d + 1, hkd => let ⟨hp', hne'⟩ := not_engaged_add hs hp hn d (by omega)
    let h := proposed_not_engaged_step (hs (k + d) (by omega)) hp'; ⟨h.1, h.2 hne'⟩

private lemma step_engaged_eq_of_ne {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M]
    [DecidableEq W] {mkt : MatchingMarket.QuotaMarket M W}
    {s₀ s₁ : MatchingMarket.PolyGSState M W} (hstep : MatchingMarket.PolyGSStep mkt s₀ s₁)
    {m_star : M} {w_star : W} (h0 : m_star ∉ s₀.engaged w_star)
    (h1 : m_star ∈ s₁.engaged w_star) {w : W} (hw : w ≠ w_star) :
    s₁.engaged w = s₀.engaged w := by
  cases hstep with
  | proposeSelf | proposeReject => exact absurd h1 h0
  | proposeAcceptFree _ w_act _ | proposeSwap _ w_act _ =>
    dsimp only at h1 ⊢
    rw [show w_act = w_star from Classical.byContradiction fun hnw ↦
      h0 (by rwa [Function.update_of_ne (Ne.symm hnw)] at h1), Function.update_of_ne hw]

/-- **Gale–Sotomayor Blocking Lemma**: let `μ = galeShapleyMarriageMatching mkt hmkt` in a
strict finite marriage market, and let `ν` be receiver-individually rational. If
`R = {m : M | (mkt.prefM m).lt (μ.partnerM m) (ν.partnerM m)}` is nonempty, then some
`(m₁, w_star)` with `m₁ ∉ R` blocks `ν`. -/
theorem blocking_pair_of_prefers_galeShapley {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] {mkt : QuotaMarket M W}
    (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict) (ν : MarriageMatching M W)
    (hIRW : ∀ w : W, ¬ (mkt.prefW w).lt (ν.partnerW w) none) (hneR : ∃ m : M, (mkt.prefM m).lt
      ((galeShapleyMarriageMatching mkt hmkt).partnerM m) (ν.partnerM m)) :
    ∃ (m₁ : M) (w_star : W),
      ¬ (mkt.prefM m₁).lt ((galeShapleyMarriageMatching mkt hmkt).partnerM m₁) (ν.partnerM m₁) ∧
      (mkt.prefM m₁).lt (ν.partnerM m₁) (some w_star) ∧
      (mkt.prefW w_star).lt (ν.partnerW w_star) (some m₁) := by
  classical
  let μ := galeShapleyMarriageMatching mkt hmkt
  have hμ_stab := galeShapleyMarriageMatching_isStable mkt hmkt
  let R := Finset.univ.filter fun m ↦ (mkt.prefM m).lt (μ.partnerM m) (ν.partnerM m)
  have hR_mem {m} : m ∈ R ↔ (mkt.prefM m).lt (μ.partnerM m) (ν.partnerM m) := by simp [R]
  have m_iff (χ : MarriageMatching M W) {m w} := χ.partnerM_eq_some_iff_partnerW_eq_some m w
  have hν_some_R {m} (hm : m ∈ R) : ∃ w : W, ν.partnerM m = some w := by
    have hlt0 := (mkt.prefM m).lt_of_le_of_lt (pref_le_of_not_lt (hstrict.1 m) (hμ_stab.1 m))
      (hR_mem.mp hm)
    cases h : ν.partnerM m <;>
      [exact absurd (h ▸ hlt0) ((mkt.prefM m).lt_irrefl none); exact ⟨_, rfl⟩]
  let T := Finset.univ.filter fun w ↦ ∃ m ∈ R, ν.partnerM m = some w
  have hT_props {w} (hw : w ∈ T) : ∃ m ∈ R, ∃ m₁ : M, ν.partnerW w = some m ∧
      μ.partnerW w = some m₁ ∧ (mkt.prefW w).lt (some m) (some m₁) := by
    obtain ⟨m, hmR, hνm⟩ := (Finset.mem_filter.mp hw).2
    have hltM := hR_mem.mp hmR; have hνw := (m_iff ν).mp hνm
    have hltW : (mkt.prefW w).lt (some m) (μ.partnerW w) := (hstrict.2 w).lt_iff_le_and_ne.mpr
      ⟨pref_le_of_not_lt (hstrict.2 w) fun h ↦ hμ_stab.2.2 m w ⟨hνm ▸ hltM, h⟩, fun he ↦ by
        rw [(m_iff μ).mpr he.symm, hνm] at hltM; exact (mkt.prefM m).lt_irrefl _ hltM⟩
    cases hμw : μ.partnerW w <;> [exact absurd ((mkt.prefW w).lt_of_le_of_lt (pref_le_of_not_lt
        (hstrict.2 w) (hνw ▸ hIRW w)) (hμw ▸ hltW)) ((mkt.prefW w).lt_irrefl none);
      exact ⟨m, hmR, _, hνw, rfl, hμw ▸ hltW⟩]
  by_cases hcase1 : ∃ w ∈ T, ∃ m₁ ∉ R, μ.partnerW w = some m₁
  · obtain ⟨w, hwT, m₁, hm₁R, hμw⟩ := hcase1
    obtain ⟨m, hmR, _, hνw, hμw', hltW⟩ := hT_props hwT
    rw [Option.some.inj (hμw'.symm.trans hμw)] at hltW
    refine ⟨m₁, w, fun hlt ↦ hm₁R (hR_mem.mpr hlt), (hstrict.1 m₁).lt_iff_le_and_ne.mpr
      ⟨pref_le_of_not_lt (hstrict.1 m₁) fun hlt ↦ hm₁R (hR_mem.mpr ((m_iff μ).mpr hμw ▸ hlt)),
       fun hνm₁ ↦ hm₁R (Option.some.inj (hνw.symm.trans ((m_iff ν).mp hνm₁)) ▸ hmR)⟩, hνw ▸ hltW⟩
  push Not at hcase1; obtain ⟨m₀, hm₀⟩ : R.Nonempty := let ⟨m, hm⟩ := hneR; ⟨m, hR_mem.mpr hm⟩
  obtain ⟨w₀, _⟩ := hν_some_R hm₀
  have hμ_in_R {w} (hw : w ∈ T) : ∃ m₁ ∈ R, μ.partnerW w = some m₁ :=
    let ⟨_, _, m₁, _, hw', _⟩ := hT_props hw
    ⟨m₁, Classical.byContradiction fun h ↦ hcase1 w hw m₁ h hw', hw'⟩
  have himg : T.image (fun w ↦ (μ.partnerW w).getD m₀) = R := Finset.eq_of_subset_of_card_le
    (fun _ hm ↦ let ⟨w, hw, e⟩ := Finset.mem_image.mp hm
      let ⟨_, hm₁, h1⟩ := hμ_in_R hw; e ▸ by simpa [h1] using hm₁)
    ((Finset.card_le_card_of_injOn (fun m ↦ (ν.partnerM m).getD w₀) (fun m hm ↦
      let ⟨w, hw⟩ := hν_some_R hm; Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hm, by simp [hw]⟩)
      fun m₁ h1 m₂ h2 he ↦ let ⟨_, e1⟩ := hν_some_R h1; let ⟨_, e2⟩ := hν_some_R h2
        Option.some.inj (((m_iff ν).mp e1).symm.trans
          ((by simpa [e1, e2] using he : _ = _) ▸ (m_iff ν).mp e2))).trans_eq
      (Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ he ↦ by
        obtain ⟨_, _, h1⟩ := hμ_in_R hw₁; obtain ⟨_, _, h2⟩ := hμ_in_R hw₂
        simp only [h1, h2, Option.getD_some] at he
        exact Option.some.inj (((m_iff μ).mpr h1).symm.trans (he ▸ (m_iff μ).mpr h2))).symm)
  obtain ⟨s, hrtc, _, hmatch⟩ := polyGS_spec mkt
  obtain ⟨n, f, hf0, hfn, hstep⟩ := exists_seq_of_rtc_pgs hrtc
  have mem_fn {m w} (hμm : μ.partnerM m = some w) : m ∈ (f n).engaged w :=
    hfn ▸ (PolyGSState.mem_toMatching s m w).mp (by
      rw [← hmatch, ← galeShapley_def, ← toFinset_galeShapleyMarriageMatching mkt hmkt,
        MarriageMatching.mem_toFinset_iff_partnerM]; exact hμm)
  have hs_n := hfn ▸ PolyGSInvariant.reflTransGen hrtc
  have hwM_fn {m} (hmR : m ∈ R) : ∃ w ∈ T, m ∈ (f n).engaged w ∧ μ.partnerM m = some w :=
    let ⟨w, hw, heq⟩ := Finset.mem_image.mp (himg ▸ hmR); let ⟨_, _, h1⟩ := hμ_in_R hw
    let hμm := (m_iff μ).mpr ((by simpa [h1] using heq : _ = m) ▸ h1); ⟨w, hw, mem_fn hμm, hμm⟩
  let bad := (Finset.range n).filter fun k ↦
    ∃ m ∈ R, ∀ w ∈ T, μ.partnerM m = some w → m ∉ (f k).engaged w
  have h0_bad : 0 ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.pos_of_ne_zero fun h ↦
    by obtain ⟨_, _, hm, _⟩ := hwM_fn hm₀; subst h; simp [hf0] at hm),
    m₀, hm₀, fun _ _ _ hm ↦ by simp [hf0] at hm⟩
  set k₀ := bad.max' ⟨0, h0_bad⟩; have hk₀_mem := Finset.max'_mem bad ⟨0, h0_bad⟩
  have hk₀_lt : k₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
  obtain ⟨m_star, hm_star_R, hm_star_not⟩ := (Finset.mem_filter.mp hk₀_mem).2
  obtain ⟨w_star, hw_star_T, _, hμ_star⟩ := hwM_fn hm_star_R
  have hall_k1 {m} (hmR : m ∈ R) {w} (hμm : μ.partnerM m = some w) : m ∈ (f (k₀ + 1)).engaged w :=
    if hkn : k₀ + 1 = n then hkn ▸ mem_fn hμm else Classical.byContradiction fun hn ↦
      absurd (Finset.le_max' bad (k₀ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        m, hmR, fun _ _ hμ' ↦ Option.some.inj (hμ'.symm.trans hμm) ▸ hn⟩)) (by omega)
  have hm_star_k1 := hall_k1 hm_star_R hμ_star
  have hm_star_k0 := hm_star_not w_star hw_star_T hμ_star
  have hs_k0 := PolyGSInvariant.reflTransGen (hf0 ▸ rtc_of_seq_pgs hstep k₀ hk₀_lt.le)
  have unique_eng_k0 {m w₁ w₂} (hne : w₁ ≠ w₂) (h1 : m ∈ (f k₀).engaged w₁) :
      m ∉ (f k₀).engaged w₂ := fun h2 ↦ by
    have hle := hs_k0.quotaM_le m; rw [PolyGSState.usedQuotaM_def, hmkt.1 m] at hle
    have em {w} := (PolyGSState.mem_manEngaged (f k₀) m w).mpr
    exact hne (Finset.card_le_one.mp (by omega) w₁ (em h1) w₂ (em h2))
  have hall_k0 {m} (hmR : m ∈ R) (hne : m ≠ m_star) :
      ∃ w ∈ T, w ≠ w_star ∧ μ.partnerM m = some w ∧ m ∈ (f k₀).engaged w := by
    obtain ⟨w, hwT, _, hμm⟩ := hwM_fn hmR
    have hw_ne : w ≠ w_star := fun he ↦ hne (Option.some.inj (((m_iff μ).mp hμm).symm.trans
      ((m_iff μ).mp (he ▸ hμ_star))))
    exact ⟨w, hwT, hw_ne, hμm,
      (step_engaged_eq_of_ne (hstep k₀ hk₀_lt) hm_star_k0 hm_star_k1 hw_ne) ▸ hall_k1 hmR hμm⟩
  obtain ⟨m', hm'_R, _, hνw_star, _, _⟩ := hT_props hw_star_T
  have hνm'_star := (m_iff ν).mpr hνw_star; have hm'_ne : m' ≠ m_star := fun heq ↦ by
    subst heq; have hlt := hR_mem.mp hm'_R; rw [hμ_star, hνm'_star] at hlt
    exact (mkt.prefM m').lt_irrefl (some w_star) hlt
  obtain ⟨w', _, hw'_ne, hμm', hm'_k0⟩ := hall_k0 hm'_R hm'_ne
  have hm'_prop_wstar : w_star ∈ (f k₀).proposed m' := Classical.byContradiction fun hn ↦ by
    have hlt := hR_mem.mp hm'_R; have hlt' := hlt; rw [hμm', hνm'_star] at hlt'
    exact hlt'.2 (hs_k0.proposed_order m' w' w_star (hs_k0.engaged_subset_proposed _ _ hm'_k0) hn
      ((mkt.prefM m').lt_of_le_of_lt (pref_le_of_not_lt (hstrict.1 m') (hμ_stab.1 m'))
        (hνm'_star ▸ hlt)))
  have hwstar_full : ((f k₀).engaged w_star).card = 1 ∧
      ∀ m'' ∈ (f k₀).engaged w_star, (mkt.prefW w_star).le (some m') (some m'') :=
    (hs_k0.rejected_woman_monotone m' w_star hm'_prop_wstar (unique_eng_k0 hw'_ne hm'_k0)).elim
      (fun hno ↦ absurd ((hstrict.2 w_star).lt_iff_le_and_ne.mpr ⟨pref_le_of_not_lt
        (hstrict.2 w_star) (hνw_star ▸ hIRW w_star), hνw_star ▸ (Option.some_ne_none m').symm⟩)
        hno) fun ⟨hfull, hle⟩ ↦ ⟨hmkt.2 w_star ▸ hfull, hle⟩
  have upd_w {w_act : W} {s : Finset M}
      (h : m_star ∈ Function.update (f k₀).engaged w_act s w_star) : w_act = w_star :=
    Classical.byContradiction fun hn ↦ hm_star_k0 (by rwa [Function.update_of_ne (Ne.symm hn)] at h)
  obtain ⟨s₁, hs₁, hst⟩ : ∃ s₁, f (k₀ + 1) = s₁ ∧ PolyGSStep mkt (f k₀) s₁ :=
    ⟨_, rfl, hstep k₀ hk₀_lt⟩; rw [hs₁] at hm_star_k1; cases hst with
  | proposeSelf | proposeReject => exact absurd hm_star_k1 hm_star_k0
  | proposeAcceptFree _ _ _ _ _ _ _ hqW =>
    rw [upd_w hm_star_k1, hmkt.2 w_star, hwstar_full.1] at hqW; omega
  | proposeSwap m_act _ m₁ _ _ _ _ _ hm₁ _ _ =>
    have hw := upd_w hm_star_k1
    have hm : m_act = m_star := Classical.byContradiction fun hn ↦ by
      dsimp only at hm_star_k1; rw [hw, Function.update_self, Finset.mem_insert] at hm_star_k1
      exact hm_star_k1.elim (fun h ↦ hn h.symm) (fun h ↦ hm_star_k0 (Finset.mem_of_mem_erase h))
    have hm₁_eng : m₁ ∈ (f k₀).engaged w_star := hw ▸ hm₁
    have hm₁_not_R : m₁ ∉ R := fun hm₁R ↦ if he : m₁ = m_star then hm_star_k0 (he ▸ hm₁_eng)
      else let ⟨w₁, _, hw₁_ne, _, hk⟩ := hall_k0 hm₁R he; unique_eng_k0 hw₁_ne hk hm₁_eng
    have hm₁_not_k1 : m₁ ∉ (f (k₀ + 1)).engaged w_star := fun h ↦ by
      rw [hs₁] at h; dsimp only at h; rw [hw, Function.update_self, hm, Finset.mem_insert] at h
      exact h.elim (fun e ↦ hm_star_k0 (e ▸ hm₁_eng)) (Finset.notMem_erase m₁ _)
    have hm₁_pers := (show k₀ + 1 + (n - (k₀ + 1)) = n by omega) ▸ not_engaged_add hstep
      (proposed_not_engaged_step (hstep k₀ hk₀_lt) (hs_k0.engaged_subset_proposed m₁ w_star
        hm₁_eng)).1 hm₁_not_k1 (n - (k₀ + 1)) (by omega)
    refine ⟨m₁, w_star, fun hlt ↦ hm₁_not_R (hR_mem.mpr hlt), (mkt.prefM m₁).lt_of_le_of_lt
      (pref_le_of_not_lt (hstrict.1 m₁) fun hlt ↦ hm₁_not_R (hR_mem.mpr hlt)) ?_, ?_⟩
    · rcases hμm₁ : μ.partnerM m₁ with _ | w''
      · exact (hs_k0.engaged_acceptable m₁ w_star hm₁_eng).1
      · have hw'' : w'' ≠ w_star := fun heq ↦ hm₁_pers.2 (mem_fn (heq ▸ hμm₁))
        exact (hstrict.1 m₁).lt_iff_le_and_ne.mpr ⟨hs_k0.proposed_order m₁ w_star w''
          (hs_k0.engaged_subset_proposed m₁ w_star hm₁_eng) (fun hp ↦ ((show k₀ + (n - k₀) = n
            by omega) ▸ not_engaged_add hstep hp (unique_eng_k0 hw''.symm hm₁_eng) (n - k₀)
            (by omega)).2 (mem_fn hμm₁)) (hs_n.engaged_acceptable m₁ w'' (mem_fn hμm₁)).1,
          fun h ↦ hw'' (Option.some.inj h)⟩
    · rw [hνw_star]; exact (hstrict.2 w_star).lt_iff_le_and_ne.mpr ⟨hwstar_full.2 m₁ hm₁_eng,
        fun h ↦ hm₁_not_R ((Option.some.inj h).symm ▸ hm'_R)⟩

/-- **Proposer Strategyproofness (Dubins–Freedman / Roth 1982)**: in any strict finite marriage
market, no proposer `m₀` can strictly improve their partner under `galeShapleyMarriageMatching` by
unilaterally misreporting their preference list `q`. -/
theorem galeShapleyMarriageMatching_strategyProofM {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] {mkt : QuotaMarket M W}
    (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict) (m₀ : M) (q : Preference W) :
    (mkt.prefM m₀).le ((galeShapleyMarriageMatching
      { mkt with prefM := Function.update mkt.prefM m₀ q } hmkt).partnerM m₀)
      ((galeShapleyMarriageMatching mkt hmkt).partnerM m₀) := by
  classical
  let mkt' : QuotaMarket M W := { mkt with prefM := Function.update mkt.prefM m₀ q }
  let ν := galeShapleyMarriageMatching mkt' hmkt
  have hν_stab := galeShapleyMarriageMatching_isStable mkt' hmkt
  by_contra hnot; have hlt := pref_lt_of_not_le (hstrict.1 m₀) hnot
  obtain ⟨m₁, w_star, hm₁_not, hbpM, hbpW⟩ :=
    blocking_pair_of_prefers_galeShapley hmkt hstrict ν hν_stab.2.1 ⟨m₀, hlt⟩
  exact hν_stab.2.2 m₁ w_star ⟨by simpa [mkt', Function.update_of_ne (fun heq ↦
    hm₁_not (heq ▸ hlt) : m₁ ≠ m₀)] using hbpM, hbpW⟩

/-- **Roth–McVitie–Wilson Rural Hospitals Theorem**: in any finite strict two-sided quota market,
all stable matchings match the same total number of pairs, assign the same partner count to every
agent, and assign the same partner set to every agent whose quota is not filled. -/
theorem ruralHospitals_strictQuotaMarket {M W : Type*} [Finite M] [Finite W]
    [DecidableEq M] [DecidableEq W] {mkt : QuotaMarket M W}
    (hstrict : mkt.IsStrict) {μ₁ μ₂ : Finset (M × W)} (hfeas₁ : mkt.IsFeasible μ₁)
    (hstab₁ : mkt.IsStable μ₁) (hfeas₂ : mkt.IsFeasible μ₂) (hstab₂ : mkt.IsStable μ₂) :
    μ₁.card = μ₂.card ∧
      (∀ m : M, (partnersM μ₁ m).card = (partnersM μ₂ m).card) ∧
      (∀ w : W, (partnersW μ₁ w).card = (partnersW μ₂ w).card) ∧
      (∀ m : M, (partnersM μ₁ m).card < mkt.quotaM m → partnersM μ₁ m = partnersM μ₂ m) ∧
      (∀ w : W, (partnersW μ₁ w).card < mkt.quotaW w → partnersW μ₁ w = partnersW μ₂ w) := by
  have : Fintype M := Fintype.ofFinite M; have : Fintype W := Fintype.ofFinite W
  have cM (m) := (card_partnersM_eq_of_isStable_of_isStrict hstrict hfeas₁ hstab₁ m).trans
    (card_partnersM_eq_of_isStable_of_isStrict hstrict hfeas₂ hstab₂ m).symm
  have cW (w) := (card_partnersW_eq_of_isStable_of_isStrict hstrict hfeas₁ hstab₁ w).trans
    (card_partnersW_eq_of_isStable_of_isStrict hstrict hfeas₂ hstab₂ w).symm
  refine ⟨(card_eq_of_isStable_of_isStrict hstrict hfeas₁ hstab₁).trans
      (card_eq_of_isStable_of_isStrict hstrict hfeas₂ hstab₂).symm, cM, cW,
    fun m hm ↦ (partnersM_eq_of_card_lt_of_isStable_of_isStrict hstrict hfeas₁ hstab₁ hm).trans
      (partnersM_eq_of_card_lt_of_isStable_of_isStrict hstrict hfeas₂ hstab₂ (cM m ▸ hm)).symm,
    fun w hw ↦ (partnersW_eq_of_card_lt_of_isStable_of_isStrict hstrict hfeas₁ hstab₁ hw).trans
      (partnersW_eq_of_card_lt_of_isStable_of_isStrict hstrict hfeas₂ hstab₂ (cW w ▸ hw)).symm⟩

end GaleShapleyLatticeAndStrategyproofness

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Dictatorial social welfare function selecting voter `i`'s linear preference order. -/
def swfDictator (A : Type*) {N : ℕ} (i : Fin N) : SocialWelfareFunction A N := fun p ↦ p i

/-- Non-vacuity witness for Arrow's axioms on `Fin 3` with `2` voters. -/
theorem arrow_witness_dictator_finThree :
    IsWeakPareto (swfDictator (Fin 3) (0 : Fin 2)) ∧ IsIIA (swfDictator (Fin 3) (0 : Fin 2)) ∧
      IsSWFDictatorial (swfDictator (Fin 3) (0 : Fin 2)) :=
  ⟨fun _ _ _ h ↦ h 0, fun _ _ _ _ h ↦ h 0, ⟨0, fun _ ↦ rfl⟩⟩

private def majorityFinTwo : SocialWelfareFunction (Fin 2) 3 := fun p ↦ by
  classical
  have hdisj (x y : Fin 2) : Disjoint (Finset.univ.filter fun i : Fin 3 ↦ (p i).rel x y)
      (Finset.univ.filter fun i : Fin 3 ↦ (p i).rel y x) :=
    Finset.disjoint_filter.mpr fun i _ hA hB ↦ (p i).asymm hA hB
  refine ⟨{ xy | xy.1 ≠ xy.2 ∧
      2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ (p i).rel xy.1 xy.2).card },
    { irrefl := fun _ h ↦ h.1 rfl
      trans := fun x y z h1 h2 ↦ by
        simp only [Set.mem_ofPred_eq] at h1 h2
        have hxz : x = z := by fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
        subst hxz; have hl := (Finset.card_union_of_disjoint (hdisj x y)).symm.le.trans
          ((Finset.card_le_univ _).trans_eq (Finset.card_fin 3))
        have _ := h1.2; have _ := h2.2; omega
      trichotomous := fun x y h1 h2 ↦ Classical.byContradiction fun hne ↦ by
        simp only [Set.mem_ofPred_eq] at h1 h2
        have hs := Finset.card_union_of_disjoint (hdisj x y)
        rw [show _ ∪ _ = Finset.univ from (by
          ext i; simpa using ((p i).trichotomous x y).imp_right (·.resolve_left hne)),
          Finset.card_fin] at hs
        by_cases hc : 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ (p i).rel x y).card <;>
          [exact h1 ⟨hne, hc⟩; exact h2 ⟨Ne.symm hne, by omega⟩] }⟩

/-- Sharpness witness for `3 ≤ Fintype.card A` in Arrow's theorem on `Fin 2` with `3` voters. -/
theorem exists_arrow_counterexample_fin_two :
    ∃ F : SocialWelfareFunction (Fin 2) 3, IsWeakPareto F ∧ IsIIA F ∧ ¬ IsSWFDictatorial F := by
  classical
  refine ⟨majorityFinTwo, fun p _ _ h ↦ ⟨(p 0).ne_of_rel (h 0),
      by rw [Finset.filter_eq_self.mpr fun i _ ↦ h i]; decide⟩,
    fun _ _ _ _ hab ↦ by
      simp only [majorityFinTwo, PaperLib.SocialChoice.LinearPreference.rel_iff,
        Set.mem_ofPred_eq] at hab ⊢
      rw [Finset.filter_congr fun i _ ↦ hab i],
    fun ⟨i, hi⟩ ↦ ?_⟩
  let prof : PaperLib.SocialChoice.Profile (Fin 2) 3 := fun k ↦
    PaperLib.SocialChoice.LinearPreference.ofRank
      (if k = i then ![0, 1] else ![1, 0]) (by split_ifs <;> decide)
  refine (prof i).asymm (by simp [prof]) ((congrArg (·.rel 1 0) (hi prof)).mp ⟨by decide, ?_⟩)
  have hc := Finset.card_le_card (s := Finset.univ.erase i)
    (t := Finset.univ.filter fun k : Fin 3 ↦ (prof k).rel 1 0) fun k hk ↦ by
      simp [prof, Finset.ne_of_mem_erase hk]
  simp at hc; omega

/-- Non-vacuity and sharpness witness for Gibbard–Satterthwaite on `Fin 3`. -/
theorem gibbardSatterthwaite_witness_finThree :
    (PaperLib.SocialChoice.IsDictatorial (PaperLib.SocialChoice.dictatorRule (Fin 3) (0 : Fin 2)) ∧
      PaperLib.SocialChoice.IsStrategyProof
        (PaperLib.SocialChoice.dictatorRule (Fin 3) (0 : Fin 2))) ∧
      (PaperLib.SocialChoice.IsUnanimous PaperLib.SocialChoice.pluralityFinThree ∧
        Function.Surjective PaperLib.SocialChoice.pluralityFinThree ∧
      ¬ PaperLib.SocialChoice.IsDictatorial PaperLib.SocialChoice.pluralityFinThree ∧
      ¬ PaperLib.SocialChoice.IsStrategyProof PaperLib.SocialChoice.pluralityFinThree) :=
  ⟨⟨PaperLib.SocialChoice.dictatorFinThree_properties.1,
    PaperLib.SocialChoice.dictatorFinThree_properties.2.2.2.1⟩,
   PaperLib.SocialChoice.pluralityFinThree_isUnanimous,
   PaperLib.SocialChoice.pluralityFinThree_surjective,
   PaperLib.SocialChoice.not_isDictatorial_pluralityFinThree,
   PaperLib.SocialChoice.not_isStrategyProof_pluralityFinThree⟩

/-- Two-bidder single-item Vickrey auction valuation profile (`![![5, 0], ![0, 3]]`). -/
def vickreyTwoBidderVal : Fin 2 → Fin 2 → ℝ :=
  fun i a ↦ if i = 0 ∧ a = 0 then 5 else if i = 1 ∧ a = 1 then 3 else 0

private lemma coalitionWelfare_vickrey (S : Finset (Fin 2)) :
    coalitionWelfare vickreyTwoBidderVal S =
      if (0 : Fin 2) ∈ S then 5 else if (1 : Fin 2) ∈ S then 3 else 0 := by
  have hsum (a : Fin 2) : ∑ i ∈ S, vickreyTwoBidderVal i a =
      ∑ i : Fin 2, if i ∈ S then vickreyTwoBidderVal i a else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  have hsup (g : Fin 2 → ℝ) : Finset.univ.sup' Finset.univ_nonempty g = max (g 0) (g 1) :=
    le_antisymm (Finset.sup'_le _ _ fun a _ ↦ by fin_cases a <;> simp)
      (max_le (Finset.le_sup' g (Finset.mem_univ 0)) (Finset.le_sup' g (Finset.mem_univ 1)))
  rw [coalitionWelfare_def, hsup]; simp only [hsum, Fin.sum_univ_two]
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
    simp [h0, h1, vickreyTwoBidderVal]; norm_num

/-- Concrete witness for VCG Clarke pivot and welfare-submodular monotonicity. -/
theorem vcg_vickreyTwoBidder_witness : (∀ i a, 0 ≤ vickreyTwoBidderVal i a) ∧
    TauCeti.IsSubmodular (coalitionWelfare vickreyTwoBidderVal) ∧
    MechanismDesign.clarkePayment MechanismDesign.welfareMaximizer vickreyTwoBidderVal 0 = 3 ∧
    MechanismDesign.clarkePayment MechanismDesign.welfareMaximizer vickreyTwoBidderVal 1 = 0 ∧
    clarkeSurplus vickreyTwoBidderVal {(0 : Fin 2), 1} 0 ≤
      clarkeSurplus vickreyTwoBidderVal {(0 : Fin 2)} 0 ∧
    coalitionClarkeRevenue vickreyTwoBidderVal {(0 : Fin 2)} ≤
      coalitionClarkeRevenue vickreyTwoBidderVal {(0 : Fin 2), 1} := by
  have hsub : TauCeti.IsSubmodular (coalitionWelfare vickreyTwoBidderVal) :=
    (TauCeti.isSubmodular_def _).mpr fun A B ↦ by
      simp only [coalitionWelfare_vickrey, Finset.mem_union, Finset.mem_inter]
      by_cases h0A : (0 : Fin 2) ∈ A <;> by_cases h1A : (1 : Fin 2) ∈ A <;>
        by_cases h0B : (0 : Fin 2) ∈ B <;> by_cases h1B : (1 : Fin 2) ∈ B <;>
        simp [h0A, h1A, h0B, h1B]; norm_num
  have hmax : MechanismDesign.welfareMaximizer vickreyTwoBidderVal = 0 := by
    have hw := MechanismDesign.maximizesWelfare_iff.mp
      MechanismDesign.maximizesWelfare_welfareMaximizer vickreyTwoBidderVal 0
    by_contra h0; rw [show MechanismDesign.welfareMaximizer vickreyTwoBidderVal = 1 by omega] at hw
    simp [vickreyTwoBidderVal] at hw; norm_num at hw
  have hmono := vcgClarke_welfareSubmodular_monotonicity vickreyTwoBidderVal hsub
  refine ⟨fun i a ↦ by dsimp [vickreyTwoBidderVal]; split_ifs <;> norm_num, hsub,
    by rw [MechanismDesign.clarkePayment_apply, hmax, show Finset.univ.erase (0 : Fin 2) = {1}
      by decide, ← coalitionWelfare_def, coalitionWelfare_vickrey]; simp [vickreyTwoBidderVal],
    by rw [MechanismDesign.clarkePayment_apply, hmax, show Finset.univ.erase (1 : Fin 2) = {0}
      by decide, ← coalitionWelfare_def, coalitionWelfare_vickrey]; simp [vickreyTwoBidderVal],
    hmono.1 (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) 0 (by decide),
    hmono.2.2 (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})⟩

open PaperLib MatchingMarket in
/-- Concrete `2 × 2` strict marriage market witness (`PaperLib.MatchingMarket.nonUniqueWitness2x2`)
having two distinct stable matchings `μW < μM` in `StableMarriage`. -/
theorem stableMarriage_nonUnique2x2_witness :
    ∃ (mkt : QuotaMarket (Fin 2) (Fin 2)) (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict)
      (μW μM : StableMarriage mkt), μW ≠ μM ∧ μW ≤ μM ∧ galeShapleyStable mkt hmkt = μM ∧
      stableMarriageJoin hstrict μM μW = μM ∧ stableMarriageMeet hstrict μM μW = μW ∧
      μW.1.toFinset.card = μM.1.toFinset.card := by
  let mkt := nonUniqueWitness2x2
  obtain ⟨hmkt, _, hstrict, hnotuniq⟩ := nonUniqueWitness2x2_properties
  let mmW := MarriageMatching.ofFeasible mkt hmkt
    (polyGSWomanProposing mkt) (polyGSWomanProposing_isFeasible mkt)
  have hstabW : mmW.IsStable mkt := (marriageMatching_isStable_iff mkt hmkt mmW).mpr
    (by rw [MarriageMatching.toFinset_ofFeasible]; exact polyGSWomanProposing_isStable mkt)
  let μW : StableMarriage mkt := ⟨mmW, hstabW⟩; let μM := galeShapleyStable mkt hmkt
  have hne : μW ≠ μM := fun heq ↦ hnotuniq
    ((QuotaMarket.hasUniqueStableMatching_iff_galeShapley_eq hstrict).mpr (by
      have heq' : μW = galeShapleyStable mkt hmkt := heq
      rw [← toFinset_galeShapleyMarriageMatching mkt hmkt, ← galeShapleyStable_coe mkt hmkt,
        ← heq', MarriageMatching.toFinset_ofFeasible]))
  have hle : μW ≤ μM := (galeShapley_proposerOptimal_distributiveLattice hmkt hstrict).1 μW
  let L := (stableMarriageDistribLattice hstrict).toLattice
  have s_iff (mm) := (marriageMatching_isStable_iff mkt hmkt mm).mp
  exact ⟨mkt, hmkt, hstrict, μW, μM, hne, hle, rfl,
    (stableMarriageDistribLattice_sup hstrict μM μW).symm ▸
      (@sup_eq_left _ L.toSemilatticeSup μM μW).mpr hle,
    (stableMarriageDistribLattice_inf hstrict μM μW).symm ▸
      (@inf_eq_right _ L.toSemilatticeInf μM μW).mpr hle,
    (ruralHospitals_strictQuotaMarket hstrict (MarriageMatching.isFeasible_toFinset mkt hmkt mmW)
      (s_iff mmW hstabW) (MarriageMatching.isFeasible_toFinset mkt hmkt μM.1)
      (s_iff μM.1 μM.2)).1⟩

end Witnesses

end Optimization.ShapleyArrowBandits
