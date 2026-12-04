module

public import PaperLib.Computability.ContextFree.Basic
public import PaperLib.Computability.ContextFree.NormalForm
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Linear and Regular Context-Free Grammars

Structural theory of right-linear, left-linear, strict linear, and general linear context-free
grammars (`ContextFreeGrammar`) over arbitrary alphabets `T : Type*`:

- Rule-level predicates (`ContextFreeRule.IsRightLinear`, `ContextFreeRule.IsLeftLinear`,
  `ContextFreeRule.IsLinear`), reversal symmetries, and hierarchy implications.
- Grammar-level predicates (`ContextFreeGrammar.IsRightRegular`, `ContextFreeGrammar.IsLeftRegular`,
  `ContextFreeGrammar.IsStrictLinear`, `ContextFreeGrammar.IsLinear`), empty-word exclusion for
  strict linear and regular grammars, reversal dualities, and preservation under
  `ContextFreeGrammar.shrinkNT`.
- Language-level linearity (`Language.IsLinear`), closure under reversal, inclusion in context-free
  languages, strict linear normal form for `[]`-free linear languages
  (`ContextFreeGrammar.exists_isStrictLinear_of_isLinear`,
  `Language.isLinear_and_nil_notMem_iff_exists_isStrictLinear`), and full equivalence between
  `[]`-free regular languages and right- or left-regular grammars over finite alphabets
  (`ContextFreeGrammar.IsRightRegular.isRegular`, `ContextFreeGrammar.IsLeftRegular.isRegular`,
  `Language.IsRegular.exists_isRightRegular`, `Language.IsRegular.exists_isLeftRegular`,
  `Language.isRegular_and_nil_notMem_iff_exists_isRightRegular`,
  `Language.isRegular_and_nil_notMem_iff_exists_isLeftRegular`, `Language.IsRegular.isLinear`).
- Concrete non-vacuity and sharpness witnesses (`ContextFreeGrammar.anbnStrictLinearGrammar`,
  `ContextFreeGrammar.oneOrMoreTrueGrammar`, and empty-word obstruction on `{[]}`).

All results are proved under standard Lean axioms.

## Main declarations

- `ContextFreeRule.IsRightLinear`, `ContextFreeRule.IsLeftLinear`, `ContextFreeRule.IsLinear`.
- `ContextFreeGrammar.IsRightRegular`, `ContextFreeGrammar.IsLeftRegular`,
  `ContextFreeGrammar.IsStrictLinear`, `ContextFreeGrammar.IsLinear`.
- `ContextFreeGrammar.exists_isStrictLinear_of_isLinear`,
  `Language.isLinear_and_nil_notMem_iff_exists_isStrictLinear`.
- `ContextFreeGrammar.IsRightRegular.isRegular`, `ContextFreeGrammar.IsLeftRegular.isRegular`,
  `Language.IsRegular.exists_isRightRegular`, `Language.IsRegular.exists_isLeftRegular`,
  `Language.isRegular_and_nil_notMem_iff_exists_isRightRegular`,
  `Language.isRegular_and_nil_notMem_iff_exists_isLeftRegular`, `Language.IsRegular.isLinear`.
-/

public section

/-! ### Rule-level linearity predicates -/

namespace ContextFreeRule

variable {T N : Type*}

/-- A context-free rule is right-linear if its output is either a single terminal `[a]` or a
terminal followed by a nonterminal `[a, B]`. -/
def IsRightLinear (r : ContextFreeRule T N) : Prop :=
  (∃ a : T, r.output = [.terminal a]) ∨
    (∃ (a : T) (B : N), r.output = [.terminal a, .nonterminal B])

/-- Characterization of `ContextFreeRule.IsRightLinear`. -/
@[simp] theorem isRightLinear_iff (r : ContextFreeRule T N) :
    r.IsRightLinear ↔ (∃ a : T, r.output = [.terminal a]) ∨
      (∃ (a : T) (B : N), r.output = [.terminal a, .nonterminal B]) := Iff.rfl

/-- Definitional unfolding of `ContextFreeRule.IsRightLinear`. -/
theorem isRightLinear_def (r : ContextFreeRule T N) :
    r.IsRightLinear = ((∃ a : T, r.output = [.terminal a]) ∨
      (∃ (a : T) (B : N), r.output = [.terminal a, .nonterminal B])) :=
  propext (isRightLinear_iff r)

/-- A context-free rule is left-linear if its output is either a single terminal `[a]` or a
nonterminal followed by a terminal `[B, a]`. -/
def IsLeftLinear (r : ContextFreeRule T N) : Prop :=
  (∃ a : T, r.output = [.terminal a]) ∨
    (∃ (B : N) (a : T), r.output = [.nonterminal B, .terminal a])

/-- Characterization of `ContextFreeRule.IsLeftLinear`. -/
@[simp] theorem isLeftLinear_iff (r : ContextFreeRule T N) :
    r.IsLeftLinear ↔ (∃ a : T, r.output = [.terminal a]) ∨
      (∃ (B : N) (a : T), r.output = [.nonterminal B, .terminal a]) := Iff.rfl

/-- Definitional unfolding of `ContextFreeRule.IsLeftLinear`. -/
theorem isLeftLinear_def (r : ContextFreeRule T N) :
    r.IsLeftLinear = ((∃ a : T, r.output = [.terminal a]) ∨
      (∃ (B : N) (a : T), r.output = [.nonterminal B, .terminal a])) :=
  propext (isLeftLinear_iff r)

/-- A context-free rule is linear if its output contains at most one nonterminal, i.e., it is
either a word of terminals `u` or of the form `u ++ [B] ++ v` for terminal words `u, v`. -/
def IsLinear (r : ContextFreeRule T N) : Prop :=
  (∃ u : List T, r.output = u.map .terminal) ∨
    (∃ (u : List T) (B : N) (v : List T),
      r.output = u.map .terminal ++ [.nonterminal B] ++ v.map .terminal)

/-- Characterization of `ContextFreeRule.IsLinear`. -/
@[simp] theorem isLinear_iff (r : ContextFreeRule T N) :
    r.IsLinear ↔ (∃ u : List T, r.output = u.map .terminal) ∨
      (∃ (u : List T) (B : N) (v : List T),
        r.output = u.map .terminal ++ [.nonterminal B] ++ v.map .terminal) := Iff.rfl

/-- Definitional unfolding of `ContextFreeRule.IsLinear`. -/
theorem isLinear_def (r : ContextFreeRule T N) :
    r.IsLinear = ((∃ u : List T, r.output = u.map .terminal) ∨
      (∃ (u : List T) (B : N) (v : List T),
        r.output = u.map .terminal ++ [.nonterminal B] ++ v.map .terminal)) :=
  propext (isLinear_iff r)

/-- Reversing a rule exchanges right-linearity and left-linearity. -/
theorem reverse_isRightLinear_iff (r : ContextFreeRule T N) :
    r.reverse.IsRightLinear ↔ r.IsLeftLinear := by
  simp only [isRightLinear_iff, isLeftLinear_iff, ContextFreeRule.reverse]
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, B, h⟩)
    · exact Or.inl ⟨a, by simpa using congrArg List.reverse ha⟩
    · exact Or.inr ⟨B, a, by simpa using congrArg List.reverse h⟩
  · rintro (⟨a, ha⟩ | ⟨B, a, h⟩)
    · exact Or.inl ⟨a, by simp [ha]⟩
    · exact Or.inr ⟨a, B, by simp [h]⟩

/-- Reversing a rule exchanges left-linearity and right-linearity. -/
theorem reverse_isLeftLinear_iff (r : ContextFreeRule T N) :
    r.reverse.IsLeftLinear ↔ r.IsRightLinear := by
  rw [← reverse_isRightLinear_iff, ContextFreeRule.reverse_reverse]

/-- Reversing a rule preserves linearity. -/
theorem reverse_isLinear_iff (r : ContextFreeRule T N) :
    r.reverse.IsLinear ↔ r.IsLinear := by
  have hfwd : ∀ r₀ : ContextFreeRule T N, r₀.IsLinear → r₀.reverse.IsLinear := by
    intro r₀ h; rw [isLinear_iff] at h ⊢
    rcases h with ⟨u, hu⟩ | ⟨u, B, v, huv⟩
    · exact Or.inl ⟨u.reverse, by simp [ContextFreeRule.reverse, hu, List.map_reverse]⟩
    · exact Or.inr ⟨v.reverse, B, u.reverse, by
        simp [ContextFreeRule.reverse, huv, List.map_reverse, List.append_assoc]⟩
  exact ⟨fun h => by simpa using hfwd r.reverse h, hfwd r⟩

/-- Every right-linear rule is linear. -/
theorem IsRightLinear.isLinear {r : ContextFreeRule T N} (h : r.IsRightLinear) : r.IsLinear := by
  rw [isRightLinear_iff] at h; rw [isLinear_iff]
  rcases h with ⟨a, ha⟩ | ⟨a, B, h⟩
  · exact Or.inl ⟨[a], by simpa using ha⟩
  · exact Or.inr ⟨[a], B, [], by simpa using h⟩

/-- Every left-linear rule is linear. -/
theorem IsLeftLinear.isLinear {r : ContextFreeRule T N} (h : r.IsLeftLinear) : r.IsLinear := by
  rw [← reverse_isLinear_iff]; exact ((reverse_isRightLinear_iff r).mpr h).isLinear

end ContextFreeRule

/-! ### Grammar-level predicates and basic closure properties -/

namespace ContextFreeGrammar

variable {T : Type*}

/-- A context-free grammar is right-regular if every rule is right-linear. -/
def IsRightRegular (g : ContextFreeGrammar T) : Prop := ∀ r ∈ g.rules, r.IsRightLinear

/-- Characterization of `ContextFreeGrammar.IsRightRegular`. -/
@[simp] theorem isRightRegular_iff (g : ContextFreeGrammar T) :
    g.IsRightRegular ↔ ∀ r ∈ g.rules, r.IsRightLinear := Iff.rfl

/-- Definitional unfolding of `ContextFreeGrammar.IsRightRegular`. -/
theorem isRightRegular_def (g : ContextFreeGrammar T) :
    g.IsRightRegular = ∀ r ∈ g.rules, r.IsRightLinear := propext (isRightRegular_iff g)

/-- A context-free grammar is left-regular if every rule is left-linear. -/
def IsLeftRegular (g : ContextFreeGrammar T) : Prop := ∀ r ∈ g.rules, r.IsLeftLinear

/-- Characterization of `ContextFreeGrammar.IsLeftRegular`. -/
@[simp] theorem isLeftRegular_iff (g : ContextFreeGrammar T) :
    g.IsLeftRegular ↔ ∀ r ∈ g.rules, r.IsLeftLinear := Iff.rfl

/-- Definitional unfolding of `ContextFreeGrammar.IsLeftRegular`. -/
theorem isLeftRegular_def (g : ContextFreeGrammar T) :
    g.IsLeftRegular = ∀ r ∈ g.rules, r.IsLeftLinear := propext (isLeftRegular_iff g)

/-- A context-free grammar is strict linear if every rule is either right-linear or left-linear. -/
def IsStrictLinear (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, r.IsRightLinear ∨ r.IsLeftLinear

/-- Characterization of `ContextFreeGrammar.IsStrictLinear`. -/
@[simp] theorem isStrictLinear_iff (g : ContextFreeGrammar T) :
    g.IsStrictLinear ↔ ∀ r ∈ g.rules, r.IsRightLinear ∨ r.IsLeftLinear := Iff.rfl

/-- Definitional unfolding of `ContextFreeGrammar.IsStrictLinear`. -/
theorem isStrictLinear_def (g : ContextFreeGrammar T) :
    g.IsStrictLinear = ∀ r ∈ g.rules, r.IsRightLinear ∨ r.IsLeftLinear :=
  propext (isStrictLinear_iff g)

/-- A context-free grammar is linear if every rule is linear. -/
def IsLinear (g : ContextFreeGrammar T) : Prop := ∀ r ∈ g.rules, r.IsLinear

/-- Characterization of `ContextFreeGrammar.IsLinear`. -/
@[simp] theorem isLinear_iff (g : ContextFreeGrammar T) :
    g.IsLinear ↔ ∀ r ∈ g.rules, r.IsLinear := Iff.rfl

/-- Definitional unfolding of `ContextFreeGrammar.IsLinear`. -/
theorem isLinear_def (g : ContextFreeGrammar T) :
    g.IsLinear = ∀ r ∈ g.rules, r.IsLinear := propext (isLinear_iff g)

/-- Every right-regular grammar is strict linear. -/
theorem IsRightRegular.isStrictLinear {g : ContextFreeGrammar T} (h : g.IsRightRegular) :
    g.IsStrictLinear := fun r hr => Or.inl (h r hr)

/-- Every left-regular grammar is strict linear. -/
theorem IsLeftRegular.isStrictLinear {g : ContextFreeGrammar T} (h : g.IsLeftRegular) :
    g.IsStrictLinear := fun r hr => Or.inr (h r hr)

/-- Every strict linear grammar is linear. -/
theorem IsStrictLinear.isLinear {g : ContextFreeGrammar T} (h : g.IsStrictLinear) :
    g.IsLinear := fun r hr =>
  (h r hr).elim ContextFreeRule.IsRightLinear.isLinear ContextFreeRule.IsLeftLinear.isLinear

/-- Every right-regular grammar is linear. -/
theorem IsRightRegular.isLinear {g : ContextFreeGrammar T} (h : g.IsRightRegular) :
    g.IsLinear := h.isStrictLinear.isLinear

/-- Every left-regular grammar is linear. -/
theorem IsLeftRegular.isLinear {g : ContextFreeGrammar T} (h : g.IsLeftRegular) :
    g.IsLinear := h.isStrictLinear.isLinear

/-- A strict linear grammar cannot derive the empty word from any nonterminal. -/
theorem IsStrictLinear.nil_notMem_languageAt {g : ContextFreeGrammar T} (h : g.IsStrictLinear)
    (A : g.NT) : [] ∉ g.languageAt A := by
  intro hmem; rw [mem_languageAt_iff, List.map_nil] at hmem
  rcases hmem.eq_or_tail with heq | ⟨_, _, r, hr, hrew⟩
  · exact List.cons_ne_nil _ _ heq.symm
  · obtain ⟨p, q, _, hpq⟩ := hrew.exists_parts
    have hlen := congrArg List.length hpq; simp only [List.length_nil, List.length_append] at hlen
    have hnil : r.output = [] := List.length_eq_zero_iff.mp (by omega)
    rcases h r hr with (⟨a, ha⟩ | ⟨a, B, hB⟩) | (⟨a, ha⟩ | ⟨B, a, hB⟩) <;> simp [hnil] at *

/-- A strict linear grammar cannot generate the empty word. -/
theorem IsStrictLinear.nil_notMem_language {g : ContextFreeGrammar T} (h : g.IsStrictLinear) :
    [] ∉ g.language := h.nil_notMem_languageAt g.initial

/-- A right-regular grammar cannot generate the empty word. -/
theorem IsRightRegular.nil_notMem_language {g : ContextFreeGrammar T} (h : g.IsRightRegular) :
    [] ∉ g.language := h.isStrictLinear.nil_notMem_language

/-- A left-regular grammar cannot generate the empty word. -/
theorem IsLeftRegular.nil_notMem_language {g : ContextFreeGrammar T} (h : g.IsLeftRegular) :
    [] ∉ g.language := h.isStrictLinear.nil_notMem_language

private lemma mem_reverse_rules_iff (g : ContextFreeGrammar T) (r' : ContextFreeRule T g.NT) :
    r' ∈ g.reverse.rules ↔ ∃ r ∈ g.rules, r.reverse = r' := by
  change r' ∈ g.rules.map ⟨ContextFreeRule.reverse, ContextFreeRule.reverse_injective⟩ ↔ _
  rw [Finset.mem_map]; rfl

/-- Reversing a grammar exchanges right-regularity and left-regularity. -/
theorem reverse_isRightRegular_iff (g : ContextFreeGrammar T) :
    g.reverse.IsRightRegular ↔ g.IsLeftRegular := by
  rw [isRightRegular_iff, isLeftRegular_iff]
  exact ⟨fun h r hr => (ContextFreeRule.reverse_isRightLinear_iff r).mp
      (h r.reverse ((mem_reverse_rules_iff g _).mpr ⟨r, hr, rfl⟩)),
    fun h r' hr' => by
      obtain ⟨r, hr, rfl⟩ := (mem_reverse_rules_iff g r').mp hr'
      exact (ContextFreeRule.reverse_isRightLinear_iff r).mpr (h r hr)⟩

/-- Reversing a grammar exchanges left-regularity and right-regularity. -/
theorem reverse_isLeftRegular_iff (g : ContextFreeGrammar T) :
    g.reverse.IsLeftRegular ↔ g.IsRightRegular := by
  rw [← reverse_isRightRegular_iff, ContextFreeGrammar.reverse_reverse]

/-- Reversing a grammar preserves strict linearity. -/
theorem reverse_isStrictLinear_iff (g : ContextFreeGrammar T) :
    g.reverse.IsStrictLinear ↔ g.IsStrictLinear := by
  rw [isStrictLinear_iff, isStrictLinear_iff]
  constructor
  · intro h r hr
    rcases h r.reverse ((mem_reverse_rules_iff g _).mpr ⟨r, hr, rfl⟩) with hrl | hll
    · exact Or.inr ((ContextFreeRule.reverse_isRightLinear_iff r).mp hrl)
    · exact Or.inl ((ContextFreeRule.reverse_isLeftLinear_iff r).mp hll)
  · intro h r' hr'
    obtain ⟨r, hr, rfl⟩ := (mem_reverse_rules_iff g r').mp hr'
    rcases h r hr with hrl | hll
    · exact Or.inr ((ContextFreeRule.reverse_isLeftLinear_iff r).mpr hrl)
    · exact Or.inl ((ContextFreeRule.reverse_isRightLinear_iff r).mpr hll)

/-- Reversing a grammar preserves linearity. -/
theorem reverse_isLinear_iff (g : ContextFreeGrammar T) :
    g.reverse.IsLinear ↔ g.IsLinear := by
  rw [isLinear_iff, isLinear_iff]
  exact ⟨fun h r hr => (ContextFreeRule.reverse_isLinear_iff r).mp
      (h r.reverse ((mem_reverse_rules_iff g _).mpr ⟨r, hr, rfl⟩)),
    fun h r' hr' => by
      obtain ⟨r, hr, rfl⟩ := (mem_reverse_rules_iff g r').mp hr'
      exact (ContextFreeRule.reverse_isLinear_iff r).mpr (h r hr)⟩

private lemma exists_rule_of_mem_shrinkNT_rules {g : ContextFreeGrammar T}
    {r' : ContextFreeRule T g.shrinkNT.NT} (hr' : r' ∈ g.shrinkNT.rules) :
    ∃ (r : ContextFreeRule T g.NT) (_ : r ∈ g.rules)
      (f : Symbol T g.NT → Symbol T g.shrinkNT.NT),
      (∀ a : T, f (.terminal a) = .terminal a) ∧
      (∀ B : g.NT, ∃ B' : g.shrinkNT.NT, f (.nonterminal B) = .nonterminal B') ∧
      r'.output = r.output.map f := by
  let _ : DecidableEq T := Classical.decEq T
  let _ : DecidableEq g.NT := Classical.decEq g.NT
  let r'' : ContextFreeRule T (UsedNT g) := r'
  have hr'' : r'' ∈ (g.shrinkNT.rules : Finset (ContextFreeRule T (UsedNT g))) := hr'
  rcases Finset.mem_image.mp hr'' with ⟨⟨r, hr⟩, _, heq⟩
  let f : Symbol T g.NT → Symbol T (UsedNT g)
    | .terminal a => .terminal a
    | .nonterminal B =>
      @dite _ (B = g.initial ∨ ∃ r₀ ∈ g.rules, B = r₀.input ∨ .nonterminal B ∈ r₀.output)
        (Classical.propDecidable _)
        (fun hB => .nonterminal ⟨B, hB⟩) (fun _ => .nonterminal ⟨g.initial, Or.inl rfl⟩)
  refine ⟨r, hr, f, fun _ => rfl, fun B => ?_, ?_⟩
  · change ∃ B' : UsedNT g,
      @dite _ (B = g.initial ∨ ∃ r₀ ∈ g.rules, B = r₀.input ∨ .nonterminal B ∈ r₀.output)
        (Classical.propDecidable _)
        (fun hB => Symbol.nonterminal ⟨B, hB⟩)
        (fun _ => Symbol.nonterminal ⟨g.initial, Or.inl rfl⟩) = .nonterminal B'
    split_ifs with hB
    · exact ⟨⟨B, hB⟩, rfl⟩
    · exact ⟨⟨g.initial, Or.inl rfl⟩, rfl⟩
  · have hout := congrArg ContextFreeRule.output heq
    rw [← hout]
    apply List.map_congr_left
    intro x _
    cases x with
    | terminal a => rfl
    | nonterminal B =>
      dsimp only [f]
      split_ifs <;> rfl

/-- `shrinkNT` preserves right-regularity. -/
theorem shrinkNT_isRightRegular {g : ContextFreeGrammar T} (hg : g.IsRightRegular) :
    g.shrinkNT.IsRightRegular := by
  intro r' hr'
  obtain ⟨r, hr, f, hterm, hnt, hout⟩ := exists_rule_of_mem_shrinkNT_rules hr'
  rw [ContextFreeRule.isRightLinear_iff, hout]
  rcases hg r hr with ⟨a, ha⟩ | ⟨a, B, hB⟩
  · exact Or.inl ⟨a, by rw [ha, List.map_cons, List.map_nil, hterm]⟩
  · obtain ⟨B', hB'⟩ := hnt B
    exact Or.inr ⟨a, B', by rw [hB, List.map_cons, List.map_cons, List.map_nil, hterm, hB']⟩

/-- `shrinkNT` preserves left-regularity. -/
theorem shrinkNT_isLeftRegular {g : ContextFreeGrammar T} (hg : g.IsLeftRegular) :
    g.shrinkNT.IsLeftRegular := by
  intro r' hr'
  obtain ⟨r, hr, f, hterm, hnt, hout⟩ := exists_rule_of_mem_shrinkNT_rules hr'
  rw [ContextFreeRule.isLeftLinear_iff, hout]
  rcases hg r hr with ⟨a, ha⟩ | ⟨B, a, hB⟩
  · exact Or.inl ⟨a, by rw [ha, List.map_cons, List.map_nil, hterm]⟩
  · obtain ⟨B', hB'⟩ := hnt B
    exact Or.inr ⟨B', a, by rw [hB, List.map_cons, List.map_cons, List.map_nil, hB', hterm]⟩

/-- `shrinkNT` preserves strict linearity. -/
theorem shrinkNT_isStrictLinear {g : ContextFreeGrammar T} (hg : g.IsStrictLinear) :
    g.shrinkNT.IsStrictLinear := by
  intro r' hr'
  obtain ⟨r, hr, f, hterm, hnt, hout⟩ := exists_rule_of_mem_shrinkNT_rules hr'
  rcases hg r hr with (⟨a, ha⟩ | ⟨a, B, hB⟩) | (⟨a, ha⟩ | ⟨B, a, hB⟩)
  · exact Or.inl (Or.inl ⟨a, by rw [hout, ha, List.map_cons, List.map_nil, hterm]⟩)
  · obtain ⟨B', hB'⟩ := hnt B
    exact Or.inl (Or.inr ⟨a, B', by
      rw [hout, hB, List.map_cons, List.map_cons, List.map_nil, hterm, hB']⟩)
  · exact Or.inr (Or.inl ⟨a, by rw [hout, ha, List.map_cons, List.map_nil, hterm]⟩)
  · obtain ⟨B', hB'⟩ := hnt B
    exact Or.inr (Or.inr ⟨B', a, by
      rw [hout, hB, List.map_cons, List.map_cons, List.map_nil, hB', hterm]⟩)

/-- `shrinkNT` preserves linearity. -/
theorem shrinkNT_isLinear {g : ContextFreeGrammar T} (hg : g.IsLinear) :
    g.shrinkNT.IsLinear := by
  intro r' hr'
  obtain ⟨r, hr, f, hterm, hnt, hout⟩ := exists_rule_of_mem_shrinkNT_rules hr'
  have hmap : ∀ u : List T, (u.map Symbol.terminal).map f = u.map Symbol.terminal := by
    intro u
    induction u with
    | nil => rfl
    | cons a us ih => rw [List.map_cons, List.map_cons, hterm, ih, List.map_cons]
  rw [ContextFreeRule.isLinear_iff, hout]
  rcases hg r hr with ⟨u, hu⟩ | ⟨u, B, v, huv⟩
  · exact Or.inl ⟨u, by rw [hu, hmap]⟩
  · obtain ⟨B', hB'⟩ := hnt B
    exact Or.inr ⟨u, B', v, by
      rw [huv, List.map_append, List.map_append, hmap, hmap, List.map_singleton, hB']⟩

end ContextFreeGrammar

/-! ### Private derivation characterization and simulation helpers -/

namespace ContextFreeGrammar

variable {T : Type*}

private lemma derives_of_rule_local {g : ContextFreeGrammar T} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) : g.Derives [.nonterminal r.input] r.output :=
  Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

private lemma not_produces_terminals {g : ContextFreeGrammar T} (u : List T)
    (s : List (Symbol T g.NT)) : ¬ g.Produces (u.map .terminal) s := fun hp => by
  obtain ⟨_, _, hmem⟩ := hp.exists_nonterminal_input_mem; simp at hmem

private lemma derives_terminals_eq {g : ContextFreeGrammar T} {u : List T}
    {s : List (Symbol T g.NT)} (h : g.Derives (u.map .terminal) s) :
    s = u.map .terminal := by
  rcases h.eq_or_head with rfl | ⟨v, hp, _⟩
  · rfl
  · exact (not_produces_terminals u v hp).elim

private lemma map_terminal_injective {N : Type*} {u v : List T}
    (h : (u.map Symbol.terminal : List (Symbol T N)) = v.map Symbol.terminal) : u = v :=
  List.map_injective_iff.mpr (fun _ _ h' => Symbol.terminal.inj h') h

private lemma produces_singleton_nonterminal_iff {g : ContextFreeGrammar T} {A : g.NT}
    {s : List (Symbol T g.NT)} :
    g.Produces [.nonterminal A] s ↔ ∃ r ∈ g.rules, r.input = A ∧ s = r.output := by
  constructor
  · rintro ⟨r, hr, hrew⟩; obtain ⟨p, q, hpq, rfl⟩ := hrew.exists_parts
    have hlen := congrArg List.length hpq
    simp only [List.length_singleton, List.length_append] at hlen
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    have hq : q = [] := List.length_eq_zero_iff.mp (by omega)
    subst hp; subst hq
    simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true,
      Symbol.nonterminal.injEq] at hpq
    exact ⟨r, hr, hpq.symm, by simp⟩
  · rintro ⟨r, hr, rfl, rfl⟩; exact ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

private lemma produces_linear_sentential {g : ContextFreeGrammar T}
    {u v : List T} {A : g.NT} {s' : List (Symbol T g.NT)}
    (hp : g.Produces (u.map .terminal ++ [.nonterminal A] ++ v.map .terminal) s') :
    ∃ r ∈ g.rules, r.input = A ∧ s' = u.map .terminal ++ r.output ++ v.map .terminal := by
  rcases produces_append_iff.mp hp with ⟨s₁, rfl, hp₁⟩ | ⟨s₂, _, hp₂⟩
  · rcases produces_append_iff.mp hp₁ with ⟨s₀, _, hp₀⟩ | ⟨s₂, rfl, hp₂⟩
    · exact (not_produces_terminals u s₀ hp₀).elim
    · obtain ⟨r, hr, hA, rfl⟩ := produces_singleton_nonterminal_iff.mp hp₂
      exact ⟨r, hr, hA, rfl⟩
  · exact (not_produces_terminals v s₂ hp₂).elim

private lemma derives_flatMap {g₁ g₂ : ContextFreeGrammar T}
    (φ : Symbol T g₁.NT → List (Symbol T g₂.NT))
    (hsim : ∀ r ∈ g₁.rules, g₂.Derives (φ (.nonterminal r.input)) (r.output.flatMap φ))
    {u v : List (Symbol T g₁.NT)} (h : g₁.Derives u v) :
    g₂.Derives (u.flatMap φ) (v.flatMap φ) := by
  induction h with
  | refl => exact Derives.refl _
  | tail _ hp ih =>
    rcases hp with ⟨r, hr, hrew⟩; obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
    exact ih.trans (((hsim r hr).append_left (p.flatMap φ)).append_right (q.flatMap φ))

/-- Inductive characterization of derivations in a linear grammar. -/
private inductive LinDeriv (g : ContextFreeGrammar T) : g.NT → List T → Prop
  | term {A : g.NT} {u : List T} :
      ⟨A, u.map .terminal⟩ ∈ g.rules → LinDeriv g A u
  | step {A B : g.NT} {u w v : List T} :
      ⟨A, u.map .terminal ++ [.nonterminal B] ++ v.map .terminal⟩ ∈ g.rules →
      LinDeriv g B w → LinDeriv g A (u ++ w ++ v)

private lemma LinDeriv.mem_languageAt {g : ContextFreeGrammar T} {A : g.NT} {w : List T}
    (h : LinDeriv g A w) : w ∈ g.languageAt A := by
  induction h with
  | term hr => exact derives_of_rule_local hr
  | @step A B u w v hr _ ih =>
    rw [mem_languageAt_iff] at ih ⊢
    have hstep := (ih.append_left (u.map .terminal)).append_right (v.map .terminal)
    simpa [List.map_append, List.append_assoc] using (derives_of_rule_local hr).trans hstep

private lemma derives_linear_aux {g : ContextFreeGrammar T} (hg : g.IsLinear)
    {s : List (Symbol T g.NT)} {w : List T} (h : g.Derives s (w.map .terminal)) :
    ∀ (u v : List T) (A : g.NT),
      s = u.map .terminal ++ [.nonterminal A] ++ v.map .terminal →
      ∃ w' : List T, w = u ++ w' ++ v ∧ LinDeriv g A w' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro u v A hs
    have hmem : Symbol.nonterminal A ∈ (w.map Symbol.terminal : List (Symbol T g.NT)) := by
      rw [hs]; simp
    simp at hmem
  | @head s₁ s₂ hp hrest ih =>
    intro u v A hs; subst hs
    obtain ⟨r, hr, hA, rfl⟩ := produces_linear_sentential hp
    rcases hg r hr with ⟨u₁, hu₁⟩ | ⟨u₁, B, v₁, huv₁⟩
    · have hform : u.map .terminal ++ r.output ++ v.map .terminal =
          (u ++ u₁ ++ v).map .terminal := by simp [hu₁, List.map_append, List.append_assoc]
      rw [hform] at hrest
      refine ⟨u₁, map_terminal_injective (derives_terminals_eq hrest), LinDeriv.term ?_⟩
      cases r; simp only at hA hu₁; subst hA; subst hu₁; exact hr
    · have hform : u.map .terminal ++ r.output ++ v.map .terminal =
          (u ++ u₁).map .terminal ++ [.nonterminal B] ++ (v₁ ++ v).map .terminal := by
        simp [huv₁, List.map_append, List.append_assoc]
      obtain ⟨w', hw', hd⟩ := ih (u ++ u₁) (v₁ ++ v) B hform
      refine ⟨u₁ ++ w' ++ v₁, by simpa [List.append_assoc] using hw', LinDeriv.step ?_ hd⟩
      cases r; simp only at hA huv₁; subst hA; subst huv₁; exact hr

private lemma mem_languageAt_iff_linDeriv {g : ContextFreeGrammar T} (hg : g.IsLinear)
    (A : g.NT) (w : List T) : w ∈ g.languageAt A ↔ LinDeriv g A w := by
  constructor
  · intro hw; rw [mem_languageAt_iff] at hw
    obtain ⟨w', hw', hd⟩ := derives_linear_aux hg hw [] [] A (by simp)
    rw [List.nil_append, List.append_nil] at hw'; exact hw' ▸ hd
  · exact LinDeriv.mem_languageAt

/-! ### Strict linear normal form for `[]`-free linear grammars -/

/-- Extract the unique linear decomposition of a symbol list when it contains at most one
nonterminal. -/
private def splitLinearList {N : Type*} :
    List (Symbol T N) → Option (List T × Option (N × List T))
  | [] => some ([], none)
  | .terminal a :: xs =>
    match splitLinearList xs with | none => none | some (u, rest) => some (a :: u, rest)
  | .nonterminal B :: xs =>
    match splitLinearList xs with | some (v, none) => some ([], some (B, v)) | _ => none

private lemma splitLinearList_map_terminal {N : Type*} (u : List T) :
    splitLinearList (N := N) (u.map .terminal) = some (u, none) := by
  induction u with | nil => rfl | cons a us ih => simp [splitLinearList, ih]

private lemma splitLinearList_linear {N : Type*} (u : List T) (B : N) (v : List T) :
    splitLinearList (u.map .terminal ++ [.nonterminal B] ++ v.map .terminal) =
      some (u, some (B, v)) := by
  induction u with
  | nil => simp [splitLinearList, splitLinearList_map_terminal]
  | cons a us ih =>
    rw [List.map_cons, List.cons_append, List.cons_append, splitLinearList, ih]

private lemma eq_map_terminal_of_splitLinearList_none {N : Type*} {s : List (Symbol T N)}
    {u : List T} (h : splitLinearList s = some (u, none)) : s = u.map .terminal := by
  induction s generalizing u with
  | nil =>
    simp only [splitLinearList, Option.some.injEq, Prod.mk.injEq, and_true] at h
    rw [← h]; rfl
  | cons x xs ih =>
    cases x with
    | terminal a =>
      simp only [splitLinearList] at h
      cases hxs : splitLinearList xs with
      | none => rw [hxs] at h; cases h
      | some p =>
        rw [hxs] at h; rcases p with ⟨u', r⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        simp [ih hxs]
    | nonterminal B =>
      simp only [splitLinearList] at h
      cases hxs : splitLinearList xs with
      | none => rw [hxs] at h; cases h
      | some p => rw [hxs] at h; rcases p with ⟨v, r⟩; cases r <;> simp at h

private lemma eq_of_splitLinearList_some_some {N : Type*} {s : List (Symbol T N)}
    {u v : List T} {B : N} (h : splitLinearList s = some (u, some (B, v))) :
    s = u.map .terminal ++ [.nonterminal B] ++ v.map .terminal := by
  induction s generalizing u v B with
  | nil => simp [splitLinearList] at h
  | cons x xs ih =>
    cases x with
    | terminal a =>
      simp only [splitLinearList] at h
      cases hxs : splitLinearList xs with
      | none => rw [hxs] at h; cases h
      | some p =>
        rw [hxs] at h; rcases p with ⟨u', rest⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        simp [ih hxs]
    | nonterminal C =>
      simp only [splitLinearList] at h
      cases hxs : splitLinearList xs with
      | none => rw [hxs] at h; cases h
      | some p =>
        rw [hxs] at h; rcases p with ⟨v', rest⟩
        cases rest with
        | none =>
          simp only [Option.some.injEq, Prod.mk.injEq, Option.some.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩; simp [eq_map_terminal_of_splitLinearList_none hxs]
        | some _ => simp at h

/-- Step 1: Eliminate empty-output rules from a linear grammar, preserving all nonempty words. -/
private lemma exists_linear_noNil (g : ContextFreeGrammar T) (hg : g.IsLinear)
    (hne : [] ∉ g.language) :
    ∃ g₁ : ContextFreeGrammar T,
      g₁.IsLinear ∧ (∀ r ∈ g₁.rules, r.output ≠ []) ∧ g₁.language = g.language := by
  classical
  let shortcut : ContextFreeRule T g.NT → Finset (ContextFreeRule T g.NT) := fun r =>
    match splitLinearList r.output with
    | some (u, some (B, v)) =>
      if [] ∈ g.languageAt B ∧ u ++ v ≠ [] then {⟨r.input, (u ++ v).map .terminal⟩} else ∅
    | _ => ∅
  let g₁ : ContextFreeGrammar T :=
    { NT := g.NT
      initial := g.initial
      rules := g.rules.filter (fun r => r.output ≠ []) ∪ g.rules.biUnion shortcut }
  have hmem_g₁ : ∀ r : ContextFreeRule T g.NT,
      r ∈ g₁.rules ↔ (r ∈ g.rules ∧ r.output ≠ []) ∨
        ∃ (u v : List T) (B : g.NT),
          ⟨r.input, u.map .terminal ++ [.nonterminal B] ++ v.map .terminal⟩ ∈ g.rules ∧
          [] ∈ g.languageAt B ∧ u ++ v ≠ [] ∧ r.output = (u ++ v).map .terminal := by
    intro r; simp only [g₁, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨r₀, hr₀, hr⟩)
      · exact Or.inl h
      · right; dsimp only [shortcut] at hr
        cases hsp : splitLinearList r₀.output with
        | none => rw [hsp] at hr; simp at hr
        | some p =>
          rw [hsp] at hr; rcases p with ⟨u, rest⟩
          cases rest with
          | none => simp at hr
          | some q =>
            rcases q with ⟨B, v⟩; dsimp only at hr
            split_ifs at hr with hcond
            · simp only [Finset.mem_singleton] at hr; subst hr
              have hout := eq_of_splitLinearList_some_some hsp
              refine ⟨u, v, B, ?_, hcond.1, hcond.2, rfl⟩
              cases r₀; simp only at hout; subst hout; exact hr₀
            · simp at hr
    · rintro (h | ⟨u, v, B, hr₀, hnull, huv, hout⟩)
      · exact Or.inl h
      · right
        refine ⟨⟨r.input, u.map .terminal ++ [.nonterminal B] ++ v.map .terminal⟩, hr₀, ?_⟩
        dsimp only [shortcut]; rw [splitLinearList_linear]; dsimp only
        rw [ite_eq_left_iff.mpr (fun h => (h ⟨hnull, huv⟩).elim), Finset.mem_singleton]
        cases r; simp only at hout; subst hout; rfl
  have hg₁_lin : g₁.IsLinear := fun r hr => by
    rcases (hmem_g₁ r).mp hr with ⟨hr₀, _⟩ | ⟨u, v, _, _, _, _, hout⟩
    · exact hg r hr₀
    · exact Or.inl ⟨u ++ v, hout⟩
  have hg₁_noNil : ∀ r ∈ g₁.rules, r.output ≠ [] := fun r hr => by
    rcases (hmem_g₁ r).mp hr with ⟨_, hne'⟩ | ⟨u, v, _, _, _, huv, hout⟩
    · exact hne'
    · rw [hout]; simp only [ne_eq, List.map_eq_nil_iff]; exact huv
  have hfwd : ∀ {A : g₁.NT} {w : List T}, LinDeriv g₁ A w → w ∈ g.languageAt A ∧ w ≠ [] := by
    intro A w hd
    induction hd with
    | @term A u hr =>
      rcases (hmem_g₁ _).mp hr with ⟨hr₀, hne'⟩ | ⟨u₁, v₁, B, hr₀, hnull, huv, hout⟩
      · exact ⟨(LinDeriv.term hr₀).mem_languageAt, fun hu => hne' (by simp [hu])⟩
      · have hu : u = u₁ ++ v₁ := map_terminal_injective hout; subst hu
        have hB := (mem_languageAt_iff_linDeriv hg B []).mp hnull
        exact ⟨by simpa using (LinDeriv.step hr₀ hB).mem_languageAt, huv⟩
    | @step A B u w' v hr _ ih =>
      rcases (hmem_g₁ _).mp hr with ⟨hr₀, _⟩ | ⟨u₁, v₁, _, _, _, _, hout⟩
      · refine ⟨(LinDeriv.step hr₀
          ((mem_languageAt_iff_linDeriv hg B w').mp ih.1)).mem_languageAt, ?_⟩
        intro heq; simp only [List.append_eq_nil_iff] at heq; exact ih.2 heq.1.2
      · exfalso
        have hmem : Symbol.nonterminal B ∈
            ((u₁ ++ v₁).map Symbol.terminal : List (Symbol T g.NT)) := by rw [← hout]; simp
        simp at hmem
  have hbwd : ∀ {A : g.NT} {w : List T}, LinDeriv g A w → w ≠ [] → LinDeriv g₁ A w := by
    intro A w hd
    induction hd with
    | @term A u hr =>
      intro hwne
      exact LinDeriv.term ((hmem_g₁ _).mpr (Or.inl ⟨hr, fun hu => hwne (by simpa using hu)⟩))
    | @step A B u w' v hr hdB ih =>
      intro hwne
      by_cases hw' : w' = []
      · subst hw'
        have huv : u ++ v ≠ [] := by simpa using hwne
        have hrule : ⟨A, (u ++ v).map .terminal⟩ ∈ g₁.rules :=
          (hmem_g₁ _).mpr (Or.inr ⟨u, v, B, hr, hdB.mem_languageAt, huv, rfl⟩)
        simpa using LinDeriv.term hrule
      · exact LinDeriv.step ((hmem_g₁ _).mpr (Or.inl ⟨hr, by simp⟩)) (ih hw')
  refine ⟨g₁, hg₁_lin, hg₁_noNil, ?_⟩
  ext w; rw [language_eq_languageAt_initial, language_eq_languageAt_initial]
  exact ⟨fun hw => (hfwd ((mem_languageAt_iff_linDeriv hg₁_lin g₁.initial w).mp hw)).1,
    fun hw => (hbwd ((mem_languageAt_iff_linDeriv hg g.initial w).mp hw)
      (fun h => hne (h ▸ hw))).mem_languageAt⟩

/-- Step 2: Eliminate unit rules `A → [B]` from a `[]`-free linear grammar. -/
private lemma exists_linear_noNil_noUnit (g₁ : ContextFreeGrammar T)
    (hg₁ : g₁.IsLinear) (hne₁ : ∀ r ∈ g₁.rules, r.output ≠ []) :
    ∃ g₂ : ContextFreeGrammar T,
      g₂.IsLinear ∧ (∀ r ∈ g₂.rules, r.output ≠ []) ∧
      (∀ r ∈ g₂.rules, ∀ B : g₂.NT, r.output ≠ [.nonterminal B]) ∧
      g₂.language = g₁.language := by
  classical
  let UnitStep : g₁.NT → g₁.NT → Prop := fun A B => ⟨A, [.nonterminal B]⟩ ∈ g₁.rules
  let UnitReach : g₁.NT → g₁.NT → Prop := Relation.ReflTransGen UnitStep
  let inputs : Finset g₁.NT := g₁.rules.image ContextFreeRule.input
  have hreach_in : ∀ {A B : g₁.NT}, UnitReach A B → B ∈ inputs → A ∈ inputs := by
    intro A B h hB
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => exact hB
    | @head A C hAC _ _ => exact Finset.mem_image.mpr ⟨_, hAC, rfl⟩
  let g₂ : ContextFreeGrammar T :=
    { NT := g₁.NT
      initial := g₁.initial
      rules := ((inputs ×ˢ g₁.rules).filter fun p =>
        UnitReach p.1 p.2.input ∧ ¬ ∃ B : g₁.NT, p.2.output = [.nonterminal B]).image
        fun p => ⟨p.1, p.2.output⟩ }
  have hmem_g₂ : ∀ r : ContextFreeRule T g₁.NT,
      r ∈ g₂.rules ↔ (∃ r₀ ∈ g₁.rules, UnitReach r.input r₀.input ∧
        (¬ ∃ B : g₁.NT, r₀.output = [.nonterminal B]) ∧ r.output = r₀.output) := by
    intro r
    simp only [g₂, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨A, r₀, ⟨⟨_, hr₀⟩, hreach, hnu⟩, heq⟩; cases heq; exact ⟨r₀, hr₀, hreach, hnu, rfl⟩
    · rintro ⟨r₀, hr₀, hreach, hnu, hout⟩
      refine ⟨r.input, r₀, ⟨⟨hreach_in hreach (Finset.mem_image.mpr ⟨r₀, hr₀, rfl⟩), hr₀⟩,
        hreach, hnu⟩, ?_⟩
      cases r; simp only at hout; subst hout; rfl
  have hg₂_lin : g₂.IsLinear := fun r hr => by
    obtain ⟨r₀, hr₀, _, _, hout⟩ := (hmem_g₂ r).mp hr
    rw [ContextFreeRule.isLinear_iff, hout]; exact hg₁ r₀ hr₀
  have hg₂_noNil : ∀ r ∈ g₂.rules, r.output ≠ [] := fun r hr => by
    obtain ⟨r₀, hr₀, _, _, hout⟩ := (hmem_g₂ r).mp hr; rw [hout]; exact hne₁ r₀ hr₀
  have hg₂_noUnit : ∀ r ∈ g₂.rules, ∀ B : g₂.NT, r.output ≠ [.nonterminal B] := fun r hr B => by
    obtain ⟨r₀, _, _, hnu, hout⟩ := (hmem_g₂ r).mp hr; rw [hout]; exact fun h => hnu ⟨B, h⟩
  have hunit_derives : ∀ {A B : g₁.NT}, UnitReach A B →
      g₁.Derives [.nonterminal A] [.nonterminal B] := by
    intro A B h; induction h with
    | refl => exact Derives.refl _
    | tail _ hstep ih => exact ih.trans (derives_of_rule_local hstep)
  have hlang : g₂.language = g₁.language := by
    ext w; rw [language_eq_languageAt_initial, language_eq_languageAt_initial]
    constructor
    · intro hw; rw [mem_languageAt_iff] at hw ⊢
      have hsim := derives_flatMap (g₁ := g₂) (g₂ := g₁) (fun x => [x]) (fun r hr => ?_) hw
      · simpa using hsim
      · obtain ⟨r₀, hr₀, hreach, _, hout⟩ := (hmem_g₂ r).mp hr
        simpa [hout] using (hunit_derives hreach).trans (derives_of_rule_local hr₀)
    · intro hw
      have haux : ∀ {B : g₁.NT} {w' : List T}, LinDeriv g₁ B w' →
          ∀ A : g₁.NT, UnitReach A B → LinDeriv g₂ A w' := by
        intro B w' hd; induction hd with
        | @term B u hr =>
          intro A hreach
          refine LinDeriv.term ((hmem_g₂ _).mpr ⟨⟨B, u.map .terminal⟩, hr, hreach, ?_, rfl⟩)
          rintro ⟨C, hC⟩; dsimp only at hC
          have hmem : Symbol.nonterminal C ∈ (u.map Symbol.terminal : List (Symbol T g₁.NT)) := by
            rw [hC]; simp
          simp at hmem
        | @step B C u w' v hr _ ih =>
          intro A hreach
          by_cases huv : u = [] ∧ v = []
          · rcases huv with ⟨rfl, rfl⟩
            simp only [List.map_nil, List.nil_append, List.append_nil] at hr ⊢
            exact ih A (Relation.ReflTransGen.tail hreach hr)
          · have hnu : ¬ ∃ D : g₁.NT,
                u.map Symbol.terminal ++ [Symbol.nonterminal C] ++ v.map Symbol.terminal =
                  [Symbol.nonterminal D] := by
              rintro ⟨D, hD⟩; have hlen := congrArg List.length hD
              simp only [List.length_append, List.length_map, List.length_singleton] at hlen
              exact huv ⟨List.length_eq_zero_iff.mp (by omega),
                List.length_eq_zero_iff.mp (by omega)⟩
            exact LinDeriv.step ((hmem_g₂ _).mpr ⟨_, hr, hreach, hnu, rfl⟩)
              (ih C Relation.ReflTransGen.refl)
      exact (haux ((mem_languageAt_iff_linDeriv hg₁ g₁.initial w).mp hw)
        g₁.initial Relation.ReflTransGen.refl).mem_languageAt
  exact ⟨g₂, hg₂_lin, hg₂_noNil, hg₂_noUnit, hlang⟩

/-- Potential measuring the total length of rules not yet in strict linear form. -/
private noncomputable def nonStrictWeight (g : ContextFreeGrammar T) : ℕ := by
  classical
  exact ∑ r ∈ g.rules, if r.IsRightLinear ∨ r.IsLeftLinear then 0 else r.output.length

private def liftOptSym {N : Type*} : Symbol T N → Symbol T (Option N)
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (some A)

private lemma liftOptSym_inj {N : Type*} :
    Function.Injective (liftOptSym (T := T) (N := N)) := by
  intro x y h; cases x <;> cases y <;> simp_all [liftOptSym]

/-- Single peeling step: split one non-strict-linear rule of a `[]`-free, unit-free linear grammar
by introducing one fresh nonterminal `none : Option g.NT`, strictly decreasing `nonStrictWeight`. -/
private lemma peel_one_nonStrictRule (g : ContextFreeGrammar T)
    (hg : g.IsLinear) (hne : ∀ r ∈ g.rules, r.output ≠ [])
    (hnu : ∀ r ∈ g.rules, ∀ B : g.NT, r.output ≠ [.nonterminal B])
    {r₀ : ContextFreeRule T g.NT} (hr₀ : r₀ ∈ g.rules)
    (hnot : ¬ (r₀.IsRightLinear ∨ r₀.IsLeftLinear)) :
    ∃ g' : ContextFreeGrammar T,
      g'.IsLinear ∧ (∀ r ∈ g'.rules, r.output ≠ []) ∧
      (∀ r ∈ g'.rules, ∀ B : g'.NT, r.output ≠ [.nonterminal B]) ∧
      g'.language = g.language ∧ nonStrictWeight g' < nonStrictWeight g := by
  classical
  let liftRule (r : ContextFreeRule T g.NT) : ContextFreeRule T (Option g.NT) :=
    ⟨some r.input, r.output.map liftOptSym⟩
  have hmap_term : ∀ u : List T,
      (u.map Symbol.terminal).map (liftOptSym (N := g.NT)) = u.map Symbol.terminal := by
    intro u; induction u with | nil => rfl | cons a us ih => simp [liftOptSym, ih]
  have hlift_inj : Function.Injective liftRule := by
    intro r₁ r₂ h
    have hi := congrArg ContextFreeRule.input h; have ho := congrArg ContextFreeRule.output h
    simp only [liftRule, Option.some.injEq] at hi ho
    cases r₁; cases r₂; simp only [ContextFreeRule.mk.injEq] at hi ho ⊢
    exact ⟨hi, List.map_injective_iff.mpr liftOptSym_inj ho⟩
  have hlift_rl : ∀ r : ContextFreeRule T g.NT, (liftRule r).IsRightLinear ↔ r.IsRightLinear := by
    intro r; simp only [ContextFreeRule.isRightLinear_iff, liftRule]
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, B, hB⟩)
      · rcases hout : r.output with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> simp [hout] at ha
        cases x <;> simp [liftOptSym] at ha; exact Or.inl ⟨_, rfl⟩
      · rcases hout : r.output with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> simp [hout] at hB
        cases x <;> cases y <;> simp [liftOptSym] at hB; exact Or.inr ⟨_, _, rfl⟩
    · rintro (⟨a, ha⟩ | ⟨a, B, hB⟩)
      · exact Or.inl ⟨a, by simp [ha, liftOptSym]⟩
      · exact Or.inr ⟨a, some B, by simp [hB, liftOptSym]⟩
  have hlift_ll : ∀ r : ContextFreeRule T g.NT, (liftRule r).IsLeftLinear ↔ r.IsLeftLinear := by
    intro r
    have hrev : (liftRule r).reverse = liftRule r.reverse := by
      simp [liftRule, ContextFreeRule.reverse, List.map_reverse]
    rw [← ContextFreeRule.reverse_isRightLinear_iff, hrev, hlift_rl,
      ContextFreeRule.reverse_isRightLinear_iff]
  have hlift_lin : ∀ r : ContextFreeRule T g.NT, r.IsLinear → (liftRule r).IsLinear := fun r h => by
    rcases h with ⟨u, hu⟩ | ⟨u, B, v, huv⟩
    · exact Or.inl ⟨u, by simp [liftRule, hu, hmap_term]⟩
    · exact Or.inr ⟨u, some B, v, by simp [liftRule, huv, List.map_append, hmap_term, liftOptSym]⟩
  have hdecomp : ∃ (r₁ : ContextFreeRule T (Option g.NT)) (s' : List (Symbol T g.NT)),
      r₁.input = some r₀.input ∧ (r₁.IsRightLinear ∨ r₁.IsLeftLinear) ∧
      ((∃ a : T, r₁.output = [.terminal a, .nonterminal none] ∧ r₀.output = [.terminal a] ++ s') ∨
       (∃ a : T, r₁.output = [.nonterminal none, .terminal a] ∧ r₀.output = s' ++ [.terminal a])) ∧
      (⟨none, s'.map liftOptSym⟩ : ContextFreeRule T (Option g.NT)).IsLinear ∧
      s' ≠ [] ∧ (∀ B : g.NT, s' ≠ [.nonterminal B]) ∧ s'.length < r₀.output.length := by
    rcases hg r₀ hr₀ with ⟨u, hu⟩ | ⟨u, B, v, huv⟩
    · cases u with
      | nil => exact (hne r₀ hr₀ (by simp [hu])).elim
      | cons a u' =>
        have hu' : u' ≠ [] := fun h => by
          subst h; exact hnot (Or.inl (Or.inl ⟨a, by simpa using hu⟩))
        refine ⟨⟨some r₀.input, [.terminal a, .nonterminal none]⟩, u'.map .terminal,
          rfl, Or.inl (Or.inr ⟨a, none, rfl⟩), Or.inl ⟨a, rfl, by simpa using hu⟩,
          Or.inl ⟨u', by simp [hmap_term]⟩, by simp [hu'], ?_, by simp [hu]⟩
        intro C hC
        have hmem : Symbol.nonterminal C ∈ (u'.map Symbol.terminal : List (Symbol T g.NT)) := by
          rw [hC]; simp
        simp at hmem
    · cases u with
      | cons a u' =>
        have huv' : u' ≠ [] ∨ v ≠ [] := by
          by_contra h; push Not at h
          exact hnot (Or.inl (Or.inr ⟨a, B, by simpa [h.1, h.2] using huv⟩))
        let s' : List (Symbol T g.NT) := u'.map .terminal ++ [.nonterminal B] ++ v.map .terminal
        refine ⟨⟨some r₀.input, [.terminal a, .nonterminal none]⟩, s',
          rfl, Or.inl (Or.inr ⟨a, none, rfl⟩),
          Or.inl ⟨a, rfl, by simpa [s', List.append_assoc] using huv⟩,
          Or.inr ⟨u', some B, v, by simp [s', List.map_append, hmap_term, liftOptSym]⟩,
          by simp [s'], ?_, by simp [s', huv]⟩
        intro C hC; have hlen := congrArg List.length hC
        simp only [s', List.length_append, List.length_map, List.length_singleton] at hlen
        rcases huv' with h1 | h2
        · have := List.length_pos_iff.mpr h1; omega
        · have := List.length_pos_iff.mpr h2; omega
      | nil =>
        have hv : v ≠ [] := fun h => by subst h; exact hnu r₀ hr₀ B (by simpa using huv)
        rcases List.eq_nil_or_concat v with rfl | ⟨v', a, rfl⟩
        · exact (hv rfl).elim
        · have hv' : v' ≠ [] := fun h => by
            subst h; exact hnot (Or.inr (Or.inr ⟨B, a, by simpa using huv⟩))
          let s' : List (Symbol T g.NT) := [.nonterminal B] ++ v'.map .terminal
          refine ⟨⟨some r₀.input, [.nonterminal none, .terminal a]⟩, s',
            rfl, Or.inr (Or.inr ⟨none, a, rfl⟩),
            Or.inr ⟨a, rfl, by simpa [s', List.map_append, List.append_assoc] using huv⟩,
            Or.inr ⟨[], some B, v', by simp [s', hmap_term, liftOptSym]⟩,
            by simp [s'], ?_, by simp [s', huv]⟩
          intro C hC; have hlen := congrArg List.length hC
          simp only [s', List.length_append, List.length_map, List.length_singleton] at hlen
          have := List.length_pos_iff.mpr hv'; omega
  obtain ⟨r₁, s', hr₁_in, hr₁_strict, hr₁_eq, hr₂_lin, hs'_ne, hs'_nu, hs'_lt⟩ := hdecomp
  let r₂ : ContextFreeRule T (Option g.NT) := ⟨none, s'.map liftOptSym⟩
  let lifted := (g.rules.erase r₀).image liftRule
  let g' : ContextFreeGrammar T :=
    { NT := Option g.NT, initial := some g.initial, rules := insert r₁ (insert r₂ lifted) }
  have hg'_lin : g'.IsLinear := fun r hr => by
    simp only [g', Finset.mem_insert, lifted, Finset.mem_image, Finset.mem_erase] at hr
    rcases hr with h1 | h2 | ⟨r₃, ⟨_, hr₃⟩, h3⟩
    · rw [h1]; exact hr₁_strict.elim ContextFreeRule.IsRightLinear.isLinear
        ContextFreeRule.IsLeftLinear.isLinear
    · rw [h2]; exact hr₂_lin
    · rw [← h3]; exact hlift_lin r₃ (hg r₃ hr₃)
  have hg'_noNil : ∀ r ∈ g'.rules, r.output ≠ [] := fun r hr => by
    simp only [g', Finset.mem_insert, lifted, Finset.mem_image, Finset.mem_erase] at hr
    rcases hr with h1 | h2 | ⟨r₃, ⟨_, hr₃⟩, h3⟩
    · rw [h1]; rcases hr₁_eq with ⟨_, ha, _⟩ | ⟨_, ha, _⟩ <;> simp [ha]
    · rw [h2]; simp [r₂, hs'_ne]
    · rw [← h3]; simp [liftRule, hne r₃ hr₃]
  have hg'_noUnit : ∀ r ∈ g'.rules, ∀ B : g'.NT, r.output ≠ [.nonterminal B] := fun r hr B => by
    simp only [g', Finset.mem_insert, lifted, Finset.mem_image, Finset.mem_erase] at hr
    rcases hr with h1 | h2 | ⟨r₃, ⟨_, hr₃⟩, h3⟩
    · rw [h1]; rcases hr₁_eq with ⟨_, ha, _⟩ | ⟨_, ha, _⟩ <;> simp [ha]
    · rw [h2]; intro h
      rcases hs : s' with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp [r₂, hs] at h
      · cases x with
        | terminal _ => simp [r₂, hs, liftOptSym] at h
        | nonterminal C => exact hs'_nu C hs
      · simp [r₂, hs] at h
    · rw [← h3]; intro h
      rcases hout : r₃.output with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp [liftRule, hout] at h
      · cases x with
        | terminal _ => simp [liftRule, hout, liftOptSym] at h
        | nonterminal C => exact hnu r₃ hr₃ C hout
      · simp [liftRule, hout] at h
  have hlang : g'.language = g.language := by
    ext w; rw [mem_language_iff, mem_language_iff]
    constructor
    · intro hw
      let φ : Symbol T (Option g.NT) → List (Symbol T g.NT)
        | .terminal a => [.terminal a]
        | .nonterminal (some A) => [.nonterminal A]
        | .nonterminal none => s'
      have hflat_lift : ∀ s : List (Symbol T g.NT), (s.map liftOptSym).flatMap φ = s := by
        intro s
        induction s with | nil => rfl | cons x xs ih => cases x <;> simp [liftOptSym, φ, ih]
      have hflat_term : ∀ u : List T,
          (u.map Symbol.terminal).flatMap φ = u.map Symbol.terminal := by
        intro u; induction u with | nil => rfl | cons a ws ih => simp [φ, ih]
      have hsim := derives_flatMap (g₁ := g') (g₂ := g) φ (fun r hr => ?_) hw
      · simpa [g', φ, hflat_term] using hsim
      · simp only [g', Finset.mem_insert, lifted, Finset.mem_image, Finset.mem_erase] at hr
        rcases hr with h1 | h2 | ⟨r₃, ⟨_, hr₃⟩, h3⟩
        · rw [h1, hr₁_in]
          rcases hr₁_eq with ⟨_, ha, h0⟩ | ⟨_, ha, h0⟩ <;>
            · simp only [φ, ha, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← h0]
              exact derives_of_rule_local hr₀
        · rw [h2]; simp only [r₂, φ, hflat_lift]; exact Derives.refl s'
        · rw [← h3]; simp only [liftRule, φ, hflat_lift]; exact derives_of_rule_local hr₃
    · intro hw
      have hflat_id : ∀ s : List (Symbol T g.NT),
          s.flatMap (fun x => [liftOptSym x]) = s.map liftOptSym := by
        intro s; induction s with | nil => rfl | cons x xs ih => simp [ih]
      have hsim := derives_flatMap (g₁ := g) (g₂ := g') (fun x => [liftOptSym x])
        (fun r hr => ?_) hw
      · rw [hflat_id, hflat_id, hmap_term] at hsim
        simpa [g', liftOptSym] using hsim
      · rw [hflat_id]
        by_cases hrr : r = r₀
        · rw [hrr]
          have hd₁ : g'.Derives [.nonterminal (some r₀.input)] r₁.output := by
            rw [← hr₁_in]
            exact derives_of_rule_local (g := g') (r := r₁) (Finset.mem_insert_self r₁ _)
          have hd₂ : g'.Derives [.nonterminal none] (s'.map liftOptSym) :=
            derives_of_rule_local (g := g') (r := r₂)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self r₂ _))
          rcases hr₁_eq with ⟨a, ha, h0⟩ | ⟨a, ha, h0⟩
          · rw [ha] at hd₁; simpa [liftOptSym, h0] using hd₁.trans (hd₂.append_left [.terminal a])
          · rw [ha] at hd₁; simpa [liftOptSym, h0] using hd₁.trans (hd₂.append_right [.terminal a])
        · have hmem : liftRule r ∈ g'.rules := by
            simp only [g', Finset.mem_insert, lifted, Finset.mem_image, Finset.mem_erase]
            exact Or.inr (Or.inr ⟨r, ⟨hrr, hr⟩, rfl⟩)
          simpa [liftOptSym, liftRule] using derives_of_rule_local hmem
  have hwt_lt : nonStrictWeight g' < nonStrictWeight g := by
    let wfn {N : Type} (r : ContextFreeRule T N) : ℕ :=
      if r.IsRightLinear ∨ r.IsLeftLinear then 0 else r.output.length
    have hsum_ins : ∀ (f : ContextFreeRule T (Option g.NT) → ℕ)
        (x : ContextFreeRule T (Option g.NT)) (s : Finset (ContextFreeRule T (Option g.NT))),
        ∑ y ∈ insert x s, f y ≤ f x + ∑ y ∈ s, f y := fun f x s => by
      by_cases hx : x ∈ s
      · rw [Finset.insert_eq_of_mem hx]; omega
      · rw [Finset.sum_insert hx]
    have h1 : nonStrictWeight g' ≤ wfn r₁ + wfn r₂ + ∑ r ∈ lifted, wfn r := by
      have ha := hsum_ins wfn r₁ (insert r₂ lifted); have hb := hsum_ins wfn r₂ lifted
      dsimp only [nonStrictWeight, g', wfn] at ha hb ⊢; omega
    have hwr1 : wfn r₁ = 0 := ite_eq_left_iff.mpr (fun h => (h hr₁_strict).elim)
    have hwr2 : wfn r₂ ≤ s'.length := by dsimp only [wfn, r₂]; split_ifs <;> simp
    have hlifted : ∑ r ∈ lifted, wfn r = ∑ r ∈ g.rules.erase r₀, wfn r := by
      rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
      exact Finset.sum_congr rfl fun r _ => by
        simp only [wfn, hlift_rl, hlift_ll, liftRule, List.length_map]
    have hsplit_g : nonStrictWeight g = r₀.output.length + ∑ r ∈ g.rules.erase r₀, wfn r := by
      dsimp only [nonStrictWeight, wfn]
      rw [← Finset.add_sum_erase _ _ hr₀, ite_eq_right_iff.mpr (fun h => (hnot h).elim)]
    omega
  exact ⟨g', hg'_lin, hg'_noNil, hg'_noUnit, hlang, hwt_lt⟩

/-- Step 3: Factor every non-empty, unit-free linear grammar into a strict linear grammar by
strong induction on `nonStrictWeight`. -/
private lemma exists_strictLinear_of_noNil_noUnit (g₂ : ContextFreeGrammar T)
    (hg₂ : g₂.IsLinear) (hne₂ : ∀ r ∈ g₂.rules, r.output ≠ [])
    (hnu₂ : ∀ r ∈ g₂.rules, ∀ B : g₂.NT, r.output ≠ [.nonterminal B]) :
    ∃ g₃ : ContextFreeGrammar T, g₃.IsStrictLinear ∧ g₃.language = g₂.language := by
  have hrec : ∀ k : ℕ, ∀ g : ContextFreeGrammar T,
      nonStrictWeight g ≤ k → g.IsLinear → (∀ r ∈ g.rules, r.output ≠ []) →
      (∀ r ∈ g.rules, ∀ B : g.NT, r.output ≠ [.nonterminal B]) →
      ∃ g' : ContextFreeGrammar T, g'.IsStrictLinear ∧ g'.language = g.language := by
    intro k; induction k with
    | zero =>
      intro g hle hg hne _
      refine ⟨g, fun r hr => ?_, rfl⟩
      by_contra hnot
      have h0 : nonStrictWeight g = 0 := Nat.le_zero.mp hle
      have hpos : 0 < r.output.length := List.length_pos_iff.mpr (hne r hr)
      have hterm : r.output.length ≤ nonStrictWeight g := by
        classical
        have hsum := Finset.add_sum_erase g.rules
          (fun r => if r.IsRightLinear ∨ r.IsLeftLinear then 0 else r.output.length) hr
        rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)] at hsum
        dsimp only [nonStrictWeight]
        omega
      omega
    | succ k ih =>
      intro g hle hg hne hnu
      by_cases hstrict : g.IsStrictLinear
      · exact ⟨g, hstrict, rfl⟩
      · rw [isStrictLinear_iff] at hstrict; push Not at hstrict
        obtain ⟨r₀, hr₀, hnot⟩ := hstrict
        obtain ⟨g', hg', hne', hnu', hlang', hlt⟩ :=
          peel_one_nonStrictRule g hg hne hnu hr₀ (not_or.mpr hnot)
        obtain ⟨g₃, hstrict₃, hlang₃⟩ := ih g' (by omega) hg' hne' hnu'
        exact ⟨g₃, hstrict₃, hlang₃.trans hlang'⟩
  exact hrec (nonStrictWeight g₂) g₂ le_rfl hg₂ hne₂ hnu₂

/-- Every linear grammar whose language does not contain `[]` is equivalent to a strict linear
grammar with finitely many nonterminals. -/
theorem exists_isStrictLinear_of_isLinear {g : ContextFreeGrammar T} (hg : g.IsLinear)
    (hne : [] ∉ g.language) :
    ∃ g' : ContextFreeGrammar T,
      Nonempty (Fintype g'.NT) ∧ g'.IsStrictLinear ∧ g'.language = g.language := by
  obtain ⟨g₁, hg₁_lin, hg₁_noNil, hg₁_lang⟩ := exists_linear_noNil g hg hne
  obtain ⟨g₂, hg₂_lin, hg₂_noNil, hg₂_noUnit, hg₂_lang⟩ :=
    exists_linear_noNil_noUnit g₁ hg₁_lin hg₁_noNil
  obtain ⟨g₃, hg₃_strict, hg₃_lang⟩ :=
    exists_strictLinear_of_noNil_noUnit g₂ hg₂_lin hg₂_noNil hg₂_noUnit
  refine ⟨g₃.shrinkNT, ⟨(inferInstance : Fintype (UsedNT g₃))⟩,
    shrinkNT_isStrictLinear hg₃_strict, ?_⟩
  rw [shrinkNT_language, hg₃_lang, hg₂_lang, hg₁_lang]

end ContextFreeGrammar

/-! ### Language-level linearity and equivalence with strict linear grammars -/

namespace Language

variable {T : Type*}

/-- A language is linear if it is generated by some linear context-free grammar. -/
def IsLinear (L : Language T) : Prop :=
  ∃ g : ContextFreeGrammar T, g.IsLinear ∧ g.language = L

/-- Characterization of `Language.IsLinear`. -/
@[simp] theorem isLinear_iff (L : Language T) :
    L.IsLinear ↔ ∃ g : ContextFreeGrammar T, g.IsLinear ∧ g.language = L := Iff.rfl

/-- Definitional unfolding of `Language.IsLinear`. -/
theorem isLinear_def (L : Language T) :
    L.IsLinear = ∃ g : ContextFreeGrammar T, g.IsLinear ∧ g.language = L :=
  propext (isLinear_iff L)

/-- Every linear language is context-free. -/
theorem IsLinear.isContextFree {L : Language T} (hL : L.IsLinear) : L.IsContextFree := by
  obtain ⟨g, _, rfl⟩ := hL; exact ⟨g, rfl⟩

/-- Linear languages are closed under reversal. -/
theorem IsLinear.reverse {L : Language T} (hL : L.IsLinear) : L.reverse.IsLinear := by
  obtain ⟨g, hg, rfl⟩ := hL
  exact ⟨g.reverse, (ContextFreeGrammar.reverse_isLinear_iff g).mpr hg,
    ContextFreeGrammar.language_reverse⟩

/-- A language is linear if and only if its reversal is linear. -/
theorem isLinear_reverse_iff {L : Language T} : L.reverse.IsLinear ↔ L.IsLinear :=
  ⟨fun h => by simpa using h.reverse, IsLinear.reverse⟩

/-- A language is linear and excludes `[]` if and only if it is generated by a strict linear
grammar with finitely many nonterminals. -/
theorem isLinear_and_nil_notMem_iff_exists_isStrictLinear {L : Language T} :
    (L.IsLinear ∧ [] ∉ L) ↔
      ∃ g : ContextFreeGrammar T,
        Nonempty (Fintype g.NT) ∧ g.IsStrictLinear ∧ g.language = L := by
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, hne⟩
    exact ContextFreeGrammar.exists_isStrictLinear_of_isLinear hg hne
  · rintro ⟨g, _, hstrict, rfl⟩
    exact ⟨⟨g, hstrict.isLinear, rfl⟩, hstrict.nil_notMem_language⟩

end Language

/-! ### Regular languages and right- or left-regular grammars -/

namespace ContextFreeGrammar

variable {T : Type*}

private lemma mem_languageAt_rightRegular_cons_iff {g : ContextFreeGrammar T}
    (hg : g.IsRightRegular) (A : g.NT) (a : T) (w : List T) :
    a :: w ∈ g.languageAt A ↔
      (w = [] ∧ ⟨A, [.terminal a]⟩ ∈ g.rules) ∨
      (∃ B : g.NT, ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules ∧ w ∈ g.languageAt B) := by
  have hlin : g.IsLinear := hg.isLinear
  constructor
  · intro hw
    have hd := (mem_languageAt_iff_linDeriv hlin A (a :: w)).mp hw
    generalize hw_eq : a :: w = w₀ at hd
    cases hd with
    | @term _ u hr =>
      subst hw_eq
      rcases hg _ hr with ⟨b, hb⟩ | ⟨b, B, hB⟩
      · dsimp only at hb
        have heq : a :: w = [b] := map_terminal_injective (N := g.NT) (by simpa using hb)
        simp only [List.cons.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, hr⟩
      · dsimp only at hB
        exfalso
        have hmem : Symbol.nonterminal B ∈
            ((a :: w).map Symbol.terminal : List (Symbol T g.NT)) := by rw [hB]; simp
        simp at hmem
    | @step _ B u w' v hr hdB =>
      rcases hg _ hr with ⟨b, hb⟩ | ⟨b, C, hC⟩
      · dsimp only at hb
        exfalso
        have hmem : Symbol.nonterminal B ∈ ([Symbol.terminal b] : List (Symbol T g.NT)) := by
          rw [← hb]; simp
        simp at hmem
      · dsimp only at hC
        have hsp := congrArg splitLinearList hC; rw [splitLinearList_linear] at hsp
        have hrhs : splitLinearList ([Symbol.terminal b, Symbol.nonterminal C]) =
            some ([b], some (C, [])) := rfl
        rw [hrhs] at hsp; simp only [Option.some.injEq, Prod.mk.injEq] at hsp
        rcases hsp with ⟨rfl, rfl, rfl⟩
        simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hw_eq
        rcases hw_eq with ⟨rfl, rfl⟩
        exact Or.inr ⟨B, by simpa using hr, hdB.mem_languageAt⟩
  · rintro (⟨rfl, hr⟩ | ⟨B, hr, hw⟩)
    · exact mem_languageAt_of_terminal_rule hr
    · rw [mem_languageAt_iff] at hw ⊢
      simpa using (derives_of_rule_local hr).trans (hw.append_left [.terminal a])

/-- Every right-regular context-free grammar generates a regular language. -/
theorem IsRightRegular.isRegular {g : ContextFreeGrammar T} (hg : g.IsRightRegular) :
    g.language.IsRegular := by
  classical
  let g₀ := g.shrinkNT
  have hg₀ : g₀.IsRightRegular := shrinkNT_isRightRegular hg
  let M : NFA T (Option g₀.NT) :=
    { step := fun s a => match s with
        | none => ∅
        | some A =>
          { t | (t = none ∧ ⟨A, [.terminal a]⟩ ∈ g₀.rules) ∨
                (∃ B : g₀.NT, t = some B ∧ ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g₀.rules) }
      start := {some g₀.initial}
      accept := {none} }
  have hnone : ∀ w : List T, w ∈ M.acceptsFrom {none} ↔ w = [] := by
    intro w; cases w with
    | nil => simp [M, NFA.nil_mem_acceptsFrom]
    | cons a ws =>
      rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton]
      change ws ∈ M.acceptsFrom ∅ ↔ a :: ws = []
      constructor
      · intro hw; rw [NFA.mem_acceptsFrom] at hw
        obtain ⟨_, _, hs⟩ := hw; rw [NFA.mem_evalFrom_iff_exists] at hs
        obtain ⟨_, ht, _⟩ := hs; exact False.elim ht
      · intro h; cases h
  have hacc : ∀ (w : List T) (A : g₀.NT), w ∈ M.acceptsFrom {some A} ↔ w ∈ g₀.languageAt A := by
    intro w; induction w with
    | nil =>
      intro A
      have hne : [] ∉ g₀.languageAt A := hg₀.isStrictLinear.nil_notMem_languageAt A
      simp [M, NFA.nil_mem_acceptsFrom, hne]
    | cons a ws ih =>
      intro A
      rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, NFA.mem_acceptsFrom,
        mem_languageAt_rightRegular_cons_iff hg₀]
      constructor
      · rintro ⟨q, hq_acc, hq_eval⟩
        rw [NFA.mem_evalFrom_iff_exists] at hq_eval
        obtain ⟨t, ht_step, hq_t⟩ := hq_eval
        have hws : ws ∈ M.acceptsFrom {t} := NFA.mem_acceptsFrom.mpr ⟨q, hq_acc, hq_t⟩
        rcases ht_step with ⟨rfl, hr⟩ | ⟨B, rfl, hr⟩
        · exact Or.inl ⟨(hnone ws).mp hws, hr⟩
        · exact Or.inr ⟨B, hr, (ih B).mp hws⟩
      · rintro (⟨rfl, hr⟩ | ⟨B, hr, hws⟩)
        · refine ⟨none, rfl, NFA.mem_evalFrom_iff_exists.mpr ⟨none, Or.inl ⟨rfl, hr⟩, ?_⟩⟩
          simp [NFA.evalFrom_nil]
        · obtain ⟨q, hq_acc, hq_eval⟩ := NFA.mem_acceptsFrom.mp ((ih B).mpr hws)
          exact ⟨q, hq_acc, NFA.mem_evalFrom_iff_exists.mpr ⟨some B, Or.inr ⟨B, rfl, hr⟩, hq_eval⟩⟩
  have hM : M.accepts = g.language := by
    ext w
    rw [NFA.accepts_eq_acceptsFrom_start, ← shrinkNT_language g, language_eq_languageAt_initial]
    exact hacc w g₀.initial
  let _ : Fintype g₀.NT := (inferInstance : Fintype (UsedNT g))
  refine ⟨Set (Option g₀.NT), inferInstance, M.toDFA, ?_⟩
  rw [NFA.toDFA_correct, hM]

/-- Every left-regular context-free grammar generates a regular language. -/
theorem IsLeftRegular.isRegular {g : ContextFreeGrammar T} (hg : g.IsLeftRegular) :
    g.language.IsRegular := by
  have hrev : g.reverse.language.IsRegular := ((reverse_isRightRegular_iff g).mpr hg).isRegular
  rw [language_reverse] at hrev; exact hrev.of_reverse

end ContextFreeGrammar

namespace Language

variable {T : Type*}

/-- Every regular language over a finite alphabet that excludes `[]` is generated by a
right-regular grammar with finitely many nonterminals. -/
theorem IsRegular.exists_isRightRegular [Finite T] {L : Language T} (hL : L.IsRegular)
    (hne : [] ∉ L) :
    ∃ g : ContextFreeGrammar T,
      Nonempty (Fintype g.NT) ∧ g.IsRightRegular ∧ g.language = L := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  obtain ⟨σ, hfin, M, rfl⟩ := hL
  let g : ContextFreeGrammar T :=
    { NT := σ
      initial := M.start
      rules :=
        ((Finset.univ : Finset σ) ×ˢ (Finset.univ : Finset T)).image
          (fun p => ⟨p.1, [.terminal p.2, .nonterminal (M.step p.1 p.2)]⟩) ∪
        (((Finset.univ : Finset σ) ×ˢ (Finset.univ : Finset T)).filter
          (fun p => M.step p.1 p.2 ∈ M.accept)).image
          (fun p => ⟨p.1, [.terminal p.2]⟩) }
  have hrr : g.IsRightRegular := fun r hr => by
    simp only [g, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Prod.exists] at hr
    rcases hr with ⟨q, a, rfl⟩ | ⟨q, a, _, rfl⟩
    · exact Or.inr ⟨a, M.step q a, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
  have hmem_term : ∀ (q : σ) (a : T), ⟨q, [.terminal a]⟩ ∈ g.rules ↔ M.step q a ∈ M.accept := by
    intro q a; simp [g]
  have hmem_step : ∀ (q B : σ) (a : T),
      ⟨q, [.terminal a, .nonterminal B]⟩ ∈ g.rules ↔ B = M.step q a := by
    intro q B a; simp [g, eq_comm]
  have hat : ∀ (w : List T) (q : σ), w ∈ g.languageAt q ↔ w ≠ [] ∧ w ∈ M.acceptsFrom q := by
    intro w; induction w with
    | nil => intro q; simp [hrr.isStrictLinear.nil_notMem_languageAt q]
    | cons a ws ih =>
      intro q
      rw [ContextFreeGrammar.mem_languageAt_rightRegular_cons_iff hrr]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, hmem_term, hmem_step,
        exists_eq_left, DFA.mem_acceptsFrom, DFA.evalFrom_cons]
      cases ws with
      | nil => simp [hrr.isStrictLinear.nil_notMem_languageAt, DFA.evalFrom_nil]
      | cons b ws' =>
        have ih' := ih (M.step q a)
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, DFA.mem_acceptsFrom] at ih'
        simp [ih']
  refine ⟨g, ⟨hfin⟩, hrr, ?_⟩
  ext w; rw [ContextFreeGrammar.language_eq_languageAt_initial, hat w M.start]
  exact ⟨And.right, fun hw => ⟨fun h => hne (h ▸ hw), hw⟩⟩

/-- Every regular language over a finite alphabet that excludes `[]` is generated by a
left-regular grammar with finitely many nonterminals. -/
theorem IsRegular.exists_isLeftRegular [Finite T] {L : Language T} (hL : L.IsRegular)
    (hne : [] ∉ L) :
    ∃ g : ContextFreeGrammar T,
      Nonempty (Fintype g.NT) ∧ g.IsLeftRegular ∧ g.language = L := by
  have hne' : [] ∉ L.reverse := by simpa [Language.mem_reverse] using hne
  obtain ⟨g, hf, hrr, hlang⟩ := hL.reverse.exists_isRightRegular hne'
  refine ⟨g.reverse, hf, (ContextFreeGrammar.reverse_isLeftRegular_iff g).mpr hrr, ?_⟩
  rw [ContextFreeGrammar.language_reverse, hlang, Language.reverse_reverse]

/-- Over a finite alphabet, a language is regular and excludes `[]` if and only if it is
generated by a right-regular grammar with finitely many nonterminals. -/
theorem isRegular_and_nil_notMem_iff_exists_isRightRegular [Finite T] {L : Language T} :
    (L.IsRegular ∧ [] ∉ L) ↔
      ∃ g : ContextFreeGrammar T,
        Nonempty (Fintype g.NT) ∧ g.IsRightRegular ∧ g.language = L :=
  ⟨fun ⟨hL, hne⟩ => hL.exists_isRightRegular hne,
    fun ⟨_, _, hrr, hlang⟩ => hlang ▸ ⟨hrr.isRegular, hrr.nil_notMem_language⟩⟩

/-- Over a finite alphabet, a language is regular and excludes `[]` if and only if it is
generated by a left-regular grammar with finitely many nonterminals. -/
theorem isRegular_and_nil_notMem_iff_exists_isLeftRegular [Finite T] {L : Language T} :
    (L.IsRegular ∧ [] ∉ L) ↔
      ∃ g : ContextFreeGrammar T,
        Nonempty (Fintype g.NT) ∧ g.IsLeftRegular ∧ g.language = L :=
  ⟨fun ⟨hL, hne⟩ => hL.exists_isLeftRegular hne,
    fun ⟨_, _, hlr, hlang⟩ => hlang ▸ ⟨hlr.isRegular, hlr.nil_notMem_language⟩⟩

/-- Every regular language over a finite alphabet is linear. -/
theorem IsRegular.isLinear [Finite T] {L : Language T} (hL : L.IsRegular) : L.IsLinear := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  obtain ⟨σ, _, M, rfl⟩ := hL
  let g : ContextFreeGrammar T :=
    { NT := σ
      initial := M.start
      rules :=
        ((Finset.univ : Finset σ) ×ˢ (Finset.univ : Finset T)).image
          (fun p => ⟨p.1, [.terminal p.2, .nonterminal (M.step p.1 p.2)]⟩) ∪
        ((Finset.univ : Finset σ).filter (fun q => q ∈ M.accept)).image (fun q => ⟨q, []⟩) }
  have hlin : g.IsLinear := fun r hr => by
    simp only [g, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Prod.exists] at hr
    rcases hr with ⟨q, a, rfl⟩ | ⟨q, _, rfl⟩
    · exact Or.inr ⟨[a], M.step q a, [], rfl⟩
    · exact Or.inl ⟨[], rfl⟩
  have hbwd : ∀ {q : g.NT} {w : List T},
      ContextFreeGrammar.LinDeriv g q w → w ∈ M.acceptsFrom q := by
    intro q w hd
    induction hd with
    | @term q u hr =>
      simp only [g, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, Prod.exists] at hr
      rcases hr with ⟨q', a, heq⟩ | ⟨q', hacc, heq⟩
      · have hout := congrArg ContextFreeRule.output heq
        dsimp only at hout
        have hmem : Symbol.nonterminal (M.step q' a) ∈
            (u.map Symbol.terminal : List (Symbol T σ)) := by rw [← hout]; simp
        simp at hmem
      · have hinp := congrArg ContextFreeRule.input heq
        have hout := congrArg ContextFreeRule.output heq
        simp only at hinp hout; subst hinp
        have hu : u = [] := by simpa using hout.symm
        subst hu; simpa [DFA.mem_acceptsFrom, DFA.evalFrom_nil] using hacc
    | @step q B u w' v hr _ ih =>
      simp only [g, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, Prod.exists] at hr
      rcases hr with ⟨q', a, heq⟩ | ⟨_, _, heq⟩
      · have hinp := congrArg ContextFreeRule.input heq
        have hout := congrArg ContextFreeRule.output heq
        simp only at hinp hout; subst hinp
        have hsp := congrArg ContextFreeGrammar.splitLinearList hout
        rw [ContextFreeGrammar.splitLinearList_linear] at hsp
        have hstep_sp : ContextFreeGrammar.splitLinearList
            ([Symbol.terminal a, Symbol.nonterminal (M.step q' a)]) =
            some ([a], some (M.step q' a, [])) := rfl
        rw [hstep_sp] at hsp; simp only [Option.some.injEq, Prod.mk.injEq] at hsp
        rcases hsp with ⟨rfl, rfl, rfl⟩
        simpa [DFA.mem_acceptsFrom, DFA.evalFrom_cons] using ih
      · have hout := congrArg ContextFreeRule.output heq; simp at hout
  have hfwd : ∀ (w : List T) (q : σ), w ∈ M.acceptsFrom q → w ∈ g.languageAt q := by
    intro w; induction w with
    | nil =>
      intro q hacc; rw [DFA.mem_acceptsFrom, DFA.evalFrom_nil] at hacc
      have hr : (⟨q, [].map Symbol.terminal⟩ : ContextFreeRule T g.NT) ∈ g.rules := by
        simp only [g, List.map_nil, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨q, hacc, rfl⟩
      exact (ContextFreeGrammar.LinDeriv.term hr).mem_languageAt
    | cons a ws ih =>
      intro q hacc; rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons] at hacc
      have hws := ih (M.step q a) hacc
      have hr : (⟨q, [a].map Symbol.terminal ++ [.nonterminal (M.step q a)] ++
          [].map Symbol.terminal⟩ : ContextFreeRule T g.NT) ∈ g.rules := by
        simp only [g, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.append_nil, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and, Prod.exists]
        exact Or.inl ⟨q, a, rfl⟩
      simpa using (ContextFreeGrammar.LinDeriv.step hr
        ((ContextFreeGrammar.mem_languageAt_iff_linDeriv hlin (M.step q a) ws).mp
          hws)).mem_languageAt
  refine ⟨g, hlin, ?_⟩
  ext w; rw [ContextFreeGrammar.language_eq_languageAt_initial]
  exact ⟨fun hw => hbwd ((ContextFreeGrammar.mem_languageAt_iff_linDeriv hlin M.start w).mp hw),
    hfwd w M.start⟩

end Language

/-! ### Concrete non-vacuity and sharpness witnesses -/

namespace ContextFreeGrammar

/-- A strict linear grammar over `Bool` generating `{ false^n ++ true^n | n ≥ 1 }`, using both a
right-linear rule `0 → [false, 1]` and a left-linear rule `1 → [0, true]`. -/
@[expose, reducible] def anbnStrictLinearGrammar : ContextFreeGrammar Bool where
  NT := Fin 2
  initial := 0
  rules :=
    { ⟨0, [.terminal false, .nonterminal 1]⟩,
      ⟨1, [.nonterminal 0, .terminal true]⟩,
      ⟨1, [.terminal true]⟩ }

/-- `anbnStrictLinearGrammar` is strict linear. -/
theorem anbnStrictLinearGrammar_isStrictLinear : anbnStrictLinearGrammar.IsStrictLinear := by
  intro r hr
  dsimp only [anbnStrictLinearGrammar] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl (Or.inr ⟨false, 1, rfl⟩)
  · exact Or.inr (Or.inr ⟨0, true, rfl⟩)
  · exact Or.inl (Or.inl ⟨true, rfl⟩)

/-- `anbnStrictLinearGrammar` is not right-regular (it contains a non-right-linear rule). -/
theorem anbnStrictLinearGrammar_not_isRightRegular : ¬ anbnStrictLinearGrammar.IsRightRegular := by
  intro h
  have hmem : (⟨1, [.nonterminal 0, .terminal true]⟩ : ContextFreeRule Bool (Fin 2)) ∈
      anbnStrictLinearGrammar.rules := by simp [anbnStrictLinearGrammar]
  rcases h _ hmem with ⟨a, ha⟩ | ⟨a, B, hB⟩ <;> simp at *

/-- `anbnStrictLinearGrammar` is not left-regular (it contains a non-left-linear rule). -/
theorem anbnStrictLinearGrammar_not_isLeftRegular : ¬ anbnStrictLinearGrammar.IsLeftRegular := by
  intro h
  have hmem : (⟨0, [.terminal false, .nonterminal 1]⟩ : ContextFreeRule Bool (Fin 2)) ∈
      anbnStrictLinearGrammar.rules := by simp [anbnStrictLinearGrammar]
  rcases h _ hmem with ⟨a, ha⟩ | ⟨B, a, hB⟩ <;> simp at *

/-- For every `n ≥ 1`, `false^n ++ true^n` belongs to the language of
`anbnStrictLinearGrammar`. -/
theorem anbnStrictLinearGrammar_mem_replicate (n : ℕ) (hn : 1 ≤ n) :
    List.replicate n false ++ List.replicate n true ∈ anbnStrictLinearGrammar.language := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have hr0 : (⟨0, [.terminal false, .nonterminal 1]⟩ : ContextFreeRule Bool (Fin 2)) ∈
      anbnStrictLinearGrammar.rules := by simp [anbnStrictLinearGrammar]
  have hr1 : (⟨1, [.nonterminal 0, .terminal true]⟩ : ContextFreeRule Bool (Fin 2)) ∈
      anbnStrictLinearGrammar.rules := by simp [anbnStrictLinearGrammar]
  have hr2 : (⟨1, [.terminal true]⟩ : ContextFreeRule Bool (Fin 2)) ∈
      anbnStrictLinearGrammar.rules := by simp [anbnStrictLinearGrammar]
  induction k with
  | zero =>
    have h1 : [true] ∈ anbnStrictLinearGrammar.languageAt (1 : Fin 2) :=
      mem_languageAt_of_terminal_rule hr2
    rw [language_eq_languageAt_initial, mem_languageAt_iff]
    simpa [anbnStrictLinearGrammar] using
      (derives_of_rule_local hr0).trans (h1.append_left [.terminal false])
  | succ k ih =>
    rw [language_eq_languageAt_initial, mem_languageAt_iff] at ih ⊢
    have hstep1 : anbnStrictLinearGrammar.Derives [.nonterminal (1 : Fin 2)]
        ((List.replicate (k + 1) false ++ List.replicate (k + 1) true).map .terminal ++
          [.terminal true]) :=
      (derives_of_rule_local hr1).trans (ih.append_right [.terminal true])
    have hstep0 : anbnStrictLinearGrammar.Derives [.nonterminal (0 : Fin 2)]
        ([.terminal false] ++
          ((List.replicate (k + 1) false ++ List.replicate (k + 1) true).map .terminal ++
            [.terminal true])) :=
      (derives_of_rule_local hr0).trans (hstep1.append_left [.terminal false])
    have hrep : List.replicate (k + 2) false ++ List.replicate (k + 2) true =
        false :: (List.replicate (k + 1) false ++ List.replicate (k + 1) true ++ [true]) := by
      have ht : List.replicate (k + 2) true = List.replicate (k + 1) true ++ [true] :=
        List.replicate_succ'
      rw [List.replicate_succ, ht, List.cons_append, List.append_assoc]
    rw [hrep]
    simpa [anbnStrictLinearGrammar, List.map_append, List.append_assoc] using hstep0

/-- A concrete right-regular grammar over `Bool` generating `{ true^n | n ≥ 1 }`. -/
@[expose, reducible] def oneOrMoreTrueGrammar : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules := { ⟨(), [.terminal true]⟩, ⟨(), [.terminal true, .nonterminal ()]⟩ }

/-- `oneOrMoreTrueGrammar` is right-regular. -/
theorem oneOrMoreTrueGrammar_isRightRegular : oneOrMoreTrueGrammar.IsRightRegular := by
  intro r hr
  dsimp only [oneOrMoreTrueGrammar] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨true, rfl⟩
  · exact Or.inr ⟨true, (), rfl⟩

/-- `oneOrMoreTrueGrammar` generates a regular language containing `[true]`. -/
theorem oneOrMoreTrueGrammar_isRegular_and_mem :
    oneOrMoreTrueGrammar.language.IsRegular ∧ [true] ∈ oneOrMoreTrueGrammar.language := by
  refine ⟨oneOrMoreTrueGrammar_isRightRegular.isRegular, ?_⟩
  have hr : (⟨(), [.terminal true]⟩ : ContextFreeRule Bool Unit) ∈
      oneOrMoreTrueGrammar.rules := by simp [oneOrMoreTrueGrammar]
  exact mem_languageAt_of_terminal_rule hr

/-- Sharpness of the `[] ∉ L` hypothesis: the singleton empty-word language `({[]} : Language Bool)`
is regular (and hence linear), yet no strict linear (in particular no right-regular or
left-regular) grammar generates it. -/
theorem nilLanguage_isRegular_and_not_exists_isStrictLinear :
    ({[]} : Language Bool).IsRegular ∧
    ({[]} : Language Bool).IsLinear ∧
    ¬ ∃ g : ContextFreeGrammar Bool, g.IsStrictLinear ∧ g.language = {[]} := by
  let M : DFA Bool Bool := { step := fun _ _ => false, start := true, accept := {true} }
  have hM : M.accepts = ({[]} : Language Bool) := by
    ext w; cases w with
    | nil =>
      change [] ∈ M.accepts ↔ [] ∈ ({[]} : Set (List Bool))
      simp [M, DFA.mem_accepts, DFA.eval_nil]
    | cons a ws =>
      have hfalse : ∀ u : List Bool, M.evalFrom false u = false := by
        intro u; induction u with
        | nil => rfl
        | cons _ _ ih => simpa [DFA.evalFrom_cons, M] using ih
      change a :: ws ∈ M.accepts ↔ a :: ws ∈ ({[]} : Set (List Bool))
      simp [M, DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, hfalse]
  have hreg : ({[]} : Language Bool).IsRegular := ⟨Bool, inferInstance, M, hM⟩
  refine ⟨hreg, hreg.isLinear, ?_⟩
  rintro ⟨g, hstrict, hlang⟩
  have hmem : [] ∈ g.language := by rw [hlang]; exact Set.mem_singleton []
  exact hstrict.nil_notMem_language hmem

end ContextFreeGrammar
