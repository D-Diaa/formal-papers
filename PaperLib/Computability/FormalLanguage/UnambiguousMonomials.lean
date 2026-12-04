module

public import Mathlib.Computability.Language
public import PaperLib.Computability.FormalLanguage.ParikhGroup
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.List.Basic

/-!
# Unambiguous Monomials and District Group Monomials

This module defines subalphabet star languages $B^*$, group languages restricted to subalphabets,
unambiguous monomial expressions $A_0^* a_1 A_1^* \cdots a_k A_k^*$, and unambiguous district
group monomial expressions $K_0 a_1 K_1 \cdots a_k K_k$, together with their languages,
unambiguity predicates, and pivoted concatenation combinators, under standard Lean axioms.

## Main definitions

* `PaperLib.Language.subalphabetStar`: the language $B^* = \{w \in \alpha^* \mid \forall a \in w,\,
  a \in B\}$ of words over a subalphabet $B \subseteq \alpha$.
* `PaperLib.Language.IsGroupLanguageOn`: group languages supported on a subalphabet
  $B \subseteq \alpha$.
* `PaperLib.Language.DistrictGroupMonomial`: formal expressions $K_0 a_1 K_1 \cdots a_k K_k$ whose
  factors $K_i$ are group languages on subalphabets $A_i$, with `.language`, `.IsUnambiguous`,
  and `.concatPivot`.
* `PaperLib.Language.Monomial`: formal monomial expressions $A_0^* a_1 A_1^* \cdots a_k A_k^*$,
  with `.language`, `.IsUnambiguous`, `.concatPivot`, and embedding `.toDistrictGroupMonomial`.

## Main results

* `PaperLib.Language.isGroupLanguageOn_subalphabetStar`: every subalphabet star $B^*$ is a group
  language on $B$.
* `PaperLib.Language.DistrictGroupMonomial.IsUnambiguous.concatPivot`: pivoted concatenation
  under a unique-split hypothesis preserves unambiguity of district group monomials.
* `PaperLib.Language.Monomial.toDistrictGroupMonomial_language` and
  `PaperLib.Language.Monomial.toDistrictGroupMonomial_isUnambiguous`: every (unambiguous) monomial
  embeds as an (unambiguous) district group monomial with the same language.

## References

* M. P. Schützenberger, "Sur le produit de concaténation non ambigu", *Semigroup Forum* 13 (1976),
  47--75, doi:10.1007/BF02194922.
* P. Tesson and D. Thérien, "Diamonds are forever: the variety DA", in *Semigroups, Algorithms,
  Automata and Languages*, World Scientific, 2002, 475--499, doi:10.1142/9789812776884_0020.
* P. Tesson and D. Thérien, "Complete classifications for the communication complexity of regular
  languages", *Theory of Computing Systems* 38(2) (2005), 135--159,
  doi:10.1007/s00224-004-1190-z.

## Tags

unambiguous monomial, district group monomial, unambiguous concatenation, formal languages
-/

public section

namespace PaperLib

namespace Language

section Subalphabet

variable {α : Type*}

/-- The language $B^*$ of all words over `α` whose letters all belong to `B : Set α`. -/
@[expose] def subalphabetStar (B : Set α) : _root_.Language α :=
  {w : List α | ∀ a ∈ w, a ∈ B}

/-- Membership in `subalphabetStar B` means every letter of `w` lies in `B`. -/
theorem mem_subalphabetStar_iff {B : Set α} {w : List α} :
    w ∈ subalphabetStar B ↔ ∀ a ∈ w, a ∈ B :=
  Iff.rfl

@[simp]
theorem nil_mem_subalphabetStar (B : Set α) : [] ∈ subalphabetStar B :=
  fun _ h ↦ absurd h List.not_mem_nil

/-- A single-letter word `[a]` belongs to `subalphabetStar B` iff `a ∈ B`. -/
theorem singleton_mem_subalphabetStar_iff {B : Set α} {a : α} :
    [a] ∈ subalphabetStar B ↔ a ∈ B := by
  change (∀ x ∈ [a], x ∈ B) ↔ a ∈ B
  simp

@[simp]
theorem cons_mem_subalphabetStar_iff {B : Set α} {a : α} {w : List α} :
    a :: w ∈ subalphabetStar B ↔ a ∈ B ∧ w ∈ subalphabetStar B := by
  change (∀ x ∈ a :: w, x ∈ B) ↔ a ∈ B ∧ ∀ x ∈ w, x ∈ B
  simp

@[simp]
theorem append_mem_subalphabetStar_iff {B : Set α} {u v : List α} :
    u ++ v ∈ subalphabetStar B ↔ u ∈ subalphabetStar B ∧ v ∈ subalphabetStar B := by
  change (∀ x ∈ u ++ v, x ∈ B) ↔ (∀ x ∈ u, x ∈ B) ∧ ∀ x ∈ v, x ∈ B
  simp only [List.mem_append]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩,
    fun ⟨hu, hv⟩ a ha ↦ ha.elim (hu a) (hv a)⟩

/-- `subalphabetStar B` equals the Kleene star of the singleton-letter language `{[a] | a ∈ B}`. -/
theorem subalphabetStar_eq_kstar (B : Set α) :
    subalphabetStar B =
      KStar.kstar (α := _root_.Language α) {w : List α | ∃ a ∈ B, w = [a]} := by
  ext w
  refine Iff.trans ?_ (_root_.Language.mem_kstar (l :=
    ({w : List α | ∃ a ∈ B, w = [a]} : _root_.Language α))).symm
  constructor
  · intro hw
    refine ⟨w.map (fun a ↦ [a]), by
      induction w with
      | nil => rfl
      | cons a w ih => exact congrArg (a :: ·) (ih (cons_mem_subalphabetStar_iff.mp hw).2), ?_⟩
    intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact ⟨a, hw a ha, rfl⟩
  · rintro ⟨L, rfl, hL⟩ a ha
    obtain ⟨u, huL, hau⟩ := List.mem_flatten.mp ha
    obtain ⟨b, hbB, rfl⟩ := hL u huL
    simpa using (List.mem_singleton.mp hau) ▸ hbB

/-- Canonical lift of a word `w ∈ subalphabetStar B` to a word over the subtype `B`. -/
@[expose] def liftSubalphabet {B : Set α} : (w : List α) → w ∈ subalphabetStar B → List B
  | [], _ => []
  | a :: w, hw =>
    ⟨a, (cons_mem_subalphabetStar_iff.mp hw).1⟩ ::
      liftSubalphabet w (cons_mem_subalphabetStar_iff.mp hw).2

@[simp]
theorem liftSubalphabet_nil {B : Set α} (h : ([] : List α) ∈ subalphabetStar B) :
    liftSubalphabet [] h = [] :=
  rfl

@[simp]
theorem liftSubalphabet_cons {B : Set α} (a : α) (w : List α)
    (h : a :: w ∈ subalphabetStar B) :
    liftSubalphabet (a :: w) h =
      ⟨a, (cons_mem_subalphabetStar_iff.mp h).1⟩ ::
        liftSubalphabet w (cons_mem_subalphabetStar_iff.mp h).2 :=
  rfl

/-- Projecting `liftSubalphabet w hw` back along `Subtype.val` recovers `w`. -/
theorem map_val_liftSubalphabet {B : Set α} (w : List α) (hw : w ∈ subalphabetStar B) :
    (liftSubalphabet w hw).map Subtype.val = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [liftSubalphabet, ih]

/-- Lifting the projected word `u.map Subtype.val` back to `B` recovers `u`. -/
theorem liftSubalphabet_map_val {B : Set α} (u : List B)
    (hu : u.map Subtype.val ∈ subalphabetStar B) :
    liftSubalphabet (u.map Subtype.val) hu = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [List.map_cons, liftSubalphabet]
    exact congrArg₂ List.cons (Subtype.ext rfl) (ih _)

@[simp]
theorem liftSubalphabet_append {B : Set α} {u v : List α}
    (hu : u ∈ subalphabetStar B) (hv : v ∈ subalphabetStar B)
    (huv : u ++ v ∈ subalphabetStar B) :
    liftSubalphabet (u ++ v) huv = liftSubalphabet u hu ++ liftSubalphabet v hv := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, liftSubalphabet, List.cons.injEq, true_and]
    exact ih (cons_mem_subalphabetStar_iff.mp hu).2 _

/-- Restriction of a language `L : Language α` to words over the subtype `B : Set α`. -/
def restrictSubalphabet (B : Set α) (L : _root_.Language α) : _root_.Language B :=
  {u : List B | u.map Subtype.val ∈ L}

/-- A language `L : Language α` is a *group language on the subalphabet `B`* if `L ⊆ B^*` and there
is a finite group `H`, a morphism `μ : FreeMonoid B →* H`, and `P ⊆ H` recognizing `L` on `B^*`. -/
@[expose] def IsGroupLanguageOn (B : Set α) (L : _root_.Language α) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Finite H) (μ : FreeMonoid B →* H) (P : Set H),
    L = {w : List α | ∃ u : List B, u.map Subtype.val = w ∧ μ (FreeMonoid.ofList u) ∈ P}

/-- Every group language on `B` is contained in `subalphabetStar B`. -/
theorem IsGroupLanguageOn.le_subalphabetStar {B : Set α} {L : _root_.Language α}
    (h : IsGroupLanguageOn B L) : L ≤ subalphabetStar B := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  rintro _ ⟨u, rfl, -⟩ a ha
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
  exact x.2

/-- `IsGroupLanguageOn B L` holds iff `L ≤ B^*` and `restrictSubalphabet B L` is a group
language. -/
theorem isGroupLanguageOn_iff {B : Set α} {L : _root_.Language α} :
    IsGroupLanguageOn B L ↔ L ≤ subalphabetStar B ∧ IsGroupLanguage (restrictSubalphabet B L) := by
  constructor
  · intro h
    refine ⟨h.le_subalphabetStar, ?_⟩
    obtain ⟨H, hG, hF, μ, P, rfl⟩ := h
    refine ⟨H, hG, hF, μ, P, ?_⟩
    ext u
    change (∃ v : List B, v.map Subtype.val = u.map Subtype.val ∧ μ (FreeMonoid.ofList v) ∈ P) ↔
      μ (FreeMonoid.ofList u) ∈ P
    refine ⟨fun ⟨v, hvu, hvP⟩ ↦ ?_, fun hu ↦ ⟨u, rfl, hu⟩⟩
    have : v = u := List.map_injective_iff.mpr Subtype.val_injective hvu
    exact this ▸ hvP
  · rintro ⟨hsub, H, hG, hF, μ, P, hP⟩
    refine ⟨H, hG, hF, μ, P, ?_⟩
    ext w
    change w ∈ L ↔ ∃ u : List B, u.map Subtype.val = w ∧ μ (FreeMonoid.ofList u) ∈ P
    constructor
    · intro hw
      have hwB : w ∈ subalphabetStar B := hsub hw
      refine ⟨liftSubalphabet w hwB, map_val_liftSubalphabet w hwB, ?_⟩
      have hmem : liftSubalphabet w hwB ∈ restrictSubalphabet B L := by
        change (liftSubalphabet w hwB).map Subtype.val ∈ L
        rwa [map_val_liftSubalphabet]
      rw [hP] at hmem
      exact hmem
    · rintro ⟨u, rfl, hu⟩
      have hmem : u ∈ restrictSubalphabet B L := by rw [hP]; exact hu
      exact hmem

/-- Every `subalphabetStar B` is a group language on `B` (via the trivial one-element group). -/
theorem isGroupLanguageOn_subalphabetStar (B : Set α) :
    IsGroupLanguageOn B (subalphabetStar B) := by
  refine ⟨PUnit.{1}, inferInstance, inferInstance, 1, Set.univ, ?_⟩
  ext w
  change w ∈ subalphabetStar B ↔ ∃ u : List B, u.map Subtype.val = w ∧ (1 : PUnit.{1}) ∈ Set.univ
  simp only [Set.mem_univ, and_true]
  refine ⟨fun hw ↦ ⟨liftSubalphabet w hw, map_val_liftSubalphabet w hw⟩, ?_⟩
  rintro ⟨u, rfl⟩ a ha
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
  exact x.2

/-- Over the full alphabet `Set.univ`, `IsGroupLanguageOn Set.univ L` coincides with
`IsGroupLanguage L`. -/
theorem isGroupLanguageOn_univ_iff {L : _root_.Language α} :
    IsGroupLanguageOn Set.univ L ↔ IsGroupLanguage L := by
  rw [isGroupLanguageOn_iff]
  have hsub : L ≤ subalphabetStar Set.univ := fun _ _ _ _ ↦ Set.mem_univ _
  refine ⟨fun ⟨_, H, hG, hF, μ, P, hP⟩ ↦ ?_, fun ⟨H, hG, hF, μ, P, hP⟩ ↦ ⟨hsub, ?_⟩⟩
  · let toUniv : FreeMonoid α →* FreeMonoid (Set.univ : Set α) :=
      FreeMonoid.lift fun a ↦ FreeMonoid.of ⟨a, Set.mem_univ a⟩
    have hto : ∀ w : List α,
        toUniv (FreeMonoid.ofList w) = FreeMonoid.ofList (w.map fun a ↦ ⟨a, Set.mem_univ a⟩) := by
      intro w
      induction w with
      | nil => rfl
      | cons a w ih => simp [toUniv, FreeMonoid.ofList_cons, ih]
    refine ⟨H, hG, hF, μ.comp toUniv, P, ?_⟩
    ext w
    have hmem : (w.map fun a ↦ (⟨a, Set.mem_univ a⟩ : (Set.univ : Set α))) ∈
        restrictSubalphabet Set.univ L ↔
        μ (FreeMonoid.ofList (w.map fun a ↦ ⟨a, Set.mem_univ a⟩)) ∈ P :=
      Set.ext_iff.mp hP (w.map fun a ↦ ⟨a, Set.mem_univ a⟩)
    have hmap : ∀ v : List α,
        (v.map fun a ↦ (⟨a, Set.mem_univ a⟩ : (Set.univ : Set α))).map Subtype.val = v := by
      intro v
      induction v with
      | nil => rfl
      | cons a v ih => simp only [List.map_cons]; exact congrArg (a :: ·) ih
    change w ∈ L ↔ μ (toUniv (FreeMonoid.ofList w)) ∈ P
    rw [hto, ← hmem]
    change w ∈ L ↔ (w.map fun a ↦ (⟨a, Set.mem_univ a⟩ : (Set.univ : Set α))).map Subtype.val ∈ L
    rw [hmap w]
  · let fromUniv : FreeMonoid (Set.univ : Set α) →* FreeMonoid α :=
      FreeMonoid.lift fun x ↦ FreeMonoid.of x.val
    have hfr : ∀ u : List (Set.univ : Set α),
        fromUniv (FreeMonoid.ofList u) = FreeMonoid.ofList (u.map Subtype.val) := by
      intro u
      induction u with
      | nil => rfl
      | cons x u ih => simp [fromUniv, FreeMonoid.ofList_cons, ih]
    refine ⟨H, hG, hF, μ.comp fromUniv, P, ?_⟩
    ext u
    have hmem : u.map Subtype.val ∈ L ↔ μ (FreeMonoid.ofList (u.map Subtype.val)) ∈ P :=
      Set.ext_iff.mp hP (u.map Subtype.val)
    change u.map Subtype.val ∈ L ↔ μ (fromUniv (FreeMonoid.ofList u)) ∈ P
    rwa [hfr]

/-- Every group language on a subalphabet `B` is a regular language over `α`. -/
theorem IsGroupLanguageOn.isRegular {B : Set α} {L : _root_.Language α}
    (h : IsGroupLanguageOn B L) : L.IsRegular := by
  classical
  obtain ⟨H, _, _, μ, P, rfl⟩ := h
  cases nonempty_fintype H
  let dfa : DFA α (Option H) :=
    { step := fun s a ↦
        match s with
        | none => none
        | some g => if ha : a ∈ B then some (g * μ (FreeMonoid.of ⟨a, ha⟩)) else none
      start := some 1
      accept := some '' P }
  have heval_none : ∀ w : List α, dfa.evalFrom none w = none := by
    intro w; induction w with | nil => rfl | cons a w ih => exact ih
  have heval : ∀ (g : H) (w : List α),
      dfa.evalFrom (some g) w =
        if hw : w ∈ subalphabetStar B then
          some (g * μ (FreeMonoid.ofList (liftSubalphabet w hw)))
        else none := by
    intro g w
    induction w generalizing g with
    | nil => simp [dfa, liftSubalphabet]
    | cons a w ih =>
      change dfa.evalFrom (if ha : a ∈ B then some (g * μ (FreeMonoid.of ⟨a, ha⟩)) else none) w = _
      by_cases ha : a ∈ B
      · rw [dite_eq_left ha, ih]
        by_cases hw : w ∈ subalphabetStar B
        · have haw : a :: w ∈ subalphabetStar B := cons_mem_subalphabetStar_iff.mpr ⟨ha, hw⟩
          rw [dite_eq_left hw, dite_eq_left haw]
          simp [liftSubalphabet, FreeMonoid.ofList_cons, mul_assoc]
        · have haw : a :: w ∉ subalphabetStar B := fun h ↦ hw (cons_mem_subalphabetStar_iff.mp h).2
          rw [dite_eq_right hw, dite_eq_right haw]
      · have haw : a :: w ∉ subalphabetStar B := fun h ↦ ha (cons_mem_subalphabetStar_iff.mp h).1
        rw [dite_eq_right ha, heval_none, dite_eq_right haw]
  refine ⟨Option H, inferInstance, dfa, ?_⟩
  ext w
  change dfa.evalFrom (some 1) w ∈ some '' P ↔
    ∃ u : List B, u.map Subtype.val = w ∧ μ (FreeMonoid.ofList u) ∈ P
  rw [heval]
  by_cases hw : w ∈ subalphabetStar B
  · rw [dite_eq_left hw, one_mul]
    simp only [Set.mem_image, Option.some.injEq, exists_eq_right]
    refine ⟨fun hP ↦ ⟨liftSubalphabet w hw, map_val_liftSubalphabet w hw, hP⟩,
      fun ⟨u, hu, hP⟩ ↦ ?_⟩
    subst hu
    simpa only [liftSubalphabet_map_val] using hP
  · rw [dite_eq_right hw]
    simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
    rintro ⟨u, rfl, -⟩
    exact hw fun a ha ↦ by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact x.2

end Subalphabet

section PivotedConcatenation

variable {α : Type*}

/-- Interleave an initial word `u₀` with a list of `(pivot, word)` pairs:
`joinPivots u₀ [(a₁, u₁), …, (a_k, u_k)] = u₀ ++ [a₁] ++ u₁ ++ ⋯ ++ [a_k] ++ u_k`. -/
def joinPivots (u₀ : List α) : List (α × List α) → List α
  | [] => u₀
  | (a, u) :: rest => u₀ ++ [a] ++ joinPivots u rest

@[simp]
theorem joinPivots_nil (u₀ : List α) : joinPivots u₀ [] = u₀ := by
  rfl

@[simp]
theorem joinPivots_cons (u₀ : List α) (a : α) (u₁ : List α) (rest : List (α × List α)) :
    joinPivots u₀ ((a, u₁) :: rest) = u₀ ++ [a] ++ joinPivots u₁ rest := by
  rfl

theorem joinPivots_append (u₀ : List α) (xs : List (α × List α)) (a : α) (v₀ : List α)
    (ys : List (α × List α)) :
    joinPivots u₀ (xs ++ (a, v₀) :: ys) = joinPivots u₀ xs ++ [a] ++ joinPivots v₀ ys := by
  induction xs generalizing u₀ with
  | nil => rfl
  | cons p xs ih => simp [joinPivots, ih, List.append_assoc]

/-- Language concatenation `K₀ * {[a₁]} * K₁ * ⋯ * {[a_k]} * K_k`. -/
def pivotedLanguage (K₀ : _root_.Language α) : List (α × _root_.Language α) → _root_.Language α
  | [] => K₀
  | (a, K₁) :: rest => K₀ * ({[a]} : _root_.Language α) * pivotedLanguage K₁ rest

/-- A valid factor split `(u₀, us)` of a word `w` along `(K₀, [(a₁, K₁), …, (a_k, K_k)])`. -/
@[expose] def ValidPivotedSplit (K₀ : _root_.Language α) (steps : List (α × _root_.Language α))
    (u₀ : List α) (us : List (List α)) (w : List α) : Prop :=
  u₀ ∈ K₀ ∧ List.Forall₂ (fun s u ↦ u ∈ s.2) steps us ∧
    joinPivots u₀ (List.zip (steps.map Prod.fst) us) = w

/-- Characterization of a valid pivoted split into leading membership, factorwise membership,
and pivot-joining reconstruction. -/
theorem validPivotedSplit_iff {K₀ : _root_.Language α} {steps : List (α × _root_.Language α)}
    {u₀ : List α} {us : List (List α)} {w : List α} :
    ValidPivotedSplit K₀ steps u₀ us w ↔
      u₀ ∈ K₀ ∧ List.Forall₂ (fun s u ↦ u ∈ s.2) steps us ∧
        joinPivots u₀ (List.zip (steps.map Prod.fst) us) = w :=
  Iff.rfl

theorem mem_pivotedLanguage_iff (K₀ : _root_.Language α) (steps : List (α × _root_.Language α))
    (w : List α) :
    w ∈ pivotedLanguage K₀ steps ↔ ∃ u₀ us, ValidPivotedSplit K₀ steps u₀ us w := by
  induction steps generalizing K₀ w with
  | nil =>
    refine ⟨fun hw ↦ ⟨w, [], hw, List.Forall₂.nil, rfl⟩, ?_⟩
    rintro ⟨u₀, us, hu₀, hfa, rfl⟩
    cases hfa
    exact hu₀
  | cons s rest ih =>
    rcases s with ⟨a, K₁⟩
    simp only [pivotedLanguage, _root_.Language.mem_mul]
    constructor
    · rintro ⟨_, ⟨u₀, hu₀, a', ha', rfl⟩, v, hv, rfl⟩
      have ha_eq : a' = [a] := ha'
      subst ha_eq
      obtain ⟨u₁, us, hu₁, hrest, hjoin⟩ := (ih K₁ v).mp hv
      exact ⟨u₀, u₁ :: us, hu₀, List.Forall₂.cons hu₁ hrest, by simp [hjoin]⟩
    · rintro ⟨u₀, us, hu₀, hfa, rfl⟩
      cases hfa with
      | cons hu₁ hrest =>
        rename_i u₁ us'
        refine ⟨u₀ ++ [a], ⟨u₀, hu₀, [a], rfl, rfl⟩,
          joinPivots u₁ (List.zip (rest.map Prod.fst) us'),
          (ih K₁ _).mpr ⟨u₁, us', hu₁, hrest, rfl⟩, rfl⟩

/-- Unambiguity of a pivoted concatenation: every word admits at most one valid factor split. -/
@[expose] def IsUnambiguousPivoted (K₀ : _root_.Language α) (steps : List (α × _root_.Language α))
  : Prop :=
  ∀ ⦃w u₀ us u₀' us'⦄,
    ValidPivotedSplit K₀ steps u₀ us w →
    ValidPivotedSplit K₀ steps u₀' us' w →
    u₀ = u₀' ∧ us = us'

private theorem forall₂_split_append {β γ : Type*} {R : β → γ → Prop} :
    ∀ {xs ys : List β} {zs : List γ},
      List.Forall₂ R (xs ++ ys) zs →
      ∃ zs₁ zs₂, List.Forall₂ R xs zs₁ ∧ List.Forall₂ R ys zs₂ ∧ zs = zs₁ ++ zs₂
  | [], _, zs, h => ⟨[], zs, .nil, h, rfl⟩
  | _ :: _, _, _, .cons hr hrest => by
    obtain ⟨zs₁, zs₂, h1, h2, rfl⟩ := forall₂_split_append hrest
    exact ⟨_ :: zs₁, zs₂, .cons hr h1, h2, rfl⟩

private theorem forall₂_join_append {β γ : Type*} {R : β → γ → Prop} :
    ∀ {xs ys : List β} {zs₁ zs₂ : List γ},
      List.Forall₂ R xs zs₁ → List.Forall₂ R ys zs₂ →
      List.Forall₂ R (xs ++ ys) (zs₁ ++ zs₂)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons hr h1, h2 => .cons hr (forall₂_join_append h1 h2)

theorem validPivotedSplit_append_iff {K₀ L₀ : _root_.Language α}
    {s₁ s₂ : List (α × _root_.Language α)} {a : α} {u₀ : List α} {us : List (List α)}
    {w : List α} :
    ValidPivotedSplit K₀ (s₁ ++ (a, L₀) :: s₂) u₀ us w ↔
      ∃ us₁ v₀ us₂ w₁ w₂,
        us = us₁ ++ v₀ :: us₂ ∧
        ValidPivotedSplit K₀ s₁ u₀ us₁ w₁ ∧
        ValidPivotedSplit L₀ s₂ v₀ us₂ w₂ ∧
        w = w₁ ++ [a] ++ w₂ := by
  constructor
  · rintro ⟨hu₀, hfa, hjoin⟩
    obtain ⟨us₁, rest, hfa₁, hfa_r, rfl⟩ := forall₂_split_append hfa
    cases hfa_r with
    | cons hv₀ hfa₂ =>
      rename_i v₀ us₂
      have hlen₁ : (s₁.map Prod.fst).length = us₁.length := by
        simpa using hfa₁.length_eq
      have hzip : List.zip ((s₁ ++ (a, L₀) :: s₂).map Prod.fst) (us₁ ++ v₀ :: us₂) =
          List.zip (s₁.map Prod.fst) us₁ ++ (a, v₀) :: List.zip (s₂.map Prod.fst) us₂ := by
        simp only [List.map_append, List.map_cons]
        rw [List.zip_append hlen₁, List.zip_cons_cons]
      rw [hzip, joinPivots_append] at hjoin
      exact ⟨us₁, v₀, us₂, _, _, rfl, ⟨hu₀, hfa₁, rfl⟩, ⟨hv₀, hfa₂, rfl⟩, hjoin.symm⟩
  · rintro ⟨us₁, v₀, us₂, w₁, w₂, rfl, ⟨hu₀, hfa₁, rfl⟩, ⟨hv₀, hfa₂, rfl⟩, rfl⟩
    refine ⟨hu₀, forall₂_join_append hfa₁ (List.Forall₂.cons hv₀ hfa₂), ?_⟩
    have hlen₁ : (s₁.map Prod.fst).length = us₁.length := by simpa using hfa₁.length_eq
    simp only [List.map_append, List.map_cons]
    rw [List.zip_append hlen₁, List.zip_cons_cons, joinPivots_append]

theorem isUnambiguousPivoted_nil (K₀ : _root_.Language α) : IsUnambiguousPivoted K₀ [] := by
  rintro w u₀ us u₀' us' ⟨_, h1, rfl⟩ ⟨_, h2, heq⟩
  cases h1; cases h2
  exact ⟨heq.symm, rfl⟩

theorem isUnambiguousPivoted_append {K₀ L₀ : _root_.Language α}
    {s₁ s₂ : List (α × _root_.Language α)} {a : α}
    (h₁ : IsUnambiguousPivoted K₀ s₁) (h₂ : IsUnambiguousPivoted L₀ s₂)
    (hsep : ∀ ⦃w₁ w₂ w₁' w₂'⦄,
      w₁ ∈ pivotedLanguage K₀ s₁ → w₂ ∈ pivotedLanguage L₀ s₂ →
      w₁' ∈ pivotedLanguage K₀ s₁ → w₂' ∈ pivotedLanguage L₀ s₂ →
      w₁ ++ [a] ++ w₂ = w₁' ++ [a] ++ w₂' → w₁ = w₁' ∧ w₂ = w₂') :
    IsUnambiguousPivoted K₀ (s₁ ++ (a, L₀) :: s₂) := by
  intro w u₀ us u₀' us' hsp hsp'
  obtain ⟨us₁, v₀, us₂, w₁, w₂, rfl, ha₁, ha₂, rfl⟩ := validPivotedSplit_append_iff.mp hsp
  obtain ⟨us₁', v₀', us₂', w₁', w₂', rfl, hb₁, hb₂, heq⟩ := validPivotedSplit_append_iff.mp hsp'
  have ⟨hw₁, hw₂⟩ := hsep
    ((mem_pivotedLanguage_iff K₀ s₁ w₁).mpr ⟨u₀, us₁, ha₁⟩)
    ((mem_pivotedLanguage_iff L₀ s₂ w₂).mpr ⟨v₀, us₂, ha₂⟩)
    ((mem_pivotedLanguage_iff K₀ s₁ w₁').mpr ⟨u₀', us₁', hb₁⟩)
    ((mem_pivotedLanguage_iff L₀ s₂ w₂').mpr ⟨v₀', us₂', hb₂⟩)
    heq
  subst hw₁; subst hw₂
  obtain ⟨rfl, rfl⟩ := h₁ ha₁ hb₁
  obtain ⟨rfl, rfl⟩ := h₂ ha₂ hb₂
  exact ⟨rfl, rfl⟩

/-- A *district group monomial* over `α` is an expression $K_0 a_1 K_1 \cdots a_k K_k$ where each
factor $K_i$ is a group language on a subalphabet $A_i \subseteq \alpha$ and $a_1, \dots, a_k$ are
pivot letters. -/
@[ext]
structure DistrictGroupMonomial (α : Type*) where
  /-- Leading subalphabet $A_0$. -/
  headAlphabet : Set α
  /-- Leading group language $K_0$ on $A_0$. -/
  headLang : _root_.Language α
  /-- Witness that $K_0$ is a group language on $A_0$. -/
  head_group : IsGroupLanguageOn headAlphabet headLang
  /-- Sequence of triples $(a_i, A_i, K_i)$ for $1 \le i \le k$. -/
  steps : List (α × Set α × _root_.Language α)
  /-- Every factor $K_i$ is a group language on its subalphabet $A_i$. -/
  steps_group : ∀ t ∈ steps, IsGroupLanguageOn t.2.1 t.2.2

namespace DistrictGroupMonomial

/-- Pivoted step list `[(a₁, K₁), …, (a_k, K_k)]` of a district group monomial. -/
@[expose] def langSteps (D : DistrictGroupMonomial α) : List (α × _root_.Language α) :=
  D.steps.map fun t ↦ (t.1, t.2.2)

/-- The language $K_0 \{a_1\} K_1 \cdots \{a_k\} K_k$ denoted by `D`. -/
@[expose] def language (D : DistrictGroupMonomial α) : _root_.Language α :=
  pivotedLanguage D.headLang D.langSteps

/-- Degree $k$ (number of pivot letters) of `D`. -/
@[expose] def degree (D : DistrictGroupMonomial α) : ℕ :=
  D.steps.length

/-- List of pivot letters $[a_1, \dots, a_k]$. -/
@[expose] def pivots (D : DistrictGroupMonomial α) : List α :=
  D.steps.map Prod.fst

/-- List of subalphabets $[A_0, A_1, \dots, A_k]$ (length `D.degree + 1`). -/
@[expose] def alphabets (D : DistrictGroupMonomial α) : List (Set α) :=
  D.headAlphabet :: D.steps.map (fun t ↦ t.2.1)

/-- List of group-language factors $[K_0, K_1, \dots, K_k]$ (length `D.degree + 1`). -/
@[expose] def factors (D : DistrictGroupMonomial α) : List (_root_.Language α) :=
  D.headLang :: D.steps.map (fun t ↦ t.2.2)

/-- Membership in `D.language` is equivalent to admitting a valid pivoted split. -/
theorem mem_language_iff (D : DistrictGroupMonomial α) (w : List α) :
    w ∈ D.language ↔ ∃ u₀ us, ValidPivotedSplit D.headLang D.langSteps u₀ us w :=
  mem_pivotedLanguage_iff D.headLang D.langSteps w

/-- The length of `D.steps` equals `D.degree`. -/
theorem steps_length_eq_degree (D : DistrictGroupMonomial α) :
    D.steps.length = D.degree :=
  rfl

/-- `D.langSteps` has length `D.degree`. -/
@[simp]
theorem langSteps_length (D : DistrictGroupMonomial α) :
    D.langSteps.length = D.degree :=
  List.length_map _

/-- `D.langSteps` is `D.steps` projected to `(pivot, language)` pairs. -/
theorem langSteps_eq_map (D : DistrictGroupMonomial α) :
    D.langSteps = D.steps.map fun t ↦ (t.1, t.2.2) :=
  rfl

/-- The `i`-th entry of `D.langSteps` carries the `i`-th pivot and factor language. -/
@[simp]
theorem langSteps_getElem (D : DistrictGroupMonomial α) (i : ℕ) (hi : i < D.langSteps.length) :
    D.langSteps[i] =
      ((D.steps[i]'(D.langSteps_length.trans D.steps_length_eq_degree.symm ▸ hi)).1,
       (D.steps[i]'(D.langSteps_length.trans D.steps_length_eq_degree.symm ▸ hi)).2.2) := by
  simp [langSteps]

/-- First projections of `D.langSteps` equal those of `D.steps`. -/
@[simp]
theorem langSteps_map_fst (D : DistrictGroupMonomial α) :
    D.langSteps.map Prod.fst = D.steps.map Prod.fst := by
  simp [langSteps, List.map_map, Function.comp_def]

/-- `D.alphabets` has length `D.degree + 1`. -/
@[simp]
theorem alphabets_length (D : DistrictGroupMonomial α) :
    D.alphabets.length = D.degree + 1 := by
  simp [alphabets, degree]

/-- `D.factors` has length `D.degree + 1`. -/
@[simp]
theorem factors_length (D : DistrictGroupMonomial α) :
    D.factors.length = D.degree + 1 := by
  simp [factors, degree]

/-- The `0`-th subalphabet of `D` is `D.headAlphabet`. -/
@[simp]
theorem alphabets_getElem_zero (D : DistrictGroupMonomial α) :
    D.alphabets[0]'(by simp) = D.headAlphabet :=
  rfl

/-- The `(i + 1)`-th subalphabet of `D` is `D.steps[i].2.1`. -/
@[simp]
theorem alphabets_getElem_succ (D : DistrictGroupMonomial α) (i : ℕ)
    (hi : i + 1 < D.alphabets.length) :
    D.alphabets[i + 1] =
      (D.steps[i]'(by simpa [alphabets] using hi)).2.1 := by
  simp [alphabets]

/-- The `0`-th factor of `D` is `D.headLang`. -/
@[simp]
theorem factors_getElem_zero (D : DistrictGroupMonomial α) :
    D.factors[0]'(by simp) = D.headLang :=
  rfl

/-- The `(i + 1)`-th factor of `D` is `D.steps[i].2.2`. -/
@[simp]
theorem factors_getElem_succ (D : DistrictGroupMonomial α) (i : ℕ)
    (hi : i + 1 < D.factors.length) :
    D.factors[i + 1] =
      (D.steps[i]'(by simpa [factors] using hi)).2.2 := by
  simp [factors]

/-- A district group monomial `D` is *unambiguous* if every word `w ∈ D.language` has a unique
decomposition `w = u₀ ++ [a₁] ++ u₁ ++ ⋯ ++ [a_k] ++ u_k` with `u_i ∈ K_i`. -/
@[expose] def IsUnambiguous (D : DistrictGroupMonomial α) : Prop :=
  IsUnambiguousPivoted D.headLang D.langSteps

/-- Degree-`0` district group monomial consisting of a single group language `K` on `B`. -/
def single (B : Set α) (K : _root_.Language α) (hK : IsGroupLanguageOn B K) :
    DistrictGroupMonomial α where
  headAlphabet := B
  headLang := K
  head_group := hK
  steps := []
  steps_group := fun _ h ↦ absurd h List.not_mem_nil

@[simp]
theorem single_language (B : Set α) (K : _root_.Language α) (hK : IsGroupLanguageOn B K) :
    (single B K hK).language = K := by
  rfl

theorem single_isUnambiguous (B : Set α) (K : _root_.Language α) (hK : IsGroupLanguageOn B K) :
    (single B K hK).IsUnambiguous :=
  isUnambiguousPivoted_nil K

/-- Concatenate two district group monomials around a single pivot letter `a`. -/
def concatPivot (D₁ : DistrictGroupMonomial α) (a : α) (D₂ : DistrictGroupMonomial α) :
    DistrictGroupMonomial α where
  headAlphabet := D₁.headAlphabet
  headLang := D₁.headLang
  head_group := D₁.head_group
  steps := D₁.steps ++ (a, D₂.headAlphabet, D₂.headLang) :: D₂.steps
  steps_group := by
    intro t ht
    rcases List.mem_append.mp ht with h1 | h2
    · exact D₁.steps_group t h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact D₂.head_group
      · exact D₂.steps_group t h3

theorem concatPivot_language (D₁ : DistrictGroupMonomial α) (a : α)
    (D₂ : DistrictGroupMonomial α) :
    (D₁.concatPivot a D₂).language = D₁.language * ({[a]} : _root_.Language α) * D₂.language := by
  ext w
  simp only [language, concatPivot, langSteps, List.map_append, List.map_cons,
    mem_pivotedLanguage_iff, validPivotedSplit_append_iff, _root_.Language.mem_mul]
  constructor
  · rintro ⟨u₀, _, us₁, v₀, us₂, w₁, w₂, rfl, h₁, h₂, rfl⟩
    exact ⟨w₁ ++ [a], ⟨w₁, ⟨u₀, us₁, h₁⟩, [a], rfl, rfl⟩, w₂, ⟨v₀, us₂, h₂⟩, rfl⟩
  · rintro ⟨_, ⟨w₁, ⟨u₀, us₁, h₁⟩, a', ha', rfl⟩, w₂, ⟨v₀, us₂, h₂⟩, rfl⟩
    have : a' = [a] := ha'; subst this
    exact ⟨u₀, us₁ ++ v₀ :: us₂, us₁, v₀, us₂, w₁, w₂, rfl, h₁, h₂, rfl⟩

theorem concatPivot_isUnambiguous {D₁ D₂ : DistrictGroupMonomial α} {a : α}
    (h₁ : D₁.IsUnambiguous) (h₂ : D₂.IsUnambiguous)
    (hsep : ∀ ⦃w₁ w₂ w₁' w₂'⦄,
      w₁ ∈ D₁.language → w₂ ∈ D₂.language →
      w₁' ∈ D₁.language → w₂' ∈ D₂.language →
      w₁ ++ [a] ++ w₂ = w₁' ++ [a] ++ w₂' → w₁ = w₁' ∧ w₂ = w₂') :
    (D₁.concatPivot a D₂).IsUnambiguous := by
  unfold IsUnambiguous concatPivot langSteps
  simp only [List.map_append, List.map_cons]
  exact isUnambiguousPivoted_append h₁ h₂ hsep

end DistrictGroupMonomial

/-- A *monomial* over `α` is an expression $A_0^* a_1 A_1^* \cdots a_k A_k^*$ where
$A_0, \dots, A_k \subseteq \alpha$ are subalphabets and $a_1, \dots, a_k \in \alpha$ are pivot
letters. -/
@[ext]
structure Monomial (α : Type*) where
  /-- Leading subalphabet $A_0$. -/
  headAlphabet : Set α
  /-- Sequence of pairs $(a_i, A_i)$ for $1 \le i \le k$. -/
  steps : List (α × Set α)

namespace Monomial

/-- Pivoted step list `[(a₁, A₁^*), …, (a_k, A_k^*)]` of a monomial. -/
@[expose] def langSteps (M : Monomial α) : List (α × _root_.Language α) :=
  M.steps.map fun t ↦ (t.1, subalphabetStar t.2)

/-- The monomial language $A_0^* \{a_1\} A_1^* \cdots \{a_k\} A_k^*$. -/
@[expose] def language (M : Monomial α) : _root_.Language α :=
  pivotedLanguage (subalphabetStar M.headAlphabet) M.langSteps

/-- Degree $k$ (number of pivot letters) of `M`. -/
@[expose] def degree (M : Monomial α) : ℕ :=
  M.steps.length

/-- List of pivot letters $[a_1, \dots, a_k]$. -/
@[expose] def pivots (M : Monomial α) : List α :=
  M.steps.map Prod.fst

/-- List of subalphabets $[A_0, A_1, \dots, A_k]$ (length `M.degree + 1`). -/
@[expose] def alphabets (M : Monomial α) : List (Set α) :=
  M.headAlphabet :: M.steps.map Prod.snd

/-- Membership in `M.language` is equivalent to admitting a valid pivoted split. -/
theorem mem_language_iff (M : Monomial α) (w : List α) :
    w ∈ M.language ↔
      ∃ u₀ us, ValidPivotedSplit (subalphabetStar M.headAlphabet) M.langSteps u₀ us w :=
  mem_pivotedLanguage_iff (subalphabetStar M.headAlphabet) M.langSteps w

/-- `M.langSteps` has the same length as `M.steps`. -/
@[simp]
theorem langSteps_length (M : Monomial α) :
    M.langSteps.length = M.steps.length :=
  List.length_map _

/-- First projections of `M.langSteps` equal those of `M.steps`. -/
@[simp]
theorem langSteps_map_fst (M : Monomial α) :
    M.langSteps.map Prod.fst = M.steps.map Prod.fst := by
  simp [langSteps, List.map_map, Function.comp_def]

/-- The `i`-th entry of `M.langSteps` is `(M.steps[i].1, subalphabetStar M.steps[i].2)`. -/
@[simp]
theorem langSteps_getElem (M : Monomial α) (i : ℕ) (hi : i < M.langSteps.length) :
    M.langSteps[i] =
      ((M.steps[i]'(M.langSteps_length ▸ hi)).1,
       subalphabetStar (M.steps[i]'(M.langSteps_length ▸ hi)).2) := by
  simp [langSteps]

/-- A monomial `M` is *unambiguous* if every word `w ∈ M.language` has a unique decomposition
`w = u₀ ++ [a₁] ++ u₁ ++ ⋯ ++ [a_k] ++ u_k` with `u_i ∈ A_i^*`. -/
@[expose] def IsUnambiguous (M : Monomial α) : Prop :=
  IsUnambiguousPivoted (subalphabetStar M.headAlphabet) M.langSteps

/-- Canonical embedding of a monomial as a district group monomial (each $A_i^*$ is a group
language over $A_i$ recognized by the trivial one-element group). -/
@[expose] def toDistrictGroupMonomial (M : Monomial α) : DistrictGroupMonomial α where
  headAlphabet := M.headAlphabet
  headLang := subalphabetStar M.headAlphabet
  head_group := isGroupLanguageOn_subalphabetStar M.headAlphabet
  steps := M.steps.map fun t ↦ (t.1, t.2, subalphabetStar t.2)
  steps_group := by
    intro t ht
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp ht
    exact isGroupLanguageOn_subalphabetStar p.2

@[simp]
theorem toDistrictGroupMonomial_headAlphabet (M : Monomial α) :
    M.toDistrictGroupMonomial.headAlphabet = M.headAlphabet :=
  rfl

@[simp]
theorem toDistrictGroupMonomial_headLang (M : Monomial α) :
    M.toDistrictGroupMonomial.headLang = subalphabetStar M.headAlphabet :=
  rfl

@[simp]
theorem toDistrictGroupMonomial_steps (M : Monomial α) :
    M.toDistrictGroupMonomial.steps = M.steps.map fun t ↦ (t.1, t.2, subalphabetStar t.2) :=
  rfl

@[simp]
theorem toDistrictGroupMonomial_degree (M : Monomial α) :
    M.toDistrictGroupMonomial.degree = M.steps.length :=
  List.length_map _

@[simp]
theorem toDistrictGroupMonomial_language (M : Monomial α) :
    M.toDistrictGroupMonomial.language = M.language := by
  simp [DistrictGroupMonomial.language, DistrictGroupMonomial.langSteps,
    toDistrictGroupMonomial, language, langSteps, List.map_map, Function.comp_def]

@[simp]
theorem toDistrictGroupMonomial_isUnambiguous_iff (M : Monomial α) :
    M.toDistrictGroupMonomial.IsUnambiguous ↔ M.IsUnambiguous := by
  simp [DistrictGroupMonomial.IsUnambiguous, DistrictGroupMonomial.langSteps,
    toDistrictGroupMonomial, IsUnambiguous, langSteps, List.map_map, Function.comp_def]

/-- Degree-`0` monomial $B^*$. -/
def single (B : Set α) : Monomial α :=
  ⟨B, []⟩

@[simp]
theorem single_language (B : Set α) : (single B).language = subalphabetStar B := by
  rfl

theorem single_isUnambiguous (B : Set α) : (single B).IsUnambiguous :=
  isUnambiguousPivoted_nil _

/-- Concatenate two monomials around a single pivot letter `a`. -/
def concatPivot (M₁ : Monomial α) (a : α) (M₂ : Monomial α) : Monomial α :=
  ⟨M₁.headAlphabet, M₁.steps ++ (a, M₂.headAlphabet) :: M₂.steps⟩

theorem concatPivot_language (M₁ : Monomial α) (a : α) (M₂ : Monomial α) :
    (M₁.concatPivot a M₂).language = M₁.language * ({[a]} : _root_.Language α) * M₂.language := by
  have h : (M₁.concatPivot a M₂).toDistrictGroupMonomial =
      M₁.toDistrictGroupMonomial.concatPivot a M₂.toDistrictGroupMonomial := by
    ext <;> simp [concatPivot, toDistrictGroupMonomial, DistrictGroupMonomial.concatPivot]
  simpa [DistrictGroupMonomial.concatPivot_language] using
    congrArg DistrictGroupMonomial.language h

theorem concatPivot_isUnambiguous {M₁ M₂ : Monomial α} {a : α}
    (h₁ : M₁.IsUnambiguous) (h₂ : M₂.IsUnambiguous)
    (hsep : ∀ ⦃w₁ w₂ w₁' w₂'⦄,
      w₁ ∈ M₁.language → w₂ ∈ M₂.language →
      w₁' ∈ M₁.language → w₂' ∈ M₂.language →
      w₁ ++ [a] ++ w₂ = w₁' ++ [a] ++ w₂' → w₁ = w₁' ∧ w₂ = w₂') :
    (M₁.concatPivot a M₂).IsUnambiguous := by
  unfold IsUnambiguous concatPivot langSteps
  simp only [List.map_append, List.map_cons]
  exact isUnambiguousPivoted_append h₁ h₂ hsep

end Monomial

end PivotedConcatenation

end Language

end PaperLib
