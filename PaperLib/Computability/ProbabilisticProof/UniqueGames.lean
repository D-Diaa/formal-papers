module

public import PaperLib.Computability.Complexity.CookLevin.Equisatisfiability
public import PaperLib.Computability.Complexity.CookLevin.MicroMachine
public import PaperLib.Computability.Complexity.CookLevin.PolyTime
public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.CookLevin.Tableau
public import Mathlib.Basic.Real.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Unique Games, Promise $\mathrm{NP}$-Hardness, and the Unique Games Conjecture

This module develops promise-problem $\mathrm{NP}$-hardness, Khot's Unique Games, the Unique Games
Conjecture (following the `Mathlib` `RiemannHypothesis` / `PaperLib/CONJECTURES.md` pattern),
and $d$-ary Unique Games:

1. **Gap promise $\mathrm{NP}$-hardness (`Computability.IsPromiseNPHard`)**:
   - Polynomial-time reductions separating `Yes` and `No` promise sets for all `InNP` languages,
     Cook–Levin equivalence with `ThreeSATInstance` reductions, monotonicity, transitivity, and
     $\mathrm{P} = \mathrm{NP}$ separation collapse.
2. **Unique Games and `Computability.UniqueGamesConjecture` (`Prop`)**:
   - `Computability.UniqueGameConstraint`, `Computability.UniqueGame`, `IsBipartite`, `IsSimple`,
     `assignValue`, `optValue`, and prefix-free unary bit-string encoding `encodeUniqueGame`.
   - Concrete $4$-vertex alphabet-$3$ witness (`samorodnitskyTrevisanExampleUG`) with exact optimum
     value $3/4$.
   - `Computability.UniqueGamesConjectureBipartiteAt`,
     `Computability.UniqueGamesConjectureGeneralAt`, and `Computability.UniqueGamesConjecture :
     Prop`, paired with `_def`/`_iff` unfoldings, `ThreeSAT` equivalence, unconditional $\gamma \ge
     1$ validity, and unconditional $\sigma = 1$ ($\gamma < 1$) and $\gamma < 0$ refutations.
3. **$d$-ary Unique Games**:
   - `Computability.DAryUniqueGameConstraint`, `Computability.DAryUniqueGame`,
     `HasDistinctConstraints`, `strongValue`, `weakValue`, `strongValue_le_weakValue`, and
     `encodeDAryUniqueGame`.

## Main declarations

* `Computability.IsPromiseNPHard`, `Computability.isPromiseNPHard_iff_threeSAT_reducible`,
  `Computability.IsPromiseNPHard.trans`, `Computability.inP_of_isPromiseNPHard_separator`.
* `Computability.UniqueGameConstraint`, `Computability.UniqueGame`,
  `Computability.encodeUniqueGame`, `Computability.samorodnitskyTrevisanExampleUG`,
  `Computability.samorodnitskyTrevisanExampleUG_optValue`.
* `Computability.UniqueGamesConjectureBipartiteAt`,
  `Computability.UniqueGamesConjectureGeneralAt`, `Computability.UniqueGamesConjecture`,
  `Computability.uniqueGamesConjecture_iff_threeSAT`,
  `Computability.uniqueGamesConjectureBipartiteAt_of_one_le`,
  `Computability.not_uniqueGamesConjectureBipartiteAt_one_of_lt_one`,
  `Computability.not_uniqueGamesConjectureBipartiteAt_of_neg`.
* `Computability.DAryUniqueGameConstraint`, `Computability.DAryUniqueGame`,
  `Computability.DAryUniqueGame.strongValue_le_weakValue`, `Computability.encodeDAryUniqueGame`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Computability

/-! ### 1. Promise-Problem $\mathrm{NP}$-Hardness and Cook–Levin Equivalences -/

/-- Promise-problem $\mathrm{NP}$-hardness: distinguishing `Yes` from `No` under encoding `eb` is
$\mathrm{NP}$-hard if every `InNP` language over a finite alphabet admits a polynomial-time
reduction mapping yes-instances into `Yes` and no-instances into `No`. -/
def IsPromiseNPHard {β βΓ : Type} (eb : β → List βΓ) (Yes No : Set β) : Prop :=
  ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L →
    ∃ f : α → β, ComputableInPolyTime ea eb f ∧
      (∀ x, x ∈ L → f x ∈ Yes) ∧ (∀ x, x ∉ L → f x ∈ No)

/-- Definitional unfolding of `Computability.IsPromiseNPHard`. -/
lemma isPromiseNPHard_def {β βΓ : Type} (eb : β → List βΓ) (Yes No : Set β) :
    IsPromiseNPHard eb Yes No =
      (∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L →
        ∃ f : α → β, ComputableInPolyTime ea eb f ∧
          (∀ x, x ∈ L → f x ∈ Yes) ∧ (∀ x, x ∉ L → f x ∈ No)) := rfl

/-- Equivalence characterization of `Computability.IsPromiseNPHard`. -/
lemma isPromiseNPHard_iff {β βΓ : Type} {eb : β → List βΓ} {Yes No : Set β} :
    IsPromiseNPHard eb Yes No ↔
      ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L →
        ∃ f : α → β, ComputableInPolyTime ea eb f ∧
          (∀ x, x ∈ L → f x ∈ Yes) ∧ (∀ x, x ∉ L → f x ∈ No) := Iff.rfl

/-- Monotonicity of `Computability.IsPromiseNPHard` under enlarging `Yes` and `No`. -/
theorem IsPromiseNPHard.mono {β βΓ : Type} {eb : β → List βΓ} {Yes₁ Yes₂ No₁ No₂ : Set β}
    (h : IsPromiseNPHard eb Yes₁ No₁) (hY : Yes₁ ⊆ Yes₂) (hN : No₁ ⊆ No₂) :
    IsPromiseNPHard eb Yes₂ No₂ := by
  intro α αΓ _ ea L hL
  obtain ⟨f, hfP, hfY, hfN⟩ := h ea L hL
  exact ⟨f, hfP, fun x hx ↦ hY (hfY x hx), fun x hx ↦ hN (hfN x hx)⟩

/-- Transitivity of `Computability.IsPromiseNPHard` along a polynomial-time gap reduction. -/
theorem IsPromiseNPHard.trans {β γ βΓ γΓ : Type} {eb : β → List βΓ} {ec : γ → List γΓ}
    {Yes₁ No₁ : Set β} {Yes₂ No₂ : Set γ} (h : IsPromiseNPHard eb Yes₁ No₁)
    {g : β → γ} (hgP : ComputableInPolyTime eb ec g)
    (hgY : ∀ y ∈ Yes₁, g y ∈ Yes₂) (hgN : ∀ y ∈ No₁, g y ∈ No₂) :
    IsPromiseNPHard ec Yes₂ No₂ := by
  intro α αΓ _ ea L hL
  obtain ⟨f, hfP, hfY, hfN⟩ := h ea L hL
  exact ⟨g ∘ f, hfP.comp hgP, fun x hx ↦ hgY _ (hfY x hx), fun x hx ↦ hgN _ (hfN x hx)⟩

/-- **Cook–Levin characterization of promise $\mathrm{NP}$-hardness**: `IsPromiseNPHard eb Yes No`
holds iff canonical `threeSATLanguage` polynomial-time reduces to `(Yes, No)`. -/
theorem isPromiseNPHard_iff_threeSAT_reducible {β βΓ : Type} {eb : β → List βΓ}
    {Yes No : Set β} :
    IsPromiseNPHard eb Yes No ↔
      ∃ f : ThreeSATInstance → β, ComputableInPolyTime encodeThreeSAT eb f ∧
        (∀ Φ, Φ ∈ threeSATLanguage → f Φ ∈ Yes) ∧
        (∀ Φ, Φ ∉ threeSATLanguage → f Φ ∈ No) := by
  constructor
  · intro h
    exact h encodeThreeSAT threeSATLanguage threeSATLanguage_inNP
  · rintro ⟨f, hfP, hfY, hfN⟩ α αΓ _ ea L hL
    have hred := polyTimeManyOneReducible_of_inNP_threeSAT hL
    rcases polyTimeManyOneReducible_iff.mp hred with ⟨r, hrP, hriff⟩
    exact ⟨f ∘ r, hrP.comp hfP,
      fun x hx ↦ hfY (r x) ((hriff x).mp hx),
      fun x hx ↦ hfN (r x) (fun hmem ↦ hx ((hriff x).mpr hmem))⟩

/-- Reduction from `threeSATLanguage` to `(L, Lᶜ)` yields `IsPromiseNPHard eb L Lᶜ`. -/
theorem isPromiseNPHard_compl_of_threeSAT_reducible {β βΓ : Type} {eb : β → List βΓ}
    {L : Set β} (h : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage L) :
    IsPromiseNPHard eb L Lᶜ := by
  rcases polyTimeManyOneReducible_iff.mp h with ⟨f, hfP, hfiff⟩
  exact isPromiseNPHard_iff_threeSAT_reducible.mpr
    ⟨f, hfP, fun Φ hΦ ↦ (hfiff Φ).mp hΦ, fun Φ hΦ hmem ↦ hΦ ((hfiff Φ).mpr hmem)⟩

/-- If a polynomial-time decidable set `S` separates `Yes` from `No`, then `IsPromiseNPHard eb Yes
No` collapses every finite-alphabet `InNP` language into `InP`. -/
theorem inP_of_isPromiseNPHard_separator {β βΓ : Type} {eb : β → List βΓ} {Yes No S : Set β}
    (hHard : IsPromiseNPHard eb Yes No) (hS : InP eb S)
    (hY : Yes ⊆ S) (hN : Disjoint No S)
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {L : Set α} (hL : InNP ea L) :
    InP ea L := by
  obtain ⟨f, hfP, hfY, hfN⟩ := hHard ea L hL
  refine InP.of_manyOneReducible ?_ hS
  refine polyTimeManyOneReducible_iff.mpr ⟨f, hfP, fun x ↦ ⟨fun hx ↦ hY (hfY x hx), ?_⟩⟩
  intro hfx
  by_contra hx
  exact Set.disjoint_left.mp hN (hfN x hx) hfx

/-! ### 2. Unique Games, Value Functionals, and the $3/4$-Value Witness -/

/-- A binary permutation constraint `A dst = perm (A src)` over `n` variables and alphabet
`Fin σ`. -/
structure UniqueGameConstraint (n σ : ℕ) where
  /-- Source variable index $x \in \{0, \dots, n - 1\}$. -/
  src : Fin n
  /-- Target variable index $y \in \{0, \dots, n - 1\}$. -/
  dst : Fin n
  /-- Bijection $\pi_{x, y} : \mathrm{Fin}\,\sigma \simeq \mathrm{Fin}\,\sigma$. -/
  perm : Equiv.Perm (Fin σ)

namespace UniqueGameConstraint

/-- An assignment `A : Fin n → Fin σ` satisfies `c` iff `A c.dst = c.perm (A c.src)`. -/
def Satisfies {n σ : ℕ} (c : UniqueGameConstraint n σ) (A : Fin n → Fin σ) : Prop :=
  A c.dst = c.perm (A c.src)

/-- Definitional unfolding of `UniqueGameConstraint.Satisfies`. -/
lemma satisfies_def {n σ : ℕ} (c : UniqueGameConstraint n σ) (A : Fin n → Fin σ) :
    c.Satisfies A = (A c.dst = c.perm (A c.src)) := rfl

/-- Decidability of `UniqueGameConstraint.Satisfies`. -/
instance instDecidableSatisfies {n σ : ℕ} (c : UniqueGameConstraint n σ)
    (A : Fin n → Fin σ) : Decidable (c.Satisfies A) :=
  inferInstanceAs (Decidable (A c.dst = c.perm (A c.src)))

end UniqueGameConstraint

/-- A finite Unique Game instance over alphabet `Fin σ`. -/
structure UniqueGame (σ : ℕ) where
  /-- Number of variables $|V|$. -/
  numVars : ℕ
  /-- List of binary permutation constraints. -/
  constraints : List (UniqueGameConstraint numVars σ)

namespace UniqueGame

/-- Bipartiteness of the directed constraint graph of `G`: variables partition into `false` (left)
and `true` (right) with every constraint directed from `false` to `true`. -/
def IsBipartite {σ : ℕ} (G : UniqueGame σ) : Prop :=
  ∃ side : Fin G.numVars → Bool,
    ∀ c ∈ G.constraints, side c.src = false ∧ side c.dst = true

/-- Definitional unfolding of `UniqueGame.IsBipartite`. -/
lemma isBipartite_def {σ : ℕ} (G : UniqueGame σ) :
    G.IsBipartite = ∃ side : Fin G.numVars → Bool,
      ∀ c ∈ G.constraints, side c.src = false ∧ side c.dst = true := rfl

/-- Simplicity of the constraint graph of `G`: no duplicate `(src, dst)` variable pairs. -/
def IsSimple {σ : ℕ} (G : UniqueGame σ) : Prop :=
  (G.constraints.map fun c ↦ (c.src, c.dst)).Nodup

/-- Definitional unfolding of `UniqueGame.IsSimple`. -/
lemma isSimple_def {σ : ℕ} (G : UniqueGame σ) :
    G.IsSimple = (G.constraints.map fun c ↦ (c.src, c.dst)).Nodup := rfl

/-- Fraction of constraints in `G` satisfied by assignment `A` ($1$ if `G.constraints = []`). -/
noncomputable def assignValue {σ : ℕ} (G : UniqueGame σ) (A : Fin G.numVars → Fin σ) : ℝ :=
  if G.constraints.isEmpty then 1
  else ((G.constraints.countP fun c ↦ decide (c.Satisfies A)) : ℝ) / G.constraints.length

/-- Definitional unfolding of `UniqueGame.assignValue`. -/
lemma assignValue_def {σ : ℕ} (G : UniqueGame σ) (A : Fin G.numVars → Fin σ) :
    G.assignValue A =
      if G.constraints.isEmpty then 1
      else ((G.constraints.countP fun c ↦ decide (c.Satisfies A)) : ℝ) /
        G.constraints.length := rfl

/-- Optimum value $\mathrm{val}(G) = \max_{A : V \to \mathrm{Fin}\,\sigma} \mathrm{val}(G, A)$
($0$ when the assignment space is empty, i.e., `σ = 0` and `G.numVars ≥ 1`). -/
noncomputable def optValue {σ : ℕ} (G : UniqueGame σ) : ℝ :=
  if h : (univ : Finset (Fin G.numVars → Fin σ)).Nonempty then
    univ.sup' h G.assignValue
  else 0

/-- Definitional unfolding of `UniqueGame.optValue`. -/
lemma optValue_def {σ : ℕ} (G : UniqueGame σ) :
    G.optValue =
      if h : (univ : Finset (Fin G.numVars → Fin σ)).Nonempty then
        univ.sup' h G.assignValue
      else 0 := rfl

/-- Every assignment value lies in $[0, 1]$. -/
lemma assignValue_mem_Icc {σ : ℕ} (G : UniqueGame σ) (A : Fin G.numVars → Fin σ) :
    0 ≤ G.assignValue A ∧ G.assignValue A ≤ 1 := by
  rw [assignValue_def]
  split_ifs with hemp
  · exact ⟨by norm_num, le_rfl⟩
  · have hpos : (0 : ℝ) < G.constraints.length := by
      have hne : G.constraints ≠ [] := List.isEmpty_iff.not.mp hemp
      exact_mod_cast List.length_pos_iff.mpr hne
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
    exact_mod_cast List.countP_le_length

/-- Every assignment's value is at most `G.optValue`. -/
lemma assignValue_le_optValue {σ : ℕ} (G : UniqueGame σ) (A : Fin G.numVars → Fin σ) :
    G.assignValue A ≤ G.optValue := by
  have hne : (univ : Finset (Fin G.numVars → Fin σ)).Nonempty := ⟨A, mem_univ A⟩
  rw [optValue_def]
  simp only [hne, ↓reduceDIte]
  exact le_sup' G.assignValue (mem_univ A)

/-- Upper bound on `G.optValue` from a uniform bound over all assignments ($\sigma \ge 1$). -/
lemma optValue_le_of_forall {σ : ℕ} (hσ : 1 ≤ σ) (G : UniqueGame σ) {B : ℝ}
    (hB : ∀ A : Fin G.numVars → Fin σ, G.assignValue A ≤ B) :
    G.optValue ≤ B := by
  have hne : (univ : Finset (Fin G.numVars → Fin σ)).Nonempty :=
    ⟨fun _ ↦ ⟨0, by omega⟩, mem_univ _⟩
  rw [optValue_def]
  simp only [hne, ↓reduceDIte, sup'_le_iff]
  exact fun A _ ↦ hB A

/-- For $\sigma \ge 1$, there exists an optimal assignment attaining `G.optValue`. -/
theorem exists_assignValue_eq_optValue {σ : ℕ} (hσ : 1 ≤ σ) (G : UniqueGame σ) :
    ∃ A : Fin G.numVars → Fin σ, G.assignValue A = G.optValue := by
  have hne : (univ : Finset (Fin G.numVars → Fin σ)).Nonempty :=
    ⟨fun _ ↦ ⟨0, by omega⟩, mem_univ _⟩
  rw [optValue_def]
  simp only [hne, ↓reduceDIte]
  obtain ⟨A, -, hA⟩ := exists_mem_eq_sup' hne G.assignValue
  exact ⟨A, hA.symm⟩

/-- `G.optValue` always lies in $[0, 1]$. -/
theorem optValue_mem_Icc {σ : ℕ} (G : UniqueGame σ) :
    0 ≤ G.optValue ∧ G.optValue ≤ 1 := by
  rw [optValue_def]
  split_ifs with hne
  · refine ⟨(G.assignValue_mem_Icc hne.choose).1.trans (le_sup' G.assignValue hne.choose_spec), ?_⟩
    rw [sup'_le_iff]
    exact fun A _ ↦ (G.assignValue_mem_Icc A).2
  · exact ⟨le_rfl, by norm_num⟩

/-- Over a $1$-element alphabet $\sigma = 1$, every Unique Game has optimum value $1$. -/
@[simp, grind =]
theorem optValue_one (G : UniqueGame 1) : G.optValue = 1 := by
  obtain ⟨A, hA⟩ := exists_assignValue_eq_optValue (le_refl 1) G
  rw [← hA, assignValue_def]
  split_ifs with hemp
  · rfl
  · have hall : (G.constraints.countP fun c ↦ decide (c.Satisfies A)) = G.constraints.length := by
      rw [List.countP_eq_length]
      intro c _
      simp only [decide_eq_true_eq]
      exact Subsingleton.elim _ _
    have hpos : (G.constraints.length : ℝ) ≠ 0 := by
      have hne : G.constraints ≠ [] := List.isEmpty_iff.not.mp hemp
      exact_mod_cast (List.length_pos_iff.mpr hne).ne'
    rw [hall, div_self hpos]

end UniqueGame

/-- Cyclic $3$-permutation $0 \mapsto 1 \mapsto 2 \mapsto 0$ on `Fin 3` used in the $4$-vertex
alphabet-$3$ Unique Game witness. -/
def cycleThreePerm : Equiv.Perm (Fin 3) where
  toFun x := ⟨(x.1 + 1) % 3, by omega⟩
  invFun x := ⟨(x.1 + 2) % 3, by omega⟩
  left_inv x := by ext; dsimp; omega
  right_inv x := by ext; dsimp; omega

/-- Concrete $4$-vertex alphabet-$3$ Unique Game with three identity constraints and one cyclic
shift constraint. -/
def samorodnitskyTrevisanExampleUG : UniqueGame 3 where
  numVars := 4
  constraints :=
    [ ⟨⟨0, by decide⟩, ⟨2, by decide⟩, Equiv.swap ⟨0, by decide⟩ ⟨2, by decide⟩⟩,
      ⟨⟨1, by decide⟩, ⟨2, by decide⟩, Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩⟩,
      ⟨⟨1, by decide⟩, ⟨0, by decide⟩, 1⟩,
      ⟨⟨1, by decide⟩, ⟨3, by decide⟩, cycleThreePerm⟩ ]

/-- The $4$-vertex alphabet-$3$ cyclic Unique Game `samorodnitskyTrevisanExampleUG` has exact
optimum value $3/4$. -/
theorem samorodnitskyTrevisanExampleUG_optValue :
    samorodnitskyTrevisanExampleUG.optValue = 3 / 4 := by
  have hge : (3 / 4 : ℝ) ≤ samorodnitskyTrevisanExampleUG.optValue := by
    let A₀ : Fin samorodnitskyTrevisanExampleUG.numVars → Fin 3 := ![1, 1, 2, 2]
    have hval : samorodnitskyTrevisanExampleUG.assignValue A₀ = 3 / 4 := by
      rw [UniqueGame.assignValue_def]
      have hcnt :
          (samorodnitskyTrevisanExampleUG.constraints.countP fun c ↦ decide (c.Satisfies A₀)) =
            3 := by decide
      have hlen : samorodnitskyTrevisanExampleUG.constraints.length = 4 := rfl
      have hemp : samorodnitskyTrevisanExampleUG.constraints.isEmpty = false := rfl
      simp only [hemp, Bool.false_eq_true, ↓reduceIte, hcnt, hlen]
      norm_num
    exact hval ▸ samorodnitskyTrevisanExampleUG.assignValue_le_optValue A₀
  have hle : samorodnitskyTrevisanExampleUG.optValue ≤ 3 / 4 := by
    obtain ⟨A, hA⟩ :=
      UniqueGame.exists_assignValue_eq_optValue (by decide) samorodnitskyTrevisanExampleUG
    rw [← hA, UniqueGame.assignValue_def]
    have hemp : samorodnitskyTrevisanExampleUG.constraints.isEmpty = false := rfl
    have hlen : samorodnitskyTrevisanExampleUG.constraints.length = 4 := rfl
    simp only [hemp, Bool.false_eq_true, ↓reduceIte, hlen]
    have hle3 :
        (samorodnitskyTrevisanExampleUG.constraints.countP fun c ↦ decide (c.Satisfies A)) ≤ 3 := by
      by_contra hgt
      have hge4 :
          4 ≤ (samorodnitskyTrevisanExampleUG.constraints.countP fun c ↦
            decide (c.Satisfies A)) := by omega
      have hle4 :
          (samorodnitskyTrevisanExampleUG.constraints.countP fun c ↦
            decide (c.Satisfies A)) ≤ 4 := List.countP_le_length
      have heq4 :
          (samorodnitskyTrevisanExampleUG.constraints.countP fun c ↦
            decide (c.Satisfies A)) = 4 := by omega
      have hall := List.countP_eq_length.mp heq4
      let v0 : Fin samorodnitskyTrevisanExampleUG.numVars := ⟨0, by decide⟩
      let v1 : Fin samorodnitskyTrevisanExampleUG.numVars := ⟨1, by decide⟩
      let v2 : Fin samorodnitskyTrevisanExampleUG.numVars := ⟨2, by decide⟩
      have hc0 : A v2 = (Equiv.swap (0 : Fin 3) 2) (A v0) :=
        of_decide_eq_true (hall (samorodnitskyTrevisanExampleUG.constraints[0]'(by decide))
          (List.getElem_mem (by decide)))
      have hc1 : A v2 = (Equiv.swap (1 : Fin 3) 2) (A v1) :=
        of_decide_eq_true (hall (samorodnitskyTrevisanExampleUG.constraints[1]'(by decide))
          (List.getElem_mem (by decide)))
      have hc2 : A v0 = A v1 :=
        of_decide_eq_true (hall (samorodnitskyTrevisanExampleUG.constraints[2]'(by decide))
          (List.getElem_mem (by decide)))
      rw [hc2] at hc0
      have heq_perm : (Equiv.swap (0 : Fin 3) 2) (A v1) = (Equiv.swap (1 : Fin 3) 2) (A v1) :=
        hc0.symm.trans hc1
      have hno : ∀ x : Fin 3, (Equiv.swap (0 : Fin 3) 2) x ≠ (Equiv.swap (1 : Fin 3) 2) x := by
        decide
      exact hno (A v1) heq_perm
    have hcast :
        ((samorodnitskyTrevisanExampleUG.constraints.countP fun c ↦
          decide (c.Satisfies A)) : ℝ) ≤ 3 := by exact_mod_cast hle3
    linarith
  linarith

/-! ### 3. Prefix-Free Unary Encoding of `UniqueGame` and `UniqueGamesConjecture` -/

/-- Canonical prefix-free unary bit-string encoding of a `UniqueGame σ`: `numVars` followed by
`2 + σ` unary tokens per constraint (`src`, `dst`, and `(c.perm a).val` for `a ∈ Fin σ`). -/
def encodeUniqueGame (σ : ℕ) (G : UniqueGame σ) : List Bool :=
  encodeUnaryNat G.numVars ++ G.constraints.flatMap fun c ↦
    encodeUnaryNat c.src.1 ++ encodeUnaryNat c.dst.1 ++
      (List.finRange σ).flatMap fun a ↦ encodeUnaryNat (c.perm a).1

/-- Definitional unfolding of `Computability.encodeUniqueGame`. -/
lemma encodeUniqueGame_def (σ : ℕ) (G : UniqueGame σ) :
    encodeUniqueGame σ G =
      encodeUnaryNat G.numVars ++ G.constraints.flatMap fun c ↦
        encodeUnaryNat c.src.1 ++ encodeUnaryNat c.dst.1 ++
          (List.finRange σ).flatMap fun a ↦ encodeUnaryNat (c.perm a).1 := rfl

/-- Parameterized bipartite Unique Games Conjecture predicate at gap parameter `γ` and alphabet
size `σ`. -/
def UniqueGamesConjectureBipartiteAt (γ : ℝ) (σ : ℕ) : Prop :=
  1 ≤ σ ∧ IsPromiseNPHard (encodeUniqueGame σ)
    {G : UniqueGame σ | G.IsBipartite ∧ 1 - γ ≤ G.optValue}
    {G : UniqueGame σ | G.IsBipartite ∧ G.optValue ≤ γ}

/-- Definitional unfolding of `Computability.UniqueGamesConjectureBipartiteAt`. -/
lemma uniqueGamesConjectureBipartiteAt_def (γ : ℝ) (σ : ℕ) :
    UniqueGamesConjectureBipartiteAt γ σ =
      (1 ≤ σ ∧ IsPromiseNPHard (encodeUniqueGame σ)
        {G : UniqueGame σ | G.IsBipartite ∧ 1 - γ ≤ G.optValue}
        {G : UniqueGame σ | G.IsBipartite ∧ G.optValue ≤ γ}) := rfl

/-- Parameterized general (not necessarily bipartite) Unique Games Conjecture predicate at `(γ,
σ)`. -/
def UniqueGamesConjectureGeneralAt (γ : ℝ) (σ : ℕ) : Prop :=
  1 ≤ σ ∧ IsPromiseNPHard (encodeUniqueGame σ)
    {G : UniqueGame σ | 1 - γ ≤ G.optValue}
    {G : UniqueGame σ | G.optValue ≤ γ}

/-- Definitional unfolding of `Computability.UniqueGamesConjectureGeneralAt`. -/
lemma uniqueGamesConjectureGeneralAt_def (γ : ℝ) (σ : ℕ) :
    UniqueGamesConjectureGeneralAt γ σ =
      (1 ≤ σ ∧ IsPromiseNPHard (encodeUniqueGame σ)
        {G : UniqueGame σ | 1 - γ ≤ G.optValue}
        {G : UniqueGame σ | G.optValue ≤ γ}) := rfl

/-- **Khot's Unique Games Conjecture** (Khot 2002): for every
$\gamma > 0$, there exists an alphabet size $\sigma \ge 1$ such that distinguishing bipartite
Unique Games of value at least $1 - \gamma$ from bipartite Unique Games of value at most $\gamma$
is $\mathrm{NP}$-hard. -/
def UniqueGamesConjecture : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ σ : ℕ, UniqueGamesConjectureBipartiteAt γ σ

/-- Definitional unfolding of `Computability.UniqueGamesConjecture`. -/
lemma uniqueGamesConjecture_def :
    UniqueGamesConjecture =
      (∀ γ : ℝ, 0 < γ → ∃ σ : ℕ, UniqueGamesConjectureBipartiteAt γ σ) := rfl

/-- Equivalence characterization of `Computability.UniqueGamesConjecture`. -/
@[simp, grind =]
lemma uniqueGamesConjecture_iff :
    UniqueGamesConjecture ↔
      ∀ γ : ℝ, 0 < γ → ∃ σ : ℕ, UniqueGamesConjectureBipartiteAt γ σ := Iff.rfl

/-- Bipartite gap hardness implies general Unique Games gap hardness at the same `(γ, σ)`. -/
theorem uniqueGamesConjectureGeneralAt_of_bipartite {γ : ℝ} {σ : ℕ}
    (h : UniqueGamesConjectureBipartiteAt γ σ) :
    UniqueGamesConjectureGeneralAt γ σ :=
  ⟨h.1, IsPromiseNPHard.mono h.2 (fun _ hG ↦ hG.2) (fun _ hG ↦ hG.2)⟩

/-- Monotonicity of `UniqueGamesConjectureBipartiteAt` in the error parameter $\gamma$. -/
theorem uniqueGamesConjectureBipartiteAt_mono {γ₁ γ₂ : ℝ} {σ : ℕ} (hγ : γ₁ ≤ γ₂)
    (h : UniqueGamesConjectureBipartiteAt γ₁ σ) :
    UniqueGamesConjectureBipartiteAt γ₂ σ :=
  ⟨h.1, IsPromiseNPHard.mono h.2 (fun _ hG ↦ And.intro hG.1 (by linarith [hG.2]))
    (fun _ hG ↦ And.intro hG.1 (hG.2.trans hγ))⟩

/-- **Cook–Levin 3-SAT reformulation** of `UniqueGamesConjecture`. -/
theorem uniqueGamesConjecture_iff_threeSAT :
    UniqueGamesConjecture ↔
      ∀ γ : ℝ, 0 < γ → ∃ σ : ℕ, 1 ≤ σ ∧
        ∃ f : ThreeSATInstance → UniqueGame σ,
          ComputableInPolyTime encodeThreeSAT (encodeUniqueGame σ) f ∧
          (∀ Φ ∈ threeSATLanguage, (f Φ).IsBipartite ∧ 1 - γ ≤ (f Φ).optValue) ∧
          (∀ Φ ∉ threeSATLanguage, (f Φ).IsBipartite ∧ (f Φ).optValue ≤ γ) := by
  simp only [uniqueGamesConjecture_iff, uniqueGamesConjectureBipartiteAt_def,
    isPromiseNPHard_iff_threeSAT_reducible]
  rfl

/-- **Unconditional $\gamma \ge 1$ boundary theorem**: for every $\gamma \ge 1$,
`UniqueGamesConjectureBipartiteAt γ 1` holds unconditionally under standard Lean axioms. -/
theorem uniqueGamesConjectureBipartiteAt_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) :
    UniqueGamesConjectureBipartiteAt γ 1 := by
  refine ⟨le_refl 1, isPromiseNPHard_iff_threeSAT_reducible.mpr ?_⟩
  let G₀ : UniqueGame 1 := ⟨0, []⟩
  have hbip : G₀.IsBipartite := ⟨Fin.elim0, fun _ hc ↦ by cases hc⟩
  have hval : G₀.optValue = 1 := UniqueGame.optValue_one G₀
  refine ⟨fun _ ↦ G₀, computableInPolyTime_const _ _ G₀,
    fun _ _ ↦ ⟨hbip, by linarith⟩, fun _ _ ↦ ⟨hbip, by linarith⟩⟩

/-- **Unconditional $\sigma = 1$ sharpness refutation**: for every $\gamma < 1$, alphabet size
$\sigma = 1$ cannot realize `UniqueGamesConjectureBipartiteAt γ 1` because every `UniqueGame 1`
has optimum value $1 > \gamma$. -/
theorem not_uniqueGamesConjectureBipartiteAt_one_of_lt_one {γ : ℝ} (hγ : γ < 1) :
    ¬ UniqueGamesConjectureBipartiteAt γ 1 := by
  rintro ⟨-, hHard⟩
  obtain ⟨f, -, -, hfN⟩ := isPromiseNPHard_iff_threeSAT_reducible.mp hHard
  have hno := (hfN unsatWitnessThreeSAT unsatWitnessThreeSAT_not_mem).2
  rw [UniqueGame.optValue_one] at hno
  linarith

/-- **Unconditional $\gamma < 0$ refutation**: no alphabet size $\sigma$ can satisfy
`UniqueGamesConjectureBipartiteAt γ σ` for $\gamma < 0$. -/
theorem not_uniqueGamesConjectureBipartiteAt_of_neg {γ : ℝ} (hγ : γ < 0) (σ : ℕ) :
    ¬ UniqueGamesConjectureBipartiteAt γ σ := by
  rintro ⟨-, hHard⟩
  obtain ⟨f, -, -, hfN⟩ := isPromiseNPHard_iff_threeSAT_reducible.mp hHard
  have hno := (hfN unsatWitnessThreeSAT unsatWitnessThreeSAT_not_mem).2
  have hnn := ((f unsatWitnessThreeSAT).optValue_mem_Icc).1
  linarith

/-! ### 4. $d$-Ary Unique Games and Prefix-Free Unary Encoding -/

/-- A $d$-ary Unique Game constraint over `n` variables and alphabet `Fin σ`. -/
structure DAryUniqueGameConstraint (d n σ : ℕ) where
  /-- Tuple of $d$ queried variable indices. -/
  vars : Fin d → Fin n
  /-- Tuple of $d$ alphabet permutations. -/
  perms : Fin d → Equiv.Perm (Fin σ)

namespace DAryUniqueGameConstraint

/-- Distinctness of the $d$ variables in a $d$-ary constraint. -/
def HasDistinctVars {d n σ : ℕ} (c : DAryUniqueGameConstraint d n σ) : Prop :=
  Function.Injective c.vars

/-- Strong satisfaction: all $d$ permuted labels `c.perms p (A (c.vars p))` are equal. -/
def StronglySatisfies {d n σ : ℕ} (c : DAryUniqueGameConstraint d n σ)
    (A : Fin n → Fin σ) : Prop :=
  ∀ p q : Fin d, c.perms p (A (c.vars p)) = c.perms q (A (c.vars q))

theorem stronglySatisfies_def {d n σ : ℕ} (c : DAryUniqueGameConstraint d n σ)
    (A : Fin n → Fin σ) :
    c.StronglySatisfies A ↔ ∀ p q : Fin d, c.perms p (A (c.vars p)) = c.perms q (A (c.vars q)) :=
  Iff.rfl

/-- Weak satisfaction: the $d$ permuted labels are not all distinct, i.e., some two distinct
positions $p \ne q$ agree. -/
def WeaklySatisfies {d n σ : ℕ} (c : DAryUniqueGameConstraint d n σ)
    (A : Fin n → Fin σ) : Prop :=
  ∃ p q : Fin d, p ≠ q ∧ c.perms p (A (c.vars p)) = c.perms q (A (c.vars q))

/-- Decidability of `StronglySatisfies`. -/
instance instDecidableStronglySatisfies {d n σ : ℕ} (c : DAryUniqueGameConstraint d n σ)
    (A : Fin n → Fin σ) : Decidable (c.StronglySatisfies A) :=
  inferInstanceAs (Decidable (∀ p q : Fin d, c.perms p (A (c.vars p)) = c.perms q (A (c.vars q))))

/-- Decidability of `WeaklySatisfies`. -/
instance instDecidableWeaklySatisfies {d n σ : ℕ} (c : DAryUniqueGameConstraint d n σ)
    (A : Fin n → Fin σ) : Decidable (c.WeaklySatisfies A) :=
  inferInstanceAs (Decidable (∃ p q : Fin d,
    p ≠ q ∧ c.perms p (A (c.vars p)) = c.perms q (A (c.vars q))))

/-- For $d \ge 2$, strong satisfaction implies weak satisfaction. -/
theorem StronglySatisfies.weaklySatisfies {d n σ : ℕ} (hd : 2 ≤ d)
    {c : DAryUniqueGameConstraint d n σ} {A : Fin n → Fin σ} (h : c.StronglySatisfies A) :
    c.WeaklySatisfies A :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], h _ _⟩

end DAryUniqueGameConstraint

/-- A finite $d$-ary Unique Game over alphabet `Fin σ`. -/
structure DAryUniqueGame (d σ : ℕ) where
  /-- Number of variables $|V|$. -/
  numVars : ℕ
  /-- List of $d$-ary permutation constraints. -/
  constraints : List (DAryUniqueGameConstraint d numVars σ)

namespace DAryUniqueGame

/-- Every constraint in `H` queries $d$ pairwise distinct variables. -/
def HasDistinctConstraints {d σ : ℕ} (H : DAryUniqueGame d σ) : Prop :=
  ∀ c ∈ H.constraints, c.HasDistinctVars

theorem hasDistinctConstraints_def {d σ : ℕ} (H : DAryUniqueGame d σ) :
    H.HasDistinctConstraints ↔ ∀ c ∈ H.constraints, c.HasDistinctVars := Iff.rfl

/-- Fraction of constraints in `H` strongly satisfied by `A` ($1$ if `H.constraints = []`). -/
noncomputable def strongAssignValue {d σ : ℕ} (H : DAryUniqueGame d σ)
    (A : Fin H.numVars → Fin σ) : ℝ :=
  if H.constraints.isEmpty then 1
  else ((H.constraints.countP fun c ↦ decide (c.StronglySatisfies A)) : ℝ) / H.constraints.length

theorem strongAssignValue_def {d σ : ℕ} (H : DAryUniqueGame d σ) (A : Fin H.numVars → Fin σ) :
    H.strongAssignValue A = if H.constraints.isEmpty then 1
      else ((H.constraints.countP fun c ↦ decide (c.StronglySatisfies A)) : ℝ) /
        H.constraints.length := rfl

/-- Fraction of constraints in `H` weakly satisfied by `A` ($1$ if `H.constraints = []`). -/
noncomputable def weakAssignValue {d σ : ℕ} (H : DAryUniqueGame d σ)
    (A : Fin H.numVars → Fin σ) : ℝ :=
  if H.constraints.isEmpty then 1
  else ((H.constraints.countP fun c ↦ decide (c.WeaklySatisfies A)) : ℝ) / H.constraints.length

theorem weakAssignValue_def {d σ : ℕ} (H : DAryUniqueGame d σ) (A : Fin H.numVars → Fin σ) :
    H.weakAssignValue A = if H.constraints.isEmpty then 1
      else ((H.constraints.countP fun c ↦ decide (c.WeaklySatisfies A)) : ℝ) /
        H.constraints.length := rfl

/-- Optimum strong value $\mathrm{sval}(H) = \max_A \mathrm{sval}(H, A)$. -/
noncomputable def strongValue {d σ : ℕ} (H : DAryUniqueGame d σ) : ℝ :=
  if h : (univ : Finset (Fin H.numVars → Fin σ)).Nonempty then
    univ.sup' h H.strongAssignValue
  else 0

theorem strongValue_def {d σ : ℕ} (H : DAryUniqueGame d σ) :
    H.strongValue = if h : (univ : Finset (Fin H.numVars → Fin σ)).Nonempty then
      univ.sup' h H.strongAssignValue else 0 := rfl

/-- Optimum weak value $\mathrm{wval}(H) = \max_A \mathrm{wval}(H, A)$. -/
noncomputable def weakValue {d σ : ℕ} (H : DAryUniqueGame d σ) : ℝ :=
  if h : (univ : Finset (Fin H.numVars → Fin σ)).Nonempty then
    univ.sup' h H.weakAssignValue
  else 0

theorem weakValue_def {d σ : ℕ} (H : DAryUniqueGame d σ) :
    H.weakValue = if h : (univ : Finset (Fin H.numVars → Fin σ)).Nonempty then
      univ.sup' h H.weakAssignValue else 0 := rfl

/-- Every assignment's strong value is at most `H.strongValue`. -/
lemma strongAssignValue_le_strongValue {d σ : ℕ} (H : DAryUniqueGame d σ)
    (A : Fin H.numVars → Fin σ) : H.strongAssignValue A ≤ H.strongValue := by
  have hne : (univ : Finset (Fin H.numVars → Fin σ)).Nonempty := ⟨A, mem_univ A⟩
  rw [strongValue]; simp only [hne, ↓reduceDIte]
  exact le_sup' H.strongAssignValue (mem_univ A)

/-- Upper bound on `H.weakValue` from a uniform bound over all assignments ($\sigma \ge 1$). -/
lemma weakValue_le_of_forall {d σ : ℕ} (hσ : 1 ≤ σ) (H : DAryUniqueGame d σ) {B : ℝ}
    (hB : ∀ A : Fin H.numVars → Fin σ, H.weakAssignValue A ≤ B) :
    H.weakValue ≤ B := by
  have hne : (univ : Finset (Fin H.numVars → Fin σ)).Nonempty :=
    ⟨fun _ ↦ ⟨0, by omega⟩, mem_univ _⟩
  rw [weakValue]; simp only [hne, ↓reduceDIte, sup'_le_iff]
  exact fun A _ ↦ hB A

/-- For $\sigma \ge 1$, there exists an assignment attaining `H.strongValue`. -/
theorem exists_strongAssignValue_eq_strongValue {d σ : ℕ} (hσ : 1 ≤ σ)
    (H : DAryUniqueGame d σ) :
    ∃ A : Fin H.numVars → Fin σ, H.strongAssignValue A = H.strongValue := by
  have hne : (univ : Finset (Fin H.numVars → Fin σ)).Nonempty :=
    ⟨fun _ ↦ ⟨0, by omega⟩, mem_univ _⟩
  rw [strongValue]; simp only [hne, ↓reduceDIte]
  obtain ⟨A, -, hA⟩ := exists_mem_eq_sup' hne H.strongAssignValue
  exact ⟨A, hA.symm⟩

/-- For $d \ge 2$, `H.strongValue ≤ H.weakValue`. -/
theorem strongValue_le_weakValue {d σ : ℕ} (hd : 2 ≤ d) (H : DAryUniqueGame d σ) :
    H.strongValue ≤ H.weakValue := by
  rw [strongValue, weakValue]
  split_ifs with hne
  · rw [sup'_le_iff]
    intro A hA
    refine le_trans ?_ (le_sup' H.weakAssignValue hA)
    rw [strongAssignValue, weakAssignValue]
    split_ifs with hemp
    · exact le_rfl
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast List.countP_mono_left fun c _ hc ↦
        decide_eq_true (DAryUniqueGameConstraint.StronglySatisfies.weaklySatisfies hd
          (of_decide_eq_true hc))
  · exact le_rfl

end DAryUniqueGame

/-- Canonical prefix-free unary bit-string encoding of `H : DAryUniqueGame d σ`. -/
def encodeDAryUniqueGame (d σ : ℕ) (H : DAryUniqueGame d σ) : List Bool :=
  encodeUnaryNat H.numVars ++ H.constraints.flatMap fun c ↦
    (List.finRange d).flatMap fun p ↦
      encodeUnaryNat (c.vars p).1 ++
        (List.finRange σ).flatMap fun b ↦ encodeUnaryNat (c.perms p b).1

/-- Definitional unfolding of `Computability.encodeDAryUniqueGame`. -/
lemma encodeDAryUniqueGame_def (d σ : ℕ) (H : DAryUniqueGame d σ) :
    encodeDAryUniqueGame d σ H =
      encodeUnaryNat H.numVars ++ H.constraints.flatMap fun c ↦
        (List.finRange d).flatMap fun p ↦
          encodeUnaryNat (c.vars p).1 ++
            (List.finRange σ).flatMap fun b ↦ encodeUnaryNat (c.perms p b).1 := rfl

/-! ### 5. Unary Token Decoding for `encodeUniqueGame` and `encodeDAryUniqueGame` -/

section UnaryTokenDecoding

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma ug_pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma ug_psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma ug_pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma ug_padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma ug_pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ug_psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma ug_pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma ug_peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

/-- Number of `false` delimiters in `ts.flatMap encodeUnaryNat` equals `ts.length`. -/
theorem falseBefore_end_flatMap_encodeUnaryNat :
    ∀ ts : List ℕ,
      falseBefore (ts.flatMap encodeUnaryNat) (ts.flatMap encodeUnaryNat).length = ts.length
  | [] => by simp [falseBefore_def]
  | k :: ts => by
    have hstep : ∀ rest : List Bool,
        falseBefore (encodeUnaryNat k ++ rest) (encodeUnaryNat k ++ rest).length =
          falseBefore rest rest.length + 1 := by
      intro rest
      have hlen : (encodeUnaryNat k ++ rest).length = k + 1 + rest.length := by
        simp [length_encodeUnaryNat]
      rw [hlen, falseBefore_def]
      have hrng : ∀ a b : ℕ, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
        intro a b
        induction b with
        | zero => simp
        | succ b ihb =>
          rw [← Nat.add_assoc, List.range_succ, ihb, List.range_succ, List.map_append,
            List.map_cons, List.map_nil, List.append_assoc]
      rw [hrng (k + 1) rest.length, List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      have h1 : ((List.range k).filter fun i ↦
          !((encodeUnaryNat k ++ rest).getD i false)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro q hq
        have hqk : q < k := List.mem_range.mp hq
        rw [encodeUnaryNat_def, List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hqk]), List.getElem?_replicate]
        simp [hqk]
      have h2 : ([k].filter fun i ↦
          !((encodeUnaryNat k ++ rest).getD i false)).length = 1 := by
        rw [List.filter_cons, encodeUnaryNat_def, List.append_assoc, List.singleton_append,
          List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
        simp
      have h3 : (((List.range rest.length).map (k + 1 + ·)).filter fun i ↦
          !((encodeUnaryNat k ++ rest).getD i false)).length =
          falseBefore rest rest.length := by
        rw [List.filter_map, List.length_map, falseBefore_def]
        congr 1
        refine List.filter_congr fun q _ ↦ ?_
        dsimp only [Function.comp_def]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp)]
        simp [show k + 1 + q - (k + 1) = q by omega]
      omega
    rw [List.flatMap_cons, hstep, falseBefore_end_flatMap_encodeUnaryNat ts, List.length_cons]

/-- Indexing into a uniform-width `List.flatMap` at block `j` and offset `r < w`. -/
theorem flatMap_block_getD {α : Type*} (w : ℕ) (f : α → List ℕ)
    (hf : ∀ a, (f a).length = w) (L : List α) (j r : ℕ) (hr : r < w) :
    (L.flatMap f).getD (w * j + r) 0 = (L[j]?.map fun a ↦ (f a).getD r 0).getD 0 := by
  induction L generalizing j with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; omega)]
      simp [List.getD_eq_getElem?_getD]
    | succ j' =>
      rw [Nat.mul_succ, List.getElem?_append_right (by rw [hf]; omega),
        show w * j' + w + r - (f a).length = w * j' + r by rw [hf]; omega,
        ← List.getD_eq_getElem?_getD, ih j']
      rfl

private def ugConstraintTokens {n σ : ℕ} (c : UniqueGameConstraint n σ) : List ℕ :=
  c.src.1 :: c.dst.1 :: (List.finRange σ).map fun a ↦ (c.perm a).1

private lemma length_ugConstraintTokens {n σ : ℕ} (c : UniqueGameConstraint n σ) :
    (ugConstraintTokens c).length = 2 + σ := by
  simp [ugConstraintTokens]; omega

private def ugAllTokens {σ : ℕ} (G : UniqueGame σ) : List ℕ :=
  G.numVars :: G.constraints.flatMap ugConstraintTokens

private lemma encodeUniqueGame_eq_flatMap_tokens {σ : ℕ} (G : UniqueGame σ) :
    encodeUniqueGame σ G = (ugAllTokens G).flatMap encodeUnaryNat := by
  rw [encodeUniqueGame_def, ugAllTokens, List.flatMap_cons, List.flatMap_assoc]
  congr 1
  refine List.flatMap_congr fun c _ ↦ ?_
  simp [ugConstraintTokens, List.flatMap_map, List.append_assoc]

private lemma sum_map_const_length {α : Type*} (f : α → List ℕ) (w : ℕ)
    (hf : ∀ a, (f a).length = w) :
    ∀ L : List α, (L.map fun a ↦ (f a).length).sum = w * L.length
  | [] => by simp
  | a :: as => by rw [List.map_cons, List.sum_cons, hf a, sum_map_const_length f w hf as,
      List.length_cons]; ring

private lemma falseBefore_encodeUniqueGame {σ : ℕ} (G : UniqueGame σ) :
    falseBefore (encodeUniqueGame σ G) (encodeUniqueGame σ G).length =
      1 + (2 + σ) * G.constraints.length := by
  rw [encodeUniqueGame_eq_flatMap_tokens, falseBefore_end_flatMap_encodeUnaryNat]
  simp only [ugAllTokens, List.length_cons, List.length_flatMap]
  rw [sum_map_const_length ugConstraintTokens (2 + σ) length_ugConstraintTokens]; ring

private lemma nthToken_ug_constraint {σ : ℕ} (G : UniqueGame σ) (j r : ℕ) (hr : r < 2 + σ) :
    nthUnaryToken (encodeUniqueGame σ G) ((2 + σ) * j + r + 1) =
      (G.constraints[j]?.map fun c ↦ (ugConstraintTokens c).getD r 0).getD 0 := by
  rw [encodeUniqueGame_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat, ugAllTokens,
    List.getD_cons_succ, flatMap_block_getD (2 + σ) ugConstraintTokens
      length_ugConstraintTokens G.constraints j r hr]

/-- Source variable index of constraint `j` in `G` (`0` if `j ≥ G.constraints.length`). -/
def ugConstraintSrc {σ : ℕ} (G : UniqueGame σ) (j : ℕ) : ℕ :=
  (G.constraints[j]?.map fun c ↦ c.src.1).getD 0

theorem ugConstraintSrc_def {σ : ℕ} (G : UniqueGame σ) (j : ℕ) :
    ugConstraintSrc G j = (G.constraints[j]?.map fun c ↦ c.src.1).getD 0 := rfl

/-- Target variable index of constraint `j` in `G` (`0` if `j ≥ G.constraints.length`). -/
def ugConstraintDst {σ : ℕ} (G : UniqueGame σ) (j : ℕ) : ℕ :=
  (G.constraints[j]?.map fun c ↦ c.dst.1).getD 0

theorem ugConstraintDst_def {σ : ℕ} (G : UniqueGame σ) (j : ℕ) :
    ugConstraintDst G j = (G.constraints[j]?.map fun c ↦ c.dst.1).getD 0 := rfl

/-- Forward permutation value `(c.perm a).val` of constraint `j` at `a : Fin σ` (`0` if out of
bounds). -/
def ugConstraintPermAt {σ : ℕ} (G : UniqueGame σ) (j : ℕ) (a : Fin σ) : ℕ :=
  (G.constraints[j]?.map fun c ↦ (c.perm a).1).getD 0

/-- Inverse permutation value `(c.perm.symm b).val` of constraint `j` at `b : Fin σ` (`0` if out of
bounds). -/
def ugConstraintInvPermAt {σ : ℕ} (G : UniqueGame σ) (j : ℕ) (b : Fin σ) : ℕ :=
  (List.finRange σ).foldr
    (fun a acc ↦ (if ugConstraintPermAt G j a = b.1 then a.1 else 0) + acc) 0

/-- Evaluation of `ugConstraintInvPermAt` on an in-bounds constraint index `j`. -/
theorem ugConstraintInvPermAt_of_lt {σ : ℕ} (G : UniqueGame σ) {j : ℕ}
    (hj : j < G.constraints.length) (b : Fin σ) :
    ugConstraintInvPermAt G j b = ((G.constraints[j]'hj).perm.symm b).1 := by
  let c := G.constraints[j]'hj
  have hperm : ∀ a : Fin σ, ugConstraintPermAt G j a = (c.perm a).1 := fun a ↦ by
    simp [ugConstraintPermAt, List.getElem?_eq_getElem hj, c]
  have hfold : ∀ L : List (Fin σ),
      L.foldr (fun a acc ↦ (if ugConstraintPermAt G j a = b.1 then a.1 else 0) + acc) 0 =
        (L.map fun a ↦ if (c.perm a).1 = b.1 then a.1 else 0).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons, hperm a, ih]
  rw [ugConstraintInvPermAt, hfold, ← Fin.sum_univ_def]
  have hiff : ∀ a : Fin σ, ((c.perm a).1 = b.1) ↔ a = c.perm.symm b := fun a ↦ by
    rw [← Fin.ext_iff]
    exact (Equiv.eq_symm_apply c.perm).symm
  simp_rw [hiff]
  simp [c]

private lemma ug_encode_id (σ : ℕ) :
    ComputableInPolyTime (encodeUniqueGame σ) (id : List Bool → List Bool)
      (encodeUniqueGame σ) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `G.numVars` from `encodeUniqueGame σ G` is polynomial-time computable. -/
theorem computableInPolyTime_ugNumVars (σ : ℕ) :
    ComputableInPolyTime (encodeUniqueGame σ) unaryUnit (fun G ↦ G.numVars) :=
  (((ug_encode_id σ).prodMk (ug_pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun G ↦ by
    dsimp only [Function.comp_def]
    rw [encodeUniqueGame_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat, ugAllTokens]
    rfl

/-- Extracting `G.constraints.length` from `encodeUniqueGame σ G` is polynomial-time computable. -/
theorem computableInPolyTime_ugNumConstraints (σ : ℕ) :
    ComputableInPolyTime (encodeUniqueGame σ) unaryUnit (fun G ↦ G.constraints.length) := by
  have hfb : ComputableInPolyTime (encodeUniqueGame σ) unaryUnit
      (fun G ↦ falseBefore (encodeUniqueGame σ G) (encodeUniqueGame σ G).length) :=
    ((ug_encode_id σ).prodMk (computableInPolyTime_length (encodeUniqueGame σ))).comp
      computableInPolyTime_falseBefore
  exact (ug_pdiv (ug_psub hfb (ug_pconst 1)) (ug_pconst (2 + σ))).of_eq fun G ↦ by
    rw [falseBefore_encodeUniqueGame, Nat.add_sub_cancel_left, Nat.mul_div_right _ (by omega)]

/-- Extracting `ugConstraintSrc` from `(encodeUniqueGame σ G, j)` is polynomial-time computable. -/
theorem computableInPolyTime_ugConstraintSrc (σ : ℕ) :
    ComputableInPolyTime (encodeProdList (encodeUniqueGame σ) unaryUnit) unaryUnit
      (fun p ↦ ugConstraintSrc p.1 p.2) := by
  have hidx : ComputableInPolyTime (encodeProdList (encodeUniqueGame σ) unaryUnit) unaryUnit
      (fun p ↦ (2 + σ) * p.2 + 0 + 1) :=
    ug_padd (ug_padd (ug_pmul (ug_pconst (2 + σ)) ug_psnd) (ug_pconst 0)) (ug_pconst 1)
  exact (((ug_pfst.comp (ug_encode_id σ)).prodMk hidx).comp
    computableInPolyTime_nthUnaryToken).of_eq fun ⟨G, j⟩ ↦ by
    dsimp only [Function.comp_def]
    rw [nthToken_ug_constraint G j 0 (by omega), ugConstraintSrc]
    cases G.constraints[j]? <;> rfl

/-- Extracting `ugConstraintDst` from `(encodeUniqueGame σ G, j)` is polynomial-time computable. -/
theorem computableInPolyTime_ugConstraintDst (σ : ℕ) :
    ComputableInPolyTime (encodeProdList (encodeUniqueGame σ) unaryUnit) unaryUnit
      (fun p ↦ ugConstraintDst p.1 p.2) := by
  have hidx : ComputableInPolyTime (encodeProdList (encodeUniqueGame σ) unaryUnit) unaryUnit
      (fun p ↦ (2 + σ) * p.2 + 1 + 1) :=
    ug_padd (ug_padd (ug_pmul (ug_pconst (2 + σ)) ug_psnd) (ug_pconst 1)) (ug_pconst 1)
  exact (((ug_pfst.comp (ug_encode_id σ)).prodMk hidx).comp
    computableInPolyTime_nthUnaryToken).of_eq fun ⟨G, j⟩ ↦ by
    dsimp only [Function.comp_def]
    rw [nthToken_ug_constraint G j 1 (by omega), ugConstraintDst]
    cases G.constraints[j]? <;> rfl

/-- Extracting `ugConstraintPermAt` from `(encodeUniqueGame σ G, j)` is polynomial-time
computable. -/
theorem computableInPolyTime_ugConstraintPermAt (σ : ℕ) (a : Fin σ) :
    ComputableInPolyTime (encodeProdList (encodeUniqueGame σ) unaryUnit) unaryUnit
      (fun p ↦ ugConstraintPermAt p.1 p.2 a) := by
  have hidx : ComputableInPolyTime (encodeProdList (encodeUniqueGame σ) unaryUnit) unaryUnit
      (fun p ↦ (2 + σ) * p.2 + (2 + a.1) + 1) :=
    ug_padd (ug_padd (ug_pmul (ug_pconst (2 + σ)) ug_psnd) (ug_pconst (2 + a.1))) (ug_pconst 1)
  refine (((ug_pfst.comp (ug_encode_id σ)).prodMk hidx).comp
    computableInPolyTime_nthUnaryToken).of_eq fun ⟨G, j⟩ ↦ ?_
  dsimp only [Function.comp_def]
  rw [nthToken_ug_constraint G j (2 + a.1) (by omega), ugConstraintPermAt]
  cases G.constraints[j]? with
  | none => rfl
  | some c =>
    dsimp only [Option.map_some, Option.getD_some, ugConstraintTokens]
    rw [List.getD_eq_getElem?_getD, show 2 + a.1 = a.1 + 1 + 1 by omega]
    rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_eq_getElem (by simp)]
    simp

/-- Extracting `ugConstraintInvPermAt` from `(encodeUniqueGame σ G, j)` is polynomial-time
computable. -/
theorem computableInPolyTime_ugConstraintInvPermAt (σ : ℕ) (b : Fin σ) :
    ComputableInPolyTime (encodeProdList (encodeUniqueGame σ) unaryUnit) unaryUnit
      (fun p ↦ ugConstraintInvPermAt p.1 p.2 b) := by
  have hfold : ∀ L : List (Fin σ),
      ComputableInPolyTime (encodeProdList (encodeUniqueGame σ) unaryUnit) unaryUnit
        (fun p ↦ L.foldr
          (fun a acc ↦ (if ugConstraintPermAt p.1 p.2 a = b.1 then a.1 else 0) + acc) 0) := by
    intro L
    induction L with
    | nil => exact ug_pconst 0
    | cons a as ih =>
      have hcond := ug_peq (computableInPolyTime_ugConstraintPermAt σ a) (ug_pconst b.1)
      have hterm : ComputableInPolyTime (encodeProdList (encodeUniqueGame σ) unaryUnit) unaryUnit
          (fun p ↦ if ugConstraintPermAt p.1 p.2 a = b.1 then a.1 else 0) :=
        (ComputableInPolyTime.ite hcond (ug_pconst a.1) (ug_pconst 0)).of_eq fun p ↦ by
          simp only [decide_eq_true_eq]
      exact ug_padd hterm ih
  exact hfold (List.finRange σ)

private def dArySlotTokens {d n σ : ℕ} (c : DAryUniqueGameConstraint d n σ) (p : Fin d) : List ℕ :=
  (c.vars p).1 :: (List.finRange σ).map fun b ↦ (c.perms p b).1

private lemma length_dArySlotTokens {d n σ : ℕ} (c : DAryUniqueGameConstraint d n σ) (p : Fin d) :
    (dArySlotTokens c p).length = 1 + σ := by
  simp [dArySlotTokens]; ring

private def dAryConstraintTokens {d n σ : ℕ} (c : DAryUniqueGameConstraint d n σ) : List ℕ :=
  (List.finRange d).flatMap (dArySlotTokens c)

private lemma length_dAryConstraintTokens {d n σ : ℕ} (c : DAryUniqueGameConstraint d n σ) :
    (dAryConstraintTokens c).length = d * (1 + σ) := by
  rw [dAryConstraintTokens, List.length_flatMap,
    sum_map_const_length (dArySlotTokens c) (1 + σ) (length_dArySlotTokens c),
    List.length_finRange, Nat.mul_comm]

private def dAryAllTokens {d σ : ℕ} (H : DAryUniqueGame d σ) : List ℕ :=
  H.numVars :: H.constraints.flatMap dAryConstraintTokens

private lemma encodeDAryUniqueGame_eq_flatMap_tokens {d σ : ℕ} (H : DAryUniqueGame d σ) :
    encodeDAryUniqueGame d σ H = (dAryAllTokens H).flatMap encodeUnaryNat := by
  rw [encodeDAryUniqueGame_def, dAryAllTokens, List.flatMap_cons, List.flatMap_assoc]
  congr 1
  refine List.flatMap_congr fun c _ ↦ ?_
  rw [dAryConstraintTokens, List.flatMap_assoc]
  refine List.flatMap_congr fun p _ ↦ ?_
  simp [dArySlotTokens, List.flatMap_map]

private lemma falseBefore_encodeDAryUniqueGame {d σ : ℕ} (H : DAryUniqueGame d σ) :
    falseBefore (encodeDAryUniqueGame d σ H) (encodeDAryUniqueGame d σ H).length =
      1 + d * (1 + σ) * H.constraints.length := by
  rw [encodeDAryUniqueGame_eq_flatMap_tokens, falseBefore_end_flatMap_encodeUnaryNat]
  simp only [dAryAllTokens, List.length_cons, List.length_flatMap]
  rw [sum_map_const_length dAryConstraintTokens (d * (1 + σ)) length_dAryConstraintTokens]; ring

private lemma dAry_encode_id (d σ : ℕ) :
    ComputableInPolyTime (encodeDAryUniqueGame d σ) (id : List Bool → List Bool)
      (encodeDAryUniqueGame d σ) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `H.numVars` from `encodeDAryUniqueGame d σ H` is polynomial-time computable. -/
theorem computableInPolyTime_dAryNumVars (d σ : ℕ) :
    ComputableInPolyTime (encodeDAryUniqueGame d σ) unaryUnit (fun H ↦ H.numVars) :=
  (((dAry_encode_id d σ).prodMk (ug_pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq
    fun H ↦ by
      dsimp only [Function.comp_def]
      rw [encodeDAryUniqueGame_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat,
        dAryAllTokens]
      rfl

/-- Extracting `H.constraints.length` from `encodeDAryUniqueGame d σ H` is polynomial-time
computable when `1 ≤ d`. -/
theorem computableInPolyTime_dAryNumConstraints {d : ℕ} (hd : 1 ≤ d) (σ : ℕ) :
    ComputableInPolyTime (encodeDAryUniqueGame d σ) unaryUnit (fun H ↦ H.constraints.length) := by
  have hw : 0 < d * (1 + σ) := Nat.mul_pos hd (by omega)
  have hfb : ComputableInPolyTime (encodeDAryUniqueGame d σ) unaryUnit
      (fun H ↦ falseBefore (encodeDAryUniqueGame d σ H) (encodeDAryUniqueGame d σ H).length) :=
    ((dAry_encode_id d σ).prodMk (computableInPolyTime_length (encodeDAryUniqueGame d σ))).comp
      computableInPolyTime_falseBefore
  exact (ug_pdiv (ug_psub hfb (ug_pconst 1)) (ug_pconst (d * (1 + σ)))).of_eq fun H ↦ by
    rw [falseBefore_encodeDAryUniqueGame, Nat.add_sub_cancel_left, Nat.mul_div_right _ hw]

/-- `p`-th variable index `(c.vars p).val` of constraint `j` in `H : DAryUniqueGame d σ` (`0` if out
of bounds). -/
def dAryConstraintVar {d σ : ℕ} (H : DAryUniqueGame d σ) (j : ℕ) (p : Fin d) : ℕ :=
  (H.constraints[j]?.map fun c ↦ (c.vars p).1).getD 0

/-- Forward permutation value `(c.perms p b).val` of constraint `j` at slot `p` and symbol `b` (`0`
if out of bounds). -/
def dAryConstraintPermAt {d σ : ℕ} (H : DAryUniqueGame d σ) (j : ℕ) (p : Fin d) (b : Fin σ) : ℕ :=
  (H.constraints[j]?.map fun c ↦ (c.perms p b).1).getD 0

private lemma nthToken_dAry_slot {d σ : ℕ} (H : DAryUniqueGame d σ) (j : ℕ) (p : Fin d)
    (r : ℕ) (hr : r < 1 + σ) :
    nthUnaryToken (encodeDAryUniqueGame d σ H)
        (d * (1 + σ) * j + ((1 + σ) * p.1 + r) + 1) =
      (H.constraints[j]?.map fun c ↦ (dArySlotTokens c p).getD r 0).getD 0 := by
  have hlt_w : (1 + σ) * p.1 + r < d * (1 + σ) := by
    calc (1 + σ) * p.1 + r
      _ < (1 + σ) * p.1 + (1 + σ) := by omega
      _ = (p.1 + 1) * (1 + σ) := by ring
      _ ≤ d * (1 + σ) := Nat.mul_le_mul_right _ p.2
  rw [encodeDAryUniqueGame_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat, dAryAllTokens,
    List.getD_cons_succ, flatMap_block_getD (d * (1 + σ)) dAryConstraintTokens
      length_dAryConstraintTokens H.constraints j ((1 + σ) * p.1 + r) hlt_w]
  cases h : H.constraints[j]? with
  | none => rfl
  | some c =>
    dsimp only [Option.map_some, Option.getD_some, dAryConstraintTokens]
    rw [flatMap_block_getD (1 + σ) (dArySlotTokens c) (length_dArySlotTokens c)
      (List.finRange d) p.1 r hr, List.getElem?_eq_getElem (by simp [p.2])]
    simp

/-- Extracting `dAryConstraintVar H j p` is polynomial-time computable. -/
theorem computableInPolyTime_dAryConstraintVar (d σ : ℕ) (p : Fin d) :
    ComputableInPolyTime (encodeProdList (encodeDAryUniqueGame d σ) unaryUnit) unaryUnit
      (fun q ↦ dAryConstraintVar q.1 q.2 p) := by
  have hidx : ComputableInPolyTime (encodeProdList (encodeDAryUniqueGame d σ) unaryUnit) unaryUnit
      (fun q ↦ d * (1 + σ) * q.2 + ((1 + σ) * p.1 + 0) + 1) :=
    ug_padd (ug_padd (ug_pmul (ug_pconst (d * (1 + σ))) ug_psnd)
      (ug_pconst ((1 + σ) * p.1 + 0))) (ug_pconst 1)
  exact (((ug_pfst.comp (dAry_encode_id d σ)).prodMk hidx).comp
    computableInPolyTime_nthUnaryToken).of_eq fun ⟨H, j⟩ ↦ by
    dsimp only [Function.comp_def]
    rw [nthToken_dAry_slot H j p 0 (by omega), dAryConstraintVar]
    cases H.constraints[j]? <;> rfl

/-- Extracting `dAryConstraintPermAt H j p b` is polynomial-time computable. -/
theorem computableInPolyTime_dAryConstraintPermAt (d σ : ℕ) (p : Fin d) (b : Fin σ) :
    ComputableInPolyTime (encodeProdList (encodeDAryUniqueGame d σ) unaryUnit) unaryUnit
      (fun q ↦ dAryConstraintPermAt q.1 q.2 p b) := by
  have hidx : ComputableInPolyTime (encodeProdList (encodeDAryUniqueGame d σ) unaryUnit) unaryUnit
      (fun q ↦ d * (1 + σ) * q.2 + ((1 + σ) * p.1 + (1 + b.1)) + 1) :=
    ug_padd (ug_padd (ug_pmul (ug_pconst (d * (1 + σ))) ug_psnd)
      (ug_pconst ((1 + σ) * p.1 + (1 + b.1)))) (ug_pconst 1)
  refine (((ug_pfst.comp (dAry_encode_id d σ)).prodMk hidx).comp
    computableInPolyTime_nthUnaryToken).of_eq fun ⟨H, j⟩ ↦ ?_
  dsimp only [Function.comp_def]
  rw [nthToken_dAry_slot H j p (1 + b.1) (by omega), dAryConstraintPermAt]
  cases H.constraints[j]? with
  | none => rfl
  | some c =>
    dsimp only [Option.map_some, Option.getD_some, dArySlotTokens]
    rw [List.getD_eq_getElem?_getD, show 1 + b.1 = b.1 + 1 by omega]
    rw [List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_eq_getElem (by simp)]
    simp

end UnaryTokenDecoding

end Computability
