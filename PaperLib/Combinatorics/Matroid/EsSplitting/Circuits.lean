module

public import PaperLib.Combinatorics.Matroid.EsSplitting.Basic

/-!
# Circuits of $es$-Splitting Binary Matroids

This module formalizes the circuit families and complete circuit classification of the
$es$-splitting matroid `PaperLib.Matroid.esSplit M X e a γ` for an arbitrary binary matroid
`M : Matroid α` (without `[Finite α]` hypotheses), together with three explicit sharpness
counterexamples demonstrating the necessity of the non-loop condition on $\Delta$, circuit
uniqueness inside $C \cup \{e\}$ for $\mathcal{C}_{3,1}$, and the eighth circuit family
$\mathcal{C}_{3,4}$.

## Main definitions

- `PaperLib.Matroid.esSplitCircuitsC0` .. `PaperLib.Matroid.esSplitCircuitsC3₄`,
  `PaperLib.Matroid.esSplitDelta`, `PaperLib.Matroid.esSplitCandidateCircuits`,
  `PaperLib.Matroid.esSplitAllCandidateCircuits`: circuit families and candidate unions for
  `PaperLib.Matroid.esSplit M X e a γ`.

## Main results

- `PaperLib.Matroid.IsEXCircuit.isCircuit_esSplit`,
  `PaperLib.Matroid.IsOXCircuit.isCircuit_esSplit_union_a`,
  `PaperLib.Matroid.isCircuit_esSplit_union_of_isOXCircuit`,
  `PaperLib.Matroid.isCircuit_esSplit_esSplitDelta_iff`,
  `PaperLib.Matroid.isCircuit_esSplit_union_e_gamma_iff`,
  `PaperLib.Matroid.isCircuit_esSplit_sdiff_e_union_gamma`,
  `PaperLib.Matroid.isCircuit_esSplit_sdiff_e_union_a_gamma`,
  `PaperLib.Matroid.IsCircuit.mem_esSplitCandidateCircuits_or_esSplitCircuitsC3₄`,
  `PaperLib.Matroid.isCircuit_esSplit_iff_minimal_esSplitAllCandidateCircuits`,
  `PaperLib.Matroid.setOf_isCircuit_esSplit_eq_esSplitCandidateCircuits`: membership and
  complete classification.
- `PaperLib.Matroid.counterexample_esSplitDelta_of_isLoop`,
  `PaperLib.Matroid.counterexample_esSplitCircuitsC3₁_nonminimal`,
  `PaperLib.Matroid.counterexample_esSplitCircuitsC3₄_not_mem_candidateCircuits`: sharpness
  counterexamples.

## References

- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
- T. T. Raghunathan, M. M. Shikare, and B. N. Waphare, "Splitting in a binary matroid",
  *Discrete Mathematics* 184 (1998), 267–271, DOI `10.1016/s0012-365x(97)00202-1`.
- H. Azanchiler, "Extension of line-splitting operation on binary matroids",
  *Lobachevskii Journal of Mathematics* 24 (2006), 3–12.
- H. Whitney, "On the Abstract Properties of Linear Dependence",
  *American Journal of Mathematics* (1935), DOI `10.2307/2371182`.
-/

public section

open Set Function

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Circuit Families of the $es$-Splitting Matroid -/

section Families

variable {α : Type*}

/-- The family $\mathcal{C}_0$ of $EX$-circuits of `M` with respect to `X`. -/
@[expose] def esSplitCircuitsC0 (M : Matroid α) (X : Set α) : Set (Set α) :=
  {C | IsEXCircuit M X C}

/-- Unfolded definition of `PaperLib.Matroid.esSplitCircuitsC0`. -/
theorem esSplitCircuitsC0_def (M : Matroid α) (X : Set α) :
    esSplitCircuitsC0 M X = {C | IsEXCircuit M X C} := rfl

/-- Membership characterization for `PaperLib.Matroid.esSplitCircuitsC0`. -/
@[simp, grind =] theorem mem_esSplitCircuitsC0_iff {M : Matroid α} {X C : Set α} :
    C ∈ esSplitCircuitsC0 M X ↔ IsEXCircuit M X C := Iff.rfl

/-- The family $\mathcal{C}_1$ of disjoint unions `C₁ ∪ C₂` of two $OX$-circuits of `M`
containing no $EX$-circuit of `M`. -/
@[expose] def esSplitCircuitsC1 (M : Matroid α) (X : Set α) : Set (Set α) :=
  {D | ∃ C₁ C₂, IsOXCircuit M X C₁ ∧ IsOXCircuit M X C₂ ∧ Disjoint C₁ C₂ ∧
    D = C₁ ∪ C₂ ∧ ∀ C₀ ∈ esSplitCircuitsC0 M X, ¬ C₀ ⊆ D}

/-- Unfolded definition of `PaperLib.Matroid.esSplitCircuitsC1`. -/
theorem esSplitCircuitsC1_def (M : Matroid α) (X : Set α) : esSplitCircuitsC1 M X =
    {D | ∃ C₁ C₂, IsOXCircuit M X C₁ ∧ IsOXCircuit M X C₂ ∧ Disjoint C₁ C₂ ∧
      D = C₁ ∪ C₂ ∧ ∀ C₀ ∈ esSplitCircuitsC0 M X, ¬ C₀ ⊆ D} := rfl

/-- Membership characterization for `PaperLib.Matroid.esSplitCircuitsC1`. -/
@[grind =] theorem mem_esSplitCircuitsC1_iff {M : Matroid α} {X D : Set α} :
    D ∈ esSplitCircuitsC1 M X ↔ ∃ C₁ C₂, IsOXCircuit M X C₁ ∧ IsOXCircuit M X C₂ ∧
      Disjoint C₁ C₂ ∧ D = C₁ ∪ C₂ ∧ ∀ C₀ ∈ esSplitCircuitsC0 M X, ¬ C₀ ⊆ D := Iff.rfl

/-- The family $\mathcal{C}_2$ of sets `C ∪ {a}` for $OX$-circuits `C` of `M`. -/
@[expose] def esSplitCircuitsC2 (M : Matroid α) (X : Set α) (a : α) : Set (Set α) :=
  {D | ∃ C, IsOXCircuit M X C ∧ D = C ∪ {a}}

/-- Unfolded definition of `PaperLib.Matroid.esSplitCircuitsC2`. -/
theorem esSplitCircuitsC2_def (M : Matroid α) (X : Set α) (a : α) :
    esSplitCircuitsC2 M X a = {D | ∃ C, IsOXCircuit M X C ∧ D = C ∪ {a}} := rfl

/-- Membership characterization for `PaperLib.Matroid.esSplitCircuitsC2`. -/
@[grind =] theorem mem_esSplitCircuitsC2_iff {M : Matroid α} {X D : Set α} {a : α} :
    D ∈ esSplitCircuitsC2 M X a ↔ ∃ C, IsOXCircuit M X C ∧ D = C ∪ {a} := Iff.rfl

/-- Candidate family $\mathcal{C}_{3,1}$ of sets `C ∪ {e, γ}` for $OX$-circuits `C` with `e ∉ C`. -/
@[expose] def esSplitCircuitsC3₁ (M : Matroid α) (X : Set α) (e γ : α) : Set (Set α) :=
  {D | ∃ C, IsOXCircuit M X C ∧ e ∉ C ∧ D = C ∪ {e, γ}}

/-- Unfolded definition of `PaperLib.Matroid.esSplitCircuitsC3₁`. -/
theorem esSplitCircuitsC3₁_def (M : Matroid α) (X : Set α) (e γ : α) :
    esSplitCircuitsC3₁ M X e γ = {D | ∃ C, IsOXCircuit M X C ∧ e ∉ C ∧ D = C ∪ {e, γ}} := rfl

/-- Membership characterization for `PaperLib.Matroid.esSplitCircuitsC3₁`. -/
@[grind =] theorem mem_esSplitCircuitsC3₁_iff {M : Matroid α} {X D : Set α} {e γ : α} :
    D ∈ esSplitCircuitsC3₁ M X e γ ↔ ∃ C, IsOXCircuit M X C ∧ e ∉ C ∧ D = C ∪ {e, γ} := Iff.rfl

/-- Family $\mathcal{C}_{3,2}$ of sets `(C \ {e}) ∪ {γ}` for $OX$-circuits `C` with `e ∈ C`. -/
@[expose] def esSplitCircuitsC3₂ (M : Matroid α) (X : Set α) (e γ : α) : Set (Set α) :=
  {D | ∃ C, IsOXCircuit M X C ∧ e ∈ C ∧ D = (C \ {e}) ∪ {γ}}

/-- Unfolded definition of `PaperLib.Matroid.esSplitCircuitsC3₂`. -/
theorem esSplitCircuitsC3₂_def (M : Matroid α) (X : Set α) (e γ : α) :
    esSplitCircuitsC3₂ M X e γ =
      {D | ∃ C, IsOXCircuit M X C ∧ e ∈ C ∧ D = (C \ {e}) ∪ {γ}} := rfl

/-- Membership characterization for `PaperLib.Matroid.esSplitCircuitsC3₂`. -/
@[grind =] theorem mem_esSplitCircuitsC3₂_iff {M : Matroid α} {X D : Set α} {e γ : α} :
    D ∈ esSplitCircuitsC3₂ M X e γ ↔
      ∃ C, IsOXCircuit M X C ∧ e ∈ C ∧ D = (C \ {e}) ∪ {γ} := Iff.rfl

/-- Family $\mathcal{C}_{3,3}$ of sets `(C \ {e}) ∪ {a, γ}` for circuits `C` with `e ∈ C`
and `Odd ((C \ {e}) ∩ X).ncard`. -/
@[expose] def esSplitCircuitsC3₃ (M : Matroid α) (X : Set α) (e a γ : α) : Set (Set α) :=
  {D | ∃ C, M.IsCircuit C ∧ e ∈ C ∧ Odd ((C \ {e}) ∩ X).ncard ∧ D = (C \ {e}) ∪ {a, γ}}

/-- Unfolded definition of `PaperLib.Matroid.esSplitCircuitsC3₃`. -/
theorem esSplitCircuitsC3₃_def (M : Matroid α) (X : Set α) (e a γ : α) :
    esSplitCircuitsC3₃ M X e a γ = {D | ∃ C, M.IsCircuit C ∧ e ∈ C ∧
      Odd ((C \ {e}) ∩ X).ncard ∧ D = (C \ {e}) ∪ {a, γ}} := rfl

/-- Membership characterization for `PaperLib.Matroid.esSplitCircuitsC3₃`. -/
@[grind =] theorem mem_esSplitCircuitsC3₃_iff {M : Matroid α} {X D : Set α} {e a γ : α} :
    D ∈ esSplitCircuitsC3₃ M X e a γ ↔ ∃ C, M.IsCircuit C ∧ e ∈ C ∧
      Odd ((C \ {e}) ∩ X).ncard ∧ D = (C \ {e}) ∪ {a, γ} := Iff.rfl

/-- Combined family $\mathcal{C}_3 = \mathcal{C}_{3,1} \cup \mathcal{C}_{3,2} \cup
\mathcal{C}_{3,3}$. -/
@[expose] def esSplitCircuitsC3 (M : Matroid α) (X : Set α) (e a γ : α) : Set (Set α) :=
  esSplitCircuitsC3₁ M X e γ ∪ esSplitCircuitsC3₂ M X e γ ∪ esSplitCircuitsC3₃ M X e a γ

/-- Unfolded definition of `PaperLib.Matroid.esSplitCircuitsC3`. -/
theorem esSplitCircuitsC3_def (M : Matroid α) (X : Set α) (e a γ : α) :
    esSplitCircuitsC3 M X e a γ = esSplitCircuitsC3₁ M X e γ ∪
      esSplitCircuitsC3₂ M X e γ ∪ esSplitCircuitsC3₃ M X e a γ := rfl

/-- Membership characterization for `PaperLib.Matroid.esSplitCircuitsC3`. -/
@[simp, grind =] theorem mem_esSplitCircuitsC3_iff {M : Matroid α} {X D : Set α} {e a γ : α} :
    D ∈ esSplitCircuitsC3 M X e a γ ↔ D ∈ esSplitCircuitsC3₁ M X e γ ∨
      D ∈ esSplitCircuitsC3₂ M X e γ ∨ D ∈ esSplitCircuitsC3₃ M X e a γ := by
  simp only [esSplitCircuitsC3_def, mem_union, or_assoc]

/-- The eighth circuit family $\mathcal{C}_{3,4}$ of sets `(C₁ \ {e}) ∪ C₂ ∪ {γ}` where `C₁`
is an $EX$-circuit containing `e`, `C₂` is an $OX$-circuit disjoint from `C₁`, and the set
contains no member of $\mathcal{C}_0 \cup \mathcal{C}_1 \cup \mathcal{C}_{3,2}$. -/
@[expose] def esSplitCircuitsC3₄ (M : Matroid α) (X : Set α) (e γ : α) : Set (Set α) :=
  {D | ∃ C₁ C₂, IsEXCircuit M X C₁ ∧ e ∈ C₁ ∧ IsOXCircuit M X C₂ ∧ Disjoint C₁ C₂ ∧
    D = (C₁ \ {e}) ∪ C₂ ∪ {γ} ∧ (∀ C₀ ∈ esSplitCircuitsC0 M X, ¬ C₀ ⊆ D) ∧
    (∀ C₁' ∈ esSplitCircuitsC1 M X, ¬ C₁' ⊆ D) ∧
    (∀ C₃₂ ∈ esSplitCircuitsC3₂ M X e γ, ¬ C₃₂ ⊆ D)}

/-- Unfolded definition of `PaperLib.Matroid.esSplitCircuitsC3₄`. -/
theorem esSplitCircuitsC3₄_def (M : Matroid α) (X : Set α) (e γ : α) :
    esSplitCircuitsC3₄ M X e γ = {D | ∃ C₁ C₂, IsEXCircuit M X C₁ ∧ e ∈ C₁ ∧
      IsOXCircuit M X C₂ ∧ Disjoint C₁ C₂ ∧ D = (C₁ \ {e}) ∪ C₂ ∪ {γ} ∧
      (∀ C₀ ∈ esSplitCircuitsC0 M X, ¬ C₀ ⊆ D) ∧ (∀ C₁' ∈ esSplitCircuitsC1 M X, ¬ C₁' ⊆ D) ∧
      (∀ C₃₂ ∈ esSplitCircuitsC3₂ M X e γ, ¬ C₃₂ ⊆ D)} := rfl

/-- Membership characterization for `PaperLib.Matroid.esSplitCircuitsC3₄`. -/
@[grind =] theorem mem_esSplitCircuitsC3₄_iff {M : Matroid α} {X D : Set α} {e γ : α} :
    D ∈ esSplitCircuitsC3₄ M X e γ ↔ ∃ C₁ C₂, IsEXCircuit M X C₁ ∧ e ∈ C₁ ∧
      IsOXCircuit M X C₂ ∧ Disjoint C₁ C₂ ∧ D = (C₁ \ {e}) ∪ C₂ ∪ {γ} ∧
      (∀ C₀ ∈ esSplitCircuitsC0 M X, ¬ C₀ ⊆ D) ∧ (∀ C₁' ∈ esSplitCircuitsC1 M X, ¬ C₁' ⊆ D) ∧
      (∀ C₃₂ ∈ esSplitCircuitsC3₂ M X e γ, ¬ C₃₂ ⊆ D) := Iff.rfl

/-- The splitting triangle $\Delta = \{e, a, \gamma\}$. -/
@[expose] def esSplitDelta (e a γ : α) : Set α := {e, a, γ}

/-- Unfolded definition of `PaperLib.Matroid.esSplitDelta`. -/
theorem esSplitDelta_def (e a γ : α) : esSplitDelta e a γ = {e, a, γ} := rfl

/-- Membership characterization for `PaperLib.Matroid.esSplitDelta`. -/
@[simp, grind =] theorem mem_esSplitDelta_iff {e a γ x : α} :
    x ∈ esSplitDelta e a γ ↔ x = e ∨ x = a ∨ x = γ := Iff.rfl

/-- Classical seven-family candidate collection $\mathcal{C}_0 \cup \mathcal{C}_1^{\min} \cup
\mathcal{C}_2 \cup \mathcal{C}_3 \cup \{\Delta\}$. -/
@[expose] def esSplitCandidateCircuits (M : Matroid α) (X : Set α) (e a γ : α) :
    Set (Set α) :=
  esSplitCircuitsC0 M X ∪ esSplitCircuitsC2 M X a ∪
    {D | Minimal (· ∈ esSplitCircuitsC1 M X) D} ∪ esSplitCircuitsC3 M X e a γ ∪
    {esSplitDelta e a γ}

/-- Unfolded definition of `PaperLib.Matroid.esSplitCandidateCircuits`. -/
theorem esSplitCandidateCircuits_def (M : Matroid α) (X : Set α) (e a γ : α) :
    esSplitCandidateCircuits M X e a γ = esSplitCircuitsC0 M X ∪ esSplitCircuitsC2 M X a ∪
      {D | Minimal (· ∈ esSplitCircuitsC1 M X) D} ∪ esSplitCircuitsC3 M X e a γ ∪
      {esSplitDelta e a γ} := rfl

/-- Membership characterization for `PaperLib.Matroid.esSplitCandidateCircuits`. -/
@[simp, grind =] theorem mem_esSplitCandidateCircuits_iff {M : Matroid α} {X D : Set α}
    {e a γ : α} : D ∈ esSplitCandidateCircuits M X e a γ ↔ D ∈ esSplitCircuitsC0 M X ∨
      D ∈ esSplitCircuitsC2 M X a ∨ Minimal (· ∈ esSplitCircuitsC1 M X) D ∨
      D ∈ esSplitCircuitsC3 M X e a γ ∨ D = esSplitDelta e a γ := by
  simp only [esSplitCandidateCircuits_def, mem_union, mem_singleton_iff, Set.mem_ofPred_eq,
    or_assoc]

/-- Full candidate circuit collection $\mathcal{C}_0 \cup \mathcal{C}_1 \cup \mathcal{C}_2 \cup
\mathcal{C}_3 \cup \mathcal{C}_{3,4} \cup \{\Delta\}$, whose inclusion-minimal members are
precisely the circuits of `esSplit M X e a γ`. -/
@[expose] def esSplitAllCandidateCircuits (M : Matroid α) (X : Set α) (e a γ : α) :
    Set (Set α) :=
  esSplitCircuitsC0 M X ∪ esSplitCircuitsC2 M X a ∪ esSplitCircuitsC1 M X ∪
    esSplitCircuitsC3 M X e a γ ∪ esSplitCircuitsC3₄ M X e γ ∪ {esSplitDelta e a γ}

/-- Unfolded definition of `PaperLib.Matroid.esSplitAllCandidateCircuits`. -/
theorem esSplitAllCandidateCircuits_def (M : Matroid α) (X : Set α) (e a γ : α) :
    esSplitAllCandidateCircuits M X e a γ =
      esSplitCircuitsC0 M X ∪ esSplitCircuitsC2 M X a ∪ esSplitCircuitsC1 M X ∪
        esSplitCircuitsC3 M X e a γ ∪ esSplitCircuitsC3₄ M X e γ ∪ {esSplitDelta e a γ} := rfl

/-- Membership characterization for `PaperLib.Matroid.esSplitAllCandidateCircuits`. -/
@[simp, grind =] theorem mem_esSplitAllCandidateCircuits_iff {M : Matroid α} {X D : Set α}
    {e a γ : α} : D ∈ esSplitAllCandidateCircuits M X e a γ ↔ D ∈ esSplitCircuitsC0 M X ∨
      D ∈ esSplitCircuitsC2 M X a ∨ D ∈ esSplitCircuitsC1 M X ∨
      D ∈ esSplitCircuitsC3 M X e a γ ∨ D ∈ esSplitCircuitsC3₄ M X e γ ∨
      D = esSplitDelta e a γ := by
  simp only [esSplitAllCandidateCircuits_def, mem_union, mem_singleton_iff, or_assoc]

end Families

/-! ### 2. Internal `ZMod 2` Parity & Vector Helpers -/

section Helpers

variable {α : Type*}

private lemma add_self_eq_zero_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (x : V) : x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul]

private lemma IsBinary.exists_vectorMatroid_zmod2 {M : Matroid α} (hM : M.IsBinary) :
    ∃ v : α → (M.E →₀ ZMod 2), M = vectorMatroid (ZMod 2) v M.E :=
  (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)

private lemma zmod2_pair_add_eq_zero {V : Type*} [AddCommGroup V]
    {a b : ZMod 2} {u v : V} (h1 : a + b = 0) (h2 : u + v = 0) :
    (a, u) + (b, v) = (0 : ZMod 2 × V) := Prod.ext h1 h2

private lemma zmod2_pair_add_three_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (u : V) : ((0 : ZMod 2), u) + (((1 : ZMod 2), u) + ((1 : ZMod 2), (0 : V))) = 0 :=
  Prod.ext (by simp only [Prod.fst_add, Prod.fst_zero]; decide)
    (by simp only [Prod.snd_add, Prod.snd_zero, add_zero, add_self_eq_zero_zmod2])

private lemma esSplitVec_fst_of_ne {V : Type*} [Zero V] (v : α → V) (X : Set α)
    {e a γ x : α} (hxa : x ≠ a) (hxγ : x ≠ γ) :
    (esSplitVec v X e a γ x).1 = X.indicator (fun _ ↦ (1 : ZMod 2)) x := by
  by_cases hxX : x ∈ X
  · rw [esSplitVec_of_ne_of_mem v hxa hxγ hxX, Set.indicator_of_mem hxX]
  · rw [esSplitVec_of_ne_of_notMem v hxa hxγ hxX, Set.indicator_of_notMem hxX]

private lemma sum_indicator_zmod2_eq_ncard (S : Finset α) (X : Set α) :
    ∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y = (((↑S : Set α) ∩ X).ncard : ZMod 2) := by
  classical
  have h1 : ∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y =
      ∑ y ∈ S, if y ∈ X then (1 : ZMod 2) else 0 := Finset.sum_congr rfl fun y _ ↦ by
    by_cases hy : y ∈ X <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
  have hcard : (S.filter (· ∈ X)).card = ((↑S : Set α) ∩ X).ncard := by
    rw [← Set.ncard_coe_finset (S.filter (· ∈ X)), Finset.coe_filter]; rfl
  rw [h1, Finset.sum_boole, hcard]

private lemma sum_indicator_zmod2_eq_zero_iff (S : Finset α) (X : Set α) :
    ∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y = 0 ↔ Even ((↑S : Set α) ∩ X).ncard := by
  rw [sum_indicator_zmod2_eq_ncard, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]

private lemma sum_indicator_zmod2_eq_one_iff (S : Finset α) (X : Set α) :
    ∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y = 1 ↔ Odd ((↑S : Set α) ∩ X).ncard := by
  rw [← Nat.not_even_iff_odd, ← sum_indicator_zmod2_eq_zero_iff]
  generalize ∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y = c
  fin_cases c
  · exact ⟨fun h ↦ absurd h one_ne_zero.symm, fun h ↦ absurd rfl h⟩
  · exact ⟨fun _ ↦ one_ne_zero, fun _ ↦ rfl⟩

private lemma zmod2_eq_one_of_one_add_eq_zero {c : ZMod 2} (h : (1 : ZMod 2) + c = 0) :
    c = 1 := by
  fin_cases c <;> first | rfl | exact absurd h (by decide)

private lemma sum_esSplitVec_of_subset_ground {V : Type*} [AddCommGroup V]
    {M : Matroid α} (v : α → V) (X : Set α) (e : α) {a γ : α}
    (ha : a ∉ M.E) (hγ : γ ∉ M.E) {S : Finset α} (hSE : (↑S : Set α) ⊆ M.E) :
    ∑ y ∈ S, esSplitVec v X e a γ y =
      (∑ y ∈ S, X.indicator (fun _ ↦ (1 : ZMod 2)) y, ∑ y ∈ S, v y) :=
  Prod.ext
    (by rw [Prod.fst_sum]; exact Finset.sum_congr rfl fun y hy ↦
      esSplitVec_fst_of_ne v X (fun h ↦ ha (h ▸ hSE hy)) (fun h ↦ hγ (h ▸ hSE hy)))
    (by rw [Prod.snd_sum]; exact Finset.sum_congr rfl fun y hy ↦
      esSplitVec_snd_of_ne v X (fun h ↦ ha (h ▸ hSE hy)) (fun h ↦ hγ (h ▸ hSE hy)))

private lemma sum_ite_erase {W : Type*} [AddCommMonoid W] [DecidableEq α]
    (f : α → W) (T : Finset α) (x : α) :
    ∑ y ∈ T, f y = (if x ∈ T then f x else 0) + ∑ y ∈ T.erase x, f y := by
  by_cases hx : x ∈ T
  · simp only [hx, ↓reduceIte]; exact (Finset.add_sum_erase T f hx).symm
  · simp only [hx, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem hx]

private lemma sum_esSplitVec_split {V : Type*} [AddCommGroup V]
    [DecidableEq α] {M : Matroid α} (v : α → V) {X : Set α} {e a γ : α}
    (heX : e ∈ X) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ)
    {T : Finset α} (hTE : (↑T : Set α) ⊆ M.E ∪ {a, γ}) :
    let U := (T.erase a).erase γ
    (↑U : Set α) ⊆ M.E ∧
    (∑ x ∈ T, esSplitVec v X e a γ x).1 = (if a ∈ T then (1 : ZMod 2) else 0) +
      ∑ x ∈ U, X.indicator (fun _ ↦ (1 : ZMod 2)) x ∧
    (∑ x ∈ T, esSplitVec v X e a γ x).2 = (if γ ∈ T then v e else 0) + ∑ x ∈ U, v x := by
  intro U
  have hUE : (↑U : Set α) ⊆ M.E := fun x hx ↦ by
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at hx
    rcases hTE hx.2.2 with hxE | (rfl | rfl)
    exacts [hxE, (hx.2.1 rfl).elim, (hx.1 rfl).elim]
  have hγ_mem : γ ∈ T.erase a ↔ γ ∈ T := Finset.mem_erase.trans (and_iff_right haγ.symm)
  have htot : ∑ x ∈ T, esSplitVec v X e a γ x =
      (if a ∈ T then ((1 : ZMod 2), (0 : V)) else 0) +
      (if γ ∈ T then ((0 : ZMod 2), v e) else 0) +
      (∑ x ∈ U, X.indicator (fun _ ↦ (1 : ZMod 2)) x, ∑ x ∈ U, v x) := by
    rw [sum_ite_erase _ T a, sum_ite_erase _ (T.erase a) γ]
    simp only [hγ_mem, esSplitVec_a, esSplitVec_gamma_of_mem v haγ.symm heX, add_assoc]
    congr 2; exact sum_esSplitVec_of_subset_ground v X e ha hγ hUE
  refine ⟨hUE, ?_, ?_⟩
  · by_cases haT : a ∈ T <;> by_cases hγT : γ ∈ T <;>
      simpa only [haT, hγT, ↓reduceIte, Prod.fst_add, Prod.fst_zero, add_zero, zero_add] using
        congrArg Prod.fst htot
  · by_cases haT : a ∈ T <;> by_cases hγT : γ ∈ T <;>
      simpa only [haT, hγT, ↓reduceIte, Prod.snd_add, Prod.snd_zero, add_zero, zero_add] using
        congrArg Prod.snd htot

private lemma odd_sdiff_singleton_inter_iff {C X : Set α} {e : α}
    (hCfin : C.Finite) (heC : e ∈ C) (heX : e ∈ X) :
    Odd ((C \ {e}) ∩ X).ncard ↔ Even (C ∩ X).ncard := by
  have heq : C ∩ X = insert e ((C \ {e}) ∩ X) := by
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hxC, hxX⟩ ↦ (eq_or_ne x e).imp_right fun hne ↦ ⟨⟨hxC, hne⟩, hxX⟩,
      fun h ↦ h.elim (fun hxe ↦ hxe ▸ ⟨heC, heX⟩) fun ⟨⟨hxC, _⟩, hxX⟩ ↦ ⟨hxC, hxX⟩⟩
  rw [heq, ncard_insert_of_notMem (fun (h : e ∈ (C \ {e}) ∩ X) ↦ h.1.2 rfl)
    ((hCfin.sdiff).inter_of_left X), Nat.even_add_one, Nat.not_even_iff_odd]

private lemma isCircuit_toFinset {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {M : Matroid α} {v : α → V} (hv : M = vectorMatroid (ZMod 2) v M.E)
    {C : Set α} (hC : M.IsCircuit C) :
    ∃ S : Finset α, (↑S : Set α) = C ∧ (↑S : Set α) ⊆ M.E ∧ S.Nonempty ∧
      ∑ x ∈ S, v x = 0 ∧ ∀ T : Finset α, T ⊂ S → T.Nonempty → ∑ x ∈ T, v x ≠ 0 := by
  rw [hv, vectorMatroid_zmod2_isCircuit_iff] at hC
  obtain ⟨hCE, S, rfl, hne, hsum, hmin⟩ := hC; exact ⟨S, rfl, hCE, hne, hsum, hmin⟩

private lemma isLoop_vectorMatroid_zmod2_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {M : Matroid α} {v : α → V} (hv : M = vectorMatroid (ZMod 2) v M.E) {e : α}
    (he : e ∈ M.E) : M.IsLoop e ↔ v e = 0 := by
  rw [← singleton_dep, iff_of_eq (congrArg (fun N ↦ N.Dep {e}) hv),
    vectorMatroid_zmod2_dep_iff, and_iff_right (singleton_subset_iff.mpr he)]
  exact ⟨fun ⟨S, ⟨x, hxS⟩, hSe, hsum⟩ ↦ by
      have hSeq : S = {e} := Finset.Subset.antisymm
        (fun y hy ↦ Finset.mem_singleton.mpr (mem_singleton_iff.mp (hSe hy)))
        (Finset.singleton_subset_iff.mpr ((mem_singleton_iff.mp (hSe hxS)) ▸ hxS))
      simpa [hSeq] using hsum,
    fun hve ↦ ⟨{e}, Finset.singleton_nonempty e, by simp, by simpa using hve⟩⟩

private lemma sum_erase_eq_of_sum_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq α] {v : α → V} {S : Finset α} (hsum : ∑ x ∈ S, v x = 0)
    {e : α} (heS : e ∈ S) : ∑ x ∈ S.erase e, v x = v e := by
  have hsplit := Finset.add_sum_erase S v heS; rw [hsum] at hsplit
  rw [← zero_add (∑ x ∈ S.erase e, v x), ← add_self_eq_zero_zmod2 (v e), add_assoc, hsplit,
    add_zero]

private lemma sum_erase_eq_zero_of_add_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq α] {v : α → V} {U : Finset α} {e : α} (heU : e ∈ U)
    (hsum : v e + ∑ x ∈ U, v x = 0) : ∑ x ∈ U.erase e, v x = 0 := by
  rwa [← Finset.add_sum_erase U v heU, ← add_assoc, add_self_eq_zero_zmod2, zero_add] at hsum

private lemma eq_singleton_of_erase_eq_empty [DecidableEq α] {U : Finset α} {e : α}
    (heU : e ∈ U) (h : U.erase e = ∅) : U = {e} :=
  Finset.Subset.antisymm (fun x hx ↦ Finset.mem_singleton.mpr <| by_contra fun hxe ↦
    Finset.notMem_empty x (h ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩))
    (Finset.singleton_subset_iff.mpr heU)

private lemma sum_ncard_biUnion_zmod2 [DecidableEq α] {𝒞 : Finset (Finset α)} {U : Finset α}
    (hdisj : (↑𝒞 : Set (Finset α)).PairwiseDisjoint id) (hunion : 𝒞.biUnion id = U)
    (X : Set α) : ∑ D ∈ 𝒞, (((↑D : Set α) ∩ X).ncard : ZMod 2) =
      (((↑U : Set α) ∩ X).ncard : ZMod 2) := by
  have h := Finset.sum_biUnion (s := 𝒞) (t := id)
    (f := fun x ↦ X.indicator (fun _ ↦ (1 : ZMod 2)) x) hdisj
  rw [hunion] at h; simp only [id_eq, sum_indicator_zmod2_eq_ncard] at h; exact h.symm

private lemma nonempty_of_biUnion_eq_nonempty [DecidableEq α] {𝒞 : Finset (Finset α)}
    {U : Finset α} (hunion : 𝒞.biUnion id = U) (hUne : U.Nonempty) : 𝒞.Nonempty :=
  𝒞.eq_empty_or_nonempty.resolve_left fun h ↦ hUne.ne_empty (hunion ▸ h ▸ Finset.biUnion_empty)

private lemma IsCircuit.eq_of_subset_dep {N : Matroid α} {K B : Set α}
    (hK : N.IsCircuit K) (hBK : B ⊆ K) (hB : N.Dep B) : K = B :=
  have ⟨_, hJB, hJc⟩ := hB.exists_isCircuit_subset
  Subset.antisymm ((hJc.eq_of_subset_isCircuit hK (hJB.trans hBK)) ▸ hJB) hBK

private lemma coe_eq_union_pair_of_mem [DecidableEq α] {K : Finset α} {a γ : α}
    (haK : a ∈ K) (hγK : γ ∈ K) {S : Set α} (hS : (↑((K.erase a).erase γ) : Set α) = S) :
    (↑K : Set α) = S ∪ {a, γ} := by
  rw [← hS]; ext x
  simp only [Finset.mem_coe, Finset.mem_erase, mem_union, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun hx ↦ by tauto, fun h ↦ by rcases h with ⟨_, _, hx⟩ | rfl | rfl <;> assumption⟩

private lemma exists_ne_isOXCircuit_of_sum_ne {M : Matroid α} {X : Set α}
    {𝒞 : Finset (Finset α)} {D₁ : Finset α} (h𝒞circ : ∀ D ∈ 𝒞, M.IsCircuit (↑D : Set α))
    (hD₁ : D₁ ∈ 𝒞) (hne : ∑ D ∈ 𝒞, (((↑D : Set α) ∩ X).ncard : ZMod 2) ≠
      (((↑D₁ : Set α) ∩ X).ncard : ZMod 2)) :
    ∃ D₂ ∈ 𝒞, D₂ ≠ D₁ ∧ IsOXCircuit M X (↑D₂ : Set α) := by
  classical
  by_contra hall; push Not at hall; refine hne ?_
  rw [← Finset.add_sum_erase 𝒞 _ hD₁, Finset.sum_eq_zero fun D hD ↦ by
    have hD' := Finset.mem_erase.mp hD
    exact (ZMod.natCast_eq_zero_iff _ _).mpr <| even_iff_two_dvd.mp
      ((IsCircuit.isEXCircuit_iff_not_isOXCircuit (h𝒞circ D hD'.2)
        (D.finite_toSet.inter_of_left X)).mpr (hall D hD'.2 hD'.1)).even_ncard_inter, add_zero]

private lemma esSplit_dep_of_finset_sum_zero {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {M : Matroid α} {v : α → V}
    (hv : M = vectorMatroid (ZMod 2) v M.E) {X D : Set α} {e a γ : α} (he : e ∈ M.E)
    (haγ : a ≠ γ) (hDE : D ⊆ M.E ∪ {a, γ}) {K : Finset α} (hKne : K.Nonempty)
    (hKD : (↑K : Set α) ⊆ D) (hsum : ∑ x ∈ K, esSplitVec v X e a γ x = 0) :
    (esSplit M X e a γ).Dep D := by
  rw [esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
    vectorMatroid_zmod2_dep_iff]; exact ⟨hDE, K, hKne, hKD, hsum⟩

private lemma sum_esSplitVec_union_eq_zero {V : Type*} [AddCommGroup V]
    [DecidableEq α] {M : Matroid α} {v : α → V} {X : Set α} {e a γ : α}
    (ha : a ∉ M.E) (hγ : γ ∉ M.E) {S₁ S₂ : Finset α}
    (h1E : (↑S₁ : Set α) ⊆ M.E) (h2E : (↑S₂ : Set α) ⊆ M.E)
    (h1odd : Odd ((↑S₁ : Set α) ∩ X).ncard) (h2odd : Odd ((↑S₂ : Set α) ∩ X).ncard)
    (h1sum : ∑ x ∈ S₁, v x = 0) (h2sum : ∑ x ∈ S₂, v x = 0) (hdisj : Disjoint S₁ S₂) :
    ∑ x ∈ S₁ ∪ S₂, esSplitVec v X e a γ x = 0 := by
  rw [Finset.sum_union hdisj, sum_esSplitVec_of_subset_ground v X e ha hγ h1E,
    sum_esSplitVec_of_subset_ground v X e ha hγ h2E,
    (sum_indicator_zmod2_eq_one_iff S₁ X).mpr h1odd,
    (sum_indicator_zmod2_eq_one_iff S₂ X).mpr h2odd, h1sum, h2sum]
  exact zmod2_pair_add_eq_zero (by decide) (add_zero 0)

private lemma sum_esSplitVec_insert_e_gamma_eq_zero {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [DecidableEq α] {M : Matroid α} {v : α → V} {X : Set α} {e a γ : α}
    (he : e ∈ M.E) (heX : e ∈ X) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ)
    {S : Finset α} (hSE : (↑S : Set α) ⊆ M.E) (heS : e ∉ S)
    (hodd : Odd ((↑S : Set α) ∩ X).ncard) (hSsum : ∑ x ∈ S, v x = 0) :
    ∑ x ∈ insert γ (insert e S), esSplitVec v X e a γ x = 0 := by
  have hea : e ≠ a := fun h ↦ ha (h ▸ he); have heγ : e ≠ γ := fun h ↦ hγ (h ▸ he)
  have hγnot : γ ∉ insert e S := fun h ↦
    (Finset.mem_insert.mp h).elim (fun h' ↦ heγ h'.symm) fun h' ↦ hγ (hSE h')
  rw [Finset.sum_insert hγnot, Finset.sum_insert heS, esSplitVec_gamma_of_mem v haγ.symm heX,
    esSplitVec_of_ne_of_mem v hea heγ heX, sum_esSplitVec_of_subset_ground v X e ha hγ hSE,
    (sum_indicator_zmod2_eq_one_iff S X).mpr hodd, hSsum]
  exact zmod2_pair_add_three_eq_zero (v e)

private lemma sum_esSplitVec_delta_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq α] {M : Matroid α} (v : α → V) (X : Set α) {e a γ : α}
    (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) :
    ∑ x ∈ insert e (insert a {γ}), esSplitVec v X e a γ x = 0 := by
  have hea : e ≠ a := fun h ↦ ha (h ▸ he); have heγ : e ≠ γ := fun h ↦ hγ (h ▸ he)
  rw [Finset.sum_insert (by simp [hea, heγ]), Finset.sum_insert (by simp [haγ]),
    Finset.sum_singleton, ← esSplitVec_add_e_add_gamma v X hea heγ haγ.symm]; abel

private lemma dep_esSplit_of_mem_C2 {M : Matroid α} {X D : Set α} {e a γ : α}
    (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ)
    (hD : D ∈ esSplitCircuitsC1 M X) : (esSplit M X e a γ).Dep D := by
  classical
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj, rfl, _⟩ := mem_esSplitCircuitsC1_iff.mp hD
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  obtain ⟨S₁, rfl, h1E, h1ne, h1sum, _⟩ := isCircuit_toFinset hv hC₁.isCircuit
  obtain ⟨S₂, rfl, h2E, _, h2sum, _⟩ := isCircuit_toFinset hv hC₂.isCircuit
  exact esSplit_dep_of_finset_sum_zero hv he haγ ((union_subset h1E h2E).trans subset_union_left)
    (h1ne.mono Finset.subset_union_left) (by rw [Finset.coe_union])
    (sum_esSplitVec_union_eq_zero ha hγ h1E h2E hC₁.odd_ncard_inter hC₂.odd_ncard_inter
      h1sum h2sum (Finset.disjoint_coe.mp hdisj))

private lemma dep_esSplit_of_mem_C3₁ {M : Matroid α} {X D : Set α} {e a γ : α}
    (hM : M.IsBinary) (he : e ∈ M.E) (heX : e ∈ X) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) (hD : D ∈ esSplitCircuitsC3₁ M X e γ) : (esSplit M X e a γ).Dep D := by
  classical
  obtain ⟨C, hC, heC, rfl⟩ := mem_esSplitCircuitsC3₁_iff.mp hD
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  obtain ⟨S, rfl, hSE, _, hSsum, _⟩ := isCircuit_toFinset hv hC.isCircuit
  exact esSplit_dep_of_finset_sum_zero hv he haγ
    (union_subset (hSE.trans subset_union_left)
      (insert_subset (Or.inl he) (singleton_subset_iff.mpr (Or.inr (Or.inr rfl)))))
    (Finset.insert_nonempty γ (insert e S))
    (by intro x hx; simp only [Finset.coe_insert, mem_insert_iff, mem_union, mem_singleton_iff]
          at hx ⊢; tauto)
    (sum_esSplitVec_insert_e_gamma_eq_zero he heX ha hγ haγ hSE heC hC.odd_ncard_inter hSsum)

private lemma dep_esSplit_of_mem_C3₄ {M : Matroid α} {X D : Set α} {e a γ : α}
    (hM : M.IsBinary) (he : e ∈ M.E) (heX : e ∈ X) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) (hD : D ∈ esSplitCircuitsC3₄ M X e γ) : (esSplit M X e a γ).Dep D := by
  classical
  obtain ⟨C₁, C₂, hC₁, heC₁, hC₂, hdisj, rfl, _, _, _⟩ := mem_esSplitCircuitsC3₄_iff.mp hD
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  obtain ⟨S₁, rfl, h1E, _, h1sum, _⟩ := isCircuit_toFinset hv hC₁.isCircuit
  obtain ⟨S₂, rfl, h2E, _, h2sum, _⟩ := isCircuit_toFinset hv hC₂.isCircuit
  have h1eE : (↑(S₁.erase e) : Set α) ⊆ M.E :=
    (Finset.coe_subset.mpr (Finset.erase_subset e S₁)).trans h1E
  have hγnot : γ ∉ S₁.erase e ∪ S₂ := fun h ↦
    (Finset.mem_union.mp h).elim (fun h1 ↦ hγ (h1eE h1)) fun h2 ↦ hγ (h2E h2)
  have hodd1 : Odd ((↑(S₁.erase e) : Set α) ∩ X).ncard := by
    rw [Finset.coe_erase]
    exact (odd_sdiff_singleton_inter_iff S₁.finite_toSet heC₁ heX).mpr hC₁.even_ncard_inter
  refine esSplit_dep_of_finset_sum_zero hv he haγ
    (union_subset (union_subset ((sdiff_subset.trans h1E).trans subset_union_left)
      (h2E.trans subset_union_left)) (singleton_subset_iff.mpr (Or.inr (Or.inr rfl))))
    (Finset.insert_nonempty γ (S₁.erase e ∪ S₂))
    (by intro x hx; simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_erase,
          mem_insert_iff, mem_union, mem_singleton_iff] at hx ⊢; tauto) ?_
  rw [Finset.sum_insert hγnot,
    Finset.sum_union ((Finset.disjoint_coe.mp hdisj).mono_left (Finset.erase_subset e S₁)),
    esSplitVec_gamma_of_mem v haγ.symm heX, sum_esSplitVec_of_subset_ground v X e ha hγ h1eE,
    sum_esSplitVec_of_subset_ground v X e ha hγ h2E,
    (sum_indicator_zmod2_eq_one_iff (S₁.erase e) X).mpr hodd1,
    (sum_indicator_zmod2_eq_one_iff S₂ X).mpr hC₂.odd_ncard_inter,
    sum_erase_eq_of_sum_zero h1sum heC₁, h2sum]
  exact zmod2_pair_add_three_eq_zero (v e)

private lemma dep_esSplit_esSplitDelta {M : Matroid α} {X : Set α} {e a γ : α}
    (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) :
    (esSplit M X e a γ).Dep (esSplitDelta e a γ) := by
  classical
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  exact esSplit_dep_of_finset_sum_zero hv he haγ
    (by rw [esSplitDelta_def]; exact insert_subset (Or.inl he) (insert_subset
      (Or.inr (Or.inl rfl)) (singleton_subset_iff.mpr (Or.inr (Or.inr rfl)))))
    (Finset.insert_nonempty e (insert a {γ})) (by rw [esSplitDelta_def]; simp)
    (sum_esSplitVec_delta_eq_zero v X he ha hγ haγ)

private lemma exists_circuits_biUnion_eq_of_subset_ground_sum_zero {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq α] {M : Matroid α} {v : α → V}
    (hv : M = vectorMatroid (ZMod 2) v M.E) {U : Finset α} (hUE : (↑U : Set α) ⊆ M.E)
    (hsum : ∑ x ∈ U, v x = 0) :
    ∃ 𝒞 : Finset (Finset α), (∀ D ∈ 𝒞, M.IsCircuit (↑D : Set α)) ∧
      (↑𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = U :=
  let ⟨𝒞, h𝒞, hdisj, hunion⟩ :=
    exists_finset_circuits_pairwiseDisjoint_biUnion_eq_of_sum_eq_zero hUE hsum
  ⟨𝒞, fun D hD ↦ hv ▸ h𝒞 D hD, hdisj, hunion⟩

private lemma exists_C0_or_C2_subset_of_even_sum_zero {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {M : Matroid α} {v : α → V}
    (hv : M = vectorMatroid (ZMod 2) v M.E) {X : Set α} {U : Finset α}
    (hUE : (↑U : Set α) ⊆ M.E) (hUne : U.Nonempty) (hsum : ∑ x ∈ U, v x = 0)
    (heven : Even ((↑U : Set α) ∩ X).ncard) :
    (∃ C₀ ∈ esSplitCircuitsC0 M X, C₀ ⊆ ↑U) ∨ (∃ D ∈ esSplitCircuitsC1 M X, D ⊆ ↑U) := by
  classical
  by_cases hex : ∃ C₀ ∈ esSplitCircuitsC0 M X, C₀ ⊆ ↑U
  · exact Or.inl hex
  · push Not at hex
    obtain ⟨𝒞, h𝒞circ, h𝒞disj, h𝒞union⟩ :=
      exists_circuits_biUnion_eq_of_subset_ground_sum_zero hv hUE hsum
    obtain ⟨D₁, hD₁𝒞⟩ := nonempty_of_biUnion_eq_nonempty h𝒞union hUne
    have hD₁sub : (↑D₁ : Set α) ⊆ ↑U :=
      Finset.coe_subset.mpr (h𝒞union ▸ Finset.subset_biUnion_of_mem id hD₁𝒞)
    have hD₁OX : IsOXCircuit M X (↑D₁ : Set α) :=
      (IsCircuit.isOXCircuit_or_isEXCircuit (h𝒞circ D₁ hD₁𝒞)
        (D₁.finite_toSet.inter_of_left X)).resolve_right fun hEX ↦ hex (↑D₁) hEX hD₁sub
    have hsum_ne : ∑ D ∈ 𝒞, (((↑D : Set α) ∩ X).ncard : ZMod 2) ≠
        (((↑D₁ : Set α) ∩ X).ncard : ZMod 2) := by
      rw [sum_ncard_biUnion_zmod2 h𝒞disj h𝒞union X,
        (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp heven),
        ← sum_indicator_zmod2_eq_ncard,
        (sum_indicator_zmod2_eq_one_iff D₁ X).mpr hD₁OX.odd_ncard_inter]; exact zero_ne_one
    obtain ⟨D₂, hD₂𝒞, hD₂ne, hD₂OX⟩ := exists_ne_isOXCircuit_of_sum_ne h𝒞circ hD₁𝒞 hsum_ne
    have hD₂sub : (↑D₂ : Set α) ⊆ ↑U :=
      Finset.coe_subset.mpr (h𝒞union ▸ Finset.subset_biUnion_of_mem id hD₂𝒞)
    exact Or.inr ⟨↑D₁ ∪ ↑D₂, mem_esSplitCircuitsC1_iff.mpr ⟨↑D₁, ↑D₂, hD₁OX, hD₂OX,
      Finset.disjoint_coe.mpr (h𝒞disj hD₁𝒞 hD₂𝒞 hD₂ne.symm), rfl,
      fun C₀ hC₀ hs ↦ hex C₀ hC₀ (hs.trans (union_subset hD₁sub hD₂sub))⟩,
      union_subset hD₁sub hD₂sub⟩

end Helpers

/-! ### 3. Circuit Membership and Minimality Characterizations -/

section Circuits

variable {α : Type*}

/-- Every $EX$-circuit `C` of a binary matroid `M` remains a circuit of `esSplit M X e a γ`. -/
theorem IsEXCircuit.isCircuit_esSplit {M : Matroid α} {X C : Set α} {e a γ : α}
    (hC : IsEXCircuit M X C) (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) : (esSplit M X e a γ).IsCircuit C := by
  classical
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  obtain ⟨S, rfl, hSE, hSne, hSsum, hSmin⟩ := isCircuit_toFinset hv hC.isCircuit
  rw [esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
    vectorMatroid_zmod2_isCircuit_coe_iff]
  refine ⟨hSE.trans subset_union_left, hSne, ?_, fun T hTS hTne hTsum ↦ ?_⟩
  · rw [sum_esSplitVec_of_subset_ground v X e ha hγ hSE,
      (sum_indicator_zmod2_eq_zero_iff S X).mpr hC.even_ncard_inter, hSsum]; rfl
  · rw [sum_esSplitVec_of_subset_ground v X e ha hγ
      ((Finset.coe_subset.mpr hTS.subset).trans hSE)] at hTsum
    exact hSmin T hTS hTne (congrArg Prod.snd hTsum)

/-- For every $OX$-circuit `C` of a binary matroid `M`, `C ∪ {a}` is a circuit of
`esSplit M X e a γ`. -/
theorem IsOXCircuit.isCircuit_esSplit_union_a {M : Matroid α} {X C : Set α} {e a γ : α}
    (hC : IsOXCircuit M X C) (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) : (esSplit M X e a γ).IsCircuit (C ∪ {a}) := by
  classical
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  obtain ⟨S, rfl, hSE, _, hSsum, hSmin⟩ := isCircuit_toFinset hv hC.isCircuit
  have hK_coe : (↑(insert a S) : Set α) = (↑S : Set α) ∪ {a} := by
    rw [Finset.coe_insert, union_singleton]
  rw [← hK_coe, esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
    vectorMatroid_zmod2_isCircuit_coe_iff]
  refine ⟨hK_coe ▸ union_subset (hSE.trans subset_union_left)
      (singleton_subset_iff.mpr (Or.inr (Or.inl rfl))), Finset.insert_nonempty a S, ?_,
    fun T hTS hTne hTsum ↦ ?_⟩
  · rw [Finset.sum_insert (fun haS ↦ ha (hSE haS)), esSplitVec_a,
      sum_esSplitVec_of_subset_ground v X e ha hγ hSE,
      (sum_indicator_zmod2_eq_one_iff S X).mpr hC.odd_ncard_inter, hSsum]
    exact zmod2_pair_add_eq_zero (by decide) (zero_add 0)
  · set U : Finset α := T.erase a
    have hUS : U ⊆ S := fun x hx ↦ (Finset.mem_insert.mp
      (hTS.subset (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
    rw [sum_ite_erase _ T a, esSplitVec_a,
      sum_esSplitVec_of_subset_ground v X e ha hγ ((Finset.coe_subset.mpr hUS).trans hSE)]
      at hTsum
    have hsnd : ∑ x ∈ U, v x = 0 := by
      have h2 := congrArg Prod.snd hTsum; by_cases haT : a ∈ T <;> simpa [haT] using h2
    have h1 := congrArg Prod.fst hTsum
    by_cases hUeq : U = S
    · have haT : a ∉ T := fun haT ↦ hTS.ne (Finset.Subset.antisymm hTS.subset
        (Finset.insert_subset haT (hUeq ▸ Finset.erase_subset a T)))
      simp only [haT, ↓reduceIte, zero_add, hUeq,
        (sum_indicator_zmod2_eq_one_iff S X).mpr hC.odd_ncard_inter, Prod.fst_zero] at h1
      exact one_ne_zero h1
    · have hUempty : U = ∅ := by_contra fun hne ↦
        hSmin U (ssubset_iff_subset_ne.mpr ⟨hUS, hUeq⟩) (Finset.nonempty_iff_ne_empty.mpr hne) hsnd
      have haT : a ∈ T := by_contra fun haT ↦ by
        obtain ⟨x, hxT⟩ := hTne
        exact Finset.notMem_empty x
          (hUempty ▸ Finset.mem_erase.mpr ⟨fun h ↦ haT (h ▸ hxT), hxT⟩)
      simp only [haT, ↓reduceIte, hUempty, Finset.sum_empty, Prod.fst_zero] at h1
      exact one_ne_zero h1

/-- Every inclusion-minimal disjoint union `C₁ ∪ C₂` in `esSplitCircuitsC1 M X` is a circuit of
`esSplit M X e a γ`. -/
theorem isCircuit_esSplit_union_of_isOXCircuit {M : Matroid α} {X D : Set α} {e a γ : α}
    (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ)
    (hD : Minimal (· ∈ esSplitCircuitsC1 M X) D) : (esSplit M X e a γ).IsCircuit D := by
  classical
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj, rfl, hnoC0⟩ := mem_esSplitCircuitsC1_iff.mp hD.prop
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  obtain ⟨S₁, rfl, h1E, h1ne, h1sum, _⟩ := isCircuit_toFinset hv hC₁.isCircuit
  obtain ⟨S₂, rfl, h2E, _, h2sum, _⟩ := isCircuit_toFinset hv hC₂.isCircuit
  have hDE : (↑(S₁ ∪ S₂) : Set α) ⊆ M.E := by rw [Finset.coe_union]; exact union_subset h1E h2E
  rw [← Finset.coe_union, esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
    vectorMatroid_zmod2_isCircuit_coe_iff]
  refine ⟨hDE.trans subset_union_left, h1ne.mono Finset.subset_union_left,
    sum_esSplitVec_union_eq_zero ha hγ h1E h2E hC₁.odd_ncard_inter hC₂.odd_ncard_inter
      h1sum h2sum (Finset.disjoint_coe.mp hdisj), fun T hTS hTne hTsum ↦ ?_⟩
  have hTE : (↑T : Set α) ⊆ M.E := (Finset.coe_subset.mpr hTS.subset).trans hDE
  rw [sum_esSplitVec_of_subset_ground v X e ha hγ hTE] at hTsum
  have hTsub : (↑T : Set α) ⊆ (↑S₁ : Set α) ∪ ↑S₂ :=
    (Finset.coe_subset.mpr hTS.subset).trans (by rw [Finset.coe_union])
  rcases exists_C0_or_C2_subset_of_even_sum_zero hv hTE hTne (congrArg Prod.snd hTsum)
      ((sum_indicator_zmod2_eq_zero_iff T X).mp (congrArg Prod.fst hTsum)) with
    ⟨C₀, hC₀, hsub⟩ | ⟨B, hB, hsub⟩
  · exact hnoC0 C₀ hC₀ (hsub.trans hTsub)
  · exact hTS.ne <| Finset.Subset.antisymm hTS.subset <| Finset.coe_subset.mp <| by
      rw [Finset.coe_union]; exact (hD.le_of_le hB (hsub.trans hTsub)).trans hsub

/-- For every $OX$-circuit `C` of a binary matroid `M` containing `e ∈ X`, `(C \ {e}) ∪ {γ}` is
a circuit of `esSplit M X e a γ`. -/
theorem isCircuit_esSplit_sdiff_e_union_gamma {M : Matroid α} {X C : Set α} {e a γ : α}
    (hM : M.IsBinary) (he : e ∈ M.E) (heX : e ∈ X) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) (hC : IsOXCircuit M X C) (heC : e ∈ C) :
    (esSplit M X e a γ).IsCircuit ((C \ {e}) ∪ {γ}) := by
  classical
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  obtain ⟨S, rfl, hSE, _, hSsum, hSmin⟩ := isCircuit_toFinset hv hC.isCircuit
  have hSeE : (↑(S.erase e) : Set α) ⊆ M.E :=
    (Finset.coe_subset.mpr (Finset.erase_subset e S)).trans hSE
  let K : Finset α := insert γ (S.erase e)
  have hK_coe : (↑K : Set α) = ((↑S : Set α) \ {e}) ∪ {γ} := by
    rw [Finset.coe_insert, Finset.coe_erase, union_singleton]
  have hKE : (↑K : Set α) ⊆ M.E ∪ {a, γ} := by
    rw [Finset.coe_insert]; exact insert_subset (Or.inr (Or.inr rfl)) (hSeE.trans subset_union_left)
  have heven_Se : Even ((↑(S.erase e) : Set α) ∩ X).ncard := by
    rw [Finset.coe_erase, ← Nat.not_odd_iff_even,
      odd_sdiff_singleton_inter_iff S.finite_toSet heC heX, Nat.not_even_iff_odd]
    exact hC.odd_ncard_inter
  rw [← hK_coe, esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
    vectorMatroid_zmod2_isCircuit_coe_iff]
  refine ⟨hKE, Finset.insert_nonempty γ _, ?_, fun T hTK hTne hTsum ↦ ?_⟩
  · rw [Finset.sum_insert (fun h ↦ hγ (hSeE h)), esSplitVec_gamma_of_mem v haγ.symm heX,
      sum_esSplitVec_of_subset_ground v X e ha hγ hSeE,
      (sum_indicator_zmod2_eq_zero_iff (S.erase e) X).mpr heven_Se,
      sum_erase_eq_of_sum_zero hSsum heC]
    exact zmod2_pair_add_eq_zero (add_zero 0) (add_self_eq_zero_zmod2 (v e))
  · obtain ⟨_, _, hsnd⟩ := sum_esSplitVec_split v heX ha hγ haγ
      ((Finset.coe_subset.mpr hTK.subset).trans hKE)
    have haT : a ∉ T := fun haT ↦
      (Finset.mem_insert.mp (hTK.subset haT)).elim (fun h ↦ haγ h) (fun h ↦ ha (hSeE h))
    rw [Finset.erase_eq_of_notMem haT, congrArg Prod.snd hTsum, Prod.snd_zero] at hsnd
    set U := T.erase γ
    have hU_sub : U ⊆ S.erase e := fun x hx ↦ (Finset.mem_insert.mp
      (hTK.subset (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
    by_cases hγT : γ ∈ T
    · simp only [hγT, ↓reduceIte] at hsnd
      have heU : e ∉ U := fun heU ↦ (Finset.mem_erase.mp (hU_sub heU)).1 rfl
      have hins_ne : insert e U ≠ S := fun heq ↦ hTK.ne <| Finset.Subset.antisymm hTK.subset <|
        Finset.insert_subset hγT fun x hx ↦ Finset.erase_subset γ T <|
          (Finset.mem_insert.mp (heq.symm ▸ Finset.erase_subset e S hx)).resolve_left
            (Finset.mem_erase.mp hx).1
      exact hSmin (insert e U) (ssubset_iff_subset_ne.mpr
        ⟨Finset.insert_subset heC (hU_sub.trans (Finset.erase_subset e S)), hins_ne⟩)
        (Finset.insert_nonempty e U) (by rw [Finset.sum_insert heU]; exact hsnd.symm)
    · simp only [hγT, ↓reduceIte, zero_add] at hsnd
      have hUeq : U = T := Finset.erase_eq_of_notMem hγT
      exact hSmin U (lt_of_le_of_lt hU_sub (Finset.erase_ssubset heC)) (hUeq ▸ hTne) hsnd.symm

/-- For every circuit `C` of a binary matroid `M` with `e ∈ C`, `e ∈ X`, and `|(C \ {e}) ∩ X|`
odd (equivalently `C` is an $EX$-circuit), `(C \ {e}) ∪ {a, γ}` is a circuit of
`esSplit M X e a γ`. -/
theorem isCircuit_esSplit_sdiff_e_union_a_gamma {M : Matroid α} {X C : Set α} {e a γ : α}
    (hM : M.IsBinary) (he : e ∈ M.E) (heX : e ∈ X) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) (hC : M.IsCircuit C) (heC : e ∈ C) (hodd : Odd ((C \ {e}) ∩ X).ncard) :
    (esSplit M X e a γ).IsCircuit ((C \ {e}) ∪ {a, γ}) := by
  classical
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  obtain ⟨S, rfl, hSE, _, hSsum, hSmin⟩ := isCircuit_toFinset hv hC
  have hSeE : (↑(S.erase e) : Set α) ⊆ M.E :=
    (Finset.coe_subset.mpr (Finset.erase_subset e S)).trans hSE
  let K : Finset α := insert a (insert γ (S.erase e))
  have haK_not : a ∉ insert γ (S.erase e) := fun h ↦
    (Finset.mem_insert.mp h).elim haγ fun h' ↦ ha (hSeE h')
  have hK_coe : (↑K : Set α) = ((↑S : Set α) \ {e}) ∪ {a, γ} := by
    ext x; simp only [K, Finset.coe_insert, Finset.coe_erase, mem_insert_iff, mem_union,
      mem_singleton_iff]; tauto
  have hKE : (↑K : Set α) ⊆ M.E ∪ {a, γ} := hK_coe ▸
    union_subset ((sdiff_subset.trans hSE).trans subset_union_left) subset_union_right
  have hodd_Se : Odd ((↑(S.erase e) : Set α) ∩ X).ncard := by rwa [Finset.coe_erase]
  rw [← hK_coe, esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
    vectorMatroid_zmod2_isCircuit_coe_iff]
  refine ⟨hKE, Finset.insert_nonempty a _, ?_, fun T hTK hTne hTsum ↦ ?_⟩
  · rw [Finset.sum_insert haK_not, Finset.sum_insert (fun h ↦ hγ (hSeE h)), esSplitVec_a,
      esSplitVec_gamma_of_mem v haγ.symm heX, sum_esSplitVec_of_subset_ground v X e ha hγ hSeE,
      (sum_indicator_zmod2_eq_one_iff (S.erase e) X).mpr hodd_Se,
      sum_erase_eq_of_sum_zero hSsum heC]
    exact Prod.ext (by simp only [Prod.fst_add, Prod.fst_zero]; decide)
      (by simp only [Prod.snd_add, Prod.snd_zero, add_self_eq_zero_zmod2])
  · obtain ⟨_, hfst, hsnd⟩ := sum_esSplitVec_split v heX ha hγ haγ
      ((Finset.coe_subset.mpr hTK.subset).trans hKE)
    set U := (T.erase a).erase γ
    have hU_sub : U ⊆ S.erase e := fun x hx ↦ by
      simp only [U, Finset.mem_erase] at hx
      exact (Finset.mem_insert.mp ((Finset.mem_insert.mp
        (hTK.subset hx.2.2)).resolve_left hx.2.1)).resolve_left hx.1
    rw [congrArg Prod.fst hTsum, Prod.fst_zero] at hfst
    rw [congrArg Prod.snd hTsum, Prod.snd_zero] at hsnd
    by_cases hγT : γ ∈ T
    · simp only [hγT, ↓reduceIte] at hsnd
      have heU : e ∉ U := fun heU ↦ (Finset.mem_erase.mp (hU_sub heU)).1 rfl
      have hins_eq : insert e U = S := by_contra fun hne ↦
        hSmin (insert e U) (ssubset_iff_subset_ne.mpr
          ⟨Finset.insert_subset heC (hU_sub.trans (Finset.erase_subset e S)), hne⟩)
          (Finset.insert_nonempty e U) (by rw [Finset.sum_insert heU]; exact hsnd.symm)
      have hU_eq : U = S.erase e := by rw [← hins_eq, Finset.erase_insert heU]
      have haT : a ∉ T := fun haT ↦ hTK.ne <| Finset.Subset.antisymm hTK.subset fun x hxK ↦ by
        rcases Finset.mem_insert.mp hxK with rfl | h1
        · exact haT
        · exact (Finset.mem_insert.mp h1).elim (· ▸ hγT) fun h2 ↦
            (Finset.mem_erase.mp (Finset.mem_erase.mp (hU_eq ▸ h2)).2).2
      simp only [haT, ↓reduceIte, zero_add, hU_eq,
        (sum_indicator_zmod2_eq_one_iff (S.erase e) X).mpr hodd_Se] at hfst
      exact one_ne_zero hfst.symm
    · simp only [hγT, ↓reduceIte, zero_add] at hsnd
      have hU_empty : U = ∅ := by_contra fun hne ↦
        hSmin U (lt_of_le_of_lt hU_sub (Finset.erase_ssubset heC))
          (Finset.nonempty_iff_ne_empty.mpr hne) hsnd.symm
      have haT : a ∈ T := by_contra fun haT ↦ by
        obtain ⟨x, hxT⟩ := hTne
        exact Finset.notMem_empty x (hU_empty ▸ Finset.mem_erase.mpr
          ⟨fun h ↦ hγT (h ▸ hxT), Finset.mem_erase.mpr ⟨fun h ↦ haT (h ▸ hxT), hxT⟩⟩)
      simp only [haT, ↓reduceIte, hU_empty, Finset.sum_empty, add_zero] at hfst
      exact one_ne_zero hfst.symm

/-- The splitting triangle `esSplitDelta e a γ = {e, a, γ}` is a circuit of `esSplit M X e a γ`
if and only if `e` is not a loop of `M`. -/
theorem isCircuit_esSplit_esSplitDelta_iff {M : Matroid α} {X : Set α} {e a γ : α}
    (hM : M.IsBinary) (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) :
    (esSplit M X e a γ).IsCircuit (esSplitDelta e a γ) ↔ ¬ M.IsLoop e := by
  classical
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  have hea : e ≠ a := fun h ↦ ha (h ▸ he); have heγ : e ≠ γ := fun h ↦ hγ (h ▸ he)
  let K : Finset α := insert e (insert a {γ})
  have hK_coe : (↑K : Set α) = esSplitDelta e a γ := by rw [esSplitDelta_def]; simp [K]
  rw [← hK_coe, esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
    vectorMatroid_zmod2_isCircuit_coe_iff, isLoop_vectorMatroid_zmod2_iff hv he]
  refine ⟨fun ⟨_, _, _, hmin⟩ hve0 ↦ ?_, fun hve_ne ↦ ⟨by
      rw [hK_coe, esSplitDelta_def]; exact insert_subset (Or.inl he) (insert_subset
        (Or.inr (Or.inl rfl)) (singleton_subset_iff.mpr (Or.inr (Or.inr rfl)))),
      Finset.insert_nonempty e _, sum_esSplitVec_delta_eq_zero v X he ha hγ haγ,
      fun T hTK hTne hTsum ↦ ?_⟩⟩
  · by_cases heX : e ∈ X
    · refine hmin {γ} (ssubset_iff_subset_ne.mpr ⟨by simp [K], fun h ↦ haγ
        (Finset.mem_singleton.mp (h ▸ (by simp [K] : a ∈ K)))⟩) (Finset.singleton_nonempty γ) ?_
      rw [Finset.sum_singleton, esSplitVec_gamma_of_mem v haγ.symm heX, hve0]; rfl
    · refine hmin {e} (ssubset_iff_subset_ne.mpr ⟨by simp [K], fun h ↦ hea
        (Finset.mem_singleton.mp (h ▸ (by simp [K] : a ∈ K))).symm⟩)
        (Finset.singleton_nonempty e) ?_
      rw [Finset.sum_singleton, esSplitVec_of_ne_of_notMem v hea heγ heX, hve0]; rfl
  · have hflt : K.filter (· ∈ T) = T := Finset.ext fun x ↦ by
      simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTK.subset h, h⟩⟩
    have hsum_T : ∑ x ∈ T, esSplitVec v X e a γ x =
        (if e ∈ T then esSplitVec v X e a γ e else 0) +
        ((if a ∈ T then esSplitVec v X e a γ a else 0) +
          if γ ∈ T then esSplitVec v X e a γ γ else 0) := by
      conv_lhs => rw [← hflt, Finset.sum_filter, Finset.sum_insert (by simp [hea, heγ]),
        Finset.sum_insert (by simp [haγ]), Finset.sum_singleton]
    rw [hsum_T] at hTsum
    have h1 := congrArg Prod.fst hTsum; have h2 := congrArg Prod.snd hTsum
    by_cases heT : e ∈ T <;> by_cases haT : a ∈ T <;> by_cases hγT : γ ∈ T <;>
      simp only [heT, haT, hγT, ↓reduceIte, Prod.fst_add, Prod.fst_zero, Prod.snd_add,
        Prod.snd_zero, add_zero, zero_add, esSplitVec_a, esSplitVec_gamma v X haγ.symm,
        esSplitVec_fst_of_ne v X hea heγ, esSplitVec_snd_of_ne v X hea heγ] at h1 h2
    all_goals first
      | exact hve_ne h2
      | exact one_ne_zero h1
      | (by_cases heX : e ∈ X
         · simp only [Set.indicator_of_mem heX] at h1
           exact (by decide : (1 : ZMod 2) + (1 + 1) ≠ 0) h1
         · simp only [Set.indicator_of_notMem heX, zero_add] at h1; exact one_ne_zero h1)
      | (obtain ⟨x, hxT⟩ := hTne; have hxK := hTK.subset hxT
         simp only [K, Finset.mem_insert, Finset.mem_singleton] at hxK
         rcases hxK with rfl | rfl | rfl <;> contradiction)
      | (refine hTK.ne <| Finset.Subset.antisymm hTK.subset fun x hx ↦ ?_
         simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
         rcases hx with rfl | rfl | rfl <;> assumption)

/-- Sharp minimality characterization for $\mathcal{C}_{3,1}$: for an $OX$-circuit `C` of a
binary matroid `M` with `e ∉ C` and `e ∈ X`, `C ∪ {e, γ}` is a circuit of `esSplit M X e a γ`
if and only if `C` is the unique circuit of `M` contained in `C ∪ {e}`. -/
theorem isCircuit_esSplit_union_e_gamma_iff {M : Matroid α} {X C : Set α} {e a γ : α}
    (hM : M.IsBinary) (he : e ∈ M.E) (heX : e ∈ X) (ha : a ∉ M.E) (hγ : γ ∉ M.E)
    (haγ : a ≠ γ) (hC : IsOXCircuit M X C) (heC : e ∉ C) :
    (esSplit M X e a γ).IsCircuit (C ∪ {e, γ}) ↔
      ∀ C', M.IsCircuit C' → C' ⊆ C ∪ {e} → C' = C := by
  classical
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  obtain ⟨S, rfl, hSE, _, hSsum, hSmin⟩ := isCircuit_toFinset hv hC.isCircuit
  have hea : e ≠ a := fun h ↦ ha (h ▸ he); have heγ : e ≠ γ := fun h ↦ hγ (h ▸ he)
  let K : Finset α := insert γ (insert e S)
  have hK_coe : (↑K : Set α) = (↑S : Set α) ∪ {e, γ} := by
    ext x; simp only [K, Finset.coe_insert, mem_insert_iff, mem_union, mem_singleton_iff]; tauto
  have hKE : (↑K : Set α) ⊆ M.E ∪ {a, γ} := hK_coe ▸ union_subset (hSE.trans subset_union_left)
    (insert_subset (Or.inl he) (singleton_subset_iff.mpr (Or.inr (Or.inr rfl))))
  refine ⟨fun hcirc C' hC' hC'sub ↦ by_contra fun hne ↦ ?_, fun huniq ↦ ?_⟩
  · have heC' : e ∈ C' := by_contra fun heC' ↦ hne (hC'.eq_of_subset_isCircuit hC.isCircuit
      fun x hx ↦ (hC'sub hx).resolve_right fun h ↦ heC' (h ▸ hx))
    rcases IsBinary.isOXCircuit_or_isEXCircuit hM (X := X) hC' with hC'OX | hC'EX
    · have hsub : (C' \ {e}) ∪ {γ} ⊆ (↑S : Set α) ∪ {e, γ} := fun x hx ↦
        hx.elim (fun h ↦ Or.inl ((hC'sub h.1).resolve_right h.2)) (fun h ↦ Or.inr (Or.inr h))
      have he_in : e ∈ (C' \ {e}) ∪ {γ} :=
        ((isCircuit_esSplit_sdiff_e_union_gamma hM he heX ha hγ haγ hC'OX
          heC').eq_of_subset_isCircuit hcirc hsub).symm ▸ Or.inr (Or.inl rfl)
      exact he_in.elim (fun h ↦ h.2 rfl) heγ
    · exact hγ (hC'.subset_ground (((hC'EX.isCircuit_esSplit hM he ha hγ
        haγ).eq_of_subset_isCircuit hcirc (hC'sub.trans (union_subset subset_union_left
        (singleton_subset_iff.mpr (Or.inr (Or.inl rfl)))))).symm ▸ Or.inr (Or.inr rfl)))
  · rw [← hK_coe, esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def,
      vectorMatroid_zmod2_isCircuit_coe_iff]
    refine ⟨hKE, Finset.insert_nonempty γ _,
      sum_esSplitVec_insert_e_gamma_eq_zero he heX ha hγ haγ hSE heC hC.odd_ncard_inter hSsum,
      fun T hTK hTne hTsum ↦ ?_⟩
    obtain ⟨_, hfst, hsnd⟩ := sum_esSplitVec_split v heX ha hγ haγ
      ((Finset.coe_subset.mpr hTK.subset).trans hKE)
    have haT : a ∉ T := fun haT ↦ (Finset.mem_insert.mp (hTK.subset haT)).elim haγ
      fun h1 ↦ (Finset.mem_insert.mp h1).elim (fun h ↦ hea h.symm) fun h ↦ ha (hSE h)
    rw [Finset.erase_eq_of_notMem haT, congrArg Prod.fst hTsum, Prod.fst_zero] at hfst
    rw [Finset.erase_eq_of_notMem haT, congrArg Prod.snd hTsum, Prod.snd_zero] at hsnd
    simp only [haT, ↓reduceIte, zero_add] at hfst
    set U := T.erase γ
    have hU_sub : U ⊆ insert e S := fun x hx ↦ (Finset.mem_insert.mp
      (hTK.subset (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
    have hCe_E : (↑(insert e S) : Set α) ⊆ M.E := by
      rw [Finset.coe_insert]; exact insert_subset he hSE
    have hCe_coe : (↑(insert e S) : Set α) = (↑S : Set α) ∪ {e} := by
      rw [Finset.coe_insert, union_singleton]
    have hodd_contra : U = S → False := fun hUeqS ↦ by
      rw [hUeqS, (sum_indicator_zmod2_eq_one_iff S X).mpr hC.odd_ncard_inter] at hfst
      exact one_ne_zero hfst.symm
    by_cases hγT : γ ∈ T
    · simp only [hγT, ↓reduceIte] at hsnd
      by_cases heU : e ∈ U
      · let U' := U.erase e
        have hU'_sub : U' ⊆ S := fun x hx ↦ (Finset.mem_insert.mp
          (hU_sub (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
        have hU'_ne : U' ≠ S := fun heq ↦ hTK.ne <| Finset.Subset.antisymm hTK.subset <|
          Finset.insert_subset hγT <| Finset.insert_subset (Finset.erase_subset γ T heU)
            fun x hx ↦ Finset.erase_subset γ T
              (Finset.erase_subset e U (by change x ∈ U'; rwa [heq]))
        have hU'_empty : U' = ∅ := by_contra fun hne ↦
          hSmin U' (ssubset_iff_subset_ne.mpr ⟨hU'_sub, hU'_ne⟩)
            (Finset.nonempty_iff_ne_empty.mpr hne) (sum_erase_eq_zero_of_add_eq_zero heU hsnd.symm)
        rw [eq_singleton_of_erase_eq_empty heU hU'_empty, Finset.sum_singleton,
          Set.indicator_of_mem heX] at hfst; exact one_ne_zero hfst.symm
      · have hU_sub_S : U ⊆ S := fun x hx ↦
          (Finset.mem_insert.mp (hU_sub hx)).resolve_left fun h ↦ heU (h ▸ hx)
        have hdep : M.Dep (↑(insert e U) : Set α) := by
          rw [hv, vectorMatroid_zmod2_dep_iff]
          exact ⟨(Finset.coe_subset.mpr (Finset.insert_subset_insert e hU_sub_S)).trans hCe_E,
            insert e U, Finset.insert_nonempty e U, Subset.rfl,
            by rw [Finset.sum_insert heU]; exact hsnd.symm⟩
        obtain ⟨D, hDsub, hDcirc⟩ := hdep.exists_isCircuit_subset
        have hDeq : D = ↑S := huniq D hDcirc (hDsub.trans
          ((Finset.coe_subset.mpr (Finset.insert_subset_insert e hU_sub_S)).trans hCe_coe.le))
        exact hodd_contra <| Finset.Subset.antisymm hU_sub_S fun x hxS ↦
          (Finset.mem_insert.mp (hDsub (hDeq.symm ▸ hxS))).resolve_left fun h ↦ heC (h ▸ hxS)
    · simp only [hγT, ↓reduceIte, zero_add] at hsnd
      have hUeqT : U = T := Finset.erase_eq_of_notMem hγT
      obtain ⟨𝒞, h𝒞circ, _, h𝒞union⟩ := exists_circuits_biUnion_eq_of_subset_ground_sum_zero hv
        ((Finset.coe_subset.mpr hU_sub).trans hCe_E) hsnd.symm
      have h𝒞eq : ∀ D ∈ 𝒞, D = S := fun D hD ↦ Finset.coe_injective <|
        huniq (↑D : Set α) (h𝒞circ D hD)
          ((Finset.coe_subset.mpr (h𝒞union ▸ Finset.subset_biUnion_of_mem id hD)).trans
            ((Finset.coe_subset.mpr hU_sub).trans hCe_coe.le))
      obtain ⟨D₀, hD₀⟩ := nonempty_of_biUnion_eq_nonempty h𝒞union (hUeqT ▸ hTne)
      exact hodd_contra <| h𝒞union ▸ Finset.Subset.antisymm
        (Finset.biUnion_subset.mpr fun D hD ↦ (h𝒞eq D hD).le)
        ((h𝒞eq D₀ hD₀).symm.le.trans (Finset.subset_biUnion_of_mem id hD₀))

private lemma mem_candidate_of_gamma_mem_a_mem [DecidableEq α] {M : Matroid α} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] {v : α → V}
    (hv : M = vectorMatroid (ZMod 2) v M.E) {X : Set α} {e a γ : α} (hM : M.IsBinary)
    (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ)
    {K : Finset α} (hC' : (esSplit M X e a γ).IsCircuit (↑K : Set α))
    (haK : a ∈ K) (hγK : γ ∈ K) (hUE : (↑((K.erase a).erase γ) : Set α) ⊆ M.E)
    (hfst : (1 : ZMod 2) +
      ∑ x ∈ (K.erase a).erase γ, X.indicator (fun _ ↦ (1 : ZMod 2)) x = 0)
    (hsnd : v e + ∑ x ∈ (K.erase a).erase γ, v x = 0) :
    (↑K : Set α) ∈ esSplitCandidateCircuits M X e a γ := by
  set U : Finset α := (K.erase a).erase γ
  have hU_sub_K : (↑U : Set α) ⊆ ↑K :=
    Finset.coe_subset.mpr ((Finset.erase_subset γ _).trans (Finset.erase_subset a K))
  have hU_odd : Odd ((↑U : Set α) ∩ X).ncard :=
    (sum_indicator_zmod2_eq_one_iff U X).mp (zmod2_eq_one_of_one_add_eq_zero hfst)
  have hno_Mcirc : ∀ D, M.IsCircuit D → D ⊆ ↑K → False := fun D hDc hDK ↦ by
    rcases IsBinary.isOXCircuit_or_isEXCircuit hM (X := X) hDc with hDOX | hDEX
    · have hγ_in : γ ∈ D ∪ {a} :=
        ((hDOX.isCircuit_esSplit_union_a hM he ha hγ haγ).eq_of_subset_isCircuit hC'
          (union_subset hDK (singleton_subset_iff.mpr haK))).symm ▸ hγK
      exact hγ_in.elim (fun h ↦ hγ (hDc.subset_ground h)) fun h ↦ haγ h.symm
    · exact hγ (hDc.subset_ground
        (((hDEX.isCircuit_esSplit hM he ha hγ haγ).eq_of_subset_isCircuit hC' hDK).symm ▸ hγK))
  by_cases heU : e ∈ U
  · have hU'_empty : U.erase e = ∅ := by_contra fun hne ↦ by
      have hdep : M.Dep (↑(U.erase e) : Set α) := by
        rw [hv, vectorMatroid_zmod2_dep_iff]
        exact ⟨(Finset.coe_subset.mpr (Finset.erase_subset e U)).trans hUE, U.erase e,
          Finset.nonempty_iff_ne_empty.mpr hne, Subset.rfl,
          sum_erase_eq_zero_of_add_eq_zero heU hsnd⟩
      obtain ⟨D, hDU', hDc⟩ := hdep.exists_isCircuit_subset
      exact hno_Mcirc D hDc
        (hDU'.trans ((Finset.coe_subset.mpr (Finset.erase_subset e U)).trans hU_sub_K))
    have hUeq : (↑U : Set α) = {e} := by
      rw [eq_singleton_of_erase_eq_empty heU hU'_empty, Finset.coe_singleton]
    have hKeq : (↑K : Set α) = esSplitDelta e a γ := by
      rw [coe_eq_union_pair_of_mem haK hγK hUeq, esSplitDelta_def, singleton_union]
    simp only [mem_esSplitCandidateCircuits_iff, hKeq, or_true]
  · obtain ⟨𝒞, h𝒞circ, h𝒞disj, h𝒞union⟩ := exists_circuits_biUnion_eq_of_subset_ground_sum_zero hv
      (by rw [Finset.coe_insert]; exact insert_subset he hUE)
      (by rw [Finset.sum_insert heU]; exact hsnd)
    obtain ⟨D, hD𝒞, heD⟩ := Finset.mem_biUnion.mp (h𝒞union.symm ▸ Finset.mem_insert_self e U)
    have hUeq : U = D.erase e := Finset.Subset.antisymm
      (fun x hxU ↦ by
        obtain ⟨D', hD'𝒞, hxD'⟩ := Finset.mem_biUnion.mp
          (h𝒞union.symm ▸ Finset.mem_insert_of_mem hxU)
        by_cases hD'e : e ∈ D'
        · have heq : D' = D := by_contra fun hne ↦
            Finset.disjoint_left.mp (h𝒞disj hD'𝒞 hD𝒞 hne) hD'e heD
          exact Finset.mem_erase.mpr ⟨fun h ↦ heU (h ▸ hxU), heq ▸ hxD'⟩
        · have hD'sub : D' ⊆ U := fun y hy ↦ (Finset.mem_insert.mp
            (h𝒞union ▸ Finset.subset_biUnion_of_mem id hD'𝒞 hy)).resolve_left
            fun (h : y = e) ↦ hD'e (h ▸ hy)
          exact (hno_Mcirc (↑D') (h𝒞circ D' hD'𝒞)
            ((Finset.coe_subset.mpr hD'sub).trans hU_sub_K)).elim)
      (fun x hx ↦ (Finset.mem_insert.mp
        (h𝒞union ▸ Finset.subset_biUnion_of_mem id hD𝒞 (Finset.mem_erase.mp hx).2)).resolve_left
        (Finset.mem_erase.mp hx).1)
    have hUcoe : (↑U : Set α) = (↑D : Set α) \ {e} := by rw [hUeq, Finset.coe_erase]
    simp only [mem_esSplitCandidateCircuits_iff, mem_esSplitCircuitsC3_iff,
      mem_esSplitCircuitsC3₃_iff]
    exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| Or.inr <| Or.inr
      ⟨↑D, h𝒞circ D hD𝒞, heD, hUcoe ▸ hU_odd, coe_eq_union_pair_of_mem haK hγK hUcoe⟩

private lemma mem_candidate_or_C3₄_of_gamma_mem_a_notMem [DecidableEq α] {M : Matroid α}
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {v : α → V}
    (hv : M = vectorMatroid (ZMod 2) v M.E) {X : Set α} {e a γ : α} (hM : M.IsBinary)
    (he : e ∈ M.E) (heX : e ∈ X) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ)
    {K : Finset α} (hC' : (esSplit M X e a γ).IsCircuit (↑K : Set α)) (hγK : γ ∈ K)
    (hUE : (↑((K.erase a).erase γ) : Set α) ⊆ M.E)
    (hfst : ∑ x ∈ (K.erase a).erase γ, X.indicator (fun _ ↦ (1 : ZMod 2)) x = 0)
    (hsnd : v e + ∑ x ∈ (K.erase a).erase γ, v x = 0) :
    (↑K : Set α) ∈ esSplitCandidateCircuits M X e a γ ∨
      (↑K : Set α) ∈ esSplitCircuitsC3₄ M X e γ := by
  set U : Finset α := (K.erase a).erase γ
  have hU_sub_K : (↑U : Set α) ⊆ ↑K :=
    Finset.coe_subset.mpr ((Finset.erase_subset γ _).trans (Finset.erase_subset a K))
  by_cases heU : e ∈ U
  · have hU'_E : (↑(U.erase e) : Set α) ⊆ M.E :=
      (Finset.coe_subset.mpr (Finset.erase_subset e U)).trans hUE
    have hhasOX : HasOXCircuit M X (↑(U.erase e) : Set α) := by
      rw [hv, vectorMatroid_zmod2_hasOXCircuit_iff_of_subset (hv ▸ hU'_E)]
      exact ⟨U.erase e, Subset.rfl, sum_erase_eq_zero_of_add_eq_zero heU hsnd, by
        rw [Finset.coe_erase]
        exact (odd_sdiff_singleton_inter_iff U.finite_toSet heU heX).mpr
          ((sum_indicator_zmod2_eq_zero_iff U X).mp hfst)⟩
    obtain ⟨D, hDU', hDOX⟩ := hhasOX
    have heD : e ∉ D := fun heD ↦ (Finset.mem_erase.mp (hDU' heD)).1 rfl
    have hDK : D ∪ {e, γ} ⊆ ↑K := union_subset
      (hDU'.trans ((Finset.coe_subset.mpr (Finset.erase_subset e U)).trans hU_sub_K))
      (insert_subset (hU_sub_K heU) (singleton_subset_iff.mpr hγK))
    have hKeq := IsCircuit.eq_of_subset_dep hC' hDK (dep_esSplit_of_mem_C3₁ hM he heX ha hγ haγ
      (mem_esSplitCircuitsC3₁_iff.mpr ⟨D, hDOX, heD, rfl⟩))
    simp only [mem_esSplitCandidateCircuits_iff, mem_esSplitCircuitsC3_iff,
      mem_esSplitCircuitsC3₁_iff]
    exact Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| Or.inl ⟨D, hDOX, heD, hKeq⟩
  · by_cases hC'32 : (↑K : Set α) ∈ esSplitCircuitsC3₂ M X e γ
    · simp only [mem_esSplitCandidateCircuits_iff, mem_esSplitCircuitsC3_iff, hC'32, or_true,
        true_or]
    · obtain ⟨𝒞, h𝒞circ, h𝒞disj, h𝒞union⟩ := exists_circuits_biUnion_eq_of_subset_ground_sum_zero
        hv (by rw [Finset.coe_insert]; exact insert_subset he hUE)
        (by rw [Finset.sum_insert heU]; exact hsnd)
      obtain ⟨D₁, hD₁𝒞, heD₁⟩ := Finset.mem_biUnion.mp (h𝒞union.symm ▸ Finset.mem_insert_self e U)
      have hD₁e_sub : ((↑D₁ : Set α) \ {e}) ⊆ ↑K := fun x ⟨hxD₁, hxne⟩ ↦ hU_sub_K
        ((Finset.mem_insert.mp (h𝒞union ▸ Finset.subset_biUnion_of_mem id hD₁𝒞
          hxD₁)).resolve_left hxne)
      rcases IsCircuit.isOXCircuit_or_isEXCircuit (h𝒞circ D₁ hD₁𝒞)
          (D₁.finite_toSet.inter_of_left X) with hD₁OX | hD₁EX
      · have hKeq := (isCircuit_esSplit_sdiff_e_union_gamma hM he heX ha hγ haγ hD₁OX
          heD₁).eq_of_subset_isCircuit hC' (union_subset hD₁e_sub (singleton_subset_iff.mpr hγK))
        exact (hC'32 (mem_esSplitCircuitsC3₂_iff.mpr ⟨↑D₁, hD₁OX, heD₁, hKeq.symm⟩)).elim
      · have hsum_ne : ∑ D ∈ 𝒞, (((↑D : Set α) ∩ X).ncard : ZMod 2) ≠
            (((↑D₁ : Set α) ∩ X).ncard : ZMod 2) := by
          rw [sum_ncard_biUnion_zmod2 h𝒞disj h𝒞union X, ← sum_indicator_zmod2_eq_ncard,
            Finset.sum_insert heU, Set.indicator_of_mem heX, hfst, add_zero,
            (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp hD₁EX.even_ncard_inter)]
          exact one_ne_zero
        obtain ⟨D₂, hD₂𝒞, hD₂ne, hD₂OX⟩ := exists_ne_isOXCircuit_of_sum_ne h𝒞circ hD₁𝒞 hsum_ne
        have hD₂sub : (↑D₂ : Set α) ⊆ ↑K := fun x hxD₂ ↦ hU_sub_K <|
          (Finset.mem_insert.mp (h𝒞union ▸ Finset.subset_biUnion_of_mem id hD₂𝒞
            hxD₂)).resolve_left fun (h : x = e) ↦
            Finset.disjoint_left.mp (h𝒞disj hD₁𝒞 hD₂𝒞 hD₂ne.symm) heD₁ (h ▸ hxD₂)
        have hsubK : ((↑D₁ : Set α) \ {e}) ∪ ↑D₂ ∪ {γ} ⊆ ↑K :=
          union_subset (union_subset hD₁e_sub hD₂sub) (singleton_subset_iff.mpr hγK)
        have hmem34 : ((↑D₁ : Set α) \ {e}) ∪ ↑D₂ ∪ {γ} ∈ esSplitCircuitsC3₄ M X e γ := by
          refine mem_esSplitCircuitsC3₄_iff.mpr ⟨↑D₁, ↑D₂, hD₁EX, heD₁, hD₂OX,
            Finset.disjoint_coe.mpr (h𝒞disj hD₁𝒞 hD₂𝒞 hD₂ne.symm), rfl,
            fun C₀ hC₀ hs ↦ hγ ((mem_esSplitCircuitsC0_iff.mp hC₀).isCircuit.subset_ground
              ((((mem_esSplitCircuitsC0_iff.mp hC₀).isCircuit_esSplit hM he ha hγ
                haγ).eq_of_subset_isCircuit hC' (hs.trans hsubK)).symm ▸ hγK)),
            fun C₂' hC₂' hs ↦ ?_, fun C₃₂ hC₃₂ hs ↦ ?_⟩
          · have heq := IsCircuit.eq_of_subset_dep hC' (hs.trans hsubK)
              (dep_esSplit_of_mem_C2 hM he ha hγ haγ hC₂')
            obtain ⟨A₁, A₂, hA₁, hA₂, _, rfl, _⟩ := mem_esSplitCircuitsC1_iff.mp hC₂'
            exact hγ ((heq ▸ Finset.mem_coe.mpr hγK).elim (hA₁.isCircuit.subset_ground ·)
              (hA₂.isCircuit.subset_ground ·))
          · obtain ⟨B, hBOX, heB, rfl⟩ := mem_esSplitCircuitsC3₂_iff.mp hC₃₂
            exact hC'32 (((isCircuit_esSplit_sdiff_e_union_gamma hM he heX ha hγ haγ hBOX
              heB).eq_of_subset_isCircuit hC' (hs.trans hsubK)) ▸ hC₃₂)
        exact Or.inr ((IsCircuit.eq_of_subset_dep hC' hsubK
          (dep_esSplit_of_mem_C3₄ hM he heX ha hγ haγ hmem34)).symm ▸ hmem34)

private lemma mem_candidate_of_gamma_notMem [DecidableEq α] {M : Matroid α} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] {v : α → V}
    (hv : M = vectorMatroid (ZMod 2) v M.E) {X : Set α} {e a γ : α} (hM : M.IsBinary)
    (he : e ∈ M.E) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ)
    {K : Finset α} (hC' : (esSplit M X e a γ).IsCircuit (↑K : Set α)) (hKne : K.Nonempty)
    (hγK : γ ∉ K) (hUE : (↑((K.erase a).erase γ) : Set α) ⊆ M.E)
    (hfst : (if a ∈ K then (1 : ZMod 2) else 0) +
      ∑ x ∈ (K.erase a).erase γ, X.indicator (fun _ ↦ (1 : ZMod 2)) x = 0)
    (hsnd : ∑ x ∈ (K.erase a).erase γ, v x = 0) :
    (↑K : Set α) ∈ esSplitCandidateCircuits M X e a γ := by
  set U : Finset α := (K.erase a).erase γ
  have hU_sub_K : (↑U : Set α) ⊆ ↑K :=
    Finset.coe_subset.mpr ((Finset.erase_subset γ _).trans (Finset.erase_subset a K))
  by_cases haK : a ∈ K
  · simp only [haK, ↓reduceIte] at hfst
    have hhasOX : HasOXCircuit M X (↑U : Set α) := by
      rw [hv, vectorMatroid_zmod2_hasOXCircuit_iff_of_subset (hv ▸ hUE)]
      exact ⟨U, Subset.rfl, hsnd,
        (sum_indicator_zmod2_eq_one_iff U X).mp (zmod2_eq_one_of_one_add_eq_zero hfst)⟩
    obtain ⟨D, hDU, hDOX⟩ := hhasOX
    have hKeq := (hDOX.isCircuit_esSplit_union_a hM he ha hγ haγ).eq_of_subset_isCircuit hC'
      (union_subset (hDU.trans hU_sub_K) (singleton_subset_iff.mpr haK))
    exact mem_esSplitCandidateCircuits_iff.mpr (Or.inr (Or.inl
      (mem_esSplitCircuitsC2_iff.mpr ⟨D, hDOX, hKeq.symm⟩)))
  · simp only [haK, ↓reduceIte, zero_add] at hfst
    have hUeqK : U = K := by
      change (K.erase a).erase γ = K
      rw [Finset.erase_eq_of_notMem haK, Finset.erase_eq_of_notMem hγK]
    rcases exists_C0_or_C2_subset_of_even_sum_zero hv hUE (hUeqK ▸ hKne) hsnd
        ((sum_indicator_zmod2_eq_zero_iff U X).mp hfst) with
      ⟨C₀, hC₀, hsub⟩ | ⟨B, hB, hsub⟩
    · exact mem_esSplitCandidateCircuits_iff.mpr (Or.inl
        (((mem_esSplitCircuitsC0_iff.mp hC₀).isCircuit_esSplit hM he ha hγ
          haγ).eq_of_subset_isCircuit hC' (hsub.trans hU_sub_K) ▸ hC₀))
    · have hKeq := IsCircuit.eq_of_subset_dep hC' (hsub.trans hU_sub_K)
        (dep_esSplit_of_mem_C2 hM he ha hγ haγ hB)
      exact mem_esSplitCandidateCircuits_iff.mpr (Or.inr (Or.inr (Or.inl
        ⟨hKeq.symm ▸ hB, fun D' hD' hD'sub ↦ (IsCircuit.eq_of_subset_dep hC' hD'sub
          (dep_esSplit_of_mem_C2 hM he ha hγ haγ hD')).le⟩)))

/-- Downward classification: every circuit of `esSplit M X e a γ` belongs either to the classical
seven-family candidate collection `esSplitCandidateCircuits M X e a γ` or to the eighth family
`esSplitCircuitsC3₄ M X e γ`. -/
theorem IsCircuit.mem_esSplitCandidateCircuits_or_esSplitCircuitsC3₄ {M : Matroid α}
    {X C' : Set α} {e a γ : α} (hC' : (esSplit M X e a γ).IsCircuit C') (hM : M.IsBinary)
    (he : e ∈ M.E) (heX : e ∈ X) (ha : a ∉ M.E) (hγ : γ ∉ M.E) (haγ : a ≠ γ) :
    C' ∈ esSplitCandidateCircuits M X e a γ ∨ C' ∈ esSplitCircuitsC3₄ M X e γ := by
  classical
  obtain ⟨v, hv⟩ := IsBinary.exists_vectorMatroid_zmod2 hM
  have hK_rep : (esSplit M X e a γ) =
      vectorMatroid (ZMod 2) (esSplitVec v X e a γ) (M.E ∪ {a, γ}) := by
    rw [esSplit_eq_esSplitVectorMatroid hv he haγ, esSplitVectorMatroid_def]
  have hK_ground_eq : (esSplit M X e a γ).E = M.E ∪ {a, γ} := esSplit_ground M X e a γ
  obtain ⟨K, rfl, hK_ground, hKne, hK_sum, _⟩ :=
    isCircuit_toFinset (hK_ground_eq ▸ hK_rep) hC'
  rw [hK_ground_eq] at hK_ground
  obtain ⟨hUE, hfst, hsnd⟩ := sum_esSplitVec_split v heX ha hγ haγ hK_ground
  rw [congrArg Prod.fst hK_sum, Prod.fst_zero] at hfst
  rw [congrArg Prod.snd hK_sum, Prod.snd_zero] at hsnd
  by_cases hγK : γ ∈ K
  · simp only [hγK, ↓reduceIte] at hsnd
    by_cases haK : a ∈ K
    · simp only [haK, ↓reduceIte] at hfst
      exact Or.inl (mem_candidate_of_gamma_mem_a_mem hv hM he ha hγ haγ hC' haK hγK hUE
        hfst.symm hsnd.symm)
    · simp only [haK, ↓reduceIte, zero_add] at hfst
      exact mem_candidate_or_C3₄_of_gamma_mem_a_notMem hv hM he heX ha hγ haγ hC' hγK hUE
        hfst.symm hsnd.symm
  · simp only [hγK, ↓reduceIte, zero_add] at hsnd
    exact Or.inl (mem_candidate_of_gamma_notMem hv hM he ha hγ haγ hC' hKne hγK hUE
      hfst.symm hsnd.symm)

/-- Exact characterization of all circuits of `esSplit M X e a γ`: a set `D` is a circuit of
`esSplit M X e a γ` if and only if `D` is an inclusion-minimal member of the full candidate
collection `esSplitAllCandidateCircuits M X e a γ`. -/
theorem isCircuit_esSplit_iff_minimal_esSplitAllCandidateCircuits {M : Matroid α} {X D : Set α}
    {e a γ : α} (hM : M.IsBinary) (he : e ∈ M.E) (heX : e ∈ X) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) :
    (esSplit M X e a γ).IsCircuit D ↔ Minimal (· ∈ esSplitAllCandidateCircuits M X e a γ) D := by
  have hall_dep : ∀ B ∈ esSplitAllCandidateCircuits M X e a γ, (esSplit M X e a γ).Dep B := by
    intro B hB; rw [mem_esSplitAllCandidateCircuits_iff] at hB
    rcases hB with h0 | h1 | h2 | h3 | h34 | rfl
    · exact ((mem_esSplitCircuitsC0_iff.mp h0).isCircuit_esSplit hM he ha hγ haγ).dep
    · obtain ⟨C, hC, rfl⟩ := mem_esSplitCircuitsC2_iff.mp h1
      exact (hC.isCircuit_esSplit_union_a hM he ha hγ haγ).dep
    · exact dep_esSplit_of_mem_C2 hM he ha hγ haγ h2
    · rcases mem_esSplitCircuitsC3_iff.mp h3 with h31 | h32 | h33
      · exact dep_esSplit_of_mem_C3₁ hM he heX ha hγ haγ h31
      · obtain ⟨C, hC, heC, rfl⟩ := mem_esSplitCircuitsC3₂_iff.mp h32
        exact (isCircuit_esSplit_sdiff_e_union_gamma hM he heX ha hγ haγ hC heC).dep
      · obtain ⟨C, hC, heC, hodd, rfl⟩ := mem_esSplitCircuitsC3₃_iff.mp h33
        exact (isCircuit_esSplit_sdiff_e_union_a_gamma hM he heX ha hγ haγ hC heC hodd).dep
    · exact dep_esSplit_of_mem_C3₄ hM he heX ha hγ haγ h34
    · exact dep_esSplit_esSplitDelta hM he ha hγ haγ
  have hcirc_mem : ∀ K, (esSplit M X e a γ).IsCircuit K →
      K ∈ esSplitAllCandidateCircuits M X e a γ := fun K hK ↦ by
    rcases IsCircuit.mem_esSplitCandidateCircuits_or_esSplitCircuitsC3₄ hK hM he heX ha hγ
        haγ with h | h
    · rw [mem_esSplitCandidateCircuits_iff] at h; rw [mem_esSplitAllCandidateCircuits_iff]
      rcases h with h0 | h1 | h2 | h3 | hΔ
      exacts [Or.inl h0, Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inl h2.prop)),
        Or.inr (Or.inr (Or.inr (Or.inl h3))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hΔ))))]
    · simp only [mem_esSplitAllCandidateCircuits_iff, h, or_true, true_or]
  refine ⟨fun hD ↦ ⟨hcirc_mem D hD, fun B hB hBD ↦
    (IsCircuit.eq_of_subset_dep hD hBD (hall_dep B hB)).le⟩, fun hD ↦ ?_⟩
  obtain ⟨K, hKD, hKc⟩ := (hall_dep D hD.prop).exists_isCircuit_subset
  exact (Subset.antisymm hKD (hD.le_of_le (hcirc_mem K hKc) hKD)) ▸ hKc

/-- Exact necessary-and-sufficient characterization of when the circuit collection of
`esSplit M X e a γ` equals the classical seven-family candidate collection
`esSplitCandidateCircuits M X e a γ`: this holds if and only if `e` is not a loop of `M`, every
$OX$-circuit `C` not containing `e` is the unique circuit of `M` inside `C ∪ {e}`, and no
eighth-family circuit in `esSplitCircuitsC3₄ M X e γ` occurs. -/
theorem setOf_isCircuit_esSplit_eq_esSplitCandidateCircuits_iff {M : Matroid α} {X : Set α}
    {e a γ : α} (hM : M.IsBinary) (he : e ∈ M.E) (heX : e ∈ X) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) :
    {D | (esSplit M X e a γ).IsCircuit D} = esSplitCandidateCircuits M X e a γ ↔
      ¬ M.IsLoop e ∧
        (∀ C, IsOXCircuit M X C → e ∉ C → ∀ C', M.IsCircuit C' → C' ⊆ C ∪ {e} → C' = C) ∧
        (∀ D ∈ esSplitCircuitsC3₄ M X e γ, ¬ (esSplit M X e a γ).IsCircuit D) := by
  constructor
  · intro heq
    refine ⟨?_, ?_, ?_⟩
    · have hΔ : (esSplit M X e a γ).IsCircuit (esSplitDelta e a γ) := by
        change esSplitDelta e a γ ∈ {D | (esSplit M X e a γ).IsCircuit D}
        rw [heq, mem_esSplitCandidateCircuits_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      exact (isCircuit_esSplit_esSplitDelta_iff hM he ha hγ haγ).mp hΔ
    · intro C hC heC
      have h31 : (esSplit M X e a γ).IsCircuit (C ∪ {e, γ}) := by
        change C ∪ {e, γ} ∈ {D | (esSplit M X e a γ).IsCircuit D}
        rw [heq, mem_esSplitCandidateCircuits_iff, mem_esSplitCircuitsC3_iff,
          mem_esSplitCircuitsC3₁_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨C, hC, heC, rfl⟩))))
      exact (isCircuit_esSplit_union_e_gamma_iff hM he heX ha hγ haγ hC heC).mp h31
    · intro D hD34 hDcirc
      have hDmem : D ∈ esSplitCandidateCircuits M X e a γ := heq ▸ hDcirc
      obtain ⟨C₁, C₂, hC₁, heC₁, hC₂, hdisj, rfl, _, _, hno32⟩ :=
        mem_esSplitCircuitsC3₄_iff.mp hD34
      have hγin : γ ∈ (C₁ \ {e}) ∪ C₂ ∪ {γ} := Or.inr rfl
      have ha_not : a ∉ (C₁ \ {e}) ∪ C₂ ∪ {γ} := by
        rintro ((⟨ha1, _⟩ | ha2) | haγ')
        · exact ha (hC₁.isCircuit.subset_ground ha1)
        · exact ha (hC₂.isCircuit.subset_ground ha2)
        · exact haγ haγ'
      have he_not : e ∉ (C₁ \ {e}) ∪ C₂ ∪ {γ} := by
        rintro ((⟨_, hene⟩ | he2) | heγ')
        · exact hene rfl
        · exact Set.disjoint_left.mp hdisj heC₁ he2
        · exact hγ (heγ' ▸ he)
      rw [mem_esSplitCandidateCircuits_iff] at hDmem
      rcases hDmem with h0 | h2 | h1 | h3 | hΔ
      · exact hγ ((mem_esSplitCircuitsC0_iff.mp h0).isCircuit.subset_ground hγin)
      · obtain ⟨_, _, hDeq⟩ := mem_esSplitCircuitsC2_iff.mp h2
        exact ha_not (hDeq ▸ Or.inr rfl)
      · obtain ⟨A₁, A₂, hA₁, hA₂, _, hDeq, _⟩ := mem_esSplitCircuitsC1_iff.mp h1.prop
        exact hγ ((hDeq ▸ hγin).elim (hA₁.isCircuit.subset_ground ·)
          (hA₂.isCircuit.subset_ground ·))
      · rcases mem_esSplitCircuitsC3_iff.mp h3 with h31 | h32 | h33
        · obtain ⟨_, _, _, hDeq⟩ := mem_esSplitCircuitsC3₁_iff.mp h31
          exact he_not (hDeq ▸ Or.inr (Or.inl rfl))
        · exact hno32 _ h32 Subset.rfl
        · obtain ⟨_, _, _, _, hDeq⟩ := mem_esSplitCircuitsC3₃_iff.mp h33
          exact ha_not (hDeq ▸ Or.inr (Or.inl rfl))
      · exact ha_not (hΔ ▸ Or.inr (Or.inl rfl))
  · rintro ⟨hloop, hC3₁, hnoC3₄⟩
    ext D; simp only [Set.mem_ofPred_eq, mem_esSplitCandidateCircuits_iff]
    refine ⟨fun hD ↦ (IsCircuit.mem_esSplitCandidateCircuits_or_esSplitCircuitsC3₄ hD hM he
      heX ha hγ haγ).elim mem_esSplitCandidateCircuits_iff.mp
      fun h34 ↦ (hnoC3₄ D h34 hD).elim, ?_⟩
    rintro (h0 | h1 | h2 | h3 | rfl)
    · exact (mem_esSplitCircuitsC0_iff.mp h0).isCircuit_esSplit hM he ha hγ haγ
    · obtain ⟨C, hC, rfl⟩ := mem_esSplitCircuitsC2_iff.mp h1
      exact hC.isCircuit_esSplit_union_a hM he ha hγ haγ
    · exact isCircuit_esSplit_union_of_isOXCircuit hM he ha hγ haγ h2
    · rcases mem_esSplitCircuitsC3_iff.mp h3 with h31 | h32 | h33
      · obtain ⟨C, hC, heC, rfl⟩ := mem_esSplitCircuitsC3₁_iff.mp h31
        exact (isCircuit_esSplit_union_e_gamma_iff hM he heX ha hγ haγ hC heC).mpr (hC3₁ C hC heC)
      · obtain ⟨C, hC, heC, rfl⟩ := mem_esSplitCircuitsC3₂_iff.mp h32
        exact isCircuit_esSplit_sdiff_e_union_gamma hM he heX ha hγ haγ hC heC
      · obtain ⟨C, hC, heC, hodd, rfl⟩ := mem_esSplitCircuitsC3₃_iff.mp h33
        exact isCircuit_esSplit_sdiff_e_union_a_gamma hM he heX ha hγ haγ hC heC hodd
    · exact (isCircuit_esSplit_esSplitDelta_iff hM he ha hγ haγ).mpr hloop

/-- Sufficient form of `setOf_isCircuit_esSplit_eq_esSplitCandidateCircuits_iff`. -/
theorem setOf_isCircuit_esSplit_eq_esSplitCandidateCircuits {M : Matroid α} {X : Set α}
    {e a γ : α} (hM : M.IsBinary) (he : e ∈ M.E) (heX : e ∈ X) (ha : a ∉ M.E)
    (hγ : γ ∉ M.E) (haγ : a ≠ γ) (hloop : ¬ M.IsLoop e)
    (hC3₁ : ∀ C, IsOXCircuit M X C → e ∉ C → ∀ C', M.IsCircuit C' → C' ⊆ C ∪ {e} → C' = C)
    (hnoC3₄ : ∀ D ∈ esSplitCircuitsC3₄ M X e γ, ¬ (esSplit M X e a γ).IsCircuit D) :
    {D | (esSplit M X e a γ).IsCircuit D} = esSplitCandidateCircuits M X e a γ :=
  (setOf_isCircuit_esSplit_eq_esSplitCandidateCircuits_iff hM he heX ha hγ haγ).mpr
    ⟨hloop, hC3₁, hnoC3₄⟩

end Circuits

/-! ### 4. Sharpness Counterexamples to Unrepaired Seven-Family Classification -/

section Counterexamples

private lemma two_elem_circuit_on_fin {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v : Fin n → V} {E : Set (Fin n)} {x y : Fin n} (hxy : x ≠ y) (hxE : x ∈ E) (hyE : y ∈ E)
    (hvx : v x ≠ 0) (hvy : v y ≠ 0) (hsum : v x + v y = 0) :
    (vectorMatroid (ZMod 2) v E).IsCircuit {x, y} := by
  have hcoe : (↑({x, y} : Finset (Fin n)) : Set (Fin n)) = {x, y} := by simp
  rw [← hcoe, vectorMatroid_zmod2_isCircuit_coe_iff]
  refine ⟨by rw [hcoe]; exact insert_subset hxE (singleton_subset_iff.mpr hyE),
    ⟨x, by simp⟩, by rw [Finset.sum_pair hxy]; exact hsum, fun T hTS hTne hTsum ↦ ?_⟩
  have hlt : T.card < 2 := by have := Finset.card_lt_card hTS; rwa [Finset.card_pair hxy] at this
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (le_antisymm (Nat.lt_succ_iff.mp hlt) hTne.card_pos)
  have hz := hTS.subset (Finset.mem_singleton_self z)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [Finset.sum_singleton] at hTsum
  exact hz.elim (fun h ↦ hvx (h ▸ hTsum)) fun h ↦ hvy (h ▸ hTsum)

private lemma loopless_vectorMatroid_of_ne_zero {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {v : Fin n → V} {E : Set (Fin n)} (h : ∀ x ∈ E, v x ≠ 0) :
    (vectorMatroid (ZMod 2) v E).Loopless :=
  loopless_iff_forall_not_isLoop.mpr fun x hxE hloop ↦
    h x hxE ((isLoop_vectorMatroid_zmod2_iff (v := v) rfl hxE).mp hloop)

/-- **Sharpness Counterexample 1 (loop element `e`)**: on `Fin 3`, taking `E = {0}`, `v 0 = 0`,
`X = {0}`, `e = 0`, `a = 1`, `γ = 2` yields a binary matroid where `e` is a loop, so
`esSplitDelta e a γ = {0, 1, 2}` belongs to `esSplitCandidateCircuits M X e a γ` yet is not a
circuit of `esSplit M X e a γ`. -/
theorem counterexample_esSplitDelta_of_isLoop :
    ∃ (M : Matroid (Fin 3)) (X : Set (Fin 3)) (e a γ : Fin 3),
      M.IsBinary ∧ X ⊆ M.E ∧ e ∈ X ∧ a ∉ M.E ∧ γ ∉ M.E ∧ a ≠ γ ∧
      esSplitDelta e a γ ∈ esSplitCandidateCircuits M X e a γ ∧
      ¬ (esSplit M X e a γ).IsCircuit (esSplitDelta e a γ) := by
  let M : Matroid (Fin 3) := vectorMatroid (ZMod 2) (fun _ ↦ (0 : ZMod 2)) {0}
  have hM : M.IsBinary := isBinary_iff.mpr (IsRepresentableOver.of_vectorMatroid rfl)
  have h1E : (1 : Fin 3) ∉ M.E := by change (1 : Fin 3) ∉ ({0} : Set (Fin 3)); decide
  have h2E : (2 : Fin 3) ∉ M.E := by change (2 : Fin 3) ∉ ({0} : Set (Fin 3)); decide
  refine ⟨M, {0}, 0, 1, 2, hM, Subset.rfl, rfl, h1E, h2E, by decide,
    by simp only [mem_esSplitCandidateCircuits_iff, or_true], ?_⟩
  rw [isCircuit_esSplit_esSplitDelta_iff hM rfl h1E h2E (by decide), not_not]
  exact (isLoop_vectorMatroid_zmod2_iff (v := fun _ ↦ (0 : ZMod 2)) rfl rfl).mpr rfl

/-- **Sharpness Counterexample 2 (non-minimal member of $\mathcal{C}_{3,1}$)**: on `Fin 5`, taking
`E = {0, 1, 2}` with `v 0 = v 1 = v 2 = 1 : ZMod 2` ($M \cong U_{1,3}$), `X = {0, 2}`, `e = 2`,
`a = 3`, `γ = 4` yields a loopless binary matroid where `C = {0, 1}` is an $OX$-circuit avoiding
`e`, so `C ∪ {e, γ} ∈ esSplitCircuitsC3₁ M X e γ ⊆ esSplitCandidateCircuits M X e a γ`, yet
`C ∪ {e, γ}` is not a circuit of `esSplit M X e a γ`. -/
theorem counterexample_esSplitCircuitsC3₁_nonminimal :
    ∃ (M : Matroid (Fin 5)) (X D : Set (Fin 5)) (e a γ : Fin 5),
      M.IsBinary ∧ M.Loopless ∧ X ⊆ M.E ∧ e ∈ X ∧ a ∉ M.E ∧ γ ∉ M.E ∧ a ≠ γ ∧
      D ∈ esSplitCircuitsC3₁ M X e γ ∧ D ∈ esSplitCandidateCircuits M X e a γ ∧
      ¬ (esSplit M X e a γ).IsCircuit D := by
  let E : Set (Fin 5) := {0, 1, 2}
  let M : Matroid (Fin 5) := vectorMatroid (ZMod 2) (fun _ ↦ (1 : ZMod 2)) E
  have hM : M.IsBinary := isBinary_iff.mpr (IsRepresentableOver.of_vectorMatroid rfl)
  have h2E : (2 : Fin 5) ∈ M.E := by change (2 : Fin 5) ∈ E; decide
  have h3E : (3 : Fin 5) ∉ M.E := by change (3 : Fin 5) ∉ E; decide
  have h4E : (4 : Fin 5) ∉ M.E := by change (4 : Fin 5) ∉ E; decide
  have hOX01 : IsOXCircuit M {0, 2} {0, 1} :=
    ⟨two_elem_circuit_on_fin (by decide) (by decide) (by decide) one_ne_zero one_ne_zero
      (by decide), by
      have h : ({0, 1} ∩ {0, 2} : Set (Fin 5)) = {0} := by ext x; fin_cases x <;> decide
      rw [h]; simp⟩
  have hD31 : ({0, 1} ∪ {2, 4} : Set (Fin 5)) ∈ esSplitCircuitsC3₁ M {0, 2} 2 4 :=
    mem_esSplitCircuitsC3₁_iff.mpr ⟨{0, 1}, hOX01, by decide, rfl⟩
  refine ⟨M, {0, 2}, {0, 1} ∪ {2, 4}, 2, 3, 4, hM,
    loopless_vectorMatroid_of_ne_zero (fun _ _ ↦ one_ne_zero),
    fun x hx ↦ by change x ∈ E; rcases hx with rfl | rfl <;> decide,
    by decide, h3E, h4E, by decide, hD31,
    by simp only [mem_esSplitCandidateCircuits_iff, mem_esSplitCircuitsC3_iff, hD31, or_true,
      true_or], ?_⟩
  rw [isCircuit_esSplit_union_e_gamma_iff hM h2E (by decide) h3E h4E (by decide) hOX01 (by decide)]
  intro hall
  have heq : ({0, 2} : Set (Fin 5)) = {0, 1} := hall {0, 2}
    (two_elem_circuit_on_fin (by decide) (by decide) (by decide) one_ne_zero one_ne_zero
      (by decide)) (fun x hx ↦ by rcases hx with rfl | rfl <;> decide)
  have h2_in : (2 : Fin 5) ∈ ({0, 1} : Set (Fin 5)) := heq ▸ Or.inr rfl
  revert h2_in; decide

/-- **Sharpness Counterexample 3 (eighth family $\mathcal{C}_{3,4}$)**: on `Fin 6`, taking
`E = {0, 1, 2, 3}` with `v 0 = v 1 = (1, 0)` and `v 2 = v 3 = (0, 1)` in `ZMod 2 × ZMod 2`
($M \cong U_{1,2} \oplus U_{1,2}$), `X = {0, 1, 2}`, `e = 0`, `a = 4`, `γ = 5` yields a loopless
binary matroid where `D = {1, 2, 3, 5} = ({0, 1} \ {0}) ∪ {2, 3} ∪ {5}` is a genuine circuit of
`esSplit M X e a γ` belonging to `esSplitCircuitsC3₄ M X e γ` and outside
`esSplitCandidateCircuits M X e a γ`. -/
theorem counterexample_esSplitCircuitsC3₄_not_mem_candidateCircuits :
    ∃ (M : Matroid (Fin 6)) (X D : Set (Fin 6)) (e a γ : Fin 6),
      M.IsBinary ∧ M.Loopless ∧ X ⊆ M.E ∧ e ∈ X ∧ a ∉ M.E ∧ γ ∉ M.E ∧ a ≠ γ ∧
      (esSplit M X e a γ).IsCircuit D ∧ D ∈ esSplitCircuitsC3₄ M X e γ ∧
      D ∉ esSplitCandidateCircuits M X e a γ := by
  let v : Fin 6 → ZMod 2 × ZMod 2
    | 0 => (1, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (0, 1) | _ => (0, 0)
  let E : Set (Fin 6) := {0, 1, 2, 3}; let M : Matroid (Fin 6) := vectorMatroid (ZMod 2) v E
  have hM : M.IsBinary := isBinary_iff.mpr (IsRepresentableOver.of_vectorMatroid rfl)
  have h0E : (0 : Fin 6) ∈ M.E := by change (0 : Fin 6) ∈ E; decide
  have h4E : (4 : Fin 6) ∉ M.E := by change (4 : Fin 6) ∉ E; decide
  have h5E : (5 : Fin 6) ∉ M.E := by change (5 : Fin 6) ∉ E; decide
  have hC01 : M.IsCircuit {0, 1} :=
    two_elem_circuit_on_fin (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let X : Set (Fin 6) := {0, 1, 2}; let D : Set (Fin 6) := {1, 2, 3, 5}
  have hD_circ : (esSplit M X 0 4 5).IsCircuit D := by
    let K : Finset (Fin 6) := {1, 2, 3, 5}
    have hK_coe : (↑K : Set (Fin 6)) = D := by simp [K, D]
    rw [← hK_coe, esSplit_eq_esSplitVectorMatroid (v := v) rfl h0E (by decide),
      esSplitVectorMatroid_def, vectorMatroid_zmod2_isCircuit_coe_iff]
    let w : Fin 6 → ZMod 2 × (ZMod 2 × ZMod 2)
      | 1 => (1, (1, 0)) | 2 => (1, (0, 1)) | 3 => (0, (0, 1)) | _ => (0, (1, 0))
    have hw : ∀ x ∈ K, esSplitVec v X 0 4 5 x = w x := fun x hx ↦ by
      fin_cases x <;> simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
      all_goals first
        | exact absurd hx (by decide)
        | exact esSplitVec_of_ne_of_mem v (by decide) (by decide) (by decide)
        | exact esSplitVec_of_ne_of_notMem v (by decide) (by decide) (by decide)
        | exact esSplitVec_gamma_of_mem v (by decide) (by decide)
    refine ⟨by intro x hx; rw [hK_coe] at hx; change x ∈ E ∪ {4, 5}
               rcases hx with rfl | rfl | rfl | rfl <;> decide,
      ⟨1, by decide⟩, by rw [Finset.sum_congr rfl hw]; decide, fun T hTK hTne hTsum ↦ ?_⟩
    rw [Finset.sum_congr rfl fun x hx ↦ hw x (hTK.subset hx)] at hTsum
    have hall : ∀ S : Finset (Fin 6), S ⊂ K → S.Nonempty → ∑ x ∈ S, w x ≠ 0 := by decide
    exact hall T hTK hTne hTsum
  have hD_not_cand : D ∉ esSplitCandidateCircuits M X 0 4 5 := by
    rw [mem_esSplitCandidateCircuits_iff]; rintro (h0 | h1 | h2 | h3 | hΔ)
    · exact h5E ((mem_esSplitCircuitsC0_iff.mp h0).isCircuit.subset_ground
        (by decide : (5 : Fin 6) ∈ D))
    · obtain ⟨_, _, hDeq⟩ := mem_esSplitCircuitsC2_iff.mp h1
      have h4D : (4 : Fin 6) ∈ D := hDeq ▸ Or.inr rfl; revert h4D; decide
    · obtain ⟨C₁, C₂, hC₁, hC₂, _, hDeq, _⟩ := mem_esSplitCircuitsC1_iff.mp h2.prop
      exact h5E ((hDeq ▸ (by decide : (5 : Fin 6) ∈ D)).elim
        (hC₁.isCircuit.subset_ground ·) (hC₂.isCircuit.subset_ground ·))
    · rcases mem_esSplitCircuitsC3_iff.mp h3 with h31 | h32 | h33
      · obtain ⟨_, _, _, hDeq⟩ := mem_esSplitCircuitsC3₁_iff.mp h31
        have h0D : (0 : Fin 6) ∈ D := hDeq ▸ Or.inr (Or.inl rfl); revert h0D; decide
      · obtain ⟨C, hCOX, h0C, hDeq⟩ := mem_esSplitCircuitsC3₂_iff.mp h32
        have h1C : (1 : Fin 6) ∈ C :=
          ((hDeq ▸ (by decide : (1 : Fin 6) ∈ D)).resolve_right (by decide)).1
        have h2C : (2 : Fin 6) ∈ C :=
          ((hDeq ▸ (by decide : (2 : Fin 6) ∈ D)).resolve_right (by decide)).1
        have heq : ({0, 1} : Set (Fin 6)) = C := hC01.eq_of_subset_isCircuit hCOX.isCircuit
          (insert_subset h0C (singleton_subset_iff.mpr h1C))
        have h2_01 : (2 : Fin 6) ∈ ({0, 1} : Set (Fin 6)) := heq ▸ h2C; revert h2_01; decide
      · obtain ⟨_, _, _, _, hDeq⟩ := mem_esSplitCircuitsC3₃_iff.mp h33
        have h4D : (4 : Fin 6) ∈ D := hDeq ▸ Or.inr (Or.inl rfl); revert h4D; decide
    · have h4D : (4 : Fin 6) ∈ D := hΔ ▸ Or.inr (Or.inl rfl); revert h4D; decide
  exact ⟨M, X, D, 0, 4, 5, hM,
    loopless_vectorMatroid_of_ne_zero fun x hx ↦ by
      rcases hx with rfl | rfl | rfl | rfl <;> decide,
    fun x hx ↦ by change x ∈ E; rcases hx with rfl | rfl | rfl <;> decide,
    by decide, h4E, h5E, by decide, hD_circ,
    (IsCircuit.mem_esSplitCandidateCircuits_or_esSplitCircuitsC3₄ hD_circ hM h0E (by decide)
      h4E h5E (by decide)).resolve_left hD_not_cand, hD_not_cand⟩

end Counterexamples

end PaperLib.Matroid
