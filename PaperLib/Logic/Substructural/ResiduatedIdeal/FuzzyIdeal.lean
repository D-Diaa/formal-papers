/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ManyValued.CompositionalInference
public import PaperLib.Logic.Substructural.ResiduatedIdeal.Basic

/-!
# Fuzzy Ideals in Bounded Commutative Residuated Lattices

This module develops fuzzy ideals (`PaperLib.IsFuzzyIdeal`, `PaperLib.FuzzyIdeal`) taking values
in the real unit interval `unitInterval = [0, 1]` over an arbitrary bounded integral commutative
residuated lattice `L`. We prove the equivalence of the `⨄`-axiomatization, the `⊞`-axiomatization,
residuation and order-cut characterizations (`PaperLib.isFuzzyIdeal_tfae`), and the multiplicative
detachment formulations (`PaperLib.isFuzzyIdeal_iff_fi3_fi4'`, `PaperLib.isFuzzyIdeal_iff_fi3_fi4`),
establish stability under `⊥`, `⊤`, `sInf`, and `iInf`, connect crisp residuated ideals via
`PaperLib.twoValuedFuzzy` and `crispFuzzySet`, construct the constructive closure formula
`PaperLib.FuzzyIdeal.closure_apply_eq_sSup`, prove that `PaperLib.FuzzyIdeal L` forms a complete
Heyting algebra (`Order.Frame`), and furnish separation witnesses on `Bool × Bool` and the
Łukasiewicz `t`-algebra `TAlgebra TNorm.lukasiewicz`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.IsFuzzyIdeal`, `PaperLib.isFuzzyIdeal_iff_boxplus`, `PaperLib.isFuzzyIdeal_tfae`,
  `PaperLib.isFuzzyIdeal_iff_fi3_fi4'`, `PaperLib.isFuzzyIdeal_iff_fi3_fi4`: fuzzy ideals and their
  equivalent algebraic axiomatizations.
- `PaperLib.twoValuedFuzzy`, `PaperLib.isFuzzyIdeal_twoValuedFuzzy_iff`,
  `PaperLib.isFuzzyIdeal_crispFuzzySet_iff`: two-valued and crisp indicator bridges to
  `PaperLib.IsResiduatedIdeal`.
- `PaperLib.FuzzyIdeal`, `PaperLib.FuzzyIdeal.closure`, `PaperLib.FuzzyIdeal.gi`,
  `PaperLib.FuzzyIdeal.closure_apply_eq_sSup`: bundled fuzzy ideals and their constructive
  `boxplusFin`-closure formula.
- `PaperLib.FuzzyIdeal.instCompleteLattice`, `PaperLib.FuzzyIdeal.instFrame`,
  `PaperLib.FuzzyIdeal.himp_toLFuzzySet`, `PaperLib.FuzzyIdeal.le_himp_iff`: complete lattice and
  Heyting frame structure on `PaperLib.FuzzyIdeal L`.
- `PaperLib.FuzzyIdeal.exists_proper_nontrivial_fuzzyIdeal_boolProd`,
  `PaperLib.FuzzyIdeal.exists_proper_nontrivial_fuzzyIdeal_lukasiewicz`,
  `PaperLib.FuzzyIdeal.exists_fuzzyIdeal_not_isFuzzyIdeal_sup`: nontrivial fuzzy ideal witnesses and
  non-closure under pointwise suprema.

## References

* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics **151**, Elsevier
  (2007), `doi:10.1016/s0049-237x(07)x8002-9`.
* J. A. Goguen, *L-fuzzy sets*, Journal of Mathematical Analysis and Applications **18** (1967),
  145–174, `doi:10.1016/0022-247x(67)90189-8`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press (2002), `ISBN 0-521-78451-4`, `doi:10.1017/cbo9780511809088`.
* P. C. Kengne, B. B. K. Njionou, D. Akume, and C. Lélé, *L-fuzzy ideals of residuated lattices*,
  Discussiones Mathematicae - General Algebra and Applications **39** (2019), 181–201,
  `doi:10.7151/dmgaa.1313`.
-/

public section

namespace PaperLib

open BoundedCommResiduatedLattice

/-! ### Fuzzy Ideal Predicate and Equivalent Characterizations -/

section IsFuzzyIdeal

variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- A `[0, 1]`-valued fuzzy set `μ : FuzzySet.LFuzzySet unitInterval L` is a *fuzzy ideal* of `L`
if it is antitone (`x ≤ y → μ y ≤ μ x`) and satisfies `min (μ x) (μ y) ≤ μ (x ⨄ y)`. -/
@[expose] def IsFuzzyIdeal (μ : FuzzySet.LFuzzySet unitInterval L) : Prop :=
  (∀ ⦃x y : L⦄, x ≤ y → μ y ≤ μ x) ∧ ∀ x y : L, min (μ x) (μ y) ≤ μ (x ⨄ y)

/-- Definitional unfolding of `IsFuzzyIdeal`. -/
theorem isFuzzyIdeal_def (μ : FuzzySet.LFuzzySet unitInterval L) :
    IsFuzzyIdeal μ =
      ((∀ ⦃x y : L⦄, x ≤ y → μ y ≤ μ x) ∧ ∀ x y : L, min (μ x) (μ y) ≤ μ (x ⨄ y)) := rfl

/-- Characterization of `IsFuzzyIdeal μ`. -/
@[grind =] theorem isFuzzyIdeal_iff {μ : FuzzySet.LFuzzySet unitInterval L} :
    IsFuzzyIdeal μ ↔
      (∀ ⦃x y : L⦄, x ≤ y → μ y ≤ μ x) ∧ ∀ x y : L, min (μ x) (μ y) ≤ μ (x ⨄ y) := Iff.rfl

/-- Every fuzzy ideal is antitone with respect to `≤`. -/
theorem IsFuzzyIdeal.antitone {μ : FuzzySet.LFuzzySet unitInterval L} (hμ : IsFuzzyIdeal μ)
    {x y : L} (hxy : x ≤ y) : μ y ≤ μ x :=
  hμ.1 hxy

/-- Every fuzzy ideal satisfies `min (μ x) (μ y) ≤ μ (x ⨄ y)`. -/
theorem IsFuzzyIdeal.le_uplus {μ : FuzzySet.LFuzzySet unitInterval L} (hμ : IsFuzzyIdeal μ)
    (x y : L) : min (μ x) (μ y) ≤ μ (x ⨄ y) :=
  hμ.2 x y

/-- Every fuzzy ideal attains its maximum value at `⊥`: `μ x ≤ μ ⊥`. -/
theorem IsFuzzyIdeal.le_bot {μ : FuzzySet.LFuzzySet unitInterval L} (hμ : IsFuzzyIdeal μ)
    (x : L) : μ x ≤ μ ⊥ :=
  hμ.antitone bot_le

/-- Every fuzzy ideal is invariant under double residual negation: `μ (rneg (rneg x)) = μ x`. -/
theorem IsFuzzyIdeal.rneg_rneg {μ : FuzzySet.LFuzzySet unitInterval L} (hμ : IsFuzzyIdeal μ)
    (x : L) : μ (rneg (rneg x)) = μ x := by
  refine le_antisymm (hμ.antitone (le_rneg_rneg x)) ?_
  calc
    μ x = min (μ x) (μ ⊥) := (min_eq_left (hμ.le_bot x)).symm
    _ ≤ μ (x ⨄ ⊥) := hμ.le_uplus x ⊥
    _ = μ (rneg (rneg x)) := by rw [uplus_bot]

/-- On any fuzzy ideal, `μ (x ⨄ y) = min (μ x) (μ y)`. -/
theorem IsFuzzyIdeal.uplus_eq_min {μ : FuzzySet.LFuzzySet unitInterval L} (hμ : IsFuzzyIdeal μ)
    (x y : L) : μ (x ⨄ y) = min (μ x) (μ y) :=
  le_antisymm (le_min (hμ.antitone (le_uplus_left x y)) (hμ.antitone (le_uplus_right x y)))
    (hμ.le_uplus x y)

/-- On any fuzzy ideal, `μ (x ⊞ y) = μ (x ⨄ y)`. -/
theorem IsFuzzyIdeal.boxplus_eq_uplus {μ : FuzzySet.LFuzzySet unitInterval L} (hμ : IsFuzzyIdeal μ)
    (x y : L) : μ (x ⊞ y) = μ (x ⨄ y) := by
  have h1 : x ⊞ y = x ⨄ rneg (rneg y) := rfl
  rw [h1, hμ.uplus_eq_min, hμ.rneg_rneg, hμ.uplus_eq_min]

/-- On any fuzzy ideal, `μ (x ⊞ y) = min (μ x) (μ y)`. -/
theorem IsFuzzyIdeal.boxplus_eq_min {μ : FuzzySet.LFuzzySet unitInterval L} (hμ : IsFuzzyIdeal μ)
    (x y : L) : μ (x ⊞ y) = min (μ x) (μ y) :=
  (hμ.boxplus_eq_uplus x y).trans (hμ.uplus_eq_min x y)

/-- On any fuzzy ideal, `μ (boxplusFin xs)` equals the finite minimum of `μ (xs i)`. -/
theorem IsFuzzyIdeal.boxplusFin_eq_inf' {μ : FuzzySet.LFuzzySet unitInterval L}
    (hμ : IsFuzzyIdeal μ) :
    ∀ {n : ℕ} (xs : Fin (n + 1) → L),
      μ (boxplusFin xs) = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ (xs i))
  | 0, xs => by
    rw [boxplusFin_zero]
    refine le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ 0))
    exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ by rw [Fin.eq_zero i]
  | n + 1, xs => by
    rw [boxplusFin_succ, hμ.boxplus_eq_min, hμ.boxplusFin_eq_inf' (Fin.tail xs)]
    refine le_antisymm ?_ ?_
    · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    · refine le_min (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
      exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦
        Finset.inf'_le _ (Finset.mem_univ j.succ)

/-- Characterization of fuzzy ideals via `⊞`: `μ` is a fuzzy ideal iff it is antitone and
`min (μ x) (μ y) ≤ μ (x ⊞ y)`. -/
theorem isFuzzyIdeal_iff_boxplus {μ : FuzzySet.LFuzzySet unitInterval L} :
    IsFuzzyIdeal μ ↔
      (∀ ⦃x y : L⦄, x ≤ y → μ y ≤ μ x) ∧ ∀ x y : L, min (μ x) (μ y) ≤ μ (x ⊞ y) := by
  refine ⟨fun hμ ↦ ⟨hμ.1, fun x y ↦ (hμ.boxplus_eq_min x y).ge⟩, fun ⟨hanti, hbox⟩ ↦ ?_⟩
  exact ⟨hanti, fun x y ↦ (hbox x y).trans (hanti (uplus_le_boxplus x y))⟩

/-- Three-way `List.TFAE` characterization of fuzzy ideals via `⨄`, residuated `⊞`-implication
`(x ⊞ y) ⊞ rneg z = 1`, and order `z ≤ x ⊞ y`. -/
theorem isFuzzyIdeal_tfae (μ : FuzzySet.LFuzzySet unitInterval L) :
    List.TFAE
      [IsFuzzyIdeal μ,
       ∀ x y z : L, (x ⊞ y) ⊞ rneg z = 1 → min (μ x) (μ y) ≤ μ z,
       ∀ x y z : L, z ≤ x ⊞ y → min (μ x) (μ y) ≤ μ z] := by
  tfae_have 1 → 3 := by
    intro hμ x y z hle
    exact (hμ.boxplus_eq_min x y).ge.trans (hμ.antitone hle)
  tfae_have 3 → 1 := by
    intro hle
    rw [isFuzzyIdeal_iff_boxplus]
    have hbot : ∀ y : L, μ y ≤ μ ⊥ := fun y ↦ by
      simpa using hle y y ⊥ bot_le
    refine ⟨fun x y hxy ↦ ?_, fun x y ↦ hle x y (x ⊞ y) le_rfl⟩
    calc
      μ y = min (μ y) (μ ⊥) := (min_eq_left (hbot y)).symm
      _ ≤ μ x := hle y ⊥ x (hxy.trans (le_boxplus_left y ⊥))
  tfae_have 2 ↔ 3 :=
    ⟨fun h x y z hle ↦ h x y z (boxplus_rneg_eq_one_iff.mpr hle),
     fun h x y z heq ↦ h x y z (boxplus_rneg_eq_one_iff.mp heq)⟩
  tfae_finish

/-- Multiplicative detachment characterization `(FI3) ∧ (FI4')` of fuzzy ideals: `μ x ≤ μ ⊥` and
`min (μ x) (μ (rneg x * y)) ≤ μ y`. -/
theorem isFuzzyIdeal_iff_fi3_fi4' {μ : FuzzySet.LFuzzySet unitInterval L} :
    IsFuzzyIdeal μ ↔
      (∀ x : L, μ x ≤ μ ⊥) ∧ ∀ x y : L, min (μ x) (μ (rneg x * y)) ≤ μ y := by
  refine ⟨fun hμ ↦ ⟨hμ.le_bot, fun x y ↦ ?_⟩, fun ⟨hbot, hmul⟩ ↦ ?_⟩
  · exact (hμ.boxplus_eq_min x (rneg x * y)).ge.trans (hμ.antitone (le_boxplus_rneg_mul x y))
  · have hanti : ∀ ⦃a b : L⦄, a ≤ b → μ b ≤ μ a := fun a b hab ↦ by
      have h0 : rneg b * a = ⊥ :=
        le_bot_iff.mp (((ResiduatedLattice.gc_mul_ldiv (rneg b)).monotone_l hab).trans
          (rneg_mul_self b).le)
      calc
        μ b = min (μ b) (μ (rneg b * a)) := by rw [h0, min_eq_left (hbot b)]
        _ ≤ μ a := hmul b a
    rw [isFuzzyIdeal_iff_boxplus]
    refine ⟨hanti, fun x y ↦ ?_⟩
    have hrr : μ y ≤ μ (rneg (rneg y)) := by
      calc
        μ y = min (μ y) (μ (rneg y * rneg (rneg y))) := by
          rw [mul_rneg_self, min_eq_left (hbot y)]
        _ ≤ μ (rneg (rneg y)) := hmul y (rneg (rneg y))
    have hle : rneg x * (x ⊞ y) ≤ rneg (rneg y) := by
      rw [le_rneg_iff, mul_assoc, mul_comm (x ⊞ y) (rneg y), ← mul_assoc, boxplus_eq_rneg_mul,
        mul_rneg_self]
    calc
      min (μ x) (μ y) ≤ min (μ x) (μ (rneg (rneg y))) := min_le_min le_rfl hrr
      _ ≤ min (μ x) (μ (rneg x * (x ⊞ y))) := min_le_min le_rfl (hanti hle)
      _ ≤ μ (x ⊞ y) := hmul x (x ⊞ y)

/-- Residual detachment characterization `(FI3) ∧ (FI4)` of fuzzy ideals: `μ x ≤ μ ⊥` and
`min (μ x) (μ (rneg (rneg x ⇨ rneg y))) ≤ μ y`. -/
theorem isFuzzyIdeal_iff_fi3_fi4 {μ : FuzzySet.LFuzzySet unitInterval L} :
    IsFuzzyIdeal μ ↔
      (∀ x : L, μ x ≤ μ ⊥) ∧ ∀ x y : L, min (μ x) (μ (rneg (rneg x ⇨ rneg y))) ≤ μ y := by
  refine ⟨fun hμ ↦ ⟨hμ.le_bot, fun x y ↦ ?_⟩, fun ⟨hbot, h4⟩ ↦ ?_⟩
  · rw [rneg_himp_rneg_eq_rneg_rneg_mul, hμ.rneg_rneg]
    exact (isFuzzyIdeal_iff_fi3_fi4'.mp hμ).2 x y
  · have hanti : ∀ ⦃a b : L⦄, a ≤ b → μ b ≤ μ a := fun a b hab ↦ by
      have h0 : rneg b * a = ⊥ :=
        le_bot_iff.mp (((ResiduatedLattice.gc_mul_ldiv (rneg b)).monotone_l hab).trans
          (rneg_mul_self b).le)
      have h1 : rneg (rneg b ⇨ rneg a) = ⊥ := by
        rw [rneg_himp_rneg, h0, rneg_bot, rneg_one]
      calc
        μ b = min (μ b) (μ (rneg (rneg b ⇨ rneg a))) := by rw [h1, min_eq_left (hbot b)]
        _ ≤ μ a := h4 b a
    have hrr : ∀ z : L, μ (rneg (rneg z)) = μ z := fun z ↦ by
      refine le_antisymm (hanti (le_rneg_rneg z)) ?_
      have h1 : rneg (rneg z ⇨ rneg (rneg (rneg z))) = ⊥ := by
        rw [rneg_rneg_rneg, BoundedCommResiduatedLattice.himp_self, rneg_one]
      calc
        μ z = min (μ z) (μ (rneg (rneg z ⇨ rneg (rneg (rneg z))))) := by
          rw [h1, min_eq_left (hbot z)]
        _ ≤ μ (rneg (rneg z)) := h4 z (rneg (rneg z))
    rw [isFuzzyIdeal_iff_fi3_fi4']
    refine ⟨hbot, fun x y ↦ ?_⟩
    have hxy := h4 x y
    rwa [rneg_himp_rneg_eq_rneg_rneg_mul, hrr] at hxy

/-- The bottom fuzzy set `⊥` (constantly `0`) is a fuzzy ideal. -/
theorem isFuzzyIdeal_bot : IsFuzzyIdeal (⊥ : FuzzySet.LFuzzySet unitInterval L) :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩

/-- The top fuzzy set `⊤` (constantly `1`) is a fuzzy ideal. -/
theorem isFuzzyIdeal_top : IsFuzzyIdeal (⊤ : FuzzySet.LFuzzySet unitInterval L) :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩

/-- Pointwise `sInf` of any family of fuzzy ideals is a fuzzy ideal. -/
theorem isFuzzyIdeal_sInf {S : Set (FuzzySet.LFuzzySet unitInterval L)}
    (hS : ∀ μ ∈ S, IsFuzzyIdeal μ) : IsFuzzyIdeal (sInf S) := by
  refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · simp only [FuzzySet.LFuzzySet.sInf_apply]
    refine le_sInf ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact (sInf_le hμ y).trans ((hS μ hμ).antitone hxy)
  · simp only [FuzzySet.LFuzzySet.sInf_apply]
    refine le_sInf ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact (min_le_min (sInf_le hμ x) (sInf_le hμ y)).trans ((hS μ hμ).le_uplus x y)

/-- Pointwise `iInf` of any indexed family of fuzzy ideals is a fuzzy ideal. -/
theorem isFuzzyIdeal_iInf {ι : Sort*} {f : ι → FuzzySet.LFuzzySet unitInterval L}
    (hf : ∀ i, IsFuzzyIdeal (f i)) : IsFuzzyIdeal (⨅ i, f i) :=
  isFuzzyIdeal_sInf <| Set.forall_mem_range.2 hf

omit [BoundedCommResiduatedLattice L] in
/-- Two-valued `[0, 1]`-fuzzy set taking value `α` on `s` and `β` off `s`. -/
@[expose] noncomputable def twoValuedFuzzy (s : Set L) (α β : unitInterval) :
    FuzzySet.LFuzzySet unitInterval L :=
  by classical exact ⟨fun x ↦ if x ∈ s then α else β⟩

omit [BoundedCommResiduatedLattice L] in
/-- Definitional unfolding of `twoValuedFuzzy`. -/
theorem twoValuedFuzzy_def (s : Set L) (α β : unitInterval) [DecidablePred (· ∈ s)] :
    twoValuedFuzzy s α β = ⟨fun x ↦ if x ∈ s then α else β⟩ := by
  ext x; dsimp only [twoValuedFuzzy, FuzzySet.LFuzzySet.mk_apply]; split_ifs <;> rfl

omit [BoundedCommResiduatedLattice L] in
/-- Pointwise evaluation of `twoValuedFuzzy`. -/
@[simp, grind =] theorem twoValuedFuzzy_apply (s : Set L) (α β : unitInterval) (x : L)
    [Decidable (x ∈ s)] :
    twoValuedFuzzy s α β x = if x ∈ s then α else β := by
  dsimp only [twoValuedFuzzy, FuzzySet.LFuzzySet.mk_apply]; split_ifs <;> rfl

omit [BoundedCommResiduatedLattice L] in
/-- Evaluation of `twoValuedFuzzy s α β` on a member `x ∈ s`. -/
theorem twoValuedFuzzy_of_mem {s : Set L} (α β : unitInterval) {x : L} (hx : x ∈ s) :
    twoValuedFuzzy s α β x = α := by
  classical simp [hx]

omit [BoundedCommResiduatedLattice L] in
/-- Evaluation of `twoValuedFuzzy s α β` outside `s`. -/
theorem twoValuedFuzzy_of_notMem {s : Set L} (α β : unitInterval) {x : L} (hx : x ∉ s) :
    twoValuedFuzzy s α β x = β := by
  classical simp [hx]

/-- For the empty subset `∅`, `twoValuedFuzzy ∅ α β` is constant `β` and hence always a fuzzy
ideal. -/
theorem isFuzzyIdeal_twoValuedFuzzy_empty (α β : unitInterval) :
    IsFuzzyIdeal (twoValuedFuzzy (∅ : Set L) α β) := by
  refine ⟨fun x y _ ↦ ?_, fun x y ↦ ?_⟩
  · simp
  · simp

/-- Unrestricted characterization of `IsFuzzyIdeal (twoValuedFuzzy s α β)` when `β < α`: it holds
if and only if `s = ∅` or `IsResiduatedIdeal s`. -/
theorem isFuzzyIdeal_twoValuedFuzzy_iff_eq_empty_or {s : Set L} {α β : unitInterval}
    (hβα : β < α) :
    IsFuzzyIdeal (twoValuedFuzzy s α β) ↔ s = ∅ ∨ IsResiduatedIdeal s := by
  classical
  refine ⟨fun hμ ↦ ?_, ?_⟩
  · by_cases hne : s.Nonempty
    · right
      refine ⟨hne, fun x y hxy hy ↦ ?_, fun x y hx hy ↦ ?_⟩
      · by_contra hxnot
        have hle := hμ.antitone hxy
        rw [twoValuedFuzzy_of_mem α β hy, twoValuedFuzzy_of_notMem α β hxnot] at hle
        exact not_lt_of_ge hle hβα
      · by_contra hboxnot
        have hle := (isFuzzyIdeal_iff_boxplus.mp hμ).2 x y
        rw [twoValuedFuzzy_of_mem α β hx, twoValuedFuzzy_of_mem α β hy,
          twoValuedFuzzy_of_notMem α β hboxnot, min_self] at hle
        exact not_lt_of_ge hle hβα
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | hs)
    · exact isFuzzyIdeal_twoValuedFuzzy_empty α β
    · rw [isFuzzyIdeal_iff_boxplus]
      refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
      · by_cases hy : y ∈ s
        · rw [twoValuedFuzzy_of_mem α β hy, twoValuedFuzzy_of_mem α β (hs.mem_of_le hxy hy)]
        · rw [twoValuedFuzzy_of_notMem α β hy]
          by_cases hx : x ∈ s
          · rw [twoValuedFuzzy_of_mem α β hx]; exact hβα.le
          · rw [twoValuedFuzzy_of_notMem α β hx]
      · by_cases hxy : x ∈ s ∧ y ∈ s
        · rw [twoValuedFuzzy_of_mem α β hxy.1, twoValuedFuzzy_of_mem α β hxy.2,
            twoValuedFuzzy_of_mem α β (hs.boxplus_mem hxy.1 hxy.2), min_self]
        · rw [not_and_or] at hxy
          have hmin : min (twoValuedFuzzy s α β x) (twoValuedFuzzy s α β y) ≤ β := by
            rcases hxy with hx | hy
            · rw [twoValuedFuzzy_of_notMem α β hx]; exact min_le_left _ _
            · rw [twoValuedFuzzy_of_notMem α β hy]; exact min_le_right _ _
          by_cases hbox : x ⊞ y ∈ s
          · rw [twoValuedFuzzy_of_mem α β hbox]; exact hmin.trans hβα.le
          · rw [twoValuedFuzzy_of_notMem α β hbox]; exact hmin

/-- Two-valued ideal correspondence: for a nonempty subset `s : Set L` and `β < α`,
`twoValuedFuzzy s α β` is a fuzzy ideal if and only if `s` is a residuated ideal. -/
theorem isFuzzyIdeal_twoValuedFuzzy_iff {s : Set L} (hs : s.Nonempty) {α β : unitInterval}
    (hβα : β < α) :
    IsFuzzyIdeal (twoValuedFuzzy s α β) ↔ IsResiduatedIdeal s := by
  rw [isFuzzyIdeal_twoValuedFuzzy_iff_eq_empty_or hβα, or_iff_right hs.ne_empty]

/-- Crisp indicator fuzzy ideal correspondence: for a nonempty subset `s : Set L`, the crisp
indicator `crispFuzzySet s` is a fuzzy ideal if and only if `s` is a residuated ideal. -/
theorem isFuzzyIdeal_crispFuzzySet_iff {s : Set L} (hs : s.Nonempty) :
    IsFuzzyIdeal (fuzzySetOrderIsoLFuzzySet L (crispFuzzySet s)) ↔ IsResiduatedIdeal s := by
  have heq : fuzzySetOrderIsoLFuzzySet L (crispFuzzySet s) = twoValuedFuzzy s 1 0 := by
    classical
    ext x
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx]
  rw [heq]
  exact isFuzzyIdeal_twoValuedFuzzy_iff hs zero_lt_one

end IsFuzzyIdeal

/-! ### Bundled Fuzzy Ideals, Constructive Closure, and Heyting Frame -/

/-- Bundled fuzzy ideal of a bounded commutative residuated lattice `L`. -/
structure FuzzyIdeal (L : Type*) [BoundedCommResiduatedLattice L] where
  /-- Underlying `[0, 1]`-fuzzy set bundled with its `IsFuzzyIdeal` proof. -/
  toSubtype : {μ : FuzzySet.LFuzzySet unitInterval L // IsFuzzyIdeal μ}

namespace FuzzyIdeal

section CompleteLatticeAndClosure

variable {L : Type*} [BoundedCommResiduatedLattice L]

/-- Construct a `FuzzyIdeal L` from a `[0, 1]`-fuzzy set and an `IsFuzzyIdeal` proof. -/
@[expose] def ofLFuzzySet (μ : FuzzySet.LFuzzySet unitInterval L) (hμ : IsFuzzyIdeal μ) :
    FuzzyIdeal L :=
  ⟨⟨μ, hμ⟩⟩

/-- Definitional unfolding of `FuzzyIdeal.ofLFuzzySet`. -/
theorem ofLFuzzySet_def (μ : FuzzySet.LFuzzySet unitInterval L) (hμ : IsFuzzyIdeal μ) :
    ofLFuzzySet μ hμ = ⟨⟨μ, hμ⟩⟩ := rfl

/-- Underlying `FuzzySet.LFuzzySet unitInterval L` of a bundled fuzzy ideal. -/
@[expose] def toLFuzzySet (μ : FuzzyIdeal L) : FuzzySet.LFuzzySet unitInterval L := μ.toSubtype.1

/-- Definitional unfolding of `FuzzyIdeal.toLFuzzySet`. -/
theorem toLFuzzySet_def (μ : FuzzyIdeal L) : μ.toLFuzzySet = μ.toSubtype.1 := rfl

/-- Every bundled `FuzzyIdeal L` satisfies `IsFuzzyIdeal`. -/
theorem isFuzzyIdeal (μ : FuzzyIdeal L) : IsFuzzyIdeal μ.toLFuzzySet := μ.toSubtype.2

/-- Function-like coercion for `FuzzyIdeal L`. -/
instance instFunLike : FunLike (FuzzyIdeal L) L unitInterval where
  coe μ x := μ.toLFuzzySet x
  coe_injective μ₁ μ₂ h := by
    cases μ₁; cases μ₂
    congr; exact Subtype.ext (FuzzySet.LFuzzySet.ext h)

/-- Pointwise partial order on `FuzzyIdeal L`. -/
instance instPartialOrder : PartialOrder (FuzzyIdeal L) :=
  PartialOrder.lift (fun μ : FuzzyIdeal L ↦ (μ : L → unitInterval)) DFunLike.coe_injective

/-- Extensionality for `FuzzyIdeal L`. -/
@[ext] theorem ext {μ₁ μ₂ : FuzzyIdeal L} (h : ∀ x, μ₁ x = μ₂ x) : μ₁ = μ₂ :=
  DFunLike.ext μ₁ μ₂ h

@[simp, grind =] theorem coe_ofLFuzzySet (μ : FuzzySet.LFuzzySet unitInterval L)
    (hμ : IsFuzzyIdeal μ) (x : L) :
    ofLFuzzySet μ hμ x = μ x := rfl

@[simp, grind =] theorem toLFuzzySet_ofLFuzzySet (μ : FuzzySet.LFuzzySet unitInterval L)
    (hμ : IsFuzzyIdeal μ) :
    (ofLFuzzySet μ hμ).toLFuzzySet = μ := rfl

@[simp, grind =] theorem toLFuzzySet_apply (μ : FuzzyIdeal L) (x : L) :
    μ.toLFuzzySet x = μ x := rfl

@[grind =] theorem le_iff {μ₁ μ₂ : FuzzyIdeal L} : μ₁ ≤ μ₂ ↔ ∀ x, μ₁ x ≤ μ₂ x :=
  Iff.rfl

/-- Pointwise order on `FuzzyIdeal L` coincides with order on underlying `LFuzzySet`. -/
theorem toLFuzzySet_le_iff {μ₁ μ₂ : FuzzyIdeal L} :
    μ₁.toLFuzzySet ≤ μ₂.toLFuzzySet ↔ μ₁ ≤ μ₂ := Iff.rfl

/-- Coercion `FuzzyIdeal.toLFuzzySet` is injective. -/
theorem toLFuzzySet_injective : Function.Injective (@toLFuzzySet L _) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun ν : FuzzySet.LFuzzySet unitInterval L ↦ ν x) h

/-- The bottom fuzzy ideal (constantly `0`). -/
noncomputable instance instBot : Bot (FuzzyIdeal L) where
  bot := ofLFuzzySet ⊥ isFuzzyIdeal_bot

/-- The top fuzzy ideal (constantly `1`). -/
noncomputable instance instTop : Top (FuzzyIdeal L) where
  top := ofLFuzzySet ⊤ isFuzzyIdeal_top

/-- Pointwise binary intersection of fuzzy ideals. -/
noncomputable instance instInf : Min (FuzzyIdeal L) where
  min μ₁ μ₂ := ofLFuzzySet (μ₁.toLFuzzySet ⊓ μ₂.toLFuzzySet) <| by
    have hinf : μ₁.toLFuzzySet ⊓ μ₂.toLFuzzySet = sInf {μ₁.toLFuzzySet, μ₂.toLFuzzySet} := by
      ext x; simp
    rw [hinf]
    refine isFuzzyIdeal_sInf ?_
    rintro ν (rfl | rfl)
    · exact μ₁.isFuzzyIdeal
    · exact μ₂.isFuzzyIdeal

/-- Pointwise arbitrary intersection of fuzzy ideals. -/
noncomputable instance instInfSet : InfSet (FuzzyIdeal L) where
  sInf S := ofLFuzzySet (sInf (toLFuzzySet '' S)) <| by
    refine isFuzzyIdeal_sInf ?_
    rintro _ ⟨μ, _, rfl⟩
    exact μ.isFuzzyIdeal

/-- `FuzzyIdeal L` is inhabited by `⊥`. -/
noncomputable instance instInhabited : Inhabited (FuzzyIdeal L) := ⟨⊥⟩

@[simp, grind =] theorem bot_apply (x : L) : (⊥ : FuzzyIdeal L) x = 0 := rfl

@[simp, grind =] theorem top_apply (x : L) : (⊤ : FuzzyIdeal L) x = 1 := rfl

@[simp, grind =] theorem inf_apply (μ₁ μ₂ : FuzzyIdeal L) (x : L) :
    (μ₁ ⊓ μ₂) x = min (μ₁ x) (μ₂ x) := rfl

@[simp, grind =] theorem sInf_apply (S : Set (FuzzyIdeal L)) (x : L) :
    sInf S x = sInf ((fun μ : FuzzyIdeal L ↦ μ x) '' S) := by
  change sInf (toLFuzzySet '' S) x = _
  rw [FuzzySet.LFuzzySet.sInf_apply, Set.image_image]
  rfl

/-- Fuzzy ideal generated by an arbitrary `[0, 1]`-fuzzy set `μ`. -/
@[expose] noncomputable def closure (μ : FuzzySet.LFuzzySet unitInterval L) : FuzzyIdeal L :=
  sInf {ν : FuzzyIdeal L | μ ≤ ν.toLFuzzySet}

/-- Definitional unfolding of `FuzzyIdeal.closure`. -/
theorem closure_def (μ : FuzzySet.LFuzzySet unitInterval L) :
    closure μ = sInf {ν : FuzzyIdeal L | μ ≤ ν.toLFuzzySet} := rfl

/-- Any `[0, 1]`-fuzzy set `μ` lies pointwise below its generated fuzzy ideal `closure μ`. -/
theorem le_closure (μ : FuzzySet.LFuzzySet unitInterval L) : μ ≤ (closure μ).toLFuzzySet := by
  intro x
  change μ x ≤ sInf {ν : FuzzyIdeal L | μ ≤ ν.toLFuzzySet} x
  rw [sInf_apply]
  exact le_sInf fun _ ⟨ν, hν, hEq⟩ ↦ hEq ▸ hν x

@[simp] theorem closure_le {μ : FuzzySet.LFuzzySet unitInterval L} {ν : FuzzyIdeal L} :
    closure μ ≤ ν ↔ μ ≤ ν.toLFuzzySet :=
  ⟨fun h ↦ (le_closure μ).trans h, fun h x ↦ by
    change sInf {η : FuzzyIdeal L | μ ≤ η.toLFuzzySet} x ≤ ν x
    rw [sInf_apply]
    exact sInf_le ⟨ν, h, rfl⟩⟩

/-- Monotonicity of fuzzy ideal generation `FuzzyIdeal.closure`. -/
theorem closure_mono {μ₁ μ₂ : FuzzySet.LFuzzySet unitInterval L} (h : μ₁ ≤ μ₂) :
    closure μ₁ ≤ closure μ₂ :=
  closure_le.mpr (h.trans (le_closure μ₂))

@[simp] theorem closure_toLFuzzySet (μ : FuzzyIdeal L) : closure μ.toLFuzzySet = μ :=
  le_antisymm (closure_le.mpr le_rfl) (le_closure μ.toLFuzzySet)

/-- Galois insertion between `FuzzyIdeal.closure` and `FuzzyIdeal.toLFuzzySet`. -/
noncomputable def gi : GaloisInsertion (@closure L _) toLFuzzySet where
  choice μ hμ := ofLFuzzySet μ (le_antisymm (le_closure μ) hμ ▸ (closure μ).isFuzzyIdeal)
  gc _ _ := closure_le
  le_l_u μ := le_closure μ.toLFuzzySet
  choice_eq μ hμ := toLFuzzySet_injective (le_antisymm (le_closure μ) hμ)

/-- Binary join in `FuzzyIdeal L` via `closure` of pointwise supremum. -/
noncomputable instance instSup : Max (FuzzyIdeal L) where
  max μ₁ μ₂ := closure (μ₁.toLFuzzySet ⊔ μ₂.toLFuzzySet)

/-- Arbitrary join in `FuzzyIdeal L` via `closure` of pointwise supremum. -/
noncomputable instance instSupSet : SupSet (FuzzyIdeal L) where
  sSup S := closure (sSup (toLFuzzySet '' S))

/-- Complete lattice structure on `FuzzyIdeal L`, with pointwise infima and closure-generated
suprema. -/
noncomputable instance instCompleteLattice : CompleteLattice (FuzzyIdeal L) where
  bot := ⊥
  bot_le _ _ := bot_le
  top := ⊤
  le_top _ _ := le_top
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h₁ h₂ x := le_min (h₁ x) (h₂ x)
  sup := (· ⊔ ·)
  le_sup_left μ₁ μ₂ := (le_closure (μ₁.toLFuzzySet ⊔ μ₂.toLFuzzySet)).trans' le_sup_left
  le_sup_right μ₁ μ₂ := (le_closure (μ₁.toLFuzzySet ⊔ μ₂.toLFuzzySet)).trans' le_sup_right
  sup_le _ _ _ h₁ h₂ := closure_le.mpr (sup_le h₁ h₂)
  sSup := sSup
  isLUB_sSup S :=
    ⟨fun μ hμ ↦ (le_closure (sSup (toLFuzzySet '' S))).trans' (le_sSup ⟨μ, hμ, rfl⟩),
     fun _ h ↦ closure_le.mpr (sSup_le fun _ ⟨μ, hμ, hEq⟩ ↦ hEq ▸ h hμ)⟩
  sInf := sInf
  isGLB_sInf S :=
    ⟨fun μ hμ x ↦ by
      change sInf S x ≤ μ x
      rw [sInf_apply]
      exact sInf_le ⟨μ, hμ, rfl⟩,
     fun η h x ↦ by
      change η x ≤ sInf S x
      rw [sInf_apply]
      exact le_sInf fun _ ⟨μ, hμ, hEq⟩ ↦ hEq ▸ h hμ x⟩

private theorem min_sSup_le_of_forall {a b : unitInterval} {S : Set unitInterval}
    (h : ∀ r ∈ S, min a r ≤ b) : min a (sSup S) ≤ b := by
  by_cases hab : a ≤ b
  · exact (min_le_left _ _).trans hab
  · have hb : b < a := lt_of_not_ge hab
    have hs : sSup S ≤ b := sSup_le fun r hr ↦ by
      by_contra hrb
      have hbr : b < r := lt_of_not_ge hrb
      exact not_lt_of_ge (h r hr) (lt_min hb hbr)
    exact (min_le_right _ _).trans hs

private theorem min_sSup_le_sSup_min {S₁ S₂ : Set unitInterval} {b : unitInterval}
    (h : ∀ r ∈ S₁, ∀ s ∈ S₂, min r s ≤ b) : min (sSup S₁) (sSup S₂) ≤ b := by
  refine min_sSup_le_of_forall fun s hs ↦ ?_
  rw [min_comm]
  exact min_sSup_le_of_forall fun r hr ↦ min_comm r s ▸ h r hr s hs

/-- Constructive evaluation formula for the generated fuzzy ideal `closure μ`. -/
theorem closure_apply_eq_sSup (μ : FuzzySet.LFuzzySet unitInterval L) (x : L) :
    closure μ x =
      sSup {r : unitInterval | ∃ (n : ℕ) (xs : Fin (n + 1) → L),
        x ≤ boxplusFin xs ∧ r = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ (xs i))} := by
  let S : L → Set unitInterval := fun y ↦
    {r : unitInterval | ∃ (n : ℕ) (xs : Fin (n + 1) → L),
      y ≤ boxplusFin xs ∧ r = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ (xs i))}
  let ψ : FuzzySet.LFuzzySet unitInterval L := ⟨fun y ↦ sSup (S y)⟩
  have hle_ψ : μ ≤ ψ := fun y ↦ le_sSup ⟨0, (fun _ : Fin 1 ↦ y), le_rfl, by
    refine le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ 0))
    exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ by rw [Fin.eq_zero i]⟩
  have hψ_ideal : IsFuzzyIdeal ψ := by
    rw [isFuzzyIdeal_iff_boxplus]
    refine ⟨fun a b hab ↦ sSup_le_sSup fun r ⟨n, xs, hbx, hr⟩ ↦ ⟨n, xs, hab.trans hbx, hr⟩,
      fun a b ↦ ?_⟩
    refine min_sSup_le_sSup_min ?_
    rintro r ⟨m, xs, hax, rfl⟩ s ⟨n, ys, hby, rfl⟩
    let zs : Fin (m + 1 + n + 1) → L := Fin.append (m := m + 1) (n := n + 1) xs ys
    have hleft : ∀ i : Fin (m + 1), zs (Fin.castAdd (n + 1) i) = xs i :=
      fun i ↦ Fin.append_left xs ys i
    have hright : ∀ j : Fin (n + 1), zs (Fin.natAdd (m + 1) j) = ys j :=
      fun j ↦ Fin.append_right xs ys j
    refine le_sSup ⟨m + 1 + n, zs,
      (boxplus_mono hax hby).trans_eq (boxplusFin_append xs ys).symm, ?_⟩
    refine le_antisymm ?_ ?_
    · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_
      refine Fin.addCases (m := m + 1) (n := n + 1) (fun i ↦ ?_) (fun j ↦ ?_) k
      · rw [hleft i]
        exact (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
      · rw [hright j]
        exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    · refine le_min ?_ ?_
      · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
        rw [← hleft i]
        exact Finset.inf'_le (fun k ↦ μ (zs k)) (Finset.mem_univ (Fin.castAdd (n + 1) i))
      · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_
        rw [← hright j]
        exact Finset.inf'_le (fun k ↦ μ (zs k)) (Finset.mem_univ (Fin.natAdd (m + 1) j))
  have h1 : closure μ ≤ ofLFuzzySet ψ hψ_ideal := closure_le.mpr hle_ψ
  have h2 : ψ ≤ (closure μ).toLFuzzySet := fun y ↦ sSup_le fun r ⟨n, xs, hyx, hr⟩ ↦ by
    rw [hr]
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ (xs i)) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ closure μ (xs i)) :=
      (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦
        (Finset.inf'_le _ (Finset.mem_univ i)).trans (le_closure μ (xs i))
    have hbox : (closure μ).toLFuzzySet (boxplusFin xs) =
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ closure μ (xs i)) :=
      (closure μ).isFuzzyIdeal.boxplusFin_eq_inf' xs
    exact hinf_le.trans (hbox.symm.trans_le ((closure μ).isFuzzyIdeal.antitone hyx))
  exact le_antisymm (h1 x) (h2 x)

/-- Complete Heyting algebra (`Order.Frame`) structure on `FuzzyIdeal L`. -/
noncomputable instance instFrame : Order.Frame (FuzzyIdeal L) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf μ₁ S := by
        intro x
        let ν : FuzzySet.LFuzzySet unitInterval L := sSup (toLFuzzySet '' S)
        let M : FuzzyIdeal L := ⨆ μ₂ ∈ S, μ₁ ⊓ μ₂
        change min (μ₁ x) (closure ν x) ≤ M x
        rw [closure_apply_eq_sSup]
        refine min_sSup_le_of_forall ?_
        rintro r ⟨n, xs, hx, rfl⟩
        obtain ⟨ys, hys_box, hys_x, hys_xs⟩ :=
          exists_boxplusFin_split x xs (hx.trans (le_rneg_rneg (boxplusFin xs)))
        have hμ₁_le : ∀ i : Fin (n + 1), μ₁ x ≤ μ₁ (ys i) := fun i ↦ by
          change μ₁.toLFuzzySet x ≤ μ₁.toLFuzzySet (ys i)
          rw [← μ₁.isFuzzyIdeal.rneg_rneg x, ← μ₁.isFuzzyIdeal.rneg_rneg (ys i)]
          exact μ₁.isFuzzyIdeal.antitone (hys_x i)
        have hν_le : ∀ i : Fin (n + 1), ν (xs i) ≤ ν (ys i) := fun i ↦ by
          simp only [ν, FuzzySet.LFuzzySet.sSup_apply]
          refine sSup_le ?_
          rintro t ⟨_, ⟨μ₂, hμ₂, rfl⟩, rfl⟩
          have hle : μ₂.toLFuzzySet (xs i) ≤ μ₂.toLFuzzySet (ys i) := by
            rw [← μ₂.isFuzzyIdeal.rneg_rneg (xs i), ← μ₂.isFuzzyIdeal.rneg_rneg (ys i)]
            exact μ₂.isFuzzyIdeal.antitone (hys_xs i)
          exact hle.trans (le_sSup ⟨μ₂.toLFuzzySet, ⟨μ₂, hμ₂, rfl⟩, rfl⟩)
        have hM_le : ∀ i : Fin (n + 1), min (μ₁ (ys i)) (ν (ys i)) ≤ M (ys i) := fun i ↦ by
          simp only [ν, FuzzySet.LFuzzySet.sSup_apply]
          refine min_sSup_le_of_forall ?_
          rintro t ⟨_, ⟨μ₂, hμ₂, rfl⟩, rfl⟩
          exact (le_biSup (fun η ↦ μ₁ ⊓ η) hμ₂ : μ₁ ⊓ μ₂ ≤ M) (ys i)
        have h_all : ∀ i : Fin (n + 1),
            min (μ₁ x) (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ν (xs j))) ≤ M (ys i) :=
          fun i ↦ by
            have hstep : min (μ₁ x) (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ν (xs j))) ≤
                min (μ₁ (ys i)) (ν (xs i)) :=
              min_le_min (hμ₁_le i) (Finset.inf'_le (fun j ↦ ν (xs j)) (Finset.mem_univ i))
            exact hstep.trans ((min_le_min le_rfl (hν_le i)).trans (hM_le i))
        have h_inf : min (μ₁ x) (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ν (xs j))) ≤
            Finset.univ.inf' Finset.univ_nonempty (fun i ↦ M (ys i)) :=
          (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ h_all i
        exact h_inf.trans ((M.isFuzzyIdeal.boxplusFin_eq_inf' ys).symm.trans_le
          (M.isFuzzyIdeal.antitone hys_box)) }

/-- Heyting implication in `FuzzyIdeal L` evaluates pointwise as the supremum of
`{μ | μ₁ ⊓ μ ≤ μ₂}`. -/
theorem himp_toLFuzzySet (μ₁ μ₂ : FuzzyIdeal L) :
    (μ₁ ⇨ μ₂).toLFuzzySet = sSup (toLFuzzySet '' {μ : FuzzyIdeal L | μ₁ ⊓ μ ≤ μ₂}) := by
  have hmem : μ₁ ⇨ μ₂ ∈ {μ : FuzzyIdeal L | μ₁ ⊓ μ ≤ μ₂} := by
    change μ₁ ⊓ (μ₁ ⇨ μ₂) ≤ μ₂
    exact @inf_himp_le (FuzzyIdeal L) _ μ₁ μ₂
  apply le_antisymm
  · exact le_sSup ⟨μ₁ ⇨ μ₂, hmem, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact toLFuzzySet_le_iff.mpr (_root_.le_himp_iff.mpr ((inf_comm μ μ₁).symm ▸ hμ))

/-- Adjunction equivalence for Heyting implication in `FuzzyIdeal L`:
`μ ≤ μ₁ ⇨ μ₂ ↔ μ₁ ⊓ μ ≤ μ₂`. -/
theorem le_himp_iff {μ μ₁ μ₂ : FuzzyIdeal L} : μ ≤ μ₁ ⇨ μ₂ ↔ μ₁ ⊓ μ ≤ μ₂ := by
  rw [inf_comm]; exact _root_.le_himp_iff

end CompleteLatticeAndClosure

/-! ### Separation and Non-Vacuity Witnesses -/

section Witnesses

/-- Proper nontrivial fuzzy ideal witness (`⊥ < μ < ⊤`) on the 4-element Boolean algebra
`Bool × Bool`. -/
theorem exists_proper_nontrivial_fuzzyIdeal_boolProd :
    ∃ μ : FuzzyIdeal (Bool × Bool), ⊥ < μ ∧ μ < ⊤ := by
  let s : Set (Bool × Bool) := {p | p.2 = false}
  have hs : IsResiduatedIdeal s :=
    ⟨⟨(false, false), rfl⟩,
     fun p q hpq hq ↦ Bool.eq_false_iff.mpr fun ht ↦ by
       have hqt : q.2 = false := hq
       have hpq2 : p.2 ≤ q.2 := hpq.2
       rw [ht, hqt] at hpq2
       exact Bool.noConfusion (le_antisymm hpq2 (Bool.false_le true)),
     fun p q hp hq ↦ by
       change (p ⊞ q).2 = false
       rw [snd_boxplus, hp, hq, boxplus_bool]
       rfl⟩
  let μ := ofLFuzzySet (twoValuedFuzzy s 1 0)
    ((isFuzzyIdeal_twoValuedFuzzy_iff hs.1 zero_lt_one).mpr hs)
  refine ⟨μ, lt_of_le_of_ne bot_le fun hbot ↦ ?_, lt_of_le_of_ne le_top fun htop ↦ ?_⟩
  · have hval := congrArg (fun ν : FuzzyIdeal (Bool × Bool) ↦ ν (false, false)) hbot
    change (0 : unitInterval) = twoValuedFuzzy s 1 0 (false, false) at hval
    rw [twoValuedFuzzy_of_mem 1 0 (rfl : ((false, false) : Bool × Bool).2 = false)] at hval
    exact zero_ne_one hval
  · have hval := congrArg (fun ν : FuzzyIdeal (Bool × Bool) ↦ ν (false, true)) htop
    change twoValuedFuzzy s 1 0 (false, true) = (1 : unitInterval) at hval
    rw [twoValuedFuzzy_of_notMem 1 0 (by simp [s])] at hval
    exact zero_ne_one hval

/-- Proper nontrivial fuzzy ideal witness (`⊥ < μ < ⊤`) on the Łukasiewicz `t`-algebra
`TAlgebra TNorm.lukasiewicz`. -/
theorem exists_proper_nontrivial_fuzzyIdeal_lukasiewicz :
    ∃ μ : @FuzzyIdeal (TAlgebra TNorm.lukasiewicz)
        (BLAlgebra.toBoundedCommResiduatedLattice (TAlgebra TNorm.lukasiewicz)),
      ⊥ < μ ∧ μ < ⊤ := by
  let inst := BLAlgebra.toBoundedCommResiduatedLattice (TAlgebra TNorm.lukasiewicz)
  let s : Set (TAlgebra TNorm.lukasiewicz) := {⊥}
  have hs : @IsResiduatedIdeal (TAlgebra TNorm.lukasiewicz) inst s :=
    @isResiduatedIdeal_singleton_bot (TAlgebra TNorm.lukasiewicz) inst
  let μ := @ofLFuzzySet (TAlgebra TNorm.lukasiewicz) inst
    (@twoValuedFuzzy (TAlgebra TNorm.lukasiewicz) s 1 0)
    ((@isFuzzyIdeal_twoValuedFuzzy_iff (TAlgebra TNorm.lukasiewicz) inst s ⟨⊥, rfl⟩ 1 0
      zero_lt_one).mpr hs)
  refine ⟨μ, lt_of_le_of_ne bot_le fun hbot ↦ ?_, lt_of_le_of_ne le_top fun htop ↦ ?_⟩
  · have hval := congrArg (fun ν ↦ ν (⊥ : TAlgebra TNorm.lukasiewicz)) hbot
    change (0 : unitInterval) = twoValuedFuzzy s 1 0 (⊥ : TAlgebra TNorm.lukasiewicz) at hval
    rw [twoValuedFuzzy_of_mem 1 0 (rfl : (⊥ : TAlgebra TNorm.lukasiewicz) ∈ s)] at hval
    exact zero_ne_one hval
  · have hne : (⊤ : TAlgebra TNorm.lukasiewicz) ≠ ⊥ := by
      intro h
      exact zero_ne_one (congrArg TAlgebra.val h).symm
    have hval := congrArg (fun ν ↦ ν (⊤ : TAlgebra TNorm.lukasiewicz)) htop
    change twoValuedFuzzy s 1 0 (⊤ : TAlgebra TNorm.lukasiewicz) = (1 : unitInterval) at hval
    rw [twoValuedFuzzy_of_notMem 1 0 hne] at hval
    exact zero_ne_one hval

/-- Pointwise supremum of two fuzzy ideals need not be a fuzzy ideal: on `Bool × Bool`, the
pointwise join of the crisp fuzzy ideals for `Bool × {false}` and `{false} × Bool` fails
`IsFuzzyIdeal`. -/
theorem exists_fuzzyIdeal_not_isFuzzyIdeal_sup :
    ∃ μ₁ μ₂ : FuzzyIdeal (Bool × Bool), ¬ IsFuzzyIdeal (μ₁.toLFuzzySet ⊔ μ₂.toLFuzzySet) := by
  let s₁ : Set (Bool × Bool) := {p | p.2 = false}
  let s₂ : Set (Bool × Bool) := {p | p.1 = false}
  have hs₁ : IsResiduatedIdeal s₁ :=
    ⟨⟨(false, false), rfl⟩,
     fun p q hpq hq ↦ Bool.eq_false_iff.mpr fun ht ↦ by
       have hpq2 : p.2 ≤ q.2 := hpq.2
       rw [ht, (hq : q.2 = false)] at hpq2
       exact Bool.noConfusion (le_antisymm hpq2 (Bool.false_le true)),
     fun p q hp hq ↦ by
       change (p ⊞ q).2 = false
       rw [snd_boxplus, hp, hq, boxplus_bool]
       rfl⟩
  have hs₂ : IsResiduatedIdeal s₂ :=
    ⟨⟨(false, false), rfl⟩,
     fun p q hpq hq ↦ Bool.eq_false_iff.mpr fun ht ↦ by
       have hpq1 : p.1 ≤ q.1 := hpq.1
       rw [ht, (hq : q.1 = false)] at hpq1
       exact Bool.noConfusion (le_antisymm hpq1 (Bool.false_le true)),
     fun p q hp hq ↦ by
       change (p ⊞ q).1 = false
       rw [fst_boxplus, hp, hq, boxplus_bool]
       rfl⟩
  let μ₁ := ofLFuzzySet (twoValuedFuzzy s₁ 1 0)
    ((isFuzzyIdeal_twoValuedFuzzy_iff hs₁.1 zero_lt_one).mpr hs₁)
  let μ₂ := ofLFuzzySet (twoValuedFuzzy s₂ 1 0)
    ((isFuzzyIdeal_twoValuedFuzzy_iff hs₂.1 zero_lt_one).mpr hs₂)
  refine ⟨μ₁, μ₂, fun hsup ↦ ?_⟩
  have hle := hsup.le_uplus (true, false) (false, true)
  have hu : ((true, false) : Bool × Bool) ⨄ (false, true) = (true, true) := by
    ext <;> simp
  rw [hu] at hle
  have h1 : (μ₁.toLFuzzySet ⊔ μ₂.toLFuzzySet) (true, false) = 1 := by
    rw [FuzzySet.LFuzzySet.sup_apply]
    change max (twoValuedFuzzy s₁ 1 0 (true, false)) (twoValuedFuzzy s₂ 1 0 (true, false)) = 1
    rw [twoValuedFuzzy_of_mem 1 0 (rfl : ((true, false) : Bool × Bool).2 = false),
      twoValuedFuzzy_of_notMem 1 0 (by simp [s₂])]
    simp
  have h2 : (μ₁.toLFuzzySet ⊔ μ₂.toLFuzzySet) (false, true) = 1 := by
    rw [FuzzySet.LFuzzySet.sup_apply]
    change max (twoValuedFuzzy s₁ 1 0 (false, true)) (twoValuedFuzzy s₂ 1 0 (false, true)) = 1
    rw [twoValuedFuzzy_of_notMem 1 0 (by simp [s₁]),
      twoValuedFuzzy_of_mem 1 0 (rfl : ((false, true) : Bool × Bool).1 = false)]
    simp
  have h3 : (μ₁.toLFuzzySet ⊔ μ₂.toLFuzzySet) (true, true) = 0 := by
    rw [FuzzySet.LFuzzySet.sup_apply]
    change max (twoValuedFuzzy s₁ 1 0 (true, true)) (twoValuedFuzzy s₂ 1 0 (true, true)) = 0
    rw [twoValuedFuzzy_of_notMem 1 0 (by simp [s₁]), twoValuedFuzzy_of_notMem 1 0 (by simp [s₂])]
    simp
  rw [h1, h2, h3, min_self] at hle
  exact not_lt_of_ge hle zero_lt_one

end Witnesses

end FuzzyIdeal

end PaperLib
