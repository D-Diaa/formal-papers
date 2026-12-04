module

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem

/-!
# Weak Perron Numbers, Lind's Power Theorem, and the Even Lemma

This module develops under standard Lean axioms the theory of weak Perron numbers
(`Real.IsWeakPerron`) via the Galois-conjugate bound `Real.HasConjugatesLeSelf`, proves Lind's
theorem characterizing positive weak Perron numbers as real algebraic integers with a Perron
positive power, constructs explicit algebraic integer witnesses and sharpness counterexamples, and
establishes the Even Lemma for rings of integers of number fields alongside the quadratic Perron
counterexample `(3 + √17) / 2` for `n₀ = 0` and the non-maximality of `ℤ[1 + √5]`.

## Main declarations

* `Real.HasConjugatesLeSelf`, `Real.hasConjugatesLeSelf_iff`,
  `Real.HasConjugatesLtSelf.hasConjugatesLeSelf`: algebraic integrality with all other complex
  Galois conjugates having modulus at most the number itself.
* `Real.IsWeakPerron`, `Real.isWeakPerron_def`, `Real.isWeakPerron_iff`,
  `Real.IsWeakPerron.norm_le_self_of_mem_rootSet`, `Real.IsPerron.isWeakPerron`,
  `TauCeti.IsPisot.isWeakPerron`, `Real.IsSalem.isWeakPerron`, `Real.isWeakPerron_intCast`,
  `Real.IsWeakPerron.pow`, `Real.isWeakPerron_pow_iff`,
  `Real.IsWeakPerron.eq_of_minpoly_eq`, `Real.IsWeakPerron.isWeakPerron_iff_eq_of_minpoly_eq`:
  weak Perron numbers, hierarchy inclusions, and invariance under positive powers and equal
  minimal polynomials.
* `Real.IsWeakPerron.exists_pow_isPerron`, `Real.isWeakPerron_of_pow_isPerron`,
  `Real.isWeakPerron_iff_exists_pow_isPerron`: Lind's theorem characterizing weak Perron numbers
  as positive real algebraic integers having a Perron positive power.
* `Real.isWeakPerron_sqrt_two`, `Real.not_isPerron_sqrt_two`, `Real.not_isWeakPerron_zero`,
  `Real.not_isWeakPerron_one`, `Real.not_isWeakPerron_neg_two`, `Real.isPerron_neg_two_sq`:
  genuine non-Perron weak Perron witness `√2` and sharpness of `1 < β` and `0 < β`.
* `NumberField.RingOfIntegers.finite_quotient_ideal_two`,
  `NumberField.RingOfIntegers.exists_pow_sub_pow_mem_two_mul`,
  `NumberField.RingOfIntegers.isIntegral_adjoinSimple_gen`,
  `NumberField.RingOfIntegers.exists_pow_sub_pow_mem_two_mul_adjoin`:
  finiteness of `𝓞 K ⧸ (2)` and the Even Lemma `α ^ n ≡ α ^ n₀ (mod 2 * 𝓞 K)` with `0 < n₀ < n`.
* `Real.evenCongruenceCounterexample`, `Real.evenCongruenceCounterexample_def`,
  `Real.isIntegral_evenCongruenceCounterexample`, `Real.minpoly_int_evenCongruenceCounterexample`,
  `Real.isPerron_evenCongruenceCounterexample`,
  `Real.not_exists_pow_sub_one_eq_two_mul_evenCongruenceCounterexample`: quadratic Perron
  counterexample `(3 + √17) / 2` showing `0 < n₀` cannot be relaxed to `n₀ = 0` in the Even Lemma.
* `Real.minpoly_int_one_add_sqrt_five`, `Real.isPerron_one_add_sqrt_five`,
  `Real.exists_isPerron_not_mem_adjoin_int`: Perron witness `1 + √5` whose monogenic ring
  `ℤ[1 + √5]` strictly misses the algebraic integer `(1 + √5) / 2` in `𝓞 ℚ⟮1 + √5⟯`.

`\label{sec:weak-perron}`; Lind–Marcus, *An Introduction to Symbolic Dynamics and Coding*, 2nd
ed., Cambridge Univ. Press, 2021, §11.1; Lind, *Ergodic Theory Dynam. Systems* 4 (1984, 283–300):
- `\label{def:weak-perron-number}`: `Real.HasConjugatesLeSelf`, `Real.hasConjugatesLeSelf_iff`,
  `Real.HasConjugatesLeSelf.isIntegral`, `Real.HasConjugatesLeSelf.norm_le_self`,
  `Real.HasConjugatesLtSelf.hasConjugatesLeSelf`, `Real.IsWeakPerron`, `Real.isWeakPerron_def`,
  `Real.isWeakPerron_iff`, `Real.IsWeakPerron.one_lt`, `Real.IsWeakPerron.pos`,
  `Real.IsWeakPerron.hasConjugatesLeSelf`, `Real.IsWeakPerron.isIntegral`,
  `Real.IsWeakPerron.norm_le_self`, `Real.IsWeakPerron.norm_le_self_of_mem_rootSet`.
- `\label{prop:weak-perron-properties}`: `Real.IsWeakPerron.house_eq_self`,
  `Real.isWeakPerron_iff_house_le`, `Real.IsPerron.isWeakPerron`, `TauCeti.IsPisot.isWeakPerron`,
  `Real.IsSalem.isWeakPerron`, `Real.isWeakPerron_intCast`, `Real.isWeakPerron_intCast_iff`,
  `Real.isWeakPerron_natCast_iff`, `Real.isWeakPerron_two`, `Real.IsWeakPerron.eq_of_minpoly_eq`,
  `Real.IsWeakPerron.isWeakPerron_iff_eq_of_minpoly_eq`, `Real.IsWeakPerron.pow`,
  `Real.isWeakPerron_pow_iff`, `Real.isWeakPerron_iff_of_pow_eq_pow`.
- `\label{thm:weak-perron-lind-power}`: `Real.IsWeakPerron.exists_pow_isPerron`,
  `Real.isWeakPerron_of_pow_isPerron`, `Real.isWeakPerron_iff_exists_pow_isPerron`,
  `Real.isWeakPerron_sqrt_two`, `Real.not_isPerron_sqrt_two`, `Real.not_isWeakPerron_zero`,
  `Real.not_isWeakPerron_one`, `Real.not_isWeakPerron_neg_two`, `Real.isPerron_neg_two_sq`.
- `\label{lem:weak-perron-even-congruence}`:
  `NumberField.RingOfIntegers.finite_quotient_ideal_two`,
  `NumberField.RingOfIntegers.exists_pow_sub_pow_mem_two_mul`,
  `NumberField.RingOfIntegers.isIntegral_adjoinSimple_gen`,
  `NumberField.RingOfIntegers.exists_pow_sub_pow_mem_two_mul_adjoin`,
  `Real.evenCongruenceCounterexample`, `Real.evenCongruenceCounterexample_def`,
  `Real.isIntegral_evenCongruenceCounterexample`, `Real.minpoly_int_evenCongruenceCounterexample`,
  `Real.isPerron_evenCongruenceCounterexample`,
  `Real.not_exists_pow_sub_one_eq_two_mul_evenCongruenceCounterexample`,
  `Real.minpoly_int_one_add_sqrt_five`, `Real.isPerron_one_add_sqrt_five`,
  `Real.exists_isPerron_not_mem_adjoin_int`.
-/

@[expose] public section

open Polynomial
open scoped IntermediateField NumberField

section WeakPerronDefs

namespace Real

/-- A real number `β` has *conjugates at most itself* if `IsIntegral ℤ β` and every complex
Galois conjugate `γ ∈ (minpoly ℚ β).rootSet ℂ` with `γ ≠ (β : ℂ)` satisfies `‖γ‖ ≤ β`. -/
def HasConjugatesLeSelf (β : ℝ) : Prop :=
  IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ ≤ β

/-- Unfolding characterization of `Real.HasConjugatesLeSelf`. -/
@[simp, grind =]
theorem hasConjugatesLeSelf_iff {β : ℝ} :
    β.HasConjugatesLeSelf ↔
      IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ ≤ β :=
  Iff.rfl

/-- Every `β : ℝ` satisfying `Real.HasConjugatesLeSelf` is integral over `ℤ`. -/
theorem HasConjugatesLeSelf.isIntegral {β : ℝ} (h : β.HasConjugatesLeSelf) : IsIntegral ℤ β :=
  h.1

/-- Every complex Galois conjugate `γ ≠ β` of `β` with `β.HasConjugatesLeSelf` satisfies
`‖γ‖ ≤ β`. -/
theorem HasConjugatesLeSelf.norm_le_self {β : ℝ} (h : β.HasConjugatesLeSelf) {γ : ℂ}
    (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) (hne : γ ≠ (β : ℂ)) : ‖γ‖ ≤ β :=
  h.2 γ hγ hne

/-- Having conjugates strictly smaller than itself implies having conjugates at most itself. -/
theorem HasConjugatesLtSelf.hasConjugatesLeSelf {β : ℝ} (h : β.HasConjugatesLtSelf) :
    β.HasConjugatesLeSelf :=
  ⟨h.isIntegral, fun _ hγ hne ↦ (h.norm_lt_self hγ hne).le⟩

/-- A real number `β` is a *weak Perron number* if `1 < β` and `β.HasConjugatesLeSelf`. -/
def IsWeakPerron (β : ℝ) : Prop :=
  1 < β ∧ β.HasConjugatesLeSelf

/-- Definitional characterization of `Real.IsWeakPerron` in terms of
`Real.HasConjugatesLeSelf`. -/
theorem isWeakPerron_def {β : ℝ} : β.IsWeakPerron ↔ 1 < β ∧ β.HasConjugatesLeSelf :=
  Iff.rfl

/-- Explicit Galois-conjugate characterization of `Real.IsWeakPerron`. -/
@[simp, grind =]
theorem isWeakPerron_iff {β : ℝ} :
    β.IsWeakPerron ↔
      1 < β ∧ IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ ≤ β := by
  simp [IsWeakPerron]

/-- Every weak Perron number is strictly greater than `1`. -/
theorem IsWeakPerron.one_lt {β : ℝ} (h : β.IsWeakPerron) : 1 < β :=
  h.1

/-- Every weak Perron number is strictly positive. -/
theorem IsWeakPerron.pos {β : ℝ} (h : β.IsWeakPerron) : 0 < β :=
  zero_lt_one.trans h.one_lt

/-- Every weak Perron number satisfies `Real.HasConjugatesLeSelf`. -/
theorem IsWeakPerron.hasConjugatesLeSelf {β : ℝ} (h : β.IsWeakPerron) : β.HasConjugatesLeSelf :=
  h.2

/-- Every weak Perron number is integral over `ℤ`. -/
theorem IsWeakPerron.isIntegral {β : ℝ} (h : β.IsWeakPerron) : IsIntegral ℤ β :=
  h.hasConjugatesLeSelf.isIntegral

/-- Every complex Galois conjugate `γ ≠ β` of a weak Perron number `β` satisfies `‖γ‖ ≤ β`. -/
theorem IsWeakPerron.norm_le_self {β : ℝ} (h : β.IsWeakPerron) {γ : ℂ}
    (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) (hne : γ ≠ (β : ℂ)) : ‖γ‖ ≤ β :=
  h.hasConjugatesLeSelf.norm_le_self hγ hne

/-- Every complex Galois conjugate `γ` of a weak Perron number `β` (including `γ = β`) satisfies
`‖γ‖ ≤ β`. -/
theorem IsWeakPerron.norm_le_self_of_mem_rootSet {β : ℝ} (h : β.IsWeakPerron) {γ : ℂ}
    (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) : ‖γ‖ ≤ β := by
  by_cases hne : γ = (β : ℂ)
  · rw [hne, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.pos]
  · exact h.norm_le_self hγ hne

/-- The house of a weak Perron number equals itself. -/
theorem IsWeakPerron.house_eq_self {β : ℝ} (h : β.IsWeakPerron) : TauCeti.house β = β := by
  refine le_antisymm
    ((TauCeti.house_le_iff h.pos.le).mpr fun _ hγ ↦ h.norm_le_self_of_mem_rootSet hγ) ?_
  have hmem := ofReal_mem_rootSet_minpoly h.isIntegral.tower_top.isAlgebraic
  have hle := TauCeti.norm_le_house_of_mem_rootSet hmem
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.pos] at hle

/-- Characterization of `Real.IsWeakPerron` in terms of `TauCeti.house`. -/
theorem isWeakPerron_iff_house_le {β : ℝ} :
    β.IsWeakPerron ↔ 1 < β ∧ IsIntegral ℤ β ∧ TauCeti.house β ≤ β := by
  refine ⟨fun h ↦ ⟨h.one_lt, h.isIntegral, h.house_eq_self.le⟩, fun ⟨h1, hint, hh⟩ ↦ ?_⟩
  refine isWeakPerron_iff.mpr ⟨h1, hint, fun γ hγ _ ↦ ?_⟩
  exact (TauCeti.house_le_iff (zero_lt_one.trans h1).le).mp hh γ hγ

/-- Every Perron number is a weak Perron number. -/
theorem IsPerron.isWeakPerron {β : ℝ} (h : β.IsPerron) : β.IsWeakPerron :=
  ⟨h.one_lt, h.hasConjugatesLtSelf.hasConjugatesLeSelf⟩

/-- Every Salem number is a weak Perron number. -/
theorem IsSalem.isWeakPerron {β : ℝ} (h : β.IsSalem) : β.IsWeakPerron :=
  h.isPerron.isWeakPerron

end Real

namespace TauCeti.IsPisot

/-- Every Pisot number is a weak Perron number. -/
theorem isWeakPerron {β : ℝ} (h : TauCeti.IsPisot β) : β.IsWeakPerron :=
  h.isPerron.isWeakPerron

end TauCeti.IsPisot

namespace Real

/-- Every integer `n ≥ 2` is a weak Perron number. -/
theorem isWeakPerron_intCast {n : ℤ} (hn : 2 ≤ n) : (n : ℝ).IsWeakPerron :=
  (isPerron_intCast hn).isWeakPerron

/-- An integer cast to `ℝ` is a weak Perron number if and only if `2 ≤ n`. -/
theorem isWeakPerron_intCast_iff {n : ℤ} : (n : ℝ).IsWeakPerron ↔ 2 ≤ n :=
  ⟨fun h ↦ by exact_mod_cast h.one_lt, isWeakPerron_intCast⟩

/-- A natural number cast to `ℝ` is a weak Perron number if and only if `2 ≤ n`. -/
theorem isWeakPerron_natCast_iff {n : ℕ} : (n : ℝ).IsWeakPerron ↔ 2 ≤ n := by
  simpa using isWeakPerron_intCast_iff (n := n)

/-- The real number `2` is a weak Perron number. -/
theorem isWeakPerron_two : (2 : ℝ).IsWeakPerron :=
  isPerron_two.isWeakPerron

/-- Two weak Perron numbers with the same rational minimal polynomial are equal. -/
theorem IsWeakPerron.eq_of_minpoly_eq {β₁ β₂ : ℝ} (h₁ : β₁.IsWeakPerron) (h₂ : β₂.IsWeakPerron)
    (hmp : minpoly ℚ β₁ = minpoly ℚ β₂) : β₁ = β₂ := by
  have hle12 : β₁ ≤ β₂ := by
    have hmem : (β₁ : ℂ) ∈ (minpoly ℚ β₂).rootSet ℂ :=
      hmp ▸ ofReal_mem_rootSet_minpoly h₁.isIntegral.tower_top.isAlgebraic
    have hnorm := h₂.norm_le_self_of_mem_rootSet hmem
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h₁.pos] at hnorm
  have hle21 : β₂ ≤ β₁ := by
    have hmem : (β₂ : ℂ) ∈ (minpoly ℚ β₁).rootSet ℂ :=
      hmp.symm ▸ ofReal_mem_rootSet_minpoly h₂.isIntegral.tower_top.isAlgebraic
    have hnorm := h₁.norm_le_self_of_mem_rootSet hmem
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h₂.pos] at hnorm
  exact le_antisymm hle12 hle21

/-- Given a weak Perron number `β₁` and a real number `β₂` with the same rational minimal
polynomial, `β₂` is weak Perron if and only if `β₂ = β₁`. -/
theorem IsWeakPerron.isWeakPerron_iff_eq_of_minpoly_eq {β₁ β₂ : ℝ} (h₁ : β₁.IsWeakPerron)
    (hmp : minpoly ℚ β₁ = minpoly ℚ β₂) : β₂.IsWeakPerron ↔ β₂ = β₁ :=
  ⟨fun h₂ ↦ (h₁.eq_of_minpoly_eq h₂ hmp).symm, fun h ↦ h ▸ h₁⟩

/-- Every positive integer power of a weak Perron number is a weak Perron number. -/
theorem IsWeakPerron.pow {β : ℝ} (hβ : β.IsWeakPerron) {n : ℕ} (hn : 0 < n) :
    (β ^ n).IsWeakPerron := by
  refine isWeakPerron_iff_house_le.mpr
    ⟨one_lt_pow₀ hβ.one_lt hn.ne', hβ.isIntegral.pow n, ?_⟩
  rw [TauCeti.house_pow, hβ.house_eq_self]

/-- For a positive real number `β` and positive integer `n`, `β ^ n` is weak Perron if and only if
`β` is weak Perron. -/
theorem isWeakPerron_pow_iff {β : ℝ} (hpos : 0 < β) {n : ℕ} (hn : 0 < n) :
    (β ^ n).IsWeakPerron ↔ β.IsWeakPerron := by
  refine ⟨fun hp ↦ ?_, fun hβ ↦ hβ.pow hn⟩
  refine isWeakPerron_iff_house_le.mpr ⟨?_, hp.isIntegral.of_pow hn, ?_⟩
  · by_contra! hle
    exact absurd (pow_le_one₀ hpos.le hle (n := n)) (not_le_of_gt hp.one_lt)
  · refine le_of_pow_le_pow_left₀ hn.ne' hpos.le ?_
    rw [← TauCeti.house_pow]
    exact hp.house_eq_self.le

/-- Two positive real numbers sharing equal positive powers are simultaneously weak Perron or
neither is. -/
theorem isWeakPerron_iff_of_pow_eq_pow {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h2 : 0 < β₂)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : β₁ ^ m = β₂ ^ n) :
    β₁.IsWeakPerron ↔ β₂.IsWeakPerron := by
  rw [← isWeakPerron_pow_iff h1 hm, hp, isWeakPerron_pow_iff h2 hn]

end Real

end WeakPerronDefs

section LindsTheorem

namespace Real

/-- **Lind's Theorem (forward direction)**: every weak Perron number has a positive integer power
that is a (strong) Perron number. -/
theorem IsWeakPerron.exists_pow_isPerron {β : ℝ} (hβ : β.IsWeakPerron) :
    ∃ n : ℕ, 0 < n ∧ (β ^ n).IsPerron := by
  classical
  have hβ_int : IsIntegral ℤ β := hβ.isIntegral
  have hβ_q : IsIntegral ℚ β := hβ_int.tower_top
  let p : ℚ[X] := minpoly ℚ β
  have hp_irr : Irreducible p := minpoly.irreducible hβ_q
  have hp_sep : p.Separable := hp_irr.separable
  have hp_ne : p ≠ 0 := minpoly.ne_zero hβ_q
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (p.rootSet ℂ : Set ℂ)
  have hsplit : p.IsSplittingField ℚ E :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfd : FiniteDimensional ℚ E := IsSplittingField.finiteDimensional E p
  have hgal : IsGalois ℚ E := IsGalois.of_separable_splitting_field hp_sep
  let R : Finset ℂ := (p.aroots ℂ).toFinset
  have hR_mem : ∀ {z : ℂ}, z ∈ R ↔ z ∈ p.rootSet ℂ := fun {z} ↦ by
    simp [R, rootSet_def]
  have hR_sub : ∀ {z : ℂ}, z ∈ R → z ∈ E := fun hz ↦
    IntermediateField.subset_adjoin ℚ (p.rootSet ℂ : Set ℂ) (hR_mem.mp hz)
  let S : Finset ℂ := R.filter (fun α ↦ ‖α‖ = β)
  have hβ_mem_R : (β : ℂ) ∈ R := hR_mem.mpr (ofReal_mem_rootSet_minpoly hβ_q.isAlgebraic)
  have hβ_mem_S : (β : ℂ) ∈ S := by
    refine Finset.mem_filter.mpr ⟨hβ_mem_R, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ.pos]
  let m : ℕ := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨(β : ℂ), hβ_mem_S⟩
  let a₀ : ℂ := ∏ α ∈ S, α
  have ha₀_mem : a₀ ∈ E := E.prod_mem fun α hα ↦ hR_sub (Finset.mem_filter.mp hα).1
  let a₀E : E := ⟨a₀, ha₀_mem⟩
  let βE : E := ⟨(β : ℂ), hR_sub hβ_mem_R⟩
  have ha₀_conj : ∏ α ∈ S, starRingEnd ℂ α = a₀ := by
    refine Finset.prod_bij (fun α _ ↦ starRingEnd ℂ α) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro α hα
      have hαR := (Finset.mem_filter.mp hα).1
      have hαN := (Finset.mem_filter.mp hα).2
      refine Finset.mem_filter.mpr
        ⟨hR_mem.mpr (starRingEnd_mem_rootSet_minpoly (hR_mem.mp hαR)), ?_⟩
      simpa using hαN
    · intro α₁ _ α₂ _ h
      exact (starRingEnd ℂ).injective h
    · intro α hα
      have hαR := (Finset.mem_filter.mp hα).1
      have hαN := (Finset.mem_filter.mp hα).2
      refine ⟨starRingEnd ℂ α, Finset.mem_filter.mpr
        ⟨hR_mem.mpr (starRingEnd_mem_rootSet_minpoly (hR_mem.mp hαR)), by simpa using hαN⟩, ?_⟩
      simp
  have ha₀_sq_ℂ : a₀ ^ 2 = (β : ℂ) ^ (2 * m) := by
    calc a₀ ^ 2 = (∏ α ∈ S, α) * (∏ α ∈ S, starRingEnd ℂ α) := by rw [sq, ha₀_conj]
      _ = ∏ α ∈ S, (α * starRingEnd ℂ α) := by rw [← Finset.prod_mul_distrib]
      _ = ∏ _α ∈ S, ((β : ℂ) ^ 2) := by
          refine Finset.prod_congr rfl fun α hα ↦ ?_
          have hnorm : ‖α‖ = β := (Finset.mem_filter.mp hα).2
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
          norm_cast
      _ = (β : ℂ) ^ (2 * m) := by
          rw [Finset.prod_const, ← pow_mul]
  have ha₀_sq_E : a₀E ^ 2 = βE ^ (2 * m) :=
    Subtype.ext (by simpa [a₀E, βE] using ha₀_sq_ℂ)
  have hS_pow : ∀ γ ∈ S, γ ^ (2 * m) = (β : ℂ) ^ (2 * m) := by
    intro γ hγ
    have hγR : γ ∈ R := (Finset.mem_filter.mp hγ).1
    have hγE_mem : γ ∈ E := hR_sub hγR
    let γE : E := ⟨γ, hγE_mem⟩
    have hmin_βE : minpoly ℚ βE = p := by
      rw [← minpoly.algHom_eq E.val E.val.injective βE]
      exact minpoly_rat_ofReal β
    have hmin_γE : minpoly ℚ γE = p := by
      rw [← minpoly.algHom_eq E.val E.val.injective γE]
      exact (minpoly.eq_of_irreducible_of_monic hp_irr
        (aeval_eq_zero_of_mem_rootSet (hR_mem.mp hγR)) (minpoly.monic hβ_q)).symm
    obtain ⟨σ, hσβ⟩ :=
      (Normal.minpoly_eq_iff_mem_orbit (E := E)).mp (hmin_γE.trans hmin_βE.symm)
    change σ βE = γE at hσβ
    have hσ_mem_R : ∀ (x : E), (x : ℂ) ∈ R → ((σ x : E) : ℂ) ∈ R := by
      intro x hx
      have hx0 : aeval x p = 0 := (algebraMap E ℂ).injective <| by
        rw [map_zero, ← aeval_algebraMap_apply ℂ x p, IntermediateField.algebraMap_apply]
        exact aeval_eq_zero_of_mem_rootSet (hR_mem.mp hx)
      have hσx0 : aeval ((σ x : E) : ℂ) p = 0 := by
        rw [← E.coe_val, aeval_algHom_apply]
        have h1 : aeval (σ x) p = 0 := by rw [aeval_algHom_apply, hx0, map_zero]
        rw [h1, map_zero]
      exact hR_mem.mpr ((mem_rootSet_of_ne hp_ne).mpr hσx0)
    have hσ_mem_S : ∀ (α : ℂ) (hα : α ∈ S),
        ((σ ⟨α, hR_sub (Finset.mem_filter.mp hα).1⟩ : E) : ℂ) ∈ S := by
      intro α hα
      have hαR := (Finset.mem_filter.mp hα).1
      have hαN := (Finset.mem_filter.mp hα).2
      let αE : E := ⟨α, hR_sub hαR⟩
      let α' : ℂ := starRingEnd ℂ α
      have hα'R : α' ∈ R := hR_mem.mpr (starRingEnd_mem_rootSet_minpoly (hR_mem.mp hαR))
      let α'E : E := ⟨α', hR_sub hα'R⟩
      have hmul_ℂ : α * α' = (β : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hαN]; norm_cast
      have hmul_E : αE * α'E = βE ^ 2 :=
        Subtype.ext (by simpa [αE, α'E, βE] using hmul_ℂ)
      have hσ_mul : (σ αE : E) * (σ α'E : E) = γE ^ 2 := by
        have := congrArg σ hmul_E
        simpa [map_mul, map_pow, hσβ] using this
      have hσ_mul_ℂ : ((σ αE : E) : ℂ) * ((σ α'E : E) : ℂ) = γ ^ 2 :=
        congrArg Subtype.val hσ_mul
      have hσ_norm_mul : ‖((σ αE : E) : ℂ)‖ * ‖((σ α'E : E) : ℂ)‖ = β ^ 2 := by
        rw [← norm_mul, hσ_mul_ℂ, norm_pow, (Finset.mem_filter.mp hγ).2]
      have h1R := hσ_mem_R αE hαR
      have h2R := hσ_mem_R α'E hα'R
      have h1_le : ‖((σ αE : E) : ℂ)‖ ≤ β := hβ.norm_le_self_of_mem_rootSet (hR_mem.mp h1R)
      have h2_le : ‖((σ α'E : E) : ℂ)‖ ≤ β := hβ.norm_le_self_of_mem_rootSet (hR_mem.mp h2R)
      have h1_eq : ‖((σ αE : E) : ℂ)‖ = β := by
        by_contra hne
        have h1_lt : ‖((σ αE : E) : ℂ)‖ < β := lt_of_le_of_ne h1_le hne
        nlinarith [norm_nonneg ((σ αE : E) : ℂ), norm_nonneg ((σ α'E : E) : ℂ), hβ.pos]
      exact Finset.mem_filter.mpr ⟨h1R, h1_eq⟩
    have hσ_a₀_ℂ : ((σ a₀E : E) : ℂ) = a₀ := by
      have ha₀E_prod : a₀E = ∏ α ∈ S.attach, ⟨α.1, hR_sub (Finset.mem_filter.mp α.2).1⟩ := by
        apply Subtype.ext
        push_cast [a₀E, a₀]
        exact (Finset.prod_attach S (fun z : ℂ ↦ z)).symm
      rw [ha₀E_prod, map_prod]
      push_cast
      have hinj : ∀ a₁ ∈ S.attach, ∀ a₂ ∈ S.attach,
          ((σ ⟨a₁.1, hR_sub (Finset.mem_filter.mp a₁.2).1⟩ : E) : ℂ) =
          ((σ ⟨a₂.1, hR_sub (Finset.mem_filter.mp a₂.2).1⟩ : E) : ℂ) → a₁ = a₂ := by
        intro a₁ _ a₂ _ h
        apply Subtype.ext
        exact congrArg (fun z : E ↦ (z : ℂ)) (σ.injective (Subtype.ext h))
      have hcard_eq : (S.attach.image fun a : S ↦
          ((σ ⟨a.1, hR_sub (Finset.mem_filter.mp a.2).1⟩ : E) : ℂ)).card = S.card := by
        rw [Finset.card_image_of_injOn (fun a₁ ha₁ a₂ ha₂ h ↦ hinj a₁ ha₁ a₂ ha₂ h)]
        exact Finset.card_attach
      have himg_sub : (S.attach.image fun a : S ↦
          ((σ ⟨a.1, hR_sub (Finset.mem_filter.mp a.2).1⟩ : E) : ℂ)) ⊆ S := by
        intro z hz
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        exact hσ_mem_S a.1 a.2
      have himg_eq : (S.attach.image fun a : S ↦
          ((σ ⟨a.1, hR_sub (Finset.mem_filter.mp a.2).1⟩ : E) : ℂ)) = S :=
        Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
      calc ∏ a ∈ S.attach, ((σ ⟨a.1, hR_sub (Finset.mem_filter.mp a.2).1⟩ : E) : ℂ)
          = ∏ z ∈ S.attach.image (fun a : S ↦
              ((σ ⟨a.1, hR_sub (Finset.mem_filter.mp a.2).1⟩ : E) : ℂ)), z := by
            symm
            exact Finset.prod_image (fun a₁ ha₁ a₂ ha₂ h ↦ hinj a₁ ha₁ a₂ ha₂ h)
        _ = ∏ z ∈ S, z := by rw [himg_eq]
        _ = a₀ := rfl
    have hσ_a₀ : σ a₀E = a₀E := Subtype.ext hσ_a₀_ℂ
    have hγ_pow_E : γE ^ (2 * m) = βE ^ (2 * m) := by
      calc γE ^ (2 * m) = (σ βE) ^ (2 * m) := by rw [hσβ]
        _ = σ (βE ^ (2 * m)) := (map_pow σ βE (2 * m)).symm
        _ = σ (a₀E ^ 2) := by rw [ha₀_sq_E]
        _ = (σ a₀E) ^ 2 := map_pow σ a₀E 2
        _ = a₀E ^ 2 := by rw [hσ_a₀]
        _ = βE ^ (2 * m) := ha₀_sq_E
    exact congrArg Subtype.val hγ_pow_E
  let N : ℕ := 2 * m
  have hN_pos : 0 < N := by omega
  refine ⟨N, hN_pos, ?_⟩
  refine isPerron_iff.mpr ⟨one_lt_pow₀ hβ.one_lt hN_pos.ne', hβ_int.pow N, ?_⟩
  let R_E : Finset E := (p.aroots E).toFinset
  let PE : E[X] := ∏ x ∈ R_E, (X - C (x ^ N))
  have hPE_inv : ∀ τ : Gal(E/ℚ), PE.map τ.toRingHom = PE := by
    intro τ
    simp only [PE, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_bij (fun x _ ↦ τ x) ?_ ?_ ?_ (fun _ _ ↦ by simp)
    · intro x hx
      rw [Multiset.mem_toFinset, mem_aroots] at hx ⊢
      refine ⟨hx.1, ?_⟩
      simpa [aeval_algHom_apply] using congrArg τ hx.2
    · intro x₁ _ x₂ _ h
      exact τ.injective h
    · intro y hy
      refine ⟨τ.symm y, ?_, τ.apply_symm_apply y⟩
      rw [Multiset.mem_toFinset, mem_aroots] at hy ⊢
      refine ⟨hy.1, ?_⟩
      simpa [aeval_algHom_apply] using congrArg τ.symm hy.2
  have hPE_lifts : PE ∈ lifts (algebraMap ℚ E) := by
    refine (lifts_iff_coeff_lifts PE).mpr fun i ↦ ?_
    refine (IsGalois.mem_range_algebraMap_iff_fixed (PE.coeff i)).mpr fun τ ↦ ?_
    calc τ (PE.coeff i)
        = (PE.map τ.toRingHom).coeff i := (coeff_map τ.toRingHom i).symm
      _ = PE.coeff i := by rw [hPE_inv τ]
  obtain ⟨Q, hQ⟩ := hPE_lifts
  change Q.map (algebraMap ℚ E) = PE at hQ
  have hβE_mem_RE : βE ∈ R_E := by
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨hp_ne, (algebraMap E ℂ).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply ℂ βE p, IntermediateField.algebraMap_apply]
    exact aeval_eq_zero_of_mem_rootSet (hR_mem.mp hβ_mem_R)
  have hQ_aeval : aeval (βE ^ N) Q = 0 := by
    rw [aeval_def, ← eval_map, hQ]
    simp only [PE, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero hβE_mem_RE (sub_self _)
  have hmin_pow_eq : minpoly ℚ (β ^ N) = minpoly ℚ (βE ^ N) := by
    have h1 : minpoly ℚ (algebraMap E ℂ (βE ^ N)) = minpoly ℚ (βE ^ N) :=
      minpoly.algebraMap_eq (algebraMap E ℂ).injective (βE ^ N)
    rw [IntermediateField.algebraMap_apply, IntermediateField.coe_pow] at h1
    have h2 : ((βE : ℂ) ^ N) = ((β ^ N : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, minpoly_rat_ofReal] at h1
    exact h1
  have hdvd : minpoly ℚ (β ^ N) ∣ Q := by
    rw [hmin_pow_eq]
    exact minpoly.dvd ℚ (βE ^ N) hQ_aeval
  intro δ hδ hne
  have hδQ : aeval δ Q = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (aeval_eq_zero_of_mem_rootSet hδ)
  have hPE_C : Q.map (algebraMap ℚ ℂ) = ∏ x ∈ R_E, (X - C ((x : ℂ) ^ N)) := by
    have hcomp : algebraMap ℚ ℂ = (algebraMap E ℂ).comp (algebraMap ℚ E) :=
      (IsScalarTower.algebraMap_eq ℚ E ℂ).symm
    rw [hcomp, ← map_map, hQ]
    simp only [PE, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      IntermediateField.algebraMap_apply, IntermediateField.coe_pow]
  have hprod_δ : ∏ x ∈ R_E, (δ - (x : ℂ) ^ N) = 0 := by
    have h1 : eval δ (Q.map (algebraMap ℚ ℂ)) = 0 := by rwa [eval_map, ← aeval_def]
    rw [hPE_C, eval_prod] at h1
    simpa [eval_sub, eval_X, eval_C] using h1
  obtain ⟨x, hx, hxδ⟩ := Finset.prod_eq_zero_iff.mp hprod_δ
  have hδ_eq : δ = (x : ℂ) ^ N := sub_eq_zero.mp hxδ
  have hx_root : (x : ℂ) ∈ p.rootSet ℂ := by
    rw [Multiset.mem_toFinset, mem_aroots] at hx
    refine (mem_rootSet_of_ne hp_ne).mpr ?_
    rw [← E.coe_val, aeval_algHom_apply, hx.2, map_zero]
  have hx_le : ‖(x : ℂ)‖ ≤ β := hβ.norm_le_self_of_mem_rootSet hx_root
  have hx_lt : ‖(x : ℂ)‖ < β := by
    refine lt_of_le_of_ne hx_le fun heq ↦ hne ?_
    have hxS : (x : ℂ) ∈ S := Finset.mem_filter.mpr ⟨hR_mem.mpr hx_root, heq⟩
    rw [hδ_eq, hS_pow (x : ℂ) hxS]
    push_cast
    rfl
  rw [hδ_eq, norm_pow]
  exact pow_lt_pow_left₀ hx_lt (norm_nonneg _) hN_pos.ne'

/-- **Lind's Theorem (converse direction)**: if `β > 0` is an algebraic integer whose `n`-th power
(`n > 0`) is a Perron number, then `β` is a weak Perron number. -/
theorem isWeakPerron_of_pow_isPerron {β : ℝ} (hpos : 0 < β) (hint : IsIntegral ℤ β)
    {n : ℕ} (hn : 0 < n) (hp : (β ^ n).IsPerron) : β.IsWeakPerron := by
  refine isWeakPerron_iff_house_le.mpr ⟨?_, hint, ?_⟩
  · by_contra! hle
    exact absurd (pow_le_one₀ hpos.le hle (n := n)) (not_le_of_gt hp.one_lt)
  · refine le_of_pow_le_pow_left₀ hn.ne' hpos.le ?_
    rw [← TauCeti.house_pow]
    exact hp.isWeakPerron.house_eq_self.le

/-- **Lind's Theorem**: a positive real number `β` is a weak Perron number if and only if some
positive integer power `β ^ n` (`0 < n`) is a Perron number. -/
theorem isWeakPerron_iff_exists_pow_isPerron {β : ℝ} (hpos : 0 < β) :
    β.IsWeakPerron ↔ ∃ n : ℕ, 0 < n ∧ (β ^ n).IsPerron :=
  ⟨fun h ↦ h.exists_pow_isPerron,
    fun ⟨_, hn, hp⟩ ↦ isWeakPerron_of_pow_isPerron hpos (hp.isIntegral.of_pow hn) hn hp⟩

end Real

end LindsTheorem

section WitnessesAndSharpness

namespace Real

private lemma minpoly_int_eq_of_irrational_of_natDegree_two {β : ℝ} (hβ : Irrational β)
    {p : ℤ[X]} (hp_monic : p.Monic) (hp_deg : p.natDegree = 2) (hp_aeval : aeval β p = 0) :
    IsIntegral ℤ β ∧ minpoly ℤ β = p := by
  have hint : IsIntegral ℤ β := ⟨p, hp_monic, hp_aeval⟩
  have h2 : 2 ≤ (minpoly ℚ β).natDegree :=
    (minpoly.two_le_natDegree_iff (hint.tower_top (A := ℚ))).mpr hβ
  rw [hint.natDegree_minpoly_rat_eq] at h2
  have hdvd : minpoly ℤ β ∣ p := minpoly.isIntegrallyClosed_dvd hint hp_aeval
  exact ⟨hint, (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hint) hp_monic hdvd (hp_deg ▸ h2)).symm⟩

private lemma minpoly_int_sqrt_two : minpoly ℤ (Real.sqrt 2) = X ^ 2 - 2 := by
  have haeval : aeval (Real.sqrt 2) (X ^ 2 - 2 : ℤ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_ofNat]
    rw [Real.sq_sqrt zero_le_two]
    norm_num
  exact (minpoly_int_eq_of_irrational_of_natDegree_two irrational_sqrt_two
    (by monicity!) (by compute_degree!) haeval).2

/-- The algebraic integer `√2` is a weak Perron number. -/
theorem isWeakPerron_sqrt_two : (Real.sqrt 2).IsWeakPerron := by
  have hint : IsIntegral ℤ (Real.sqrt 2) :=
    ⟨X ^ 2 - 2, by monicity!, by simp [Real.sq_sqrt zero_le_two]⟩
  refine isWeakPerron_iff.mpr ⟨Real.one_lt_sqrt_two, hint, fun γ hγ hne ↦ ?_⟩
  rw [hint.rootSet_minpoly_rat_eq, minpoly_int_sqrt_two, Monic.mem_rootSet (by monicity!),
    ← eval_map_algebraMap] at hγ
  have hmap : (X ^ 2 - 2 : ℤ[X]).map (algebraMap ℤ ℂ) =
      (X - C (Real.sqrt 2 : ℂ)) * (X + C (Real.sqrt 2 : ℂ)) := by
    have hsq : C (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
      simp [Polynomial.C_ofNat]
    have hmul : (X - C (Real.sqrt 2 : ℂ)) * (X + C (Real.sqrt 2 : ℂ)) =
        X ^ 2 - C (Real.sqrt 2 : ℂ) ^ 2 := by ring
    rw [hmul, hsq]
    simp
  rw [hmap] at hγ
  simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg] at hγ
  rcases hγ with rfl | rfl
  · exact (hne rfl).elim
  · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]

/-- The algebraic integer `√2` is not a (strong) Perron number, since its conjugate `-√2` has
modulus equal to `√2`. -/
theorem not_isPerron_sqrt_two : ¬ (Real.sqrt 2).IsPerron := by
  intro hp
  have hint := hp.isIntegral
  have hroot : (-(Real.sqrt 2 : ℝ) : ℂ) ∈ (minpoly ℚ (Real.sqrt 2)).rootSet ℂ := by
    rw [hint.rootSet_minpoly_rat_eq, minpoly_int_sqrt_two, Monic.mem_rootSet (by monicity!),
      ← eval_map_algebraMap]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
      eval_sub, eval_pow, eval_X, eval_ofNat, neg_sq]
    norm_cast
    rw [Real.sq_sqrt zero_le_two]
    norm_num
  have hne : (-(Real.sqrt 2 : ℝ) : ℂ) ≠ (Real.sqrt 2 : ℂ) := by
    intro h
    have h0 : (-(Real.sqrt 2 : ℝ)) = Real.sqrt 2 := Complex.ofReal_injective (by simpa using h)
    linarith [Real.one_lt_sqrt_two]
  have hlt := hp.norm_lt_self hroot hne
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)] at hlt
  exact lt_irrefl _ hlt

/-- `0` is not a weak Perron number. -/
theorem not_isWeakPerron_zero : ¬ (0 : ℝ).IsWeakPerron :=
  fun h ↦ by linarith [h.one_lt]

/-- `1` is not a weak Perron number. -/
theorem not_isWeakPerron_one : ¬ (1 : ℝ).IsWeakPerron :=
  fun h ↦ lt_irrefl 1 h.one_lt

/-- `-2` is not a weak Perron number. -/
theorem not_isWeakPerron_neg_two : ¬ (-2 : ℝ).IsWeakPerron :=
  fun h ↦ by linarith [h.one_lt]

/-- `(-2 : ℝ) ^ 2` (`= 4`) is a Perron number, demonstrating that `0 < β` in Lind's theorem is
sharp (cannot be omitted since `-2` is not weak Perron). -/
theorem isPerron_neg_two_sq : ((-2 : ℝ) ^ 2).IsPerron := by
  have h : ((-2 : ℝ) ^ 2) = ((4 : ℤ) : ℝ) := by norm_num
  rw [h]
  exact isPerron_intCast (by decide)

end Real

end WitnessesAndSharpness

section EvenLemma

namespace NumberField.RingOfIntegers

/-- For any number field `K`, the quotient `𝓞 K ⧸ (2)` is finite. -/
theorem finite_quotient_ideal_two (K : Type*) [Field K] [NumberField K] :
    Finite (𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) := by
  refine Ring.HasFiniteQuotients.finiteQuotient (I := Ideal.span {(2 : 𝓞 K)}) ?_
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact two_ne_zero

/-- **Even Lemma**: for any algebraic integer `α : 𝓞 K` in a number field `K`, there exist
positive integers `0 < n₀ < n` such that `α ^ n - α ^ n₀ ∈ 2 * 𝓞 K`. -/
theorem exists_pow_sub_pow_mem_two_mul {K : Type*} [Field K] [NumberField K] (α : 𝓞 K) :
    ∃ n n₀ : ℕ, 0 < n₀ ∧ n₀ < n ∧ ∃ c : 𝓞 K, α ^ n - α ^ n₀ = 2 * c := by
  have hfin : Finite (𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) := finite_quotient_ideal_two K
  let f : ℕ → 𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)} :=
    fun k ↦ Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 K)}) (α ^ (k + 1))
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hpair : ∃ a b : ℕ, a < b ∧ f b = f a := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heq.symm⟩
    · exact ⟨j, i, h, heq⟩
  obtain ⟨i₀, j₀, hlt, heq'⟩ := hpair
  refine ⟨j₀ + 1, i₀ + 1, Nat.succ_pos i₀, Nat.succ_lt_succ hlt, ?_⟩
  have hmem : α ^ (j₀ + 1) - α ^ (i₀ + 1) ∈ Ideal.span {(2 : 𝓞 K)} :=
    Ideal.Quotient.eq.mp heq'
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨c, hc⟩

/-- If `β : L` is integral over `ℤ`, then the canonical generator of `K⟮β⟯` is integral over `ℤ`
inside `K⟮β⟯`. -/
theorem isIntegral_adjoinSimple_gen {K L : Type*} [Field K] [Field L] [Algebra K L]
    {β : L} (hβ : IsIntegral ℤ β) : IsIntegral ℤ (IntermediateField.AdjoinSimple.gen K β) := by
  refine (isIntegral_algebraMap_iff (B := L)).mp ?_
  rw [IntermediateField.AdjoinSimple.algebraMap_gen]
  exact hβ

/-- Specialization of the Even Lemma (`exists_pow_sub_pow_mem_two_mul`) to any real algebraic
integer `β : ℝ` inside `𝓞 ℚ⟮β⟯`. -/
theorem exists_pow_sub_pow_mem_two_mul_adjoin {β : ℝ} (hβ : IsIntegral ℤ β) :
    ∃ n n₀ : ℕ, 0 < n₀ ∧ n₀ < n ∧ ∃ c : 𝓞 ℚ⟮β⟯,
      (⟨IntermediateField.AdjoinSimple.gen ℚ β,
        isIntegral_adjoinSimple_gen hβ⟩ : 𝓞 ℚ⟮β⟯) ^ n -
        (⟨IntermediateField.AdjoinSimple.gen ℚ β,
          isIntegral_adjoinSimple_gen hβ⟩ : 𝓞 ℚ⟮β⟯) ^ n₀ = (2 : 𝓞 ℚ⟮β⟯) * c := by
  have hfd : FiniteDimensional ℚ ℚ⟮β⟯ :=
    IntermediateField.adjoin.finiteDimensional (hβ.tower_top (A := ℚ))
  have hnf : NumberField ℚ⟮β⟯ := {}
  exact exists_pow_sub_pow_mem_two_mul
    (⟨IntermediateField.AdjoinSimple.gen ℚ β, isIntegral_adjoinSimple_gen hβ⟩ : 𝓞 ℚ⟮β⟯)

end NumberField.RingOfIntegers

namespace Real

/-- The quadratic Perron algebraic integer `(3 + √17) / 2`, showing that `0 < n₀` cannot be
relaxed to `n₀ = 0` in the Even Lemma. -/
noncomputable def evenCongruenceCounterexample : ℝ :=
  (3 + Real.sqrt 17) / 2

/-- Definitional expansion of `Real.evenCongruenceCounterexample`. -/
theorem evenCongruenceCounterexample_def :
    evenCongruenceCounterexample = (3 + Real.sqrt 17) / 2 :=
  rfl

private lemma irrational_evenCongruenceCounterexample :
    Irrational evenCongruenceCounterexample := by
  have h17 : Irrational (Real.sqrt 17) :=
    (by decide : Nat.Prime 17).irrational_sqrt
  have h := (h17.div_ratCast (by norm_num : (2 : ℚ) ≠ 0)).ratCast_add (3 / 2 : ℚ)
  convert h using 1
  rw [evenCongruenceCounterexample_def]
  push_cast
  ring

private lemma evenCongruenceCounterexample_sq :
    evenCongruenceCounterexample ^ 2 = 3 * evenCongruenceCounterexample + 2 := by
  rw [evenCongruenceCounterexample_def]
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  linear_combination hsq / 4

private lemma aeval_evenCongruenceCounterexample :
    aeval evenCongruenceCounterexample (X ^ 2 - 3 * X - 2 : ℤ[X]) = 0 := by
  simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  linarith [evenCongruenceCounterexample_sq]

/-- `Real.evenCongruenceCounterexample = (3 + √17) / 2` is an algebraic integer. -/
theorem isIntegral_evenCongruenceCounterexample : IsIntegral ℤ evenCongruenceCounterexample :=
  ⟨X ^ 2 - 3 * X - 2, by monicity!, aeval_evenCongruenceCounterexample⟩

/-- The minimal polynomial of `Real.evenCongruenceCounterexample = (3 + √17) / 2` over `ℤ` is
`X ^ 2 - 3 * X - 2`. -/
theorem minpoly_int_evenCongruenceCounterexample :
    minpoly ℤ evenCongruenceCounterexample = X ^ 2 - 3 * X - 2 :=
  (minpoly_int_eq_of_irrational_of_natDegree_two irrational_evenCongruenceCounterexample
    (by monicity!) (by compute_degree!) aeval_evenCongruenceCounterexample).2

/-- `Real.evenCongruenceCounterexample = (3 + √17) / 2` is a Perron number. -/
theorem isPerron_evenCongruenceCounterexample : evenCongruenceCounterexample.IsPerron := by
  have hsq17_gt : 4 < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq17_lt : Real.sqrt 17 < 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hβ_gt : 1 < evenCongruenceCounterexample := by
    rw [evenCongruenceCounterexample_def]; linarith
  refine Real.isPerron_iff.mpr ⟨hβ_gt, isIntegral_evenCongruenceCounterexample, fun γ hγ hne ↦ ?_⟩
  rw [isIntegral_evenCongruenceCounterexample.rootSet_minpoly_rat_eq,
    minpoly_int_evenCongruenceCounterexample, Monic.mem_rootSet (by monicity!),
    ← eval_map_algebraMap] at hγ
  let lam' : ℝ := (3 - Real.sqrt 17) / 2
  have hsum : evenCongruenceCounterexample + lam' = 3 := by
    rw [evenCongruenceCounterexample_def]; ring
  have hprod : evenCongruenceCounterexample * lam' = -2 := by
    rw [evenCongruenceCounterexample_def]
    have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    linear_combination -hsq / 4
  have hmap : (X ^ 2 - 3 * X - 2 : ℤ[X]).map (algebraMap ℤ ℂ) =
      (X - C (evenCongruenceCounterexample : ℂ)) * (X - C (lam' : ℂ)) := by
    have hs : C (evenCongruenceCounterexample : ℂ) + C (lam' : ℂ) = 3 := by
      rw [← map_add, ← Complex.ofReal_add, hsum]; simp [Polynomial.C_ofNat]
    have hp : C (evenCongruenceCounterexample : ℂ) * C (lam' : ℂ) = -2 := by
      rw [← map_mul, ← Complex.ofReal_mul, hprod]
      simp [Complex.ofReal_neg, Polynomial.C_ofNat]
    have hmul : (X - C (evenCongruenceCounterexample : ℂ)) * (X - C (lam' : ℂ)) =
        X ^ 2 - (C (evenCongruenceCounterexample : ℂ) + C (lam' : ℂ)) * X +
          C (evenCongruenceCounterexample : ℂ) * C (lam' : ℂ) := by ring
    rw [hmul, hs, hp]
    simp
    ring
  rw [hmap] at hγ
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hγ
  rcases hγ with rfl | rfl
  · exact (hne rfl).elim
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by dsimp [lam']; linarith, by dsimp [lam']; linarith⟩

/-- In `𝓞 ℚ⟮(3 + √17) / 2⟯`, no positive power `λ ^ n` (`0 < n`) satisfies
`λ ^ n - 1 ∈ 2 * 𝓞 ℚ⟮λ⟯`, disproving the `n₀ = 0` version of the Even Lemma. -/
theorem not_exists_pow_sub_one_eq_two_mul_evenCongruenceCounterexample (n : ℕ) (hn : 0 < n) :
    ¬ ∃ c : 𝓞 ℚ⟮evenCongruenceCounterexample⟯,
      (⟨IntermediateField.AdjoinSimple.gen ℚ evenCongruenceCounterexample,
        NumberField.RingOfIntegers.isIntegral_adjoinSimple_gen
          isIntegral_evenCongruenceCounterexample⟩ :
        𝓞 ℚ⟮evenCongruenceCounterexample⟯) ^ n - 1 =
        (2 : 𝓞 ℚ⟮evenCongruenceCounterexample⟯) * c := by
  let lam0 : 𝓞 ℚ⟮evenCongruenceCounterexample⟯ :=
    ⟨IntermediateField.AdjoinSimple.gen ℚ evenCongruenceCounterexample,
      NumberField.RingOfIntegers.isIntegral_adjoinSimple_gen
        isIntegral_evenCongruenceCounterexample⟩
  let φ : 𝓞 ℚ⟮evenCongruenceCounterexample⟯ →+* ℝ :=
    (algebraMap ℚ⟮evenCongruenceCounterexample⟯ ℝ).comp
      (algebraMap (𝓞 ℚ⟮evenCongruenceCounterexample⟯) ℚ⟮evenCongruenceCounterexample⟯)
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    NumberField.RingOfIntegers.ext <| Subtype.ext <| by
      simpa [φ, NumberField.RingOfIntegers.coe_eq_algebraMap] using hab
  have hφ_lam0 : φ lam0 = evenCongruenceCounterexample := by
    change algebraMap ℚ⟮evenCongruenceCounterexample⟯ ℝ
      (algebraMap (𝓞 ℚ⟮evenCongruenceCounterexample⟯) ℚ⟮evenCongruenceCounterexample⟯ lam0) =
      evenCongruenceCounterexample
    have hlam0_val :
        algebraMap (𝓞 ℚ⟮evenCongruenceCounterexample⟯) ℚ⟮evenCongruenceCounterexample⟯ lam0 =
          IntermediateField.AdjoinSimple.gen ℚ evenCongruenceCounterexample := rfl
    rw [hlam0_val, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hlam0_sq : lam0 ^ 2 = 3 * lam0 + 2 := by
    apply hφ_inj
    rw [map_pow, map_add, map_mul, map_ofNat, map_ofNat, hφ_lam0]
    exact evenCongruenceCounterexample_sq
  have hpow_congr :
      ∀ k : ℕ, ∃ d : 𝓞 ℚ⟮evenCongruenceCounterexample⟯, lam0 ^ (k + 1) = lam0 + 2 * d := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨lam0 + 1 + lam0 * d, ?_⟩
      calc lam0 ^ (k + 1 + 1) = lam0 ^ (k + 1) * lam0 := pow_succ lam0 (k + 1)
        _ = (lam0 + 2 * d) * lam0 := by rw [hd]
        _ = lam0 ^ 2 + 2 * (lam0 * d) := by ring
        _ = (3 * lam0 + 2) + 2 * (lam0 * d) := by rw [hlam0_sq]
        _ = lam0 + 2 * (lam0 + 1 + lam0 * d) := by ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨d, hd⟩ := hpow_congr k
  rintro ⟨c, hc⟩
  have hdiff : lam0 - 1 = (2 : 𝓞 ℚ⟮evenCongruenceCounterexample⟯) * (c - d) := by
    change lam0 ^ (k + 1) - 1 = (2 : 𝓞 ℚ⟮evenCongruenceCounterexample⟯) * c at hc
    calc lam0 - 1 = (lam0 ^ (k + 1) - 1) - (lam0 ^ (k + 1) - lam0) := by ring
      _ = 2 * c - 2 * d := by rw [hc, hd]; ring
      _ = (2 : 𝓞 ℚ⟮evenCongruenceCounterexample⟯) * (c - d) := by ring
  let u : 𝓞 ℚ⟮evenCongruenceCounterexample⟯ := c - d
  let μ : ℝ := ((u : ℚ⟮evenCongruenceCounterexample⟯) : ℝ)
  have hμ_int : IsIntegral ℤ μ := by
    have hu_int : IsIntegral ℤ (u : ℚ⟮evenCongruenceCounterexample⟯) := u.2
    exact hu_int.algebraMap
  have hμ_eq : 2 * μ = evenCongruenceCounterexample - 1 := by
    have hval := congrArg φ hdiff
    rw [map_sub, map_one, map_mul, map_ofNat, hφ_lam0] at hval
    have hφ_u : φ (c - d) = μ := rfl
    rw [hφ_u] at hval
    exact hval.symm
  have hμ_irr : Irrational μ := by
    intro ⟨q, hq⟩
    apply irrational_evenCongruenceCounterexample
    refine ⟨2 * q + 1, ?_⟩
    push_cast [hq]
    linarith [hμ_eq]
  let Q : ℚ[X] := X ^ 2 - C (1 / 2 : ℚ) * X - 1
  have hQ_monic : Q.Monic := by dsimp [Q]; monicity!
  have hQ_deg : Q.natDegree = 2 := by dsimp [Q]; compute_degree!
  have hQ_aeval : aeval μ Q = 0 := by
    have hlam_eq : evenCongruenceCounterexample = 2 * μ + 1 := by linarith [hμ_eq]
    have hsq := evenCongruenceCounterexample_sq
    rw [hlam_eq] at hsq
    simp only [Q, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one, eq_ratCast]
    norm_num
    linarith
  have hdvd : minpoly ℚ μ ∣ Q := minpoly.dvd ℚ μ hQ_aeval
  have h2_deg : 2 ≤ (minpoly ℚ μ).natDegree :=
    (minpoly.two_le_natDegree_iff (hμ_int.tower_top (A := ℚ))).mpr hμ_irr
  have hmin_eq : minpoly ℚ μ = Q :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (hμ_int.tower_top (A := ℚ))) hQ_monic hdvd (hQ_deg ▸ h2_deg)).symm
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hμ_int] at hmin_eq
  have hcoeff := congrArg (fun f : ℚ[X] ↦ f.coeff 1) hmin_eq
  simp only [Q, coeff_map, eq_intCast, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X,
    coeff_one] at hcoeff
  norm_num at hcoeff
  have hcoeff_int : 2 * (minpoly ℤ μ).coeff 1 = -1 := by
    exact_mod_cast (show (2 : ℚ) * ((minpoly ℤ μ).coeff 1 : ℚ) = -1 by linarith [hcoeff])
  omega

private lemma aeval_one_add_sqrt_five :
    aeval (1 + Real.sqrt 5) (X ^ 2 - 2 * X - 4 : ℤ[X]) = 0 := by
  simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination hsq

private lemma isIntegral_one_add_sqrt_five : IsIntegral ℤ (1 + Real.sqrt 5) :=
  ⟨X ^ 2 - 2 * X - 4, by monicity!, aeval_one_add_sqrt_five⟩

private lemma irrational_one_add_sqrt_five : Irrational (1 + Real.sqrt 5) := by
  have h5 : Irrational (Real.sqrt 5) := (by decide : Nat.Prime 5).irrational_sqrt
  simpa using h5.intCast_add 1

/-- The minimal polynomial of `1 + √5` over `ℤ` is `X ^ 2 - 2 * X - 4`. -/
theorem minpoly_int_one_add_sqrt_five : minpoly ℤ (1 + Real.sqrt 5) = X ^ 2 - 2 * X - 4 :=
  (minpoly_int_eq_of_irrational_of_natDegree_two irrational_one_add_sqrt_five
    (by monicity!) (by compute_degree!) aeval_one_add_sqrt_five).2

/-- The algebraic integer `1 + √5` is a Perron number. -/
theorem isPerron_one_add_sqrt_five : (1 + Real.sqrt 5).IsPerron := by
  have hsq5_gt : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5_lt : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine Real.isPerron_iff.mpr ⟨by linarith, isIntegral_one_add_sqrt_five, fun γ hγ hne ↦ ?_⟩
  rw [isIntegral_one_add_sqrt_five.rootSet_minpoly_rat_eq, minpoly_int_one_add_sqrt_five,
    Monic.mem_rootSet (by monicity!), ← eval_map_algebraMap] at hγ
  have hmap : (X ^ 2 - 2 * X - 4 : ℤ[X]).map (algebraMap ℤ ℂ) =
      (X - C ((1 + Real.sqrt 5 : ℝ) : ℂ)) * (X - C ((1 - Real.sqrt 5 : ℝ) : ℂ)) := by
    have hsq : C (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
      rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      simp [Polynomial.C_ofNat]
    have hmul : (X - C ((1 + Real.sqrt 5 : ℝ) : ℂ)) * (X - C ((1 - Real.sqrt 5 : ℝ) : ℂ)) =
        (X - 1) ^ 2 - C (Real.sqrt 5 : ℂ) ^ 2 := by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, map_add, map_sub,
        map_one]
      ring
    rw [hmul, hsq]
    simp
    ring
  rw [hmap] at hγ
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hγ
  rcases hγ with rfl | rfl
  · exact (hne rfl).elim
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- There exists a Perron number `β : ℝ` and an algebraic integer `x ∈ ℚ⟮β⟯` that does not belong
to the monogenic order `ℤ[β]` (`Algebra.adjoin ℤ {gen}`), witnessed by `β = 1 + √5` and
`x = (1 + √5) / 2`. -/
theorem exists_isPerron_not_mem_adjoin_int :
    ∃ β : ℝ, β.IsPerron ∧ ∃ x : ℚ⟮β⟯,
      IsIntegral ℤ x ∧ x ∉ Algebra.adjoin ℤ {IntermediateField.AdjoinSimple.gen ℚ β} := by
  let β : ℝ := 1 + Real.sqrt 5
  let genβ : ℚ⟮β⟯ := IntermediateField.AdjoinSimple.gen ℚ β
  let x : ℚ⟮β⟯ := (2 : ℚ⟮β⟯)⁻¹ * genβ
  have hx_val : (x : ℝ) = Real.goldenRatio := by
    have h2 : ((2 : ℚ⟮β⟯) : ℝ) = 2 := map_ofNat (IntermediateField.val ℚ⟮β⟯) 2
    simp only [x, genβ, β, IntermediateField.coe_mul, IntermediateField.coe_inv, h2,
      IntermediateField.AdjoinSimple.coe_gen, Real.goldenRatio]
    ring
  have hx_int : IsIntegral ℤ x := by
    refine (isIntegral_algebraMap_iff (B := ℝ)).mp ?_
    change IsIntegral ℤ (x : ℝ)
    rw [hx_val]
    exact TauCeti.isPisot_goldenRatio.isIntegral
  refine ⟨β, isPerron_one_add_sqrt_five, x, hx_int, fun hx_mem ↦ ?_⟩
  obtain ⟨P, hP⟩ := Algebra.adjoin_mem_exists_aeval ℤ genβ hx_mem
  let M : ℤ[X] := X ^ 2 - 2 * X - 4
  have hM_monic : M.Monic := by dsimp [M]; monicity!
  have hM_deg : M.natDegree = 2 := by dsimp [M]; compute_degree!
  let R : ℤ[X] := P %ₘ M
  have hR_deg : R.natDegree < 2 := by
    rcases eq_or_ne R 0 with h0 | hne
    · simp [h0]
    · exact hM_deg ▸ Polynomial.natDegree_modByMonic_lt P hM_monic
        (by intro h; simp [h] at hM_deg)
  have hP_eq : aeval β P = aeval β R := by
    have hdiv : R + M * (P /ₘ M) = P := Polynomial.modByMonic_add_div P M
    have h1 := congrArg (aeval β) hdiv.symm
    rw [map_add, map_mul, aeval_one_add_sqrt_five, zero_mul, add_zero] at h1
    exact h1
  have hx_eq_R : (x : ℝ) = aeval β R := by
    have hval := congrArg ((IntermediateField.val ℚ⟮β⟯).restrictScalars ℤ) hP
    rw [← aeval_algHom_apply] at hval
    simpa [genβ] using hval.symm.trans hP_eq
  have hR_eval : aeval β R = (R.coeff 0 : ℝ) + (R.coeff 1 : ℝ) * β := by
    -- `R` has degree `< 2`, so `R = C (R.coeff 0) + C (R.coeff 1) * X`
    have hR_lin : R = C (R.coeff 0) + C (R.coeff 1) * X := by
      ext k
      rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    nth_rw 1 [hR_lin]
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, eq_intCast, eq_intCast]
  rw [hx_val, hR_eval] at hx_eq_R
  have h5_rat :
      (2 * R.coeff 1 - 1 : ℤ) * Real.sqrt 5 = -(2 * R.coeff 0 + 2 * R.coeff 1 - 1 : ℤ) := by
    have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    push_cast
    rw [hgr] at hx_eq_R
    dsimp [β] at hx_eq_R
    linarith
  have hnz : (2 * R.coeff 1 - 1 : ℤ) ≠ 0 := by omega
  have h5_irr : Irrational (Real.sqrt 5) := (by decide : Nat.Prime 5).irrational_sqrt
  refine h5_irr.ne_rational (-(2 * R.coeff 0 + 2 * R.coeff 1 - 1)) (2 * R.coeff 1 - 1) ?_
  apply eq_div_of_mul_eq (by exact_mod_cast hnz)
  rw [mul_comm]
  exact_mod_cast h5_rat

end Real

end EvenLemma
