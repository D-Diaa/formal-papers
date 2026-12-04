module

public import PaperLib.Analysis.BanachLocalTheory.SummingCotype

import PaperLib.Analysis.BanachLocalTheory.RademacherComparison

/-!
# Talagrand's `(r, 1)`-Summing Cotype Theorem

This module proves Talagrand's `(r, 1)`-summing cotype theorem under standard Lean axioms together
with its main
corollaries, and establishes base-case witnesses and hypothesis-sharpness counterexamples.

1. **Base-case witnesses and sharpness obstructions**:
   unconditional Rademacher cotype `r ≥ 2` on finite-dimensional normed spaces, inner product
   spaces, `ℓ₁(ℕ, 𝕜)`, and `ℓ_p(ℕ, 𝕜)` (`2 ≤ p < ∞`); failure of `(r, 1)`-summing identity on
   `ℓ_∞(ℕ, 𝕜)` and `C₀(ℕ, 𝕜)`; an active nontrivial Banach-space witness on `ℓ₃(ℕ, ℝ)`; sharpness of
   the strict threshold `2 < r` on `ℝ` for every `1 ≤ r < 2` (and concretely `r = 1`); and
   necessity of the `(r, 1)`-summing hypothesis on `ℓ₃(ℕ, ℝ)` at `r = 5 / 2 > 2`.
2. **Talagrand's `(r, 1)`-summing cotype theorem and corollaries**:
   `TauCeti.talagrand_hasCotype_of_isQPSumming_id` for finite `r ∈ (2, ∞)`, extension to `r = ∞`,
   real-exponent specialization, exact `iff` equivalence between Rademacher cotype `r` and
   `IsQPSumming r 1 (id_X)` for finite `r > 2`, direct recovery of `cotypeIndex X ≤ q` for
   `q ∈ [2, ∞)` without Maurey--Pisier, and the Orlicz property consequence at `q = 2`.

## Main declarations

- `TauCeti.exists_hasCotype_of_two_le_of_finiteDimensional`,
  `TauCeti.exists_hasCotype_of_two_le_of_innerProductSpace`,
  `TauCeti.exists_hasCotype_lp_one_of_two_le`,
  `TauCeti.exists_hasCotype_lp_of_isQPSumming_id_of_two_le`,
  `TauCeti.not_isQPSumming_id_lp_top`, `TauCeti.not_isQPSumming_id_zeroAtInfty`,
  `TauCeti.exists_nontrivial_active_talagrand_witness`: base-case witnesses.
- `TauCeti.isQPSumming_id_real_and_not_hasCotype_of_lt_two`,
  `TauCeti.isQPSumming_id_real_one_and_not_hasCotype_one`,
  `TauCeti.not_isQPSumming_id_and_not_hasCotype_lp_three`: hypothesis-sharpness counterexamples.
- `TauCeti.talagrand_hasCotype_of_isQPSumming_id`: Talagrand's `(r, 1)`-summing cotype theorem.
- `TauCeti.hasCotype_of_isQPSumming_id_of_two_lt`,
  `TauCeti.hasCotype_ofReal_of_isQPSumming_id`,
  `TauCeti.hasCotype_iff_isQPSumming_id`,
  `TauCeti.hasCotype_ofReal_iff_isQPSumming_id`,
  `TauCeti.cotypeIndex_le_of_two_le_of_isQPSumming_id_talagrand`,
  `TauCeti.exists_hasCotype_of_isQPSumming_id_two`: corollaries of Talagrand's theorem.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

/-! ### Section 1: Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness
counterexamples -/

section StandardAxiomsWitnesses

/-- **Base case (under standard Lean axioms) (finite-dimensional spaces).** Every finite-dimensional
normed space over
`ℝ` or `ℂ` has Rademacher cotype `r` for every `r ≥ 2`. -/
theorem exists_hasCotype_of_two_le_of_finiteDimensional {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] {r : ℝ≥0∞} (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, HasCotype X r C := by
  obtain ⟨C, hC⟩ := exists_hasCotype_two_of_finiteDimensional (𝕜 := 𝕜) (X := X)
  exact ⟨C, hC.mono_exponent one_le_two hr⟩

/-- **Base case (under standard Lean axioms) (inner product spaces).** Every inner product space
  over
`ℝ` or `ℂ` has
Rademacher cotype `r` for every `r ≥ 2`. -/
theorem exists_hasCotype_of_two_le_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {r : ℝ≥0∞} (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, HasCotype H r C :=
  ⟨1, (hasCotype_two_of_innerProductSpace 𝕜 H).mono_exponent one_le_two hr⟩

/-- **Base case (under standard Lean axioms) (`ℓ₁(ℕ, 𝕜)`).** The sequence space `ℓ₁(ℕ, 𝕜)` has
Rademacher cotype `r`
for every `r ≥ 2`. -/
theorem exists_hasCotype_lp_one_of_two_le {𝕜 : Type*} [RCLike 𝕜] {r : ℝ≥0∞} (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, HasCotype (lp (fun _ : ℕ ↦ 𝕜) 1) r C :=
  ⟨Real.toNNReal √2, (hasCotype_lp_one 𝕜).mono_exponent one_le_two hr⟩

/-- **Base case (under standard Lean axioms) (`ℓ_p(ℕ, 𝕜)` for `2 ≤ p < ∞`).** For `2 ≤ p < ∞` and
  any
`0 < r ≤ ∞`,
if `id_{ℓ_p}` is `(r, 1)`-summing then `ℓ_p(ℕ, 𝕜)` has Rademacher cotype `r`. -/
theorem exists_hasCotype_lp_of_isQPSumming_id_of_two_le {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) {r : ℝ≥0∞} (hr0 : 0 < r)
    (hsum : IsQPSumming r 1 (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))) :
    ∃ C : ℝ≥0, HasCotype (lp (fun _ : ℕ ↦ 𝕜) p) r C :=
  ⟨_, (hasCotype_lp (𝕜 := 𝕜) (κ := ℕ) hp2 hp_top).mono_exponent (one_le_two.trans hp2)
    ((isQPSumming_id_lp_iff_of_two_le 𝕜 hp2 hp_top hr0).1 hsum)⟩

/-- **Under standard Lean axioms, vacuous base case (`ℓ_∞(ℕ, 𝕜)`).** For every finite positive `r
∈ (0, ∞)`,
`id_{ℓ_∞}` is not `(r, 1)`-summing. -/
theorem not_isQPSumming_id_lp_top {𝕜 : Type*} [RCLike 𝕜] {r : ℝ≥0∞} (hr0 : 0 < r)
    (hr_top : r ≠ ∞) :
    ¬IsQPSumming r 1 (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :=
  (finitelyFactorsLpInfty_lp_self 𝕜 (p := ∞)).not_isQPSumming_id_of_lt hr0
    (lt_top_iff_ne_top.2 hr_top)

/-- **Under standard Lean axioms, vacuous base case (`C₀(ℕ, 𝕜)`).** For every finite positive `r ∈
(0, ∞)`,
`id_{C₀}` is not `(r, 1)`-summing. -/
theorem not_isQPSumming_id_zeroAtInfty {𝕜 : Type*} [RCLike 𝕜] {r : ℝ≥0∞} (hr0 : 0 < r)
    (hr_top : r ≠ ∞) :
    ¬IsQPSumming r 1 (ContinuousLinearMap.id 𝕜 (ZeroAtInftyContinuousMap ℕ 𝕜)) :=
  (finitelyFactorsLpInfty_zeroAtInfty 𝕜).not_isQPSumming_id_of_lt hr0 (lt_top_iff_ne_top.2 hr_top)

/-- **Joint active-antecedent non-vacuity witness on `ℓ₃(ℕ, ℝ)`.** The Banach space `ℓ₃(ℕ, ℝ)` is
nontrivial, infinite-dimensional, fails Rademacher cotype `2`, and satisfies both
`IsQPSumming 3 1 (id_{ℓ₃})` and Rademacher cotype `3`. -/
theorem exists_nontrivial_active_talagrand_witness :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Nontrivial X),
      ¬FiniteDimensional ℝ X ∧
      (¬∃ C : ℝ≥0, HasCotype X 2 C) ∧
      IsQPSumming 3 1 (ContinuousLinearMap.id ℝ X) ∧
      (∃ C : ℝ≥0, HasCotype X 3 C) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h3_two : (2 : ℝ≥0∞) ≤ 3 := by norm_num
  have h3_top : (3 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  refine ⟨lp (fun _ : ℕ ↦ ℝ) 3, inferInstance, inferInstance, inferInstance, inferInstance,
    (finitelyFactorsLpInfty_lp_self ℝ (p := 3)).not_finiteDimensional,
    fun ⟨_, hC⟩ ↦ ?_,
    (isQPSumming_id_lp_iff_of_two_le ℝ h3_two h3_top (by norm_num)).2 le_rfl,
    ⟨_, hasCotype_lp (𝕜 := ℝ) (κ := ℕ) h3_two h3_top⟩⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hle := hC.le_of_lp h3_top
  norm_num at hle

/-- **Hypothesis-sharpness counterexample (necessity of `2 < r`).** For every `r ∈ [1, 2)`,
`id_ℝ` is `(r, 1)`-summing yet `ℝ` fails Rademacher cotype `r`. -/
theorem isQPSumming_id_real_and_not_hasCotype_of_lt_two {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr2 : r < 2) :
    IsQPSumming r 1 (ContinuousLinearMap.id ℝ ℝ) ∧ ¬∃ C : ℝ≥0, HasCotype ℝ r C := by
  refine ⟨isQPSumming_id_real_of_one_le hr1, ?_⟩
  rintro ⟨_, hC⟩
  have : Fact (1 ≤ r) := ⟨hr1⟩
  exact not_lt_of_ge hC.two_le hr2

/-- Concrete sharpness counterexample at `r = 1`: `id_ℝ` is `(1, 1)`-summing yet `ℝ` fails
Rademacher cotype `1`. -/
theorem isQPSumming_id_real_one_and_not_hasCotype_one :
    IsQPSumming 1 1 (ContinuousLinearMap.id ℝ ℝ) ∧ ¬∃ C : ℝ≥0, HasCotype ℝ 1 C :=
  isQPSumming_id_real_and_not_hasCotype_of_lt_two le_rfl (by norm_num)

/-- **Hypothesis-sharpness counterexample (necessity of `IsQPSumming r 1 (id_X)` for
`2 < r < ∞`).** On `ℓ₃(ℕ, ℝ)` at `r = 5 / 2 > 2`, both `IsQPSumming (5 / 2) 1 (id_{ℓ₃})` and
Rademacher cotype `5 / 2` fail. -/
theorem not_isQPSumming_id_and_not_hasCotype_lp_three :
    have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ¬IsQPSumming (ENNReal.ofReal (5 / 2)) 1 (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 3)) ∧
    ¬∃ C : ℝ≥0, HasCotype (lp (fun _ : ℕ ↦ ℝ) 3) (ENNReal.ofReal (5 / 2)) C := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h52_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (5 / 2) := ENNReal.ofReal_pos.2 (by norm_num)
  have h52_lt3 : ENNReal.ofReal (5 / 2) < (3 : ℝ≥0∞) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  refine ⟨(finitelyFactorsLpInfty_lp_self ℝ (p := 3)).not_isQPSumming_id_of_lt h52_pos h52_lt3, ?_⟩
  rintro ⟨_, hC⟩
  have : Fact (1 ≤ ENNReal.ofReal (5 / 2)) := ⟨ENNReal.one_le_ofReal.2 (by norm_num)⟩
  exact not_lt_of_ge (hC.le_of_lp ENNReal.ofNat_ne_top) h52_lt3

end StandardAxiomsWitnesses

/-! ### Section 2: Talagrand's `(r, 1)`-summing cotype theorem and corollaries -/

section TalagrandCotype

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Talagrand's `(r, 1)`-summing cotype theorem (1992).** For every normed space `X` over
`𝕜 ∈ {ℝ, ℂ}` and every finite exponent `r ∈ (2, ∞)`, if the identity operator `id_X` is
absolutely `(r, 1)`-summing, then `X` has Rademacher cotype `r`.

Reference: M. Talagrand, *Cotype and `(q, 1)`-summing norms in Banach spaces*,
Invent. Math. 110 (1992), 545–556. -/
theorem talagrand_hasCotype_of_isQPSumming_id {r : ℝ≥0∞} (hr₂ : 2 < r) (hr_top : r ≠ ∞)
    (hsum : IsQPSumming r 1 (ContinuousLinearMap.id 𝕜 X)) :
    ∃ C : ℝ≥0, HasCotype X r C :=
  exists_hasCotype_of_isQPSumming_id hr₂ hr_top hsum

/-- Extension of Talagrand's theorem to all `r ∈ (2, ∞]`, including the trivial endpoint `r = ∞`.
-/
theorem hasCotype_of_isQPSumming_id_of_two_lt {r : ℝ≥0∞} (hr₂ : 2 < r)
    (hsum : IsQPSumming r 1 (ContinuousLinearMap.id 𝕜 X)) :
    ∃ C : ℝ≥0, HasCotype X r C := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · exact ⟨1, @hasCotype_top X _ (NormedSpace.restrictScalars ℝ 𝕜 X)⟩
  · exact talagrand_hasCotype_of_isQPSumming_id hr₂ hr_top hsum

/-- Real-exponent specialization of Talagrand's `(r, 1)`-summing cotype theorem for `2 < r`. -/
theorem hasCotype_ofReal_of_isQPSumming_id {r : ℝ} (hr₂ : 2 < r)
    (hsum : IsQPSumming (ENNReal.ofReal r) 1 (ContinuousLinearMap.id 𝕜 X)) :
    ∃ C : ℝ≥0, HasCotype X (ENNReal.ofReal r) C :=
  talagrand_hasCotype_of_isQPSumming_id
    (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_two.trans hr₂)).2 hr₂)
    ENNReal.ofReal_ne_top hsum

/-- **Exact `(r, 1)`-summing cotype equivalence for finite `r > 2`.** A normed space `X` over
`ℝ` or `ℂ` has Rademacher cotype `r` iff `id_X` is `(r, 1)`-summing. -/
theorem hasCotype_iff_isQPSumming_id {r : ℝ≥0∞} (hr₂ : 2 < r) (hr_top : r ≠ ∞) :
    (∃ C : ℝ≥0, HasCotype X r C) ↔ IsQPSumming r 1 (ContinuousLinearMap.id 𝕜 X) :=
  ⟨fun ⟨_, hC⟩ ↦ hC.isQPSumming_id, talagrand_hasCotype_of_isQPSumming_id hr₂ hr_top⟩

/-- Real-exponent equivalence between Rademacher cotype `r` and `IsQPSumming r 1 (id_X)` for
`2 < r`. -/
theorem hasCotype_ofReal_iff_isQPSumming_id {r : ℝ} (hr₂ : 2 < r) :
    (∃ C : ℝ≥0, HasCotype X (ENNReal.ofReal r) C) ↔
      IsQPSumming (ENNReal.ofReal r) 1 (ContinuousLinearMap.id 𝕜 X) :=
  ⟨fun ⟨_, hC⟩ ↦ hC.isQPSumming_id, hasCotype_ofReal_of_isQPSumming_id hr₂⟩

/-- **Direct infimal cotype recovery from Talagrand's theorem.** For every finite `q ∈ [2, ∞)`, if
`id_X` is `(q, 1)`-summing, then `cotypeIndex X ≤ q`, proved directly via `q + ε > 2` without
invoking Maurey--Pisier. -/
theorem cotypeIndex_le_of_two_le_of_isQPSumming_id_talagrand {q : ℝ≥0∞} (hq2 : 2 ≤ q)
    (hq_top : q ≠ ∞) (hsum : IsQPSumming q 1 (ContinuousLinearMap.id 𝕜 X)) :
    cotypeIndex X ≤ q := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hq_pos : q ≠ 0 := (zero_lt_two.trans_le hq2).ne'
  have hε_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := ENNReal.coe_pos.2 hε
  have hqε_gt2 : 2 < q + (ε : ℝ≥0∞) := hq2.trans_lt (ENNReal.lt_add_right hq_top hε_pos.ne')
  have hqε_top : q + (ε : ℝ≥0∞) ≠ ∞ := ENNReal.add_ne_top.2 ⟨hq_top, ENNReal.coe_ne_top⟩
  have hsum' : IsQPSumming (q + (ε : ℝ≥0∞)) 1 (ContinuousLinearMap.id 𝕜 X) :=
    hsum.mono_left hq_pos le_self_add
  obtain ⟨_, hC⟩ := talagrand_hasCotype_of_isQPSumming_id hqε_gt2 hqε_top hsum'
  exact hC.cotypeIndex_le hqε_gt2.le

/-- **Orlicz property consequence.** If `id_X` is `(2, 1)`-summing, then `X` has Rademacher
cotype `r` for every `r ∈ (2, ∞]`. -/
theorem exists_hasCotype_of_isQPSumming_id_two
    (hsum : IsQPSumming 2 1 (ContinuousLinearMap.id 𝕜 X)) :
    ∀ r : ℝ≥0∞, 2 < r → ∃ C : ℝ≥0, HasCotype X r C :=
  fun _ hr₂ ↦ hasCotype_of_isQPSumming_id_of_two_lt hr₂ (hsum.mono_left two_ne_zero hr₂.le)

end TalagrandCotype

end TauCeti

end
