module

public import PaperLib.Analysis.BanachLocalTheory.SummingCotype

/-!
# Maurey--Pisier Cotype Factorization and `(q, 1)`-Summing Identity Characterizations

This module derives the Maurey--Pisier cotype factorization and `(q, 1)`-summing identity
characterizations for arbitrary (not necessarily complete) normed spaces over `ℝ` or `ℂ` as
consequences of `TauCeti.maurey_pisier_finitelyRepresentable` combined with the
finite-representability bridge and obstructions in `SummingCotype`.

## Main declarations

- **Maurey--Pisier cotype factorization**:
  `TauCeti.finitelyFactorsLpInftyWith_cotypeIndex`,
  `TauCeti.finitelyFactorsLpInfty_cotypeIndex`,
  `TauCeti.finitelyFactorsLpInfty_of_le_cotypeIndex`,
  `TauCeti.finitelyFactorsLpInfty_ofReal_of_le_cotypeIndex`,
  `TauCeti.exists_seq_bounds_of_le_cotypeIndex`,
  `TauCeti.isGreatest_finitelyFactorsLpInfty`,
  `TauCeti.cotypeIndex_eq_sSup_finitelyFactorsLpInfty`.
- **Maurey--Pisier `(q, 1)`-summing identity cotype characterizations**:
  `TauCeti.cotypeIndex_le_summingOneIdentityIndex`,
  `TauCeti.cotypeIndex_eq_summingOneIdentityIndex`,
  `TauCeti.cotypeIndex_eq_max_two_summingOneIdentityIndex`,
  `TauCeti.cotypeIndex_le_of_two_le_of_isQPSumming_id`,
  `TauCeti.cotypeIndex_le_of_isQPSumming_id`,
  `TauCeti.cotypeIndex_le_of_forall_pos_add_isQPSumming_id`,
  `TauCeti.cotypeIndex_eq_two_of_isQPSumming_id_two_one`,
  `TauCeti.exists_hasCotype_of_isQPSumming_id_lt`,
  `TauCeti.exists_finite_cotype_iff_exists_isQPSumming_id`.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

/-! ### Section 1: Maurey--Pisier cotype factorization -/

section CotypeFactorization

variable {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Every infinite-dimensional normed space `Y` over `ℝ` or `ℂ` finitely factors
`ℓ_{cotypeIndex Y} ↪ ℓ_∞` with any constant `C > 1`. -/
theorem finitelyFactorsLpInftyWith_cotypeIndex (hinf : ¬FiniteDimensional 𝕜 Y) {C : ℝ}
    (hC : 1 < C) : FinitelyFactorsLpInftyWith 𝕜 Y (cotypeIndex Y) C :=
  (finitelyRepresentable_lp_cotypeIndex hinf).finitelyFactorsLpInftyWith hC

/-- Every infinite-dimensional normed space `Y` over `ℝ` or `ℂ` finitely factors
`ℓ_{cotypeIndex Y} ↪ ℓ_∞`. -/
theorem finitelyFactorsLpInfty_cotypeIndex (hinf : ¬FiniteDimensional 𝕜 Y) :
    FinitelyFactorsLpInfty 𝕜 Y (cotypeIndex Y) :=
  (finitelyFactorsLpInftyWith_cotypeIndex hinf one_lt_two).finitelyFactorsLpInfty

/-- Every infinite-dimensional normed space `Y` over `ℝ` or `ℂ` finitely factors `ℓ_p ↪ ℓ_∞` for
every exponent `p` with `1 ≤ p ≤ cotypeIndex Y`. -/
theorem finitelyFactorsLpInfty_of_le_cotypeIndex (hinf : ¬FiniteDimensional 𝕜 Y) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_cot : p ≤ cotypeIndex Y) : FinitelyFactorsLpInfty 𝕜 Y p :=
  (finitelyFactorsLpInfty_cotypeIndex hinf).anti_exponent hp1 hp_cot

/-- Every infinite-dimensional normed space `Y` over `ℝ` or `ℂ` finitely factors `ℓ_p ↪ ℓ_∞` for
every finite real exponent `p ≥ 1` with `ENNReal.ofReal p ≤ cotypeIndex Y`. -/
theorem finitelyFactorsLpInfty_ofReal_of_le_cotypeIndex (hinf : ¬FiniteDimensional 𝕜 Y) {p : ℝ}
    (hp1 : 1 ≤ p) (hp_cot : ENNReal.ofReal p ≤ cotypeIndex Y) :
    FinitelyFactorsLpInfty 𝕜 Y (ENNReal.ofReal p) :=
  finitelyFactorsLpInfty_of_le_cotypeIndex hinf (ENNReal.one_le_ofReal.2 hp1) hp_cot

/-- For every infinite-dimensional normed space `Y` over `ℝ` or `ℂ` and every finite real exponent
`p ≥ 1` with `ENNReal.ofReal p ≤ cotypeIndex Y`, there exist constants `C₁, C₂ > 0` such that
every `n : ℕ` admits vectors `y : Fin n → Y` with `ℓ_∞`-lower and `ℓ_p`-upper linear-combination
bounds. -/
theorem exists_seq_bounds_of_le_cotypeIndex (hinf : ¬FiniteDimensional 𝕜 Y) {p : ℝ}
    (hp1 : 1 ≤ p) (hp_cot : ENNReal.ofReal p ≤ cotypeIndex Y) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ n : ℕ, ∃ y : Fin n → Y, ∀ a : Fin n → 𝕜,
      C₁ * ‖a‖ ≤ ‖∑ j : Fin n, a j • y j‖ ∧
        ‖∑ j : Fin n, a j • y j‖ ≤ C₂ * (∑ j : Fin n, ‖a j‖ ^ p) ^ (1 / p) :=
  (finitelyFactorsLpInfty_ofReal_of_le_cotypeIndex hinf hp1 hp_cot).exists_seq_bounds_ofReal hp1

/-- On every infinite-dimensional normed space `Y` over `ℝ` or `ℂ`, `cotypeIndex Y` is the greatest
exponent `p ∈ [2, ∞]` for which `Y` finitely factors `ℓ_p ↪ ℓ_∞`. -/
theorem isGreatest_finitelyFactorsLpInfty (hinf : ¬FiniteDimensional 𝕜 Y) :
    IsGreatest {p : ℝ≥0∞ | 2 ≤ p ∧ FinitelyFactorsLpInfty 𝕜 Y p} (cotypeIndex Y) :=
  ⟨⟨two_le_cotypeIndex Y, finitelyFactorsLpInfty_cotypeIndex hinf⟩, fun _ hp ↦ hp.2.le_cotypeIndex⟩

/-- Variational supremum formula for `cotypeIndex`: on every infinite-dimensional normed space `Y`
over `ℝ` or `ℂ`, `cotypeIndex Y` equals the supremum of all `p ∈ [2, ∞]` for which `Y` finitely
factors `ℓ_p ↪ ℓ_∞`. -/
theorem cotypeIndex_eq_sSup_finitelyFactorsLpInfty (hinf : ¬FiniteDimensional 𝕜 Y) :
    cotypeIndex Y = sSup {p : ℝ≥0∞ | 2 ≤ p ∧ FinitelyFactorsLpInfty 𝕜 Y p} :=
  (isGreatest_finitelyFactorsLpInfty hinf).csSup_eq.symm

end CotypeFactorization

/-! ### Section 2: Maurey--Pisier `(q, 1)`-summing identity cotype characterizations -/

section SummingCotype

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every infinite-dimensional normed space `X` over `ℝ` or `ℂ` satisfies
`cotypeIndex X ≤ summingOneIdentityIndex 𝕜 X`. -/
theorem cotypeIndex_le_summingOneIdentityIndex (hinf : ¬FiniteDimensional 𝕜 X) :
    cotypeIndex X ≤ summingOneIdentityIndex 𝕜 X :=
  (finitelyFactorsLpInfty_cotypeIndex hinf).le_summingOneIdentityIndex

/-- On every infinite-dimensional normed space `X` over `ℝ` or `ℂ`, the Rademacher cotype index
equals the `(q, 1)`-summing identity index. -/
theorem cotypeIndex_eq_summingOneIdentityIndex (hinf : ¬FiniteDimensional 𝕜 X) :
    cotypeIndex X = summingOneIdentityIndex 𝕜 X :=
  le_antisymm (cotypeIndex_le_summingOneIdentityIndex hinf)
    (summingOneIdentityIndex_le_cotypeIndex 𝕜 X)

/-- On every normed space `X` over `ℝ` or `ℂ` (finite- or infinite-dimensional), the Rademacher
cotype index equals `max 2 (summingOneIdentityIndex 𝕜 X)`. -/
theorem cotypeIndex_eq_max_two_summingOneIdentityIndex :
    cotypeIndex X = max 2 (summingOneIdentityIndex 𝕜 X) := by
  refine le_antisymm ?_
    (max_le (two_le_cotypeIndex X) (summingOneIdentityIndex_le_cotypeIndex 𝕜 X))
  by_cases hfin : FiniteDimensional 𝕜 X
  · rw [cotypeIndex_eq_two_of_finiteDimensional (𝕜 := 𝕜)]
    exact le_max_left _ _
  · exact (cotypeIndex_le_summingOneIdentityIndex hfin).trans (le_max_right _ _)

/-- For every normed space `X` over `ℝ` or `ℂ` and every finite exponent `q ≥ 2`, if `id_X` is
`(q, 1)`-summing, then `cotypeIndex X ≤ q`. -/
theorem cotypeIndex_le_of_two_le_of_isQPSumming_id {q : ℝ≥0∞} (hq2 : 2 ≤ q) (hq_top : q ≠ ∞)
    (hsum : IsQPSumming q 1 (ContinuousLinearMap.id 𝕜 X)) : cotypeIndex X ≤ q := by
  rw [cotypeIndex_eq_max_two_summingOneIdentityIndex (𝕜 := 𝕜)]
  exact max_le hq2
    (summingOneIdentityIndex_le_of_isQPSumming_id
      (zero_lt_one.trans_le (one_le_two.trans hq2)) hq_top hsum)

/-- For every infinite-dimensional normed space `X` over `ℝ` or `ℂ` and every finite positive
exponent `q`, if `id_X` is `(q, 1)`-summing, then `cotypeIndex X ≤ q`. -/
theorem cotypeIndex_le_of_isQPSumming_id (hinf : ¬FiniteDimensional 𝕜 X) {q : ℝ≥0∞}
    (hq0 : 0 < q) (hq_top : q ≠ ∞) (hsum : IsQPSumming q 1 (ContinuousLinearMap.id 𝕜 X)) :
    cotypeIndex X ≤ q :=
  (cotypeIndex_le_summingOneIdentityIndex hinf).trans
    (summingOneIdentityIndex_le_of_isQPSumming_id hq0 hq_top hsum)

/-- For every infinite-dimensional normed space `X` over `ℝ` or `ℂ` and every real `q ≥ 0`, if
`id_X` is `(q + ε, 1)`-summing for every `ε > 0`, then `cotypeIndex X ≤ ENNReal.ofReal q`. -/
theorem cotypeIndex_le_of_forall_pos_add_isQPSumming_id (hinf : ¬FiniteDimensional 𝕜 X) {q : ℝ}
    (hq0 : 0 ≤ q)
    (hsum : ∀ ε > (0 : ℝ), IsQPSumming (ENNReal.ofReal (q + ε)) 1 (ContinuousLinearMap.id 𝕜 X)) :
    cotypeIndex X ≤ ENNReal.ofReal q := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_real : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hle := cotypeIndex_le_of_isQPSumming_id hinf
    (ENNReal.ofReal_pos.2 (add_pos_of_nonneg_of_pos hq0 hε_real)) ENNReal.ofReal_ne_top
    (hsum (ε : ℝ) hε_real)
  rwa [ENNReal.ofReal_add hq0 hε_real.le, ENNReal.ofReal_coe_nnreal] at hle

/-- **Orlicz property implies cotype index `2`.** For every normed space `X` over `ℝ` or `ℂ`, if
`id_X` is `(2, 1)`-summing, then `cotypeIndex X = 2`. -/
theorem cotypeIndex_eq_two_of_isQPSumming_id_two_one
    (hsum : IsQPSumming 2 1 (ContinuousLinearMap.id 𝕜 X)) : cotypeIndex X = 2 :=
  le_antisymm (cotypeIndex_le_of_two_le_of_isQPSumming_id le_rfl ENNReal.ofNat_ne_top hsum)
    (two_le_cotypeIndex X)

/-- For every normed space `X` over `ℝ` or `ℂ` and exponents `2 ≤ q < r ≤ ∞`, if `id_X` is
`(q, 1)`-summing, then `X` has Rademacher cotype `r`. -/
theorem exists_hasCotype_of_isQPSumming_id_lt {q r : ℝ≥0∞} (hq2 : 2 ≤ q) (hqr : q < r)
    (hsum : IsQPSumming q 1 (ContinuousLinearMap.id 𝕜 X)) : ∃ C : ℝ≥0, HasCotype X r C :=
  exists_hasCotype_of_cotypeIndex_lt
    ((cotypeIndex_le_of_two_le_of_isQPSumming_id hq2 hqr.ne_top hsum).trans_lt hqr)

/-- **Finite-cotype characterization via `(q, 1)`-summing identity.** A normed space `X` over `ℝ`
or `ℂ` has finite Rademacher cotype `q ∈ [2, ∞)` iff `id_X` is `(q, 1)`-summing for some finite
positive `q`. -/
theorem exists_finite_cotype_iff_exists_isQPSumming_id :
    (∃ q : ℝ≥0∞, 2 ≤ q ∧ q ≠ ∞ ∧ ∃ C : ℝ≥0, HasCotype X q C) ↔
      ∃ q : ℝ≥0∞, 0 < q ∧ q ≠ ∞ ∧ IsQPSumming q 1 (ContinuousLinearMap.id 𝕜 X) := by
  constructor
  · rintro ⟨q, hq2, hq_top, _, hC⟩
    exact ⟨q, zero_lt_one.trans_le (one_le_two.trans hq2), hq_top, hC.isQPSumming_id⟩
  · rintro ⟨q, hq0, hq_top, hsum⟩
    refine cotypeIndex_lt_top_iff.1 ?_
    rw [cotypeIndex_eq_max_two_summingOneIdentityIndex (𝕜 := 𝕜)]
    exact max_lt ENNReal.ofNat_lt_top
      ((summingOneIdentityIndex_le_of_isQPSumming_id hq0 hq_top hsum).trans_lt
        (lt_top_iff_ne_top.2 hq_top))

end SummingCotype

end TauCeti
