module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Single-Sketch Extreme-Values Conjecture (Mango–Katende)

This module formalizes the open Single-Sketch Extreme-Values Conjecture of J. M. Mango and
R. Katende (2025, `arXiv:2511.12802v1`) as a canonical `Prop` predicate
`Matrix.SingleSketchExtremeValuesConjecture` and proves unconditional structural consequences in
standard Lean axioms:

1. **Conjecture predicate (`Matrix.SingleSketchExtremeValuesConjecture`)**: existence of universal
   positive constants $C, c_1, C_1, c_2, C_2$ and failure probability $0 < \delta < 1/3$ such that
   whenever $1 \le r \le \min(m, n)$ and $s \ge C r \log(r + 1)$, there exists an oblivious
   probability distribution $\mu$ on `Matrix (Fin s) (Fin m) ℝ` preserving both the top singular
   value $\sigma_0(A)$ and the $r$-th singular value $\sigma_{r-1}(A) = \sigma_{\min}^+(A)$ up to
   multiplicative constants $(c_1, C_1)$ and $(c_2, C_2)$ with probability at least $1 - \delta$ for
   every `A : Matrix (Fin m) (Fin n) ℝ` of rank `r`.
2. **Rank and minimum-positive singular value preservation
   (`Matrix.SingleSketchExtremeValuesConjecture.exists_rank_and_minPosSingularValue_preserving`)**:
   on the conjecture's good event, the sketched matrix `S * A` preserves exact rank `r` and hence
   $\sigma_{r-1}(S A) = \sigma_{\min}^+(S A)$.
3. **Rank-relative condition number preservation
   (`Matrix.SingleSketchExtremeValuesConjecture.exists_rankCondNumber_sandwich`,
   `Matrix.SingleSketchExtremeValuesConjecture.exists_rankCondNumber_le`)**: on the same event,
   $(c_1 / C_2)\,\kappa_r(A) \le \kappa_r(S A) \le (C_1 / c_2)\,\kappa_r(A)$, and in particular
   $\kappa_r(S A) \le (C_1 / c_2)\,\kappa_r(A)$ with probability at least $1 - \delta$.

## Main declarations

- `Matrix.SingleSketchExtremeValuesConjecture`,
  `Matrix.singleSketchExtremeValuesConjecture_def`,
  `Matrix.singleSketchExtremeValuesConjecture_iff`.
- `Matrix.SingleSketchExtremeValuesConjecture.exists_rank_and_minPosSingularValue_preserving`,
  `Matrix.SingleSketchExtremeValuesConjecture.exists_rankCondNumber_sandwich`,
  `Matrix.SingleSketchExtremeValuesConjecture.exists_rankCondNumber_le`.
-/

@[expose] public section

namespace Matrix

open MeasureTheory

/-- **Single-Sketch Extreme-Values Conjecture** (J. M. Mango and R. Katende (2025),
*Preserving Extreme Singular Values with One Oblivious Sketch*, `arXiv:2511.12802v1`):
there exist universal constants `C, c₁, C₁, c₂, C₂ > 0` and `0 < δ < 1 / 3` such that for all
`1 ≤ r ≤ min m n` and sketch dimension `s ≥ C * r * log (r + 1)`, there is an oblivious
probability measure `μ` on `Matrix (Fin s) (Fin m) ℝ` preserving both the largest singular value
`σ_0(A)` and the smallest positive singular value `σ_{min}^+(A)` of every rank-`r` matrix
`A : Matrix (Fin m) (Fin n) ℝ` up to `[c₁, C₁]` and `[c₂, C₂]` with probability at least `1 - δ`. -/
def SingleSketchExtremeValuesConjecture : Prop :=
  ∃ (C c₁ C₁ c₂ C₂ δ : ℝ),
    0 < C ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < δ ∧ δ < 1 / 3 ∧
    ∀ (m n r s : ℕ), 1 ≤ r → r ≤ min m n → C * (r : ℝ) * Real.log ((r : ℝ) + 1) ≤ (s : ℝ) →
      ∃ μ : Measure (Matrix (Fin s) (Fin m) ℝ), IsProbabilityMeasure μ ∧
        ∀ (A : Matrix (Fin m) (Fin n) ℝ), A.rank = r →
          1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
            c₁ * (toEuclideanLin A).singularValues 0 ≤
                (toEuclideanLin (S * A)).singularValues 0 ∧
              (toEuclideanLin (S * A)).singularValues 0 ≤
                C₁ * (toEuclideanLin A).singularValues 0 ∧
              c₂ * A.minPosSingularValue ≤ (toEuclideanLin (S * A)).singularValues (r - 1) ∧
              (toEuclideanLin (S * A)).singularValues (r - 1) ≤ C₂ * A.minPosSingularValue}

/-- Definitional unfolding of `Matrix.SingleSketchExtremeValuesConjecture`. -/
theorem singleSketchExtremeValuesConjecture_def :
    SingleSketchExtremeValuesConjecture ↔
      ∃ (C c₁ C₁ c₂ C₂ δ : ℝ),
        0 < C ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < δ ∧ δ < 1 / 3 ∧
        ∀ (m n r s : ℕ), 1 ≤ r → r ≤ min m n →
          C * (r : ℝ) * Real.log ((r : ℝ) + 1) ≤ (s : ℝ) →
          ∃ μ : Measure (Matrix (Fin s) (Fin m) ℝ), IsProbabilityMeasure μ ∧
            ∀ (A : Matrix (Fin m) (Fin n) ℝ), A.rank = r →
              1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
                c₁ * (toEuclideanLin A).singularValues 0 ≤
                    (toEuclideanLin (S * A)).singularValues 0 ∧
                  (toEuclideanLin (S * A)).singularValues 0 ≤
                    C₁ * (toEuclideanLin A).singularValues 0 ∧
                  c₂ * A.minPosSingularValue ≤
                    (toEuclideanLin (S * A)).singularValues (r - 1) ∧
                  (toEuclideanLin (S * A)).singularValues (r - 1) ≤ C₂ * A.minPosSingularValue} :=
  Iff.rfl

/-- Characterization of `Matrix.SingleSketchExtremeValuesConjecture`. -/
theorem singleSketchExtremeValuesConjecture_iff :
    SingleSketchExtremeValuesConjecture ↔
      ∃ (C c₁ C₁ c₂ C₂ δ : ℝ),
        0 < C ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < δ ∧ δ < 1 / 3 ∧
        ∀ (m n r s : ℕ), 1 ≤ r → r ≤ min m n →
          C * (r : ℝ) * Real.log ((r : ℝ) + 1) ≤ (s : ℝ) →
          ∃ μ : Measure (Matrix (Fin s) (Fin m) ℝ), IsProbabilityMeasure μ ∧
            ∀ (A : Matrix (Fin m) (Fin n) ℝ), A.rank = r →
              1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
                c₁ * (toEuclideanLin A).singularValues 0 ≤
                    (toEuclideanLin (S * A)).singularValues 0 ∧
                  (toEuclideanLin (S * A)).singularValues 0 ≤
                    C₁ * (toEuclideanLin A).singularValues 0 ∧
                  c₂ * A.minPosSingularValue ≤
                    (toEuclideanLin (S * A)).singularValues (r - 1) ∧
                  (toEuclideanLin (S * A)).singularValues (r - 1) ≤ C₂ * A.minPosSingularValue} :=
  Iff.rfl

section Consequences

private lemma rank_mul_eq_and_minPosSingularValue_eq {m n r s : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (S : Matrix (Fin s) (Fin m) ℝ)
    (hr1 : 1 ≤ r) (hAr : A.rank = r) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hlo : c₂ * A.minPosSingularValue ≤ (toEuclideanLin (S * A)).singularValues (r - 1)) :
    (S * A).rank = r ∧
      (S * A).minPosSingularValue = (toEuclideanLin (S * A)).singularValues (r - 1) := by
  have hAne : A ≠ 0 := by
    intro hA0
    rw [hA0, rank_zero] at hAr
    omega
  have hmin_pos : 0 < A.minPosSingularValue := minPosSingularValue_pos_iff.mpr hAne
  have hσ_pos : 0 < (toEuclideanLin (S * A)).singularValues (r - 1) :=
    lt_of_lt_of_le (mul_pos hc₂ hmin_pos) hlo
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin (S * A)] at hσ_pos
  have hSA_le : (S * A).rank ≤ r := (Matrix.rank_mul_le_right S A).trans_eq hAr
  have hrank : (S * A).rank = r := by omega
  refine ⟨hrank, ?_⟩
  rw [minPosSingularValue_def, hrank]

/-- On the event of `Matrix.SingleSketchExtremeValuesConjecture` for a rank-`r` matrix `A`
(`1 ≤ r`), `S * A` automatically retains full rank `r` and therefore
`(toEuclideanLin (S * A)).singularValues (r - 1) = (S * A).minPosSingularValue`. -/
theorem SingleSketchExtremeValuesConjecture.exists_rank_and_minPosSingularValue_preserving
    (hconj : SingleSketchExtremeValuesConjecture) :
    ∃ (C c₁ C₁ c₂ C₂ δ : ℝ),
      0 < C ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < δ ∧ δ < 1 / 3 ∧
      ∀ (m n r s : ℕ), 1 ≤ r → r ≤ min m n → C * (r : ℝ) * Real.log ((r : ℝ) + 1) ≤ (s : ℝ) →
        ∃ μ : Measure (Matrix (Fin s) (Fin m) ℝ), IsProbabilityMeasure μ ∧
          ∀ (A : Matrix (Fin m) (Fin n) ℝ), A.rank = r →
            1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
              (S * A).rank = r ∧
                c₁ * (toEuclideanLin A).singularValues 0 ≤
                  (toEuclideanLin (S * A)).singularValues 0 ∧
                (toEuclideanLin (S * A)).singularValues 0 ≤
                  C₁ * (toEuclideanLin A).singularValues 0 ∧
                c₂ * A.minPosSingularValue ≤ (S * A).minPosSingularValue ∧
                (S * A).minPosSingularValue ≤ C₂ * A.minPosSingularValue} := by
  rcases hconj with ⟨C, c₁, C₁, c₂, C₂, δ, hC, hc₁, hC₁, hc₂, hC₂, hδ0, hδ13, hspec⟩
  refine ⟨C, c₁, C₁, c₂, C₂, δ, hC, hc₁, hC₁, hc₂, hC₂, hδ0, hδ13, fun m n r s hr1 hrmin hs ↦ ?_⟩
  obtain ⟨μ, hprob, hA⟩ := hspec m n r s hr1 hrmin hs
  refine ⟨μ, hprob, fun A hAr ↦ ?_⟩
  refine (hA A hAr).trans (measureReal_mono fun S hS ↦ ?_)
  rcases hS with ⟨htop_lo, htop_hi, hbot_lo, hbot_hi⟩
  obtain ⟨hrank, hmin_eq⟩ := rank_mul_eq_and_minPosSingularValue_eq S hr1 hAr hc₂ hbot_lo
  refine ⟨hrank, htop_lo, htop_hi, ?_, ?_⟩
  · simpa [hmin_eq] using hbot_lo
  · simpa [hmin_eq] using hbot_hi

/-- Two-sided rank-relative condition-number preservation implied by
`Matrix.SingleSketchExtremeValuesConjecture`: on the conjecture's good event, `(S * A).rank = r`
and `(c₁ / C₂) * A.rankCondNumber ≤ (S * A).rankCondNumber ≤ (C₁ / c₂) * A.rankCondNumber` with
probability at least `1 - δ`. -/
theorem SingleSketchExtremeValuesConjecture.exists_rankCondNumber_sandwich
    (hconj : SingleSketchExtremeValuesConjecture) :
    ∃ (C c₁ C₁ c₂ C₂ δ : ℝ),
      0 < C ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < δ ∧ δ < 1 / 3 ∧
      ∀ (m n r s : ℕ), 1 ≤ r → r ≤ min m n → C * (r : ℝ) * Real.log ((r : ℝ) + 1) ≤ (s : ℝ) →
        ∃ μ : Measure (Matrix (Fin s) (Fin m) ℝ), IsProbabilityMeasure μ ∧
          ∀ (A : Matrix (Fin m) (Fin n) ℝ), A.rank = r →
            1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
              (S * A).rank = r ∧
                (c₁ / C₂) * A.rankCondNumber ≤ (S * A).rankCondNumber ∧
                (S * A).rankCondNumber ≤ (C₁ / c₂) * A.rankCondNumber} := by
  open scoped Matrix.Norms.L2Operator in
  rcases hconj.exists_rank_and_minPosSingularValue_preserving with
    ⟨C, c₁, C₁, c₂, C₂, δ, hC, hc₁, hC₁, hc₂, hC₂, hδ0, hδ13, hspec⟩
  refine ⟨C, c₁, C₁, c₂, C₂, δ, hC, hc₁, hC₁, hc₂, hC₂, hδ0, hδ13, fun m n r s hr1 hrmin hs ↦ ?_⟩
  obtain ⟨μ, hprob, hA⟩ := hspec m n r s hr1 hrmin hs
  refine ⟨μ, hprob, fun A hAr ↦ ?_⟩
  have hAne : A ≠ 0 := by
    intro hA0
    rw [hA0, rank_zero] at hAr
    omega
  have hminA_pos : 0 < A.minPosSingularValue := minPosSingularValue_pos_iff.mpr hAne
  refine (hA A hAr).trans (measureReal_mono fun S hS ↦ ?_)
  rcases hS with ⟨hrank, htop_lo, htop_hi, hbot_lo, hbot_hi⟩
  rw [← l2_opNorm_eq_singularValues_zero, ← l2_opNorm_eq_singularValues_zero] at htop_lo htop_hi
  have hminSA_pos : 0 < (S * A).minPosSingularValue :=
    lt_of_lt_of_le (mul_pos hc₂ hminA_pos) hbot_lo
  refine ⟨hrank, ?_, ?_⟩
  · rw [rankCondNumber_def, rankCondNumber_def]
    calc
      (c₁ / C₂) * (‖A‖ / A.minPosSingularValue)
          = (c₁ * ‖A‖) / (C₂ * A.minPosSingularValue) := by ring
      _ ≤ ‖S * A‖ / (S * A).minPosSingularValue :=
          div_le_div₀ (norm_nonneg (S * A)) htop_lo hminSA_pos hbot_hi
  · rw [rankCondNumber_def, rankCondNumber_def]
    calc
      ‖S * A‖ / (S * A).minPosSingularValue
          ≤ (C₁ * ‖A‖) / (c₂ * A.minPosSingularValue) :=
          div_le_div₀ (mul_nonneg hC₁.le (norm_nonneg A)) htop_hi (mul_pos hc₂ hminA_pos) hbot_lo
      _ = (C₁ / c₂) * (‖A‖ / A.minPosSingularValue) := by ring

/-- Upper rank-relative condition-number preservation implied by
`Matrix.SingleSketchExtremeValuesConjecture`:
`(S * A).rankCondNumber ≤ (C₁ / c₂) * A.rankCondNumber`
holds with probability at least `1 - δ` for every rank-`r` matrix `A`. -/
theorem SingleSketchExtremeValuesConjecture.exists_rankCondNumber_le
    (hconj : SingleSketchExtremeValuesConjecture) :
    ∃ (C c₁ C₁ c₂ C₂ δ : ℝ),
      0 < C ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < δ ∧ δ < 1 / 3 ∧
      ∀ (m n r s : ℕ), 1 ≤ r → r ≤ min m n → C * (r : ℝ) * Real.log ((r : ℝ) + 1) ≤ (s : ℝ) →
        ∃ μ : Measure (Matrix (Fin s) (Fin m) ℝ), IsProbabilityMeasure μ ∧
          ∀ (A : Matrix (Fin m) (Fin n) ℝ), A.rank = r →
            1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ |
              (S * A).rankCondNumber ≤ (C₁ / c₂) * A.rankCondNumber} := by
  rcases hconj.exists_rankCondNumber_sandwich with
    ⟨C, c₁, C₁, c₂, C₂, δ, hC, hc₁, hC₁, hc₂, hC₂, hδ0, hδ13, hspec⟩
  refine ⟨C, c₁, C₁, c₂, C₂, δ, hC, hc₁, hC₁, hc₂, hC₂, hδ0, hδ13, fun m n r s hr1 hrmin hs ↦ ?_⟩
  obtain ⟨μ, hprob, hA⟩ := hspec m n r s hr1 hrmin hs
  exact ⟨μ, hprob, fun A hAr ↦ (hA A hAr).trans (measureReal_mono fun _ hS ↦ hS.2.2)⟩

end Consequences

end Matrix
