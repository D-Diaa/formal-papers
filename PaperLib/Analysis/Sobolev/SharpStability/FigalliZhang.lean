module

public import PaperLib.Analysis.Sobolev.SharpStability.GlobalStability
public import PaperLib.Analysis.Sobolev.SharpStability.SubquadraticGap
public import PaperLib.Analysis.Sobolev.SharpStability.SuperquadraticGap

/-!
# Quantitative Gradient Stability of the Sharp Euclidean Sobolev Inequality

This module combines subquadratic local coercivity (`SubquadraticGap`), superquadratic local
coercivity (`SuperquadraticGap`), and the qualitative bubble-convergence and group-action global
reduction (`GlobalStability`) to prove unconditional Figalli–Zhang quantitative Euclidean gradient
stability in `D^{1,p}_0(ℝⁿ)` across the entire subcritical moment range `n ≥ 2` and
`2n / (n + 2) < p < n`.

## Main declarations

* `TauCeti.exists_talenti_gradient_stability_d1p0`:
  unconditional Figalli–Zhang quantitative Euclidean gradient stability in `D^{1,p}_0(ℝⁿ)` with
  explicit `talentiBubbleD1p0` approximant for `n ≥ 2` and `2n / (n + 2) < p < n`.
* `TauCeti.exists_figalli_zhang_stability`:
  unconditional Figalli–Zhang quantitative Euclidean gradient stability in existential `U : D1p0`
  form matching downstream `L^{p*}`-a.e. Talenti bubble interfaces.
* `TauCeti.figalli_zhang_stability_witness`:
  concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`p = 2`).
-/

public section

noncomputable section

open MeasureTheory Metric Module Real Set
open scoped ENNReal

namespace TauCeti

/-! ### 1. Unconditional Figalli–Zhang Quantitative Gradient Stability in `D^{1,p}_0(ℝⁿ)` -/

section FigalliZhang

/-- **Unconditional local Figalli–Zhang quantitative gradient stability** around
`talentiProfileD1p0` for `n ≥ 2` and `2n / (n + 2) < p < n`. -/
private theorem exists_local_talenti_gradient_stability {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp_lo : 2 * (n : ℝ) / ((n : ℝ) + 2) < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ δ > 0, ∃ C > 0,
      ∀ v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
        ‖v - talentiProfileD1p0 n p‖ < δ →
        ∃ (c lam : ℝ), 0 < c ∧ 0 < lam ∧ ∃ y₀ : EuclideanSpace ℝ (Fin n),
          ‖v - talentiBubbleD1p0 n p c lam y₀‖ ^ max 2 p ≤
            C * (sharpSobolevConst n p ^ p * ‖v‖ ^ p -
              ‖D1p0.sobolevEmbeddingL
                (sobolevConjugate_inv_add_finrank_inv_of_pos
                  (zero_lt_one.trans
                    (one_lt_and_two_lt_sobolevConjugate_of_two_mul_div_lt hn hp_lo hpn).1) hpn)
                v‖ ^ p) := by
  obtain ⟨hp1, hps2⟩ := one_lt_and_two_lt_sobolevConjugate_of_two_mul_div_lt hn hp_lo hpn
  rcases le_or_gt p 2 with hp2 | hp2
  · obtain ⟨δ, hδ, C, hC, hloc⟩ :=
      exists_local_talenti_gradient_stability_of_le_two hp1 hp2 hpn hps2
    refine ⟨δ, hδ, C, hC, fun v hv ↦ ?_⟩
    obtain ⟨c, lam, hc, hlam, y₀, hineq⟩ := hloc v hv
    exact ⟨c, lam, hc, hlam, y₀, by rw [max_eq_left hp2, Real.rpow_two]; exact hineq⟩
  · exact exists_local_talenti_gradient_stability_of_two_le hp2.le hpn

/-- **Figalli–Zhang quantitative gradient stability for the sharp Euclidean Sobolev inequality**:
for `n ≥ 2` and `2n / (n + 2) < p < n`, there exists `C = C(n, p) > 0` such that for every nonzero
`u ∈ D^{1,p}_0(ℝⁿ)`, there exist `c ≠ 0`, `lam > 0`, and `y₀ ∈ ℝⁿ` satisfying
`(‖u - talentiBubbleD1p0 n p c lam y₀‖ / ‖u‖) ^ max 2 p ≤`
`C * (S_{n,p} * ‖u‖ / ‖sobolevEmbeddingL u‖ - 1)`. -/
theorem exists_talenti_gradient_stability_d1p0 {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp_lo : 2 * (n : ℝ) / ((n : ℝ) + 2) < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ C_fz > 0,
      ∀ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
        u ≠ 0 →
        ∃ (c lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)),
          c ≠ 0 ∧ 0 < lam ∧
          (‖u - talentiBubbleD1p0 n p c lam y₀‖ / ‖u‖) ^ max 2 p ≤
            C_fz * (sharpSobolevConst n p * ‖u‖ /
              ‖D1p0.sobolevEmbeddingL
                (sobolevConjugate_inv_add_finrank_inv_of_pos
                  (zero_lt_one.trans
                    (one_lt_and_two_lt_sobolevConjugate_of_two_mul_div_lt hn hp_lo hpn).1) hpn)
                u‖ - 1) :=
  exists_talenti_gradient_stability_d1p0_of_local hn hp_lo hpn
    (exists_local_talenti_gradient_stability hn hp_lo hpn)

/-- **Existential `D^{1,p}_0` form of Figalli–Zhang quantitative gradient stability**
(`n ≥ 2`, `2n / (n + 2) < p < n`): for any proof `hexp` of the critical Sobolev exponent
identity, there exists `C_fz > 0` such that every nonzero `u ∈ D^{1,p}_0(ℝⁿ)` is approximated
by some `U ∈ D^{1,p}_0(ℝⁿ)` with `sobolevEmbeddingL hexp U =ᵐ[volume] talentiBubble p c lam y₀`
and `(‖u - U‖ / ‖u‖) ^ max 2 p ≤ C_fz * (S_{n,p} * ‖u‖ / ‖sobolevEmbeddingL hexp u‖ - 1)`. -/
theorem exists_figalli_zhang_stability {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp_lo : 2 * (n : ℝ) / ((n : ℝ) + 2) < p) (hpn : p < n)
    (hexp : (ENNReal.ofReal (sobolevConjugate n p))⁻¹ +
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹) :
    ∃ C_fz > 0, ∀ [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
        (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      u ≠ 0 →
      ∃ (c lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
          (U : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
        c ≠ 0 ∧ 0 < lam ∧
        (∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
          (D1p0.sobolevEmbeddingL hexp U : EuclideanSpace ℝ (Fin n) → ℝ) y =
            talentiBubble p c lam y₀ y) ∧
        (‖u - U‖ / ‖u‖) ^ max 2 p ≤
          C_fz * (sharpSobolevConst n p * ‖u‖ /
            ‖D1p0.sobolevEmbeddingL hexp u‖ - 1) := by
  have hp : 1 < p := (one_lt_and_two_lt_sobolevConjugate_of_two_mul_div_lt hn hp_lo hpn).1
  let hfact₀ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_lt hp⟩
  obtain ⟨C_fz, hC_fz, hstab⟩ :=
    @exists_figalli_zhang_stability_of_local n p hn hp_lo hpn hfact₀ hexp
      (@exists_local_talenti_gradient_stability n p hn hp_lo hpn hfact₀)
  refine ⟨C_fz, hC_fz, fun {hfact} u hu ↦ ?_⟩
  cases Subsingleton.elim hfact₀ hfact
  exact hstab u hu

end FigalliZhang

/-! ### 2. Concrete `[Nontrivial]` Non-Vacuity Witness -/

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`p = 2`):
`D^{1,2}_0(ℝ³)` is nontrivial (`talentiProfileD1p0 3 2 ≠ 0`) and Figalli–Zhang quantitative
gradient stability holds unconditionally at `(n, p) = (3, 2)`. -/
theorem figalli_zhang_stability_witness :
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 : ℝ)) :=
      ⟨one_le_ofReal_of_one_lt (by norm_num)⟩
    Nontrivial (D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ (ENNReal.ofReal 2)) ∧
      ∃ C_fz > 0,
        ∀ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ (ENNReal.ofReal 2),
          u ≠ 0 →
          ∃ (c lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin 3)),
            c ≠ 0 ∧ 0 < lam ∧
            (‖u - talentiBubbleD1p0 3 2 c lam y₀‖ / ‖u‖) ^ max 2 (2 : ℝ) ≤
              C_fz * (sharpSobolevConst 3 2 * ‖u‖ /
                ‖D1p0.sobolevEmbeddingL
                  (sobolevConjugate_inv_add_finrank_inv_of_pos (by norm_num)
                    (by norm_num : (2 : ℝ) < 3))
                  u‖ - 1) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 : ℝ)) :=
    ⟨one_le_ofReal_of_one_lt (by norm_num)⟩
  refine ⟨⟨⟨talentiProfileD1p0 3 2, 0, fun h ↦ ?_⟩⟩,
    exists_talenti_gradient_stability_d1p0 (by norm_num) (by norm_num) (by norm_num)⟩
  have hn := norm_talentiProfileD1p0 (n := 3) (p := 2) (by norm_num) (by norm_num)
  rw [h, norm_zero] at hn
  exact (inv_pos.mpr (sharpSobolevConst_pos (n := 3) (p := 2) (by norm_num) (by norm_num))).ne hn

end Witness

end TauCeti

end
