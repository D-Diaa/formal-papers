module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import PaperLib.NumberTheory.ExponentialSum.PolynomialCosineSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atomless Spectral Measures for Polynomial Negative Cosine Averages

Given any integer polynomial `p : Polynomial ℤ` satisfying `p.eval 0 = 0` and `1 < p.natDegree`,
this module (in `namespace PaperLib.MeasureTheory`) constructs an atomless (`NullSingletonClass`)
Borel probability measure `σ` on the additive circle `AddCircle (2 * Real.pi)` whose Fourier
cosine integrals satisfy `∫ θ, (fourier (p.eval (∑ i ∈ s, x i)) θ).re ∂σ ≤ -1 / 4` along
strictly increasing finite-sums configurations `x : Fin r → ℤ` for every `r ≥ 1`.

The measure `σ` is obtained as the pushforward of an infinite product of uniform finite
probability measures on `∏ r : ℕ, Fin (2 ^ (2 * (r + 1) + 1))` along a rapidly convergent
frequency series constructed recursively via
`PaperLib.Polynomial.exists_finset_fs_cos_average_le_neg_one_third`.

All theorems are proved under standard Lean axioms.

## Main results

- `PaperLib.MeasureTheory.exists_prob_nullSingletonClass_spectralMeasure_poly_fourier_le`:
  existence of an atomless Borel probability measure `σ` on `AddCircle (2 * Real.pi)` with
  uniform `-1 / 4` Fourier cosine bounds along arbitrarily long finite-sums configurations.
- `PaperLib.MeasureTheory.exists_spectralMeasure_sq_fourier_le`: concrete quadratic specialization
  for `p = Polynomial.X ^ 2`.
- `PaperLib.MeasureTheory.not_exists_dirac_zero_poly_fourier_le` and
  `PaperLib.MeasureTheory.not_exists_linear_spectralMeasure_poly_fourier_le`: boundary and
  sharpness results showing necessity of `NullSingletonClass` and `1 < p.natDegree`.

## References

- R. Zelada, *Failure of Khintchine-type results along the polynomial image of $\mathrm{IP}_0$
  sets*, Discrete Contin. Dyn. Syst. **44** (2024), no. 5, 1475–1494.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

section Helpers

private structure PolyStageState (p : Polynomial ℤ) (r : ℕ) where
  Q : ℕ
  D_prev : ℕ
  D : ℕ
  M : ℕ
  Qmax : ℕ
  Mmax : ℕ
  x : Fin (r + 1) → ℤ
  num : Fin (2 ^ (2 * (r + 1) + 1)) → ℤ
  δ : ℝ
  hQ : 1 ≤ Q
  hD_prev : 1 ≤ D_prev
  hD_eq : D = D_prev * Q
  hM_eq : M = 1 + ∑ s : Finset (Fin (r + 1)), (p.eval (∑ i ∈ s, x i)).natAbs
  hQmax : 1 ≤ Qmax
  hMmax : 1 ≤ Mmax
  hδ_pos : 0 < δ
  hδ_le : δ ≤ 1 / (128 * (Mmax : ℝ) * (Qmax : ℝ) * (2 : ℝ) ^ r)
  hx_strict : StrictMono x
  hx_dvd : ∀ i, (D_prev : ℤ) ∣ x i
  hnum_bound : ∀ ω, |(num ω : ℝ) / (Q : ℝ)| ≤ δ
  hnum_card : ∀ c : ℤ, (Finset.univ.filter fun ω ↦ num ω = c).card ≤ 2 ^ (2 * (r + 1))
  hcos_avg : ∀ s : Finset (Fin (r + 1)), s.Nonempty →
    ((2 ^ (2 * (r + 1) + 1) : ℝ)⁻¹ * ∑ ω : Fin (2 ^ (2 * (r + 1) + 1)),
      Real.cos (2 * Real.pi * ((p.eval (∑ i ∈ s, x i) : ℤ) : ℝ) *
        ((num ω : ℝ) / (Q : ℝ)))) ≤ -1 / 3

private noncomputable def stageZero {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) : PolyStageState p 0 :=
  let δ : ℝ := 1 / (128 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (2 : ℝ) ^ 0)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hex := PaperLib.Polynomial.exists_finset_fs_cos_average_le_neg_one_third hp0 hdeg
    (r := 1) (D := 1) (by omega) (by omega) hδ_pos
  let Q : ℕ := Classical.choose hex
  have hex1 := Classical.choose_spec hex
  let x : Fin 1 → ℤ := Classical.choose hex1
  have hex2 := Classical.choose_spec hex1
  let num : Fin (2 ^ (2 * 1 + 1)) → ℤ := Classical.choose hex2
  have hspec := Classical.choose_spec hex2
  { Q := Q
    D_prev := 1
    D := 1 * Q
    M := 1 + ∑ s : Finset (Fin 1), (p.eval (∑ i ∈ s, x i)).natAbs
    Qmax := 1
    Mmax := 1
    x := x
    num := num
    δ := δ
    hQ := hspec.1
    hD_prev := le_rfl
    hD_eq := rfl
    hM_eq := rfl
    hQmax := le_rfl
    hMmax := le_rfl
    hδ_pos := hδ_pos
    hδ_le := le_rfl
    hx_strict := hspec.2.1
    hx_dvd := hspec.2.2.1
    hnum_bound := hspec.2.2.2.1
    hnum_card := hspec.2.2.2.2.1
    hcos_avg := hspec.2.2.2.2.2 }

private noncomputable def stageSucc {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) {r : ℕ} (st : PolyStageState p r) :
    PolyStageState p (r + 1) :=
  let D_prev : ℕ := st.D
  have hD_prev : 1 ≤ D_prev := by
    dsimp [D_prev]; rw [st.hD_eq]; exact Nat.mul_pos st.hD_prev st.hQ
  let Qmax : ℕ := max st.Qmax st.Q
  let Mmax : ℕ := max st.Mmax st.M
  have hQmax : 1 ≤ Qmax := le_trans st.hQmax (le_max_left _ _)
  have hMmax : 1 ≤ Mmax := le_trans st.hMmax (le_max_left _ _)
  let δ : ℝ := 1 / (128 * (Mmax : ℝ) * (Qmax : ℝ) * (2 : ℝ) ^ (r + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hex := PaperLib.Polynomial.exists_finset_fs_cos_average_le_neg_one_third hp0 hdeg
    (r := r + 2) (D := D_prev) (by omega) hD_prev hδ_pos
  let Q : ℕ := Classical.choose hex
  have hex1 := Classical.choose_spec hex
  let x : Fin (r + 2) → ℤ := Classical.choose hex1
  have hex2 := Classical.choose_spec hex1
  let num : Fin (2 ^ (2 * (r + 2) + 1)) → ℤ := Classical.choose hex2
  have hspec := Classical.choose_spec hex2
  { Q := Q
    D_prev := D_prev
    D := D_prev * Q
    M := 1 + ∑ s : Finset (Fin (r + 2)), (p.eval (∑ i ∈ s, x i)).natAbs
    Qmax := Qmax
    Mmax := Mmax
    x := x
    num := num
    δ := δ
    hQ := hspec.1
    hD_prev := hD_prev
    hD_eq := rfl
    hM_eq := rfl
    hQmax := hQmax
    hMmax := hMmax
    hδ_pos := hδ_pos
    hδ_le := le_rfl
    hx_strict := hspec.2.1
    hx_dvd := hspec.2.2.1
    hnum_bound := hspec.2.2.2.1
    hnum_card := hspec.2.2.2.2.1
    hcos_avg := hspec.2.2.2.2.2 }

private noncomputable def stage {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) : (r : ℕ) → PolyStageState p r
  | 0 => stageZero hp0 hdeg
  | r + 1 => stageSucc hp0 hdeg (stage hp0 hdeg r)

private lemma stage_M_pos {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (r : ℕ) : 1 ≤ (stage hp0 hdeg r).M := by
  rw [(stage hp0 hdeg r).hM_eq]
  omega

private lemma stage_M_le_Mmax {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) {k r : ℕ} (hkr : k < r) :
    (stage hp0 hdeg k).M ≤ (stage hp0 hdeg r).Mmax := by
  refine Nat.le_induction ?_ (fun m _ hm ↦ ?_) r hkr
  · exact le_max_right _ _
  · exact hm.trans (le_max_left _ _)

private lemma stage_Q_le_Qmax {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) {k r : ℕ} (hkr : k < r) :
    (stage hp0 hdeg k).Q ≤ (stage hp0 hdeg r).Qmax := by
  refine Nat.le_induction ?_ (fun m _ hm ↦ ?_) r hkr
  · exact le_max_right _ _
  · exact hm.trans (le_max_left _ _)

private lemma stage_Q_dvd_D_prev {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) {k r : ℕ} (hkr : k < r) :
    (stage hp0 hdeg k).Q ∣ (stage hp0 hdeg r).D_prev := by
  refine Nat.le_induction ?_ (fun m _ hm ↦ ?_) r hkr
  · change (stage hp0 hdeg k).Q ∣ (stage hp0 hdeg k).D
    rw [(stage hp0 hdeg k).hD_eq]
    exact dvd_mul_left _ _
  · change (stage hp0 hdeg k).Q ∣ (stage hp0 hdeg m).D
    rw [(stage hp0 hdeg m).hD_eq]
    exact dvd_mul_of_dvd_left hm _

private lemma dvd_eval_of_eval_zero {p : Polynomial ℤ} (hp0 : p.eval 0 = 0) (a : ℤ) :
    a ∣ p.eval a := by
  have hc0 : p.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hp0]
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', hc0, pow_zero, mul_one, add_zero]
  refine Finset.dvd_sum fun m _ ↦ ?_
  rw [pow_succ']
  exact dvd_mul_of_dvd_right (dvd_mul_right a (a ^ m)) _

private abbrev StageCoord (r : ℕ) : Type := Fin (2 ^ (2 * (r + 1) + 1))

private abbrev StageSpace : Type := Π r : ℕ, StageCoord r

private noncomputable def stageUnif (r : ℕ) : Measure (StageCoord r) :=
  ((2 ^ (2 * (r + 1) + 1) : ℝ≥0∞)⁻¹) • Measure.count

private lemma stageUnif_isProbability (r : ℕ) : IsProbabilityMeasure (stageUnif r) := by
  refine ⟨?_⟩
  rw [stageUnif, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  push_cast
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num))

private lemma stageUnif_singleton (r : ℕ) (a : StageCoord r) :
    stageUnif r {a} = (2 ^ (2 * (r + 1) + 1) : ℝ≥0∞)⁻¹ := by
  rw [stageUnif, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

private noncomputable def stageTerm {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (r : ℕ) (a : StageCoord r) : ℝ :=
  ((stage hp0 hdeg r).num a : ℝ) / ((stage hp0 hdeg r).Q : ℝ)

private lemma abs_stageTerm_le_delta {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (r : ℕ) (a : StageCoord r) :
    |stageTerm hp0 hdeg r a| ≤ (stage hp0 hdeg r).δ :=
  (stage hp0 hdeg r).hnum_bound a

private lemma abs_stageTerm_le_inv_pow {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (r : ℕ) (a : StageCoord r) :
    |stageTerm hp0 hdeg r a| ≤ (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ r := by
  have hM : (1 : ℝ) ≤ ((stage hp0 hdeg r).Mmax : ℝ) := by
    exact_mod_cast (stage hp0 hdeg r).hMmax
  have hQ : (1 : ℝ) ≤ ((stage hp0 hdeg r).Qmax : ℝ) := by
    exact_mod_cast (stage hp0 hdeg r).hQmax
  have hpow : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hden : 128 * (2 : ℝ) ^ r ≤
      128 * ((stage hp0 hdeg r).Mmax : ℝ) * ((stage hp0 hdeg r).Qmax : ℝ) * (2 : ℝ) ^ r := by
    have hMQ : (1 : ℝ) ≤ ((stage hp0 hdeg r).Mmax : ℝ) * ((stage hp0 hdeg r).Qmax : ℝ) := by
      nlinarith
    nlinarith
  have hle : (stage hp0 hdeg r).δ ≤ 1 / (128 * (2 : ℝ) ^ r) :=
    (stage hp0 hdeg r).hδ_le.trans (one_div_le_one_div_of_le (by positivity) hden)
  have h1 : |stageTerm hp0 hdeg r a| ≤ 1 / (128 * (2 : ℝ) ^ r) :=
    (abs_stageTerm_le_delta hp0 hdeg r a).trans hle
  refine h1.trans_eq ?_
  calc 1 / (128 * (2 : ℝ) ^ r)
      = (1 / 128 : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by ring
    _ = (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ r := by simp only [one_div, ← inv_pow]

private lemma summable_stageTerm {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (ω : StageSpace) :
    Summable (fun r ↦ stageTerm hp0 hdeg r (ω r)) := by
  refine Summable.of_norm_bounded (g := fun r : ℕ ↦ (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ r) ?_ ?_
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 128)
  · intro r; exact abs_stageTerm_le_inv_pow hp0 hdeg r (ω r)

private lemma abs_tsum_geom_le {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ j : ℕ, |f j| ≤ C * (1 / 2 : ℝ) ^ j) :
    |∑' j, f j| ≤ 2 * C := by
  have hsum : Summable (fun j : ℕ ↦ C * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hf_sum : Summable f :=
    Summable.of_norm_bounded hsum (fun j ↦ by simpa [Real.norm_eq_abs] using hf j)
  have hnorm : Summable (fun j : ℕ ↦ ‖f j‖) := hf_sum.norm
  have h1 : ‖∑' j, f j‖ ≤ ∑' j, ‖f j‖ := norm_tsum_le_tsum_norm hnorm
  have h2 : ∑' j, ‖f j‖ ≤ ∑' j, C * (1 / 2 : ℝ) ^ j :=
    hnorm.tsum_le_tsum (fun j ↦ by simpa [Real.norm_eq_abs] using hf j) hsum
  have h3 : ∑' j : ℕ, C * (1 / 2 : ℝ) ^ j = 2 * C := by
    rw [tsum_mul_left, tsum_geometric_two]; ring
  have hle : |∑' j, f j| ≤ 2 * C := (h1.trans h2).trans_eq h3
  exact hle.trans (le_refl _)

private lemma abs_tsum_stageTerm_le {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (ω : StageSpace) :
    |∑' r, stageTerm hp0 hdeg r (ω r)| ≤ 1 / 64 := by
  have h := abs_tsum_geom_le (C := 1 / 128)
    (fun r ↦ abs_stageTerm_le_inv_pow hp0 hdeg r (ω r))
  exact h.trans_eq (by norm_num)

private lemma abs_stageTerm_shift_le {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (k j : ℕ) (a : StageCoord (j + (k + 1))) :
    |stageTerm hp0 hdeg (j + (k + 1)) a| ≤
      (1 / (256 * ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ))) *
        (1 / 2 : ℝ) ^ j := by
  have hkj : k < j + (k + 1) := by omega
  have hM_pos : (0 : ℝ) < ((stage hp0 hdeg k).M : ℝ) := by
    exact_mod_cast stage_M_pos hp0 hdeg k
  have hQ_pos : (0 : ℝ) < ((stage hp0 hdeg k).Q : ℝ) := by
    exact_mod_cast (stage hp0 hdeg k).hQ
  have hM_le : ((stage hp0 hdeg k).M : ℝ) ≤ ((stage hp0 hdeg (j + (k + 1))).Mmax : ℝ) := by
    exact_mod_cast stage_M_le_Mmax hp0 hdeg hkj
  have hQ_le : ((stage hp0 hdeg k).Q : ℝ) ≤ ((stage hp0 hdeg (j + (k + 1))).Qmax : ℝ) := by
    exact_mod_cast stage_Q_le_Qmax hp0 hdeg hkj
  have hpow_ge : 2 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + (k + 1)) := by
    have hexp : j + (k + 1) = j + 1 + k := by omega
    rw [hexp, pow_add, pow_add, pow_one]
    have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by omega)
    have hj0 : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
    nlinarith
  have hMQ : ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ) ≤
      ((stage hp0 hdeg (j + (k + 1))).Mmax : ℝ) *
        ((stage hp0 hdeg (j + (k + 1))).Qmax : ℝ) :=
    mul_le_mul hM_le hQ_le hQ_pos.le (by positivity)
  have hden : 256 * ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ) * (2 : ℝ) ^ j ≤
      128 * ((stage hp0 hdeg (j + (k + 1))).Mmax : ℝ) *
        ((stage hp0 hdeg (j + (k + 1))).Qmax : ℝ) * (2 : ℝ) ^ (j + (k + 1)) := by
    calc 256 * ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ) * (2 : ℝ) ^ j
        = 128 * (((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ)) *
            (2 * (2 : ℝ) ^ j) := by ring
      _ ≤ 128 * (((stage hp0 hdeg (j + (k + 1))).Mmax : ℝ) *
            ((stage hp0 hdeg (j + (k + 1))).Qmax : ℝ)) * (2 : ℝ) ^ (j + (k + 1)) := by
          gcongr
      _ = 128 * ((stage hp0 hdeg (j + (k + 1))).Mmax : ℝ) *
            ((stage hp0 hdeg (j + (k + 1))).Qmax : ℝ) * (2 : ℝ) ^ (j + (k + 1)) := by ring
  have hle : |stageTerm hp0 hdeg (j + (k + 1)) a| ≤
      1 / (256 * ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ) * (2 : ℝ) ^ j) :=
    (abs_stageTerm_le_delta hp0 hdeg (j + (k + 1)) a).trans
      ((stage hp0 hdeg (j + (k + 1))).hδ_le.trans
        (one_div_le_one_div_of_le (by positivity) hden))
  refine hle.trans_eq ?_
  calc 1 / (256 * ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ) * (2 : ℝ) ^ j)
      = (1 / (256 * ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ))) *
          ((2 : ℝ) ^ j)⁻¹ := by ring
    _ = (1 / (256 * ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ))) *
          (1 / 2 : ℝ) ^ j := by simp only [one_div, ← inv_pow]

private lemma abs_tsum_tail_le {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (k : ℕ) (ω : StageSpace) :
    |∑' j, stageTerm hp0 hdeg (j + (k + 1)) (ω (j + (k + 1)))| ≤
      1 / (128 * ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ)) := by
  have h := abs_tsum_geom_le
    (C := 1 / (256 * ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ)))
    (fun j ↦ abs_stageTerm_shift_le hp0 hdeg k j (ω (j + (k + 1))))
  exact h.trans_eq (by ring)

private noncomputable def phaseMap {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (ω : StageSpace) : AddCircle (2 * Real.pi) :=
  ((2 * Real.pi * ∑' r, stageTerm hp0 hdeg r (ω r) : ℝ) : AddCircle (2 * Real.pi))

private lemma measurable_phaseMap {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) : Measurable (phaseMap hp0 hdeg) := by
  have hpart (N : ℕ) : Measurable (fun ω : StageSpace ↦
      ∑ r ∈ Finset.range N, stageTerm hp0 hdeg r (ω r)) :=
    Finset.measurable_sum _ fun r _ ↦
      (measurable_of_finite (stageTerm hp0 hdeg r)).comp (measurable_pi_apply r)
  have hlim : Tendsto (fun N (ω : StageSpace) ↦ ∑ r ∈ Finset.range N, stageTerm hp0 hdeg r (ω r))
      atTop (𝓝 fun ω ↦ ∑' r, stageTerm hp0 hdeg r (ω r)) :=
    tendsto_pi_nhds.mpr fun ω ↦ (summable_stageTerm hp0 hdeg ω).hasSum.tendsto_sum_nat
  have htsum : Measurable (fun ω : StageSpace ↦ ∑' r, stageTerm hp0 hdeg r (ω r)) :=
    measurable_of_tendsto_metrizable hpart hlim
  exact (AddCircle.continuous_mk' (2 * Real.pi)).measurable.comp (measurable_const.mul htsum)

private lemma num_eq_of_phaseMap_eq {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) {k : ℕ} {ω ω' : StageSpace}
    (hphase : phaseMap hp0 hdeg ω = phaseMap hp0 hdeg ω')
    (hpref : ∀ j < k, ω j = ω' j) :
    (stage hp0 hdeg k).num (ω k) = (stage hp0 hdeg k).num (ω' k) := by
  have hsub_zero : (((2 * Real.pi * ∑' r, stageTerm hp0 hdeg r (ω r) -
      2 * Real.pi * ∑' r, stageTerm hp0 hdeg r (ω' r) : ℝ) : AddCircle (2 * Real.pi))) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact hphase
  rw [AddCircle.coe_eq_zero_iff] at hsub_zero
  rcases hsub_zero with ⟨m, hm⟩
  have h2pi : 2 * Real.pi ≠ 0 := by positivity
  have hm_eq : (m : ℝ) = (∑' r, stageTerm hp0 hdeg r (ω r)) -
      (∑' r, stageTerm hp0 hdeg r (ω' r)) := by
    rw [zsmul_eq_mul] at hm
    have hm' : (m : ℝ) * (2 * Real.pi) =
        ((∑' r, stageTerm hp0 hdeg r (ω r)) - (∑' r, stageTerm hp0 hdeg r (ω' r))) *
        (2 * Real.pi) := by linarith
    exact mul_right_cancel₀ h2pi hm'
  have hm_abs : |(m : ℝ)| < 1 := by
    rw [hm_eq]
    have h1 := abs_tsum_stageTerm_le hp0 hdeg ω
    have h2 := abs_tsum_stageTerm_le hp0 hdeg ω'
    linarith [abs_sub (∑' r, stageTerm hp0 hdeg r (ω r)) (∑' r, stageTerm hp0 hdeg r (ω' r))]
  have hm_zero : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hm_abs)
  rw [hm_zero, Int.cast_zero, eq_comm, sub_eq_zero] at hm_eq
  have hsp1 := (summable_stageTerm hp0 hdeg ω).sum_add_tsum_nat_add (k + 1)
  have hsp2 := (summable_stageTerm hp0 hdeg ω').sum_add_tsum_nat_add (k + 1)
  have hpref_sum : ∑ r ∈ Finset.range k, stageTerm hp0 hdeg r (ω r) =
      ∑ r ∈ Finset.range k, stageTerm hp0 hdeg r (ω' r) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [hpref r (Finset.mem_range.mp hr)]
  rw [Finset.sum_range_succ, hpref_sum] at hsp1
  rw [Finset.sum_range_succ] at hsp2
  have hdiff : stageTerm hp0 hdeg k (ω k) - stageTerm hp0 hdeg k (ω' k) =
      (∑' j, stageTerm hp0 hdeg (j + (k + 1)) (ω' (j + (k + 1)))) -
      (∑' j, stageTerm hp0 hdeg (j + (k + 1)) (ω (j + (k + 1)))) := by linarith
  have hM_ge : (1 : ℝ) ≤ ((stage hp0 hdeg k).M : ℝ) := by
    exact_mod_cast stage_M_pos hp0 hdeg k
  have hQ_pos : (0 : ℝ) < ((stage hp0 hdeg k).Q : ℝ) := by
    exact_mod_cast (stage hp0 hdeg k).hQ
  have htail_bd : |∑' j, stageTerm hp0 hdeg (j + (k + 1)) (ω (j + (k + 1)))| ≤
      1 / (128 * ((stage hp0 hdeg k).Q : ℝ)) := by
    refine (abs_tsum_tail_le hp0 hdeg k ω).trans ?_
    have h1 : 128 * ((stage hp0 hdeg k).Q : ℝ) ≤
        128 * ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ) := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) h1
  have htail_bd' : |∑' j, stageTerm hp0 hdeg (j + (k + 1)) (ω' (j + (k + 1)))| ≤
      1 / (128 * ((stage hp0 hdeg k).Q : ℝ)) := by
    refine (abs_tsum_tail_le hp0 hdeg k ω').trans ?_
    have h1 : 128 * ((stage hp0 hdeg k).Q : ℝ) ≤
        128 * ((stage hp0 hdeg k).M : ℝ) * ((stage hp0 hdeg k).Q : ℝ) := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) h1
  have hterm_diff : |stageTerm hp0 hdeg k (ω k) - stageTerm hp0 hdeg k (ω' k)| ≤
      1 / (64 * ((stage hp0 hdeg k).Q : ℝ)) := by
    rw [hdiff]
    have htri := abs_sub (∑' j, stageTerm hp0 hdeg (j + (k + 1)) (ω' (j + (k + 1))))
      (∑' j, stageTerm hp0 hdeg (j + (k + 1)) (ω (j + (k + 1))))
    have hsum_inv : (1 / (128 * ((stage hp0 hdeg k).Q : ℝ)) : ℝ) +
        1 / (128 * ((stage hp0 hdeg k).Q : ℝ)) = 1 / (64 * ((stage hp0 hdeg k).Q : ℝ)) := by
      field_simp [hQ_pos.ne']
      ring
    linarith
  have hnum_diff : |((stage hp0 hdeg k).num (ω k) - (stage hp0 hdeg k).num (ω' k) : ℤ)| < 1 := by
    have hreal : |(((stage hp0 hdeg k).num (ω k) - (stage hp0 hdeg k).num (ω' k) : ℤ) : ℝ)| ≤
        1 / 64 := by
      have hmul : (((stage hp0 hdeg k).num (ω k) - (stage hp0 hdeg k).num (ω' k) : ℤ) : ℝ) =
          ((stage hp0 hdeg k).Q : ℝ) *
          (stageTerm hp0 hdeg k (ω k) - stageTerm hp0 hdeg k (ω' k)) := by
        simp only [stageTerm]; push_cast; field_simp [hQ_pos.ne']
      rw [hmul, abs_mul, abs_of_pos hQ_pos]
      have := mul_le_mul_of_nonneg_left hterm_diff hQ_pos.le
      refine this.trans_eq ?_
      field_simp [hQ_pos.ne']
    have : |(((stage hp0 hdeg k).num (ω k) - (stage hp0 hdeg k).num (ω' k) : ℤ) : ℝ)| < 1 :=
      hreal.trans_lt (by norm_num)
    exact_mod_cast this
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hnum_diff)

private noncomputable def goodPrefixes {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (θ : AddCircle (2 * Real.pi)) (N : ℕ) :
    Finset (Π j : ↥(Finset.range N), StageCoord j.1) :=
  (Set.toFinite {w : Π j : ↥(Finset.range N), StageCoord j.1 |
    ∃ ω : StageSpace, phaseMap hp0 hdeg ω = θ ∧ (Finset.range N).restrict ω = w}).toFinset

private lemma mem_goodPrefixes_iff {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (θ : AddCircle (2 * Real.pi)) (N : ℕ)
    (w : Π j : ↥(Finset.range N), StageCoord j.1) :
    w ∈ goodPrefixes hp0 hdeg θ N ↔
      ∃ ω : StageSpace, phaseMap hp0 hdeg ω = θ ∧ (Finset.range N).restrict ω = w := by
  simp [goodPrefixes]

private def totalSize : ℕ → ℕ
  | 0 => 1
  | N + 1 => totalSize N * 2 ^ (2 * (N + 1) + 1)

private lemma totalSize_pos (N : ℕ) : 0 < totalSize N := by
  induction N with
  | zero => exact Nat.one_pos
  | succ N ih => exact Nat.mul_pos ih (by positivity)

private lemma prod_stageUnif_const (N : ℕ) :
    (∏ j : ↥(Finset.range N), (2 ^ (2 * (j.1 + 1) + 1) : ℝ≥0∞)⁻¹) =
      (totalSize N : ℝ≥0∞)⁻¹ := by
  have hprod (M : ℕ) :
      (∏ j : ↥(Finset.range M), (2 ^ (2 * (j.1 + 1) + 1) : ℝ≥0∞)⁻¹) =
        ∏ j ∈ Finset.range M, (2 ^ (2 * (j + 1) + 1) : ℝ≥0∞)⁻¹ := by
    rw [Finset.univ_eq_attach, Finset.prod_attach (Finset.range M)
      (fun j ↦ (2 ^ (2 * (j + 1) + 1) : ℝ≥0∞)⁻¹)]
  rw [hprod]
  induction N with
  | zero => simp [totalSize]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, totalSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast (totalSize_pos N).ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]

private lemma prod_stageUnif_singleton (N : ℕ)
    (w : Π j : ↥(Finset.range N), StageCoord j.1) :
    Measure.pi (fun j : ↥(Finset.range N) ↦ stageUnif j.1) {w} =
      (totalSize N : ℝ≥0∞)⁻¹ := by
  have : ∀ i : ↥(Finset.range N), IsProbabilityMeasure (stageUnif i.1) :=
    fun i ↦ stageUnif_isProbability i.1
  rw [Measure.pi_singleton]
  simp_rw [stageUnif_singleton]
  exact prod_stageUnif_const N

private lemma card_goodPrefixes_le {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (θ : AddCircle (2 * Real.pi)) (N : ℕ) :
    2 ^ N * (goodPrefixes hp0 hdeg θ N).card ≤ totalSize N := by
  induction N with
  | zero =>
    have hcard : (goodPrefixes hp0 hdeg θ 0).card ≤ 1 := by
      have huniv : (Finset.univ : Finset (Π j : ↥(Finset.range 0), StageCoord j.1)).card = 1 := by
        rw [Finset.card_univ, Fintype.card_pi]
        exact Finset.prod_empty
      exact (Finset.card_le_univ _).trans_eq huniv
    simpa [totalSize] using hcard
  | succ N ih =>
    let dropLast : (Π j : ↥(Finset.range (N + 1)), StageCoord j.1) →
        (Π j : ↥(Finset.range N), StageCoord j.1) × StageCoord N := fun v ↦
      (fun j ↦ v ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp j.2))⟩,
       v ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N)⟩)
    have hinj : Function.Injective dropLast := by
      intro v₁ v₂ h
      funext ⟨j, hj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
      · exact congrFun (congrArg Prod.fst h) ⟨j, Finset.mem_range.mpr hlt⟩
      · exact congrArg Prod.snd h
    let cOf : (Π j : ↥(Finset.range N), StageCoord j.1) → ℤ := fun w ↦
      if h : w ∈ goodPrefixes hp0 hdeg θ N then
        let ω₀ := Classical.choose ((mem_goodPrefixes_iff hp0 hdeg θ N w).mp h)
        (stage hp0 hdeg N).num (ω₀ N)
      else 0
    let target : Finset ((Π j : ↥(Finset.range N), StageCoord j.1) × StageCoord N) :=
      (goodPrefixes hp0 hdeg θ N).biUnion fun w ↦
        (Finset.univ.filter fun a : StageCoord N ↦ (stage hp0 hdeg N).num a = cOf w).map
          ⟨fun a ↦ (w, a), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    have hsub : (goodPrefixes hp0 hdeg θ (N + 1)).image dropLast ⊆ target := by
      intro p_val hp_mem
      rcases Finset.mem_image.mp hp_mem with ⟨v, hv, rfl⟩
      rcases (mem_goodPrefixes_iff hp0 hdeg θ (N + 1) v).mp hv with ⟨ω, hphase, hres⟩
      let w := (dropLast v).1
      have hw_mem : w ∈ goodPrefixes hp0 hdeg θ N := by
        refine (mem_goodPrefixes_iff hp0 hdeg θ N w).mpr ⟨ω, hphase, ?_⟩
        funext ⟨j, hj⟩
        have hlt := Finset.mem_range.mp hj
        change ω j = v ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt)⟩
        rw [← hres]
        rfl
      let ω₀ := Classical.choose ((mem_goodPrefixes_iff hp0 hdeg θ N w).mp hw_mem)
      have hspec₀ := Classical.choose_spec ((mem_goodPrefixes_iff hp0 hdeg θ N w).mp hw_mem)
      have hpref : ∀ j < N, ω j = ω₀ j := fun j hj ↦ by
        have h1 : (Finset.range N).restrict ω ⟨j, Finset.mem_range.mpr hj⟩ =
            w ⟨j, Finset.mem_range.mpr hj⟩ := by
          change ω j = v ⟨j, _⟩; rw [← hres]; rfl
        have h2 : (Finset.range N).restrict ω₀ ⟨j, Finset.mem_range.mpr hj⟩ =
            w ⟨j, Finset.mem_range.mpr hj⟩ := by rw [hspec₀.2]
        exact h1.trans h2.symm
      have hnum_eq : (stage hp0 hdeg N).num ((dropLast v).2) = cOf w := by
        have hvn : (dropLast v).2 = ω N := by
          change v ⟨N, _⟩ = ω N; rw [← hres]; rfl
        rw [hvn]
        have heq := num_eq_of_phaseMap_eq hp0 hdeg (hphase.trans hspec₀.1.symm) hpref
        simpa [cOf, hw_mem] using heq
      refine Finset.mem_biUnion.mpr ⟨w, hw_mem, Finset.mem_map.mpr ⟨(dropLast v).2, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnum_eq⟩
    have hcard_target : target.card ≤ (goodPrefixes hp0 hdeg θ N).card * 2 ^ (2 * (N + 1)) := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ w ∈ goodPrefixes hp0 hdeg θ N,
            ((Finset.univ.filter fun a : StageCoord N ↦
              (stage hp0 hdeg N).num a = cOf w).map _).card
          = ∑ w ∈ goodPrefixes hp0 hdeg θ N,
              (Finset.univ.filter fun a : StageCoord N ↦ (stage hp0 hdeg N).num a = cOf w).card :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
        _ ≤ ∑ _w ∈ goodPrefixes hp0 hdeg θ N, 2 ^ (2 * (N + 1)) :=
            Finset.sum_le_sum fun w _ ↦ (stage hp0 hdeg N).hnum_card (cOf w)
        _ = (goodPrefixes hp0 hdeg θ N).card * 2 ^ (2 * (N + 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hstep : (goodPrefixes hp0 hdeg θ (N + 1)).card ≤
        (goodPrefixes hp0 hdeg θ N).card * 2 ^ (2 * (N + 1)) := by
      rw [← Finset.card_image_of_injective _ hinj]
      exact (Finset.card_le_card hsub).trans hcard_target
    calc 2 ^ (N + 1) * (goodPrefixes hp0 hdeg θ (N + 1)).card
        ≤ 2 ^ (N + 1) * ((goodPrefixes hp0 hdeg θ N).card * 2 ^ (2 * (N + 1))) :=
          Nat.mul_le_mul_left _ hstep
      _ = (2 ^ N * (goodPrefixes hp0 hdeg θ N).card) * (2 * 2 ^ (2 * (N + 1))) := by
          rw [pow_succ]; ring
      _ ≤ totalSize N * 2 ^ (2 * (N + 1) + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ ih
      _ = totalSize (N + 1) := rfl

private lemma spectralMeasure_nullSingletonClass {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) :
    let : ∀ r, IsProbabilityMeasure (stageUnif r) := stageUnif_isProbability
    NullSingletonClass ((Measure.infinitePi stageUnif).map (phaseMap hp0 hdeg)) := by
  have : ∀ r, IsProbabilityMeasure (stageUnif r) := stageUnif_isProbability
  refine ⟨fun θ ↦ ?_⟩
  rw [Measure.map_apply (measurable_phaseMap hp0 hdeg) (MeasurableSet.singleton θ)]
  let P_σ := Measure.infinitePi stageUnif
  have hle_pow (N : ℕ) : P_σ (phaseMap hp0 hdeg ⁻¹' {θ}) ≤ (2⁻¹ : ℝ≥0∞) ^ N := by
    have : ∀ i : ↥(Finset.range N), IsProbabilityMeasure (stageUnif i.1) :=
      fun i ↦ stageUnif_isProbability i.1
    have hsub : phaseMap hp0 hdeg ⁻¹' {θ} ⊆
        (Finset.range N).restrict ⁻¹' ((goodPrefixes hp0 hdeg θ N : Set _)) := by
      intro ω hω
      exact (mem_goodPrefixes_iff hp0 hdeg θ N _).mpr ⟨ω, hω, rfl⟩
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply (Finset.measurable_restrict _)
      (goodPrefixes hp0 hdeg θ N).measurableSet, Measure.infinitePi_map_restrict]
    let S : Finset (Π j : ↥(Finset.range N), StageCoord j.1) := goodPrefixes hp0 hdeg θ N
    have hdisj :
        (S : Set (Π j : ↥(Finset.range N), StageCoord j.1)).PairwiseDisjoint
          fun w ↦ ({w} : Set (Π j : ↥(Finset.range N), StageCoord j.1)) :=
      fun w₁ _ w₂ _ hne ↦ Set.disjoint_singleton.mpr hne
    have hmeas : ∀ w ∈ S,
        MeasurableSet ({w} : Set (Π j : ↥(Finset.range N), StageCoord j.1)) :=
      fun _ _ ↦ MeasurableSet.singleton _
    have hsum : Measure.pi (fun j : ↥(Finset.range N) ↦ stageUnif j.1)
        (S : Set (Π j : ↥(Finset.range N), StageCoord j.1)) =
        ∑ w ∈ S, Measure.pi (fun j : ↥(Finset.range N) ↦ stageUnif j.1) {w} := by
      have hset : (S : Set (Π j : ↥(Finset.range N), StageCoord j.1)) =
          ⋃ w ∈ S, ({w} : Set (Π j : ↥(Finset.range N), StageCoord j.1)) := by
        ext w; simp
      rw [hset]
      exact measure_biUnion_finset hdisj hmeas
    change Measure.pi (fun j : ↥(Finset.range N) ↦ stageUnif j.1)
        (S : Set (Π j : ↥(Finset.range N), StageCoord j.1)) ≤ _
    rw [hsum]
    simp_rw [prod_stageUnif_singleton N, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((goodPrefixes hp0 hdeg θ N).card : ℝ≥0∞) ≤
        (totalSize N : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ N := by
      have hnat : (2 : ℝ≥0∞) ^ N * ((goodPrefixes hp0 hdeg θ N).card : ℝ≥0∞) ≤
          (totalSize N : ℝ≥0∞) := by
        exact_mod_cast card_goodPrefixes_le hp0 hdeg θ N
      calc ((goodPrefixes hp0 hdeg θ N).card : ℝ≥0∞)
          = ((2⁻¹ : ℝ≥0∞) ^ N) * ((2 : ℝ≥0∞) ^ N *
              ((goodPrefixes hp0 hdeg θ N).card : ℝ≥0∞)) := by
            rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
              one_pow, one_mul]
        _ ≤ ((2⁻¹ : ℝ≥0∞) ^ N) * (totalSize N : ℝ≥0∞) := by gcongr
        _ = (totalSize N : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ N := mul_comm _ _
    calc ((goodPrefixes hp0 hdeg θ N).card : ℝ≥0∞) * (totalSize N : ℝ≥0∞)⁻¹
        ≤ ((totalSize N : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ N) * (totalSize N : ℝ≥0∞)⁻¹ := by gcongr
      _ = (2⁻¹ : ℝ≥0∞) ^ N := by
          rw [mul_assoc, mul_comm ((2⁻¹ : ℝ≥0∞) ^ N), ← mul_assoc,
            ENNReal.mul_inv_cancel (by exact_mod_cast (totalSize_pos N).ne') (by simp), one_mul]
  have htend : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle_pow))
    zero_le

private lemma spectralMeasure_fourier_le {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    (hdeg : 1 < p.natDegree) (r : ℕ) :
    let : ∀ k, IsProbabilityMeasure (stageUnif k) := stageUnif_isProbability
    let σ := (Measure.infinitePi stageUnif).map (phaseMap hp0 hdeg)
    ∃ x : Fin r → ℤ, StrictMono x ∧ ∀ s : Finset (Fin r), s.Nonempty →
      ∫ θ : AddCircle (2 * Real.pi), (fourier (p.eval (∑ i ∈ s, x i)) θ).re ∂σ ≤ -1 / 4 := by
  have : ∀ k, IsProbabilityMeasure (stageUnif k) := stageUnif_isProbability
  let P_σ := Measure.infinitePi stageUnif
  let σ := P_σ.map (phaseMap hp0 hdeg)
  let st := stage hp0 hdeg r
  let x : Fin r → ℤ := fun i ↦ st.x i.castSucc
  refine ⟨x, fun i j hij ↦ st.hx_strict (Fin.castSucc_lt_castSucc_iff.mpr hij), fun s hs ↦ ?_⟩
  let s' : Finset (Fin (r + 1)) := s.image Fin.castSucc
  have hs' : s'.Nonempty := hs.image Fin.castSucc
  have hx_sum : ∑ i ∈ s, x i = ∑ j ∈ s', st.x j := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective r h)]
  let n : ℤ := p.eval (∑ i ∈ s, x i)
  have hn_dvd_x : (st.D_prev : ℤ) ∣ ∑ i ∈ s, x i :=
    Finset.dvd_sum fun i _ ↦ st.hx_dvd i.castSucc
  have hn_dvd_k : ∀ k < r, ((stage hp0 hdeg k).Q : ℤ) ∣ n := fun k hk ↦ by
    have hq_d : ((stage hp0 hdeg k).Q : ℤ) ∣ (st.D_prev : ℤ) := by
      exact_mod_cast stage_Q_dvd_D_prev hp0 hdeg hk
    exact dvd_trans (dvd_trans hq_d hn_dvd_x) (dvd_eval_of_eval_zero hp0 _)
  have hn_abs_le : |(n : ℝ)| ≤ (st.M : ℝ) := by
    have hmem : s' ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))) := Finset.mem_univ s'
    have hnat : n.natAbs ≤ st.M := by
      dsimp [n]
      rw [hx_sum, st.hM_eq]
      exact (Finset.single_le_sum (f := fun t : Finset (Fin (r + 1)) ↦
        (p.eval (∑ i ∈ t, st.x i)).natAbs) (fun _ _ ↦ Nat.zero_le _) hmem).trans
        (Nat.le_add_left _ 1)
    calc |(n : ℝ)| = ((n.natAbs : ℕ) : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      _ ≤ (st.M : ℝ) := by exact_mod_cast hnat
  have hpoint (ω : StageSpace) :
      (fourier n (phaseMap hp0 hdeg ω)).re ≤
        Real.cos (2 * Real.pi * (n : ℝ) * stageTerm hp0 hdeg r (ω r)) + 1 / 12 := by
    have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
    have hre : (fourier n (phaseMap hp0 hdeg ω)).re =
        Real.cos (2 * Real.pi * (n : ℝ) * ∑' k, stageTerm hp0 hdeg k (ω k)) := by
      change (fourier n ((2 * Real.pi * ∑' k, stageTerm hp0 hdeg k (ω k) : ℝ) :
        AddCircle (2 * Real.pi))).re = _
      rw [fourier_coe_apply, ← Complex.exp_ofReal_mul_I_re]
      congr 2
      push_cast
      field_simp [h2pi_ne]
    have hsp := (summable_stageTerm hp0 hdeg ω).sum_add_tsum_nat_add (r + 1)
    rw [Finset.sum_range_succ] at hsp
    let m_pref : ℤ :=
      ∑ k ∈ Finset.range r, (n / (stage hp0 hdeg k).Q) * (stage hp0 hdeg k).num (ω k)
    have hm_pref : (m_pref : ℝ) = ∑ k ∈ Finset.range r, (n : ℝ) * stageTerm hp0 hdeg k (ω k) := by
      dsimp [m_pref]
      push_cast
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : ((stage hp0 hdeg k).Q : ℤ) ∣ n := hn_dvd_k k (Finset.mem_range.mp hk)
      have hQpos : ((stage hp0 hdeg k).Q : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (stage hp0 hdeg k).hQ
      have hdiv_real : ((n / ((stage hp0 hdeg k).Q : ℤ) : ℤ) : ℝ) =
          (n : ℝ) / ((stage hp0 hdeg k).Q : ℝ) := by
        have hmul_z : (n / ((stage hp0 hdeg k).Q : ℤ)) * ((stage hp0 hdeg k).Q : ℤ) = n :=
          Int.ediv_mul_cancel hkd
        have hmul_r : ((n / ((stage hp0 hdeg k).Q : ℤ) : ℤ) : ℝ) * ((stage hp0 hdeg k).Q : ℝ) =
            (n : ℝ) := by exact_mod_cast hmul_z
        exact eq_div_of_mul_eq hQpos hmul_r
      rw [hdiv_real, stageTerm]
      ring
    let tail : ℝ := ∑' j, stageTerm hp0 hdeg (j + (r + 1)) (ω (j + (r + 1)))
    have harg_split : 2 * Real.pi * (n : ℝ) * ∑' k, stageTerm hp0 hdeg k (ω k) =
        (2 * Real.pi * (n : ℝ) * stageTerm hp0 hdeg r (ω r) + 2 * Real.pi * (n : ℝ) * tail) +
        (m_pref : ℝ) * (2 * Real.pi) := by
      have hm2 : (n : ℝ) * ∑ k ∈ Finset.range r, stageTerm hp0 hdeg k (ω k) = (m_pref : ℝ) := by
        rw [hm_pref, Finset.mul_sum]
      calc 2 * Real.pi * (n : ℝ) * ∑' k, stageTerm hp0 hdeg k (ω k)
          = 2 * Real.pi * (n : ℝ) * ((∑ k ∈ Finset.range r, stageTerm hp0 hdeg k (ω k)) +
              stageTerm hp0 hdeg r (ω r) + tail) := by rw [hsp]
        _ = 2 * Real.pi * (n : ℝ) * stageTerm hp0 hdeg r (ω r) + 2 * Real.pi * (n : ℝ) * tail +
              ((n : ℝ) * ∑ k ∈ Finset.range r, stageTerm hp0 hdeg k (ω k)) * (2 * Real.pi) := by
                ring
        _ = _ := by rw [hm2]
    rw [hre, harg_split, Real.cos_add_int_mul_two_pi]
    have htail_le : |2 * Real.pi * (n : ℝ) * tail| ≤ 1 / 12 := by
      have h1 := abs_tsum_tail_le hp0 hdeg r ω
      have hM_pos : (0 : ℝ) < (st.M : ℝ) := by
        exact_mod_cast stage_M_pos hp0 hdeg r
      have hQ_pos : (0 : ℝ) < (st.Q : ℝ) := by exact_mod_cast st.hQ
      have hntail : |(n : ℝ) * tail| ≤ 1 / 128 := by
        rw [abs_mul]
        calc |(n : ℝ)| * |tail|
            ≤ (st.M : ℝ) * (1 / (128 * (st.M : ℝ) * (st.Q : ℝ))) :=
              mul_le_mul hn_abs_le h1 (abs_nonneg _) hM_pos.le
          _ = 1 / (128 * (st.Q : ℝ)) := by field_simp [hM_pos.ne']
          _ ≤ 1 / 128 := by
              apply one_div_le_one_div_of_le (by positivity)
              have : (1 : ℝ) ≤ (st.Q : ℝ) := by exact_mod_cast st.hQ
              linarith
      rw [show 2 * Real.pi * (n : ℝ) * tail = (2 * Real.pi) * ((n : ℝ) * tail) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have h2pi4 : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
      have hnt0 : 0 ≤ |(n : ℝ) * tail| := abs_nonneg _
      nlinarith
    have hlip := Real.abs_cos_sub_cos_le
      (2 * Real.pi * (n : ℝ) * stageTerm hp0 hdeg r (ω r) + 2 * Real.pi * (n : ℝ) * tail)
      (2 * Real.pi * (n : ℝ) * stageTerm hp0 hdeg r (ω r))
    have hsub_arg : (2 * Real.pi * (n : ℝ) * stageTerm hp0 hdeg r (ω r) +
        2 * Real.pi * (n : ℝ) * tail) - 2 * Real.pi * (n : ℝ) * stageTerm hp0 hdeg r (ω r) =
        2 * Real.pi * (n : ℝ) * tail := by ring
    rw [hsub_arg] at hlip
    linarith [(abs_le.mp (hlip.trans htail_le)).2]
  have hcont_re : Continuous (fun θ : AddCircle (2 * Real.pi) ↦ (fourier n θ).re) :=
    Complex.continuous_re.comp (fourier n).continuous
  have hint_lhs : Integrable (fun ω : StageSpace ↦ (fourier n (phaseMap hp0 hdeg ω)).re) P_σ := by
    refine Integrable.of_bound
      (hcont_re.measurable.comp (measurable_phaseMap hp0 hdeg)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    have hnorm : ‖fourier n (phaseMap hp0 hdeg ω)‖ = 1 := Circle.norm_coe _
    have := (Complex.abs_re_le_norm (fourier n (phaseMap hp0 hdeg ω))).trans_eq hnorm
    simpa [Real.norm_eq_abs] using this
  let g : StageCoord r → ℝ := fun a ↦ Real.cos (2 * Real.pi * (n : ℝ) * stageTerm hp0 hdeg r a)
  have hint_rhs : Integrable (fun ω : StageSpace ↦ g (ω r) + 1 / 12) P_σ := by
    refine Integrable.of_bound ?_ (1 + 1 / 12) (Eventually.of_forall fun ω ↦ ?_)
    · exact ((measurable_of_finite g).comp (measurable_pi_apply r)).add_const _
        |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      have h1 : |g (ω r)| ≤ 1 := Real.abs_cos_le_one _
      linarith [abs_add_le (g (ω r)) (1 / 12), show |(1 / 12 : ℝ)| = 1 / 12 by norm_num]
  have hmap_lhs : ∫ θ : AddCircle (2 * Real.pi), (fourier n θ).re ∂σ =
      ∫ ω : StageSpace, (fourier n (phaseMap hp0 hdeg ω)).re ∂P_σ :=
    integral_map (measurable_phaseMap hp0 hdeg).aemeasurable hcont_re.aestronglyMeasurable
  have hmono : ∫ ω : StageSpace, (fourier n (phaseMap hp0 hdeg ω)).re ∂P_σ ≤
      ∫ ω : StageSpace, (g (ω r) + 1 / 12) ∂P_σ :=
    integral_mono hint_lhs hint_rhs hpoint
  have hint_g : Integrable (fun ω : StageSpace ↦ g (ω r)) P_σ := by
    refine Integrable.of_bound
      ((measurable_of_finite g).comp (measurable_pi_apply r)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _
  have hadd : ∫ ω : StageSpace, (g (ω r) + 1 / 12) ∂P_σ =
      (∫ ω : StageSpace, g (ω r) ∂P_σ) + 1 / 12 := by
    rw [integral_add hint_g (integrable_const _), integral_const, probReal_univ, one_smul]
  have hmap_r : ∫ ω : StageSpace, g (ω r) ∂P_σ = ∫ a : StageCoord r, g a ∂stageUnif r := by
    rw [← Measure.infinitePi_map_eval stageUnif r]
    exact (integral_map (measurable_pi_apply r).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable).symm
  have hint_stage : ∫ a : StageCoord r, g a ∂stageUnif r =
      (2 ^ (2 * (r + 1) + 1) : ℝ)⁻¹ * ∑ a : StageCoord r, g a := by
    have hint_unif : Integrable g (stageUnif r) := Integrable.of_finite
    rw [integral_fintype hint_unif]
    have hreal (a : StageCoord r) : (stageUnif r).real {a} = (2 ^ (2 * (r + 1) + 1) : ℝ)⁻¹ := by
      rw [Measure.real, stageUnif_singleton, ENNReal.toReal_inv]
      norm_cast
    simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum]
  have hcos_le : (2 ^ (2 * (r + 1) + 1) : ℝ)⁻¹ * ∑ a : StageCoord r, g a ≤ -1 / 3 := by
    simpa [g, n, hx_sum, stageTerm] using st.hcos_avg s' hs'
  linarith

private lemma real_sum_sq_cos_sin_nonneg {n : ℕ} (y : Fin n → ℝ) :
    0 ≤ (n : ℝ) + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      Real.cos (y j - y i) := by
  have hsq : 0 ≤ (∑ i : Fin n, Real.cos (y i)) ^ 2 + (∑ i : Fin n, Real.sin (y i)) ^ 2 := by
    positivity
  have hexp : (∑ i : Fin n, Real.cos (y i)) ^ 2 + (∑ i : Fin n, Real.sin (y i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, Real.cos (y j - y i) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [Real.cos_sub]
  have hrow (i : Fin n) : (∑ j : Fin n, Real.cos (y j - y i)) =
      1 + ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) +
        ∑ j ∈ Finset.univ.filter (· < i), Real.cos (y j - y i) := by
    have h1 : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) :=
      (Finset.insert_erase (Finset.mem_univ i)).symm
    have h2 : Finset.univ.erase i =
        Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) :=
      Finset.disjoint_left.mpr fun j h₁ h₂ ↦
        lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
    conv_lhs =>
      rw [h1, Finset.sum_insert (Finset.notMem_erase i Finset.univ),
        sub_self, Real.cos_zero, h2, Finset.sum_union hdisj]
    ring
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), Real.cos (y j - y i)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [← Real.cos_neg (y i - y j), neg_sub]
    · rfl
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, Real.cos (y j - y i) =
      (n : ℝ) + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) := by
    calc ∑ i : Fin n, ∑ j : Fin n, Real.cos (y j - y i)
        = ∑ i : Fin n, (1 + ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) +
            ∑ j ∈ Finset.univ.filter (· < i), Real.cos (y j - y i)) :=
          Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = (n : ℝ) + ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), Real.cos (y j - y i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
      _ = (n : ℝ) + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) := by
          rw [hswap]; ring
  linarith [hsq, hexp, hsplit]

end Helpers

public section

/-- For any integer polynomial `p` with `p.eval 0 = 0` and `1 < p.natDegree`, there exists an
atomless (`NullSingletonClass`) Borel probability measure `σ` on `AddCircle (2 * Real.pi)` whose
Fourier cosine integrals satisfy `∫ θ, (fourier (p.eval (∑ i ∈ s, x i)) θ).re ∂σ ≤ -1 / 4` along
strictly increasing finite-sums configurations `x : Fin r → ℤ` for every `r ≥ 1`. -/
theorem exists_prob_nullSingletonClass_spectralMeasure_poly_fourier_le {p : Polynomial ℤ}
    (hp0 : p.eval 0 = 0) (hdeg : 1 < p.natDegree) :
    ∃ (σ : Measure (AddCircle (2 * Real.pi))) (_ : IsProbabilityMeasure σ),
      NullSingletonClass σ ∧
        ∀ r : ℕ, 1 ≤ r → ∃ x : Fin r → ℤ, StrictMono x ∧
          ∀ s : Finset (Fin r), s.Nonempty →
            ∫ θ : AddCircle (2 * Real.pi),
              (fourier (p.eval (∑ i ∈ s, x i)) θ).re ∂σ ≤ -1 / 4 := by
  have : ∀ k, IsProbabilityMeasure (stageUnif k) := stageUnif_isProbability
  let σ := (Measure.infinitePi stageUnif).map (phaseMap hp0 hdeg)
  have hprob : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_phaseMap hp0 hdeg).aemeasurable).mpr
      inferInstance
  refine ⟨σ, hprob, spectralMeasure_nullSingletonClass hp0 hdeg, fun r _ ↦ ?_⟩
  exact spectralMeasure_fourier_le hp0 hdeg r

/-- Non-vacuity specialization of `exists_prob_nullSingletonClass_spectralMeasure_poly_fourier_le`
for `p = Polynomial.X ^ 2`. -/
theorem exists_spectralMeasure_sq_fourier_le :
    ∃ (σ : Measure (AddCircle (2 * Real.pi))) (_ : IsProbabilityMeasure σ),
      NullSingletonClass σ ∧
        ∀ r : ℕ, 1 ≤ r → ∃ x : Fin r → ℤ, StrictMono x ∧
          ∀ s : Finset (Fin r), s.Nonempty →
            ∫ θ : AddCircle (2 * Real.pi),
              (fourier (((Polynomial.X : Polynomial ℤ) ^ 2).eval (∑ i ∈ s, x i)) θ).re ∂σ ≤
              -1 / 4 :=
  exists_prob_nullSingletonClass_spectralMeasure_poly_fourier_le (by simp) (by simp)

/-- Boundary check showing that `NullSingletonClass` / non-Dirac support is essential: the Dirac
probability measure at `0 : AddCircle (2 * Real.pi)` fails the `-1 / 4` Fourier cosine-integral
bound for every `p : Polynomial ℤ` and every `r ≥ 1`. -/
theorem not_exists_dirac_zero_poly_fourier_le (p : Polynomial ℤ) :
    ¬ ∀ r : ℕ, 1 ≤ r → ∃ x : Fin r → ℤ, StrictMono x ∧
      ∀ s : Finset (Fin r), s.Nonempty →
        ∫ θ : AddCircle (2 * Real.pi), (fourier (p.eval (∑ i ∈ s, x i)) θ).re
          ∂(Measure.dirac (0 : AddCircle (2 * Real.pi))) ≤ -1 / 4 := by
  intro h
  rcases h 1 le_rfl with ⟨x, _, hs⟩
  have h0 := hs {0} ⟨0, Finset.mem_singleton_self 0⟩
  rw [integral_dirac, fourier_eval_zero, Complex.one_re] at h0
  norm_num at h0

/-- Sharpness of `1 < p.natDegree`: for the linear polynomial `p = Polynomial.X` (which satisfies
`p.eval 0 = 0` but `p.natDegree = 1`), no Borel probability measure `σ` on `AddCircle (2 * Real.pi)`
can satisfy the `-1 / 4` Fourier cosine-integral bound at `r = 5` (nor hence for all `r ≥ 1`). -/
theorem not_exists_linear_spectralMeasure_poly_fourier_le :
    ¬ ∃ (σ : Measure (AddCircle (2 * Real.pi))) (_ : IsProbabilityMeasure σ),
      ∀ r : ℕ, 1 ≤ r → ∃ x : Fin r → ℤ, StrictMono x ∧
        ∀ s : Finset (Fin r), s.Nonempty →
          ∫ θ : AddCircle (2 * Real.pi),
            (fourier ((Polynomial.X : Polynomial ℤ).eval (∑ i ∈ s, x i)) θ).re ∂σ ≤ -1 / 4 := by
  rintro ⟨σ, hprob, h⟩
  rcases h 5 (by omega) with ⟨x, _, havg⟩
  let y : Fin 6 → ℤ := fun j ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin 5 ↦ (k : ℕ) < (j : ℕ)), x k
  let seg : Fin 6 → Fin 6 → Finset (Fin 5) :=
    fun i j ↦ Finset.univ.filter (fun k : Fin 5 ↦ (i : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (j : ℕ))
  have hseg_ne {i j : Fin 6} (hij : i < j) : (seg i j).Nonempty :=
    ⟨⟨(i : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hij]⟩⟩
  have hseg_sum {i j : Fin 6} (hij : i < j) : ∑ k ∈ seg i j, x k = y j - y i := by
    have hunion : Finset.univ.filter (fun k : Fin 5 ↦ (k : ℕ) < (j : ℕ)) =
        Finset.univ.filter (fun k : Fin 5 ↦ (k : ℕ) < (i : ℕ)) ∪ seg i j := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, seg]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin 5 ↦ (k : ℕ) < (i : ℕ))) (seg i j) :=
      Finset.disjoint_left.mpr fun k h₁ h₂ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, seg] at h₁ h₂; omega
    dsimp [y]; rw [hunion, Finset.sum_union hdisj]; ring
  have hpoint (θ : AddCircle (2 * Real.pi)) :
      0 ≤ (6 : ℝ) + 2 * ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (i < ·),
        (fourier (y j - y i) θ).re := by
    rcases QuotientAddGroup.mk_surjective θ with ⟨t, rfl⟩
    have hpos := real_sum_sq_cos_sin_nonneg (fun j : Fin 6 ↦ (y j : ℝ) * t)
    refine hpos.trans_eq ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
    change Real.cos ((y j : ℝ) * t - (y i : ℝ) * t) =
      (fourier (y j - y i) ((t : ℝ) : AddCircle (2 * Real.pi))).re
    rw [fourier_coe_apply, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    field_simp [h2pi_ne]
  have hint_m (m : ℤ) :
      Integrable (fun θ : AddCircle (2 * Real.pi) ↦ (fourier m θ).re) σ := by
    have hcont : Continuous (fun θ : AddCircle (2 * Real.pi) ↦ (fourier m θ).re) :=
      Complex.continuous_re.comp (fourier m).continuous
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ ?_)
    have hnorm : ‖fourier m θ‖ = 1 := Circle.norm_coe _
    have := (Complex.abs_re_le_norm (fourier m θ)).trans_eq hnorm
    simpa [Real.norm_eq_abs] using this
  have hsum_int :
      0 ≤ (6 : ℝ) + 2 * ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ θ : AddCircle (2 * Real.pi), (fourier (y j - y i) θ).re ∂σ := by
    have h0 := integral_nonneg_of_ae (Eventually.of_forall hpoint) (μ := σ)
    have hsum_eq : ∫ θ : AddCircle (2 * Real.pi),
        ((6 : ℝ) + 2 * ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (i < ·),
          (fourier (y j - y i) θ).re) ∂σ =
        (6 : ℝ) + 2 * ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (i < ·),
          ∫ θ : AddCircle (2 * Real.pi), (fourier (y j - y i) θ).re ∂σ := by
      rw [integral_add (integrable_const _) (Integrable.const_mul
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_m _) 2)]
      rw [integral_const, probReal_univ, one_smul, integral_const_mul]
      congr 2
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_m _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact integral_finsetSum _ fun j _ ↦ hint_m _
    linarith [h0, hsum_eq]
  have hle_neg : ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (i < ·),
      ∫ θ : AddCircle (2 * Real.pi), (fourier (y j - y i) θ).re ∂σ ≤
      ∑ i : Fin 6, ∑ _j ∈ Finset.univ.filter (i < ·), (-1 / 4 : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    simpa [Polynomial.eval_X, hseg_sum hij] using havg (seg i j) (hseg_ne hij)
  have hnat : ∑ i : Fin 6, (Finset.univ.filter (i < ·)).card = 15 := by decide
  have hcount : ∑ i : Fin 6, ∑ _j ∈ Finset.univ.filter (i < ·), (-1 / 4 : ℝ) = -(15 / 4 : ℝ) := by
    calc ∑ i : Fin 6, ∑ _j ∈ Finset.univ.filter (i < ·), (-1 / 4 : ℝ)
        = ((∑ i : Fin 6, (Finset.univ.filter (i < ·)).card : ℕ) : ℝ) * (-1 / 4 : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]; push_cast; rfl
      _ = -(15 / 4 : ℝ) := by rw [hnat]; norm_num
  linarith

end

end PaperLib.MeasureTheory
