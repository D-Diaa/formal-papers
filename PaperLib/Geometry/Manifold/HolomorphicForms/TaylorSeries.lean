module

public import PaperLib.Geometry.Manifold.HolomorphicForms.CoordForms
public import TauCeti.Analysis.Complex.PartialDeriv
public import TauCeti.Analysis.Complex.PowerSeries.Polydisc

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.MeasureTheory.Integral.Torus.Basic

/-!
# Multivariate Taylor Expansions, Hyperplane Divisibility, and Monomial Pullbacks

Global multivariate Taylor expansions for entire Banach-space-valued functions `ℂⁿ → E`,
coordinate-hyperplane vanishing and global factorization `f z = (∏ k ∈ S, z k) * h z`, monomial
morphisms `y ↦ (∏ k, y k ^ M j k)`, logarithmic minor pullback formulas, entire quotient series
under monomial pullbacks, and non-vacuity and sharpness witnesses, proved under standard Lean
axioms:

- **Multivariate Taylor theory**: `ComplexManifold.polydiscTaylorCoeff`, linearity
  (`polydiscTaylorCoeff_add`, `polydiscTaylorCoeff_smul`, `polydiscTaylorCoeff_sum`), polydisc
  Cauchy coefficient identity `ComplexManifold.Differentiable.torusIntegral_cauchyCoeff_eq`, global
  unconditional Taylor series `ComplexManifold.Differentiable.hasSum_polydiscTaylorCoeff`,
  uniqueness `ComplexManifold.polydiscTaylorCoeff_eq_of_hasSum`, hyperplane vanishing
  `ComplexManifold.Differentiable.polydiscTaylorCoeff_eq_zero_iff_eq_zero_on_hyperplane`, and
  global coordinate/subset factorization
  (`ComplexManifold.Differentiable.exists_differentiable_eq_coord_mul`,
  `ComplexManifold.Differentiable.exists_differentiable_eq_prod_mul`).
- **Monomial pullbacks**: `ComplexManifold.monomialMap`, exponent rule `prod_pow_monomialMap`,
  derivative `fderiv_monomialMap_apply`, logarithmic minor pullback `logCoordForm_comp_monomialMap`
  and `logCoordForm_comp_fderiv_real_monomialMap`, and entire quotient expansion
  `ComplexManifold.Differentiable.exists_hasSum_polydiscTaylorCoeff_monomialMap_div`.
- **Witnesses**: `ComplexManifold.exists_holomorphic_oneForm_witnesses` and
  `ComplexManifold.exists_polydiscTaylorCoeff_monomialMap_div_witness`.

## Main declarations

- `ComplexManifold.{polydiscTaylorCoeff,polydiscTaylorCoeff_def,polydiscTaylorCoeff_zero}`,
  `ComplexManifold.{polydiscTaylorCoeff_add,polydiscTaylorCoeff_smul,polydiscTaylorCoeff_sum}`,
  `ComplexManifold.Differentiable.torusIntegral_cauchyCoeff_eq`,
  `ComplexManifold.Differentiable.hasSum_polydiscTaylorCoeff`,
  `ComplexManifold.polydiscTaylorCoeff_eq_of_hasSum`,
  `ComplexManifold.Differentiable.polydiscTaylorCoeff_eq_zero_iff_eq_zero_on_hyperplane`,
  `ComplexManifold.Differentiable.exists_differentiable_eq_coord_mul`,
  `ComplexManifold.Differentiable.exists_differentiable_eq_prod_mul`.
- `ComplexManifold.{monomialMap,monomialMap_def,monomialMap_apply,differentiable_monomialMap,
  monomialMap_mem_complexTorus}`, `ComplexManifold.prod_pow_monomialMap`,
  `ComplexManifold.fderiv_monomialMap_apply`, `ComplexManifold.logCoordForm_comp_monomialMap`,
  `ComplexManifold.logCoordForm_comp_fderiv_real_monomialMap`,
  `ComplexManifold.Differentiable.exists_hasSum_polydiscTaylorCoeff_monomialMap_div`.
- `ComplexManifold.exists_holomorphic_oneForm_witnesses`,
  `ComplexManifold.exists_polydiscTaylorCoeff_monomialMap_div_witness`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Finset Manifold Matrix TauCeti.ComplexManifold

namespace ComplexManifold

/-! ### 1. Multivariate Taylor Expansions and Hyperplane Divisibility -/

section MultivariateTaylor

section WithCoeffSpace

variable {n : ℕ}

private lemma continuous_torusInvWeight {R : Fin n → ℝ} (hR : ∀ i, 0 < R i) (α : Fin n → ℕ) :
    Continuous (fun z : ((i : Fin n) → Metric.sphere ((0 : Fin n → ℂ) i) |R i|) ↦
      (∏ i : Fin n, (z i : ℂ) ^ (α i + 1))⁻¹) := by
  refine (continuous_finsetProd _ fun i _ ↦
    (continuous_subtype_val.comp (continuous_apply i)).pow _).inv₀ fun z ↦
    Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ fun h0 ↦ ?_
  have hnorm := mem_sphere_iff_norm.1 (z i).2; change (z i : ℂ) = 0 at h0
  rw [h0] at hnorm; simp [abs_of_pos (hR i)] at hnorm; exact (hR i).ne' hnorm.symm

private lemma continuous_update_mul (k : Fin n) :
    Continuous (fun p : (Fin n → ℂ) × ℝ ↦ Function.update p.1 k ((p.2 : ℂ) * p.1 k)) :=
  continuous_pi fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp only [Function.update_self]
      exact (Complex.continuous_ofReal.comp continuous_snd).mul
        ((continuous_apply j).comp continuous_fst)
    · simp only [Function.update_of_ne hjk]
      exact (continuous_apply j).comp continuous_fst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Normalized multivariate Cauchy–Taylor coefficient `a_α(f)` at `0` via the unit polytorus. -/
def polydiscTaylorCoeff (f : (Fin n → ℂ) → E) (α : Fin n → ℕ) : E :=
  ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n) •
    (∯ z in T((0 : Fin n → ℂ), (fun _ : Fin n ↦ (1 : ℝ))), (∏ i : Fin n, z i ^ (α i + 1))⁻¹ • f z)

theorem polydiscTaylorCoeff_def (f : (Fin n → ℂ) → E) (α : Fin n → ℕ) :
    polydiscTaylorCoeff f α =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n) •
        (∯ z in T((0 : Fin n → ℂ), (fun _ : Fin n ↦ (1 : ℝ))),
          (∏ i : Fin n, z i ^ (α i + 1))⁻¹ • f z) := by rfl

@[simp] theorem polydiscTaylorCoeff_zero (α : Fin n → ℕ) :
    polydiscTaylorCoeff (0 : (Fin n → ℂ) → E) α = 0 := by
  simp [polydiscTaylorCoeff_def, torusIntegral]

private lemma differentiableAt_update_slice {f : (Fin n → ℂ) → E} (hf : Differentiable ℂ f)
    (z : Fin n → ℂ) (i : Fin n) : DifferentiableAt ℂ (fun t ↦ f (Function.update z i t)) (z i) :=
  (hf _).comp (z i) (differentiableAt_pi.2 fun j ↦ by
    rcases eq_or_ne j i with rfl | hji <;> [simp; simp [hji]])

/-- Additivity of multivariate Taylor coefficients for continuous functions on `ℂⁿ`. -/
theorem polydiscTaylorCoeff_add {f g : (Fin n → ℂ) → E}
    (hf : Continuous f) (hg : Continuous g) (α : Fin n → ℕ) :
    polydiscTaylorCoeff (f + g) α = polydiscTaylorCoeff f α + polydiscTaylorCoeff g α := by
  let K := (i : Fin n) → Metric.sphere ((0 : Fin n → ℂ) i) |(1 : ℝ)|
  let mkC (h : (Fin n → ℂ) → E) (hh : Continuous h) : C(K, E) :=
    ⟨fun z ↦ (∏ i, (z i : ℂ) ^ (α i + 1))⁻¹ • h (fun i ↦ z i),
      (continuous_torusInvWeight (fun _ : Fin n ↦ one_pos) α).smul
        (hh.comp <| continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))⟩
  have hclm (h) (hh) : TauCeti.torusIntegralCLM (E := E) (0 : Fin n → ℂ) (fun _ ↦ 1) (mkC h hh) =
      ∯ z in T((0 : Fin n → ℂ), (fun _ : Fin n ↦ (1 : ℝ))), (∏ i, z i ^ (α i + 1))⁻¹ • h z :=
    TauCeti.torusIntegralCLM_eq_torusIntegral 0 _ (mkC h hh) _ fun _ ↦ rfl
  have hmap := congrArg (TauCeti.torusIntegralCLM (E := E) (0 : Fin n → ℂ) (fun _ ↦ 1))
    (show mkC f hf + mkC g hg = mkC (f + g) (hf.add hg) by ext z; simp [mkC, smul_add])
  rw [map_add, hclm f hf, hclm g hg, hclm (f + g) (hf.add hg)] at hmap
  simpa [polydiscTaylorCoeff_def, smul_add] using
    congrArg (((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n) • ·) hmap.symm

/-- Scalar homogeneity of multivariate Taylor coefficients for continuous functions on `ℂⁿ`. -/
theorem polydiscTaylorCoeff_smul (c : ℂ) {f : (Fin n → ℂ) → E} (hf : Continuous f)
    (α : Fin n → ℕ) :
    polydiscTaylorCoeff (c • f) α = c • polydiscTaylorCoeff f α := by
  let K := (i : Fin n) → Metric.sphere ((0 : Fin n → ℂ) i) |(1 : ℝ)|
  let mkC (h : (Fin n → ℂ) → E) (hh : Continuous h) : C(K, E) :=
    ⟨fun z ↦ (∏ i, (z i : ℂ) ^ (α i + 1))⁻¹ • h (fun i ↦ z i),
      (continuous_torusInvWeight (fun _ : Fin n ↦ one_pos) α).smul
        (hh.comp <| continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))⟩
  have hclm (h) (hh) : TauCeti.torusIntegralCLM (E := E) (0 : Fin n → ℂ) (fun _ ↦ 1) (mkC h hh) =
      ∯ z in T((0 : Fin n → ℂ), (fun _ : Fin n ↦ (1 : ℝ))), (∏ i, z i ^ (α i + 1))⁻¹ • h z :=
    TauCeti.torusIntegralCLM_eq_torusIntegral 0 _ (mkC h hh) _ fun _ ↦ rfl
  have hmap := congrArg (TauCeti.torusIntegralCLM (E := E) (0 : Fin n → ℂ) (fun _ ↦ 1))
    (show c • mkC f hf = mkC (c • f) (hf.const_smul c) by
      ext z; simp only [mkC, ContinuousMap.coe_smul, ContinuousMap.coe_mk, Pi.smul_apply]
      rw [smul_comm])
  rw [map_smul, hclm f hf, hclm (c • f) (hf.const_smul c)] at hmap
  exact (congrArg (((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n) • ·) hmap.symm).trans
    (smul_comm ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n) c _)

/-- Finite-sum linearity of multivariate Taylor coefficients for continuous functions on `ℂⁿ`. -/
theorem polydiscTaylorCoeff_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℂ) → E}
    (hf : ∀ i ∈ s, Continuous (f i)) (α : Fin n → ℕ) :
    polydiscTaylorCoeff (∑ i ∈ s, f i) α = ∑ i ∈ s, polydiscTaylorCoeff (f i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hcont_t : Continuous (∑ x ∈ t, f x) :=
      (continuous_finsetSum t fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)).congr fun z ↦
        (Finset.sum_apply z t f).symm
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      polydiscTaylorCoeff_add (hf a (Finset.mem_insert_self a t)) hcont_t α,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma hasSum_cauchySeries_on_torus [CompleteSpace E] (f : (Fin n → ℂ) → E)
    (hf : Continuous f) {R : Fin n → ℝ} (hR : ∀ i, 0 < R i) (c : (Fin n → ℕ) → E)
    (hc_sum : ∀ w : Fin n → ℂ, (∀ i, ‖w i‖ ≤ R i) →
      HasSum (fun α : Fin n → ℕ ↦ (∏ i, w i ^ α i) • c α) (f w))
    (hc_bound : ∃ (M : ℝ) (R' : Fin n → ℝ), (∀ i, R i < R' i) ∧
      ∀ α, ‖c α‖ ≤ M * ∏ i, (R' i)⁻¹ ^ α i) (β : Fin n → ℕ) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n) •
        (∯ z in T((0 : Fin n → ℂ), R), (∏ i : Fin n, z i ^ (β i + 1))⁻¹ • f z) = c β := by
  obtain ⟨M, R', hRR', hM⟩ := hc_bound
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg (c 0)).trans (hM 0)
  have hC0 : 0 ≤ (∏ i : Fin n, R i ^ (β i + 1))⁻¹ :=
    inv_nonneg.2 (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hR i).le _)
  let K := (i : Fin n) → Metric.sphere ((0 : Fin n → ℂ) i) |R i|
  have hw_cont := continuous_torusInvWeight hR β
  let q : (Fin n → ℕ) → C(K, E) := fun α ↦
    ⟨fun z ↦ (∏ i : Fin n, (z i : ℂ) ^ (β i + 1))⁻¹ • (∏ i : Fin n, (z i : ℂ) ^ α i) • c α,
      hw_cont.smul <| (continuous_finsetProd _ fun i _ ↦
        (continuous_subtype_val.comp (continuous_apply i)).pow _).smul continuous_const⟩
  let S : C(K, E) := ⟨fun z ↦ (∏ i : Fin n, (z i : ℂ) ^ (β i + 1))⁻¹ • f (fun i ↦ z i),
    hw_cont.smul (hf.comp <| continuous_pi fun i ↦
      continuous_subtype_val.comp (continuous_apply i))⟩
  have hs_geom : Summable (fun α : Fin n → ℕ ↦ ∏ i : Fin n, (R i / R' i) ^ α i) :=
    (hasSum_prod_geometric_of_norm_lt_one (r := fun i ↦ R i / R' i) fun i ↦ by
      have hRi' : 0 < R' i := (hR i).trans (hRR' i)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hR i).le hRi'.le)]
      exact (div_lt_one hRi').2 (hRR' i)).summable
  have hz_norm (z : K) (i : Fin n) : ‖(z i : ℂ)‖ = R i :=
    (by simp : ‖(z i : ℂ)‖ = |R i|).trans (abs_of_pos (hR i))
  have hq : Summable q := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_)
      ((hs_geom.mul_left M).mul_left (∏ i : Fin n, R i ^ (β i + 1))⁻¹)
    have hpow_nn : 0 ≤ ∏ i : Fin n, R i ^ α i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hR i).le _
    have hdiv_nn : 0 ≤ ∏ i : Fin n, (R i / R' i) ^ α i :=
      Finset.prod_nonneg fun i _ ↦
        pow_nonneg (div_nonneg (hR i).le ((hR i).trans (hRR' i)).le) _
    refine (ContinuousMap.norm_le _ (mul_nonneg hC0 (mul_nonneg hM0 hdiv_nn))).2 fun z ↦ ?_
    calc ‖q α z‖ = (∏ i : Fin n, R i ^ (β i + 1))⁻¹ * ((∏ i : Fin n, R i ^ α i) * ‖c α‖) := by
            simp [q, norm_smul, norm_inv, norm_prod, hz_norm z]
      _ ≤ (∏ i : Fin n, R i ^ (β i + 1))⁻¹ *
            ((∏ i : Fin n, R i ^ α i) * (M * ∏ i : Fin n, (R' i)⁻¹ ^ α i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM α) hpow_nn) hC0
      _ = (∏ i : Fin n, R i ^ (β i + 1))⁻¹ * (M * ∏ i : Fin n, (R i / R' i) ^ α i) := by
          congr 1; rw [mul_left_comm, ← Finset.prod_mul_distrib]
          congr 2; ext i; rw [div_eq_mul_inv, mul_pow]
  have hsum_q : HasSum q S := by
    have heval (z : K) : (∑' α, q α) z = S z := (hq.hasSum.mapL (ContinuousMap.evalCLM ℂ z)).unique
      ((hc_sum (fun i ↦ z i) fun i ↦ (hz_norm z i).le).const_smul _)
    convert hq.hasSum using 1; exact (ContinuousMap.ext heval).symm
  have hint := hsum_q.mapL (TauCeti.torusIntegralCLM (E := E) (0 : Fin n → ℂ) R)
  have hterm (α : Fin n → ℕ) : TauCeti.torusIntegralCLM (E := E) (0 : Fin n → ℂ) R (q α) =
      if α = β then (2 * Real.pi * Complex.I : ℂ) ^ n • c β else 0 := by
    rw [TauCeti.torusIntegralCLM_eq_torusIntegral 0 R (q α)
      (fun z : Fin n → ℂ ↦ (∏ i, z i ^ α i / z i ^ (β i + 1)) • c α) fun z ↦ by
        dsimp only [q, ContinuousMap.coe_mk]
        rw [smul_smul, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]; congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [div_eq_mul_inv, mul_comm],
      TauCeti.torusIntegral_smul_const, TauCeti.torusIntegral_prod_pow_div_pow β α hR]
    split_ifs with h <;> simp [h]
  rw [TauCeti.torusIntegralCLM_eq_torusIntegral 0 R S
    (fun z : Fin n → ℂ ↦ (∏ i : Fin n, z i ^ (β i + 1))⁻¹ • f z) fun _ ↦ rfl] at hint
  have hsingle : (∯ z in T((0 : Fin n → ℂ), R), (∏ i, z i ^ (β i + 1))⁻¹ • f z) =
      (2 * Real.pi * Complex.I : ℂ) ^ n • c β :=
    (show HasSum (fun α ↦ if α = β then (2 * Real.pi * Complex.I : ℂ) ^ n • c β else 0)
      (∯ z in T((0 : Fin n → ℂ), R), (∏ i, z i ^ (β i + 1))⁻¹ • f z) from by
        simpa [hterm] using hint).unique (hasSum_ite_eq β _)
  rw [hsingle, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero n two_pi_I_ne_zero), one_smul]

private lemma torusIntegral_cauchyCoeff_eq_of_lt [CompleteSpace E] {f : (Fin n → ℂ) → E}
    (hf : Differentiable ℂ f) {R R' : Fin n → ℝ} (hR : ∀ i, 0 < R i) (hRR' : ∀ i, R i < R' i)
    (β : Fin n → ℕ) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n) •
        (∯ z in T((0 : Fin n → ℂ), R), (∏ i : Fin n, z i ^ (β i + 1))⁻¹ • f z) =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n) •
        (∯ z in T((0 : Fin n → ℂ), R'), (∏ i : Fin n, z i ^ (β i + 1))⁻¹ • f z) := by
  let coeff : (Fin n → ℕ) → E := fun α ↦ ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n) •
    (∯ z in T((0 : Fin n → ℂ), R'), (∏ i : Fin n, z i ^ (α i + 1))⁻¹ • f z)
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun i ↦
    isCompact_closedBall (0 : ℂ) (R' i)).exists_bound_of_continuousOn hf.continuous.continuousOn
  exact hasSum_cauchySeries_on_torus f hf.continuous hR coeff (fun w hw ↦ by
      simpa [coeff] using ContinuousOn.hasSum_torusIntegral_cauchyCoeff (c := 0) (w := w) (R := R')
        hf.continuous.continuousOn (fun z _ i _ ↦ differentiableAt_update_slice hf z i)
        (fun i ↦ (hw i).trans_lt (hRR' i)))
    ⟨M, R', hRR', fun α ↦ by
      simpa [coeff] using TauCeti.norm_torusIntegral_cauchyCoeff_le (c := 0) (f := f) (R := R')
        (fun i ↦ (hR i).trans (hRR' i))
        (fun z hz ↦ hM z fun i _ ↦ sphere_subset_closedBall (hz i trivial)) α⟩ β

/-- For any entire `f : (Fin n → ℂ) → E`, its Cauchy integral over `T(0, R)` equals
`polydiscTaylorCoeff f α`. -/
theorem Differentiable.torusIntegral_cauchyCoeff_eq [CompleteSpace E] {f : (Fin n → ℂ) → E}
    (hf : Differentiable ℂ f) {R : Fin n → ℝ} (hR : ∀ i, 0 < R i) (α : Fin n → ℕ) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n) •
        (∯ z in T((0 : Fin n → ℂ), R), (∏ i : Fin n, z i ^ (α i + 1))⁻¹ • f z) =
      polydiscTaylorCoeff f α :=
  (torusIntegral_cauchyCoeff_eq_of_lt hf hR
    (fun _ ↦ lt_of_le_of_lt (le_max_left _ 1) (lt_add_one _)) α).trans
    (torusIntegral_cauchyCoeff_eq_of_lt hf (fun _ ↦ one_pos)
      (fun _ ↦ lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)) α).symm

/-- **Global multivariate Taylor series.** Every entire `f : (Fin n → ℂ) → E` equals the
unconditional sum `∑ α, (∏ i, z i ^ α i) • polydiscTaylorCoeff f α` everywhere on `ℂⁿ`. -/
theorem Differentiable.hasSum_polydiscTaylorCoeff [CompleteSpace E] {f : (Fin n → ℂ) → E}
    (hf : Differentiable ℂ f) (z : Fin n → ℂ) :
    HasSum (fun α : Fin n → ℕ ↦ (∏ i : Fin n, z i ^ α i) • polydiscTaylorCoeff f α) (f z) := by
  let R : Fin n → ℝ := fun i ↦ ‖z i‖ + 1
  have hR : ∀ i, 0 < R i := fun i ↦ by positivity
  have hsum := ContinuousOn.hasSum_torusIntegral_cauchyCoeff (c := 0) (w := z) (R := R)
    hf.continuous.continuousOn (fun w _ i _ ↦ differentiableAt_update_slice hf w i)
    (fun i ↦ by simp [R])
  simp only [sub_zero, Pi.zero_apply, zero_add] at hsum
  simpa only [Differentiable.torusIntegral_cauchyCoeff_eq hf hR] using hsum

/-- Uniqueness of multivariate Taylor coefficients for entire functions. -/
theorem polydiscTaylorCoeff_eq_of_hasSum [CompleteSpace E] {f : (Fin n → ℂ) → E}
    (hf : Differentiable ℂ f) {c : (Fin n → ℕ) → E}
    (hc_sum : ∀ w : Fin n → ℂ, (∀ i, ‖w i‖ ≤ 1) →
      HasSum (fun α : Fin n → ℕ ↦ (∏ i, w i ^ α i) • c α) (f w))
    (hc_bound : ∃ (M : ℝ) (R' : Fin n → ℝ), (∀ i, 1 < R' i) ∧
      ∀ α, ‖c α‖ ≤ M * ∏ i, (R' i)⁻¹ ^ α i) (β : Fin n → ℕ) :
    c β = polydiscTaylorCoeff f β :=
  (hasSum_cauchySeries_on_torus f hf.continuous (fun _ ↦ one_pos) c hc_sum hc_bound β).symm

/-- **Coordinate hyperplane vanishing via Taylor coefficients.** -/
theorem Differentiable.polydiscTaylorCoeff_eq_zero_iff_eq_zero_on_hyperplane [CompleteSpace E]
    {f : (Fin n → ℂ) → E} (hf : Differentiable ℂ f) (k : Fin n) :
    (∀ z : Fin n → ℂ, z k = 0 → f z = 0) ↔
      ∀ α : Fin n → ℕ, α k = 0 → polydiscTaylorCoeff f α = 0 := by
  constructor
  · intro hz α hα
    let g : (Fin n → ℂ) → E := fun z ↦ f (Function.update z k 0)
    have hg0 : g = 0 := funext fun z ↦ hz _ (Function.update_self k 0 z)
    let c : (Fin n → ℕ) → E := fun β ↦ if β k = 0 then polydiscTaylorCoeff f β else 0
    have hc_sum : ∀ w : Fin n → ℂ, (∀ i, ‖w i‖ ≤ 1) →
        HasSum (fun β ↦ (∏ i, w i ^ β i) • c β) (g w) := fun w _ ↦ by
      refine (Differentiable.hasSum_polydiscTaylorCoeff hf
        (Function.update w k 0)).congr_fun fun β ↦ ?_
      dsimp only [c]; split_ifs with hβ
      · refine congrArg (· • polydiscTaylorCoeff f β) (Finset.prod_congr rfl fun i _ ↦ ?_)
        rcases eq_or_ne i k with rfl | hik <;> [simp [hβ]; rw [Function.update_of_ne hik]]
      · rw [smul_zero, Finset.prod_eq_zero (Finset.mem_univ k)
          (by rw [Function.update_self, zero_pow hβ]), zero_smul]
    have hg_diff : Differentiable ℂ g := fun z ↦ (hf _).comp z (differentiableAt_pi.2 fun j ↦ by
      rcases eq_or_ne j k with rfl | hjk <;>
        simp [*, Function.update_of_ne, differentiableAt_apply])
    obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin n ↦
      isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn hf.continuous.continuousOn
    have hcoeff_eq := polydiscTaylorCoeff_eq_of_hasSum hg_diff hc_sum
      ⟨max M 0, fun _ ↦ 2, fun _ ↦ one_lt_two, fun β ↦ by
        dsimp only [c]; split_ifs with hβ
        · rw [← Differentiable.torusIntegral_cauchyCoeff_eq hf
            (R := fun _ ↦ 2) (fun _ ↦ two_pos) β]
          have hle := TauCeti.norm_torusIntegral_cauchyCoeff_le (c := 0) (f := f)
            (R := fun _ ↦ 2) (fun _ ↦ two_pos)
            (fun z hz ↦ hM z fun i _ ↦ sphere_subset_closedBall (hz i trivial)) β
          simp only [sub_zero, Pi.zero_apply] at hle
          exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))
        · rw [norm_zero]; positivity⟩ α
    rw [hg0, polydiscTaylorCoeff_zero] at hcoeff_eq; simpa [c, hα] using hcoeff_eq
  · intro hα z hk
    refine ((Differentiable.hasSum_polydiscTaylorCoeff hf z).congr_fun fun β ↦ ?_).unique
      hasSum_zero
    by_cases hβ : β k = 0
    · rw [hα β hβ, smul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, zero_pow hβ]), zero_smul]

/-- **Coordinate hyperplane factorization.** Every entire `f : (Fin n → ℂ) → E` vanishing on
`{z | z k = 0}` factors as `f z = z k • h z` with `h : (Fin n → ℂ) → E` entire. -/
theorem Differentiable.exists_differentiable_eq_coord_mul [CompleteSpace E] {f : (Fin n → ℂ) → E}
    (hf : Differentiable ℂ f) (k : Fin n) (hz : ∀ z : Fin n → ℂ, z k = 0 → f z = 0) :
    ∃ h : (Fin n → ℂ) → E, Differentiable ℂ h ∧ ∀ z : Fin n → ℂ, f z = z k • h z := by
  let F : (Fin n → ℂ) → ℝ → E := fun z t ↦ partialDeriv k f (Function.update z k ((t : ℂ) * z k))
  let h : (Fin n → ℂ) → E := fun z ↦ ∫ t in (0 : ℝ)..1, F z t
  have hpf_diff := differentiable_partialDeriv hf k; have h_upd_cont := continuous_update_mul k
  let Pk : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ if j = k then ContinuousLinearMap.proj k else 0
  let updL : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    fun t ↦ ContinuousLinearMap.id ℂ (Fin n → ℂ) + ((t : ℂ) - 1) • Pk
  have h_diff_h : Differentiable ℂ h := fun z₀ ↦ by
    have hF_fd (z : Fin n → ℂ) (t : ℝ) : HasFDerivAt (fun y ↦ F y t)
        ((fderiv ℂ (partialDeriv k f) (Function.update z k ((t : ℂ) * z k))).comp (updL t)) z := by
      have hlin : (fun y : Fin n → ℂ ↦ Function.update y k ((t : ℂ) * y k)) = updL t := by
        ext y j; rcases eq_or_ne j k with rfl | hjk <;> simp [updL, Pk, *]; ring
      exact ((hpf_diff _).hasFDerivAt).comp z (hlin ▸ (updL t).hasFDerivAt)
    have h_updL_cont : Continuous updL :=
      continuous_const.add ((Complex.continuous_ofReal.sub continuous_const).smul continuous_const)
    have hF_fd_cont : ContinuousOn (fun x : (Fin n → ℂ) × ℝ ↦ fderiv ℂ (fun y ↦ F y x.2) x.1)
        ((univ : Set (Fin n → ℂ)) ×ˢ uIcc (0 : ℝ) 1) := by
      rw [show (fun x : (Fin n → ℂ) × ℝ ↦ fderiv ℂ (fun y ↦ F y x.2) x.1) = fun x ↦
          (fderiv ℂ (partialDeriv k f) (Function.update x.1 k ((x.2 : ℂ) * x.1 k))).comp (updL x.2)
        from funext fun ⟨z, t⟩ ↦ (hF_fd z t).fderiv]
      exact ((ContinuousLinearMap.compL ℂ (Fin n → ℂ) (Fin n → ℂ) E).continuous₂.comp₂
        (hpf_diff.fderiv_of_finiteDimensional.continuous.comp h_upd_cont)
        (h_updL_cont.comp continuous_snd)).continuousOn
    exact (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (f := F) (a := 0) (b := 1)
      univ_mem (hpf_diff.continuous.comp h_upd_cont : Continuous (fun x : (Fin n → ℂ) × ℝ ↦
        F x.1 x.2)).continuousOn (fun t _ z _ ↦ (hF_fd z t).differentiableAt.differentiableWithinAt)
      hF_fd_cont).differentiableAt
  refine ⟨h, h_diff_h, fun z ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ f (Function.update z k ((t : ℂ) * z k))
  have hγ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (z k • F z t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ Function.update z k ((s : ℂ) * z k))
        (z k • Pi.single k (1 : ℂ)) t := by
      rw [hasDerivAt_pi]; intro j; rcases eq_or_ne j k with rfl | hjk
      · simpa using (Complex.ofRealCLM.hasDerivAt).mul_const (z j)
      · simpa only [Function.update_of_ne hjk, Pi.smul_apply, Pi.single_eq_of_ne hjk, smul_zero]
          using hasDerivAt_const t (z j)
    have hval : (fderiv ℂ f (Function.update z k ((t : ℂ) * z k))).restrictScalars ℝ
        (z k • Pi.single k (1 : ℂ)) = z k • F z t := by
      change fderiv ℂ f (Function.update z k ((t : ℂ) * z k)) (z k • Pi.single k (1 : ℂ)) = _
      rw [map_smul, ← TauCeti.partialDeriv_apply]
    simpa [γ, Function.comp_def, hval] using
      ((hf (Function.update z k ((t : ℂ) * z k))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        t hline
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
    (((hpf_diff.continuous.comp (h_upd_cont.comp (continuous_const.prodMk continuous_id)))
      |>.const_smul (z k)).intervalIntegrable 0 1)
  have hγ0 : γ 0 = 0 := hz _ (by simp); have hγ1 : γ 1 = f z := by simp [γ]
  rw [hγ1, hγ0, sub_zero, intervalIntegral.integral_smul] at hftc; exact hftc.symm

end WithCoeffSpace

/-- **Subset coordinate hyperplane factorization.** For `S : Finset (Fin n)`, an entire function
`f : (Fin n → ℂ) → ℂ` vanishing on `{z | z k = 0}` for every `k ∈ S` factors globally as
`f z = (∏ k ∈ S, z k) * h z` for an entire `h : (Fin n → ℂ) → ℂ`. -/
theorem Differentiable.exists_differentiable_eq_prod_mul {n : ℕ} (S : Finset (Fin n))
    {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hz : ∀ k ∈ S, ∀ z : Fin n → ℂ, z k = 0 → f z = 0) :
    ∃ h : (Fin n → ℂ) → ℂ, Differentiable ℂ h ∧ ∀ z : Fin n → ℂ, f z = (∏ k ∈ S, z k) * h z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, fun z ↦ by simp⟩
  | @insert a s ha ih =>
    obtain ⟨g, hg_diff, hfg⟩ :=
      Differentiable.exists_differentiable_eq_coord_mul hf a
        (hz a (Finset.mem_insert_self a s))
    have hs_zero : ∀ k ∈ s, ∀ z : Fin n → ℂ, z k = 0 → g z = 0 := fun k hk z hzk ↦ by
      have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
      by_cases hza : z a = 0
      · have hcont : ContinuousAt (fun t : ℂ ↦ g (Function.update z a t)) 0 :=
          (hg_diff.continuous.comp <| continuous_pi fun j ↦ by
            rcases eq_or_ne j a with rfl | hja
            · simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hja]; exact continuous_const).continuousAt
        have hev : (fun t : ℂ ↦ g (Function.update z a t)) =ᶠ[𝓝[≠] (0 : ℂ)] 0 :=
          eventually_nhdsWithin_of_forall fun t ht ↦ by
            have ht0 := hz k (Finset.mem_insert_of_mem hk) (Function.update z a t)
              (by simpa [Function.update_of_ne hka] using hzk)
            rw [hfg, Function.update_self, smul_eq_mul, mul_eq_zero] at ht0
            exact ht0.resolve_left ht
        have hg0 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' hev.symm)
        rwa [← hza, Function.update_eq_self] at hg0
      · have h0 := hz k (Finset.mem_insert_of_mem hk) z hzk
        rw [hfg, smul_eq_mul, mul_eq_zero] at h0; exact h0.resolve_left hza
    obtain ⟨h, hh_diff, hgh⟩ := ih hg_diff hs_zero
    exact ⟨h, hh_diff, fun z ↦ by rw [Finset.prod_insert ha, hfg, hgh, smul_eq_mul, mul_assoc]⟩

end MultivariateTaylor

/-! ### 2. Monomial Pullbacks and Quotient Series -/

section MonomialPullback

variable {m n : ℕ}

/-- Monomial morphism `y ↦ (∏ k, y k ^ M j k)_j : (Fin n → ℂ) → (Fin m → ℂ)`. -/
def monomialMap (M : Matrix (Fin m) (Fin n) ℕ) (y : Fin n → ℂ) : Fin m → ℂ :=
  fun j ↦ ∏ k : Fin n, y k ^ M j k

theorem monomialMap_def (M : Matrix (Fin m) (Fin n) ℕ) (y : Fin n → ℂ) :
    monomialMap M y = fun j ↦ ∏ k : Fin n, y k ^ M j k := by rfl

@[simp, grind =] theorem monomialMap_apply (M : Matrix (Fin m) (Fin n) ℕ)
    (y : Fin n → ℂ) (j : Fin m) : monomialMap M y j = ∏ k : Fin n, y k ^ M j k := by rfl

/-- Every monomial map `(Fin n → ℂ) → (Fin m → ℂ)` is entire. -/
theorem differentiable_monomialMap (M : Matrix (Fin m) (Fin n) ℕ) :
    Differentiable ℂ (monomialMap M) :=
  differentiable_pi.2 fun j ↦ by
    simpa [monomialMap] using (show Differentiable ℂ (fun z : Fin n → ℂ ↦ ∏ k, z k ^ M j k) by
      fun_prop)

/-- A monomial map preserves the algebraic complex torus `(ℂ*)ⁿ → (ℂ*)ᵐ`. -/
theorem monomialMap_mem_complexTorus (M : Matrix (Fin m) (Fin n) ℕ)
    {y : Fin n → ℂ} (hy : y ∈ complexTorus n) : monomialMap M y ∈ complexTorus m :=
  mem_complexTorus.2 fun _ ↦
    Finset.prod_ne_zero_iff.2 fun k _ ↦ pow_ne_zero _ (mem_complexTorus.1 hy k)

/-- Exponent-matrix pullback rule for monomials. -/
theorem prod_pow_monomialMap (M : Matrix (Fin m) (Fin n) ℕ) (y : Fin n → ℂ) (α : Fin m → ℕ) :
    ∏ j : Fin m, monomialMap M y j ^ α j = ∏ k : Fin n, y k ^ (∑ j : Fin m, α j * M j k) := by
  simp only [monomialMap_apply]; simp_rw [← Finset.prod_pow]; rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum]
  exact congrArg (y k ^ ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Fréchet derivative of a monomial map at a torus point. -/
theorem fderiv_monomialMap_apply (M : Matrix (Fin m) (Fin n) ℕ) {y : Fin n → ℂ}
    (hy : y ∈ complexTorus n) (v : Fin n → ℂ) (j : Fin m) :
    fderiv ℂ (monomialMap M) y v j =
      monomialMap M y j * ∑ k : Fin n, (M j k : ℂ) * (y k)⁻¹ * v k := by
  rw [fderiv_pi fun j' ↦ (differentiable_pi.1 (differentiable_monomialMap M)) j' y,
    ContinuousLinearMap.pi_apply]
  let gk : Fin n → (Fin n → ℂ) → ℂ := fun k z ↦ z k ^ M j k
  have hfd : fderiv ℂ (fun z : Fin n → ℂ ↦ ∏ k ∈ Finset.univ, gk k z) y =
      ∑ k ∈ Finset.univ, (∏ l ∈ Finset.univ.erase k, gk l y) • fderiv ℂ (gk k) y :=
    fderiv_finsetProd fun k _ ↦ (differentiableAt_apply k y).pow _
  change (fderiv ℂ (fun z : Fin n → ℂ ↦ ∏ k ∈ Finset.univ, gk k z) y) v = _
  rw [hfd, sum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_fd : fderiv ℂ (gk k) y =
      ((M j k : ℂ) * y k ^ (M j k - 1)) • ContinuousLinearMap.proj k := by
    rw [show gk k = fun z : Fin n → ℂ ↦ (ContinuousLinearMap.proj (R := ℂ) k z) ^ M j k from rfl,
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k).hasFDerivAt.pow _).fderiv,
      nsmul_eq_mul]; rfl
  rw [smul_apply, hk_fd, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (M j k) with h0 | hpos
  · simp [h0]
  · have hprod : (∏ l ∈ Finset.univ.erase k, gk l y) * y k ^ (M j k - 1) =
        monomialMap M y j * (y k)⁻¹ := by
      have hmul : monomialMap M y j = y k ^ M j k * ∏ l ∈ Finset.univ.erase k, gk l y :=
        (Finset.mul_prod_erase Finset.univ (fun l ↦ gk l y) (Finset.mem_univ k)).symm
      rw [hmul, ← pow_sub_one_mul hpos.ne' (y k)]; field_simp [mem_complexTorus.1 hy k]
    linear_combination (M j k : ℂ) * v k * hprod

/-- **Logarithmic minor pullback formula along a monomial map** on `(ℂ*)ⁿ`. -/
theorem logCoordForm_comp_monomialMap {p : ℕ} (M : Matrix (Fin m) (Fin n) ℕ)
    (I : Fin p ↪o Fin m) {y : Fin n → ℂ} (hy : y ∈ complexTorus n) (v : Fin p → (Fin n → ℂ)) :
    logCoordForm m I (monomialMap M y) (fun j ↦ fderiv ℂ (monomialMap M) y (v j)) =
      ∑ K : Fin p ↪o Fin n,
        ((M.map (Nat.cast : ℕ → ℂ)).submatrix I K).det * logCoordForm n K y v := by
  let b_m := Pi.basisFun ℂ (Fin m); let b_n := Pi.basisFun ℂ (Fin n)
  let L := fderiv ℂ (monomialMap M) y
  rw [logCoordForm_def, coordDiffAlt_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.coe_restrictScalars]
  change (∏ a : Fin p, monomialMap M y (I a))⁻¹ *
      ((ContinuousAlternatingMap.basisForm b_m I).compContinuousLinearMap L v) = _
  rw [ContinuousAlternatingMap.basisForm_compContinuousLinearMap b_m b_n I L]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  let A : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun a c : Fin p ↦ (M (I a) (K c) : ℂ)
  have hmat : (Matrix.of fun a c : Fin p ↦ b_m.repr (L (b_n (K c))) (I a)) =
      Matrix.diagonal (fun a : Fin p ↦ monomialMap M y (I a)) * A *
        Matrix.diagonal (fun c : Fin p ↦ (y (K c))⁻¹) := by
    ext a c; have hL := fderiv_monomialMap_apply M hy (Pi.single (K c) (1 : ℂ)) (I a)
    simp only [b_m, b_n, Pi.basisFun_repr, Pi.basisFun_apply] at hL ⊢
    rw [Matrix.of_apply, hL, Finset.sum_eq_single (K c)
      (fun k _ hkc ↦ by simp [Pi.single_eq_of_ne hkc]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Matrix.mul_apply, Matrix.diagonal, A, mul_assoc]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod_ne : (∏ a : Fin p, monomialMap M y (I a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ ↦
      mem_complexTorus.1 (monomialMap_mem_complexTorus M hy) (I a)
  rw [show ContinuousAlternatingMap.basisForm b_n K v = coordDiffAlt n K v from by
      rw [coordDiffAlt_def, ContinuousAlternatingMap.coe_restrictScalars],
    logCoordForm_apply, coordDiffAlt_apply,
    show A.det = ((M.map (Nat.cast : ℕ → ℂ)).submatrix I K).det from rfl,
    Finset.prod_inv_distrib]
  linear_combination (∏ c : Fin p, y (K c))⁻¹ * (Matrix.of fun i j : Fin p ↦ v j (K i)).det *
    ((M.map (Nat.cast : ℕ → ℂ)).submatrix I K).det * inv_mul_cancel₀ hprod_ne

/-- Form-level logarithmic pullback formula for `(monomialMap M)` using `fderiv ℝ`. -/
theorem logCoordForm_comp_fderiv_real_monomialMap {p : ℕ} (M : Matrix (Fin m) (Fin n) ℕ)
    (I : Fin p ↪o Fin m) {y : Fin n → ℂ} (hy : y ∈ complexTorus n) :
    (logCoordForm m I (monomialMap M y)).compContinuousLinearMap
        (fderiv ℝ (monomialMap M) y) =
      ∑ K : Fin p ↪o Fin n,
        ((M.map (Nat.cast : ℕ → ℂ)).submatrix I K).det • logCoordForm n K y := by
  ext v
  have hfd : fderiv ℝ (monomialMap M) y = (fderiv ℂ (monomialMap M) y).restrictScalars ℝ :=
    ((differentiable_monomialMap M y).hasFDerivAt.restrictScalars ℝ).fderiv
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hfd]
  change logCoordForm m I (monomialMap M y) (fun j ↦ fderiv ℂ (monomialMap M) y (v j)) = _
  rw [ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact logCoordForm_comp_monomialMap M I hy v

private lemma differentiable_of_prod_pow_mul_eq {k : ℕ} (N : ℕ) :
    ∀ (T : Fin k → ℕ) (g h : (Fin k → ℂ) → ℂ), (∑ j : Fin k, T j = N) →
      Differentiable ℂ g → Continuous h → (∀ y : Fin k → ℂ, (∏ j, y j ^ T j) * h y = g y) →
      Differentiable ℂ h := by
  induction N with
  | zero =>
    intro T g h hsum hg _ hmul
    have hT0 : ∀ j, T j = 0 := fun j ↦ Finset.sum_eq_zero_iff.1 hsum j (Finset.mem_univ j)
    have heq : h = g := funext fun y ↦ by simpa [hT0] using hmul y
    exact heq ▸ hg
  | succ r ih =>
    intro T g h hsum hg hh hmul
    have hpos : ∃ j : Fin k, 0 < T j := by
      by_contra hnot; push Not at hnot
      have h0 : ∑ j : Fin k, T j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hnot j)
      omega
    obtain ⟨j, hj⟩ := hpos
    let T' : Fin k → ℕ := Function.update T j (T j - 1)
    have hsum' : ∑ i : Fin k, T' i = r := by
      have heq : T j + ∑ i ∈ Finset.univ.erase j, T i = r + 1 :=
        (Finset.add_sum_erase Finset.univ T (Finset.mem_univ j)).trans hsum
      have heq' : T' j + ∑ i ∈ Finset.univ.erase j, T' i = ∑ i : Fin k, T' i :=
        Finset.add_sum_erase Finset.univ T' (Finset.mem_univ j)
      have herase : ∑ i ∈ Finset.univ.erase j, T' i = ∑ i ∈ Finset.univ.erase j, T i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [← heq']; dsimp only [T']; rw [Function.update_self, herase]; omega
    have hg0 : ∀ y : Fin k → ℂ, y j = 0 → g y = 0 := fun y hy ↦ by
      rw [← hmul y, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hy, zero_pow hj.ne']),
        zero_mul]
    obtain ⟨g', hg', hgg'⟩ := Differentiable.exists_differentiable_eq_coord_mul hg j hg0
    have hmul_ne : ∀ y : Fin k → ℂ, y j ≠ 0 → (∏ i, y i ^ T' i) * h y = g' y := fun y hyj ↦ by
      have hprod : y j * (∏ i, y i ^ T' i) = ∏ i, y i ^ T i := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ y i ^ T i) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ y i ^ T' i) (Finset.mem_univ j)]
        have heq_e : ∏ i ∈ Finset.univ.erase j, y i ^ T' i =
            ∏ i ∈ Finset.univ.erase j, y i ^ T i :=
          Finset.prod_congr rfl fun i hi ↦ by
            rw [show T' i = T i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
        rw [heq_e]; dsimp only [T']
        rw [Function.update_self, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj]
      have h1 : y j * ((∏ i, y i ^ T' i) * h y) = y j * g' y := by
        calc y j * ((∏ i, y i ^ T' i) * h y) = (y j * (∏ i, y i ^ T' i)) * h y := by ring
          _ = (∏ i, y i ^ T i) * h y := by rw [hprod]
          _ = g y := hmul y
          _ = y j * g' y := by simpa [smul_eq_mul] using hgg' y
      exact mul_left_cancel₀ hyj h1
    have hmul' : ∀ y : Fin k → ℂ, (∏ i, y i ^ T' i) * h y = g' y := fun y ↦ by
      by_cases hyj : y j = 0
      · have hupd_cont : Continuous (fun t : ℂ ↦ Function.update y j t) :=
          continuous_pi fun i ↦ by
            rcases eq_or_ne i j with rfl | hij
            · simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hij]; exact continuous_const
        have hL : ContinuousAt (fun t : ℂ ↦
            (∏ i, (Function.update y j t) i ^ T' i) * h (Function.update y j t)) 0 :=
          ((continuous_finsetProd _ fun i _ ↦
            ((continuous_apply i).comp hupd_cont).pow _).mul (hh.comp hupd_cont)).continuousAt
        have hR : ContinuousAt (fun t : ℂ ↦ g' (Function.update y j t)) 0 :=
          (hg'.continuous.comp hupd_cont).continuousAt
        have hev : (fun t : ℂ ↦
              (∏ i, (Function.update y j t) i ^ T' i) * h (Function.update y j t)) =ᶠ[𝓝[≠] (0 : ℂ)]
            fun t ↦ g' (Function.update y j t) :=
          eventually_nhdsWithin_of_forall fun t ht ↦ hmul_ne _ (by simpa using ht)
        have h0 := tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
          ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
        rwa [← hyj, Function.update_eq_self] at h0
      · exact hmul_ne y hyj
    exact ih T' g' h hsum' hg' hh hmul'

/-- **Monomial-pullback quotient expansion.** If `f : (Fin m → ℂ) → ℂ` is entire and every
nonzero Taylor coefficient `polydiscTaylorCoeff f α` has `T k ≤ ∑ j, α j * M j k` for all `k`,
then the divided pullback series `y ↦ ∑' α, polydiscTaylorCoeff f α * ∏ k, y k ^ (∑ j, α j *
M j k - T k)` defines an entire function `h : (Fin n → ℂ) → ℂ` satisfying
`(∏ k, y k ^ T k) * h y = f (monomialMap M y)` everywhere on `ℂⁿ`. -/
theorem Differentiable.exists_hasSum_polydiscTaylorCoeff_monomialMap_div
    {f : (Fin m → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (M : Matrix (Fin m) (Fin n) ℕ) (T : Fin n → ℕ)
    (hT : ∀ α : Fin m → ℕ, polydiscTaylorCoeff f α ≠ 0 → ∀ k : Fin n, T k ≤ ∑ j, α j * M j k) :
    ∃ h : (Fin n → ℂ) → ℂ, Differentiable ℂ h ∧
      (∀ y : Fin n → ℂ, HasSum
        (fun α : Fin m → ℕ ↦ polydiscTaylorCoeff f α * ∏ k, y k ^ (∑ j, α j * M j k - T k))
        (h y)) ∧
      (∀ y : Fin n → ℂ, (∏ k : Fin n, y k ^ T k) * h y = f (monomialMap M y)) := by
  let term : (Fin m → ℕ) → (Fin n → ℂ) → ℂ := fun α y ↦
    polydiscTaylorCoeff f α * ∏ k : Fin n, y k ^ (∑ j : Fin m, α j * M j k - T k)
  let h : (Fin n → ℂ) → ℂ := fun y ↦ ∑' α : Fin m → ℕ, term α y
  have hgeom : Summable (fun α : Fin m → ℕ ↦ ∏ j : Fin m, (2 : ℝ)⁻¹ ^ α j) :=
    (hasSum_prod_geometric_of_norm_lt_one (r := fun _ : Fin m ↦ (2 : ℝ)⁻¹)
      fun _ ↦ by norm_num).summable
  have hbound : ∀ R₁ : ℝ, 0 ≤ R₁ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ α : Fin m → ℕ, ∀ y ∈ Metric.closedBall (0 : Fin n → ℂ) R₁,
        ‖term α y‖ ≤ C * ∏ j : Fin m, (2 : ℝ)⁻¹ ^ α j := fun R₁ hR₁ ↦ by
    let R' : Fin m → ℝ := fun j ↦ 2 * ∏ k : Fin n, (R₁ + 1) ^ M j k
    have hR₁_ge : 1 ≤ R₁ + 1 := le_add_of_nonneg_left hR₁
    have hR'_pos : ∀ j, 0 < R' j := fun j ↦
      mul_pos two_pos (Finset.prod_pos fun k _ ↦ pow_pos (by linarith) _)
    obtain ⟨M₀, hM₀⟩ := (isCompact_univ_pi fun j ↦
      isCompact_closedBall (0 : ℂ) (R' j)).exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun α y hy ↦ ?_⟩
    by_cases hα : polydiscTaylorCoeff f α = 0
    · simp only [term, hα, zero_mul, norm_zero]
      exact mul_nonneg (le_max_right _ _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    · have hcoeff : ‖polydiscTaylorCoeff f α‖ ≤ max M₀ 0 * ∏ j : Fin m, (R' j)⁻¹ ^ α j := by
        rw [← Differentiable.torusIntegral_cauchyCoeff_eq hf hR'_pos α]
        have hle := TauCeti.norm_torusIntegral_cauchyCoeff_le (c := 0) (f := f) (R := R')
          hR'_pos (fun z hz ↦ hM₀ z fun j _ ↦ sphere_subset_closedBall (hz j trivial)) α
        simp only [sub_zero, Pi.zero_apply] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.2 (hR'_pos _).le) _))
      have hyk (k : Fin n) : ‖y k‖ ≤ R₁ + 1 := by
        have hk : ‖y k‖ ≤ R₁ :=
          (norm_le_pi_norm y k).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
        linarith
      have hprod_le :
          (∏ k : Fin n, ‖y k‖ ^ (∑ j : Fin m, α j * M j k - T k)) ≤
            ∏ j : Fin m, (∏ k : Fin n, (R₁ + 1) ^ M j k) ^ α j := by
        calc (∏ k : Fin n, ‖y k‖ ^ (∑ j : Fin m, α j * M j k - T k))
            ≤ ∏ k : Fin n, (R₁ + 1) ^ (∑ j : Fin m, α j * M j k - T k) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun k _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (hyk k) _
          _ ≤ ∏ k : Fin n, (R₁ + 1) ^ (∑ j : Fin m, α j * M j k) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (by linarith) _) fun k _ ↦
                pow_le_pow_right₀ hR₁_ge (Nat.sub_le _ _)
          _ = ∏ k : Fin n, ∏ j : Fin m, ((R₁ + 1) ^ M j k) ^ α j :=
              Finset.prod_congr rfl fun k _ ↦ by
                rw [← Finset.prod_pow_eq_pow_sum]
                exact Finset.prod_congr rfl fun j _ ↦ by rw [mul_comm, pow_mul]
          _ = ∏ j : Fin m, (∏ k : Fin n, (R₁ + 1) ^ M j k) ^ α j := by
              rw [Finset.prod_comm]
              exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_pow _ _ _
      calc ‖term α y‖
          = ‖polydiscTaylorCoeff f α‖ * ∏ k : Fin n, ‖y k‖ ^ (∑ j : Fin m, α j * M j k - T k) := by
              simp [term, norm_prod, norm_pow]
        _ ≤ (max M₀ 0 * ∏ j : Fin m, (R' j)⁻¹ ^ α j) *
              ∏ j : Fin m, (∏ k : Fin n, (R₁ + 1) ^ M j k) ^ α j :=
            mul_le_mul hcoeff hprod_le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (le_max_right _ _)
                (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.2 (hR'_pos _).le) _))
        _ = max M₀ 0 * ∏ j : Fin m, (2 : ℝ)⁻¹ ^ α j := by
            rw [mul_assoc, ← Finset.prod_mul_distrib]; congr 1
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← mul_pow]; congr 1
            have hp0 : ∏ k : Fin n, (R₁ + 1) ^ M j k ≠ 0 :=
              (Finset.prod_pos fun k _ ↦ pow_pos (by linarith) _).ne'
            simp only [R']; field_simp [hp0]
  have hsum : ∀ y : Fin n → ℂ, Summable (fun α : Fin m → ℕ ↦ term α y) := fun y ↦ by
    obtain ⟨C, -, hC⟩ := hbound ‖y‖ (norm_nonneg y)
    exact Summable.of_norm_bounded (hgeom.mul_left C) fun α ↦
      hC α y (Metric.mem_closedBall.2 (by rw [dist_zero_right]))
  have hh_cont : Continuous h := continuous_iff_continuousAt.2 fun y₀ ↦ by
    let R₁ : ℝ := ‖y₀‖ + 1
    obtain ⟨C, -, hC⟩ := hbound R₁ (by positivity)
    have htend : TendstoUniformlyOn
        (fun A : Finset (Fin m → ℕ) ↦ fun y : Fin n → ℂ ↦ ∑ α ∈ A, term α y) h
        atTop (Metric.closedBall (0 : Fin n → ℂ) R₁) :=
      tendstoUniformlyOn_tsum (hgeom.mul_left C) hC
    have hcont_term (α : Fin m → ℕ) : Continuous (term α) :=
      continuous_const.mul (continuous_finsetProd Finset.univ fun k _ ↦
        (continuous_apply k).pow (∑ j : Fin m, α j * M j k - T k))
    have hcont_on : ContinuousOn h (Metric.closedBall (0 : Fin n → ℂ) R₁) :=
      htend.continuousOn (Eventually.of_forall fun A ↦
        (continuous_finsetSum A fun α _ ↦ hcont_term α).continuousOn).frequently
    exact hcont_on.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp [R₁]))
  have hmul : ∀ y : Fin n → ℂ, (∏ k : Fin n, y k ^ T k) * h y = f (monomialMap M y) := fun y ↦ by
    have hL := (hsum y).hasSum.mul_left (∏ k : Fin n, y k ^ T k)
    have hR := Differentiable.hasSum_polydiscTaylorCoeff hf (monomialMap M y)
    have hterm_eq : (fun α : Fin m → ℕ ↦ (∏ k : Fin n, y k ^ T k) * term α y) =
        fun α : Fin m → ℕ ↦ (∏ j : Fin m, monomialMap M y j ^ α j) •
          polydiscTaylorCoeff f α := funext fun α ↦ by
      rw [smul_eq_mul, prod_pow_monomialMap M y α]
      by_cases hα : polydiscTaylorCoeff f α = 0
      · simp [term, hα]
      · dsimp only [term]
        rw [mul_left_comm, ← Finset.prod_mul_distrib, mul_comm (polydiscTaylorCoeff f α)]
        congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [← pow_add, Nat.add_sub_of_le (hT α hα k)]
    rw [hterm_eq] at hL; exact hL.unique hR
  exact ⟨h, differentiable_of_prod_pow_mul_eq (∑ k, T k) T _ h rfl
    (hf.comp (differentiable_monomialMap M)) hh_cont hmul,
    fun y ↦ (hsum y).hasSum, hmul⟩

end MonomialPullback

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def evalFormCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℕ} (v : Fin p → E) :
    (E [⋀^Fin p]→L[ℝ] F) →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := (· v)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ i : Fin p, ‖v i‖) fun α ↦ (α.le_opNorm v).trans (le_of_eq (mul_comm _ _))

private lemma basis_eval_pair_eq {e0 e1 : Fin 1 ↪o Fin 2} (he0 : e0 0 = 0) (he1 : e1 0 = 1)
    (hI : ∀ I : Fin 1 ↪o Fin 2, I = e0 ∨ I = e1)
    (g : (Fin 1 ↪o Fin 2) → (Fin 2 → ℂ) → ℂ) (hg : ∀ I, Differentiable ℂ (g I)) (j : Fin 2) :
    (fun y ↦ (holomorphicFormOfCoords g hg).1.1 y (fun _ ↦ Pi.single j 1)) =
      fun y ↦ g (if j = 0 then e0 else e1) y := funext fun y ↦ by
  refine (congrArg (fun η : (Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦ η (fun _ ↦ Pi.single j 1))
    (holomorphicFormOfCoords_apply g hg y)).trans ?_
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (if j = 0 then e0 else e1)
    (fun I _ hI_ne ↦ by
      rcases hI I with rfl | rfl <;> fin_cases j <;> simp [coordDiffAlt_apply, he0, he1] at hI_ne ⊢)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  fin_cases j <;> simp [coordDiffAlt_apply, he0, he1]

/-- Active witness on `ℂ²` (`Fin 2 → ℂ`) and sharpness witnesses on `ℂ` for `IsHolomorphic`. -/
theorem exists_holomorphic_oneForm_witnesses :
    let e0 : Fin 1 ↪o Fin 2 := OrderEmbedding.ofStrictMono (fun _ ↦ 0) (fun _ _ h ↦ by omega)
    let g : (Fin 1 ↪o Fin 2) → (Fin 2 → ℂ) → ℂ :=
      fun I z ↦ if I = e0 then z 0 * z 1 else z 0 ^ 2
    let hg : ∀ I, Differentiable ℂ (g I) := fun I ↦ by
      by_cases h : I = e0 <;> simp only [g, h, ↓reduceIte] <;> fun_prop
    let η := holomorphicFormOfCoords g hg
    let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
    η.1.IsHolomorphic ∧ mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 1 η.1 ≠ 0 ∧
      polydiscTaylorCoeff (g e0) ![1, 1] = 1 ∧
      logCoordForm 2 e0 (monomialMap M ![2, 3])
          (fun _ : Fin 1 ↦ fderiv ℂ (monomialMap M) ![2, 3] ![1, 0]) = 1 / 2 ∧
      (∃ α : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1,
        α.IsOfType (ofComplexManifold ℂ ℂ) 1 0 ∧ ¬ α.IsHolomorphic) ∧
      (∃ β : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1,
        (ofComplexManifold ℂ ℂ).delBar β = 0 ∧ ¬ β.IsHolomorphic) := by
  let e0 : Fin 1 ↪o Fin 2 := OrderEmbedding.ofStrictMono (fun _ ↦ 0) (fun _ _ h ↦ by omega)
  let e1 : Fin 1 ↪o Fin 2 := OrderEmbedding.ofStrictMono (fun _ ↦ 1) (fun _ _ h ↦ by omega)
  have he00 : e0 0 = 0 := rfl; have he10 : e1 0 = 1 := rfl
  have he01 : e0 ≠ e1 := fun h ↦ absurd (DFunLike.congr_fun h 0) (by decide)
  have hI : ∀ I : Fin 1 ↪o Fin 2, I = e0 ∨ I = e1 := fun I ↦ by
    rcases (by omega : (I 0 : ℕ) = 0 ∨ (I 0 : ℕ) = 1) with h | h <;>
      [left; right] <;> ext j <;> fin_cases j <;> exact h
  let g : (Fin 1 ↪o Fin 2) → (Fin 2 → ℂ) → ℂ := fun I z ↦ if I = e0 then z 0 * z 1 else z 0 ^ 2
  have hg : ∀ I, Differentiable ℂ (g I) := fun I ↦ by
    by_cases h : I = e0 <;> simp only [g, h, ↓reduceIte] <;> fun_prop
  let η := holomorphicFormOfCoords g hg
  let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
  have hdη : mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 1 η.1 ≠ 0 := by
    intro h0; let z1 : Fin 2 → ℂ := ![1, 1]
    let ηf : (Fin 2 → ℂ) → (Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := fun y ↦ η.1.1 y
    have hval : extDeriv ηf z1 ![Pi.single 0 1, Pi.single 1 1] = 0 := by
      rw [← mextDeriv_eq_extDeriv, ← mextDerivₗ_apply, h0]; rfl
    have hcd : ContDiff ℝ ∞ ηf := isSmoothForm_modelSpace_iff.1 η.1.isSmoothForm
    have hfun := basis_eval_pair_eq he00 he10 hI g hg
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 0
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 1
    have h10 :
        fderiv ℝ (fun y ↦ ηf y (fun _ ↦ Pi.single (1 : Fin 2) 1)) z1 (Pi.single 0 1) = 2 := by
      change fderiv ℝ (fun y ↦ η.1.1 y (fun _ ↦ Pi.single (1 : Fin 2) 1)) z1 _ = 2
      rw [hfun 1]; simp only [one_ne_zero, ↓reduceIte, g, he01.symm]
      rw [show (fun y : Fin 2 → ℂ ↦ y 0 ^ 2) = fun y ↦ p0 y ^ 2 from rfl,
        ((p0.hasFDerivAt (x := z1)).pow 2).fderiv]
      norm_num [z1, p0]
    have h01 :
        fderiv ℝ (fun y ↦ ηf y (fun _ ↦ Pi.single (0 : Fin 2) 1)) z1 (Pi.single 1 1) = 1 := by
      change fderiv ℝ (fun y ↦ η.1.1 y (fun _ ↦ Pi.single (0 : Fin 2) 1)) z1 _ = 1
      rw [hfun 0]; simp only [↓reduceIte, g]
      rw [show (fun y : Fin 2 → ℂ ↦ y 0 * y 1) = (p0 * p1) from rfl,
        ((p0.hasFDerivAt (x := z1)).mul (p1.hasFDerivAt (x := z1))).fderiv]
      norm_num [z1, p0, p1]
    rw [extDeriv_apply_pair_of_differentiableAt (hcd.differentiable (by simp) z1), h10, h01] at hval
    norm_num at hval
  have htaylor : polydiscTaylorCoeff (g e0) ![1, 1] = 1 := by
    have hcoeff : ∀ w : Fin 2 → ℂ, (∀ i, ‖w i‖ ≤ 1) → HasSum (fun α : Fin 2 → ℕ ↦
        (∏ i : Fin 2, w i ^ α i) • (if α = ![1, 1] then (1 : ℂ) else 0)) (g e0 w) := fun w _ ↦ by
      rw [show g e0 w = w 0 * w 1 by simp [g]]
      convert hasSum_ite_eq (![1, 1] : Fin 2 → ℕ) (w 0 * w 1) using 1
      funext α; split_ifs with h <;> [subst h; skip] <;> simp [Fin.prod_univ_two]
    simpa using (polydiscTaylorCoeff_eq_of_hasSum (hg e0) hcoeff ⟨4, fun _ ↦ 2, fun _ ↦ one_lt_two,
      fun α ↦ by split_ifs with h <;> [subst h; skip] <;> norm_num [Fin.prod_univ_two]⟩
      ![1, 1]).symm
  have hlog : logCoordForm 2 e0 (monomialMap M ![2, 3])
      (fun _ : Fin 1 ↦ fderiv ℂ (monomialMap M) ![2, 3] ![1, 0]) = 1 / 2 := by
    have hy : (![2, 3] : Fin 2 → ℂ) ∈ complexTorus 2 :=
      mem_complexTorus.2 fun j ↦ by fin_cases j <;> norm_num
    have hdet0 : ((M.map (Nat.cast : ℕ → ℂ)).submatrix e0 e0).det = 1 := by
      rw [Matrix.det_fin_one]; change (M (e0 0) (e0 0) : ℂ) = 1; rw [he00]; norm_num [M]
    rw [logCoordForm_comp_monomialMap M e0 hy, Finset.sum_eq_single e0 (fun K _ hKe0 ↦ by
        rw [(hI K).resolve_left hKe0, logCoordForm_apply, Matrix.det_fin_one]; simp [he10])
      (fun h ↦ absurd (Finset.mem_univ _) h), hdet0, one_mul, logCoordForm_apply]
    simp [he00]
  let dz0 : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℂ)
  let α : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1 := ⟨fun z ↦ (star z) • dz0, (isSmoothForm_modelSpace_iff.mpr <|
    (Complex.conjCLE.contDiff.restrict_scalars ℝ).smul contDiff_const).mem_smoothBundleForms⟩
  have hα_type : α.IsOfType (ofComplexManifold ℂ ℂ) 1 0 := by
    rw [SmoothForm.isOfType_one_zero_iff]; intro z v
    let v' : ℂ := v; dsimp only; rw [toEndomorphism_ofComplexManifold]
    change star z * (Complex.I * v') = Complex.I * (star z * v'); ring
  have hα_not : ¬ α.IsHolomorphic := fun h ↦ by
    have hd := (hα_type.delBar_apply_eq_zero_iff_inChartAt 0).1 (by rw [h.delBar_eq_zero]; rfl)
    have hin : RoughForm.inChartAt (I := 𝓘(ℝ, ℂ)) α.1 0 = α.1 := funext fun w ↦ by ext v; simp
    have hconj : DifferentiableAt ℂ Complex.conjCLE 0 := by
      rw [show (Complex.conjCLE : ℂ → ℂ) = fun y ↦ α.1 y ![(1 : ℂ)] from funext fun y ↦ by
        change star y = star y * (1 : ℂ); rw [mul_one]]
      exact (evalFormCLM ℂ ℂ ![(1 : ℂ)]).differentiableAt.comp 0 (hin ▸ hd)
    have heq :=
      (hconj.hasFDerivAt.restrictScalars ℝ).unique (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
    have hmul := (fderiv ℂ Complex.conjCLE 0).map_smul Complex.I 1
    rw [smul_eq_mul, mul_one, show fderiv ℂ Complex.conjCLE 0 1 = 1 from by
        simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) heq,
      smul_eq_mul, mul_one, show fderiv ℂ Complex.conjCLE 0 Complex.I = -Complex.I from by
        simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) heq] at hmul
    exact (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by linear_combination hmul.symm)
  let dzbar : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  let β : SmoothForm 𝓘(ℝ, ℂ) ℂ ℂ 1 :=
    ⟨fun _ ↦ dzbar, (isSmoothForm_modelSpace_iff.mpr contDiff_const).mem_smoothBundleForms⟩
  have hβ_type01 : β.IsOfType (ofComplexManifold ℂ ℂ) 0 1 := by
    rw [SmoothForm.isOfType_zero_one_iff]; intro z v
    let v' : ℂ := v; dsimp only; rw [toEndomorphism_ofComplexManifold]
    change star (Complex.I * v') = -Complex.I * star v'; simp [mul_comm]
  have hβ_delBar : (ofComplexManifold ℂ ℂ).delBar β = 0 := by
    have hm : mextDerivₗ 𝓘(ℝ, ℂ) 1 β = 0 := by
      ext z v; rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv]
      let v' : Fin 2 → ℂ := v
      change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fun _ : ℂ ↦ dzbar) z) v' = 0
      rw [(hasFDerivAt_const dzbar z).fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      simp
    rw [hβ_type01.delBar_eq, hm, map_zero]
  have hβ_not : ¬ β.IsHolomorphic := fun h ↦ by
    have hv := congrArg (fun η : ℂ [⋀^Fin 1]→L[ℝ] ℂ ↦ η ![1])
      ((h.isOfType.apply 0).eq_zero_of_ne (hβ_type01.apply 0) (by decide))
    change Complex.conjCLE (1 : ℂ) = 0 at hv; simp at hv
  exact ⟨(mem_holomorphicForm η.1).1 η.2, hdη, htaylor, hlog,
    ⟨α, hα_type, hα_not⟩, ⟨β, hβ_delBar, hβ_not⟩⟩

/-- Witness for `exists_hasSum_polydiscTaylorCoeff_monomialMap_div` on `f(x, y) = x * y` under
the blow-up monomial map `(u, v) ↦ (u, u * v)` with multiplicity factor `u^2` (`T = ![2, 0]`). -/
theorem exists_polydiscTaylorCoeff_monomialMap_div_witness :
    let f : (Fin 2 → ℂ) → ℂ := fun x ↦ x 0 * x 1
    let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else
      if j = 0 then 1 else 0
    ∃ h : (Fin 2 → ℂ) → ℂ, Differentiable ℂ h ∧
      (∀ y : Fin 2 → ℂ, (y 0 ^ 2 * y 1 ^ 0) * h y = f (monomialMap M y)) ∧
      h ![5, 7] = 7 := by
  let f : (Fin 2 → ℂ) → ℂ := fun x ↦ x 0 * x 1
  let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else
    if j = 0 then 1 else 0
  have hf : Differentiable ℂ f := by fun_prop
  have hcoeff : ∀ α : Fin 2 → ℕ, polydiscTaylorCoeff f α = if α = ![1, 1] then 1 else 0 := by
    intro α
    have hs : ∀ w : Fin 2 → ℂ, (∀ i, ‖w i‖ ≤ 1) → HasSum (fun β : Fin 2 → ℕ ↦
        (∏ i : Fin 2, w i ^ β i) • (if β = ![1, 1] then (1 : ℂ) else 0)) (f w) := fun w _ ↦ by
      rw [show f w = w 0 * w 1 from rfl]
      convert hasSum_ite_eq (![1, 1] : Fin 2 → ℕ) (w 0 * w 1) using 1
      funext β; split_ifs with h <;> [subst h; skip] <;> simp [Fin.prod_univ_two]
    exact (polydiscTaylorCoeff_eq_of_hasSum hf hs ⟨4, fun _ ↦ 2, fun _ ↦ one_lt_two, fun β ↦ by
      split_ifs with h <;> [subst h; skip] <;> norm_num [Fin.prod_univ_two]⟩ α).symm
  obtain ⟨h, hh_diff, hh_sum, hh_mul⟩ :=
    Differentiable.exists_hasSum_polydiscTaylorCoeff_monomialMap_div hf M
      ![2, 0] fun α hα k ↦ by
    rw [hcoeff] at hα
    have hα11 : α = ![1, 1] := by by_contra hne; simp [hne] at hα
    subst hα11; fin_cases k <;> decide
  refine ⟨h, hh_diff, fun y ↦ ?_, ?_⟩
  · have hm := hh_mul y
    rw [Fin.prod_univ_two] at hm
    exact hm
  · have hm : (y : Fin 2 → ℂ) →
        (fun α : Fin 2 → ℕ ↦ polydiscTaylorCoeff f α * ∏ k, y k ^ (∑ j, α j * M j k - ![2, 0] k))
        = fun α ↦ if α = ![1, 1] then y 1 else 0 := fun y ↦ funext fun α ↦ by
      rw [hcoeff]; split_ifs with hα
      · subst hα; simp [Fin.prod_univ_two, M]
      · simp
    have h1 := hh_sum ![5, 7]
    rw [hm ![5, 7]] at h1
    exact h1.unique (hasSum_ite_eq (![1, 1] : Fin 2 → ℕ) (7 : ℂ))

end Witnesses

end ComplexManifold
