module

public import PaperLib.Probability.RandomMatrix.VarianceProfileDyson.DysonKacKrein

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Transpose Duality, Dyson Spectral Gap at Zero, and Effective Regularization Limits

Establishes transpose-rescaling duality (`dysonTransposeScale`), spectral gaps at zero for `p < n`
(`exists_spectralGap_dysonRightMeasure_of_lt`) and `p > n`
(`exists_spectralGap_dysonLeftMeasure_of_gt`), `λ → 0⁺` boundary limits (`dysonRightZero`,
`dysonRightDerivZero`, `dysonLeftZero`, `dysonLeftDerivZero`), effective regularization
(`dysonKappa`, `dysonKappaZero`, `dysonKappaDerivZero`), Dyson--Kappa identities,
quasi-doubly-stochastic closed forms, and rectangular witnesses.

## Main declarations

* `ProbabilityTheory.dysonTransposeScale`, `ProbabilityTheory.dysonRightEntry_dysonTransposeScale`,
  `ProbabilityTheory.dysonLeftEntry_dysonTransposeScale`,
  `ProbabilityTheory.dysonRightMeasure_dysonTransposeScale`,
  `ProbabilityTheory.dysonLeftMeasure_dysonTransposeScale`.
* `ProbabilityTheory.dysonRightEntry_neg_ofReal_re_eq_integral`,
  `ProbabilityTheory.dysonLeftEntry_neg_ofReal_re_eq_integral`,
  `ProbabilityTheory.exists_spectralGap_dysonRightMeasure_of_lt`,
  `ProbabilityTheory.exists_spectralGap_dysonLeftMeasure_of_gt`.
* `ProbabilityTheory.dysonRightZero`, `ProbabilityTheory.dysonRightDerivZero`,
  `ProbabilityTheory.dysonRightSolZero`, `ProbabilityTheory.dysonRightSolDerivZero`,
  `ProbabilityTheory.dysonLeftZero`, `ProbabilityTheory.dysonLeftDerivZero`,
  `ProbabilityTheory.dysonLeftSolZero`, `ProbabilityTheory.dysonLeftSolDerivZero`,
  `ProbabilityTheory.tendsto_dysonRightEntry_neg_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_deriv_dysonRightEntry_neg_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_dysonLeftEntry_neg_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_deriv_dysonLeftEntry_neg_nhdsGT_zero`.
* `ProbabilityTheory.dysonKappaEntry`, `ProbabilityTheory.dysonKappa`,
  `ProbabilityTheory.dysonKappaZeroEntry`, `ProbabilityTheory.dysonKappaDerivZeroEntry`,
  `ProbabilityTheory.dysonKappaZero`, `ProbabilityTheory.dysonKappaDerivZero`,
  `ProbabilityTheory.hasDerivAt_dysonKappaEntry`,
  `ProbabilityTheory.dysonRightEntry_neg_re_eq_div_dysonKappaEntry`,
  `ProbabilityTheory.one_sub_mul_dysonRightEntry_neg_re_eq`,
  `ProbabilityTheory.sq_mul_deriv_dysonRightEntry_neg_re_eq`,
  `ProbabilityTheory.tendsto_dysonKappaEntry_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_deriv_dysonKappaEntry_nhdsGT_zero`.
* `ProbabilityTheory.dysonKappaEntry_eq_inv_companionMPStieltjesReal`,
  `ProbabilityTheory.dysonRightZero_eq_of_quasiDoublyStochastic_lt`,
  `ProbabilityTheory.dysonLeftZero_eq_of_quasiDoublyStochastic_gt`,
  `ProbabilityTheory.dysonLeftDerivZero_eq_of_quasiDoublyStochastic_gt`,
  `ProbabilityTheory.dysonKappaZeroEntry_eq_of_quasiDoublyStochastic_gt`,
  `ProbabilityTheory.dysonKappaDerivZeroEntry_eq_of_quasiDoublyStochastic_gt`,
  `ProbabilityTheory.dysonRightZero_ones_two_one`,
  `ProbabilityTheory.dysonKappaZeroEntry_ones_one_two`.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal Matrix NNReal
namespace ProbabilityTheory

/-! ### Section 1: Transpose-rescaling duality -/
section TransposeDuality

/-- Rescaled transpose `γ' j i = √(p / n) * γ i j` of `γ : Matrix (Fin n) (Fin p) ℝ`. -/
def dysonTransposeScale {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun j i ↦ Real.sqrt ((p : ℝ) / (n : ℝ)) * γ i j

/-- Definitional expansion of `ProbabilityTheory.dysonTransposeScale`. -/
theorem dysonTransposeScale_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    dysonTransposeScale γ = Matrix.of fun j i ↦ Real.sqrt ((p : ℝ) / (n : ℝ)) * γ i j := by rfl

@[simp, grind =] theorem dysonTransposeScale_apply {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) (i : Fin n) :
    dysonTransposeScale γ j i = Real.sqrt ((p : ℝ) / (n : ℝ)) * γ i j := by rfl

private lemma isBipartiteDysonSol_dysonTransposeScale {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} {T : Fin p → ℂ} {Ttilde : Fin n → ℂ} (hsol : IsBipartiteDysonSol γ z T Ttilde) :
    IsBipartiteDysonSol (dysonTransposeScale γ) z Ttilde T := by
  rw [isBipartiteDysonSol_iff] at hsol ⊢
  have hS {m k : ℕ} (f : Fin m → ℂ) (w₁ w₂ : Fin m → ℝ)
      (hw : ∀ x, (k : ℝ)⁻¹ * (w₁ x) ^ 2 = (n : ℝ)⁻¹ * (w₂ x) ^ 2) :
      (((k : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x, (((w₁ x) ^ 2 : ℝ) : ℂ) * f x =
        (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x, (((w₂ x) ^ 2 : ℝ) : ℂ) * f x := by
    simp only [Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_congr rfl fun x _ ↦ by congr 1; exact_mod_cast hw x
  have hsq (j : Fin p) (i : Fin n) :
      (p : ℝ)⁻¹ * (dysonTransposeScale γ j i) ^ 2 = (n : ℝ)⁻¹ * (γ i j) ^ 2 := by
    rw [dysonTransposeScale_apply, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [Nat.cast_ne_zero.mpr j.pos.ne']
  exact ⟨fun i ↦ by simpa only [hS T _ _ (fun j ↦ hsq j i)] using hsol.2 i,
    fun j ↦ by simpa only [hS Ttilde _ _ (fun i ↦ hsq j i)] using hsol.1 j⟩

private lemma dysonEntry_dysonTransposeScale {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    dysonRightEntry (dysonTransposeScale γ) z = dysonLeftEntry γ z ∧
      dysonLeftEntry (dysonTransposeScale γ) z = dysonRightEntry γ z :=
  let h := eq_dysonEntry_of_isBipartiteDysonSol_zeta (dysonTransposeScale γ) hz
    (isBipartiteDysonSol_dysonTransposeScale γ (isBipartiteDysonSol_dysonEntry γ hz))
    (fun i ↦ im_dysonZeta_mul_dysonLeftEntry_pos γ hz i)
  ⟨h.1.symm, h.2.symm⟩

/-- Transpose-rescaling duality swaps `dysonRightEntry` and `dysonLeftEntry`. -/
@[simp] theorem dysonRightEntry_dysonTransposeScale {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (z : ℂ) : dysonRightEntry (dysonTransposeScale γ) z = dysonLeftEntry γ z := by
  by_cases hz : z ∈ TauCeti.extNonnegReals; · exact (dysonEntry_dysonTransposeScale γ hz).1
  · ext i; simp [hz]

/-- Transpose-rescaling duality swaps `dysonLeftEntry` and `dysonRightEntry`. -/
@[simp] theorem dysonLeftEntry_dysonTransposeScale {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (z : ℂ) : dysonLeftEntry (dysonTransposeScale γ) z = dysonRightEntry γ z := by
  by_cases hz : z ∈ TauCeti.extNonnegReals; · exact (dysonEntry_dysonTransposeScale γ hz).2
  · ext j; simp [hz]

/-- Transpose-rescaling duality swaps `dysonRightSol` and `dysonLeftSol`. -/
@[simp] theorem dysonRightSol_dysonTransposeScale {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (z : ℂ) : dysonRightSol (dysonTransposeScale γ) z = dysonLeftSol γ z := by
  rw [dysonRightSol_def, dysonLeftSol_def, dysonRightEntry_dysonTransposeScale]

/-- Transpose-rescaling duality swaps `dysonLeftSol` and `dysonRightSol`. -/
@[simp] theorem dysonLeftSol_dysonTransposeScale {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (z : ℂ) : dysonLeftSol (dysonTransposeScale γ) z = dysonRightSol γ z := by
  rw [dysonLeftSol_def, dysonRightSol_def, dysonLeftEntry_dysonTransposeScale]

/-- Identifies `dysonRightMeasure (dysonTransposeScale γ)` with `dysonLeftMeasure γ`. -/
@[simp] theorem dysonRightMeasure_dysonTransposeScale {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) : dysonRightMeasure (dysonTransposeScale γ) i = dysonLeftMeasure γ i :=
  (eq_dysonRightMeasure_of_resolventTransform_eq _ i fun _ hz ↦ by
    rw [← dysonLeftEntry_eq_resolventTransform γ
      (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne') i,
      dysonRightEntry_dysonTransposeScale]).symm

/-- Identifies `dysonLeftMeasure (dysonTransposeScale γ)` with `dysonRightMeasure γ`. -/
@[simp] theorem dysonLeftMeasure_dysonTransposeScale {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : dysonLeftMeasure (dysonTransposeScale γ) j = dysonRightMeasure γ j :=
  (eq_dysonLeftMeasure_of_resolventTransform_eq _ j fun _ hz ↦ by
    rw [← dysonRightEntry_eq_resolventTransform γ
      (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne') j,
      dysonLeftEntry_dysonTransposeScale]).symm
end TransposeDuality

/-! ### Section 2: Dyson spectral gap at the origin (`p < n` and `p > n`) -/
section SpectralGap

private lemma neg_ofReal_mem_cut {lam : ℝ} (hlam : 0 < lam) :
    (-(lam : ℂ)) ∈ TauCeti.extNonnegReals := by
  simpa only [Complex.ofReal_neg] using
    TauCeti.ofReal_mem_extNonnegReals_of_neg (neg_lt_zero.mpr hlam)

private lemma tendsto_finset_sum_aux {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma norm_sum_ofReal_mul_le {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    {d : ι → ℂ} {B : ℝ} (hd : ∀ i, ‖d i‖ ≤ B) : ‖∑ i, (c i : ℂ) * d i‖ ≤ (∑ i, c i) * B := by
  rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc i)]
  exact mul_le_mul_of_nonneg_left (hd i) (hc i)

private lemma integral_inv_add_of_compl_Ici_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Ici (0 : ℝ))ᶜ = 0) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun w : ℝ ↦ (w + lam)⁻¹) μ ∧
      ∫ w : ℝ, ((w : ℂ) - -(lam : ℂ))⁻¹ ∂μ = ((∫ w : ℝ, (w + lam)⁻¹ ∂μ : ℝ) : ℂ) :=
  ⟨(integrable_const lam⁻¹).mono' (by fun_prop) ((ae_iff.mpr hsupp).mono fun w hw ↦
      (Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg hw hlam.le))).trans_le
        (inv_anti₀ hlam (by linarith [show 0 ≤ w from hw]))),
    (integral_complex_ofReal.symm.trans
      (integral_congr_ae ((ae_iff.mpr hsupp).mono fun _ _ ↦ by push_cast; ring))).symm⟩

/-- Real integral representation of `(dysonRightEntry γ (-lam) j).re` for `0 < lam`. -/
theorem dysonRightEntry_neg_ofReal_re_eq_integral {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    (dysonRightEntry γ (-(lam : ℂ)) j).re = ∫ w : ℝ, (w + lam)⁻¹ ∂(dysonRightMeasure γ j) := by
  rw [dysonRightEntry_eq_integral γ (neg_ofReal_mem_cut hlam) j, (integral_inv_add_of_compl_Ici_zero
    (dysonRightMeasure_compl_Ici_zero γ j) hlam).2, Complex.ofReal_re]

/-- Real integral representation of `(dysonLeftEntry γ (-lam) i).re` for `0 < lam`. -/
theorem dysonLeftEntry_neg_ofReal_re_eq_integral {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    (dysonLeftEntry γ (-(lam : ℂ)) i).re = ∫ w : ℝ, (w + lam)⁻¹ ∂(dysonLeftMeasure γ i) := by
  simpa using dysonRightEntry_neg_ofReal_re_eq_integral (dysonTransposeScale γ) hlam i

private lemma neg_axis_real_dyson_eqs {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    (∀ j : Fin p, (dysonRightEntry γ (-(lam : ℂ)) j).re = (lam + (n : ℝ)⁻¹ * ∑ i : Fin n,
        (γ i j) ^ 2 * (lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re))⁻¹) ∧
      (∀ i : Fin n, lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re = (1 + (n : ℝ)⁻¹ * ∑ j : Fin p,
        (γ i j) ^ 2 * (dysonRightEntry γ (-(lam : ℂ)) j).re)⁻¹) := by
  have hz := neg_ofReal_mem_cut hlam; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have hc := dysonRightEntry_eq γ hz j
    rw [Finset.sum_congr rfl fun i _ ↦ congrArg ((((γ i j) ^ 2 : ℝ) : ℂ) * ·)
      (dysonLeftEntry_neg_ofReal_eq_ofReal_re γ hlam i)] at hc
    have heq : -((-(lam : ℂ)) * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, (((γ i j) ^ 2 : ℝ) : ℂ) *
        ((dysonLeftEntry γ (-(lam : ℂ)) i).re : ℂ)))⁻¹ = (((lam + (n : ℝ)⁻¹ * ∑ i,
          (γ i j) ^ 2 * (lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re))⁻¹ : ℝ) : ℂ) := by
      rw [neg_mul, inv_neg, neg_neg]; push_cast; simp only [mul_add, mul_one, Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa only [Complex.ofReal_re] using congrArg Complex.re (hc.trans heq)
  · have hc := dysonLeftEntry_eq γ hz i
    rw [Finset.sum_congr rfl fun j _ ↦ congrArg ((((γ i j) ^ 2 : ℝ) : ℂ) * ·)
      (dysonRightEntry_neg_ofReal_eq_ofReal_re γ hlam j)] at hc
    have heq : -((-(lam : ℂ)) * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j, (((γ i j) ^ 2 : ℝ) : ℂ) *
        ((dysonRightEntry γ (-(lam : ℂ)) j).re : ℂ)))⁻¹ = (((lam * (1 + (n : ℝ)⁻¹ * ∑ j,
          (γ i j) ^ 2 * (dysonRightEntry γ (-(lam : ℂ)) j).re))⁻¹ : ℝ) : ℂ) := by
      rw [neg_mul, inv_neg, neg_neg]; push_cast; rfl
    have hre := congrArg Complex.re (hc.trans heq); rw [Complex.ofReal_re] at hre
    rw [hre, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hlam.ne', mul_one]

private lemma dyson_prod_eq_one_of_tendsto {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {t0 : ℝ} {v0 : Fin n → ℝ} (j : Fin p)
    (ht : Tendsto (fun lam : ℝ ↦ (dysonRightEntry γ (-(lam : ℂ)) j).re) (𝓝[>] 0) (𝓝 t0))
    (hv : ∀ i, Tendsto (fun lam : ℝ ↦ lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re)
      (𝓝[>] 0) (𝓝 (v0 i))) : t0 * ((n : ℝ)⁻¹ * ∑ i, (γ i j) ^ 2 * v0 i) = 1 := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (by
    simpa only [zero_add, id_eq] using ht.mul ((tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id).add ((tendsto_finset_sum_aux Finset.univ fun i _ ↦
        (hv i).const_mul ((γ i j) ^ 2)).const_mul (n : ℝ)⁻¹)))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun lam hl ↦ by
      have hpos : 0 < lam + (n : ℝ)⁻¹ * ∑ i,
          (γ i j) ^ 2 * (lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re) :=
        add_pos_of_pos_of_nonneg hl (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (sq_nonneg _) (mul_pos hl (dysonLeftEntry_neg_ofReal_re_pos γ hl i)).le))
      exact ((neg_axis_real_dyson_eqs γ hl).1 j ▸ inv_mul_cancel₀ hpos.ne').symm))

private lemma spectralGap_step_bounds_and_limits {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) {dStar γMin : ℝ} (hd : 0 < dStar) (hgap : dStar ≤ 1 - (p : ℝ) / (n : ℝ))
    (hγMin : 0 < γMin) (hγ : ∀ i j, γMin ≤ |γ i j|) :
    ∃ (t0 : Fin p → ℝ) (v0 : Fin n → ℝ) (M c₀ : ℝ), 0 < M ∧ 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧
      (∀ j, 0 < t0 j ∧ t0 j ≤ M) ∧
      (∀ j, Tendsto (fun lam : ℝ ↦ (dysonRightEntry γ (-(lam : ℂ)) j).re) (𝓝[>] 0) (𝓝 (t0 j))) ∧
      (∀ i, v0 i = (1 + (n : ℝ)⁻¹ * ∑ k, (γ i k) ^ 2 * t0 k)⁻¹ ∧ c₀ ≤ v0 i ∧ v0 i ≤ 1) ∧
      (∀ j, t0 j * ((n : ℝ)⁻¹ * ∑ i, (γ i j) ^ 2 * v0 i) = 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set M := (γMin ^ 2 * dStar)⁻¹; have hM : 0 < M := by positivity
  let Stot := ∑ i : Fin n, ∑ j : Fin p, (γ i j) ^ 2
  set c₀ := min (1 / 2) ((1 + (n : ℝ)⁻¹ * (Stot * M))⁻¹)
  let tF (j : Fin p) (lam : ℝ) := (dysonRightEntry γ (-(lam : ℂ)) j).re
  let vF (i : Fin n) (lam : ℝ) := lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re
  have hunif (lam : ℝ) (hl : 0 < lam) :
      (∀ j, tF j lam ≤ M) ∧ (∀ i, c₀ ≤ vF i lam ∧ vF i lam ≤ 1) := by
    obtain ⟨ht_eq, hv_eq⟩ := neg_axis_real_dyson_eqs γ hl
    have htr := congrArg Complex.re
      (neg_mul_trace_dysonLeftSol_sub_dysonRightSol γ (neg_ofReal_mem_cut hl))
    simp only [neg_neg, dysonLeftSol_def, dysonRightSol_def, Matrix.trace_diagonal,
      Complex.re_ofReal_mul, Complex.sub_re, Complex.re_sum, Complex.natCast_re] at htr
    have hge : (n : ℝ) - (p : ℝ) ≤ ∑ i, vF i lam := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
        (dysonRightEntry_neg_ofReal_re_pos γ hl j).le
      rw [← Finset.mul_sum]; nlinarith
    have hv_sum : dStar ≤ (n : ℝ)⁻¹ * ∑ i, vF i lam := hgap.trans ((by field_simp [hn0] :
      1 - (p : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) - (p : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left hge (by positivity)))
    have ht_le (j : Fin p) : tF j lam ≤ M := by
      rw [show tF j lam = _ from ht_eq j]
      have h1 : γMin ^ 2 * ∑ i, vF i lam ≤ ∑ i, (γ i j) ^ 2 * vF i lam := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (by simpa [sq_abs] using pow_le_pow_left₀ hγMin.le (hγ i j) 2)
          (mul_pos hl (dysonLeftEntry_neg_ofReal_re_pos γ hl i)).le
      have hlow : γMin ^ 2 * dStar ≤ (n : ℝ)⁻¹ * ∑ i, (γ i j) ^ 2 * vF i lam :=
        (mul_le_mul_of_nonneg_left hv_sum (sq_nonneg γMin)).trans
          (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h1 (by positivity))
      exact inv_anti₀ (mul_pos (sq_pos_of_pos hγMin) hd) (by linarith)
    refine ⟨ht_le, fun i ↦ ?_⟩; rw [show vF i lam = _ from hv_eq i]
    have hsum : ∑ j, (γ i j) ^ 2 * tF j lam ≤ Stot * M :=
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ht_le j) (sq_nonneg _)).trans
        (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) hM.le)
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ j, (γ i j) ^ 2 * tF j lam := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _)
        (dysonRightEntry_neg_ofReal_re_pos γ hl j).le)
    have hub := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (n : ℝ)⁻¹)
    exact ⟨(min_le_right _ _).trans (inv_anti₀ (by linarith) (by linarith)),
      inv_le_one_of_one_le₀ (by linarith)⟩
  let t0 (j : Fin p) := sSup (tF j '' Ioi 0)
  have hbdd (j : Fin p) : BddAbove (tF j '' Ioi 0) :=
    ⟨M, by rintro _ ⟨l, hl, rfl⟩; exact (hunif l hl).1 j⟩
  have ht0_tend (j : Fin p) : Tendsto (tF j) (𝓝[>] 0) (𝓝 (t0 j)) :=
    AntitoneOn.tendsto_nhdsGT (fun a ha b hb hab ↦ by
      dsimp only [tF]; rw [dysonRightEntry_neg_ofReal_re_eq_integral γ hb j,
        dysonRightEntry_neg_ofReal_re_eq_integral γ ha j]
      exact integral_mono_ae
        (integral_inv_add_of_compl_Ici_zero (dysonRightMeasure_compl_Ici_zero γ j) hb).1
        (integral_inv_add_of_compl_Ici_zero (dysonRightMeasure_compl_Ici_zero γ j) ha).1
        ((ae_iff.mpr (dysonRightMeasure_compl_Ici_zero γ j)).mono fun w hw ↦
          inv_anti₀ (by linarith [show 0 ≤ w from hw, show 0 < a from ha]) (by linarith))) (hbdd j)
  have ht0_b (j : Fin p) : 0 < t0 j ∧ t0 j ≤ M :=
    ⟨(dysonRightEntry_neg_ofReal_re_pos γ zero_lt_one j).trans_le
      (le_csSup (hbdd j) ⟨1, zero_lt_one, rfl⟩),
      csSup_le ⟨tF j 1, 1, zero_lt_one, rfl⟩ (by rintro _ ⟨l, hl, rfl⟩; exact (hunif l hl).1 j)⟩
  let v0 (i : Fin n) := (1 + (n : ℝ)⁻¹ * ∑ k, (γ i k) ^ 2 * t0 k)⁻¹
  have hv0_tend (i : Fin n) : Tendsto (vF i) (𝓝[>] 0) (𝓝 (v0 i)) :=
    ((tendsto_const_nhds.add ((tendsto_finset_sum_aux Finset.univ fun k _ ↦
      (ht0_tend k).const_mul ((γ i k) ^ 2)).const_mul (n : ℝ)⁻¹)).inv₀ (add_pos_of_pos_of_nonneg
        one_pos (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (sq_nonneg _) (ht0_b k).1.le))).ne').congr'
      (eventually_nhdsWithin_of_forall fun _ hl ↦ ((neg_axis_real_dyson_eqs γ hl).2 i).symm)
  have hStot : 0 ≤ Stot := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact ⟨t0, v0, M, c₀, hM, lt_min (by norm_num) (inv_pos.mpr (by positivity)), min_le_left _ _,
    ht0_b, ht0_tend, fun i ↦ ⟨rfl, ge_of_tendsto (hv0_tend i) (eventually_nhdsWithin_of_forall
      fun _ hl ↦ ((hunif _ hl).2 i).1), le_of_tendsto (hv0_tend i)
      (eventually_nhdsWithin_of_forall fun _ hl ↦ ((hunif _ hl).2 i).2)⟩,
    fun j ↦ dyson_prod_eq_one_of_tendsto γ j (ht0_tend j) hv0_tend⟩

private lemma isPreconnected_ball_inter_extNonnegReals {R : ℝ} (hR : 0 < R) :
    IsPreconnected (Metric.ball (0 : ℂ) R ∩ TauCeti.extNonnegReals) := by
  let B := Metric.ball (0 : ℂ) R
  have heq : B ∩ TauCeti.extNonnegReals =
      ((B ∩ Complex.reLm ⁻¹' Iio 0) ∪ (B ∩ Complex.imLm ⁻¹' Ioi 0)) ∪
        (B ∩ Complex.imLm ⁻¹' Iio 0) := by
    ext z; simp only [B, mem_inter_iff, mem_union, mem_preimage, Complex.reLm_coe,
      Complex.imLm_coe, mem_Iio, mem_Ioi, TauCeti.mem_extNonnegReals_iff, ne_eq]
    exact ⟨fun ⟨hb, h⟩ ↦ h.elim (fun hr ↦ Or.inl (Or.inl ⟨hb, hr⟩)) fun hi ↦
      (lt_or_gt_of_ne hi).elim (fun hn ↦ Or.inr ⟨hb, hn⟩) (fun hp ↦ Or.inl (Or.inr ⟨hb, hp⟩)),
      fun h ↦ h.elim (fun h1 ↦ h1.elim (fun ⟨hb, hr⟩ ↦ ⟨hb, Or.inl hr⟩)
        fun ⟨hb, hp⟩ ↦ ⟨hb, Or.inr hp.ne'⟩) fun ⟨hb, hn⟩ ↦ ⟨hb, Or.inr hn.ne⟩⟩
  let w (s : ℝ) : ℂ := -((R / 4 : ℝ) : ℂ) + ((s * R / 4 : ℝ) : ℂ) * I
  have hw {s : ℝ} (hs : |s| = 1) : w s ∈ B := by
    rw [Metric.mem_ball, dist_zero_right]; refine (norm_add_le _ _).trans_lt ?_
    simp [Real.norm_of_nonneg hR.le, mul_div_assoc, hs]; linarith
  rw [heq]; exact IsPreconnected.union (w (-1)) (Or.inl ⟨hw (by norm_num), by simp [w]; linarith⟩)
    ⟨hw (by norm_num), by simp [w]; linarith⟩ (IsPreconnected.union (w 1)
      ⟨hw (by norm_num), by simp [w]; linarith⟩ ⟨hw (by norm_num), by simp [w]; linarith⟩
      ((convex_ball 0 R).inter ((convex_Iio 0).linear_preimage Complex.reLm)).isPreconnected
      ((convex_ball 0 R).inter ((convex_Ioi 0).linear_preimage Complex.imLm)).isPreconnected)
    ((convex_ball 0 R).inter ((convex_Iio 0).linear_preimage Complex.imLm)).isPreconnected

private lemma complex_inv_one_add_props {δ : ℝ} (hδ1 : 0 < 1 - δ) {a b : ℂ}
    (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ δ) :
    1 - δ ≤ ‖1 + a‖ ∧ 1 + a ≠ 0 ∧ ‖(1 + a)⁻¹ - (1 + b)⁻¹‖ ≤ ‖a - b‖ / (1 - δ) ^ 2 := by
  have hna : 1 - δ ≤ ‖1 + a‖ := by
    have h := norm_sub_le (1 + a) a; rw [add_sub_cancel_right, norm_one] at h; linarith
  have hnb : 1 - δ ≤ ‖1 + b‖ := by
    have h := norm_sub_le (1 + b) b; rw [add_sub_cancel_right, norm_one] at h; linarith
  have ha_ne : 1 + a ≠ 0 := norm_pos_iff.mp (hδ1.trans_le hna)
  have hb_ne : 1 + b ≠ 0 := norm_pos_iff.mp (hδ1.trans_le hnb)
  refine ⟨hna, ha_ne, ?_⟩
  rw [show (1 + a)⁻¹ - (1 + b)⁻¹ = -(a - b) / ((1 + a) * (1 + b)) by
    field_simp [ha_ne, hb_ne]; ring, norm_div, norm_neg, norm_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ1)
    (by rw [sq]; exact mul_le_mul hna hnb hδ1.le (hδ1.le.trans hna))

private lemma banach_fixed_point_holo {p : ℕ} {τ δ q : ℝ} (hδ : 0 < δ) (hq_nn : 0 ≤ q)
    (hq_lt : q < 1) (Φ : ℂ → (Fin p → ℂ) → (Fin p → ℂ))
    (hmaps : ∀ z ∈ Metric.ball (0 : ℂ) (2 * τ), ∀ u, ‖u‖ ≤ δ → ‖Φ z u‖ ≤ δ)
    (hlip : ∀ z ∈ Metric.ball (0 : ℂ) (2 * τ),
      ∀ u u', ‖u‖ ≤ δ → ‖u'‖ ≤ δ → ‖Φ z u - Φ z u'‖ ≤ q * ‖u - u'‖)
    (hholo : ∀ u : ℂ → Fin p → ℂ, (∀ z ∈ Metric.ball (0 : ℂ) (2 * τ), ‖u z‖ ≤ δ) →
      (∀ j, DifferentiableOn ℂ (fun z ↦ u z j) (Metric.ball (0 : ℂ) (2 * τ))) →
      ∀ j, DifferentiableOn ℂ (fun z ↦ Φ z (u z) j) (Metric.ball (0 : ℂ) (2 * τ)))
    (hconj : ∀ (z : ℂ) (u : ℂ → Fin p → ℂ) (j : Fin p),
      (∀ k, u (conj z) k = conj (u z k)) → Φ (conj z) (u (conj z)) j = conj (Φ z (u z) j)) :
    ∃ uStar : ℂ → Fin p → ℂ, (∀ z ∈ Metric.ball (0 : ℂ) (2 * τ), ‖uStar z‖ ≤ δ ∧
        (∀ u, ‖u‖ ≤ δ → Φ z u = u → u = uStar z)) ∧
      (∀ j, DifferentiableOn ℂ (fun z ↦ uStar z j) (Metric.ball (0 : ℂ) (2 * τ))) ∧
      (∀ (x : ℝ) (j : Fin p), (uStar (x : ℂ) j).im = 0) := by
  let U := Metric.ball (0 : ℂ) (2 * τ)
  let uIter (m : ℕ) (z : ℂ) : Fin p → ℂ := Nat.recOn m 0 (fun _ prev ↦ Φ z prev)
  have hu_norm (m : ℕ) {z : ℂ} (hz : z ∈ U) : ‖uIter m z‖ ≤ δ := by
    induction m with | zero => simp [uIter, hδ.le] | succ m ih => exact hmaps z hz _ ih
  have hu_diff (m : ℕ) {z : ℂ} (hz : z ∈ U) : dist (uIter m z) (uIter (m + 1) z) ≤ δ * q ^ m := by
    induction m with
    | zero => simpa [uIter, dist_eq_norm] using hu_norm 1 hz
    | succ m ih => rw [dist_eq_norm] at ih ⊢; exact (hlip z hz _ _ (hu_norm m hz)
        (hu_norm (m + 1) hz)).trans ((mul_le_mul_of_nonneg_left ih hq_nn).trans_eq (by ring))
  have hcauchy {z : ℂ} (hz : z ∈ U) := cauchySeq_of_le_geometric q δ hq_lt fun m ↦ hu_diff m hz
  classical
  let uStar (z : ℂ) : Fin p → ℂ :=
    if hz : z ∈ U then (cauchySeq_tendsto_of_complete (hcauchy hz)).choose else 0
  have htend {z : ℂ} (hz : z ∈ U) : Tendsto (fun m : ℕ ↦ uIter m z) atTop (𝓝 (uStar z)) := by
    simp only [uStar, hz, ↓reduceDIte]
    exact (cauchySeq_tendsto_of_complete (hcauchy hz)).choose_spec
  have hnorm {z : ℂ} (hz : z ∈ U) : ‖uStar z‖ ≤ δ := (isClosed_le continuous_norm
    continuous_const).mem_of_tendsto (htend hz) (Eventually.of_forall fun m ↦ hu_norm m hz)
  have hfix {z : ℂ} (hz : z ∈ U) : Φ z (uStar z) = uStar z := tendsto_nhds_unique
    (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ hlip z hz _ _ (hu_norm m hz) (hnorm hz))
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (htend hz)).const_mul q))
    ((htend hz).comp (tendsto_add_atTop_nat 1))
  refine ⟨uStar, fun z hz ↦ ⟨hnorm hz, fun u hu hfu ↦ sub_eq_zero.mp <| norm_eq_zero.mp <|
    le_antisymm (by
      have := hlip z hz u (uStar z) hu (hnorm hz); rw [hfu, hfix hz] at this
      nlinarith [norm_nonneg (u - uStar z)]) (norm_nonneg _)⟩, fun j ↦ ?_, fun x j ↦ ?_⟩
  · have hu_holo (m : ℕ) (k : Fin p) : DifferentiableOn ℂ (fun z ↦ uIter m z k) U := by
      induction m generalizing k with
      | zero => exact differentiableOn_const 0
      | succ m ih => exact hholo _ (fun _ hz ↦ hu_norm m hz) ih k
    have hlim : Tendsto (fun m : ℕ ↦ δ * q ^ m / (1 - q)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul δ).div_const _
    refine (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (tendsto_order.mp hlim).2 ε hε |>.mono
      fun m hm z hz ↦ ?_).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun m ↦ hu_holo m j) Metric.isOpen_ball
    rw [dist_comm, dist_eq_norm]; exact (norm_le_pi_norm (uIter m z - uStar z) j).trans_lt
      ((dist_eq_norm (uIter m z) (uStar z) ▸ dist_le_of_le_geometric_of_tendsto q δ hq_lt
        (fun k ↦ hu_diff k hz) (htend hz) m).trans_lt hm)
  · by_cases hx : (x : ℂ) ∈ U
    · have hu_conj (m : ℕ) (z : ℂ) (k : Fin p) : uIter m (conj z) k = conj (uIter m z k) := by
        induction m generalizing k with | zero => simp [uIter] | succ m ih => exact hconj z _ k ih
      refine (isClosed_eq Complex.continuous_im continuous_const).mem_of_tendsto
        ((tendsto_pi_nhds.mp (htend hx)) j) (Eventually.of_forall fun m ↦ ?_)
      have hc := congrArg Complex.im (hu_conj m (x : ℂ) j)
      rw [Complex.conj_ofReal, Complex.conj_im] at hc; exact eq_zero_of_neg_eq hc.symm
    · simp only [uStar, hx, ↓reduceDIte]; rfl

private lemma spectralGap_step_analytic_extension {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (t0 : Fin p → ℝ) (v0 : Fin n → ℝ) {M c₀ : ℝ} (hM : 0 < M) (hc₀ : 0 < c₀)
    (hc₀_le : c₀ ≤ 1 / 2) (ht0 : ∀ j, 0 < t0 j ∧ t0 j ≤ M) (ht0_tend : ∀ j,
      Tendsto (fun lam : ℝ ↦ (dysonRightEntry γ (-(lam : ℂ)) j).re) (𝓝[>] 0) (𝓝 (t0 j)))
    (hv0 : ∀ i, v0 i = (1 + (n : ℝ)⁻¹ * ∑ k, (γ i k) ^ 2 * t0 k)⁻¹ ∧ c₀ ≤ v0 i ∧ v0 i ≤ 1)
    (hprod : ∀ j, t0 j * ((n : ℝ)⁻¹ * ∑ i, (γ i j) ^ 2 * v0 i) = 1) :
    ∃ (τ : ℝ) (uStar : ℂ → Fin p → ℂ), 0 < τ ∧
      (∀ j, DifferentiableOn ℂ (fun z ↦ uStar z j) (Metric.ball (0 : ℂ) (2 * τ))) ∧
      (∀ (x : ℝ) (j : Fin p), (uStar (x : ℂ) j).im = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (2 * τ) ∩ TauCeti.extNonnegReals, ∀ j,
        dysonRightEntry γ z j = (t0 j : ℂ) * (1 + uStar z j)) := by
  set δ := c₀ / 16; have hδ_pos : 0 < δ := by positivity
  have hδ1 : 0 < 1 - δ := by dsimp [δ]; linarith
  set q := 1 - c₀ / 2; have hq_nn : 0 ≤ q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; linarith
  set τ := min (1 / 4) (c₀ * δ / (8 * M)); have hτ : 0 < τ := by positivity
  have h2Mτ : 2 * M * τ ≤ c₀ * δ / 4 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans_eq (by field_simp [hM.ne']; ring)
  have halg1 : 1 - c₀ ≤ (1 - 3 * c₀ / 4) * (1 - δ) ^ 2 := by
    have : 0 ≤ c₀ ^ 2 * (1 / 2 - c₀) := mul_nonneg (sq_nonneg c₀) (sub_nonneg.mpr hc₀_le)
    dsimp [δ]; nlinarith [sq_nonneg c₀]
  have halg2 : 1 - 3 * c₀ / 4 ≤ q * (1 - δ) ^ 2 := by dsimp [δ, q]; nlinarith [sq_nonneg c₀]
  let D (i : Fin n) (u : Fin p → ℂ) :=
    1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k, (((γ i k) ^ 2 : ℝ) : ℂ) * ((t0 k : ℂ) * (1 + u k))
  let E (i : Fin n) (u : Fin p → ℂ) :=
    (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k, ((v0 i * (γ i k) ^ 2 * t0 k : ℝ) : ℂ) * u k
  let W (j : Fin p) (z : ℂ) (u : Fin p → ℂ) := (t0 j : ℂ) *
    (-z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, (((γ i j) ^ 2 : ℝ) : ℂ) * (D i u)⁻¹)
  let Φ (z : ℂ) (u : Fin p → ℂ) (j : Fin p) := (W j z u)⁻¹ - 1
  have hv0_S (i : Fin n) : v0 i * ((n : ℝ)⁻¹ * ∑ k, (γ i k) ^ 2 * t0 k) = 1 - v0 i := by
    have hS : 0 ≤ (n : ℝ)⁻¹ * ∑ k, (γ i k) ^ 2 * t0 k := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (ht0 k).1.le)
    have hinv := (hv0 i).1 ▸ inv_mul_cancel₀ (by linarith :
      1 + (n : ℝ)⁻¹ * ∑ k, (γ i k) ^ 2 * t0 k ≠ 0)
    linarith
  have hD_eq (i : Fin n) (u : Fin p → ℂ) : (v0 i : ℂ) * D i u = 1 + E i u := by
    have h1 : (v0 i : ℂ) * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ k, (((γ i k) ^ 2 : ℝ) : ℂ) * (t0 k : ℂ)) = 1 := by
      exact_mod_cast (by linarith [hv0_S i] :
        v0 i * (1 + (n : ℝ)⁻¹ * ∑ k, (γ i k) ^ 2 * t0 k) = 1)
    rw [show (v0 i : ℂ) * D i u = (v0 i : ℂ) * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ k, (((γ i k) ^ 2 : ℝ) : ℂ) * (t0 k : ℂ)) + E i u by
      dsimp only [D, E]; simp only [mul_add, mul_one, Finset.mul_sum, Finset.sum_add_distrib]
      rw [add_assoc]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring, h1]
  have hE_diff (i : Fin n) (u u' : Fin p → ℂ) : ‖E i u - E i u'‖ ≤ (1 - c₀) * ‖u - u'‖ := by
    have hv0_pos : 0 < v0 i := hc₀.trans_le (hv0 i).2.1
    rw [show E i u - E i u' = (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ k, ((v0 i * (γ i k) ^ 2 * t0 k : ℝ) : ℂ) * (u k - u' k) by
      dsimp only [E]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_ofReal_mul_le (fun k ↦ mul_nonneg
      (mul_nonneg hv0_pos.le (sq_nonneg _)) (ht0 k).1.le) fun k ↦ norm_le_pi_norm (u - u') k)
      (by positivity)).trans ?_
    rw [show (n : ℝ)⁻¹ * ((∑ k, v0 i * (γ i k) ^ 2 * t0 k) * ‖u - u'‖) =
      (v0 i * ((n : ℝ)⁻¹ * ∑ k, (γ i k) ^ 2 * t0 k)) * ‖u - u'‖ by
      simp_rw [mul_assoc, ← Finset.mul_sum]; ring, hv0_S i]
    exact mul_le_mul_of_nonneg_right (by linarith [(hv0 i).2.1]) (norm_nonneg _)
  have hE_norm (i : Fin n) {u : Fin p → ℂ} (hu : ‖u‖ ≤ δ) : ‖E i u‖ ≤ δ := by
    have h1 := hE_diff i u 0
    simp only [E, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h1
    exact h1.trans (by nlinarith [norm_nonneg u])
  have hD_inv (i : Fin n) {u : Fin p → ℂ} (hu : ‖u‖ ≤ δ) :
      D i u ≠ 0 ∧ (D i u)⁻¹ = (v0 i : ℂ) * (1 + E i u)⁻¹ := by
    have h1Eu_ne := (complex_inv_one_add_props hδ1 (hE_norm i hu) (hE_norm i hu)).2.1
    have hDu_ne : D i u ≠ 0 := fun h0 ↦ h1Eu_ne (by rw [← hD_eq i u, h0, mul_zero])
    refine ⟨hDu_ne, mul_left_cancel₀ hDu_ne ?_⟩; rw [mul_inv_cancel₀ hDu_ne]
    calc (1 : ℂ) = (1 + E i u) * (1 + E i u)⁻¹ := (mul_inv_cancel₀ h1Eu_ne).symm
      _ = D i u * ((v0 i : ℂ) * (1 + E i u)⁻¹) := by rw [← hD_eq i u]; ring
  have hD_inv_diff (i : Fin n) {u u' : Fin p → ℂ} (hu : ‖u‖ ≤ δ) (hu' : ‖u'‖ ≤ δ) :
      ‖(D i u)⁻¹ - (D i u')⁻¹‖ ≤ v0 i * (1 - 3 * c₀ / 4) * ‖u - u'‖ := by
    have hv0_pos : 0 < v0 i := hc₀.trans_le (hv0 i).2.1
    rw [(hD_inv i hu).2, (hD_inv i hu').2, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hv0_pos.le]
    have hle : (1 - c₀) * ‖u - u'‖ ≤ (1 - 3 * c₀ / 4) * ‖u - u'‖ * (1 - δ) ^ 2 := by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right halg1 (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left ((complex_inv_one_add_props hδ1 (hE_norm i hu)
      (hE_norm i hu')).2.2.trans ((div_le_iff₀ (sq_pos_of_pos hδ1)).mpr
        ((hE_diff i u u').trans hle))) hv0_pos.le).trans_eq (by ring)
  have hW_diff (j : Fin p) (z : ℂ) {u u' : Fin p → ℂ} (hu : ‖u‖ ≤ δ) (hu' : ‖u'‖ ≤ δ) :
      ‖W j z u - W j z u'‖ ≤ (1 - 3 * c₀ / 4) * ‖u - u'‖ := by
    rw [show W j z u - W j z u' = (t0 j : ℂ) * ((((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ i, (((γ i j) ^ 2 : ℝ) : ℂ) * ((D i u)⁻¹ - (D i u')⁻¹)) by
      dsimp only [W]; rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht0 j).1.le,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖∑ i, (((γ i j) ^ 2 : ℝ) : ℂ) * ((D i u)⁻¹ - (D i u')⁻¹)‖ ≤
        (∑ i, (γ i j) ^ 2 * v0 i) * ((1 - 3 * c₀ / 4) * ‖u - u'‖) := by
      have hvw : ∀ i, (((γ i j) ^ 2 : ℝ) : ℂ) * ((D i u)⁻¹ - (D i u')⁻¹) =
          (((γ i j) ^ 2 * v0 i : ℝ) : ℂ) * (((v0 i : ℝ)⁻¹ : ℂ) * ((D i u)⁻¹ - (D i u')⁻¹)) := by
        intro i; have hne : (v0 i : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (hc₀.trans_le (hv0 i).2.1).ne'
        push_cast; field_simp [hne]
      simp_rw [hvw]
      refine norm_sum_ofReal_mul_le (fun i ↦ mul_nonneg (sq_nonneg _) (hc₀.trans_le (hv0 i).2.1).le)
        fun i ↦ ?_
      have hv0_pos : 0 < v0 i := hc₀.trans_le (hv0 i).2.1
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv0_pos.le]
      exact (inv_mul_le_iff₀ hv0_pos).mpr ((hD_inv_diff i hu hu').trans_eq (by ring))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity))
      (ht0 j).1.le).trans_eq ?_
    rw [show t0 j * ((n : ℝ)⁻¹ * ((∑ i, (γ i j) ^ 2 * v0 i) * ((1 - 3 * c₀ / 4) * ‖u - u'‖))) =
      (t0 j * ((n : ℝ)⁻¹ * ∑ i, (γ i j) ^ 2 * v0 i)) * (1 - 3 * c₀ / 4) * ‖u - u'‖ by ring,
      hprod j, one_mul]
  have hW_sub_one (j : Fin p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (2 * τ)) {u : Fin p → ℂ}
      (hu : ‖u‖ ≤ δ) : ‖W j z u - 1‖ ≤ (1 - δ) * δ ∧ W j z u ≠ 0 ∧ 1 - δ ≤ ‖W j z u‖ := by
    have hD0 (i : Fin n) : (D i 0)⁻¹ = (v0 i : ℂ) := by
      rw [(hD_inv i (by simp [hδ_pos.le])).2]; simp [E]
    have hW0 : W j z 0 - 1 = -(t0 j : ℂ) * z := by
      have hpC : (t0 j : ℂ) * ((((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ i, (((γ i j) ^ 2 : ℝ) : ℂ) * (v0 i : ℂ)) = 1 := by exact_mod_cast hprod j
      dsimp only [W]; simp_rw [hD0]; linear_combination hpC
    have hd1 := (hW_diff j z hu (by simp [hδ_pos.le] : ‖(0 : Fin p → ℂ)‖ ≤ δ)).trans
      (by simpa [sub_zero] using mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1 - 3 * c₀ / 4))
    have hd2 : ‖W j z 0 - 1‖ ≤ c₀ * δ / 4 := by
      rw [hW0, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (ht0 j).1.le]
      exact ((mul_le_mul (ht0 j).2 (by simpa using hz : ‖z‖ < 2 * τ).le
        (norm_nonneg _) hM.le).trans_eq (by ring)).trans h2Mτ
    have hbound : ‖W j z u - 1‖ ≤ (1 - δ) * δ :=
      (by simpa using norm_add_le (W j z u - W j z 0) (W j z 0 - 1) :
        ‖W j z u - 1‖ ≤ ‖W j z u - W j z 0‖ + ‖W j z 0 - 1‖).trans
        (by dsimp [δ] at hd1 hd2 ⊢; nlinarith)
    obtain ⟨hnw, hne, _⟩ := complex_inv_one_add_props hδ1
      (hbound.trans (by nlinarith)) (hbound.trans (by nlinarith))
    rw [show (1 + (W j z u - 1) : ℂ) = W j z u by ring] at hnw hne; exact ⟨hbound, hne, hnw⟩
  obtain ⟨uStar, hstar_prop, huStar_holo, huStar_real⟩ := banach_fixed_point_holo hδ_pos
    hq_nn hq_lt Φ (fun z hz u hu ↦ (pi_norm_le_iff_of_nonneg hδ_pos.le).mpr fun j ↦ by
      obtain ⟨hb, hne, hlb⟩ := hW_sub_one j hz hu
      rw [show Φ z u j = -(W j z u - 1) / W j z u by dsimp [Φ]; field_simp [hne]; ring,
        norm_div, norm_neg]
      exact (div_le_iff₀ (hδ1.trans_le hlb)).mpr
        ((hb.trans (mul_le_mul_of_nonneg_right hlb hδ_pos.le)).trans_eq (mul_comm _ _)))
    (fun z hz u u' hu hu' ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg hq_nn (norm_nonneg _))).mpr
      fun j ↦ by
        obtain ⟨_, hne1, hlb1⟩ := hW_sub_one j hz hu; obtain ⟨_, hne2, hlb2⟩ := hW_sub_one j hz hu'
        rw [Pi.sub_apply, show Φ z u j - Φ z u' j =
          -(W j z u - W j z u') / (W j z u * W j z u') by dsimp [Φ]; field_simp [hne1, hne2]; ring,
          norm_div, norm_neg, norm_mul]
        exact (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ1)
          (by rw [sq]; exact mul_le_mul hlb1 hlb2 hδ1.le (hδ1.le.trans hlb1))).trans
          ((div_le_iff₀ (sq_pos_of_pos hδ1)).mpr ((hW_diff j z hu hu').trans
            ((mul_le_mul_of_nonneg_right halg2 (norm_nonneg _)).trans_eq (by ring)))))
    (fun u hu_b hu_h j ↦ (((differentiableOn_const _).mul (differentiableOn_id.neg.add
      ((differentiableOn_const _).mul (DifferentiableOn.fun_sum fun i _ ↦
        (differentiableOn_const _).mul (((differentiableOn_const 1).add
          ((differentiableOn_const _).mul (DifferentiableOn.fun_sum fun k _ ↦
            (differentiableOn_const _).mul ((differentiableOn_const _).mul
              ((differentiableOn_const 1).add (hu_h k)))))).inv
          fun z hz ↦ (hD_inv i (hu_b z hz)).1))))).inv
      fun z hz ↦ (hW_sub_one j hz (hu_b z hz)).2.1).sub (differentiableOn_const 1))
    (fun z u j ih ↦ by
      have hD_c (i : Fin n) : D i (u (conj z)) = conj (D i (u z)) := by
        dsimp only [D]; simp_rw [ih]; simp [map_add, map_mul, map_one, map_sum]
      have hW_c : W j (conj z) (u (conj z)) = conj (W j z (u z)) := by
        dsimp only [W]; simp_rw [hD_c]; simp [map_add, map_neg, map_mul, map_inv₀, map_sum]
      change Φ (conj z) (u (conj z)) j = conj (Φ z (u z) j)
      dsimp only [Φ]; rw [hW_c, map_sub, map_inv₀, map_one])
  let uTrue (lam : ℝ) (j : Fin p) : ℂ :=
    (((dysonRightEntry γ (-(lam : ℂ)) j).re / t0 j - 1 : ℝ) : ℂ)
  have huTrue_tend : Tendsto uTrue (𝓝[>] 0) (𝓝 0) := tendsto_pi_nhds.mpr fun j ↦
    ((Complex.continuous_ofReal.tendsto 0).comp (by
      simpa [div_self (ht0 j).1.ne'] using
        ((ht0_tend j).div_const (t0 j)).sub_const 1)).congr fun _ ↦ rfl
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (huTrue_tend (Metric.ball_mem_nhds 0 hδ_pos))
  set η : ℝ := min τ (r₀ / 2); have hη : 0 < η := lt_min hτ (half_pos hr₀_pos)
  have hmatch : ∀ lam ∈ Ioo 0 η, ∀ j,
      dysonRightEntry γ (-(lam : ℂ)) j = (t0 j : ℂ) * (1 + uStar (-(lam : ℂ)) j) := by
    intro lam hl j
    have huTrue_δ : ‖uTrue lam‖ ≤ δ := (by simpa using hr₀_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hl.1]
      linarith [hl.2, min_le_right τ (r₀ / 2)], hl.1⟩ : ‖uTrue lam‖ < δ).le
    have hz_ball : (-(lam : ℂ)) ∈ Metric.ball (0 : ℂ) (2 * τ) := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hl.1.le]; linarith [hl.2, min_le_left τ (r₀ / 2)]
    have hR_eq (k : Fin p) : (t0 k : ℂ) * (1 + uTrue lam k) = dysonRightEntry γ (-(lam : ℂ)) k := by
      conv_rhs => rw [dysonRightEntry_neg_ofReal_eq_ofReal_re γ hl.1 k]
      dsimp only [uTrue]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr (ht0 k).1.ne']; ring
    have hΦ_true : Φ (-(lam : ℂ)) (uTrue lam) = uTrue lam := by
      ext k; dsimp only [Φ]
      have hW_rew : W k (-(lam : ℂ)) (uTrue lam) =
          (t0 k : ℂ) * (dysonRightEntry γ (-(lam : ℂ)) k)⁻¹ := by
        rw [dysonRightEntry_inv_eq γ (neg_ofReal_mem_cut hl.1) k]
        dsimp only [W, D]; simp_rw [hR_eq]
      have h1u_ne := (complex_inv_one_add_props hδ1 ((norm_le_pi_norm (uTrue lam) k).trans huTrue_δ)
        ((norm_le_pi_norm (uTrue lam) k).trans huTrue_δ)).2.1
      rw [hW_rew, ← hR_eq k]; field_simp [Complex.ofReal_ne_zero.mpr (ht0 k).1.ne', h1u_ne]; ring
    rw [← (hstar_prop _ hz_ball).2 (uTrue lam) huTrue_δ hΦ_true, hR_eq j]
  let z₀ : ℂ := -((η / 2 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) (2 * τ) ∩ TauCeti.extNonnegReals := ⟨by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hη).le]; linarith [min_le_left τ (r₀ / 2)],
    neg_ofReal_mem_cut (half_pos hη)⟩
  have hfreq (j : Fin p) :
      ∃ᶠ z in 𝓝[≠] z₀, dysonRightEntry γ z j = (t0 j : ℂ) * (1 + uStar z j) := by
    have ht : Tendsto (fun lam : ℝ ↦ (-(lam : ℂ))) (𝓝[<] (η / 2)) (𝓝[≠] z₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨((Complex.continuous_ofReal.tendsto _).neg).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun lam (hl : lam < η / 2) ↦ by
          dsimp [z₀]; rw [mem_compl_iff, mem_singleton_iff, neg_inj, Complex.ofReal_inj]
          exact hl.ne⟩
    have : (𝓝[<] (η / 2)).NeBot := nhdsWithin_Iio_neBot le_rfl
    exact ht.frequently (Eventually.frequently (Filter.eventually_of_mem
      (Ioo_mem_nhdsLT (half_pos hη)) fun lam hl ↦
        hmatch lam ⟨hl.1, hl.2.trans (half_lt_self hη)⟩ j))
  exact ⟨τ, uStar, hτ, huStar_holo, huStar_real, fun z hz j ↦
    ((analyticOnNhd_dysonRightEntry γ j).mono
      inter_subset_right).eqOn_of_preconnected_of_frequently_eq
      (DifferentiableOn.analyticOnNhd (((differentiableOn_const _).mul
        ((differentiableOn_const 1).add (huStar_holo j))).mono inter_subset_left)
        (Metric.isOpen_ball.inter TauCeti.isOpen_extNonnegReals))
      (isPreconnected_ball_inter_extNonnegReals (by positivity)) hz₀_mem (hfreq j) hz⟩

private lemma measure_Iic_eq_zero_of_holomorphic_extension {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) {τ t0 : ℝ} (hτ : 0 < τ) (ht0 : 0 < t0) {u : ℂ → ℂ}
    (hu_holo : DifferentiableOn ℂ u (Metric.ball (0 : ℂ) (2 * τ)))
    (hu_real : ∀ x : ℝ, (u (x : ℂ)).im = 0)
    (hext : ∀ z ∈ Metric.ball (0 : ℂ) (2 * τ) ∩ TauCeti.extNonnegReals,
      dysonRightEntry γ z j = (t0 : ℂ) * (1 + u z)) : dysonRightMeasure γ j (Iic τ) = 0 := by
  let μ := dysonRightMeasure γ j; let K := Metric.closedBall (0 : ℂ) (3 * τ / 2)
  have hK_sub : K ⊆ Metric.ball (0 : ℂ) (2 * τ) := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : ℂ) (3 * τ / 2)).exists_bound_of_continuousOn
    ((hu_holo.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn.mono hK_sub)
  set L := max L₀ 0
  have hbound_N (N : ℕ) (hN : 3 ≤ N) :
      μ (Icc 0 τ) ≤ ENNReal.ofReal (2 * t0 * L * τ ^ 2 / (N : ℝ)) := by
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set y := τ / (N : ℝ); have hy : 0 < y := div_pos hτ hN_pos
    have hy_le : y ≤ τ / 3 := div_le_div_of_nonneg_left hτ.le (by norm_num) (by exact_mod_cast hN)
    have hcell (k : Fin N) :
        μ.real (Icc ((k : ℝ) * y) (((k : ℝ) + 1) * y)) ≤ 2 * t0 * L * y ^ 2 := by
      set xk := (k : ℝ) * y; have hxk_nn : 0 ≤ xk := mul_nonneg (Nat.cast_nonneg k) hy.le
      have hxk_le : xk ≤ τ := (mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le)
        hy.le).trans_eq (mul_div_cancel₀ τ hN_pos.ne')
      let zk := (xk : ℂ) + (y : ℂ) * I
      have hxk_K : (xk : ℂ) ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hxk_nn]
        linarith
      have hzk_K : zk ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right]; refine (norm_add_le _ _).trans ?_
        simp [Real.norm_of_nonneg hxk_nn, Real.norm_of_nonneg hy.le]; linarith
      have hzk_U : zk ∈ Metric.ball (0 : ℂ) (2 * τ) ∩ TauCeti.extNonnegReals :=
        ⟨hK_sub hzk_K, TauCeti.mem_extNonnegReals_of_im_ne_zero (by simp [zk, hy.ne'])⟩
      let gk (w : ℝ) := y / ((w - xk) ^ 2 + y ^ 2)
      have hgk_int : Integrable gk μ := (integrable_const y⁻¹).mono' (by fun_prop)
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (by dsimp [gk]; positivity)]; dsimp only [gk]; rw [← one_div]
          exact (div_le_div_iff₀ (by positivity) hy).mpr (by nlinarith [sq_nonneg (w - xk)]))
      have him_eq : (dysonRightEntry γ zk j).im = ∫ w : ℝ, gk w ∂μ := by
        have hintC : Integrable (fun w : ℝ ↦ ((w : ℂ) - zk)⁻¹) μ := (integrable_const y⁻¹).mono'
          (by fun_prop) (Eventually.of_forall fun w ↦ (norm_inv _).trans_le (inv_anti₀ hy
            ((by simp [zk, abs_of_pos hy] : y = |((w : ℂ) - zk).im|).trans_le
              (Complex.abs_im_le_norm _))))
        rw [dysonRightEntry_eq_integral γ hzk_U.2 j]
        refine (Complex.imCLM.integral_comp_comm hintC).symm.trans
          (integral_congr_ae (Eventually.of_forall fun w ↦ ?_))
        change (((w : ℂ) - zk)⁻¹).im = gk w
        rw [show (w : ℂ) - zk = ((w - xk : ℝ) : ℂ) - (y : ℂ) * I by dsimp [zk]; push_cast; ring,
          Complex.inv_im, Complex.normSq_apply]; simp [gk]; ring
      have him_ub : (dysonRightEntry γ zk j).im ≤ t0 * L * y := by
        have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := u) (C := L)
          (fun _ hx ↦ hu_holo.differentiableAt (Metric.isOpen_ball.mem_nhds (hK_sub hx)))
          (fun x hx ↦ (hL₀ x hx).trans (le_max_left L₀ 0))
          (convex_closedBall (0 : ℂ) (3 * τ / 2)) hxk_K hzk_K
        rw [hext zk hzk_U, Complex.im_ofReal_mul, Complex.add_im, Complex.one_im, zero_add,
          show (u zk).im = (u zk - u (xk : ℂ)).im by rw [Complex.sub_im, hu_real xk, sub_zero]]
        have hnd : ‖zk - (xk : ℂ)‖ = y := by
          dsimp [zk]; rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hy.le]
        exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm _))
          ht0.le).trans ((mul_le_mul_of_nonneg_left hlip ht0.le).trans_eq (by rw [hnd]; ring))
      have hset_lb : (2 * y)⁻¹ * μ.real (Icc xk (((k : ℝ) + 1) * y)) ≤
          ∫ w in Icc xk (((k : ℝ) + 1) * y), gk w ∂μ := setIntegral_ge_of_const_le_real
        measurableSet_Icc (measure_ne_top μ _) (fun w hw ↦ by
          have : w - xk ≤ y := by dsimp [xk]; linarith [hw.2]
          dsimp [gk]; rw [← one_div]
          exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [hw.1]))
        hgk_int.integrableOn
      have hmul := mul_le_mul_of_nonneg_left (hset_lb.trans ((setIntegral_le_integral hgk_int
        (Eventually.of_forall fun _ ↦ by dsimp [gk]; positivity)).trans (him_eq ▸ him_ub)))
        (by positivity : 0 ≤ 2 * y)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
        show 2 * y * (t0 * L * y) = 2 * t0 * L * y ^ 2 by ring] at hmul
    have hcov : Icc 0 τ ⊆ ⋃ k : Fin N, Icc ((k : ℝ) * y) (((k : ℝ) + 1) * y) := fun w hw ↦ by
      rw [mem_iUnion]; rcases eq_or_lt_of_le hw.2 with hw_eq | hw_lt
      · refine ⟨⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩, ?_, ?_⟩
        · rw [hw_eq]; exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1)
            hy.le).trans_eq (mul_div_cancel₀ τ hN_pos.ne')
        · rw [hw_eq, show (((N - 1 : ℕ) : ℝ)) + 1 = (N : ℝ) by
            exact_mod_cast Nat.sub_add_cancel (by omega)]
          exact (mul_div_cancel₀ τ hN_pos.ne').ge
      · set m := ⌊w / y⌋₊; have hm_le : (m : ℝ) ≤ w / y := Nat.floor_le (div_nonneg hw.1 hy.le)
        have hm_lt_N : m < N := by
          have : w / y < (N : ℝ) := (div_lt_div_of_pos_right hw_lt hy).trans_eq
            (by dsimp [y]; field_simp [hτ.ne', hN_pos.ne'])
          exact_mod_cast hm_le.trans_lt this
        exact ⟨⟨m, hm_lt_N⟩, by simpa using (le_div_iff₀ hy).mp hm_le,
          by simpa using (div_le_iff₀ hy).mp (Nat.lt_floor_add_one (w / y)).le⟩
    refine ((measure_mono hcov).trans (measure_iUnion_fintype_le μ _)).trans ?_
    rw [Finset.sum_congr rfl fun k _ ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]]
    refine (Finset.sum_le_sum fun k _ ↦ ENNReal.ofReal_le_ofReal (hcell k)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]; congr 1
    dsimp [y]; field_simp [hN_pos.ne']
  have hIcc0 : μ (Icc 0 τ) = 0 := le_antisymm (ge_of_tendsto (by
    rw [← ENNReal.ofReal_zero]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := 2 * t0 * L * τ ^ 2)).div_atTop tendsto_natCast_atTop_atTop))
    ((eventually_ge_atTop 3).mono hbound_N)) zero_le
  exact measure_mono_null (fun w hw ↦ (lt_or_ge w 0).elim (fun h ↦ Or.inl (not_le.mpr h))
    (fun h ↦ Or.inr ⟨h, hw⟩)) (measure_union_null (dysonRightMeasure_compl_Ici_zero γ j) hIcc0)

/-- Spectral gap at `0` for `p < n`: `dysonRightMeasure γ j (Iic τ) = 0` for all `j`. -/
theorem exists_spectralGap_dysonRightMeasure_of_lt {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) {dStar γMin : ℝ} (hd : 0 < dStar)
    (hgap : dStar ≤ 1 - (p : ℝ) / (n : ℝ)) (hγMin : 0 < γMin) (hγ : ∀ i j, γMin ≤ |γ i j|) :
    ∃ τ > 0, ∀ j : Fin p, dysonRightMeasure γ j (Iic τ) = 0 := by
  obtain ⟨t0, v0, M, c₀, hM, hc₀, hc₀_le, ht0, ht0_tend, hv0, hprod⟩ :=
    spectralGap_step_bounds_and_limits γ hn hd hgap hγMin hγ
  obtain ⟨τ, uStar, hτ, hu_holo, hu_real, hext⟩ :=
    spectralGap_step_analytic_extension γ t0 v0 hM hc₀ hc₀_le ht0 ht0_tend hv0 hprod
  exact ⟨τ, hτ, fun j ↦ measure_Iic_eq_zero_of_holomorphic_extension γ j hτ (ht0 j).1
    (hu_holo j) (fun x ↦ hu_real x j) (fun z hz ↦ hext z hz j)⟩

/-- Spectral gap at `0` for `p > n`: `dysonLeftMeasure γ i (Iic τ) = 0` for all `i`. -/
theorem exists_spectralGap_dysonLeftMeasure_of_gt {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) {dStar γMin : ℝ} (hd : 0 < dStar)
    (hgap : dStar ≤ (p : ℝ) / (n : ℝ) - 1) (hγMin : 0 < γMin) (hγ : ∀ i j, γMin ≤ |γ i j|) :
    ∃ τ > 0, ∀ i : Fin n, dysonLeftMeasure γ i (Iic τ) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio : 1 < (p : ℝ) / (n : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith [(lt_div_iff₀ hn_pos).mp hratio]
  have hgap' : dStar / ((p : ℝ) / (n : ℝ)) ≤ 1 - (n : ℝ) / (p : ℝ) := by
    rw [show 1 - (n : ℝ) / (p : ℝ) = ((p : ℝ) / (n : ℝ) - 1) / ((p : ℝ) / (n : ℝ)) by
      field_simp [hn_pos.ne', hp_pos.ne']]
    exact div_le_div_of_nonneg_right hgap (zero_lt_one.trans hratio).le
  have hγ' (j : Fin p) (i : Fin n) : γMin ≤ |dysonTransposeScale γ j i| := by
    rw [dysonTransposeScale_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrt : 1 ≤ Real.sqrt ((p : ℝ) / (n : ℝ)) := by simpa using Real.sqrt_le_sqrt hratio.le
    simpa using mul_le_mul hsqrt (hγ i j) hγMin.le (zero_le_one.trans hsqrt)
  obtain ⟨τ, hτ, hmeas⟩ := exists_spectralGap_dysonRightMeasure_of_lt (dysonTransposeScale γ)
    (Nat.cast_pos.mp hp_pos) (div_pos hd (zero_lt_one.trans hratio)) hgap' hγMin hγ'
  exact ⟨τ, hτ, fun i ↦ by simpa using hmeas i⟩

end SpectralGap

/-! ### Section 3: Zero-regularization boundary limits (`λ → 0⁺`) -/
section ZeroLimits

/-- Zero-regularization limit `T_p^{(j)}(0⁻) = ∫ w⁻¹ dμ_j(w)` of `dysonRightEntry γ (-λ) j`. -/
def dysonRightZero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ :=
  ∫ w : ℝ, w⁻¹ ∂(dysonRightMeasure γ j)

/-- Definitional expansion of `ProbabilityTheory.dysonRightZero`. -/
theorem dysonRightZero_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    dysonRightZero γ j = ∫ w : ℝ, w⁻¹ ∂(dysonRightMeasure γ j) := by rfl

/-- Zero-regularization derivative limit `(T_p^{(j)})'(0⁻) = ∫ (w ^ 2)⁻¹ dμ_j(w)`. -/
def dysonRightDerivZero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ :=
  ∫ w : ℝ, (w ^ 2)⁻¹ ∂(dysonRightMeasure γ j)

/-- Definitional expansion of `ProbabilityTheory.dysonRightDerivZero`. -/
theorem dysonRightDerivZero_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    dysonRightDerivZero γ j = ∫ w : ℝ, (w ^ 2)⁻¹ ∂(dysonRightMeasure γ j) := by rfl

/-- Diagonal matrix `T_p(0⁻) = diag(dysonRightZero γ)` of feature-space boundary limits. -/
def dysonRightSolZero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (dysonRightZero γ)

/-- Definitional expansion of `ProbabilityTheory.dysonRightSolZero`. -/
theorem dysonRightSolZero_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    dysonRightSolZero γ = Matrix.diagonal (dysonRightZero γ) := by rfl

@[simp, grind =] theorem dysonRightSolZero_apply_same {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : dysonRightSolZero γ j j = dysonRightZero γ j := by simp [dysonRightSolZero_def]

@[simp, grind =] theorem dysonRightSolZero_apply_ne {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {j k : Fin p} (hjk : j ≠ k) : dysonRightSolZero γ j k = 0 := by
  simp [dysonRightSolZero_def, hjk]

/-- Diagonal matrix `T_p'(0⁻) = diag(dysonRightDerivZero γ)` of feature-space derivative limits. -/
def dysonRightSolDerivZero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (dysonRightDerivZero γ)

/-- Definitional expansion of `ProbabilityTheory.dysonRightSolDerivZero`. -/
theorem dysonRightSolDerivZero_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    dysonRightSolDerivZero γ = Matrix.diagonal (dysonRightDerivZero γ) := by rfl

@[simp, grind =] theorem dysonRightSolDerivZero_apply_same {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : dysonRightSolDerivZero γ j j = dysonRightDerivZero γ j := by
  simp [dysonRightSolDerivZero_def]

@[simp, grind =] theorem dysonRightSolDerivZero_apply_ne {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {j k : Fin p} (hjk : j ≠ k) : dysonRightSolDerivZero γ j k = 0 := by
  simp [dysonRightSolDerivZero_def, hjk]

/-- Zero-regularization limit `T̃_n^{(i)}(0⁻) = ∫ w⁻¹ dμ̃_i(w)` of `dysonLeftEntry γ (-λ) i`. -/
def dysonLeftZero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) : ℝ :=
  ∫ w : ℝ, w⁻¹ ∂(dysonLeftMeasure γ i)

/-- Definitional expansion of `ProbabilityTheory.dysonLeftZero`. -/
theorem dysonLeftZero_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    dysonLeftZero γ i = ∫ w : ℝ, w⁻¹ ∂(dysonLeftMeasure γ i) := by rfl

/-- Zero-regularization derivative limit `(T̃_n^{(i)})'(0⁻) = ∫ (w ^ 2)⁻¹ dμ̃_i(w)`. -/
def dysonLeftDerivZero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) : ℝ :=
  ∫ w : ℝ, (w ^ 2)⁻¹ ∂(dysonLeftMeasure γ i)

/-- Definitional expansion of `ProbabilityTheory.dysonLeftDerivZero`. -/
theorem dysonLeftDerivZero_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    dysonLeftDerivZero γ i = ∫ w : ℝ, (w ^ 2)⁻¹ ∂(dysonLeftMeasure γ i) := by rfl

/-- Diagonal matrix `T̃_n(0⁻) = diag(dysonLeftZero γ)` of sample-space boundary limits. -/
def dysonLeftSolZero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (dysonLeftZero γ)

/-- Definitional expansion of `ProbabilityTheory.dysonLeftSolZero`. -/
theorem dysonLeftSolZero_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    dysonLeftSolZero γ = Matrix.diagonal (dysonLeftZero γ) := by rfl

@[simp, grind =] theorem dysonLeftSolZero_apply_same {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) : dysonLeftSolZero γ i i = dysonLeftZero γ i := by simp [dysonLeftSolZero_def]

@[simp, grind =] theorem dysonLeftSolZero_apply_ne {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {i k : Fin n} (hik : i ≠ k) : dysonLeftSolZero γ i k = 0 := by simp [dysonLeftSolZero_def, hik]

/-- Diagonal matrix `T̃_n'(0⁻) = diag(dysonLeftDerivZero γ)` of sample-space derivative limits. -/
def dysonLeftSolDerivZero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (dysonLeftDerivZero γ)

/-- Definitional expansion of `ProbabilityTheory.dysonLeftSolDerivZero`. -/
theorem dysonLeftSolDerivZero_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    dysonLeftSolDerivZero γ = Matrix.diagonal (dysonLeftDerivZero γ) := by rfl

@[simp, grind =] theorem dysonLeftSolDerivZero_apply_same {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) : dysonLeftSolDerivZero γ i i = dysonLeftDerivZero γ i := by
  simp [dysonLeftSolDerivZero_def]

@[simp, grind =] theorem dysonLeftSolDerivZero_apply_ne {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {i k : Fin n} (hik : i ≠ k) : dysonLeftSolDerivZero γ i k = 0 := by
  simp [dysonLeftSolDerivZero_def, hik]

private lemma prob_zero_limits_of_Iic_null {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ : 0 < τ) (hgap : μ (Iic τ) = 0) (m : ℕ) :
    (∫ w : ℝ, (w ^ m)⁻¹ ∂μ = ∫ w in Ici τ, (w ^ m)⁻¹ ∂μ) ∧ (0 < ∫ w : ℝ, (w ^ m)⁻¹ ∂μ) ∧
      Tendsto (fun lam : ℝ ↦ ∫ w : ℝ, ((w + lam) ^ m)⁻¹ ∂μ) (𝓝[>] 0)
        (𝓝 (∫ w : ℝ, (w ^ m)⁻¹ ∂μ)) := by
  have hae : ∀ᵐ w ∂μ, τ ≤ w := ae_iff.mpr (measure_mono_null (fun _ h ↦ (not_le.mp h).le) hgap)
  let b : ℝ → ℝ := fun w ↦ (max w τ ^ m)⁻¹
  have hb_pos (w : ℝ) : 0 < b w := inv_pos.mpr (pow_pos (lt_max_of_lt_right hτ) m)
  have hb_int : Integrable b μ := (integrable_const (τ ^ m)⁻¹).mono'
    (((continuous_id.max continuous_const).pow m).inv₀
      (fun _ ↦ pow_ne_zero m (lt_max_of_lt_right hτ).ne')).measurable.aestronglyMeasurable
    (Eventually.of_forall fun w ↦ (Real.norm_of_nonneg (hb_pos w).le).trans_le
      (inv_anti₀ (pow_pos hτ m) (pow_le_pow_left₀ hτ.le (le_max_right w τ) m)))
  have hb_ae : b =ᵐ[μ] fun w ↦ (w ^ m)⁻¹ := hae.mono fun w hw ↦ by dsimp [b]; rw [max_eq_left hw]
  have hpos : 0 < ∫ w : ℝ, (w ^ m)⁻¹ ∂μ := by
    rw [← integral_congr_ae hb_ae,
      integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun w ↦ (hb_pos w).le) hb_int,
      show Function.support b = univ from eq_univ_of_forall fun w ↦ (hb_pos w).ne', measure_univ]
    exact zero_lt_one
  refine ⟨by rw [Measure.restrict_eq_self_of_ae_mem hae], hpos,
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (τ ^ m)⁻¹)
      (eventually_nhdsWithin_of_forall fun _ _ ↦
        ((continuous_id.add continuous_const).measurable.pow_const m).inv.aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun lam (_ : 0 < lam) ↦ hae.mono fun w hw ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos (by linarith) m).le)]
        exact inv_anti₀ (pow_pos hτ m) (pow_le_pow_left₀ hτ.le (by linarith) m))
      (integrable_const _) (hae.mono fun w hw ↦ by
        have hne : (w + 0) ^ m ≠ 0 := by rw [add_zero]; exact (pow_pos (hτ.trans_le hw) m).ne'
        simpa only [add_zero, id_eq] using
          (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_add w).pow m).inv₀ hne)⟩

/-- Under `μ_j(Iic τ) = 0`, `dysonRightZero γ j` equals its integral over `Ici τ`. -/
theorem dysonRightZero_eq_setIntegral_Ici {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ}
    (hτ : 0 < τ) {j : Fin p} (hgap : dysonRightMeasure γ j (Iic τ) = 0) :
    dysonRightZero γ j = ∫ w in Ici τ, w⁻¹ ∂(dysonRightMeasure γ j) := by
  simpa only [dysonRightZero_def, pow_one] using (prob_zero_limits_of_Iic_null hτ hgap 1).1

/-- Under `μ_j(Iic τ) = 0`, `dysonRightDerivZero γ j` equals its integral over `Ici τ`. -/
theorem dysonRightDerivZero_eq_setIntegral_Ici {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ}
    (hτ : 0 < τ) {j : Fin p} (hgap : dysonRightMeasure γ j (Iic τ) = 0) :
    dysonRightDerivZero γ j = ∫ w in Ici τ, (w ^ 2)⁻¹ ∂(dysonRightMeasure γ j) :=
  (prob_zero_limits_of_Iic_null hτ hgap 2).1

/-- Under `μ_j(Iic τ) = 0` (`τ > 0`), `0 < dysonRightZero γ j`. -/
theorem dysonRightZero_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ} (hτ : 0 < τ)
    {j : Fin p} (hgap : dysonRightMeasure γ j (Iic τ) = 0) : 0 < dysonRightZero γ j := by
  simpa only [dysonRightZero_def, pow_one] using (prob_zero_limits_of_Iic_null hτ hgap 1).2.1

/-- Under `μ_j(Iic τ) = 0` (`τ > 0`), `0 < dysonRightDerivZero γ j`. -/
theorem dysonRightDerivZero_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ} (hτ : 0 < τ)
    {j : Fin p} (hgap : dysonRightMeasure γ j (Iic τ) = 0) : 0 < dysonRightDerivZero γ j :=
  (prob_zero_limits_of_Iic_null hτ hgap 2).2.1

/-- Real `λ → 0⁺` convergence `(dysonRightEntry γ (-λ) j).re → dysonRightZero γ j`. -/
theorem tendsto_dysonRightEntry_neg_re_nhdsGT_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {τ : ℝ} (hτ : 0 < τ) {j : Fin p} (hgap : dysonRightMeasure γ j (Iic τ) = 0) :
    Tendsto (fun lam : ℝ ↦ (dysonRightEntry γ (-(lam : ℂ)) j).re)
      (𝓝[>] 0) (𝓝 (dysonRightZero γ j)) := by
  have ht := (prob_zero_limits_of_Iic_null hτ hgap 1).2.2
  simp only [pow_one, ← dysonRightZero_def] at ht
  exact ht.congr' (eventually_nhdsWithin_of_forall fun _ hl ↦
    (dysonRightEntry_neg_ofReal_re_eq_integral γ hl j).symm)

/-- Complex `λ → 0⁺` convergence `dysonRightEntry γ (-λ) j → dysonRightZero γ j`. -/
theorem tendsto_dysonRightEntry_neg_nhdsGT_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {τ : ℝ} (hτ : 0 < τ) {j : Fin p} (hgap : dysonRightMeasure γ j (Iic τ) = 0) :
    Tendsto (fun lam : ℝ ↦ dysonRightEntry γ (-(lam : ℂ)) j)
      (𝓝[>] 0) (𝓝 (dysonRightZero γ j : ℂ)) :=
  ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_dysonRightEntry_neg_re_nhdsGT_zero γ hτ hgap)).congr' (eventually_nhdsWithin_of_forall
      fun _ hl ↦ (dysonRightEntry_neg_ofReal_eq_ofReal_re γ hl j).symm)

/-- Real `λ → 0⁺` limit `(deriv (dysonRightEntry γ · j) (-λ)).re → dysonRightDerivZero γ j`. -/
theorem tendsto_deriv_dysonRightEntry_neg_re_nhdsGT_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {τ : ℝ} (hτ : 0 < τ) {j : Fin p} (hgap : dysonRightMeasure γ j (Iic τ) = 0) :
    Tendsto (fun lam : ℝ ↦ (deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ))).re)
      (𝓝[>] 0) (𝓝 (dysonRightDerivZero γ j)) :=
  (prob_zero_limits_of_Iic_null hτ hgap 2).2.2.congr' (eventually_nhdsWithin_of_forall fun _ hl ↦
    (deriv_dysonRightEntry_neg_ofReal_re_eq_integral γ hl j).symm)

/-- Complex `λ → 0⁺` convergence `deriv (dysonRightEntry γ · j) (-λ) → dysonRightDerivZero γ j`. -/
theorem tendsto_deriv_dysonRightEntry_neg_nhdsGT_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {τ : ℝ} (hτ : 0 < τ) {j : Fin p} (hgap : dysonRightMeasure γ j (Iic τ) = 0) :
    Tendsto (fun lam : ℝ ↦ deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ)))
      (𝓝[>] 0) (𝓝 (dysonRightDerivZero γ j : ℂ)) :=
  ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_deriv_dysonRightEntry_neg_re_nhdsGT_zero γ hτ hgap)).congr'
    (eventually_nhdsWithin_of_forall fun _ hl ↦
      Complex.ext (by simp) (by simp [deriv_dysonRightEntry_neg_ofReal_im γ hl j]))

/-- Under `μ̃_i(Iic τ) = 0`, `dysonLeftZero γ i` equals its integral over `Ici τ`. -/
theorem dysonLeftZero_eq_setIntegral_Ici {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ}
    (hτ : 0 < τ) {i : Fin n} (hgap : dysonLeftMeasure γ i (Iic τ) = 0) :
    dysonLeftZero γ i = ∫ w in Ici τ, w⁻¹ ∂(dysonLeftMeasure γ i) := by
  simpa [dysonLeftZero_def, dysonRightZero_def] using
    dysonRightZero_eq_setIntegral_Ici (dysonTransposeScale γ) hτ (by simpa using hgap)

/-- Under `μ̃_i(Iic τ) = 0`, `dysonLeftDerivZero γ i` equals its integral over `Ici τ`. -/
theorem dysonLeftDerivZero_eq_setIntegral_Ici {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ}
    (hτ : 0 < τ) {i : Fin n} (hgap : dysonLeftMeasure γ i (Iic τ) = 0) :
    dysonLeftDerivZero γ i = ∫ w in Ici τ, (w ^ 2)⁻¹ ∂(dysonLeftMeasure γ i) := by
  simpa [dysonLeftDerivZero_def, dysonRightDerivZero_def] using
    dysonRightDerivZero_eq_setIntegral_Ici (dysonTransposeScale γ) hτ (by simpa using hgap)

/-- Under `μ̃_i(Iic τ) = 0` (`τ > 0`), `0 < dysonLeftZero γ i`. -/
theorem dysonLeftZero_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ} (hτ : 0 < τ)
    {i : Fin n} (hgap : dysonLeftMeasure γ i (Iic τ) = 0) : 0 < dysonLeftZero γ i := by
  simpa [dysonLeftZero_def, dysonRightZero_def] using
    dysonRightZero_pos (dysonTransposeScale γ) hτ (by simpa using hgap)

/-- Under `μ̃_i(Iic τ) = 0` (`τ > 0`), `0 < dysonLeftDerivZero γ i`. -/
theorem dysonLeftDerivZero_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ} (hτ : 0 < τ)
    {i : Fin n} (hgap : dysonLeftMeasure γ i (Iic τ) = 0) : 0 < dysonLeftDerivZero γ i := by
  simpa [dysonLeftDerivZero_def, dysonRightDerivZero_def] using
    dysonRightDerivZero_pos (dysonTransposeScale γ) hτ (by simpa using hgap)

/-- Real `λ → 0⁺` convergence `(dysonLeftEntry γ (-λ) i).re → dysonLeftZero γ i`. -/
theorem tendsto_dysonLeftEntry_neg_re_nhdsGT_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {τ : ℝ} (hτ : 0 < τ) {i : Fin n} (hgap : dysonLeftMeasure γ i (Iic τ) = 0) :
    Tendsto (fun lam : ℝ ↦ (dysonLeftEntry γ (-(lam : ℂ)) i).re)
      (𝓝[>] 0) (𝓝 (dysonLeftZero γ i)) := by
  simpa [dysonLeftZero_def, dysonRightZero_def] using
    tendsto_dysonRightEntry_neg_re_nhdsGT_zero (dysonTransposeScale γ) hτ (by simpa using hgap)

/-- Complex `λ → 0⁺` convergence `dysonLeftEntry γ (-λ) i → dysonLeftZero γ i`. -/
theorem tendsto_dysonLeftEntry_neg_nhdsGT_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {τ : ℝ} (hτ : 0 < τ) {i : Fin n} (hgap : dysonLeftMeasure γ i (Iic τ) = 0) :
    Tendsto (fun lam : ℝ ↦ dysonLeftEntry γ (-(lam : ℂ)) i)
      (𝓝[>] 0) (𝓝 (dysonLeftZero γ i : ℂ)) := by
  simpa [dysonLeftZero_def, dysonRightZero_def] using
    tendsto_dysonRightEntry_neg_nhdsGT_zero (dysonTransposeScale γ) hτ (by simpa using hgap)

/-- Real `λ → 0⁺` convergence `(deriv (dysonLeftEntry γ · i) (-λ)).re → dysonLeftDerivZero γ i`. -/
theorem tendsto_deriv_dysonLeftEntry_neg_re_nhdsGT_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {τ : ℝ} (hτ : 0 < τ) {i : Fin n} (hgap : dysonLeftMeasure γ i (Iic τ) = 0) :
    Tendsto (fun lam : ℝ ↦ (deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ))).re)
      (𝓝[>] 0) (𝓝 (dysonLeftDerivZero γ i)) := by
  simpa [dysonLeftDerivZero_def, dysonRightDerivZero_def] using
    tendsto_deriv_dysonRightEntry_neg_re_nhdsGT_zero
      (dysonTransposeScale γ) hτ (by simpa using hgap)

/-- Complex `λ → 0⁺` convergence `deriv (dysonLeftEntry γ · i) (-λ) → dysonLeftDerivZero γ i`. -/
theorem tendsto_deriv_dysonLeftEntry_neg_nhdsGT_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {τ : ℝ} (hτ : 0 < τ) {i : Fin n} (hgap : dysonLeftMeasure γ i (Iic τ) = 0) :
    Tendsto (fun lam : ℝ ↦ deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ)))
      (𝓝[>] 0) (𝓝 (dysonLeftDerivZero γ i : ℂ)) := by
  simpa [dysonLeftDerivZero_def, dysonRightDerivZero_def] using
    tendsto_deriv_dysonRightEntry_neg_nhdsGT_zero (dysonTransposeScale γ) hτ (by simpa using hgap)
end ZeroLimits

/-! ### Section 4: Effective regularization `dysonKappa` and algebraic Dyson--Kappa identities -/
section EffectiveRegularization

/-- Effective regularization entry `κ_j(λ) = (∑_i γ_{ij}^2) / (∑_i γ_{ij}^2 T̃_n^{(i)}(-λ))`. -/
def dysonKappaEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p) : ℝ :=
  (∑ i : Fin n, (γ i j) ^ 2) / (∑ i : Fin n, (γ i j) ^ 2 * (dysonLeftEntry γ (-(lam : ℂ)) i).re)

/-- Definitional expansion of `ProbabilityTheory.dysonKappaEntry`. -/
theorem dysonKappaEntry_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p) :
    dysonKappaEntry γ lam j = (∑ i : Fin n, (γ i j) ^ 2) /
      (∑ i : Fin n, (γ i j) ^ 2 * (dysonLeftEntry γ (-(lam : ℂ)) i).re) := by rfl

/-- Diagonal effective regularization matrix `κ(λ) = diag(dysonKappaEntry γ λ)`. -/
def dysonKappa {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (dysonKappaEntry γ lam)

/-- Definitional expansion of `ProbabilityTheory.dysonKappa`. -/
theorem dysonKappa_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    dysonKappa γ lam = Matrix.diagonal (dysonKappaEntry γ lam) := by rfl

@[simp, grind =] theorem dysonKappa_apply_same {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (lam : ℝ) (j : Fin p) : dysonKappa γ lam j j = dysonKappaEntry γ lam j := by
  simp [dysonKappa_def]

@[simp, grind =] theorem dysonKappa_apply_ne {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    {j k : Fin p} (hjk : j ≠ k) : dysonKappa γ lam j k = 0 := by simp [dysonKappa_def, hjk]

/-- Zero-regularization `κ_j(0⁺) = (∑_i γ_{ij}^2) / (∑_i γ_{ij}^2 T̃_n^{(i)}(0⁻))`. -/
def dysonKappaZeroEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ :=
  (∑ i : Fin n, (γ i j) ^ 2) / (∑ i : Fin n, (γ i j) ^ 2 * dysonLeftZero γ i)

/-- Definitional expansion of `ProbabilityTheory.dysonKappaZeroEntry`. -/
theorem dysonKappaZeroEntry_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    dysonKappaZeroEntry γ j =
      (∑ i : Fin n, (γ i j) ^ 2) / (∑ i : Fin n, (γ i j) ^ 2 * dysonLeftZero γ i) := by rfl

/-- Zero-regularization `κ_j'(0⁺) = (∑_i γ_{ij}^2 ∑_i γ_{ij}^2 T̃'(0⁻)) / (∑_i γ_{ij}^2 T̃)^2`. -/
def dysonKappaDerivZeroEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ :=
  ((∑ i : Fin n, (γ i j) ^ 2) * ∑ i : Fin n, (γ i j) ^ 2 * dysonLeftDerivZero γ i) /
    (∑ i : Fin n, (γ i j) ^ 2 * dysonLeftZero γ i) ^ 2

/-- Definitional expansion of `ProbabilityTheory.dysonKappaDerivZeroEntry`. -/
theorem dysonKappaDerivZeroEntry_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    dysonKappaDerivZeroEntry γ j =
      ((∑ i : Fin n, (γ i j) ^ 2) * ∑ i : Fin n, (γ i j) ^ 2 * dysonLeftDerivZero γ i) /
        (∑ i : Fin n, (γ i j) ^ 2 * dysonLeftZero γ i) ^ 2 := by rfl

/-- Diagonal boundary effective regularization matrix `κ(0⁺) = diag(dysonKappaZeroEntry γ)`. -/
def dysonKappaZero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (dysonKappaZeroEntry γ)

/-- Definitional expansion of `ProbabilityTheory.dysonKappaZero`. -/
theorem dysonKappaZero_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    dysonKappaZero γ = Matrix.diagonal (dysonKappaZeroEntry γ) := by rfl

@[simp, grind =] theorem dysonKappaZero_apply_same {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : dysonKappaZero γ j j = dysonKappaZeroEntry γ j := by simp [dysonKappaZero_def]

@[simp, grind =] theorem dysonKappaZero_apply_ne {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {j k : Fin p} (hjk : j ≠ k) : dysonKappaZero γ j k = 0 := by simp [dysonKappaZero_def, hjk]

/-- Diagonal boundary derivative matrix `κ'(0⁺) = diag(dysonKappaDerivZeroEntry γ)`. -/
def dysonKappaDerivZero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (dysonKappaDerivZeroEntry γ)

/-- Definitional expansion of `ProbabilityTheory.dysonKappaDerivZero`. -/
theorem dysonKappaDerivZero_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    dysonKappaDerivZero γ = Matrix.diagonal (dysonKappaDerivZeroEntry γ) := by rfl

@[simp, grind =] theorem dysonKappaDerivZero_apply_same {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : dysonKappaDerivZero γ j j = dysonKappaDerivZeroEntry γ j := by
  simp [dysonKappaDerivZero_def]

@[simp, grind =] theorem dysonKappaDerivZero_apply_ne {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {j k : Fin p} (hjk : j ≠ k) : dysonKappaDerivZero γ j k = 0 := by
  simp [dysonKappaDerivZero_def, hjk]

private lemma sum_sq_mul_pos_of_exists_ne_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {j : Fin p} (hcol : ∃ i : Fin n, γ i j ≠ 0) {f : Fin n → ℝ} (hf : ∀ i : Fin n, 0 < f i) :
    0 < ∑ i : Fin n, (γ i j) ^ 2 * f i :=
  let ⟨i₀, hi₀⟩ := hcol
  (mul_pos (sq_pos_of_ne_zero hi₀) (hf i₀)).trans_le (Finset.single_le_sum
    (f := fun i : Fin n ↦ (γ i j) ^ 2 * f i) (fun i _ ↦ mul_nonneg (sq_nonneg _) (hf i).le)
    (Finset.mem_univ i₀))

private lemma col_sq_sum_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {j : Fin p}
    (hcol : ∃ i : Fin n, γ i j ≠ 0) : 0 < ∑ i : Fin n, (γ i j) ^ 2 := by
  simpa using sum_sq_mul_pos_of_exists_ne_zero γ hcol (fun _ ↦ one_pos)

/-- Strict positivity `0 < dysonKappaEntry γ lam j` for `0 < lam` and nonzero column `j`. -/
theorem dysonKappaEntry_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam)
    {j : Fin p} (hcol : ∃ i : Fin n, γ i j ≠ 0) : 0 < dysonKappaEntry γ lam j :=
  div_pos (col_sq_sum_pos γ hcol)
    (sum_sq_mul_pos_of_exists_ne_zero γ hcol fun i ↦ dysonLeftEntry_neg_ofReal_re_pos γ hlam i)

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ ↦ (f y).re) f'.re x := hasDerivAt_iff_tendsto_slope_zero.mpr <|
  ((Complex.continuous_re.tendsto f').comp (hasDerivAt_iff_tendsto_slope_zero.mp hf)).congr
    fun _ ↦ by simp [Complex.real_smul]

private lemma hasDerivAt_dysonRightEntry_neg_re {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    HasDerivAt (fun x : ℝ ↦ (dysonRightEntry γ (-(x : ℂ)) j).re)
      (-(deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ))).re) lam := by
  simpa using hasDerivAt_re_comp ((((hasDerivAt_dysonRightEntry γ (neg_ofReal_mem_cut hlam)
    j).differentiableAt.hasDerivAt).comp (lam : ℂ) (hasDerivAt_neg (lam : ℂ))).comp_ofReal)

private lemma hasDerivAt_dysonLeftEntry_neg_re {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    HasDerivAt (fun x : ℝ ↦ (dysonLeftEntry γ (-(x : ℂ)) i).re)
      (-(deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ))).re) lam := by
  simpa using hasDerivAt_re_comp ((((hasDerivAt_dysonLeftEntry γ (neg_ofReal_mem_cut hlam)
    i).differentiableAt.hasDerivAt).comp (lam : ℂ) (hasDerivAt_neg (lam : ℂ))).comp_ofReal)

/-- Real derivative of `lam ↦ dysonKappaEntry γ lam j` for `0 < lam` and nonzero column `j`. -/
theorem hasDerivAt_dysonKappaEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) {j : Fin p} (hcol : ∃ i : Fin n, γ i j ≠ 0) :
    HasDerivAt (fun x ↦ dysonKappaEntry γ x j)
      (((∑ i : Fin n, (γ i j) ^ 2) *
          ∑ i : Fin n, (γ i j) ^ 2 * (deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ))).re) /
        (∑ i : Fin n, (γ i j) ^ 2 * (dysonLeftEntry γ (-(lam : ℂ)) i).re) ^ 2) lam := by
  have hD_pos := sum_sq_mul_pos_of_exists_ne_zero γ hcol fun i ↦
    dysonLeftEntry_neg_ofReal_re_pos γ hlam i
  have hD : HasDerivAt (fun x : ℝ ↦ ∑ i : Fin n, (γ i j) ^ 2 * (dysonLeftEntry γ (-(x : ℂ)) i).re)
      (∑ i : Fin n, (γ i j) ^ 2 * (-(deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ))).re))
      lam := HasDerivAt.fun_sum fun i _ ↦
    (hasDerivAt_dysonLeftEntry_neg_re γ hlam i).const_mul ((γ i j) ^ 2)
  exact (((hD.inv hD_pos.ne').const_mul (∑ i : Fin n, (γ i j) ^ 2)).congr_deriv
    (by simp only [mul_neg, Finset.sum_neg_distrib]; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.inv_apply]; rw [dysonKappaEntry_def, div_eq_mul_inv])

/-- Explicit formula for `deriv (fun x ↦ dysonKappaEntry γ x j) lam` for `0 < lam`. -/
theorem deriv_dysonKappaEntry_eq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) {j : Fin p} (hcol : ∃ i : Fin n, γ i j ≠ 0) :
    deriv (fun x ↦ dysonKappaEntry γ x j) lam =
      ((∑ i : Fin n, (γ i j) ^ 2) *
          ∑ i : Fin n, (γ i j) ^ 2 * (deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ))).re) /
        (∑ i : Fin n, (γ i j) ^ 2 * (dysonLeftEntry γ (-(lam : ℂ)) i).re) ^ 2 :=
  (hasDerivAt_dysonKappaEntry γ hlam hcol).deriv

/-- Algebraic Dyson--Kappa representation of `(dysonRightEntry γ (-lam) j).re` for `0 < lam`. -/
theorem dysonRightEntry_neg_re_eq_div_dysonKappaEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) {j : Fin p} (hcol : ∃ i : Fin n, γ i j ≠ 0) :
    (dysonRightEntry γ (-(lam : ℂ)) j).re = dysonKappaEntry γ lam j /
      (lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 + dysonKappaEntry γ lam j)) := by
  have ⟨i₀, _⟩ := hcol; have hS_pos := col_sq_sum_pos γ hcol
  have hD_pos := sum_sq_mul_pos_of_exists_ne_zero γ hcol fun i ↦
    dysonLeftEntry_neg_ofReal_re_pos γ hlam i
  have hsum_pos : 0 < (n : ℝ)⁻¹ * ∑ i, (γ i j) ^ 2 + dysonKappaEntry γ lam j := add_pos
    (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr i₀.pos)) hS_pos) (dysonKappaEntry_pos γ hlam hcol)
  have hpull : ∑ i, (γ i j) ^ 2 * (lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re) =
      lam * ∑ i, (γ i j) ^ 2 * (dysonLeftEntry γ (-(lam : ℂ)) i).re := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [(neg_axis_real_dyson_eqs γ hlam).1 j, hpull, dysonKappaEntry_def] at *
  field_simp [hlam.ne', Nat.cast_ne_zero.mpr i₀.pos.ne', hS_pos.ne', hD_pos.ne', hsum_pos.ne']; ring

/-- Effective-degrees-of-freedom identity for `1 - lam * (dysonRightEntry γ (-lam) j).re`. -/
theorem one_sub_mul_dysonRightEntry_neg_re_eq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) {j : Fin p} (hcol : ∃ i : Fin n, γ i j ≠ 0) :
    1 - lam * (dysonRightEntry γ (-(lam : ℂ)) j).re = ((n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2) /
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 + dysonKappaEntry γ lam j) := by
  have ⟨i₀, _⟩ := hcol
  have hsum_pos : 0 < (n : ℝ)⁻¹ * ∑ i, (γ i j) ^ 2 + dysonKappaEntry γ lam j := add_pos
    (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr i₀.pos)) (col_sq_sum_pos γ hcol))
    (dysonKappaEntry_pos γ hlam hcol)
  rw [dysonRightEntry_neg_re_eq_div_dysonKappaEntry γ hlam hcol]
  generalize (n : ℝ)⁻¹ * ∑ i, (γ i j) ^ 2 = s at hsum_pos ⊢
  field_simp [hlam.ne', hsum_pos.ne']; ring

/-- Dyson--Kappa identity for `lam ^ 2 * (deriv (dysonRightEntry γ · j) (-lam)).re`. -/
theorem sq_mul_deriv_dysonRightEntry_neg_re_eq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) {j : Fin p} (hcol : ∃ i : Fin n, γ i j ≠ 0) :
    lam ^ 2 * (deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ))).re =
      dysonKappaEntry γ lam j /
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 + dysonKappaEntry γ lam j) -
        lam * deriv (fun x ↦ dysonKappaEntry γ x j) lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2) /
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 + dysonKappaEntry γ lam j) ^ 2 := by
  have ⟨i₀, _⟩ := hcol; set s : ℝ := (n : ℝ)⁻¹ * ∑ i, (γ i j) ^ 2
  set κ₀ : ℝ := dysonKappaEntry γ lam j; set κ' : ℝ := deriv (fun x ↦ dysonKappaEntry γ x j) lam
  have hsκ_pos : 0 < s + κ₀ := add_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr i₀.pos))
    (col_sq_sum_pos γ hcol)) (dysonKappaEntry_pos γ hlam hcol)
  have hκ_hd : HasDerivAt (fun x ↦ dysonKappaEntry γ x j) κ' lam :=
    (hasDerivAt_dysonKappaEntry γ hlam hcol).differentiableAt.hasDerivAt
  have hden_hd : HasDerivAt (fun x ↦ x * (s + dysonKappaEntry γ x j))
      (1 * (s + κ₀) + lam * (0 + κ')) lam :=
    (hasDerivAt_id lam).mul ((hasDerivAt_const (𝕜 := ℝ) lam s).add hκ_hd)
  have hquot_hd : HasDerivAt (fun x : ℝ ↦ (dysonRightEntry γ (-(x : ℂ)) j).re)
      (κ' * (lam * (s + κ₀))⁻¹ +
        κ₀ * (-(1 * (s + κ₀) + lam * (0 + κ')) / (lam * (s + κ₀)) ^ 2)) lam :=
    (hκ_hd.mul (hden_hd.inv (mul_pos hlam hsκ_pos).ne')).congr_of_eventuallyEq
      ((eventually_gt_nhds hlam).mono fun x hx ↦ by
        dsimp only [Pi.mul_apply, Pi.inv_apply]
        rw [dysonRightEntry_neg_re_eq_div_dysonKappaEntry γ hx hcol, div_eq_mul_inv])
  have heq := (hasDerivAt_dysonRightEntry_neg_re γ hlam j).unique hquot_hd
  rw [(by linarith : (deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ))).re =
    -(κ' * (lam * (s + κ₀))⁻¹ + κ₀ * (-(1 * (s + κ₀) + lam * (0 + κ')) / (lam * (s + κ₀)) ^ 2)))]
  field_simp [hlam.ne', hsκ_pos.ne']; ring

/-- Positivity `0 < dysonKappaZeroEntry γ j` under sample-space gap and nonzero column `j`. -/
theorem dysonKappaZeroEntry_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hgap : ∀ i : Fin n, dysonLeftMeasure γ i (Iic τ) = 0)
    {j : Fin p} (hcol : ∃ i : Fin n, γ i j ≠ 0) : 0 < dysonKappaZeroEntry γ j :=
  div_pos (col_sq_sum_pos γ hcol)
    (sum_sq_mul_pos_of_exists_ne_zero γ hcol fun i ↦ dysonLeftZero_pos γ hτ (hgap i))

/-- Positivity `0 < dysonKappaDerivZeroEntry γ j` under gap and nonzero column `j`. -/
theorem dysonKappaDerivZeroEntry_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hgap : ∀ i : Fin n, dysonLeftMeasure γ i (Iic τ) = 0)
    {j : Fin p} (hcol : ∃ i : Fin n, γ i j ≠ 0) : 0 < dysonKappaDerivZeroEntry γ j :=
  div_pos (mul_pos (col_sq_sum_pos γ hcol) (sum_sq_mul_pos_of_exists_ne_zero γ hcol fun i ↦
    dysonLeftDerivZero_pos γ hτ (hgap i))) (sq_pos_of_pos (sum_sq_mul_pos_of_exists_ne_zero γ hcol
      fun i ↦ dysonLeftZero_pos γ hτ (hgap i)))

/-- Convergence `dysonKappaEntry γ lam j → dysonKappaZeroEntry γ j` as `lam → 0⁺`. -/
theorem tendsto_dysonKappaEntry_nhdsGT_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hgap : ∀ i : Fin n, dysonLeftMeasure γ i (Iic τ) = 0)
    {j : Fin p} (hcol : ∃ i : Fin n, γ i j ≠ 0) :
    Tendsto (fun lam : ℝ ↦ dysonKappaEntry γ lam j) (𝓝[>] 0) (𝓝 (dysonKappaZeroEntry γ j)) :=
  tendsto_const_nhds.div (tendsto_finset_sum_aux Finset.univ fun i _ ↦
    (tendsto_dysonLeftEntry_neg_re_nhdsGT_zero γ hτ (hgap i)).const_mul ((γ i j) ^ 2))
    (sum_sq_mul_pos_of_exists_ne_zero γ hcol fun i ↦ dysonLeftZero_pos γ hτ (hgap i)).ne'

/-- Convergence `deriv (fun x ↦ dysonKappaEntry γ x j) lam → dysonKappaDerivZeroEntry γ j`. -/
theorem tendsto_deriv_dysonKappaEntry_nhdsGT_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hgap : ∀ i : Fin n, dysonLeftMeasure γ i (Iic τ) = 0)
    {j : Fin p} (hcol : ∃ i : Fin n, γ i j ≠ 0) :
    Tendsto (fun lam : ℝ ↦ deriv (fun x ↦ dysonKappaEntry γ x j) lam)
      (𝓝[>] 0) (𝓝 (dysonKappaDerivZeroEntry γ j)) :=
  (((tendsto_finset_sum_aux Finset.univ fun i _ ↦
    (tendsto_deriv_dysonLeftEntry_neg_re_nhdsGT_zero γ hτ (hgap i)).const_mul
      ((γ i j) ^ 2)).const_mul (∑ i, (γ i j) ^ 2)).div
    ((tendsto_finset_sum_aux Finset.univ fun i _ ↦
      (tendsto_dysonLeftEntry_neg_re_nhdsGT_zero γ hτ (hgap i)).const_mul ((γ i j) ^ 2)).pow 2)
    (sq_pos_of_pos (sum_sq_mul_pos_of_exists_ne_zero γ hcol
      fun i ↦ dysonLeftZero_pos γ hτ (hgap i))).ne').congr'
    (eventually_nhdsWithin_of_forall fun _ hlam ↦ (deriv_dysonKappaEntry_eq γ hlam hcol).symm)
end EffectiveRegularization

/-! ### Section 5: Quasi-doubly-stochastic closed forms and benchmark witnesses -/
section QuasiDoublyStochastic

private lemma col_sq_sum_eq_of_hcol {n p : ℕ} {γ : Matrix (Fin n) (Fin p) ℝ} (hn : 0 < n)
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1) (j : Fin p) :
    ∑ i : Fin n, (γ i j) ^ 2 = (n : ℝ) := by
  have := congrArg ((n : ℝ) * ·) (hcol j)
  rwa [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul, mul_one] at this

private lemma ones_row_col_sums {n p : ℕ} (hn : 0 < n) :
    (∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p,
        ((Matrix.of fun (_ : Fin n) (_ : Fin p) ↦ (1 : ℝ)) i j) ^ 2 = (p : ℝ) / (n : ℝ)) ∧
      (∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((Matrix.of fun (_ : Fin n) (_ : Fin p) ↦ (1 : ℝ)) i j) ^ 2 = 1) :=
  ⟨fun _ ↦ by simp [div_eq_inv_mul], fun _ ↦ by simp [Nat.cast_ne_zero.mpr hn.ne']⟩

private lemma qds_left_spectralGap_of_gt {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1)
    (hgt : 1 < (p : ℝ) / (n : ℝ)) : ∃ τ > 0, ∀ i : Fin n, dysonLeftMeasure γ i (Iic τ) = 0 := by
  let γ₁ : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1
  obtain ⟨hrow₁, hcol₁⟩ := ones_row_col_sums (p := p) hn
  obtain ⟨τ, hτ, hgap₁⟩ := exists_spectralGap_dysonLeftMeasure_of_gt γ₁ hn
    (sub_pos.mpr hgt) le_rfl zero_lt_one fun _ _ ↦ by simp [γ₁]
  exact ⟨τ, hτ, fun i ↦ by rw [dysonLeftMeasure_eq_generalizedCompanionMPMeasure γ hn hp hrow hcol
    i, ← dysonLeftMeasure_eq_generalizedCompanionMPMeasure γ₁ hn hp hrow₁ hcol₁ i]; exact hgap₁ i⟩

/-- Quasi-doubly-stochastic `dysonKappaEntry γ lam j` equals
`(companionMPStieltjesReal (p / n) (-lam))⁻¹`. -/
theorem dysonKappaEntry_eq_inv_companionMPStieltjesReal {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    dysonKappaEntry γ lam j = (companionMPStieltjesReal ((p : ℝ) / (n : ℝ)) (-lam))⁻¹ := by
  have hre (i : Fin n) : (dysonLeftEntry γ (-(lam : ℂ)) i).re =
      companionMPStieltjesReal ((p : ℝ) / (n : ℝ)) (-lam) := by
    rw [dysonLeftEntry_eq_companionMPStieltjes γ hn hp hrow hcol (neg_ofReal_mem_cut hlam) i,
      ← Complex.ofReal_neg, companionMPStieltjesReal_def]
  rw [dysonKappaEntry_def, show ∑ i, (γ i j) ^ 2 * (dysonLeftEntry γ (-(lam : ℂ)) i).re =
      (∑ i, (γ i j) ^ 2) * companionMPStieltjesReal ((p : ℝ) / (n : ℝ)) (-lam) by
    simp_rw [hre, ← Finset.sum_mul], col_sq_sum_eq_of_hcol hn hcol j, div_mul_eq_div_div,
    div_self (Nat.cast_ne_zero.mpr hn.ne'), one_div]

/-- Quasi-doubly-stochastic closed form `dysonRightZero γ j = (1 - p / n)⁻¹` when `p / n < 1`. -/
theorem dysonRightZero_eq_of_quasiDoublyStochastic_lt {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1)
    (hlt : (p : ℝ) / (n : ℝ) < 1) (j : Fin p) : dysonRightZero γ j = (1 - (p : ℝ) / (n : ℝ))⁻¹ := by
  let γ₁ : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1
  obtain ⟨hrow₁, hcol₁⟩ := ones_row_col_sums (p := p) hn
  obtain ⟨τ, hτ, hgap₁⟩ := exists_spectralGap_dysonRightMeasure_of_lt γ₁ hn
    (sub_pos.mpr hlt) le_rfl zero_lt_one fun _ _ ↦ by simp [γ₁]
  have hmeas_eq (k : Fin p) : dysonRightMeasure γ k = dysonRightMeasure γ j := by
    rw [dysonRightMeasure_eq_marchenkoPasturMeasure γ hn hp hrow hcol k,
      dysonRightMeasure_eq_marchenkoPasturMeasure γ hn hp hrow hcol j]
  have hgap (k : Fin p) : dysonRightMeasure γ k (Iic τ) = 0 := by
    rw [dysonRightMeasure_eq_marchenkoPasturMeasure γ hn hp hrow hcol k,
      ← dysonRightMeasure_eq_marchenkoPasturMeasure γ₁ hn hp hrow₁ hcol₁ k]; exact hgap₁ k
  set m0 : ℝ := dysonRightZero γ j; have hm0_pos : 0 < m0 := dysonRightZero_pos γ hτ (hgap j)
  have hm0_eq (k : Fin p) : dysonRightZero γ k = m0 := by simp [dysonRightZero_def, hmeas_eq k, m0]
  set κ : ℝ := (p : ℝ) / (n : ℝ)
  have hv_tend (i : Fin n) : Tendsto (fun lam : ℝ ↦ lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re)
      (𝓝[>] 0) (𝓝 ((1 + κ * m0)⁻¹)) := by
    have hs : 1 + (n : ℝ)⁻¹ * ∑ k, (γ i k) ^ 2 * dysonRightZero γ k = 1 + κ * m0 := by
      simp_rw [hm0_eq, ← Finset.sum_mul, ← mul_assoc, hrow i]
    rw [← hs]; exact ((tendsto_const_nhds.add ((tendsto_finset_sum_aux Finset.univ fun k _ ↦
      (tendsto_dysonRightEntry_neg_re_nhdsGT_zero γ hτ (hgap k)).const_mul ((γ i k) ^ 2)).const_mul
        (n : ℝ)⁻¹)).inv₀ (by rw [hs]; positivity)).congr'
      (eventually_nhdsWithin_of_forall fun _ hl ↦ ((neg_axis_real_dyson_eqs γ hl).2 i).symm)
  have hprod := dyson_prod_eq_one_of_tendsto γ j
    (tendsto_dysonRightEntry_neg_re_nhdsGT_zero γ hτ (hgap j)) hv_tend
  rw [← Finset.sum_mul, show m0 * ((n : ℝ)⁻¹ * ((∑ i, (γ i j) ^ 2) * (1 + κ * m0)⁻¹)) =
    m0 * (((n : ℝ)⁻¹ * ∑ i, (γ i j) ^ 2) * (1 + κ * m0)⁻¹) by ring, hcol j, one_mul] at hprod
  have h1κm : 0 < 1 + κ * m0 := by positivity
  exact eq_inv_of_mul_eq_one_right (by
    have := congrArg (· * (1 + κ * m0)) hprod
    rw [mul_assoc, inv_mul_cancel₀ h1κm.ne', mul_one, one_mul] at this; linarith)

/-- Quasi-doubly-stochastic closed form `dysonLeftZero γ i = (p / n - 1)⁻¹` when `1 < p / n`. -/
theorem dysonLeftZero_eq_of_quasiDoublyStochastic_gt {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1)
    (hgt : 1 < (p : ℝ) / (n : ℝ)) (i : Fin n) : dysonLeftZero γ i = ((p : ℝ) / (n : ℝ) - 1)⁻¹ := by
  obtain ⟨τ, hτ, hgap⟩ := qds_left_spectralGap_of_gt γ hn hp hrow hcol hgt
  set κ : ℝ := (p : ℝ) / (n : ℝ)
  have hz0 : Tendsto (fun lam : ℝ ↦ (-(lam : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).neg.mono_left nhdsWithin_le_nhds
  have hv_tend := tendsto_dysonLeftEntry_neg_nhdsGT_zero γ hτ (hgap i)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hquad0 : (0 : ℂ) * (dysonLeftZero γ i : ℂ) ^ 2 +
      (1 - (κ : ℂ) + 0) * (dysonLeftZero γ i : ℂ) + 1 = 0 := tendsto_nhds_unique
    (((hz0.mul (hv_tend.pow 2)).add (((tendsto_const_nhds (x := (1 : ℂ) - (κ : ℂ))).add
      hz0).mul hv_tend)).add (tendsto_const_nhds (x := (1 : ℂ))))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun lam (hl : 0 < lam) ↦ by
      have h1 := companionMPStieltjes_quad_eq (zero_lt_one.trans hgt) (by
        simpa only [Complex.ofReal_neg] using ofReal_mem_slitRight_of_neg (neg_lt_zero.mpr hl))
      rw [← dysonLeftEntry_eq_companionMPStieltjes γ hn hp hrow hcol (neg_ofReal_mem_cut hl) i]
        at h1; exact h1.symm))
  have hre : (1 - κ) * dysonLeftZero γ i + 1 = 0 := by simpa using congrArg Complex.re hquad0
  exact eq_inv_of_mul_eq_one_left (by linarith)

/-- Quasi-doubly-stochastic closed form `dysonLeftDerivZero γ i = (p/n) / (p/n - 1)^3`. -/
theorem dysonLeftDerivZero_eq_of_quasiDoublyStochastic_gt {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1)
    (hgt : 1 < (p : ℝ) / (n : ℝ)) (i : Fin n) :
    dysonLeftDerivZero γ i = ((p : ℝ) / (n : ℝ)) / ((p : ℝ) / (n : ℝ) - 1) ^ 3 := by
  obtain ⟨τ, hτ, hgap⟩ := qds_left_spectralGap_of_gt γ hn hp hrow hcol hgt
  let κ : ℝ := (p : ℝ) / (n : ℝ); have hκ1_ne : κ - 1 ≠ 0 := (sub_pos.mpr hgt).ne'
  have hz0 : Tendsto (fun lam : ℝ ↦ (-(lam : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).neg.mono_left nhdsWithin_le_nhds
  have hv_tend := tendsto_dysonLeftEntry_neg_nhdsGT_zero γ hτ (hgap i)
  have hden_ne : (2 : ℂ) * 0 * (dysonLeftZero γ i : ℂ) + 1 - (κ : ℂ) + 0 ≠ 0 := by
    simp only [mul_zero, zero_mul, zero_add, add_zero]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith : 1 - κ ≠ 0)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have heqC : (dysonLeftDerivZero γ i : ℂ) =
      -(((dysonLeftZero γ i : ℂ)) ^ 2 + (dysonLeftZero γ i : ℂ)) /
        (2 * 0 * (dysonLeftZero γ i : ℂ) + 1 - (κ : ℂ) + 0) :=
    tendsto_nhds_unique (tendsto_deriv_dysonLeftEntry_neg_nhdsGT_zero γ hτ (hgap i))
      ((((hv_tend.pow 2).add hv_tend).neg).div ((((hz0.const_mul 2).mul hv_tend).add
        (tendsto_const_nhds (x := (1 : ℂ)))).sub (tendsto_const_nhds (x := (κ : ℂ))) |>.add hz0)
        hden_ne |>.congr' (eventually_nhdsWithin_of_forall fun lam (hl : 0 < lam) ↦ by
        have hcut := neg_ofReal_mem_cut hl
        have hd_eq : deriv (fun w ↦ dysonLeftEntry γ w i) (-(lam : ℂ)) =
            deriv (companionMPStieltjes κ) (-(lam : ℂ)) :=
          (Filter.eventuallyEq_of_mem (TauCeti.isOpen_extNonnegReals.mem_nhds hcut) fun w hw ↦
            dysonLeftEntry_eq_companionMPStieltjes γ hn hp hrow hcol hw i).deriv_eq
        exact (hd_eq.trans ((deriv_companionMPStieltjes_eq_div (zero_lt_one.trans hgt) (by
          simpa only [Complex.ofReal_neg] using
            ofReal_mem_slitRight_of_neg (neg_lt_zero.mpr hl))).trans
          (by rw [← dysonLeftEntry_eq_companionMPStieltjes γ hn hp hrow hcol hcut i]; rfl))).symm))
  have hcast : -(((dysonLeftZero γ i : ℂ)) ^ 2 + (dysonLeftZero γ i : ℂ)) /
      (2 * 0 * (dysonLeftZero γ i : ℂ) + 1 - (κ : ℂ) + 0) =
      ((-(dysonLeftZero γ i ^ 2 + dysonLeftZero γ i) / (1 - κ) : ℝ) : ℂ) := by
    simp only [mul_zero, zero_mul, zero_add, add_zero]; push_cast; rfl
  have hre : dysonLeftDerivZero γ i = -(dysonLeftZero γ i ^ 2 + dysonLeftZero γ i) / (1 - κ) :=
    Complex.ofReal_inj.mp (heqC.trans hcast)
  rw [hre, dysonLeftZero_eq_of_quasiDoublyStochastic_gt γ hn hp hrow hcol hgt i]
  change -(((κ - 1)⁻¹) ^ 2 + (κ - 1)⁻¹) / (1 - κ) = κ / (κ - 1) ^ 3
  field_simp [hκ1_ne, (show 1 - κ ≠ 0 by linarith)]; ring

/-- Quasi-doubly-stochastic closed form `dysonKappaZeroEntry γ j = p / n - 1` when `1 < p / n`. -/
theorem dysonKappaZeroEntry_eq_of_quasiDoublyStochastic_gt {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1)
    (hgt : 1 < (p : ℝ) / (n : ℝ)) (j : Fin p) :
    dysonKappaZeroEntry γ j = (p : ℝ) / (n : ℝ) - 1 := by
  rw [dysonKappaZeroEntry_def]; simp_rw [dysonLeftZero_eq_of_quasiDoublyStochastic_gt γ hn hp hrow
    hcol hgt, ← Finset.sum_mul, col_sq_sum_eq_of_hcol hn hcol j]
  field_simp [Nat.cast_ne_zero.mpr hn.ne', (sub_pos.mpr hgt).ne']

/-- Quasi-doubly-stochastic closed form `dysonKappaDerivZeroEntry γ j = (p / n) / (p / n - 1)`. -/
theorem dysonKappaDerivZeroEntry_eq_of_quasiDoublyStochastic_gt {n p : ℕ}
    (γ : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1)
    (hgt : 1 < (p : ℝ) / (n : ℝ)) (j : Fin p) :
    dysonKappaDerivZeroEntry γ j = ((p : ℝ) / (n : ℝ)) / ((p : ℝ) / (n : ℝ) - 1) := by
  rw [dysonKappaDerivZeroEntry_def]; simp_rw [dysonLeftDerivZero_eq_of_quasiDoublyStochastic_gt γ hn
    hp hrow hcol hgt, dysonLeftZero_eq_of_quasiDoublyStochastic_gt γ hn hp hrow hcol hgt,
    ← Finset.sum_mul, col_sq_sum_eq_of_hcol hn hcol j]
  field_simp [Nat.cast_ne_zero.mpr hn.ne', (sub_pos.mpr hgt).ne']

/-- Concrete `2 × 1` all-ones witness (`p / n = 1 / 2 < 1`): `dysonRightZero = 2`. -/
theorem dysonRightZero_ones_two_one (j : Fin 1) :
    dysonRightZero (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) j = 2 := by
  obtain ⟨hrow, hcol⟩ := ones_row_col_sums (n := 2) (p := 1) (by decide)
  rw [dysonRightZero_eq_of_quasiDoublyStochastic_lt _ (by decide) (by decide) hrow hcol
    (by norm_num) j]; norm_num

/-- Concrete `1 × 2` all-ones witness (`p / n = 2 > 1`): `κ(0⁺) = 1` and `κ'(0⁺) = 2`. -/
theorem dysonKappaZeroEntry_ones_one_two (j : Fin 2) :
    dysonKappaZeroEntry (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) j = 1 ∧
      dysonKappaDerivZeroEntry (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) j = 2 := by
  obtain ⟨hrow, hcol⟩ := ones_row_col_sums (n := 1) (p := 2) (by decide)
  exact ⟨by rw [dysonKappaZeroEntry_eq_of_quasiDoublyStochastic_gt _ (by decide) (by decide)
      hrow hcol (by norm_num) j]; norm_num,
    by rw [dysonKappaDerivZeroEntry_eq_of_quasiDoublyStochastic_gt _ (by decide) (by decide)
      hrow hcol (by norm_num) j]; norm_num⟩

end QuasiDoublyStochastic
end ProbabilityTheory
