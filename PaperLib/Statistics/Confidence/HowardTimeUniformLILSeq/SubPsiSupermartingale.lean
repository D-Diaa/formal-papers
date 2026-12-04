module

public import PaperLib.Statistics.Confidence.AnytimeValid.SubgaussianConfidenceSequences
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# General Sub-`ψ` Supermartingales, Mixture E-Processes, and Epoch-Stitched LIL Confidence Sequences
Unified sub-`ψ` exponential supermartingale framework and time-uniform iterated-logarithm
confidence sequences of Howard, Ramdas, McAuliffe, and Sekhon (2020, 2021):
1. **General `sub-ψ` processes**: `subPsiExpProcess`, canonical CGF boundaries (`psiSubGaussian`,
   `psiSubGamma`, `psiSubBernoulli`), `IsSubPsiProcess`, `ψ`-monotonicity, incremental/additive
   conditional-MGF criteria, and Hoeffding's bound `psiSubBernoulli_le_sq_div_eight`.
2. **Method of mixtures & Gaussian tilt**: Fubini/Tonelli preservation of `IsSubPsiProcess`
   mixtures and `subGaussianMixture_gaussianTilt_supermart`.
3. **Ville & anytime-valid confidence sequences**: maximal inequalities,
   `timeUniformConfidenceSeq_anytimeCoverage_ge`, and Gaussian-mixture / stitched sub-Gamma CS.
4. **Geometric epoch-stitching LIL boundary & rate**: `epochZeta`, `epochStitchingWeight`,
   `epochStitchingLog`, `epochStitchingBoundary`, `subPsiStitchedBound`,
   `epochStitchingOptimalTilt`, `measureReal_exists_ge_stitched_le`, and
   `stitchingBoundary_iteratedLogWidth_rate`.
5. **Non-degenerate infinite-horizon witnesses**: shifted i.i.d. Rademacher and Bernoulli witnesses
   with variance sharpness `c < 1`, plus Gaussian-mixture and stitched LIL CS witnesses.
All proofs use standard Lean axioms only.
-/

namespace PaperLib.Statistics.ElfvingPickandsTimeUnif
open Filter Function Set Topology MeasureTheory ProbabilityTheory
open PaperLib.Statistics.Confidence.AnytimeValid
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

public section

/-! ### Section 1: General sub-`ψ` exponential supermartingales -/

section SubPsiProcesses
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- The `sub-ψ` exponential process `M_t(ω) = exp (lam * S_t(ω) - ψ(lam) * V_t(ω))`. -/
noncomputable def subPsiExpProcess (ψ : ℝ → ℝ) (S V : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (lam * S n ω - ψ lam * V n ω)
theorem subPsiExpProcess_def (ψ : ℝ → ℝ) (S V : ℕ → Ω → ℝ) (lam : ℝ) :
    subPsiExpProcess ψ S V lam = fun n ω ↦ Real.exp (lam * S n ω - ψ lam * V n ω) := by rfl
@[simp, grind =]
theorem subPsiExpProcess_apply (ψ : ℝ → ℝ) (S V : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    subPsiExpProcess ψ S V lam n ω = Real.exp (lam * S n ω - ψ lam * V n ω) := by rfl
theorem subPsiExpProcess_zero {ψ : ℝ → ℝ} {S V : ℕ → Ω → ℝ} {lam : ℝ} {ω : Ω}
    (hS0 : S 0 ω = 0) (hV0 : V 0 ω = 0) : subPsiExpProcess ψ S V lam 0 ω = 1 := by simp [hS0, hV0]
theorem subPsiExpProcess_pos (ψ : ℝ → ℝ) (S V : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    0 < subPsiExpProcess ψ S V lam n ω := Real.exp_pos _
theorem subPsiExpProcess_nonneg (ψ : ℝ → ℝ) (S V : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ subPsiExpProcess ψ S V lam n ω := (subPsiExpProcess_pos ψ S V lam n ω).le
theorem subPsiExpProcess_succ (ψ : ℝ → ℝ) (S V : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    subPsiExpProcess ψ S V lam (n + 1) ω = subPsiExpProcess ψ S V lam n ω *
      Real.exp (lam * (S (n + 1) ω - S n ω) - ψ lam * (V (n + 1) ω - V n ω)) := by
  simp only [subPsiExpProcess_apply, ← Real.exp_add]; congr 1; ring
/-- The canonical sub-Gaussian cumulant-generating boundary `ψ_N(lam) = lam ^ 2 / 2`. -/
noncomputable def psiSubGaussian (lam : ℝ) : ℝ := lam ^ 2 / 2
theorem psiSubGaussian_def : psiSubGaussian = fun lam ↦ lam ^ 2 / 2 := by rfl
@[simp, grind =] theorem psiSubGaussian_apply (lam : ℝ) : psiSubGaussian lam = lam ^ 2 / 2 := by
  rfl
theorem psiSubGaussian_zero : psiSubGaussian 0 = 0 := by simp
theorem psiSubGaussian_nonneg (lam : ℝ) : 0 ≤ psiSubGaussian lam := by
  rw [psiSubGaussian_apply]; positivity
theorem psiSubGaussian_neg (lam : ℝ) : psiSubGaussian (-lam) = psiSubGaussian lam := by
  simp [psiSubGaussian_apply]
theorem subPsiExpProcess_psiSubGaussian_eq (S V : ℕ → Ω → ℝ) (lam : ℝ) :
    subPsiExpProcess psiSubGaussian S V lam = subgaussianExpSupermartingale S V lam := by
  ext n ω; simp [subPsiExpProcess_apply, subgaussianExpSupermartingale_apply]
/-- The canonical sub-Gamma cumulant-generating boundary `lam ^ 2 / (2 * (1 - c * lam))`. -/
noncomputable def psiSubGamma (c lam : ℝ) : ℝ := lam ^ 2 / (2 * (1 - c * lam))
theorem psiSubGamma_def (c : ℝ) : psiSubGamma c = fun lam ↦ lam ^ 2 / (2 * (1 - c * lam)) := by
  rfl
@[simp, grind =] theorem psiSubGamma_apply (c lam : ℝ) :
    psiSubGamma c lam = lam ^ 2 / (2 * (1 - c * lam)) := by rfl
theorem psiSubGamma_zero_left (lam : ℝ) : psiSubGamma 0 lam = psiSubGaussian lam := by
  simp [psiSubGamma_apply, psiSubGaussian_apply]
theorem psiSubGamma_zero_right (c : ℝ) : psiSubGamma c 0 = 0 := by simp [psiSubGamma_apply]
theorem psiSubGamma_nonneg {c lam : ℝ} (h : c * lam < 1) : 0 ≤ psiSubGamma c lam := by
  rw [psiSubGamma_apply]
  exact div_nonneg (sq_nonneg lam) (mul_nonneg zero_le_two (sub_pos.mpr h).le)
theorem psiSubGaussian_le_psiSubGamma {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (hcl : c * lam < 1) : psiSubGaussian lam ≤ psiSubGamma c lam := by
  rw [psiSubGaussian_apply, psiSubGamma_apply]
  exact div_le_div_of_nonneg_left (sq_nonneg lam) (mul_pos zero_lt_two (sub_pos.mpr hcl))
    (by nlinarith [mul_nonneg hc hlam])
/-- The canonical sub-Bernoulli CGF boundary `log (1 - p + p * exp lam) - p * lam`. -/
noncomputable def psiSubBernoulli (p lam : ℝ) : ℝ := Real.log (1 - p + p * Real.exp lam) - p * lam
theorem psiSubBernoulli_def (p : ℝ) :
    psiSubBernoulli p = fun lam ↦ Real.log (1 - p + p * Real.exp lam) - p * lam := by rfl
@[simp, grind =] theorem psiSubBernoulli_apply (p lam : ℝ) :
    psiSubBernoulli p lam = Real.log (1 - p + p * Real.exp lam) - p * lam := by rfl
theorem psiSubBernoulli_zero_right (p : ℝ) : psiSubBernoulli p 0 = 0 := by
  simp [psiSubBernoulli_apply]
theorem psiSubBernoulli_zero_left (lam : ℝ) : psiSubBernoulli 0 lam = 0 := by
  simp [psiSubBernoulli_apply]
theorem psiSubBernoulli_one_left (lam : ℝ) : psiSubBernoulli 1 lam = 0 := by
  simp [psiSubBernoulli_apply]
private lemma one_sub_add_mul_exp_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (lam : ℝ) :
    0 < 1 - p + p * Real.exp lam := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · linarith [sub_nonneg.mpr hp1, mul_pos hp_pos (Real.exp_pos lam)]
/-- For `0 ≤ p ≤ 1`, `psiSubBernoulli p lam` is everywhere nonnegative. -/
theorem psiSubBernoulli_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (lam : ℝ) :
    0 ≤ psiSubBernoulli p lam := by
  rw [psiSubBernoulli_apply, sub_nonneg]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ lam)
    (sub_nonneg.mpr hp1) hp0 (sub_add_cancel 1 p)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  exact (Real.le_log_iff_exp_le (one_sub_add_mul_exp_pos hp0 hp1 lam)).mpr hconv
/-- **Hoeffding's cumulant bound**: for `p ∈ [0, 1]` and `lam : ℝ`,
`psiSubBernoulli p lam ≤ lam ^ 2 / 8`. -/
theorem psiSubBernoulli_le_sq_div_eight {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    psiSubBernoulli p lam ≤ lam ^ 2 / 8 := by
  let d : ℝ → ℝ := fun t ↦ 1 - p + p * Real.exp t
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 8 + p * t - Real.log (d t)
  let g' : ℝ → ℝ := fun t ↦ t / 4 + p - p * Real.exp t / d t
  have hd_pos : ∀ t, 0 < d t := one_sub_add_mul_exp_pos hp0 hp1
  have hd' : ∀ t, HasDerivAt d (p * Real.exp t) t := fun t ↦ by
    simpa [d] using ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
  have hg' : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    refine ((((hasDerivAt_pow 2 t).div_const (8 : ℝ)).add
      ((hasDerivAt_id t).const_mul p)).sub ((Real.hasDerivAt_log (hd_pos t).ne').comp t
        (hd' t))).congr_deriv ?_
    simp only [g', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, div_eq_mul_inv]; ring
  have hg'' : ∀ t, HasDerivAt g' ((p * Real.exp t / d t - 1 / 2) ^ 2) t := fun t ↦ by
    refine ((((hasDerivAt_id t).div_const (4 : ℝ)).add_const p).sub
      (((Real.hasDerivAt_exp t).const_mul p).div (hd' t) (hd_pos t).ne')).congr_deriv ?_
    have hdt : d t ≠ 0 := (hd_pos t).ne'; have heq : d t - p * Real.exp t = 1 - p := by simp [d]
    field_simp [hdt]; nlinarith [heq]
  have hmono : Monotone g' := monotone_of_hasDerivAt_nonneg hg'' fun _ ↦ sq_nonneg _
  have hg'0 : g' 0 = 0 := by simp [g', d]
  have hg_nn : 0 ≤ g lam := by
    rw [← (by simp [g, d] : g 0 = 0)]
    rcases le_total 0 lam with hlam | hlam
    · exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ ↦ (hg' x).continuousAt.continuousWithinAt) (fun x _ ↦ (hg' x).hasDerivWithinAt)
        (fun x hx ↦ by rw [interior_Ici] at hx; exact hg'0 ▸ hmono hx.le)
        (Set.mem_Ici.mpr le_rfl) hlam hlam
    · exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (fun x _ ↦ (hg' x).continuousAt.continuousWithinAt) (fun x _ ↦ (hg' x).hasDerivWithinAt)
        (fun x hx ↦ by rw [interior_Iic] at hx; exact hg'0 ▸ hmono hx.le)
        hlam (Set.mem_Iic.mpr le_rfl) hlam
  rw [psiSubBernoulli_apply]; dsimp only [g, d] at hg_nn; linarith
/-- `psiSubBernoulli p lam ≤ psiSubGaussian (lam / 2)` for `0 ≤ p ≤ 1`. -/
theorem psiSubBernoulli_le_psiSubGaussian_half {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    psiSubBernoulli p lam ≤ psiSubGaussian (lam / 2) := by
  rw [psiSubGaussian_apply]; linarith [psiSubBernoulli_le_sq_div_eight (lam := lam) hp0 hp1]
/-- A pair `(S, V)` is a **`sub-ψ` process** on `(Ω, ℱ, P)` over parameter region `Λ ⊆ ℝ` if
`subPsiExpProcess ψ S V lam` is a `ProbabilityTheory.IsTestSupermartingale` for every `lam ∈ Λ`. -/
def IsSubPsiProcess (ψ : ℝ → ℝ) (Λ : Set ℝ) (S V : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop :=
  ∀ lam ∈ Λ, ProbabilityTheory.IsTestSupermartingale (subPsiExpProcess ψ S V lam) ℱ P
/-- Definitional expansion of `IsSubPsiProcess`. -/
theorem isSubPsiProcess_def (ψ : ℝ → ℝ) (Λ : Set ℝ) (S V : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) : IsSubPsiProcess ψ Λ S V ℱ P =
      (∀ lam ∈ Λ, ProbabilityTheory.IsTestSupermartingale (subPsiExpProcess ψ S V lam) ℱ P) := by
  rfl
/-- Characterization of `IsSubPsiProcess`. -/
theorem isSubPsiProcess_iff {ψ : ℝ → ℝ} {Λ : Set ℝ} {S V : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} : IsSubPsiProcess ψ Λ S V ℱ P ↔
      ∀ lam ∈ Λ, ProbabilityTheory.IsTestSupermartingale (subPsiExpProcess ψ S V lam) ℱ P := by
  exact Iff.rfl

section SubPsiAPI
variable {ψ ψ₁ ψ₂ : ℝ → ℝ} {Λ Λ₁ Λ₂ : Set ℝ} {S V : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
/-- Extracting a test supermartingale from `IsSubPsiProcess`. -/
theorem IsSubPsiProcess.isTestSupermartingale (h : IsSubPsiProcess ψ Λ S V ℱ P) {lam : ℝ}
    (hlam : lam ∈ Λ) :
    ProbabilityTheory.IsTestSupermartingale (subPsiExpProcess ψ S V lam) ℱ P := h lam hlam
/-- Extracting an e-process from `IsSubPsiProcess`. -/
theorem IsSubPsiProcess.isEProcess [SigmaFiniteFiltration P ℱ] (h : IsSubPsiProcess ψ Λ S V ℱ P)
    {lam : ℝ} (hlam : lam ∈ Λ) :
    ProbabilityTheory.IsEProcess (subPsiExpProcess ψ S V lam) ℱ P := (h lam hlam).isEProcess
/-- Restriction of parameter domain `Λ₁ ⊆ Λ₂` preserves `IsSubPsiProcess`. -/
theorem IsSubPsiProcess.mono_set (h : IsSubPsiProcess ψ Λ₂ S V ℱ P) (hΛ : Λ₁ ⊆ Λ₂) :
    IsSubPsiProcess ψ Λ₁ S V ℱ P := fun _ hlam ↦ h _ (hΛ hlam)
/-- Pointwise monotonicity of `subPsiExpProcess` in `ψ` when `V n ω ≥ 0`. -/
theorem subPsiExpProcess_le_of_psi_le {lam : ℝ} {n : ℕ} {ω : Ω} (hψ : ψ₁ lam ≤ ψ₂ lam)
    (hV : 0 ≤ V n ω) : subPsiExpProcess ψ₂ S V lam n ω ≤ subPsiExpProcess ψ₁ S V lam n ω := by
  simp only [subPsiExpProcess_apply, Real.exp_le_exp]; nlinarith
/-- E-process monotonicity along `ψ₁ ≤ ψ₂` when `V ≥ 0` a.e. -/
theorem IsSubPsiProcess.isEProcess_of_psi_le [SigmaFiniteFiltration P ℱ]
    (h : IsSubPsiProcess ψ₁ Λ S V ℱ P) (hS_adp : StronglyAdapted ℱ S)
    (hV_adp : StronglyAdapted ℱ V) (hV_nn : ∀ n, 0 ≤ᵐ[P] V n)
    (hψ : ∀ lam ∈ Λ, ψ₁ lam ≤ ψ₂ lam) {lam : ℝ} (hlam : lam ∈ Λ) :
    ProbabilityTheory.IsEProcess (subPsiExpProcess ψ₂ S V lam) ℱ P :=
  (h lam hlam).isEProcess_of_le (fun n ↦ Real.continuous_exp.comp_stronglyMeasurable
    (((hS_adp n).const_mul lam).sub ((hV_adp n).const_mul (ψ₂ lam))))
    (fun n ↦ Eventually.of_forall fun ω ↦ subPsiExpProcess_nonneg ψ₂ S V lam n ω)
    fun n ↦ (hV_nn n).mono fun _ hVω ↦ subPsiExpProcess_le_of_psi_le (hψ lam hlam) hVω
/-- **Supermartingale transport along `ψ₁ ≤ ψ₂`** when `V ≥ 0` and `V` is nondecreasing a.e. -/
theorem IsSubPsiProcess.mono_psi [IsFiniteMeasure P] (h : IsSubPsiProcess ψ₁ Λ S V ℱ P)
    (hS_adp : StronglyAdapted ℱ S) (hV_adp : StronglyAdapted ℱ V) (hV_nn : ∀ n, 0 ≤ᵐ[P] V n)
    (hV_mono : ∀ n, V n ≤ᵐ[P] V (n + 1)) (hψ : ∀ lam ∈ Λ, ψ₁ lam ≤ ψ₂ lam) :
    IsSubPsiProcess ψ₂ Λ S V ℱ P := by
  intro lam hlam; have hM1 := h lam hlam; have hψ_le := hψ lam hlam
  let M2 : ℕ → Ω → ℝ := subPsiExpProcess ψ₂ S V lam
  have hM2_adp : StronglyAdapted ℱ M2 := fun n ↦ Real.continuous_exp.comp_stronglyMeasurable
    (((hS_adp n).const_mul lam).sub ((hV_adp n).const_mul (ψ₂ lam)))
  have hM2_le : ∀ n, M2 n ≤ᵐ[P] subPsiExpProcess ψ₁ S V lam n := fun n ↦
    (hV_nn n).mono fun _ hVω ↦ subPsiExpProcess_le_of_psi_le hψ_le hVω
  have hM2_int : ∀ n, Integrable (M2 n) P := fun n ↦
    (hM1.integrable n).mono' ((hM2_adp n).mono (ℱ.le n)).aestronglyMeasurable
      ((hM2_le n).mono fun ω _ ↦ by rwa [Real.norm_eq_abs, abs_of_pos (subPsiExpProcess_pos ..)])
  refine ⟨supermartingale_of_setIntegral_succ_le hM2_adp hM2_int fun n s hs ↦ ?_,
    fun n ↦ Eventually.of_forall fun ω ↦ subPsiExpProcess_nonneg ψ₂ S V lam n ω,
    (integral_mono_ae (hM2_int 0) (hM1.integrable 0) (hM2_le 0)).trans hM1.integral_zero_le_one⟩
  let g : Ω → ℝ := fun ω ↦ Real.exp (-(ψ₂ lam - ψ₁ lam) * V n ω)
  have hg_m : StronglyMeasurable[ℱ n] g :=
    Real.continuous_exp.comp_stronglyMeasurable ((hV_adp n).const_mul (-(ψ₂ lam - ψ₁ lam)))
  have hg_i : Integrable (fun ω ↦ g ω * subPsiExpProcess ψ₁ S V lam (n + 1) ω) P :=
    (hM1.integrable (n + 1)).mono' ((hg_m.mono (ℱ.le n)).aestronglyMeasurable.mul
      (hM1.integrable (n + 1)).aestronglyMeasurable) ((hV_nn n).mono fun ω hVω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (subPsiExpProcess_nonneg ..)]
        exact mul_le_of_le_one_left (subPsiExpProcess_nonneg ..)
          (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ V n ω from hVω])))
  have hpt : M2 (n + 1) ≤ᵐ[P] fun ω ↦ g ω * subPsiExpProcess ψ₁ S V lam (n + 1) ω :=
    (hV_mono n).mono fun ω hVω ↦ by
      simp only [M2, g, subPsiExpProcess_apply, ← Real.exp_add, Real.exp_le_exp]; nlinarith
  rw [← setIntegral_condExp (ℱ.le n) (hM2_int (n + 1)) hs]
  refine setIntegral_mono_ae integrable_condExp.integrableOn (hM2_int n).integrableOn ?_
  filter_upwards [condExp_mono (m := ℱ n) (hM2_int (n + 1)) hg_i hpt,
    condExp_mul_of_stronglyMeasurable_left hg_m hg_i (hM1.integrable (n + 1)),
    hM1.supermartingale.2.1 n (n + 1) n.le_succ] with ω h1 h2 h3
  have hgm : g ω * subPsiExpProcess ψ₁ S V lam n ω = M2 n ω := by
    simp only [g, M2, subPsiExpProcess_apply, ← Real.exp_add]; congr 1; ring
  exact h1.trans (h2.symm ▸ (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans_eq hgm)
end SubPsiAPI

section IncrementalCriteria
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
/-- **General incremental conditional-MGF criterion** for `subPsiExpProcess`. -/
theorem isTestSupermartingale_subPsiExpProcess_of_condMGF [IsProbabilityMeasure P]
    {ψ : ℝ → ℝ} {S V : ℕ → Ω → ℝ} {lam : ℝ} (hS_adp : StronglyAdapted ℱ S)
    (hV_adp : StronglyAdapted ℱ V) (hS0 : ∀ ω, S 0 ω = 0) (hV0 : ∀ ω, V 0 ω = 0)
    (hint : ∀ n, Integrable
      (fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - ψ lam * (V (n + 1) ω - V n ω))) P)
    (hcond : ∀ n, P[fun ω ↦
      Real.exp (lam * (S (n + 1) ω - S n ω) - ψ lam * (V (n + 1) ω - V n ω)) | ℱ n] ≤ᵐ[P] 1) :
    ProbabilityTheory.IsTestSupermartingale (subPsiExpProcess ψ S V lam) ℱ P :=
  isTestSupermartingale_exp_sub hS_adp hV_adp hS0 hV0 hint hcond
/-- E-process form of `isTestSupermartingale_subPsiExpProcess_of_condMGF`. -/
theorem isEProcess_subPsiExpProcess_of_condMGF [IsProbabilityMeasure P]
    {ψ : ℝ → ℝ} {S V : ℕ → Ω → ℝ} {lam : ℝ} (hS_adp : StronglyAdapted ℱ S)
    (hV_adp : StronglyAdapted ℱ V) (hS0 : ∀ ω, S 0 ω = 0) (hV0 : ∀ ω, V 0 ω = 0)
    (hint : ∀ n, Integrable
      (fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - ψ lam * (V (n + 1) ω - V n ω))) P)
    (hcond : ∀ n, P[fun ω ↦
      Real.exp (lam * (S (n + 1) ω - S n ω) - ψ lam * (V (n + 1) ω - V n ω)) | ℱ n] ≤ᵐ[P] 1) :
    ProbabilityTheory.IsEProcess (subPsiExpProcess ψ S V lam) ℱ P :=
  (isTestSupermartingale_subPsiExpProcess_of_condMGF hS_adp hV_adp hS0 hV0 hint hcond).isEProcess
/-- Parameter-indexed `IsSubPsiProcess` criterion from incremental conditional MGF bounds. -/
theorem isSubPsiProcess_of_condMGF [IsProbabilityMeasure P] {ψ : ℝ → ℝ} {Λ : Set ℝ}
    {S V : ℕ → Ω → ℝ} (hS_adp : StronglyAdapted ℱ S) (hV_adp : StronglyAdapted ℱ V)
    (hS0 : ∀ ω, S 0 ω = 0) (hV0 : ∀ ω, V 0 ω = 0) (hint : ∀ lam ∈ Λ, ∀ n, Integrable
      (fun ω ↦ Real.exp (lam * (S (n + 1) ω - S n ω) - ψ lam * (V (n + 1) ω - V n ω))) P)
    (hcond : ∀ lam ∈ Λ, ∀ n, P[fun ω ↦
      Real.exp (lam * (S (n + 1) ω - S n ω) - ψ lam * (V (n + 1) ω - V n ω)) | ℱ n] ≤ᵐ[P] 1) :
    IsSubPsiProcess ψ Λ S V ℱ P := fun lam hlam ↦
  isTestSupermartingale_subPsiExpProcess_of_condMGF hS_adp hV_adp hS0 hV0 (hint lam hlam)
    (hcond lam hlam)
private lemma stronglyAdapted_finset_sum_step {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y n)) :
    StronglyAdapted ℱ fun n ω ↦ ∑ k ∈ Finset.range n, Y k ω := fun _ ↦
  Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ (hY k).mono (ℱ.mono (Finset.mem_range.mp hk))
/-- **Additive-increment `sub-ψ` supermartingale criterion**. -/
theorem isTestSupermartingale_subPsiExpProcess_of_additive_condMGF [IsProbabilityMeasure P]
    {ψ : ℝ → ℝ} {X v : ℕ → Ω → ℝ} {θ lam : ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hv_meas : ∀ n, StronglyMeasurable[ℱ n] (v n)) (hψv_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ ψ lam * v n ω)
    (hint : ∀ n, Integrable (fun ω ↦ Real.exp (lam * (X n ω - θ))) P)
    (hmgf : ∀ n, P[fun ω ↦ Real.exp (lam * (X n ω - θ)) | ℱ n] ≤ᵐ[P]
      fun ω ↦ Real.exp (ψ lam * v n ω)) :
    ProbabilityTheory.IsTestSupermartingale
      (subPsiExpProcess ψ (fun n ω ↦ ∑ k ∈ Finset.range n, (X k ω - θ))
        (fun n ω ↦ ∑ k ∈ Finset.range n, v k ω) lam) ℱ P := by
  have hstep : ∀ n, (fun ω ↦ Real.exp (lam * ((∑ k ∈ Finset.range (n + 1), (X k ω - θ)) -
      ∑ k ∈ Finset.range n, (X k ω - θ)) - ψ lam * ((∑ k ∈ Finset.range (n + 1), v k ω) -
      ∑ k ∈ Finset.range n, v k ω))) =
      fun ω ↦ Real.exp (-(ψ lam * v n ω)) * Real.exp (lam * (X n ω - θ)) := fun n ↦ by
    ext ω; simp only [Finset.sum_range_succ, add_sub_cancel_left, ← Real.exp_add]; congr 1; ring
  have hsm : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ Real.exp (-(ψ lam * v n ω))) := fun n ↦
    Real.continuous_exp.comp_stronglyMeasurable ((hv_meas n).const_mul (ψ lam)).neg
  have hsi : ∀ n, Integrable
      (fun ω ↦ Real.exp (-(ψ lam * v n ω)) * Real.exp (lam * (X n ω - θ))) P := fun n ↦
    (hint n).mono' (((hsm n).mono (ℱ.le n)).aestronglyMeasurable.mul (hint n).aestronglyMeasurable)
      ((hψv_nn n).mono fun ω hnn ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn)))
  refine isTestSupermartingale_subPsiExpProcess_of_condMGF
    (stronglyAdapted_finset_sum_step fun n ↦ (hX_meas n).sub stronglyMeasurable_const)
    (stronglyAdapted_finset_sum_step fun n ↦ (hv_meas n).mono (ℱ.mono n.le_succ))
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun n ↦ hstep n ▸ hsi n) fun n ↦ ?_
  rw [hstep n]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hsm n) (hsi n) (hint n), hmgf n]
    with ω h1 h2
  rw [show P[fun x ↦ Real.exp (-(ψ lam * v n x)) * Real.exp (lam * (X n x - θ)) | ℱ n] ω =
    Real.exp (-(ψ lam * v n ω)) * P[fun x ↦ Real.exp (lam * (X n x - θ)) | ℱ n] ω from h1,
    Pi.one_apply]
  exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
/-- Sub-Gaussian `IsSubPsiProcess` criterion for conditionally `σ_k`-sub-Gaussian increments. -/
theorem isSubPsiProcess_psiSubGaussian_of_condMGF [IsProbabilityMeasure P]
    {X σ : ℕ → Ω → ℝ} {θ : ℝ} (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hσ_meas : ∀ n, StronglyMeasurable[ℱ n] (σ n))
    (hint : ∀ lam n, Integrable (fun ω ↦ Real.exp (lam * (X n ω - θ))) P)
    (hmgf : ∀ lam n, P[fun ω ↦ Real.exp (lam * (X n ω - θ)) | ℱ n] ≤ᵐ[P]
      fun ω ↦ Real.exp (psiSubGaussian lam * (σ n ω) ^ 2)) :
    IsSubPsiProcess psiSubGaussian Set.univ (fun n ω ↦ ∑ k ∈ Finset.range n, (X k ω - θ))
      (fun n ω ↦ ∑ k ∈ Finset.range n, (σ k ω) ^ 2) ℱ P :=
  fun lam _ ↦ isTestSupermartingale_subPsiExpProcess_of_additive_condMGF hX_meas
    (fun n ↦ (hσ_meas n).pow 2)
    (fun _ ↦ Eventually.of_forall fun _ ↦ mul_nonneg (psiSubGaussian_nonneg lam) (sq_nonneg _))
    (hint lam) (hmgf lam)
/-- Sub-Gamma `IsSubPsiProcess` criterion for uncentered bounded increments `|R_n| ≤ B`. -/
theorem isSubPsiProcess_psiSubGamma_of_abs_le [IsProbabilityMeasure P]
    {R μ_cond : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hR_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (R n)) (hR_bd : ∀ n, ∀ᵐ ω ∂P, |R n ω| ≤ B)
    (hμ_meas : ∀ n, StronglyMeasurable[ℱ n] (μ_cond n)) (hμ_eq : ∀ n, P[R n | ℱ n] =ᵐ[P] μ_cond n) :
    IsSubPsiProcess (psiSubGamma B) {lam : ℝ | 0 ≤ lam ∧ B * lam < 1}
      (fun n ω ↦ ∑ k ∈ Finset.range n, (R k ω - μ_cond k ω))
      (fun n ω ↦ ∑ k ∈ Finset.range n, R k ω ^ 2) ℱ P := by
  intro lam ⟨hlam, hBlam⟩
  have hstep : ∀ n, (fun ω ↦ Real.exp (lam * ((∑ k ∈ Finset.range (n + 1), (R k ω - μ_cond k ω)) -
        ∑ k ∈ Finset.range n, (R k ω - μ_cond k ω)) - psiSubGamma B lam *
        ((∑ k ∈ Finset.range (n + 1), R k ω ^ 2) - ∑ k ∈ Finset.range n, R k ω ^ 2))) =
      fun ω ↦ Real.exp (lam * (R n ω - μ_cond n ω) -
        (lam ^ 2 / (2 * (1 - B * lam))) * R n ω ^ 2) := fun n ↦ by
    ext ω; simp only [Finset.sum_range_succ, add_sub_cancel_left, psiSubGamma_apply]
  exact isTestSupermartingale_subPsiExpProcess_of_condMGF
    (stronglyAdapted_finset_sum_step fun n ↦ (hR_meas n).sub ((hμ_meas n).mono (ℱ.mono n.le_succ)))
    (stronglyAdapted_finset_sum_step fun n ↦ (hR_meas n).pow 2) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun n ↦ hstep n ▸ integrable_exp_eb_step (ℱ.le n) (ℱ.le (n + 1)) hlam hBlam
      (hR_meas n) (hR_bd n) (hμ_meas n) (hμ_eq n))
    (fun n ↦ hstep n ▸ condExp_exp_eb_step_le_one (ℱ.le n) (ℱ.le (n + 1)) hB hlam hBlam
      (hR_meas n) (hR_bd n) (hμ_meas n) (hμ_eq n))
/-- **Sub-Bernoulli `IsSubPsiProcess` theorem** for `[0, 1]`-valued increments. -/
theorem isSubPsiProcess_psiSubBernoulli_of_mem_unitInterval [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_unit : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ p) : IsSubPsiProcess (psiSubBernoulli p) Set.univ
      (fun n ω ↦ ∑ k ∈ Finset.range n, (X k ω - p)) (fun n _ ↦ (n : ℝ)) ℱ P := by
  intro lam _
  have hX_int : ∀ n, Integrable (X n) P := fun n ↦ (integrable_const (1 : ℝ)).mono'
    ((hX_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable ((hX_unit n).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  have hexp_int : ∀ n, Integrable (fun ω ↦ Real.exp (lam * (X n ω - p))) P := fun n ↦
    (integrable_const (Real.exp |lam|)).mono' (Real.continuous_exp.comp_stronglyMeasurable
      ((((hX_meas n).mono (ℱ.le (n + 1))).sub stronglyMeasurable_const).const_mul
        lam)).aestronglyMeasurable ((hX_unit n).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hbd : |X n ω - p| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hω.2], by linarith [hω.1]⟩
      exact (le_abs_self _).trans <| (abs_mul lam _).le.trans <| by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hbd (abs_nonneg lam))
  have hexp_X : ∀ n, Integrable (fun ω ↦ Real.exp (lam * X n ω)) P := fun n ↦
    (show (fun ω ↦ Real.exp (lam * X n ω)) = fun ω ↦ Real.exp (lam * p) *
      Real.exp (lam * (X n ω - p)) by ext ω; rw [← Real.exp_add]; congr 1; ring) ▸
      (hexp_int n).const_mul _
  have hmgf : ∀ n, P[fun ω ↦ Real.exp (lam * (X n ω - p)) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (psiSubBernoulli p lam * (1 : ℝ)) := fun n ↦ by
    have hpt : (fun ω ↦ Real.exp (lam * X n ω)) ≤ᵐ[P] fun ω ↦ 1 + (Real.exp lam - 1) * X n ω :=
      (hX_unit n).mono fun ω hω ↦ by
        have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ lam)
          (sub_nonneg.mpr hω.2) hω.1 (sub_add_cancel 1 (X n ω))
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
        dsimp only; rw [mul_comm lam (X n ω)]; linarith
    have hlin_ce : P[fun ω ↦ 1 + (Real.exp lam - 1) * X n ω | ℱ n] =ᵐ[P]
        fun _ ↦ 1 - p + p * Real.exp lam := by
      filter_upwards [condExp_add (integrable_const (1 : ℝ))
        ((hX_int n).const_mul (Real.exp lam - 1)) (ℱ n),
        condExp_smul (μ := P) (m₀ := mΩ) (Real.exp lam - 1) (X n) (ℱ n), hcond n] with ω h1 h2 hp
      change P[(fun _ ↦ (1 : ℝ)) + fun x ↦ (Real.exp lam - 1) * X n x | ℱ n] ω = _
      rw [h1, Pi.add_apply, condExp_const (ℱ.le n) 1]
      change (1 : ℝ) + P[(Real.exp lam - 1) • X n | ℱ n] ω = _
      rw [h2, Pi.smul_apply, smul_eq_mul, hp]; ring
    rw [show (fun ω ↦ Real.exp (lam * (X n ω - p))) =
        fun ω ↦ Real.exp (-(p * lam)) * Real.exp (lam * X n ω) by
      ext ω; rw [← Real.exp_add]; congr 1; ring]
    filter_upwards [condExp_smul (μ := P) (m₀ := mΩ) (Real.exp (-(p * lam)))
      (fun ω ↦ Real.exp (lam * X n ω)) (ℱ n),
      condExp_mono (m := ℱ n) (hexp_X n) ((integrable_const 1).add ((hX_int n).const_mul _)) hpt,
      hlin_ce] with ω hsm hle hce
    change P[Real.exp (-(p * lam)) • (fun x ↦ Real.exp (lam * X n x)) | ℱ n] ω ≤ _
    rw [hsm, Pi.smul_apply, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (hle.trans_eq hce) (Real.exp_pos _).le).trans_eq ?_
    rw [psiSubBernoulli_apply, mul_one, Real.exp_sub,
      Real.exp_log (one_sub_add_mul_exp_pos hp0 hp1 lam), Real.exp_neg]; ring
  convert isTestSupermartingale_subPsiExpProcess_of_additive_condMGF (v := fun _ _ ↦ (1 : ℝ))
    hX_meas (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ Eventually.of_forall fun _ ↦ by
      simpa only [mul_one] using psiSubBernoulli_nonneg hp0 hp1 lam) hexp_int hmgf using 3 with n ω
  simp [Finset.sum_const, nsmul_eq_mul]
/-- **Hoeffding `1 / 4`-sub-Gaussian `IsSubPsiProcess` theorem** for `[0, 1]`-valued increments. -/
theorem isSubPsiProcess_hoeffding_of_mem_unitInterval [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_unit : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ p) : IsSubPsiProcess psiSubGaussian Set.univ
      (fun n ω ↦ ∑ k ∈ Finset.range n, (X k ω - p)) (fun n _ ↦ (n : ℝ) / 4) ℱ P := by
  have hmono := (isSubPsiProcess_psiSubBernoulli_of_mem_unitInterval hp0 hp1 hX_meas hX_unit
    hcond).mono_psi (ψ₂ := fun lam ↦ psiSubGaussian lam / 4)
    (stronglyAdapted_finset_sum_step fun n ↦ (hX_meas n).sub stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const) (fun n ↦ Eventually.of_forall fun _ ↦ Nat.cast_nonneg n)
    (fun n ↦ Eventually.of_forall fun _ ↦ by rw [Nat.cast_add, Nat.cast_one]; linarith)
    (fun lam _ ↦ by simpa only [psiSubGaussian_apply,
      show lam ^ 2 / 2 / 4 = lam ^ 2 / 8 by ring] using psiSubBernoulli_le_sq_div_eight hp0 hp1)
  intro lam _; convert hmono lam (Set.mem_univ lam) using 1
  ext n ω; simp only [subPsiExpProcess_apply]; congr 1; ring
end IncrementalCriteria

end SubPsiProcesses

/-! ### Section 2: Method of mixtures and closed-form Gaussian-tilt supermartingale -/

section MethodOfMixtures
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- Joint measurability of `(lam, ω) ↦ subPsiExpProcess ψ S V lam n ω` w.r.t. `Borel(ℝ) ⊗ ℱ n`. -/
theorem measurable_uncurry_subPsiExpProcess {ℱ : Filtration ℕ mΩ} {ψ : ℝ → ℝ}
    {S V : ℕ → Ω → ℝ} (hψ : Measurable ψ)
    (hS_adp : StronglyAdapted ℱ S) (hV_adp : StronglyAdapted ℱ V) (n : ℕ) :
    Measurable[(inferInstance : MeasurableSpace ℝ).prod (ℱ n)]
      (Function.uncurry fun lam ω ↦ subPsiExpProcess ψ S V lam n ω) :=
  Real.measurable_exp.comp ((measurable_fst.mul ((hS_adp n).measurable.comp measurable_snd)).sub
    ((hψ.comp measurable_fst).mul ((hV_adp n).measurable.comp measurable_snd)))
/-- **Fubini / Tonelli preservation of `sub-ψ` supermartingales** under probability priors `π`. -/
theorem isTestSupermartingale_subPsiMixture {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : ℝ → ℝ} {S V : ℕ → Ω → ℝ} {π : Measure ℝ}
    [IsProbabilityMeasure π] (hψ : Measurable ψ) (hS_adp : StronglyAdapted ℱ S)
    (hV_adp : StronglyAdapted ℱ V) (hSub : IsSubPsiProcess ψ Set.univ S V ℱ P) :
    ProbabilityTheory.IsTestSupermartingale
      (ProbabilityTheory.mixtureProcess π (fun lam ↦ subPsiExpProcess ψ S V lam)) ℱ P :=
  ProbabilityTheory.isTestSupermartingale_mixtureProcess
    (measurable_uncurry_subPsiExpProcess hψ hS_adp hV_adp) (fun lam ↦ hSub lam (Set.mem_univ lam))
/-- **E-process preservation for `sub-ψ` mixtures** under probability priors `π`. -/
theorem isEProcess_subPsiMixture {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : ℝ → ℝ} {S V : ℕ → Ω → ℝ} {π : Measure ℝ} [IsProbabilityMeasure π] (hψ : Measurable ψ)
    (hS_adp : StronglyAdapted ℱ S) (hV_adp : StronglyAdapted ℱ V)
    (hSub : IsSubPsiProcess ψ Set.univ S V ℱ P) : ProbabilityTheory.IsEProcess
      (ProbabilityTheory.mixtureProcess π (fun lam ↦ subPsiExpProcess ψ S V lam)) ℱ P :=
  (isTestSupermartingale_subPsiMixture hψ hS_adp hV_adp hSub).isEProcess
/-- Restricted-support **Fubini / Tonelli preservation of `sub-ψ` supermartingales**. -/
theorem isTestSupermartingale_subPsiMixture_of_ae_mem {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : ℝ → ℝ} {Λ : Set ℝ} {S V : ℕ → Ω → ℝ} {π : Measure ℝ}
    [IsProbabilityMeasure π] (hΛ : MeasurableSet Λ) (hπ : ∀ᵐ lam ∂π, lam ∈ Λ) (hψ : Measurable ψ)
    (hS_adp : StronglyAdapted ℱ S) (hV_adp : StronglyAdapted ℱ V)
    (hSub : IsSubPsiProcess ψ Λ S V ℱ P) : ProbabilityTheory.IsTestSupermartingale
      (ProbabilityTheory.mixtureProcess π (fun lam ↦ subPsiExpProcess ψ S V lam)) ℱ P := by
  classical
  let M' : ℝ → ℕ → Ω → ℝ := fun lam n ω ↦ if lam ∈ Λ then subPsiExpProcess ψ S V lam n ω else 1
  have heq : ProbabilityTheory.mixtureProcess π (fun lam ↦ subPsiExpProcess ψ S V lam) =
      ProbabilityTheory.mixtureProcess π M' := by
    ext n ω
    simp only [ProbabilityTheory.mixtureProcess_apply, ProbabilityTheory.mixtureLProcess_apply]
    exact congrArg ENNReal.toReal (lintegral_congr_ae (hπ.mono fun lam hl ↦ by simp [M', hl]))
  rw [heq]
  exact ProbabilityTheory.isTestSupermartingale_mixtureProcess
    (fun n ↦ Measurable.ite (hΛ.preimage measurable_fst)
      (measurable_uncurry_subPsiExpProcess hψ hS_adp hV_adp n) measurable_const) fun lam ↦ by
      by_cases hl : lam ∈ Λ
      · exact (by ext n ω; simp [M', hl] : M' lam = subPsiExpProcess ψ S V lam) ▸ hSub lam hl
      · exact (by ext n ω; simp [M', hl] : M' lam = 1) ▸
          ProbabilityTheory.isTestSupermartingale_one ℱ P
/-- Restricted-support e-process preservation for `sub-ψ` mixtures. -/
theorem isEProcess_subPsiMixture_of_ae_mem {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : ℝ → ℝ} {Λ : Set ℝ} {S V : ℕ → Ω → ℝ} {π : Measure ℝ}
    [IsProbabilityMeasure π] (hΛ : MeasurableSet Λ) (hπ : ∀ᵐ lam ∂π, lam ∈ Λ) (hψ : Measurable ψ)
    (hS_adp : StronglyAdapted ℱ S) (hV_adp : StronglyAdapted ℱ V)
    (hSub : IsSubPsiProcess ψ Λ S V ℱ P) : ProbabilityTheory.IsEProcess
      (ProbabilityTheory.mixtureProcess π (fun lam ↦ subPsiExpProcess ψ S V lam)) ℱ P :=
  (isTestSupermartingale_subPsiMixture_of_ae_mem hΛ hπ hψ hS_adp hV_adp hSub).isEProcess
/-- Pointwise identification of `gaussianMixtureProcess S V τ` with `mixtureProcess`. -/
theorem subGaussianMixture_gaussianTilt_eq_mixtureProcess (S V : ℕ → Ω → ℝ) {τ : ℝ} (hτ : 0 < τ)
    {t : ℕ} {ω : Ω} (hV : 0 ≤ V t ω) : gaussianMixtureProcess S V τ t ω =
      ProbabilityTheory.mixtureProcess (gaussianReal 0 ⟨τ⁻¹, inv_nonneg.mpr hτ.le⟩)
        (fun lam ↦ subPsiExpProcess psiSubGaussian S V lam) t ω := by
  simpa only [subPsiExpProcess_psiSubGaussian_eq] using
    gaussianMixtureProcess_eq_mixtureProcess S V hτ hV
/-- **Closed-form Gaussian-tilt mixture supermartingale**: for any sub-Gaussian `sub-ψ` process
`(S, V)` with `V ≥ 0` and `τ > 0`, `gaussianMixtureProcess S V τ` equals
`∫ lam, subPsiExpProcess psiSubGaussian S V lam t ω ∂N(0, τ⁻¹)`, is a test supermartingale, and
is an e-process. -/
theorem subGaussianMixture_gaussianTilt_supermart {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {S V : ℕ → Ω → ℝ} {τ : ℝ} (hτ : 0 < τ) (hV_nn : ∀ t ω, 0 ≤ V t ω)
    (hSub : IsSubPsiProcess psiSubGaussian Set.univ S V ℱ P) :
    (∀ t ω, gaussianMixtureProcess S V τ t ω =
        ∫ lam, subPsiExpProcess psiSubGaussian S V lam t ω
          ∂(gaussianReal 0 ⟨τ⁻¹, inv_nonneg.mpr hτ.le⟩)) ∧
      ProbabilityTheory.IsTestSupermartingale (gaussianMixtureProcess S V τ) ℱ P ∧
      ProbabilityTheory.IsEProcess (gaussianMixtureProcess S V τ) ℱ P := by
  have hM : ∀ lam : ℝ,
      ProbabilityTheory.IsTestSupermartingale (subgaussianExpSupermartingale S V lam) ℱ P :=
    fun lam ↦ by simpa only [← subPsiExpProcess_psiSubGaussian_eq] using hSub lam (Set.mem_univ lam)
  exact ⟨fun t ω ↦ by simpa only [subPsiExpProcess_apply, psiSubGaussian_apply] using
      gaussianMixtureProcess_eq_integral S V hτ (hV_nn t ω),
    isTestSupermartingale_gaussianMixtureProcess hτ hV_nn hM,
    isEProcess_gaussianMixtureProcess hτ hV_nn hM⟩
end MethodOfMixtures

/-! ### Section 3: Ville's maximal inequality and anytime-valid confidence sequences -/

section VilleAndConfidenceSequences
variable {Ω Θ : Type*} {mΩ : MeasurableSpace Ω}
/-- **Ville's maximal inequality for `sub-ψ` mixtures (threshold `1 / α`)**. -/
theorem measureReal_exists_one_div_le_subPsiMixture {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : ℝ → ℝ} {S V : ℕ → Ω → ℝ} {π : Measure ℝ}
    [IsProbabilityMeasure π] (hψ : Measurable ψ) (hS_adp : StronglyAdapted ℱ S)
    (hV_adp : StronglyAdapted ℱ V) (hSub : IsSubPsiProcess ψ Set.univ S V ℱ P)
    {α : ℝ} (hα : 0 < α) : P.real {ω | ∃ t : ℕ, 1 / α ≤
      ProbabilityTheory.mixtureProcess π (fun lam ↦ subPsiExpProcess ψ S V lam) t ω} ≤ α :=
  (isEProcess_subPsiMixture hψ hS_adp hV_adp hSub).measureReal_exists_one_div_le hα
/-- **Ville's maximal inequality for `sub-ψ` mixtures over positive times `t ≥ 1`**. -/
theorem measureReal_exists_pos_one_div_le_subPsiMixture {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : ℝ → ℝ} {S V : ℕ → Ω → ℝ} {π : Measure ℝ}
    [IsProbabilityMeasure π] (hψ : Measurable ψ) (hS_adp : StronglyAdapted ℱ S)
    (hV_adp : StronglyAdapted ℱ V) (hSub : IsSubPsiProcess ψ Set.univ S V ℱ P)
    {α : ℝ} (hα : 0 < α) : P.real {ω | ∃ t ≥ 1, 1 / α ≤
      ProbabilityTheory.mixtureProcess π (fun lam ↦ subPsiExpProcess ψ S V lam) t ω} ≤ α :=
  le_trans (measureReal_mono (by rintro _ ⟨t, _, ht⟩; exact ⟨t, ht⟩))
    (measureReal_exists_one_div_le_subPsiMixture hψ hS_adp hV_adp hSub hα)
/-- **Ville's maximal inequality for `gaussianMixtureProcess` (`t : ℕ` and `t ≥ 1`)**. -/
theorem measureReal_exists_one_div_le_gaussianMixtureProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {S V : ℕ → Ω → ℝ} {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hV_nn : ∀ t ω, 0 ≤ V t ω) (hSub : IsSubPsiProcess psiSubGaussian Set.univ S V ℱ P) :
    P.real {ω | ∃ t : ℕ, 1 / α ≤ gaussianMixtureProcess S V τ t ω} ≤ α ∧
      P.real {ω | ∃ t ≥ 1, 1 / α ≤ gaussianMixtureProcess S V τ t ω} ≤ α :=
  let h1 :=
    (subGaussianMixture_gaussianTilt_supermart hτ hV_nn hSub).2.2.measureReal_exists_one_div_le hα
  ⟨h1, le_trans (measureReal_mono (by rintro _ ⟨t, _, ht⟩; exact ⟨t, ht⟩)) h1⟩
/-- **Anytime-valid time-uniform and stopping-time coverage theorem**: simultaneous `(1 - α)`
coverage at all `t : ℕ`, `t ≥ 1`, `WithTop ℕ` times, `P θ`-a.s. finite times, and `ℕ` times. -/
theorem timeUniformConfidenceSeq_anytimeCoverage_ge {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)] {C : ℕ → Ω → Set Θ} {α : ℝ}
    (hCS : ProbabilityTheory.IsConfidenceSequence ℱ P C α) (θ : Θ) :
    (1 - α ≤ (P θ).real {ω | ∀ t : ℕ, θ ∈ C t ω}) ∧ (1 - α ≤ (P θ).real {ω | ∀ t ≥ 1, θ ∈ C t ω}) ∧
    (∀ τ : Ω → WithTop ℕ,
      1 - α ≤ (P θ).real {ω | τ ω ≠ ⊤ → θ ∈ MeasureTheory.stoppedValue C τ ω}) ∧
    (∀ τ : Ω → WithTop ℕ, (∀ᵐ ω ∂(P θ), τ ω ≠ ⊤) →
      1 - α ≤ (P θ).real {ω | τ ω ≠ ⊤ ∧ θ ∈ MeasureTheory.stoppedValue C τ ω}) ∧
    (∀ τ : Ω → ℕ, 1 - α ≤ (P θ).real {ω | θ ∈ C (τ ω) ω}) :=
  ⟨measureReal_forall_mem_ge_of_isConfidenceSequence hCS θ,
   measureReal_forall_pos_mem_ge_of_isConfidenceSequence hCS θ,
   fun τ ↦ measureReal_stoppedValue_mem_ge_of_isConfidenceSequence hCS θ τ,
   fun _ hfin ↦ measureReal_stoppedValue_mem_ge_of_isConfidenceSequence_of_ae_ne_top hCS θ hfin,
   fun τ ↦ measureReal_randomTime_mem_ge_of_isConfidenceSequence hCS θ τ⟩
/-- **Direct confidence-sequence construction from test supermartingale families**. -/
theorem eProcessConfidenceSeq_anytimeCoverage_of_isTestSupermartingale
    {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {E : Θ → ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hE : ∀ θ, ProbabilityTheory.IsTestSupermartingale (E θ) ℱ (P θ)) :
    ProbabilityTheory.IsConfidenceSequence ℱ P (ProbabilityTheory.eProcessConfidenceSeq E α) α ∧
      ∀ θ : Θ,
        (1 - α ≤ (P θ).real {ω | ∀ t : ℕ, θ ∈ ProbabilityTheory.eProcessConfidenceSeq E α t ω}) ∧
        (1 - α ≤ (P θ).real {ω | ∀ t ≥ 1, θ ∈ ProbabilityTheory.eProcessConfidenceSeq E α t ω}) ∧
        (∀ τ : Ω → WithTop ℕ, 1 - α ≤ (P θ).real {ω | τ ω ≠ ⊤ →
          θ ∈ MeasureTheory.stoppedValue (ProbabilityTheory.eProcessConfidenceSeq E α) τ ω}) ∧
        (∀ τ : Ω → WithTop ℕ, (∀ᵐ ω ∂(P θ), τ ω ≠ ⊤) → 1 - α ≤ (P θ).real {ω | τ ω ≠ ⊤ ∧
          θ ∈ MeasureTheory.stoppedValue (ProbabilityTheory.eProcessConfidenceSeq E α) τ ω}) ∧
        (∀ τ : Ω → ℕ, 1 - α ≤
          (P θ).real {ω | θ ∈ ProbabilityTheory.eProcessConfidenceSeq E α (τ ω) ω}) :=
  let hCS := ProbabilityTheory.isConfidenceSequence_eProcessConfidenceSeq hα
    fun θ ↦ (hE θ).isEProcess
  ⟨hCS, fun θ ↦ timeUniformConfidenceSeq_anytimeCoverage_ge hCS θ⟩
/-- **Direct confidence-sequence construction from `sub-ψ` mixture families**. -/
theorem subPsiMixtureConfidenceSeq_anytimeCoverage {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)] {ψ : Θ → ℝ → ℝ} {S V : Θ → ℕ → Ω → ℝ}
    {π : Θ → Measure ℝ} [∀ θ, IsProbabilityMeasure (π θ)] {α : ℝ} (hα : 0 < α)
    (hψ : ∀ θ, Measurable (ψ θ)) (hS : ∀ θ, StronglyAdapted ℱ (S θ))
    (hV : ∀ θ, StronglyAdapted ℱ (V θ))
    (hSub : ∀ θ, IsSubPsiProcess (ψ θ) Set.univ (S θ) (V θ) ℱ (P θ)) :
    let E : Θ → ℕ → Ω → ℝ := fun θ ↦
      ProbabilityTheory.mixtureProcess (π θ) (fun lam ↦ subPsiExpProcess (ψ θ) (S θ) (V θ) lam)
    ProbabilityTheory.IsConfidenceSequence ℱ P (ProbabilityTheory.eProcessConfidenceSeq E α) α ∧
      ∀ θ : Θ,
        (1 - α ≤ (P θ).real {ω | ∀ t : ℕ, θ ∈ ProbabilityTheory.eProcessConfidenceSeq E α t ω}) ∧
        (∀ τ : Ω → WithTop ℕ, 1 - α ≤ (P θ).real {ω | τ ω ≠ ⊤ →
          θ ∈ MeasureTheory.stoppedValue (ProbabilityTheory.eProcessConfidenceSeq E α) τ ω}) :=
  let hmain := eProcessConfidenceSeq_anytimeCoverage_of_isTestSupermartingale hα
    fun θ ↦ isTestSupermartingale_subPsiMixture (π := π θ) (hψ θ) (hS θ) (hV θ) (hSub θ)
  ⟨hmain.1, fun θ ↦ ⟨(hmain.2 θ).1, (hmain.2 θ).2.2.1⟩⟩
/-- **Closed-form Gaussian-mixture anytime-valid confidence sequence** (with running intersection).
-/
theorem subGaussianMixture_confidenceSequence_anytimeCoverage
    {ℱ : Filtration ℕ mΩ} {P : ℝ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {S_obs V : ℕ → Ω → ℝ} {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hS_adp : StronglyAdapted ℱ S_obs) (hV_adp : StronglyAdapted ℱ V) (hV_nn : ∀ t ω, 0 ≤ V t ω)
    (hSub : ∀ θ : ℝ,
      IsSubPsiProcess psiSubGaussian Set.univ (fun t ω ↦ S_obs t ω - θ * V t ω) V ℱ (P θ)) :
    ProbabilityTheory.IsConfidenceSequence ℱ P (gaussianMixtureMeanCS S_obs V τ α) α ∧
      ProbabilityTheory.IsConfidenceSequence ℱ P
        (ProbabilityTheory.runningIntersection (gaussianMixtureMeanCS S_obs V τ α)) α ∧
      ∀ θ : ℝ,
        (1 - α ≤ (P θ).real {ω | ∀ t ≥ 1, θ ∈ gaussianMixtureMeanCS S_obs V τ α t ω}) ∧
        (∀ σ : Ω → WithTop ℕ, 1 - α ≤ (P θ).real {ω | σ ω ≠ ⊤ →
          θ ∈ MeasureTheory.stoppedValue (gaussianMixtureMeanCS S_obs V τ α) σ ω}) :=
  let hCS := (gaussianMixture_confidenceSequence hτ hα hS_adp hV_adp hV_nn fun θ lam ↦ by
    simpa only [← subPsiExpProcess_psiSubGaussian_eq] using hSub θ lam (Set.mem_univ lam)).1
  ⟨hCS, hCS.runningIntersection, fun θ ↦ ⟨(timeUniformConfidenceSeq_anytimeCoverage_ge hCS θ).2.1,
    (timeUniformConfidenceSeq_anytimeCoverage_ge hCS θ).2.2.1⟩⟩
/-- The two-sided stitched sub-Gamma confidence sequence centered at `S_obs t ω / V t ω`. -/
noncomputable def subGammaStitchedCS (S_obs V : ℕ → Ω → ℝ) (B α : ℝ) (t : ℕ) (ω : Ω) : Set ℝ :=
  if 0 < V t ω then
    Set.Icc (S_obs t ω / V t ω - stitchedSubgammaBoundary B (V t ω) (α / 2) / V t ω)
      (S_obs t ω / V t ω + stitchedSubgammaBoundary B (V t ω) (α / 2) / V t ω)
  else Set.univ
/-- Definitional formula for `subGammaStitchedCS`. -/
theorem subGammaStitchedCS_def (S_obs V : ℕ → Ω → ℝ) (B α : ℝ) :
    subGammaStitchedCS S_obs V B α = fun t ω ↦ if 0 < V t ω then
      Set.Icc (S_obs t ω / V t ω - stitchedSubgammaBoundary B (V t ω) (α / 2) / V t ω)
        (S_obs t ω / V t ω + stitchedSubgammaBoundary B (V t ω) (α / 2) / V t ω)
    else Set.univ := by rfl
/-- Pointwise evaluation of `subGammaStitchedCS`. -/
theorem subGammaStitchedCS_apply (S_obs V : ℕ → Ω → ℝ) (B α : ℝ) (t : ℕ) (ω : Ω) :
    subGammaStitchedCS S_obs V B α t ω = if 0 < V t ω then
      Set.Icc (S_obs t ω / V t ω - stitchedSubgammaBoundary B (V t ω) (α / 2) / V t ω)
        (S_obs t ω / V t ω + stitchedSubgammaBoundary B (V t ω) (α / 2) / V t ω)
    else Set.univ := by rfl
/-- Membership characterization for `subGammaStitchedCS`. -/
theorem mem_subGammaStitchedCS_iff {S_obs V : ℕ → Ω → ℝ} {B α : ℝ} {t : ℕ} {ω : Ω} {θ : ℝ} :
    θ ∈ subGammaStitchedCS S_obs V B α t ω ↔ (0 < V t ω →
      |S_obs t ω / V t ω - θ| ≤ stitchedSubgammaBoundary B (V t ω) (α / 2) / V t ω) := by
  rw [subGammaStitchedCS_apply]; split_ifs with hV
  · rw [Set.mem_Icc, abs_sub_le_iff]
    exact ⟨fun ⟨h1, h2⟩ _ ↦ ⟨by linarith [h1, h2], by linarith [h1, h2]⟩,
      fun h ↦ let ⟨h1, h2⟩ := h hV; ⟨by linarith [h1, h2], by linarith [h1, h2]⟩⟩
  · simp [hV]
/-- **Sub-Gamma stitched confidence sequence theorem**. -/
theorem subGammaStitched_confidenceSequence_anytimeCoverage
    {ℱ : Filtration ℕ mΩ} {P : ℝ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {S_obs V : ℕ → Ω → ℝ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hS_adp : StronglyAdapted ℱ S_obs) (hV_adp : StronglyAdapted ℱ V)
    (hSub_pos : ∀ θ : ℝ, IsSubPsiProcess (psiSubGamma B) {lam | 0 ≤ lam ∧ B * lam < 1}
      (fun t ω ↦ S_obs t ω - θ * V t ω) V ℱ (P θ))
    (hSub_neg : ∀ θ : ℝ, IsSubPsiProcess (psiSubGamma B) {lam | 0 ≤ lam ∧ B * lam < 1}
      (fun t ω ↦ -(S_obs t ω - θ * V t ω)) V ℱ (P θ)) :
    ProbabilityTheory.IsConfidenceSequence ℱ P (subGammaStitchedCS S_obs V B α) α ∧
      ∀ θ : ℝ,
        (1 - α ≤ (P θ).real {ω | ∀ t ≥ 1, θ ∈ subGammaStitchedCS S_obs V B α t ω}) ∧
        (∀ σ : Ω → WithTop ℕ, 1 - α ≤ (P θ).real {ω | σ ω ≠ ⊤ →
          θ ∈ MeasureTheory.stoppedValue (subGammaStitchedCS S_obs V B α) σ ω}) := by
  have hCS : ProbabilityTheory.IsConfidenceSequence ℱ P (subGammaStitchedCS S_obs V B α) α := by
    refine ⟨fun θ t ↦ ?_, fun θ ↦ ?_⟩
    · have hmeas_V := (hV_adp t).measurable
      have hml : Measurable[ℱ t] (fun ω ↦ stitchedLog (V t ω) (α / 2)) := by
        simp_rw [stitchedLog_def]
        exact (Real.measurable_log.comp (Real.measurable_log.comp
          (measurable_const.mul (hmeas_V.max measurable_const)))).add measurable_const
      have hmb : Measurable[ℱ t] (fun ω ↦ stitchedSubgammaBoundary B (V t ω) (α / 2)) := by
        simp_rw [stitchedSubgammaBoundary_def, stitchedSubgaussianBoundary_def]
        exact (measurable_const.mul ((hmeas_V.max measurable_const).mul hml).sqrt).add
          (measurable_const.mul hml)
      rw [show {ω | θ ∈ subGammaStitchedCS S_obs V B α t ω} = {ω | 0 < V t ω}ᶜ ∪
        {ω | |S_obs t ω / V t ω - θ| ≤ stitchedSubgammaBoundary B (V t ω) (α / 2) / V t ω} by
          ext ω; simp only [Set.mem_ofPred_eq, mem_subGammaStitchedCS_iff, Set.mem_union,
            Set.mem_compl_iff, imp_iff_not_or]]
      exact (measurableSet_lt measurable_const hmeas_V).compl.union (measurableSet_le
        (continuous_abs.measurable.comp (((hS_adp t).measurable.div hmeas_V).sub measurable_const))
        (hmb.div hmeas_V))
    · refine le_trans (measureReal_mono (s₂ := {ω | ∃ t : ℕ,
        stitchedSubgammaBoundary B (V t ω) (α / 2) ≤ |S_obs t ω - θ * V t ω|}) fun ω ⟨t, ht⟩ ↦ ?_)
        (measureReal_exists_abs_ge_stitchedSubgammaBoundary_le (ℱ := ℱ) (P := P θ)
          (S := fun t ω ↦ S_obs t ω - θ * V t ω) (V := V) hB hα
          (fun lam hlam hBlam ↦ by simpa only [subPsiExpProcess_def, psiSubGamma_apply] using
            (hSub_pos θ lam ⟨hlam, hBlam⟩).isEProcess)
          (fun lam hlam hBlam ↦ by simpa only [subPsiExpProcess_def, psiSubGamma_apply] using
            (hSub_neg θ lam ⟨hlam, hBlam⟩).isEProcess))
      change θ ∉ subGammaStitchedCS S_obs V B α t ω at ht
      rw [mem_subGammaStitchedCS_iff, not_imp, not_le] at ht
      have h_abs : |S_obs t ω / V t ω - θ| * V t ω = |S_obs t ω - θ * V t ω| := by
        conv_lhs => rhs; rw [← abs_of_pos ht.1]
        rw [← abs_mul, sub_mul, div_mul_cancel₀ _ ht.1.ne']
      have hmul := (mul_lt_mul_of_pos_right ht.2 ht.1).le
      rw [div_mul_cancel₀ _ ht.1.ne', h_abs] at hmul; exact ⟨t, hmul⟩
  exact ⟨hCS, fun θ ↦ ⟨(timeUniformConfidenceSeq_anytimeCoverage_ge hCS θ).2.1,
    (timeUniformConfidenceSeq_anytimeCoverage_ge hCS θ).2.2.1⟩⟩
end VilleAndConfidenceSequences

/-! ### Section 4: Geometric epoch-stitching boundary and LIL rate -/

section EpochStitching
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- Normalization constant `ζ(s) = ∑' k : ℕ, ((k : ℝ) + 1) ^ (-s)` for `s > 1`. -/
noncomputable def epochZeta (s : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-s)
/-- Definitional expansion of `epochZeta`. -/
theorem epochZeta_def (s : ℝ) : epochZeta s = ∑' k : ℕ, ((k : ℝ) + 1) ^ (-s) := by rfl
private lemma summable_nat_add_one_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-s) := by
  refine ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)).congr fun k ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
/-- For `1 < s`, `1 < epochZeta s`. -/
theorem epochZeta_gt_one {s : ℝ} (hs : 1 < s) : 1 < epochZeta s := by
  have hle : ∑ k ∈ Finset.range 2, ((k : ℝ) + 1) ^ (-s) ≤ epochZeta s :=
    (summable_nat_add_one_rpow_neg hs).sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  rw [show ∑ k ∈ Finset.range 2, ((k : ℝ) + 1) ^ (-s) = 1 + (2 : ℝ) ^ (-s) by
    simp [Finset.sum_range_succ]; norm_num] at hle
  linarith [Real.rpow_pos_of_pos zero_lt_two (-s)]
/-- For `1 < s`, `0 < epochZeta s`. -/
theorem epochZeta_pos {s : ℝ} (hs : 1 < s) : 0 < epochZeta s :=
  zero_lt_one.trans (epochZeta_gt_one hs)
/-- Normalized polynomial epoch weight `w_k = ((k + 1) ^ (-s)) / ζ(s)`. -/
noncomputable def epochStitchingWeight (s : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-s) / epochZeta s
/-- Definitional expansion of `epochStitchingWeight`. -/
theorem epochStitchingWeight_def (s : ℝ) (k : ℕ) :
    epochStitchingWeight s k = ((k : ℝ) + 1) ^ (-s) / epochZeta s := by rfl
/-- Each epoch weight is strictly positive when `1 < s`. -/
theorem epochStitchingWeight_pos {s : ℝ} (hs : 1 < s) (k : ℕ) : 0 < epochStitchingWeight s k :=
  div_pos (Real.rpow_pos_of_pos (by positivity) _) (epochZeta_pos hs)
/-- Summability of `epochStitchingWeight s` for `1 < s`. -/
theorem epochStitchingWeight_summable {s : ℝ} (hs : 1 < s) : Summable (epochStitchingWeight s) :=
  (summable_nat_add_one_rpow_neg hs).div_const (epochZeta s)
/-- The epoch weights sum to `1` for `1 < s`. -/
theorem tsum_epochStitchingWeight {s : ℝ} (hs : 1 < s) :
    ∑' k : ℕ, epochStitchingWeight s k = 1 := by
  simp only [epochStitchingWeight_def, tsum_div_const, ← epochZeta_def]
  exact div_self (epochZeta_pos hs).ne'
/-- Iterated-logarithm term `s * log (log (η * max v 1)) + log (ζ(s) / (α * (log η) ^ s))`. -/
noncomputable def epochStitchingLog (η s v α : ℝ) : ℝ :=
  s * Real.log (Real.log (η * max v 1)) + Real.log (epochZeta s / (α * (Real.log η) ^ s))
/-- Definitional expansion of `epochStitchingLog`. -/
theorem epochStitchingLog_def (η s v α : ℝ) : epochStitchingLog η s v α =
    s * Real.log (Real.log (η * max v 1)) + Real.log (epochZeta s / (α * (Real.log η) ^ s)) := by
  rfl
private lemma epochStitchingLog_eq_log_ratio {η s v α : ℝ} (hη : 1 < η) (hs : 1 < s) (hα : 0 < α) :
    epochStitchingLog η s v α =
      Real.log (epochZeta s * (Real.log (η * max v 1) / Real.log η) ^ s / α) := by
  have hlogη : 0 < Real.log η := Real.log_pos hη
  have hlog_v : 0 < Real.log (η * max v 1) := hlogη.trans_le (Real.log_le_log (zero_lt_one.trans hη)
    (le_mul_of_one_le_right (zero_lt_one.trans hη).le (le_max_right v 1)))
  rw [Real.div_rpow hlog_v.le hlogη.le, show epochZeta s * ((Real.log (η * max v 1)) ^ s /
      (Real.log η) ^ s) / α = (Real.log (η * max v 1)) ^ s *
        (epochZeta s / (α * (Real.log η) ^ s)) by ring,
    Real.log_mul (Real.rpow_pos_of_pos hlog_v s).ne'
      (div_pos (epochZeta_pos hs) (mul_pos hα (Real.rpow_pos_of_pos hlogη s))).ne',
    Real.log_rpow hlog_v, epochStitchingLog_def]
private lemma epoch_log_k_gt_one {s α : ℝ} (hs : 1 < s) (hα : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    1 < epochZeta s * ((k : ℝ) + 1) ^ s / α := by
  have hk : 1 ≤ ((k : ℝ) + 1) ^ s :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (zero_le_one.trans hs.le)
  have h1 : 1 < epochZeta s * ((k : ℝ) + 1) ^ s := by nlinarith [epochZeta_gt_one hs]
  nlinarith [mul_le_mul_of_nonneg_left ((one_le_div hα).mpr hα1) (by positivity :
    0 ≤ epochZeta s * ((k : ℝ) + 1) ^ s), show epochZeta s * ((k : ℝ) + 1) ^ s * (1 / α) =
    epochZeta s * ((k : ℝ) + 1) ^ s / α by ring]
/-- For `η > 1`, `s > 1`, and `0 < α ≤ 1`, `epochStitchingLog η s v α > 0`. -/
theorem epochStitchingLog_pos {η s v α : ℝ} (hη : 1 < η) (hs : 1 < s) (hα : 0 < α)
    (hα1 : α ≤ 1) : 0 < epochStitchingLog η s v α := by
  rw [epochStitchingLog_eq_log_ratio hη hs hα]; refine Real.log_pos ?_
  have hrpow : 1 ≤ (Real.log (η * max v 1) / Real.log η) ^ s := Real.one_le_rpow
    ((one_le_div (Real.log_pos hη)).mpr <| Real.log_le_log (zero_lt_one.trans hη)
      (le_mul_of_one_le_right (zero_lt_one.trans hη).le (le_max_right v 1)))
    (zero_le_one.trans hs.le)
  have h1 : 1 < epochZeta s * (Real.log (η * max v 1) / Real.log η) ^ s := by
    nlinarith [epochZeta_gt_one hs]
  nlinarith [mul_le_mul_of_nonneg_left ((one_le_div hα).mpr hα1) (by positivity :
    0 ≤ epochZeta s * (Real.log (η * max v 1) / Real.log η) ^ s),
    show epochZeta s * (Real.log (η * max v 1) / Real.log η) ^ s * (1 / α) =
      epochZeta s * (Real.log (η * max v 1) / Real.log η) ^ s / α by ring]
/-- `epochStitchingLog` is monotone in `v` when `η > 1` and `s ≥ 0`. -/
theorem epochStitchingLog_mono_v {η s v₁ v₂ α : ℝ} (hη : 1 < η) (hs : 0 ≤ s) (hv : v₁ ≤ v₂) :
    epochStitchingLog η s v₁ α ≤ epochStitchingLog η s v₂ α := by
  simp only [epochStitchingLog_def, add_le_add_iff_right]
  have hlog_pos : 0 < Real.log (η * max v₁ 1) := (Real.log_pos hη).trans_le <| Real.log_le_log
    (zero_lt_one.trans hη) (le_mul_of_one_le_right (zero_lt_one.trans hη).le (le_max_right v₁ 1))
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hlog_pos (Real.log_le_log
    (mul_pos (zero_lt_one.trans hη) (lt_of_lt_of_le zero_lt_one (le_max_right v₁ 1)))
    (mul_le_mul_of_nonneg_left (max_le_max_right 1 hv) (zero_lt_one.trans hη).le))) hs
/-- `epochStitchingLog` is antitone in `α` on `(0, ∞)`. -/
theorem epochStitchingLog_antitone_alpha {η s v α₁ α₂ : ℝ} (hη : 1 < η) (hs : 1 < s)
    (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) : epochStitchingLog η s v α₂ ≤ epochStitchingLog η s v α₁ := by
  simp only [epochStitchingLog_def, add_le_add_iff_left]
  exact Real.log_le_log (div_pos (epochZeta_pos hs)
      (mul_pos (hα₁.trans_le hα) (Real.rpow_pos_of_pos (Real.log_pos hη) s)))
    (div_le_div_of_nonneg_left (epochZeta_pos hs).le
      (mul_pos hα₁ (Real.rpow_pos_of_pos (Real.log_pos hη) s))
      (mul_le_mul_of_nonneg_right hα (Real.rpow_nonneg (Real.log_pos hη).le s)))
/-- General polynomial epoch-stitching sub-Gaussian boundary for ratio `η > 1`, exponent `s > 1`.
-/
noncomputable def epochStitchingBoundary (η s v α : ℝ) : ℝ :=
  ((η ^ (1 / 4 : ℝ) + η ^ (-(1 / 4 : ℝ))) / Real.sqrt 2) *
    Real.sqrt (max v 1 * epochStitchingLog η s v α)
/-- Definitional expansion of `epochStitchingBoundary`. -/
theorem epochStitchingBoundary_def (η s v α : ℝ) : epochStitchingBoundary η s v α =
    ((η ^ (1 / 4 : ℝ) + η ^ (-(1 / 4 : ℝ))) / Real.sqrt 2) *
      Real.sqrt (max v 1 * epochStitchingLog η s v α) := by rfl
/-- `epochStitchingBoundary` is nonnegative whenever `0 ≤ η`. -/
theorem epochStitchingBoundary_nonneg {η : ℝ} (hη : 0 ≤ η) (s v α : ℝ) :
    0 ≤ epochStitchingBoundary η s v α := by
  rw [epochStitchingBoundary_def]
  have := Real.rpow_nonneg hη (1 / 4 : ℝ); have := Real.rpow_nonneg hη (-(1 / 4 : ℝ)); positivity
/-- For `η > 1`, `s > 1`, and `0 < α ≤ 1`, `epochStitchingBoundary η s v α` is strictly positive. -/
theorem epochStitchingBoundary_pos {η s v α : ℝ} (hη : 1 < η) (hs : 1 < s) (hα : 0 < α)
    (hα1 : α ≤ 1) : 0 < epochStitchingBoundary η s v α := by
  rw [epochStitchingBoundary_def]
  have := Real.rpow_pos_of_pos (zero_lt_one.trans hη) (1 / 4 : ℝ)
  have := Real.rpow_pos_of_pos (zero_lt_one.trans hη) (-(1 / 4 : ℝ))
  have := lt_of_lt_of_le zero_lt_one (le_max_right v 1)
  have := epochStitchingLog_pos (v := v) hη hs hα hα1; positivity
/-- The general polynomial epoch-stitching sub-Gamma boundary with scale `B`. -/
noncomputable def subPsiStitchedBound (B η s v α : ℝ) : ℝ :=
  epochStitchingBoundary η s v α + B * epochStitchingLog η s v α
/-- Definitional expansion of `subPsiStitchedBound`. -/
theorem subPsiStitchedBound_def (B η s v α : ℝ) : subPsiStitchedBound B η s v α =
    epochStitchingBoundary η s v α + B * epochStitchingLog η s v α := by rfl
/-- At `B = 0`, `subPsiStitchedBound` reduces to `epochStitchingBoundary`. -/
@[simp] theorem subPsiStitchedBound_zero_left (η s v α : ℝ) :
    subPsiStitchedBound 0 η s v α = epochStitchingBoundary η s v α := by
  simp [subPsiStitchedBound_def]
/-- Optimal sub-Gaussian tilt parameter on epoch `[η ^ k, η ^ (k + 1)]`. -/
noncomputable def epochStitchingOptimalTilt (η s α : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log (epochZeta s * ((k : ℝ) + 1) ^ s / α) / η ^ ((k : ℝ) + 1 / 2))
/-- Definitional expansion of `epochStitchingOptimalTilt`. -/
theorem epochStitchingOptimalTilt_def (η s α : ℝ) (k : ℕ) : epochStitchingOptimalTilt η s α k =
    Real.sqrt (2 * Real.log (epochZeta s * ((k : ℝ) + 1) ^ s / α) / η ^ ((k : ℝ) + 1 / 2)) := by
  rfl
/-- For `η > 1`, `s > 1`, and `0 < α ≤ 1`, `epochStitchingOptimalTilt` is strictly positive. -/
theorem epochStitchingOptimalTilt_pos {η s α : ℝ} (hη : 1 < η) (hs : 1 < s) (hα : 0 < α)
    (hα1 : α ≤ 1) (k : ℕ) : 0 < epochStitchingOptimalTilt η s α k := by
  rw [epochStitchingOptimalTilt_def, Real.sqrt_pos]
  exact div_pos (mul_pos zero_lt_two (Real.log_pos (epoch_log_k_gt_one hs hα hα1 k)))
    (Real.rpow_pos_of_pos (zero_lt_one.trans hη) _)
private lemma epoch_log_le_epochStitchingLog {η s v α : ℝ} {k : ℕ} (hη : 1 < η) (hs : 1 < s)
    (hα : 0 < α) (hl : η ^ k ≤ max v 1) :
    Real.log (epochZeta s * ((k : ℝ) + 1) ^ s / α) ≤ epochStitchingLog η s v α := by
  rw [epochStitchingLog_eq_log_ratio hη hs hα]
  have hlog_pow : Real.log (η ^ (k + 1)) ≤ Real.log (η * max v 1) :=
    Real.log_le_log (pow_pos (zero_lt_one.trans hη) (k + 1))
      (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hl (zero_lt_one.trans hη).le)
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog_pow
  exact Real.log_le_log (div_pos (mul_pos (epochZeta_pos hs)
    (Real.rpow_pos_of_pos (by positivity) s)) hα) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        ((le_div_iff₀ (Real.log_pos hη)).mpr hlog_pow) (zero_le_one.trans hs.le))
        (epochZeta_pos hs).le) hα.le)
private lemma epoch_sqrt_sum_le {η v : ℝ} {k : ℕ} (hη : 1 < η) (hl1 : η ^ k ≤ v)
    (hl2 : v ≤ η ^ (k + 1)) : let m : ℝ := η ^ ((k : ℝ) + 1 / 2)
    Real.sqrt (m / v) + Real.sqrt (v / m) ≤ η ^ (1 / 4 : ℝ) + η ^ (-(1 / 4 : ℝ)) := by
  intro m; have hη_pos : 0 < η := zero_lt_one.trans hη
  have hv_pos : 0 < v := lt_of_lt_of_le (pow_pos hη_pos k) hl1
  have hm_pos : 0 < m := Real.rpow_pos_of_pos hη_pos _
  have hm_eq : m = η ^ k * Real.sqrt η := by
    dsimp only [m]; rw [Real.rpow_add hη_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have ha_pos : 0 < η ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hη_pos _
  have ha_sq : (η ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt η := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hη_pos.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have ha_inv : (η ^ (1 / 4 : ℝ))⁻¹ = η ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_neg hη_pos.le]
  let u : ℝ := Real.sqrt (v / m); have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hv_pos hm_pos)
  have hu_lo : η ^ (-(1 / 4 : ℝ)) ≤ u :=
    le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) hu_pos.le (by
      rw [Real.sq_sqrt (div_nonneg hv_pos.le hm_pos.le), ← ha_inv, inv_pow, ha_sq, hm_eq,
        inv_eq_one_div, ← mul_div_mul_left 1 (Real.sqrt η) (pow_pos hη_pos k).ne', mul_one]
      exact div_le_div_of_nonneg_right hl1 (by positivity))
  have hu_hi : u ≤ η ^ (1 / 4 : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) ha_pos.le (by
      rw [Real.sq_sqrt (div_nonneg hv_pos.le hm_pos.le), ha_sq, hm_eq,
        div_le_iff₀ (by positivity), mul_left_comm, Real.mul_self_sqrt hη_pos.le, ← pow_succ]
      exact hl2)
  have hdiff : η ^ (1 / 4 : ℝ) + η ^ (-(1 / 4 : ℝ)) - (u⁻¹ + u) =
      (η ^ (1 / 4 : ℝ) - u) * (u - η ^ (-(1 / 4 : ℝ))) / u := by
    rw [← ha_inv]; field_simp [ha_pos.ne', hu_pos.ne']; ring
  have hdiff_nn : 0 ≤ η ^ (1 / 4 : ℝ) + η ^ (-(1 / 4 : ℝ)) - (u⁻¹ + u) :=
    hdiff ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr hu_hi) (sub_nonneg.mpr hu_lo)) hu_pos.le
  rw [show Real.sqrt (m / v) = u⁻¹ by rw [← Real.sqrt_inv (v / m), inv_div]]; linarith
private lemma sqrt_mul_div_self {v L : ℝ} (hv : 0 < v) (hL : 0 ≤ L) :
    Real.sqrt (v * L) / v = Real.sqrt (L / v) := by
  calc Real.sqrt (v * L) / v = Real.sqrt (v * L) / Real.sqrt (v ^ 2) := by rw [Real.sqrt_sq hv.le]
    _ = Real.sqrt (v * L / v ^ 2) := (Real.sqrt_div (mul_nonneg hv.le hL) _).symm
    _ = Real.sqrt (L / v) := by congr 1; field_simp [hv.ne']
private lemma subGamma_epoch_slice_exp_le {B η s α v_val s_val : ℝ} {k : ℕ}
    (hB : 0 ≤ B) (hη : 1 < η) (hs : 1 < s) (hα : 0 < α) (hα1 : α ≤ 1)
    (hl1 : η ^ k ≤ max v_val 1) (hl2 : max v_val 1 ≤ η ^ (k + 1))
    (hcross : subPsiStitchedBound B η s v_val α ≤ s_val) :
    let L_k := Real.log (epochZeta s * ((k : ℝ) + 1) ^ s / α)
    let m_k := η ^ ((k : ℝ) + 1 / 2); let a_k := Real.sqrt (m_k / (2 * L_k))
    let lam_k := (a_k + B)⁻¹
    Real.exp L_k ≤
      subPsiExpProcess (psiSubGamma B) (fun _ _ ↦ s_val) (fun _ _ ↦ v_val) lam_k 0 () := by
  intro L_k m_k a_k lam_k; let v : ℝ := max v_val 1; have hη_pos : 0 < η := zero_lt_one.trans hη
  have hL_pos : 0 < L_k := Real.log_pos (epoch_log_k_gt_one hs hα hα1 k)
  have hm_pos : 0 < m_k := Real.rpow_pos_of_pos hη_pos _
  have ha_pos : 0 < a_k := Real.sqrt_pos.mpr (div_pos hm_pos (by positivity))
  have hdenom_pos : 0 < a_k + B := by linarith
  have hlam_pos : 0 < lam_k := inv_pos.mpr hdenom_pos
  have hBlam_lt : B * lam_k < 1 := by dsimp only [lam_k]; rw [mul_inv_lt_iff₀ hdenom_pos]; linarith
  have h1Blam : 1 - B * lam_k = a_k * lam_k := by
    dsimp only [lam_k]; field_simp [hdenom_pos.ne']; ring
  have hv_pos : 0 < v := lt_of_lt_of_le (pow_pos hη_pos k) hl1
  have hL_le := epoch_log_le_epochStitchingLog hη hs hα hl1
  have ha_sq : a_k ^ 2 = m_k / (2 * L_k) := Real.sq_sqrt (div_nonneg hm_pos.le (by positivity))
  have hquad_id : lam_k / (2 * (1 - B * lam_k)) = Real.sqrt (L_k / (2 * m_k)) := by
    rw [h1Blam, show lam_k / (2 * (a_k * lam_k)) = (2 * a_k)⁻¹ by
      field_simp [lam_k, hdenom_pos.ne', ha_pos.ne'], eq_comm,
      Real.sqrt_eq_iff_eq_sq (div_nonneg hL_pos.le (by positivity)) (by positivity),
      inv_pow, show (2 * a_k) ^ 2 = 4 * a_k ^ 2 by ring, ha_sq]
    field_simp [hm_pos.ne', hL_pos.ne']; ring
  have hlin_id : L_k / lam_k = Real.sqrt (L_k * m_k / 2) + L_k * B := by
    rw [div_eq_mul_inv, show lam_k⁻¹ = a_k + B from inv_inv (a_k + B), mul_add]
    congr 1; rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, ha_sq]
    field_simp [hL_pos.ne']
  have hgauss_le : Real.sqrt (L_k * m_k / 2) + Real.sqrt (L_k / (2 * m_k)) * v ≤
      epochStitchingBoundary η s v_val α := by
    rw [show Real.sqrt (L_k * m_k / 2) = Real.sqrt (L_k * v / 2) * Real.sqrt (m_k / v) by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hv_pos.ne'],
      show Real.sqrt (L_k / (2 * m_k)) * v = Real.sqrt (L_k * v / 2) * Real.sqrt (v / m_k) by
      conv_lhs => rhs; rw [← Real.sqrt_sq hv_pos.le]
      rw [← Real.sqrt_mul (by positivity),
        show L_k / (2 * m_k) * v ^ 2 = L_k * v / 2 * (v / m_k) by field_simp [hm_pos.ne'],
        Real.sqrt_mul (by positivity)], ← mul_add]
    have hc_nn : 0 ≤ η ^ (1 / 4 : ℝ) + η ^ (-(1 / 4 : ℝ)) := by positivity
    refine (mul_le_mul_of_nonneg_left (epoch_sqrt_sum_le hη hl1 hl2)
      (Real.sqrt_nonneg _)).trans ?_
    rw [show Real.sqrt (L_k * v / 2) = Real.sqrt (v * L_k) / Real.sqrt 2 by
      rw [← Real.sqrt_div (by positivity)]; congr 1; ring, epochStitchingBoundary_def,
      show Real.sqrt (v * L_k) / Real.sqrt 2 * (η ^ (1 / 4 : ℝ) + η ^ (-(1 / 4 : ℝ))) =
        (η ^ (1 / 4 : ℝ) + η ^ (-(1 / 4 : ℝ))) / Real.sqrt 2 * Real.sqrt (v * L_k) by ring]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hL_le hv_pos.le)) (div_nonneg hc_nn (Real.sqrt_nonneg 2))
  have hsplit_le : L_k / lam_k + (lam_k / (2 * (1 - B * lam_k))) * v ≤ s_val := by
    rw [hlin_id, hquad_id]; rw [subPsiStitchedBound_def] at hcross
    linarith [mul_le_mul_of_nonneg_right hL_le hB]
  have hexp_le : L_k ≤ lam_k * s_val - psiSubGamma B lam_k * v_val := by
    have hmul := mul_le_mul_of_nonneg_left hsplit_le hlam_pos.le
    rw [show lam_k * (L_k / lam_k + (lam_k / (2 * (1 - B * lam_k))) * v) =
        L_k + (lam_k ^ 2 / (2 * (1 - B * lam_k))) * v by field_simp [hlam_pos.ne']] at hmul
    have hcoef_nn : 0 ≤ lam_k ^ 2 / (2 * (1 - B * lam_k)) :=
      div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sub_pos.mpr hBlam_lt).le)
    rw [psiSubGamma_apply]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left v_val 1 : v_val ≤ v) hcoef_nn]
  simpa only [subPsiExpProcess_apply] using Real.exp_le_exp.mpr hexp_le
/-- **General geometric epoch-stitching union bound** (Howard–Ramdas–McAuliffe–Sekhon, 2020/2021).
-/
theorem measureReal_exists_ge_stitched_le {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {S V : ℕ → Ω → ℝ} {B η s α : ℝ} (hB : 0 ≤ B) (hη : 1 < η)
    (hs : 1 < s) (hα : 0 < α)
    (hSub : IsSubPsiProcess (psiSubGamma B) {lam | 0 ≤ lam ∧ B * lam < 1} S V ℱ P) :
    P.real {ω | ∃ t : ℕ, subPsiStitchedBound B η s (V t ω) α ≤ S t ω} ≤ α := by
  by_cases hα1 : 1 ≤ α
  · exact measureReal_le_one.trans hα1
  have hα_le : α ≤ 1 := (lt_of_not_ge hα1).le
  let L : ℕ → ℝ := fun k ↦ Real.log (epochZeta s * ((k : ℝ) + 1) ^ s / α)
  let m : ℕ → ℝ := fun k ↦ η ^ ((k : ℝ) + 1 / 2)
  let a : ℕ → ℝ := fun k ↦ Real.sqrt (m k / (2 * L k)); let lam : ℕ → ℝ := fun k ↦ (a k + B)⁻¹
  let A : ℕ → Set Ω := fun k ↦ {ω | ∃ t : ℕ, η ^ k ≤ max (V t ω) 1 ∧
    max (V t ω) 1 ≤ η ^ (k + 1) ∧ subPsiStitchedBound B η s (V t ω) α ≤ S t ω}
  have h_union : {ω | ∃ t : ℕ, subPsiStitchedBound B η s (V t ω) α ≤ S t ω} ⊆ ⋃ k : ℕ, A k := by
    rintro ω ⟨t, ht⟩; let v : ℝ := max (V t ω) 1; have hv1 : (1 : ℝ) ≤ v := le_max_right (V t ω) 1
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt v hη
    let k₀ := Nat.find (⟨N, hN⟩ : ∃ n : ℕ, v < η ^ n)
    have hk_spec : v < η ^ k₀ := Nat.find_spec (⟨N, hN⟩ : ∃ n : ℕ, v < η ^ n)
    have hk_ne : k₀ ≠ 0 := fun hk0 ↦ by rw [hk0, pow_zero] at hk_spec; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    exact Set.mem_iUnion.mpr ⟨k, t, not_lt.mp (Nat.find_min (⟨N, hN⟩ : ∃ n : ℕ, v < η ^ n)
      (by omega)), (by simpa [hk] using hk_spec : v < η ^ (k + 1)).le, ht⟩
  have h_slice : ∀ k : ℕ, P (A k) ≤ ENNReal.ofReal (α * epochStitchingWeight s k) := fun k ↦ by
    have hLk_pos := Real.log_pos (epoch_log_k_gt_one hs hα hα_le k)
    have hm_pos := Real.rpow_pos_of_pos (zero_lt_one.trans hη) ((k : ℝ) + 1 / 2)
    have ha_pos : 0 < a k := Real.sqrt_pos.mpr (div_pos hm_pos (mul_pos zero_lt_two hLk_pos))
    have hlam_nn : 0 ≤ lam k := (inv_pos.mpr (by linarith)).le
    have hBlam : B * lam k < 1 := by dsimp only [lam]; rw [mul_inv_lt_iff₀ (by linarith)]; linarith
    have hville := ((hSub (lam k) ⟨hlam_nn, hBlam⟩).isEProcess).measure_exists_ge_le
      (Real.exp_pos (L k))
    rw [show 1 / Real.exp (L k) = α * epochStitchingWeight s k by
      rw [one_div, ← Real.exp_neg, Real.exp_neg, Real.exp_log (div_pos
        (mul_pos (epochZeta_pos hs) (Real.rpow_pos_of_pos (by positivity) s)) hα),
        epochStitchingWeight_def, Real.rpow_neg (by positivity)]
      field_simp [(epochZeta_pos hs).ne', hα.ne']] at hville
    refine (measure_mono ?_).trans hville
    rintro ω ⟨t, hl1, hl2, hcross⟩
    exact ⟨t, by simpa only [subPsiExpProcess_apply] using
      subGamma_epoch_slice_exp_le hB hη hs hα hα_le hl1 hl2 hcross⟩
  have hP_le : P {ω | ∃ t : ℕ, subPsiStitchedBound B η s (V t ω) α ≤ S t ω} ≤
      ENNReal.ofReal α := (measure_mono h_union).trans <| (measure_iUnion_le _).trans <|
    (tsum_le_tsum h_slice).trans <| ENNReal.tsum_eq_iSup_nat.trans_le <| iSup_le fun N ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg hα.le (epochStitchingWeight_pos hs k).le]
      refine ENNReal.ofReal_le_ofReal ?_; rw [← Finset.mul_sum]
      calc α * ∑ k ∈ Finset.range N, epochStitchingWeight s k
          ≤ α * ∑' k : ℕ, epochStitchingWeight s k :=
            mul_le_mul_of_nonneg_left ((epochStitchingWeight_summable hs).sum_le_tsum
              (Finset.range N) fun k _ ↦ (epochStitchingWeight_pos hs k).le) hα.le
        _ = α := by rw [tsum_epochStitchingWeight hs, mul_one]
  rw [measureReal_def]
  simpa only [ENNReal.toReal_ofReal hα.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le
/-- **Sub-Gaussian geometric epoch-stitching union bound** using optimal epoch tilts. -/
theorem measureReal_exists_ge_epochStitchingBoundary_le
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {S V : ℕ → Ω → ℝ} {η s α : ℝ} (hη : 1 < η) (hs : 1 < s) (hα : 0 < α)
    (hSub : IsSubPsiProcess psiSubGaussian (Set.Ioi 0) S V ℱ P) :
    P.real {ω | ∃ t : ℕ, epochStitchingBoundary η s (V t ω) α ≤ S t ω} ≤ α := by
  have hSubG : IsSubPsiProcess (psiSubGamma 0) {lam | 0 ≤ lam ∧ 0 * lam < 1} S V ℱ P := by
    intro lam ⟨hlam, _⟩
    rcases eq_or_lt_of_le hlam with rfl | hlt
    · simpa only [show subPsiExpProcess (psiSubGamma 0) S V 0 = 1 by
        ext n ω; simp [subPsiExpProcess_apply]] using
        ProbabilityTheory.isTestSupermartingale_one ℱ P
    · convert hSub lam hlt using 1; ext n ω; simp [subPsiExpProcess_apply]
  simpa only [subPsiStitchedBound_zero_left] using
    measureReal_exists_ge_stitched_le (B := 0) le_rfl hη hs hα hSubG
private lemma tendsto_sqrt_log_add_const_div_atTop (c : ℝ) :
    Tendsto (fun v : ℝ ↦ Real.sqrt ((Real.log v + c) / v)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun v : ℝ ↦ Real.log v / v) atTop (𝓝 0) := by
    simpa [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  have hsum : Tendsto (fun v : ℝ ↦ (Real.log v + c) / v) atTop (𝓝 0) := by
    have hc := tendsto_inv_atTop_zero.const_mul c; rw [mul_zero] at hc
    simpa [show (fun v : ℝ ↦ (Real.log v + c) / v) = fun v ↦ Real.log v / v + c * v⁻¹ by
      ext v; ring, add_zero] using h1.add hc
  simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsum
private lemma log_log_mul_le {a v : ℝ} (ha : 1 ≤ a) (hv : 2 ≤ v) (hva : a ≤ v) :
    Real.log (Real.log (a * v)) ≤ Real.log 2 + Real.log (Real.log v) := by
  have hv_pos : 0 < v := by linarith
  have hlogv : 0 < Real.log v := (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two hv)
  have hlogav : 0 < Real.log (a * v) := by
    rw [Real.log_mul (by linarith) hv_pos.ne']; linarith [Real.log_nonneg ha]
  refine (Real.log_le_log hlogav (by
    rw [Real.log_mul (by linarith) hv_pos.ne']
    linarith [Real.log_le_log (by linarith) hva])).trans_eq (Real.log_mul two_ne_zero hlogv.ne')
/-- **Iterated-logarithm boundary and half-width rate** for `stitchedSubgaussianBoundary`:
explicit non-asymptotic LIL bounds (`v ≥ 1`), `=O[atTop]` bounds against both
`√(v * (log log (2 v) + log (1/α)))` and `√(v * log log v)`, and vanishing relative half-width
`stitchedSubgaussianBoundary v (α / 2) / v → 0`. -/
theorem stitchingBoundary_iteratedLogWidth_rate {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (∀ {v : ℝ}, 1 ≤ v → stitchedSubgaussianBoundary v (α / 2) ≤
      (17 / 10 : ℝ) * Real.sqrt (v * (Real.log (Real.log (2 * v)) + Real.log (1 / α) + 3))) ∧
    (∀ {v : ℝ}, 1 ≤ v → stitchedSubgaussianBoundary v (α / 2) / v ≤
      (17 / 10 : ℝ) * Real.sqrt ((Real.log (Real.log (2 * v)) + Real.log (1 / α) + 3) / v)) ∧
    ((fun v : ℝ ↦ stitchedSubgaussianBoundary v (α / 2)) =O[atTop]
      fun v : ℝ ↦ Real.sqrt (v * (Real.log (Real.log (2 * v)) + Real.log (1 / α)))) ∧
    ((fun v : ℝ ↦ stitchedSubgaussianBoundary v (α / 2)) =O[atTop]
      fun v : ℝ ↦ Real.sqrt (v * Real.log (Real.log v))) ∧
    Tendsto (fun v : ℝ ↦ stitchedSubgaussianBoundary v (α / 2) / v) atTop (𝓝 0) := by
  have h1 := fun {v : ℝ} (hv : 1 ≤ v) ↦ stitchedSubgaussianBoundary_lil_le hv hα hα1
  have h2 := fun {v : ℝ} (hv : 1 ≤ v) ↦ stitchedLILConfidenceSeq_radius_lil_le hv hα hα1
  have hlog_alpha : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα1)
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hll2 := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two))
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h3 : (fun v : ℝ ↦ stitchedSubgaussianBoundary v (α / 2)) =O[atTop]
      fun v : ℝ ↦ Real.sqrt (v * (Real.log (Real.log (2 * v)) + Real.log (1 / α))) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨17 / 5, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), hll2.eventually_ge_atTop (1 : ℝ)] with v hv1 hll_ge
    simp only [Function.comp_def, id_eq] at hll_ge
    rw [Real.norm_eq_abs, abs_of_nonneg (stitchedSubgaussianBoundary_nonneg v (α / 2)),
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h4v : v * (Real.log (Real.log (2 * v)) + Real.log (1 / α) + 3) ≤
        4 * (v * (Real.log (Real.log (2 * v)) + Real.log (1 / α))) := by nlinarith
    have hsq := (Real.sqrt_le_sqrt h4v).trans_eq (by rw [Real.sqrt_mul (by norm_num), hsqrt4])
    linarith [h1 hv1]
  have h4 : (fun v : ℝ ↦ stitchedSubgaussianBoundary v (α / 2)) =O[atTop]
      fun v : ℝ ↦ Real.sqrt (v * Real.log (Real.log v)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨17 / 5, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ),
        hll.eventually_ge_atTop (Real.log 2 + Real.log (1 / α) + 3)] with v hv2 hll_ge
    simp only [Function.comp_def] at hll_ge
    rw [Real.norm_eq_abs, abs_of_nonneg (stitchedSubgaussianBoundary_nonneg v (α / 2)),
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hlog2v_le := log_log_mul_le one_le_two hv2 hv2
    have hll_nn : 0 ≤ Real.log (Real.log v) := by linarith [Real.log_pos one_lt_two]
    have h4v : v * (Real.log (Real.log (2 * v)) + Real.log (1 / α) + 3) ≤
        4 * (v * Real.log (Real.log v)) := by nlinarith
    have hsq := (Real.sqrt_le_sqrt h4v).trans_eq (by rw [Real.sqrt_mul (by norm_num), hsqrt4])
    linarith [h1 (by linarith : (1 : ℝ) ≤ v)]
  have h5 : Tendsto (fun v : ℝ ↦ stitchedSubgaussianBoundary v (α / 2) / v) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa [mul_zero] using (tendsto_sqrt_log_add_const_div_atTop
        (Real.log 2 + Real.log (1 / α) + 3)).const_mul (17 / 10 : ℝ))
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv1
          exact div_nonneg (stitchedSubgaussianBoundary_nonneg v (α / 2)) (by linarith)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv1
    have hloglog : Real.log (Real.log (2 * v)) ≤ Real.log 2 + Real.log v :=
      (Real.log_le_sub_one_of_pos (Real.log_pos (by linarith))).trans
        (by rw [← Real.log_mul (by norm_num) (by linarith)]; linarith)
    have hlog_inv : Real.log (1 / α) = -Real.log α := by rw [one_div, Real.log_inv]
    exact (h2 hv1).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (by linarith) (by linarith))) (by norm_num))
  exact ⟨fun hv ↦ h1 hv, fun hv ↦ h2 hv, h3, h4, h5⟩
/-- **Iterated-logarithm rate for general `epochStitchingBoundary η s · α`**: `O(√(v log log v))`
and vanishing relative half-width `epochStitchingBoundary η s v α / v → 0`. -/
theorem epochStitchingBoundary_iteratedLogWidth_rate {η s α : ℝ} (hη : 1 < η) (hs : 1 < s)
    (_hα : 0 < α) : ((fun v : ℝ ↦ epochStitchingBoundary η s v α) =O[atTop]
      fun v : ℝ ↦ Real.sqrt (v * Real.log (Real.log v))) ∧
    Tendsto (fun v : ℝ ↦ epochStitchingBoundary η s v α / v) atTop (𝓝 0) := by
  let cη : ℝ := (η ^ (1 / 4 : ℝ) + η ^ (-(1 / 4 : ℝ))) / Real.sqrt 2
  let kα : ℝ := Real.log (epochZeta s / (α * (Real.log η) ^ s))
  have hη_pos : 0 < η := zero_lt_one.trans hη; have hs_pos : 0 < s := zero_lt_one.trans hs
  have hcη_nn : 0 ≤ cη :=
    div_nonneg (add_nonneg (Real.rpow_nonneg hη_pos.le _) (Real.rpow_nonneg hη_pos.le _))
      (Real.sqrt_nonneg _)
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hO : (fun v : ℝ ↦ epochStitchingBoundary η s v α) =O[atTop]
      fun v : ℝ ↦ Real.sqrt (v * Real.log (Real.log v)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨cη * Real.sqrt (2 * s), ?_⟩
    filter_upwards [eventually_ge_atTop (max η 2),
        hll.eventually_ge_atTop (max (Real.log 2) (|kα| / s + Real.log 2))] with v hv hll_ge
    simp only [Function.comp_def] at hll_ge
    have hv2 : 2 ≤ v := le_trans (le_max_right η 2) hv; have hv1 : 1 ≤ v := by linarith
    have hv_pos : 0 < v := by linarith
    have hlog_le := log_log_mul_le hη.le hv2 (le_trans (le_max_left η 2) hv)
    have hsk : |kα| + s * Real.log 2 ≤ s * Real.log (Real.log v) := by
      have h := mul_le_mul_of_nonneg_left
        (le_trans (le_max_right (Real.log 2) (|kα| / s + Real.log 2)) hll_ge) hs_pos.le
      rwa [mul_add, mul_div_cancel₀ _ hs_pos.ne'] at h
    have hsl := mul_le_mul_of_nonneg_left hlog_le hs_pos.le
    have hlog_bound : epochStitchingLog η s v α ≤ 2 * s * Real.log (Real.log v) := by
      rw [epochStitchingLog_def, max_eq_left hv1]; linarith [le_abs_self kα]
    rw [Real.norm_eq_abs, abs_of_nonneg (epochStitchingBoundary_nonneg hη_pos.le s v α),
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), epochStitchingBoundary_def,
      max_eq_left hv1]
    change cη * Real.sqrt (v * epochStitchingLog η s v α) ≤
      cη * Real.sqrt (2 * s) * Real.sqrt (v * Real.log (Real.log v))
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((mul_le_mul_of_nonneg_left hlog_bound hv_pos.le).trans_eq (by ring))) hcη_nn
  have hT : Tendsto (fun v : ℝ ↦ epochStitchingBoundary η s v α / v) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa [mul_zero] using (tendsto_sqrt_log_add_const_div_atTop
        (Real.log η + |kα| / s)).const_mul (cη * Real.sqrt s))
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with v _
          exact div_nonneg (epochStitchingBoundary_nonneg hη_pos.le s v α) (by linarith)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv1
    have hv_pos : 0 < v := by linarith
    have hlogηv_le : Real.log (Real.log (η * v)) ≤ Real.log η + Real.log v :=
      (Real.log_le_sub_one_of_pos (Real.log_pos (by nlinarith))).trans
        (by rw [← Real.log_mul hη_pos.ne' hv_pos.ne']; linarith)
    have hlog_le : epochStitchingLog η s v α ≤ s * (Real.log v + (Real.log η + |kα| / s)) := by
      rw [epochStitchingLog_def, max_eq_left hv1]
      have hk2 : s * (|kα| / s) = |kα| := mul_div_cancel₀ _ hs_pos.ne'
      nlinarith [le_abs_self kα, mul_le_mul_of_nonneg_left hlogηv_le hs_pos.le]
    rw [epochStitchingBoundary_def, max_eq_left hv1]
    change cη * Real.sqrt (v * epochStitchingLog η s v α) / v ≤
      cη * Real.sqrt s * Real.sqrt ((Real.log v + (Real.log η + |kα| / s)) / v)
    have hdiv_sq : Real.sqrt (v * epochStitchingLog η s v α) / v ≤
        Real.sqrt (s * ((Real.log v + (Real.log η + |kα| / s)) / v)) := by
      by_cases hneg : epochStitchingLog η s v α ≤ 0
      · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hv_pos.le hneg), zero_div]
        exact Real.sqrt_nonneg _
      · rw [sqrt_mul_div_self hv_pos (lt_of_not_ge hneg).le]
        exact Real.sqrt_le_sqrt <|
          (mul_le_mul_of_nonneg_right hlog_le (inv_nonneg.mpr hv_pos.le)).trans_eq (by ring)
    calc cη * Real.sqrt (v * epochStitchingLog η s v α) / v
        = cη * (Real.sqrt (v * epochStitchingLog η s v α) / v) := by ring
      _ ≤ cη * Real.sqrt s * Real.sqrt ((Real.log v + (Real.log η + |kα| / s)) / v) := by
          rw [mul_assoc, ← Real.sqrt_mul hs_pos.le]
          exact mul_le_mul_of_nonneg_left hdiv_sq hcη_nn
  exact ⟨hO, hT⟩
end EpochStitching

/-! ### Section 5: Non-degenerate infinite-horizon witnesses and sharpness -/

section Witnesses
private def iidNatFiltration (α : Type*) [mα : MeasurableSpace α] :
    Filtration ℕ (MeasurableSpace.pi (m := fun _ : ℕ ↦ mα)) where
  seq n := ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (fun ω : ℕ → α ↦ ω k) mα
  mono' _ _ hij := biSup_mono fun _ hk ↦ lt_of_lt_of_le hk hij
  le' _ := iSup₂_le fun k _ ↦ Measurable.comap_le (measurable_pi_apply k)
private lemma stronglyMeasurable_eval_iidNat {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (n : ℕ) :
    StronglyMeasurable[iidNatFiltration α (n + 1)] (fun ω : ℕ → α ↦ f (ω n)) :=
  (hf.comp ((comap_measurable (fun ω : ℕ → α ↦ ω n)).mono
    (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl) le_rfl)).stronglyMeasurable
private lemma condExp_eval_infinitePi_eq {α : Type*} [mα : MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Measurable f) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν))[fun ω : ℕ → α ↦ f (ω n) | iidNatFiltration α n]
      =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ ν)] fun _ ↦ ∫ x, f x ∂ν := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → α ↦ ω n) mα) (iidNatFiltration α n) P := by
    simpa only [iSup_singleton, Set.mem_ofPred_eq, iidNatFiltration] using indep_iSup_of_disjoint
      (fun k ↦ Measurable.comap_le (measurable_pi_apply k))
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (fun _ ↦ measurable_id)).iIndep
      (Set.disjoint_singleton_left.mpr (by simp : n ∉ {k : ℕ | k < n}))
  have hce : P[fun ω : ℕ → α ↦ f (ω n) | iidNatFiltration α n] =ᵐ[P]
      fun _ ↦ ∫ ω, f (ω n) ∂P := MeasureTheory.condExp_indep_eq
    (Measurable.comap_le (measurable_pi_apply n)) ((iidNatFiltration α).le n)
    (hf.comp (comap_measurable (fun ω : ℕ → α ↦ ω n))).stronglyMeasurable hind
  rwa [show ∫ ω, f (ω n) ∂P = ∫ x, f x ∂ν by
    rw [← Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) n,
      integral_map (measurable_pi_apply n).aemeasurable hf.aestronglyMeasurable]] at hce
private lemma infinitePi_const_ne {α : Type*} [mα : MeasurableSpace α] {ν₁ ν₂ : Measure α}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (s : Set α) (hne : ν₁ s ≠ ν₂ s) :
    Measure.infinitePi (fun _ : ℕ ↦ ν₁) ≠ Measure.infinitePi (fun _ : ℕ ↦ ν₂) := fun h ↦ by
  have h1 := congrArg (Measure.map fun ω : ℕ → α ↦ ω 0) h
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at h1
  exact hne (congrArg (fun μ : Measure α ↦ μ s) h1)
private noncomputable def radMeasure (θ : ℝ) : Measure ℝ :=
  bernoulliMeasure (θ + 1) (θ - 1) ⟨1 / 2, by norm_num⟩
private instance instIsProbabilityMeasureRad (θ : ℝ) : IsProbabilityMeasure (radMeasure θ) := by
  dsimp only [radMeasure]; infer_instance
private lemma rad_infinitePi_ne : Measure.infinitePi (fun _ : ℕ ↦ radMeasure 0) ≠
    Measure.infinitePi (fun _ : ℕ ↦ radMeasure 1) := by
  refine infinitePi_const_ne {1} (fun h ↦ ?_); dsimp only [radMeasure] at h
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) (by norm_num)
    (by norm_num), bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_singleton 1)
    (by norm_num) (by norm_num)] at h
  exact absurd (congrArg ENNReal.toReal h) (by norm_num)
private lemma isSubPsiProcess_rad (θ : ℝ) : IsSubPsiProcess psiSubGaussian Set.univ
      (fun t ω ↦ (∑ k ∈ Finset.range t, ω k) - θ * (t : ℝ)) (fun t _ ↦ (t : ℝ))
      (iidNatFiltration ℝ) (Measure.infinitePi (fun _ : ℕ ↦ radMeasure θ)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ radMeasure θ)
  have hf (lam : ℝ) : Measurable (fun x : ℝ ↦ Real.exp (lam * (x - θ))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.sub measurable_const))
  have hint (lam : ℝ) (n : ℕ) : Integrable (fun ω : ℕ → ℝ ↦ Real.exp (lam * (ω n - θ))) P :=
    (integrable_map_measure (hf lam).aestronglyMeasurable
      (measurable_pi_apply n).aemeasurable).mp (by
        rw [Measure.infinitePi_map_eval]; exact integrable_bernoulliMeasure _ _ _ _)
  have hmgf (lam : ℝ) (n : ℕ) :
      P[fun ω : ℕ → ℝ ↦ Real.exp (lam * (ω n - θ)) | iidNatFiltration ℝ n] ≤ᵐ[P]
        fun _ ↦ Real.exp (psiSubGaussian lam * (1 : ℝ) ^ 2) := by
    filter_upwards [condExp_eval_infinitePi_eq (radMeasure θ) (hf lam) n] with ω hω
    rw [hω, radMeasure, integral_bernoulliMeasure]
    have hcosh : (1 / 2 : ℝ) • Real.exp (lam * (θ + 1 - θ)) +
        (1 - (1 / 2 : ℝ)) • Real.exp (lam * (θ - 1 - θ)) = Real.cosh lam := by
      simp only [smul_eq_mul]; rw [Real.cosh_eq, show lam * (θ + 1 - θ) = lam by ring,
        show lam * (θ - 1 - θ) = -lam by ring]; ring
    rw [hcosh, one_pow, mul_one, psiSubGaussian_apply]; exact Real.cosh_le_exp_half_sq lam
  intro lam _
  convert isSubPsiProcess_psiSubGaussian_of_condMGF (stronglyMeasurable_eval_iidNat measurable_id)
    (fun _ ↦ stronglyMeasurable_const) hint hmgf lam (Set.mem_univ lam) using 1
  ext t ω; simp only [subPsiExpProcess_apply, id_eq, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_pow, mul_one]; congr 1; ring
private lemma one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hnn : ∀ y : ℝ, 0 ≤ y → 1 + y ^ 2 / 2 ≤ Real.cosh y := fun y hy ↦ by
    have hd : ∀ z : ℝ, HasDerivAt (fun t ↦ Real.cosh t - (1 + t ^ 2 / 2)) (Real.sinh z - z) z :=
      fun z ↦ (Real.hasDerivAt_cosh z).sub ((((hasDerivAt_pow 2 z).div_const 2).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)).const_add 1)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt) (fun z _ ↦ (hd z).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [interior_Ici] at hz; have hs := Real.sinh_sub_id_strictMono.monotone hz.le
        simp only [Real.sinh_zero, sub_zero] at hs; exact sub_nonneg.mpr (by linarith))
      (Set.mem_Ici.mpr le_rfl) hy hy
    linarith [show Real.cosh 0 - (1 + (0 : ℝ) ^ 2 / 2) = 0 by simp]
  rcases le_total 0 x with hx | hx <;> [exact hnn x hx;
    simpa [Real.cosh_neg] using hnn (-x) (neg_nonneg.mpr hx)]
/-- **Non-degenerate infinite-horizon `IsSubPsiProcess` witness and variance sharpness**. -/
theorem exists_nontrivial_isSubPsiProcess_and_sharpness :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ))) (P : ℝ → Measure (ℕ → ℝ))
      (S : ℕ → (ℕ → ℝ) → ℝ), (∀ θ, IsProbabilityMeasure (P θ)) ∧ P 0 ≠ P 1 ∧
      (∀ θ : ℝ, IsSubPsiProcess psiSubGaussian Set.univ (fun t ω ↦ S t ω - θ * (t : ℝ))
        (fun t _ ↦ (t : ℝ)) ℱ (P θ)) ∧
      (∀ c : ℝ, c < 1 → ¬ IsSubPsiProcess psiSubGaussian Set.univ S
        (fun t _ ↦ c * (t : ℝ)) ℱ (P 0)) := by
  let S : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ ∑ k ∈ Finset.range t, ω k
  refine ⟨iidNatFiltration ℝ, fun θ ↦ Measure.infinitePi (fun _ : ℕ ↦ radMeasure θ), S,
    fun _ ↦ inferInstance, rad_infinitePi_ne, isSubPsiProcess_rad, fun c hc hsub ↦ ?_⟩
  let P0 := Measure.infinitePi (fun _ : ℕ ↦ radMeasure 0)
  let lam : ℝ := if c ≤ 0 then 1 else Real.sqrt ((1 - c) / c)
  have h1 := (hsub lam (Set.mem_univ lam)).integral_le_one 1
  have hmap : ∫ ω : ℕ → ℝ, Real.exp (lam * ω 0) ∂P0 = Real.cosh lam := by
    have hf : Measurable (fun x : ℝ ↦ Real.exp (lam * x)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
    rw [(integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable (μ := P0)).symm,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ radMeasure 0) 0, radMeasure,
      integral_bernoulliMeasure]
    simp only [smul_eq_mul, zero_add, zero_sub, mul_one, mul_neg, Real.cosh_eq]; ring
  rw [show (fun ω : ℕ → ℝ ↦ subPsiExpProcess psiSubGaussian S (fun t _ ↦ c * (t : ℝ)) lam 1 ω) =
      fun ω ↦ Real.exp (-(lam ^ 2 / 2 * c)) * Real.exp (lam * ω 0) by
    ext ω; simp only [subPsiExpProcess_apply, psiSubGaussian_apply, S, Finset.range_one,
      Finset.sum_singleton, Nat.cast_one, mul_one, ← Real.exp_add]; congr 1; ring,
    integral_const_mul, hmap, mul_comm] at h1
  have hgt : 1 < Real.cosh lam * Real.exp (-(lam ^ 2 / 2 * c)) := by
    rcases le_or_gt c 0 with hc0 | hc0
    · rw [show lam = 1 by simp [lam, hc0]]
      nlinarith [one_add_sq_div_two_le_cosh 1, Real.one_le_exp
        (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1 ^ 2 / 2) hc0))]
    · have hsq : lam ^ 2 = (1 - c) / c := by
        rw [show lam = Real.sqrt ((1 - c) / c) by simp [lam, not_le.mpr hc0],
          Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hc.le) hc0.le)]
      have hclam : c * lam ^ 2 = 1 - c := by rw [hsq]; field_simp [hc0.ne']
      have hlam_pos : 0 < lam ^ 2 := by rw [hsq]; exact div_pos (sub_pos.mpr hc) hc0
      have hexp : 1 - lam ^ 2 / 2 * c ≤ Real.exp (-(lam ^ 2 / 2 * c)) := by
        linarith [Real.add_one_le_exp (-(lam ^ 2 / 2 * c))]
      calc (1 : ℝ) < 1 + lam ^ 2 * (1 - c) / 4 := by nlinarith [sub_pos.mpr hc]
        _ = (1 + lam ^ 2 / 2) * (1 - lam ^ 2 / 2 * c) := by
            calc 1 + lam ^ 2 * (1 - c) / 4 = 1 + lam ^ 2 / 4 * (2 * (1 - c) - c * lam ^ 2) := by
                  rw [hclam]; ring
              _ = _ := by ring
        _ ≤ Real.cosh lam * Real.exp (-(lam ^ 2 / 2 * c)) := mul_le_mul
            (one_add_sq_div_two_le_cosh lam) hexp (by linarith)
            (by linarith [one_add_sq_div_two_le_cosh lam, sq_nonneg lam])
  linarith
private noncomputable def bernBoolMeasure (θ : Set.Icc (0 : ℝ) 1) : Measure Bool :=
  bernoulliMeasure true false θ
private instance instIsProbBernBool (θ : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernBoolMeasure θ) := by dsimp only [bernBoolMeasure]; infer_instance
private lemma bernBool_infinitePi_ne :
    Measure.infinitePi (fun _ : ℕ ↦ bernBoolMeasure ⟨0, by norm_num⟩) ≠
      Measure.infinitePi (fun _ : ℕ ↦ bernBoolMeasure ⟨1, by norm_num⟩) := by
  refine infinitePi_const_ne {true} (fun h ↦ ?_)
  simp only [bernBoolMeasure, bernoulliMeasure_apply _ (measurableSet_singleton true)] at h
  norm_num at h
/-- **Non-degenerate infinite-horizon sub-Bernoulli and Hoeffding witness**. -/
private theorem exists_nontrivial_subBernoulli_hoeffding_witness :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P : Set.Icc (0 : ℝ) 1 → Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ P ⟨0, by norm_num⟩ ≠ P ⟨1, by norm_num⟩ ∧
      (∀ θ : Set.Icc (0 : ℝ) 1, IsSubPsiProcess (psiSubBernoulli (θ : ℝ)) Set.univ
        (fun t ω ↦ ∑ k ∈ Finset.range t, (X k ω - (θ : ℝ))) (fun t _ ↦ (t : ℝ)) ℱ (P θ)) ∧
      (∀ θ : Set.Icc (0 : ℝ) 1, IsSubPsiProcess psiSubGaussian Set.univ
        (fun t ω ↦ ∑ k ∈ Finset.range t, (X k ω - (θ : ℝ))) (fun t _ ↦ (t : ℝ) / 4) ℱ (P θ)) := by
  let fB : Bool → ℝ := fun b ↦ if b then 1 else 0; let X : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ fB (ω n)
  have hX_meas : ∀ n, StronglyMeasurable[iidNatFiltration Bool (n + 1)] (X n) := fun n ↦
    stronglyMeasurable_eval_iidNat (f := fB) Measurable.of_discrete n
  have hX_unit : ∀ θ n, ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ bernBoolMeasure θ)),
      X n ω ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦
    Eventually.of_forall fun ω ↦ by dsimp only [X, fB]; split_ifs <;> norm_num
  have hcond : ∀ θ n,
      (Measure.infinitePi (fun _ : ℕ ↦ bernBoolMeasure θ))[X n | iidNatFiltration Bool n] =ᵐ[
        Measure.infinitePi (fun _ : ℕ ↦ bernBoolMeasure θ)] fun _ ↦ (θ : ℝ) := fun θ n ↦ by
    filter_upwards [condExp_eval_infinitePi_eq (bernBoolMeasure θ) (f := fB) Measurable.of_discrete
      n] with ω hω
    rw [hω, bernBoolMeasure, integral_bernoulliMeasure]; simp [fB]
  exact ⟨iidNatFiltration Bool, fun θ ↦ Measure.infinitePi (fun _ : ℕ ↦ bernBoolMeasure θ), X,
    fun _ ↦ inferInstance, bernBool_infinitePi_ne,
    fun θ ↦ isSubPsiProcess_psiSubBernoulli_of_mem_unitInterval θ.2.1 θ.2.2 hX_meas (hX_unit θ)
      (hcond θ),
    fun θ ↦ isSubPsiProcess_hoeffding_of_mem_unitInterval θ.2.1 θ.2.2 hX_meas (hX_unit θ)
      (hcond θ)⟩
/-- **Non-degenerate witness for Gaussian-mixture supermartingales and stitched LIL CS**. -/
private theorem exists_nontrivial_subGaussianMixture_and_stitchedLIL_witness :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (P : ℝ → Measure (ℕ → ℝ)) (S_obs V : ℕ → (ℕ → ℝ) → ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ P 0 ≠ P 1 ∧
      (∀ θ : ℝ, ProbabilityTheory.IsTestSupermartingale
        (gaussianMixtureProcess (fun t ω ↦ S_obs t ω - θ * V t ω) V 1) ℱ (P θ)) ∧
      gaussianMixtureMeanCS S_obs V 1 (1 / 2) 1 (fun _ ↦ 0) ≠ Set.univ ∧
      ProbabilityTheory.IsConfidenceSequence ℱ P (gaussianMixtureMeanCS S_obs V 1 (1 / 2)) (1 / 2) ∧
      stitchedLILConfidenceSeq S_obs V (1 / 2) 1 (fun _ ↦ 0) ≠ Set.univ ∧
      ProbabilityTheory.IsConfidenceSequence ℱ P (stitchedLILConfidenceSeq S_obs V (1 / 2))
        (1 / 2) ∧
      (∀ θ : ℝ, 1 - (1 / 2 : ℝ) ≤
        (P θ).real {ω | ∀ t ≥ 1, θ ∈ stitchedLILConfidenceSeq S_obs V (1 / 2) t ω}) ∧
      (∀ θ : ℝ, ∀ τ : (ℕ → ℝ) → WithTop ℕ, 1 - (1 / 2 : ℝ) ≤
        (P θ).real {ω | τ ω ≠ ⊤ →
          θ ∈ MeasureTheory.stoppedValue (stitchedLILConfidenceSeq S_obs V (1 / 2)) τ ω}) := by
  let S_obs : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ ∑ k ∈ Finset.range t, ω k
  let V : ℕ → (ℕ → ℝ) → ℝ := fun t _ ↦ (t : ℝ)
  let P : ℝ → Measure (ℕ → ℝ) := fun θ ↦ Measure.infinitePi (fun _ : ℕ ↦ radMeasure θ)
  have hSub := isSubPsiProcess_rad
  have hS_adp : StronglyAdapted (iidNatFiltration ℝ) S_obs :=
    stronglyAdapted_finset_sum_step (stronglyMeasurable_eval_iidNat measurable_id)
  have hV_adp : StronglyAdapted (iidNatFiltration ℝ) V := fun _ ↦ stronglyMeasurable_const
  have hGM := subGaussianMixture_confidenceSequence_anytimeCoverage (τ := 1) (α := 1 / 2)
    zero_lt_one (by norm_num) hS_adp hV_adp (fun t _ ↦ Nat.cast_nonneg t) hSub
  have hE_pos : ∀ θ lam : ℝ, 0 ≤ lam → ProbabilityTheory.IsEProcess
      (subgaussianExpSupermartingale (fun t ω ↦ S_obs t ω - θ * V t ω) V lam)
      (iidNatFiltration ℝ) (P θ) := fun θ lam _ ↦ by
    simpa only [← subPsiExpProcess_psiSubGaussian_eq] using
      (hSub θ lam (Set.mem_univ lam)).isEProcess
  have hE_neg : ∀ θ lam : ℝ, 0 ≤ lam → ProbabilityTheory.IsEProcess
      (subgaussianExpSupermartingale (fun t ω ↦ -(S_obs t ω - θ * V t ω)) V lam)
      (iidNatFiltration ℝ) (P θ) := fun θ lam _ ↦ by
    convert (hSub θ (-lam) (Set.mem_univ (-lam))).isEProcess using 1
    ext t ω; simp only [subgaussianExpSupermartingale_apply, subPsiExpProcess_apply,
      psiSubGaussian_apply]; congr 1; ring
  have hLIL := (stitched_iteratedLog_confidenceSequence (P := P) (α := 1 / 2)
    (by norm_num) hS_adp hV_adp hE_pos hE_neg).1
  have hne1 : gaussianMixtureMeanCS S_obs V 1 (1 / 2) 1 (fun _ ↦ 0) ≠ Set.univ := fun h ↦ by
    have hm := h ▸ Set.mem_univ (1 + gaussianMixtureRadius 1 1 (1 / 2))
    simp only [gaussianMixtureMeanCS_apply, S_obs, V, Finset.range_one, Finset.sum_singleton,
      zero_div, Nat.cast_one, zero_lt_one, ↓reduceIte, Set.mem_Icc, zero_sub, zero_add] at hm
    linarith [hm.2]
  have hne2 : stitchedLILConfidenceSeq S_obs V (1 / 2) 1 (fun _ ↦ 0) ≠ Set.univ := fun h ↦ by
    have hm := h ▸ Set.mem_univ (1 + stitchedSubgaussianBoundary 1 (1 / 2 / 2) / 1)
    simp only [stitchedLILConfidenceSeq_apply, S_obs, V, Finset.range_one, Finset.sum_singleton,
      zero_div, Nat.cast_one, zero_lt_one, ↓reduceIte, Set.mem_Icc, zero_sub, zero_add] at hm
    linarith [hm.2]
  exact ⟨iidNatFiltration ℝ, P, S_obs, V, fun _ ↦ inferInstance, rad_infinitePi_ne,
    fun θ ↦ (subGaussianMixture_gaussianTilt_supermart zero_lt_one
      (fun t _ ↦ Nat.cast_nonneg t) (hSub θ)).2.1,
    hne1, hGM.1, hne2, hLIL, fun θ ↦ (timeUniformConfidenceSeq_anytimeCoverage_ge hLIL θ).2.1,
    fun θ τ ↦ (timeUniformConfidenceSeq_anytimeCoverage_ge hLIL θ).2.2.1 τ⟩
end Witnesses
end
end PaperLib.Statistics.ElfvingPickandsTimeUnif
