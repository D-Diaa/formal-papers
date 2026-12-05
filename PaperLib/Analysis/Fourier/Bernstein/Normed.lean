module

public import PaperLib.Analysis.Fourier.Bernstein.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.LaplaceTransform
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Entire Functions of Exponential Type, Bernstein Spaces, and the Phragmén–Lindelöf Bound

Classical one-variable theory of entire functions of exponential type, Taylor coefficient root
characterizations and shifted multiplier closure, the Bernstein normed spaces $B_\alpha$
(`PaperLib.Complex.BernsteinSpace α`) with Fourier–Laplace and Fourier–Stieltjes integral
constructors and embedding into `PaperLib.Complex.MemBernsteinLp ⊤ α`, and the
Phragmén–Lindelöf half-plane bound on $\mathbb{C}$ under standard Lean axioms.

## Main definitions

* `PaperLib.Complex.IsExponentialTypeLE`, `PaperLib.Complex.IsExponentialTypeEntire`:
  exponential-type predicates for entire functions.
* `PaperLib.Complex.BernsteinSpace`,
  `PaperLib.Complex.BernsteinSpace.toBoundedContinuousFunction`,
  `PaperLib.Complex.BernsteinSpace.incl`, `PaperLib.Complex.BernsteinSpace.const`,
  `PaperLib.Complex.BernsteinSpace.expChar`,
  `PaperLib.Complex.BernsteinSpace.ofIntegrableOnIcc`,
  `PaperLib.Complex.BernsteinSpace.ofMeasureIcc`: normed Bernstein spaces `B_α` and canonical
  embeddings/constructors.

## Main results

* `PaperLib.Complex.isExponentialTypeEntire_iff_exists_isExponentialTypeLE`,
  `PaperLib.Complex.isExponentialTypeLE_iff_eventually_norm`,
  `PaperLib.Complex.isExponentialTypeLE_iff_limsup_cobounded`,
  `PaperLib.Complex.summable_and_isExponentialTypeLE_of_bound`,
  `PaperLib.Complex.isExponentialTypeLE_iff_limsup_taylor`,
  `PaperLib.Complex.isExponentialTypeLE_iff_limsup_taylor_real`,
  `PaperLib.Complex.isExponentialTypeLE_of_taylor_shift_mul`,
  `PaperLib.Complex.IsExponentialTypeLE.deriv`,
  `PaperLib.Complex.IsExponentialTypeLE.iteratedDeriv`,
  `PaperLib.Complex.IsExponentialTypeLE.add_max`,
  `PaperLib.Complex.IsExponentialTypeLE.linear_comb`,
  `PaperLib.Complex.IsExponentialTypeLE.mul_add`: asymptotic, Taylor-root, and closure results.
* `PaperLib.Complex.BernsteinSpace.ext_real`, `PaperLib.Complex.BernsteinSpace.memBernsteinLp`,
  `PaperLib.Complex.BernsteinSpace.norm_apply_le_exp_im`,
  `PaperLib.Complex.BernsteinSpace.eq_const_of_nonpos`,
  `PaperLib.Complex.BernsteinSpace.eq_zero_of_neg`: Phragmén–Lindelöf half-plane bound and
  rigidity for `α ≤ 0`.

## References

* R. E. A. C. Paley and N. Wiener, *Fourier Transforms in the Complex Domain*, AMS Colloquium
  Publications 19, 1934, DOI `10.1090/coll/019`.
* B. Ya. Levin, *Lectures on Entire Functions*, AMS Translations of Mathematical Monographs 150,
  1996, DOI `10.1090/mmono/150`.
* S. M. Nikol'skii, *Approximation of Functions of Several Variables and Imbedding Theorems*,
  Springer, 1975, DOI `10.1007/978-3-642-65711-5`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal Real Interval

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. Entire Functions of Exponential Type -/

section ExponentialType

/-- An entire function `φ : ℂ → E` has *exponential type at most `α`* if it is complex
differentiable on `ℂ` and `∀ ε > 0, ∃ C ≥ 0, ∀ z, ‖φ z‖ ≤ C * exp ((α + ε) * ‖z‖)`.
Abbreviation for `PaperLib.Complex.HasExponentialTypeLe`. -/
abbrev IsExponentialTypeLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : ℝ) (φ : ℂ → E) : Prop :=
  HasExponentialTypeLe α φ

/-- Definitional unfolding of `PaperLib.Complex.IsExponentialTypeLE`. -/
theorem isExponentialTypeLE_def (α : ℝ) (φ : ℂ → ℂ) :
    IsExponentialTypeLE α φ =
      (Differentiable ℂ φ ∧
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖φ z‖ ≤ C * Real.exp ((α + ε) * ‖z‖)) :=
  hasExponentialTypeLe_def α φ

/-- Logical equivalence unfolding `PaperLib.Complex.IsExponentialTypeLE`. -/
theorem isExponentialTypeLE_iff {α : ℝ} {φ : ℂ → ℂ} :
    IsExponentialTypeLE α φ ↔
      Differentiable ℂ φ ∧
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖φ z‖ ≤ C * Real.exp ((α + ε) * ‖z‖) :=
  hasExponentialTypeLe_iff

/-- An entire function `φ : ℂ → ℂ` is of *exponential type* if `∃ A ≥ 0, ∃ C ≥ 0, ∀ z,
‖φ z‖ ≤ C * exp (A * ‖z‖)`. -/
def IsExponentialTypeEntire (φ : ℂ → ℂ) : Prop :=
  Differentiable ℂ φ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖φ z‖ ≤ C * Real.exp (A * ‖z‖)

/-- Definitional unfolding of `PaperLib.Complex.IsExponentialTypeEntire`. -/
theorem isExponentialTypeEntire_def (φ : ℂ → ℂ) :
    IsExponentialTypeEntire φ =
      (Differentiable ℂ φ ∧
        ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖φ z‖ ≤ C * Real.exp (A * ‖z‖)) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Complex.IsExponentialTypeEntire`. -/
@[grind =] theorem isExponentialTypeEntire_iff {φ : ℂ → ℂ} :
    IsExponentialTypeEntire φ ↔
      Differentiable ℂ φ ∧
        ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖φ z‖ ≤ C * Real.exp (A * ‖z‖) := by
  rfl

/-- `IsExponentialTypeEntire φ` holds iff `IsExponentialTypeLE α φ` holds for some `α ≥ 0`. -/
theorem isExponentialTypeEntire_iff_exists_isExponentialTypeLE {φ : ℂ → ℂ} :
    IsExponentialTypeEntire φ ↔ ∃ α : ℝ, 0 ≤ α ∧ IsExponentialTypeLE α φ :=
  ⟨fun ⟨hd, A, hA, C, hC, hb⟩ ↦ ⟨A, hA, isExponentialTypeLE_iff.mpr ⟨hd, fun ε hε ↦
      ⟨C, hC, fun z ↦ (hb z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))) hC)⟩⟩⟩,
   fun ⟨α, hα, hφ⟩ ↦ let ⟨hd, hε⟩ := isExponentialTypeLE_iff.mp hφ
     let ⟨C, hC, hb⟩ := hε 1 zero_lt_one; ⟨hd, α + 1, by linarith, C, hC, hb⟩⟩

/-- Equivalence between `IsExponentialTypeLE α φ` (`0 ≤ α`) and the large-modulus bound. -/
theorem isExponentialTypeLE_iff_eventually_norm {α : ℝ} (hα : 0 ≤ α) {φ : ℂ → ℂ} :
    IsExponentialTypeLE α φ ↔
      Differentiable ℂ φ ∧
        ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, r ≤ ‖z‖ →
          ‖φ z‖ ≤ Real.exp ((α + ε) * ‖z‖) := by
  rw [isExponentialTypeLE_iff]
  constructor
  · rintro ⟨hd, hbd⟩; refine ⟨hd, fun ε hε ↦ ?_⟩
    obtain ⟨C, _, hb⟩ := hbd (ε / 2) (half_pos hε)
    refine ⟨max 1 (2 * Real.log (max C 1) / ε), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun z hz ↦ ?_⟩
    have hlog : Real.log (max C 1) ≤ (ε / 2) * ‖z‖ := by
      have := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hz); linarith
    calc ‖φ z‖ ≤ C * Real.exp ((α + ε / 2) * ‖z‖) := hb z
      _ ≤ max C 1 * Real.exp ((α + ε / 2) * ‖z‖) := by gcongr; exact le_max_left C 1
      _ = Real.exp (Real.log (max C 1) + (α + ε / 2) * ‖z‖) := by
          rw [Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C 1))]
      _ ≤ Real.exp ((α + ε) * ‖z‖) := Real.exp_le_exp.mpr (by linarith)
  · rintro ⟨hd, hbd⟩; refine ⟨hd, fun ε hε ↦ ?_⟩
    obtain ⟨r, _, hzr⟩ := hbd ε hε
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).bddAbove_image
      (continuous_norm.comp hd.continuous).continuousOn
    let C : ℝ := max (max M 0) 1
    refine ⟨C, by positivity, fun z ↦ ?_⟩
    rcases le_or_gt r ‖z‖ with hz | hz
    · calc ‖φ z‖ ≤ 1 * Real.exp ((α + ε) * ‖z‖) := by simpa using hzr z hz
        _ ≤ C * Real.exp ((α + ε) * ‖z‖) := by gcongr; exact le_max_right _ _
    · have hleM : ‖φ z‖ ≤ C :=
        (hM ⟨z, by simpa using hz.le, rfl⟩).trans ((le_max_left M 0).trans (le_max_left _ _))
      have hexp : 1 ≤ Real.exp ((α + ε) * ‖z‖) :=
        Real.one_le_exp (mul_nonneg (by linarith) (norm_nonneg z))
      have hC0 : 0 ≤ C := by positivity
      calc ‖φ z‖ ≤ C * 1 := by linarith
        _ ≤ C * Real.exp ((α + ε) * ‖z‖) := mul_le_mul_of_nonneg_left hexp hC0

/-- Characterization of `IsExponentialTypeLE α φ` (`0 ≤ α`) via the `ℝ≥0∞`-valued `limsup` of
`log (max ‖φ z‖ 1) / ‖z‖` along `Bornology.cobounded ℂ`. -/
theorem isExponentialTypeLE_iff_limsup_cobounded {α : ℝ} (hα : 0 ≤ α) {φ : ℂ → ℂ} :
    IsExponentialTypeLE α φ ↔
      Differentiable ℂ φ ∧
        Filter.limsup (fun z : ℂ ↦ ENNReal.ofReal (Real.log (max ‖φ z‖ 1) / ‖z‖))
          (Bornology.cobounded ℂ) ≤ ENNReal.ofReal α := by
  rw [isExponentialTypeLE_iff_eventually_norm hα]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ε hε ↦ ?_⟩
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨r, hr, hzr⟩ := h (δ : ℝ) (by exact_mod_cast hδ)
    have : Filter.NeBot (Bornology.cobounded ℂ) := by
      rw [← comap_norm_atTop]
      exact Filter.comap_neBot fun S hS ↦ let ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hS
        ⟨((max R 0 : ℝ) : ℂ), hR _ (by simp [abs_of_nonneg (le_max_right R 0)])⟩
    refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ zero_le) ?_
    rw [← comap_norm_atTop]
    filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop r)] with z hz
    have hzp : 0 < ‖z‖ := lt_of_lt_of_le hr hz
    have hmax : max ‖φ z‖ 1 ≤ Real.exp ((α + (δ : ℝ)) * ‖z‖) :=
      max_le (hzr z hz) (Real.one_le_exp (mul_nonneg (add_nonneg hα (by positivity)) hzp.le))
    have hlog : Real.log (max ‖φ z‖ 1) / ‖z‖ ≤ α + (δ : ℝ) := by
      rw [div_le_iff₀ hzp]
      simpa [Real.log_exp] using
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax
    exact (ENNReal.ofReal_le_ofReal hlog).trans_eq
      (by rw [ENNReal.ofReal_add hα (by positivity), ENNReal.ofReal_coe_nnreal])
  · have hlt : Filter.limsup (fun z : ℂ ↦ ENNReal.ofReal (Real.log (max ‖φ z‖ 1) / ‖z‖))
        (Bornology.cobounded ℂ) < ENNReal.ofReal (α + ε) :=
      lt_of_le_of_lt h ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    have hev := Filter.eventually_lt_of_limsup_lt hlt
    rw [← comap_norm_atTop, Filter.eventually_comap] at hev
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun z hz ↦ ?_⟩
    have hzp : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hz)
    have hreal : Real.log (max ‖φ z‖ 1) / ‖z‖ < α + ε :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (div_nonneg (Real.log_nonneg (le_max_right _ _)) hzp.le)).mp
        (hR ‖z‖ ((le_max_left R 1).trans hz) z rfl)
    calc ‖φ z‖ ≤ max ‖φ z‖ 1 := le_max_left _ _
      _ = Real.exp (Real.log (max ‖φ z‖ 1)) :=
          (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
      _ ≤ Real.exp ((α + ε) * ‖z‖) := Real.exp_le_exp.mpr (((div_lt_iff₀ hzp).mp hreal).le)

/-- Every power series `∑' k, c k * z ^ k` whose coefficients satisfy
`k! * ‖c k‖ ≤ M * (α + ε) ^ k` for each `ε > 0` converges everywhere on `ℂ` and defines an
entire function of exponential type at most `α`. -/
theorem summable_and_isExponentialTypeLE_of_bound {α : ℝ} {c : ℕ → ℂ}
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ k : ℕ, (k.factorial : ℝ) * ‖c k‖ ≤ M * (α + ε) ^ k) :
    (∀ z : ℂ, Summable fun k : ℕ ↦ c k * z ^ k) ∧
    IsExponentialTypeLE α (fun z : ℂ ↦ ∑' k : ℕ, c k * z ^ k) := by
  have hexp_hs : ∀ r : ℝ, HasSum (fun k : ℕ ↦ r ^ k / (k.factorial : ℝ)) (Real.exp r) := fun r ↦ by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r
  have hsumm_norm : ∀ R : ℝ, 0 ≤ R → Summable fun k : ℕ ↦ ‖c k‖ * R ^ k := fun R hR ↦ by
    obtain ⟨M, _, hM⟩ := hbound 1 zero_lt_one
    refine ((hexp_hs ((α + 1) * R)).summable.mul_left M).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    have hk : ‖c k‖ ≤ M * (α + 1) ^ k / (k.factorial : ℝ) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mpr (by linarith [hM k])
    calc ‖c k‖ * R ^ k ≤ (M * (α + 1) ^ k / (k.factorial : ℝ)) * R ^ k := by gcongr
      _ = M * (((α + 1) * R) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
  have hsumm_z : ∀ z : ℂ, Summable fun k : ℕ ↦ c k * z ^ k := fun z ↦
    Summable.of_norm ((hsumm_norm ‖z‖ (norm_nonneg z)).congr fun k ↦ by
      rw [norm_mul (c k) (z ^ k), norm_pow])
  refine ⟨hsumm_z, isExponentialTypeLE_iff.mpr ⟨?_, fun ε hε ↦ ?_⟩⟩
  · rw [← differentiableOn_univ]; intro z₀ _
    let R : ℝ := ‖z₀‖ + 1
    have hd : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' k : ℕ, c k * z ^ k) (ball 0 R) :=
      Complex.differentiableOn_tsum_of_summable_norm (hsumm_norm R (by positivity))
        (fun k ↦ ((differentiable_id.pow k).const_mul (c k)).differentiableOn) isOpen_ball
        fun k w hw ↦ by
          change ‖c k * w ^ k‖ ≤ ‖c k‖ * R ^ k
          rw [norm_mul, norm_pow]; have := (mem_ball_zero_iff.mp hw).le; gcongr
    exact (hd.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr (by dsimp [R]; linarith)))).differentiableWithinAt
  · obtain ⟨M, hM_nn, hM⟩ := hbound ε hε
    refine ⟨M, hM_nn, fun z ↦ ?_⟩
    have hterm : ∀ k : ℕ, ‖c k * z ^ k‖ ≤ M * (((α + ε) * ‖z‖) ^ k / (k.factorial : ℝ)) :=
      fun k ↦ by
        rw [norm_mul, norm_pow]
        have hk : ‖c k‖ ≤ M * (α + ε) ^ k / (k.factorial : ℝ) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mpr (by linarith [hM k])
        calc ‖c k‖ * ‖z‖ ^ k ≤ (M * (α + ε) ^ k / (k.factorial : ℝ)) * ‖z‖ ^ k := by gcongr
          _ = M * (((α + ε) * ‖z‖) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
    have hexp := (hexp_hs ((α + ε) * ‖z‖)).mul_left M
    exact (norm_tsum_le_tsum_norm (hsumm_z z).norm).trans
      ((Summable.tsum_le_tsum hterm (hsumm_z z).norm hexp.summable).trans_eq hexp.tsum_eq)

private lemma factorial_le_exp_mul_div_exp_pow (k : ℕ) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have _hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hstep : Real.exp 1 ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 2) := by
      have h1 : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ Real.exp (-1 / ((k : ℝ) + 2)) := by
        simpa [show -1 / ((k : ℝ) + 2) + 1 = ((k : ℝ) + 1) / ((k : ℝ) + 2) by
          field_simp [hk2.ne']; ring] using Real.add_one_le_exp (-1 / ((k : ℝ) + 2))
      have hpow : (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (k + 2) ≤ (Real.exp 1)⁻¹ := by
        rw [← Real.exp_neg]
        calc (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (k + 2)
            ≤ Real.exp (-1 / ((k : ℝ) + 2)) ^ (k + 2) :=
              pow_le_pow_left₀ (by positivity) h1 (k + 2)
          _ = Real.exp (((k + 2 : ℕ) : ℝ) * (-1 / ((k : ℝ) + 2))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-1) := by congr 1; push_cast; field_simp [hk2.ne']
      have hinv_eq : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 2) =
          ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (k + 2))⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hinv_eq]
      exact (le_inv_comm₀ he (by positivity)).mpr hpow
    rw [Nat.factorial_succ]; push_cast
    have hmul : (1 : ℝ) ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 2) / Real.exp 1 :=
      (le_div_iff₀ he).mpr (by linarith)
    calc ((k : ℝ) + 1) * (k.factorial : ℝ)
        ≤ ((k : ℝ) + 1) * (Real.exp 1 * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1)) := by gcongr
      _ = Real.exp 1 * ((((k : ℝ) + 1) ^ (k + 2) * 1) / Real.exp 1 ^ (k + 1)) := by
          rw [div_pow]; ring
      _ ≤ Real.exp 1 * ((((k : ℝ) + 1) ^ (k + 2) *
            ((((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 2) / Real.exp 1)) /
            Real.exp 1 ^ (k + 1)) := by gcongr
      _ = Real.exp 1 * (((k : ℝ) + 1 + 1) / Real.exp 1) ^ (k + 1 + 1) := by
          rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
            show k + 1 + 1 = k + 2 from rfl, div_pow, div_pow]
          have hne1 : ((k : ℝ) + 1) ^ (k + 2) ≠ 0 := by positivity
          field_simp [hne1, he.ne']; ring

private lemma tendsto_const_mul_add_one_rpow_inv {C : ℝ} (hC : 0 < C) :
    Tendsto (fun k : ℕ ↦ (C * ((k : ℝ) + 1)) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
  have hlog : Tendsto (fun k : ℕ ↦ Real.log (C * ((k : ℝ) + 1)) / (k : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ Real.log C / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h4 := h3.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have h5 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) / (k : ℝ))) atTop (𝓝 1) := by
        have h6 : Tendsto (fun k : ℕ ↦ 1 + (1 : ℝ) / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at h6
        exact h6.congr' (by filter_upwards [eventually_gt_atTop 0] with k hk
                            have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
                            field_simp [hk'])
      simpa using (h4.mul h5).congr' (by
        filter_upwards [eventually_gt_atTop 0] with k hk
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        dsimp only [Function.comp_apply]; field_simp [hk1, hk0])
    simpa using (h1.add h2).congr' (by
      filter_upwards [eventually_gt_atTop 0] with k _
      rw [Real.log_mul hC.ne' (by positivity), add_div])
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k _
  dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring

/-- **Taylor coefficient characterization of exponential type** (`ℝ≥0∞` `limsup` form):
for an entire function `φ : ℂ → ℂ` and `0 ≤ α`, `IsExponentialTypeLE α φ` holds if and only if
`limsup_{k → ∞} (k! * ‖a_k‖)^{1/k} ≤ α`, where `a_k = φ^{(k)}(0) / k!`. -/
theorem isExponentialTypeLE_iff_limsup_taylor {α : ℝ} (hα : 0 ≤ α) {φ : ℂ → ℂ}
    (hφ : Differentiable ℂ φ) :
    IsExponentialTypeLE α φ ↔
      Filter.limsup (fun k : ℕ ↦
        ENNReal.ofReal (((k.factorial : ℝ) *
          ‖iteratedDeriv k φ 0 / (k.factorial : ℂ)‖) ^ ((1 : ℝ) / (k : ℝ))))
        Filter.atTop ≤ ENNReal.ofReal α := by
  have hnorm_ak : ∀ k : ℕ,
      (k.factorial : ℝ) * ‖iteratedDeriv k φ 0 / (k.factorial : ℂ)‖ = ‖iteratedDeriv k φ 0‖ :=
    fun k ↦ by
      rw [norm_div, Complex.norm_natCast,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
  simp_rw [hnorm_ak]
  constructor
  · intro hexp
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    obtain ⟨C, _, hb⟩ := (isExponentialTypeLE_iff.mp hexp).2 ((δ : ℝ) / 2) (half_pos hδ_pos)
    let β : ℝ := α + (δ : ℝ) / 2
    have hβ : 0 < β := by dsimp [β]; linarith
    let C₁ : ℝ := max C 1 * Real.exp 1
    have hroot : Tendsto (fun k : ℕ ↦ (C₁ * ((k : ℝ) + 1)) ^ ((1 : ℝ) / (k : ℝ)) * β)
        atTop (𝓝 (1 * β)) :=
      (tendsto_const_mul_add_one_rpow_inv (by positivity : 0 < C₁)).mul tendsto_const_nhds
    rw [one_mul] at hroot
    have hev_root := hroot.eventually (gt_mem_nhds (by dsimp [β]; linarith : β < α + (δ : ℝ)))
    refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop 0, hev_root] with k hk hk_lt
    let R : ℝ := ((k : ℝ) + 1) / β
    have hcauchy : ‖iteratedDeriv k φ 0‖ ≤
        (k.factorial : ℝ) * (max C 1 * Real.exp (β * R)) / R ^ k :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
        (by positivity : 0 < R) hφ.diffContOnCl (c := (0 : ℂ)) fun z hz ↦ by
          have hzn : ‖z‖ = R := by simpa using hz
          exact (hb z).trans (by
            rw [hzn]
            exact mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_nonneg _))
    have hβR : β * R = (k : ℝ) + 1 := by dsimp [R]; field_simp [hβ.ne']
    have hderiv_le : ‖iteratedDeriv k φ 0‖ ≤ C₁ * ((k : ℝ) + 1) * β ^ k := by
      calc ‖iteratedDeriv k φ 0‖
          ≤ (k.factorial : ℝ) * (max C 1 * Real.exp (β * R)) / R ^ k := hcauchy
        _ = (k.factorial : ℝ) * (max C 1 * Real.exp ((k : ℝ) + 1)) / R ^ k := by rw [hβR]
        _ ≤ (Real.exp 1 * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1)) *
              (max C 1 * Real.exp ((k : ℝ) + 1)) / R ^ k := by
            gcongr; exact factorial_le_exp_mul_div_exp_pow k
        _ = C₁ * ((k : ℝ) + 1) * β ^ k := by
            dsimp [C₁, R]
            have hexp1 : Real.exp ((k : ℝ) + 1) = Real.exp 1 ^ (k + 1) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            rw [hexp1, div_pow, div_pow]
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            have he1 : Real.exp 1 ^ (k + 1) ≠ 0 := by positivity
            field_simp [hk1, he1, hβ.ne']; ring
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hrpow_le : ‖iteratedDeriv k φ 0‖ ^ ((1 : ℝ) / (k : ℝ)) ≤
        (C₁ * ((k : ℝ) + 1)) ^ ((1 : ℝ) / (k : ℝ)) * β := by
      calc ‖iteratedDeriv k φ 0‖ ^ ((1 : ℝ) / (k : ℝ))
          ≤ (C₁ * ((k : ℝ) + 1) * β ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (norm_nonneg _) hderiv_le (by positivity)
        _ = (C₁ * ((k : ℝ) + 1)) ^ ((1 : ℝ) / (k : ℝ)) * (β ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (C₁ * ((k : ℝ) + 1)) ^ ((1 : ℝ) / (k : ℝ)) * β := by
            rw [← Real.rpow_natCast β k, ← Real.rpow_mul hβ.le,
              mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    exact (ENNReal.ofReal_le_ofReal (hrpow_le.trans hk_lt.le)).trans_eq
      (by rw [ENNReal.ofReal_add hα (by positivity), ENNReal.ofReal_coe_nnreal])
  · intro hlim
    have hbound : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
        ∀ k : ℕ, (k.factorial : ℝ) * ‖iteratedDeriv k φ 0 / (k.factorial : ℂ)‖ ≤
          M * (α + ε) ^ k := fun ε hε ↦ by
      simp_rw [hnorm_ak]
      let β : ℝ := α + ε / 2
      have hβ_pos : 0 < β := by dsimp [β]; linarith
      have hβ_lt : Filter.limsup
          (fun k : ℕ ↦ ENNReal.ofReal (‖iteratedDeriv k φ 0‖ ^ ((1 : ℝ) / (k : ℝ)))) atTop <
          ENNReal.ofReal β :=
        lt_of_le_of_lt hlim ((ENNReal.ofReal_lt_ofReal_iff hβ_pos).mpr (by dsimp [β]; linarith))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hβ_lt)
      let N₁ : ℕ := max N 1
      let M : ℝ := 1 + ∑ k ∈ Finset.range N₁, ‖iteratedDeriv k φ 0‖ / (α + ε) ^ k
      refine ⟨M, by positivity, fun k ↦ ?_⟩
      rcases lt_or_ge k N₁ with hk | hk
      · refine (div_le_iff₀ (pow_pos (by linarith : 0 < α + ε) k)).mp ?_
        have hsub := Finset.single_le_sum (f := fun j ↦ ‖iteratedDeriv j φ 0‖ / (α + ε) ^ j)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hk)
        linarith
      · have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have : 1 ≤ k := (le_max_right N 1).trans hk; positivity
        have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp
          (hN k ((le_max_left N 1).trans hk))
        have hpow := Real.rpow_le_rpow (by positivity) hlt.le hk_pos.le
        rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one,
          Real.rpow_natCast] at hpow
        calc ‖iteratedDeriv k φ 0‖ ≤ β ^ k := hpow
          _ ≤ 1 * (α + ε) ^ k := by
              rw [one_mul]; exact pow_le_pow_left₀ hβ_pos.le (by dsimp [β]; linarith) k
          _ ≤ M * (α + ε) ^ k := by
              gcongr; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hts := (summable_and_isExponentialTypeLE_of_bound hbound).2
    have heq : (fun z : ℂ ↦ ∑' k : ℕ, (iteratedDeriv k φ 0 / (k.factorial : ℂ)) * z ^ k) = φ := by
      ext z; rw [← (Complex.hasSum_taylorSeries_of_entire hφ 0 z).tsum_eq]
      exact tsum_congr fun k ↦ by simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]; ring
    rwa [heq] at hts

/-- Real-valued `limsup` formulation of the Taylor coefficient characterization of
`IsExponentialTypeLE α φ` (`0 ≤ α`). -/
theorem isExponentialTypeLE_iff_limsup_taylor_real {α : ℝ} (hα : 0 ≤ α) {φ : ℂ → ℂ}
    (hφ : Differentiable ℂ φ) :
    IsExponentialTypeLE α φ ↔
      IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k : ℕ ↦ ((k.factorial : ℝ) *
          ‖iteratedDeriv k φ 0 / (k.factorial : ℂ)‖) ^ ((1 : ℝ) / (k : ℝ))) ∧
      Filter.limsup
        (fun k : ℕ ↦ ((k.factorial : ℝ) *
          ‖iteratedDeriv k φ 0 / (k.factorial : ℂ)‖) ^ ((1 : ℝ) / (k : ℝ)))
        Filter.atTop ≤ α := by
  rw [isExponentialTypeLE_iff_limsup_taylor hα hφ]
  set u : ℕ → ℝ := fun k ↦ ((k.factorial : ℝ) *
    ‖iteratedDeriv k φ 0 / (k.factorial : ℂ)‖) ^ ((1 : ℝ) / (k : ℝ))
  have hu_nn : ∀ k : ℕ, 0 ≤ u k := fun k ↦ by positivity
  constructor
  · intro hle
    have hbd_ε : ∀ ε > 0, ∀ᶠ k in atTop, u k ≤ α + ε := fun ε hε ↦ by
      have hlt : Filter.limsup (fun k ↦ ENNReal.ofReal (u k)) atTop < ENNReal.ofReal (α + ε) :=
        lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with k hk
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hu_nn k)).mp hk).le
    exact ⟨⟨α + 1, eventually_map.mpr (hbd_ε 1 zero_lt_one)⟩,
      le_of_forall_pos_le_add fun ε hε ↦
        Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ hu_nn) (hbd_ε ε hε)⟩
  · rintro ⟨hbdd, hle⟩
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hlt : Filter.limsup u atTop < α + (δ : ℝ) :=
      lt_of_le_of_lt hle (by linarith [show (0 : ℝ) < (δ : ℝ) by exact_mod_cast hδ])
    refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ zero_le) ?_
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt hbdd] with k hk
    exact (ENNReal.ofReal_le_ofReal hk.le).trans_eq
      (by rw [ENNReal.ofReal_add hα (by positivity), ENNReal.ofReal_coe_nnreal])

/-- **Shifted Taylor multiplier lemma**: if `φ` is of exponential type `≤ α` (`0 ≤ α`), `n : ℕ`,
and `ν : ℕ → ℂ` satisfies `limsup_{k → ∞} ‖ν k‖^{1/k} ≤ 1`, then the shifted power series
`ψ z = ∑' k, ν k * (φ^{(k + n)}(0) / (k + n)!) * z ^ k` converges everywhere on `ℂ` and defines an
entire function of exponential type `≤ α`. -/
theorem isExponentialTypeLE_of_taylor_shift_mul {α : ℝ} (hα : 0 ≤ α) {φ : ℂ → ℂ}
    (hφ : IsExponentialTypeLE α φ) (n : ℕ) {ν : ℕ → ℂ}
    (hν : Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (‖ν k‖ ^ ((1 : ℝ) / (k : ℝ))))
      Filter.atTop ≤ 1) :
    (∀ z : ℂ, Summable fun k : ℕ ↦
      ν k * (iteratedDeriv (k + n) φ 0 / ((k + n).factorial : ℂ)) * z ^ k) ∧
    IsExponentialTypeLE α (fun z : ℂ ↦ ∑' k : ℕ,
      ν k * (iteratedDeriv (k + n) φ 0 / ((k + n).factorial : ℂ)) * z ^ k) := by
  let c : ℕ → ℂ := fun k ↦ ν k * (iteratedDeriv (k + n) φ 0 / ((k + n).factorial : ℂ))
  have htay := (isExponentialTypeLE_iff_limsup_taylor hα hφ.differentiable).mp hφ
  refine summable_and_isExponentialTypeLE_of_bound (c := c) fun ε hε ↦ ?_
  let δ : ℝ := min 1 (ε / (2 * (α + 2)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ * (2 * (α + 2)) ≤ ε := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hprod_le : (1 + δ) * (α + δ) ≤ α + ε := by nlinarith
  have hν_lt : Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (‖ν k‖ ^ ((1 : ℝ) / (k : ℝ))))
      atTop < ENNReal.ofReal (1 + δ) :=
    lt_of_le_of_lt hν (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hφ_lt : Filter.limsup (fun m : ℕ ↦ ENNReal.ofReal (((m.factorial : ℝ) *
      ‖iteratedDeriv m φ 0 / (m.factorial : ℂ)‖) ^ ((1 : ℝ) / (m : ℝ))))
      atTop < ENNReal.ofReal (α + δ) :=
    lt_of_le_of_lt htay ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hν_lt)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hφ_lt)
  let K : ℕ := max (max K₁ K₂) 1
  let M : ℝ := (α + δ) ^ n + ∑ j ∈ Finset.range K, ((j.factorial : ℝ) * ‖c j‖) / (α + ε) ^ j
  refine ⟨M, by positivity, fun k ↦ ?_⟩
  rcases lt_or_ge k K with hk | hk
  · refine (div_le_iff₀ (pow_pos (by linarith : 0 < α + ε) k)).mp ?_
    have h1 := Finset.single_le_sum (f := fun j ↦ ((j.factorial : ℝ) * ‖c j‖) / (α + ε) ^ j)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hk)
    linarith [pow_nonneg (by linarith : 0 ≤ α + δ) n]
  · have hk1 : K₁ ≤ k := (le_max_left K₁ K₂).trans ((le_max_left _ 1).trans hk)
    have hk2 : K₂ ≤ k + n :=
      ((le_max_right K₁ K₂).trans ((le_max_left _ 1).trans hk)).trans (Nat.le_add_right k n)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := (le_max_right _ 1).trans hk; positivity
    have hkn_pos : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by
      have : 1 ≤ k := (le_max_right _ 1).trans hk; positivity
    have hνk : ‖ν k‖ ≤ (1 + δ) ^ k := by
      have hp := Real.rpow_le_rpow (by positivity)
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp (hK₁ k hk1)).le hk_pos.le
      rwa [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hp
    have hφkn : ((k + n).factorial : ℝ) *
        ‖iteratedDeriv (k + n) φ 0 / ((k + n).factorial : ℂ)‖ ≤ (α + δ) ^ (k + n) := by
      have hp := Real.rpow_le_rpow (by positivity)
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp
          (hK₂ (k + n) hk2)).le hkn_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hkn_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hp
    have hfac_le : (k.factorial : ℝ) ≤ ((k + n).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k n)
    dsimp only [c]; rw [norm_mul]
    calc (k.factorial : ℝ) * (‖ν k‖ * ‖iteratedDeriv (k + n) φ 0 / ((k + n).factorial : ℂ)‖)
        ≤ ‖ν k‖ * (((k + n).factorial : ℝ) *
            ‖iteratedDeriv (k + n) φ 0 / ((k + n).factorial : ℂ)‖) := by
          rw [← mul_assoc, mul_comm (k.factorial : ℝ), mul_assoc]; gcongr
      _ ≤ (1 + δ) ^ k * (α + δ) ^ (k + n) := mul_le_mul hνk hφkn (by positivity) (by positivity)
      _ = (α + δ) ^ n * ((1 + δ) * (α + δ)) ^ k := by rw [pow_add, mul_pow]; ring
      _ ≤ (α + δ) ^ n * (α + ε) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod_le k) (by positivity)
      _ ≤ M * (α + ε) ^ k :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)

/-- Closure of `IsExponentialTypeLE α` (`0 ≤ α`) under complex differentiation. -/
theorem IsExponentialTypeLE.deriv {α : ℝ} (hα : 0 ≤ α) {φ : ℂ → ℂ}
    (hφ : IsExponentialTypeLE α φ) : IsExponentialTypeLE α (_root_.deriv φ) := by
  obtain ⟨hd, hbd⟩ := isExponentialTypeLE_iff.mp hφ
  refine isExponentialTypeLE_iff.mpr ⟨differentiableOn_univ.mp
    (hd.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hbd ε hε
  refine ⟨C * Real.exp (α + ε), by positivity, fun z ↦ ?_⟩
  simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    hd.diffContOnCl (c := z) fun w hw ↦ by
      have hwn : ‖w‖ ≤ ‖z‖ + 1 := by
        have h1 : ‖w - z‖ = 1 := by simpa [dist_eq_norm] using hw
        calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
          _ = ‖z‖ + 1 := by rw [h1]
      calc ‖φ w‖ ≤ C * Real.exp ((α + ε) * ‖w‖) := hb w
        _ ≤ C * Real.exp ((α + ε) * (‖z‖ + 1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hwn (by linarith))) hC
        _ = C * Real.exp (α + ε) * Real.exp ((α + ε) * ‖z‖) := by
            rw [mul_add, mul_one, Real.exp_add]; ring

/-- Closure of `IsExponentialTypeLE α` (`0 ≤ α`) under `k`-fold complex differentiation. -/
theorem IsExponentialTypeLE.iteratedDeriv {α : ℝ} (hα : 0 ≤ α) {φ : ℂ → ℂ}
    (hφ : IsExponentialTypeLE α φ) (k : ℕ) :
    IsExponentialTypeLE α (_root_.iteratedDeriv k φ) := by
  induction k with
  | zero => simpa using hφ
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hα

/-- Sum of two entire functions of exponential types `≤ α₁` and `≤ α₂` has type `≤ max α₁ α₂`. -/
theorem IsExponentialTypeLE.add_max {α₁ α₂ : ℝ} {φ₁ φ₂ : ℂ → ℂ}
    (h₁ : IsExponentialTypeLE α₁ φ₁) (h₂ : IsExponentialTypeLE α₂ φ₂) :
    IsExponentialTypeLE (max α₁ α₂) (φ₁ + φ₂) :=
  (h₁.mono (le_max_left α₁ α₂)).add (h₂.mono (le_max_right α₁ α₂))

/-- Linear combination of two entire functions of types `≤ α₁, α₂` has type `≤ max α₁ α₂`. -/
theorem IsExponentialTypeLE.linear_comb {α₁ α₂ : ℝ} {φ₁ φ₂ : ℂ → ℂ} (c₁ c₂ : ℂ)
    (h₁ : IsExponentialTypeLE α₁ φ₁) (h₂ : IsExponentialTypeLE α₂ φ₂) :
    IsExponentialTypeLE (max α₁ α₂) (c₁ • φ₁ + c₂ • φ₂) :=
  IsExponentialTypeLE.add_max (h₁.smul c₁) (h₂.smul c₂)

/-- Product of two entire functions of exponential types `≤ α₁` and `≤ α₂` has type `≤ α₁ + α₂`. -/
theorem IsExponentialTypeLE.mul_add {α₁ α₂ : ℝ} {φ₁ φ₂ : ℂ → ℂ}
    (h₁ : IsExponentialTypeLE α₁ φ₁) (h₂ : IsExponentialTypeLE α₂ φ₂) :
    IsExponentialTypeLE (α₁ + α₂) (φ₁ * φ₂) :=
  h₁.mul h₂

end ExponentialType

/-! ### 2. The Bernstein Space `Complex.BernsteinSpace α` -/

/-- The *Bernstein space* `B_α` (`Complex.BernsteinSpace α`) of entire functions `φ : ℂ → ℂ` of
exponential type at most `α` whose restriction to the real axis `ℝ` is bounded. -/
structure BernsteinSpace (α : ℝ) where
  /-- Underlying entire function `ℂ → ℂ`. -/
  toFun : ℂ → ℂ
  /-- Exponential-type bound `IsExponentialTypeLE α toFun`. -/
  isExponentialTypeLE' : IsExponentialTypeLE α toFun
  /-- Boundedness of `x ↦ ‖toFun (x : ℂ)‖` on `ℝ`. -/
  bddAbove_range_norm_real' : BddAbove (Set.range fun x : ℝ ↦ ‖toFun (x : ℂ)‖)

namespace BernsteinSpace

section Basic

variable {α : ℝ}

/-- `FunLike` instance coercing elements of `BernsteinSpace α` to functions `ℂ → ℂ`. -/
instance instFunLike : FunLike (BernsteinSpace α) ℂ ℂ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[simp] theorem toFun_eq_coe (φ : BernsteinSpace α) : φ.toFun = ⇑φ := by rfl

@[simp] theorem coe_mk (f : ℂ → ℂ) (h₁ : IsExponentialTypeLE α f)
    (h₂ : BddAbove (Set.range fun x : ℝ ↦ ‖f (x : ℂ)‖)) :
    ⇑(⟨f, h₁, h₂⟩ : BernsteinSpace α) = f := by rfl

/-- Extensionality for `BernsteinSpace α` on `ℂ`. -/
@[ext] theorem ext {φ ψ : BernsteinSpace α} (h : ∀ z : ℂ, φ z = ψ z) : φ = ψ := DFunLike.ext φ ψ h

/-- Every element of `BernsteinSpace α` satisfies `IsExponentialTypeLE α`. -/
theorem isExponentialTypeLE (φ : BernsteinSpace α) : IsExponentialTypeLE α φ :=
  φ.isExponentialTypeLE'

/-- Every element of `BernsteinSpace α` is complex differentiable on `ℂ`. -/
theorem differentiable (φ : BernsteinSpace α) : Differentiable ℂ φ :=
  φ.isExponentialTypeLE'.differentiable

/-- Every element of `BernsteinSpace α` is continuous on `ℂ`. -/
theorem continuous (φ : BernsteinSpace α) : Continuous φ := φ.differentiable.continuous

/-- The norms `‖φ (x : ℂ)‖` for `x : ℝ` are bounded above. -/
theorem bddAbove_range_norm_real (φ : BernsteinSpace α) :
    BddAbove (Set.range fun x : ℝ ↦ ‖φ (x : ℂ)‖) := φ.bddAbove_range_norm_real'

/-- Real-line identity principle for `BernsteinSpace α`. -/
@[simp] theorem ext_real {φ ψ : BernsteinSpace α} : (∀ x : ℝ, φ (x : ℂ) = ψ (x : ℂ)) ↔ φ = ψ :=
  ⟨fun h ↦ DFunLike.ext' (φ.differentiable.eq_of_ofReal_eq ψ.differentiable h),
    fun h x ↦ by rw [h]⟩

/-- Zero element of `BernsteinSpace α`. -/
instance instZero : Zero (BernsteinSpace α) where
  zero := ⟨0, isExponentialTypeLE_iff.mpr
    ⟨differentiable_const 0, fun _ _ ↦ ⟨0, le_rfl, fun _ ↦ by simp⟩⟩,
    ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩⟩

@[simp, grind =] theorem coe_zero : ⇑(0 : BernsteinSpace α) = 0 := by rfl

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : BernsteinSpace α) z = 0 := by rfl

/-- Addition on `BernsteinSpace α`. -/
instance instAdd : Add (BernsteinSpace α) where
  add φ ψ := ⟨φ + ψ, by simpa using φ.isExponentialTypeLE.add_max ψ.isExponentialTypeLE, by
    obtain ⟨M₁, hM₁⟩ := φ.bddAbove_range_norm_real
    obtain ⟨M₂, hM₂⟩ := ψ.bddAbove_range_norm_real
    refine ⟨M₁ + M₂, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hM₁ ⟨x, rfl⟩) (hM₂ ⟨x, rfl⟩))⟩

/-- Negation on `BernsteinSpace α`. -/
instance instNeg : Neg (BernsteinSpace α) where
  neg φ := ⟨-φ, by simpa using φ.isExponentialTypeLE.smul (-1 : ℂ), by
    obtain ⟨M, hM⟩ := φ.bddAbove_range_norm_real
    exact ⟨M, by rintro _ ⟨x, rfl⟩; simpa using hM ⟨x, rfl⟩⟩⟩

/-- Subtraction on `BernsteinSpace α`. -/
instance instSub : Sub (BernsteinSpace α) where
  sub φ ψ := ⟨φ - ψ, by
    simpa [sub_eq_add_neg] using φ.isExponentialTypeLE.add_max (ψ.isExponentialTypeLE.smul (-1)),
    by obtain ⟨M₁, hM₁⟩ := φ.bddAbove_range_norm_real
       obtain ⟨M₂, hM₂⟩ := ψ.bddAbove_range_norm_real
       refine ⟨M₁ + M₂, ?_⟩
       rintro _ ⟨x, rfl⟩
       exact (norm_sub_le _ _).trans (add_le_add (hM₁ ⟨x, rfl⟩) (hM₂ ⟨x, rfl⟩))⟩

/-- Scalar multiplication by `ℂ` on `BernsteinSpace α`. -/
instance instSMul : SMul ℂ (BernsteinSpace α) where
  smul c φ := ⟨c • ⇑φ, φ.isExponentialTypeLE.smul c, by
    obtain ⟨M, hM⟩ := φ.bddAbove_range_norm_real
    refine ⟨‖c‖ * M, ?_⟩
    rintro _ ⟨x, rfl⟩; dsimp only; rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨x, rfl⟩) (norm_nonneg c)⟩

/-- Natural-number scalar multiplication on `BernsteinSpace α`. -/
instance instNSMul : SMul ℕ (BernsteinSpace α) where smul n φ := (n : ℂ) • φ

/-- Integer scalar multiplication on `BernsteinSpace α`. -/
instance instZSMul : SMul ℤ (BernsteinSpace α) where smul n φ := (n : ℂ) • φ

@[simp, grind =] theorem coe_add (φ ψ : BernsteinSpace α) : ⇑(φ + ψ) = ⇑φ + ⇑ψ := by rfl

@[simp, grind =] theorem add_apply (φ ψ : BernsteinSpace α) (z : ℂ) :
    (φ + ψ) z = φ z + ψ z := by rfl

@[simp, grind =] theorem coe_neg (φ : BernsteinSpace α) : ⇑(-φ) = -⇑φ := by rfl

@[simp, grind =] theorem neg_apply (φ : BernsteinSpace α) (z : ℂ) : (-φ) z = -φ z := by rfl

@[simp, grind =] theorem coe_sub (φ ψ : BernsteinSpace α) : ⇑(φ - ψ) = ⇑φ - ⇑ψ := by rfl

@[simp, grind =] theorem sub_apply (φ ψ : BernsteinSpace α) (z : ℂ) :
    (φ - ψ) z = φ z - ψ z := by rfl

@[simp, grind =] theorem coe_smul (c : ℂ) (φ : BernsteinSpace α) : ⇑(c • φ) = c • ⇑φ := by rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (φ : BernsteinSpace α) (z : ℂ) :
    (c • φ) z = c * φ z := by rfl

/-- Additive commutative group structure on `BernsteinSpace α`. -/
instance instAddCommGroup : AddCommGroup (BernsteinSpace α) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun φ n ↦ funext fun z ↦ by change (n : ℂ) * φ z = n • φ z; rw [nsmul_eq_mul])
    (fun φ n ↦ funext fun z ↦ by change (n : ℂ) * φ z = n • φ z; rw [zsmul_eq_mul])

/-- Pointwise evaluation of a finite sum in `BernsteinSpace α`. -/
@[simp, grind =] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → BernsteinSpace α) (z : ℂ) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Uniform norm on `ℝ` for `BernsteinSpace α`: `‖φ‖ = ⨆ x : ℝ, ‖φ (x : ℂ)‖`. -/
instance instNorm : Norm (BernsteinSpace α) where norm φ := ⨆ x : ℝ, ‖φ (x : ℂ)‖

/-- Definitional formula for the norm on `BernsteinSpace α`. -/
theorem norm_def (φ : BernsteinSpace α) : ‖φ‖ = ⨆ x : ℝ, ‖φ (x : ℂ)‖ := by rfl

/-- Pointwise real-axis bound `‖φ (x : ℂ)‖ ≤ ‖φ‖`. -/
theorem norm_apply_real_le (φ : BernsteinSpace α) (x : ℝ) : ‖φ (x : ℂ)‖ ≤ ‖φ‖ :=
  le_ciSup φ.bddAbove_range_norm_real x

/-- Characterization of `‖φ‖ ≤ M` for `0 ≤ M` by pointwise bounds on `ℝ`. -/
theorem norm_le_iff {φ : BernsteinSpace α} {M : ℝ} (hM : 0 ≤ M) :
    ‖φ‖ ≤ M ↔ ∀ x : ℝ, ‖φ (x : ℂ)‖ ≤ M :=
  ⟨fun h x ↦ (norm_apply_real_le φ x).trans h, fun h ↦ Real.iSup_le h hM⟩

/-- `NormedAddCommGroup` structure on `BernsteinSpace α` with norm `⨆ x : ℝ, ‖φ x‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BernsteinSpace α) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun φ ↦ ⨆ x : ℝ, ‖φ (x : ℂ)‖
      map_zero' := by simp
      add_le' := fun φ ψ ↦ Real.iSup_le (fun x ↦ (norm_add_le _ _).trans
        (add_le_add (norm_apply_real_le φ x) (norm_apply_real_le ψ x)))
        (add_nonneg ((norm_nonneg (φ 0)).trans (norm_apply_real_le φ 0))
          ((norm_nonneg (ψ 0)).trans (norm_apply_real_le ψ 0)))
      neg' := fun φ ↦ by simp
      eq_zero_of_map_eq_zero' := fun φ h0 ↦
        ext_real.mp fun x ↦ norm_le_zero_iff.mp ((norm_apply_real_le φ x).trans h0.le) }

/-- Complex module structure on `BernsteinSpace α`. -/
instance instModule : Module ℂ (BernsteinSpace α) :=
  DFunLike.coe_injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- `NormedSpace ℂ` structure on `BernsteinSpace α`. -/
instance instNormedSpace : NormedSpace ℂ (BernsteinSpace α) where
  norm_smul_le c φ := (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg φ))).mpr fun x ↦ by
    rw [smul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_apply_real_le φ x) (norm_nonneg c)

/-- Every element of `BernsteinSpace α` belongs to `PaperLib.Complex.MemBernsteinLp ⊤ α`. -/
theorem memBernsteinLp (φ : BernsteinSpace α) : PaperLib.Complex.MemBernsteinLp ⊤ α φ :=
  PaperLib.Complex.memBernsteinLp_top_iff.mpr
    ⟨φ.isExponentialTypeLE, ‖φ‖, norm_nonneg φ, norm_apply_real_le φ⟩

/-- Linear isometric restriction embedding `BernsteinSpace α →ₗᵢ[ℂ] (ℝ →ᵇ ℂ)`. -/
def toBoundedContinuousFunction (α : ℝ) : BernsteinSpace α →ₗᵢ[ℂ] (ℝ →ᵇ ℂ) where
  toFun φ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ φ (x : ℂ)) (φ.continuous.comp Complex.continuous_ofReal) ‖φ‖
    (norm_apply_real_le φ)
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' φ := by
    set F : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ℝ ↦ φ (x : ℂ)) (φ.continuous.comp Complex.continuous_ofReal) ‖φ‖
      (norm_apply_real_le φ)
    exact le_antisymm
      ((BoundedContinuousFunction.norm_le (norm_nonneg φ)).mpr fun x ↦ norm_apply_real_le φ x)
      ((norm_le_iff (norm_nonneg F)).mpr fun x ↦ BoundedContinuousFunction.norm_coe_le_norm F x)

@[simp, grind =] theorem toBoundedContinuousFunction_apply (φ : BernsteinSpace α) (x : ℝ) :
    toBoundedContinuousFunction α φ x = φ (x : ℂ) := by rfl

/-- Canonical linear isometric inclusion `BernsteinSpace α →ₗᵢ[ℂ] BernsteinSpace β` for `α ≤ β`. -/
def incl {α β : ℝ} (h : α ≤ β) : BernsteinSpace α →ₗᵢ[ℂ] BernsteinSpace β where
  toFun φ := ⟨φ, φ.isExponentialTypeLE.mono h, φ.bddAbove_range_norm_real⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =] theorem incl_apply {α β : ℝ} (h : α ≤ β) (φ : BernsteinSpace α) (z : ℂ) :
    incl h φ z = φ z := by rfl

/-- Constant entire function `z ↦ c` as an element of `BernsteinSpace α` for `0 ≤ α`. -/
def const (α : ℝ) (hα : 0 ≤ α) (c : ℂ) : BernsteinSpace α where
  toFun _ := c
  isExponentialTypeLE' := isExponentialTypeLE_iff.mpr ⟨differentiable_const c, fun ε hε ↦
    ⟨‖c‖, norm_nonneg c, fun z ↦
      le_mul_of_one_le_right (norm_nonneg c)
        (Real.one_le_exp (mul_nonneg (by linarith) (norm_nonneg z)))⟩⟩
  bddAbove_range_norm_real' := ⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

@[simp, grind =] theorem const_apply (α : ℝ) (hα : 0 ≤ α) (c z : ℂ) : const α hα c z = c := by rfl

@[simp] theorem norm_const (α : ℝ) (hα : 0 ≤ α) (c : ℂ) : ‖const α hα c‖ = ‖c‖ :=
  le_antisymm ((norm_le_iff (norm_nonneg c)).mpr fun _ ↦ le_rfl)
    (norm_apply_real_le (const α hα c) 0)

private lemma norm_cexp_I_mul_le {α t : ℝ} (hα : 0 ≤ α) (ht : |t| ≤ α) (z : ℂ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * z)‖ ≤ Real.exp (α * ‖z‖) := by
  have hre : (Complex.I * (t : ℂ) * z).re = -t * z.im := by simp [mul_re, mul_im]
  rw [Complex.norm_exp, hre]
  refine Real.exp_le_exp.mpr ?_
  calc -t * z.im ≤ |-t * z.im| := le_abs_self _
    _ = |t| * |z.im| := by rw [abs_mul, abs_neg]
    _ ≤ α * ‖z‖ := mul_le_mul ht (Complex.abs_im_le_norm z) (abs_nonneg _) hα

private lemma norm_cexp_I_mul_ofReal (t x : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Complex exponential character `z ↦ exp (I * t * z)` in `BernsteinSpace α` (`0 ≤ α, |t| ≤ α`). -/
def expChar (α t : ℝ) (hα : 0 ≤ α) (ht : |t| ≤ α) : BernsteinSpace α where
  toFun z := Complex.exp (Complex.I * (t : ℂ) * z)
  isExponentialTypeLE' := isExponentialTypeLE_iff.mpr ⟨by fun_prop, fun ε hε ↦
    ⟨1, zero_le_one, fun z ↦ by
      rw [one_mul]
      exact (norm_cexp_I_mul_le hα ht z).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)))⟩⟩
  bddAbove_range_norm_real' := ⟨1, by rintro _ ⟨x, rfl⟩; exact (norm_cexp_I_mul_ofReal t x).le⟩

@[simp, grind =] theorem expChar_apply (α t : ℝ) (hα : 0 ≤ α) (ht : |t| ≤ α) (z : ℂ) :
    expChar α t hα ht z = Complex.exp (Complex.I * (t : ℂ) * z) := by rfl

@[simp] theorem norm_expChar (α t : ℝ) (hα : 0 ≤ α) (ht : |t| ≤ α) : ‖expChar α t hα ht‖ = 1 :=
  le_antisymm ((norm_le_iff zero_le_one).mpr fun x ↦ (norm_cexp_I_mul_ofReal t x).le)
    ((norm_cexp_I_mul_ofReal t 0).symm.trans_le (norm_apply_real_le (expChar α t hα ht) 0))

/-- Fourier–Laplace integral `z ↦ ∫ t in Icc (-α) α, f t * exp (I * t * z)` of an `L¹` function
on `[-α, α]` (`0 ≤ α`) as an element of `BernsteinSpace α`. -/
def ofIntegrableOnIcc (α : ℝ) (hα : 0 ≤ α) (f : ℝ → ℂ)
    (hf : IntegrableOn f (Icc (-α) α) volume) : BernsteinSpace α where
  toFun z := ∫ t in Icc (-α) α, f t * Complex.exp (Complex.I * (t : ℂ) * z)
  isExponentialTypeLE' := by
    have heq : (fun z : ℂ ↦ ∫ t in Icc (-α) α, f t * Complex.exp (Complex.I * (t : ℂ) * z)) =
        (fun z : ℂ ↦ ∫ t in (-α)..α, f t * Complex.exp (-z * (t : ℂ))) ∘
          fun y : ℂ ↦ -Complex.I * y := by
      ext z; dsimp only [Function.comp_apply]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      exact intervalIntegral.integral_congr fun t _ ↦ by congr 2; ring
    have hdiff : Differentiable ℂ
        (fun z : ℂ ↦ ∫ t in Icc (-α) α, f t * Complex.exp (Complex.I * (t : ℂ) * z)) := by
      rw [heq]
      exact (TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul
        (f := f) (a := -α) (b := α)).comp (differentiable_id.const_mul (-Complex.I))
    refine isExponentialTypeLE_iff.mpr ⟨hdiff,
      fun ε hε ↦ ⟨∫ t in Icc (-α) α, ‖f t‖, integral_nonneg fun _ ↦ norm_nonneg _, fun z ↦ ?_⟩⟩
    calc ‖∫ t in Icc (-α) α, f t * Complex.exp (Complex.I * (t : ℂ) * z)‖
        ≤ ∫ t in Icc (-α) α, ‖f t * Complex.exp (Complex.I * (t : ℂ) * z)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Icc (-α) α, ‖f t‖ * Real.exp ((α + ε) * ‖z‖) := by
          refine setIntegral_mono_on ((hf.mul_continuousOn
            (by fun_prop : Continuous fun t : ℝ ↦
              Complex.exp (Complex.I * (t : ℂ) * z)).continuousOn isCompact_Icc).norm)
            (hf.norm.mul_const _) measurableSet_Icc fun t ht ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((norm_cexp_I_mul_le hα (abs_le.mpr ht) z).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))))
            (norm_nonneg _)
      _ = (∫ t in Icc (-α) α, ‖f t‖) * Real.exp ((α + ε) * ‖z‖) := integral_mul_const _ _
  bddAbove_range_norm_real' := ⟨∫ t in Icc (-α) α, ‖f t‖, by
    rintro _ ⟨x, rfl⟩; dsimp only
    exact (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
        rw [norm_mul, norm_cexp_I_mul_ofReal, mul_one])⟩

@[simp, grind =] theorem ofIntegrableOnIcc_apply (α : ℝ) (hα : 0 ≤ α) (f : ℝ → ℂ)
    (hf : IntegrableOn f (Icc (-α) α) volume) (z : ℂ) :
    ofIntegrableOnIcc α hα f hf z =
      ∫ t in Icc (-α) α, f t * Complex.exp (Complex.I * (t : ℂ) * z) := by rfl

/-- Fourier–Stieltjes integral `z ↦ ∫ t in Icc (-α) α, g t * exp (I * t * z) ∂μ` of a bounded
measurable density `g` with respect to a finite Borel measure `μ` on `ℝ` (`0 ≤ α`). -/
def ofMeasureIcc (α : ℝ) (hα : 0 ≤ α) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g (μ.restrict (Icc (-α) α)))
    {B : ℝ} (hB : 0 ≤ B) (hg_bd : ∀ t ∈ Icc (-α) α, ‖g t‖ ≤ B) : BernsteinSpace α where
  toFun z := ∫ t in Icc (-α) α, g t * Complex.exp (Complex.I * (t : ℂ) * z) ∂μ
  isExponentialTypeLE' := by
    let μ₀ : Measure ℝ := μ.restrict (Icc (-α) α)
    have hcexp_meas : ∀ z : ℂ,
        AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * z)) μ₀ := fun z ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * z)).aestronglyMeasurable
    have hdiff : Differentiable ℂ
        (fun z : ℂ ↦ ∫ t, g t * Complex.exp (Complex.I * (t : ℂ) * z) ∂μ₀) := fun z₀ ↦ by
      let F : ℂ → ℝ → ℂ := fun z t ↦ g t * Complex.exp (Complex.I * (t : ℂ) * z)
      let F' : ℂ → ℝ → ℂ := fun z t ↦
        g t * (Complex.exp (Complex.I * (t : ℂ) * z) * (Complex.I * (t : ℂ)))
      have h_int : Integrable (F z₀) μ₀ :=
        (integrable_const (B * Real.exp (α * ‖z₀‖))).mono' (hg_meas.mul (hcexp_meas z₀))
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
            dsimp only [F]; rw [norm_mul]
            exact mul_le_mul (hg_bd t ht) (norm_cexp_I_mul_le hα (abs_le.mpr ht) z₀)
              (norm_nonneg _) hB)
      have h_bd : ∀ᵐ t ∂μ₀, ∀ z ∈ ball z₀ 1, ‖F' z t‖ ≤ B * α * Real.exp (α * (‖z₀‖ + 1)) :=
        ae_restrict_of_forall_mem measurableSet_Icc fun t ht z hz ↦ by
          have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
            have := norm_sub_norm_le z z₀; rw [mem_ball_iff_norm] at hz; linarith
          dsimp only [F']
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
          have hexp := (norm_cexp_I_mul_le hα (abs_le.mpr ht) z).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzn hα))
          exact (mul_le_mul (hg_bd t ht)
            (mul_le_mul hexp (abs_le.mpr ht) (abs_nonneg _) (Real.exp_nonneg _))
            (by positivity) hB).trans_eq (by ring)
      have h_deriv : ∀ᵐ t ∂μ₀, ∀ z ∈ ball z₀ 1, HasDerivAt (fun w ↦ F w t) (F' z t) z :=
        .of_forall fun t z _ ↦ by
          have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * (t : ℂ) * w) (Complex.I * (t : ℂ)) z := by
            simpa using (hasDerivAt_id' z).const_mul (Complex.I * (t : ℂ))
          exact hlin.cexp.const_mul (g t)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ one_pos)
        (.of_forall fun z ↦ hg_meas.mul (hcexp_meas z)) h_int
        (hg_meas.mul (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * z₀) * (Complex.I * (t : ℂ))).aestronglyMeasurable)
        h_bd (integrable_const _) h_deriv).2.differentiableAt
    refine isExponentialTypeLE_iff.mpr
      ⟨hdiff, fun ε hε ↦ ⟨B * μ.real (Icc (-α) α), by positivity, fun z ↦ ?_⟩⟩
    have hpt_bd : ∀ t ∈ Icc (-α) α,
        ‖g t * Complex.exp (Complex.I * (t : ℂ) * z)‖ ≤ B * Real.exp ((α + ε) * ‖z‖) :=
      fun t ht ↦ by
        rw [norm_mul]
        exact mul_le_mul (hg_bd t ht) ((norm_cexp_I_mul_le hα (abs_le.mpr ht) z).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))))
          (norm_nonneg _) hB
    calc ‖∫ t in Icc (-α) α, g t * Complex.exp (Complex.I * (t : ℂ) * z) ∂μ‖
        ≤ ∫ t in Icc (-α) α, ‖g t * Complex.exp (Complex.I * (t : ℂ) * z)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Icc (-α) α, B * Real.exp ((α + ε) * ‖z‖) ∂μ :=
          setIntegral_mono_on (((integrable_const (B * Real.exp ((α + ε) * ‖z‖))).mono'
            (hg_meas.mul (hcexp_meas z)) (ae_restrict_of_forall_mem measurableSet_Icc hpt_bd)).norm)
            (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Icc hpt_bd
      _ = B * μ.real (Icc (-α) α) * Real.exp ((α + ε) * ‖z‖) := by
          rw [setIntegral_const, smul_eq_mul]; ring
  bddAbove_range_norm_real' := ⟨B * μ.real (Icc (-α) α), by
    rintro _ ⟨x, rfl⟩; dsimp only
    have hpt_re : ∀ t ∈ Icc (-α) α,
        ‖g t * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ ≤ B := fun t ht ↦ by
      rw [norm_mul, norm_cexp_I_mul_ofReal, mul_one]; exact hg_bd t ht
    calc ‖∫ t in Icc (-α) α, g t * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂μ‖
        ≤ ∫ _ in Icc (-α) α, B ∂μ := (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on (((integrable_const B).mono' (hg_meas.mul (by fun_prop :
            Continuous fun t : ℝ ↦
              Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Icc hpt_re)).norm)
            (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Icc hpt_re)
      _ = B * μ.real (Icc (-α) α) := by rw [setIntegral_const, smul_eq_mul, mul_comm]⟩

@[simp, grind =] theorem ofMeasureIcc_apply (α : ℝ) (hα : 0 ≤ α) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g (μ.restrict (Icc (-α) α)))
    {B : ℝ} (hB : 0 ≤ B) (hg_bd : ∀ t ∈ Icc (-α) α, ‖g t‖ ≤ B) (z : ℂ) :
    ofMeasureIcc α hα μ hg_meas hB hg_bd z =
      ∫ t in Icc (-α) α, g t * Complex.exp (Complex.I * (t : ℂ) * z) ∂μ := by rfl

end Basic

/-! ### 3. Phragmén–Lindelöf Half-Plane Bound and Nonpositive Type Constancy -/

section PhragmenLindelof

/-- **Phragmén–Lindelöf half-plane bound** for `BernsteinSpace α` (`0 ≤ α`):
`‖φ z‖ ≤ exp (α * |z.im|) * ‖φ‖` for every `z : ℂ`. -/
theorem norm_apply_le_exp_im {α : ℝ} (_hα : 0 ≤ α) (φ : BernsteinSpace α) (z : ℂ) :
    ‖φ z‖ ≤ Real.exp (α * |z.im|) * ‖φ‖ :=
  (φ.isExponentialTypeLE.norm_le_mul_exp_abs_im_of_forall_real
    (norm_apply_real_le φ) z).trans_eq (mul_comm _ _)

/-- Every function in `BernsteinSpace α` with `α ≤ 0` is constant (`φ z = φ 0` for all `z : ℂ`). -/
theorem eq_const_of_nonpos {α : ℝ} (hα : α ≤ 0) (φ : BernsteinSpace α) (z : ℂ) :
    φ z = φ 0 := by
  let φ₀ : BernsteinSpace 0 := incl hα φ
  have hb : Bornology.IsBounded (Set.range ⇑φ₀) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨‖φ₀‖, by rintro _ ⟨w, rfl⟩; simpa using norm_apply_le_exp_im le_rfl φ₀ w⟩
  exact φ₀.differentiable.apply_eq_apply_of_bounded hb z 0

/-- Every function in `BernsteinSpace α` with negative type `α < 0` is identically zero. -/
theorem eq_zero_of_neg {α : ℝ} (hα : α < 0) (φ : BernsteinSpace α) : φ = 0 :=
  DFunLike.coe_injective (φ.isExponentialTypeLE.eq_zero_of_lt_zero hα)

end PhragmenLindelof

end BernsteinSpace

end PaperLib.Complex
