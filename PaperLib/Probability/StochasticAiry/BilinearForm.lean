module

public import PaperLib.Probability.StochasticAiry.FormCompactness
public import PaperLib.Probability.StochasticAiry.SlowOscillation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pathwise Stochastic Airy Bilinear Form and Gårding Coercivity

Constructs the pathwise integration-by-parts noise form `saoNoiseForm` and the symmetric
continuous stochastic Airy bilinear form
`saoBilinearForm β w W ω : SAOFormDomain w →L[ℝ] SAOFormDomain w →L[ℝ] ℝ`, proves pathwise
Gårding coercivity `exists_garding_saoBilinearForm`, establishes Borel measurability
(`measurable_saoBilinearForm`) and continuity congruence (`saoBilinearForm_congr_cont`), and proves
the finite-interval integration-by-parts formula `saoNoiseForm_saoEmbedCore_eq_neg_integral` on the
smooth compactly supported core `saoFormCore w`.

## Main declarations

* `ProbabilityTheory.saoNoiseForm`,
  `ProbabilityTheory.saoNoiseForm_symm`, `ProbabilityTheory.saoNoiseForm_zero_left`,
  `ProbabilityTheory.saoNoiseForm_zero_right`, `ProbabilityTheory.saoNoiseForm_zero_process`,
  `ProbabilityTheory.saoNoiseForm_add_left`, `ProbabilityTheory.saoNoiseForm_smul_left`,
  `ProbabilityTheory.abs_saoNoiseForm_le`: pathwise integration-by-parts noise form and its
  bilinearity, symmetry, and boundedness.
* `ProbabilityTheory.saoBilinearForm`, `ProbabilityTheory.saoBilinearForm_apply`,
  `ProbabilityTheory.saoBilinearForm_apply_coe`, `ProbabilityTheory.saoBilinearForm_apply_top`,
  `ProbabilityTheory.saoBilinearForm_symm`, `ProbabilityTheory.saoBilinearForm_zero_process`:
  continuous symmetric stochastic Airy bilinear form on `SAOFormDomain w`.
* `ProbabilityTheory.exists_garding_saoBilinearForm`: pathwise Gårding coercivity
  `‖u‖ ^ 2 / 2 ≤ saoBilinearForm β w W ω u u + γ * ‖saoToL2 w u‖ ^ 2`.
* `ProbabilityTheory.measurable_saoBilinearForm`, `ProbabilityTheory.saoBilinearForm_congr_cont`:
  Borel measurability when evaluations `W s` are measurable and congruence for continuous paths.
* `ProbabilityTheory.saoNoiseForm_saoEmbedCore_eq_neg_integral`: exact integration-by-parts
  evaluation on `saoFormCore w`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### 1. Partition, Majorant, and Pathwise Noise Form Helpers -/

section NoiseHelpers

private lemma Ioi_eq_iUnion_Ioc_nat :
    Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (n : ℝ) ((n : ℝ) + 1) := by
  ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
  refine ⟨fun hx ↦ ?_, fun ⟨n, hx1, _⟩ ↦ lt_of_le_of_lt (Nat.cast_nonneg n) hx1⟩
  let n : ℕ := ⌈x⌉₊ - 1
  have hceil : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
  refine ⟨n, ?_, ?_⟩
  · have h1 := Nat.ceil_lt_add_one hx.le
    have hc : (n : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by dsimp [n]; rw [Nat.cast_sub hceil, Nat.cast_one]
    linarith
  · have h2 : (n + 1 : ℕ) = ⌈x⌉₊ := Nat.sub_add_cancel hceil
    have hc : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hc, h2]; exact Nat.le_ceil x

private lemma pairwise_disjoint_Ioc_nat :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦ Set.Ioc (n : ℝ) ((n : ℝ) + 1)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  linarith [hxi.2, hxj.1]

private lemma Ioc_nat_subset_Ioi (n : ℕ) : Set.Ioc (n : ℝ) ((n : ℝ) + 1) ⊆ Set.Ioi (0 : ℝ) :=
  fun _ hx ↦ lt_of_le_of_lt (Nat.cast_nonneg n) hx.1

private lemma hasSum_setIntegral_Ioc_of_integrable {f : ℝ → ℝ}
    (hf : Integrable f saoHalfLineMeasure) :
    HasSum (fun n : ℕ ↦ ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), f x)
      (∫ x in Set.Ioi (0 : ℝ), f x) := by
  have hint : IntegrableOn f (⋃ n : ℕ, Set.Ioc (n : ℝ) ((n : ℝ) + 1)) volume := by
    change Integrable f (volume.restrict (⋃ n : ℕ, Set.Ioc (n : ℝ) ((n : ℝ) + 1)))
    rwa [← Ioi_eq_iUnion_Ioc_nat]
  have hsum := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_Ioc_nat hint
  change HasSum _ (∫ x in ⋃ n : ℕ, Set.Ioc (n : ℝ) ((n : ℝ) + 1), f x) at hsum
  rwa [← Ioi_eq_iUnion_Ioc_nat] at hsum

private lemma sqrt_nat_add_one_le_sqrt_add_one {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1)) :
    Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt x + 1 := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) hx.1.le
  have hsq : (n : ℝ) + 1 ≤ (Real.sqrt x + 1) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hx0]
    nlinarith [hx.1, Real.sqrt_nonneg x]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private abbrev saoCrossIntegrand {w : WithTop ℝ} (u v : SAOFormDomain w) (x : ℝ) : ℝ :=
  (saoDerivL2 w u : ℝ → ℝ) x * (saoToL2 w v : ℝ → ℝ) x +
    (saoToL2 w u : ℝ → ℝ) x * (saoDerivL2 w v : ℝ → ℝ) x

private abbrev saoCrossAbsIntegrand {w : WithTop ℝ} (u v : SAOFormDomain w) (x : ℝ) : ℝ :=
  |(saoDerivL2 w u : ℝ → ℝ) x| * |(saoToL2 w v : ℝ → ℝ) x| +
    |(saoToL2 w u : ℝ → ℝ) x| * |(saoDerivL2 w v : ℝ → ℝ) x|

private abbrev saoWeightedIntegrand (w : WithTop ℝ) (a b c : ℝ) (u : SAOFormDomain w)
    (x : ℝ) : ℝ :=
  a * (saoToL2 w u : ℝ → ℝ) x ^ 2 + b * (saoSqrtWeightL2 w u : ℝ → ℝ) x ^ 2 +
    c * (saoDerivL2 w u : ℝ → ℝ) x ^ 2

private def saoNoiseTermStep {Ω : Type*} {w : WithTop ℝ} (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain w) (n : ℕ) : ℝ :=
  (reflectedContMod W ((n + 1 : ℕ) : ℝ≥0) ω - reflectedContMod W (n : ℝ≥0) ω) *
    saoEval w u ((n : ℝ) + 1) * saoEval w v ((n : ℝ) + 1)

private def saoNoiseTermInt {Ω : Type*} {w : WithTop ℝ} (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain w) (n : ℕ) : ℝ :=
  ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
    saoCrossIntegrand u v x * (reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω)

private lemma integrable_saoDeriv_mul_saoToL2 (w : WithTop ℝ) (u v : SAOFormDomain w) :
    Integrable (fun x ↦ (saoDerivL2 w u : ℝ → ℝ) x * (saoToL2 w v : ℝ → ℝ) x)
      saoHalfLineMeasure :=
  (Lp.memLp (saoDerivL2 w u)).integrable_mul (Lp.memLp (saoToL2 w v))

private lemma integrableOn_saoCross_Ioc {w : WithTop ℝ} (u v : SAOFormDomain w) (n : ℕ) :
    IntegrableOn (saoCrossIntegrand u v) (Set.Ioc (n : ℝ) ((n : ℝ) + 1)) volume := by
  have h := ((integrable_saoDeriv_mul_saoToL2 w u v).add
    (integrable_saoDeriv_mul_saoToL2 w v u)).mono_measure
      (Measure.restrict_mono (Ioc_nat_subset_Ioi n) le_rfl)
  exact h.congr (Eventually.of_forall fun _ ↦ by
    dsimp only [saoCrossIntegrand, Pi.add_apply]; ring)

private lemma integrableOn_saoCrossAbs_Ioc {w : WithTop ℝ} (u v : SAOFormDomain w) (n : ℕ) :
    IntegrableOn (saoCrossAbsIntegrand u v) (Set.Ioc (n : ℝ) ((n : ℝ) + 1)) volume := by
  have h := ((integrable_saoDeriv_mul_saoToL2 w u v).abs.add
    (integrable_saoDeriv_mul_saoToL2 w v u).abs).mono_measure
      (Measure.restrict_mono (Ioc_nat_subset_Ioi n) le_rfl)
  exact h.congr (Eventually.of_forall fun _ ↦ by
    dsimp only [saoCrossAbsIntegrand, Pi.add_apply]; rw [abs_mul, abs_mul]; ring)

private lemma integrableOn_saoNoiseInt_Ioc {Ω : Type*} {w : WithTop ℝ} (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain w) (n : ℕ) :
    IntegrableOn (fun x ↦ saoCrossIntegrand u v x *
        (reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω))
      (Set.Ioc (n : ℝ) ((n : ℝ) + 1)) volume := by
  have hbd_ae : ∀ᵐ x ∂volume.restrict (Set.Ioc (n : ℝ) ((n : ℝ) + 1)),
      ‖reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω‖ ≤
        saoOscOnUnit W n ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa only [Real.norm_eq_abs] using
      abs_reflectedContMod_sub_le_saoOscOnUnit W n ω ⟨hx.1.le, hx.2⟩
  have hm := (integrableOn_saoCross_Ioc u v n).bdd_mul
    (((continuous_reflectedContMod W ω).comp continuous_real_toNNReal).sub
      continuous_const).aestronglyMeasurable hbd_ae
  exact hm.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma integrable_saoWeighted (w : WithTop ℝ) (a b c : ℝ) (u : SAOFormDomain w) :
    Integrable (saoWeightedIntegrand w a b c u) saoHalfLineMeasure :=
  (((Lp.memLp (saoToL2 w u)).integrable_sq.const_mul a).add
    ((Lp.memLp (saoSqrtWeightL2 w u)).integrable_sq.const_mul b)).add
    ((Lp.memLp (saoDerivL2 w u)).integrable_sq.const_mul c)

private lemma integral_Ioi_saoHalfLineL2_sq (g : SAOHalfLineL2) :
    ∫ x in Set.Ioi (0 : ℝ), (g : ℝ → ℝ) x ^ 2 = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, sq]

private lemma integral_Ioi_saoWeighted (w : WithTop ℝ) (a b c : ℝ) (u : SAOFormDomain w) :
    ∫ x in Set.Ioi (0 : ℝ), saoWeightedIntegrand w a b c u x =
      a * ‖saoToL2 w u‖ ^ 2 + b * ‖saoSqrtWeightL2 w u‖ ^ 2 + c * ‖saoDerivL2 w u‖ ^ 2 := by
  have i1 := (Lp.memLp (saoToL2 w u)).integrable_sq.const_mul a
  have i2 := (Lp.memLp (saoSqrtWeightL2 w u)).integrable_sq.const_mul b
  have i3 := (Lp.memLp (saoDerivL2 w u)).integrable_sq.const_mul c
  change ∫ x in Set.Ioi (0 : ℝ), ((a * _ + b * _) + c * _) = _
  rw [integral_add (i1.fun_add i2) i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_saoHalfLineL2_sq, integral_Ioi_saoHalfLineL2_sq, integral_Ioi_saoHalfLineL2_sq]

private lemma hasSum_saoMajorant (w : WithTop ℝ) (u : SAOFormDomain w) :
    HasSum (fun n : ℕ ↦ ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), saoWeightedIntegrand w 2 4 2 u x)
      (2 * ‖saoToL2 w u‖ ^ 2 + 4 * ‖saoSqrtWeightL2 w u‖ ^ 2 + 2 * ‖saoDerivL2 w u‖ ^ 2) := by
  simpa only [integral_Ioi_saoWeighted] using
    hasSum_setIntegral_Ioc_of_integrable (integrable_saoWeighted w 2 4 2 u)

private lemma integral_Ioi_abs_mul_abs_le (f g : SAOHalfLineL2) :
    ∫ x in Set.Ioi (0 : ℝ), |(f : ℝ → ℝ) x| * |(g : ℝ → ℝ) x| ≤ ‖f‖ * ‖g‖ := by
  let fa : SAOHalfLineL2 := (Lp.memLp f).abs.toLp _
  let ga : SAOHalfLineL2 := (Lp.memLp g).abs.toLp _
  have hl : ⟪fa, ga⟫_ℝ = ∫ x in Set.Ioi (0 : ℝ), |(f : ℝ → ℝ) x| * |(g : ℝ → ℝ) x| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).abs.coeFn_toLp, (Lp.memLp g).abs.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, Pi.abs_apply, Pi.abs_apply, mul_comm]
  have hnf : ‖fa‖ = ‖f‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).abs.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, hx, Pi.abs_apply,
      abs_mul_abs_self]
  have hng : ‖ga‖ = ‖g‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp g).abs.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, hx, Pi.abs_apply,
      abs_mul_abs_self]
  rw [← hl, ← hnf, ← hng]
  exact (le_abs_self _).trans (abs_real_inner_le_norm fa ga)

private lemma integrable_saoNoiseInt_density (w : WithTop ℝ) (u v : SAOFormDomain w) :
    Integrable (fun x ↦ (Real.sqrt x + 1) * saoCrossAbsIntegrand u v x) saoHalfLineMeasure := by
  have hleft : Integrable (fun x ↦ |(saoDerivL2 w u : ℝ → ℝ) x| *
      (|(saoSqrtWeightL2 w v : ℝ → ℝ) x| + |(saoToL2 w v : ℝ → ℝ) x|)) saoHalfLineMeasure :=
    (Lp.memLp (saoDerivL2 w u)).abs.integrable_mul
      ((Lp.memLp (saoSqrtWeightL2 w v)).abs.add (Lp.memLp (saoToL2 w v)).abs)
  have hright : Integrable (fun x ↦
      (|(saoSqrtWeightL2 w u : ℝ → ℝ) x| + |(saoToL2 w u : ℝ → ℝ) x|) *
        |(saoDerivL2 w v : ℝ → ℝ) x|) saoHalfLineMeasure :=
    ((Lp.memLp (saoSqrtWeightL2 w u)).abs.add (Lp.memLp (saoToL2 w u)).abs).integrable_mul
      (Lp.memLp (saoDerivL2 w v)).abs
  refine (hleft.add hright).congr ?_
  filter_upwards [saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 w u,
    saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 w v] with x hwu hwv
  rw [Pi.add_apply, hwu, hwv, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x),
    saoCrossAbsIntegrand]
  ring

private lemma abs_saoNoiseTermInt_le {Ω : Type*} {w : WithTop ℝ} (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain w) (n : ℕ) :
    |saoNoiseTermInt W ω u v n| ≤
      saoOscOnUnit W n ω * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), saoCrossAbsIntegrand u v x := by
  calc |saoNoiseTermInt W ω u v n|
      = ‖∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
          saoCrossIntegrand u v x *
            (reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω)‖ := rfl
    _ ≤ ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
          ‖saoCrossIntegrand u v x *
            (reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
          saoOscOnUnit W n ω * saoCrossAbsIntegrand u v x := by
        refine setIntegral_mono_ae_restrict (integrableOn_saoNoiseInt_Ioc W ω u v n).norm
          ((integrableOn_saoCrossAbs_Ioc u v n).const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs, abs_mul, mul_comm (saoOscOnUnit W n ω)]
        exact mul_le_mul ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]))
          (abs_reflectedContMod_sub_le_saoOscOnUnit W n ω ⟨hx.1.le, hx.2⟩) (abs_nonneg _)
          (by positivity)
    _ = saoOscOnUnit W n ω * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
          saoCrossAbsIntegrand u v x := integral_const_mul _ _

private lemma abs_saoNoiseTermInt_le_mul_density {Ω : Type*} {w : WithTop ℝ} (W : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (u v : SAOFormDomain w) {C₀ : ℝ} {n : ℕ}
    (hC₀ : saoOscOnUnit W n ω ≤ C₀ * Real.sqrt ((n : ℝ) + 1)) (hC₀_nn : 0 ≤ C₀) :
    |saoNoiseTermInt W ω u v n| ≤ C₀ * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
      ((|(saoSqrtWeightL2 w v : ℝ → ℝ) x| + |(saoToL2 w v : ℝ → ℝ) x|) *
          |(saoDerivL2 w u : ℝ → ℝ) x| +
        (|(saoSqrtWeightL2 w u : ℝ → ℝ) x| + |(saoToL2 w u : ℝ → ℝ) x|) *
          |(saoDerivL2 w v : ℝ → ℝ) x|) := by
  let dens : ℝ → ℝ := fun x ↦
    (|(saoSqrtWeightL2 w v : ℝ → ℝ) x| + |(saoToL2 w v : ℝ → ℝ) x|) * |(saoDerivL2 w u : ℝ → ℝ) x| +
      (|(saoSqrtWeightL2 w u : ℝ → ℝ) x| + |(saoToL2 w u : ℝ → ℝ) x|) * |(saoDerivL2 w v : ℝ → ℝ) x|
  have hdens_int : IntegrableOn dens (Set.Ioc (n : ℝ) ((n : ℝ) + 1)) volume := by
    have h1 := ((Lp.memLp (saoSqrtWeightL2 w v)).abs.add
      (Lp.memLp (saoToL2 w v)).abs).integrable_mul (Lp.memLp (saoDerivL2 w u)).abs
    have h2 := ((Lp.memLp (saoSqrtWeightL2 w u)).abs.add
      (Lp.memLp (saoToL2 w u)).abs).integrable_mul (Lp.memLp (saoDerivL2 w v)).abs
    exact (h1.add h2).mono_measure (Measure.restrict_mono (Ioc_nat_subset_Ioi n) le_rfl)
  calc |saoNoiseTermInt W ω u v n|
      ≤ C₀ * Real.sqrt ((n : ℝ) + 1) * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
          saoCrossAbsIntegrand u v x :=
        (abs_saoNoiseTermInt_le W ω u v n).trans (mul_le_mul_of_nonneg_right hC₀
          (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity))
    _ = C₀ * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
          Real.sqrt ((n : ℝ) + 1) * saoCrossAbsIntegrand u v x := by
        rw [mul_assoc, ← integral_const_mul]
    _ ≤ C₀ * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), dens x := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_ae_restrict
          ((integrableOn_saoCrossAbs_Ioc u v n).const_mul _) hdens_int ?_) hC₀_nn
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
            (saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 w u),
          ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
            (saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 w v),
          ae_restrict_mem measurableSet_Ioc] with x hwu hwv hx
        have hle := mul_le_mul_of_nonneg_right (sqrt_nat_add_one_le_sqrt_add_one hx)
          (by positivity : 0 ≤ saoCrossAbsIntegrand u v x)
        refine hle.trans_eq ?_
        dsimp only [dens, saoCrossAbsIntegrand]
        rw [hwu, hwv, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x)]; ring

private lemma summable_saoNoiseTerms {Ω : Type*} {w : WithTop ℝ} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hosc : HasSlowRatOsc W ω) (u v : SAOFormDomain w) :
    Summable (saoNoiseTermStep W ω u v) ∧ Summable (saoNoiseTermInt W ω u v) := by
  obtain ⟨C, hC_ge, hC⟩ := hasSlowRatOsc_sqrt_bound hosc
  have hC0 : 0 ≤ C := by linarith
  refine ⟨?_, ?_⟩
  · let maj (n : ℕ) : ℝ := C / 2 * ((∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
      saoWeightedIntegrand w 2 4 2 u x) +
      ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), saoWeightedIntegrand w 2 4 2 v x)
    have hmaj_sum : Summable maj :=
      ((hasSum_saoMajorant w u).summable.add (hasSum_saoMajorant w v).summable).mul_left (C / 2)
    refine Summable.of_norm_bounded hmaj_sum fun n ↦ ?_
    have hsq_nn : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
    have h2 : 2 * |saoEval w u ((n : ℝ) + 1)| * |saoEval w v ((n : ℝ) + 1)| ≤
        (saoEval w u ((n : ℝ) + 1)) ^ 2 + (saoEval w v ((n : ℝ) + 1)) ^ 2 := by
      nlinarith [sq_nonneg (|saoEval w u ((n : ℝ) + 1)| - |saoEval w v ((n : ℝ) + 1)|),
        sq_abs (saoEval w u ((n : ℝ) + 1)), sq_abs (saoEval w v ((n : ℝ) + 1))]
    rw [Real.norm_eq_abs, saoNoiseTermStep, abs_mul, abs_mul]
    calc |reflectedContMod W ((n + 1 : ℕ) : ℝ≥0) ω - reflectedContMod W (n : ℝ≥0) ω| *
          |saoEval w u ((n : ℝ) + 1)| * |saoEval w v ((n : ℝ) + 1)|
        ≤ (C * Real.sqrt ((n : ℝ) + 1)) *
            (|saoEval w u ((n : ℝ) + 1)| * |saoEval w v ((n : ℝ) + 1)|) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right
            ((abs_reflectedContMod_nat_succ_sub_le W n ω).trans (hC n)) (by positivity)
      _ ≤ (C / 2) * (Real.sqrt ((n : ℝ) + 1) * (saoEval w u ((n : ℝ) + 1)) ^ 2 +
            Real.sqrt ((n : ℝ) + 1) * (saoEval w v ((n : ℝ) + 1)) ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left h2 hsq_nn]
      _ ≤ maj n := by
          dsimp only [maj]
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · have h := sqrt_mul_sq_saoEval_add_one_le w u n
            simpa only [saoWeightedIntegrand] using h
          · have h := sqrt_mul_sq_saoEval_add_one_le w v n
            simpa only [saoWeightedIntegrand] using h
  · have hmaj_sum : Summable fun n : ℕ ↦ C * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
        (Real.sqrt x + 1) * saoCrossAbsIntegrand u v x :=
      (hasSum_setIntegral_Ioc_of_integrable
        (integrable_saoNoiseInt_density w u v)).summable.mul_left C
    refine Summable.of_norm_bounded hmaj_sum fun n ↦ ?_
    rw [Real.norm_eq_abs]
    have hbd := abs_saoNoiseTermInt_le_mul_density W ω u v (hC n) hC0
    refine hbd.trans_eq ?_
    congr 1
    refine integral_congr_ae ?_
    have h1 := ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
      (saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 w u)
    have h2 := ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
      (saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 w v)
    filter_upwards [h1, h2] with x hwu hwv
    rw [hwu, hwv, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x), saoCrossAbsIntegrand]
    ring

end NoiseHelpers

/-! ### 2. Pathwise Noise Form and Stochastic Airy Bilinear Form -/

section BilinearForm

/-- Pathwise integration-by-parts noise form `𝒩_{W, ω}(u, v)` on `SAOFormDomain w × SAOFormDomain w`
(vanishing on trajectories failing `HasSlowRatOsc`). -/
def saoNoiseForm {Ω : Type*} (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain w) : ℝ :=
  @ite ℝ (HasSlowRatOsc W ω) (Classical.propDecidable _)
    ((∑' n : ℕ, saoNoiseTermStep W ω u v n) - ∑' n : ℕ, saoNoiseTermInt W ω u v n) 0

private lemma saoNoiseForm_eq_ite {Ω : Type*} (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain w) :
    saoNoiseForm w W ω u v =
      @ite ℝ (HasSlowRatOsc W ω) (Classical.propDecidable _)
        ((∑' n : ℕ, saoNoiseTermStep W ω u v n) - ∑' n : ℕ, saoNoiseTermInt W ω u v n) 0 := rfl

/-- Definitional expansion of `ProbabilityTheory.saoNoiseForm`. -/
theorem saoNoiseForm_def {Ω : Type*} (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain w) :
    saoNoiseForm w W ω u v =
      @ite ℝ (HasSlowRatOsc W ω) (Classical.propDecidable _)
        ((∑' n : ℕ,
            (reflectedContMod W ((n + 1 : ℕ) : ℝ≥0) ω - reflectedContMod W (n : ℝ≥0) ω) *
              saoEval w u ((n : ℝ) + 1) * saoEval w v ((n : ℝ) + 1)) -
          ∑' n : ℕ, ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
            ((saoDerivL2 w u : ℝ → ℝ) x * (saoToL2 w v : ℝ → ℝ) x +
              (saoToL2 w u : ℝ → ℝ) x * (saoDerivL2 w v : ℝ → ℝ) x) *
              (reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω)) 0 := by rfl

private lemma saoNoiseForm_eq_of_pos {Ω : Type*} (w : WithTop ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hosc : HasSlowRatOsc W ω) (u v : SAOFormDomain w) :
    saoNoiseForm w W ω u v =
      (∑' n : ℕ, saoNoiseTermStep W ω u v n) - ∑' n : ℕ, saoNoiseTermInt W ω u v n := by
  rw [saoNoiseForm_eq_ite]
  exact @ite_eq_left_iff ℝ (HasSlowRatOsc W ω) (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ absurd hosc h

private lemma saoNoiseForm_eq_zero_of_neg {Ω : Type*} (w : WithTop ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hosc : ¬HasSlowRatOsc W ω) (u v : SAOFormDomain w) :
    saoNoiseForm w W ω u v = 0 := by
  rw [saoNoiseForm_eq_ite]
  exact @ite_eq_right_iff ℝ (HasSlowRatOsc W ω) (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ absurd h hosc

/-- Symmetry `saoNoiseForm w W ω u v = saoNoiseForm w W ω v u`. -/
theorem saoNoiseForm_symm {Ω : Type*} (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain w) :
    saoNoiseForm w W ω u v = saoNoiseForm w W ω v u := by
  by_cases hosc : HasSlowRatOsc W ω
  · rw [saoNoiseForm_eq_of_pos w hosc, saoNoiseForm_eq_of_pos w hosc]
    have hstep (n : ℕ) : saoNoiseTermStep W ω u v n = saoNoiseTermStep W ω v u n := by
      dsimp only [saoNoiseTermStep]; ring
    have hint (n : ℕ) : saoNoiseTermInt W ω u v n = saoNoiseTermInt W ω v u n := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
        dsimp only [saoCrossIntegrand]; ring
    simp_rw [hstep, hint]
  · rw [saoNoiseForm_eq_zero_of_neg w hosc, saoNoiseForm_eq_zero_of_neg w hosc]

/-- Left zero cancellation `saoNoiseForm w W ω 0 v = 0`. -/
@[simp]
theorem saoNoiseForm_zero_left {Ω : Type*} (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (v : SAOFormDomain w) :
    saoNoiseForm w W ω 0 v = 0 := by
  by_cases hosc : HasSlowRatOsc W ω
  · rw [saoNoiseForm_eq_of_pos w hosc]
    have hs0 : (fun n : ℕ ↦ saoNoiseTermStep W ω 0 v n) = fun _ ↦ 0 := funext fun n ↦ by
      dsimp only [saoNoiseTermStep]
      rw [← saoEvalCLM_apply, map_zero, mul_zero, zero_mul]
    have hi0 : (fun n : ℕ ↦ saoNoiseTermInt W ω 0 v n) = fun _ ↦ 0 := funext fun n ↦ by
      dsimp only [saoNoiseTermInt]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
          (Lp.coeFn_zero ℝ 2 saoHalfLineMeasure)] with x hx
      simp only [saoCrossIntegrand, map_zero, hx, Pi.zero_apply, zero_mul, add_zero]
    rw [hs0, hi0, tsum_zero, sub_self]
  · exact saoNoiseForm_eq_zero_of_neg w hosc 0 v

/-- Right zero cancellation `saoNoiseForm w W ω u 0 = 0`. -/
@[simp]
theorem saoNoiseForm_zero_right {Ω : Type*} (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u : SAOFormDomain w) :
    saoNoiseForm w W ω u 0 = 0 := by
  rw [saoNoiseForm_symm, saoNoiseForm_zero_left]

/-- Zero-process vanishing `saoNoiseForm w 0 ω u v = 0`. -/
@[simp]
theorem saoNoiseForm_zero_process {Ω : Type*} (w : WithTop ℝ) (ω : Ω)
    (u v : SAOFormDomain w) :
    saoNoiseForm w (0 : ℝ≥0 → Ω → ℝ) ω u v = 0 := by
  have hrefl (s : ℝ≥0) : reflectedContMod (0 : ℝ≥0 → Ω → ℝ) s ω = 0 :=
    reflectedContMod_eq_of_continuous continuous_const rfl s
  rw [saoNoiseForm_eq_of_pos w (hasSlowRatOsc_zero ω)]
  have hs : (fun n : ℕ ↦ saoNoiseTermStep (0 : ℝ≥0 → Ω → ℝ) ω u v n) = fun _ ↦ 0 :=
    funext fun n ↦ by simp [saoNoiseTermStep, hrefl]
  have hi : (fun n : ℕ ↦ saoNoiseTermInt (0 : ℝ≥0 → Ω → ℝ) ω u v n) = fun _ ↦ 0 :=
    funext fun n ↦ by simp [saoNoiseTermInt, hrefl]
  rw [hs, hi, tsum_zero, sub_self]

/-- Left additivity of `saoNoiseForm`. -/
theorem saoNoiseForm_add_left {Ω : Type*} (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u₁ u₂ v : SAOFormDomain w) :
    saoNoiseForm w W ω (u₁ + u₂) v = saoNoiseForm w W ω u₁ v + saoNoiseForm w W ω u₂ v := by
  by_cases hosc : HasSlowRatOsc W ω
  · rw [saoNoiseForm_eq_of_pos w hosc, saoNoiseForm_eq_of_pos w hosc, saoNoiseForm_eq_of_pos w hosc]
    have hs1 := summable_saoNoiseTerms hosc u₁ v
    have hs2 := summable_saoNoiseTerms hosc u₂ v
    have hstep (n : ℕ) : saoNoiseTermStep W ω (u₁ + u₂) v n =
        saoNoiseTermStep W ω u₁ v n + saoNoiseTermStep W ω u₂ v n := by
      dsimp only [saoNoiseTermStep]; rw [saoEval_add]; ring
    have hint (n : ℕ) : saoNoiseTermInt W ω (u₁ + u₂) v n =
        saoNoiseTermInt W ω u₁ v n + saoNoiseTermInt W ω u₂ v n := by
      have hae : (fun x ↦ saoCrossIntegrand (u₁ + u₂) v x *
            (reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω))
          =ᵐ[volume.restrict (Set.Ioc (n : ℝ) ((n : ℝ) + 1))] fun x ↦
            saoCrossIntegrand u₁ v x *
              (reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω) +
            saoCrossIntegrand u₂ v x *
              (reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
            (Lp.coeFn_add (saoDerivL2 w u₁) (saoDerivL2 w u₂)),
          ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
            (Lp.coeFn_add (saoToL2 w u₁) (saoToL2 w u₂))] with x hd ht
        rw [saoCrossIntegrand, map_add, map_add, hd, ht, Pi.add_apply, Pi.add_apply]; ring
      exact (integral_congr_ae hae).trans
        (integral_add (integrableOn_saoNoiseInt_Ioc W ω u₁ v n)
          (integrableOn_saoNoiseInt_Ioc W ω u₂ v n))
    simp_rw [hstep, hint, hs1.1.tsum_add hs2.1, hs1.2.tsum_add hs2.2]; ring
  · rw [saoNoiseForm_eq_zero_of_neg w hosc, saoNoiseForm_eq_zero_of_neg w hosc,
      saoNoiseForm_eq_zero_of_neg w hosc, add_zero]

/-- Left scalar homogeneity of `saoNoiseForm`. -/
theorem saoNoiseForm_smul_left {Ω : Type*} (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (c : ℝ) (u v : SAOFormDomain w) :
    saoNoiseForm w W ω (c • u) v = c * saoNoiseForm w W ω u v := by
  by_cases hosc : HasSlowRatOsc W ω
  · rw [saoNoiseForm_eq_of_pos w hosc, saoNoiseForm_eq_of_pos w hosc]
    have hstep (n : ℕ) : saoNoiseTermStep W ω (c • u) v n = c * saoNoiseTermStep W ω u v n := by
      dsimp only [saoNoiseTermStep]; rw [saoEval_smul]; ring
    have hint (n : ℕ) : saoNoiseTermInt W ω (c • u) v n = c * saoNoiseTermInt W ω u v n := by
      have hae : (fun x ↦ saoCrossIntegrand (c • u) v x *
            (reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω))
          =ᵐ[volume.restrict (Set.Ioc (n : ℝ) ((n : ℝ) + 1))] fun x ↦
            c * (saoCrossIntegrand u v x *
              (reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω)) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
            (Lp.coeFn_smul c (saoDerivL2 w u)),
          ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
            (Lp.coeFn_smul c (saoToL2 w u))] with x hd ht
        rw [saoCrossIntegrand, map_smul, map_smul, hd, ht, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
        ring
      exact (integral_congr_ae hae).trans (integral_const_mul c _)
    simp_rw [hstep, hint, tsum_mul_left]; ring
  · rw [saoNoiseForm_eq_zero_of_neg w hosc, saoNoiseForm_eq_zero_of_neg w hosc, mul_zero]

/-- Operator-norm boundedness of `saoNoiseForm w W ω` on `SAOFormDomain w`. -/
theorem abs_saoNoiseForm_le {Ω : Type*} (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : SAOFormDomain w, |saoNoiseForm w W ω u v| ≤ C * ‖u‖ * ‖v‖ := by
  by_cases hosc : HasSlowRatOsc W ω
  · obtain ⟨C₀, hC₀_ge, hC₀⟩ := hasSlowRatOsc_sqrt_bound hosc
    have hC₀_nn : 0 ≤ C₀ := by linarith
    refine ⟨8 * C₀, by positivity, fun u v ↦ ?_⟩
    by_cases hu : ‖u‖ = 0
    · rw [norm_eq_zero.mp hu, saoNoiseForm_zero_left, abs_zero]
      positivity
    by_cases hv : ‖v‖ = 0
    · rw [norm_eq_zero.mp hv, saoNoiseForm_zero_right, abs_zero]
      positivity
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    have hs := summable_saoNoiseTerms hosc u v
    rw [saoNoiseForm_eq_of_pos w hosc]
    let majU (n : ℕ) : ℝ := ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), saoWeightedIntegrand w 2 4 2 u x
    let majV (n : ℕ) : ℝ := ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), saoWeightedIntegrand w 2 4 2 v x
    have htsum_U : ∑' n, majU n ≤ 4 * ‖u‖ ^ 2 := by
      rw [(hasSum_saoMajorant w u).tsum_eq]
      nlinarith [norm_saoToL2_le w u, norm_saoSqrtWeightL2_le w u, norm_saoDerivL2_le w u,
        norm_saoFormDomain_sq w u]
    have htsum_V : ∑' n, majV n ≤ 4 * ‖v‖ ^ 2 := by
      rw [(hasSum_saoMajorant w v).tsum_eq]
      nlinarith [norm_saoToL2_le w v, norm_saoSqrtWeightL2_le w v, norm_saoDerivL2_le w v,
        norm_saoFormDomain_sq w v]
    have hstep_bd : |∑' n : ℕ, saoNoiseTermStep W ω u v n| ≤ 4 * C₀ * ‖u‖ * ‖v‖ := by
      let maj (n : ℕ) : ℝ := (C₀ / 2) * ((‖v‖ / ‖u‖) * majU n + (‖u‖ / ‖v‖) * majV n)
      have hmaj_sum : HasSum maj
          ((C₀ / 2) * ((‖v‖ / ‖u‖) * (∑' n, majU n) + (‖u‖ / ‖v‖) * (∑' n, majV n))) :=
        (((hasSum_saoMajorant w u).summable.hasSum.mul_left _).add
          ((hasSum_saoMajorant w v).summable.hasSum.mul_left _)).mul_left (C₀ / 2)
      have hpt (n : ℕ) : ‖saoNoiseTermStep W ω u v n‖ ≤ maj n := by
        rw [Real.norm_eq_abs, saoNoiseTermStep, abs_mul, abs_mul]
        have h2 : 2 * |saoEval w u ((n : ℝ) + 1)| * |saoEval w v ((n : ℝ) + 1)| ≤
            (‖v‖ / ‖u‖) * (saoEval w u ((n : ℝ) + 1)) ^ 2 +
              (‖u‖ / ‖v‖) * (saoEval w v ((n : ℝ) + 1)) ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt (‖v‖ / ‖u‖) * |saoEval w u ((n : ℝ) + 1)| -
              Real.sqrt (‖u‖ / ‖v‖) * |saoEval w v ((n : ℝ) + 1)|) ^ 2 := sq_nonneg _
          have hprod : Real.sqrt (‖v‖ / ‖u‖) * Real.sqrt (‖u‖ / ‖v‖) = 1 := by
            rw [← Real.sqrt_mul (by positivity)]
            have h1 : (‖v‖ / ‖u‖) * (‖u‖ / ‖v‖) = 1 := by field_simp [hu, hv]
            rw [h1, Real.sqrt_one]
          have hs1 : Real.sqrt (‖v‖ / ‖u‖) ^ 2 = ‖v‖ / ‖u‖ := Real.sq_sqrt (by positivity)
          have hs2 : Real.sqrt (‖u‖ / ‖v‖) ^ 2 = ‖u‖ / ‖v‖ := Real.sq_sqrt (by positivity)
          have hr1 : (Real.sqrt (‖v‖ / ‖u‖) * |saoEval w u ((n : ℝ) + 1)|) ^ 2 =
              (‖v‖ / ‖u‖) * (saoEval w u ((n : ℝ) + 1)) ^ 2 := by
            rw [mul_pow, hs1, sq_abs]
          have hr2 : (Real.sqrt (‖u‖ / ‖v‖) * |saoEval w v ((n : ℝ) + 1)|) ^ 2 =
              (‖u‖ / ‖v‖) * (saoEval w v ((n : ℝ) + 1)) ^ 2 := by
            rw [mul_pow, hs2, sq_abs]
          nlinarith
        have hsq_nn : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
        calc |reflectedContMod W ((n + 1 : ℕ) : ℝ≥0) ω - reflectedContMod W (n : ℝ≥0) ω| *
              |saoEval w u ((n : ℝ) + 1)| * |saoEval w v ((n : ℝ) + 1)|
            ≤ (C₀ * Real.sqrt ((n : ℝ) + 1)) *
                (|saoEval w u ((n : ℝ) + 1)| * |saoEval w v ((n : ℝ) + 1)|) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right
                ((abs_reflectedContMod_nat_succ_sub_le W n ω).trans (hC₀ n)) (by positivity)
          _ ≤ (C₀ / 2) * ((‖v‖ / ‖u‖) *
                (Real.sqrt ((n : ℝ) + 1) * (saoEval w u ((n : ℝ) + 1)) ^ 2) +
                (‖u‖ / ‖v‖) * (Real.sqrt ((n : ℝ) + 1) * (saoEval w v ((n : ℝ) + 1)) ^ 2)) := by
              have := mul_le_mul_of_nonneg_left h2 hsq_nn
              nlinarith
          _ ≤ maj n := by
              dsimp only [maj]
              refine mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left (by simpa only [saoWeightedIntegrand] using
                  sqrt_mul_sq_saoEval_add_one_le w u n) (by positivity))
                (mul_le_mul_of_nonneg_left (by simpa only [saoWeightedIntegrand] using
                  sqrt_mul_sq_saoEval_add_one_le w v n) (by positivity)))
                (by positivity)
      calc |∑' n : ℕ, saoNoiseTermStep W ω u v n|
          ≤ ∑' n : ℕ, ‖saoNoiseTermStep W ω u v n‖ := norm_tsum_le_tsum_norm hs.1.norm
        _ ≤ ∑' n : ℕ, maj n := hs.1.norm.tsum_le_tsum hpt hmaj_sum.summable
        _ = (C₀ / 2) * ((‖v‖ / ‖u‖) * (∑' n, majU n) + (‖u‖ / ‖v‖) * (∑' n, majV n)) :=
            hmaj_sum.tsum_eq
        _ ≤ (C₀ / 2) * ((‖v‖ / ‖u‖) * (4 * ‖u‖ ^ 2) + (‖u‖ / ‖v‖) * (4 * ‖v‖ ^ 2)) := by gcongr
        _ = 4 * C₀ * ‖u‖ * ‖v‖ := by field_simp [hu, hv]; ring
    have hint_bd : |∑' n : ℕ, saoNoiseTermInt W ω u v n| ≤ 4 * C₀ * ‖u‖ * ‖v‖ := by
      let dens (x : ℝ) : ℝ :=
        (|(saoSqrtWeightL2 w v : ℝ → ℝ) x| + |(saoToL2 w v : ℝ → ℝ) x|) *
          |(saoDerivL2 w u : ℝ → ℝ) x| +
        (|(saoSqrtWeightL2 w u : ℝ → ℝ) x| + |(saoToL2 w u : ℝ → ℝ) x|) *
          |(saoDerivL2 w v : ℝ → ℝ) x|
      have h12 : Integrable (fun x ↦
          (|(saoSqrtWeightL2 w v : ℝ → ℝ) x| + |(saoToL2 w v : ℝ → ℝ) x|) *
            |(saoDerivL2 w u : ℝ → ℝ) x|) saoHalfLineMeasure :=
        ((Lp.memLp (saoSqrtWeightL2 w v)).abs.add (Lp.memLp (saoToL2 w v)).abs).integrable_mul
          (Lp.memLp (saoDerivL2 w u)).abs
      have h21 : Integrable (fun x ↦
          (|(saoSqrtWeightL2 w u : ℝ → ℝ) x| + |(saoToL2 w u : ℝ → ℝ) x|) *
            |(saoDerivL2 w v : ℝ → ℝ) x|) saoHalfLineMeasure :=
        ((Lp.memLp (saoSqrtWeightL2 w u)).abs.add (Lp.memLp (saoToL2 w u)).abs).integrable_mul
          (Lp.memLp (saoDerivL2 w v)).abs
      have hdens_int : Integrable dens saoHalfLineMeasure := h12.add h21
      have hhs := (hasSum_setIntegral_Ioc_of_integrable hdens_int).mul_left C₀
      have hpt (n : ℕ) :
          ‖saoNoiseTermInt W ω u v n‖ ≤ C₀ * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), dens x := by
        rw [Real.norm_eq_abs]
        exact abs_saoNoiseTermInt_le_mul_density W ω u v (hC₀ n) hC₀_nn
      have hcs_half (a b : SAOFormDomain w) :
          ∫ x in Set.Ioi (0 : ℝ),
            (|(saoSqrtWeightL2 w b : ℝ → ℝ) x| + |(saoToL2 w b : ℝ → ℝ) x|) *
              |(saoDerivL2 w a : ℝ → ℝ) x| ≤ 2 * ‖b‖ * ‖a‖ := by
        have hadd : (fun x ↦ (|(saoSqrtWeightL2 w b : ℝ → ℝ) x| + |(saoToL2 w b : ℝ → ℝ) x|) *
              |(saoDerivL2 w a : ℝ → ℝ) x|) =
            (fun x ↦ |(saoSqrtWeightL2 w b : ℝ → ℝ) x| * |(saoDerivL2 w a : ℝ → ℝ) x|) +
              (fun x ↦ |(saoToL2 w b : ℝ → ℝ) x| * |(saoDerivL2 w a : ℝ → ℝ) x|) :=
          funext fun _ ↦ add_mul _ _ _
        have hi1 : Integrable (fun x ↦ |(saoSqrtWeightL2 w b : ℝ → ℝ) x| *
            |(saoDerivL2 w a : ℝ → ℝ) x|) saoHalfLineMeasure :=
          (Lp.memLp (saoSqrtWeightL2 w b)).abs.integrable_mul (Lp.memLp (saoDerivL2 w a)).abs
        have hi2 : Integrable (fun x ↦ |(saoToL2 w b : ℝ → ℝ) x| *
            |(saoDerivL2 w a : ℝ → ℝ) x|) saoHalfLineMeasure :=
          (Lp.memLp (saoToL2 w b)).abs.integrable_mul (Lp.memLp (saoDerivL2 w a)).abs
        have heq_int : ∫ x in Set.Ioi (0 : ℝ),
            (|(saoSqrtWeightL2 w b : ℝ → ℝ) x| + |(saoToL2 w b : ℝ → ℝ) x|) *
              |(saoDerivL2 w a : ℝ → ℝ) x| =
            (∫ x in Set.Ioi (0 : ℝ), |(saoSqrtWeightL2 w b : ℝ → ℝ) x| *
              |(saoDerivL2 w a : ℝ → ℝ) x|) +
            ∫ x in Set.Ioi (0 : ℝ), |(saoToL2 w b : ℝ → ℝ) x| *
              |(saoDerivL2 w a : ℝ → ℝ) x| := by
          rw [← integral_add hi1 hi2]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [add_mul])
        rw [heq_int]
        have h1 := integral_Ioi_abs_mul_abs_le (saoSqrtWeightL2 w b) (saoDerivL2 w a)
        have h2 := integral_Ioi_abs_mul_abs_le (saoToL2 w b) (saoDerivL2 w a)
        have h1' : ∫ x in Set.Ioi (0 : ℝ), |(saoSqrtWeightL2 w b : ℝ → ℝ) x| *
            |(saoDerivL2 w a : ℝ → ℝ) x| ≤ ‖b‖ * ‖a‖ :=
          h1.trans (mul_le_mul (norm_saoSqrtWeightL2_le w b) (norm_saoDerivL2_le w a)
            (norm_nonneg _) (norm_nonneg _))
        have h2' : ∫ x in Set.Ioi (0 : ℝ), |(saoToL2 w b : ℝ → ℝ) x| *
            |(saoDerivL2 w a : ℝ → ℝ) x| ≤ ‖b‖ * ‖a‖ :=
          h2.trans (mul_le_mul (norm_saoToL2_le w b) (norm_saoDerivL2_le w a)
            (norm_nonneg _) (norm_nonneg _))
        linarith
      have hint_dens : ∫ x in Set.Ioi (0 : ℝ), dens x ≤ 4 * ‖u‖ * ‖v‖ := by
        change ∫ x in Set.Ioi (0 : ℝ), (_ + _) ≤ _
        rw [integral_add h12 h21]
        linarith [hcs_half u v, hcs_half v u]
      calc |∑' n : ℕ, saoNoiseTermInt W ω u v n|
          ≤ ∑' n : ℕ, ‖saoNoiseTermInt W ω u v n‖ := norm_tsum_le_tsum_norm hs.2.norm
        _ ≤ ∑' n : ℕ, C₀ * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), dens x :=
            hs.2.norm.tsum_le_tsum hpt hhs.summable
        _ = C₀ * ∫ x in Set.Ioi (0 : ℝ), dens x := hhs.tsum_eq
        _ ≤ 4 * C₀ * ‖u‖ * ‖v‖ := by
            have := mul_le_mul_of_nonneg_left hint_dens hC₀_nn; linarith
    exact (abs_sub _ _).trans (by linarith)
  · refine ⟨0, le_rfl, fun u v ↦ ?_⟩
    rw [saoNoiseForm_eq_zero_of_neg w hosc, abs_zero]; simp

private def saoBoundaryTerm (w : WithTop ℝ) (u v : SAOFormDomain w) : ℝ :=
  w.recTopCoe 0 fun w₀ ↦ w₀ * saoTraceZero w u * saoTraceZero w v

private lemma saoBoundaryTerm_coe (w₀ : ℝ) (u v : SAOFormDomain (w₀ : WithTop ℝ)) :
    saoBoundaryTerm (w₀ : WithTop ℝ) u v =
      w₀ * saoTraceZero (w₀ : WithTop ℝ) u * saoTraceZero (w₀ : WithTop ℝ) v := rfl

private lemma saoBoundaryTerm_top (u v : SAOFormDomain ⊤) :
    saoBoundaryTerm ⊤ u v = 0 := rfl

private lemma saoBoundaryTerm_add_left (w : WithTop ℝ) (u₁ u₂ v : SAOFormDomain w) :
    saoBoundaryTerm w (u₁ + u₂) v = saoBoundaryTerm w u₁ v + saoBoundaryTerm w u₂ v := by
  cases w with
  | top => simp [saoBoundaryTerm_top]
  | coe w₀ => simp only [saoBoundaryTerm_coe, map_add]; ring

private lemma saoBoundaryTerm_add_right (w : WithTop ℝ) (u v₁ v₂ : SAOFormDomain w) :
    saoBoundaryTerm w u (v₁ + v₂) = saoBoundaryTerm w u v₁ + saoBoundaryTerm w u v₂ := by
  cases w with
  | top => simp [saoBoundaryTerm_top]
  | coe w₀ => simp only [saoBoundaryTerm_coe, map_add]; ring

private lemma saoBoundaryTerm_smul_left (w : WithTop ℝ) (c : ℝ) (u v : SAOFormDomain w) :
    saoBoundaryTerm w (c • u) v = c * saoBoundaryTerm w u v := by
  cases w with
  | top => simp [saoBoundaryTerm_top]
  | coe w₀ => simp only [saoBoundaryTerm_coe, map_smul, smul_eq_mul]; ring

private lemma saoBoundaryTerm_smul_right (w : WithTop ℝ) (c : ℝ) (u v : SAOFormDomain w) :
    saoBoundaryTerm w u (c • v) = c * saoBoundaryTerm w u v := by
  cases w with
  | top => simp [saoBoundaryTerm_top]
  | coe w₀ => simp only [saoBoundaryTerm_coe, map_smul, smul_eq_mul]; ring

private lemma saoBoundaryTerm_symm (w : WithTop ℝ) (u v : SAOFormDomain w) :
    saoBoundaryTerm w u v = saoBoundaryTerm w v u := by
  cases w with
  | top => rfl
  | coe w₀ => simp only [saoBoundaryTerm_coe]; ring

/-- The pathwise stochastic Airy bilinear form
`saoBilinearForm β w W ω : SAOFormDomain w →L[ℝ] SAOFormDomain w →L[ℝ] ℝ`. -/
def saoBilinearForm {Ω : Type*} (β : ℝ) (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    SAOFormDomain w →L[ℝ] SAOFormDomain w →L[ℝ] ℝ :=
  let C_n := Classical.choose (abs_saoNoiseForm_le w W ω)
  let hC_n := Classical.choose_spec (abs_saoNoiseForm_le w W ω)
  let bnd : ℝ := (w.recTopCoe 0 fun w₀ ↦ |w₀|) * ‖saoTraceZero w‖ ^ 2 +
    1 + 1 + |2 / Real.sqrt β| * C_n
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            saoBoundaryTerm w u v + ⟪saoDerivL2 w u, saoDerivL2 w v⟫_ℝ +
              ⟪saoSqrtWeightL2 w u, saoSqrtWeightL2 w v⟫_ℝ +
              (2 / Real.sqrt β) * saoNoiseForm w W ω u v
          map_add' := fun v₁ v₂ ↦ by
            have hn : saoNoiseForm w W ω u (v₁ + v₂) =
                saoNoiseForm w W ω u v₁ + saoNoiseForm w W ω u v₂ := by
              rw [saoNoiseForm_symm, saoNoiseForm_add_left, saoNoiseForm_symm w W ω v₁,
                saoNoiseForm_symm w W ω v₂]
            rw [saoBoundaryTerm_add_right, map_add, map_add, inner_add_right, inner_add_right, hn]
            ring
          map_smul' := fun c v ↦ by
            have hn : saoNoiseForm w W ω u (c • v) = c * saoNoiseForm w W ω u v := by
              rw [saoNoiseForm_symm, saoNoiseForm_smul_left, saoNoiseForm_symm w W ω v]
            rw [saoBoundaryTerm_smul_right, map_smul, map_smul, real_inner_smul_right,
              real_inner_smul_right, hn, RingHom.id_apply, smul_eq_mul]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          saoBoundaryTerm_add_left, map_add, inner_add_left, saoNoiseForm_add_left]
        ring
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          saoBoundaryTerm_smul_left, map_smul, real_inner_smul_left, saoNoiseForm_smul_left,
          smul_eq_mul, RingHom.id_apply]
        ring }
    bnd
    fun u v ↦ by
      have htr : |saoBoundaryTerm w u v| ≤
          (w.recTopCoe 0 fun w₀ ↦ |w₀|) * ‖saoTraceZero w‖ ^ 2 * ‖u‖ * ‖v‖ := by
        cases w with
        | top => simp [saoBoundaryTerm_top]
        | coe w₀ =>
          rw [saoBoundaryTerm_coe, WithTop.recTopCoe_coe]
          simp only [abs_mul]
          have h1 := (saoTraceZero (w₀ : WithTop ℝ)).le_opNorm u
          have h2 := (saoTraceZero (w₀ : WithTop ℝ)).le_opNorm v
          rw [Real.norm_eq_abs] at h1 h2
          calc |w₀| * |saoTraceZero (w₀ : WithTop ℝ) u| * |saoTraceZero (w₀ : WithTop ℝ) v|
              ≤ |w₀| * (‖saoTraceZero (w₀ : WithTop ℝ)‖ * ‖u‖) *
                  (‖saoTraceZero (w₀ : WithTop ℝ)‖ * ‖v‖) := by gcongr
            _ = |w₀| * ‖saoTraceZero (w₀ : WithTop ℝ)‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
      have hd : |⟪saoDerivL2 w u, saoDerivL2 w v⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_saoDerivL2_le w u)
          (norm_saoDerivL2_le w v) (norm_nonneg _) (norm_nonneg _))
      have hv : |⟪saoSqrtWeightL2 w u, saoSqrtWeightL2 w v⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_saoSqrtWeightL2_le w u)
          (norm_saoSqrtWeightL2_le w v) (norm_nonneg _) (norm_nonneg _))
      have hn : |(2 / Real.sqrt β) * saoNoiseForm w W ω u v| ≤
          |2 / Real.sqrt β| * C_n * ‖u‖ * ‖v‖ := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hC_n.2 u v) (abs_nonneg _)).trans_eq (by ring)
      change |saoBoundaryTerm w u v + ⟪saoDerivL2 w u, saoDerivL2 w v⟫_ℝ +
          ⟪saoSqrtWeightL2 w u, saoSqrtWeightL2 w v⟫_ℝ +
          (2 / Real.sqrt β) * saoNoiseForm w W ω u v| ≤ bnd * ‖u‖ * ‖v‖
      calc |(_ + _ + _ + _)|
          ≤ |saoBoundaryTerm w u v| + |⟪saoDerivL2 w u, saoDerivL2 w v⟫_ℝ| +
              |⟪saoSqrtWeightL2 w u, saoSqrtWeightL2 w v⟫_ℝ| +
              |(2 / Real.sqrt β) * saoNoiseForm w W ω u v| :=
            (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
              (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        _ ≤ bnd * ‖u‖ * ‖v‖ := by dsimp only [bnd]; linarith

/-- Explicit evaluation formula for `ProbabilityTheory.saoBilinearForm`. -/
theorem saoBilinearForm_apply {Ω : Type*} (β : ℝ) (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain w) :
    saoBilinearForm β w W ω u v =
      (w.recTopCoe 0 fun w₀ ↦ w₀ * saoTraceZero w u * saoTraceZero w v) +
        ⟪saoDerivL2 w u, saoDerivL2 w v⟫_ℝ + ⟪saoSqrtWeightL2 w u, saoSqrtWeightL2 w v⟫_ℝ +
        (2 / Real.sqrt β) * saoNoiseForm w W ω u v := by
  rfl

/-- Explicit evaluation formula for `ProbabilityTheory.saoBilinearForm` at `w = (w₀ : ℝ)`. -/
theorem saoBilinearForm_apply_coe {Ω : Type*} (β w₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain (w₀ : WithTop ℝ)) :
    saoBilinearForm β (w₀ : WithTop ℝ) W ω u v =
      w₀ * saoTraceZero (w₀ : WithTop ℝ) u * saoTraceZero (w₀ : WithTop ℝ) v +
        ⟪saoDerivL2 (w₀ : WithTop ℝ) u, saoDerivL2 (w₀ : WithTop ℝ) v⟫_ℝ +
        ⟪saoSqrtWeightL2 (w₀ : WithTop ℝ) u, saoSqrtWeightL2 (w₀ : WithTop ℝ) v⟫_ℝ +
        (2 / Real.sqrt β) * saoNoiseForm (w₀ : WithTop ℝ) W ω u v := by
  rw [saoBilinearForm_apply, WithTop.recTopCoe_coe]

/-- Explicit evaluation formula for `ProbabilityTheory.saoBilinearForm` at `w = ⊤`. -/
theorem saoBilinearForm_apply_top {Ω : Type*} (β : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain ⊤) :
    saoBilinearForm β ⊤ W ω u v =
      ⟪saoDerivL2 ⊤ u, saoDerivL2 ⊤ v⟫_ℝ + ⟪saoSqrtWeightL2 ⊤ u, saoSqrtWeightL2 ⊤ v⟫_ℝ +
        (2 / Real.sqrt β) * saoNoiseForm ⊤ W ω u v := by
  rw [saoBilinearForm_apply, WithTop.recTopCoe_top, zero_add]

/-- Symmetry `saoBilinearForm β w W ω u v = saoBilinearForm β w W ω v u`. -/
theorem saoBilinearForm_symm {Ω : Type*} (β : ℝ) (w : WithTop ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (u v : SAOFormDomain w) :
    saoBilinearForm β w W ω u v = saoBilinearForm β w W ω v u := by
  change saoBoundaryTerm w u v + ⟪saoDerivL2 w u, saoDerivL2 w v⟫_ℝ +
      ⟪saoSqrtWeightL2 w u, saoSqrtWeightL2 w v⟫_ℝ + (2 / Real.sqrt β) * saoNoiseForm w W ω u v =
    saoBoundaryTerm w v u + ⟪saoDerivL2 w v, saoDerivL2 w u⟫_ℝ +
      ⟪saoSqrtWeightL2 w v, saoSqrtWeightL2 w u⟫_ℝ + (2 / Real.sqrt β) * saoNoiseForm w W ω v u
  rw [saoBoundaryTerm_symm, real_inner_comm (saoDerivL2 w u),
    real_inner_comm (saoSqrtWeightL2 w u), saoNoiseForm_symm w W ω u v]

/-- Deterministic zero-noise evaluation of `saoBilinearForm β w 0 ω`. -/
@[simp]
theorem saoBilinearForm_zero_process {Ω : Type*} (β : ℝ) (w : WithTop ℝ) (ω : Ω)
    (u v : SAOFormDomain w) :
    saoBilinearForm β w (0 : ℝ≥0 → Ω → ℝ) ω u v =
      (w.recTopCoe 0 fun w₀ ↦ w₀ * saoTraceZero w u * saoTraceZero w v) +
        ⟪saoDerivL2 w u, saoDerivL2 w v⟫_ℝ + ⟪saoSqrtWeightL2 w u, saoSqrtWeightL2 w v⟫_ℝ := by
  rw [saoBilinearForm_apply, saoNoiseForm_zero_process, mul_zero, add_zero]

/-- **Pathwise Gårding coercivity**: for every sample point `ω`, there exists `γ : ℝ` such that
`‖u‖ ^ 2 / 2 ≤ saoBilinearForm β w W ω u u + γ * ‖saoToL2 w u‖ ^ 2` for all
`u : SAOFormDomain w`. -/
theorem exists_garding_saoBilinearForm {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ∃ γ : ℝ, ∀ u : SAOFormDomain w,
      ‖u‖ ^ 2 / 2 ≤ saoBilinearForm β w W ω u u + γ * ‖saoToL2 w u‖ ^ 2 := by
  have hbw : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ u : SAOFormDomain w,
      |saoBoundaryTerm w u u| ≤ (1 / 4) * ‖saoDerivL2 w u‖ ^ 2 + Cw * ‖saoToL2 w u‖ ^ 2 := by
    cases w with
    | top => exact ⟨0, le_rfl, fun _ ↦ by simp only [saoBoundaryTerm_top, abs_zero]; positivity⟩
    | coe w₀ =>
      let L₀ : ℝ := 1 / (8 * (|w₀| + 1))
      have hL₀ : 0 < L₀ := by dsimp only [L₀]; positivity
      refine ⟨|w₀| * (2 / L₀), by positivity, fun u ↦ ?_⟩
      have hsc := sq_saoTraceZero_le_scaled (w₀ : WithTop ℝ) u hL₀
      have hL₀_bd : |w₀| * (2 * L₀) ≤ 1 / 4 := by
        dsimp only [L₀]; rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc]
        have hpos : 0 < |w₀| + 1 := by positivity
        have heq1 :
            |w₀| * 2 * (1 * ((|w₀| + 1)⁻¹ * 8⁻¹)) = (|w₀| / (|w₀| + 1)) * (1 / 4) := by
          ring
        rw [heq1]
        have h1 : |w₀| / (|w₀| + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith [abs_nonneg w₀])
        linarith
      have heq : |saoBoundaryTerm (w₀ : WithTop ℝ) u u| =
          |w₀| * (saoTraceZero (w₀ : WithTop ℝ) u) ^ 2 := by
        rw [saoBoundaryTerm_coe, show w₀ * saoTraceZero (w₀ : WithTop ℝ) u *
            saoTraceZero (w₀ : WithTop ℝ) u = w₀ * (saoTraceZero (w₀ : WithTop ℝ) u) ^ 2 by ring,
          abs_mul, abs_of_nonneg (sq_nonneg (saoTraceZero (w₀ : WithTop ℝ) u))]
      rw [heq]
      calc |w₀| * (saoTraceZero (w₀ : WithTop ℝ) u) ^ 2
          ≤ |w₀| * ((2 / L₀) * ‖saoToL2 (w₀ : WithTop ℝ) u‖ ^ 2 +
              (2 * L₀) * ‖saoDerivL2 (w₀ : WithTop ℝ) u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsc (abs_nonneg _)
        _ = (|w₀| * (2 * L₀)) * ‖saoDerivL2 (w₀ : WithTop ℝ) u‖ ^ 2 +
              (|w₀| * (2 / L₀)) * ‖saoToL2 (w₀ : WithTop ℝ) u‖ ^ 2 := by ring
        _ ≤ (1 / 4) * ‖saoDerivL2 (w₀ : WithTop ℝ) u‖ ^ 2 +
              (|w₀| * (2 / L₀)) * ‖saoToL2 (w₀ : WithTop ℝ) u‖ ^ 2 := by gcongr
  have hnoise : ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ u : SAOFormDomain w,
      |(2 / Real.sqrt β) * saoNoiseForm w W ω u u| ≤
        (1 / 4) * ‖saoDerivL2 w u‖ ^ 2 + (1 / 4) * ‖saoSqrtWeightL2 w u‖ ^ 2 +
          Cn * ‖saoToL2 w u‖ ^ 2 := by
    by_cases hcβ : 0 < 2 / Real.sqrt β ∧ HasSlowRatOsc W ω
    · rcases hcβ with ⟨hc_pos, hosc⟩
      let cβ : ℝ := 2 / Real.sqrt β
      let δ : ℝ := 1 / (20 * cβ)
      have hδ : 0 < δ := by dsimp only [δ]; positivity
      obtain ⟨K, hK_nn, hK⟩ := hasSlowRatOsc_linear_bound hosc hδ
      let K' : ℝ := K + 1
      have hK'_pos : 0 < K' := by dsimp only [K']; positivity
      let L : ℝ := min 1 (1 / (40 * cβ * K'))
      have hL_pos : 0 < L := lt_min one_pos (by positivity)
      have hL1 : L ≤ 1 := min_le_left _ _
      let ε : ℝ := 1 / (20 * cβ * (δ + K'))
      have hε_pos : 0 < ε := by dsimp only [ε]; positivity
      let Cn : ℝ := cβ * (2 * δ + 2 * K / L + (δ + K) / ε)
      refine ⟨Cn, by positivity, fun u ↦ ?_⟩
      have hsum := summable_saoNoiseTerms hosc u u
      rw [abs_mul, abs_of_pos hc_pos, saoNoiseForm_eq_of_pos w hosc]
      have hs_step :=
        hasSum_setIntegral_Ioc_of_integrable
          (integrable_saoWeighted w (2 * δ + 2 * K / L) (4 * δ) (2 * δ + 2 * K * L) u)
      have hs_int :=
        hasSum_setIntegral_Ioc_of_integrable
          (integrable_saoWeighted w ((δ + K) / ε) δ (δ + (δ + K) * ε) u)
      have hpt_step (n : ℕ) : ‖saoNoiseTermStep W ω u u n‖ ≤
          ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
            saoWeightedIntegrand w (2 * δ + 2 * K / L) (4 * δ) (2 * δ + 2 * K * L) u x := by
        rw [Real.norm_eq_abs, saoNoiseTermStep, mul_assoc, ← sq, abs_mul,
          abs_of_nonneg (sq_nonneg (saoEval w u ((n : ℝ) + 1)))]
        have h1 := mul_le_mul_of_nonneg_left (sqrt_mul_sq_saoEval_add_one_le w u n) hδ.le
        have h2 := mul_le_mul_of_nonneg_left (sq_saoEval_add_one_le_scaled w u n hL_pos hL1) hK_nn
        have hi_a : IntegrableOn (saoWeightedIntegrand w 2 4 2 u)
            (Set.Ioc (n : ℝ) ((n : ℝ) + 1)) volume :=
          (integrable_saoWeighted w 2 4 2 u).mono_measure
            (Measure.restrict_mono (Ioc_nat_subset_Ioi n) le_rfl)
        have hi_b : IntegrableOn (saoWeightedIntegrand w (2 / L) 0 (2 * L) u)
            (Set.Ioc (n : ℝ) ((n : ℝ) + 1)) volume :=
          (integrable_saoWeighted w (2 / L) 0 (2 * L) u).mono_measure
            (Measure.restrict_mono (Ioc_nat_subset_Ioi n) le_rfl)
        have hsum_int :
            δ * (∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), saoWeightedIntegrand w 2 4 2 u x) +
              K * (∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
                ((2 / L) * (saoToL2 w u : ℝ → ℝ) x ^ 2 +
                  (2 * L) * (saoDerivL2 w u : ℝ → ℝ) x ^ 2)) =
            ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
              saoWeightedIntegrand w (2 * δ + 2 * K / L) (4 * δ) (2 * δ + 2 * K * L) u x := by
          have h_zero : (fun x ↦ (2 / L) * (saoToL2 w u : ℝ → ℝ) x ^ 2 +
              (2 * L) * (saoDerivL2 w u : ℝ → ℝ) x ^ 2) =
              saoWeightedIntegrand w (2 / L) 0 (2 * L) u := by
            ext x; simp [saoWeightedIntegrand]
          rw [h_zero, ← integral_const_mul, ← integral_const_mul,
            ← integral_add (hi_a.const_mul δ) (hi_b.const_mul K)]
          refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
          dsimp only [saoWeightedIntegrand]; ring
        have h12 : δ * (Real.sqrt ((n : ℝ) + 1) * (saoEval w u ((n : ℝ) + 1)) ^ 2) +
            K * (saoEval w u ((n : ℝ) + 1)) ^ 2 ≤
            δ * (∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), saoWeightedIntegrand w 2 4 2 u x) +
              K * (∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
                ((2 / L) * (saoToL2 w u : ℝ → ℝ) x ^ 2 +
                  (2 * L) * (saoDerivL2 w u : ℝ → ℝ) x ^ 2)) := add_le_add h1 h2
        calc |reflectedContMod W ((n + 1 : ℕ) : ℝ≥0) ω - reflectedContMod W (n : ℝ≥0) ω| *
              (saoEval w u ((n : ℝ) + 1)) ^ 2
            ≤ (δ * Real.sqrt ((n : ℝ) + 1) + K) * (saoEval w u ((n : ℝ) + 1)) ^ 2 :=
              mul_le_mul_of_nonneg_right
                ((abs_reflectedContMod_nat_succ_sub_le W n ω).trans (hK n)) (sq_nonneg _)
          _ = δ * (Real.sqrt ((n : ℝ) + 1) * (saoEval w u ((n : ℝ) + 1)) ^ 2) +
                K * (saoEval w u ((n : ℝ) + 1)) ^ 2 := by ring
          _ ≤ ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
                saoWeightedIntegrand w (2 * δ + 2 * K / L) (4 * δ) (2 * δ + 2 * K * L) u x :=
              h12.trans_eq hsum_int
      have hpt_int (n : ℕ) : ‖saoNoiseTermInt W ω u u n‖ ≤
          ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
            saoWeightedIntegrand w ((δ + K) / ε) δ (δ + (δ + K) * ε) u x := by
        rw [Real.norm_eq_abs]
        have hintL : IntegrableOn (fun x ↦
            2 * (|(saoDerivL2 w u : ℝ → ℝ) x| * |(saoToL2 w u : ℝ → ℝ) x|))
            (Set.Ioc (n : ℝ) ((n : ℝ) + 1)) volume :=
          (((integrable_saoDeriv_mul_saoToL2 w u u).abs.const_mul 2).mono_measure
            (Measure.restrict_mono (Ioc_nat_subset_Ioi n) le_rfl)).congr
            (Eventually.of_forall fun _ ↦ by simp [abs_mul])
        have h1' : |saoNoiseTermInt W ω u u n| ≤
            saoOscOnUnit W n ω * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
              2 * (|(saoDerivL2 w u : ℝ → ℝ) x| * |(saoToL2 w u : ℝ → ℝ) x|) := by
          refine (abs_saoNoiseTermInt_le W ω u u n).trans_eq ?_; congr 1
          exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
            dsimp only [saoCrossAbsIntegrand]; ring
        calc |saoNoiseTermInt W ω u u n|
            ≤ (δ * Real.sqrt ((n : ℝ) + 1) + K) * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
                2 * (|(saoDerivL2 w u : ℝ → ℝ) x| * |(saoToL2 w u : ℝ → ℝ) x|) :=
              h1'.trans (mul_le_mul_of_nonneg_right (hK n)
                (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity))
          _ = ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1), (δ * Real.sqrt ((n : ℝ) + 1) + K) *
                (2 * (|(saoDerivL2 w u : ℝ → ℝ) x| * |(saoToL2 w u : ℝ → ℝ) x|)) := by
              rw [← integral_const_mul]
          _ ≤ ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
                saoWeightedIntegrand w ((δ + K) / ε) δ (δ + (δ + K) * ε) u x := by
              refine setIntegral_mono_ae_restrict (hintL.const_mul _)
                ((integrable_saoWeighted w ((δ + K) / ε) δ (δ + (δ + K) * ε) u).mono_measure
                  (Measure.restrict_mono (Ioc_nat_subset_Ioi n) le_rfl)) ?_
              filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
                  (saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 w u),
                ae_restrict_mem measurableSet_Ioc] with x hwu hx
              have hsq_le := sqrt_nat_add_one_le_sqrt_add_one hx
              have hbound_x : δ * Real.sqrt ((n : ℝ) + 1) + K ≤ δ * Real.sqrt x + (δ + K) := by
                have := mul_le_mul_of_nonneg_left hsq_le hδ.le; linarith
              have hw_abs : |(saoSqrtWeightL2 w u : ℝ → ℝ) x| =
                  Real.sqrt x * |(saoToL2 w u : ℝ → ℝ) x| := by
                rw [hwu, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x)]
              have ha1 : 0 ≤ (|saoDerivL2 w u x| - |saoSqrtWeightL2 w u x|) ^ 2 := sq_nonneg _
              have ha2 : 0 ≤ (Real.sqrt ε * |saoDerivL2 w u x| -
                  (Real.sqrt ε)⁻¹ * |saoToL2 w u x|) ^ 2 := sq_nonneg _
              have h_prod1 : 2 * (|saoDerivL2 w u x| * |saoSqrtWeightL2 w u x|) ≤
                  saoDerivL2 w u x ^ 2 + saoSqrtWeightL2 w u x ^ 2 := by
                nlinarith [sq_abs (saoDerivL2 w u x), sq_abs (saoSqrtWeightL2 w u x)]
              have h_prod2 : 2 * (|saoDerivL2 w u x| * |saoToL2 w u x|) ≤
                  ε * saoDerivL2 w u x ^ 2 + ε⁻¹ * saoToL2 w u x ^ 2 := by
                have hsε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
                have hiε : (Real.sqrt ε)⁻¹ ^ 2 = ε⁻¹ := by rw [inv_pow, hsε]
                have hcan : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 :=
                  mul_inv_cancel₀ (Real.sqrt_pos.mpr hε_pos).ne'
                have hr1 : (Real.sqrt ε * |saoDerivL2 w u x|) ^ 2 = ε * saoDerivL2 w u x ^ 2 := by
                  rw [mul_pow, hsε, sq_abs]
                have hr2 : ((Real.sqrt ε)⁻¹ * |saoToL2 w u x|) ^ 2 =
                    ε⁻¹ * saoToL2 w u x ^ 2 := by rw [mul_pow, hiε, sq_abs]
                nlinarith
              calc (δ * Real.sqrt ((n : ℝ) + 1) + K) * (2 * (|saoDerivL2 w u x| * |saoToL2 w u x|))
                  ≤ (δ * Real.sqrt x + (δ + K)) * (2 * (|saoDerivL2 w u x| * |saoToL2 w u x|)) :=
                    mul_le_mul_of_nonneg_right hbound_x (by positivity)
                _ = δ * (2 * (|saoDerivL2 w u x| * |saoSqrtWeightL2 w u x|)) +
                      (δ + K) * (2 * (|saoDerivL2 w u x| * |saoToL2 w u x|)) := by
                    rw [hw_abs]; ring
                _ ≤ δ * (saoDerivL2 w u x ^ 2 + saoSqrtWeightL2 w u x ^ 2) +
                      (δ + K) * (ε * saoDerivL2 w u x ^ 2 + ε⁻¹ * saoToL2 w u x ^ 2) :=
                    add_le_add (mul_le_mul_of_nonneg_left h_prod1 hδ.le)
                      (mul_le_mul_of_nonneg_left h_prod2 (by positivity))
                _ = saoWeightedIntegrand w ((δ + K) / ε) δ (δ + (δ + K) * ε) u x := by
                    dsimp only [saoWeightedIntegrand]; rw [div_eq_mul_inv]; ring
      have htsum_step : |∑' n, saoNoiseTermStep W ω u u n| ≤
          (2 * δ + 2 * K / L) * ‖saoToL2 w u‖ ^ 2 + (4 * δ) * ‖saoSqrtWeightL2 w u‖ ^ 2 +
            (2 * δ + 2 * K * L) * ‖saoDerivL2 w u‖ ^ 2 := by
        calc |∑' n : ℕ, saoNoiseTermStep W ω u u n|
            ≤ ∑' n : ℕ, ‖saoNoiseTermStep W ω u u n‖ := norm_tsum_le_tsum_norm hsum.1.norm
          _ ≤ ∑' n : ℕ, ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
                saoWeightedIntegrand w (2 * δ + 2 * K / L) (4 * δ) (2 * δ + 2 * K * L) u x :=
              hsum.1.norm.tsum_le_tsum hpt_step hs_step.summable
          _ = ∫ x in Set.Ioi (0 : ℝ),
                saoWeightedIntegrand w (2 * δ + 2 * K / L) (4 * δ) (2 * δ + 2 * K * L) u x :=
              hs_step.tsum_eq
          _ = _ := integral_Ioi_saoWeighted w _ _ _ u
      have htsum_int : |∑' n, saoNoiseTermInt W ω u u n| ≤
          ((δ + K) / ε) * ‖saoToL2 w u‖ ^ 2 + δ * ‖saoSqrtWeightL2 w u‖ ^ 2 +
            (δ + (δ + K) * ε) * ‖saoDerivL2 w u‖ ^ 2 := by
        calc |∑' n : ℕ, saoNoiseTermInt W ω u u n|
            ≤ ∑' n : ℕ, ‖saoNoiseTermInt W ω u u n‖ := norm_tsum_le_tsum_norm hsum.2.norm
          _ ≤ ∑' n : ℕ, ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
                saoWeightedIntegrand w ((δ + K) / ε) δ (δ + (δ + K) * ε) u x :=
              hsum.2.norm.tsum_le_tsum hpt_int hs_int.summable
          _ = ∫ x in Set.Ioi (0 : ℝ),
                saoWeightedIntegrand w ((δ + K) / ε) δ (δ + (δ + K) * ε) u x :=
              hs_int.tsum_eq
          _ = _ := integral_Ioi_saoWeighted w _ _ _ u
      have hcV : cβ * (5 * δ) = 1 / 4 := by
        dsimp only [δ]; have h : cβ ≠ 0 := hc_pos.ne'; field_simp [h]; norm_num
      have hcD1 : cβ * (3 * δ) = 3 / 20 := by
        dsimp only [δ]; have h : cβ ≠ 0 := hc_pos.ne'; field_simp [h]
      have hcD2 : cβ * (2 * K * L) ≤ 1 / 20 := by
        have hL_le : L ≤ 1 / (40 * cβ * K') := min_le_right _ _
        have hKL : cβ * (2 * K * L) ≤ cβ * (2 * K' * (1 / (40 * cβ * K'))) := by
          gcongr; linarith
        have heq : cβ * (2 * K' * (1 / (40 * cβ * K'))) = 1 / 20 := by
          have hc0 : cβ ≠ 0 := hc_pos.ne'
          have hk0 : K' ≠ 0 := hK'_pos.ne'
          field_simp [hc0, hk0]; norm_num
        exact hKL.trans_eq heq
      have hcD3 : cβ * ((δ + K) * ε) ≤ 1 / 20 := by
        have h_le : cβ * ((δ + K) * ε) ≤ cβ * ((δ + K') * ε) := by gcongr; linarith
        have heq : cβ * ((δ + K') * ε) = 1 / 20 := by
          dsimp only [ε]
          have hc0 : cβ ≠ 0 := hc_pos.ne'
          have hdk0 : δ + K' ≠ 0 := by positivity
          field_simp [hc0, hdk0]
        exact h_le.trans_eq heq
      have htot := (abs_sub _ _).trans (add_le_add htsum_step htsum_int)
      have hmul := mul_le_mul_of_nonneg_left htot hc_pos.le
      calc cβ * |∑' n, saoNoiseTermStep W ω u u n - ∑' n, saoNoiseTermInt W ω u u n|
          ≤ cβ * (5 * δ) * ‖saoSqrtWeightL2 w u‖ ^ 2 +
              (cβ * (3 * δ) + cβ * (2 * K * L) + cβ * ((δ + K) * ε)) * ‖saoDerivL2 w u‖ ^ 2 +
              Cn * ‖saoToL2 w u‖ ^ 2 := hmul.trans_eq (by dsimp only [Cn]; ring)
        _ ≤ (1 / 4) * ‖saoDerivL2 w u‖ ^ 2 + (1 / 4) * ‖saoSqrtWeightL2 w u‖ ^ 2 +
              Cn * ‖saoToL2 w u‖ ^ 2 := by
            rw [hcV, hcD1]
            have hD : 3 / 20 + cβ * (2 * K * L) + cβ * ((δ + K) * ε) ≤ 1 / 4 := by linarith
            have h1 := mul_le_mul_of_nonneg_right hD (sq_nonneg ‖saoDerivL2 w u‖)
            linarith
    · refine ⟨0, le_rfl, fun u ↦ ?_⟩
      have h0 : (2 / Real.sqrt β) * saoNoiseForm w W ω u u = 0 := by
        by_cases hpos : 0 < 2 / Real.sqrt β
        · have hnf : ¬HasSlowRatOsc W ω := fun ho ↦ hcβ ⟨hpos, ho⟩
          rw [saoNoiseForm_eq_zero_of_neg w hnf, mul_zero]
        · have hle0 : 2 / Real.sqrt β ≤ 0 := not_lt.mp hpos
          have hnn : 0 ≤ 2 / Real.sqrt β := div_nonneg zero_le_two (Real.sqrt_nonneg β)
          rw [le_antisymm hle0 hnn, zero_mul]
      rw [h0, abs_zero, zero_mul, add_zero]; positivity
  rcases hbw with ⟨Cw, _, hCw⟩
  rcases hnoise with ⟨Cn, _, hCn⟩
  refine ⟨Cw + Cn + 1 / 2, fun u ↦ ?_⟩
  rw [saoBilinearForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_saoFormDomain_sq w u]
  have h1 : -saoBoundaryTerm w u u ≤ |saoBoundaryTerm w u u| := neg_le_abs _
  have h2 : -((2 / Real.sqrt β) * saoNoiseForm w W ω u u) ≤
      |(2 / Real.sqrt β) * saoNoiseForm w W ω u u| := neg_le_abs _
  have h3 := hCw u
  have h4 := hCn u
  change (‖saoToL2 w u‖ ^ 2 + ‖saoDerivL2 w u‖ ^ 2 + ‖saoSqrtWeightL2 w u‖ ^ 2) / 2 ≤
    saoBoundaryTerm w u u + ‖saoDerivL2 w u‖ ^ 2 + ‖saoSqrtWeightL2 w u‖ ^ 2 +
      (2 / Real.sqrt β) * saoNoiseForm w W ω u u + (Cw + Cn + 1 / 2) * ‖saoToL2 w u‖ ^ 2
  have hsq_pos : 0 ≤ ‖saoSqrtWeightL2 w u‖ ^ 2 := sq_nonneg _
  linarith [h1, h2, h3, h4, hsq_pos]

/-! ### 3. Measurability, Continuity Congruence, and Smooth Core Evaluation -/

/-- Borel measurability of `ω ↦ saoBilinearForm β w W ω u v` when every evaluation `W s` is
measurable. -/
theorem measurable_saoBilinearForm {Ω : Type*} [MeasurableSpace Ω] (β : ℝ) (w : WithTop ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) (u v : SAOFormDomain w) :
    Measurable fun ω ↦ saoBilinearForm β w W ω u v := by
  have hosc_meas : MeasurableSet {ω | HasSlowRatOsc W ω} := measurableSet_hasSlowRatOsc hW
  have hstep_meas (n : ℕ) : Measurable fun ω ↦ saoNoiseTermStep W ω u v n :=
    (((measurable_reflectedContMod hW _).sub
      (measurable_reflectedContMod hW _)).mul_const _).mul_const _
  have hint_meas (n : ℕ) : Measurable fun ω ↦ saoNoiseTermInt W ω u v n := by
    have hφ : Measurable (saoCrossIntegrand u v) :=
      ((Lp.stronglyMeasurable (saoDerivL2 w u)).measurable.mul
          (Lp.stronglyMeasurable (saoToL2 w v)).measurable).add
        ((Lp.stronglyMeasurable (saoToL2 w u)).measurable.mul
          (Lp.stronglyMeasurable (saoDerivL2 w v)).measurable)
    have hsm : StronglyMeasurable (Function.uncurry fun ω (x : ℝ) ↦
        saoCrossIntegrand u v x *
          (reflectedContMod W x.toNNReal ω - reflectedContMod W (n : ℝ≥0) ω)) := by
      refine Measurable.stronglyMeasurable ?_
      exact (hφ.comp measurable_snd).mul
        (((measurable_uncurry_reflectedContMod hW).comp
            ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)).sub
          ((measurable_reflectedContMod hW _).comp measurable_fst))
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (n : ℝ) ((n : ℝ) + 1))) :=
      ⟨by simp [Real.volume_Ioc]⟩
    exact hsm.integral_prod_right.measurable
  let seq (N : ℕ) (ω : Ω) : ℝ :=
    @ite ℝ (HasSlowRatOsc W ω) (Classical.propDecidable _)
      ((∑ n ∈ Finset.range N, saoNoiseTermStep W ω u v n) -
        ∑ n ∈ Finset.range N, saoNoiseTermInt W ω u v n) 0
  have hseq_meas (N : ℕ) : Measurable (seq N) :=
    Measurable.ite hosc_meas
      ((Finset.measurable_sum _ fun n _ ↦ hstep_meas n).sub
        (Finset.measurable_sum _ fun n _ ↦ hint_meas n)) measurable_const
  have hnoise_meas : Measurable fun ω ↦ saoNoiseForm w W ω u v := by
    refine measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    dsimp only [seq, saoNoiseForm]
    split_ifs with hosc
    · have hs := summable_saoNoiseTerms hosc u v
      exact hs.1.hasSum.tendsto_sum_nat.sub hs.2.hasSum.tendsto_sum_nat
    · exact tendsto_const_nhds
  simp_rw [saoBilinearForm_apply]
  exact measurable_const.add (measurable_const.mul hnoise_meas)

/-- Congruence of `saoBilinearForm` at continuous sample paths agreeing pointwise on `ℝ≥0`. -/
theorem saoBilinearForm_congr_cont {Ω : Type*} (β : ℝ) (w : WithTop ℝ)
    {W₁ W₂ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h1c : Continuous (W₁ · ω)) (h10 : W₁ 0 ω = 0)
    (h2c : Continuous (W₂ · ω)) (h20 : W₂ 0 ω = 0)
    (heq : ∀ s : ℝ≥0, W₁ s ω = W₂ s ω) :
    saoBilinearForm β w W₁ ω = saoBilinearForm β w W₂ ω := by
  ext u v
  have hrefl (s : ℝ≥0) : reflectedContMod W₁ s ω = reflectedContMod W₂ s ω := by
    rw [reflectedContMod_eq_of_continuous h1c h10 s, reflectedContMod_eq_of_continuous h2c h20 s,
      heq s]
  have hstep (n : ℕ) : saoNoiseTermStep W₁ ω u v n = saoNoiseTermStep W₂ ω u v n := by
    simp only [saoNoiseTermStep, hrefl]
  have hint (n : ℕ) : saoNoiseTermInt W₁ ω u v n = saoNoiseTermInt W₂ ω u v n := by
    simp only [saoNoiseTermInt, hrefl]
  have hiff := hasSlowRatOsc_congr_of_continuous h1c h10 h2c h20 heq
  rw [saoBilinearForm_apply, saoBilinearForm_apply]
  congr 1
  congr 1
  by_cases hosc : HasSlowRatOsc W₁ ω
  · have hosc2 : HasSlowRatOsc W₂ ω := hiff.mp hosc
    rw [saoNoiseForm_eq_of_pos w hosc, saoNoiseForm_eq_of_pos w hosc2]
    simp_rw [hstep, hint]
  · have hosc2 : ¬HasSlowRatOsc W₂ ω := fun h ↦ hosc (hiff.mpr h)
    rw [saoNoiseForm_eq_zero_of_neg w hosc, saoNoiseForm_eq_zero_of_neg w hosc2]

/-- Finite-interval integration-by-parts identity evaluating `saoNoiseForm` on `saoFormCore w`. -/
theorem saoNoiseForm_saoEmbedCore_eq_neg_integral {Ω : Type*} {w : WithTop ℝ}
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hosc : HasSlowRatOsc W ω)
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0)
    (hrefl : ∀ s : ℝ≥0, reflectedContMod W s ω = W s ω)
    {φ : ℝ → ℝ} (hφ : φ ∈ saoFormCore w) {M : ℕ}
    (hsupp : ∀ x : ℝ, (M : ℝ) - 1 < x → φ x = 0) :
    saoNoiseForm w W ω (saoEmbedCore w φ hφ) (saoEmbedCore w φ hφ) =
      -∫ x in (0 : ℝ)..(M : ℝ), deriv (fun y ↦ (φ y) ^ 2) x * W x.toNNReal ω := by
  have hφ' := mem_saoFormCore_iff.mp hφ
  let u := saoEmbedCore w φ hφ
  let g : ℝ → ℝ := fun x ↦ (φ x) ^ 2
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hφ'.1.pow 2
  have hdφ : Differentiable ℝ φ := (hφ'.1.of_le (by simp)).differentiable one_ne_zero
  have hdg : Differentiable ℝ g := (hg_cd.of_le (by simp)).differentiable one_ne_zero
  have hdg_cont : Continuous (deriv g) := hg_cd.continuous_deriv (by simp)
  have hdg_eq (x : ℝ) : deriv g x = 2 * deriv φ x * φ x := by
    have h := ((hdφ x).hasDerivAt.pow 2).deriv
    change deriv g x = _ at h
    rw [h]; ring
  have hφ_tail {n : ℕ} (hn : M ≤ n) :
      saoNoiseTermStep W ω u u n = 0 ∧ saoNoiseTermInt W ω u u n = 0 := by
    have hn_le : (M : ℝ) - 1 < (n : ℝ) + 1 := by
      have : (M : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hs0 : saoNoiseTermStep W ω u u n = 0 := by
      dsimp only [saoNoiseTermStep, u]
      rw [saoEval_saoEmbedCore w φ hφ (by positivity), hsupp _ hn_le, mul_zero]
    have hi0 : saoNoiseTermInt W ω u u n = 0 := by
      dsimp only [saoNoiseTermInt, u]
      refine integral_eq_zero_of_ae ?_
      have h1 := ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
        (memLp_of_mem_saoFormCore hφ).coeFn_toLp
      have h2 := ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
        (memLp_deriv_of_mem_saoFormCore hφ).coeFn_toLp
      filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with x ht hd hx
      rw [Pi.zero_apply, saoCrossIntegrand, saoToL2_saoEmbedCore, saoDerivL2_saoEmbedCore, ht, hd]
      have hx_gt : (M : ℝ) - 1 < x := by
        have : (M : ℝ) ≤ n := by exact_mod_cast hn
        linarith [hx.1]
      rw [hsupp x hx_gt, mul_zero, zero_mul, add_zero, zero_mul]
    exact ⟨hs0, hi0⟩
  have hstep_sum : ∑' n : ℕ, saoNoiseTermStep W ω u u n =
      ∑ n ∈ Finset.range M, saoNoiseTermStep W ω u u n :=
    tsum_eq_sum fun _ hn ↦ (hφ_tail (not_lt.mp (Finset.mem_range.not.mp hn))).1
  have hint_sum : ∑' n : ℕ, saoNoiseTermInt W ω u u n =
      ∑ n ∈ Finset.range M, saoNoiseTermInt W ω u u n :=
    tsum_eq_sum fun _ hn ↦ (hφ_tail (not_lt.mp (Finset.mem_range.not.mp hn))).2
  have hB_cont : Continuous fun x : ℝ ↦ W x.toNNReal ω := hcont.comp continuous_real_toNNReal
  have hterm_eq (n : ℕ) :
      saoNoiseTermStep W ω u u n - saoNoiseTermInt W ω u u n =
        (W ((n + 1 : ℕ) : ℝ≥0) ω * g ((n : ℝ) + 1) - W (n : ℝ≥0) ω * g (n : ℝ)) -
          ∫ x in (n : ℝ)..((n : ℝ) + 1), deriv g x * W x.toNNReal ω := by
    have hstep_eq : saoNoiseTermStep W ω u u n =
        W ((n + 1 : ℕ) : ℝ≥0) ω * g ((n : ℝ) + 1) - W (n : ℝ≥0) ω * g ((n : ℝ) + 1) := by
      dsimp only [saoNoiseTermStep, u, g]
      rw [hrefl, hrefl, saoEval_saoEmbedCore w φ hφ (by positivity)]; ring
    have hint_ae : saoNoiseTermInt W ω u u n =
        ∫ x in (n : ℝ)..((n : ℝ) + 1),
          (deriv g x * W x.toNNReal ω - W (n : ℝ≥0) ω * deriv g x) := by
      dsimp only [saoNoiseTermInt]
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine integral_congr_ae ?_
      have h1 := ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
        (memLp_of_mem_saoFormCore hφ).coeFn_toLp
      have h2 := ae_restrict_of_ae_restrict_of_subset (Ioc_nat_subset_Ioi n)
        (memLp_deriv_of_mem_saoFormCore hφ).coeFn_toLp
      filter_upwards [h1, h2] with x ht hd
      rw [saoCrossIntegrand, show u = saoEmbedCore w φ hφ from rfl,
        saoToL2_saoEmbedCore, saoDerivL2_saoEmbedCore,
        ht, hd, hrefl x.toNNReal, hrefl (n : ℝ≥0), hdg_eq]
      ring
    have hint1 : IntervalIntegrable (fun x ↦ deriv g x * W x.toNNReal ω) volume n ((n : ℝ) + 1) :=
      (hdg_cont.mul hB_cont).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x ↦ W (n : ℝ≥0) ω * deriv g x) volume n ((n : ℝ) + 1) :=
      (continuous_const.mul hdg_cont).intervalIntegrable _ _
    have hftc : ∫ x in (n : ℝ)..((n : ℝ) + 1), W (n : ℝ≥0) ω * deriv g x =
        W (n : ℝ≥0) ω * (g ((n : ℝ) + 1) - g (n : ℝ)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hdg x).hasDerivAt)
          (hdg_cont.intervalIntegrable _ _)]
    have hint_eq : saoNoiseTermInt W ω u u n =
        (∫ x in (n : ℝ)..((n : ℝ) + 1), deriv g x * W x.toNNReal ω) -
          W (n : ℝ≥0) ω * (g ((n : ℝ) + 1) - g (n : ℝ)) := by
      rw [hint_ae, intervalIntegral.integral_sub hint1 hint2, hftc]
    rw [hstep_eq, hint_eq]; ring
  rw [saoNoiseForm_eq_of_pos w hosc, hstep_sum, hint_sum, ← Finset.sum_sub_distrib]
  simp_rw [hterm_eq, Finset.sum_sub_distrib]
  have htel : ∑ n ∈ Finset.range M,
      (W ((n + 1 : ℕ) : ℝ≥0) ω * g ((n : ℝ) + 1) - W (n : ℝ≥0) ω * g (n : ℝ)) = 0 := by
    have hrw (n : ℕ) : W ((n + 1 : ℕ) : ℝ≥0) ω * g ((n : ℝ) + 1) - W (n : ℝ≥0) ω * g (n : ℝ) =
        W ((n + 1 : ℕ) : ℝ≥0) ω * g ((n + 1 : ℕ) : ℝ) - W (n : ℝ≥0) ω * g (n : ℝ) := by
      push_cast; rfl
    simp_rw [hrw, Finset.sum_range_sub (fun n : ℕ ↦ W (n : ℝ≥0) ω * g (n : ℝ)), Nat.cast_zero,
      h0, zero_mul, sub_zero]
    dsimp only [g]
    rw [hsupp (M : ℝ) (by linarith), sq, mul_zero, mul_zero]
  have hint_adj : ∑ n ∈ Finset.range M, ∫ x in (n : ℝ)..((n : ℝ) + 1), deriv g x * W x.toNNReal ω =
      ∫ x in (0 : ℝ)..(M : ℝ), deriv g x * W x.toNNReal ω := by
    have heq (n : ℕ) : ∫ x in (n : ℝ)..((n : ℝ) + 1), deriv g x * W x.toNNReal ω =
        ∫ x in ((n : ℕ) : ℝ)..(((n + 1 : ℕ) : ℝ)), deriv g x * W x.toNNReal ω := by
      push_cast; rfl
    simp_rw [heq]
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun n : ℕ ↦ (n : ℝ)) (f := fun x ↦ deriv g x * W x.toNNReal ω) (n := M)
      fun k _ ↦ (hdg_cont.mul hB_cont).intervalIntegrable _ _
    simpa only [Nat.cast_zero] using hsum
  have htel' : (∑ n ∈ Finset.range M, W ((n + 1 : ℕ) : ℝ≥0) ω * g ((n : ℝ) + 1)) -
      ∑ n ∈ Finset.range M, W (n : ℝ≥0) ω * g (n : ℝ) = 0 := by
    rwa [← Finset.sum_sub_distrib]
  rw [htel', hint_adj, zero_sub]

end BilinearForm

end ProbabilityTheory
