module

public import Mathlib.Data.NNRat.Defs
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Basic

import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Transition Kernels and Projective Path Laws for Compact Feller Semigroups

This module constructs, under standard Lean axioms, the Riesz–Markov–Kakutani transition kernels,
Chapman–Kolmogorov semigroup identity, finite-dimensional Markov kernels, Kolmogorov projective
limit on nonnegative rationals, and resolvent supermedian bounds associated with any positive
conservative strongly continuous contraction semigroup on `C(K, ℝ)` over a compact metric Borel
space `K`.

## Main results

- `PaperLib.ProbabilityTheory.compactFellerTransition`: the Riesz–Markov–Kakutani transition measure
  representing `g ↦ S t g x` on `C(K, ℝ)`.
- `PaperLib.ProbabilityTheory.chapman_kolmogorov_compactFellerTransition`: the Chapman–Kolmogorov
  equation for the transition measures.
- `PaperLib.ProbabilityTheory.finMarkovKernel`: finite-dimensional Markov transition kernels along
  a tuple of times.
- `PaperLib.ProbabilityTheory.ratPathLaw`: the Kolmogorov projective limit on `ℚ≥0 → K`.
- `PaperLib.ProbabilityTheory.compactFeller_resolvent_one_supermedian`: the `1`-supermedian
  property of the unit-rate resolvent on nonnegative continuous functions.
-/

open scoped NNReal ENNReal Topology ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory

public section

namespace PaperLib.ProbabilityTheory

/-! ### Continuous monotone approximations to open-set indicators -/

section OpenApprox

variable {K : Type*} [MetricSpace K]

/-- The `n`-th continuous approximation `y ↦ min 1 (n * infDist y Uᶜ)` increasing pointwise to the
indicator of an open set `U` on a metric space `K` (and identically `1` when `U = Set.univ`). -/
noncomputable def openIndicatorApprox (U : Set K) (n : ℕ) : C(K, ℝ) :=
  @ite _ (U = Set.univ) (Classical.propDecidable _) 1
    ⟨fun y ↦ min 1 ((n : ℝ) * Metric.infDist y Uᶜ),
      continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))⟩

/-- Each approximation `openIndicatorApprox U n` is everywhere nonnegative. -/
theorem openIndicatorApprox_nonneg (U : Set K) (n : ℕ) (y : K) :
    0 ≤ openIndicatorApprox U n y := by
  classical
  unfold openIndicatorApprox
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg)

/-- Each approximation `openIndicatorApprox U n` is bounded above by `1`. -/
theorem openIndicatorApprox_le_one (U : Set K) (n : ℕ) (y : K) :
    openIndicatorApprox U n y ≤ 1 := by
  classical
  unfold openIndicatorApprox
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- The sequence `n ↦ openIndicatorApprox U n y` is monotone increasing at every point `y`. -/
theorem openIndicatorApprox_mono (U : Set K) (y : K) :
    Monotone (fun n : ℕ ↦ openIndicatorApprox U n y) := by
  classical
  intro m n hmn; unfold openIndicatorApprox; split_ifs
  · exact le_rfl
  · exact min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) Metric.infDist_nonneg)

/-- For an open set `U`, the supremum of `ENNReal.ofReal (openIndicatorApprox U n y)` equals the
indicator of `U` at `y`. -/
theorem iSup_ofReal_openIndicatorApprox {U : Set K} (hU : IsOpen U) (y : K) :
    (⨆ n : ℕ, ENNReal.ofReal (openIndicatorApprox U n y)) = U.indicator (1 : K → ℝ≥0∞) y := by
  classical
  refine tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ h ↦
    ENNReal.ofReal_le_ofReal (openIndicatorApprox_mono U y h)) ?_
  by_cases hUn : U = Set.univ
  · subst hUn; simp [openIndicatorApprox]
  · have hne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hUn
    by_cases hy : y ∈ U
    · have hpos : 0 < Metric.infDist y Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (not_not.mpr hy)
      rw [Set.indicator_of_mem hy, Pi.one_apply]
      refine tendsto_atTop_of_eventually_const (i₀ :=
        Nat.ceil (1 / Metric.infDist y Uᶜ)) fun n hn ↦ ?_
      have h1 : 1 ≤ (n : ℝ) * Metric.infDist y Uᶜ :=
        (div_le_iff₀ hpos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
      simp [openIndicatorApprox, hUn, min_eq_left h1]
    · rw [Set.indicator_of_notMem hy]
      simp [openIndicatorApprox, hUn, Metric.infDist_zero_of_mem (Set.mem_compl hy)]

end OpenApprox

/-! ### Riesz–Markov transition kernels and Chapman–Kolmogorov equation -/

section TransitionKernel

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private noncomputable def compactFellerPosLinMap
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (t : ℝ≥0) (x : K) : CompactlySupportedContinuousMap K ℝ →ₚ[ℝ] ℝ where
  toFun f := S t f.toContinuousMap x
  map_add' f g := by change S t (f.toContinuousMap + g.toContinuousMap) x = _; simp
  map_smul' c f := by change S t (c • f.toContinuousMap) x = _; simp
  monotone' f g hfg := by
    have h0 := hpos t (g.toContinuousMap - f.toContinuousMap) (fun y ↦ sub_nonneg.mpr (hfg y)) x
    simpa [sub_nonneg] using h0

/-- The Riesz–Markov–Kakutani transition measure `p_t(x, ·)` on a compact metric Borel space `K`
representing the positive linear functional `g ↦ S t g x` of a positive contraction semigroup `S`
on `C(K, ℝ)`. -/
noncomputable def compactFellerTransition
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (t : ℝ≥0) (x : K) : Measure K :=
  RealRMK.rieszMeasure (compactFellerPosLinMap S hpos t x)

/-- Integrating a continuous function against `compactFellerTransition S hpos t x` evaluates the
semigroup `S t g x`. -/
theorem integral_compactFellerTransition
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (t : ℝ≥0) (g : C(K, ℝ)) (x : K) :
    ∫ y, g y ∂(compactFellerTransition S hpos t x) = S t g x :=
  RealRMK.integral_rieszMeasure (Λ := compactFellerPosLinMap S hpos t x)
    ⟨g, HasCompactSupport.of_compactSpace g⟩

/-- For a conservative semigroup, each transition measure `compactFellerTransition S hpos t x`
is a probability measure. -/
theorem isProbabilityMeasure_compactFellerTransition
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) (t : ℝ≥0) (x : K) :
    IsProbabilityMeasure (compactFellerTransition S hpos t x) := by
  have : IsFiniteMeasure (compactFellerTransition S hpos t x) := by
    unfold compactFellerTransition; infer_instance
  refine ⟨?_⟩
  have h1 := integral_compactFellerTransition S hpos t 1 x
  rw [hcons t] at h1
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, Measure.real_def] at h1
  exact (ENNReal.toReal_eq_one_iff _).mp h1

/-- At time `t = 0`, the transition measure is the Dirac mass at `x`. -/
theorem compactFellerTransition_zero
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x) (x : K) :
    compactFellerTransition S hpos 0 x = Measure.dirac x := by
  have : (compactFellerTransition S hpos 0 x).Regular := by
    unfold compactFellerTransition; infer_instance
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have h := integral_compactFellerTransition S hpos 0 f.toContinuousMap x
  rw [← S.toStronglyContinuousSemigroup_apply, S.toStronglyContinuousSemigroup.map_zero_apply] at h
  simpa [integral_dirac] using h

private lemma lintegral_ofReal_continuous_eq_ofReal_integral
    (μ : Measure K) [IsFiniteMeasure μ] (g : C(K, ℝ)) (hg : ∀ y, 0 ≤ g y) :
    ∫⁻ y, ENNReal.ofReal (g y) ∂μ = ENNReal.ofReal (∫ y, g y ∂μ) :=
  (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
    (Filter.Eventually.of_forall hg)).symm

/-- For every Borel set `B`, the map `x ↦ compactFellerTransition S hpos t x B` is Borel
measurable. -/
theorem measurable_compactFellerTransition
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) (t : ℝ≥0) (B : Set K) (hB : MeasurableSet B) :
    Measurable (fun x : K ↦ compactFellerTransition S hpos t x B) := by
  have : ∀ x, IsProbabilityMeasure (compactFellerTransition S hpos t x) :=
    fun x ↦ isProbabilityMeasure_compactFellerTransition S hpos hcons t x
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ ↦ Measurable (fun x : K ↦ compactFellerTransition S hpos t x s))
    (s := {U : Set K | IsOpen U}) BorelSpace.measurable_eq isPiSystem_isOpen
    (by simp [measurable_const]) (fun U hU ↦ ?_) (fun s hs hm ↦ ?_) (fun f hd hf hm ↦ ?_) B hB
  · have hEq : (fun x ↦ compactFellerTransition S hpos t x U) =
        fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (S t (openIndicatorApprox U n) x) := by
      ext x
      rw [← lintegral_indicator_one hU.measurableSet,
        show U.indicator (1 : K → ℝ≥0∞) = fun y ↦ ⨆ n, ENNReal.ofReal (openIndicatorApprox U n y)
          from funext fun y ↦ (iSup_ofReal_openIndicatorApprox hU y).symm,
        lintegral_iSup (fun n ↦ (openIndicatorApprox U n).continuous.measurable.ennreal_ofReal)
          (fun _ _ h y ↦ ENNReal.ofReal_le_ofReal (openIndicatorApprox_mono U y h))]
      refine iSup_congr fun n ↦ ?_
      rw [lintegral_ofReal_continuous_eq_ofReal_integral _ _ (openIndicatorApprox_nonneg U n),
        integral_compactFellerTransition]
    rw [hEq]
    exact Measurable.iSup fun n ↦
      (S t (openIndicatorApprox U n)).continuous.measurable.ennreal_ofReal
  · have hEq : (fun x ↦ compactFellerTransition S hpos t x sᶜ) =
        fun x ↦ 1 - compactFellerTransition S hpos t x s := by
      ext x; rw [measure_compl hs (measure_ne_top _ _), measure_univ]
    rw [hEq]; exact measurable_const.sub hm
  · have hEq : (fun x ↦ compactFellerTransition S hpos t x (⋃ n, f n)) =
        fun x ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, compactFellerTransition S hpos t x (f n) := by
      ext x; rw [measure_iUnion hd hf, ENNReal.tsum_eq_iSup_nat]
    rw [hEq]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun n _ ↦ hm n

/-- The Markov kernel `Kernel K K` induced by `compactFellerTransition` at time `t`. -/
noncomputable def compactFellerKernel
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) (t : ℝ≥0) : Kernel K K where
  toFun := compactFellerTransition S hpos t
  measurable' := Measure.measurable_of_measurable_coe _
    (measurable_compactFellerTransition S hpos hcons t)

/-- Evaluation of `compactFellerKernel` recovers `compactFellerTransition`. -/
@[simp]
theorem compactFellerKernel_apply
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) (t : ℝ≥0) (x : K) :
    compactFellerKernel S hpos hcons t x = compactFellerTransition S hpos t x := by rfl

/-- Each compact Feller transition kernel is a Markov kernel. -/
instance isMarkovKernel_compactFellerKernel
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) (t : ℝ≥0) :
    IsMarkovKernel (compactFellerKernel S hpos hcons t) :=
  ⟨fun x ↦ isProbabilityMeasure_compactFellerTransition S hpos hcons t x⟩

/-- Kernel composition matches the semigroup additive law. -/
theorem compactFellerKernel_comp
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) (t s : ℝ≥0) :
    compactFellerKernel S hpos hcons s ∘ₖ compactFellerKernel S hpos hcons t =
      compactFellerKernel S hpos hcons (t + s) := by
  refine Kernel.ext fun x ↦ ?_
  have : IsProbabilityMeasure
      ((compactFellerKernel S hpos hcons s ∘ₖ compactFellerKernel S hpos hcons t) x) :=
    IsMarkovKernel.isProbabilityMeasure x
  have : IsProbabilityMeasure (compactFellerTransition S hpos (t + s) x) :=
    isProbabilityMeasure_compactFellerTransition S hpos hcons (t + s) x
  have : (compactFellerTransition S hpos (t + s) x).Regular := by
    unfold compactFellerTransition; infer_instance
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hfint : Integrable (fun z ↦ f z)
      ((compactFellerKernel S hpos hcons s ∘ₖ compactFellerKernel S hpos hcons t) x) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  rw [Kernel.integral_comp hfint]
  change ∫ z, (∫ y, f.toContinuousMap y ∂(compactFellerTransition S hpos s z))
      ∂(compactFellerTransition S hpos t x) =
    ∫ y, f.toContinuousMap y ∂(compactFellerTransition S hpos (t + s) x)
  simp_rw [integral_compactFellerTransition S hpos s f.toContinuousMap]
  rw [integral_compactFellerTransition S hpos t (S s f.toContinuousMap) x,
    ← S.toStronglyContinuousSemigroup_apply, ← S.toStronglyContinuousSemigroup_apply,
    ← S.toStronglyContinuousSemigroup.map_add_apply, S.toStronglyContinuousSemigroup_apply,
    integral_compactFellerTransition S hpos (t + s) f.toContinuousMap x]

/-- The Chapman–Kolmogorov equation for the compact Feller transition kernels. -/
theorem chapman_kolmogorov_compactFellerTransition
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (hcons : ∀ t : ℝ≥0, S t 1 = 1) (t s : ℝ≥0) (x : K) (B : Set K) (hB : MeasurableSet B) :
    ∫⁻ y, compactFellerTransition S hpos s y B ∂(compactFellerTransition S hpos t x) =
      compactFellerTransition S hpos (t + s) x B := by
  have h := congrArg (fun κ : Kernel K K ↦ κ x B) (compactFellerKernel_comp S hpos hcons t s)
  rw [Kernel.comp_apply' _ _ _ hB] at h
  exact h

end TransitionKernel

/-! ### Finite-dimensional Markov laws and Kolmogorov projective limit on `ℚ≥0` -/

section ProjectiveLimit

variable {K : Type*} [MeasurableSpace K]

private lemma measurable_finCons {m : ℕ} :
    Measurable (fun p : K × (Fin m → K) ↦ (Fin.cons p.1 p.2 : Fin (m + 1) → K)) :=
  measurable_pi_iff.mpr fun i ↦
    Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i

/-- The finite-dimensional Markov transition kernel along a time tuple `t : Fin m → ℝ≥0`, built
recursively by kernel composition-product from a family `κ : ℝ≥0 → Kernel K K`. -/
noncomputable def finMarkovKernel (κ : ℝ≥0 → Kernel K K) :
    ∀ {m : ℕ}, (Fin m → ℝ≥0) → Kernel K (Fin m → K)
  | 0, _ => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | _ + 1, t =>
      ((κ (t 0)) ⊗ₖ
        ((finMarkovKernel κ (fun i ↦ t i.succ - t 0)).comap Prod.snd measurable_snd)).map
        (fun p ↦ (Fin.cons p.1 p.2 : Fin (_ + 1) → K))

/-- Each finite-dimensional kernel `finMarkovKernel κ t` is a Markov kernel whenever every `κ s`
is a Markov kernel. -/
instance isMarkovKernel_finMarkovKernel (κ : ℝ≥0 → Kernel K K)
    [∀ t, IsMarkovKernel (κ t)] :
    ∀ {m : ℕ} (t : Fin m → ℝ≥0), IsMarkovKernel (finMarkovKernel κ t)
  | 0, _ => by dsimp [finMarkovKernel]; infer_instance
  | _ + 1, t => by
      dsimp [finMarkovKernel]
      have := isMarkovKernel_finMarkovKernel κ (fun i ↦ t i.succ - t 0)
      exact Kernel.IsMarkovKernel.map _ measurable_finCons

/-- Recursive disintegration of a Lebesgue integral against `finMarkovKernel κ t x` at index `0`. -/
theorem finMarkovKernel_lintegral_succ (κ : ℝ≥0 → Kernel K K)
    [∀ t, IsMarkovKernel (κ t)] {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (x : K)
    {F : (Fin (m + 1) → K) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(finMarkovKernel κ t x) =
      ∫⁻ y₀, ∫⁻ y', F (Fin.cons y₀ y')
        ∂(finMarkovKernel κ (fun i ↦ t i.succ - t 0) y₀) ∂(κ (t 0) x) := by
  dsimp only [finMarkovKernel]
  rw [Kernel.lintegral_map _ measurable_finCons x hF,
    Kernel.lintegral_compProd (f := fun p : K × (Fin m → K) ↦ F (Fin.cons p.1 p.2))
      _ _ _ (hF.comp measurable_finCons)]
  simp only [Kernel.lintegral_comap]

/-- Lebesgue integration against the `0`-dimensional Markov kernel evaluates at `Fin.elim0`. -/
theorem finMarkovKernel_lintegral_zero (κ : ℝ≥0 → Kernel K K)
    {t : Fin 0 → ℝ≥0} (x : K) {F : (Fin 0 → K) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(finMarkovKernel κ t x) = F Fin.elim0 :=
  Kernel.lintegral_deterministic' measurable_const hF

private lemma nnreal_tsub_tsub_cancel {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    (c - a) - (b - a) = c - b := by
  apply NNReal.coe_injective
  simp only [NNReal.coe_sub hab, NNReal.coe_sub hbc, NNReal.coe_sub (hab.trans hbc),
    NNReal.coe_sub (tsub_le_tsub_right hbc a)]
  ring

private lemma finMarkovKernel_removeNth (κ : ℝ≥0 → Kernel K K)
    [∀ t, IsMarkovKernel (κ t)] (hcomp : ∀ a b, κ b ∘ₖ κ a = κ (a + b)) :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ≥0), Monotone t → ∀ (k : Fin (m + 1)),
      (finMarkovKernel κ t).map (fun y (i : Fin m) ↦ y (k.succAbove i)) =
        finMarkovKernel κ (t ∘ k.succAbove)
  | m, t, ht, k => by
    refine Kernel.ext fun x ↦ Measure.ext fun E hE ↦ ?_
    have hproj : Measurable (fun y : Fin (m + 1) → K ↦ fun i : Fin m ↦ y (k.succAbove i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (k.succAbove i)
    have hInd : Measurable (E.indicator (1 : (Fin m → K) → ℝ≥0∞)) := measurable_const.indicator hE
    rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE,
      Kernel.lintegral_map _ hproj x hInd,
      finMarkovKernel_lintegral_succ κ t x (F := fun y ↦ E.indicator 1 fun i ↦ y (k.succAbove i))
        (hInd.comp hproj)]
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp only [Fin.succAbove_zero, Fin.cons_succ]
      cases m with
      | zero => simp_rw [finMarkovKernel_lintegral_zero κ _ hInd, lintegral_const, measure_univ,
        mul_one]
      | succ m' =>
        have ht01 : t 0 ≤ t 1 := ht (Fin.zero_le 1)
        have hstep : ∀ y₀ : K,
            ∫⁻ y', E.indicator (1 : (Fin (m' + 1) → K) → ℝ≥0∞) y'
              ∂(finMarkovKernel κ (fun i : Fin (m' + 1) ↦ t i.succ - t 0) y₀) =
            ∫⁻ y₁, ∫⁻ y'', E.indicator (1 : (Fin (m' + 1) → K) → ℝ≥0∞) (Fin.cons y₁ y'')
              ∂(finMarkovKernel κ (fun i : Fin m' ↦ t i.succ.succ - t 1) y₁)
              ∂(κ (t 1 - t 0) y₀) := fun y₀ ↦ by
          rw [finMarkovKernel_lintegral_succ κ _ y₀ hInd]
          have hsub : (fun i : Fin m' ↦ (t i.succ.succ - t 0) - (t 1 - t 0)) =
              fun i : Fin m' ↦ t i.succ.succ - t 1 :=
            funext fun i ↦
              nnreal_tsub_tsub_cancel ht01 (ht (Fin.succ_le_succ_iff.mpr (Fin.zero_le _)))
          simp only [Fin.succ_zero_eq_one, hsub]
        simp_rw [hstep]
        rw [← Kernel.lintegral_comp (κ (t 1 - t 0)) (κ (t 0)) x
            (Measurable.lintegral_kernel_prod_right
              (f := fun y₁ y'' ↦ E.indicator (1 : (Fin (m' + 1) → K) → ℝ≥0∞) (Fin.cons y₁ y''))
              (hInd.comp measurable_finCons)),
          hcomp (t 0) (t 1 - t 0), add_tsub_cancel_of_le ht01,
          finMarkovKernel_lintegral_succ κ (t ∘ Fin.succ) x hInd]
        rfl
    · cases m with
      | zero => exact j.elim0
      | succ m' =>
        have hcf : ∀ (y₀ : K) (y' : Fin (m' + 1) → K),
            (fun i : Fin (m' + 1) ↦ (Fin.cons y₀ y' : Fin (m' + 2) → K) (j.succ.succAbove i)) =
              Fin.cons y₀ (fun i : Fin m' ↦ y' (j.succAbove i)) := fun y₀ y' ↦
          funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i
        simp_rw [hcf]
        rw [finMarkovKernel_lintegral_succ κ (t ∘ j.succ.succAbove) x hInd]
        have ht0 : (t ∘ j.succ.succAbove) 0 = t 0 := by simp [Function.comp_apply]
        have hts : (fun i : Fin m' ↦ (t ∘ j.succ.succAbove) i.succ - t 0) =
            (fun i : Fin (m' + 1) ↦ t i.succ - t 0) ∘ j.succAbove :=
          funext fun i ↦ by simp [Function.comp_apply]
        rw [ht0, hts]
        refine lintegral_congr fun y₀ ↦ ?_
        have hIH := congrArg (fun η : Kernel K (Fin m' → K) ↦ η y₀)
          (finMarkovKernel_removeNth κ hcomp (fun i : Fin (m' + 1) ↦ t i.succ - t 0)
            (fun _ _ h ↦ tsub_le_tsub_right (ht (Fin.succ_le_succ_iff.mpr h)) (t 0)) j)
        have hmeas_g : Measurable (fun y : Fin (m' + 1) → K ↦ fun i : Fin m' ↦ y (j.succAbove i)) :=
          measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j.succAbove i)
        have hmeas_f : Measurable (fun y' : Fin m' → K ↦
            E.indicator (1 : (Fin (m' + 1) → K) → ℝ≥0∞) (Fin.cons y₀ y')) :=
          hInd.comp (measurable_finCons.comp (measurable_const.prodMk measurable_id))
        rw [← hIH, Kernel.lintegral_map _ hmeas_g y₀ hmeas_f]

/-- Disintegration of a Lebesgue integral against `finMarkovKernel κ t x` at the final coordinate
along a monotone time tuple `t`. -/
theorem finMarkovKernel_snoc (κ : ℝ≥0 → Kernel K K) [∀ t, IsMarkovKernel (κ t)] :
    ∀ {m : ℕ} (t : Fin (m + 2) → ℝ≥0), Monotone t → ∀ (x : K)
      {G : (Fin (m + 1) → K) → K → ℝ≥0∞}, Measurable (Function.uncurry G) →
      ∫⁻ y, G (Fin.init y) (y (Fin.last (m + 1))) ∂(finMarkovKernel κ t x) =
        ∫⁻ z, ∫⁻ w, G z w
          ∂(κ (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) (z (Fin.last m)))
          ∂(finMarkovKernel κ (Fin.init t) x)
  | m, t, ht, x, G, hG => by
    have hinit_m : Measurable (Fin.init : (Fin (m + 2) → K) → Fin (m + 1) → K) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hGm : Measurable (fun y : Fin (m + 2) → K ↦ G (Fin.init y) (y (Fin.last (m + 1)))) :=
      hG.comp (hinit_m.prodMk (measurable_pi_apply _))
    have houter : Measurable (fun z : Fin (m + 1) → K ↦
        ∫⁻ w, G z w ∂(κ (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) (z (Fin.last m)))) := by
      simpa only [Kernel.lintegral_comap] using Measurable.lintegral_kernel_prod_right
        (κ := (κ (t (Fin.last (m + 1)) - t (Fin.last m).castSucc)).comap
          (fun u : Fin (m + 1) → K ↦ u (Fin.last m)) (measurable_pi_apply _)) hG
    rw [finMarkovKernel_lintegral_succ κ t x hGm,
      finMarkovKernel_lintegral_succ κ (Fin.init t) x houter]
    refine lintegral_congr fun y₀ ↦ ?_
    cases m with
    | zero =>
      have hG0 : Measurable (fun y' : Fin 1 → K ↦
          G (Fin.init (Fin.cons y₀ y' : Fin 2 → K)) ((Fin.cons y₀ y' : Fin 2 → K) (Fin.last 1))) :=
        hGm.comp (measurable_finCons.comp (measurable_const.prodMk measurable_id))
      rw [finMarkovKernel_lintegral_succ κ _ y₀ hG0]
      have hinner : ∀ y₁ : K,
          ∫⁻ y'', G (Fin.init (Fin.cons y₀ (Fin.cons y₁ y'' : Fin 1 → K) : Fin 2 → K))
              ((Fin.cons y₀ (Fin.cons y₁ y'' : Fin 1 → K) : Fin 2 → K) (Fin.last 1))
            ∂(finMarkovKernel κ (fun i : Fin 0 ↦
              t i.succ.succ - t 0 - (t (Fin.succ 0) - t 0)) y₁) =
          G (Fin.cons y₀ Fin.elim0) y₁ := fun y₁ ↦ by
        rw [finMarkovKernel_lintegral_zero κ y₁
          (F := fun y'' : Fin 0 → K ↦
            G (Fin.init (Fin.cons y₀ (Fin.cons y₁ y'' : Fin 1 → K) : Fin 2 → K))
              ((Fin.cons y₀ (Fin.cons y₁ y'' : Fin 1 → K) : Fin 2 → K) (Fin.last 1)))
          (hG0.comp (measurable_finCons.comp (measurable_const.prodMk measurable_id)))]
        congr 1; ext i; fin_cases i; rfl
      simp_rw [hinner]
      rw [finMarkovKernel_lintegral_zero κ y₀
        (F := fun y' : Fin 0 → K ↦ ∫⁻ w, G (Fin.cons y₀ y') w
          ∂(κ (t (Fin.last 1) - t (Fin.last 0).castSucc) ((Fin.cons y₀ y' : Fin 1 →
            K) (Fin.last 0))))
        (houter.comp (measurable_finCons.comp (measurable_const.prodMk measurable_id)))]
      rfl
    | succ m' =>
      have hGy₀ : Measurable (Function.uncurry fun (z' : Fin (m' + 1) → K) (w : K) ↦
          G (Fin.cons y₀ z') w) :=
        hG.comp ((measurable_finCons.comp (measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd)
      have hIH := finMarkovKernel_snoc κ (fun i : Fin (m' + 2) ↦ t i.succ - t 0)
        (fun _ _ h ↦ tsub_le_tsub_right (ht (Fin.succ_le_succ_iff.mpr h)) (t 0)) y₀ hGy₀
      have hEq1 : (fun y' : Fin (m' + 2) → K ↦
          G (Fin.init (Fin.cons y₀ y' : Fin (m' + 3) → K))
            ((Fin.cons y₀ y' : Fin (m' + 3) → K) (Fin.last (m' + 2)))) =
          fun y' : Fin (m' + 2) → K ↦ G (Fin.cons y₀ (Fin.init y')) (y' (Fin.last (m' + 1))) :=
        funext fun y' ↦ by congr 1; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      have hgap : (t (Fin.last (m' + 1)).succ - t 0) - (t (Fin.last m').castSucc.succ - t 0) =
          t (Fin.last (m' + 2)) - t (Fin.last (m' + 1)).castSucc :=
        nnreal_tsub_tsub_cancel (ht (Fin.zero_le _))
          (ht (Fin.succ_le_succ_iff.mpr (Fin.le_last _)))
      rw [hEq1, hIH, hgap]; rfl

private noncomputable def ratMarkovFamily (κ : ℝ≥0 → Kernel K K) (x : K)
    (J : Finset ℚ≥0) : Measure (∀ _ : J, K) :=
  (finMarkovKernel κ (fun i ↦ ((J.orderIsoOfFin rfl i : ℚ≥0) : ℝ≥0)) x).map
    (fun y (q : J) ↦ y ((J.orderIsoOfFin rfl).symm q))

private lemma ratMarkovFamily_eq_of_card (κ : ℝ≥0 → Kernel K K) (x : K)
    (J : Finset ℚ≥0) {n : ℕ} (hcard : J.card = n) :
    ratMarkovFamily κ x J =
      (finMarkovKernel κ (fun i : Fin n ↦ ((J.orderIsoOfFin hcard i : ℚ≥0) : ℝ≥0)) x).map
        (fun y (q : J) ↦ y ((J.orderIsoOfFin hcard).symm q)) := by
  subst hcard; rfl

private instance isProbabilityMeasure_ratMarkovFamily (κ : ℝ≥0 → Kernel K K)
    [∀ t, IsMarkovKernel (κ t)] (x : K) (J : Finset ℚ≥0) :
    IsProbabilityMeasure (ratMarkovFamily κ x J) :=
  ⟨by rw [ratMarkovFamily, Measure.map_apply (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma isProjectiveMeasureFamily_ratMarkovFamily (κ : ℝ≥0 → Kernel K K)
    [∀ t, IsMarkovKernel (κ t)] (hcomp : ∀ a b, κ b ∘ₖ κ a = κ (a + b)) (x : K) :
    IsProjectiveMeasureFamily (α := fun _ : ℚ≥0 ↦ K) (ratMarkovFamily κ x) := by
  have herase : ∀ (I : Finset ℚ≥0) {a : ℚ≥0} (ha : a ∈ I),
      (ratMarkovFamily κ x I).map (Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ K)
        (Finset.erase_subset a I)) = ratMarkovFamily κ x (I.erase a) := by
    intro I a ha
    set I' := I.erase a
    have hcard : I.card = I'.card + 1 := (Finset.card_erase_add_one ha).symm
    let eI' : Fin I'.card ≃o I' := I'.orderIsoOfFin rfl
    let eCast : Fin (I'.card + 1) ≃o I := I.orderIsoOfFin hcard
    let k : Fin (I'.card + 1) := eCast.symm ⟨a, ha⟩
    have hEmb : (fun i : Fin I'.card ↦ (eCast (k.succAbove i) : ℚ≥0)) =
        fun i : Fin I'.card ↦ (eI' i : ℚ≥0) :=
      Finset.orderEmbOfFin_unique (s := I') rfl
        (fun i ↦ Finset.mem_erase.mpr ⟨fun heq ↦ k.succAbove_ne i
          (eCast.injective (Subtype.ext (by simpa [k] using heq))), (eCast _).2⟩)
        (fun _ _ h ↦ eCast.strictMono (k.succAbove_lt_succAbove_iff.mpr h))
    have hm_eCast : Measurable (fun y : Fin (I'.card + 1) → K ↦ fun q : I ↦ y (eCast.symm q)) :=
      measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (eCast.symm q)
    rw [ratMarkovFamily_eq_of_card κ x I hcard,
      Measure.map_map
        (Finset.measurable_restrict₂ (X := fun _ : ℚ≥0 ↦ K) (Finset.erase_subset a I)) hm_eCast]
    have hcm : (Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ K) (Finset.erase_subset a I)) ∘
        (fun y : Fin (I'.card + 1) → K ↦ fun q : I ↦ y (eCast.symm q)) =
        (fun z : Fin I'.card → K ↦ fun q : I' ↦ z (eI'.symm q)) ∘
        (fun y : Fin (I'.card + 1) → K ↦ fun i : Fin I'.card ↦ y (k.succAbove i)) := by
      funext y q; change y (eCast.symm ⟨q.1, _⟩) = y (k.succAbove (eI'.symm q)); congr 1
      apply eCast.injective; apply Subtype.ext
      simpa only [OrderIso.apply_symm_apply] using (congrFun hEmb (eI'.symm q)).symm
    have hm_p : Measurable (fun y : Fin (I'.card + 1) →
      K ↦ fun i : Fin I'.card ↦ y (k.succAbove i)) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    rw [hcm, ← Measure.map_map (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hm_p]
    have hrem := congrArg (fun η : Kernel K (Fin I'.card → K) ↦ η x)
      (finMarkovKernel_removeNth κ hcomp (fun i ↦ ((eCast i : ℚ≥0) : ℝ≥0))
        (fun _ _ h ↦ NNRat.cast_le.mpr (eCast.monotone h)) k)
    rw [Kernel.map_apply _ hm_p] at hrem
    rw [hrem, show ((fun i : Fin (I'.card + 1) ↦ ((eCast i : ℚ≥0) : ℝ≥0)) ∘ k.succAbove) =
        fun i : Fin I'.card ↦ ((eI' i : ℚ≥0) : ℝ≥0) from
      funext fun i ↦ congrArg (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (congrFun hEmb i)]
    rfl
  intro I J hJI
  suffices ∀ (n : ℕ) (I J : Finset ℚ≥0) (hJI : J ⊆ I), (I \ J).card = n →
      ratMarkovFamily κ x J =
        (ratMarkovFamily κ x I).map (Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ K) hJI) from
    this (I \ J).card I J hJI rfl
  intro n; induction n with
  | zero =>
    intro I J hJI hcard
    have hEq : I = J := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)) hJI
    subst hEq; exact (Measure.map_id (μ := ratMarkovFamily κ x I)).symm
  | succ n ih =>
    intro I J hJI hcard
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (I \ J).card)
    rw [Finset.mem_sdiff] at ha
    have hJI' : J ⊆ I.erase a := Finset.subset_erase.mpr ⟨hJI, ha.2⟩
    have hcard' : ((I.erase a) \ J).card = n := by
      have : (I.erase a) \ J = (I \ J).erase a := by
        ext b; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha), hcard]; omega
    rw [show Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ K) hJI =
        Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ K) hJI' ∘
          Finset.restrict₂ (π := fun _ : ℚ≥0 ↦ K) (Finset.erase_subset a I) from rfl,
      ← Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℚ≥0 ↦ K) hJI')
        (Finset.measurable_restrict₂ (X := fun _ : ℚ≥0 ↦ K) (Finset.erase_subset a I)),
      herase I ha.1]
    exact ih (I.erase a) J hJI' hcard'

end ProjectiveLimit

section RatPathLaw

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The Kolmogorov projective limit measure on `ℚ≥0 → K` determined by a semigroup of Markov
transition kernels `κ` starting at `x`. -/
noncomputable def ratPathLaw (κ : ℝ≥0 → Kernel K K)
    [∀ t, IsMarkovKernel (κ t)] (hcomp : ∀ a b, κ b ∘ₖ κ a = κ (a + b)) (x : K) :
    Measure (ℚ≥0 → K) :=
  MeasureTheory.projectiveLimit (α := fun _ : ℚ≥0 ↦ K) (ratMarkovFamily κ x)
    (isProjectiveMeasureFamily_ratMarkovFamily κ hcomp x)

/-- The projective path law `ratPathLaw κ hcomp x` is a probability measure. -/
instance isProbabilityMeasure_ratPathLaw (κ : ℝ≥0 → Kernel K K)
    [∀ t, IsMarkovKernel (κ t)] (hcomp : ∀ a b, κ b ∘ₖ κ a = κ (a + b)) (x : K) :
    IsProbabilityMeasure (ratPathLaw κ hcomp x) :=
  MeasureTheory.isProbabilityMeasure_projectiveLimit _

/-- Along any strictly increasing tuple of rational times `q`, the finite-dimensional pushforward
of `ratPathLaw κ hcomp x` equals `finMarkovKernel κ (fun i ↦ q i) x`. -/
theorem ratPathLaw_map_strictMono (κ : ℝ≥0 → Kernel K K)
    [∀ t, IsMarkovKernel (κ t)] (hcomp : ∀ a b, κ b ∘ₖ κ a = κ (a + b)) (x : K)
    {m : ℕ} (q : Fin m → ℚ≥0) (hstrict : StrictMono q) :
    (ratPathLaw κ hcomp x).map (fun ω (i : Fin m) ↦ ω (q i)) =
      finMarkovKernel κ (fun i ↦ (q i : ℝ≥0)) x := by
  set J : Finset ℚ≥0 := Finset.univ.image q
  have hcard : J.card = m := by
    rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_fin]
  let eJ : Fin m ≃o J := J.orderIsoOfFin hcard
  have hEmb : q = fun i ↦ (eJ i : ℚ≥0) :=
    Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Finset.mem_image_of_mem q (Finset.mem_univ i)) hstrict
  have hproj : (ratPathLaw κ hcomp x).map J.restrict = ratMarkovFamily κ x J :=
    (MeasureTheory.isProjectiveLimit_projectiveLimit
      (isProjectiveMeasureFamily_ratMarkovFamily κ hcomp x)) J
  have hm1 : Measurable (fun f : ∀ _ : J, K ↦ fun i : Fin m ↦ f (eJ i)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  rw [show (fun ω : ℚ≥0 → K ↦ fun i : Fin m ↦ ω (q i)) =
      (fun f : ∀ _ : J, K ↦ fun i : Fin m ↦ f (eJ i)) ∘ J.restrict from
      funext fun ω ↦ funext fun i ↦ by change ω (q i) = ω (eJ i : ℚ≥0); rw [congrFun hEmb i],
    ← Measure.map_map hm1 (Finset.measurable_restrict J), hproj,
    ratMarkovFamily_eq_of_card κ x J hcard,
    Measure.map_map hm1 (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _),
    show ((fun f : ∀ _ : J, K ↦ fun i : Fin m ↦ f (eJ i)) ∘
      fun y : Fin m →
        K ↦ fun r : J ↦ y (eJ.symm r)) = id from funext fun y ↦ funext fun i ↦ by simp,
    Measure.map_id,
    show (fun i : Fin m ↦ ((eJ i : ℚ≥0) : ℝ≥0)) = fun i ↦ (q i : ℝ≥0) from
      funext fun i ↦ congrArg (fun r : ℚ≥0 ↦ (r : ℝ≥0)) (congrFun hEmb i).symm]

end RatPathLaw

/-! ### Pointwise resolvent representation and unit-rate supermedian property -/

section ResolventSupermedian

variable {K : Type*} [MetricSpace K] [CompactSpace K]

/-- Pointwise Laplace representation of the contraction semigroup resolvent on `C(K, ℝ)`. -/
theorem compactFeller_resolvent_eval_eq
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)) (α : ℝ) (hα : 0 < α)
    (g : C(K, ℝ)) (x : K) :
    S.resolvent α hα g x =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(α * s)) * S.realOperator s g x := by
  have hint := S.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
    S.hasGrowthBound α (by simpa using hα) g
  have h := ContinuousLinearMap.integral_comp_comm (ContinuousMap.evalCLM ℝ x) hint
  rw [← S.resolvent_apply α hα g] at h
  exact h.symm

/-- For a positive contraction semigroup, the unit-rate resolvent preserves nonnegativity. -/
theorem compactFeller_resolvent_one_nonneg
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (g : C(K, ℝ)) (hg : ∀ x, 0 ≤ g x) (x : K) : 0 ≤ S.resolvent 1 one_pos g x := by
  rw [compactFeller_resolvent_eval_eq]
  refine setIntegral_nonneg measurableSet_Ioi fun s _ ↦ mul_nonneg (Real.exp_nonneg _) ?_
  rw [S.toStronglyContinuousSemigroup.realOperator_def, S.toStronglyContinuousSemigroup_apply]
  exact hpos s.toNNReal g hg x

/-- For a positive contraction semigroup and nonnegative `g : C(K, ℝ)`, the unit-rate resolvent
`u = R_1 g` satisfies the `1`-supermedian inequality `exp(-t) * S_t u ≤ u`. -/
theorem compactFeller_resolvent_one_supermedian
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hpos : ∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x)
    (g : C(K, ℝ)) (hg : ∀ x, 0 ≤ g x) (t : ℝ≥0) (x : K) :
    Real.exp (-(t : ℝ)) * S t (S.resolvent 1 one_pos g) x ≤ S.resolvent 1 one_pos g x := by
  have hint := S.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
    S.hasGrowthBound 1 (by norm_num) g
  have hS := ContinuousLinearMap.integral_comp_comm (S t) hint
  rw [← S.resolvent_apply 1 one_pos g] at hS
  have hEval := ContinuousLinearMap.integral_comp_comm (ContinuousMap.evalCLM ℝ x)
    ((S t).integrable_comp hint)
  rw [hS] at hEval
  have hLHS : S t (S.resolvent 1 one_pos g) x = Real.exp (t : ℝ) * ∫ s in Set.Ioi (0 : ℝ),
      Real.exp (-((t : ℝ) + s)) * S.realOperator ((t : ℝ) + s) g x := by
    change (ContinuousMap.evalCLM ℝ x) (S t (S.resolvent 1 one_pos g)) = _
    rw [← hEval, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    change S t (Real.exp (-(1 * s)) • S.realOperator s g) x = _
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, ← S.toStronglyContinuousSemigroup_apply,
      ← S.toStronglyContinuousSemigroup.realOperator_coe,
      ← S.toStronglyContinuousSemigroup.realOperator_add_apply (t : ℝ) s
        (NNReal.coe_nonneg t) (le_of_lt hs), ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hFint : IntegrableOn
      (fun r : ℝ ↦ Real.exp (-(1 * r)) * S.realOperator r g x) (Set.Ioi (0 : ℝ)) :=
    ((ContinuousMap.evalCLM ℝ x).integrable_comp hint).congr
      (Filter.Eventually.of_forall fun r ↦ by
        simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul])
  let F : ℝ → ℝ := fun r ↦ Real.exp (-(1 * r)) * S.realOperator r g x
  have hshift : ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-((t : ℝ) + s)) * S.realOperator ((t : ℝ) + s) g x =
      ∫ r in Set.Ioi (t : ℝ), F r := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_left_eq_self (fun r ↦ (Set.Ioi (t : ℝ)).indicator F r) t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Set.Ioi (0 : ℝ)
    · have hts : (t : ℝ) + s ∈ Set.Ioi (t : ℝ) := lt_add_of_pos_right _ hs
      simp [F, Set.indicator_of_mem hs, Set.indicator_of_mem hts]
    · have hts : (t : ℝ) + s ∉ Set.Ioi (t : ℝ) := fun h ↦
        hs (by simp only [Set.mem_Ioi] at h ⊢; linarith)
      simp [F, Set.indicator_of_notMem hs, Set.indicator_of_notMem hts]
  rw [hLHS, hshift, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    compactFeller_resolvent_eval_eq]
  refine setIntegral_mono_set hFint ?_
    (ae_of_all _ fun r hr ↦ Set.Ioi_subset_Ioi (NNReal.coe_nonneg t) hr)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
  refine mul_nonneg (Real.exp_nonneg _) ?_
  rw [S.toStronglyContinuousSemigroup.realOperator_def, S.toStronglyContinuousSemigroup_apply]
  exact hpos r.toNNReal g hg x

end ResolventSupermedian

end PaperLib.ProbabilityTheory
