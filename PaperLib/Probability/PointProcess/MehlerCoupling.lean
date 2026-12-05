module

public import PaperLib.Probability.PointProcess.MalliavinStein
public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import PaperLib.Analysis.SymmetricFock.Basic
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Poisson Mehler Coupling, Mecke Shift Invariance, and Wick Spectral Contraction

Develops the Mecke null-set shift invariance for single and double Dirac insertions, the canonical
independent thinning coupling `(mehlerBase, mehlerShift)` on `X × Icc (0 : ℝ) 1`, and the `L²`
real Poisson Wick exponential calculus and Fock spectral contraction under coefficient dilation
`u ∈ [0, 1]` under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.ae_add_dirac_of_ae_eq`,
  `PaperLib.ProbabilityTheory.ae_add_dirac_two_of_ae_eq`,
  `PaperLib.ProbabilityTheory.ae_addTwoDiff_eq_of_ae_eq`: Mecke null-set shift invariance for
  single and iterated Dirac additions and second-order add-one differences.
* `PaperLib.ProbabilityTheory.mehlerCouplingLaw`, `PaperLib.ProbabilityTheory.mehlerBase`,
  `PaperLib.ProbabilityTheory.mehlerShift`,
  `PaperLib.ProbabilityTheory.isPoissonRandomMeasure_mehlerBase`,
  `PaperLib.ProbabilityTheory.isPoissonRandomMeasure_mehlerShift`,
  `PaperLib.ProbabilityTheory.identDistrib_mehlerBase_mehlerShift`: canonical independent thinning
  coupling and its joint symmetry.
* `PaperLib.ProbabilityTheory.RealPoissonPart`, `PaperLib.ProbabilityTheory.RealPoissonPart.empty`,
  `PaperLib.ProbabilityTheory.RealPoissonPart.scale`, `PaperLib.ProbabilityTheory.realWickFun`,
  `PaperLib.ProbabilityTheory.inner_realWickFun_eq`,
  `PaperLib.ProbabilityTheory.integral_realWickFun_base_shift_eq`,
  `PaperLib.ProbabilityTheory.addOneDiff_realWickFun_ae_eq`,
  `PaperLib.ProbabilityTheory.inPoissonSobolev_realWickFun`,
  `PaperLib.ProbabilityTheory.integral_sum_realWickFun_scale_sq_le`,
  `PaperLib.ProbabilityTheory.integral_sum_realWickFun_scale_sq_le_mul_of_sum_eq_zero`: real
  Poisson Wick exponentials, Sobolev regularity, Mehler covariance, and Fock spectral contraction.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open _root_.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace _root_.ProbabilityTheory RealInnerProductSpace
  Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Mecke Null-Set Shift Invariance -/

section MeckeNullInvariance

variable {X : Type*} [MeasurableSpace X]

private lemma ae_add_dirac_null {Λ : Measure X} [SigmaFinite Λ] {S : Set (Measure X)}
    (hS : MeasurableSet S) (hS0 : Λ.poissonLaw S = 0) :
    ∀ᵐ p : X × Measure X ∂(Λ.prod Λ.poissonLaw), (p.2 + Measure.dirac p.1) ∉ S := by
  suffices hall : ∀ m : ℕ, ∀ᵐ p : X × Measure X
      ∂((Λ.prod Λ.poissonLaw).restrict (spanningSets Λ m ×ˢ univ)),
      (p.2 + Measure.dirac p.1) ∉ S by
    have hae := (ae_restrict_iUnion_iff (fun m ↦ spanningSets Λ m ×ˢ univ)
      (fun p : X × Measure X ↦ (p.2 + Measure.dirac p.1) ∉ S)).mpr hall
    rwa [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ, Measure.restrict_univ] at hae
  intro m
  let A := spanningSets Λ m; have hA : MeasurableSet A := measurableSet_spanningSets Λ m
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  let g : X × Measure X → ℝ≥0∞ := fun q ↦ A.indicator 1 q.1 * S.indicator 1 q.2
  have hg : Measurable g := ((measurable_one.indicator hA).comp measurable_fst).mul
    ((measurable_one.indicator hS).comp measurable_snd)
  have hm := (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ).lintegral_mecke hg
  simp only [id_eq] at hm
  have hrhs0 : ∫⁻ μ, ∫⁻ x, g (x, μ) ∂μ ∂Λ.poissonLaw = 0 := by
    have hpt : (fun μ ↦ ∫⁻ x, g (x, μ) ∂μ) = fun μ ↦ S.indicator (fun ν ↦ ν A) μ := by
      ext μ; by_cases hμ : μ ∈ S <;> simp [g, hμ, lintegral_indicator_one hA]
    rw [hpt, lintegral_indicator hS, Measure.restrict_eq_zero.mpr hS0, lintegral_zero_measure]
  have hm_int : Measurable fun p : X × Measure X ↦
      S.indicator (1 : Measure X → ℝ≥0∞) (p.2 + Measure.dirac p.1) :=
    (measurable_one.indicator hS).comp Measure.measurable_add_dirac
  have hzero : ∫⁻ p : X × Measure X, S.indicator (1 : Measure X → ℝ≥0∞)
      (p.2 + Measure.dirac p.1) ∂((Λ.restrict A).prod Λ.poissonLaw) = 0 := by
    rw [lintegral_prod _ hm_int.aemeasurable, ← lintegral_indicator hA]
    have hswap : (fun x ↦ A.indicator (fun x ↦ ∫⁻ μ, S.indicator (1 : Measure X → ℝ≥0∞)
        (μ + Measure.dirac x) ∂Λ.poissonLaw) x) =
        fun x ↦ ∫⁻ μ, g (x, μ + Measure.dirac x) ∂Λ.poissonLaw := by
      ext x; by_cases hx : x ∈ A <;> simp [g, hx]
    rw [hswap, ← hm, hrhs0]
  filter_upwards [(lintegral_eq_zero_iff hm_int).mp hzero] with p hp_eq hpS
  simp only [hpS, indicator_of_mem, Pi.one_apply] at hp_eq
  exact one_ne_zero hp_eq

/-- Almost-everywhere equality under `Λ.poissonLaw` transfers to `(Λ.prod Λ.poissonLaw)`-a.e.
equality after adding a single Dirac mass `Measure.dirac x`. -/
theorem ae_add_dirac_of_ae_eq {Λ : Measure X} [SigmaFinite Λ] {H₁ H₂ : Measure X → ℝ}
    (h₁ : Measurable H₁) (h₂ : Measurable H₂) (hae : H₁ =ᵐ[Λ.poissonLaw] H₂) :
    (fun p : X × Measure X ↦ H₁ (p.2 + Measure.dirac p.1)) =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ H₂ (p.2 + Measure.dirac p.1) := by
  filter_upwards [ae_add_dirac_null (measurableSet_eq_fun h₁ h₂).compl (ae_iff.mp hae)] with p hp
  by_contra hne; exact hp hne

private lemma ae_add_dirac_two_null {Λ : Measure X} [SigmaFinite Λ] {S : Set (Measure X)}
    (hS : MeasurableSet S) (hS0 : Λ.poissonLaw S = 0) :
    ∀ᵐ q : X × X × Measure X ∂(Λ.prod (Λ.prod Λ.poissonLaw)),
      (q.2.2 + Measure.dirac q.1 + Measure.dirac q.2.1) ∉ S := by
  suffices hall : ∀ m : ℕ, ∀ᵐ q : X × X × Measure X
      ∂((Λ.prod (Λ.prod Λ.poissonLaw)).restrict
        (spanningSets Λ m ×ˢ (spanningSets Λ m ×ˢ (univ : Set (Measure X))))),
      (q.2.2 + Measure.dirac q.1 + Measure.dirac q.2.1) ∉ S by
    have hunion :
        (⋃ m : ℕ, spanningSets Λ m ×ˢ (spanningSets Λ m ×ˢ (univ : Set (Measure X)))) = univ := by
      ext q; simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
      obtain ⟨m₁, hm₁⟩ := mem_iUnion.mp (iUnion_spanningSets Λ ▸ mem_univ q.1)
      obtain ⟨m₂, hm₂⟩ := mem_iUnion.mp (iUnion_spanningSets Λ ▸ mem_univ q.2.1)
      exact ⟨max m₁ m₂, monotone_spanningSets Λ (le_max_left _ _) hm₁,
        monotone_spanningSets Λ (le_max_right _ _) hm₂⟩
    have hae := (ae_restrict_iUnion_iff
      (fun m ↦ spanningSets Λ m ×ˢ (spanningSets Λ m ×ˢ (univ : Set (Measure X))))
      (fun q : X × X × Measure X ↦ (q.2.2 + Measure.dirac q.1 + Measure.dirac q.2.1) ∉ S)).mpr hall
    rwa [hunion, Measure.restrict_univ] at hae
  intro m
  let A := spanningSets Λ m; have hA : MeasurableSet A := measurableSet_spanningSets Λ m
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  let h : X × X × Measure X → ℝ≥0∞ :=
    fun q ↦ A.indicator 1 q.1 * A.indicator 1 q.2.1 * S.indicator 1 q.2.2
  have hh : Measurable h := (((measurable_one.indicator hA).comp measurable_fst).mul
      ((measurable_one.indicator hA).comp (measurable_fst.comp measurable_snd))).mul
      ((measurable_one.indicator hS).comp (measurable_snd.comp measurable_snd))
  have hm2 := (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ).lintegral_lintegral_mecke hh
  simp only [id_eq] at hm2
  have hlhs0 : ∫⁻ μ, ∫⁻ x, ∫⁻ y, h (x, y, μ) ∂μ ∂μ ∂Λ.poissonLaw = 0 := by
    have hpt : (fun μ ↦ ∫⁻ x, ∫⁻ y, h (x, y, μ) ∂μ ∂μ) =
        fun μ ↦ S.indicator (fun ν ↦ ν A * ν A) μ := by
      ext μ; by_cases hμ : μ ∈ S
      · simp only [h, hμ, indicator_of_mem, Pi.one_apply, mul_one, mul_assoc]
        have hx (x : X) : (∫⁻ y, A.indicator 1 x * A.indicator 1 y ∂μ) = A.indicator 1 x * μ A := by
          rw [lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA]
        simp_rw [hx]; rw [lintegral_mul_const _ (measurable_one.indicator hA),
          lintegral_indicator_one hA]
      · simp [h, hμ]
    rw [hpt, lintegral_indicator hS, Measure.restrict_eq_zero.mpr hS0, lintegral_zero_measure]
  have hfirst0 : ∫⁻ x, ∫⁻ y, ∫⁻ μ,
      h (x, y, μ + Measure.dirac x + Measure.dirac y) ∂Λ.poissonLaw ∂Λ ∂Λ = 0 :=
    (add_eq_zero.mp (hm2.symm.trans hlhs0)).1
  have hm_int : Measurable fun q : X × X × Measure X ↦
      S.indicator (1 : Measure X → ℝ≥0∞) (q.2.2 + Measure.dirac q.1 + Measure.dirac q.2.1) :=
    (measurable_one.indicator hS).comp
      (((measurable_snd.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)).add
        (Measure.measurable_dirac.comp (measurable_fst.comp measurable_snd)))
  have hzero : ∫⁻ q : X × X × Measure X,
      S.indicator (1 : Measure X → ℝ≥0∞) (q.2.2 + Measure.dirac q.1 + Measure.dirac q.2.1)
      ∂((Λ.restrict A).prod ((Λ.restrict A).prod Λ.poissonLaw)) = 0 := by
    rw [lintegral_prod _ hm_int.aemeasurable, ← lintegral_indicator hA]
    have hinner : (fun x ↦ A.indicator (fun x ↦ ∫⁻ p : X × Measure X,
        S.indicator (1 : Measure X → ℝ≥0∞) (p.2 + Measure.dirac x + Measure.dirac p.1)
        ∂((Λ.restrict A).prod Λ.poissonLaw)) x) =
        fun x ↦ ∫⁻ y, ∫⁻ μ, h (x, y, μ + Measure.dirac x + Measure.dirac y) ∂Λ.poissonLaw ∂Λ := by
      ext x
      have hm_y : Measurable fun p : X × Measure X ↦
          S.indicator (1 : Measure X → ℝ≥0∞) (p.2 + Measure.dirac x + Measure.dirac p.1) :=
        (measurable_one.indicator hS).comp
          ((measurable_snd.add measurable_const).add (Measure.measurable_dirac.comp measurable_fst))
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, lintegral_prod _ hm_y.aemeasurable, ← lintegral_indicator hA]
        exact lintegral_congr fun y ↦ by by_cases hy : y ∈ A <;> simp [h, hx, hy]
      · simp [h, hx]
    rw [hinner, hfirst0]
  filter_upwards [(lintegral_eq_zero_iff hm_int).mp hzero] with q hq_eq hqS
  simp only [hqS, indicator_of_mem, Pi.one_apply] at hq_eq
  exact one_ne_zero hq_eq

/-- Almost-everywhere equality under `Λ.poissonLaw` transfers to
`(Λ.prod (Λ.prod Λ.poissonLaw))`-a.e. equality after adding two Dirac masses. -/
theorem ae_add_dirac_two_of_ae_eq {Λ : Measure X} [SigmaFinite Λ] {H₁ H₂ : Measure X → ℝ}
    (h₁ : Measurable H₁) (h₂ : Measurable H₂) (hae : H₁ =ᵐ[Λ.poissonLaw] H₂) :
    (fun q : X × X × Measure X ↦ H₁ (q.2.2 + Measure.dirac q.1 + Measure.dirac q.2.1))
      =ᵐ[Λ.prod (Λ.prod Λ.poissonLaw)]
      fun q ↦ H₂ (q.2.2 + Measure.dirac q.1 + Measure.dirac q.2.1) := by
  filter_upwards [ae_add_dirac_two_null (measurableSet_eq_fun h₁ h₂).compl (ae_iff.mp hae)] with
    q hq
  by_contra hne; exact hq hne

/-- Almost-everywhere invariance of the second-order add-one difference `addTwoDiff` under
`Λ.poissonLaw`-a.e. equality. -/
theorem ae_addTwoDiff_eq_of_ae_eq {Λ : Measure X} [SigmaFinite Λ] {H₁ H₂ : Measure X → ℝ}
    (h₁ : Measurable H₁) (h₂ : Measurable H₂) (hae : H₁ =ᵐ[Λ.poissonLaw] H₂) :
    (fun q : X × X × Measure X ↦ addTwoDiff H₁ q.1 q.2.1 q.2.2)
      =ᵐ[Λ.prod (Λ.prod Λ.poissonLaw)]
      fun q ↦ addTwoDiff H₂ q.1 q.2.1 q.2.2 := by
  have hae_d := ae_add_dirac_of_ae_eq h₁ h₂ hae
  have hq1 : (fun q : X × X × Measure X ↦ H₁ (q.2.2 + Measure.dirac q.2.1))
      =ᵐ[Λ.prod (Λ.prod Λ.poissonLaw)] fun q ↦ H₂ (q.2.2 + Measure.dirac q.2.1) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (h₁.comp ((measurable_snd.comp measurable_snd).add
        (Measure.measurable_dirac.comp (measurable_fst.comp measurable_snd))))
      (h₂.comp ((measurable_snd.comp measurable_snd).add
        (Measure.measurable_dirac.comp (measurable_fst.comp measurable_snd)))))).mpr
      (Eventually.of_forall fun _ ↦ hae_d)
  have hq2 : (fun q : X × X × Measure X ↦ H₁ (q.2.2 + Measure.dirac q.1))
      =ᵐ[Λ.prod (Λ.prod Λ.poissonLaw)] fun q ↦ H₂ (q.2.2 + Measure.dirac q.1) := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (h₁.comp ((measurable_snd.comp measurable_snd).add
        (Measure.measurable_dirac.comp measurable_fst)))
      (h₂.comp ((measurable_snd.comp measurable_snd).add
        (Measure.measurable_dirac.comp measurable_fst))))).mpr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hae_d] with x hx
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (h₁.comp (measurable_snd.add measurable_const))
      (h₂.comp (measurable_snd.add measurable_const)))).mpr (Eventually.of_forall fun _ ↦ hx)
  have hq0 : (fun q : X × X × Measure X ↦ H₁ q.2.2)
      =ᵐ[Λ.prod (Λ.prod Λ.poissonLaw)] fun q ↦ H₂ q.2.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (h₁.comp (measurable_snd.comp measurable_snd))
      (h₂.comp (measurable_snd.comp measurable_snd)))).mpr (Eventually.of_forall fun _ ↦
        (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (h₁.comp measurable_snd)
          (h₂.comp measurable_snd))).mpr (Eventually.of_forall fun _ ↦ hae))
  filter_upwards [ae_add_dirac_two_of_ae_eq h₁ h₂ hae, hq2, hq1, hq0] with q h2 hx hy hb
  simp only [addTwoDiff_eq, h2, hx, hy, hb]

end MeckeNullInvariance

/-! ### 2. Independent Thinning Coupling for the Poisson Mehler Semigroup -/

section ThinningCoupling

private abbrev MehlerSpace (X : Type*) [MeasurableSpace X] := Measure (X × Icc (0 : ℝ) 1)

private abbrev MehlerPair (X : Type*) [MeasurableSpace X] := MehlerSpace X × MehlerSpace X

variable {X : Type*} [MeasurableSpace X]

private def mehlerMarkLaw (Λ : Measure X) [SigmaFinite Λ] : Measure (MehlerSpace X) :=
  (Λ.prod (volume : Measure (Icc (0 : ℝ) 1))).poissonLaw

private lemma isProbabilityMeasure_mehlerMarkLaw (Λ : Measure X) [SigmaFinite Λ] :
    IsProbabilityMeasure (mehlerMarkLaw Λ) := by dsimp only [mehlerMarkLaw]; infer_instance

/-- Canonical product coupling probability law for the Poisson Mehler semigroup on
`Measure (X × Icc (0 : ℝ) 1) × Measure (X × Icc (0 : ℝ) 1)`. -/
def mehlerCouplingLaw (Λ : Measure X) [SigmaFinite Λ] :
    Measure (Measure (X × Icc (0 : ℝ) 1) × Measure (X × Icc (0 : ℝ) 1)) :=
  (Λ.prod (volume : Measure (Icc (0 : ℝ) 1))).poissonLaw.prod
    (Λ.prod (volume : Measure (Icc (0 : ℝ) 1))).poissonLaw

/-- Definitional expansion of `mehlerCouplingLaw`. -/
lemma mehlerCouplingLaw_def (Λ : Measure X) [SigmaFinite Λ] :
    mehlerCouplingLaw Λ =
      (Λ.prod (volume : Measure (Icc (0 : ℝ) 1))).poissonLaw.prod
        (Λ.prod (volume : Measure (Icc (0 : ℝ) 1))).poissonLaw := (rfl)

/-- The canonical coupling law `mehlerCouplingLaw Λ` is a probability measure. -/
theorem isProbabilityMeasure_mehlerCouplingLaw (Λ : Measure X) [SigmaFinite Λ] :
    IsProbabilityMeasure (mehlerCouplingLaw Λ) := by
  dsimp only [mehlerCouplingLaw]; infer_instance

/-- Base Poisson point configuration `ω.1.map Prod.fst` on the Mehler coupling space. -/
def mehlerBase (ω : Measure (X × Icc (0 : ℝ) 1) × Measure (X × Icc (0 : ℝ) 1)) : Measure X :=
  ω.1.map Prod.fst

/-- Definitional expansion of `mehlerBase`. -/
lemma mehlerBase_def :
    (mehlerBase : Measure (X × Icc (0 : ℝ) 1) × Measure (X × Icc (0 : ℝ) 1) → Measure X) =
      fun ω ↦ ω.1.map Prod.fst := (rfl)

/-- Pointwise evaluation of `mehlerBase`. -/
@[simp, grind =] theorem mehlerBase_apply
    (ω : Measure (X × Icc (0 : ℝ) 1) × Measure (X × Icc (0 : ℝ) 1)) :
    mehlerBase ω = ω.1.map Prod.fst := (rfl)

/-- Giry measurability of `mehlerBase`. -/
theorem measurable_mehlerBase :
    Measurable (mehlerBase :
      Measure (X × Icc (0 : ℝ) 1) × Measure (X × Icc (0 : ℝ) 1) → Measure X) :=
  (Measure.measurable_map _ measurable_fst).comp measurable_fst

private def mehlerFinEvent (Λ : Measure X) [SigmaFinite Λ] : Set (MehlerSpace X) :=
  {ξ | ∀ m : ℕ, ξ (disjointed (spanningSets Λ) m ×ˢ univ) < ∞}

private lemma measurableSet_mehlerFinEvent (Λ : Measure X) [SigmaFinite Λ] :
    MeasurableSet (mehlerFinEvent Λ) := by
  rw [show mehlerFinEvent Λ = ⋂ m : ℕ, {ξ : MehlerSpace X |
      ξ (disjointed (spanningSets Λ) m ×ˢ univ) < ∞} from by ext; simp [mehlerFinEvent]]
  exact MeasurableSet.iInter fun m ↦ measurableSet_lt (Measure.measurable_coe
    ((MeasurableSet.disjointed (measurableSet_spanningSets Λ) m).prod MeasurableSet.univ))
    measurable_const

private lemma ae_mem_mehlerFinEvent (Λ : Measure X) [SigmaFinite Λ] :
    ∀ᵐ ξ ∂mehlerMarkLaw Λ, ξ ∈ mehlerFinEvent Λ := by
  have hp := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
    (Λ.prod (volume : Measure (Icc (0 : ℝ) 1)))
  change ∀ᵐ ξ ∂mehlerMarkLaw Λ, ∀ m : ℕ, ξ (disjointed (spanningSets Λ) m ×ˢ univ) < ∞
  rw [ae_all_iff]; intro m
  refine hp.ae_lt_top ((MeasurableSet.disjointed (measurableSet_spanningSets Λ) m).prod
    MeasurableSet.univ) (by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top
        ((measure_mono (disjointed_subset _ m)).trans_lt (measure_spanningSets_lt_top Λ m))
        (measure_lt_top _ _))

private lemma measurable_thinPiece (Λ : Measure X) [SigmaFinite Λ]
    (R : ℝ → (X × Icc (0 : ℝ) 1) → Prop)
    (hR_meas : MeasurableSet {z : (ℝ × MehlerSpace X) × (X × Icc (0 : ℝ) 1) | R z.1.1 z.2}) :
    Measurable fun p : ℝ × MehlerSpace X ↦
      by classical exact if p.2 ∈ mehlerFinEvent Λ then
        (p.2.restrict {q | R p.1 q}).map Prod.fst else 0 := by
  classical
  refine Measure.measurable_measure.mpr fun B hB ↦ ?_
  let D : ℕ → Set X := disjointed (spanningSets Λ)
  have hD : ∀ m, MeasurableSet (D m) :=
    fun m ↦ MeasurableSet.disjointed (measurableSet_spanningSets Λ) m
  let term : ℕ → ℝ × MehlerSpace X → ℝ≥0∞ := fun m p ↦
    {p : ℝ × MehlerSpace X | p.2 (D m ×ˢ univ) < ∞}.indicator
      (fun p ↦ ∫⁻ q in D m ×ˢ (univ : Set (Icc (0 : ℝ) 1)),
        {z : (ℝ × MehlerSpace X) × (X × Icc (0 : ℝ) 1) | z.2.1 ∈ B ∧ R z.1.1 z.2}.indicator
          (1 : (ℝ × MehlerSpace X) × (X × Icc (0 : ℝ) 1) → ℝ≥0∞) (p, q) ∂p.2) p
  have hterm_meas : ∀ m, Measurable (term m) := fun m ↦ by
    have h1 : MeasurableSet {z : ℝ × (X × Icc (0 : ℝ) 1) × MehlerSpace X | z.2.1.1 ∈ B} :=
      (measurable_fst.comp (measurable_fst.comp measurable_snd)) hB
    have h2 : MeasurableSet {z : ℝ × (X × Icc (0 : ℝ) 1) × MehlerSpace X | R z.1 z.2.1} :=
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp measurable_snd)) hR_meas
    convert Measure.measurable_indicator_lt_top_setLIntegral_param
      ((hD m).prod MeasurableSet.univ) (measurable_one.indicator (h1.inter h2)) using 1
    ext p; simp only [term]; congr 1
  have heq : (fun p : ℝ × MehlerSpace X ↦
      (if p.2 ∈ mehlerFinEvent Λ then (p.2.restrict {q | R p.1 q}).map Prod.fst else 0) B) =
      fun p ↦ if p.2 ∈ mehlerFinEvent Λ then ∑' m, term m p else 0 := by
    ext p; by_cases hpE : p.2 ∈ mehlerFinEvent Λ
    · simp only [hpE, ↓reduceIte]
      have hsec : MeasurableSet {q : X × Icc (0 : ℝ) 1 | R p.1 q} :=
        measurable_prodMk_left hR_meas
      rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (hB.preimage measurable_fst)]
      have hset : Prod.fst ⁻¹' B ∩ {q : X × Icc (0 : ℝ) 1 | R p.1 q} =
          ⋃ m : ℕ, (D m ×ˢ (univ : Set (Icc (0 : ℝ) 1))) ∩
            {q : X × Icc (0 : ℝ) 1 | q.1 ∈ B ∧ R p.1 q} := by
        ext q; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion, mem_prod,
          mem_univ, and_true]; constructor
        · rintro ⟨hqB, hqR⟩
          obtain ⟨m, hm⟩ := mem_iUnion.mp
            ((iUnion_disjointed (f := spanningSets Λ)).trans (iUnion_spanningSets Λ) ▸ mem_univ q.1)
          exact ⟨m, hm, hqB, hqR⟩
        · rintro ⟨m, _, hqB, hqR⟩; exact ⟨hqB, hqR⟩
      have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦
          (D m ×ˢ (univ : Set (Icc (0 : ℝ) 1))) ∩ {q | q.1 ∈ B ∧ R p.1 q}) := fun m₁ m₂ hm ↦
        disjoint_left.mpr fun q h1 h2 ↦
          disjoint_left.mp (disjoint_disjointed (spanningSets Λ) hm) h1.1.1 h2.1.1
      rw [hset, measure_iUnion hdisj (fun m ↦
        ((hD m).prod MeasurableSet.univ).inter ((hB.preimage measurable_fst).inter hsec))]
      refine tsum_congr fun m ↦ ?_
      dsimp only [term]; rw [indicator_of_mem (hpE m)]
      have hint : (∫⁻ q in D m ×ˢ (univ : Set (Icc (0 : ℝ) 1)),
          {z : (ℝ × MehlerSpace X) × (X × Icc (0 : ℝ) 1) |
            z.2.1 ∈ B ∧ R z.1.1 z.2}.indicator 1 (p, q) ∂p.2) =
          ∫⁻ q in D m ×ˢ (univ : Set (Icc (0 : ℝ) 1)),
            {q : X × Icc (0 : ℝ) 1 | q.1 ∈ B ∧ R p.1 q}.indicator 1 q ∂p.2 :=
        lintegral_congr fun q ↦ by by_cases hq : q.1 ∈ B ∧ R p.1 q <;> simp [hq]
      have hset2 : (D m ×ˢ (univ : Set (Icc (0 : ℝ) 1))) ∩
          {q : X × Icc (0 : ℝ) 1 | q.1 ∈ B ∧ R p.1 q} =
          (Prod.fst ⁻¹' B ∩ {q : X × Icc (0 : ℝ) 1 | R p.1 q}) ∩
            (D m ×ˢ (univ : Set (Icc (0 : ℝ) 1))) := by ext q; simp; tauto
      rw [hint, hset2, ← Measure.restrict_apply ((hB.preimage measurable_fst).inter hsec)]
      exact (lintegral_indicator_one ((hB.preimage measurable_fst).inter hsec)).symm
    · simp [hpE]
  rw [heq]
  exact Measurable.ite ((measurableSet_mehlerFinEvent Λ).preimage measurable_snd)
    (Measurable.tsum hterm_meas) measurable_const

/-- Mehler-thinned and independently replenished point configuration at interpolation parameter
`u ∈ [0, 1]` on the canonical coupling space. -/
def mehlerShift (Λ : Measure X) [SigmaFinite Λ] (u : ℝ)
    (ω : Measure (X × Icc (0 : ℝ) 1) × Measure (X × Icc (0 : ℝ) 1)) : Measure X := by
  classical
  exact
    (if ∀ m : ℕ, ω.1 (disjointed (spanningSets Λ) m ×ˢ univ) < ∞ then
      (ω.1.restrict {q : X × Icc (0 : ℝ) 1 | (q.2 : ℝ) ≤ u}).map Prod.fst else 0) +
    (if ∀ m : ℕ, ω.2 (disjointed (spanningSets Λ) m ×ˢ univ) < ∞ then
      (ω.2.restrict {q : X × Icc (0 : ℝ) 1 | u < (q.2 : ℝ)}).map Prod.fst else 0)

/-- Definitional expansion of `mehlerShift`. -/
lemma mehlerShift_def (Λ : Measure X) [SigmaFinite Λ] (u : ℝ) :
    mehlerShift Λ u = fun ω ↦ by
      classical
      exact
        (if ∀ m : ℕ, ω.1 (disjointed (spanningSets Λ) m ×ˢ univ) < ∞ then
          (ω.1.restrict {q : X × Icc (0 : ℝ) 1 | (q.2 : ℝ) ≤ u}).map Prod.fst else 0) +
        (if ∀ m : ℕ, ω.2 (disjointed (spanningSets Λ) m ×ˢ univ) < ∞ then
          (ω.2.restrict {q : X × Icc (0 : ℝ) 1 | u < (q.2 : ℝ)}).map Prod.fst else 0) := (rfl)

/-- Pointwise evaluation of `mehlerShift`. -/
@[simp, grind =] theorem mehlerShift_apply (Λ : Measure X) [SigmaFinite Λ] (u : ℝ)
    (ω : Measure (X × Icc (0 : ℝ) 1) × Measure (X × Icc (0 : ℝ) 1)) :
    mehlerShift Λ u ω = by
      classical
      exact
        (if ∀ m : ℕ, ω.1 (disjointed (spanningSets Λ) m ×ˢ univ) < ∞ then
          (ω.1.restrict {q : X × Icc (0 : ℝ) 1 | (q.2 : ℝ) ≤ u}).map Prod.fst else 0) +
        (if ∀ m : ℕ, ω.2 (disjointed (spanningSets Λ) m ×ˢ univ) < ∞ then
          (ω.2.restrict {q : X × Icc (0 : ℝ) 1 | u < (q.2 : ℝ)}).map Prod.fst else 0) := (rfl)

/-- Joint Giry measurability of `(u, ω) ↦ mehlerShift Λ u ω`. -/
theorem measurable_mehlerShift_uncurry (Λ : Measure X) [SigmaFinite Λ] :
    Measurable fun p : ℝ × (Measure (X × Icc (0 : ℝ) 1) × Measure (X × Icc (0 : ℝ) 1)) ↦
      mehlerShift Λ p.1 p.2 := by
  classical
  have h1 : MeasurableSet
      {z : (ℝ × MehlerSpace X) × (X × Icc (0 : ℝ) 1) | (z.2.2 : ℝ) ≤ z.1.1} :=
    measurableSet_le (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.comp measurable_fst)
  have h2 : MeasurableSet
      {z : (ℝ × MehlerSpace X) × (X × Icc (0 : ℝ) 1) | z.1.1 < (z.2.2 : ℝ)} :=
    measurableSet_lt (measurable_fst.comp measurable_fst)
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
  let msnd : ℝ × MehlerPair X → MehlerPair X := Prod.snd
  have hmsnd : Measurable msnd := measurable_snd
  have hm1 := (measurable_thinPiece Λ (fun u q ↦ (q.2 : ℝ) ≤ u) h1).comp
    (measurable_fst.prodMk (measurable_fst.comp hmsnd))
  have hm2 := (measurable_thinPiece Λ (fun u q ↦ u < (q.2 : ℝ)) h2).comp
    (measurable_fst.prodMk (measurable_snd.comp hmsnd))
  change Measurable fun p : ℝ × MehlerPair X ↦
    (if p.2.1 ∈ mehlerFinEvent Λ then
      (p.2.1.restrict {q | (q.2 : ℝ) ≤ p.1}).map Prod.fst else 0) +
    (if p.2.2 ∈ mehlerFinEvent Λ then
      (p.2.2.restrict {q | p.1 < (q.2 : ℝ)}).map Prod.fst else 0)
  exact hm1.add hm2

/-- Giry measurability of `mehlerShift Λ u` for fixed `u : ℝ`. -/
theorem measurable_mehlerShift (Λ : Measure X) [SigmaFinite Λ] (u : ℝ) :
    Measurable (mehlerShift Λ u) :=
  (measurable_mehlerShift_uncurry Λ).comp (measurable_const.prodMk measurable_id)

private lemma mehlerShift_ae_eq_raw (Λ : Measure X) [SigmaFinite Λ] (u : ℝ) :
    mehlerShift Λ u =ᵐ[mehlerCouplingLaw Λ] fun ω ↦
      (ω.1.restrict {q : X × Icc (0 : ℝ) 1 | (q.2 : ℝ) ≤ u}).map Prod.fst +
        (ω.2.restrict {q : X × Icc (0 : ℝ) 1 | u < (q.2 : ℝ)}).map Prod.fst := by
  classical
  have _ := isProbabilityMeasure_mehlerMarkLaw Λ
  filter_upwards [(measurePreserving_fst (μ := mehlerMarkLaw Λ) (ν := mehlerMarkLaw Λ))
      |>.quasiMeasurePreserving.ae (ae_mem_mehlerFinEvent Λ),
    (measurePreserving_snd (μ := mehlerMarkLaw Λ) (ν := mehlerMarkLaw Λ))
      |>.quasiMeasurePreserving.ae (ae_mem_mehlerFinEvent Λ)] with ω h1 h2
  have h1' : ∀ m : ℕ, ω.1 (disjointed (spanningSets Λ) m ×ˢ univ) < ∞ := h1
  have h2' : ∀ m : ℕ, ω.2 (disjointed (spanningSets Λ) m ×ˢ univ) < ∞ := h2
  simp [mehlerShift_apply, h1', h2']

/-- `mehlerBase` is a Poisson random measure of intensity `Λ` under `mehlerCouplingLaw Λ`. -/
theorem isPoissonRandomMeasure_mehlerBase (Λ : Measure X) [SigmaFinite Λ] :
    IsPoissonRandomMeasure (mehlerCouplingLaw Λ) mehlerBase Λ := by
  have _ := isProbabilityMeasure_mehlerMarkLaw Λ
  have hp1 := (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
    (Λ.prod (volume : Measure (Icc (0 : ℝ) 1)))).of_identDistrib measurable_fst
    ⟨aemeasurable_id, measurable_fst.aemeasurable, by
      change (mehlerMarkLaw Λ).map id = (mehlerCouplingLaw Λ).map Prod.fst
      rw [Measure.map_id, mehlerCouplingLaw_def]
      exact ((measurePreserving_fst (μ := mehlerMarkLaw Λ) (ν := mehlerMarkLaw Λ)).map_eq).symm⟩
  have hmap : IsPoissonRandomMeasure (mehlerCouplingLaw Λ)
      (fun ω : MehlerPair X ↦ ω.1.map Prod.fst) Λ := by
    simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hp1.map measurable_fst
  exact hmap.congr measurable_mehlerBase (Eventually.of_forall fun _ ↦ rfl)

private def rawAccept (u : ℝ) (ξ : MehlerSpace X) : Measure X :=
  (ξ.restrict {q : X × Icc (0 : ℝ) 1 | (q.2 : ℝ) ≤ u}).map Prod.fst

private def rawReject (u : ℝ) (ξ : MehlerSpace X) : Measure X :=
  (ξ.restrict ({q : X × Icc (0 : ℝ) 1 | (q.2 : ℝ) ≤ u}ᶜ)).map Prod.fst

private lemma measurable_restrict_fixed {Y : Type*} [MeasurableSpace Y] {s : Set Y}
    (hs : MeasurableSet s) : Measurable (fun ξ : Measure Y ↦ ξ.restrict s) :=
  Measure.measurable_measure.mpr fun B hB ↦ by
    simpa only [Measure.restrict_apply hB] using Measure.measurable_coe (hB.inter hs)

private lemma measurable_rawAccept (u : ℝ) : Measurable (rawAccept (X := X) u) :=
  (Measure.measurable_map _ measurable_fst).comp (measurable_restrict_fixed
    (measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_const))

private lemma measurable_rawReject (u : ℝ) : Measurable (rawReject (X := X) u) :=
  (Measure.measurable_map _ measurable_fst).comp (measurable_restrict_fixed
    (measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_const).compl)

private lemma mehlerThinSplit (Λ : Measure X) [SigmaFinite Λ] {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IndepFun (rawAccept u) (rawReject u) (mehlerMarkLaw Λ) ∧
      IsPoissonRandomMeasure (mehlerCouplingLaw Λ) (fun ω ↦ rawAccept u ω.1)
        (ENNReal.ofReal u • Λ) ∧
      IsPoissonRandomMeasure (mehlerCouplingLaw Λ) (fun ω ↦ rawReject u ω.2)
        (ENNReal.ofReal (1 - u) • Λ) ∧
      (∀ ω : MehlerPair X, rawAccept u ω.1 + rawReject u ω.1 = mehlerBase ω) ∧
      ((fun ω ↦ rawAccept u ω.1 + rawReject u ω.2) =ᵐ[mehlerCouplingLaw Λ] mehlerShift Λ u) := by
  have _ := isProbabilityMeasure_mehlerMarkLaw Λ
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  have hthin := (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
    (Λ.prod (volume : Measure (Icc (0 : ℝ) 1)))).thinning_of_prod_unitInterval
    (p := fun _ : X ↦ (⟨u, hu0, hu1⟩ : Icc (0 : ℝ) 1)) measurable_const
  have hmp1 : MeasurePreserving (Prod.fst : MehlerPair X → MehlerSpace X)
      (mehlerCouplingLaw Λ) (mehlerMarkLaw Λ) := measurePreserving_fst
  have hmp2 : MeasurePreserving (Prod.snd : MehlerPair X → MehlerSpace X)
      (mehlerCouplingLaw Λ) (mehlerMarkLaw Λ) := measurePreserving_snd
  have hp_acc : IsPoissonRandomMeasure (mehlerCouplingLaw Λ) (fun ω ↦ rawAccept u ω.1)
      (ENNReal.ofReal u • Λ) := by
    have h1 := hthin.2.1.of_identDistrib ((measurable_rawAccept u).comp measurable_fst)
      ⟨(measurable_rawAccept u).aemeasurable,
        ((measurable_rawAccept u).comp measurable_fst).aemeasurable,
        by change (mehlerMarkLaw Λ).map (rawAccept u) =
          (mehlerCouplingLaw Λ).map (rawAccept u ∘ Prod.fst)
           rw [← Measure.map_map (measurable_rawAccept u) measurable_fst, hmp1.map_eq]⟩
    simpa only [Function.comp_def, MeasureTheory.withDensity_const] using h1
  have hp_rej : IsPoissonRandomMeasure (mehlerCouplingLaw Λ) (fun ω ↦ rawReject u ω.2)
      (ENNReal.ofReal (1 - u) • Λ) := by
    have h2 := hthin.2.2.1.of_identDistrib ((measurable_rawReject u).comp measurable_snd)
      ⟨(measurable_rawReject u).aemeasurable,
        ((measurable_rawReject u).comp measurable_snd).aemeasurable,
        by change (mehlerMarkLaw Λ).map (rawReject u) =
          (mehlerCouplingLaw Λ).map (rawReject u ∘ Prod.snd)
           rw [← Measure.map_map (measurable_rawReject u) measurable_snd, hmp2.map_eq]⟩
    simpa only [Function.comp_def, MeasureTheory.withDensity_const] using h2
  have hcompl : ({q : X × Icc (0 : ℝ) 1 | (q.2 : ℝ) ≤ u})ᶜ = {q | u < (q.2 : ℝ)} := by ext q; simp
  refine ⟨hthin.1, hp_acc, hp_rej, fun ω ↦ by simpa [rawAccept, rawReject] using hthin.2.2.2 ω.1,
    ?_⟩
  filter_upwards [mehlerShift_ae_eq_raw Λ u] with ω hω
  simpa [rawAccept, rawReject, hcompl] using hω.symm

/-- For every `u ∈ Icc (0 : ℝ) 1`, `mehlerShift Λ u` is a Poisson random measure of intensity
`Λ` under `mehlerCouplingLaw Λ`. -/
theorem isPoissonRandomMeasure_mehlerShift (Λ : Measure X) [SigmaFinite Λ] {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsPoissonRandomMeasure (mehlerCouplingLaw Λ) (mehlerShift Λ u) Λ := by
  have _ := isProbabilityMeasure_mehlerMarkLaw Λ
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  obtain ⟨_, hp_acc, hp_rej, _, hae⟩ := mehlerThinSplit Λ hu0 hu1
  have hind : IndepFun (fun ω ↦ rawAccept u ω.1) (fun ω ↦ rawReject u ω.2) (mehlerCouplingLaw Λ) :=
    ((indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        have hpair : (fun ω : MehlerPair X ↦ (ω.1, ω.2)) = id := rfl
        rw [hpair, Measure.map_id, mehlerCouplingLaw_def, Measure.map_fst_prod,
          Measure.map_snd_prod, measure_univ, one_smul])).comp
      (measurable_rawAccept u) (measurable_rawReject u)
  let F : Fin 2 → MehlerPair X → Measure X :=
    fun i ω ↦ if i = 0 then rawAccept u ω.1 else rawReject u ω.2
  have hiInd : iIndepFun (fun i : (Finset.univ : Finset (Fin 2)) ↦ F i.1) (mehlerCouplingLaw Λ)
    := by
    rw [iIndepFun_iff]; intro s f' hf'
    by_cases h0 : (⟨0, Finset.mem_univ 0⟩ : (Finset.univ : Finset (Fin 2))) ∈ s <;>
      by_cases h1 : (⟨1, Finset.mem_univ 1⟩ : (Finset.univ : Finset (Fin 2))) ∈ s
    · have hs : s = {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} := by
        ext x; fin_cases x <;> simp [h0, h1]
      rw [hs, Finset.set_biInter_insert, Finset.set_biInter_singleton,
        Finset.prod_insert (by simp), Finset.prod_singleton]
      simpa using hind _ _ (by simpa [F] using hf' _ (hs ▸ Finset.mem_insert_self _ _))
        (by simpa [F] using hf' _ (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · simp [show s = {⟨0, Finset.mem_univ 0⟩} from by ext x; fin_cases x <;> simp [h0, h1]]
    · simp [show s = {⟨1, Finset.mem_univ 1⟩} from by ext x; fin_cases x <;> simp [h0, h1]]
    · simp [show s = ∅ from by ext x; fin_cases x <;> simp [h0, h1]]
  have hsum := isPoissonRandomMeasure_finsetSum (s := (Finset.univ : Finset (Fin 2))) (N := F)
    (Λ := fun i : Fin 2 ↦ if i = 0 then ENNReal.ofReal u • Λ else ENNReal.ofReal (1 - u) • Λ)
    (fun i _ ↦ by fin_cases i <;> [exact hp_acc; exact hp_rej]) hiInd
  have hsum_N : (fun ω ↦ ∑ i : Fin 2, F i ω) = fun ω ↦ rawAccept u ω.1 + rawReject u ω.2 := by
    ext ω; simp [F, Fin.sum_univ_two]
  have hsum_Λ : (∑ i : Fin 2, if i = 0 then ENNReal.ofReal u • Λ else ENNReal.ofReal (1 - u) • Λ) =
    Λ := by
    rw [Fin.sum_univ_two]; change ENNReal.ofReal u • Λ + ENNReal.ofReal (1 - u) • Λ = Λ
    rw [← add_smul, ← ENNReal.ofReal_add hu0 (sub_nonneg.mpr hu1), add_sub_cancel,
      ENNReal.ofReal_one, one_smul]
  rw [hsum_N, hsum_Λ] at hsum
  exact hsum.congr (measurable_mehlerShift Λ u) hae

/-- **Joint symmetry of the Mehler thinning coupling**: under `mehlerCouplingLaw Λ`, the pair
`(mehlerBase, mehlerShift Λ u)` has the same joint law as `(mehlerShift Λ u, mehlerBase)` for
every `u ∈ Icc (0 : ℝ) 1`. -/
theorem identDistrib_mehlerBase_mehlerShift (Λ : Measure X) [SigmaFinite Λ] {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IdentDistrib (fun ω ↦ (mehlerBase ω, mehlerShift Λ u ω))
      (fun ω ↦ (mehlerShift Λ u ω, mehlerBase ω))
      (mehlerCouplingLaw Λ) (mehlerCouplingLaw Λ) := by
  have _ := isProbabilityMeasure_mehlerMarkLaw Λ
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  obtain ⟨hind_mark, _, _, hbase_pt, hshift_ae⟩ := mehlerThinSplit Λ hu0 hu1
  have hbase_raw : (fun ω : MehlerPair X ↦ (mehlerBase ω, mehlerShift Λ u ω))
      =ᵐ[mehlerCouplingLaw Λ]
      fun ω ↦ (rawAccept u ω.1 + rawReject u ω.1, rawAccept u ω.1 + rawReject u ω.2) := by
    filter_upwards [hshift_ae] with ω hω; exact Prod.ext (hbase_pt ω).symm hω.symm
  have hswap_raw : (fun ω : MehlerPair X ↦ (mehlerShift Λ u ω, mehlerBase ω))
      =ᵐ[mehlerCouplingLaw Λ]
      fun ω ↦ (rawAccept u ω.1 + rawReject u ω.2, rawAccept u ω.1 + rawReject u ω.1) :=
    hbase_raw.mono fun ω hω ↦ by simp only [Prod.ext_iff] at hω ⊢; exact ⟨hω.2, hω.1⟩
  refine ⟨(measurable_mehlerBase.prodMk (measurable_mehlerShift Λ u)).aemeasurable,
    ((measurable_mehlerShift Λ u).prodMk measurable_mehlerBase).aemeasurable, ?_⟩
  rw [Measure.map_congr hbase_raw, Measure.map_congr hswap_raw]
  let raw1 : MehlerPair X → Measure X × Measure X :=
    fun ω ↦ (rawAccept u ω.1 + rawReject u ω.1, rawAccept u ω.1 + rawReject u ω.2)
  let raw2 : MehlerPair X → Measure X × Measure X :=
    fun ω ↦ (rawAccept u ω.1 + rawReject u ω.2, rawAccept u ω.1 + rawReject u ω.1)
  have hraw1_m : Measurable raw1 := (((measurable_rawAccept u).comp measurable_fst).add
    ((measurable_rawReject u).comp measurable_fst)).prodMk
    (((measurable_rawAccept u).comp measurable_fst).add
      ((measurable_rawReject u).comp measurable_snd))
  have hraw2_m : Measurable raw2 := (((measurable_rawAccept u).comp measurable_fst).add
    ((measurable_rawReject u).comp measurable_snd)).prodMk
    (((measurable_rawAccept u).comp measurable_fst).add
      ((measurable_rawReject u).comp measurable_fst))
  have hmap_pair := (indepFun_iff_map_prod_eq_prod_map_map (measurable_rawAccept u).aemeasurable
    (measurable_rawReject u).aemeasurable).mp hind_mark
  let μ₁ := (mehlerMarkLaw Λ).map (rawAccept u); let μ₂ := (mehlerMarkLaw Λ).map (rawReject u)
  have : IsProbabilityMeasure ((mehlerCouplingLaw Λ).map raw1) :=
    ⟨by rw [Measure.map_apply hraw1_m MeasurableSet.univ]; simp⟩
  refine Measure.ext_prod fun {S₁ S₂} hS₁ hS₂ ↦ ?_
  rw [Measure.map_apply hraw1_m (hS₁.prod hS₂), Measure.map_apply hraw2_m (hS₁.prod hS₂)]
  have heval (T₁ T₂ : Set (Measure X)) (hT₁ : MeasurableSet T₁) (hT₂ : MeasurableSet T₂) :
      (mehlerCouplingLaw Λ) {ω |
        rawAccept u ω.1 + rawReject u ω.1 ∈ T₁ ∧ rawAccept u ω.1 + rawReject u ω.2 ∈ T₂} =
        ∫⁻ a, (∫⁻ b, T₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + b) ∂μ₂) *
          (∫⁻ c, T₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + c) ∂μ₂) ∂μ₁ := by
    let pairMap : MehlerPair X → (Measure X × Measure X) × Measure X :=
      Prod.map (fun ξ ↦ (rawAccept (X := X) u ξ, rawReject (X := X) u ξ)) (rawReject (X := X) u)
    have hz_m : MeasurableSet {z : (Measure X × Measure X) × Measure X |
        z.1.1 + z.1.2 ∈ T₁ ∧ z.1.1 + z.2 ∈ T₂} :=
      (hT₁.preimage (measurable_add.comp measurable_fst)).inter
        (hT₂.preimage ((measurable_fst.comp measurable_fst).add measurable_snd))
    have hmap_all : (mehlerCouplingLaw Λ).map pairMap = (μ₁.prod μ₂).prod μ₂ := by
      rw [← hmap_pair, Measure.map_prod_map (mehlerMarkLaw Λ) (mehlerMarkLaw Λ)
        ((measurable_rawAccept u).prodMk (measurable_rawReject u)) (measurable_rawReject u)]; rfl
    have hpm : Measurable pairMap :=
      ((measurable_rawAccept u).prodMk (measurable_rawReject u)).prodMap (measurable_rawReject u)
    rw [show {ω : MehlerPair X | rawAccept u ω.1 + rawReject u ω.1 ∈ T₁ ∧
        rawAccept u ω.1 + rawReject u ω.2 ∈ T₂} = pairMap ⁻¹' {z | z.1.1 + z.1.2 ∈ T₁ ∧
        z.1.1 + z.2 ∈ T₂} from rfl, ← Measure.map_apply hpm hz_m, hmap_all,
      ← lintegral_indicator_one hz_m, lintegral_prod _ (measurable_one.indicator hz_m).aemeasurable]
    have hpt : (fun p : Measure X × Measure X ↦ ∫⁻ c, {z : (Measure X × Measure X) × Measure X |
        z.1.1 + z.1.2 ∈ T₁ ∧ z.1.1 + z.2 ∈ T₂}.indicator 1 (p, c) ∂μ₂) =
        fun p ↦ T₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2) *
          ∫⁻ c, T₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + c) ∂μ₂ := by
      ext p; by_cases hp1 : p.1 + p.2 ∈ T₁
      · simp only [hp1, indicator_of_mem, one_mul]
        exact lintegral_congr fun c ↦ by by_cases hc : p.1 + c ∈ T₂ <;> simp [hp1, hc]
      · simp [hp1]
    have h_inner_m : Measurable fun p : Measure X × Measure X ↦
        T₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2) *
          ∫⁻ c, T₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + c) ∂μ₂ :=
      ((measurable_one.indicator hT₁).comp measurable_add).mul
        (((measurable_one.indicator hT₂).comp measurable_add).lintegral_prod_right'.comp
          measurable_fst)
    rw [hpt, lintegral_prod _ h_inner_m.aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    change ∫⁻ b, T₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + b) *
        ∫⁻ c, T₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + c) ∂μ₂ ∂μ₂ = _
    exact lintegral_mul_const _ ((measurable_one.indicator hT₁).comp (measurable_const.add
      measurable_id))
  rw [show raw1 ⁻¹' (S₁ ×ˢ S₂) = {ω | rawAccept u ω.1 + rawReject u ω.1 ∈ S₁ ∧
      rawAccept u ω.1 + rawReject u ω.2 ∈ S₂} from rfl,
    show raw2 ⁻¹' (S₁ ×ˢ S₂) = {ω | rawAccept u ω.1 + rawReject u ω.1 ∈ S₂ ∧
      rawAccept u ω.1 + rawReject u ω.2 ∈ S₁} from by ext ω; simp [raw2, and_comm],
    heval S₁ S₂ hS₁ hS₂, heval S₂ S₁ hS₂ hS₁]
  exact lintegral_congr fun a ↦ mul_comm _ _

end ThinningCoupling

/-! ### 3. Real Poisson Wick Exponentials, Covariance, and Fock Spectral Contraction -/

section RealPoissonChaos

/-- Finite disjoint-partition simple-function data in `L²(Λ)` for real Poisson Wick
exponentials. -/
structure RealPoissonPart (X : Type*) [MeasurableSpace X] (Λ : Measure X) where
  /-- Number of disjoint measurable cells. -/
  card : ℕ
  /-- Family of measurable cells `Fin card → Set X`. -/
  sets : Fin card → Set X
  /-- Measurability of each cell `sets i`. -/
  measurable : ∀ i, MeasurableSet (sets i)
  /-- Finiteness of `Λ (sets i)` for every `i`. -/
  measure_lt_top : ∀ i, Λ (sets i) < ⊤
  /-- Pairwise disjointness of the cells `sets`. -/
  disjoint : Pairwise (Disjoint on sets)
  /-- Real scalar weight assigned to each cell `sets i`. -/
  coeff : Fin card → ℝ

variable {X : Type*} [MeasurableSpace X]

/-- Empty partition (`card = 0`), corresponding to the constant Wick exponential `1`. -/
@[expose] def RealPoissonPart.empty (Λ : Measure X) : RealPoissonPart X Λ where
  card := 0; sets := Fin.elim0; measurable := fun i ↦ Fin.elim0 i
  measure_lt_top := fun i ↦ Fin.elim0 i; disjoint := fun i _ _ ↦ Fin.elim0 i; coeff := Fin.elim0

/-- Scale the scalar coefficients of a partition `P` by `u : ℝ`. -/
@[expose] def RealPoissonPart.scale {Λ : Measure X} (u : ℝ) (P : RealPoissonPart X Λ) :
    RealPoissonPart X Λ :=
  ⟨P.card, P.sets, P.measurable, P.measure_lt_top, P.disjoint, fun i ↦ u * P.coeff i⟩

/-- Number of cells of `RealPoissonPart.empty Λ` is `0`. -/
@[simp] theorem RealPoissonPart.empty_card (Λ : Measure X) :
    (RealPoissonPart.empty Λ).card = 0 := rfl

/-- Number of cells is preserved under `RealPoissonPart.scale`. -/
@[simp] theorem RealPoissonPart.scale_card {Λ : Measure X} (u : ℝ) (P : RealPoissonPart X Λ) :
    (P.scale u).card = P.card := rfl

/-- Partition cells are preserved under `RealPoissonPart.scale`. -/
@[simp] theorem RealPoissonPart.scale_sets {Λ : Measure X} (u : ℝ) (P : RealPoissonPart X Λ) :
    (P.scale u).sets = P.sets := rfl

/-- Coefficients scale by `u` under `RealPoissonPart.scale`. -/
@[simp] theorem RealPoissonPart.scale_coeff {Λ : Measure X} (u : ℝ) (P : RealPoissonPart X Λ) :
    (P.scale u).coeff = fun i ↦ u * P.coeff i := rfl

private def RealPoissonPart.stepC {Λ : Measure X} (P : RealPoissonPart X Λ) : Lp ℂ 2 Λ :=
  ∑ i : Fin P.card, (P.coeff i : ℂ) •
    indicatorConstLp 2 (P.measurable i) (P.measure_lt_top i).ne (1 : ℂ)

private lemma RealPoissonPart.scale_stepC {Λ : Measure X} (u : ℝ) (P : RealPoissonPart X Λ) :
    (P.scale u).stepC = (u : ℂ) • P.stepC := by
  dsimp only [RealPoissonPart.stepC, RealPoissonPart.scale]
  simp_rw [Complex.ofReal_mul, ← smul_smul]
  rw [← Finset.smul_sum]

private def consZero {m : ℕ} (c : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.cons 0 c

/-- Real Poisson Wick exponential functional
`exp (- ∑ i, c i * (Λ (A i)).toReal) * ∏ i, (1 + c i) ^ ⌊(μ (A i)).toNNReal⌋₊`
associated to a finite family of sets `A : Fin m → Set X` and weights `c : Fin m → ℝ`. -/
def realWickFun (Λ : Measure X) {m : ℕ} (A : Fin m → Set X) (c : Fin m → ℝ)
    (μ : Measure X) : ℝ :=
  Real.exp (- ∑ i : Fin m, c i * (Λ (A i)).toReal) *
    ∏ i : Fin m, (1 + c i) ^ ⌊(μ (A i)).toNNReal⌋₊

/-- Definitional expansion of `realWickFun`. -/
lemma realWickFun_def (Λ : Measure X) {m : ℕ} (A : Fin m → Set X) (c : Fin m → ℝ) :
    realWickFun Λ A c = fun μ ↦
      Real.exp (- ∑ i : Fin m, c i * (Λ (A i)).toReal) *
        ∏ i : Fin m, (1 + c i) ^ ⌊(μ (A i)).toNNReal⌋₊ := (rfl)

/-- Pointwise evaluation of `realWickFun`. -/
@[simp, grind =] theorem realWickFun_apply (Λ : Measure X) {m : ℕ} (A : Fin m → Set X)
    (c : Fin m → ℝ) (μ : Measure X) :
    realWickFun Λ A c μ =
      Real.exp (- ∑ i : Fin m, c i * (Λ (A i)).toReal) *
        ∏ i : Fin m, (1 + c i) ^ ⌊(μ (A i)).toNNReal⌋₊ := (rfl)

/-- Joint measurability of `(u, μ) ↦ realWickFun Λ A (fun i ↦ u * c i) μ`. -/
theorem measurable_realWickFun_param (Λ : Measure X) {m : ℕ} {A : Fin m → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (c : Fin m → ℝ) :
    Measurable fun p : ℝ × Measure X ↦ realWickFun Λ A (fun i ↦ p.1 * c i) p.2 := by
  have hexp : Measurable fun u : ℝ ↦
      Real.exp (- ∑ i : Fin m, (u * c i) * (Λ (A i)).toReal) :=
    Real.continuous_exp.measurable.comp (Measurable.neg (Finset.measurable_sum Finset.univ
      fun i _ ↦ (measurable_id.mul_const _).mul_const _))
  refine (hexp.comp measurable_fst).mul (Finset.measurable_fun_prod Finset.univ fun i _ ↦ ?_)
  have hpow : Measurable fun q : ℕ × ℝ ↦ (1 + q.2 * c i) ^ q.1 :=
    measurable_from_prod_countable_right fun n ↦
      (measurable_const.add (measurable_id.mul_const _)).pow_const n
  exact hpow.comp ((Nat.floor_mono.measurable.comp (ENNReal.measurable_toNNReal.comp
    ((Measure.measurable_coe (hA i)).comp measurable_snd))).prodMk measurable_fst)

/-- Measurability of `realWickFun Λ A c` on configuration space `Measure X`. -/
theorem measurable_realWickFun (Λ : Measure X) {m : ℕ} {A : Fin m → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (c : Fin m → ℝ) :
    Measurable (realWickFun Λ A c) := by
  have hm := (measurable_realWickFun_param Λ hA c).comp
    (Measurable.prodMk (measurable_const : Measurable fun _ : Measure X ↦ (1 : ℝ)) measurable_id)
  have hm' : Measurable fun μ : Measure X ↦ realWickFun Λ A (fun i ↦ c i) μ := by
    simpa only [Function.comp_def, one_mul, id_eq] using hm
  exact hm'

private lemma integrable_pow_poissonMeasure_real (r : ℝ≥0) (w : ℝ) :
    Integrable (fun n : ℕ ↦ w ^ n) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine ((NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * ‖w‖)).summable.mul_left
    (Real.exp (-r))).congr fun n ↦ by rw [norm_pow, mul_pow]; ring

private lemma integral_pow_poissonMeasure_real (r : ℝ≥0) (w : ℝ) :
    ∫ n : ℕ, w ^ n ∂poissonMeasure r = Real.exp ((r : ℝ) * (w - 1)) := by
  rw [integral_poissonMeasure r (fun n : ℕ ↦ w ^ n)]
  have h0 := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * w)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ] at h0
  have hterm : (fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n.factorial : ℝ)) • w ^ n) =
      fun n : ℕ ↦ Real.exp (-r) * (((r : ℝ) * w) ^ n / (n.factorial : ℝ)) :=
    funext fun n ↦ by rw [smul_eq_mul, mul_pow]; ring
  rw [hterm, h0.tsum_eq, ← Real.exp_add]; congr 1; ring

private lemma integrable_and_integral_prod_pow_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure X} {ℓ : Measure X}
    (hp : IsPoissonRandomMeasure P N ℓ) {m : ℕ} {A : Fin m → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, ℓ (A i) < ⊤)
    (hdisj : Pairwise (Disjoint on A)) (w : Fin m → ℝ) :
    Integrable (fun ω ↦ ∏ i : Fin m, (w i) ^ ⌊(N ω (A i)).toNNReal⌋₊) P ∧
      ∫ ω, ∏ i : Fin m, (w i) ^ ⌊(N ω (A i)).toNNReal⌋₊ ∂P =
        Real.exp (∑ i : Fin m, (ℓ (A i)).toReal * (w i - 1)) := by
  let M : Fin m → Ω → ℕ := fun i ω ↦ ⌊(N ω (A i)).toNNReal⌋₊
  have hM_meas : ∀ i, Measurable (M i) := fun i ↦
    Nat.floor_mono.measurable.comp (ENNReal.measurable_toNNReal.comp
      ((Measure.measurable_coe (hA i)).comp hp.measurable))
  have hM_indep : iIndepFun M P := (hp.iIndepFun hA hfin hdisj).comp
    (fun _ x ↦ ⌊x.toNNReal⌋₊) (fun _ ↦ Nat.floor_mono.measurable.comp ENNReal.measurable_toNNReal)
  have hM_law := fun i ↦ hp.hasLaw_natFloor (hA i) (hfin i)
  refine ⟨⟨(Finset.measurable_fun_prod Finset.univ fun i _ ↦
      Measurable.of_discrete.comp (hM_meas i)).aestronglyMeasurable, ?_⟩, ?_⟩
  · let Z : Fin m → Ω → ℝ≥0∞ := fun i ω ↦ (‖w i‖₊ : ℝ≥0∞) ^ M i ω
    have hlin := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Z
      (hM_indep.comp (fun i n ↦ (‖w i‖₊ : ℝ≥0∞) ^ n) (fun _ ↦ Measurable.of_discrete))
      (fun i ↦ Measurable.of_discrete.comp (hM_meas i))
    have hlt : ∀ i ∈ Finset.univ, (∫⁻ ω, Z i ω ∂P) < ⊤ := fun i _ ↦ by
      have hint := (hM_law i).integrable_comp
        (integrable_pow_poissonMeasure_real (ℓ (A i)).toNNReal ‖w i‖)
      have hz : ∀ ω, Z i ω = ‖‖w i‖ ^ M i ω‖ₑ := fun ω ↦ by
        rw [eNorm_pow, eNorm_eq_nnNorm, Real.nnNorm_of_nonneg (norm_nonneg _)]; rfl
      rw [funext hz]; exact hint.2
    have henorm : (fun ω ↦ ‖∏ i : Fin m, (w i) ^ M i ω‖ₑ) = fun ω ↦ ∏ i : Fin m, Z i ω :=
      funext fun ω ↦ by simp only [eNorm_eq_nnNorm, nnNorm_prod, nnNorm_pow, Z]; push_cast; rfl
    rw [HasFiniteIntegral, henorm, hlin]; exact ENNReal.prod_lt_top hlt
  · have hprod := hM_indep.integral_fun_prod_comp (fun i ↦ (hM_meas i).aemeasurable)
      (fun i ↦ (Measurable.of_discrete (f := fun n : ℕ ↦ (w i) ^ n)).aestronglyMeasurable)
    change (∫ ω, ∏ i : Fin m, (w i) ^ M i ω ∂P) = _
    rw [hprod, Real.exp_sum]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmap : ∫ ω, (w i) ^ M i ω ∂P = ∫ n : ℕ, (w i) ^ n ∂P.map (M i) :=
      (integral_map (hM_meas i).aemeasurable
        (Measurable.of_discrete (f := fun n : ℕ ↦ (w i) ^ n)).aestronglyMeasurable).symm
    rw [hmap, (hM_law i).map_eq, integral_pow_poissonMeasure_real]; rfl

/-- Every real Wick exponential `realWickFun Λ P.sets P.coeff` belongs to `L²(Λ.poissonLaw)`. -/
theorem memLp_realWickFun {Λ : Measure X} [SigmaFinite Λ] (P : RealPoissonPart X Λ) :
    MemLp (realWickFun Λ P.sets P.coeff) 2 Λ.poissonLaw := by
  have hm : AEStronglyMeasurable (realWickFun Λ P.sets P.coeff) Λ.poissonLaw :=
    (measurable_realWickFun Λ P.measurable P.coeff).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  let C : ℝ := Real.exp (- ∑ i : Fin P.card, P.coeff i * (Λ (P.sets i)).toReal) ^ 2
  have hint := (integrable_and_integral_prod_pow_real
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ)
    P.measurable P.measure_lt_top P.disjoint (fun i ↦ (1 + P.coeff i) ^ 2)).1.const_mul C
  refine hint.mono' (hm.pow 2) (Eventually.of_forall fun μ ↦ ?_)
  rw [realWickFun_apply, mul_pow, ← Finset.prod_pow,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (sq_nonneg _)
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm, pow_mul]; rfl

/-- Every real Wick exponential `realWickFun Λ P.sets P.coeff` is integrable under
`Λ.poissonLaw`. -/
theorem integrable_realWickFun {Λ : Measure X} [SigmaFinite Λ] (P : RealPoissonPart X Λ) :
    Integrable (realWickFun Λ P.sets P.coeff) Λ.poissonLaw :=
  (memLp_realWickFun P).integrable one_le_two

/-- Every real Wick exponential `realWickFun Λ P.sets P.coeff` has expectation `1` under
`Λ.poissonLaw`. -/
theorem integral_realWickFun_eq {Λ : Measure X} [SigmaFinite Λ] (P : RealPoissonPart X Λ) :
    ∫ μ, realWickFun Λ P.sets P.coeff μ ∂Λ.poissonLaw = 1 := by
  have hprod := (integrable_and_integral_prod_pow_real
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ)
    P.measurable P.measure_lt_top P.disjoint (fun i ↦ 1 + P.coeff i)).2
  simp_rw [realWickFun_apply]
  rw [integral_const_mul]
  change Real.exp (- ∑ i : Fin P.card, P.coeff i * (Λ (P.sets i)).toReal) *
      (∫ ω : Measure X, ∏ i : Fin P.card, (1 + P.coeff i) ^ ⌊(id ω (P.sets i)).toNNReal⌋₊
        ∂Λ.poissonLaw) = 1
  rw [hprod, ← Real.exp_add]
  have hexp0 : (- ∑ i : Fin P.card, P.coeff i * (Λ (P.sets i)).toReal) +
      ∑ i : Fin P.card, (Λ (P.sets i)).toReal * (1 + P.coeff i - 1) = 0 := by
    have hterm : (∑ i : Fin P.card, (Λ (P.sets i)).toReal * (1 + P.coeff i - 1)) =
        ∑ i : Fin P.card, P.coeff i * (Λ (P.sets i)).toReal :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hterm, neg_add_cancel]
  rw [hexp0, Real.exp_zero]

private lemma prod_pow_finProd_ae {Ω : Type*} [MeasurableSpace Ω] {P_base : Measure Ω}
    {N : Ω → Measure X} {ℓ : Measure X} (hp : IsPoissonRandomMeasure P_base N ℓ)
    {m n : ℕ} {A : Fin m → Set X} (c : Fin m → ℝ)
    {ι : Type*} [Fintype ι] {B : ι → Set X} (hB : ∀ t, MeasurableSet (B t))
    (hBfin : ∀ t, ℓ (B t) < ⊤) (hBdisj : Pairwise (Disjoint on B))
    (e : Fin (m + 1) × Fin n ≃ ι)
    (hcov : ∀ i : Fin m, A i = ⋃ y : Fin n, B (e (i.succ, y))) :
    ∀ᵐ ω ∂P_base,
      (∏ i : Fin m, (1 + c i) ^ ⌊(N ω (A i)).toNNReal⌋₊) =
        ∏ t : ι, (1 + consZero c (e.symm t).1) ^ ⌊(N ω (B t)).toNNReal⌋₊ := by
  have hnat : ∀ᵐ ω ∂P_base, ∀ t, (⌊(N ω (B t)).toNNReal⌋₊ : ℝ≥0∞) = N ω (B t) :=
    ae_all_iff.mpr fun t ↦ hp.ae_natCast_natFloor_eq (hB t) (hBfin t)
  filter_upwards [hnat] with ω hω
  rw [← e.prod_comp (fun t ↦ (1 + consZero c (e.symm t).1) ^ ⌊(N ω (B t)).toNNReal⌋₊),
    Fintype.prod_prod_type, Fin.prod_univ_succ]
  simp only [Equiv.symm_apply_apply, consZero, Fin.cons_zero, add_zero, one_pow,
    Finset.prod_const_one, one_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdisj_y : Pairwise (Disjoint on fun y : Fin n ↦ B (e (i.succ, y))) :=
    fun y₁ y₂ hy ↦ hBdisj (e.injective.ne (by simp [hy]))
  have hfl : ⌊(N ω (A i)).toNNReal⌋₊ = ∑ y : Fin n, ⌊(N ω (B (e (i.succ, y)))).toNNReal⌋₊ := by
    have hc : (N ω (A i)).toNNReal =
        ((∑ y : Fin n, ⌊(N ω (B (e (i.succ, y)))).toNNReal⌋₊ : ℕ) : ℝ≥0) := by
      rw [hcov i, measure_iUnion hdisj_y (fun y ↦ hB (e (i.succ, y))), tsum_fintype,
        ENNReal.toNNReal_sum (fun y _ ↦ by
          have h := hω (e (i.succ, y)); rw [← h]; exact ENNReal.natCast_ne_top _),
        Nat.cast_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [← hω (e (i.succ, y)), ENNReal.toNNReal_natCast, Nat.floor_natCast]
    rw [hc, Nat.floor_natCast]
  rw [hfl, ← Finset.prod_pow_eq_pow_sum]; rfl

private lemma refine_two_partitions {Λ : Measure X} (Q P : RealPoissonPart X Λ) :
    ∃ (B : Fin ((Q.card + 1) * (P.card + 1)) → Set X),
      (∀ t, MeasurableSet (B t)) ∧ (∀ t, Λ (B t) < ⊤) ∧ Pairwise (Disjoint on B) ∧
      (∀ j : Fin Q.card, Q.sets j = ⋃ x : Fin (P.card + 1),
        B (finProdFinEquiv (j.succ, x))) ∧
      (∀ i : Fin P.card, P.sets i = ⋃ y : Fin (Q.card + 1),
        B (finProdFinEquiv (y, i.succ))) ∧
      (∑ j : Fin Q.card, Q.coeff j * (Λ (Q.sets j)).toReal =
        ∑ t, consZero Q.coeff (finProdFinEquiv.symm t).1 * (Λ (B t)).toReal) ∧
      (∑ i : Fin P.card, P.coeff i * (Λ (P.sets i)).toReal =
        ∑ t, consZero P.coeff (finProdFinEquiv.symm t).2 * (Λ (B t)).toReal) ∧
      (∑ t, consZero Q.coeff (finProdFinEquiv.symm t).1 *
          consZero P.coeff (finProdFinEquiv.symm t).2 * (Λ (B t)).toReal =
        ∑ j : Fin Q.card, ∑ i : Fin P.card,
          Q.coeff j * P.coeff i * (Λ (Q.sets j ∩ P.sets i)).toReal) := by
  let UQ := ⋃ j : Fin Q.card, Q.sets j; let UP := ⋃ i : Fin P.card, P.sets i
  have hUQ : MeasurableSet UQ := MeasurableSet.iUnion Q.measurable
  have hUP : MeasurableSet UP := MeasurableSet.iUnion P.measurable
  have hUQ_fin : Λ UQ < ⊤ := (measure_iUnion_le Q.sets).trans_lt
    (by rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun j _ ↦ Q.measure_lt_top j)
  have hUP_fin : Λ UP < ⊤ := (measure_iUnion_le P.sets).trans_lt
    (by rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun i _ ↦ P.measure_lt_top i)
  let Q' : Fin (Q.card + 1) → Set X := Fin.cons (UP \ UQ) Q.sets
  let P' : Fin (P.card + 1) → Set X := Fin.cons (UQ \ UP) P.sets
  have hQ' : ∀ y, MeasurableSet (Q' y) := Fin.cases (hUP.diff hUQ) Q.measurable
  have hP' : ∀ x, MeasurableSet (P' x) := Fin.cases (hUQ.diff hUP) P.measurable
  have hQ'_fin : ∀ y, Λ (Q' y) < ⊤ :=
    Fin.cases ((measure_mono sdiff_subset).trans_lt hUP_fin) Q.measure_lt_top
  have hcons_disj : ∀ {n : ℕ} (S : Fin n → Set X), Pairwise (Disjoint on S) → ∀ (R : Set X),
      (∀ i, Disjoint (S i) R) → Pairwise (Disjoint on (Fin.cons R S)) :=
    fun S hS R hR y₁ y₂ hy ↦ by
      induction y₁ using Fin.cases <;> induction y₂ using Fin.cases
      · exact absurd rfl hy
      · exact (hR _).symm
      · exact hR _
      · exact hS fun h ↦ hy (congrArg Fin.succ h)
  have hQ'_disj := hcons_disj Q.sets Q.disjoint (UP \ UQ) fun j ↦
    disjoint_left.mpr fun x hxj hx ↦ hx.2 (mem_iUnion.mpr ⟨_, hxj⟩)
  have hP'_disj := hcons_disj P.sets P.disjoint (UQ \ UP) fun i ↦
    disjoint_left.mpr fun x hxi hx ↦ hx.2 (mem_iUnion.mpr ⟨_, hxi⟩)
  let e := finProdFinEquiv (m := Q.card + 1) (n := P.card + 1)
  let B : Fin ((Q.card + 1) * (P.card + 1)) → Set X := fun t ↦ Q' (e.symm t).1 ∩ P' (e.symm t).2
  have hB : ∀ t, MeasurableSet (B t) := fun t ↦ (hQ' _).inter (hP' _)
  have hBfin : ∀ t, Λ (B t) < ⊤ := fun t ↦ (measure_mono inter_subset_left).trans_lt (hQ'_fin _)
  have hBdisj : Pairwise (Disjoint on B) := fun t₁ t₂ hne ↦ by
    by_cases hy : (e.symm t₁).1 = (e.symm t₂).1
    · exact (hP'_disj fun hx ↦ e.symm.injective.ne hne (Prod.ext hy hx)).mono
        inter_subset_right inter_subset_right
    · exact (hQ'_disj hy).mono inter_subset_left inter_subset_left
  have hunion : (⋃ y, Q' y) = UQ ∪ UP ∧ (⋃ x, P' x) = UQ ∪ UP := by
    constructor <;> (ext x; simp only [mem_iUnion, mem_union, UQ, UP]; constructor)
    · rintro ⟨y, hy⟩; induction y using Fin.cases with
      | zero => change x ∈ UP \ UQ at hy; exact Or.inr (mem_iUnion.mp hy.1)
      | succ j => exact Or.inl ⟨j, hy⟩
    · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
      · exact ⟨j.succ, hj⟩
      · by_cases hx : x ∈ UQ
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hx; exact ⟨j.succ, hj⟩
        · exact ⟨0, mem_iUnion.mpr ⟨i, hi⟩, hx⟩
    · rintro ⟨x', hx'⟩; induction x' using Fin.cases with
      | zero => change x ∈ UQ \ UP at hx'; exact Or.inl (mem_iUnion.mp hx'.1)
      | succ i => exact Or.inr ⟨i, hx'⟩
    · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
      · by_cases hx : x ∈ UP
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact ⟨i.succ, hi⟩
        · exact ⟨0, mem_iUnion.mpr ⟨j, hj⟩, hx⟩
      · exact ⟨i.succ, hi⟩
  have hcovQ : ∀ j : Fin Q.card, Q.sets j = ⋃ x : Fin (P.card + 1), B (e (j.succ, x)) :=
    fun j ↦ by
      have hsub : Q.sets j ⊆ ⋃ x, P' x :=
        hunion.2 ▸ (subset_iUnion Q' j.succ).trans hunion.1.subset
      rw [← inter_eq_left.mpr hsub, inter_iUnion]
      exact iUnion_congr fun x ↦ by simp [B, Q']
  have hcovP : ∀ i : Fin P.card, P.sets i = ⋃ y : Fin (Q.card + 1), B (e (y, i.succ)) :=
    fun i ↦ by
      have hsub : P.sets i ⊆ ⋃ y, Q' y :=
        hunion.1 ▸ (subset_iUnion P' i.succ).trans hunion.2.subset
      rw [← inter_eq_left.mpr hsub, inter_iUnion]
      exact iUnion_congr fun y ↦ by simp [B, P', inter_comm]
  refine ⟨B, hB, hBfin, hBdisj, hcovQ, hcovP, ?_, ?_, ?_⟩
  · rw [← e.sum_comp (fun t ↦ consZero Q.coeff (e.symm t).1 * (Λ (B t)).toReal),
      Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [Equiv.symm_apply_apply, consZero, Fin.cons_zero, zero_mul, Finset.sum_const_zero,
      zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcovQ j, measure_iUnion (f := fun x ↦ B (e (j.succ, x)))
      (fun x₁ x₂ hx ↦ hBdisj (e.injective.ne fun h ↦ hx (Prod.ext_iff.mp h).2)) (fun x ↦ hB _),
      tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ (hBfin _).ne), Finset.mul_sum]; rfl
  · rw [← e.sum_comp (fun t ↦ consZero P.coeff (e.symm t).2 * (Λ (B t)).toReal),
      Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_succ]
    simp only [Equiv.symm_apply_apply, consZero, Fin.cons_zero, zero_mul, Finset.sum_const_zero,
      zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcovP i, measure_iUnion (f := fun y ↦ B (e (y, i.succ)))
      (fun y₁ y₂ hy ↦ hBdisj (e.injective.ne fun h ↦ hy (Prod.ext_iff.mp h).1)) (fun y ↦ hB _),
      tsum_fintype, ENNReal.toReal_sum (fun y _ ↦ (hBfin _).ne), Finset.mul_sum]; rfl
  · rw [← e.sum_comp (fun t ↦ consZero Q.coeff (e.symm t).1 *
        consZero P.coeff (e.symm t).2 * (Λ (B t)).toReal),
      Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [Equiv.symm_apply_apply, consZero, Fin.cons_zero, zero_mul, Finset.sum_const_zero,
      zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Fin.sum_univ_succ]; simp [B, Q', P']

/-- `L²(Λ.poissonLaw)` inner product of two real Poisson Wick exponentials. -/
theorem inner_realWickFun_eq {Λ : Measure X} [SigmaFinite Λ] (Q P : RealPoissonPart X Λ) :
    ∫ μ, realWickFun Λ Q.sets Q.coeff μ * realWickFun Λ P.sets P.coeff μ ∂Λ.poissonLaw =
      Real.exp (∑ j : Fin Q.card, ∑ i : Fin P.card,
        Q.coeff j * P.coeff i * (Λ (Q.sets j ∩ P.sets i)).toReal) := by
  obtain ⟨B, hB, hBfin, hBdisj, hcovQ, hcovP, hsumQ, hsumP, hcross⟩ := refine_two_partitions Q P
  let e := finProdFinEquiv (m := Q.card + 1) (n := P.card + 1)
  let e' : Fin (P.card + 1) × Fin (Q.card + 1) ≃ Fin ((Q.card + 1) * (P.card + 1)) :=
    (Equiv.prodComm _ _).trans e
  have hprm := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hQ_ae := prod_pow_finProd_ae hprm Q.coeff hB hBfin hBdisj e hcovQ
  have hP_ae := prod_pow_finProd_ae hprm P.coeff hB hBfin hBdisj e'
    (fun i ↦ by simpa [e'] using hcovP i)
  have hae : (fun μ ↦ realWickFun Λ Q.sets Q.coeff μ * realWickFun Λ P.sets P.coeff μ)
      =ᵐ[Λ.poissonLaw] fun μ ↦
        Real.exp (- ∑ j, Q.coeff j * (Λ (Q.sets j)).toReal -
          ∑ i, P.coeff i * (Λ (P.sets i)).toReal) *
        ∏ t, ((1 + consZero Q.coeff (e.symm t).1) *
          (1 + consZero P.coeff (e.symm t).2)) ^ ⌊(μ (B t)).toNNReal⌋₊ := by
    filter_upwards [hQ_ae, hP_ae] with μ hQ hP
    dsimp only [id_eq] at hQ hP
    rw [realWickFun_apply, realWickFun_apply, mul_mul_mul_comm, ← Real.exp_add, hQ, hP,
      ← Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) (congrArg Real.exp (by ring)) (Finset.prod_congr rfl fun t _ ↦ ?_)
    have he' : (e'.symm t).1 = (e.symm t).2 := rfl; rw [he', mul_pow]
  have hprod_int := (integrable_and_integral_prod_pow_real hprm hB hBfin hBdisj
    (fun t ↦ (1 + consZero Q.coeff (e.symm t).1) * (1 + consZero P.coeff (e.symm t).2))).2
  rw [integral_congr_ae hae, integral_const_mul]
  change Real.exp (- ∑ j, Q.coeff j * (Λ (Q.sets j)).toReal -
      ∑ i, P.coeff i * (Λ (P.sets i)).toReal) *
    (∫ ω : Measure X, ∏ t, ((1 + consZero Q.coeff (e.symm t).1) *
      (1 + consZero P.coeff (e.symm t).2)) ^ ⌊(id ω (B t)).toNNReal⌋₊ ∂Λ.poissonLaw) = _
  rw [hprod_int, ← Real.exp_add]; congr 1; rw [hsumQ, hsumP, ← hcross]
  have hring : ∀ t, (Λ (B t)).toReal *
      ((1 + consZero Q.coeff (e.symm t).1) * (1 + consZero P.coeff (e.symm t).2) - 1) =
      consZero Q.coeff (e.symm t).1 * (Λ (B t)).toReal +
        consZero P.coeff (e.symm t).2 * (Λ (B t)).toReal +
        consZero Q.coeff (e.symm t).1 * consZero P.coeff (e.symm t).2 * (Λ (B t)).toReal :=
    fun t ↦ by ring
  simp_rw [hring, Finset.sum_add_distrib]; ring

private lemma inner_realWickFun_stepC {Λ : Measure X} [SigmaFinite Λ] (Q P : RealPoissonPart X Λ) :
    ((∫ μ, realWickFun Λ Q.sets Q.coeff μ * realWickFun Λ P.sets P.coeff μ ∂Λ.poissonLaw : ℝ) :
      ℂ) = ⟪SymmetricFock.expVec Q.stepC, SymmetricFock.expVec P.stepC⟫_ℂ := by
  rw [inner_realWickFun_eq, SymmetricFock.inner_expVec, Complex.ofReal_exp]; congr 1
  dsimp only [RealPoissonPart.stepC]; rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hin : ⟪indicatorConstLp 2 (Q.measurable j) (Q.measure_lt_top j).ne (1 : ℂ),
      indicatorConstLp 2 (P.measurable i) (P.measure_lt_top i).ne (1 : ℂ)⟫_ℂ =
      ((Λ (Q.sets j ∩ P.sets i)).toReal : ℂ) := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪indicatorConstLp 2 (Q.measurable j) (Q.measure_lt_top j).ne (1 : ℂ) x,
        indicatorConstLp 2 (P.measurable i) (P.measure_lt_top i).ne (1 : ℂ) x⟫_ℂ) =ᵐ[Λ]
        (Q.sets j ∩ P.sets i).indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := Q.measurable j)
          (hμs := (Q.measure_lt_top j).ne) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := P.measurable i)
          (hμs := (P.measure_lt_top i).ne) (c := (1 : ℂ))] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]
      by_cases hx1 : x ∈ Q.sets j <;> by_cases hx2 : x ∈ P.sets i <;> simp [hx1, hx2]
    rw [integral_congr_ae hae,
      integral_indicator_const (1 : ℂ) ((Q.measurable j).inter (P.measurable i)),
      Measure.real_def, Complex.real_smul, mul_one]
  rw [hin]; ring

/-- **Mehler coupling covariance of real Poisson Wick exponentials**: for `u ∈ Icc (0 : ℝ) 1`,
evaluating `realWickFun Λ Q.sets Q.coeff` on `mehlerBase` and `realWickFun Λ P.sets P.coeff` on
`mehlerShift Λ u` yields the dilated `L²(Λ.poissonLaw)` inner product. -/
theorem integral_realWickFun_base_shift_eq {Λ : Measure X} [SigmaFinite Λ]
    (Q P : RealPoissonPart X Λ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ ω, realWickFun Λ Q.sets Q.coeff (mehlerBase ω) *
        realWickFun Λ P.sets P.coeff (mehlerShift Λ u ω) ∂mehlerCouplingLaw Λ =
      ∫ μ, realWickFun Λ Q.sets Q.coeff μ *
        realWickFun Λ P.sets (fun i ↦ u * P.coeff i) μ ∂Λ.poissonLaw := by
  have _ := isProbabilityMeasure_mehlerMarkLaw Λ
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  obtain ⟨hind_mark, hp_acc, hp_rej, hbase_pt, hshift_ae⟩ := mehlerThinSplit Λ hu0 hu1
  obtain ⟨B, hB, hBfin, hBdisj, hcovQ, hcovP, hsumQ, hsumP, hcross⟩ := refine_two_partitions Q P
  let e := finProdFinEquiv (m := Q.card + 1) (n := P.card + 1)
  let e' : Fin (P.card + 1) × Fin (Q.card + 1) ≃ Fin ((Q.card + 1) * (P.card + 1)) :=
    (Equiv.prodComm _ _).trans e
  have hmp1 : MeasurePreserving (Prod.fst : MehlerPair X → MehlerSpace X)
      (mehlerCouplingLaw Λ) (mehlerMarkLaw Λ) := measurePreserving_fst
  have hmp2 : MeasurePreserving (Prod.snd : MehlerPair X → MehlerSpace X)
      (mehlerCouplingLaw Λ) (mehlerMarkLaw Λ) := measurePreserving_snd
  have hp_acc_m : IsPoissonRandomMeasure (mehlerMarkLaw Λ) (rawAccept u) (ENNReal.ofReal u • Λ) :=
    hp_acc.of_identDistrib (measurable_rawAccept u)
      ⟨((measurable_rawAccept u).comp measurable_fst).aemeasurable,
        (measurable_rawAccept u).aemeasurable, by
          change (mehlerCouplingLaw Λ).map (rawAccept u ∘ Prod.fst) =
            (mehlerMarkLaw Λ).map (rawAccept u)
          rw [← Measure.map_map (measurable_rawAccept u) measurable_fst, hmp1.map_eq]⟩
  have hp_rej_m : IsPoissonRandomMeasure (mehlerMarkLaw Λ) (rawReject u)
      (ENNReal.ofReal (1 - u) • Λ) :=
    hp_rej.of_identDistrib (measurable_rawReject u)
      ⟨((measurable_rawReject u).comp measurable_snd).aemeasurable,
        (measurable_rawReject u).aemeasurable, by
          change (mehlerCouplingLaw Λ).map (rawReject u ∘ Prod.snd) =
            (mehlerMarkLaw Λ).map (rawReject u)
          rw [← Measure.map_map (measurable_rawReject u) measurable_snd, hmp2.map_eq]⟩
  have hBfin_u : ∀ t, (ENNReal.ofReal u • Λ) (B t) < ⊤ := fun t ↦
    ENNReal.mul_lt_top ENNReal.coe_lt_top (hBfin t)
  have hQ_acc_ae := prod_pow_finProd_ae hp_acc_m Q.coeff hB hBfin_u hBdisj e hcovQ
  have hP_acc_ae := prod_pow_finProd_ae hp_acc_m P.coeff hB hBfin_u hBdisj e'
    (fun i ↦ by simpa [e'] using hcovP i)
  have hadd_floor : ∀ {m : ℕ} (S : Fin m → Set X) (hS : ∀ k, MeasurableSet (S k))
      (hSfin : ∀ k, Λ (S k) < ⊤),
      (∀ᵐ ω ∂mehlerCouplingLaw Λ, ∀ k, ⌊((rawAccept u ω.1 + rawReject u ω.1) (S k)).toNNReal⌋₊ =
        ⌊(rawAccept u ω.1 (S k)).toNNReal⌋₊ + ⌊(rawReject u ω.1 (S k)).toNNReal⌋₊) ∧
      (∀ᵐ ω ∂mehlerCouplingLaw Λ, ∀ k, ⌊((rawAccept u ω.1 + rawReject u ω.2) (S k)).toNNReal⌋₊ =
        ⌊(rawAccept u ω.1 (S k)).toNNReal⌋₊ + ⌊(rawReject u ω.2 (S k)).toNNReal⌋₊) := by
    intro m S hS hSfin
    have ha1 := ae_all_iff.mpr fun k ↦ hp_acc_m.ae_natCast_natFloor_eq (hS k)
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (hSfin k))
    have hr1 := ae_all_iff.mpr fun k ↦ hp_rej_m.ae_natCast_natFloor_eq (hS k)
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (hSfin k))
    refine ⟨?_, ?_⟩
    · filter_upwards [hmp1.quasiMeasurePreserving.ae ha1, hmp1.quasiMeasurePreserving.ae hr1] with
        ω h1 h2 k
      have hs : rawAccept u ω.1 (S k) + rawReject u ω.1 (S k) =
          ((⌊(rawAccept u ω.1 (S k)).toNNReal⌋₊ +
            ⌊(rawReject u ω.1 (S k)).toNNReal⌋₊ : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add, h1 k, h2 k]
      rw [add_apply, hs, ENNReal.toNNReal_natCast, Nat.floor_natCast]
    · filter_upwards [hmp1.quasiMeasurePreserving.ae ha1, hmp2.quasiMeasurePreserving.ae hr1] with
        ω h1 h2 k
      have hs : rawAccept u ω.1 (S k) + rawReject u ω.2 (S k) =
          ((⌊(rawAccept u ω.1 (S k)).toNNReal⌋₊ +
            ⌊(rawReject u ω.2 (S k)).toNNReal⌋₊ : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add, h1 k, h2 k]
      rw [add_apply, hs, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  obtain ⟨hadd_Q, _⟩ := hadd_floor Q.sets Q.measurable Q.measure_lt_top
  obtain ⟨_, hadd_P⟩ := hadd_floor P.sets P.measurable P.measure_lt_top
  let fAcc : MehlerSpace X → ℝ := fun ξ ↦ ∏ t, ((1 + consZero Q.coeff (e.symm t).1) *
    (1 + consZero P.coeff (e.symm t).2)) ^ ⌊(rawAccept u ξ (B t)).toNNReal⌋₊
  let fRejQ : MehlerSpace X → ℝ :=
    fun ξ ↦ ∏ j, (1 + Q.coeff j) ^ ⌊(rawReject u ξ (Q.sets j)).toNNReal⌋₊
  let fRejP : MehlerSpace X → ℝ :=
    fun ξ ↦ ∏ i, (1 + P.coeff i) ^ ⌊(rawReject u ξ (P.sets i)).toNNReal⌋₊
  let pref : ℝ := Real.exp (- ∑ j, Q.coeff j * (Λ (Q.sets j)).toReal -
    ∑ i, P.coeff i * (Λ (P.sets i)).toReal)
  have hae_cpl : (fun ω ↦ realWickFun Λ Q.sets Q.coeff (mehlerBase ω) *
      realWickFun Λ P.sets P.coeff (mehlerShift Λ u ω)) =ᵐ[mehlerCouplingLaw Λ]
      fun ω ↦ pref * ((fAcc ω.1 * fRejQ ω.1) * fRejP ω.2) := by
    filter_upwards [hshift_ae, hadd_Q, hadd_P, hmp1.quasiMeasurePreserving.ae hQ_acc_ae,
      hmp1.quasiMeasurePreserving.ae hP_acc_ae] with ω hsh hQ hP hQa hPa
    rw [realWickFun_apply, realWickFun_apply, ← hbase_pt ω, ← hsh]
    simp_rw [hQ, hP, pow_add, Finset.prod_mul_distrib]
    have hmerge : (∏ t, (1 + consZero Q.coeff (e.symm t).1) ^ ⌊(rawAccept u ω.1 (B t)).toNNReal⌋₊) *
        (∏ t, (1 + consZero P.coeff (e'.symm t).1) ^ ⌊(rawAccept u ω.1 (B t)).toNNReal⌋₊) =
          fAcc ω.1 := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun t _ ↦ ?_
      have he' : (e'.symm t).1 = (e.symm t).2 := rfl; rw [he', mul_pow]
    calc Real.exp (-∑ j, Q.coeff j * (Λ (Q.sets j)).toReal) *
          ((∏ j, (1 + Q.coeff j) ^ ⌊(rawAccept u ω.1 (Q.sets j)).toNNReal⌋₊) * fRejQ ω.1) *
          (Real.exp (-∑ i, P.coeff i * (Λ (P.sets i)).toReal) *
            ((∏ i, (1 + P.coeff i) ^ ⌊(rawAccept u ω.1 (P.sets i)).toNNReal⌋₊) * fRejP ω.2))
        = pref * ((∏ j, (1 + Q.coeff j) ^ ⌊(rawAccept u ω.1 (Q.sets j)).toNNReal⌋₊) *
            (∏ i, (1 + P.coeff i) ^ ⌊(rawAccept u ω.1 (P.sets i)).toNNReal⌋₊) *
            fRejQ ω.1 * fRejP ω.2) := by
              rw [mul_mul_mul_comm]; simp only [pref, ← Real.exp_add, sub_eq_add_neg]; ring
      _ = pref * ((fAcc ω.1 * fRejQ ω.1) * fRejP ω.2) := by rw [hQa, hPa, hmerge]
  rw [integral_congr_ae hae_cpl, integral_const_mul, mehlerCouplingLaw_def]
  change pref * ∫ ω : MehlerPair X, (fun ξ ↦ fAcc ξ * fRejQ ξ) ω.1 * fRejP ω.2
    ∂((mehlerMarkLaw Λ).prod (mehlerMarkLaw Λ)) = _
  rw [MeasureTheory.integral_prod_mul (fun ξ ↦ fAcc ξ * fRejQ ξ) fRejP]
  have hmA : Measurable fun ξ : Measure X ↦ ∏ t, ((1 + consZero Q.coeff (e.symm t).1) *
      (1 + consZero P.coeff (e.symm t).2)) ^ ⌊(ξ (B t)).toNNReal⌋₊ :=
    Finset.measurable_fun_prod Finset.univ fun t _ ↦ Measurable.of_discrete.comp
      (Nat.floor_mono.measurable.comp
        (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe (hB t))))
  have hmQ : Measurable fun ξ : Measure X ↦ ∏ j, (1 + Q.coeff j) ^ ⌊(ξ (Q.sets j)).toNNReal⌋₊ :=
    Finset.measurable_fun_prod Finset.univ fun j _ ↦ Measurable.of_discrete.comp
      (Nat.floor_mono.measurable.comp
        (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe (Q.measurable j))))
  have hind' : IndepFun fAcc fRejQ (mehlerMarkLaw Λ) := hind_mark.comp hmA hmQ
  have hind_mul := hind'.integral_mul_eq_mul_integral
    (hmA.comp (measurable_rawAccept u)).aestronglyMeasurable
    (hmQ.comp (measurable_rawReject u)).aestronglyMeasurable
  change pref * ((∫ ξ, (fAcc * fRejQ) ξ ∂mehlerMarkLaw Λ) * ∫ ξ, fRejP ξ ∂mehlerMarkLaw Λ) = _
  rw [hind_mul]
  have h1 := (integrable_and_integral_prod_pow_real hp_acc_m hB hBfin_u hBdisj
    (fun t ↦ (1 + consZero Q.coeff (e.symm t).1) * (1 + consZero P.coeff (e.symm t).2))).2
  have h2 := (integrable_and_integral_prod_pow_real hp_rej_m Q.measurable
    (fun j ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top (Q.measure_lt_top j)) Q.disjoint
    (fun j ↦ 1 + Q.coeff j)).2
  have h3 := (integrable_and_integral_prod_pow_real hp_rej_m P.measurable
    (fun i ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top (P.measure_lt_top i)) P.disjoint
    (fun i ↦ 1 + P.coeff i)).2
  dsimp only [fAcc, fRejQ, fRejP]
  rw [h1, h2, h3, ← mul_assoc, mul_assoc pref, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    inner_realWickFun_eq Q ⟨P.card, P.sets, P.measurable, P.measure_lt_top, P.disjoint,
      fun i ↦ u * P.coeff i⟩]
  congr 1
  have hsmul_u : ∀ S : Set X, ((ENNReal.ofReal u • Λ) S).toReal = u * (Λ S).toReal := fun S ↦ by
    change (ENNReal.ofReal u * Λ S).toReal = _; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu0]
  have hsmul_1u : ∀ S : Set X, ((ENNReal.ofReal (1 - u) • Λ) S).toReal = (1 - u) * (Λ S).toReal :=
    fun S ↦ by
      change (ENNReal.ofReal (1 - u) * Λ S).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hu1)]
  simp only [hsmul_u, hsmul_1u, add_sub_cancel_left]
  have hsum_acc : ∑ t, u * (Λ (B t)).toReal *
      ((1 + consZero Q.coeff (e.symm t).1) * (1 + consZero P.coeff (e.symm t).2) - 1) =
      u * ∑ t, consZero Q.coeff (e.symm t).1 * (Λ (B t)).toReal +
      u * ∑ t, consZero P.coeff (e.symm t).2 * (Λ (B t)).toReal +
      u * ∑ t, consZero Q.coeff (e.symm t).1 * consZero P.coeff (e.symm t).2 * (Λ (B t)).toReal :=
    by simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
       exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hsum_q : ∑ j : Fin Q.card, (1 - u) * (Λ (Q.sets j)).toReal * Q.coeff j =
      (1 - u) * ∑ j : Fin Q.card, Q.coeff j * (Λ (Q.sets j)).toReal := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_p : ∑ i : Fin P.card, (1 - u) * (Λ (P.sets i)).toReal * P.coeff i =
      (1 - u) * ∑ i : Fin P.card, P.coeff i * (Λ (P.sets i)).toReal := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_acc, hsum_q, hsum_p, ← hsumQ, ← hsumP, hcross]
  have hrhs : ∑ j : Fin Q.card, ∑ i : Fin P.card,
      Q.coeff j * (u * P.coeff i) * (Λ (Q.sets j ∩ P.sets i)).toReal =
      u * ∑ j : Fin Q.card, ∑ i : Fin P.card,
        Q.coeff j * P.coeff i * (Λ (Q.sets j ∩ P.sets i)).toReal := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrhs]; ring

/-- Almost-everywhere evaluation of the add-one difference `addOneDiff` on a real Wick
exponential `realWickFun Λ P.sets P.coeff`. -/
theorem addOneDiff_realWickFun_ae_eq {Λ : Measure X} [SigmaFinite Λ] (P : RealPoissonPart X Λ) :
    (fun q : X × Measure X ↦ addOneDiff (realWickFun Λ P.sets P.coeff) q.1 q.2)
      =ᵐ[Λ.prod Λ.poissonLaw] fun q ↦
        (∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ P.coeff i) q.1) *
          realWickFun Λ P.sets P.coeff q.2 := by
  have hprm := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hμ : ∀ᵐ μ ∂Λ.poissonLaw,
      ∀ i : Fin P.card, (⌊(μ (P.sets i)).toNNReal⌋₊ : ℝ≥0∞) = μ (P.sets i) :=
    ae_all_iff.mpr fun i ↦ hprm.ae_natCast_natFloor_eq (P.measurable i) (P.measure_lt_top i)
  have hmeas_lhs : Measurable fun q : X × Measure X ↦
      addOneDiff (realWickFun Λ P.sets P.coeff) q.1 q.2 :=
    (measurable_realWickFun Λ P.measurable P.coeff).addOneDiff
  have hmeas_ind : Measurable fun x : X ↦
      ∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ P.coeff i) x :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (P.measurable i)
  have hmeas_rhs : Measurable fun q : X × Measure X ↦
      (∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ P.coeff i) q.1) *
        realWickFun Λ P.sets P.coeff q.2 :=
    (hmeas_ind.comp measurable_fst).mul
      ((measurable_realWickFun Λ P.measurable P.coeff).comp measurable_snd)
  rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hmeas_lhs hmeas_rhs)]
  refine Eventually.of_forall fun x ↦ hμ.mono fun μ hμ_nat ↦ ?_
  rw [addOneDiff_apply, realWickFun_apply, realWickFun_apply]
  by_cases hx : ∃ i₀ : Fin P.card, x ∈ P.sets i₀
  · obtain ⟨i₀, hxi₀⟩ := hx
    have hnot : ∀ i : Fin P.card, i ≠ i₀ → x ∉ P.sets i := fun i hne hxi ↦
      disjoint_left.mp (P.disjoint hne) hxi hxi₀
    have hind : (∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ P.coeff i) x) = P.coeff i₀ := by
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ indicator_of_notMem (hnot i hne) _)
        (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem), indicator_of_mem hxi₀]
    have hpow_i₀ : ⌊((μ + Measure.dirac x) (P.sets i₀)).toNNReal⌋₊ =
        ⌊(μ (P.sets i₀)).toNNReal⌋₊ + 1 := by
      have hdir : Measure.dirac x (P.sets i₀) = 1 := by
        rw [Measure.dirac_apply' _ (P.measurable i₀), indicator_of_mem hxi₀, Pi.one_apply]
      have hadd : (μ + Measure.dirac x) (P.sets i₀) =
          ((⌊(μ (P.sets i₀)).toNNReal⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
        conv_lhs => rw [add_apply, hdir, ← hμ_nat i₀]
        norm_cast
      rw [hadd, ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have hpow_ne : ∀ i : Fin P.card, i ≠ i₀ →
        ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊ = ⌊(μ (P.sets i)).toNNReal⌋₊ := by
      intro i hne
      have hdir : Measure.dirac x (P.sets i) = 0 := by
        rw [Measure.dirac_apply' _ (P.measurable i), indicator_of_notMem (hnot i hne)]
      rw [add_apply, hdir, add_zero]
    have hprod_add : (∏ i : Fin P.card,
        (1 + P.coeff i) ^ ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊) =
        (1 + P.coeff i₀) * ∏ i : Fin P.card, (1 + P.coeff i) ^ ⌊(μ (P.sets i)).toNNReal⌋₊ := by
      rw [← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (1 + P.coeff i) ^ ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊)
          (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (1 + P.coeff i) ^ ⌊(μ (P.sets i)).toNNReal⌋₊)
          (Finset.mem_univ i₀),
        hpow_i₀, pow_succ', mul_assoc]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hpow_ne i (Finset.mem_erase.mp hi).1]
    rw [hind, hprod_add]; ring
  · push Not at hx
    have hind : (∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ P.coeff i) x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hx i) _
    have hpow : ∀ i : Fin P.card,
        ⌊((μ + Measure.dirac x) (P.sets i)).toNNReal⌋₊ = ⌊(μ (P.sets i)).toNNReal⌋₊ := fun i ↦ by
      have hdir : Measure.dirac x (P.sets i) = 0 := by
        rw [Measure.dirac_apply' _ (P.measurable i), indicator_of_notMem (hx i)]
      rw [add_apply, hdir, add_zero]
    simp_rw [hpow, hind, zero_mul, sub_self]

/-- The add-one difference `addOneDiff` of a real Wick exponential belongs to
`L²(Λ.prod Λ.poissonLaw)`. -/
theorem memLp_addOneDiff_realWickFun {Λ : Measure X} [SigmaFinite Λ] (P : RealPoissonPart X Λ) :
    MemLp (fun q : X × Measure X ↦ addOneDiff (realWickFun Λ P.sets P.coeff) q.1 q.2) 2
      (Λ.prod Λ.poissonLaw) := by
  let g : X → ℝ := fun x ↦ ∑ i : Fin P.card, (P.sets i).indicator (fun _ ↦ P.coeff i) x
  have hg_meas : Measurable g :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (P.measurable i)
  have hg_memLp : MemLp g 2 Λ :=
    memLp_finsetSum Finset.univ fun i _ ↦
      memLp_indicator_const (2 : ℝ≥0∞) (P.measurable i).nullMeasurableSet (P.coeff i)
        (Or.inr (P.measure_lt_top i).ne)
  have hprod_meas : AEStronglyMeasurable
      (fun q : X × Measure X ↦ g q.1 * realWickFun Λ P.sets P.coeff q.2)
      (Λ.prod Λ.poissonLaw) :=
    ((hg_meas.comp measurable_fst).mul
      ((measurable_realWickFun Λ P.measurable P.coeff).comp measurable_snd)).aestronglyMeasurable
  have hprod_memLp : MemLp (fun q : X × Measure X ↦ g q.1 * realWickFun Λ P.sets P.coeff q.2) 2
      (Λ.prod Λ.poissonLaw) := by
    rw [memLp_two_iff_integrable_sq hprod_meas]
    have hsq : (fun q : X × Measure X ↦ (g q.1 * realWickFun Λ P.sets P.coeff q.2) ^ 2) =
        fun q ↦ (g q.1 ^ 2) * (realWickFun Λ P.sets P.coeff q.2 ^ 2) :=
      funext fun q ↦ mul_pow _ _ 2
    rw [hsq]
    exact hg_memLp.integrable_sq.mul_prod (memLp_realWickFun P).integrable_sq
  exact hprod_memLp.ae_eq (addOneDiff_realWickFun_ae_eq P).symm

/-- Every real Wick exponential `realWickFun Λ P.sets P.coeff` belongs to the Poisson Sobolev
space `InPoissonSobolev Λ`. -/
theorem inPoissonSobolev_realWickFun {Λ : Measure X} [SigmaFinite Λ] (P : RealPoissonPart X Λ) :
    InPoissonSobolev Λ (realWickFun Λ P.sets P.coeff) :=
  inPoissonSobolev_iff.mpr
    ⟨measurable_realWickFun Λ P.measurable P.coeff, memLp_realWickFun P,
      memLp_addOneDiff_realWickFun P⟩

private lemma lp_sum_apply {α : Type*} {E : α → Type*} [∀ a, NormedAddCommGroup (E a)]
    {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → lp E p) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, lp.coeFn_add, Pi.add_apply, ih]

private lemma integral_sum_realWickFun_sq_eq_fock_norm_sq {Λ : Measure X} [SigmaFinite Λ]
    {n : ℕ} (c : Fin n → ℝ) (Q : Fin n → RealPoissonPart X Λ) :
    ∫ μ, (∑ j : Fin n, c j * realWickFun Λ (Q j).sets (Q j).coeff μ) ^ 2 ∂Λ.poissonLaw =
      ‖∑ j : Fin n, (c j : ℂ) • SymmetricFock.expVec (Q j).stepC‖ ^ 2 := by
  let Φ := ∑ j : Fin n, (c j : ℂ) • SymmetricFock.expVec (Q j).stepC
  have hint_prod : ∀ j k : Fin n, Integrable
      (fun μ ↦ c j * c k * (realWickFun Λ (Q j).sets (Q j).coeff μ *
        realWickFun Λ (Q k).sets (Q k).coeff μ)) Λ.poissonLaw := fun j k ↦
    ((memLp_realWickFun (Q j)).integrable_mul (memLp_realWickFun (Q k))).const_mul (c j * c k)
  have hsq : (fun μ ↦ (∑ j : Fin n, c j * realWickFun Λ (Q j).sets (Q j).coeff μ) ^ 2) =
      fun μ ↦ ∑ j : Fin n, ∑ k : Fin n,
        c j * c k * (realWickFun Λ (Q j).sets (Q j).coeff μ *
          realWickFun Λ (Q k).sets (Q k).coeff μ) := by
    ext μ; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_eq : ∫ μ, (∑ j : Fin n, c j * realWickFun Λ (Q j).sets (Q j).coeff μ) ^ 2
      ∂Λ.poissonLaw =
      ∑ j : Fin n, ∑ k : Fin n, c j * c k *
        ∫ μ, realWickFun Λ (Q j).sets (Q j).coeff μ *
          realWickFun Λ (Q k).sets (Q k).coeff μ ∂Λ.poissonLaw := by
    rw [hsq, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_prod j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint_prod j k]
    refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  apply Complex.ofReal_injective
  rw [hint_eq, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, inner_realWickFun_stepC]
  have hnorm_c : ((‖Φ‖ ^ 2 : ℝ) : ℂ) = ⟪Φ, Φ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hnorm_c]
  dsimp only [Φ]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_assoc]

private lemma scaled_fock_sector_eq {Λ : Measure X} {u : ℝ} {n : ℕ} (c : Fin n → ℝ)
    (P : Fin n → RealPoissonPart X Λ) (m : ℕ) :
    (∑ j : Fin n, (c j : ℂ) • SymmetricFock.expVec ((P j).scale u).stepC) m =
      ((u ^ m : ℝ) : ℂ) • (∑ j : Fin n, (c j : ℂ) • SymmetricFock.expVec (P j).stepC) m := by
  rw [lp_sum_apply, lp_sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, SymmetricFock.expVec_apply,
    SymmetricFock.expVec_apply, RealPoissonPart.scale_stepC, SymmetricFock.symPow_smul,
    ← Complex.ofReal_pow]
  simp only [smul_smul]; congr 1; ring

private lemma fock_scale_contraction_of_sector_bound {Λ : Measure X} [SigmaFinite Λ]
    {u r : ℝ} {n : ℕ} (c : Fin n → ℝ) (P : Fin n → RealPoissonPart X Λ)
    (hr : ∀ m : ℕ, ‖((u ^ m : ℝ) : ℂ) •
        (∑ j : Fin n, (c j : ℂ) • SymmetricFock.expVec (P j).stepC) m‖ ^ 2 ≤
      r * ‖(∑ j : Fin n, (c j : ℂ) • SymmetricFock.expVec (P j).stepC) m‖ ^ 2) :
    ∫ μ, (∑ j : Fin n, c j * realWickFun Λ (P j).sets (fun i ↦ u * (P j).coeff i) μ) ^ 2
        ∂Λ.poissonLaw ≤
      r * ∫ μ, (∑ j : Fin n, c j * realWickFun Λ (P j).sets (P j).coeff μ) ^ 2
        ∂Λ.poissonLaw := by
  let Ψ := ∑ j : Fin n, (c j : ℂ) • SymmetricFock.expVec (P j).stepC
  let Ψ_u := ∑ j : Fin n, (c j : ℂ) • SymmetricFock.expVec ((P j).scale u).stepC
  change ∫ μ, (∑ j : Fin n, c j * realWickFun Λ ((P j).scale u).sets ((P j).scale u).coeff μ) ^ 2
      ∂Λ.poissonLaw ≤ _
  rw [integral_sum_realWickFun_sq_eq_fock_norm_sq c (fun j ↦ (P j).scale u),
    integral_sum_realWickFun_sq_eq_fock_norm_sq c P]
  change ‖Ψ_u‖ ^ 2 ≤ r * ‖Ψ‖ ^ 2
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm_u := lp.norm_rpow_eq_tsum hp2 Ψ_u
  have hnorm := lp.norm_rpow_eq_tsum hp2 Ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_u hnorm
  rw [hnorm_u, hnorm, ← tsum_mul_left]
  have hsum_u : Summable fun m : ℕ ↦ ‖Ψ_u m‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp Ψ_u).summable hp2
  have hsum : Summable fun m : ℕ ↦ ‖Ψ m‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp Ψ).summable hp2
  refine hsum_u.tsum_le_tsum (fun m ↦ ?_) (hsum.mul_left r)
  rw [scaled_fock_sector_eq c P m]; exact hr m

/-- **Fock spectral contraction for real Poisson Wick linear combinations**: scaling every
partition coefficient vector `P j` by `u ∈ [0, 1]` contracts the `L²(Λ.poissonLaw)` norm. -/
theorem integral_sum_realWickFun_scale_sq_le {Λ : Measure X} [SigmaFinite Λ]
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {n : ℕ} (c : Fin n → ℝ)
    (P : Fin n → RealPoissonPart X Λ) :
    ∫ μ, (∑ j : Fin n, c j * realWickFun Λ (P j).sets (fun i ↦ u * (P j).coeff i) μ) ^ 2
        ∂Λ.poissonLaw ≤
      ∫ μ, (∑ j : Fin n, c j * realWickFun Λ (P j).sets (P j).coeff μ) ^ 2 ∂Λ.poissonLaw := by
  simpa only [one_mul] using fock_scale_contraction_of_sector_bound (r := 1) c P fun m ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hu0 m), mul_pow, one_mul]
    have hpow_le : (u ^ m) ^ 2 ≤ 1 := by
      have h1 : u ^ m ≤ 1 := pow_le_one₀ hu0 hu1
      nlinarith [pow_nonneg hu0 m]
    exact mul_le_of_le_one_left (sq_nonneg _) hpow_le

/-- **Centered Fock spectral gap contraction for real Poisson Wick linear combinations**:
when `∑ j, c j = 0` (the vacuum sector `m = 0` vanishes), scaling every partition coefficient
vector by `u ∈ [0, 1]` contracts the `L²(Λ.poissonLaw)` squared norm by `u ^ 2`. -/
theorem integral_sum_realWickFun_scale_sq_le_mul_of_sum_eq_zero {Λ : Measure X} [SigmaFinite Λ]
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {n : ℕ} (c : Fin n → ℝ)
    (P : Fin n → RealPoissonPart X Λ) (hc0 : ∑ j : Fin n, c j = 0) :
    ∫ μ, (∑ j : Fin n, c j * realWickFun Λ (P j).sets (fun i ↦ u * (P j).coeff i) μ) ^ 2
        ∂Λ.poissonLaw ≤
      u ^ 2 * ∫ μ, (∑ j : Fin n, c j * realWickFun Λ (P j).sets (P j).coeff μ) ^ 2
        ∂Λ.poissonLaw := by
  have hΨ0 : (∑ j : Fin n, (c j : ℂ) • SymmetricFock.expVec (P j).stepC) 0 = 0 := by
    rw [lp_sum_apply]; simp_rw [lp.coeFn_smul, Pi.smul_apply]
    have hconst : (∑ j : Fin n, (c j : ℂ) • SymmetricFock.expVec (P j).stepC 0) =
        ∑ j : Fin n, (c j : ℂ) • SymmetricFock.symPow 0 (0 : Lp ℂ 2 Λ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [SymmetricFock.expVec_apply, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, inv_one,
        Complex.ofReal_one, one_smul, SymmetricFock.symPow_zero_eq_const]
    rw [hconst, ← Finset.sum_smul, ← Complex.ofReal_sum, hc0, Complex.ofReal_zero, zero_smul]
  refine fock_scale_contraction_of_sector_bound (r := u ^ 2) c P fun m ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hu0 m), mul_pow]
  cases m with
  | zero => rw [hΨ0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  | succ k =>
    have hpow_le : (u ^ (k + 1)) ^ 2 ≤ u ^ 2 := by
      have h1 : u ^ (k + 1) ≤ u := by
        calc u ^ (k + 1) = u * u ^ k := pow_succ' u k
          _ ≤ u * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) hu0
          _ = u := mul_one u
      exact sq_le_sq' (by linarith [pow_nonneg hu0 (k + 1)]) h1
    exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)

end RealPoissonChaos

end PaperLib.ProbabilityTheory
