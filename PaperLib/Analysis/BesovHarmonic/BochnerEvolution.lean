module

public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.ExtendFrom
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Integral.Bochner.Oscillation

/-!
# Conjugate-Exponent Bochner--Gelfand Evolution Spaces

Develops the conjugate-exponent Banach--Gelfand evolution space
`MeasureTheory.BochnerEvolutionSpace` (`W^{1, p, q}_ι(a, b)`) with Euclidean graph norm, Banach
completeness, isometric compatibility with `TauCeti.EvolutionSpace` at `p = q = 2`, and
general-`(p, q)` Lions--Magenes pivot trace and quadratic/polarized energy identities under
standard Lean axioms.

## Main declarations

* `MeasureTheory.BochnerEvolutionJet`, `MeasureTheory.bochnerEvolutionSubmodule`,
  `MeasureTheory.mem_bochnerEvolutionSubmodule_iff`, `MeasureTheory.BochnerEvolutionSpace`:
  conjugate-exponent Banach--Gelfand evolution space `W^{1, p, q}_ι(a, b)` with Euclidean graph
  norm, projections `valueL` and `timeDerivL`, completeness
  `MeasureTheory.BochnerEvolutionSpace.instCompleteSpace`, and isometric compatibility
  `MeasureTheory.BochnerEvolutionSpace.equivEvolutionSpace` at `p = q = 2`.
* `HasWeakLineDerivOn.norm_sq_of_gelfandDual_holder`,
  `HasWeakLineDerivOn.inner_of_gelfandDual_holder`,
  `HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_holder`,
  `HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual_holder`,
  `HasWeakLineDerivOn.inner_sub_inner_eq_integral_of_gelfandDual_holder`:
  weak product rules, continuous pivot trace existence, and energy identities on `(a, b)` for
  Hölder conjugate `1 < p, q < ∞`.
* `MeasureTheory.BochnerEvolutionSpace.toContinuousMap`,
  `MeasureTheory.BochnerEvolutionSpace.value_ae_eq_toContinuousMap`,
  `MeasureTheory.BochnerEvolutionSpace.toContinuousMap_eq_iff`,
  `MeasureTheory.BochnerEvolutionSpace.toContinuousMap_injective`,
  `MeasureTheory.BochnerEvolutionSpace.integrableOn_timeDeriv_apply_value`,
  `MeasureTheory.BochnerEvolutionSpace.norm_sq_sub_norm_sq_eq_integral`,
  `MeasureTheory.BochnerEvolutionSpace.norm_sq_sub_norm_sq_eq_setIntegral_Ioo`,
  `MeasureTheory.BochnerEvolutionSpace.inner_sub_inner_eq_integral`:
  general-`(p, q)` Lions--Magenes `C([a, b]; H)` trace operator and quadratic/polarized energy
  identities.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace MeasureTheory

/-! ### Part 1: Conjugate-Exponent Banach--Gelfand Evolution Space `W^{1, p, q}_ι(a, b)` -/

universe u v

/-- Ambient Euclidean product `L^p(a, b; V) ×_2 L^q(a, b; V*)` underlying
`BochnerEvolutionSpace`. -/
abbrev BochnerEvolutionJet (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p q : ℝ≥0∞) (a b : ℝ) :=
  WithLp 2 (Lp V p (volume.restrict (Ioo a b)) × Lp (StrongDual ℝ V) q (volume.restrict (Ioo a b)))

section BochnerEvolutionSpace

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def bochnerSmulPairing {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {μ : Measure ℝ} (r : ℝ≥0∞) [Fact (1 ≤ r)]
    [Fact (1 ≤ ENNReal.conjExponent r)] :
    Lp ℝ (ENNReal.conjExponent r) μ →L[ℝ] Lp F r μ →L[ℝ] F := by
  have : (ENNReal.conjExponent r).HolderConjugate r := ENNReal.HolderConjugate.symm
  exact (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).lpPairing
    μ (ENNReal.conjExponent r) r

private def bochnerEvolutionTestFunctional (ι : V →L[ℝ] H) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a b : ℝ) (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
    BochnerEvolutionJet V p q a b →L[ℝ] StrongDual ℝ V := by
  let μ := volume.restrict (Ioo a b)
  have : Fact (1 ≤ ENNReal.conjExponent p) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have : Fact (1 ≤ ENNReal.conjExponent q) := ⟨ENNReal.HolderConjugate.one_le _ q⟩
  let dφ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
  exact ((bochnerSmulPairing (F := StrongDual ℝ V) (μ := μ) p)
      (testFunctionLp (mu := volume) (ENNReal.conjExponent p) dφ)).comp
        (((ι.gelfandDual.comp ι).compLpL p μ).comp (WithLp.fstL 2 ℝ _ _)) +
    ((bochnerSmulPairing (F := StrongDual ℝ V) (μ := μ) q)
      (testFunctionLp (mu := volume) (ENNReal.conjExponent q) φ)).comp (WithLp.sndL 2 ℝ _ _)

private theorem bochnerEvolutionTestFunctional_apply (ι : V →L[ℝ] H) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a b : ℝ) (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ))
    (J : BochnerEvolutionJet V p q a b) :
    bochnerEvolutionTestFunctional ι p q a b φ J =
      (∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • ι.gelfandDual (ι (WithLp.fst J t))) +
        ∫ t, (φ : ℝ → ℝ) t • WithLp.snd J t := by
  let μ := volume.restrict (Ioo a b)
  have : Fact (1 ≤ ENNReal.conjExponent p) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have : (ENNReal.conjExponent p).HolderConjugate p := ENNReal.HolderConjugate.symm
  have : Fact (1 ≤ ENNReal.conjExponent q) := ⟨ENNReal.HolderConjugate.one_le _ q⟩
  have : (ENNReal.conjExponent q).HolderConjugate q := ENNReal.HolderConjugate.symm
  let dφ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
  have hdφ (t : ℝ) : (dφ : ℝ → ℝ) t = lineDeriv ℝ (φ : ℝ → ℝ) t 1 :=
    TestFunction.lineDerivCLM_apply_of_le le_top
  simp only [bochnerEvolutionTestFunctional, bochnerSmulPairing, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.lsmul_apply]
  have h1 : (∫ t, testFunctionLp (mu := volume) (ENNReal.conjExponent p) dφ t •
        ((ι.gelfandDual.comp ι).compLpL p μ (WithLp.fstL 2 ℝ _ _ J)) t ∂μ) =
      ∫ t in Ioo a b, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • ι.gelfandDual (ι (WithLp.fst J t)) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [testFunctionLp_apply_ae (mu := volume) (ENNReal.conjExponent p) dφ,
      (ι.gelfandDual.comp ι).coeFn_compLpL (WithLp.fst J)] with t ht1 ht2
    rw [ht1, hdφ t, WithLp.fstL_apply, ht2, ContinuousLinearMap.comp_apply]
  have h2 : (∫ t, testFunctionLp (mu := volume) (ENNReal.conjExponent q) φ t •
        (WithLp.sndL 2 ℝ _ _ J) t ∂μ) =
      ∫ t in Ioo a b, (φ : ℝ → ℝ) t • WithLp.snd J t := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [testFunctionLp_apply_ae (mu := volume) (ENNReal.conjExponent q) φ] with t ht
    rw [ht, WithLp.sndL_apply]
  rw [h1, h2]
  exact congrArg₂ (· + ·)
    (setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume)
      (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (w := fun t ↦ ι.gelfandDual (ι (WithLp.fst J t))) φ 1)
    (setIntegral_smul_eq_integral_smul (μ := volume)
      (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (w := fun t ↦ WithLp.snd J t) φ)

/-- Closed graph submodule of `L^p(a, b; V) ×_2 L^q(a, b; V*)` cut out by the weak time-derivative
identity `∫ φ' • j_ι(ι(u)) = -∫ φ • u'` for all `φ ∈ 𝓓((a, b), ℝ)`. -/
def bochnerEvolutionSubmodule (ι : V →L[ℝ] H) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a b : ℝ) : ClosedSubmodule ℝ (BochnerEvolutionJet V p q a b) :=
  ⨅ φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
    (⊥ : ClosedSubmodule ℝ (StrongDual ℝ V)).comap (bochnerEvolutionTestFunctional ι p q a b φ)

/-- Characterization of membership in `bochnerEvolutionSubmodule` via `HasWeakLineDerivOn`. -/
@[simp, grind =]
theorem mem_bochnerEvolutionSubmodule_iff {ι : V →L[ℝ] H} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {a b : ℝ} {J : BochnerEvolutionJet V p q a b} :
    J ∈ bochnerEvolutionSubmodule ι p q a b ↔
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ ι.gelfandDual (ι (WithLp.fst J t)))
        (WithLp.snd J : Lp (StrongDual ℝ V) q (volume.restrict (Ioo a b))) 1 := by
  have hloc1 : LocallyIntegrableOn (fun t ↦ ι.gelfandDual (ι (WithLp.fst J t))) (Ioo a b) volume :=
    (Lp.locallyIntegrableOn ((ι.gelfandDual.comp ι).compLp (WithLp.fst J)) Fact.out).congr
      ((ι.gelfandDual.comp ι).coeFn_compLp (WithLp.fst J))
  have hloc2 : LocallyIntegrableOn
      (WithLp.snd J : Lp (StrongDual ℝ V) q (volume.restrict (Ioo a b))) (Ioo a b) volume :=
    Lp.locallyIntegrableOn (WithLp.snd J) Fact.out
  simp only [bochnerEvolutionSubmodule, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot, bochnerEvolutionTestFunctional_apply,
    hasWeakLineDerivOn_iff_testFunction]
  exact ⟨fun h ↦ ⟨inferInstance, hloc1, hloc2, fun φ ↦ add_eq_zero_iff_eq_neg.mp (h φ)⟩,
    fun ⟨_, _, _, h⟩ φ ↦ add_eq_zero_iff_eq_neg.mpr (h φ)⟩

/-- Conjugate-exponent Banach--Gelfand evolution space `W^{1, p, q}_ι(a, b)` consisting of pairs
`(u, u') ∈ L^p(a, b; V) × L^q(a, b; V*)` such that `u'` is the weak time derivative of
`t ↦ ι.gelfandDual (ι (u t))` on `(a, b)`, equipped with the Euclidean graph norm
`√(‖u‖_{L^p}^2 + ‖u'‖_{L^q}^2)`. -/
abbrev BochnerEvolutionSpace (ι : V →L[ℝ] H) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a b : ℝ) :=
  (bochnerEvolutionSubmodule ι p q a b).toSubmodule

namespace BochnerEvolutionSpace

variable {ι : V →L[ℝ] H} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {a b : ℝ}

/-- Continuous linear projection to the `L^p(a, b; V)` value component. -/
def valueL : BochnerEvolutionSpace ι p q a b →L[ℝ] Lp V p (volume.restrict (Ioo a b)) :=
  (WithLp.fstL 2 ℝ _ _).comp (bochnerEvolutionSubmodule ι p q a b).toSubmodule.subtypeL

/-- Unfolding identity for `BochnerEvolutionSpace.valueL`. -/
theorem valueL_def : valueL (ι := ι) (p := p) (q := q) (a := a) (b := b) =
    (WithLp.fstL 2 ℝ _ _).comp (bochnerEvolutionSubmodule ι p q a b).toSubmodule.subtypeL := by rfl

/-- Continuous linear projection to the `L^q(a, b; V*)` weak time derivative component. -/
def timeDerivL :
    BochnerEvolutionSpace ι p q a b →L[ℝ] Lp (StrongDual ℝ V) q (volume.restrict (Ioo a b)) :=
  (WithLp.sndL 2 ℝ _ _).comp (bochnerEvolutionSubmodule ι p q a b).toSubmodule.subtypeL

/-- Unfolding identity for `BochnerEvolutionSpace.timeDerivL`. -/
theorem timeDerivL_def : timeDerivL (ι := ι) (p := p) (q := q) (a := a) (b := b) =
    (WithLp.sndL 2 ℝ _ _).comp (bochnerEvolutionSubmodule ι p q a b).toSubmodule.subtypeL := by rfl

/-- The `L^p(a, b; V)` value field of an element of `BochnerEvolutionSpace`. -/
def value (u : BochnerEvolutionSpace ι p q a b) : Lp V p (volume.restrict (Ioo a b)) := valueL u

/-- Unfolding identity for `BochnerEvolutionSpace.value`. -/
theorem value_def (u : BochnerEvolutionSpace ι p q a b) : value u = valueL u := by rfl

/-- The `L^q(a, b; V*)` weak time derivative of an element of `BochnerEvolutionSpace`. -/
def timeDeriv (u : BochnerEvolutionSpace ι p q a b) :
    Lp (StrongDual ℝ V) q (volume.restrict (Ioo a b)) := timeDerivL u

/-- Unfolding identity for `BochnerEvolutionSpace.timeDeriv`. -/
theorem timeDeriv_def (u : BochnerEvolutionSpace ι p q a b) : timeDeriv u = timeDerivL u := by rfl

@[simp, grind =] theorem valueL_apply (u : BochnerEvolutionSpace ι p q a b) :
    valueL u = value u := by rfl

@[simp, grind =] theorem timeDerivL_apply (u : BochnerEvolutionSpace ι p q a b) :
    timeDerivL u = timeDeriv u := by rfl

private theorem value_coe (u : BochnerEvolutionSpace ι p q a b) : value u = WithLp.fst u.1 := rfl

private theorem timeDeriv_coe (u : BochnerEvolutionSpace ι p q a b) :
    timeDeriv u = WithLp.snd u.1 := rfl

@[simp, grind =] theorem value_add (u v : BochnerEvolutionSpace ι p q a b) :
    value (u + v) = value u + value v := valueL.map_add u v

@[simp, grind =] theorem value_smul (c : ℝ) (u : BochnerEvolutionSpace ι p q a b) :
    value (c • u) = c • value u := valueL.map_smul c u

@[simp, grind =] theorem value_zero : value (0 : BochnerEvolutionSpace ι p q a b) = 0 :=
  valueL.map_zero

@[simp, grind =] theorem value_neg (u : BochnerEvolutionSpace ι p q a b) :
    value (-u) = -value u := valueL.map_neg u

@[simp, grind =] theorem value_sub (u v : BochnerEvolutionSpace ι p q a b) :
    value (u - v) = value u - value v := valueL.map_sub u v

@[simp, grind =] theorem timeDeriv_add (u v : BochnerEvolutionSpace ι p q a b) :
    timeDeriv (u + v) = timeDeriv u + timeDeriv v := timeDerivL.map_add u v

@[simp, grind =] theorem timeDeriv_smul (c : ℝ) (u : BochnerEvolutionSpace ι p q a b) :
    timeDeriv (c • u) = c • timeDeriv u := timeDerivL.map_smul c u

@[simp, grind =] theorem timeDeriv_zero : timeDeriv (0 : BochnerEvolutionSpace ι p q a b) = 0 :=
  timeDerivL.map_zero

@[simp, grind =] theorem timeDeriv_neg (u : BochnerEvolutionSpace ι p q a b) :
    timeDeriv (-u) = -timeDeriv u := timeDerivL.map_neg u

@[simp, grind =] theorem timeDeriv_sub (u v : BochnerEvolutionSpace ι p q a b) :
    timeDeriv (u - v) = timeDeriv u - timeDeriv v := timeDerivL.map_sub u v

/-- The recorded `timeDeriv u` is the weak time derivative of `t ↦ ι.gelfandDual (ι (value u t))`
on `(a, b)`. -/
theorem hasWeakLineDerivOn (u : BochnerEvolutionSpace ι p q a b) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (value u t))) (timeDeriv u) 1 :=
  (mem_bochnerEvolutionSubmodule_iff (J := u.1)).mp u.2

/-- Extensionality for `BochnerEvolutionSpace`: the `L^p` value uniquely determines `timeDeriv`. -/
@[ext]
theorem ext {u v : BochnerEvolutionSpace ι p q a b} (h : value u = value v) : u = v := by
  have hv : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (value u t))) (timeDeriv v) 1 := h ▸ hasWeakLineDerivOn v
  have hd : timeDeriv u = timeDeriv v := Lp.ext ((hasWeakLineDerivOn u).ae_eq hv)
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h hd))

/-- Construct an element of `BochnerEvolutionSpace` from a value and its weak time derivative. -/
def mk (u : Lp V p (volume.restrict (Ioo a b)))
    (d : Lp (StrongDual ℝ V) q (volume.restrict (Ioo a b)))
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) d 1) : BochnerEvolutionSpace ι p q a b :=
  ⟨WithLp.toLp 2 (u, d), (mem_bochnerEvolutionSubmodule_iff (J := WithLp.toLp 2 (u, d))).mpr h⟩

@[simp, grind =] theorem value_mk (u : Lp V p (volume.restrict (Ioo a b)))
    (d : Lp (StrongDual ℝ V) q (volume.restrict (Ioo a b))) (h) :
    value (mk (ι := ι) u d h) = u := by rfl

@[simp, grind =] theorem timeDeriv_mk (u : Lp V p (volume.restrict (Ioo a b)))
    (d : Lp (StrongDual ℝ V) q (volume.restrict (Ioo a b))) (h) :
    timeDeriv (mk (ι := ι) u d h) = d := by rfl

@[simp, grind =] theorem mk_value_timeDeriv (u : BochnerEvolutionSpace ι p q a b) :
    mk (value u) (timeDeriv u) (hasWeakLineDerivOn u) = u := ext (value_mk _ _ _)

/-- Squared Euclidean graph norm identity `‖u‖^2 = ‖value u‖^2 + ‖timeDeriv u‖^2`. -/
theorem norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq (u : BochnerEvolutionSpace ι p q a b) :
    ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖timeDeriv u‖ ^ 2 := by
  rw [← Submodule.norm_coe, value_coe, timeDeriv_coe]; exact WithLp.prod_norm_sq_eq_of_L2 u.1

/-- Explicit Euclidean graph norm formula `‖u‖ = √(‖value u‖^2 + ‖timeDeriv u‖^2)`. -/
theorem norm_eq_sqrt (u : BochnerEvolutionSpace ι p q a b) :
    ‖u‖ = Real.sqrt (‖value u‖ ^ 2 + ‖timeDeriv u‖ ^ 2) := by
  rw [← norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq, Real.sqrt_sq (norm_nonneg u)]

/-- The graph norm dominates the `L^p(a, b; V)` value norm. -/
theorem norm_value_le (u : BochnerEvolutionSpace ι p q a b) : ‖value u‖ ≤ ‖u‖ :=
  WithLp.norm_fst_le _ u.1

/-- The graph norm dominates the `L^q(a, b; V*)` time-derivative norm. -/
theorem norm_timeDeriv_le (u : BochnerEvolutionSpace ι p q a b) : ‖timeDeriv u‖ ≤ ‖u‖ :=
  WithLp.norm_snd_le _ u.1

/-- Convergence in `BochnerEvolutionSpace` is equivalent to simultaneous component convergence. -/
theorem tendsto_iff_value_timeDeriv {I : Type*} {l : Filter I}
    {v : I → BochnerEvolutionSpace ι p q a b} {u : BochnerEvolutionSpace ι p q a b} :
    Tendsto v l (𝓝 u) ↔ Tendsto (fun i ↦ value (v i)) l (𝓝 (value u)) ∧
      Tendsto (fun i ↦ timeDeriv (v i)) l (𝓝 (timeDeriv u)) := by
  simp only [value_coe, timeDeriv_coe]
  refine (tendsto_subtype_rng (f := v) (x := u)).trans ?_
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toHomeomorph.isEmbedding.tendsto_nhds_iff]
  exact Prod.tendsto_iff _ _

/-- Completeness of `BochnerEvolutionSpace ι p q a b` when `V` is a Banach space. -/
instance instCompleteSpace [CompleteSpace V] : CompleteSpace (BochnerEvolutionSpace ι p q a b) :=
  (bochnerEvolutionSubmodule ι p q a b).isClosed.completeSpace_coe

/-- Linear isometric equivalence between `BochnerEvolutionSpace ι 2 2 a b` and `EvolutionSpace`. -/
def equivEvolutionSpace (ι : V →L[ℝ] H) (a b : ℝ) :
    BochnerEvolutionSpace ι 2 2 a b ≃ₗᵢ[ℝ] EvolutionSpace ι a b :=
  let e : BochnerEvolutionSpace ι 2 2 a b ≃ₗ[ℝ] EvolutionSpace ι a b :=
    { toFun := fun u ↦ EvolutionSpace.mk (value u) (timeDeriv u) (hasWeakLineDerivOn u)
      invFun := fun v ↦ mk (EvolutionSpace.value v) (EvolutionSpace.timeDeriv v)
        (EvolutionSpace.hasWeakLineDerivOn v)
      left_inv := fun u ↦ ext (by rw [value_mk, EvolutionSpace.value_mk])
      right_inv := fun v ↦ EvolutionSpace.ext (by rw [EvolutionSpace.value_mk, value_mk])
      map_add' := fun u v ↦ EvolutionSpace.ext (by
        rw [EvolutionSpace.value_add, EvolutionSpace.value_mk, EvolutionSpace.value_mk,
          EvolutionSpace.value_mk, value_add])
      map_smul' := fun c u ↦ EvolutionSpace.ext (by
        simp only [RingHom.id_apply, EvolutionSpace.value_smul, EvolutionSpace.value_mk,
          value_smul]) }
  { e with
    norm_map' := fun u ↦ by
      change ‖EvolutionSpace.mk (value u) (timeDeriv u) (hasWeakLineDerivOn u)‖ = ‖u‖
      have hsq : ‖EvolutionSpace.mk (value u) (timeDeriv u) (hasWeakLineDerivOn u)‖ ^ 2 =
          ‖u‖ ^ 2 := by
        rw [EvolutionSpace.norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq,
          EvolutionSpace.value_mk, EvolutionSpace.timeDeriv_mk,
          norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq]
      nlinarith [norm_nonneg (EvolutionSpace.mk (value u) (timeDeriv u) (hasWeakLineDerivOn u)),
        norm_nonneg u] }

@[simp, grind =] theorem value_equivEvolutionSpace (u : BochnerEvolutionSpace ι 2 2 a b) :
    EvolutionSpace.value (equivEvolutionSpace ι a b u) = value u := EvolutionSpace.value_mk _ _ _

@[simp, grind =] theorem timeDeriv_equivEvolutionSpace (u : BochnerEvolutionSpace ι 2 2 a b) :
    EvolutionSpace.timeDeriv (equivEvolutionSpace ι a b u) = timeDeriv u :=
  EvolutionSpace.timeDeriv_mk _ _ _

@[simp, grind =] theorem value_equivEvolutionSpace_symm (v : EvolutionSpace ι a b) :
    value ((equivEvolutionSpace ι a b).symm v) = EvolutionSpace.value v :=
  value_mk _ _ (EvolutionSpace.hasWeakLineDerivOn v)

@[simp, grind =] theorem timeDeriv_equivEvolutionSpace_symm (v : EvolutionSpace ι a b) :
    timeDeriv ((equivEvolutionSpace ι a b).symm v) = EvolutionSpace.timeDeriv v :=
  timeDeriv_mk _ _ (EvolutionSpace.hasWeakLineDerivOn v)

end BochnerEvolutionSpace

end BochnerEvolutionSpace

/-! ### Part 2: General-`(p, q)` Lions--Magenes Trace and Pivot Energy Identities -/

section OscillationHolder

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H}
  {a b : ℝ} {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}

private theorem norm_sub_sq_le_holder {p q : ℝ} (hpq : p.HolderConjugate q)
    {t₀ c₁ α β s s' : ℝ} {c₂ : StrongDual ℝ V}
    (hp : IntegrableOn (fun r ↦ u' r (u r)) (Ioo a b)) (hu'i : IntegrableOn u' (Ioo a b))
    (hu_p : IntegrableOn (fun r ↦ ‖u r‖ ^ p) (Ioo a b))
    (hu'_q : IntegrableOn (fun r ↦ ‖u' r‖ ^ q) (Ioo a b))
    (hJ : Ioo α β ⊆ Ioo a b) (ht₀ : t₀ ∈ Ioo a b) (hs : s ∈ Ioo α β) (hs' : s' ∈ Ioo α β)
    (hs₁ : ‖ι (u s)‖ ^ 2 = c₁ + ∫ r in t₀..s, 2 * u' r (u r))
    (hs₂ : ι.gelfandDual (ι (u s)) = c₂ + ∫ r in t₀..s, u' r)
    (hs'₁ : ‖ι (u s')‖ ^ 2 = c₁ + ∫ r in t₀..s', 2 * u' r (u r))
    (hs'₂ : ι.gelfandDual (ι (u s')) = c₂ + ∫ r in t₀..s', u' r) :
    ‖ι (u s) - ι (u s')‖ ^ 2 ≤
      (∫ r in Ioo α β, (‖u' r‖ ^ q / q + (4 : ℝ) ^ p / p * ‖u r‖ ^ p)) +
        (4 : ℝ) ^ p / p * (β - α) * ‖u s'‖ ^ p := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hsub {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : uIcc x y ⊆ Ioo a b :=
    ordConnected_Ioo.uIcc_subset hx hy
  have hp2 : IntegrableOn (fun r ↦ 2 * u' r (u r)) (Ioo a b) := hp.const_mul 2
  have hc : IntegrableOn (fun r ↦ 2 * u' r (u s')) (Ioo a b) :=
    ((ContinuousLinearMap.apply ℝ ℝ (u s')).integrable_comp hu'i).const_mul 2
  have key : ‖ι (u s) - ι (u s')‖ ^ 2 = ∫ r in s'..s, (2 * u' r (u r) - 2 * u' r (u s')) := by
    have e₁ : ‖ι (u s)‖ ^ 2 - ‖ι (u s')‖ ^ 2 = ∫ r in s'..s, 2 * u' r (u r) := by
      rw [hs₁, hs'₁, add_sub_add_left_eq_sub, integral_interval_sub_left
        ((hp2.mono_set (hsub ht₀ (hJ hs))).intervalIntegrable)
        ((hp2.mono_set (hsub ht₀ (hJ hs'))).intervalIntegrable)]
    have e₂ : ⟪ι (u s), ι (u s')⟫_ℝ - ‖ι (u s')‖ ^ 2 = ∫ r in s'..s, u' r (u s') := by
      rw [← real_inner_self_eq_norm_sq, ← ι.gelfandDual_apply, ← ι.gelfandDual_apply, hs₂, hs'₂,
        ← sub_apply, add_sub_add_left_eq_sub, integral_interval_sub_left
          ((hu'i.mono_set (hsub ht₀ (hJ hs))).intervalIntegrable)
          ((hu'i.mono_set (hsub ht₀ (hJ hs'))).intervalIntegrable),
        ContinuousLinearMap.intervalIntegral_apply (φ := u')
          ((hu'i.mono_set (hsub (hJ hs') (hJ hs))).intervalIntegrable)]
    rw [norm_sub_sq_real, intervalIntegral.integral_sub
      ((hp2.mono_set (hsub (hJ hs') (hJ hs))).intervalIntegrable)
      ((hc.mono_set (hsub (hJ hs') (hJ hs))).intervalIntegrable), ← e₁,
      intervalIntegral.integral_const_mul, ← e₂]; ring
  have hpt (r : ℝ) : ‖2 * u' r (u r) - 2 * u' r (u s')‖ ≤
      ‖u' r‖ ^ q / q + (4 : ℝ) ^ p / p * ‖u r‖ ^ p + (4 : ℝ) ^ p / p * ‖u s'‖ ^ p := by
    rw [← mul_sub, ← map_sub, norm_mul, Real.norm_two]
    have h₁ : 2 * ‖u' r (u r - u s')‖ ≤ ‖u' r‖ * (2 * ‖u r - u s'‖) := by
      linarith [(u' r).le_opNorm (u r - u s')]
    have hyoung := Real.young_inequality_of_nonneg (norm_nonneg (u' r))
      (mul_nonneg zero_le_two (norm_nonneg (u r - u s'))) hpq.symm
    have hsum_pow : (2 * ‖u r - u s'‖) ^ p ≤ (4 : ℝ) ^ p * (‖u r‖ ^ p + ‖u s'‖ ^ p) := by
      have hle4 : 2 * ‖u r - u s'‖ ≤ 4 * max ‖u r‖ ‖u s'‖ := by
        linarith [norm_sub_le (u r) (u s'), le_max_left ‖u r‖ ‖u s'‖, le_max_right ‖u r‖ ‖u s'‖]
      refine (Real.rpow_le_rpow (by positivity) hle4 hp_pos.le).trans <|
        (Real.mul_rpow (by positivity) (le_trans (norm_nonneg _) (le_max_left _ _))).trans_le ?_
      gcongr; rcases max_cases ‖u r‖ ‖u s'‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
      · exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    have hdiv := (div_le_div_of_nonneg_right hsum_pow hp_pos.le).trans_eq
      (show ((4 : ℝ) ^ p * (‖u r‖ ^ p + ‖u s'‖ ^ p)) / p =
        (4 : ℝ) ^ p / p * ‖u r‖ ^ p + (4 : ℝ) ^ p / p * ‖u s'‖ ^ p by ring)
    linarith
  have hαβ : α ≤ β := (hs.1.trans hs.2).le
  have hg : IntegrableOn (fun r ↦ ‖u' r‖ ^ q / q + (4 : ℝ) ^ p / p * ‖u r‖ ^ p) (Ioo a b) :=
    Integrable.add (hu'_q.div_const q) (hu_p.const_mul ((4 : ℝ) ^ p / p))
  have hG : IntegrableOn (fun r ↦ ‖u' r‖ ^ q / q + (4 : ℝ) ^ p / p * ‖u r‖ ^ p +
      (4 : ℝ) ^ p / p * ‖u s'‖ ^ p) (Ioo α β) :=
    (hg.mono_set hJ).add (integrableOn_const measure_Ioo_lt_top.ne)
  have hΙ : Ι s' s ⊆ Ioo α β := uIoc_subset_uIcc.trans (ordConnected_Ioo.uIcc_subset hs' hs)
  calc ‖ι (u s) - ι (u s')‖ ^ 2
      ≤ ‖∫ r in s'..s, (2 * u' r (u r) - 2 * u' r (u s'))‖ := key.le.trans (le_abs_self _)
    _ ≤ ∫ r in Ι s' s, ‖2 * u' r (u r) - 2 * u' r (u s')‖ := norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ r in Ι s' s, (‖u' r‖ ^ q / q + (4 : ℝ) ^ p / p * ‖u r‖ ^ p +
          (4 : ℝ) ^ p / p * ‖u s'‖ ^ p) :=
        setIntegral_mono_on (((hp2.sub hc).mono_set (hΙ.trans hJ)).norm) (hG.mono_set hΙ)
          measurableSet_uIoc fun r _ ↦ hpt r
    _ ≤ ∫ r in Ioo α β, (‖u' r‖ ^ q / q + (4 : ℝ) ^ p / p * ‖u r‖ ^ p +
          (4 : ℝ) ^ p / p * ‖u s'‖ ^ p) :=
        setIntegral_mono_set hG (Eventually.of_forall fun r ↦ by
          have := Real.rpow_nonneg (norm_nonneg (u' r)) q
          have := Real.rpow_nonneg (norm_nonneg (u r)) p
          have := Real.rpow_nonneg (norm_nonneg (u s')) p
          positivity) (Eventually.of_forall hΙ)
    _ = (∫ r in Ioo α β, (‖u' r‖ ^ q / q + (4 : ℝ) ^ p / p * ‖u r‖ ^ p)) +
          (4 : ℝ) ^ p / p * (β - α) * ‖u s'‖ ^ p := by
        rw [integral_add (hg.mono_set hJ) (integrableOn_const measure_Ioo_lt_top.ne),
          setIntegral_const, Real.volume_real_Ioo_of_le hαβ, smul_eq_mul]; ring

private theorem exists_mem_inter_norm_sub_sq_le_holder {p q : ℝ} (hpq : p.HolderConjugate q)
    {t₀ c₁ : ℝ} {c₂ : StrongDual ℝ V} {N : Set ℝ}
    (hp : IntegrableOn (fun r ↦ u' r (u r)) (Ioo a b)) (hu'i : IntegrableOn u' (Ioo a b))
    (hu_p : IntegrableOn (fun r ↦ ‖u r‖ ^ p) (Ioo a b))
    (hu'_q : IntegrableOn (fun r ↦ ‖u' r‖ ^ q) (Ioo a b))
    (ht₀ : t₀ ∈ Ioo a b) (hN : volume N = 0)
    (hS : ∀ t ∈ Ioo a b \ N, ‖ι (u t)‖ ^ 2 = c₁ + ∫ r in t₀..t, 2 * u' r (u r) ∧
      ι.gelfandDual (ι (u t)) = c₂ + ∫ r in t₀..t, u' r)
    {α β : ℝ} (haα : a ≤ α) (hαβ : α < β) (hβb : β ≤ b) :
    ∃ s' ∈ (Ioo a b \ N) ∩ Ioo α β, ∀ s ∈ (Ioo a b \ N) ∩ Ioo α β,
      ‖ι (u s) - ι (u s')‖ ^ 2 ≤
        ∫ r in Ioo α β, (‖u' r‖ ^ q / q + 2 * ((4 : ℝ) ^ p / p) * ‖u r‖ ^ p) := by
  have hp_pos : 0 < p := hpq.pos
  have hJ : Ioo α β ⊆ Ioo a b := Ioo_subset_Ioo haα hβb
  have hK : (Ioo a b \ N) ∩ Ioo α β = Ioo α β \ N := by
    ext t; exact ⟨fun ⟨⟨_, htN⟩, ht⟩ ↦ ⟨ht, htN⟩, fun ⟨ht, htN⟩ ↦ ⟨⟨hJ ht, htN⟩, ht⟩⟩
  have hμK : volume ((Ioo a b \ N) ∩ Ioo α β) = ENNReal.ofReal (β - α) := by
    rw [hK, measure_sdiff_null hN, Real.volume_Ioo]
  obtain ⟨s', hs'K, hs'le⟩ := exists_le_setAverage (μ := volume) (f := fun r ↦ ‖u r‖ ^ p)
    (by rw [hμK]; simpa using hαβ) (by rw [hμK]; exact ENNReal.ofReal_ne_top)
    (hu_p.mono_set (inter_subset_right.trans hJ))
  have hav : (β - α) * ‖u s'‖ ^ p ≤ ∫ r in Ioo α β, ‖u r‖ ^ p := by
    rw [setAverage_eq, measureReal_def, hμK, ENNReal.toReal_ofReal (sub_nonneg.2 hαβ.le),
      smul_eq_mul, setIntegral_congr_set (hK ▸ sdiff_null_ae_eq_self hN)] at hs'le
    have hpos := sub_pos.2 hαβ
    exact (mul_le_mul_of_nonneg_left hs'le hpos.le).trans_eq (by field_simp)
  refine ⟨s', hs'K, fun s hsK ↦ ?_⟩
  obtain ⟨hs₁, hs₂⟩ := hS s hsK.1; obtain ⟨hs'₁, hs'₂⟩ := hS s' hs'K.1
  have hest := norm_sub_sq_le_holder (ι := ι) hpq hp hu'i hu_p hu'_q hJ ht₀ hsK.2 hs'K.2
    hs₁ hs₂ hs'₁ hs'₂
  have h₁ : IntegrableOn (fun r ↦ ‖u' r‖ ^ q / q + (4 : ℝ) ^ p / p * ‖u r‖ ^ p) (Ioo α β) :=
    IntegrableOn.mono_set ((hu'_q.div_const q).add (hu_p.const_mul ((4 : ℝ) ^ p / p))) hJ
  have h₂ : IntegrableOn (fun r ↦ ((4 : ℝ) ^ p / p) * ‖u r‖ ^ p) (Ioo α β) :=
    IntegrableOn.mono_set (hu_p.const_mul ((4 : ℝ) ^ p / p)) hJ
  have hsplit : ∫ r in Ioo α β, (‖u' r‖ ^ q / q + 2 * ((4 : ℝ) ^ p / p) * ‖u r‖ ^ p) =
      (∫ r in Ioo α β, (‖u' r‖ ^ q / q + (4 : ℝ) ^ p / p * ‖u r‖ ^ p)) +
        ((4 : ℝ) ^ p / p) * ∫ r in Ioo α β, ‖u r‖ ^ p := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add h₁ h₂]
    congr 1 with r; ring
  have hmul : (4 : ℝ) ^ p / p * ((β - α) * ‖u s'‖ ^ p) ≤
      (4 : ℝ) ^ p / p * ∫ r in Ioo α β, ‖u r‖ ^ p :=
    mul_le_mul_of_nonneg_left hav (by positivity)
  linarith

end OscillationHolder

section WeakProductRuleIntervalHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem hasLineDerivAt_bilin_self_convolution_interval {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {v : E} {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : B.flip = B) {U : E → V} {U' : E → StrongDual ℝ V}
    (hind : HasWeakLineDerivOn μ Ω (fun y ↦ B (U y)) U' v)
    (hU : LocallyIntegrable U μ) {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) {x : E} (hx : ∀ y ∈ tsupport ρ, x - y ∈ Ω) :
    HasLineDerivAt ℝ
      (fun y ↦ B ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y)
        ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) y))
      (2 * (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') x
        ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)) x v := by
  set g := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U with hg_def
  have hgd : HasFDerivAt g (fderiv ℝ g x) x :=
    ((hρc.contDiff_convolution_left _ (hρ.of_le (by simp)) hU :
      ContDiff ℝ 1 g).differentiable one_ne_zero x).hasFDerivAt
  have hBg : (fun y ↦ B (g y)) =
      (fun y ↦ B (U y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μ] ρ := by
    ext1 y
    rw [convolution_flip, hg_def,
      B.convolution_lsmul_comp_comm (hρc.convolutionExists_left _ hρ.continuous hU y)]
  have h₁ : HasLineDerivAt ℝ (fun y ↦ B (g y))
      ((U' ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μ] ρ) x) x v := by
    rw [hBg]
    exact hind.hasLineDerivAt_convolution_right
      (fun y ↦ B.integrableAtFilter_comp (hU y)) ρ hρ hρc x hx
  have hkx : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') x = B (fderiv ℝ g x v) := by
    rw [← convolution_flip]
    exact h₁.unique ((B.hasFDerivAt.comp x hgd).hasLineDerivAt v)
  convert (B.hasFDerivAt_of_bilinear hgd hgd).hasLineDerivAt v using 1
  have hsymm : B (g x) (fderiv ℝ g x v) = B (fderiv ℝ g x v) (g x) := by
    rw [← ContinuousLinearMap.flip_apply B, hB]
  simp [hkx, hsymm, two_mul]

private theorem hasWeakLineDerivOn_bilin_self_convolution_interval {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : B.flip = B) {Ω W : Opens ℝ} {U : ℝ → V} {U' : ℝ → StrongDual ℝ V}
    (hind : HasWeakLineDerivOn volume Ω (fun y ↦ B (U y)) U' 1)
    (hUloc : LocallyIntegrable U volume) (hU'loc : LocallyIntegrable U' volume)
    {ρ : ContDiffBump (0 : ℝ)}
    (hsupp : ∀ x ∈ (W : Set ℝ), ∀ y ∈ tsupport (ρ.normed volume), x - y ∈ Ω) :
    HasWeakLineDerivOn volume W
      (fun y ↦ B ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) y)
        ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) y))
      (fun y ↦ 2 * (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U') y
        ((ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) y)) 1 := by
  have hgc : Continuous (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) :=
    ρ.hasCompactSupport_normed.continuous_convolution_left _ ρ.continuous_normed hUloc
  have hkc : Continuous (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U') :=
    ρ.hasCompactSupport_normed.continuous_convolution_left _ ρ.continuous_normed hU'loc
  refine hasWeakLineDerivOn_of_hasLineDerivAt ?_ ?_ fun x hx ↦
    hasLineDerivAt_bilin_self_convolution_interval hB hind hUloc ρ.contDiff_normed
      ρ.hasCompactSupport_normed (hsupp x hx)
  · exact (B.continuous₂.comp (hgc.prodMk hgc)).locallyIntegrable.locallyIntegrableOn _
  · exact (continuous_const.mul ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).continuous₂.comp
      (hkc.prodMk hgc))).locallyIntegrable.locallyIntegrableOn _

end WeakProductRuleIntervalHelpers

end MeasureTheory

namespace HasWeakLineDerivOn

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak derivative of `t ↦ ‖ι (u t)‖^2` on `(a, b)` for Hölder conjugate exponents `1 < p, q < ∞`:
`∂_t ‖ι (u t)‖^2 = 2 u'(t)(u t)` on `(a, b)`, without `DenseRange ι` or injectivity of `ι`. -/
theorem norm_sq_of_gelfandDual_holder
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    {ι : V →L[ℝ] H} {a b : ℝ} {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u p (volume.restrict (Ioo a b)))
    (hu' : MemLp u' q (volume.restrict (Ioo a b))) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ‖ι (u t)‖ ^ 2) (fun t ↦ 2 * u' t (u t)) 1 := by
  have : Fact (1 ≤ p) := ⟨hpq.one_le⟩
  have : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  let B : V →L[ℝ] V →L[ℝ] ℝ := ι.gelfandDual.comp ι
  have hB : B.flip = B := ι.flip_gelfandDual_comp
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hu'1 : IntegrableOn u' (Ioo a b) volume := hu'.integrable hpq.symm.one_le
  obtain ⟨z, hz_cont, hz_ae⟩ := h.exists_continuousOn_ae_eq hu'1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  have hBu_mem : MemLp (fun t ↦ B (u t)) q (volume.restrict (Ioo a b)) := by
    refine (MemLp.of_bound ((hz_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) M ?_).ae_eq hz_ae.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t (Ioo_subset_Icc_self ht)
  have hlim : IntegrableOn (fun t ↦ B (u t) (u t)) (Ioo a b) volume :=
    hBu_mem.integrable_apply hu
  have hlim' : IntegrableOn (fun t ↦ 2 * u' t (u t)) (Ioo a b) volume :=
    (hu'.integrable_apply hu).const_mul 2
  set U : ℝ → V := (Ioo a b).indicator u
  set U' : ℝ → StrongDual ℝ V := (Ioo a b).indicator u'
  have hΩm : NullMeasurableSet (Ioo a b) volume := measurableSet_Ioo.nullMeasurableSet
  have hU : MemLp U p volume := (memLp_indicator_iff_restrict (f := u) hΩm).2 hu
  have hU' : MemLp U' q volume := (memLp_indicator_iff_restrict (f := u') hΩm).2 hu'
  have hBU_eq : (fun t ↦ B (U t)) = (Ioo a b).indicator fun t ↦ B (u t) := by
    ext1 t; by_cases ht : t ∈ Ioo a b <;> simp [U, ht]
  have hBU : MemLp ((Ioo a b).indicator fun t ↦ B (u t)) q volume :=
    (memLp_indicator_iff_restrict (f := fun t ↦ B (u t)) hΩm).2 hBu_mem
  have hUloc : LocallyIntegrable U volume := hU.locallyIntegrable hpq.one_le
  have hU'loc : LocallyIntegrable U' volume := hU'.locallyIntegrable hpq.symm.one_le
  have hind : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ B (U t)) U' 1 :=
    hBU_eq ▸ h.indicator
  suffices hB_weak : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ B (u t) (u t)) (fun t ↦ 2 * u' t (u t)) 1 by
    simpa [B] using hB_weak
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWΩ
  have hWΩ' : (W : Set ℝ) ⊆ Ioo a b := subset_closure.trans hWΩ
  have hWμ : volume (W : Set ℝ) < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) hWc.measure_lt_top
  obtain ⟨φ, hφ, hsupp⟩ := ContDiffBump.exists_seq_sub_tsupport_subset (μ := volume) hWc hWΩ
  set g : ℕ → ℝ → V := fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U
  set k : ℕ → ℝ → StrongDual ℝ V :=
    fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U'
  have hweak (n : ℕ) : HasWeakLineDerivOn volume W (fun y ↦ B (g n y) (g n y))
      (fun y ↦ 2 * k n y (g n y)) 1 :=
    hasWeakLineDerivOn_bilin_self_convolution_interval hB hind hUloc hU'loc (hsupp n)
  have hgLp (n : ℕ) : normedBumpLp hp (φ n) volume (hU.toLp U) =ᵐ[volume] g n :=
    normedBumpLp_ae_eq_convolution hp (φ n) hU
  have hBg_eq (n : ℕ) : (fun y ↦ B (g n y)) =
      (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Ioo a b).indicator fun y ↦ B (u y)) := by
    rw [← hBU_eq]; ext1 y
    exact (B.convolution_lsmul_comp_comm
      (((φ n).hasCompactSupport_normed (μ := volume)).convolutionExists_left _
        ((φ n).continuous_normed (μ := volume)) hUloc y)).symm
  have hBgLp (n : ℕ) :
      normedBumpLp hq (φ n) volume (hBU.toLp ((Ioo a b).indicator fun y ↦ B (u y))) =ᵐ[volume]
        fun y ↦ B (g n y) := by
    rw [hBg_eq n]; exact normedBumpLp_ae_eq_convolution hq (φ n) hBU
  have hkLp (n : ℕ) : normedBumpLp hq (φ n) volume (hU'.toLp U') =ᵐ[volume] k n :=
    normedBumpLp_ae_eq_convolution hq (φ n) hU'
  have hgt := tendsto_normedBumpLp (mu := volume) hp hφ (hU.toLp U)
  have hBgt := tendsto_normedBumpLp (mu := volume) hq hφ
    (hBU.toLp ((Ioo a b).indicator fun y ↦ B (u y)))
  have hkt := tendsto_normedBumpLp (mu := volume) hq hφ (hU'.toLp U')
  have hext := hU.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have hBext := hBU.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have hext' := hU'.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop)
    (hlim.mono_set hWΩ').locallyIntegrableOn (hlim'.mono_set hWΩ').locallyIntegrableOn hweak ?_ ?_
  · refine (tendsto_setLIntegral_enorm_bilin_sub (p := q) (q := p) (r := 1)
      (ContinuousLinearMap.id ℝ (StrongDual ℝ V)) hWμ hBgt hgt hBgLp hBext hgLp hext).congr
      fun n ↦ ?_
    simp
  · refine (tendsto_setLIntegral_enorm_bilin_sub (p := q) (q := p) (r := 1)
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (StrongDual ℝ V)) hWμ hkt hgt hkLp hext' hgLp hext).congr
      fun n ↦ ?_
    simp

/-- Polarized weak product rule for the Gelfand pivot pairing on `(a, b)` at Hölder conjugate
exponents `1 < p, q < ∞`. -/
theorem inner_of_gelfandDual_holder
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    {ι : V →L[ℝ] H} {a b : ℝ} {u z : ℝ → V} {u' z' : ℝ → StrongDual ℝ V}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hz : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (z t))) z' 1)
    (hu : MemLp u p (volume.restrict (Ioo a b)))
    (hu' : MemLp u' q (volume.restrict (Ioo a b)))
    (hzL : MemLp z p (volume.restrict (Ioo a b)))
    (hz' : MemLp z' q (volume.restrict (Ioo a b))) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ⟪ι (u t), ι (z t)⟫_ℝ) (fun t ↦ u' t (z t) + z' t (u t)) 1 := by
  have hsum : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι ((u + z) t))) (u' + z') 1 :=
    (h.add hz).congr_ae (.of_forall fun t ↦ by simp [map_add])
  have hsum_prod := norm_sq_of_gelfandDual_holder hp hq hsum (hu.add hzL)
    (MemLp.add (ε := StrongDual ℝ V) hu' hz')
  have hu_prod := norm_sq_of_gelfandDual_holder hp hq h hu hu'
  have hz_prod := norm_sq_of_gelfandDual_holder hp hq hz hzL hz'
  have hpolar := ((hsum_prod.sub hu_prod).sub hz_prod).const_smul (1 / 2 : ℝ)
  refine (hpolar.congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv (.of_forall fun t ↦ ?_)
  · simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, map_add, norm_add_sq_real]
    ring
  · simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, add_apply, map_add]
    ring

/-- General-`(p, q)` Lions--Magenes trace existence on `(a, b)`: for Hölder conjugate exponents
`1 < p, q < ∞`, if `u ∈ L^p(a, b; V)` and `t ↦ ι.gelfandDual (ι (u t))` has weak time derivative
`u' ∈ L^q(a, b; V*)`, then `t ↦ ι (u t)` agrees a.e. on `(a, b)` with a curve continuous on
`[a, b]`. Neither `DenseRange ι` nor injectivity of `ι` is required. -/
theorem exists_continuousOn_ae_eq_of_gelfandDual_holder [CompleteSpace H]
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    {ι : V →L[ℝ] H} {a b : ℝ} {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u p (volume.restrict (Ioo a b)))
    (hu' : MemLp u' q (volume.restrict (Ioo a b))) :
    ∃ w : ℝ → H, ContinuousOn w (Icc a b) ∧ (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨0, continuousOn_const, by simp [Ioo_eq_empty (not_lt.2 hba), EventuallyEq]⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hpq_real : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp_int : IntegrableOn (fun r ↦ u' r (u r)) (Ioo a b) := hu'.integrable_apply hu
  have hu'i : IntegrableOn u' (Ioo a b) := hu'.integrable hpq.symm.one_le
  have hu_p : IntegrableOn (fun r ↦ ‖u r‖ ^ p.toReal) (Ioo a b) :=
    hu.integrable_norm_rpow (ENNReal.HolderConjugate.ne_zero p q) hp
  have hu'_q : IntegrableOn (fun r ↦ ‖u' r‖ ^ q.toReal) (Ioo a b) :=
    hu'.integrable_norm_rpow (ENNReal.HolderConjugate.ne_zero q p) hq
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨c₁, hc₁⟩ :=
    (norm_sq_of_gelfandDual_holder hp hq h hu hu').exists_ae_eq_add_intervalIntegral ht₀
  obtain ⟨c₂, hc₂⟩ := h.exists_ae_eq_add_intervalIntegral ht₀
  set P : ℝ → Prop := fun t ↦ ‖ι (u t)‖ ^ 2 = c₁ + ∫ r in (a + b) / 2..t, 2 * u' r (u r) ∧
    ι.gelfandDual (ι (u t)) = c₂ + ∫ r in (a + b) / 2..t, u' r
  set N := toMeasurable volume {t | ¬(t ∈ Ioo a b → P t)} with hN_def
  have hN : volume N = 0 := by
    rw [hN_def, measure_toMeasurable, ← ae_iff]
    exact (ae_restrict_iff' measurableSet_Ioo).1 (hc₁.and hc₂)
  set S₀ := Ioo a b \ N
  have hS₀ (t : ℝ) (ht : t ∈ S₀) : P t := by
    by_contra hc
    exact ht.2 (subset_toMeasurable _ _ fun h' ↦ hc (h' ht.1))
  have hG_int : IntegrableOn
      (fun r ↦ ‖u' r‖ ^ q.toReal / q.toReal +
        2 * ((4 : ℝ) ^ p.toReal / p.toReal) * ‖u r‖ ^ p.toReal)
      (Ioo a b) :=
    Integrable.add (hu'_q.div_const q.toReal)
      (hu_p.const_mul (2 * ((4 : ℝ) ^ p.toReal / p.toReal)))
  obtain ⟨hdense, hL4⟩ := dense_and_dist_lt_of_oscillation (f := fun t ↦ ι (u t)) hab sdiff_subset
    hG_int fun α β haα hαβ hβb ↦ by
      simp only [dist_eq_norm]
      exact exists_mem_inter_norm_sub_sq_le_holder hpq_real hp_int hu'i hu_p hu'_q ht₀ hN hS₀
        haα hαβ hβb
  have hlim (x : ℝ) (hx : x ∈ Icc a b) : ∃ y, Tendsto (fun t ↦ ι (u t)) (𝓝[S₀] x) (𝓝 y) := by
    have : (𝓝[S₀] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense hx)
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε ↦ ?_⟩)
    obtain ⟨δ, hδ, hosc'⟩ := hL4 x hx ε hε
    refine ⟨(fun t ↦ ι (u t)) '' (S₀ ∩ ball x δ),
      image_mem_map (inter_mem_nhdsWithin _ (ball_mem_nhds x hδ)), ?_⟩
    rintro _ ⟨s, ⟨hs, hsd⟩, rfl⟩ _ ⟨r, ⟨hr, hrd⟩, rfl⟩
    exact hosc' s hs r hr hsd hrd
  refine ⟨extendFrom S₀ (fun t ↦ ι (u t)), continuousOn_extendFrom hdense hlim, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with t htN htI
  have ht : t ∈ S₀ := ⟨htI, htN⟩
  refine (extendFrom_eq (subset_closure ht) (Metric.tendsto_nhdsWithin_nhds.2 fun ε hε ↦ ?_)).symm
  obtain ⟨δ, hδ, h'⟩ := hL4 t (Ioo_subset_Icc_self htI) ε hε
  exact ⟨δ, hδ, fun r hr hrd ↦ h' r hr t ht hrd (by simpa using hδ)⟩

/-- General-`(p, q)` quadratic pivot energy identity for any continuous representative on
`[a, b]`. -/
theorem norm_sq_sub_norm_sq_eq_of_gelfandDual_holder
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    {ι : V →L[ℝ] H} {a b : ℝ} {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u p (volume.restrict (Ioo a b)))
    (hu' : MemLp u' q (volume.restrict (Ioo a b)))
    {w : ℝ → H} (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = 2 * ∫ r in s..t, u' r (u r) := by
  have hp_int : IntegrableOn (fun r ↦ u' r (u r)) (Ioo a b) := hu'.integrable_apply hu
  rw [← intervalIntegral.integral_const_mul]
  exact ((norm_sq_of_gelfandDual_holder hp hq h hu hu').integral_eq_sub (hp_int.const_mul 2)
    (hw.norm.pow 2) (hae.fun_comp fun y ↦ ‖y‖ ^ 2) hs ht).symm

/-- General-`(p, q)` polarized integration-by-parts identity for continuous pivot representatives
on `[a, b]`. -/
theorem inner_sub_inner_eq_integral_of_gelfandDual_holder
    {p q : ℝ≥0∞} [hpq : p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    {ι : V →L[ℝ] H} {a b : ℝ} {u z : ℝ → V} {u' z' : ℝ → StrongDual ℝ V}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hz : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (z t))) z' 1)
    (hu : MemLp u p (volume.restrict (Ioo a b)))
    (hu' : MemLp u' q (volume.restrict (Ioo a b)))
    (hzL : MemLp z p (volume.restrict (Ioo a b)))
    (hz' : MemLp z' q (volume.restrict (Ioo a b)))
    {w₁ w₂ : ℝ → H} (hw₁ : ContinuousOn w₁ (Icc a b)) (hw₂ : ContinuousOn w₂ (Icc a b))
    (hae₁ : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hae₂ : (fun t ↦ ι (z t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ⟪w₁ t, w₂ t⟫_ℝ - ⟪w₁ s, w₂ s⟫_ℝ = ∫ r in s..t, (u' r (z r) + z' r (u r)) := by
  have hprod := inner_of_gelfandDual_holder hp hq h hz hu hu' hzL hz'
  have hp_int : IntegrableOn (fun r ↦ u' r (z r) + z' r (u r)) (Ioo a b) :=
    (hu'.integrable_apply hzL).add (hz'.integrable_apply hu)
  exact (hprod.integral_eq_sub hp_int (hw₁.inner hw₂) (by
    filter_upwards [hae₁, hae₂] with r hr₁ hr₂
    simp only [hr₁, hr₂]) hs ht).symm

end HasWeakLineDerivOn

namespace MeasureTheory.BochnerEvolutionSpace

section BasicTrace

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {a b : ℝ}

private theorem eq_of_value_ae_eq (hab : a < b) {u : BochnerEvolutionSpace ι p q a b}
    {w z : C(Icc a b, H)}
    (hw : (fun t ↦ ι (value u t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ w (projIcc a b hab.le t))
    (hz : (fun t ↦ ι (value u t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ z (projIcc a b hab.le t)) : w = z := by
  have h := hw.symm.trans hz
  rw [restrict_Ioo_eq_restrict_Icc] at h
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne h
    (w.continuous.comp continuous_projIcc).continuousOn
    (z.continuous.comp continuous_projIcc).continuousOn
  ext t
  simpa only [projIcc_of_mem hab.le t.property] using heq t.property

/-- Integrability of the dual pairing `r ↦ timeDeriv u r (value u r)` on `(a, b)` for Hölder
conjugate exponents `(p, q)`. -/
theorem integrableOn_timeDeriv_apply_value [p.HolderConjugate q]
    (u : BochnerEvolutionSpace ι p q a b) :
    IntegrableOn (fun r ↦ timeDeriv u r (value u r)) (Ioo a b) :=
  (Lp.memLp (timeDeriv u)).integrable_apply (Lp.memLp (value u))

end BasicTrace

section CompleteTrace

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : V →L[ℝ] H} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {a b : ℝ}

private theorem exists_continuousMap_holder [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hab : a < b) (u : BochnerEvolutionSpace ι p q a b) :
    ∃ w : C(Icc a b, H), (fun t ↦ ι (value u t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ w (projIcc a b hab.le t) := by
  obtain ⟨w, hw, hae⟩ :=
    HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_holder hp hq (hasWeakLineDerivOn u)
      (Lp.memLp (value u)) (Lp.memLp (timeDeriv u))
  let wMap : C(Icc a b, H) := ⟨fun t ↦ w t, hw.domRestrict⟩
  refine ⟨wMap, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
  exact ht

private def representativeₗ [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hab : a < b) :
    BochnerEvolutionSpace ι p q a b →ₗ[ℝ] C(Icc a b, H) where
  toFun u := (exists_continuousMap_holder hp hq hab u).choose
  map_add' u v := by
    apply eq_of_value_ae_eq hab (exists_continuousMap_holder hp hq hab (u + v)).choose_spec
    filter_upwards [(exists_continuousMap_holder hp hq hab u).choose_spec,
      (exists_continuousMap_holder hp hq hab v).choose_spec,
      Lp.coeFn_add (value u) (value v)] with t hu hv hadd
    calc
      ι (value (u + v) t) = ι (value u t) + ι (value v t) := by
        rw [value_add, hadd, Pi.add_apply, map_add]
      _ = _ := by rw [ContinuousMap.add_apply]; exact congrArg₂ (· + ·) hu hv
  map_smul' c u := by
    apply eq_of_value_ae_eq hab (exists_continuousMap_holder hp hq hab (c • u)).choose_spec
    filter_upwards [(exists_continuousMap_holder hp hq hab u).choose_spec,
      Lp.coeFn_smul c (value u)] with t hu hsmul
    simp only [RingHom.id_apply]
    calc
      ι (value (c • u) t) = c • ι (value u t) := by
        rw [value_smul, hsmul, Pi.smul_apply, map_smul]
      _ = _ := by rw [ContinuousMap.smul_apply]; exact congrArg (c • ·) hu

private theorem representativeₗ_ae [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hab : a < b)
    (u : BochnerEvolutionSpace ι p q a b) :
    (fun t ↦ ι (value u t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ representativeₗ hp hq hab u (projIcc a b hab.le t) :=
  (exists_continuousMap_holder hp hq hab u).choose_spec

private theorem representativeₗ_closedGraph [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hab : a < b) (u : ℕ → BochnerEvolutionSpace ι p q a b)
    (v : BochnerEvolutionSpace ι p q a b) (w : C(Icc a b, H))
    (hu : Tendsto u atTop (𝓝 v))
    (hw : Tendsto (representativeₗ hp hq hab ∘ u) atTop (𝓝 w)) :
    w = representativeₗ hp hq hab v := by
  have hval : Tendsto (fun n ↦ value (u n)) atTop (𝓝 (value v)) :=
    ((valueL (ι := ι) (p := p) (q := q) (a := a) (b := b)).continuous.tendsto v).comp hu
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  have hrep := ae_all_iff.mpr fun n ↦ representativeₗ_ae hp hq hab (u (ns n))
  apply eq_of_value_ae_eq hab (u := v) ?_ (representativeₗ_ae hp hq hab v)
  filter_upwards [hns, hrep] with t ht hrt
  have heval : Tendsto (fun n ↦ representativeₗ hp hq hab (u (ns n)) (projIcc a b hab.le t))
      atTop (𝓝 (w (projIcc a b hab.le t))) :=
    ((ContinuousMap.evalCLM ℝ (projIcc a b hab.le t)).continuous.tendsto w).comp
      (hw.comp hmono.tendsto_atTop)
  exact tendsto_nhds_unique ((ι.continuous.tendsto _).comp ht |>.congr hrt) heval

/-- Continuous linear Lions--Magenes pivot trace operator
`W^{1, p, q}_ι(a, b) →L[ℝ] C([a, b]; H)` for Hölder conjugate exponents `1 < p, q < ∞`. -/
def toContinuousMap [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hab : a < b) :
    BochnerEvolutionSpace ι p q a b →L[ℝ] C(Icc a b, H) :=
  .ofSeqClosedGraph (g := representativeₗ hp hq hab) (representativeₗ_closedGraph hp hq hab)

private theorem toContinuousMap_apply_eq [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hab : a < b) (u : BochnerEvolutionSpace ι p q a b) :
    toContinuousMap hp hq hab u = representativeₗ hp hq hab u := by
  simp only [toContinuousMap, ContinuousLinearMap.coeFn_ofSeqClosedGraph]

/-- Almost-everywhere agreement of `toContinuousMap hp hq hab u` on `(a, b)` with
`t ↦ ι (value u t)`. -/
theorem value_ae_eq_toContinuousMap [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hab : a < b)
    (u : BochnerEvolutionSpace ι p q a b) :
    (fun t ↦ ι (value u t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ toContinuousMap hp hq hab u (projIcc a b hab.le t) := by
  rw [toContinuousMap_apply_eq]
  exact representativeₗ_ae hp hq hab u

/-- Uniqueness characterization of the continuous trace `toContinuousMap hp hq hab u` by a.e.
agreement on `(a, b)` with `t ↦ ι (value u t)`. -/
theorem toContinuousMap_eq_iff [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hab : a < b)
    (u : BochnerEvolutionSpace ι p q a b) (w : C(Icc a b, H)) :
    toContinuousMap hp hq hab u = w ↔
      (fun t ↦ ι (value u t)) =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ w (projIcc a b hab.le t) := by
  refine ⟨fun h ↦ h ▸ value_ae_eq_toContinuousMap hp hq hab u, fun h ↦ ?_⟩
  exact eq_of_value_ae_eq hab (value_ae_eq_toContinuousMap hp hq hab u) h

/-- Injectivity of `toContinuousMap` when `ι : V →L[ℝ] H` is injective. -/
theorem toContinuousMap_injective [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hab : a < b)
    (hι : Function.Injective ι) :
    Function.Injective (toContinuousMap (ι := ι) hp hq hab) := by
  intro u v h
  apply ext
  apply Lp.ext
  have hae := (value_ae_eq_toContinuousMap hp hq hab u).trans
    (h ▸ value_ae_eq_toContinuousMap hp hq hab v).symm
  exact hae.mono fun _ ht ↦ hι ht

/-- Quadratic pivot energy identity on `[a, b]` (oriented interval integral form) for
`u ∈ BochnerEvolutionSpace ι p q a b` at Hölder conjugate `1 < p, q < ∞`. -/
theorem norm_sq_sub_norm_sq_eq_integral [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hab : a < b) (u : BochnerEvolutionSpace ι p q a b) (s t : Icc a b) :
    ‖toContinuousMap hp hq hab u t‖ ^ 2 - ‖toContinuousMap hp hq hab u s‖ ^ 2 =
      2 * ∫ r in (s : ℝ)..(t : ℝ), timeDeriv u r (value u r) := by
  simpa only [Function.comp_apply, projIcc_of_mem hab.le t.property,
    projIcc_of_mem hab.le s.property] using
    HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual_holder hp hq (hasWeakLineDerivOn u)
      (Lp.memLp (value u)) (Lp.memLp (timeDeriv u))
      ((toContinuousMap hp hq hab u).continuous.comp continuous_projIcc).continuousOn
      (value_ae_eq_toContinuousMap hp hq hab u) s.property t.property

/-- Quadratic pivot energy identity on `[a, b]` (set integral over `Ioo s t` for `s ≤ t`). -/
theorem norm_sq_sub_norm_sq_eq_setIntegral_Ioo [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hab : a < b) (u : BochnerEvolutionSpace ι p q a b) {s t : Icc a b}
    (hst : (s : ℝ) ≤ (t : ℝ)) :
    ‖toContinuousMap hp hq hab u t‖ ^ 2 - ‖toContinuousMap hp hq hab u s‖ ^ 2 =
      2 * ∫ r in Ioo (s : ℝ) (t : ℝ), timeDeriv u r (value u r) := by
  rw [norm_sq_sub_norm_sq_eq_integral hp hq hab u s t,
    intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]

/-- Polarized integration-by-parts identity on `[a, b]` for
`u₁, u₂ ∈ BochnerEvolutionSpace ι p q a b` at Hölder conjugate `1 < p, q < ∞`. -/
theorem inner_sub_inner_eq_integral [p.HolderConjugate q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hab : a < b) (u₁ u₂ : BochnerEvolutionSpace ι p q a b) (s t : Icc a b) :
    ⟪toContinuousMap hp hq hab u₁ t, toContinuousMap hp hq hab u₂ t⟫_ℝ -
      ⟪toContinuousMap hp hq hab u₁ s, toContinuousMap hp hq hab u₂ s⟫_ℝ =
      ∫ r in (s : ℝ)..(t : ℝ),
        (timeDeriv u₁ r (value u₂ r) + timeDeriv u₂ r (value u₁ r)) := by
  simpa only [Function.comp_apply, projIcc_of_mem hab.le t.property,
    projIcc_of_mem hab.le s.property] using
    HasWeakLineDerivOn.inner_sub_inner_eq_integral_of_gelfandDual_holder hp hq
      (hasWeakLineDerivOn u₁) (hasWeakLineDerivOn u₂) (Lp.memLp (value u₁))
      (Lp.memLp (timeDeriv u₁)) (Lp.memLp (value u₂)) (Lp.memLp (timeDeriv u₂))
      ((toContinuousMap hp hq hab u₁).continuous.comp continuous_projIcc).continuousOn
      ((toContinuousMap hp hq hab u₂).continuous.comp continuous_projIcc).continuousOn
      (value_ae_eq_toContinuousMap hp hq hab u₁)
      (value_ae_eq_toContinuousMap hp hq hab u₂) s.property t.property

end CompleteTrace

end MeasureTheory.BochnerEvolutionSpace

end
