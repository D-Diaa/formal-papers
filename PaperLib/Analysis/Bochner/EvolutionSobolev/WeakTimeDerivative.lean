module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bochner--Sobolev Weak Time Derivatives, FTC, Hölder Embedding, and Integration by Parts

For a real Banach space `X` and an open interval `(a, b) ⊂ ℝ`, this module develops the
one-dimensional Bochner--Sobolev calculus for `W^{1,p}(a, b; X)` (`1 ≤ p ≤ ∞`):

1. **Weak time derivatives (`HasWeakTimeDerivOn`)**: specialization of distributional directional
   derivatives on `(a, b)` in direction `1 : ℝ` (`TauCeti.HasWeakLineDerivOn`), characterized
   equivalently against compactly supported smooth test functions `φ ∈ C_c^∞(a, b)` with
   `∫_{(a, b)} φ'(t) • u(t) dt = -∫_{(a, b)} φ(t) • u'(t) dt`, together with almost-everywhere
   uniqueness, linearity, continuous linear post-composition, and classical consistency.
2. **Bochner--Sobolev Fundamental Theorem of Calculus**: `u' ∈ L^1((a, b); X)` (in particular,
   `u' ∈ L^p((a, b); X)` for any `1 ≤ p ≤ ∞`) satisfies `HasWeakTimeDerivOn u u' a b` if and only
   if `u` agrees almost everywhere on `(a, b)` with `t ↦ x₀ + ∫_a^t u'(s) ds` for some `x₀ ∈ X`.
3. **Exact `C^{0, 1 - 1/p}([a, b]; X)` Hölder regularity and `W^{1,p} ↪ C([a, b]; X)` embedding**:
   every `u` with `u' ∈ L^p((a, b); X)` (`1 ≤ p ≤ ∞`) admits a unique continuous representative `v`
   on `[a, b]` satisfying `‖v t - v s‖ ≤ |t - s|^{1 - 1/p} ‖u'‖_{L^p(a, b; X)}` (including the
   Lipschitz endpoint `p = ∞` where `1 - 1/∞ = 1` and the `L^1` endpoint `p = 1` where
   `1 - 1/1 = 0`), as well as the sharp supremum-norm embedding bound from `W^{1,p}(a, b; X)` into
   `C([a, b]; X)`.
4. **Bilinear and scalar boundary integration by parts**: for any continuous bilinear pairing
   `B : X →L[ℝ] Y →L[ℝ] Z` of Banach spaces and `u', v' ∈ L^1((a, b))`, the continuous
   representatives satisfy `B(u(t), v(t)) - B(u(s), v(s)) = ∫_s^t (B(u'(r), v(r)) + B(u(r), v'(r)))`
   for all `s, t ∈ [a, b]`, proved directly by Fubini's theorem on the triangular regions of
   `[s, t] × [s, t]`.

## Main declarations

- `Analysis.EvolutionSobolev.HasWeakTimeDerivOn`,
  `Analysis.EvolutionSobolev.hasWeakTimeDerivOn_def`,
  `Analysis.EvolutionSobolev.hasWeakTimeDerivOn_iff_testFunction`
- `Analysis.EvolutionSobolev.weakTimeDeriv_unique_ae`,
  `Analysis.EvolutionSobolev.hasWeakTimeDerivOn_of_integral_rep`,
  `Analysis.EvolutionSobolev.hasWeakTimeDerivOn_iff_exists_integral_rep`
- `Analysis.EvolutionSobolev.exists_holderContinuous_rep_of_memLp`,
  `Analysis.EvolutionSobolev.holderOnWith_of_hasWeakTimeDerivOn`,
  `Analysis.EvolutionSobolev.bochnerSobolev_supNorm_embedding`,
  `Analysis.EvolutionSobolev.exists_continuousMap_embedding_of_memLp`
- `Analysis.EvolutionSobolev.bochner_integration_by_parts`,
  `Analysis.EvolutionSobolev.bochner_integration_by_parts_smul`
- `Analysis.EvolutionSobolev.hasWeakTimeDerivOn_ramp`,
  `Analysis.EvolutionSobolev.hasWeakTimeDerivOn_abs_smul`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

namespace Analysis.EvolutionSobolev

section Basic

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `HasWeakTimeDerivOn u u' a b` asserts that `u' : ℝ → X` is the weak time derivative of
`u : ℝ → X` on the open interval `(a, b) ⊂ ℝ`, i.e. `X` is complete, `u` and `u'` are locally
integrable on `(a, b)`, and `∫_{(a, b)} φ'(t) • u(t) dt = -∫_{(a, b)} φ(t) • u'(t) dt` for all
compactly supported smooth test functions `φ ∈ C_c^∞(a, b)`. -/
def HasWeakTimeDerivOn (u u' : ℝ → X) (a b : ℝ) : Prop :=
  TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1

/-- Unfolding identity for `HasWeakTimeDerivOn`. -/
theorem hasWeakTimeDerivOn_def (u u' : ℝ → X) (a b : ℝ) :
    HasWeakTimeDerivOn u u' a b ↔
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1 :=
  Iff.rfl

private lemma hasLineDerivAt_one_iff_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {y : E} {t : ℝ} :
    HasLineDerivAt ℝ f y t 1 ↔ HasDerivAt f y t := by
  rw [HasLineDerivAt]
  constructor
  · intro h
    have hg : HasDerivAt (fun s : ℝ ↦ s - t) (1 : ℝ) t := (hasDerivAt_id t).sub_const t
    have h0 : HasDerivAt (fun s : ℝ ↦ f (t + s • (1 : ℝ))) y ((fun s : ℝ ↦ s - t) t) := by
      simpa using h
    have hcomp := HasDerivAt.scomp (g₁ := fun s : ℝ ↦ f (t + s • (1 : ℝ)))
      (h := fun s : ℝ ↦ s - t) t h0 hg
    simpa only [Function.comp_def, one_smul] using
      hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)
  · intro h
    have h1 : HasDerivAt (fun s : ℝ ↦ t + s • (1 : ℝ)) (1 : ℝ) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have h0 : HasDerivAt f y ((fun s : ℝ ↦ t + s • (1 : ℝ)) (0 : ℝ)) := by simpa using h
    have hcomp := HasDerivAt.scomp (g₁ := f) (h := fun s : ℝ ↦ t + s • (1 : ℝ)) (0 : ℝ) h0 h1
    simpa only [Function.comp_def, one_smul] using hcomp

private lemma lineDeriv_one_eq_deriv (φ : ℝ → ℝ) (t : ℝ) :
    lineDeriv ℝ φ t 1 = deriv φ t := by
  by_cases hd : DifferentiableAt ℝ φ t
  · exact (hasLineDerivAt_one_iff_hasDerivAt.mpr hd.hasDerivAt).lineDeriv
  · have hnd : ¬ LineDifferentiableAt ℝ φ t 1 := by
      intro h
      exact hd (hasLineDerivAt_one_iff_hasDerivAt.mp h.hasLineDerivAt).differentiableAt
    rw [lineDeriv_zero_of_not_lineDifferentiableAt hnd, deriv_zero_of_not_differentiableAt hd]

/-- Test-function characterization of `HasWeakTimeDerivOn`: on a Banach space `X`, `u'` is the
weak time derivative of `u` on `(a, b)` if and only if both are locally integrable on `(a, b)` and
`∫ t in Ioo a b, deriv φ t • u t = -∫ t in Ioo a b, φ t • u' t` for every `φ ∈ C_c^∞(a, b)`. -/
theorem hasWeakTimeDerivOn_iff_testFunction [CompleteSpace X] {u u' : ℝ → X} {a b : ℝ} :
    HasWeakTimeDerivOn u u' a b ↔
      LocallyIntegrableOn u (Ioo a b) volume ∧
      LocallyIntegrableOn u' (Ioo a b) volume ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ (∞ : ℕ∞ω) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        ∫ t in Ioo a b, deriv φ t • u t = -∫ t in Ioo a b, φ t • u' t := by
  have hconv (φ : ℝ → ℝ) (hφs : tsupport φ ⊆ Ioo a b) :
      (∫ t in Ioo a b, deriv φ t • u t = ∫ t, lineDeriv ℝ φ t 1 • u t) ∧
      (∫ t in Ioo a b, φ t • u' t = ∫ t, φ t • u' t) := by
    constructor
    · calc ∫ t in Ioo a b, deriv φ t • u t
          = ∫ t in Ioo a b, lineDeriv ℝ φ t 1 • u t :=
            setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [lineDeriv_one_eq_deriv]
        _ = ∫ t, lineDeriv ℝ φ t 1 • u t := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
            have hnt : t ∉ tsupport φ := fun hmem ↦ ht (hφs hmem)
            have hzero : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
            have hd0 : deriv φ t = 0 := by rw [hzero.deriv_eq]; simp
            rw [lineDeriv_one_eq_deriv, hd0, zero_smul]
    · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      have hnt : t ∉ tsupport φ := fun hmem ↦ ht (hφs hmem)
      rw [image_eq_zero_of_notMem_tsupport hnt, zero_smul]
  constructor
  · intro h
    have hu : LocallyIntegrableOn u (Ioo a b) volume := h.locallyIntegrableOn
    have hu' : LocallyIntegrableOn u' (Ioo a b) volume := h.locallyIntegrableOn_deriv
    have hint := (TauCeti.hasWeakLineDerivOn_iff hu hu').mp h
    refine ⟨hu, hu', fun φ hφ hφc hφs ↦ ?_⟩
    rw [(hconv φ hφs).1, (hconv φ hφs).2]
    exact hint φ hφ hφc hφs
  · rintro ⟨hu, hu', hint⟩
    refine (TauCeti.hasWeakLineDerivOn_iff hu hu').mpr fun φ hφ hφc hφs ↦ ?_
    rw [← (hconv φ hφs).1, ← (hconv φ hφs).2]
    exact hint φ hφ hφc hφs

/-- Completeness of the codomain extracted from `HasWeakTimeDerivOn`. -/
theorem HasWeakTimeDerivOn.completeSpace {u u' : ℝ → X} {a b : ℝ}
    (h : HasWeakTimeDerivOn u u' a b) : CompleteSpace X :=
  TauCeti.HasWeakLineDerivOn.completeSpace h

/-- Local integrability of `u` on `(a, b)` extracted from `HasWeakTimeDerivOn`. -/
theorem HasWeakTimeDerivOn.locallyIntegrableOn {u u' : ℝ → X} {a b : ℝ}
    (h : HasWeakTimeDerivOn u u' a b) : LocallyIntegrableOn u (Ioo a b) volume :=
  TauCeti.HasWeakLineDerivOn.locallyIntegrableOn h

/-- Local integrability of `u'` on `(a, b)` extracted from `HasWeakTimeDerivOn`. -/
theorem HasWeakTimeDerivOn.locallyIntegrableOn_deriv {u u' : ℝ → X} {a b : ℝ}
    (h : HasWeakTimeDerivOn u u' a b) : LocallyIntegrableOn u' (Ioo a b) volume :=
  TauCeti.HasWeakLineDerivOn.locallyIntegrableOn_deriv h

/-- Test-function integration-by-parts identity extracted from `HasWeakTimeDerivOn`. -/
theorem HasWeakTimeDerivOn.integral_deriv_smul_eq_neg_integral_smul {u u' : ℝ → X} {a b : ℝ}
    (h : HasWeakTimeDerivOn u u' a b) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b) :
    ∫ t in Ioo a b, deriv φ t • u t = -∫ t in Ioo a b, φ t • u' t := by
  have : CompleteSpace X := h.completeSpace
  exact ((hasWeakTimeDerivOn_iff_testFunction).mp h).2.2 φ hφ hφc hφs

/-- **Almost-everywhere uniqueness of weak time derivatives.** Any two weak time derivatives of
`u` on `(a, b)` agree almost everywhere on `(a, b)`. -/
theorem weakTimeDeriv_unique_ae {u u₁' u₂' : ℝ → X} {a b : ℝ}
    (h₁ : HasWeakTimeDerivOn u u₁' a b) (h₂ : HasWeakTimeDerivOn u u₂' a b) :
    u₁' =ᵐ[volume.restrict (Ioo a b)] u₂' :=
  TauCeti.HasWeakLineDerivOn.ae_eq h₁ h₂

/-- Weak time differentiability depends only on the almost-everywhere equivalence class of `u`. -/
theorem HasWeakTimeDerivOn.congr_ae {u₁ u₂ u' : ℝ → X} {a b : ℝ}
    (h : HasWeakTimeDerivOn u₁ u' a b) (heq : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    HasWeakTimeDerivOn u₂ u' a b :=
  TauCeti.HasWeakLineDerivOn.congr_ae h heq

/-- Weak time differentiability depends only on the almost-everywhere equivalence class of `u'`. -/
theorem HasWeakTimeDerivOn.congr_ae_deriv {u u₁' u₂' : ℝ → X} {a b : ℝ}
    (h : HasWeakTimeDerivOn u u₁' a b) (heq : u₁' =ᵐ[volume.restrict (Ioo a b)] u₂') :
    HasWeakTimeDerivOn u u₂' a b :=
  TauCeti.HasWeakLineDerivOn.congr_ae_deriv h heq

/-- Restriction of a weak time derivative to a subinterval. -/
theorem HasWeakTimeDerivOn.mono {u u' : ℝ → X} {a b a' b' : ℝ}
    (h : HasWeakTimeDerivOn u u' a b) (hsub : Ioo a' b' ⊆ Ioo a b) :
    HasWeakTimeDerivOn u u' a' b' :=
  TauCeti.HasWeakLineDerivOn.mono h hsub

/-- The zero trajectory has weak time derivative `0`. -/
@[simp]
theorem hasWeakTimeDerivOn_zero [CompleteSpace X] (a b : ℝ) :
    HasWeakTimeDerivOn (0 : ℝ → X) (0 : ℝ → X) a b :=
  TauCeti.hasWeakLineDerivOn_zero

/-- A constant Banach-valued trajectory has weak time derivative `0`. -/
theorem hasWeakTimeDerivOn_const [CompleteSpace X] (c : X) (a b : ℝ) :
    HasWeakTimeDerivOn (fun _ ↦ c) (fun _ ↦ (0 : X)) a b :=
  TauCeti.hasWeakLineDerivOn_const c

/-- Additivity of weak time derivatives. -/
theorem HasWeakTimeDerivOn.add {u u' v v' : ℝ → X} {a b : ℝ}
    (hu : HasWeakTimeDerivOn u u' a b) (hv : HasWeakTimeDerivOn v v' a b) :
    HasWeakTimeDerivOn (u + v) (u' + v') a b :=
  TauCeti.HasWeakLineDerivOn.add hu hv

/-- Negation of weak time derivatives. -/
theorem HasWeakTimeDerivOn.neg {u u' : ℝ → X} {a b : ℝ}
    (hu : HasWeakTimeDerivOn u u' a b) :
    HasWeakTimeDerivOn (-u) (-u') a b :=
  TauCeti.HasWeakLineDerivOn.neg hu

/-- Subtraction of weak time derivatives. -/
theorem HasWeakTimeDerivOn.sub {u u' v v' : ℝ → X} {a b : ℝ}
    (hu : HasWeakTimeDerivOn u u' a b) (hv : HasWeakTimeDerivOn v v' a b) :
    HasWeakTimeDerivOn (u - v) (u' - v') a b :=
  TauCeti.HasWeakLineDerivOn.sub hu hv

/-- Scalar multiplication of weak time derivatives. -/
theorem HasWeakTimeDerivOn.const_smul {u u' : ℝ → X} {a b : ℝ}
    (hu : HasWeakTimeDerivOn u u' a b) (c : ℝ) :
    HasWeakTimeDerivOn (c • u) (c • u') a b :=
  TauCeti.HasWeakLineDerivOn.const_smul hu c

/-- Post-composition of a weakly time-differentiable trajectory with a continuous linear map
`T : X →L[ℝ] Y` into a Banach space `Y`. -/
theorem HasWeakTimeDerivOn.clm_comp [CompleteSpace Y] {u u' : ℝ → X} {a b : ℝ}
    (hu : HasWeakTimeDerivOn u u' a b) (T : X →L[ℝ] Y) :
    HasWeakTimeDerivOn (fun t ↦ T (u t)) (fun t ↦ T (u' t)) a b :=
  TauCeti.HasWeakLineDerivOn.clm_comp hu T

/-- Every classically differentiable trajectory on `(a, b)` with locally integrable value and
derivative has its classical derivative as its weak time derivative. -/
theorem hasWeakTimeDerivOn_of_hasDerivAt [CompleteSpace X] {u u' : ℝ → X} {a b : ℝ}
    (hu : LocallyIntegrableOn u (Ioo a b) volume)
    (hu' : LocallyIntegrableOn u' (Ioo a b) volume)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t) :
    HasWeakTimeDerivOn u u' a b :=
  TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hu hu' fun t ht ↦
    hasLineDerivAt_one_iff_hasDerivAt.mpr (hderiv t ht)

end Basic

section FTCAndHolder

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Bochner--Sobolev Fundamental Theorem of Calculus (sufficiency).** If `u' ∈ L^1((a, b); X)`
and `u(t) = x₀ + ∫_a^t u'(s) ds` almost everywhere on `(a, b)`, then `u'` is the weak time
derivative of `u` on `(a, b)`. -/
theorem hasWeakTimeDerivOn_of_integral_rep [CompleteSpace X] {u u' : ℝ → X} {a b : ℝ}
    (hu' : IntegrableOn u' (Ioo a b) volume) (x₀ : X)
    (hrep : u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ x₀ + ∫ s in a..t, u' s) :
    HasWeakTimeDerivOn u u' a b := by
  have hprim : HasWeakTimeDerivOn (fun t ↦ ∫ s in a..t, u' s) u' a b :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hu'
  have hsum : HasWeakTimeDerivOn (fun t ↦ x₀ + ∫ s in a..t, u' s) u' a b := by
    have hadd := (hasWeakTimeDerivOn_const x₀ a b).add hprim
    exact hadd.congr_ae_deriv (Eventually.of_forall fun t ↦ by simp)
  exact hsum.congr_ae hrep.symm

/-- **Bochner--Sobolev Fundamental Theorem of Calculus (equivalence).** For `u' ∈ L^1((a, b); X)`
into a Banach space `X`, `HasWeakTimeDerivOn u u' a b` holds if and only if there exists `x₀ ∈ X`
such that `u(t) = x₀ + ∫_a^t u'(s) ds` almost everywhere on `(a, b)`. -/
theorem hasWeakTimeDerivOn_iff_exists_integral_rep [CompleteSpace X] {u u' : ℝ → X} {a b : ℝ}
    (hu' : IntegrableOn u' (Ioo a b) volume) :
    HasWeakTimeDerivOn u u' a b ↔
      ∃ x₀ : X, u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ x₀ + ∫ s in a..t, u' s :=
  ⟨fun h ↦ TauCeti.HasWeakLineDerivOn.exists_ae_eq_add_intervalIntegral_left h hu',
    fun ⟨x₀, hrep⟩ ↦ hasWeakTimeDerivOn_of_integral_rep hu' x₀ hrep⟩

/-- `L^p` form of the Bochner--Sobolev Fundamental Theorem of Calculus for `1 ≤ p ≤ ∞`. -/
theorem hasWeakTimeDerivOn_iff_exists_integral_rep_of_memLp [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u u' : ℝ → X} {a b : ℝ}
    (hu' : MemLp u' p (volume.restrict (Ioo a b))) :
    HasWeakTimeDerivOn u u' a b ↔
      ∃ x₀ : X, u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ x₀ + ∫ s in a..t, u' s := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  exact hasWeakTimeDerivOn_iff_exists_integral_rep (hu'.integrable Fact.out)

omit [NormedSpace ℝ X] in
/-- Two continuous functions on `[a, b]` (`a < b`) that agree almost everywhere on `(a, b)` are
identically equal on `[a, b]`. -/
theorem eqOn_of_continuousOn_of_ae_eq {v₁ v₂ : ℝ → X} {a b : ℝ} (hab : a < b)
    (hv₁ : ContinuousOn v₁ (Icc a b)) (hv₂ : ContinuousOn v₂ (Icc a b))
    (hae : v₁ =ᵐ[volume.restrict (Ioo a b)] v₂) : EqOn v₁ v₂ (Icc a b) := by
  have hopen : EqOn v₁ v₂ (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
      (hv₁.mono Ioo_subset_Icc_self) (hv₂.mono Ioo_subset_Icc_self)
  exact hopen.of_subset_closure hv₁ hv₂ Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])

omit [NormedSpace ℝ X] in
private lemma setIntegral_norm_le_rpow_mul_eLpNorm {f : ℝ → X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {I J : Set ℝ} (hIJ : I ⊆ J) (hIfin : volume I ≠ ⊤)
    (hf : MemLp f p (volume.restrict J)) :
    ∫ r in I, ‖f r‖ ≤
      (volume.real I) ^ (1 - p.toReal⁻¹) * (eLpNorm f p (volume.restrict J)).toReal := by
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 hIfin
  have hfI : MemLp f p (volume.restrict I) :=
    hf.mono_measure (Measure.restrict_mono hIJ le_rfl)
  have hle_eLp : eLpNorm f p (volume.restrict I) ≤ eLpNorm f p (volume.restrict J) :=
    eLpNorm_mono_measure f (Measure.restrict_mono hIJ le_rfl)
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict I) (f := f)
    hp1 hfI.aestronglyMeasurable
  simp only [ENNReal.toReal_one, one_div, inv_one, Measure.restrict_apply_univ] at hcomp
  have hnorm1 : ∫ r in I, ‖f r‖ = (eLpNorm f 1 (volume.restrict I)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hfI.integrable hp1),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hfI.aestronglyMeasurable
  have hmul_ne_top : eLpNorm f p (volume.restrict I) * (volume I) ^ (1 - p.toReal⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top hfI.eLpNorm_lt_top.ne (ENNReal.rpow_ne_top_of_nonneg
      (by
        rcases eq_or_ne p ⊤ with rfl | hpt
        · simp
        · have hp1' : (1 : ℝ) ≤ p.toReal := by
            simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp1
          linarith [inv_le_one_of_one_le₀ hp1']) hIfin)
  rw [hnorm1]
  calc (eLpNorm f 1 (volume.restrict I)).toReal
      ≤ (eLpNorm f p (volume.restrict I) * (volume I) ^ (1 - p.toReal⁻¹)).toReal :=
        ENNReal.toReal_mono hmul_ne_top hcomp
    _ = (eLpNorm f p (volume.restrict I)).toReal * ((volume I) ^ (1 - p.toReal⁻¹)).toReal :=
        ENNReal.toReal_mul
    _ = (volume.real I) ^ (1 - p.toReal⁻¹) * (eLpNorm f p (volume.restrict I)).toReal := by
        rw [← ENNReal.toReal_rpow, measureReal_def, mul_comm]
    _ ≤ (volume.real I) ^ (1 - p.toReal⁻¹) * (eLpNorm f p (volume.restrict J)).toReal := by
        gcongr
        exact hf.eLpNorm_lt_top.ne

/-- The Hölder exponent `1 - 1/p` (with `1/∞ = 0`) is nonnegative whenever `1 ≤ p ≤ ∞`. -/
theorem holderExponent_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)] : 0 ≤ 1 - p.toReal⁻¹ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp
  · have hp1 : (1 : ℝ) ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr
        (Fact.out : (1 : ℝ≥0∞) ≤ p)
    have hinv : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    linarith

/-- Quantitative Hölder increment bound on `[a, b]` for any continuous representative `v` of a
trajectory with weak time derivative `u' ∈ L^p((a, b); X)` (`1 ≤ p ≤ ∞`). -/
theorem norm_sub_le_rpow_mul_eLpNorm_of_hasWeakTimeDerivOn
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u u' v : ℝ → X} {a b : ℝ}
    (h : HasWeakTimeDerivOn u u' a b) (hu' : MemLp u' p (volume.restrict (Ioo a b)))
    (hv : ContinuousOn v (Icc a b)) (hae : u =ᵐ[volume.restrict (Ioo a b)] v)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖v t - v s‖ ≤
      |t - s| ^ (1 - p.toReal⁻¹) * (eLpNorm u' p (volume.restrict (Ioo a b))).toReal := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hu'_int : IntegrableOn u' (Ioo a b) volume := hu'.integrable Fact.out
  have hftc : ∫ r in s..t, u' r = v t - v s :=
    TauCeti.HasWeakLineDerivOn.integral_eq_sub h hu'_int hv hae hs ht
  rw [← hftc]
  have hsub : uIoc s t ⊆ Icc a b := uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset hs ht)
  have hvol_eq : volume.restrict (Ioo a b) = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hu'_Icc : MemLp u' p (volume.restrict (Icc a b)) := by rwa [← hvol_eq]
  have hnorm_le : ‖∫ r in s..t, u' r‖ ≤ ∫ r in uIoc s t, ‖u' r‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc
  have hbound := setIntegral_norm_le_rpow_mul_eLpNorm hsub measure_Ioc_lt_top.ne hu'_Icc
  have hvol_uIoc : volume.real (uIoc s t) = |t - s| := by
    rw [uIoc, Real.volume_real_Ioc_of_le (min_le_max), max_sub_min_eq_abs, abs_sub_comm]
  rw [← hvol_eq, hvol_uIoc] at hbound
  exact hnorm_le.trans hbound

/-- **Existence of a `C^{0, 1 - 1/p}([a, b]; X)` Hölder-continuous representative.** For any Banach
space `X`, `1 ≤ p ≤ ∞`, and `u` with weak time derivative `u' ∈ L^p((a, b); X)`, there
exists `v : ℝ → X` continuous on `[a, b]` agreeing with `u` almost everywhere on `(a, b)`,
satisfying `v(t) - v(s) = ∫_s^t u'(r) dr` and the sharp Hölder increment bound
`‖v t - v s‖ ≤ |t - s|^{1 - 1/p} ‖u'‖_{L^p(a, b; X)}` for all `s, t ∈ [a, b]`. -/
theorem exists_holderContinuous_rep_of_memLp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u u' : ℝ → X} {a b : ℝ}
    (h : HasWeakTimeDerivOn u u' a b) (hu' : MemLp u' p (volume.restrict (Ioo a b))) :
    ∃ v : ℝ → X,
      ContinuousOn v (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, v t - v s = ∫ r in s..t, u' r) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        ‖v t - v s‖ ≤
          |t - s| ^ (1 - p.toReal⁻¹) * (eLpNorm u' p (volume.restrict (Ioo a b))).toReal) := by
  have : CompleteSpace X := h.completeSpace
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hu'_int : IntegrableOn u' (Ioo a b) volume := hu'.integrable Fact.out
  obtain ⟨v, hv_cont, hv_ae⟩ := TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq h hu'_int
  refine ⟨v, hv_cont, hv_ae, fun s hs t ht ↦ ?_, fun s hs t ht ↦ ?_⟩
  · exact (TauCeti.HasWeakLineDerivOn.integral_eq_sub h hu'_int hv_cont hv_ae hs ht).symm
  · exact norm_sub_le_rpow_mul_eLpNorm_of_hasWeakTimeDerivOn h hu' hv_cont hv_ae hs ht

/-- Bundled `HolderOnWith` form of `exists_holderContinuous_rep_of_memLp` on `[a, b]`. -/
theorem holderOnWith_of_hasWeakTimeDerivOn
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u u' v : ℝ → X} {a b : ℝ}
    (h : HasWeakTimeDerivOn u u' a b) (hu' : MemLp u' p (volume.restrict (Ioo a b)))
    (hv : ContinuousOn v (Icc a b)) (hae : u =ᵐ[volume.restrict (Ioo a b)] v) :
    HolderOnWith (eLpNorm u' p (volume.restrict (Ioo a b))).toNNReal
      ⟨1 - p.toReal⁻¹, holderExponent_nonneg (p := p)⟩ v (Icc a b) := by
  intro t ht s hs
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  have hbound := norm_sub_le_rpow_mul_eLpNorm_of_hasWeakTimeDerivOn h hu' hv hae hs ht
  have h1 : ENNReal.ofReal ‖v t - v s‖ ≤
      ENNReal.ofReal (|t - s| ^ (1 - p.toReal⁻¹) *
        (eLpNorm u' p (volume.restrict (Ioo a b))).toReal) :=
    ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), mul_comm] at h1
  have h2 : ENNReal.ofReal (eLpNorm u' p (volume.restrict (Ioo a b))).toReal =
      ((eLpNorm u' p (volume.restrict (Ioo a b))).toNNReal : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg]
    rfl
  have h3 : ENNReal.ofReal (|t - s| ^ (1 - p.toReal⁻¹)) =
      (ENNReal.ofReal |t - s|) ^ (1 - p.toReal⁻¹) :=
    (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (holderExponent_nonneg (p := p))).symm
  rw [h2, h3] at h1
  rw [Real.norm_eq_abs]
  exact h1

/-- **Bounded embedding `W^{1,p}(a, b; X) ↪ C([a, b]; X)`.** For `1 ≤ p ≤ ∞` and `a < b`, the
continuous representative `v` on `[a, b]` satisfies the sharp uniform estimate
`‖v t‖ ≤ (b - a)^{-1/p} ‖u‖_{L^p} + (b - a)^{1 - 1/p} ‖u'‖_{L^p}` for every `t ∈ [a, b]`. -/
theorem bochnerSobolev_supNorm_embedding
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u u' v : ℝ → X} {a b : ℝ} (hab : a < b)
    (h : HasWeakTimeDerivOn u u' a b)
    (hu : MemLp u p (volume.restrict (Ioo a b)))
    (hu' : MemLp u' p (volume.restrict (Ioo a b)))
    (hv : ContinuousOn v (Icc a b)) (hae : u =ᵐ[volume.restrict (Ioo a b)] v) :
    ∀ t ∈ Icc a b,
      ‖v t‖ ≤
        (b - a) ^ (-p.toReal⁻¹) * (eLpNorm u p (volume.restrict (Ioo a b))).toReal +
        (b - a) ^ (1 - p.toReal⁻¹) * (eLpNorm u' p (volume.restrict (Ioo a b))).toReal := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hu'_int : IntegrableOn u' (Ioo a b) volume := hu'.integrable Fact.out
  have hba : 0 < b - a := sub_pos.mpr hab
  have hvol : volume.real (Ioo a b) = b - a := Real.volume_real_Ioo_of_le hab.le
  intro t ht
  have hbase := TauCeti.HasWeakLineDerivOn.norm_le_setAverage_add_integral h hab hu'_int hv hae ht
  have h1 : (⨍ s in Ioo a b, ‖u s‖) ≤
      (b - a) ^ (-p.toReal⁻¹) * (eLpNorm u p (volume.restrict (Ioo a b))).toReal := by
    rw [setAverage_eq, hvol, smul_eq_mul]
    have hbound := setIntegral_norm_le_rpow_mul_eLpNorm Subset.rfl measure_Ioo_lt_top.ne hu
    rw [hvol] at hbound
    calc (b - a)⁻¹ * ∫ s in Ioo a b, ‖u s‖
        ≤ (b - a)⁻¹ * ((b - a) ^ (1 - p.toReal⁻¹) *
            (eLpNorm u p (volume.restrict (Ioo a b))).toReal) := by gcongr
      _ = ((b - a)⁻¹ * (b - a) ^ (1 - p.toReal⁻¹)) *
            (eLpNorm u p (volume.restrict (Ioo a b))).toReal := by ring
      _ = (b - a) ^ (-p.toReal⁻¹) * (eLpNorm u p (volume.restrict (Ioo a b))).toReal := by
            congr 1
            rw [← Real.rpow_neg_one (b - a), ← Real.rpow_add hba]
            ring_nf
  have h2 : ∫ s in Ioo a b, ‖u' s‖ ≤
      (b - a) ^ (1 - p.toReal⁻¹) * (eLpNorm u' p (volume.restrict (Ioo a b))).toReal := by
    have hbound := setIntegral_norm_le_rpow_mul_eLpNorm Subset.rfl measure_Ioo_lt_top.ne hu'
    rwa [hvol] at hbound
  linarith

/-- Bundled `C([a, b], X)` embedding theorem: every `u` with `u, u' ∈ L^p((a, b); X)` (`1 ≤ p ≤ ∞`)
admits a unique `w : C(Icc a b, X)` agreeing with `u` almost everywhere on `(a, b)` with controlled
supremum norm `‖w‖`. -/
theorem exists_continuousMap_embedding_of_memLp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u u' : ℝ → X} {a b : ℝ} (hab : a < b)
    (h : HasWeakTimeDerivOn u u' a b)
    (hu : MemLp u p (volume.restrict (Ioo a b)))
    (hu' : MemLp u' p (volume.restrict (Ioo a b))) :
    ∃ w : C(Icc a b, X),
      (u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t)) ∧
      ‖w‖ ≤
        (b - a) ^ (-p.toReal⁻¹) * (eLpNorm u p (volume.restrict (Ioo a b))).toReal +
        (b - a) ^ (1 - p.toReal⁻¹) * (eLpNorm u' p (volume.restrict (Ioo a b))).toReal := by
  obtain ⟨v, hv_cont, hv_ae, _, _⟩ := exists_holderContinuous_rep_of_memLp h hu'
  let w : C(Icc a b, X) := ⟨fun t ↦ v t, hv_cont.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hv_ae, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    have hmem : t ∈ Icc a b := Ioo_subset_Icc_self htIoo
    simpa [w, projIcc_of_mem hab.le hmem] using ht
  · have hsup := bochnerSobolev_supNorm_embedding hab h hu hu' hv_cont hv_ae
    refine ContinuousMap.norm_le w (by positivity) |>.mpr fun t ↦ ?_
    exact hsup t.1 t.2

end FTCAndHolder

section IntegrationByParts

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

private lemma bochner_ibp_of_le (B : X →L[ℝ] Y →L[ℝ] Z) {a b s t : ℝ}
    (hst : s ≤ t) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {u u' u_c : ℝ → X} {v v' v_c : ℝ → Y}
    (hu : HasWeakTimeDerivOn u u' a b) (hv : HasWeakTimeDerivOn v v' a b)
    (hu' : IntegrableOn u' (Ioo a b) volume) (hv' : IntegrableOn v' (Ioo a b) volume)
    (huc : ContinuousOn u_c (Icc a b)) (hvc : ContinuousOn v_c (Icc a b))
    (huae : u =ᵐ[volume.restrict (Ioo a b)] u_c)
    (hvae : v =ᵐ[volume.restrict (Ioo a b)] v_c) :
    B (u_c t) (v_c t) - B (u_c s) (v_c s) =
      ∫ r in s..t, (B (u' r) (v_c r) + B (u_c r) (v' r)) := by
  have hsubIoc : Ioc s t ⊆ Icc a b :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)
  have hvol_eq : volume.restrict (Ioo a b) = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hu'_Icc : IntegrableOn u' (Icc a b) volume := by rw [IntegrableOn, ← hvol_eq]; exact hu'
  have hv'_Icc : IntegrableOn v' (Icc a b) volume := by rw [IntegrableOn, ← hvol_eq]; exact hv'
  have hu'_st : IntegrableOn u' (Ioc s t) volume := hu'_Icc.mono_set hsubIoc
  have hv'_st : IntegrableOn v' (Ioc s t) volume := hv'_Icc.mono_set hsubIoc
  have hu_ftc (x : ℝ) (hx : x ∈ Icc s t) : u_c x - u_c s = ∫ r in s..x, u' r :=
    (TauCeti.HasWeakLineDerivOn.integral_eq_sub hu hu' huc huae hs
      (Icc_subset_Icc hs.1 ht.2 hx)).symm
  have hv_ftc (x : ℝ) (hx : x ∈ Icc s t) : v_c x - v_c s = ∫ σ in s..x, v' σ :=
    (TauCeti.HasWeakLineDerivOn.integral_eq_sub hv hv' hvc hvae hs
      (Icc_subset_Icc hs.1 ht.2 hx)).symm
  -- Integrability of the product kernel `(r, σ) ↦ B (u' r) (v' σ)` on `Ioc s t × Ioc s t`.
  let μs : Measure ℝ := volume.restrict (Ioc s t)
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ B (u' p.1) (v' p.2)) (μs.prod μs) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ B (u' p.1) (v' p.2)) (μs.prod μs) :=
      B.continuous₂.comp_aestronglyMeasurable₂
        (hu'_st.aestronglyMeasurable.comp_fst)
        (hv'_st.aestronglyMeasurable.comp_snd)
    have hnorm : Integrable (fun p : ℝ × ℝ ↦ (‖B‖ * ‖u' p.1‖) * ‖v' p.2‖) (μs.prod μs) :=
      (hu'_st.norm.const_mul ‖B‖).mul_prod hv'_st.norm
    refine hnorm.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    exact B.le_opNorm₂ (u' p.1) (v' p.2)
  -- Split `Ioc s t × Ioc s t` into `T₁ = {σ ≤ r}` and `T₂ = {r < σ}`.
  let T₁ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let T₂ : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hT₁m : MeasurableSet T₁ := measurableSet_le measurable_snd measurable_fst
  have hT₂m : MeasurableSet T₂ := measurableSet_lt measurable_fst measurable_snd
  have hF₁_int : Integrable (T₁.indicator fun p : ℝ × ℝ ↦ B (u' p.1) (v' p.2)) (μs.prod μs) :=
    hF_int.indicator hT₁m
  have hF₂_int : Integrable (T₂.indicator fun p : ℝ × ℝ ↦ B (u' p.1) (v' p.2)) (μs.prod μs) :=
    hF_int.indicator hT₂m
  -- Total square integral equals `B (u_c t - u_c s) (v_c t - v_c s)`.
  have hsq : ∫ p, B (u' p.1) (v' p.2) ∂(μs.prod μs) = B (u_c t - u_c s) (v_c t - v_c s) := by
    rw [integral_prod _ hF_int]
    have hinner (r : ℝ) : ∫ σ, B (u' r) (v' σ) ∂μs = B (u' r) (∫ σ, v' σ ∂μs) :=
      (B (u' r)).integral_comp_comm hv'_st
    simp_rw [hinner]
    have houter : ∫ r, B (u' r) (∫ σ, v' σ ∂μs) ∂μs =
        B (∫ r, u' r ∂μs) (∫ σ, v' σ ∂μs) := by
      simpa using (B.flip (∫ σ, v' σ ∂μs)).integral_comp_comm hu'_st
    rw [houter]
    have hIu : ∫ r, u' r ∂μs = u_c t - u_c s := by
      rw [← intervalIntegral.integral_of_le hst, hu_ftc t (right_mem_Icc.mpr hst)]
    have hIv : ∫ σ, v' σ ∂μs = v_c t - v_c s := by
      rw [← intervalIntegral.integral_of_le hst, hv_ftc t (right_mem_Icc.mpr hst)]
    rw [hIu, hIv]
  -- Lower triangle integral equals `∫ r in Ioc s t, B (u' r) (v_c r - v_c s)`.
  have hlow : ∫ p, T₁.indicator (fun p : ℝ × ℝ ↦ B (u' p.1) (v' p.2)) p ∂(μs.prod μs) =
      ∫ r in Ioc s t, B (u' r) (v_c r - v_c s) := by
    rw [integral_prod _ hF₁_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hIoc_eq : ∫ σ, T₁.indicator (fun p : ℝ × ℝ ↦ B (u' p.1) (v' p.2)) (r, σ) ∂μs =
        ∫ σ in Ioc s r, B (u' r) (v' σ) := by
      have hind : (fun σ ↦ T₁.indicator (fun p : ℝ × ℝ ↦ B (u' p.1) (v' p.2)) (r, σ)) =
          (Iic r).indicator (fun σ ↦ B (u' r) (v' σ)) := by
        ext σ; by_cases hle : σ ≤ r <;> simp [T₁, hle]
      have hset : Ioc s t ∩ Iic r = Ioc s r := by
        ext σ; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hr.2⟩, h2⟩⟩
      rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, hset]
    rw [hIoc_eq]
    have hv'_sr : IntegrableOn v' (Ioc s r) volume :=
      hv'_st.mono_set (Ioc_subset_Ioc_right hr.2)
    rw [(B (u' r)).integral_comp_comm hv'_sr, ← intervalIntegral.integral_of_le hr.1.le,
      hv_ftc r (Ioc_subset_Icc_self hr)]
  -- Upper triangle integral equals `∫ σ in Ioc s t, B (u_c σ - u_c s) (v' σ)`.
  have hup : ∫ p, T₂.indicator (fun p : ℝ × ℝ ↦ B (u' p.1) (v' p.2)) p ∂(μs.prod μs) =
      ∫ σ in Ioc s t, B (u_c σ - u_c s) (v' σ) := by
    rw [integral_prod_symm _ hF₂_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
    have hIoo_eq : ∫ r, T₂.indicator (fun p : ℝ × ℝ ↦ B (u' p.1) (v' p.2)) (r, σ) ∂μs =
        ∫ r in Ioo s σ, B (u' r) (v' σ) := by
      have hind : (fun r ↦ T₂.indicator (fun p : ℝ × ℝ ↦ B (u' p.1) (v' p.2)) (r, σ)) =
          (Iio σ).indicator (fun r ↦ B (u' r) (v' σ)) := by
        ext r; by_cases hlt : r < σ <;> simp [T₂, hlt]
      have hset : Ioc s t ∩ Iio σ = Ioo s σ := by
        ext r; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hσ.2⟩, h2⟩⟩
      rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        inter_comm, hset]
    rw [hIoo_eq, setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hu'_sσ : IntegrableOn u' (Ioc s σ) volume :=
      hu'_st.mono_set (Ioc_subset_Ioc_right hσ.2)
    have hcomm : ∫ r in Ioc s σ, B (u' r) (v' σ) = B (∫ r in Ioc s σ, u' r) (v' σ) := by
      simpa using (B.flip (v' σ)).integral_comp_comm hu'_sσ
    rw [hcomm, ← intervalIntegral.integral_of_le hσ.1.le, hu_ftc σ (Ioc_subset_Icc_self hσ)]
  -- Sum of triangles equals the square integral.
  have hsum_tri : (∫ r in Ioc s t, B (u' r) (v_c r - v_c s)) +
      (∫ σ in Ioc s t, B (u_c σ - u_c s) (v' σ)) = B (u_c t - u_c s) (v_c t - v_c s) := by
    rw [← hlow, ← hup, ← integral_add hF₁_int hF₂_int, ← hsq]
    congr 1 with p
    by_cases hle : p.2 ≤ p.1
    · have hnot : ¬ (p.1 < p.2) := not_lt.mpr hle
      simp [T₁, T₂, hle, hnot]
    · have hlt : p.1 < p.2 := lt_of_not_ge hle
      simp [T₁, T₂, hle, hlt]
  -- Integrability of the boundary and full product-rule terms on `Ioc s t`.
  have huc_bdd : ∃ M : ℝ, ∀ r ∈ Icc s t, ‖u_c r‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (huc.mono (Icc_subset_Icc hs.1 ht.2))
    exact ⟨M, hM⟩
  have hvc_bdd : ∃ M : ℝ, ∀ r ∈ Icc s t, ‖v_c r‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hvc.mono (Icc_subset_Icc hs.1 ht.2))
    exact ⟨M, hM⟩
  have hBuv'_int : IntegrableOn (fun r ↦ B (u_c r) (v' r)) (Ioc s t) volume := by
    obtain ⟨M, hM⟩ := huc_bdd
    have hmeas : AEStronglyMeasurable (fun r ↦ B (u_c r) (v' r)) μs :=
      B.continuous₂.comp_aestronglyMeasurable₂
        ((huc.mono hsubIoc).aestronglyMeasurable measurableSet_Ioc)
        hv'_st.aestronglyMeasurable
    refine (hv'_st.norm.const_mul (‖B‖ * max M 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    calc ‖B (u_c r) (v' r)‖ ≤ ‖B‖ * ‖u_c r‖ * ‖v' r‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * max M 0 * ‖v' r‖ := by
          gcongr; exact (hM r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _)
  have hBu'v_int : IntegrableOn (fun r ↦ B (u' r) (v_c r)) (Ioc s t) volume := by
    obtain ⟨M, hM⟩ := hvc_bdd
    have hmeas : AEStronglyMeasurable (fun r ↦ B (u' r) (v_c r)) μs :=
      B.continuous₂.comp_aestronglyMeasurable₂
        hu'_st.aestronglyMeasurable
        ((hvc.mono hsubIoc).aestronglyMeasurable measurableSet_Ioc)
    refine (hu'_st.norm.const_mul (‖B‖ * max M 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    calc ‖B (u' r) (v_c r)‖ ≤ ‖B‖ * ‖u' r‖ * ‖v_c r‖ := B.le_opNorm₂ _ _
      _ = ‖B‖ * ‖v_c r‖ * ‖u' r‖ := by ring
      _ ≤ ‖B‖ * max M 0 * ‖u' r‖ := by
          gcongr; exact (hM r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _)
  have hBu'vs_int : IntegrableOn (fun r ↦ B (u' r) (v_c s)) (Ioc s t) volume :=
    (B.flip (v_c s)).integrable_comp hu'_st
  have hBusv'_int : IntegrableOn (fun r ↦ B (u_c s) (v' r)) (Ioc s t) volume :=
    (B (u_c s)).integrable_comp hv'_st
  have hI1 : ∫ r in Ioc s t, B (u' r) (v_c r - v_c s) =
      (∫ r in Ioc s t, B (u' r) (v_c r)) - B (u_c t - u_c s) (v_c s) := by
    have hsub_fn : (fun r ↦ B (u' r) (v_c r - v_c s)) =
        (fun r ↦ B (u' r) (v_c r) - B (u' r) (v_c s)) := funext fun r ↦ map_sub (B (u' r)) _ _
    rw [hsub_fn, integral_sub hBu'v_int hBu'vs_int]
    congr 1
    have hcomm : ∫ r in Ioc s t, B (u' r) (v_c s) = B (∫ r in Ioc s t, u' r) (v_c s) := by
      simpa using (B.flip (v_c s)).integral_comp_comm hu'_st
    rw [hcomm, ← intervalIntegral.integral_of_le hst, hu_ftc t (right_mem_Icc.mpr hst)]
  have hI2 : ∫ σ in Ioc s t, B (u_c σ - u_c s) (v' σ) =
      (∫ σ in Ioc s t, B (u_c σ) (v' σ)) - B (u_c s) (v_c t - v_c s) := by
    have hsub_fn : (fun σ ↦ B (u_c σ - u_c s) (v' σ)) =
        (fun σ ↦ B (u_c σ) (v' σ) - B (u_c s) (v' σ)) := funext fun σ ↦ by simp
    rw [hsub_fn, integral_sub hBuv'_int hBusv'_int]
    congr 1
    rw [(B (u_c s)).integral_comp_comm hv'_st, ← intervalIntegral.integral_of_le hst,
      hv_ftc t (right_mem_Icc.mpr hst)]
  rw [hI1, hI2] at hsum_tri
  rw [intervalIntegral.integral_of_le hst, integral_add hBu'v_int hBuv'_int]
  have halg : B (u_c t) (v_c t) - B (u_c s) (v_c s) =
      B (u_c t - u_c s) (v_c t - v_c s) + B (u_c t - u_c s) (v_c s) +
      B (u_c s) (v_c t - v_c s) := by
    simp [map_sub, sub_apply]
  rw [halg, ← hsum_tri]
  abel

/-- **Bilinear boundary integration by parts in `W^{1,1}(a, b)`.** Let `B : X →L[ℝ] Y →L[ℝ] Z`
be a continuous bilinear pairing of real Banach spaces, and let `u, v` have integrable weak time
derivatives `u' ∈ L^1((a, b); X)` and `v' ∈ L^1((a, b); Y)`. Then their continuous representatives
`u_c, v_c` on `[a, b]` satisfy
`B(u_c(t), v_c(t)) - B(u_c(s), v_c(s)) = ∫_s^t (B(u'(r), v_c(r)) + B(u_c(r), v'(r))) dr`
for all `s, t ∈ [a, b]`. -/
theorem bochner_integration_by_parts (B : X →L[ℝ] Y →L[ℝ] Z) {a b : ℝ}
    {u u' u_c : ℝ → X} {v v' v_c : ℝ → Y}
    (hu : HasWeakTimeDerivOn u u' a b) (hv : HasWeakTimeDerivOn v v' a b)
    (hu' : IntegrableOn u' (Ioo a b) volume) (hv' : IntegrableOn v' (Ioo a b) volume)
    (huc : ContinuousOn u_c (Icc a b)) (hvc : ContinuousOn v_c (Icc a b))
    (huae : u =ᵐ[volume.restrict (Ioo a b)] u_c)
    (hvae : v =ᵐ[volume.restrict (Ioo a b)] v_c)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    B (u_c t) (v_c t) - B (u_c s) (v_c s) =
      ∫ r in s..t, (B (u' r) (v_c r) + B (u_c r) (v' r)) := by
  rcases le_total s t with hst | hts
  · exact bochner_ibp_of_le B hst hs ht hu hv hu' hv' huc hvc huae hvae
  · have h := bochner_ibp_of_le B hts ht hs hu hv hu' hv' huc hvc huae hvae
    rw [intervalIntegral.integral_symm t s, ← h, neg_sub]

/-- Scalar-multiplier boundary integration by parts in `W^{1,1}(a, b; X)`:
`φ_c(t) • u_c(t) - φ_c(s) • u_c(s) = ∫_s^t (φ'(r) • u_c(r) + φ_c(r) • u'(r)) dr`. -/
theorem bochner_integration_by_parts_smul {a b : ℝ}
    {φ φ' φ_c : ℝ → ℝ} {u u' u_c : ℝ → X}
    (hφ : HasWeakTimeDerivOn φ φ' a b) (hu : HasWeakTimeDerivOn u u' a b)
    (hφ' : IntegrableOn φ' (Ioo a b) volume) (hu' : IntegrableOn u' (Ioo a b) volume)
    (hφc : ContinuousOn φ_c (Icc a b)) (huc : ContinuousOn u_c (Icc a b))
    (hφae : φ =ᵐ[volume.restrict (Ioo a b)] φ_c)
    (huae : u =ᵐ[volume.restrict (Ioo a b)] u_c)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    φ_c t • u_c t - φ_c s • u_c s =
      ∫ r in s..t, (φ' r • u_c r + φ_c r • u' r) := by
  simpa using bochner_integration_by_parts (ContinuousLinearMap.lsmul ℝ ℝ (E := X))
    hφ hu hφ' hu' hφc huc hφae huae hs ht

end IntegrationByParts

section Witnesses

/-- Non-vacuity witness: the linear ramp `t ↦ t • x₀` in any real Banach space `X` has constant
weak time derivative `x₀` on `(a, b)`. -/
theorem hasWeakTimeDerivOn_ramp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (x₀ : X) (a b : ℝ) :
    HasWeakTimeDerivOn (fun t : ℝ ↦ t • x₀) (fun _ ↦ x₀) a b := by
  refine hasWeakTimeDerivOn_of_hasDerivAt
    ((continuous_id.smul continuous_const).locallyIntegrable.locallyIntegrableOn (Ioo a b))
    (continuous_const.locallyIntegrable.locallyIntegrableOn (Ioo a b))
    fun t _ ↦ ?_
  simpa using (hasDerivAt_id t).smul_const x₀

/-- Non-`C^1` witness: in any real Banach space `X`, `t ↦ |t| • x₀` belongs to `W^{1,∞}(-1, 1; X)`
with piecewise-constant weak time derivative `t ↦ (if 0 ≤ t then 1 else -1) • x₀`. -/
theorem hasWeakTimeDerivOn_abs_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (x₀ : X) :
    HasWeakTimeDerivOn (fun t : ℝ ↦ |t| • x₀)
      (fun t : ℝ ↦ (if 0 ≤ t then (1 : ℝ) else -1) • x₀) (-1) 1 := by
  let sgnR : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else -1
  let sgn : ℝ → X := fun t ↦ sgnR t • x₀
  have hsgnR_meas : Measurable sgnR :=
    measurable_const.ite measurableSet_Ici measurable_const
  have hsgn_aem : AEStronglyMeasurable sgn (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    hsgnR_meas.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hsgn_int : IntegrableOn sgn (Ioo (-1 : ℝ) 1) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    refine Integrable.mono' (integrable_const ‖x₀‖) hsgn_aem
      (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 ≤ t <;> simp [sgn, sgnR, ht]
  have hsgnR_intOn (c d : ℝ) : IntervalIntegrable sgnR volume c d := by
    have hI : IntegrableOn sgnR (uIoc c d) volume := by
      have : IsFiniteMeasure (volume.restrict (uIoc c d)) :=
        isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
      refine Integrable.mono' (integrable_const (1 : ℝ))
        hsgnR_meas.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : 0 ≤ s <;> simp [sgnR, hs]
    exact intervalIntegrable_iff.mpr hI
  refine hasWeakTimeDerivOn_of_integral_rep hsgn_int x₀ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hrep : ∫ s in (-1 : ℝ)..t, sgn s = (|t| - 1) • x₀ := by
    change ∫ s in (-1 : ℝ)..t, sgnR s • x₀ = (|t| - 1) • x₀
    rw [intervalIntegral.integral_smul_const]
    congr 1
    by_cases h0 : 0 ≤ t
    · rw [abs_of_nonneg h0]
      have h1 : ∫ s in (-1 : ℝ)..(0 : ℝ), sgnR s = -1 := by
        have hae : EqOn sgnR (fun _ ↦ (-1 : ℝ)) (Ioo (-1) 0) := fun s hs ↦ by
          simp [sgnR, not_le.mpr hs.2]
        rw [intervalIntegral.integral_of_le (by norm_num),
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hae,
          setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num)]
        norm_num
      have h2 : ∫ s in (0 : ℝ)..t, sgnR s = t := by
        have hae : EqOn sgnR (fun _ ↦ (1 : ℝ)) (Ioc 0 t) := fun s hs ↦ by
          simp [sgnR, hs.1.le]
        rw [intervalIntegral.integral_of_le h0, setIntegral_congr_fun measurableSet_Ioc hae,
          setIntegral_const, Real.volume_real_Ioc_of_le h0]
        simp
      rw [← intervalIntegral.integral_add_adjacent_intervals (hsgnR_intOn (-1) 0)
        (hsgnR_intOn 0 t), h1, h2]
      ring
    · have hlt : t < 0 := lt_of_not_ge h0
      rw [abs_of_neg hlt]
      have hae : EqOn sgnR (fun _ ↦ (-1 : ℝ)) (Ioc (-1) t) := fun s hs ↦ by
        simp [sgnR, not_le.mpr (hs.2.trans_lt hlt)]
      rw [intervalIntegral.integral_of_le ht.1.le, setIntegral_congr_fun measurableSet_Ioc hae,
        setIntegral_const, Real.volume_real_Ioc_of_le ht.1.le]
      ring
  rw [hrep, sub_smul, one_smul]
  abel

end Witnesses

end Analysis.EvolutionSobolev
