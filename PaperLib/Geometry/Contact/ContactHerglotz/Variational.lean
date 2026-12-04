module

public import PaperLib.Analysis.Variational.EulerLagrange
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Herglotz Variational Principle on Hilbert Spaces

This module develops the Herglotz variational calculus for action-dependent Lagrangians
`L : ℝ × E × E × ℝ → ℝ` on real Banach and Hilbert spaces, including the `C¹`
Herglotz–Euler–Lagrange equivalence, parameterized curve-family derivatives, and the
exponentially damped specialization:

* `Herglotz.IsHerglotzTrajectory`, `Herglotz.herglotzIntegratingFactor`,
  `Herglotz.IsHerglotzLinearizedODE`, `Herglotz.herglotzLinearizedVariation`: Herglotz action ODE
  `z'(t) = L(t, q(t), q'(t), z(t))` and its linearized variational equation.
* `Herglotz.herglotzFirstVariation`, `Herglotz.IsHerglotzFirstVariationZero`,
  `Herglotz.IsHerglotzCritical`: endpoint first variation `δz(b)` and Herglotz criticality.
* `Herglotz.isHerglotzCritical_iff_eulerLagrange`,
  `Herglotz.contDiffOn_herglotz_momentum_of_isHerglotzCritical`: `C¹` Herglotz–Euler–Lagrange
  equivalence `d/dt (∂_v L) = ∂_q L + (∂_z L) • ∂_v L` on real Hilbert spaces.
* `Herglotz.hasDerivAt_herglotz_family`, `Herglotz.hasDerivAt_herglotz_linear_family`: first
  variation of `C²` curve families and `C¹` linear variation families.
* `Herglotz.dampedHerglotzState`, `Herglotz.dampedHerglotzLagrangian`,
  `Herglotz.dampedWeightedLagrangian`, `Herglotz.isHerglotzTrajectory_dampedHerglotzState`,
  `Herglotz.eqOn_dampedHerglotzState_of_isHerglotzTrajectory`,
  `Herglotz.dampedHerglotzState_critical_iff_firstVariation_eq_zero`,
  `Herglotz.isHerglotzCritical_damped_iff_firstVariation_weighted`: closed-form action state for
  `L(t, q, v, z) = Φ(t, q, v) - γ z` and equivalence with Euler–Lagrange criticality of the
  exponentially weighted Lagrangian `exp(γ (t - a)) * Φ(t, q, v)`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Interval InnerProductSpace Topology

/-! ### Herglotz Variational Principle on Hilbert Spaces -/

namespace Herglotz

section HerglotzHelpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {a b : ℝ} {f : ℝ → F}

private theorem hasDerivWithinAt_prim_Icc (hf : ContinuousOn f (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc a b) : HasDerivWithinAt (fun x ↦ ∫ s in a..x, f s) (f t) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private theorem derivWithin_prim_Icc (hab : a < b) (hf : ContinuousOn f (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc a b) : derivWithin (fun x ↦ ∫ s in a..x, f s) (Icc a b) t = f t :=
  (hasDerivWithinAt_prim_Icc hf ht).derivWithin (uniqueDiffOn_Icc hab t ht)

private theorem contDiffOn_prim_Icc (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ContDiffOn ℝ 1 (fun x ↦ ∫ s in a..x, f s) (Icc a b) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).2
    ⟨fun _ ht ↦ (hasDerivWithinAt_prim_Icc hf ht).differentiableWithinAt,
      hf.congr fun _ ht ↦ derivWithin_prim_Icc hab hf ht⟩

private theorem intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc {g g' : ℝ → F}
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hg' : ContinuousOn g' (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ s in a..t, g' s) = g t - g a := by
  have hg'_int : IntervalIntegrable g' volume a t :=
    (hg'.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hcont : ContinuousOn g (Icc a t) := fun s hs ↦
    (hg s (Icc_subset_Icc_right ht.2 hs)).continuousWithinAt.mono (Icc_subset_Icc_right ht.2)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont (fun s hs ↦ ?_) hg'_int
  exact (hg s (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans_le ht.2⟩)).hasDerivAt
    (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))

end HerglotzHelpers

section HerglotzDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial Fréchet derivative of `L : ℝ × E × E × ℝ → ℝ` with respect to position `q`. -/
def herglotzPartialQ (L : ℝ × E × E × ℝ → ℝ) (p : ℝ × E × E × ℝ) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun q ↦ L (p.1, q, p.2.2.1, p.2.2.2)) p.2.1

/-- Partial Fréchet derivative of `L : ℝ × E × E × ℝ → ℝ` with respect to velocity `v`. -/
def herglotzPartialV (L : ℝ × E × E × ℝ → ℝ) (p : ℝ × E × E × ℝ) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun v ↦ L (p.1, p.2.1, v, p.2.2.2)) p.2.2.1

/-- Partial derivative of `L : ℝ × E × E × ℝ → ℝ` with respect to the action coordinate `z`. -/
def herglotzPartialZ (L : ℝ × E × E × ℝ → ℝ) (p : ℝ × E × E × ℝ) : ℝ :=
  deriv (fun z ↦ L (p.1, p.2.1, p.2.2.1, z)) p.2.2.2

/-- A curve pair `(q, z)` is a **Herglotz trajectory** for `L : ℝ × E × E × ℝ → ℝ` on `[a, b]`
when `z` is `C¹` on `Icc a b` and satisfies `z'(t) = L(t, q(t), q'(t), z(t))` on `Icc a b`. -/
def IsHerglotzTrajectory (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContDiffOn ℝ 1 z (Icc a b) ∧
    ∀ t ∈ Icc a b, derivWithin z (Icc a b) t = L (t, q t, derivWithin q (Icc a b) t, z t)

/-- Definitional characterization of `Herglotz.IsHerglotzTrajectory`. -/
theorem isHerglotzTrajectory_iff (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ) (a b : ℝ) :
    IsHerglotzTrajectory L q z a b ↔ ContDiffOn ℝ 1 z (Icc a b) ∧
      ∀ t ∈ Icc a b, derivWithin z (Icc a b) t = L (t, q t, derivWithin q (Icc a b) t, z t) :=
  Iff.rfl

/-- Integrating factor `μ(t) = exp(-∫ s in a..t, ∂_z L(s, q(s), q'(s), z(s)))` along `(q, z)`
on `[a, b]`. -/
def herglotzIntegratingFactor (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  Real.exp (-∫ s in a..t, herglotzPartialZ L (s, q s, derivWithin q (Icc a b) s, z s))

/-- Definitional formula for `Herglotz.herglotzIntegratingFactor`. -/
theorem herglotzIntegratingFactor_def (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ)
    (a b t : ℝ) : herglotzIntegratingFactor L q z a b t =
      Real.exp (-∫ s in a..t, herglotzPartialZ L (s, q s, derivWithin q (Icc a b) s, z s)) := by
  rfl

/-- Value of `herglotzIntegratingFactor` at the left endpoint `a`. -/
@[simp, grind =]
theorem herglotzIntegratingFactor_left (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ)
    (a b : ℝ) : herglotzIntegratingFactor L q z a b a = 1 := by
  simp [herglotzIntegratingFactor_def]

/-- Positivity of `herglotzIntegratingFactor`. -/
theorem herglotzIntegratingFactor_pos (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ)
    (a b t : ℝ) : 0 < herglotzIntegratingFactor L q z a b t :=
  Real.exp_pos _

/-- Linearized Herglotz variational ODE for `δz : ℝ → ℝ` along `(q, z)` in direction `η` on
`[a, b]`: `δz` is `C¹` on `Icc a b`, `δz a = 0`, and `δz' = ∂_q L(η) + ∂_v L(η') + ∂_z L · δz`. -/
def IsHerglotzLinearizedODE (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ) (η : ℝ → E)
    (δz : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContDiffOn ℝ 1 δz (Icc a b) ∧ δz a = 0 ∧
    ∀ t ∈ Icc a b, derivWithin δz (Icc a b) t =
      herglotzPartialQ L (t, q t, derivWithin q (Icc a b) t, z t) (η t) +
        herglotzPartialV L (t, q t, derivWithin q (Icc a b) t, z t)
          (derivWithin η (Icc a b) t) +
        herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) * δz t

/-- Explicit closed-form solution to the linearized Herglotz ODE with `δz(a) = 0`. -/
def herglotzLinearizedVariation (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ) (η : ℝ → E)
    (a b t : ℝ) : ℝ :=
  (herglotzIntegratingFactor L q z a b t)⁻¹ *
    ∫ s in a..t, herglotzIntegratingFactor L q z a b s *
      (herglotzPartialQ L (s, q s, derivWithin q (Icc a b) s, z s) (η s) +
        herglotzPartialV L (s, q s, derivWithin q (Icc a b) s, z s)
          (derivWithin η (Icc a b) s))

/-- Value of `herglotzLinearizedVariation` at `t = a`. -/
@[simp, grind =]
theorem herglotzLinearizedVariation_left (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ)
    (η : ℝ → E) (a b : ℝ) : herglotzLinearizedVariation L q z η a b a = 0 := by
  simp [herglotzLinearizedVariation]

/-- The **Herglotz first variation** `δz(b)` at the right endpoint `b` along variation `η`. -/
def herglotzFirstVariation (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ) (η : ℝ → E)
    (a b : ℝ) : ℝ :=
  herglotzLinearizedVariation L q z η a b b

/-- Definitional formula for `Herglotz.herglotzFirstVariation`. -/
theorem herglotzFirstVariation_def (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ) (η : ℝ → E)
    (a b : ℝ) :
    herglotzFirstVariation L q z η a b = herglotzLinearizedVariation L q z η a b b := by
  rfl

/-- Vanishing of the linearized Herglotz first variation along `η`. -/
def IsHerglotzFirstVariationZero (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ) (η : ℝ → E)
    (a b : ℝ) : Prop :=
  herglotzFirstVariation L q z η a b = 0

/-- A trajectory `(q, z)` is **Herglotz critical** on `[a, b]` when the linearized first variation
`δz(b)` vanishes for all `C¹` variations `η` on `Icc a b` satisfying `η a = 0` and `η b = 0`. -/
def IsHerglotzCritical (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
    IsHerglotzFirstVariationZero L q z η a b

/-- Characterization of `Herglotz.IsHerglotzCritical`. -/
theorem isHerglotzCritical_iff (L : ℝ × E × E × ℝ → ℝ) (q : ℝ → E) (z : ℝ → ℝ) (a b : ℝ) :
    IsHerglotzCritical L q z a b ↔ ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
      herglotzFirstVariation L q z η a b = 0 :=
  Iff.rfl

end HerglotzDefs

section HerglotzRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuous_herglotzPartialQ {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L) :
    Continuous (herglotzPartialQ L) := by
  let f : (ℝ × E × E × ℝ) → E → ℝ := fun p q ↦ L (p.1, q, p.2.2.1, p.2.2.2)
  have hf : ContDiff ℝ 1 (Function.uncurry f) :=
    hL.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk
      (contDiff_fst.snd.snd.fst.prodMk contDiff_fst.snd.snd.snd)))
  exact (hf.fderiv (contDiff_id.snd.fst : ContDiff ℝ 0 fun p : ℝ × E × E × ℝ ↦ p.2.1)
    le_rfl).continuous

private theorem continuous_herglotzPartialV {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L) :
    Continuous (herglotzPartialV L) := by
  let f : (ℝ × E × E × ℝ) → E → ℝ := fun p v ↦ L (p.1, p.2.1, v, p.2.2.2)
  have hf : ContDiff ℝ 1 (Function.uncurry f) :=
    hL.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
      (contDiff_snd.prodMk contDiff_fst.snd.snd.snd)))
  exact (hf.fderiv (contDiff_id.snd.snd.fst : ContDiff ℝ 0 fun p : ℝ × E × E × ℝ ↦ p.2.2.1)
    le_rfl).continuous

private theorem continuous_herglotzPartialZ {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L) :
    Continuous (herglotzPartialZ L) := by
  let f : (ℝ × E × E × ℝ) → ℝ → ℝ := fun p z ↦ L (p.1, p.2.1, p.2.2.1, z)
  have hf : ContDiff ℝ 1 (Function.uncurry f) :=
    hL.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
      (contDiff_fst.snd.snd.fst.prodMk contDiff_snd)))
  have hfd : Continuous (fun p : ℝ × E × E × ℝ ↦ fderiv ℝ (f p) p.2.2.2) :=
    (hf.fderiv (contDiff_id.snd.snd.snd : ContDiff ℝ 0 fun p : ℝ × E × E × ℝ ↦ p.2.2.2)
      le_rfl).continuous
  refine (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hfd |>.congr fun p ↦ ?_
  have hd : DifferentiableAt ℝ (f p) p.2.2.2 :=
    ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) p.2.2.2
  have heq := congrArg (fun φ : ℝ →L[ℝ] ℝ ↦ φ 1) hd.hasDerivAt.hasFDerivAt.fderiv
  change fderiv ℝ (f p) p.2.2.2 1 = deriv (f p) p.2.2.2
  exact heq.trans (by simp)

private theorem continuousOn_herglotzJet {q : ℝ → E} {z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hz : ContDiffOn ℝ 1 z (Icc a b)) :
    ContinuousOn (fun t ↦ (t, q t, derivWithin q (Icc a b) t, z t)) (Icc a b) :=
  continuousOn_id.prodMk (hq.continuousOn.prodMk
    ((hq.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).prodMk hz.continuousOn))

private theorem hasDerivWithinAt_herglotzIntegratingFactor {L : ℝ × E × E × ℝ → ℝ}
    {q : ℝ → E} {z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hz : ContDiffOn ℝ 1 z (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (herglotzIntegratingFactor L q z a b)
      (-herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) *
        herglotzIntegratingFactor L q z a b t)
      (Icc a b) t := by
  have hpz : ContinuousOn (fun s ↦ herglotzPartialZ L (s, q s, derivWithin q (Icc a b) s, z s))
      (Icc a b) := (continuous_herglotzPartialZ hL).comp_continuousOn
    (continuousOn_herglotzJet hab hq hz)
  have hI := ((hasDerivWithinAt_prim_Icc hpz ht).neg).exp
  refine hI.congr_deriv ?_
  simp only [Pi.neg_apply, herglotzIntegratingFactor_def, mul_comm]

private theorem hasDerivWithinAt_herglotzIntegratingFactor_inv {L : ℝ × E × E × ℝ → ℝ}
    {q : ℝ → E} {z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hz : ContDiffOn ℝ 1 z (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ (herglotzIntegratingFactor L q z a b s)⁻¹)
      (herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) *
        (herglotzIntegratingFactor L q z a b t)⁻¹)
      (Icc a b) t := by
  have hpz : ContinuousOn (fun s ↦ herglotzPartialZ L (s, q s, derivWithin q (Icc a b) s, z s))
      (Icc a b) := (continuous_herglotzPartialZ hL).comp_continuousOn
    (continuousOn_herglotzJet hab hq hz)
  have hI := (hasDerivWithinAt_prim_Icc hpz ht).exp
  have heq : (fun s ↦ (herglotzIntegratingFactor L q z a b s)⁻¹) =
      fun s ↦ Real.exp (∫ r in a..s, herglotzPartialZ L (r, q r, derivWithin q (Icc a b) r, z r)) :=
    funext fun s ↦ by rw [herglotzIntegratingFactor_def, ← Real.exp_neg, neg_neg]
  rw [heq]
  refine hI.congr_deriv ?_
  rw [herglotzIntegratingFactor_def, ← Real.exp_neg, neg_neg, mul_comm]

private theorem continuousOn_herglotzIntegratingFactor {L : ℝ × E × E × ℝ → ℝ}
    {q : ℝ → E} {z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hz : ContDiffOn ℝ 1 z (Icc a b)) :
    ContinuousOn (herglotzIntegratingFactor L q z a b) (Icc a b) :=
  fun _ ht ↦ (hasDerivWithinAt_herglotzIntegratingFactor hab hL hq hz ht).continuousWithinAt

private theorem continuousOn_herglotzIntegratingFactor_inv {L : ℝ × E × E × ℝ → ℝ}
    {q : ℝ → E} {z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hz : ContDiffOn ℝ 1 z (Icc a b)) :
    ContinuousOn (fun s ↦ (herglotzIntegratingFactor L q z a b s)⁻¹) (Icc a b) :=
  fun _ ht ↦ (hasDerivWithinAt_herglotzIntegratingFactor_inv hab hL hq hz ht).continuousWithinAt

end HerglotzRegularity

section HerglotzEulerLagrange

section LinearizedODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `herglotzLinearizedVariation` solves `IsHerglotzLinearizedODE` on `[a, b]`. -/
theorem isHerglotzLinearizedODE_herglotzLinearizedVariation {L : ℝ × E × E × ℝ → ℝ}
    {q η : ℝ → E} {z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hz : ContDiffOn ℝ 1 z (Icc a b))
    (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    IsHerglotzLinearizedODE L q z η (herglotzLinearizedVariation L q z η a b) a b := by
  have hu := uniqueDiffOn_Icc hab
  have hjet := continuousOn_herglotzJet hab hq hz
  have hμ := continuousOn_herglotzIntegratingFactor hab hL hq hz
  have hμinv := continuousOn_herglotzIntegratingFactor_inv hab hL hq hz
  have hg : ContinuousOn (fun s ↦ herglotzIntegratingFactor L q z a b s *
      (herglotzPartialQ L (s, q s, derivWithin q (Icc a b) s, z s) (η s) +
        herglotzPartialV L (s, q s, derivWithin q (Icc a b) s, z s)
          (derivWithin η (Icc a b) s))) (Icc a b) := by
    refine hμ.mul ?_
    exact (((continuous_herglotzPartialQ hL).comp_continuousOn hjet).clm_apply hη.continuousOn).add
      (((continuous_herglotzPartialV hL).comp_continuousOn hjet).clm_apply
        (hη.continuousOn_derivWithin hu le_rfl))
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (herglotzLinearizedVariation L q z η a b)
      (herglotzPartialQ L (t, q t, derivWithin q (Icc a b) t, z t) (η t) +
        herglotzPartialV L (t, q t, derivWithin q (Icc a b) t, z t)
          (derivWithin η (Icc a b) t) +
        herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) *
          herglotzLinearizedVariation L q z η a b t) (Icc a b) t := fun t ht ↦ by
    have hmul := (hasDerivWithinAt_herglotzIntegratingFactor_inv hab hL hq hz ht).mul
      (hasDerivWithinAt_prim_Icc hg ht)
    refine hmul.congr_deriv ?_
    have hinv : (herglotzIntegratingFactor L q z a b t)⁻¹ *
        herglotzIntegratingFactor L q z a b t = 1 :=
      inv_mul_cancel₀ (herglotzIntegratingFactor_pos L q z a b t).ne'
    simp only [herglotzLinearizedVariation]
    linear_combination (herglotzPartialQ L (t, q t, derivWithin q (Icc a b) t, z t) (η t) +
      herglotzPartialV L (t, q t, derivWithin q (Icc a b) t, z t)
        (derivWithin η (Icc a b) t)) * hinv
  have hrhs_cont : ContinuousOn (fun t ↦
      herglotzPartialQ L (t, q t, derivWithin q (Icc a b) t, z t) (η t) +
        herglotzPartialV L (t, q t, derivWithin q (Icc a b) t, z t)
          (derivWithin η (Icc a b) t) +
        herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) *
          herglotzLinearizedVariation L q z η a b t) (Icc a b) := by
    refine (((continuous_herglotzPartialQ hL).comp_continuousOn hjet).clm_apply
      hη.continuousOn).add (((continuous_herglotzPartialV hL).comp_continuousOn hjet).clm_apply
      (hη.continuousOn_derivWithin hu le_rfl)) |>.add ?_
    exact ((continuous_herglotzPartialZ hL).comp_continuousOn hjet).mul
      (hμinv.mul (contDiffOn_prim_Icc hab hg).continuousOn)
  refine ⟨(contDiffOn_one_iff_derivWithin hu).2 ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt,
    hrhs_cont.congr fun t ht ↦ (hderiv t ht).derivWithin (hu t ht)⟩,
    herglotzLinearizedVariation_left L q z η a b,
    fun t ht ↦ (hderiv t ht).derivWithin (hu t ht)⟩

/-- Uniqueness of solutions to `IsHerglotzLinearizedODE` on `Icc a b`. -/
theorem eqOn_herglotzLinearizedVariation_of_isHerglotzLinearizedODE {L : ℝ × E × E × ℝ → ℝ}
    {q η : ℝ → E} {z δz : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hz : ContDiffOn ℝ 1 z (Icc a b))
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hode : IsHerglotzLinearizedODE L q z η δz a b) :
    EqOn δz (herglotzLinearizedVariation L q z η a b) (Icc a b) := by
  intro t ht
  have hu := uniqueDiffOn_Icc hab
  have hjet := continuousOn_herglotzJet hab hq hz
  have hμ := continuousOn_herglotzIntegratingFactor hab hL hq hz
  have hg : ContinuousOn (fun s ↦ herglotzIntegratingFactor L q z a b s *
      (herglotzPartialQ L (s, q s, derivWithin q (Icc a b) s, z s) (η s) +
        herglotzPartialV L (s, q s, derivWithin q (Icc a b) s, z s)
          (derivWithin η (Icc a b) s))) (Icc a b) :=
    hμ.mul ((((continuous_herglotzPartialQ hL).comp_continuousOn hjet).clm_apply
      hη.continuousOn).add (((continuous_herglotzPartialV hL).comp_continuousOn hjet).clm_apply
      (hη.continuousOn_derivWithin hu le_rfl)))
  have hprod_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt
      (fun r ↦ herglotzIntegratingFactor L q z a b r * δz r)
      (herglotzIntegratingFactor L q z a b s *
        (herglotzPartialQ L (s, q s, derivWithin q (Icc a b) s, z s) (η s) +
          herglotzPartialV L (s, q s, derivWithin q (Icc a b) s, z s)
            (derivWithin η (Icc a b) s))) (Icc a b) s := fun s hs ↦ by
    have hδs : HasDerivWithinAt δz (derivWithin δz (Icc a b) s) (Icc a b) s :=
      (hode.1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
    have hmul := (hasDerivWithinAt_herglotzIntegratingFactor hab hL hq hz hs).mul hδs
    refine hmul.congr_deriv ?_
    rw [hode.2.2 s hs]
    ring
  have hint := intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hprod_deriv hg ht
  rw [hode.2.1, mul_zero, sub_zero] at hint
  have hμt : herglotzIntegratingFactor L q z a b t ≠ 0 :=
    (herglotzIntegratingFactor_pos L q z a b t).ne'
  rw [herglotzLinearizedVariation, hint, inv_mul_cancel_left₀ hμt]

/-- Equivalence between `IsHerglotzFirstVariationZero` and endpoint vanishing of any solution to
`IsHerglotzLinearizedODE`. -/
theorem isHerglotzFirstVariationZero_iff_forall_ode {L : ℝ × E × E × ℝ → ℝ} {q η : ℝ → E}
    {z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L) (hq : ContDiffOn ℝ 1 q (Icc a b))
    (hz : ContDiffOn ℝ 1 z (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    IsHerglotzFirstVariationZero L q z η a b ↔
      ∀ δz : ℝ → ℝ, IsHerglotzLinearizedODE L q z η δz a b → δz b = 0 := by
  refine ⟨fun h0 δz hode ↦ ?_, fun hall ↦ ?_⟩
  · rw [eqOn_herglotzLinearizedVariation_of_isHerglotzLinearizedODE hab hL hq hz hη hode
      (right_mem_Icc.2 hab.le)]
    rw [IsHerglotzFirstVariationZero, herglotzFirstVariation_def] at h0
    exact h0
  · rw [IsHerglotzFirstVariationZero, herglotzFirstVariation_def]
    exact hall _ (isHerglotzLinearizedODE_herglotzLinearizedVariation hab hL hq hz hη)

/-- Equivalence between `IsHerglotzFirstVariationZero` and existence of a solution to
`IsHerglotzLinearizedODE` vanishing at `b`. -/
theorem isHerglotzFirstVariationZero_iff_exists_ode {L : ℝ × E × E × ℝ → ℝ} {q η : ℝ → E}
    {z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L) (hq : ContDiffOn ℝ 1 q (Icc a b))
    (hz : ContDiffOn ℝ 1 z (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    IsHerglotzFirstVariationZero L q z η a b ↔
      ∃ δz : ℝ → ℝ, IsHerglotzLinearizedODE L q z η δz a b ∧ δz b = 0 :=
  ⟨fun h0 ↦ ⟨herglotzLinearizedVariation L q z η a b,
    isHerglotzLinearizedODE_herglotzLinearizedVariation hab hL hq hz hη, h0⟩,
    fun ⟨δz, hode, hδb⟩ ↦ by
      rw [IsHerglotzFirstVariationZero, herglotzFirstVariation_def,
        ← eqOn_herglotzLinearizedVariation_of_isHerglotzLinearizedODE hab hL hq hz hη hode
          (right_mem_Icc.2 hab.le)]
      exact hδb⟩

end LinearizedODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Herglotz–Euler–Lagrange Theorem (`C¹` formulation on a real Hilbert space).** For a `C¹`
action-dependent Lagrangian `L : ℝ × E × E × ℝ → ℝ` and `C¹` curves `q : ℝ → E`, `z : ℝ → ℝ` on
`[a, b]` (`a < b`), `q` is Herglotz critical on `[a, b]` if and only if the canonical momentum
`t ↦ ∂_v L(t, q(t), q'(t), z(t))` is differentiable within `Icc a b` at every `t ∈ Icc a b` and
satisfies `d/dt (∂_v L) = ∂_q L + (∂_z L) • ∂_v L`. -/
theorem isHerglotzCritical_iff_eulerLagrange {L : ℝ × E × E × ℝ → ℝ} {q : ℝ → E} {z : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L) (hq : ContDiffOn ℝ 1 q (Icc a b))
    (hz : ContDiffOn ℝ 1 z (Icc a b)) :
    IsHerglotzCritical L q z a b ↔ ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ herglotzPartialV L (s, q s, derivWithin q (Icc a b) s, z s))
        (herglotzPartialQ L (t, q t, derivWithin q (Icc a b) t, z t) +
          herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) •
            herglotzPartialV L (t, q t, derivWithin q (Icc a b) t, z t)) (Icc a b) t := by
  have hu := uniqueDiffOn_Icc hab
  have hjet := continuousOn_herglotzJet hab hq hz
  have hμ := continuousOn_herglotzIntegratingFactor hab hL hq hz
  let μ : ℝ → ℝ := herglotzIntegratingFactor L q z a b
  let pv : ℝ → E →L[ℝ] ℝ := fun t ↦ herglotzPartialV L (t, q t, derivWithin q (Icc a b) t, z t)
  let pq : ℝ → E →L[ℝ] ℝ := fun t ↦ herglotzPartialQ L (t, q t, derivWithin q (Icc a b) t, z t)
  let Q : ℝ → E →L[ℝ] ℝ := fun t ↦ ∫ s in a..t, μ s • pq s
  have hpv_cont : ContinuousOn pv (Icc a b) :=
    (continuous_herglotzPartialV hL).comp_continuousOn hjet
  have hpq_cont : ContinuousOn pq (Icc a b) :=
    (continuous_herglotzPartialQ hL).comp_continuousOn hjet
  have hμpq_cont : ContinuousOn (fun s ↦ μ s • pq s) (Icc a b) := hμ.smul hpq_cont
  have hQ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt Q (μ t • pq t) (Icc a b) t := fun t ht ↦
    hasDerivWithinAt_prim_Icc hμpq_cont ht
  have hQ_cont : ContinuousOn Q (Icc a b) := fun t ht ↦ (hQ_deriv t ht).continuousWithinAt
  have hμb_ne : (μ b)⁻¹ ≠ 0 := inv_ne_zero (herglotzIntegratingFactor_pos L q z a b b).ne'
  have hibp (η : ℝ → E) (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0) :
      herglotzFirstVariation L q z η a b =
        (μ b)⁻¹ * ∫ t in a..b, (μ t • pv t - Q t) (derivWithin η (Icc a b) t) := by
    have hη' := hη.continuousOn_derivWithin hu le_rfl
    have hQη : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ Q s (η s))
        (μ t * pq t (η t) + Q t (derivWithin η (Icc a b) t)) (Icc a b) t := fun t ht ↦ by
      have hηt : HasDerivWithinAt η (derivWithin η (Icc a b) t) (Icc a b) t :=
        (hη.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      simpa only [smul_apply, smul_eq_mul] using (hQ_deriv t ht).clm_apply hηt
    have hQη_cont : ContinuousOn (fun t ↦ μ t * pq t (η t) + Q t (derivWithin η (Icc a b) t))
        (Icc a b) :=
      (hμ.mul (hpq_cont.clm_apply hη.continuousOn)).add (hQ_cont.clm_apply hη')
    have hzero := intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hQη hQη_cont
      (right_mem_Icc.2 hab.le)
    rw [hηa, hηb, map_zero, map_zero, sub_self] at hzero
    have hint1 : IntervalIntegrable (fun t ↦ μ t * pq t (η t)) volume a b :=
      (hμ.mul (hpq_cont.clm_apply hη.continuousOn)).intervalIntegrable_of_Icc hab.le
    have hint2 : IntervalIntegrable (fun t ↦ Q t (derivWithin η (Icc a b) t)) volume a b :=
      (hQ_cont.clm_apply hη').intervalIntegrable_of_Icc hab.le
    have hint3 : IntervalIntegrable (fun t ↦ μ t * pv t (derivWithin η (Icc a b) t)) volume a b :=
      (hμ.mul (hpv_cont.clm_apply hη')).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_add hint1 hint2] at hzero
    rw [herglotzFirstVariation_def, herglotzLinearizedVariation]
    congr 1
    have h1 : (∫ s in a..b, μ s * (pq s (η s) + pv s (derivWithin η (Icc a b) s))) =
        (∫ s in a..b, μ s * pq s (η s)) + ∫ s in a..b, μ s * pv s (derivWithin η (Icc a b) s) := by
      rw [← intervalIntegral.integral_add hint1 hint3]
      exact intervalIntegral.integral_congr fun s _ ↦ mul_add _ _ _
    have h2 : (∫ t in a..b, (μ t • pv t - Q t) (derivWithin η (Icc a b) t)) =
        (∫ t in a..b, μ t * pv t (derivWithin η (Icc a b) t)) -
          ∫ t in a..b, Q t (derivWithin η (Icc a b) t) := by
      rw [← intervalIntegral.integral_sub hint3 hint2]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [h1, h2]
    linarith
  let f : ℝ → E := fun t ↦ (InnerProductSpace.toDual ℝ E).symm (μ t • pv t - Q t)
  have hf_cont : ContinuousOn f (Icc a b) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      ((hμ.smul hpv_cont).sub hQ_cont)
  have hf_inner : ∀ (η : ℝ → E) (t : ℝ),
      ⟪f t, derivWithin η (Icc a b) t⟫_ℝ = (μ t • pv t - Q t) (derivWithin η (Icc a b) t) := by
    intro η t
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]
  have hcrit_const : IsHerglotzCritical L q z a b ↔ ∃ c : E →L[ℝ] ℝ,
      ∀ t ∈ Icc a b, μ t • pv t = c + Q t := by
    have h1 : IsHerglotzCritical L q z a b ↔ ∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc a b) →
        η a = 0 → η b = 0 → ∫ t in a..b, ⟪f t, derivWithin η (Icc a b) t⟫_ℝ = 0 := by
      refine forall₄_congr fun η hη hηa hηb ↦ ?_
      rw [IsHerglotzFirstVariationZero, hibp η hη hηa hηb, mul_eq_zero, or_iff_right hμb_ne]
      exact Eq.congr_left (intervalIntegral.integral_congr fun t _ ↦ (hf_inner η t).symm)
    rw [h1, du_bois_reymond_exists_const_iff hab hf_cont]
    refine ⟨fun ⟨c₀, hc₀⟩ ↦ ⟨InnerProductSpace.toDual ℝ E c₀, fun t ht ↦ ?_⟩,
      fun ⟨c, hc⟩ ↦ ⟨(InnerProductSpace.toDual ℝ E).symm c, fun t ht ↦ ?_⟩⟩
    · have hft := congrArg (InnerProductSpace.toDual ℝ E) (hc₀ t ht)
      simp only [f, LinearIsometryEquiv.apply_symm_apply] at hft
      exact eq_add_of_sub_eq hft
    · simp only [f, hc t ht, add_sub_cancel_right]
  rw [hcrit_const]
  constructor
  · rintro ⟨c, hc⟩ t ht
    have hμinv_d := hasDerivWithinAt_herglotzIntegratingFactor_inv hab hL hq hz ht
    have hcQ_d : HasDerivWithinAt (fun s ↦ c + Q s) (μ t • pq t) (Icc a b) t :=
      (hQ_deriv t ht).const_add c
    have hsmul := hμinv_d.smul hcQ_d
    have heq : (fun s ↦ (μ s)⁻¹ • (c + Q s)) =ᶠ[𝓝[Icc a b] t] pv :=
      eventually_nhdsWithin_of_forall fun s hs ↦ by
        change (μ s)⁻¹ • (c + Q s) = pv s
        rw [← hc s hs, inv_smul_smul₀ (herglotzIntegratingFactor_pos L q z a b s).ne']
    have heq_t : (μ t)⁻¹ • (c + Q t) = pv t := by
      rw [← hc t ht, inv_smul_smul₀ (herglotzIntegratingFactor_pos L q z a b t).ne']
    refine (hsmul.congr_of_eventuallyEq heq.symm heq_t.symm).congr_deriv ?_
    have hinv_t : (herglotzIntegratingFactor L q z a b t)⁻¹ *
        herglotzIntegratingFactor L q z a b t = 1 :=
      inv_mul_cancel₀ (herglotzIntegratingFactor_pos L q z a b t).ne'
    have h1 : (herglotzIntegratingFactor L q z a b t)⁻¹ • μ t • pq t = pq t := by
      rw [smul_smul]; exact (hinv_t ▸ one_smul _ _)
    have h2 : (herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) *
        (herglotzIntegratingFactor L q z a b t)⁻¹) • (c + Q t) =
        herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) • pv t := by
      rw [← hc t ht, mul_smul]
      dsimp only [μ]
      rw [smul_smul (herglotzIntegratingFactor L q z a b t)⁻¹
        (herglotzIntegratingFactor L q z a b t) (pv t), hinv_t, one_smul]
    change (herglotzIntegratingFactor L q z a b t)⁻¹ • μ t • pq t +
        (herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) *
          (herglotzIntegratingFactor L q z a b t)⁻¹) • (c + Q t) = _
    rw [h1, h2, add_comm]
  · intro hEL
    refine ⟨μ a • pv a, fun t ht ↦ ?_⟩
    have hdiff_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt (fun r ↦ μ r • pv r - Q r) 0 (Icc a b) s :=
      fun s hs ↦ by
        have hμs := hasDerivWithinAt_herglotzIntegratingFactor hab hL hq hz hs
        have hsmul := hμs.smul (hEL s hs)
        have hsub := hsmul.sub (hQ_deriv s hs)
        refine hsub.congr_deriv ?_
        have hcancel : μ s • (herglotzPartialZ L (s, q s, derivWithin q (Icc a b) s, z s) • pv s) +
            (-herglotzPartialZ L (s, q s, derivWithin q (Icc a b) s, z s) * μ s) • pv s = 0 := by
          rw [smul_smul, ← add_smul, mul_comm (μ s), neg_mul, add_neg_cancel, zero_smul]
        dsimp only [μ, pq, pv] at hcancel ⊢
        rw [smul_add, add_assoc, hcancel, add_zero, sub_self]
    have h0 := intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hdiff_deriv
      continuousOn_const ht
    rw [intervalIntegral.integral_zero] at h0
    have ha_eq : μ a • pv a - Q a = μ a • pv a := by
      simp [Q, intervalIntegral.integral_same]
    rw [ha_eq, eq_comm, sub_eq_zero] at h0
    exact eq_add_of_sub_eq h0

/-- `C¹` regularity of the canonical momentum `t ↦ ∂_v L(t, q(t), q'(t), z(t))` along any
Herglotz-critical curve `(q, z)`. -/
theorem contDiffOn_herglotz_momentum_of_isHerglotzCritical {L : ℝ × E × E × ℝ → ℝ}
    {q : ℝ → E} {z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hz : ContDiffOn ℝ 1 z (Icc a b))
    (hcrit : IsHerglotzCritical L q z a b) :
    ContDiffOn ℝ 1 (fun t ↦ herglotzPartialV L (t, q t, derivWithin q (Icc a b) t, z t))
      (Icc a b) := by
  have hEL := (isHerglotzCritical_iff_eulerLagrange hab hL hq hz).1 hcrit
  have hu := uniqueDiffOn_Icc hab
  have hjet := continuousOn_herglotzJet hab hq hz
  have hrhs : ContinuousOn (fun t ↦
      herglotzPartialQ L (t, q t, derivWithin q (Icc a b) t, z t) +
        herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) •
          herglotzPartialV L (t, q t, derivWithin q (Icc a b) t, z t)) (Icc a b) :=
    ((continuous_herglotzPartialQ hL).comp_continuousOn hjet).add
      (((continuous_herglotzPartialZ hL).comp_continuousOn hjet).smul
        ((continuous_herglotzPartialV hL).comp_continuousOn hjet))
  exact (contDiffOn_one_iff_derivWithin hu).2 ⟨fun t ht ↦ (hEL t ht).differentiableWithinAt,
    hrhs.congr fun t ht ↦ (hEL t ht).derivWithin (hu t ht)⟩

end HerglotzEulerLagrange

section HerglotzFamilies

private theorem deriv_herglotz_family_slice {Z : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {F F' : ℝ → ℝ → ℝ}
    {a b δ : ℝ} (hδ : 0 < δ)
    (hZ : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (uncurry Z) (0, t))
    (hF_cont : ∀ s ∈ Icc (-δ) δ, ContinuousOn (F s) (Icc a b))
    (hF_deriv : ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ, HasDerivAt (fun r ↦ F r t) (F' s t) s)
    (hF'_cont : ContinuousOn F'.uncurry (Icc (-δ) δ ×ˢ Icc a b))
    (hZ_int_eq : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, Z s t = z a + ∫ r in a..t, F s r) :
    ∀ t ∈ Icc a b, deriv (fun s ↦ Z s t) 0 = ∫ r in a..t, F' 0 r := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cont.norm
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨neg_nonpos.2 hδ.le, hδ.le⟩
  have hFs_meas : ∀ s ∈ Icc (-δ) δ, AEStronglyMeasurable (F s) (volume.restrict (Ι a t)) :=
    fun s hs ↦ by
      have hint : IntervalIntegrable (F s) volume a t :=
        ((hF_cont s hs).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      simpa only [uIoc_of_le ht.1] using hint.1.aestronglyMeasurable
  have hF0_int : IntervalIntegrable (F 0) volume a t :=
    ((hF_cont 0 h0).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Ι a t)) := by
    have hint : IntervalIntegrable (F' 0) volume a t :=
      (hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦
        ⟨h0, Icc_subset_Icc_right ht.2 hr⟩).intervalIntegrable_of_Icc ht.1
    simpa only [uIoc_of_le ht.1] using hint.1.aestronglyMeasurable
  have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Icc (-δ) δ) (bound := fun _ ↦ M)
    (Icc_mem_nhds (neg_lt_zero.2 hδ) hδ)
    (by
      filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hδ) hδ] with s hs
      exact hFs_meas s hs)
    hF0_int hF'0_meas
    (by
      filter_upwards with r hr s hs
      rw [uIoc_of_le ht.1] at hr
      exact hM (mem_image_of_mem (fun x : ℝ × ℝ ↦ ‖F'.uncurry x‖)
        (mk_mem_prod hs (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hr)))))
    intervalIntegrable_const
    (by
      filter_upwards with r hr s hs
      rw [uIoc_of_le ht.1] at hr
      exact hF_deriv r (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hr)) s hs)).2
  have hev : (fun s ↦ Z s t) =ᶠ[𝓝 0] fun s ↦ z a + ∫ r in a..t, F s r := by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hδ) hδ] with s hs
    exact hZ_int_eq s hs t ht
  have hZ_d : HasDerivAt (fun s ↦ Z s t) (fderiv ℝ (uncurry Z) (0, t) (1, 0)) 0 := by
    simpa only [Function.comp_def, uncurry_apply_pair] using
      ((hZ t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_prodMk_left (0 : ℝ) t)
  rw [hZ_d.deriv]
  exact hZ_d.unique ((hdom.const_add (z a)).congr_of_eventuallyEq hev)

private theorem hasFDerivAt_herglotz_tuple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 1 L) (p : ℝ × E × E × ℝ) :
    HasFDerivAt (fun x : E × E × ℝ ↦ L (p.1, x.1, x.2.1, x.2.2))
      ((herglotzPartialQ L p).comp (fst ℝ E (E × ℝ)) +
        ((herglotzPartialV L p).comp ((fst ℝ E ℝ).comp (snd ℝ E (E × ℝ))) +
          (herglotzPartialZ L p • ContinuousLinearMap.id ℝ ℝ).comp
            ((snd ℝ E ℝ).comp (snd ℝ E (E × ℝ)))))
      (p.2.1, p.2.2.1, p.2.2.2) := by
  have hd : DifferentiableAt ℝ (fun x : E × E × ℝ ↦ L (p.1, x.1, x.2.1, x.2.2))
      (p.2.1, p.2.2.1, p.2.2.2) :=
    ((hL.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) _
  have hfd := hd.hasFDerivAt
  have hq0 (δq : E) : fderiv ℝ (fun x : E × E × ℝ ↦ L (p.1, x.1, x.2.1, x.2.2))
      (p.2.1, p.2.2.1, p.2.2.2) (δq, 0, 0) = herglotzPartialQ L p δq := by
    have hg : HasFDerivAt (fun q : E ↦ (q, p.2.2.1, p.2.2.2))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E × ℝ)) p.2.1 :=
      (hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const (p.2.2.1, p.2.2.2) p.2.1)
    have hcomp := hfd.comp p.2.1 hg
    have hf := hcomp.fderiv
    change fderiv ℝ (fun q : E ↦ L (p.1, q, p.2.2.1, p.2.2.2)) p.2.1 = _ at hf
    rw [herglotzPartialQ, hf]
    rfl
  have hv0 (δv : E) : fderiv ℝ (fun x : E × E × ℝ ↦ L (p.1, x.1, x.2.1, x.2.2))
      (p.2.1, p.2.2.1, p.2.2.2) (0, δv, 0) = herglotzPartialV L p δv := by
    have hg : HasFDerivAt (fun v : E ↦ (p.2.1, v, p.2.2.2))
        ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))) p.2.2.1 :=
      (hasFDerivAt_const p.2.1 p.2.2.1).prodMk
        ((hasFDerivAt_id p.2.2.1).prodMk (hasFDerivAt_const p.2.2.2 p.2.2.1))
    have hcomp := hfd.comp p.2.2.1 hg
    have hf := hcomp.fderiv
    change fderiv ℝ (fun v : E ↦ L (p.1, p.2.1, v, p.2.2.2)) p.2.2.1 = _ at hf
    rw [herglotzPartialV, hf]
    rfl
  have hz1 : fderiv ℝ (fun x : E × E × ℝ ↦ L (p.1, x.1, x.2.1, x.2.2))
      (p.2.1, p.2.2.1, p.2.2.2) (0, 0, 1) = herglotzPartialZ L p := by
    have hg : HasFDerivAt (fun z : ℝ ↦ (p.2.1, p.2.2.1, z))
        ((0 : ℝ →L[ℝ] E).prod ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ))) p.2.2.2 :=
      (hasFDerivAt_const p.2.1 p.2.2.2).prodMk
        ((hasFDerivAt_const p.2.2.1 p.2.2.2).prodMk (hasFDerivAt_id p.2.2.2))
    have hcomp := hfd.comp p.2.2.2 hg
    have hf := hcomp.fderiv
    change fderiv ℝ (fun z : ℝ ↦ L (p.1, p.2.1, p.2.2.1, z)) p.2.2.2 = _ at hf
    have hd : DifferentiableAt ℝ (fun z : ℝ ↦ L (p.1, p.2.1, p.2.2.1, z)) p.2.2.2 :=
      hcomp.differentiableAt
    have heq := congrArg (fun φ : ℝ →L[ℝ] ℝ ↦ φ 1)
      (hd.hasDerivAt.hasFDerivAt.fderiv.symm.trans hf)
    simpa [herglotzPartialZ] using heq.symm
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun ⟨δq, δv, δz⟩ ↦ ?_)
  have hsplit : (δq, δv, δz) = (δq, (0 : E), (0 : ℝ)) + ((0 : E), δv, (0 : ℝ)) +
      δz • ((0 : E), (0 : E), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_add, map_smul, hq0, hv0, hz1]
  simp [smul_eq_mul, add_assoc, mul_comm]

private def herglotzFamF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E × ℝ → ℝ) (Q : ℝ → ℝ → E) (Z : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  L (t, Q s t, fderiv ℝ (uncurry Q) (s, t) (0, 1), Z s t)

private def herglotzFamF' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E × ℝ → ℝ) (Q : ℝ → ℝ → E) (Z : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  herglotzPartialQ L (t, Q s t, fderiv ℝ (uncurry Q) (s, t) (0, 1), Z s t)
      (fderiv ℝ (uncurry Q) (s, t) (1, 0)) +
    herglotzPartialV L (t, Q s t, fderiv ℝ (uncurry Q) (s, t) (0, 1), Z s t)
      (fderiv ℝ (fderiv ℝ (uncurry Q)) (s, t) (1, 0) (0, 1)) +
    herglotzPartialZ L (t, Q s t, fderiv ℝ (uncurry Q) (s, t) (0, 1), Z s t) *
      fderiv ℝ (uncurry Z) (s, t) (1, 0)

private theorem hasDerivAt_herglotzFamF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} {Q : ℝ → ℝ → E} {Z : ℝ → ℝ → ℝ} {a b δ : ℝ}
    (hL : ContDiff ℝ 1 L)
    (hQtube : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, ContDiffAt ℝ 2 (uncurry Q) (s, t))
    (hZtube : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (uncurry Z) (s, t)) :
    ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ,
      HasDerivAt (fun r ↦ herglotzFamF L Q Z r t) (herglotzFamF' L Q Z s t) s := by
  intro t ht s hs
  have hQt := hQtube s hs t ht
  have hZt := hZtube s hs t ht
  have hQs : HasDerivAt (fun r ↦ Q r t) (fderiv ℝ (uncurry Q) (s, t) (1, 0)) s := by
    simpa only [Function.comp_def, uncurry_apply_pair] using
      (hQt.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_prodMk_left s t)
  have hQ's : HasDerivAt (fun r ↦ fderiv ℝ (uncurry Q) (r, t) (0, 1))
      (fderiv ℝ (fderiv ℝ (uncurry Q)) (s, t) (1, 0) (0, 1)) s :=
    hasDerivAt_fderiv_apply_fst
      ((hQt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero) ((0 : ℝ), (1 : ℝ))
  have hZs : HasDerivAt (fun r ↦ Z r t) (fderiv ℝ (uncurry Z) (s, t) (1, 0)) s := by
    simpa only [Function.comp_def, uncurry_apply_pair] using
      (hZt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_prodMk_left s t)
  have htri : HasDerivAt (fun r ↦ (Q r t, fderiv ℝ (uncurry Q) (r, t) (0, 1), Z r t))
      (fderiv ℝ (uncurry Q) (s, t) (1, 0),
        fderiv ℝ (fderiv ℝ (uncurry Q)) (s, t) (1, 0) (0, 1),
        fderiv ℝ (uncurry Z) (s, t) (1, 0)) s :=
    hQs.prodMk (hQ's.prodMk hZs)
  have hcomp := (hasFDerivAt_herglotz_tuple hL
    (t, Q s t, fderiv ℝ (uncurry Q) (s, t) (0, 1), Z s t)).comp_hasDerivAt s htri
  refine hcomp.congr_deriv ?_
  change herglotzPartialQ L (t, Q s t, fderiv ℝ (uncurry Q) (s, t) (0, 1), Z s t)
        (fderiv ℝ (uncurry Q) (s, t) (1, 0)) +
      (herglotzPartialV L (t, Q s t, fderiv ℝ (uncurry Q) (s, t) (0, 1), Z s t)
        (fderiv ℝ (fderiv ℝ (uncurry Q)) (s, t) (1, 0) (0, 1)) +
      herglotzPartialZ L (t, Q s t, fderiv ℝ (uncurry Q) (s, t) (0, 1), Z s t) *
        fderiv ℝ (uncurry Z) (s, t) (1, 0)) = herglotzFamF' L Q Z s t
  dsimp only [herglotzFamF']
  ring

private theorem continuousOn_herglotzFamF' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} {Q : ℝ → ℝ → E} {Z : ℝ → ℝ → ℝ} {a b δ : ℝ}
    (hL : ContDiff ℝ 1 L)
    (hQtube : ∀ p ∈ Icc (-δ) δ ×ˢ Icc a b, ContDiffAt ℝ 2 (uncurry Q) p)
    (hZtube : ∀ p ∈ Icc (-δ) δ ×ˢ Icc a b, ContDiffAt ℝ 1 (uncurry Z) p) :
    ContinuousOn (herglotzFamF' L Q Z).uncurry (Icc (-δ) δ ×ˢ Icc a b) := by
  have hQ_cont : ContinuousOn (uncurry Q) (Icc (-δ) δ ×ˢ Icc a b) := fun p hp ↦
    (hQtube p hp).continuousAt.continuousWithinAt
  have hQ'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry Q) p (0, 1))
      (Icc (-δ) δ ×ˢ Icc a b) := fun p hp ↦
    ((hQtube p hp).fderiv_right (m := 1) le_rfl |>.clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hZ_cont : ContinuousOn (uncurry Z) (Icc (-δ) δ ×ˢ Icc a b) := fun p hp ↦
    (hZtube p hp).continuousAt.continuousWithinAt
  have hdQ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry Q) p (1, 0))
      (Icc (-δ) δ ×ˢ Icc a b) := fun p hp ↦
    ((hQtube p hp).fderiv_right (m := 1) le_rfl |>.clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hddQ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry Q)) p (1, 0) (0, 1))
      (Icc (-δ) δ ×ˢ Icc a b) := fun p hp ↦ by
    have h2 := ((hQtube p hp).fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl
    exact ((h2.clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hdZ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry Z) p (1, 0))
      (Icc (-δ) δ ×ˢ Icc a b) := fun p hp ↦
    ((hZtube p hp).fderiv_right (m := 0) le_rfl |>.clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hjetp : ContinuousOn
      (fun p : ℝ × ℝ ↦ (p.2, Q p.1 p.2, fderiv ℝ (uncurry Q) p (0, 1), Z p.1 p.2))
      (Icc (-δ) δ ×ˢ Icc a b) :=
    continuousOn_snd.prodMk (hQ_cont.prodMk (hQ'_cont.prodMk hZ_cont))
  exact ((((continuous_herglotzPartialQ hL).comp_continuousOn hjetp).clm_apply hdQ_cont).add
    (((continuous_herglotzPartialV hL).comp_continuousOn hjetp).clm_apply hddQ_cont)).add
    (((continuous_herglotzPartialZ hL).comp_continuousOn hjetp).mul hdZ_cont)

private theorem hasDerivAt_herglotzFam_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} {Q : ℝ → ℝ → E} {Z : ℝ → ℝ → ℝ}
    {q : ℝ → E} {z : ℝ → ℝ} {a b δ : ℝ} (hab : a < b) (hδpos : 0 < δ) (hL : ContDiff ℝ 1 L)
    (hZ : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (uncurry Z) (0, t))
    (hQtube : ∀ p ∈ Icc (-δ) δ ×ˢ Icc a b, ContDiffAt ℝ 2 (uncurry Q) p)
    (hZtube : ∀ p ∈ Icc (-δ) δ ×ˢ Icc a b, ContDiffAt ℝ 1 (uncurry Z) p)
    (hδprop : ∀ s ∈ Icc (-δ) δ, IsHerglotzTrajectory L (Q s) (Z s) a b ∧
      Q s a = q a ∧ Q s b = q b ∧ Z s a = z a) :
    ∀ t ∈ Icc a b, deriv (fun s ↦ Z s t) 0 = ∫ r in a..t, herglotzFamF' L Q Z 0 r := by
  have hQ_deriv_t : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
      derivWithin (Q s) (Icc a b) t = fderiv ℝ (uncurry Q) (s, t) (0, 1) := fun s hs t ht ↦ by
    have hd : HasDerivAt (Q s) (fderiv ℝ (uncurry Q) (s, t) (0, 1)) t :=
      hasDerivAt_slice_right ((hQtube (s, t) ⟨hs, ht⟩).differentiableAt two_ne_zero)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
  have hF_deriv := hasDerivAt_herglotzFamF hL (fun s hs t ht ↦ hQtube (s, t) ⟨hs, ht⟩)
    (fun s hs t ht ↦ hZtube (s, t) ⟨hs, ht⟩)
  have hF'_cont := continuousOn_herglotzFamF' hL hQtube hZtube
  have hF_cont : ∀ s ∈ Icc (-δ) δ, ContinuousOn (herglotzFamF L Q Z s) (Icc a b) := fun s hs ↦ by
    have hQ_s : ContinuousOn (fun r ↦ Q s r) (Icc a b) := fun r hr ↦
      ((hQtube (s, r) ⟨hs, hr⟩).continuousAt.comp_continuousWithinAt
        (continuous_const.prodMk continuous_id :
          Continuous fun x : ℝ ↦ (s, x)).continuousWithinAt)
    have hQ'_s : ContinuousOn (fun r ↦ fderiv ℝ (uncurry Q) (s, r) (0, 1)) (Icc a b) :=
      fun r hr ↦ (((hQtube (s, r) ⟨hs, hr⟩).fderiv_right (m := 1) le_rfl |>.clm_apply
        contDiffAt_const).continuousAt.comp_continuousWithinAt
        (continuous_const.prodMk continuous_id :
          Continuous fun x : ℝ ↦ (s, x)).continuousWithinAt)
    exact hL.continuous.comp_continuousOn (continuousOn_id.prodMk
      (hQ_s.prodMk (hQ'_s.prodMk (hδprop s hs).1.1.continuousOn)))
  have hZ_int_eq : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
      Z s t = z a + ∫ r in a..t, herglotzFamF L Q Z s r := by
    intro s hs t ht
    have htr := (hδprop s hs).1
    have hZs_d : ∀ r ∈ Icc a b, HasDerivWithinAt (Z s) (herglotzFamF L Q Z s r) (Icc a b) r :=
      fun r hr ↦ by
        have hdr := (htr.1.differentiableOn one_ne_zero r hr).hasDerivWithinAt
        rw [htr.2 r hr, hQ_deriv_t s hs r hr] at hdr
        exact hdr
    have hint := intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hZs_d (hF_cont s hs) ht
    rw [(hδprop s hs).2.2.2] at hint
    linarith
  exact deriv_herglotz_family_slice hδpos hZ hF_cont hF_deriv hF'_cont hZ_int_eq

/-- **First variation of a `C²` Herglotz curve family.** If `(Q s, Z s)` solves
`IsHerglotzTrajectory L (Q s) (Z s) a b` for `s` near `0`, with `Q` `C²` and `Z` `C¹` near
`{0} × [a, b]`, fixed endpoints `Q s a = q a`, `Q s b = q b`, and fixed initial action
`Z s a = z a`, then `s ↦ Z s b` is differentiable at `s = 0` with derivative
`herglotzFirstVariation L q z (fun t ↦ deriv (fun s ↦ Q s t) 0) a b`. -/
theorem hasDerivAt_herglotz_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} {Q : ℝ → ℝ → E} {Z : ℝ → ℝ → ℝ}
    {q : ℝ → E} {z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L)
    (hQ : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 (uncurry Q) (0, t))
    (hZ : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (uncurry Z) (0, t))
    (hQ0 : EqOn (Q 0) q (Icc a b)) (hZ0 : EqOn (Z 0) z (Icc a b))
    (hZ_traj : ∀ᶠ s in 𝓝 0, IsHerglotzTrajectory L (Q s) (Z s) a b)
    (hQa : ∀ᶠ s in 𝓝 0, Q s a = q a) (hQb : ∀ᶠ s in 𝓝 0, Q s b = q b)
    (hZa : ∀ᶠ s in 𝓝 0, Z s a = z a) :
    HasDerivAt (fun s ↦ Z s b)
      (herglotzFirstVariation L q z (fun t ↦ deriv (fun s ↦ Q s t) 0) a b) 0 := by
  let η : ℝ → E := fun t ↦ deriv (fun s ↦ Q s t) 0
  let δz : ℝ → ℝ := fun t ↦ deriv (fun s ↦ Z s t) 0
  have hQo : IsOpen {p : ℝ × ℝ | ContDiffAt ℝ 2 (uncurry Q) p} :=
    isOpen_iff_mem_nhds.2 fun p hp ↦ hp.eventually (by simp)
  have hZo : IsOpen {p : ℝ × ℝ | ContDiffAt ℝ 1 (uncurry Z) p} :=
    isOpen_iff_mem_nhds.2 fun p hp ↦ hp.eventually (by simp)
  obtain ⟨U₁, V₁, hU₁o, _, h0U₁, hV₁, hUV₁⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc hQo (by rintro ⟨s, t⟩ ⟨hs, ht⟩; obtain rfl : s = 0 := hs; exact hQ t ht)
  obtain ⟨U₂, V₂, hU₂o, _, h0U₂, hV₂, hUV₂⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc hZo (by rintro ⟨s, t⟩ ⟨hs, ht⟩; obtain rfl : s = 0 := hs; exact hZ t ht)
  obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (IsOpen.mem_nhds (hU₁o.inter hU₂o) ⟨h0U₁ rfl, h0U₂ rfl⟩)
      (hZ_traj.and (hQa.and (hQb.and hZa))))
  obtain ⟨δ, hδpos, hδU, hδprop⟩ : ∃ δ > 0, (Icc (-δ) δ ⊆ U₁ ∩ U₂) ∧
      ∀ s ∈ Icc (-δ) δ, IsHerglotzTrajectory L (Q s) (Z s) a b ∧
        Q s a = q a ∧ Q s b = q b ∧ Z s a = z a := by
    refine ⟨r / 2, half_pos hrpos, ?_, ?_⟩
    · exact fun s hs ↦ (hr (Metric.mem_ball.2 (by
        simpa only [Real.dist_eq, sub_zero] using (abs_le.2 hs).trans_lt (half_lt_self hrpos)))).1
    · exact fun s hs ↦ (hr (Metric.mem_ball.2 (by
        simpa only [Real.dist_eq, sub_zero] using (abs_le.2 hs).trans_lt (half_lt_self hrpos)))).2
  have hQtube : ∀ p ∈ Icc (-δ) δ ×ˢ Icc a b, ContDiffAt ℝ 2 (uncurry Q) p := fun p hp ↦
    hUV₁ ⟨(hδU hp.1).1, hV₁ hp.2⟩
  have hZtube : ∀ p ∈ Icc (-δ) δ ×ˢ Icc a b, ContDiffAt ℝ 1 (uncurry Z) p := fun p hp ↦
    hUV₂ ⟨(hδU hp.1).2, hV₂ hp.2⟩
  have hδz_eq : ∀ t ∈ Icc a b, δz t = ∫ r in a..t, herglotzFamF' L Q Z 0 r :=
    hasDerivAt_herglotzFam_slice hab hδpos hL hZ hQtube hZtube hδprop
  have hF'_cont : ContinuousOn (herglotzFamF' L Q Z).uncurry (Icc (-δ) δ ×ˢ Icc a b) :=
    continuousOn_herglotzFamF' hL hQtube hZtube
  have hq_c1 : ContDiffOn ℝ 1 q (Icc a b) := by
    have hq0 : ContDiffOn ℝ 1 (Q 0) (Icc a b) := fun t ht ↦
      ((hQ t ht |>.of_le one_le_two).comp t
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    exact hq0.congr hQ0.symm
  have hz_c1 : ContDiffOn ℝ 1 z (Icc a b) := by
    have hz0 : ContDiffOn ℝ 1 (Z 0) (Icc a b) := fun t ht ↦
      ((hZ t ht).comp t (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    exact hz0.congr hZ0.symm
  have hη_c1 : ContDiffOn ℝ 1 η (Icc a b) := by
    have hη_eq : EqOn η (fun t ↦ fderiv ℝ (uncurry Q) (0, t) (1, 0)) (Icc a b) := fun t ht ↦ by
      have hd : HasDerivAt (fun s ↦ Q s t) (fderiv ℝ (uncurry Q) (0, t) (1, 0)) 0 := by
        simpa only [Function.comp_def, uncurry_apply_pair] using
          ((hQ t ht).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt 0
            (hasDerivAt_prodMk_left (0 : ℝ) t)
      exact hd.deriv
    have hf_c1 : ContDiffOn ℝ 1 (fun t ↦ fderiv ℝ (uncurry Q) (0, t) (1, 0)) (Icc a b) :=
      fun t ht ↦
        (((hQ t ht).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).comp
          t (contDiffAt_const.prodMk contDiffAt_id) |>.contDiffWithinAt
    exact hf_c1.congr hη_eq
  have hq'_eq : ∀ t ∈ Icc a b,
      derivWithin q (Icc a b) t = fderiv ℝ (uncurry Q) (0, t) (0, 1) := fun t ht ↦ by
    have hd : HasDerivAt (Q 0) (fderiv ℝ (uncurry Q) (0, t) (0, 1)) t :=
      hasDerivAt_slice_right ((hQ t ht).differentiableAt two_ne_zero)
    have hq0d := hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
    rw [← hq0d]
    exact Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hQ0.symm)
      (hQ0 ht).symm
  have hη'_eq : ∀ t ∈ Icc a b,
      derivWithin η (Icc a b) t = fderiv ℝ (fderiv ℝ (uncurry Q)) (0, t) (1, 0) (0, 1) :=
    fun t ht ↦ by
      have hQt : ContDiffAt ℝ 2 (uncurry Q) (0, t) := hQ t ht
      have hQt' : ContDiffAt ℝ (1 + 1) (uncurry Q) (0, t) := hQt
      have hη_at : ContDiffAt ℝ 1 η t := by
        simpa only [η, uncurry_apply_pair] using contDiffAt_deriv_slice_left hQt'
      have hd : HasDerivAt η (fderiv ℝ (fderiv ℝ (uncurry Q)) (0, t) (1, 0) (0, 1)) t := by
        rw [← deriv_deriv_slice_left hQt (by simp)]
        exact (hη_at.differentiableAt one_ne_zero).hasDerivAt
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
  have hδz'_eq : ∀ t ∈ Icc a b, herglotzFamF' L Q Z 0 t =
      herglotzPartialQ L (t, q t, derivWithin q (Icc a b) t, z t) (η t) +
        herglotzPartialV L (t, q t, derivWithin q (Icc a b) t, z t)
          (derivWithin η (Icc a b) t) +
        herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) * δz t := fun t ht ↦ by
    have hdQ : HasDerivAt (fun s ↦ Q s t) (fderiv ℝ (uncurry Q) (0, t) (1, 0)) 0 := by
      simpa only [Function.comp_def, uncurry_apply_pair] using
        ((hQ t ht).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_prodMk_left (0 : ℝ) t)
    have hdZ : HasDerivAt (fun s ↦ Z s t) (fderiv ℝ (uncurry Z) (0, t) (1, 0)) 0 := by
      simpa only [Function.comp_def, uncurry_apply_pair] using
        ((hZ t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_prodMk_left (0 : ℝ) t)
    have hηt : η t = fderiv ℝ (uncurry Q) (0, t) (1, 0) := hdQ.deriv
    have hδzt : δz t = fderiv ℝ (uncurry Z) (0, t) (1, 0) := hdZ.deriv
    simp only [herglotzFamF', hQ0 ht, hZ0 ht, hq'_eq t ht, hη'_eq t ht, ← hηt, ← hδzt]
  have hF'0_cont : ContinuousOn (herglotzFamF' L Q Z 0) (Icc a b) :=
    hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦
      ⟨⟨neg_nonpos.2 hδpos.le, hδpos.le⟩, hr⟩
  have hδz_ode : IsHerglotzLinearizedODE L q z η δz a b := by
    refine ⟨(contDiffOn_prim_Icc hab hF'0_cont).congr hδz_eq, ?_, fun t ht ↦ ?_⟩
    · rw [hδz_eq a (left_mem_Icc.2 hab.le), intervalIntegral.integral_same]
    · rw [Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hδz_eq)
        (hδz_eq t ht), derivWithin_prim_Icc hab hF'0_cont ht, hδz'_eq t ht]
  have hδzb : δz b = herglotzFirstVariation L q z η a b :=
    eqOn_herglotzLinearizedVariation_of_isHerglotzLinearizedODE hab hL hq_c1 hz_c1 hη_c1 hδz_ode
      (right_mem_Icc.2 hab.le)
  have hZb_d : HasDerivAt (fun s ↦ Z s b) (fderiv ℝ (uncurry Z) (0, b) (1, 0)) 0 := by
    simpa only [Function.comp_def, uncurry_apply_pair] using
      ((hZ b (right_mem_Icc.2 hab.le)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_prodMk_left (0 : ℝ) b)
  have hZ_der : HasDerivAt (fun s ↦ Z s b) (δz b) 0 := by
    change HasDerivAt (fun s ↦ Z s b) (deriv (fun s ↦ Z s b) 0) 0
    rw [hZb_d.deriv]
    exact hZb_d
  rwa [hδzb] at hZ_der

private def herglotzLinF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E × ℝ → ℝ) (q η : ℝ → E) (Z : ℝ → ℝ → ℝ) (a b s t : ℝ) : ℝ :=
  L (t, q t + s • η t, derivWithin q (Icc a b) t + s • derivWithin η (Icc a b) t, Z s t)

private def herglotzLinF' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × E × E × ℝ → ℝ) (q η : ℝ → E) (Z : ℝ → ℝ → ℝ) (a b s t : ℝ) : ℝ :=
  herglotzPartialQ L
      (t, q t + s • η t, derivWithin q (Icc a b) t + s • derivWithin η (Icc a b) t, Z s t)
      (η t) +
    herglotzPartialV L
      (t, q t + s • η t, derivWithin q (Icc a b) t + s • derivWithin η (Icc a b) t, Z s t)
      (derivWithin η (Icc a b) t) +
    herglotzPartialZ L
      (t, q t + s • η t, derivWithin q (Icc a b) t + s • derivWithin η (Icc a b) t, Z s t) *
      fderiv ℝ (uncurry Z) (s, t) (1, 0)

private theorem hasDerivAt_herglotzLinF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} {q η : ℝ → E} {Z : ℝ → ℝ → ℝ} {a b δ : ℝ}
    (hL : ContDiff ℝ 1 L)
    (hZtube : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (uncurry Z) (s, t)) :
    ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ,
      HasDerivAt (fun r ↦ herglotzLinF L q η Z a b r t)
        (herglotzLinF' L q η Z a b s t) s := by
  intro t ht s hs
  have hZt := hZtube s hs t ht
  have hZs : HasDerivAt (fun r ↦ Z r t) (fderiv ℝ (uncurry Z) (s, t) (1, 0)) s := by
    simpa only [Function.comp_def, uncurry_apply_pair] using
      (hZt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_prodMk_left s t)
  have hqs : HasDerivAt (fun r ↦ q t + r • η t) (η t) s := by
    simpa using ((hasDerivAt_id' s).smul_const (η t)).const_add (q t)
  have hq's : HasDerivAt (fun r ↦ derivWithin q (Icc a b) t + r • derivWithin η (Icc a b) t)
      (derivWithin η (Icc a b) t) s := by
    simpa using ((hasDerivAt_id' s).smul_const (derivWithin η (Icc a b) t)).const_add
      (derivWithin q (Icc a b) t)
  have htri : HasDerivAt
      (fun r ↦ (q t + r • η t, derivWithin q (Icc a b) t + r • derivWithin η (Icc a b) t, Z r t))
      (η t, derivWithin η (Icc a b) t, fderiv ℝ (uncurry Z) (s, t) (1, 0)) s :=
    hqs.prodMk (hq's.prodMk hZs)
  have hcomp := (hasFDerivAt_herglotz_tuple hL
    (t, q t + s • η t, derivWithin q (Icc a b) t + s • derivWithin η (Icc a b) t,
      Z s t)).comp_hasDerivAt s htri
  refine hcomp.congr_deriv ?_
  change herglotzPartialQ L
        (t, q t + s • η t, derivWithin q (Icc a b) t + s • derivWithin η (Icc a b) t, Z s t)
        (η t) +
      (herglotzPartialV L
        (t, q t + s • η t, derivWithin q (Icc a b) t + s • derivWithin η (Icc a b) t, Z s t)
        (derivWithin η (Icc a b) t) +
      herglotzPartialZ L
        (t, q t + s • η t, derivWithin q (Icc a b) t + s • derivWithin η (Icc a b) t, Z s t) *
        fderiv ℝ (uncurry Z) (s, t) (1, 0)) = herglotzLinF' L q η Z a b s t
  dsimp only [herglotzLinF']
  ring

private theorem continuousOn_herglotzLinF' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} {q η : ℝ → E} {Z : ℝ → ℝ → ℝ} {a b δ : ℝ}
    (hab : a < b) (hL : ContDiff ℝ 1 L)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hZtube : ∀ p ∈ Icc (-δ) δ ×ˢ Icc a b, ContDiffAt ℝ 1 (uncurry Z) p) :
    ContinuousOn (herglotzLinF' L q η Z a b).uncurry (Icc (-δ) δ ×ˢ Icc a b) := by
  have hu := uniqueDiffOn_Icc hab
  have hsnd : MapsTo Prod.snd (Icc (-δ) δ ×ˢ Icc a b) (Icc a b) := fun _ hp ↦ hp.2
  have hqp := hq.continuousOn.comp continuousOn_snd hsnd
  have hηp := hη.continuousOn.comp continuousOn_snd hsnd
  have hq'p := (hq.continuousOn_derivWithin hu le_rfl).comp continuousOn_snd hsnd
  have hη'p := (hη.continuousOn_derivWithin hu le_rfl).comp continuousOn_snd hsnd
  have hZp : ContinuousOn (uncurry Z) (Icc (-δ) δ ×ˢ Icc a b) := fun p hp ↦
    (hZtube p hp).continuousAt.continuousWithinAt
  have hdZp : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry Z) p (1, 0))
      (Icc (-δ) δ ×ˢ Icc a b) := fun p hp ↦
    ((hZtube p hp).fderiv_right (m := 0) le_rfl |>.clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hjetp : ContinuousOn (fun p : ℝ × ℝ ↦
      (p.2, q p.2 + p.1 • η p.2,
        derivWithin q (Icc a b) p.2 + p.1 • derivWithin η (Icc a b) p.2, Z p.1 p.2))
      (Icc (-δ) δ ×ˢ Icc a b) :=
    continuousOn_snd.prodMk ((hqp.add (continuousOn_fst.smul hηp)).prodMk
      ((hq'p.add (continuousOn_fst.smul hη'p)).prodMk hZp))
  exact ((((continuous_herglotzPartialQ hL).comp_continuousOn hjetp).clm_apply hηp).add
    (((continuous_herglotzPartialV hL).comp_continuousOn hjetp).clm_apply hη'p)).add
    (((continuous_herglotzPartialZ hL).comp_continuousOn hjetp).mul hdZp)

private theorem hasDerivAt_herglotzLin_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} {Z : ℝ → ℝ → ℝ}
    {q η : ℝ → E} {z : ℝ → ℝ} {a b δ : ℝ} (hab : a < b) (hδpos : 0 < δ) (hL : ContDiff ℝ 1 L)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hZ : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (uncurry Z) (0, t))
    (hZtube : ∀ p ∈ Icc (-δ) δ ×ˢ Icc a b, ContDiffAt ℝ 1 (uncurry Z) p)
    (hδprop : ∀ s ∈ Icc (-δ) δ,
      IsHerglotzTrajectory L (fun t ↦ q t + s • η t) (Z s) a b ∧ Z s a = z a) :
    ∀ t ∈ Icc a b, deriv (fun s ↦ Z s t) 0 = ∫ r in a..t, herglotzLinF' L q η Z a b 0 r := by
  have hlin : ∀ s : ℝ, ∀ t ∈ Icc a b,
      derivWithin (fun r ↦ q r + s • η r) (Icc a b) t =
        derivWithin q (Icc a b) t + s • derivWithin η (Icc a b) t := fun s t ht ↦
    ((hq.differentiableOn one_ne_zero t ht).hasDerivWithinAt.fun_add
      ((hη.differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_smul s)).derivWithin
      (uniqueDiffOn_Icc hab t ht)
  have hF_deriv := hasDerivAt_herglotzLinF (q := q) (η := η) hL
    fun s hs t ht ↦ hZtube (s, t) ⟨hs, ht⟩
  have hF'_cont := continuousOn_herglotzLinF' hab hL hq hη hZtube
  have hu := uniqueDiffOn_Icc hab
  have hF_cont : ∀ s ∈ Icc (-δ) δ, ContinuousOn (herglotzLinF L q η Z a b s) (Icc a b) :=
    fun s hs ↦ by
      have hqs : ContinuousOn (fun r ↦ q r + s • η r) (Icc a b) :=
        hq.continuousOn.add (continuousOn_const.smul hη.continuousOn)
      have hq's : ContinuousOn
          (fun r ↦ derivWithin q (Icc a b) r + s • derivWithin η (Icc a b) r) (Icc a b) :=
        (hq.continuousOn_derivWithin hu le_rfl).add
          (continuousOn_const.smul (hη.continuousOn_derivWithin hu le_rfl))
      exact hL.continuous.comp_continuousOn
        (continuousOn_id.prodMk (hqs.prodMk (hq's.prodMk (hδprop s hs).1.1.continuousOn)))
  have hZ_int_eq : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
      Z s t = z a + ∫ r in a..t, herglotzLinF L q η Z a b s r := by
    intro s hs t ht
    have htr := (hδprop s hs).1
    have hZs_d : ∀ r ∈ Icc a b,
        HasDerivWithinAt (Z s) (herglotzLinF L q η Z a b s r) (Icc a b) r := fun r hr ↦ by
      have hdr := (htr.1.differentiableOn one_ne_zero r hr).hasDerivWithinAt
      rw [htr.2 r hr, hlin s r hr] at hdr
      exact hdr
    have hint := intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hZs_d (hF_cont s hs) ht
    rw [(hδprop s hs).2] at hint
    linarith
  exact deriv_herglotz_family_slice hδpos hZ hF_cont hF_deriv hF'_cont hZ_int_eq

/-- **First variation of a `C¹` linear Herglotz family.** For `C¹` curves `q, η : ℝ → E` on
`Icc a b` (`a < b`) and any `C¹` family `Z : ℝ → ℝ → ℝ` near `{0} × Icc a b` solving
`IsHerglotzTrajectory L (fun t ↦ q t + s • η t) (Z s) a b` with `Z s a = z a` and `Z 0 = z`,
`s ↦ Z s b` has derivative `herglotzFirstVariation L q z η a b` at `s = 0`. -/
theorem hasDerivAt_herglotz_linear_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ × E × E × ℝ → ℝ} {Z : ℝ → ℝ → ℝ}
    {q η : ℝ → E} {z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hL : ContDiff ℝ 1 L)
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hZ : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (uncurry Z) (0, t))
    (hZ0 : EqOn (Z 0) z (Icc a b))
    (hZ_traj : ∀ᶠ s in 𝓝 0, IsHerglotzTrajectory L (fun t ↦ q t + s • η t) (Z s) a b)
    (hZa : ∀ᶠ s in 𝓝 0, Z s a = z a) :
    HasDerivAt (fun s ↦ Z s b) (herglotzFirstVariation L q z η a b) 0 := by
  let δz : ℝ → ℝ := fun t ↦ deriv (fun s ↦ Z s t) 0
  have hZo : IsOpen {p : ℝ × ℝ | ContDiffAt ℝ 1 (uncurry Z) p} :=
    isOpen_iff_mem_nhds.2 fun p hp ↦ hp.eventually (by simp)
  obtain ⟨U, V, hUo, _, h0U, hV, hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc hZo (by rintro ⟨s, t⟩ ⟨hs, ht⟩; obtain rfl : s = 0 := hs; exact hZ t ht)
  obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (IsOpen.mem_nhds hUo (h0U rfl)) (hZ_traj.and hZa))
  obtain ⟨δ, hδpos, hδU, hδprop⟩ : ∃ δ > 0, (Icc (-δ) δ ⊆ U) ∧
      ∀ s ∈ Icc (-δ) δ,
        IsHerglotzTrajectory L (fun t ↦ q t + s • η t) (Z s) a b ∧ Z s a = z a := by
    refine ⟨r / 2, half_pos hrpos, ?_, ?_⟩
    · exact fun s hs ↦ (hr (Metric.mem_ball.2 (by
        simpa only [Real.dist_eq, sub_zero] using (abs_le.2 hs).trans_lt (half_lt_self hrpos)))).1
    · exact fun s hs ↦ (hr (Metric.mem_ball.2 (by
        simpa only [Real.dist_eq, sub_zero] using (abs_le.2 hs).trans_lt (half_lt_self hrpos)))).2
  have hZtube : ∀ p ∈ Icc (-δ) δ ×ˢ Icc a b, ContDiffAt ℝ 1 (uncurry Z) p := fun p hp ↦
    hUV ⟨hδU hp.1, hV hp.2⟩
  have hδz_eq : ∀ t ∈ Icc a b, δz t = ∫ r in a..t, herglotzLinF' L q η Z a b 0 r :=
    hasDerivAt_herglotzLin_slice hab hδpos hL hq hη hZ hZtube hδprop
  have hF'_cont := continuousOn_herglotzLinF' hab hL hq hη hZtube
  have hz_c1 : ContDiffOn ℝ 1 z (Icc a b) := by
    have hz0 : ContDiffOn ℝ 1 (Z 0) (Icc a b) := fun t ht ↦
      ((hZ t ht).comp t (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    exact hz0.congr hZ0.symm
  have hF'0_cont : ContinuousOn (herglotzLinF' L q η Z a b 0) (Icc a b) :=
    hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦
      ⟨⟨neg_nonpos.2 hδpos.le, hδpos.le⟩, hr⟩
  have hδz'_eq : ∀ t ∈ Icc a b, herglotzLinF' L q η Z a b 0 t =
      herglotzPartialQ L (t, q t, derivWithin q (Icc a b) t, z t) (η t) +
        herglotzPartialV L (t, q t, derivWithin q (Icc a b) t, z t)
          (derivWithin η (Icc a b) t) +
        herglotzPartialZ L (t, q t, derivWithin q (Icc a b) t, z t) * δz t := fun t ht ↦ by
    have hdZ : HasDerivAt (fun s ↦ Z s t) (fderiv ℝ (uncurry Z) (0, t) (1, 0)) 0 := by
      simpa only [Function.comp_def, uncurry_apply_pair] using
        ((hZ t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_prodMk_left (0 : ℝ) t)
    have hδzt : δz t = fderiv ℝ (uncurry Z) (0, t) (1, 0) := hdZ.deriv
    simp only [herglotzLinF', zero_smul, add_zero, hZ0 ht, ← hδzt]
  have hδz_ode : IsHerglotzLinearizedODE L q z η δz a b := by
    refine ⟨(contDiffOn_prim_Icc hab hF'0_cont).congr hδz_eq, ?_, fun t ht ↦ ?_⟩
    · rw [hδz_eq a (left_mem_Icc.2 hab.le), intervalIntegral.integral_same]
    · rw [Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hδz_eq)
        (hδz_eq t ht), derivWithin_prim_Icc hab hF'0_cont ht, hδz'_eq t ht]
  have hδzb : δz b = herglotzFirstVariation L q z η a b :=
    eqOn_herglotzLinearizedVariation_of_isHerglotzLinearizedODE hab hL hq hz_c1 hη hδz_ode
      (right_mem_Icc.2 hab.le)
  have hZb_d : HasDerivAt (fun s ↦ Z s b) (fderiv ℝ (uncurry Z) (0, b) (1, 0)) 0 := by
    simpa only [Function.comp_def, uncurry_apply_pair] using
      ((hZ b (right_mem_Icc.2 hab.le)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_prodMk_left (0 : ℝ) b)
  have hZ_der : HasDerivAt (fun s ↦ Z s b) (δz b) 0 := by
    change HasDerivAt (fun s ↦ Z s b) (deriv (fun s ↦ Z s b) 0) 0
    rw [hZb_d.deriv]
    exact hZb_d
  rwa [hδzb] at hZ_der

end HerglotzFamilies

section DampedSpecialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed-form action state for the damped Herglotz Lagrangian `L(t, q, v, z) = Φ(t, q, v) - γ z`
with initial value `z(a) = z₀`:
`z(t) = exp(-γ (t - a)) * (z₀ + ∫ s in a..t, exp(γ (s - a)) * Φ(s, q(s), q'(s)))`. -/
def dampedHerglotzState (Φ : ℝ × E × E → ℝ) (γ : ℝ) (q : ℝ → E) (z₀ a b t : ℝ) : ℝ :=
  Real.exp (-γ * (t - a)) *
    (z₀ + ∫ s in a..t, Real.exp (γ * (s - a)) * Φ (s, q s, derivWithin q (Icc a b) s))

/-- The affine-in-`z` damped Herglotz Lagrangian `L(t, q, v, z) = Φ(t, q, v) - γ * z`. -/
def dampedHerglotzLagrangian (Φ : ℝ × E × E → ℝ) (γ : ℝ) : ℝ × E × E × ℝ → ℝ :=
  fun p ↦ Φ (p.1, p.2.1, p.2.2.1) - γ * p.2.2.2

/-- The exponentially weighted autonomous-in-`z` Lagrangian `exp(γ (t - a)) * Φ(t, q, v)`. -/
def dampedWeightedLagrangian (Φ : ℝ × E × E → ℝ) (γ a : ℝ) : ℝ × E × E → ℝ :=
  fun p ↦ Real.exp (γ * (p.1 - a)) * Φ p

/-- Value of `dampedHerglotzState` at `t = a`. -/
@[simp, grind =]
theorem dampedHerglotzState_left (Φ : ℝ × E × E → ℝ) (γ : ℝ) (q : ℝ → E) (z₀ a b : ℝ) :
    dampedHerglotzState Φ γ q z₀ a b a = z₀ := by
  simp [dampedHerglotzState]

/-- Relationship between `dampedHerglotzState` at `t = b` and `TauCeti.intervalAction` of
`dampedWeightedLagrangian`. -/
theorem dampedHerglotzState_eq_exp_mul_add_intervalAction (Φ : ℝ × E × E → ℝ) (γ : ℝ) (q : ℝ → E)
    (z₀ a b : ℝ) :
    dampedHerglotzState Φ γ q z₀ a b b =
      Real.exp (-γ * (b - a)) * (z₀ + intervalAction (dampedWeightedLagrangian Φ γ a) q a b) := by
  rw [dampedHerglotzState, intervalAction_def]
  rfl

/-- `dampedHerglotzState` solves `IsHerglotzTrajectory` for `dampedHerglotzLagrangian` with
initial value `z₀` at `a`. -/
theorem isHerglotzTrajectory_dampedHerglotzState {Φ : ℝ × E × E → ℝ} {γ : ℝ} {q : ℝ → E}
    {z₀ a b : ℝ} (hab : a < b) (hΦ : Continuous Φ) (hq : ContDiffOn ℝ 1 q (Icc a b)) :
    IsHerglotzTrajectory (dampedHerglotzLagrangian Φ γ) q
      (dampedHerglotzState Φ γ q z₀ a b) a b := by
  have hu := uniqueDiffOn_Icc hab
  have hjet : ContinuousOn (fun s ↦ (s, q s, derivWithin q (Icc a b) s)) (Icc a b) :=
    continuousOn_id.prodMk (hq.continuousOn.prodMk (hq.continuousOn_derivWithin hu le_rfl))
  have hexp_c : Continuous fun s : ℝ ↦ Real.exp (γ * (s - a)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hg : ContinuousOn
      (fun s ↦ Real.exp (γ * (s - a)) * Φ (s, q s, derivWithin q (Icc a b) s)) (Icc a b) :=
    hexp_c.continuousOn.mul (hΦ.comp_continuousOn hjet)
  have hexp_d : ∀ t : ℝ, HasDerivWithinAt (fun s ↦ Real.exp (-γ * (s - a)))
      (-γ * Real.exp (-γ * (t - a))) (Icc a b) t := fun t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ -γ * (s - a)) (-γ) t := by
      simpa using ((hasDerivAt_id' t).sub_const a).const_mul (-γ)
    simpa [mul_comm] using (hl.exp).hasDerivWithinAt
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (dampedHerglotzState Φ γ q z₀ a b)
      (dampedHerglotzLagrangian Φ γ (t, q t, derivWithin q (Icc a b) t,
        dampedHerglotzState Φ γ q z₀ a b t)) (Icc a b) t := fun t ht ↦ by
    have hmul := (hexp_d t).mul ((hasDerivWithinAt_prim_Icc hg ht).const_add z₀)
    refine hmul.congr_deriv ?_
    have hexp1 : Real.exp (-γ * (t - a)) * Real.exp (γ * (t - a)) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [dampedHerglotzLagrangian, dampedHerglotzState]
    linear_combination Φ (t, q t, derivWithin q (Icc a b) t) * hexp1
  have hrhs_cont : ContinuousOn (fun t ↦ dampedHerglotzLagrangian Φ γ
      (t, q t, derivWithin q (Icc a b) t, dampedHerglotzState Φ γ q z₀ a b t)) (Icc a b) := by
    have hz_cont : ContinuousOn (dampedHerglotzState Φ γ q z₀ a b) (Icc a b) :=
      fun t ht ↦ (hderiv t ht).continuousWithinAt
    exact (hΦ.comp_continuousOn hjet).sub (continuousOn_const.mul hz_cont)
  exact ⟨(contDiffOn_one_iff_derivWithin hu).2 ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt,
    hrhs_cont.congr fun t ht ↦ (hderiv t ht).derivWithin (hu t ht)⟩,
    fun t ht ↦ (hderiv t ht).derivWithin (hu t ht)⟩

/-- Uniqueness of `dampedHerglotzState` among Herglotz trajectories with `z a = z₀`. -/
theorem eqOn_dampedHerglotzState_of_isHerglotzTrajectory {Φ : ℝ × E × E → ℝ} {γ : ℝ} {q : ℝ → E}
    {z : ℝ → ℝ} {z₀ a b : ℝ} (hab : a < b) (hΦ : Continuous Φ) (hq : ContDiffOn ℝ 1 q (Icc a b))
    (hz : IsHerglotzTrajectory (dampedHerglotzLagrangian Φ γ) q z a b) (hza : z a = z₀) :
    EqOn z (dampedHerglotzState Φ γ q z₀ a b) (Icc a b) := by
  intro t ht
  have hu := uniqueDiffOn_Icc hab
  have hjet : ContinuousOn (fun s ↦ (s, q s, derivWithin q (Icc a b) s)) (Icc a b) :=
    continuousOn_id.prodMk (hq.continuousOn.prodMk (hq.continuousOn_derivWithin hu le_rfl))
  have hexp_c : Continuous fun s : ℝ ↦ Real.exp (γ * (s - a)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hg : ContinuousOn
      (fun s ↦ Real.exp (γ * (s - a)) * Φ (s, q s, derivWithin q (Icc a b) s)) (Icc a b) :=
    hexp_c.continuousOn.mul (hΦ.comp_continuousOn hjet)
  have hexp_d : ∀ s : ℝ, HasDerivWithinAt (fun r ↦ Real.exp (γ * (r - a)))
      (γ * Real.exp (γ * (s - a))) (Icc a b) s := fun s ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ γ * (r - a)) γ s := by
      simpa using ((hasDerivAt_id' s).sub_const a).const_mul γ
    simpa [mul_comm] using (hl.exp).hasDerivWithinAt
  have hprod : ∀ s ∈ Icc a b, HasDerivWithinAt (fun r ↦ Real.exp (γ * (r - a)) * z r)
      (Real.exp (γ * (s - a)) * Φ (s, q s, derivWithin q (Icc a b) s)) (Icc a b) s :=
    fun s hs ↦ by
      have hzs : HasDerivWithinAt z (derivWithin z (Icc a b) s) (Icc a b) s :=
        (hz.1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
      have hmul := (hexp_d s).mul hzs
      refine hmul.congr_deriv ?_
      rw [hz.2 s hs, dampedHerglotzLagrangian]
      ring
  have hint := intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hprod hg ht
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, hza] at hint
  have hmul : z t = Real.exp (-γ * (t - a)) * (Real.exp (γ * (t - a)) * z t) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [hmul, dampedHerglotzState, hint]; ring_nf

section DampedEquivalence

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem hasDerivAt_damped_action_variation {Φ : ℝ × F × F → ℝ} {Gq Gv : ℝ × F × F → F}
    {γ z₀ a b : ℝ} {q η : ℝ → F} (hab : a < b) (hΦ_cont : Continuous Φ)
    (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hΦ : ∀ t ∈ Icc a b, ∀ x v : F, HasFDerivAt (fun p : F × F ↦ Φ (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, x, v))).coprod (innerSL ℝ (Gv (t, x, v)))) (x, v))
    (hq : ContDiffOn ℝ 1 q (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    HasDerivAt (fun s : ℝ ↦ dampedHerglotzState Φ γ (fun t ↦ q t + s • η t) z₀ a b b)
      (Real.exp (-γ * (b - a)) *
        firstVariation (fun p ↦ Real.exp (γ * (p.1 - a)) • Gq p)
          (fun p ↦ Real.exp (γ * (p.1 - a)) • Gv p) q η a b) 0 := by
  have hexp_cont : Continuous (fun p : ℝ × F × F ↦ Real.exp (γ * (p.1 - a))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
  have hLw_cont : Continuous (dampedWeightedLagrangian Φ γ a) := hexp_cont.mul hΦ_cont
  have hGqw_cont : Continuous (fun p : ℝ × F × F ↦ Real.exp (γ * (p.1 - a)) • Gq p) :=
    hexp_cont.smul hGq
  have hGvw_cont : Continuous (fun p : ℝ × F × F ↦ Real.exp (γ * (p.1 - a)) • Gv p) :=
    hexp_cont.smul hGv
  have hLw : ∀ t ∈ Icc a b, ∀ x v : F,
      HasFDerivAt (fun p : F × F ↦ dampedWeightedLagrangian Φ γ a (t, p.1, p.2))
        ((innerSL ℝ (Real.exp (γ * (t - a)) • Gq (t, x, v))).coprod
          (innerSL ℝ (Real.exp (γ * (t - a)) • Gv (t, x, v)))) (x, v) :=
    fun t ht x v ↦ by
      have hc := (hΦ t ht x v).const_mul (Real.exp (γ * (t - a)))
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun ⟨δx, δv⟩ ↦ ?_)
      simp only [smul_apply, smul_eq_mul, coprod_apply, innerSL_apply_apply,
        real_inner_smul_left]
      ring
  have hd := hasDerivAt_intervalAction_of_continuous hab hLw_cont hGqw_cont hGvw_cont hLw hq hη
  have hd' := (hd.const_add z₀).const_mul (Real.exp (-γ * (b - a)))
  simpa only [dampedHerglotzState_eq_exp_mul_add_intervalAction] using hd'

/-- **Damped Herglotz criticality equals Euler–Lagrange criticality of the weighted Lagrangian.**
For `L(t, q, v, z) = Φ(t, q, v) - γ z` with `C¹` `Φ` (or gradient representation `(Gq, Gv)`),
stationarity of `dampedHerglotzState Φ γ q z₀ a b` over fixed-endpoint `C¹` variations `q + s • η`
holds iff `TauCeti.firstVariation Gq_w Gv_w q η a b = 0` for the exponentially weighted Lagrangian
`(t, q, v) ↦ exp(γ (t - a)) * Φ(t, q, v)`, hence iff `q` solves the weighted Euler–Lagrange
equation (`TauCeti.contDiffOn_momentum_and_eulerLagrange`). -/
theorem dampedHerglotzState_critical_iff_firstVariation_eq_zero {Φ : ℝ × F × F → ℝ}
    {Gq Gv : ℝ × F × F → F} {γ z₀ a b : ℝ} {q : ℝ → F} (hab : a < b)
    (hΦ_cont : Continuous Φ) (hGq : Continuous Gq) (hGv : Continuous Gv)
    (hΦ : ∀ t ∈ Icc a b, ∀ x v : F, HasFDerivAt (fun p : F × F ↦ Φ (t, p.1, p.2))
      ((innerSL ℝ (Gq (t, x, v))).coprod (innerSL ℝ (Gv (t, x, v)))) (x, v))
    (hq : ContDiffOn ℝ 1 q (Icc a b)) :
    (∀ η : ℝ → F, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
      HasDerivAt (fun s : ℝ ↦ dampedHerglotzState Φ γ (fun t ↦ q t + s • η t) z₀ a b b) 0 0) ↔
      (∀ η : ℝ → F, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
        firstVariation (fun p ↦ Real.exp (γ * (p.1 - a)) • Gq p)
          (fun p ↦ Real.exp (γ * (p.1 - a)) • Gv p) q η a b = 0) := by
  refine forall₄_congr fun η hη _ _ ↦ ?_
  have hd := hasDerivAt_damped_action_variation (γ := γ) (z₀ := z₀) hab hΦ_cont hGq hGv hΦ hq hη
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hu := hd.unique h0
    exact (mul_eq_zero.1 hu).resolve_left (Real.exp_pos _).ne'
  · rwa [h0, mul_zero] at hd

/-- When `F` is a Hilbert space, `IsHerglotzCritical (dampedHerglotzLagrangian Φ γ) q z a b`
coincides identically with `TauCeti.firstVariation` vanishing for the exponentially weighted
Lagrangian `(t, q, v) ↦ exp(γ (t - a)) * Φ(t, q, v)`. -/
theorem isHerglotzCritical_damped_iff_firstVariation_weighted [CompleteSpace F]
    {Φ : ℝ × F × F → ℝ} {γ : ℝ} {q : ℝ → F} {z : ℝ → ℝ} {a b : ℝ} :
    IsHerglotzCritical (dampedHerglotzLagrangian Φ γ) q z a b ↔
      ∀ η : ℝ → F, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 →
        firstVariation
          (fun p ↦ Real.exp (γ * (p.1 - a)) •
            (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ (fun x ↦ Φ (p.1, x, p.2.2)) p.2.1))
          (fun p ↦ Real.exp (γ * (p.1 - a)) •
            (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ (fun v ↦ Φ (p.1, p.2.1, v)) p.2.2))
          q η a b = 0 := by
  have hpz : ∀ p : ℝ × F × F × ℝ, herglotzPartialZ (dampedHerglotzLagrangian Φ γ) p = -γ := by
    intro p
    have hd : HasDerivAt (fun s : ℝ ↦ Φ (p.1, p.2.1, p.2.2.1) - γ * s) (-γ) p.2.2.2 := by
      simpa using ((hasDerivAt_id' p.2.2.2).const_mul γ).const_sub (Φ (p.1, p.2.1, p.2.2.1))
    exact hd.deriv
  have hpq : ∀ p : ℝ × F × F × ℝ, herglotzPartialQ (dampedHerglotzLagrangian Φ γ) p =
      fderiv ℝ (fun x ↦ Φ (p.1, x, p.2.2.1)) p.2.1 := fun p ↦ by
    change fderiv ℝ (fun x ↦ Φ (p.1, x, p.2.2.1) - γ * p.2.2.2) p.2.1 = _
    rw [fderiv_sub_const]
  have hpv : ∀ p : ℝ × F × F × ℝ, herglotzPartialV (dampedHerglotzLagrangian Φ γ) p =
      fderiv ℝ (fun v ↦ Φ (p.1, p.2.1, v)) p.2.2.1 := fun p ↦ by
    change fderiv ℝ (fun v ↦ Φ (p.1, p.2.1, v) - γ * p.2.2.2) p.2.2.1 = _
    rw [fderiv_sub_const]
  have hμ : ∀ t : ℝ, herglotzIntegratingFactor (dampedHerglotzLagrangian Φ γ) q z a b t =
      Real.exp (γ * (t - a)) := fun t ↦ by
    rw [herglotzIntegratingFactor_def]
    simp_rw [hpz, intervalIntegral.integral_const, smul_eq_mul]
    congr 1; ring
  have hfv : ∀ η : ℝ → F, herglotzFirstVariation (dampedHerglotzLagrangian Φ γ) q z η a b =
      Real.exp (-γ * (b - a)) * firstVariation
        (fun p ↦ Real.exp (γ * (p.1 - a)) •
          (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ (fun x ↦ Φ (p.1, x, p.2.2)) p.2.1))
        (fun p ↦ Real.exp (γ * (p.1 - a)) •
          (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ (fun v ↦ Φ (p.1, p.2.1, v)) p.2.2))
        q η a b := fun η ↦ by
    rw [herglotzFirstVariation_def, herglotzLinearizedVariation, hμ b, ← Real.exp_neg,
      firstVariation_def]
    congr 1
    · congr 1; ring
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hμ s, hpq, hpv]
      simp only [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), map_smul,
        LinearIsometryEquiv.apply_symm_apply, smul_apply, smul_eq_mul, mul_add]
  refine forall₄_congr fun η _ _ _ ↦ ?_
  rw [IsHerglotzFirstVariationZero, hfv η, mul_eq_zero, or_iff_right (Real.exp_pos _).ne']

end DampedEquivalence

end DampedSpecialization

end Herglotz
