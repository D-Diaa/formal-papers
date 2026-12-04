module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# 1D Vlasov–Poisson Characteristic Flow and Liouville Measure Preservation

This module develops the characteristic flow theory, a priori displacement and perturbation
estimates, short-time spatial monotonicity and inversion, symplectic shear-splitting
approximation, and Liouville measure-preservation theorem for the 1D Vlasov–Poisson characteristic
ODE $\dot X(t) = V(t)$, $\dot V(t) = -E(t, X(t))$ on phase space $\mathbb{R} \times \mathbb{R}$,
built on `ODE.nonautFlow` (`PaperLib.Analysis.ODE.NonautonomousFlow`).

## Main declarations

- **Characteristic vector field & flow**: `VlasovPoisson1D.vpCharField`,
  `VlasovPoisson1D.vpCharField_def`, `VlasovPoisson1D.vpCharFlow`, `VlasovPoisson1D.vpCharFlow_def`,
  `VlasovPoisson1D.vpCharFlow_init`, `VlasovPoisson1D.continuousOn_vpCharFlow`,
  `VlasovPoisson1D.hasDerivWithinAt_vpCharFlow`, `VlasovPoisson1D.hasDerivAt_vpCharFlow`,
  `VlasovPoisson1D.eq_vpCharFlow_of_hasDerivAt`, `VlasovPoisson1D.vpCharFlow_comp`,
  `VlasovPoisson1D.vpCharFlow_inv`, `VlasovPoisson1D.bijective_vpCharFlow`,
  `VlasovPoisson1D.vpCharFlow_eq_integral`, `VlasovPoisson1D.vpCharFlow_fst_eq_iterated_integral`,
  `VlasovPoisson1D.lipschitz_vpCharFlow_initState`,
  `VlasovPoisson1D.continuous_vpCharFlow_initState`.
- **A priori displacement, field stability & short-time spatial inversion**:
  `VlasovPoisson1D.abs_vpCharFlow_snd_sub_le`, `VlasovPoisson1D.abs_vpCharFlow_fst_sub_affine_le`,
  `VlasovPoisson1D.norm_vpCharFlow_sub_le`, `VlasovPoisson1D.abs_vpCharFlow_fst_sub_le_shortTime`,
  `VlasovPoisson1D.vpCharFlow_fst_biLipschitz_shortTime`,
  `VlasovPoisson1D.strictMono_vpCharFlow_fst_shortTime`,
  `VlasovPoisson1D.surjective_vpCharFlow_fst_shortTime`,
  `VlasovPoisson1D.bijective_vpCharFlow_fst_shortTime`, `VlasovPoisson1D.vpCharPosInv`,
  `VlasovPoisson1D.vpCharPosInv_def`, `VlasovPoisson1D.vpCharPosInv_spec`,
  `VlasovPoisson1D.vpCharPosInv_left_inv`, `VlasovPoisson1D.abs_vpCharPosInv_sub_le`,
  `VlasovPoisson1D.vpCharPosHomeomorph`.
- **Symplectic Euler splitting & Liouville's Theorem**:
  `VlasovPoisson1D.vpDriftStep`, `VlasovPoisson1D.vpDriftStep_def`,
  `VlasovPoisson1D.vpKickStep`, `VlasovPoisson1D.vpKickStep_def`,
  `VlasovPoisson1D.measurePreserving_vpDriftStep`,
  `VlasovPoisson1D.measurePreserving_vpKickStep`, `VlasovPoisson1D.vpSympEuler`,
  `VlasovPoisson1D.vpSympEulerInv`, `VlasovPoisson1D.vpSympEuler_def`,
  `VlasovPoisson1D.vpSympEulerInv_def`, `VlasovPoisson1D.measurePreserving_vpSympEuler`,
  `VlasovPoisson1D.measurePreserving_vpSympEulerInv`,
  `VlasovPoisson1D.vpSympEuler_tendsto_vpCharFlow`,
  `VlasovPoisson1D.vpSympEulerInv_tendsto_vpCharFlow_inv`,
  `VlasovPoisson1D.measurePreserving_vpCharFlow`,
  `VlasovPoisson1D.integral_comp_vpCharFlow`, `VlasovPoisson1D.lintegral_comp_vpCharFlow`.
- **Exact witnesses**: `VlasovPoisson1D.vpCharFlow_zero`, `VlasovPoisson1D.vpCharFlow_const`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

namespace VlasovPoisson1D

/-! ### 1. Characteristic Vector Field and Flow API -/

section CharFlow

variable {a b M t₀ s t : ℝ} {E : ℝ → ℝ → ℝ}

/-- The 1D Vlasov–Poisson characteristic vector field `(x, v) ↦ (v, -E t x)` on `ℝ × ℝ`. -/
@[expose]
def vpCharField (E : ℝ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2, -E t p.1)

/-- Defining equality for `vpCharField`. -/
theorem vpCharField_def (E : ℝ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    vpCharField E t p = (p.2, -E t p.1) := rfl

@[simp, grind =]
theorem vpCharField_fst (E : ℝ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : (vpCharField E t p).1 = p.2 := rfl

@[simp, grind =]
theorem vpCharField_snd (E : ℝ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    (vpCharField E t p).2 = -E t p.1 := rfl

private lemma continuousOn_vpCharField (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ)) :
    ContinuousOn (uncurry (vpCharField E)) (Icc a b ×ˢ univ) := by
  have hfst : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) (Icc a b ×ˢ univ) :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hpair : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ (q.1, q.2.1)) (Icc a b ×ˢ univ) :=
    continuousOn_fst.prodMk (continuous_fst.comp continuous_snd).continuousOn
  have hsnd : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ -E q.1 q.2.1) (Icc a b ×ˢ univ) :=
    (hE_cont.comp hpair fun q hq ↦ ⟨hq.1, mem_univ _⟩).neg
  exact hfst.prodMk hsnd

private lemma vpCharField_lip (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) :
    ∀ s ∈ Icc a b, ∀ p q : ℝ × ℝ,
      ‖vpCharField E s p - vpCharField E s q‖ ≤ max 1 M * ‖p - q‖ := by
  intro s hs p q
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, vpCharField_fst, vpCharField_snd, Real.norm_eq_abs,
    neg_sub_neg]
  have hK : 0 ≤ max 1 M := le_trans zero_le_one (le_max_left 1 M)
  refine max_le ?_ ?_
  · calc |p.2 - q.2| = 1 * |p.2 - q.2| := (one_mul _).symm
      _ ≤ max 1 M * max |p.1 - q.1| |p.2 - q.2| :=
        mul_le_mul (le_max_left 1 M) (le_max_right _ _) (abs_nonneg _) hK
  · rw [abs_sub_comm]
    calc |E s p.1 - E s q.1| ≤ M * |p.1 - q.1| := hE_lip s hs p.1 q.1
      _ ≤ max 1 M * max |p.1 - q.1| |p.2 - q.2| :=
        mul_le_mul (le_max_right 1 M) (le_max_left _ _) (abs_nonneg _) hK

/-- The 1D Vlasov–Poisson characteristic flow on `[a, b]` solving `X' = V`, `V' = -E t X` with
initial condition `(X(t₀), V(t₀)) = p₀`, defined via `ODE.nonautFlow`. -/
@[expose]
noncomputable def vpCharFlow (a b : ℝ) (E : ℝ → ℝ → ℝ) (t₀ : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ODE.nonautFlow (vpCharField E) a b t₀ p₀ t

/-- Defining equality for `vpCharFlow`. -/
theorem vpCharFlow_def (a b : ℝ) (E : ℝ → ℝ → ℝ) (t₀ : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) :
    vpCharFlow a b E t₀ p₀ t = ODE.nonautFlow (vpCharField E) a b t₀ p₀ t := rfl

/-- Initial condition: `vpCharFlow a b E t₀ p₀ t₀ = p₀` for `t₀ ∈ [a, b]`. -/
@[simp, grind =]
theorem vpCharFlow_init (E : ℝ → ℝ → ℝ) (ht₀ : t₀ ∈ Icc a b) (p₀ : ℝ × ℝ) :
    vpCharFlow a b E t₀ p₀ t₀ = p₀ :=
  ODE.nonautFlow_init (vpCharField E) ht₀ p₀

/-- Continuity of the characteristic trajectory `t ↦ vpCharFlow a b E t₀ p₀ t` on `[a, b]`. -/
theorem continuousOn_vpCharFlow (ht₀ : t₀ ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (p₀ : ℝ × ℝ) :
    ContinuousOn (vpCharFlow a b E t₀ p₀) (Icc a b) :=
  ODE.continuousOn_nonautFlow ht₀ (continuousOn_vpCharField hE_cont) (vpCharField_lip hE_lip) p₀

/-- Within-interval derivative of `vpCharFlow a b E t₀ p₀` at every `t ∈ [a, b]`. -/
theorem hasDerivWithinAt_vpCharFlow (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (p₀ : ℝ × ℝ) :
    HasDerivWithinAt (vpCharFlow a b E t₀ p₀)
      (vpCharField E t (vpCharFlow a b E t₀ p₀ t)) (Icc a b) t :=
  ODE.hasDerivWithinAt_nonautFlow ht₀ (continuousOn_vpCharField hE_cont)
    (vpCharField_lip hE_lip) p₀ ht

/-- Within-interval derivative of the position component `X'(t) = V(t)` at every `t ∈ [a, b]`. -/
theorem hasDerivWithinAt_vpCharFlow_fst (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (p₀ : ℝ × ℝ) :
    HasDerivWithinAt (fun s ↦ (vpCharFlow a b E t₀ p₀ s).1)
      (vpCharFlow a b E t₀ p₀ t).2 (Icc a b) t :=
  (hasDerivWithinAt_vpCharFlow ht₀ ht hE_cont hE_lip p₀).fst

/-- Within-interval derivative of the velocity component `V'(t) = -E t (X t)` on `[a, b]`. -/
theorem hasDerivWithinAt_vpCharFlow_snd (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (p₀ : ℝ × ℝ) :
    HasDerivWithinAt (fun s ↦ (vpCharFlow a b E t₀ p₀ s).2)
      (-E t (vpCharFlow a b E t₀ p₀ t).1) (Icc a b) t :=
  (hasDerivWithinAt_vpCharFlow ht₀ ht hE_cont hE_lip p₀).snd

/-- Interior derivative of `vpCharFlow a b E t₀ p₀` at every `t ∈ (a, b)`. -/
theorem hasDerivAt_vpCharFlow (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Ioo a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (p₀ : ℝ × ℝ) :
    HasDerivAt (vpCharFlow a b E t₀ p₀) (vpCharField E t (vpCharFlow a b E t₀ p₀ t)) t :=
  ODE.hasDerivAt_nonautFlow ht₀ (continuousOn_vpCharField hE_cont) (vpCharField_lip hE_lip) p₀ ht

/-- Interior derivative of the position component `X'(t) = V(t)` at every `t ∈ (a, b)`. -/
theorem hasDerivAt_vpCharFlow_fst (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Ioo a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (p₀ : ℝ × ℝ) :
    HasDerivAt (fun s ↦ (vpCharFlow a b E t₀ p₀ s).1) (vpCharFlow a b E t₀ p₀ t).2 t :=
  (hasDerivAt_vpCharFlow ht₀ ht hE_cont hE_lip p₀).fst

/-- Interior derivative of the velocity component `V'(t) = -E t (X t)` at every `t ∈ (a, b)`. -/
theorem hasDerivAt_vpCharFlow_snd (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Ioo a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (p₀ : ℝ × ℝ) :
    HasDerivAt (fun s ↦ (vpCharFlow a b E t₀ p₀ s).2) (-E t (vpCharFlow a b E t₀ p₀ t).1) t :=
  (hasDerivAt_vpCharFlow ht₀ ht hE_cont hE_lip p₀).snd

/-- Uniqueness of solutions to the 1D Vlasov–Poisson characteristic ODE on `[a, b]`. -/
theorem eq_vpCharFlow_of_hasDerivAt (ht₀ : t₀ ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|)
    {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_init : γ t₀ = p₀)
    (hγ_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ (vpCharField E t (γ t)) t) :
    EqOn γ (vpCharFlow a b E t₀ p₀) (Icc a b) :=
  ODE.eq_nonautFlow_of_hasDerivAt ht₀ (continuousOn_vpCharField hE_cont)
    (vpCharField_lip hE_lip) hγ_cont hγ_init hγ_deriv

/-- Flow cocycle (groupoid) law for `vpCharFlow` on `[a, b]`. -/
theorem vpCharFlow_comp (ht₀ : t₀ ∈ Icc a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ τ ∈ Icc a b, ∀ x y, |E τ x - E τ y| ≤ M * |x - y|) (p₀ : ℝ × ℝ) :
    vpCharFlow a b E s (vpCharFlow a b E t₀ p₀ s) t = vpCharFlow a b E t₀ p₀ t :=
  ODE.nonautFlow_comp ht₀ hs ht (continuousOn_vpCharField hE_cont) (vpCharField_lip hE_lip) p₀

/-- Inverse flow law: flowing from `t₀` to `t` and back from `t` to `t₀` recovers `p₀`. -/
theorem vpCharFlow_inv (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ τ ∈ Icc a b, ∀ x y, |E τ x - E τ y| ≤ M * |x - y|) (p₀ : ℝ × ℝ) :
    vpCharFlow a b E t (vpCharFlow a b E t₀ p₀ t) t₀ = p₀ :=
  ODE.nonautFlow_inv ht₀ ht (continuousOn_vpCharField hE_cont) (vpCharField_lip hE_lip) p₀

/-- Bijectivity of the phase-space flow map `p₀ ↦ vpCharFlow a b E t₀ p₀ t`. -/
theorem bijective_vpCharFlow (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ τ ∈ Icc a b, ∀ x y, |E τ x - E τ y| ≤ M * |x - y|) :
    Bijective (fun p₀ ↦ vpCharFlow a b E t₀ p₀ t) :=
  ⟨LeftInverse.injective (g := fun q ↦ vpCharFlow a b E t q t₀)
      (vpCharFlow_inv ht₀ ht hE_cont hE_lip),
    RightInverse.surjective (g := fun q ↦ vpCharFlow a b E t q t₀)
      (vpCharFlow_inv ht ht₀ hE_cont hE_lip)⟩

/-- Componentwise integral equations `X(t) = x₀ + ∫ s in t₀..t, V(s)` and
`V(t) = v₀ - ∫ s in t₀..t, E s (X s)` for `vpCharFlow`. -/
theorem vpCharFlow_eq_integral (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ τ ∈ Icc a b, ∀ x y, |E τ x - E τ y| ≤ M * |x - y|) (p₀ : ℝ × ℝ) :
    (vpCharFlow a b E t₀ p₀ t).1 = p₀.1 + ∫ s in t₀..t, (vpCharFlow a b E t₀ p₀ s).2 ∧
    (vpCharFlow a b E t₀ p₀ t).2 = p₀.2 - ∫ s in t₀..t, E s (vpCharFlow a b E t₀ p₀ s).1 := by
  have hint : vpCharFlow a b E t₀ p₀ t =
      p₀ + ∫ s in t₀..t, vpCharField E s (vpCharFlow a b E t₀ p₀ s) :=
    ODE.nonautFlow_eq_integral ht₀ (continuousOn_vpCharField hE_cont)
      (vpCharField_lip hE_lip) p₀ ht
  have hcont : ContinuousOn (fun s ↦ vpCharField E s (vpCharFlow a b E t₀ p₀ s)) (Icc a b) :=
    (continuousOn_vpCharField hE_cont).comp
      (continuousOn_id.prodMk (continuousOn_vpCharFlow ht₀ hE_cont hE_lip p₀))
      fun s hs ↦ ⟨hs, mem_univ _⟩
  have hintF : IntervalIntegrable
      (fun s ↦ vpCharField E s (vpCharFlow a b E t₀ p₀ s)) volume t₀ t :=
    (hcont.mono (uIcc_subset_Icc ht₀ ht)).intervalIntegrable
  have hfst : (∫ s in t₀..t, vpCharField E s (vpCharFlow a b E t₀ p₀ s)).1 =
      ∫ s in t₀..t, (vpCharFlow a b E t₀ p₀ s).2 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hintF).symm
  have hsnd : (∫ s in t₀..t, vpCharField E s (vpCharFlow a b E t₀ p₀ s)).2 =
      ∫ s in t₀..t, -E s (vpCharFlow a b E t₀ p₀ s).1 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hintF).symm
  refine ⟨?_, ?_⟩
  · have h1 := congrArg Prod.fst hint; rw [Prod.fst_add, hfst] at h1; exact h1
  · have h2 := congrArg Prod.snd hint
    rw [Prod.snd_add, hsnd, intervalIntegral.integral_neg] at h2; linarith

/-- Iterated integral identity for the spatial characteristic:
`X(t) = x₀ + (t - t₀) * v₀ - ∫ s in t₀..t, (t - s) * E s (X s)`. -/
theorem vpCharFlow_fst_eq_iterated_integral (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ τ ∈ Icc a b, ∀ x y, |E τ x - E τ y| ≤ M * |x - y|) (p₀ : ℝ × ℝ) :
    (vpCharFlow a b E t₀ p₀ t).1 =
      p₀.1 + (t - t₀) * p₀.2 - ∫ s in t₀..t, (t - s) * E s (vpCharFlow a b E t₀ p₀ s).1 := by
  have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
  have hcont_E : ContinuousOn (fun s ↦ E s (vpCharFlow a b E t₀ p₀ s).1) (uIcc t₀ t) :=
    (hE_cont.comp (continuousOn_id.prodMk (continuousOn_vpCharFlow ht₀ hE_cont hE_lip p₀).fst)
      fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := t₀) (b := t) (u := fun s ↦ s - t) (u' := fun _ ↦ (1 : ℝ))
    (v := fun s ↦ (vpCharFlow a b E t₀ p₀ s).2)
    (v' := fun s ↦ -E s (vpCharFlow a b E t₀ p₀ s).1)
    (fun s _ ↦ ((hasDerivAt_id s).sub_const t).hasDerivWithinAt)
    (fun s hs ↦ (hasDerivWithinAt_vpCharFlow_snd ht₀ (hsub hs) hE_cont hE_lip p₀).mono hsub)
    (continuousOn_const.intervalIntegrable (μ := volume))
    (hcont_E.neg.intervalIntegrable (μ := volume))
  have hcongr : ∫ s in t₀..t, (s - t) * (-E s (vpCharFlow a b E t₀ p₀ s).1) =
      ∫ s in t₀..t, (t - s) * E s (vpCharFlow a b E t₀ p₀ s).1 :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  have hX := (vpCharFlow_eq_integral ht₀ ht hE_cont hE_lip p₀).1
  rw [hcongr] at hibp
  simp only [one_mul, sub_self, zero_mul, vpCharFlow_init E ht₀] at hibp
  linarith

/-- Global Lipschitz dependence of `p₀ ↦ vpCharFlow a b E t₀ p₀ t` on initial phase-space state. -/
theorem lipschitz_vpCharFlow_initState (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ τ ∈ Icc a b, ∀ x y, |E τ x - E τ y| ≤ M * |x - y|) (p₀ q₀ : ℝ × ℝ) :
    dist (vpCharFlow a b E t₀ p₀ t) (vpCharFlow a b E t₀ q₀ t) ≤
      dist p₀ q₀ * Real.exp (max 1 M * |t - t₀|) :=
  ODE.dist_nonautFlow_self_le ht₀ ht (continuousOn_vpCharField hE_cont)
    (vpCharField_lip hE_lip) p₀ q₀

/-- Continuity of the phase-space flow map `p₀ ↦ vpCharFlow a b E t₀ p₀ t`. -/
theorem continuous_vpCharFlow_initState (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ τ ∈ Icc a b, ∀ x y, |E τ x - E τ y| ≤ M * |x - y|) :
    Continuous (fun p₀ ↦ vpCharFlow a b E t₀ p₀ t) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.exp (max 1 M * |t - t₀|))) fun p q ↦ by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    exact lipschitz_vpCharFlow_initState ht₀ ht hE_cont hE_lip p q).continuous

end CharFlow

/-! ### 2. Displacement Bounds, Field Perturbation Stability, and Short-Time Monotonicity -/

section BoundsAndMonotonicity

variable {a b M M₁ M₂ R D t₀ t y₁ y₂ : ℝ} {E E₁ E₂ : ℝ → ℝ → ℝ}

private lemma abs_integral_sub_mul_le {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ s ∈ uIcc t₀ t, |g s| ≤ C) :
    |∫ s in t₀..t, (t - s) * g s| ≤ C / 2 * (t - t₀) ^ 2 := by
  rcases le_total t₀ t with hle | hle
  · have hle_int : ‖∫ s in t₀..t, (t - s) * g s‖ ≤ ∫ s in t₀..t, C * (t - s) :=
      intervalIntegral.norm_integral_le_of_norm_le hle
        (Eventually.of_forall fun s hs ↦ by
          have hs_mem : s ∈ uIcc t₀ t := by rw [uIcc_of_le hle]; exact ⟨hs.1.le, hs.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), mul_comm C]
          exact mul_le_mul_of_nonneg_left (hg s hs_mem) (sub_nonneg.mpr hs.2))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ -(C / 2 * (t - r) ^ 2)) (f' := fun s ↦ C * (t - s))
      (fun s _ ↦ by
        have h0 : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := (hasDerivAt_id s).const_sub t
        convert ((h0.pow 2).const_mul (C / 2)).neg using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (a := t₀) (b := t)
    rw [heval, Real.norm_eq_abs] at hle_int; linarith
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hle_int : ‖∫ s in t..t₀, (t - s) * g s‖ ≤ ∫ s in t..t₀, C * (s - t) :=
      intervalIntegral.norm_integral_le_of_norm_le hle
        (Eventually.of_forall fun s hs ↦ by
          have hs_mem : s ∈ uIcc t₀ t := by rw [uIcc_of_ge hle]; exact ⟨hs.1.le, hs.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1.le),
            mul_comm C]
          exact mul_le_mul_of_nonneg_left (hg s hs_mem) (sub_nonneg.mpr hs.1.le))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ C / 2 * (r - t) ^ 2) (f' := fun s ↦ C * (s - t))
      (fun s _ ↦ by
        have h0 : HasDerivAt (fun r : ℝ ↦ r - t) 1 s := (hasDerivAt_id s).sub_const t
        convert (h0.pow 2).const_mul (C / 2) using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (a := t) (b := t₀)
    rw [heval, Real.norm_eq_abs] at hle_int
    have hsq : (t₀ - t) ^ 2 = (t - t₀) ^ 2 := by ring
    linarith

/-- A priori velocity displacement bound: if `|E s x| ≤ R` on `[a, b] × ℝ`, then
`|V(t) - v₀| ≤ R * |t - t₀|`. -/
theorem abs_vpCharFlow_snd_sub_le (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|)
    (hE_bdd : ∀ s ∈ Icc a b, ∀ x, |E s x| ≤ R) (p₀ : ℝ × ℝ) :
    |(vpCharFlow a b E t₀ p₀ t).2 - p₀.2| ≤ R * |t - t₀| := by
  have hV := (vpCharFlow_eq_integral ht₀ ht hE_cont hE_lip p₀).2
  have hsub : (vpCharFlow a b E t₀ p₀ t).2 - p₀.2 =
      -(∫ s in t₀..t, E s (vpCharFlow a b E t₀ p₀ s).1) := by linarith
  rw [hsub, abs_neg, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
    rw [Real.norm_eq_abs]
    exact hE_bdd s (uIcc_subset_Icc ht₀ ht (Ioc_subset_Icc_self hs)) _

/-- A priori position displacement bound from free streaming: if `|E s x| ≤ R` on `[a, b] × ℝ`,
then `|X(t) - x₀ - (t - t₀) * v₀| ≤ (R / 2) * (t - t₀) ^ 2`. -/
theorem abs_vpCharFlow_fst_sub_affine_le (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|)
    (hE_bdd : ∀ s ∈ Icc a b, ∀ x, |E s x| ≤ R) (p₀ : ℝ × ℝ) :
    |(vpCharFlow a b E t₀ p₀ t).1 - p₀.1 - (t - t₀) * p₀.2| ≤ R / 2 * (t - t₀) ^ 2 := by
  have hX := vpCharFlow_fst_eq_iterated_integral ht₀ ht hE_cont hE_lip p₀
  have hdiff : (vpCharFlow a b E t₀ p₀ t).1 - p₀.1 - (t - t₀) * p₀.2 =
      -(∫ s in t₀..t, (t - s) * E s (vpCharFlow a b E t₀ p₀ s).1) := by linarith
  rw [hdiff, abs_neg]
  exact abs_integral_sub_mul_le fun s hs ↦ hE_bdd s (uIcc_subset_Icc ht₀ ht hs) _

/-- Grönwall stability of `vpCharFlow` under field perturbation: if `E₁` is `M₁`-Lipschitz in `x`
and `|E₁ s x - E₂ s x| ≤ D` on `[a, b] × ℝ`, then
`‖vpCharFlow a b E₁ t₀ p₀ t - vpCharFlow a b E₂ t₀ p₀ t‖ ≤ gronwallBound 0 (max 1 M₁) D |t - t₀|`.
-/
theorem norm_vpCharFlow_sub_le (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (hD : 0 ≤ D)
    (hE₁_cont : ContinuousOn (uncurry E₁) (Icc a b ×ˢ univ))
    (hE₁_lip : ∀ s ∈ Icc a b, ∀ x y, |E₁ s x - E₁ s y| ≤ M₁ * |x - y|)
    (hE₂_cont : ContinuousOn (uncurry E₂) (Icc a b ×ˢ univ))
    (hE₂_lip : ∀ s ∈ Icc a b, ∀ x y, |E₂ s x - E₂ s y| ≤ M₂ * |x - y|)
    (hpert : ∀ s ∈ Icc a b, ∀ x, |E₁ s x - E₂ s x| ≤ D) (p₀ : ℝ × ℝ) :
    ‖vpCharFlow a b E₁ t₀ p₀ t - vpCharFlow a b E₂ t₀ p₀ t‖ ≤
      gronwallBound 0 (max 1 M₁) D |t - t₀| := by
  have hdist := ODE.dist_nonautFlow_le (ε := D) ht₀ ht
    (continuousOn_vpCharField hE₁_cont) (vpCharField_lip hE₁_lip)
    (continuousOn_vpCharField hE₂_cont) (vpCharField_lip hE₂_lip)
    (fun s hs p ↦ by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, vpCharField_fst, vpCharField_snd, sub_self,
        norm_zero, neg_sub_neg, Real.norm_eq_abs, abs_sub_comm]
      exact max_le hD (hpert s hs p.1)) p₀ p₀
  rw [dist_self, dist_eq_norm] at hdist; exact hdist

private lemma vpCharFlow_fst_sub_iterated {τ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hτ : τ ∈ Icc a b)
    (hE₁_cont : ContinuousOn (uncurry E₁) (Icc a b ×ˢ univ))
    (hE₁_lip : ∀ s ∈ Icc a b, ∀ x y, |E₁ s x - E₁ s y| ≤ M₁ * |x - y|)
    (hE₂_cont : ContinuousOn (uncurry E₂) (Icc a b ×ˢ univ))
    (hE₂_lip : ∀ s ∈ Icc a b, ∀ x y, |E₂ s x - E₂ s y| ≤ M₂ * |x - y|)
    (p₁ p₂ : ℝ × ℝ) :
    (vpCharFlow a b E₁ t₀ p₁ τ).1 - (vpCharFlow a b E₂ t₀ p₂ τ).1 -
      ((p₁.1 - p₂.1) + (τ - t₀) * (p₁.2 - p₂.2)) =
      -(∫ s in t₀..τ, (τ - s) *
        (E₁ s (vpCharFlow a b E₁ t₀ p₁ s).1 - E₂ s (vpCharFlow a b E₂ t₀ p₂ s).1)) := by
  have hX1 := vpCharFlow_fst_eq_iterated_integral ht₀ hτ hE₁_cont hE₁_lip p₁
  have hX2 := vpCharFlow_fst_eq_iterated_integral ht₀ hτ hE₂_cont hE₂_lip p₂
  have hsub : uIcc t₀ τ ⊆ Icc a b := uIcc_subset_Icc ht₀ hτ
  have hc1 : ContinuousOn (fun s ↦ (τ - s) * E₁ s (vpCharFlow a b E₁ t₀ p₁ s).1) (uIcc t₀ τ) :=
    (continuousOn_const.sub continuousOn_id).mul
      ((hE₁_cont.comp (continuousOn_id.prodMk
        (continuousOn_vpCharFlow ht₀ hE₁_cont hE₁_lip p₁).fst)
        fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub)
  have hc2 : ContinuousOn (fun s ↦ (τ - s) * E₂ s (vpCharFlow a b E₂ t₀ p₂ s).1) (uIcc t₀ τ) :=
    (continuousOn_const.sub continuousOn_id).mul
      ((hE₂_cont.comp (continuousOn_id.prodMk
        (continuousOn_vpCharFlow ht₀ hE₂_cont hE₂_lip p₂).fst)
        fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub)
  have hsub_int := intervalIntegral.integral_sub
    (hc1.intervalIntegrable (μ := volume)) (hc2.intervalIntegrable (μ := volume))
  have hcongr : ∫ s in t₀..τ, ((τ - s) * E₁ s (vpCharFlow a b E₁ t₀ p₁ s).1 -
      (τ - s) * E₂ s (vpCharFlow a b E₂ t₀ p₂ s).1) =
      ∫ s in t₀..τ, (τ - s) *
        (E₁ s (vpCharFlow a b E₁ t₀ p₁ s).1 - E₂ s (vpCharFlow a b E₂ t₀ p₂ s).1) :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  linarith

/-- Short-time quadratic stability of the position characteristic under field perturbation:
if `M₁ ≥ 0`, `M₁ * (b - a) ^ 2 ≤ 1 / 2`, and `|E₁ s x - E₂ s x| ≤ D` on `[a, b] × ℝ`, then
`|X₁(t) - X₂(t)| ≤ (b - a) ^ 2 * D` for all `t ∈ [a, b]`. -/
theorem abs_vpCharFlow_fst_sub_le_shortTime (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM₁ : 0 ≤ M₁) (hD : 0 ≤ D) (hshort : M₁ * (b - a) ^ 2 ≤ 1 / 2)
    (hE₁_cont : ContinuousOn (uncurry E₁) (Icc a b ×ˢ univ))
    (hE₁_lip : ∀ s ∈ Icc a b, ∀ x y, |E₁ s x - E₁ s y| ≤ M₁ * |x - y|)
    (hE₂_cont : ContinuousOn (uncurry E₂) (Icc a b ×ˢ univ))
    (hE₂_lip : ∀ s ∈ Icc a b, ∀ x y, |E₂ s x - E₂ s y| ≤ M₂ * |x - y|)
    (hpert : ∀ s ∈ Icc a b, ∀ x, |E₁ s x - E₂ s x| ≤ D) (p₀ : ℝ × ℝ) :
    |(vpCharFlow a b E₁ t₀ p₀ t).1 - (vpCharFlow a b E₂ t₀ p₀ t).1| ≤ (b - a) ^ 2 * D := by
  let d : ℝ → ℝ := fun s ↦ |(vpCharFlow a b E₁ t₀ p₀ s).1 - (vpCharFlow a b E₂ t₀ p₀ s).1|
  have hd_cont : ContinuousOn d (Icc a b) :=
    ((continuousOn_vpCharFlow ht₀ hE₁_cont hE₁_lip p₀).fst.sub
      (continuousOn_vpCharFlow ht₀ hE₂_cont hE₂_lip p₀).fst).abs
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ hd_cont
  have hS_nn : 0 ≤ d t_max := abs_nonneg _
  have h_est : ∀ τ ∈ Icc a b, d τ ≤ (M₁ * d t_max + D) / 2 * (b - a) ^ 2 := fun τ hτ ↦ by
    have hdiff := vpCharFlow_fst_sub_iterated ht₀ hτ hE₁_cont hE₁_lip hE₂_cont hE₂_lip p₀ p₀
    simp only [sub_self, mul_zero, add_zero, sub_zero] at hdiff
    have hsub : uIcc t₀ τ ⊆ Icc a b := uIcc_subset_Icc ht₀ hτ
    have hpt : ∀ s ∈ uIcc t₀ τ,
        |E₁ s (vpCharFlow a b E₁ t₀ p₀ s).1 - E₂ s (vpCharFlow a b E₂ t₀ p₀ s).1| ≤
          M₁ * d t_max + D := fun s hs ↦
      (abs_sub_le _ _ _).trans (add_le_add
        ((hE₁_lip s (hsub hs) _ _).trans (mul_le_mul_of_nonneg_left (hmax (hsub hs)) hM₁))
        (hpert s (hsub hs) _))
    have hsq : (τ - t₀) ^ 2 ≤ (b - a) ^ 2 := by
      have habs : |τ - t₀| ≤ b - a :=
        abs_le.mpr ⟨by linarith [hτ.1, ht₀.2], by linarith [hτ.2, ht₀.1]⟩
      nlinarith [sq_abs (τ - t₀), abs_nonneg (τ - t₀)]
    calc d τ = |∫ s in t₀..τ, (τ - s) *
            (E₁ s (vpCharFlow a b E₁ t₀ p₀ s).1 - E₂ s (vpCharFlow a b E₂ t₀ p₀ s).1)| := by
          simp only [d, hdiff, abs_neg]
      _ ≤ (M₁ * d t_max + D) / 2 * (τ - t₀) ^ 2 := abs_integral_sub_mul_le hpt
      _ ≤ (M₁ * d t_max + D) / 2 * (b - a) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hmax_le := h_est t_max ht_max
  have h1 : M₁ * (b - a) ^ 2 / 2 * d t_max ≤ (1 / 4 : ℝ) * d t_max := by nlinarith
  have h2 : d t_max ≤ M₁ * (b - a) ^ 2 / 2 * d t_max + (b - a) ^ 2 * D / 2 := by linarith
  exact (hmax ht).trans (by nlinarith)

/-- Short-time spatial bi-Lipschitz distortion estimate (requiring only a spatial Lipschitz bound
on `E`, with no spatial differentiability): if `M ≥ 0` and `M * (b - a) ^ 2 ≤ 1 / 2`, then for any
`y₁ ≤ y₂`, `w : ℝ`, and `t₀, t ∈ [a, b]`,
`(2 / 3) * (y₂ - y₁) ≤ X(t; y₂, w) - X(t; y₁, w) ≤ (4 / 3) * (y₂ - y₁)`. -/
theorem vpCharFlow_fst_biLipschitz_shortTime (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hshort : M * (b - a) ^ 2 ≤ 1 / 2)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|)
    (w : ℝ) (hy : y₁ ≤ y₂) :
    (2 / 3 : ℝ) * (y₂ - y₁) ≤
      (vpCharFlow a b E t₀ (y₂, w) t).1 - (vpCharFlow a b E t₀ (y₁, w) t).1 ∧
    (vpCharFlow a b E t₀ (y₂, w) t).1 - (vpCharFlow a b E t₀ (y₁, w) t).1 ≤
      (4 / 3 : ℝ) * (y₂ - y₁) := by
  let d : ℝ → ℝ := fun s ↦ |(vpCharFlow a b E t₀ (y₂, w) s).1 - (vpCharFlow a b E t₀ (y₁, w) s).1|
  have hd_cont : ContinuousOn d (Icc a b) :=
    ((continuousOn_vpCharFlow ht₀ hE_cont hE_lip (y₂, w)).fst.sub
      (continuousOn_vpCharFlow ht₀ hE_cont hE_lip (y₁, w)).fst).abs
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ hd_cont
  have hS_nn : 0 ≤ d t_max := abs_nonneg _
  have h_rem : ∀ τ ∈ Icc a b,
      |(vpCharFlow a b E t₀ (y₂, w) τ).1 - (vpCharFlow a b E t₀ (y₁, w) τ).1 - (y₂ - y₁)| ≤
        M * d t_max / 2 * (b - a) ^ 2 := fun τ hτ ↦ by
    have hdiff := vpCharFlow_fst_sub_iterated ht₀ hτ hE_cont hE_lip hE_cont hE_lip (y₂, w) (y₁, w)
    simp only [sub_self, mul_zero, add_zero] at hdiff
    have hsub : uIcc t₀ τ ⊆ Icc a b := uIcc_subset_Icc ht₀ hτ
    have hsq : (τ - t₀) ^ 2 ≤ (b - a) ^ 2 := by
      have habs : |τ - t₀| ≤ b - a :=
        abs_le.mpr ⟨by linarith [hτ.1, ht₀.2], by linarith [hτ.2, ht₀.1]⟩
      nlinarith [sq_abs (τ - t₀), abs_nonneg (τ - t₀)]
    rw [hdiff, abs_neg]
    calc |∫ s in t₀..τ, (τ - s) *
            (E s (vpCharFlow a b E t₀ (y₂, w) s).1 - E s (vpCharFlow a b E t₀ (y₁, w) s).1)|
        ≤ M * d t_max / 2 * (τ - t₀) ^ 2 :=
          abs_integral_sub_mul_le fun s hs ↦
            (hE_lip s (hsub hs) _ _).trans (mul_le_mul_of_nonneg_left (hmax (hsub hs)) hM)
      _ ≤ M * d t_max / 2 * (b - a) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hq : M * d t_max / 2 * (b - a) ^ 2 ≤ (1 / 4 : ℝ) * d t_max := by nlinarith
  have hS_bound : d t_max ≤ (4 / 3 : ℝ) * (y₂ - y₁) := by
    have hr := h_rem t_max ht_max
    have htri : d t_max ≤ |y₂ - y₁| +
        |(vpCharFlow a b E t₀ (y₂, w) t_max).1 - (vpCharFlow a b E t₀ (y₁, w) t_max).1 -
          (y₂ - y₁)| := by
      simpa only [d, add_sub_cancel] using abs_add_le (y₂ - y₁)
        ((vpCharFlow a b E t₀ (y₂, w) t_max).1 - (vpCharFlow a b E t₀ (y₁, w) t_max).1 - (y₂ - y₁))
    rw [abs_of_nonneg (sub_nonneg.mpr hy)] at htri
    linarith
  have hr_bound : |(vpCharFlow a b E t₀ (y₂, w) t).1 - (vpCharFlow a b E t₀ (y₁, w) t).1 -
      (y₂ - y₁)| ≤ (1 / 3 : ℝ) * (y₂ - y₁) := by linarith [h_rem t ht]
  rw [abs_le] at hr_bound
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of the spatial characteristic map `y ↦ (vpCharFlow a b E t₀ (y, w) t).1`
on short time intervals `M * (b - a) ^ 2 ≤ 1 / 2`. -/
theorem strictMono_vpCharFlow_fst_shortTime (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hshort : M * (b - a) ^ 2 ≤ 1 / 2)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (w : ℝ) :
    StrictMono (fun y ↦ (vpCharFlow a b E t₀ (y, w) t).1) := fun _ _ hlt ↦ by
  linarith [(vpCharFlow_fst_biLipschitz_shortTime ht₀ ht hM hshort hE_cont hE_lip w hlt.le).1]

/-- Surjectivity of `y ↦ (vpCharFlow a b E t₀ (y, w) t).1` on short time intervals. -/
theorem surjective_vpCharFlow_fst_shortTime (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hshort : M * (b - a) ^ 2 ≤ 1 / 2)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (w : ℝ) :
    Surjective (fun y ↦ (vpCharFlow a b E t₀ (y, w) t).1) := by
  intro x
  let f : ℝ → ℝ := fun y ↦ (vpCharFlow a b E t₀ (y, w) t).1
  have hf_cont : Continuous f :=
    continuous_fst.comp ((continuous_vpCharFlow_initState ht₀ ht hE_cont hE_lip).comp
      (continuous_id.prodMk continuous_const))
  set R : ℝ := (3 / 2 : ℝ) * |x - f 0| + 1
  have hR_pos : 0 < R := by positivity
  have hlo : f (-R) ≤ x := by
    have hbi := (vpCharFlow_fst_biLipschitz_shortTime ht₀ ht hM hshort hE_cont hE_lip w
      (by linarith : -R ≤ 0)).1
    have hdiff : -|x - f 0| ≤ x - f 0 := neg_abs_le (x - f 0)
    change (2 / 3 : ℝ) * (0 - -R) ≤ f 0 - f (-R) at hbi
    have hR_eq : R = (3 / 2 : ℝ) * |x - f 0| + 1 := rfl
    linarith
  have hhi : x ≤ f R := by
    have hbi := (vpCharFlow_fst_biLipschitz_shortTime ht₀ ht hM hshort hE_cont hE_lip w hR_pos.le).1
    have hdiff : x - f 0 ≤ |x - f 0| := le_abs_self (x - f 0)
    change (2 / 3 : ℝ) * (R - 0) ≤ f R - f 0 at hbi
    have hR_eq : R = (3 / 2 : ℝ) * |x - f 0| + 1 := rfl
    linarith
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hf_cont.continuousOn ⟨hlo, hhi⟩
  exact ⟨y, hy⟩

/-- Bijectivity of `y ↦ (vpCharFlow a b E t₀ (y, w) t).1` on short time intervals. -/
theorem bijective_vpCharFlow_fst_shortTime (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hshort : M * (b - a) ^ 2 ≤ 1 / 2)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (w : ℝ) :
    Bijective (fun y ↦ (vpCharFlow a b E t₀ (y, w) t).1) :=
  ⟨(strictMono_vpCharFlow_fst_shortTime ht₀ ht hM hshort hE_cont hE_lip w).injective,
    surjective_vpCharFlow_fst_shortTime ht₀ ht hM hshort hE_cont hE_lip w⟩

/-- Unique spatial inverse `vpCharPosInv a b E t₀ t w x` solving
`(vpCharFlow a b E t₀ (y, w) t).1 = x` when a solution exists (and defaulting to `x` otherwise). -/
@[expose]
noncomputable def vpCharPosInv (a b : ℝ) (E : ℝ → ℝ → ℝ) (t₀ t w x : ℝ) : ℝ :=
  @dite _ (∃ y : ℝ, (vpCharFlow a b E t₀ (y, w) t).1 = x) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ x)

/-- Defining equality for `vpCharPosInv`. -/
theorem vpCharPosInv_def (a b : ℝ) (E : ℝ → ℝ → ℝ) (t₀ t w x : ℝ) :
    vpCharPosInv a b E t₀ t w x =
      @dite _ (∃ y : ℝ, (vpCharFlow a b E t₀ (y, w) t).1 = x) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ x) := rfl

/-- Right-inverse property of `vpCharPosInv` on short time intervals. -/
theorem vpCharPosInv_spec (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hshort : M * (b - a) ^ 2 ≤ 1 / 2)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (w x : ℝ) :
    (vpCharFlow a b E t₀ (vpCharPosInv a b E t₀ t w x, w) t).1 = x := by
  have hex := surjective_vpCharFlow_fst_shortTime ht₀ ht hM hshort hE_cont hE_lip w x
  rw [vpCharPosInv_def, dite_eq_left hex]; exact Classical.choose_spec hex

/-- Left-inverse property of `vpCharPosInv` on short time intervals. -/
theorem vpCharPosInv_left_inv (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hshort : M * (b - a) ^ 2 ≤ 1 / 2)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (w y : ℝ) :
    vpCharPosInv a b E t₀ t w (vpCharFlow a b E t₀ (y, w) t).1 = y :=
  (strictMono_vpCharFlow_fst_shortTime ht₀ ht hM hshort hE_cont hE_lip w).injective
    (vpCharPosInv_spec ht₀ ht hM hshort hE_cont hE_lip w _)

/-- Lipschitz constant `3 / 2` for the spatial inverse `vpCharPosInv` on short time intervals. -/
theorem abs_vpCharPosInv_sub_le (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hshort : M * (b - a) ^ 2 ≤ 1 / 2)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (w x₁ x₂ : ℝ) :
    |vpCharPosInv a b E t₀ t w x₁ - vpCharPosInv a b E t₀ t w x₂| ≤ (3 / 2 : ℝ) * |x₁ - x₂| := by
  set y₁ := vpCharPosInv a b E t₀ t w x₁
  set y₂ := vpCharPosInv a b E t₀ t w x₂
  have hx₁ := vpCharPosInv_spec ht₀ ht hM hshort hE_cont hE_lip w x₁
  have hx₂ := vpCharPosInv_spec ht₀ ht hM hshort hE_cont hE_lip w x₂
  rcases le_total y₁ y₂ with hle | hle
  · have hbi := (vpCharFlow_fst_biLipschitz_shortTime ht₀ ht hM hshort hE_cont hE_lip w hle).1
    rw [hx₁, hx₂] at hbi
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm,
      abs_of_nonneg (by linarith)]; linarith
  · have hbi := (vpCharFlow_fst_biLipschitz_shortTime ht₀ ht hM hshort hE_cont hE_lip w hle).1
    rw [hx₁, hx₂] at hbi
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by linarith)]; linarith

/-- Bundled homeomorphism `ℝ ≃ₜ ℝ` realizing `y ↦ (vpCharFlow a b E t₀ (y, w) t).1` and its
inverse `vpCharPosInv a b E t₀ t w` on short time intervals `M * (b - a) ^ 2 ≤ 1 / 2`. -/
@[expose]
noncomputable def vpCharPosHomeomorph (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hshort : M * (b - a) ^ 2 ≤ 1 / 2)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (w : ℝ) :
    ℝ ≃ₜ ℝ where
  toFun := fun y ↦ (vpCharFlow a b E t₀ (y, w) t).1
  invFun := vpCharPosInv a b E t₀ t w
  left_inv := vpCharPosInv_left_inv ht₀ ht hM hshort hE_cont hE_lip w
  right_inv := vpCharPosInv_spec ht₀ ht hM hshort hE_cont hE_lip w
  continuous_toFun := continuous_fst.comp
    ((continuous_vpCharFlow_initState ht₀ ht hE_cont hE_lip).comp
      (continuous_id.prodMk continuous_const))
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := (3 / 2 : ℝ≥0)) fun x₁ x₂ ↦ by
      simpa only [Real.dist_eq, NNReal.coe_div, NNReal.coe_ofNat] using
        abs_vpCharPosInv_sub_le ht₀ ht hM hshort hE_cont hE_lip w x₁ x₂).continuous

@[simp, grind =]
theorem vpCharPosHomeomorph_apply (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hshort : M * (b - a) ^ 2 ≤ 1 / 2)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (w y : ℝ) :
    vpCharPosHomeomorph ht₀ ht hM hshort hE_cont hE_lip w y =
      (vpCharFlow a b E t₀ (y, w) t).1 := rfl

@[simp, grind =]
theorem vpCharPosHomeomorph_symm_apply (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hshort : M * (b - a) ^ 2 ≤ 1 / 2)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|) (w x : ℝ) :
    (vpCharPosHomeomorph ht₀ ht hM hshort hE_cont hE_lip w).symm x =
      vpCharPosInv a b E t₀ t w x := rfl

end BoundsAndMonotonicity

/-! ### 3. Symplectic Euler Shear Splitting and Liouville's Theorem -/

section SymplecticAndLiouville

variable {a b M R t₀ t : ℝ} {E : ℝ → ℝ → ℝ}

/-- Free-drift shear map `(x, v) ↦ (x + h * v, v)` on `ℝ × ℝ`. -/
@[expose]
def vpDriftStep (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + h * p.2, p.2)

/-- Defining equality for `vpDriftStep`. -/
theorem vpDriftStep_def (h : ℝ) (p : ℝ × ℝ) : vpDriftStep h p = (p.1 + h * p.2, p.2) := rfl

@[simp, grind =]
theorem vpDriftStep_fst (h : ℝ) (p : ℝ × ℝ) : (vpDriftStep h p).1 = p.1 + h * p.2 := rfl

@[simp, grind =]
theorem vpDriftStep_snd (h : ℝ) (p : ℝ × ℝ) : (vpDriftStep h p).2 = p.2 := rfl

@[simp, grind =]
theorem vpDriftStep_comp_neg (h : ℝ) (p : ℝ × ℝ) : vpDriftStep (-h) (vpDriftStep h p) = p := by
  ext <;> simp [vpDriftStep_def]

@[simp, grind =]
theorem vpDriftStep_neg_comp (h : ℝ) (p : ℝ × ℝ) : vpDriftStep h (vpDriftStep (-h) p) = p := by
  ext <;> simp [vpDriftStep_def]

/-- Velocity-kick shear map `(x, v) ↦ (x, v - h * E s x)` on `ℝ × ℝ`. -/
@[expose]
def vpKickStep (E : ℝ → ℝ → ℝ) (s h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 - h * E s p.1)

/-- Defining equality for `vpKickStep`. -/
theorem vpKickStep_def (E : ℝ → ℝ → ℝ) (s h : ℝ) (p : ℝ × ℝ) :
    vpKickStep E s h p = (p.1, p.2 - h * E s p.1) := rfl

@[simp, grind =]
theorem vpKickStep_fst (E : ℝ → ℝ → ℝ) (s h : ℝ) (p : ℝ × ℝ) : (vpKickStep E s h p).1 = p.1 := rfl

@[simp, grind =]
theorem vpKickStep_snd (E : ℝ → ℝ → ℝ) (s h : ℝ) (p : ℝ × ℝ) :
    (vpKickStep E s h p).2 = p.2 - h * E s p.1 := rfl

@[simp, grind =]
theorem vpKickStep_comp_neg (E : ℝ → ℝ → ℝ) (s h : ℝ) (p : ℝ × ℝ) :
    vpKickStep E s (-h) (vpKickStep E s h p) = p := by
  ext <;> simp [vpKickStep_def]

@[simp, grind =]
theorem vpKickStep_neg_comp (E : ℝ → ℝ → ℝ) (s h : ℝ) (p : ℝ × ℝ) :
    vpKickStep E s h (vpKickStep E s (-h) p) = p := by
  ext <;> simp [vpKickStep_def]

/-- The drift shear `vpDriftStep h` preserves Lebesgue product measure `volume.prod volume` on
`ℝ × ℝ`. -/
theorem measurePreserving_vpDriftStep (h : ℝ) :
    MeasurePreserving (vpDriftStep h)
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  have hmeas : Measurable (vpDriftStep h) := by unfold vpDriftStep; fun_prop
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun v ↦ ?_
  have hpre : (fun x ↦ (x, v)) ⁻¹' (vpDriftStep h ⁻¹' s) =
      (fun x ↦ x + h * v) ⁻¹' ((fun x ↦ (x, v)) ⁻¹' s) := rfl
  rw [hpre, MeasureTheory.measure_preimage_add_right]

/-- The velocity-kick shear `vpKickStep E s h` preserves Lebesgue product measure
`volume.prod volume` on `ℝ × ℝ` for any measurable field slice `E s`. -/
theorem measurePreserving_vpKickStep {s : ℝ} (hE_meas : Measurable (E s)) (h : ℝ) :
    MeasurePreserving (vpKickStep E s h)
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  have hmeas : Measurable (vpKickStep E s h) :=
    measurable_fst.prodMk (measurable_snd.sub (measurable_const.mul (hE_meas.comp measurable_fst)))
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA, Measure.prod_apply (hmeas hA), Measure.prod_apply hA]
  refine lintegral_congr fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' (vpKickStep E s h ⁻¹' A) =
      (fun v ↦ v + -(h * E s x)) ⁻¹' (Prod.mk x ⁻¹' A) := by
    ext v; simp [vpKickStep_def, sub_eq_add_neg]
  rw [hpre, MeasureTheory.measure_preimage_add_right]

/-- One symplectic Euler step `p ↦ vpKickStep E s h (vpDriftStep h p)`. -/
def vpSympStep (E : ℝ → ℝ → ℝ) (s h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  vpKickStep E s h (vpDriftStep h p)

/-- Exact inverse of one symplectic Euler step `vpSympStep`. -/
def vpSympStepInv (E : ℝ → ℝ → ℝ) (s h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  vpDriftStep (-h) (vpKickStep E s (-h) p)

/-- `k`-step symplectic Euler iterate from `t₀` with step size `h`. -/
def vpSympEulerIter (E : ℝ → ℝ → ℝ) (t₀ h : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | k + 1, p => vpSympStep E (t₀ + (k : ℝ) * h) h (vpSympEulerIter E t₀ h k p)

/-- Exact inverse `k`-step symplectic Euler iterate from `t₀` with step size `h`. -/
def vpSympEulerIterInv (E : ℝ → ℝ → ℝ) (t₀ h : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | k + 1, p => vpSympEulerIterInv E t₀ h k (vpSympStepInv E (t₀ + (k : ℝ) * h) h p)

/-- `N`-step symplectic Euler approximation to `vpCharFlow a b E t₀ · t` on `ℝ × ℝ`. -/
@[expose]
noncomputable def vpSympEuler (E : ℝ → ℝ → ℝ) (t₀ t : ℝ) (N : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  vpSympEulerIter E t₀ ((t - t₀) / N) N p

/-- Exact inverse of the `N`-step symplectic Euler map `vpSympEuler E t₀ t N`. -/
@[expose]
noncomputable def vpSympEulerInv (E : ℝ → ℝ → ℝ) (t₀ t : ℝ) (N : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  vpSympEulerIterInv E t₀ ((t - t₀) / N) N p

/-- Defining equality for `vpSympEuler`. -/
theorem vpSympEuler_def (E : ℝ → ℝ → ℝ) (t₀ t : ℝ) (N : ℕ) (p : ℝ × ℝ) :
    vpSympEuler E t₀ t N p = vpSympEulerIter E t₀ ((t - t₀) / N) N p := rfl

/-- Defining equality for `vpSympEulerInv`. -/
theorem vpSympEulerInv_def (E : ℝ → ℝ → ℝ) (t₀ t : ℝ) (N : ℕ) (p : ℝ × ℝ) :
    vpSympEulerInv E t₀ t N p = vpSympEulerIterInv E t₀ ((t - t₀) / N) N p := rfl

private lemma vpSympEulerIterInv_comp (E : ℝ → ℝ → ℝ) (t₀ h : ℝ) :
    ∀ k : ℕ, ∀ p, vpSympEulerIterInv E t₀ h k (vpSympEulerIter E t₀ h k p) = p
  | 0, _ => rfl
  | k + 1, p => by
    simp only [vpSympEulerIter, vpSympEulerIterInv, vpSympStep, vpSympStepInv,
      vpKickStep_comp_neg, vpDriftStep_comp_neg]
    exact vpSympEulerIterInv_comp E t₀ h k p

private lemma vpSympEulerIter_comp_inv (E : ℝ → ℝ → ℝ) (t₀ h : ℝ) :
    ∀ k : ℕ, ∀ p, vpSympEulerIter E t₀ h k (vpSympEulerIterInv E t₀ h k p) = p
  | 0, _ => rfl
  | k + 1, p => by
    simp only [vpSympEulerIter, vpSympEulerIterInv, vpSympStep, vpSympStepInv]
    rw [vpSympEulerIter_comp_inv E t₀ h k, vpDriftStep_neg_comp, vpKickStep_neg_comp]

@[simp, grind =]
theorem vpSympEulerInv_vpSympEuler (E : ℝ → ℝ → ℝ) (t₀ t : ℝ) (N : ℕ) (p : ℝ × ℝ) :
    vpSympEulerInv E t₀ t N (vpSympEuler E t₀ t N p) = p := by
  rw [vpSympEuler_def, vpSympEulerInv_def]; exact vpSympEulerIterInv_comp E t₀ ((t - t₀) / N) N p

@[simp, grind =]
theorem vpSympEuler_vpSympEulerInv (E : ℝ → ℝ → ℝ) (t₀ t : ℝ) (N : ℕ) (p : ℝ × ℝ) :
    vpSympEuler E t₀ t N (vpSympEulerInv E t₀ t N p) = p := by
  rw [vpSympEuler_def, vpSympEulerInv_def]; exact vpSympEulerIter_comp_inv E t₀ ((t - t₀) / N) N p

private lemma measurePreserving_vpSympEulerIter {h : ℝ} :
    ∀ k : ℕ, (∀ j : ℕ, j < k → Measurable (E (t₀ + (j : ℝ) * h))) →
      MeasurePreserving (vpSympEulerIter E t₀ h k)
        ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume)
  | 0, _ => MeasurePreserving.id _
  | k + 1, hmeas =>
    ((measurePreserving_vpKickStep (hmeas k (Nat.lt_succ_self k)) h).comp
      (measurePreserving_vpDriftStep h)).comp
      (measurePreserving_vpSympEulerIter k fun j hj ↦ hmeas j (Nat.lt_succ_of_lt hj))

private lemma measurePreserving_vpSympEulerIterInv {h : ℝ} :
    ∀ k : ℕ, (∀ j : ℕ, j < k → Measurable (E (t₀ + (j : ℝ) * h))) →
      MeasurePreserving (vpSympEulerIterInv E t₀ h k)
        ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume)
  | 0, _ => MeasurePreserving.id _
  | k + 1, hmeas =>
    (measurePreserving_vpSympEulerIterInv k fun j hj ↦ hmeas j (Nat.lt_succ_of_lt hj)).comp
      ((measurePreserving_vpDriftStep (-h)).comp
        (measurePreserving_vpKickStep (hmeas k (Nat.lt_succ_self k)) (-h)))

private lemma sympGrid_mem_Icc (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    t₀ + (j : ℝ) * ((t - t₀) / (N : ℝ)) ∈ Icc a b := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hθ0 : (0 : ℝ) ≤ (j : ℝ) / (N : ℝ) := by positivity
  have hθ1 : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (Nat.cast_le.mpr hj)
  have heq : t₀ + (j : ℝ) * ((t - t₀) / (N : ℝ)) =
      (1 - (j : ℝ) / (N : ℝ)) * t₀ + ((j : ℝ) / (N : ℝ)) * t := by ring
  rw [heq]; exact ⟨by nlinarith [ht₀.1, ht.1], by nlinarith [ht₀.2, ht.2]⟩

private lemma continuous_E_slice {s : ℝ} (hs : s ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ)) : Continuous (E s) :=
  hE_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hs, mem_univ x⟩

/-- The `N`-step symplectic Euler map `vpSympEuler E t₀ t N` preserves Lebesgue product measure
`volume.prod volume` on `ℝ × ℝ`. -/
theorem measurePreserving_vpSympEuler (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ)) (N : ℕ) :
    MeasurePreserving (vpSympEuler E t₀ t N)
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (show vpSympEuler E t₀ t 0 = id from rfl) ▸
      MeasurePreserving.id ((volume : Measure ℝ).prod volume)
  · rw [show vpSympEuler E t₀ t N = vpSympEulerIter E t₀ ((t - t₀) / N) N from rfl]
    exact measurePreserving_vpSympEulerIter N fun j hj ↦
      (continuous_E_slice (sympGrid_mem_Icc ht₀ ht hN hj.le) hE_cont).measurable

/-- The exact inverse `N`-step symplectic Euler map `vpSympEulerInv E t₀ t N` preserves Lebesgue
product measure `volume.prod volume` on `ℝ × ℝ`. -/
theorem measurePreserving_vpSympEulerInv (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ)) (N : ℕ) :
    MeasurePreserving (vpSympEulerInv E t₀ t N)
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (show vpSympEulerInv E t₀ t 0 = id from rfl) ▸
      MeasurePreserving.id ((volume : Measure ℝ).prod volume)
  · rw [show vpSympEulerInv E t₀ t N = vpSympEulerIterInv E t₀ ((t - t₀) / N) N from rfl]
    exact measurePreserving_vpSympEulerIterInv N fun j hj ↦
      (continuous_E_slice (sympGrid_mem_Icc ht₀ ht hN hj.le) hE_cont).measurable

private lemma discrete_gronwall {e : ℕ → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h0 : e 0 = 0) (hstep : ∀ k, e (k + 1) ≤ (1 + α) * e k + β) :
    ∀ k, e k ≤ (k : ℝ) * β * Real.exp ((k : ℝ) * α) := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have h1a : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
    have h1a_nn : 0 ≤ 1 + α := by linarith
    have hexp_ge : 1 ≤ Real.exp (((k : ℝ) + 1) * α) := Real.one_le_exp (by positivity)
    have hmul : (1 + α) * Real.exp ((k : ℝ) * α) ≤ Real.exp (((k : ℝ) + 1) * α) := by
      calc (1 + α) * Real.exp ((k : ℝ) * α)
          ≤ Real.exp α * Real.exp ((k : ℝ) * α) :=
            mul_le_mul_of_nonneg_right h1a (Real.exp_pos _).le
        _ = Real.exp (((k : ℝ) + 1) * α) := by rw [← Real.exp_add]; congr 1; ring
    have hpos : 0 ≤ (k : ℝ) * β := by positivity
    have hstep1 : (1 + α) * e k + β ≤ (1 + α) * ((k : ℝ) * β * Real.exp ((k : ℝ) * α)) + β := by
      nlinarith
    calc e (k + 1) ≤ (1 + α) * e k + β := hstep k
      _ ≤ (1 + α) * ((k : ℝ) * β * Real.exp ((k : ℝ) * α)) + β := hstep1
      _ = (k : ℝ) * β * ((1 + α) * Real.exp ((k : ℝ) * α)) + β := by ring
      _ ≤ (k : ℝ) * β * Real.exp (((k : ℝ) + 1) * α) + β * Real.exp (((k : ℝ) + 1) * α) :=
          add_le_add (mul_le_mul_of_nonneg_left hmul hpos) (le_mul_of_one_le_right hβ hexp_ge)
      _ = ((k + 1 : ℕ) : ℝ) * β * Real.exp (((k + 1 : ℕ) : ℝ) * α) := by push_cast; ring

private lemma vpSympStep_lip {s h : ℝ} (hM : 0 ≤ M) (hh : |h| ≤ 1)
    (hEs_lip : ∀ x y, |E s x - E s y| ≤ M * |x - y|) (y z : ℝ × ℝ) :
    ‖vpSympStep E s h y - vpSympStep E s h z‖ ≤
      (1 + |h| * max 1 M * (1 + max 1 M)) * ‖y - z‖ := by
  set K := max 1 M
  have hK1 : 1 ≤ K := le_max_left 1 M
  have hKM : M ≤ K := le_max_right 1 M
  have hKpos : 0 ≤ K := le_trans zero_le_one hK1
  rw [Prod.norm_def, Prod.norm_def]
  simp only [vpSympStep, vpKickStep_fst, vpKickStep_snd, vpDriftStep_fst, vpDriftStep_snd,
    Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  set dn := max |y.1 - z.1| |y.2 - z.2|
  have hdx : |y.1 - z.1| ≤ dn := le_max_left _ _
  have hdv : |y.2 - z.2| ≤ dn := le_max_right _ _
  have hdn : 0 ≤ dn := le_trans (abs_nonneg _) hdx
  have hdrift : |(y.1 + h * y.2) - (z.1 + h * z.2)| ≤ (1 + |h|) * dn := by
    have heq : (y.1 + h * y.2) - (z.1 + h * z.2) = (y.1 - z.1) + h * (y.2 - z.2) := by ring
    rw [heq]
    calc |(y.1 - z.1) + h * (y.2 - z.2)| ≤ |y.1 - z.1| + |h| * |y.2 - z.2| := by
          simpa only [abs_mul] using abs_add_le (y.1 - z.1) (h * (y.2 - z.2))
      _ ≤ dn + |h| * dn := add_le_add hdx (mul_le_mul_of_nonneg_left hdv (abs_nonneg _))
      _ = (1 + |h|) * dn := by ring
  have h1K : 1 ≤ K * (1 + K) := by nlinarith
  have h1_le : (1 + |h|) * dn ≤ (1 + |h| * K * (1 + K)) * dn := by
    have hcoeff : 1 + |h| ≤ 1 + |h| * K * (1 + K) := by
      have : |h| ≤ |h| * (K * (1 + K)) := le_mul_of_one_le_right (abs_nonneg h) h1K
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff hdn
  have hkick : |(y.2 - h * E s (y.1 + h * y.2)) - (z.2 - h * E s (z.1 + h * z.2))| ≤
      (1 + |h| * K * (1 + K)) * dn := by
    have heq : (y.2 - h * E s (y.1 + h * y.2)) - (z.2 - h * E s (z.1 + h * z.2)) =
        (y.2 - z.2) - h * (E s (y.1 + h * y.2) - E s (z.1 + h * z.2)) := by ring
    rw [heq]
    have hE := (hEs_lip _ _).trans (mul_le_mul_of_nonneg_left hdrift hM)
    have hMK : M * (1 + |h|) ≤ K * (1 + K) :=
      mul_le_mul hKM (by linarith) (by positivity) hKpos
    have hE' : M * ((1 + |h|) * dn) ≤ K * ((1 + K) * dn) := by
      have := mul_le_mul_of_nonneg_right hMK hdn; linarith
    calc |(y.2 - z.2) - h * (E s (y.1 + h * y.2) - E s (z.1 + h * z.2))|
        ≤ |y.2 - z.2| + |h| * |E s (y.1 + h * y.2) - E s (z.1 + h * z.2)| := by
          simpa only [abs_mul] using abs_sub (y.2 - z.2)
            (h * (E s (y.1 + h * y.2) - E s (z.1 + h * z.2)))
      _ ≤ dn + |h| * (K * ((1 + K) * dn)) :=
          add_le_add hdv (mul_le_mul_of_nonneg_left (hE.trans hE') (abs_nonneg _))
      _ = (1 + |h| * K * (1 + K)) * dn := by ring
  exact max_le (hdrift.trans h1_le) hkick

private lemma vpSympStep_trunc {s₁ s₂ Vmax Xmax δ η : ℝ}
    (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) (hM : 0 ≤ M)
    (hVmax : 0 ≤ Vmax) (hη : 0 < η)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|)
    (hE_bdd : ∀ s ∈ Icc a b, ∀ x, |E s x| ≤ R)
    (hδ : ∀ p ∈ Icc a b ×ˢ Icc (-Xmax) Xmax, ∀ q ∈ Icc a b ×ˢ Icc (-Xmax) Xmax,
      dist p q < δ → |E p.1 p.2 - E q.1 q.2| ≤ η / 2)
    {z : ℝ × ℝ}
    (hγV : ∀ s ∈ uIcc s₁ s₂, |(vpCharFlow a b E s₁ z s).2| ≤ Vmax)
    (hγX : ∀ s ∈ uIcc s₁ s₂, (vpCharFlow a b E s₁ z s).1 ∈ Icc (-Xmax) Xmax)
    (hh_δ : |s₂ - s₁| < δ) (hhV_δ : |s₂ - s₁| * Vmax < δ)
    (hhR : |s₂ - s₁| * R ≤ η) (hhMV : |s₂ - s₁| * M * Vmax ≤ η / 2) :
    ‖vpSympStep E s₁ (s₂ - s₁) z - vpCharFlow a b E s₁ z s₂‖ ≤ |s₂ - s₁| * η := by
  set h := s₂ - s₁
  set z₂ := vpCharFlow a b E s₁ z s₂
  rw [Prod.norm_def]
  simp only [vpSympStep, vpKickStep_fst, vpKickStep_snd, vpDriftStep_fst, vpDriftStep_snd,
    Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  have hpos_err : |z.1 + h * z.2 - z₂.1| ≤ |h| * η := by
    have hdisp := abs_vpCharFlow_fst_sub_affine_le hs₁ hs₂ hE_cont hE_lip hE_bdd z
    rw [show |z.1 + h * z.2 - z₂.1| = |z₂.1 - z.1 - h * z.2| by rw [abs_sub_comm]; congr 1; ring]
    calc |z₂.1 - z.1 - h * z.2| ≤ R / 2 * h ^ 2 := hdisp
      _ = |h| * (|h| * R / 2) := by rw [← sq_abs h]; ring
      _ ≤ |h| * η := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hvel_err : |z.2 - h * E s₁ (z.1 + h * z.2) - z₂.2| ≤ |h| * η := by
    have hintV := (vpCharFlow_eq_integral hs₁ hs₂ hE_cont hE_lip z).2
    have hsub : uIcc s₁ s₂ ⊆ Icc a b := uIcc_subset_Icc hs₁ hs₂
    have hcont_E : ContinuousOn (fun s ↦ E s (vpCharFlow a b E s₁ z s).1) (uIcc s₁ s₂) :=
      (hE_cont.comp (continuousOn_id.prodMk (continuousOn_vpCharFlow hs₁ hE_cont hE_lip z).fst)
        fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub
    have hrew_int : z.2 - h * E s₁ (z.1 + h * z.2) - z₂.2 =
        ∫ s in s₁..s₂, (E s (vpCharFlow a b E s₁ z s).1 - E s₁ (z.1 + h * z.2)) := by
      have hconst : ∫ _ in s₁..s₂, E s₁ (z.1 + h * z.2) = h * E s₁ (z.1 + h * z.2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [intervalIntegral.integral_sub (hcont_E.intervalIntegrable (μ := volume))
        (continuousOn_const.intervalIntegrable (μ := volume)), hconst]; linarith
    rw [hrew_int, ← Real.norm_eq_abs, mul_comm |h| η]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_u : s ∈ uIcc s₁ s₂ := Ioc_subset_Icc_self hs
    have hs_I : s ∈ Icc a b := hsub hs_u
    rw [Real.norm_eq_abs]
    have hst : |s - s₁| ≤ |h| := by
      rcases le_total s₁ s₂ with hle | hle
      · rw [uIcc_of_le hle] at hs_u
        rw [abs_of_nonneg (sub_nonneg.mpr hs_u.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hs_u.2]
      · rw [uIcc_of_ge hle] at hs_u
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_u.2), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hs_u.1]
    have hXs : |(vpCharFlow a b E s₁ z s).1 - z.1| ≤ |h| * Vmax := by
      have hXint := (vpCharFlow_eq_integral hs₁ hs_I hE_cont hE_lip z).1
      rw [show (vpCharFlow a b E s₁ z s).1 - z.1 =
        ∫ τ in s₁..s, (vpCharFlow a b E s₁ z τ).2 by linarith, ← Real.norm_eq_abs]
      calc ‖∫ τ in s₁..s, (vpCharFlow a b E s₁ z τ).2‖ ≤ Vmax * |s - s₁| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
              rw [Real.norm_eq_abs]
              exact hγV τ (uIcc_subset_uIcc_left hs_u (Ioc_subset_Icc_self hτ))
        _ ≤ Vmax * |h| := mul_le_mul_of_nonneg_left hst hVmax
        _ = |h| * Vmax := mul_comm _ _
    have hX_z : z.1 ∈ Icc (-Xmax) Xmax := by
      simpa only [vpCharFlow_init E hs₁] using hγX s₁ left_mem_uIcc
    have huc1 : |E s (vpCharFlow a b E s₁ z s).1 - E s₁ z.1| ≤ η / 2 :=
      hδ (s, (vpCharFlow a b E s₁ z s).1) ⟨hs_I, hγX s hs_u⟩ (s₁, z.1) ⟨hs₁, hX_z⟩ (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (hst.trans_lt hh_δ) (hXs.trans_lt hhV_δ))
    have hVz : |z.2| ≤ Vmax := by simpa only [vpCharFlow_init E hs₁] using hγV s₁ left_mem_uIcc
    have hlip2 : |E s₁ z.1 - E s₁ (z.1 + h * z.2)| ≤ η / 2 := by
      calc |E s₁ z.1 - E s₁ (z.1 + h * z.2)| ≤ M * |z.1 - (z.1 + h * z.2)| := hE_lip s₁ hs₁ _ _
        _ = M * (|h| * |z.2|) := by
            rw [show z.1 - (z.1 + h * z.2) = -(h * z.2) by ring, abs_neg, abs_mul]
        _ ≤ M * (|h| * Vmax) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVz (abs_nonneg _)) hM
        _ = |h| * M * Vmax := by ring
        _ ≤ η / 2 := hhMV
    exact (abs_sub_le _ _ _).trans (by linarith)
  exact max_le hpos_err hvel_err

/-- Uniform convergence of the `N`-step symplectic Euler map `vpSympEuler E t₀ t N` to
`vpCharFlow a b E t₀ · t` on every compact box `Icc (-L) L ×ˢ Icc (-L) L`. -/
theorem vpSympEuler_tendsto_vpCharFlow (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|)
    (hE_bdd : ∀ s ∈ Icc a b, ∀ x, |E s x| ≤ R) (L : ℝ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p ∈ Icc (-L) L ×ˢ Icc (-L) L,
      ‖vpSympEuler E t₀ t N p - vpCharFlow a b E t₀ p t‖ < ε := by
  intro ε hε
  set T : ℝ := |t - t₀|
  set L' : ℝ := max L 0
  set K : ℝ := max 1 M
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set Vmax : ℝ := L' + R * (b - a)
  set Xmax : ℝ := L' + (b - a) * Vmax + R / 2 * (b - a) ^ 2 + 1
  have hVmax : 0 ≤ Vmax := by positivity
  have huc : UniformContinuousOn (uncurry E) (Icc a b ×ˢ Icc (-Xmax) Xmax) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hE_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  set Cexp : ℝ := Real.exp (K * (1 + K) * T)
  set η : ℝ := ε / (2 * (T + 1) * Cexp)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη)
  have hδ : ∀ p ∈ Icc a b ×ˢ Icc (-Xmax) Xmax, ∀ q ∈ Icc a b ×ˢ Icc (-Xmax) Xmax,
      dist p q < δ → |E p.1 p.2 - E q.1 q.2| ≤ η / 2 := fun p hp q hq hd ↦ by
    simpa only [uncurry, Real.dist_eq] using (hδ_uc p hp q hq hd).le
  set B_N : ℝ := max (max (T * (R + 1) / η) (T / δ))
    (max (T * (Vmax + 1) / δ) (max (T * M * (Vmax + 1) / (η / 2)) (max T 1)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt B_N
  refine ⟨N₀ + 1, fun N hN p hp ↦ ?_⟩
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_gt : B_N < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast (show N₀ ≤ N by omega))
  set h : ℝ := (t - t₀) / (N : ℝ)
  have habs_h : |h| = T / (N : ℝ) := by rw [abs_div, Nat.abs_cast]
  have hh_le_1 : |h| ≤ 1 := by
    rw [habs_h, div_le_one hN_real]
    have hT : T ≤ B_N := (le_max_left T 1).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    linarith
  have hh_lt_δ : |h| < δ := by
    rw [habs_h, div_lt_iff₀ hN_real]
    have h1 : T / δ ≤ B_N := (le_max_right _ _).trans (le_max_left _ _)
    linarith [(div_lt_iff₀ hδ_pos).mp (lt_of_le_of_lt h1 hN_gt)]
  have hhV_lt_δ : |h| * Vmax < δ := by
    rw [habs_h]
    have h1 : T * (Vmax + 1) / δ ≤ B_N := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : T * (Vmax + 1) < (N : ℝ) * δ := by
      linarith [(div_lt_iff₀ hδ_pos).mp (lt_of_le_of_lt h1 hN_gt)]
    calc T / (N : ℝ) * Vmax = T * Vmax / (N : ℝ) := by ring
      _ < δ := (div_lt_iff₀ hN_real).mpr (by nlinarith [abs_nonneg (t - t₀)])
  have hhR_le : |h| * R ≤ η := by
    rw [habs_h]
    have h1 : T * (R + 1) / η ≤ B_N := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : T * (R + 1) < (N : ℝ) * η := by
      linarith [(div_lt_iff₀ hη).mp (lt_of_le_of_lt h1 hN_gt)]
    calc T / (N : ℝ) * R = T * R / (N : ℝ) := by ring
      _ ≤ η := (div_le_iff₀ hN_real).mpr (by nlinarith [abs_nonneg (t - t₀)])
  have hhMV_le : |h| * M * Vmax ≤ η / 2 := by
    rw [habs_h]
    have h1 : T * M * (Vmax + 1) / (η / 2) ≤ B_N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : T * M * (Vmax + 1) < (N : ℝ) * (η / 2) := by
      linarith [(div_lt_iff₀ (half_pos hη)).mp (lt_of_le_of_lt h1 hN_gt)]
    calc T / (N : ℝ) * M * Vmax = T * M * Vmax / (N : ℝ) := by ring
      _ ≤ η / 2 := (div_le_iff₀ hN_real).mpr (by nlinarith [abs_nonneg (t - t₀)])
  let γ : ℝ → ℝ × ℝ := vpCharFlow a b E t₀ p
  let tk : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * h
  let e : ℕ → ℝ := fun k ↦ if k ≤ N then ‖vpSympEulerIter E t₀ h k p - γ (tk k)‖ else 0
  have he0 : e 0 = 0 := by
    simp only [e, Nat.zero_le, ↓reduceIte, vpSympEulerIter, tk, γ, Nat.cast_zero, zero_mul,
      add_zero, vpCharFlow_init E ht₀, sub_self, norm_zero]
  have hp1 : |p.1| ≤ L' :=
    abs_le.mpr ⟨by linarith [hp.1.1, le_max_left L 0], by linarith [hp.1.2, le_max_left L 0]⟩
  have hp2 : |p.2| ≤ L' :=
    abs_le.mpr ⟨by linarith [hp.2.1, le_max_left L 0], by linarith [hp.2.2, le_max_left L 0]⟩
  have hγV : ∀ s ∈ Icc a b, |(γ s).2| ≤ Vmax := fun s hs ↦ by
    have hv := abs_vpCharFlow_snd_sub_le ht₀ hs hE_cont hE_lip hE_bdd p
    have hts : |s - t₀| ≤ b - a :=
      abs_le.mpr ⟨by linarith [hs.1, ht₀.2], by linarith [hs.2, ht₀.1]⟩
    have htri : |(γ s).2| ≤ |p.2| + |(γ s).2 - p.2| := by
      simpa only [add_sub_cancel] using abs_add_le p.2 ((γ s).2 - p.2)
    have hRts : R * |s - t₀| ≤ R * (b - a) := mul_le_mul_of_nonneg_left hts hR
    linarith
  have hγX : ∀ s ∈ Icc a b, (γ s).1 ∈ Icc (-Xmax) Xmax := fun s hs ↦ by
    have hx := abs_vpCharFlow_fst_sub_affine_le ht₀ hs hE_cont hE_lip hE_bdd p
    have hts : |s - t₀| ≤ b - a :=
      abs_le.mpr ⟨by linarith [hs.1, ht₀.2], by linarith [hs.2, ht₀.1]⟩
    have hsq : (s - t₀) ^ 2 ≤ (b - a) ^ 2 := by nlinarith [sq_abs (s - t₀), abs_nonneg (s - t₀)]
    have htri : |(γ s).1| ≤ |p.1| + |s - t₀| * |p.2| + |(γ s).1 - p.1 - (s - t₀) * p.2| := by
      have h1 := abs_add_le (p.1 + (s - t₀) * p.2) ((γ s).1 - p.1 - (s - t₀) * p.2)
      have h2 := abs_add_le p.1 ((s - t₀) * p.2); rw [abs_mul] at h2
      rw [show p.1 + (s - t₀) * p.2 + ((γ s).1 - p.1 - (s - t₀) * p.2) = (γ s).1 by ring] at h1
      linarith
    have hp2V : |p.2| ≤ Vmax := hp2.trans (by linarith [mul_nonneg hR (sub_nonneg.mpr hab)])
    have hprod : |s - t₀| * |p.2| ≤ (b - a) * Vmax :=
      mul_le_mul hts hp2V (abs_nonneg _) (sub_nonneg.mpr hab)
    have hRsq : R / 2 * (s - t₀) ^ 2 ≤ R / 2 * (b - a) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hXdef : Xmax = L' + (b - a) * Vmax + R / 2 * (b - a) ^ 2 + 1 := rfl
    exact abs_le.mp (by linarith)
  have hK_nn : 0 ≤ K := le_trans zero_le_one (le_max_left 1 M)
  have hstep : ∀ k, e (k + 1) ≤ (1 + |h| * K * (1 + K)) * e k + |h| * η := by
    intro k
    by_cases hk1 : k + 1 ≤ N
    · have hk : k ≤ N := Nat.le_of_succ_le hk1
      simp only [e, hk1, hk, ↓reduceIte]
      have htk : tk k ∈ Icc a b := sympGrid_mem_Icc ht₀ ht hN_pos hk
      have htk1 : tk (k + 1) ∈ Icc a b := sympGrid_mem_Icc ht₀ ht hN_pos hk1
      have hdiff : tk (k + 1) - tk k = h := by simp only [tk]; push_cast; ring
      have hcomp : ∀ s ∈ Icc a b, vpCharFlow a b E (tk k) (γ (tk k)) s = γ s :=
        fun s hs ↦ vpCharFlow_comp ht₀ htk hs hE_cont hE_lip p
      have htri : ‖vpSympStep E (tk k) h (vpSympEulerIter E t₀ h k p) - γ (tk (k + 1))‖ ≤
          ‖vpSympStep E (tk k) h (vpSympEulerIter E t₀ h k p) - vpSympStep E (tk k) h (γ (tk k))‖ +
          ‖vpSympStep E (tk k) h (γ (tk k)) - γ (tk (k + 1))‖ := by
        rw [← sub_add_sub_cancel _ (vpSympStep E (tk k) h (γ (tk k)))]; exact norm_add_le _ _
      have hstab := vpSympStep_lip hM hh_le_1 (hE_lip (tk k) htk)
        (vpSympEulerIter E t₀ h k p) (γ (tk k))
      have htrunc : ‖vpSympStep E (tk k) h (γ (tk k)) - γ (tk (k + 1))‖ ≤ |h| * η := by
        rw [← hcomp (tk (k + 1)) htk1, ← hdiff]
        exact vpSympStep_trunc htk htk1 hM hVmax hη hE_cont hE_lip hE_bdd hδ
          (fun s hs ↦ by
            have hsI := uIcc_subset_Icc htk htk1 hs; rw [hcomp s hsI]; exact hγV s hsI)
          (fun s hs ↦ by
            have hsI := uIcc_subset_Icc htk htk1 hs; rw [hcomp s hsI]; exact hγX s hsI)
          (by rwa [hdiff]) (by rwa [hdiff]) (by rwa [hdiff]) (by rwa [hdiff])
      exact htri.trans (add_le_add hstab htrunc)
    · simp only [e, hk1, ↓reduceIte]
      have h1 : 0 ≤ e k := by by_cases hk : k ≤ N <;> simp [e, hk]
      positivity
  have hgr := discrete_gronwall (α := |h| * K * (1 + K)) (β := |h| * η)
    (by positivity) (by positivity) he0 hstep N
  have htkN : tk N = t := by simp only [tk, h]; field_simp [hN_real.ne']; ring
  have heN : e N = ‖vpSympEuler E t₀ t N p - vpCharFlow a b E t₀ p t‖ := by
    rw [vpSympEuler_def]; simp only [e, le_refl, ↓reduceIte, γ, htkN]; rfl
  have hNh : (N : ℝ) * |h| = T := by rw [habs_h]; field_simp [hN_real.ne']
  rw [heN] at hgr
  have hgr_simp : (N : ℝ) * (|h| * η) * Real.exp ((N : ℝ) * (|h| * K * (1 + K))) =
      T * η * Cexp := by
    have h1 : (N : ℝ) * (|h| * η) = T * η := by rw [← mul_assoc, hNh]
    have h2 : (N : ℝ) * (|h| * K * (1 + K)) = K * (1 + K) * T := by
      calc (N : ℝ) * (|h| * K * (1 + K)) = ((N : ℝ) * |h|) * (K * (1 + K)) := by ring
        _ = K * (1 + K) * T := by rw [hNh]; ring
    rw [h1, h2]
  rw [hgr_simp] at hgr
  have hT_nn : 0 ≤ T := abs_nonneg _
  have hCexp_pos : 0 < Cexp := Real.exp_pos _
  have h1 : T * η * Cexp = ε / 2 * (T / (T + 1)) := by
    simp only [η]; field_simp [hCexp_pos.ne', (show T + 1 ≠ 0 by positivity)]
  have h2 : T / (T + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith [show ε / 2 * (T / (T + 1)) < ε / 2 by nlinarith]

private lemma vpSympEuler_preimage_box {L₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hR : 0 ≤ R) (hL₀ : 0 ≤ L₀) (hE_bdd : ∀ s ∈ Icc a b, ∀ x, |E s x| ≤ R)
    {N : ℕ} (hN : 0 < N) {p : ℝ × ℝ} (hp : ‖vpSympEuler E t₀ t N p‖ ≤ L₀) :
    p ∈ Icc (-(L₀ + |t - t₀| * (L₀ + R * |t - t₀|) + R * |t - t₀|))
            (L₀ + |t - t₀| * (L₀ + R * |t - t₀|) + R * |t - t₀|) ×ˢ
        Icc (-(L₀ + |t - t₀| * (L₀ + R * |t - t₀|) + R * |t - t₀|))
            (L₀ + |t - t₀| * (L₀ + R * |t - t₀|) + R * |t - t₀|) := by
  set T := |t - t₀|
  set h := (t - t₀) / (N : ℝ)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have habs_h : |h| = T / (N : ℝ) := by rw [abs_div, Nat.abs_cast]
  have hNh : (N : ℝ) * |h| = T := by rw [habs_h]; field_simp [hN_real.ne']
  have hstep_v : ∀ k ≤ N,
      |(vpSympEulerIter E t₀ h k p).2 - (vpSympEulerIter E t₀ h N p).2| ≤
        ((N - k : ℕ) : ℝ) * (|h| * R) := by
    intro k hk
    induction hk' : N - k generalizing k with
    | zero =>
      have hkN : k = N := by omega
      subst hkN; simp
    | succ m ih =>
      have hlt : k < N := by omega
      have ih' := ih (k + 1) (by omega) (by omega)
      have htk : t₀ + (k : ℝ) * h ∈ Icc a b := sympGrid_mem_Icc ht₀ ht hN hlt.le
      have hdv : |(vpSympEulerIter E t₀ h k p).2 - (vpSympEulerIter E t₀ h (k + 1) p).2| ≤
          |h| * R := by
        simp only [vpSympEulerIter, vpSympStep, vpKickStep_snd, vpDriftStep_snd, sub_sub_cancel,
          abs_mul]
        exact mul_le_mul_of_nonneg_left (hE_bdd _ htk _) (abs_nonneg _)
      have htri := abs_sub_le (vpSympEulerIter E t₀ h k p).2
        (vpSympEulerIter E t₀ h (k + 1) p).2 (vpSympEulerIter E t₀ h N p).2
      push_cast; linarith
  have hv_bd : ∀ k ≤ N, |(vpSympEulerIter E t₀ h k p).2| ≤ L₀ + R * T := fun k hk ↦ by
    have hNk : ((N - k : ℕ) : ℝ) * |h| ≤ T := by
      rw [habs_h]
      calc ((N - k : ℕ) : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) := by
            gcongr; exact_mod_cast Nat.sub_le N k
        _ = T := by field_simp [hN_real.ne']
    have hvN : |(vpSympEulerIter E t₀ h N p).2| ≤ L₀ :=
      (le_max_right _ _).trans
        (by simpa only [vpSympEuler_def, Prod.norm_def, Real.norm_eq_abs] using hp)
    have htri : |(vpSympEulerIter E t₀ h k p).2| ≤ |(vpSympEulerIter E t₀ h N p).2| +
        |(vpSympEulerIter E t₀ h k p).2 - (vpSympEulerIter E t₀ h N p).2| := by
      simpa only [add_sub_cancel] using abs_add_le (vpSympEulerIter E t₀ h N p).2
        ((vpSympEulerIter E t₀ h k p).2 - (vpSympEulerIter E t₀ h N p).2)
    have h1 := hstep_v k hk
    have h2 : ((N - k : ℕ) : ℝ) * |h| * R ≤ T * R := mul_le_mul_of_nonneg_right hNk hR
    have h3 : ((N - k : ℕ) : ℝ) * (|h| * R) ≤ R * T := by linarith
    linarith
  have hstep_x : ∀ k ≤ N,
      |(vpSympEulerIter E t₀ h k p).1 - (vpSympEulerIter E t₀ h N p).1| ≤
        ((N - k : ℕ) : ℝ) * (|h| * (L₀ + R * T)) := by
    intro k hk
    induction hk' : N - k generalizing k with
    | zero =>
      have hkN : k = N := by omega
      subst hkN; simp
    | succ m ih =>
      have hlt : k < N := by omega
      have ih' := ih (k + 1) (by omega) (by omega)
      have hdx : |(vpSympEulerIter E t₀ h k p).1 - (vpSympEulerIter E t₀ h (k + 1) p).1| ≤
          |h| * (L₀ + R * T) := by
        simp only [vpSympEulerIter, vpSympStep, vpKickStep_fst, vpDriftStep_fst,
          sub_add_cancel_left, abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_left (hv_bd k hlt.le) (abs_nonneg _)
      have htri := abs_sub_le (vpSympEulerIter E t₀ h k p).1
        (vpSympEulerIter E t₀ h (k + 1) p).1 (vpSympEulerIter E t₀ h N p).1
      push_cast; linarith
  have hv0 : |p.2| ≤ L₀ + R * T := by simpa only [vpSympEulerIter] using hv_bd 0 (Nat.zero_le N)
  have hx0 : |p.1| ≤ L₀ + T * (L₀ + R * T) := by
    have h1 := hstep_x 0 (Nat.zero_le N)
    simp only [vpSympEulerIter, Nat.sub_zero] at h1
    have hxN : |(vpSympEulerIter E t₀ h N p).1| ≤ L₀ :=
      (le_max_left _ _).trans
        (by simpa only [vpSympEuler_def, Prod.norm_def, Real.norm_eq_abs] using hp)
    have htri : |p.1| ≤ |(vpSympEulerIter E t₀ h N p).1| +
        |p.1 - (vpSympEulerIter E t₀ h N p).1| := by
      simpa only [add_sub_cancel] using abs_add_le (vpSympEulerIter E t₀ h N p).1
        (p.1 - (vpSympEulerIter E t₀ h N p).1)
    have h2 : (N : ℝ) * (|h| * (L₀ + R * T)) = T * (L₀ + R * T) := by rw [← mul_assoc, hNh]
    linarith
  have hT_nn : 0 ≤ T := abs_nonneg _
  have hRT_nn : 0 ≤ R * T := mul_nonneg hR hT_nn
  have hT_prod_nn : 0 ≤ T * (L₀ + R * T) := mul_nonneg hT_nn (by linarith)
  exact ⟨abs_le.mp (by linarith), abs_le.mp (by linarith)⟩

/-- Uniform convergence of the exact inverse symplectic Euler map `vpSympEulerInv E t₀ t N` to the
backward flow `vpCharFlow a b E t · t₀` on every compact box `Icc (-L) L ×ˢ Icc (-L) L`. -/
theorem vpSympEulerInv_tendsto_vpCharFlow_inv (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|)
    (hE_bdd : ∀ s ∈ Icc a b, ∀ x, |E s x| ≤ R) (L : ℝ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q ∈ Icc (-L) L ×ˢ Icc (-L) L,
      ‖vpSympEulerInv E t₀ t N q - vpCharFlow a b E t q t₀‖ < ε := by
  intro ε hε
  set L' := max L 0
  set B := L' + |t - t₀| * (L' + R * |t - t₀|) + R * |t - t₀|
  set C := Real.exp (max 1 M * |t₀ - t|)
  have hC_pos : 0 < C := Real.exp_pos _
  obtain ⟨N₀, hN₀⟩ := vpSympEuler_tendsto_vpCharFlow ht₀ ht hM hR hE_cont hE_lip hE_bdd
    B (ε / C) (div_pos hε hC_pos)
  refine ⟨max N₀ 1, fun N hN q hq ↦ ?_⟩
  have hq_norm : ‖q‖ ≤ L' := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le
      (abs_le.mpr ⟨by linarith [hq.1.1, le_max_left L 0], by linarith [hq.1.2, le_max_left L 0]⟩)
      (abs_le.mpr ⟨by linarith [hq.2.1, le_max_left L 0], by linarith [hq.2.2, le_max_left L 0]⟩)
  set pN := vpSympEulerInv E t₀ t N q
  have hpN_box : pN ∈ Icc (-B) B ×ˢ Icc (-B) B :=
    vpSympEuler_preimage_box ht₀ ht hR (le_max_right L 0) hE_bdd
      (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN))
      (by rwa [vpSympEuler_vpSympEulerInv])
  have hlip := lipschitz_vpCharFlow_initState ht ht₀ hE_cont hE_lip
    (vpCharFlow a b E t₀ pN t) q
  rw [vpCharFlow_inv ht₀ ht hE_cont hE_lip pN, dist_eq_norm, dist_eq_norm] at hlip
  have hfwd : ‖q - vpCharFlow a b E t₀ pN t‖ < ε / C := by
    simpa only [pN, vpSympEuler_vpSympEulerInv] using
      hN₀ N ((le_max_left N₀ 1).trans hN) pN hpN_box
  rw [norm_sub_rev] at hfwd
  calc ‖pN - vpCharFlow a b E t q t₀‖
      ≤ ‖vpCharFlow a b E t₀ pN t - q‖ * C := hlip
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hfwd hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

private lemma continuous_vpSympEuler (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ)) (N : ℕ) :
    Continuous (vpSympEuler E t₀ t N) ∧ Continuous (vpSympEulerInv E t₀ t N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨(show vpSympEuler E t₀ t 0 = id from rfl) ▸ continuous_id,
      (show vpSympEulerInv E t₀ t 0 = id from rfl) ▸ continuous_id⟩
  · have hfwd : ∀ m ≤ N, Continuous (vpSympEulerIter E t₀ ((t - t₀) / N) m) := by
      intro m hm
      induction m with
      | zero => exact continuous_id
      | succ m ih =>
        have hEc := continuous_E_slice
          (sympGrid_mem_Icc ht₀ ht hN (Nat.lt_of_succ_le hm).le) hE_cont
        have hs : Continuous (vpSympStep E (t₀ + (m : ℝ) * ((t - t₀) / N)) ((t - t₀) / N)) := by
          unfold vpSympStep vpKickStep vpDriftStep; fun_prop
        exact hs.comp (ih (Nat.le_of_succ_le hm))
    have hinv : ∀ m ≤ N, Continuous (vpSympEulerIterInv E t₀ ((t - t₀) / N) m) := by
      intro m hm
      induction m with
      | zero => exact continuous_id
      | succ m ih =>
        have hEc := continuous_E_slice
          (sympGrid_mem_Icc ht₀ ht hN (Nat.lt_of_succ_le hm).le) hE_cont
        have hs : Continuous (vpSympStepInv E (t₀ + (m : ℝ) * ((t - t₀) / N)) ((t - t₀) / N)) := by
          unfold vpSympStepInv vpKickStep vpDriftStep; fun_prop
        exact (ih (Nat.le_of_succ_le hm)).comp hs
    rw [show vpSympEuler E t₀ t N = vpSympEulerIter E t₀ ((t - t₀) / N) N from rfl,
      show vpSympEulerInv E t₀ t N = vpSympEulerIterInv E t₀ ((t - t₀) / N) N from rfl]
    exact ⟨hfwd N le_rfl, hinv N le_rfl⟩

/-- **Liouville's Theorem for 1D Vlasov–Poisson**: for any continuous, bounded, uniformly
spatially Lipschitz electric field `E` on `[a, b] × ℝ` and any `t₀, t ∈ [a, b]`, the phase-space
characteristic flow `p ↦ vpCharFlow a b E t₀ p t` preserves Lebesgue product measure
`volume.prod volume` on `ℝ × ℝ`. -/
theorem measurePreserving_vpCharFlow (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|)
    (hE_bdd : ∀ s ∈ Icc a b, ∀ x, |E s x| ≤ R) :
    MeasurePreserving (fun p ↦ vpCharFlow a b E t₀ p t)
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ vpCharFlow a b E t₀ p t
  let Φinv : ℝ × ℝ → ℝ × ℝ := fun p ↦ vpCharFlow a b E t p t₀
  have hΦ_cont : Continuous Φ := continuous_vpCharFlow_initState ht₀ ht hE_cont hE_lip
  have hΦinv_cont : Continuous Φinv := continuous_vpCharFlow_initState ht ht₀ hE_cont hE_lip
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  refine ⟨hΦ_meas, ?_⟩
  have hmap_fin : IsFiniteMeasureOnCompacts (μ.map Φ) := ⟨fun K hK ↦ by
    rw [Measure.map_apply hΦ_meas hK.measurableSet]
    have hpre : Φ ⁻¹' K = Φinv '' K := by
      ext p; constructor
      · intro hp; exact ⟨Φ p, hp, vpCharFlow_inv ht₀ ht hE_cont hE_lip p⟩
      · rintro ⟨q, hq, rfl⟩
        simpa only [mem_preimage, Φ, Φinv, vpCharFlow_inv ht ht₀ hE_cont hE_lip q] using hq
    rw [hpre]; exact (hK.image hΦinv_cont).measure_lt_top⟩
  have hmap_lf : IsLocallyFiniteMeasure (μ.map Φ) :=
    isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  have hmap_reg : (μ.map Φ).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μ.map Φ)
  change μ.map Φ = μ
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hf_cont : Continuous (fun x : ℝ × ℝ ↦ (f x : ℝ)) := f.continuous
  rw [integral_map hΦ_meas.aemeasurable hf_cont.aestronglyMeasurable]
  obtain ⟨L₀, hL₀_sub⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set L₀' : ℝ := max L₀ 0
  set T : ℝ := |t - t₀|
  set B : ℝ := L₀' + T * (L₀' + R * T) + R * T
  let box : Set (ℝ × ℝ) := Icc (-B) B ×ˢ Icc (-B) B
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  let Mf : ℝ := ‖f.toBoundedContinuousFunction‖
  have hf_bound : ∀ x, |f x| ≤ Mf := fun x ↦ by
    simpa only [Real.norm_eq_abs, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply]
      using f.toBoundedContinuousFunction.norm_coe_le_norm x
  let bound : ℝ × ℝ → ℝ := box.indicator (fun _ ↦ Mf)
  have hbound_int : Integrable bound μ :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (C := Mf) (s := box) (μ := μ)
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) hbox_meas
  have hsymp_eq : ∀ N : ℕ, ∫ p, f (vpSympEuler E t₀ t (N + 1) p) ∂μ = ∫ p, f p ∂μ := fun N ↦ by
    have hmp := measurePreserving_vpSympEuler ht₀ ht hE_cont (N + 1)
    have hcont := continuous_vpSympEuler ht₀ ht hE_cont (N + 1)
    let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toFun := vpSympEuler E t₀ t (N + 1)
        invFun := vpSympEulerInv E t₀ t (N + 1)
        left_inv := vpSympEulerInv_vpSympEuler E t₀ t (N + 1)
        right_inv := vpSympEuler_vpSympEulerInv E t₀ t (N + 1)
        continuous_toFun := hcont.1
        continuous_invFun := hcont.2 }
    exact hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding f
  have htendsto : Tendsto (fun N : ℕ ↦ ∫ p, f (vpSympEuler E t₀ t (N + 1) p) ∂μ)
      atTop (𝓝 (∫ p, f (Φ p) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro N
      exact (hf_cont.comp (continuous_vpSympEuler ht₀ ht hE_cont (N + 1)).1).aestronglyMeasurable
    · intro N
      refine Eventually.of_forall fun p ↦ ?_
      by_cases hzero : f (vpSympEuler E t₀ t (N + 1) p) = 0
      · rw [hzero, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) p
      · have hq_norm : ‖vpSympEuler E t₀ t (N + 1) p‖ ≤ L₀' :=
          (mem_closedBall_zero_iff.mp (hL₀_sub (subset_tsupport f hzero))).trans (le_max_left _ _)
        have hp_box : p ∈ box :=
          vpSympEuler_preimage_box ht₀ ht hR (le_max_right L₀ 0) hE_bdd (Nat.succ_pos N) hq_norm
        simp only [bound, indicator_of_mem hp_box, Real.norm_eq_abs]; exact hf_bound _
    · refine Eventually.of_forall fun p ↦ ?_
      have hconv : Tendsto (fun N : ℕ ↦ vpSympEuler E t₀ t (N + 1) p) atTop (𝓝 (Φ p)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := vpSympEuler_tendsto_vpCharFlow ht₀ ht hM hR hE_cont hE_lip hE_bdd
          (max |p.1| |p.2|) ε hε
        refine ⟨N₀, fun N hN ↦ ?_⟩
        rw [dist_eq_norm]
        exact hN₀ (N + 1) (by omega) p
          ⟨abs_le.mp (le_max_left _ _), abs_le.mp (le_max_right _ _)⟩
      exact (hf_cont.tendsto (Φ p)).comp hconv
  have htendsto_const : Tendsto (fun N : ℕ ↦ ∫ p, f (vpSympEuler E t₀ t (N + 1) p) ∂μ)
      atTop (𝓝 (∫ p, f p ∂μ)) := by
    simpa only [hsymp_eq] using tendsto_const_nhds
  exact tendsto_nhds_unique htendsto htendsto_const

/-- Phase-space Bochner integral invariance under `vpCharFlow`:
`∫ p, g (vpCharFlow a b E t₀ p t) ∂(volume.prod volume) = ∫ p, g p ∂(volume.prod volume)`. -/
theorem integral_comp_vpCharFlow {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|)
    (hE_bdd : ∀ s ∈ Icc a b, ∀ x, |E s x| ≤ R) (g : ℝ × ℝ → G) :
    ∫ p, g (vpCharFlow a b E t₀ p t) ∂((volume : Measure ℝ).prod volume) =
      ∫ p, g p ∂((volume : Measure ℝ).prod volume) := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ vpCharFlow a b E t₀ p t
      invFun := fun p ↦ vpCharFlow a b E t p t₀
      left_inv := vpCharFlow_inv ht₀ ht hE_cont hE_lip
      right_inv := vpCharFlow_inv ht ht₀ hE_cont hE_lip
      continuous_toFun := continuous_vpCharFlow_initState ht₀ ht hE_cont hE_lip
      continuous_invFun := continuous_vpCharFlow_initState ht ht₀ hE_cont hE_lip }
  exact (measurePreserving_vpCharFlow ht₀ ht hM hR hE_cont hE_lip hE_bdd).integral_comp
    e.toMeasurableEquiv.measurableEmbedding g

/-- Phase-space Lebesgue integral (`lintegral`) invariance under `vpCharFlow`:
`∫⁻ p, f (vpCharFlow a b E t₀ p t) ∂(volume.prod volume) = ∫⁻ p, f p ∂(volume.prod volume)`. -/
theorem lintegral_comp_vpCharFlow (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hE_cont : ContinuousOn (uncurry E) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y, |E s x - E s y| ≤ M * |x - y|)
    (hE_bdd : ∀ s ∈ Icc a b, ∀ x, |E s x| ≤ R) (f : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p, f (vpCharFlow a b E t₀ p t) ∂((volume : Measure ℝ).prod volume) =
      ∫⁻ p, f p ∂((volume : Measure ℝ).prod volume) := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ vpCharFlow a b E t₀ p t
      invFun := fun p ↦ vpCharFlow a b E t p t₀
      left_inv := vpCharFlow_inv ht₀ ht hE_cont hE_lip
      right_inv := vpCharFlow_inv ht ht₀ hE_cont hE_lip
      continuous_toFun := continuous_vpCharFlow_initState ht₀ ht hE_cont hE_lip
      continuous_invFun := continuous_vpCharFlow_initState ht ht₀ hE_cont hE_lip }
  exact (measurePreserving_vpCharFlow ht₀ ht hM hR hE_cont hE_lip hE_bdd).lintegral_comp_emb
    e.toMeasurableEquiv.measurableEmbedding f

end SymplecticAndLiouville

/-! ### 4. Nontrivial Exact Witnesses: Free Streaming and Constant Electric Field -/

section ExactWitnesses

/-- Constant-field witness: for `E t x = c`, the characteristic flow on `[a, b]` is exact
parabolic motion `(x₀ + (t - t₀) * v₀ - (c / 2) * (t - t₀) ^ 2, v₀ - c * (t - t₀))`. -/
theorem vpCharFlow_const {a b t₀ t : ℝ} (c : ℝ) (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (p₀ : ℝ × ℝ) :
    vpCharFlow a b (fun _ _ ↦ c) t₀ p₀ t =
      (p₀.1 + (t - t₀) * p₀.2 - c / 2 * (t - t₀) ^ 2, p₀.2 - c * (t - t₀)) := by
  let γ : ℝ → ℝ × ℝ := fun s ↦
    (p₀.1 + (s - t₀) * p₀.2 - c / 2 * (s - t₀) ^ 2, p₀.2 - c * (s - t₀))
  have hcont : ContinuousOn γ (Icc a b) := by
    have : Continuous γ := by unfold γ; fun_prop
    exact this.continuousOn
  have hinit : γ t₀ = p₀ := by simp [γ]
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt γ (vpCharField (fun _ _ ↦ c) s (γ s)) s := fun s _ ↦ by
    have h0 : HasDerivAt (fun r : ℝ ↦ r - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
    have h1 : HasDerivAt (fun r : ℝ ↦ p₀.1 + (r - t₀) * p₀.2 - c / 2 * (r - t₀) ^ 2)
        (p₀.2 - c * (s - t₀)) s := by
      have ha : HasDerivAt (fun r : ℝ ↦ (r - t₀) * p₀.2) p₀.2 s := by simpa using h0.mul_const p₀.2
      have hb : HasDerivAt (fun r : ℝ ↦ c / 2 * (r - t₀) ^ 2) (c * (s - t₀)) s := by
        convert (h0.pow 2).const_mul (c / 2) using 1; ring
      exact (ha.const_add p₀.1).sub hb
    have h2 : HasDerivAt (fun r : ℝ ↦ p₀.2 - c * (r - t₀)) (-c) s := by
      have hc : HasDerivAt (fun r : ℝ ↦ c * (r - t₀)) c s := by simpa using h0.const_mul c
      convert (hasDerivAt_const s p₀.2).sub hc using 1; ring
    exact h1.prodMk h2
  exact (eq_vpCharFlow_of_hasDerivAt (M := 0) ht₀ continuousOn_const
    (fun _ _ _ _ ↦ by simp) hcont hinit hderiv ht).symm

/-- Free-streaming witness: for `E = 0`, the characteristic flow on `[a, b]` is straight-line
transport `(x₀ + (t - t₀) * v₀, v₀)`. -/
theorem vpCharFlow_zero {a b t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (p₀ : ℝ × ℝ) :
    vpCharFlow a b (fun _ _ ↦ 0) t₀ p₀ t = (p₀.1 + (t - t₀) * p₀.2, p₀.2) := by
  simpa only [zero_div, zero_mul, sub_zero] using vpCharFlow_const 0 ht₀ ht p₀

end ExactWitnesses

end VlasovPoisson1D
