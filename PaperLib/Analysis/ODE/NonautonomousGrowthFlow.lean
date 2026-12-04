module

public import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Locally Lipschitz Nonautonomous ODEs with Linear Growth

Nonautonomous ODEs `γ'(t) = v t (γ t)` on a real Banach space `E` for jointly continuous `v`
locally Lipschitz on closed balls with `‖v t x‖ ≤ C * (1 + ‖x‖)` (standard Lean axioms):
`ODE.radialClamp`, linear-growth Grönwall bounds, `ODE.truncatedTimeField`,
`ODE.nonautLinearGrowthFlow` (+ `ODE.nonautLinearGrowthFlowHomeomorph`, ball-local Lipschitz and
perturbation bounds, subinterval consistency), global flows `ODE.nonautLinearGrowthFlowIci` and
`ODE.nonautLinearGrowthFlowGlobal`, and exponential / quadratic blow-up witnesses.
-/

public section
noncomputable section
open Filter Function Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Radial Ball Clamp -/

section RadialClamp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial retraction onto `Metric.closedBall (0 : E) R` in a real normed space. -/
def radialClamp (R : ℝ) (x : E) : E := if ‖x‖ ≤ R then x else (R / ‖x‖) • x

/-- Defining formula for `ODE.radialClamp`. -/
theorem radialClamp_def (R : ℝ) (x : E) :
    radialClamp R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := by rfl

private lemma radialClamp_eq_radialRetraction (R : ℝ) (x : E) :
    radialClamp R x = TauCeti.radialRetraction R x := by
  by_cases hx : ‖x‖ ≤ R
  · rw [radialClamp_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
      TauCeti.radialRetraction_of_norm_le hx]
  · rw [radialClamp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
      TauCeti.radialRetraction_of_le_norm (le_of_not_ge hx)]

@[simp, grind =]
theorem radialClamp_of_norm_le {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialClamp R x = x := by
  rw [radialClamp_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

/-- Outside `Metric.closedBall 0 R`, `ODE.radialClamp R` scales `x` by `R / ‖x‖`. -/
theorem radialClamp_of_le_norm {R : ℝ} {x : E} (hx : R ≤ ‖x‖) :
    radialClamp R x = (R / ‖x‖) • x :=
  (radialClamp_eq_radialRetraction R x).trans (TauCeti.radialRetraction_of_le_norm hx)

@[simp]
theorem radialClamp_zero (R : ℝ) : radialClamp R (0 : E) = 0 := by
  rw [radialClamp_eq_radialRetraction]; simp

/-- Exact norm formula for `ODE.radialClamp R` when `0 ≤ R`. -/
theorem norm_radialClamp {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialClamp R x‖ = min ‖x‖ R := by
  rw [radialClamp_eq_radialRetraction, TauCeti.norm_radialRetraction hR x]

/-- Norm bound `‖ODE.radialClamp R x‖ ≤ R` for `0 ≤ R`. -/
theorem norm_radialClamp_le {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialClamp R x‖ ≤ R :=
  (norm_radialClamp hR x).le.trans (min_le_right _ _)

/-- `ODE.radialClamp R x` lies in `Metric.closedBall 0 R` for `0 ≤ R`. -/
theorem radialClamp_mem_closedBall {R : ℝ} (hR : 0 ≤ R) (x : E) :
    radialClamp R x ∈ closedBall (0 : E) R := mem_closedBall_zero_iff.2 (norm_radialClamp_le hR x)

/-- In any real normed space, `ODE.radialClamp R` is globally `2`-Lipschitz for `0 ≤ R`. -/
theorem lipschitzWith_radialClamp {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 2 (radialClamp (E := E) R) := by
  simpa only [funext (radialClamp_eq_radialRetraction (E := E) R)] using
    TauCeti.lipschitzWith_radialRetraction (E := E) hR

/-- `ODE.radialClamp R` is continuous on `E` for `0 ≤ R`. -/
theorem continuous_radialClamp {R : ℝ} (hR : 0 ≤ R) : Continuous (radialClamp (E := E) R) :=
  (lipschitzWith_radialClamp hR).continuous

end RadialClamp

/-! ### 2. A Priori Grönwall Linear-Growth Bound -/

section LinearGrowthGronwall
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma one_add_gronwallBound_same (δ C t : ℝ) :
    1 + gronwallBound δ C C t = (1 + δ) * Real.exp (C * t) := by
  by_cases hC : C = 0
  · subst hC; rw [congrFun (gronwallBound_K0 δ 0) t]; simp
  · rw [congrFun (gronwallBound_of_K_ne_0 hC) t, div_self hC]; ring

/-- **A priori linear-growth Grönwall bound** from derivatives within `uIcc s t`. -/
theorem one_add_norm_le_of_hasDerivWithinAt_linearGrowth {v : ℝ → E → E} {γ : ℝ → E}
    {a b s t C : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hγ : ∀ τ ∈ uIcc s t, HasDerivWithinAt γ (v τ (γ τ)) (uIcc s t) τ)
    (hbound : ∀ τ ∈ Icc a b, ∀ x : E, ‖v τ x‖ ≤ C * (1 + ‖x‖)) :
    1 + ‖γ t‖ ≤ (1 + ‖γ s‖) * Real.exp (C * |t - s|) := by
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (f := γ)
    (f' := fun τ ↦ v τ (γ τ)) (a := min s t) (b := max s t) (t₀ := s) (δ := ‖γ s‖)
    (K := C) (ε := C) Set.left_mem_uIcc hγ le_rfl
    (fun τ hτ ↦ by linarith [hbound τ (uIcc_subset_Icc hs ht hτ) (γ τ)]) t Set.right_mem_uIcc
  rw [← one_add_gronwallBound_same]; linarith

/-- **A priori linear-growth Grönwall bound** from derivatives within `Icc a b`. -/
theorem one_add_norm_le_of_hasDerivWithinAt_Icc_linearGrowth {v : ℝ → E → E} {γ : ℝ → E}
    {a b s t C : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hγ : ∀ τ ∈ Icc a b, HasDerivWithinAt γ (v τ (γ τ)) (Icc a b) τ)
    (hbound : ∀ τ ∈ Icc a b, ∀ x : E, ‖v τ x‖ ≤ C * (1 + ‖x‖)) :
    1 + ‖γ t‖ ≤ (1 + ‖γ s‖) * Real.exp (C * |t - s|) :=
  one_add_norm_le_of_hasDerivWithinAt_linearGrowth hs ht
    (fun τ hτ ↦ (hγ τ (uIcc_subset_Icc hs ht hτ)).mono (uIcc_subset_Icc hs ht)) hbound

/-- **A priori linear-growth Grönwall bound** from interior derivatives on `Ioo a b`. -/
theorem one_add_norm_le_of_hasDerivAt_Ioo_linearGrowth {v : ℝ → E → E} {γ : ℝ → E}
    {a b s t C : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_deriv : ∀ τ ∈ Ioo a b, HasDerivAt γ (v τ (γ τ)) τ)
    (hbound : ∀ τ ∈ Icc a b, ∀ x : E, ‖v τ x‖ ≤ C * (1 + ‖x‖)) :
    1 + ‖γ t‖ ≤ (1 + ‖γ s‖) * Real.exp (C * |t - s|) := by
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := γ) (f' := fun τ ↦ v τ (γ τ))
    (a := a) (b := b) (t₀ := s) (δ := ‖γ s‖) (K := C) (ε := C) hs hγ_cont hγ_deriv le_rfl
    (fun τ hτ ↦ by linarith [hbound τ (Ioo_subset_Icc_self hτ) (γ τ)]) t ht
  rw [← one_add_gronwallBound_same]; linarith

/-- **Global linear-growth Grönwall bound** for curves solving `γ' = v τ (γ τ)` on `ℝ`. -/
theorem one_add_norm_le_of_hasDerivAt_linearGrowth {v : ℝ → E → E} {γ : ℝ → E} {C : ℝ}
    (hγ : ∀ τ : ℝ, HasDerivAt γ (v τ (γ τ)) τ)
    (hbound : ∀ τ : ℝ, ∀ x : E, ‖v τ x‖ ≤ C * (1 + ‖x‖)) (s t : ℝ) :
    1 + ‖γ t‖ ≤ (1 + ‖γ s‖) * Real.exp (C * |t - s|) :=
  one_add_norm_le_of_hasDerivWithinAt_linearGrowth (a := min s t) (b := max s t)
    Set.left_mem_uIcc Set.right_mem_uIcc (fun τ _ ↦ (hγ τ).hasDerivWithinAt)
    (fun τ _ x ↦ hbound τ x)

end LinearGrowthGronwall

/-! ### 3. Truncated Vector Field and Compact-Interval Flow -/

section TruncatedField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time- and radially-clamped extension `v (projIcc a b hab t) (radialClamp R x)`. -/
def truncatedTimeField (v : ℝ → E → E) (a b : ℝ) (hab : a ≤ b) (R : ℝ) (t : ℝ) (x : E) : E :=
  v (projIcc a b hab t) (radialClamp R x)

@[simp, grind =]
theorem truncatedTimeField_apply (v : ℝ → E → E) (a b : ℝ) (hab : a ≤ b) (R : ℝ) (t : ℝ) (x : E) :
    truncatedTimeField v a b hab R t x = v (projIcc a b hab t) (radialClamp R x) := by rfl

/-- On `[a, b] × closedBall 0 R`, `ODE.truncatedTimeField` agrees identically with `v`. -/
theorem truncatedTimeField_eq_self (v : ℝ → E → E) {a b : ℝ} (hab : a ≤ b) {R : ℝ}
    {t : ℝ} (ht : t ∈ Icc a b) {x : E} (hx : ‖x‖ ≤ R) :
    truncatedTimeField v a b hab R t x = v t x := by
  rw [truncatedTimeField_apply, projIcc_of_mem hab ht, radialClamp_of_norm_le hx]

/-- Joint continuity of `ODE.truncatedTimeField` on `ℝ × E` for `0 ≤ R`. -/
theorem continuous_truncatedTimeField {v : ℝ → E → E} {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn (uncurry v) (Icc a b ×ˢ univ)) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (uncurry (truncatedTimeField v a b hab R)) :=
  hv_cont.comp_continuous
    (((continuous_subtype_val.comp (continuous_projIcc (h := hab))).comp continuous_fst).prodMk
      ((continuous_radialClamp hR).comp continuous_snd))
    fun p ↦ ⟨(projIcc a b hab p.1).2, mem_univ _⟩

/-- Uniform spatial Lipschitz property of `ODE.truncatedTimeField` on `ℝ × E` for `0 ≤ R`. -/
theorem lipschitzWith_truncatedTimeField {v : ℝ → E → E} {a b : ℝ} (hab : a ≤ b)
    (hv_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (closedBall 0 R))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, ∀ t : ℝ, LipschitzWith L (truncatedTimeField v a b hab R t) := by
  obtain ⟨L, hL⟩ := hv_lip R hR
  refine ⟨L * 2, fun t ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have h1 := (hL _ (projIcc a b hab t).2).dist_le_mul _ (radialClamp_mem_closedBall hR x) _
    (radialClamp_mem_closedBall hR y)
  have h2 : dist (radialClamp R x) (radialClamp R y) ≤ 2 * dist x y := by
    simpa only [NNReal.coe_ofNat] using (lipschitzWith_radialClamp hR).dist_le_mul x y
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)).trans_eq (by push_cast; ring)

/-- Linear-growth bound is preserved everywhere on `ℝ × E` by `ODE.truncatedTimeField`. -/
theorem norm_truncatedTimeField_le {v : ℝ → E → E} {a b : ℝ} (hab : a ≤ b) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖)) {R : ℝ} (hR : 0 ≤ R)
    (t : ℝ) (x : E) : ‖truncatedTimeField v a b hab R t x‖ ≤ C * (1 + ‖x‖) :=
  (hC _ (projIcc a b hab t).2 _).trans
    (mul_le_mul_of_nonneg_left (by linarith [norm_radialClamp hR x, min_le_left ‖x‖ R]) hC0)

/-- Uniform norm bound along `0` for `ODE.truncatedTimeField`. -/
theorem exists_norm_truncatedTimeField_zero_le {v : ℝ → E → E} {a b : ℝ} (hab : a ≤ b)
    (hv_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖)) (R : ℝ) :
    ∃ M : ℝ, ∀ t : ℝ, ‖truncatedTimeField v a b hab R t 0‖ ≤ M :=
  ⟨hv_growth.choose,
    fun t ↦ by simpa using hv_growth.choose_spec.2 _ (projIcc a b hab t).2 0⟩

end TruncatedField

section CompactIntervalFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma exp_abs_sub_le_exp {a b s u C : ℝ} (hC0 : 0 ≤ C) (hs : s ∈ Icc a b)
    (hu : u ∈ Icc a b) : Real.exp (C * |u - s|) ≤ Real.exp (C * (b - a)) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (abs_sub_le_iff.2 ⟨by linarith [hu.2, hs.1], by linarith [hs.2, hu.1]⟩) hC0)

private lemma norm_truncatedFlow_le {v : ℝ → E → E} {a b C R : ℝ} (hab : a ≤ b) (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖)) (hR0 : 0 ≤ R) {L : ℝ≥0}
    (hc : Continuous (uncurry (truncatedTimeField v a b hab R)))
    (hl : ∀ t : ℝ, LipschitzWith L (truncatedTimeField v a b hab R t))
    (hb : ∃ M : ℝ, ∀ t : ℝ, ‖truncatedTimeField v a b hab R t 0‖ ≤ M)
    {s u : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (x : E) :
    1 + ‖nonautonomousFlow (truncatedTimeField v a b hab R) hc hl hb s u x‖ ≤
      (1 + ‖x‖) * Real.exp (C * (b - a)) := by
  simpa only [nonautonomousFlow_self] using (one_add_norm_le_of_hasDerivAt_linearGrowth
    (fun τ ↦ hasDerivAt_nonautonomousFlow _ hc hl hb s τ x)
    (norm_truncatedTimeField_le hab hC0 hC hR0) s u).trans
    (mul_le_mul_of_nonneg_left (exp_abs_sub_le_exp hC0 hs hu) (by positivity))

private lemma hasDerivWithinAt_truncatedFlow {v : ℝ → E → E} {a b C R : ℝ} (hab : a ≤ b)
    (hC0 : 0 ≤ C) (hC : ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖)) {x : E}
    (hR : (1 + ‖x‖) * Real.exp (C * (b - a)) ≤ R) {L : ℝ≥0}
    (hc : Continuous (uncurry (truncatedTimeField v a b hab R)))
    (hl : ∀ t : ℝ, LipschitzWith L (truncatedTimeField v a b hab R t))
    (hb : ∃ M : ℝ, ∀ t : ℝ, ‖truncatedTimeField v a b hab R t 0‖ ≤ M)
    {s u : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    HasDerivWithinAt (fun τ ↦ nonautonomousFlow (truncatedTimeField v a b hab R) hc hl hb s τ x)
      (v u (nonautonomousFlow (truncatedTimeField v a b hab R) hc hl hb s u x)) (Icc a b) u := by
  have hbd : ‖nonautonomousFlow (truncatedTimeField v a b hab R) hc hl hb s u x‖ ≤ R := by
    linarith [norm_truncatedFlow_le hab hC0 hC ((by positivity : 0 ≤ (1 + ‖x‖) * _).trans hR)
      hc hl hb hs hu x]
  have h := (hasDerivAt_nonautonomousFlow _ hc hl hb s u x).hasDerivWithinAt (s := Icc a b)
  rwa [truncatedTimeField_eq_self v hab hu hbd] at h

section Defs

variable (v : ℝ → E → E) (a b : ℝ) (hab : a ≤ b)
  (hv_cont : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
  (hv_lip : ∀ R : ℝ, 0 ≤ R →
    ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (closedBall 0 R))
  (hv_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))

/-- **Nonautonomous flow on `[a, b]` for locally Lipschitz vector fields with linear growth**. -/
def nonautLinearGrowthFlow (s t : ℝ) (x : E) : E :=
  let R := (1 + ‖x‖) * Real.exp (hv_growth.choose * (b - a)) + 1
  nonautonomousFlow (truncatedTimeField v a b hab R)
    (continuous_truncatedTimeField hab hv_cont (by positivity))
    (lipschitzWith_truncatedTimeField hab hv_lip (by positivity)).choose_spec
    (exists_norm_truncatedTimeField_zero_le hab hv_growth R) s t x

/-- Defining formula for `ODE.nonautLinearGrowthFlow`. -/
theorem nonautLinearGrowthFlow_def (s t : ℝ) (x : E) :
    nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t x =
      let R := (1 + ‖x‖) * Real.exp (hv_growth.choose * (b - a)) + 1
      nonautonomousFlow (truncatedTimeField v a b hab R)
        (continuous_truncatedTimeField hab hv_cont (by positivity))
        (lipschitzWith_truncatedTimeField hab hv_lip (by positivity)).choose_spec
        (exists_norm_truncatedTimeField_zero_le hab hv_growth R) s t x := by rfl

@[simp, grind =]
theorem nonautLinearGrowthFlow_self (s : ℝ) (x : E) :
    nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s s x = x :=
  nonautonomousFlow_self _ _ _ _ s x

end Defs

/-- **Agreement with truncated global flow** whenever `R ≥ (1 + ‖x‖) * Real.exp (C * (b - a))`. -/
theorem nonautLinearGrowthFlow_eq_truncated (v : ℝ → E → E) {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hv_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (closedBall 0 R))
    (hv_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))
    {C R : ℝ} (hC0 : 0 ≤ C) (hC : ∀ τ ∈ Icc a b, ∀ z : E, ‖v τ z‖ ≤ C * (1 + ‖z‖))
    {x : E} (hR : (1 + ‖x‖) * Real.exp (C * (b - a)) ≤ R) {L : ℝ≥0}
    (hc : Continuous (uncurry (truncatedTimeField v a b hab R)))
    (hl : ∀ τ : ℝ, LipschitzWith L (truncatedTimeField v a b hab R τ))
    (hb : ∃ M, ∀ τ : ℝ, ‖truncatedTimeField v a b hab R τ 0‖ ≤ M)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t x =
      nonautonomousFlow (truncatedTimeField v a b hab R) hc hl hb s t x := by
  rw [nonautLinearGrowthFlow_def]
  let R₀ := (1 + ‖x‖) * Real.exp (hv_growth.choose * (b - a)) + 1
  have hR₀0 : 0 ≤ R₀ := by positivity
  have hR₀ : (1 + ‖x‖) * Real.exp (hv_growth.choose * (b - a)) ≤ R₀ := by dsimp [R₀]; linarith
  have hR0 : 0 ≤ R := (show 0 < (1 + ‖x‖) * Real.exp (C * (b - a)) by positivity).le.trans hR
  let hc₀ := continuous_truncatedTimeField hab hv_cont hR₀0
  let hl₀ := (lipschitzWith_truncatedTimeField hab hv_lip hR₀0).choose_spec
  let hb₀ := exists_norm_truncatedTimeField_zero_le hab hv_growth R₀
  let γ₁ u := nonautonomousFlow (truncatedTimeField v a b hab R₀) hc₀ hl₀ hb₀ s u x
  let γ₂ u := nonautonomousFlow (truncatedTimeField v a b hab R) hc hl hb s u x
  obtain ⟨L', hL'⟩ := hv_lip (max R₀ R) (hR₀0.trans (le_max_left _ _))
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (f := fun u ↦ γ₁ u - γ₂ u)
    (f' := fun u ↦ v u (γ₁ u) - v u (γ₂ u)) (δ := 0) (K := (L' : ℝ)) (ε := 0) hs
    (fun u hu ↦ (hasDerivWithinAt_truncatedFlow hab hv_growth.choose_spec.1
      hv_growth.choose_spec.2 hR₀ hc₀ hl₀ hb₀ hs hu).sub
      (hasDerivWithinAt_truncatedFlow hab hC0 hC hR hc hl hb hs hu)) (by simp [γ₁, γ₂])
    (fun u hu ↦ by
      have hm₁ : ‖γ₁ u‖ ≤ max R₀ R := by
        dsimp only [γ₁]; linarith [norm_truncatedFlow_le hab hv_growth.choose_spec.1
          hv_growth.choose_spec.2 hR₀0 hc₀ hl₀ hb₀ hs hu x, hR₀.trans (le_max_left R₀ R)]
      have hm₂ : ‖γ₂ u‖ ≤ max R₀ R := by
        dsimp only [γ₂]; linarith [norm_truncatedFlow_le hab hC0 hC hR0 hc hl hb hs hu x,
          hR.trans (le_max_right R₀ R)]
      simpa only [dist_eq_norm, add_zero] using (hL' u hu).dist_le_mul _
        (mem_closedBall_zero_iff.2 hm₁) _ (mem_closedBall_zero_iff.2 hm₂)) t ht
  rw [gronwallBound_ε0_δ0] at hgr; exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

section FlowAPI

variable (v : ℝ → E → E) {a b : ℝ} (hab : a ≤ b)
  (hv_cont : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
  (hv_lip : ∀ R : ℝ, 0 ≤ R →
    ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (closedBall 0 R))
  (hv_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))

/-- Continuity in the target time `t` of `ODE.nonautLinearGrowthFlow`. -/
theorem continuousOn_nonautLinearGrowthFlow_time (s : ℝ) (x : E) :
    ContinuousOn (fun t ↦ nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t x)
      (Icc a b) :=
  (continuous_nonautonomousFlow_right _ _ _ _ s x).continuousOn

/-- Within-interval derivative of `ODE.nonautLinearGrowthFlow` at every `t ∈ [a, b]`. -/
theorem hasDerivWithinAt_nonautLinearGrowthFlow {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x : E) :
    HasDerivWithinAt (fun u ↦ nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s u x)
      (v t (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t x)) (Icc a b) t := by
  let R₀ := (1 + ‖x‖) * Real.exp (hv_growth.choose * (b - a)) + 1
  have hR₀0 : 0 ≤ R₀ := by positivity
  let hc := continuous_truncatedTimeField hab hv_cont hR₀0
  let hl := (lipschitzWith_truncatedTimeField hab hv_lip hR₀0).choose_spec
  let hb := exists_norm_truncatedTimeField_zero_le hab hv_growth R₀
  have hcurve : (fun u ↦ nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s u x) =
      fun u ↦ nonautonomousFlow (truncatedTimeField v a b hab R₀) hc hl hb s u x :=
    funext fun u ↦ nonautLinearGrowthFlow_def v a b hab hv_cont hv_lip hv_growth s u x
  have hd := hasDerivWithinAt_truncatedFlow hab hv_growth.choose_spec.1 hv_growth.choose_spec.2
    (by dsimp [R₀]; linarith) hc hl hb hs ht
  rw [← congrFun hcurve t] at hd; simpa only [hcurve] using hd

/-- Interior derivative of `ODE.nonautLinearGrowthFlow` at every `t ∈ (a, b)`. -/
theorem hasDerivAt_nonautLinearGrowthFlow {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Ioo a b)
    (x : E) :
    HasDerivAt (fun u ↦ nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s u x)
      (v t (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t x)) t :=
  (hasDerivWithinAt_nonautLinearGrowthFlow v hab hv_cont hv_lip hv_growth hs
    (Ioo_subset_Icc_self ht) x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- **A priori linear-growth norm bound** for `ODE.nonautLinearGrowthFlow`. -/
theorem norm_nonautLinearGrowthFlow_le {C : ℝ}
    (hC : ∀ τ ∈ Icc a b, ∀ z : E, ‖v τ z‖ ≤ C * (1 + ‖z‖))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) :
    1 + ‖nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t x‖ ≤
      (1 + ‖x‖) * Real.exp (C * |t - s|) := by
  simpa only [nonautLinearGrowthFlow_self] using
    one_add_norm_le_of_hasDerivWithinAt_Icc_linearGrowth hs ht (fun τ hτ ↦
      hasDerivWithinAt_nonautLinearGrowthFlow v hab hv_cont hv_lip hv_growth hs hτ x) hC

private lemma norm_nonautLinearGrowthFlow_le_ball {C R₀ : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ τ ∈ Icc a b, ∀ z : E, ‖v τ z‖ ≤ C * (1 + ‖z‖))
    {s u : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) {z : E} (hz : z ∈ closedBall (0 : E) R₀) :
    nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s u z ∈
      closedBall (0 : E) ((1 + R₀) * Real.exp (C * (b - a))) := by
  rw [mem_closedBall_zero_iff] at hz ⊢
  linarith [norm_nonautLinearGrowthFlow_le v hab hv_cont hv_lip hv_growth hC hs hu z,
    mul_le_mul (by linarith : 1 + ‖z‖ ≤ 1 + R₀) (exp_abs_sub_le_exp hC0 hs hu)
      (Real.exp_pos _).le (by linarith [norm_nonneg z])]

/-- **Uniqueness on `[a, b]`**: any continuous curve `γ` solving `γ'(τ) = v τ (γ τ)` on
`(a, b)` coincides with `ODE.nonautLinearGrowthFlow` initialized at `γ s`. -/
theorem eq_nonautLinearGrowthFlow {γ : ℝ → E} (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_deriv : ∀ τ ∈ Ioo a b, HasDerivAt γ (v τ (γ τ)) τ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    γ t = nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t (γ s) := by
  have ⟨C, hC0, hC⟩ := hv_growth
  let Φ u := nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s u (γ s)
  obtain ⟨L, hL⟩ := hv_lip ((1 + ‖γ s‖) * Real.exp (C * (b - a))) (by positivity)
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun τ ↦ γ τ - Φ τ)
    (f' := fun τ ↦ v τ (γ τ) - v τ (Φ τ)) (δ := 0) (K := (L : ℝ)) (ε := 0) hs (hγ_cont.sub
      (continuousOn_nonautLinearGrowthFlow_time v hab hv_cont hv_lip hv_growth s (γ s)))
    (fun τ hτ ↦ (hγ_deriv τ hτ).sub
      (hasDerivAt_nonautLinearGrowthFlow v hab hv_cont hv_lip hv_growth hs hτ (γ s)))
    (by simp [Φ]) (fun τ hτ ↦ by
      have hm := Ioo_subset_Icc_self hτ
      have hγ_bd : γ τ ∈ closedBall (0 : E) ((1 + ‖γ s‖) * Real.exp (C * (b - a))) :=
        mem_closedBall_zero_iff.2 (by
          linarith [one_add_norm_le_of_hasDerivAt_Ioo_linearGrowth hs hm hγ_cont hγ_deriv hC,
            mul_le_mul_of_nonneg_left (exp_abs_sub_le_exp hC0 hs hm)
              (by positivity : 0 ≤ 1 + ‖γ s‖)])
      simpa only [dist_eq_norm, add_zero] using (hL τ hm).dist_le_mul _ hγ_bd _
        (norm_nonautLinearGrowthFlow_le_ball v hab hv_cont hv_lip hv_growth (R₀ := ‖γ s‖)
          hC0 hC hs hm (mem_closedBall_zero_iff.2 le_rfl))) t ht
  rw [gronwallBound_ε0_δ0] at hgr; exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- **Uniqueness on `[a, b]`** from within-interval derivatives on `Icc a b`. -/
theorem eq_nonautLinearGrowthFlow_of_hasDerivWithinAt {γ : ℝ → E}
    (hγ_deriv : ∀ τ ∈ Icc a b, HasDerivWithinAt γ (v τ (γ τ)) (Icc a b) τ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    γ t = nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t (γ s) :=
  eq_nonautLinearGrowthFlow v hab hv_cont hv_lip hv_growth
    (fun τ hτ ↦ (hγ_deriv τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hγ_deriv τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)) hs ht

/-- **Two-time cocycle law** (`Φ_{s, t} (Φ_{r, s} x) = Φ_{r, t} x`) on `[a, b]`. -/
theorem nonautLinearGrowthFlow_trans {r s t : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (x : E) :
    nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t
        (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth r s x) =
      nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth r t x :=
  (eq_nonautLinearGrowthFlow v hab hv_cont hv_lip hv_growth
    (continuousOn_nonautLinearGrowthFlow_time v hab hv_cont hv_lip hv_growth r x)
    (fun _ hτ ↦ hasDerivAt_nonautLinearGrowthFlow v hab hv_cont hv_lip hv_growth hr hτ x)
    hs ht).symm

/-- **Joint continuity** of `ODE.nonautLinearGrowthFlow` on `(Icc a b ×ˢ Icc a b) ×ˢ univ`. -/
theorem continuousOn_nonautLinearGrowthFlow :
    ContinuousOn (fun p : (ℝ × ℝ) × E ↦
      nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth p.1.1 p.1.2 p.2)
      ((Icc a b ×ˢ Icc a b) ×ˢ univ) := by
  intro p₀ hp₀; have ⟨C, hC0, hC⟩ := hv_growth
  let R := (1 + (‖p₀.2‖ + 1)) * Real.exp (C * (b - a)) + 1
  let hc := continuous_truncatedTimeField hab hv_cont (by positivity : 0 ≤ R)
  let hl := (lipschitzWith_truncatedTimeField hab hv_lip (by positivity : 0 ≤ R)).choose_spec
  let hb := exists_norm_truncatedTimeField_zero_le hab hv_growth R
  have hbd : ∀ z : E, ‖z‖ ≤ ‖p₀.2‖ + 1 → (1 + ‖z‖) * Real.exp (C * (b - a)) ≤ R := fun z hz ↦
    by dsimp [R]; nlinarith [Real.exp_pos (C * (b - a))]
  have hev : (fun p : (ℝ × ℝ) × E ↦
        nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth p.1.1 p.1.2 p.2) =ᶠ[
        𝓝[(Icc a b ×ˢ Icc a b) ×ˢ univ] p₀] fun p : (ℝ × ℝ) × E ↦
        nonautonomousFlow (truncatedTimeField v a b hab R) hc hl hb p.1.1 p.1.2 p.2 := by
    filter_upwards [inter_mem_nhdsWithin ((Icc a b ×ˢ Icc a b) ×ˢ (univ : Set E))
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, mem_ball_self zero_lt_one⟩)]
      with p ⟨⟨⟨hs, ht⟩, _⟩, ⟨_, hx⟩⟩
    exact nonautLinearGrowthFlow_eq_truncated v hab hv_cont hv_lip hv_growth hC0 hC
      (hbd p.2 (by rw [mem_ball, dist_eq_norm] at hx; linarith [norm_sub_norm_le p.2 p₀.2]))
      hc hl hb hs ht
  exact (continuous_nonautonomousFlow _ hc hl hb).continuousWithinAt.congr_of_eventuallyEq hev
    (nonautLinearGrowthFlow_eq_truncated v hab hv_cont hv_lip hv_growth hC0 hC
      (hbd p₀.2 (by linarith)) hc hl hb hp₀.1.1 hp₀.1.2)

/-- Spatial continuity of `x ↦ ODE.nonautLinearGrowthFlow v ... s t x` for `s, t ∈ [a, b]`. -/
theorem continuous_nonautLinearGrowthFlow_apply {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Continuous (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t) :=
  continuousOn_univ.1 ((continuousOn_nonautLinearGrowthFlow v hab hv_cont hv_lip hv_growth).comp
    ((continuous_const (y := (s, t))).prodMk continuous_id).continuousOn
    fun _ _ ↦ ⟨⟨hs, ht⟩, mem_univ _⟩)

/-- The two-time evolution map of `ODE.nonautLinearGrowthFlow` packaged as `E ≃ₜ E`. -/
def nonautLinearGrowthFlowHomeomorph (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    E ≃ₜ E where
  toFun := nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t
  invFun := nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth t s
  left_inv x := (nonautLinearGrowthFlow_trans _ _ _ _ _ hs ht hs x).trans (by simp)
  right_inv x := (nonautLinearGrowthFlow_trans _ _ _ _ _ ht hs ht x).trans (by simp)
  continuous_toFun := continuous_nonautLinearGrowthFlow_apply v hab hv_cont hv_lip hv_growth hs ht
  continuous_invFun :=
    continuous_nonautLinearGrowthFlow_apply v hab hv_cont hv_lip hv_growth ht hs

@[simp, grind =]
theorem nonautLinearGrowthFlowHomeomorph_apply (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x : E) : nonautLinearGrowthFlowHomeomorph v hab hv_cont hv_lip hv_growth s t hs ht x =
      nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t x := by rfl

@[simp, grind =]
theorem nonautLinearGrowthFlowHomeomorph_symm (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (nonautLinearGrowthFlowHomeomorph v hab hv_cont hv_lip hv_growth s t hs ht).symm =
      nonautLinearGrowthFlowHomeomorph v hab hv_cont hv_lip hv_growth t s ht hs := by ext x; rfl

@[simp]
theorem nonautLinearGrowthFlowHomeomorph_self (s : ℝ) (hs : s ∈ Icc a b) :
    nonautLinearGrowthFlowHomeomorph v hab hv_cont hv_lip hv_growth s s hs hs =
      Homeomorph.refl E := by ext x; simp

/-- Two-time composition law for `ODE.nonautLinearGrowthFlowHomeomorph`. -/
theorem nonautLinearGrowthFlowHomeomorph_trans {r s t : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    (nonautLinearGrowthFlowHomeomorph v hab hv_cont hv_lip hv_growth r s hr hs).trans
        (nonautLinearGrowthFlowHomeomorph v hab hv_cont hv_lip hv_growth s t hs ht) =
      nonautLinearGrowthFlowHomeomorph v hab hv_cont hv_lip hv_growth r t hr ht := by
  ext x; exact nonautLinearGrowthFlow_trans v hab hv_cont hv_lip hv_growth hr hs ht x

/-- **Ball-localized spatial Lipschitz estimate** for `ODE.nonautLinearGrowthFlow`. -/
theorem dist_nonautLinearGrowthFlow_le_on_ball {C R₀ : ℝ} {L : ℝ≥0} (hC0 : 0 ≤ C)
    (hC : ∀ τ ∈ Icc a b, ∀ z : E, ‖v τ z‖ ≤ C * (1 + ‖z‖))
    (hL : ∀ τ ∈ Icc a b,
      LipschitzOnWith L (v τ) (closedBall 0 ((1 + R₀) * Real.exp (C * (b - a)))))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {x y : E} (hx : x ∈ closedBall (0 : E) R₀) (hy : y ∈ closedBall (0 : E) R₀) :
    dist (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t x)
        (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t y) ≤
      Real.exp ((L : ℝ) * |t - s|) * dist x y := by
  let Φ (z : E) (u : ℝ) := nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s u z
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (f := fun u ↦ Φ x u - Φ y u)
    (f' := fun u ↦ v u (Φ x u) - v u (Φ y u)) (δ := dist x y) (K := (L : ℝ)) (ε := 0) hs
    (fun u hu ↦
      (hasDerivWithinAt_nonautLinearGrowthFlow v hab hv_cont hv_lip hv_growth hs hu x).sub
        (hasDerivWithinAt_nonautLinearGrowthFlow v hab hv_cont hv_lip hv_growth hs hu y))
    (by simp [Φ, dist_eq_norm]) (fun u hu ↦ by
      simpa only [dist_eq_norm, add_zero] using (hL u hu).dist_le_mul _
        (norm_nonautLinearGrowthFlow_le_ball v hab hv_cont hv_lip hv_growth hC0 hC hs hu hx) _
        (norm_nonautLinearGrowthFlow_le_ball v hab hv_cont hv_lip hv_growth hC0 hC hs hu hy)) t ht
  rw [gronwallBound_ε0, mul_comm (dist x y)] at hgr; simpa only [dist_eq_norm] using hgr

/-- Bundled `LipschitzOnWith` form of `ODE.dist_nonautLinearGrowthFlow_le_on_ball`. -/
theorem lipschitzOnWith_nonautLinearGrowthFlow_closedBall {C R₀ : ℝ} {L : ℝ≥0} (hC0 : 0 ≤ C)
    (hC : ∀ τ ∈ Icc a b, ∀ z : E, ‖v τ z‖ ≤ C * (1 + ‖z‖))
    (hL : ∀ τ ∈ Icc a b,
      LipschitzOnWith L (v τ) (closedBall 0 ((1 + R₀) * Real.exp (C * (b - a)))))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    LipschitzOnWith ⟨Real.exp ((L : ℝ) * |t - s|), (Real.exp_pos _).le⟩
      (nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t) (closedBall (0 : E) R₀) :=
  LipschitzOnWith.of_dist_le_mul fun _ hx _ hy ↦
    dist_nonautLinearGrowthFlow_le_on_ball v hab hv_cont hv_lip hv_growth hC0 hC hL hs ht hx hy

end FlowAPI

/-- **Ball-localized Grönwall perturbation bound** comparing two flows on `closedBall 0 R₀`. -/
theorem dist_nonautLinearGrowthFlow_perturbation_le_on_ball (v₁ v₂ : ℝ → E → E) {a b : ℝ}
    (hab : a ≤ b) (hv₁_cont : ContinuousOn (uncurry v₁) (Icc a b ×ˢ univ))
    (hv₁_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v₁ t) (closedBall 0 R))
    (hv₁_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v₁ t x‖ ≤ C * (1 + ‖x‖))
    (hv₂_cont : ContinuousOn (uncurry v₂) (Icc a b ×ˢ univ))
    (hv₂_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v₂ t) (closedBall 0 R))
    (hv₂_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v₂ t x‖ ≤ C * (1 + ‖x‖))
    {C₁ C₂ R₀ R D : ℝ} {L₁ : ℝ≥0} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ τ ∈ Icc a b, ∀ z : E, ‖v₁ τ z‖ ≤ C₁ * (1 + ‖z‖)) (hC₂0 : 0 ≤ C₂)
    (hC₂ : ∀ τ ∈ Icc a b, ∀ z : E, ‖v₂ τ z‖ ≤ C₂ * (1 + ‖z‖))
    (hR₁ : (1 + R₀) * Real.exp (C₁ * (b - a)) ≤ R) (hR₂ : (1 + R₀) * Real.exp (C₂ * (b - a)) ≤ R)
    (hL₁ : ∀ τ ∈ Icc a b, LipschitzOnWith L₁ (v₁ τ) (closedBall 0 R))
    (hpert : ∀ τ ∈ Icc a b, ∀ z ∈ closedBall (0 : E) R, ‖v₁ τ z - v₂ τ z‖ ≤ D)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {x y : E} (hx : x ∈ closedBall (0 : E) R₀) (hy : y ∈ closedBall (0 : E) R₀) :
    dist (nonautLinearGrowthFlow v₁ a b hab hv₁_cont hv₁_lip hv₁_growth s t x)
        (nonautLinearGrowthFlow v₂ a b hab hv₂_cont hv₂_lip hv₂_growth s t y) ≤
      gronwallBound (dist x y) L₁ D |t - s| := by
  let Φ₁ (z : E) (u : ℝ) := nonautLinearGrowthFlow v₁ a b hab hv₁_cont hv₁_lip hv₁_growth s u z
  let Φ₂ (z : E) (u : ℝ) := nonautLinearGrowthFlow v₂ a b hab hv₂_cont hv₂_lip hv₂_growth s u z
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (f := fun u ↦ Φ₁ x u - Φ₂ y u) (f' := fun u ↦ v₁ u (Φ₁ x u) - v₂ u (Φ₂ y u))
    (δ := dist x y) (K := (L₁ : ℝ)) (ε := D) hs
    (fun u hu ↦
      (hasDerivWithinAt_nonautLinearGrowthFlow v₁ hab hv₁_cont hv₁_lip hv₁_growth hs hu x).sub
        (hasDerivWithinAt_nonautLinearGrowthFlow v₂ hab hv₂_cont hv₂_lip hv₂_growth hs hu y))
    (by simp [Φ₁, Φ₂, dist_eq_norm]) (fun u hu ↦ by
      have hm₁ := closedBall_subset_closedBall hR₁
        (norm_nonautLinearGrowthFlow_le_ball v₁ hab hv₁_cont hv₁_lip hv₁_growth hC₁0 hC₁ hs hu hx)
      have hm₂ := closedBall_subset_closedBall hR₂
        (norm_nonautLinearGrowthFlow_le_ball v₂ hab hv₂_cont hv₂_lip hv₂_growth hC₂0 hC₂ hs hu hy)
      have hlip := (hL₁ u hu).dist_le_mul _ hm₁ _ hm₂; rw [dist_eq_norm, dist_eq_norm] at hlip
      rw [← sub_add_sub_cancel _ (v₁ u (Φ₂ y u))]
      exact (norm_add_le _ _).trans (add_le_add hlip (hpert u hu _ hm₂))) t ht
  simpa only [dist_eq_norm] using hgr

/-- **Subinterval consistency (`nonautLinearGrowthFlow_mono`)**: restricting `v` from `[a, b]`
to `[c, d] ⊆ [a, b]` yields the same flow on `[c, d]`. -/
theorem nonautLinearGrowthFlow_mono (v : ℝ → E → E) {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hab : a ≤ b)
    (hv_cont : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hv_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (closedBall 0 R))
    (hv_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))
    (hv_cont' : ContinuousOn (uncurry v) (Icc c d ×ˢ univ))
    (hv_lip' : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc c d, LipschitzOnWith L (v t) (closedBall 0 R))
    (hv_growth' : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc c d, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))
    {s t : ℝ} (hs : s ∈ Icc c d) (ht : t ∈ Icc c d) (x : E) :
    nonautLinearGrowthFlow v c d hcd hv_cont' hv_lip' hv_growth' s t x =
      nonautLinearGrowthFlow v a b hab hv_cont hv_lip hv_growth s t x := by
  simpa only [nonautLinearGrowthFlow_self] using (eq_nonautLinearGrowthFlow v hcd hv_cont' hv_lip'
    hv_growth' ((continuousOn_nonautLinearGrowthFlow_time v hab hv_cont hv_lip hv_growth s x).mono
      (Icc_subset_Icc hac hdb)) (fun τ hτ ↦ hasDerivAt_nonautLinearGrowthFlow v hab hv_cont
      hv_lip hv_growth (Icc_subset_Icc hac hdb hs) (Ioo_subset_Ioo hac hdb hτ) x) hs ht).symm

end CompactIntervalFlow

/-! ### 4. Global Flows on `ℝ` and `[0, ∞)` -/

section GlobalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (v : ℝ → E → E) (hv_cont : Continuous (uncurry v))
  (hv_lip : ∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R →
    ∃ L : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzOnWith L (v t) (closedBall 0 R))
  (hv_growth : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-T) T, ∀ x : E,
    ‖v t x‖ ≤ C * (1 + ‖x‖))

/-- **Global flow on `ℝ`** for a locally Lipschitz field with linear growth on `[-T, T]`. -/
def nonautLinearGrowthFlowGlobal (s t : ℝ) (x : E) : E :=
  let T := max |s| |t|
  nonautLinearGrowthFlow v (-T) T (by linarith [abs_nonneg s, le_max_left |s| |t|])
    hv_cont.continuousOn (hv_lip T (le_trans (abs_nonneg s) (le_max_left _ _)))
    (hv_growth T (le_trans (abs_nonneg s) (le_max_left _ _))) s t x

/-- Defining formula for `ODE.nonautLinearGrowthFlowGlobal`. -/
theorem nonautLinearGrowthFlowGlobal_def (s t : ℝ) (x : E) :
    nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth s t x =
      let T := max |s| |t|
      nonautLinearGrowthFlow v (-T) T (by linarith [abs_nonneg s, le_max_left |s| |t|])
        hv_cont.continuousOn (hv_lip T (le_trans (abs_nonneg s) (le_max_left _ _)))
        (hv_growth T (le_trans (abs_nonneg s) (le_max_left _ _))) s t x := by rfl

@[simp, grind =]
theorem nonautLinearGrowthFlowGlobal_self (s : ℝ) (x : E) :
    nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth s s x = x := by
  rw [nonautLinearGrowthFlowGlobal_def]
  exact nonautLinearGrowthFlow_self _ _ _ _ _ _ _ s x

/-- Consistency of `ODE.nonautLinearGrowthFlowGlobal` with `ODE.nonautLinearGrowthFlow` on
`[a, b]`. -/
theorem nonautLinearGrowthFlowGlobal_eq_Icc {a b : ℝ} (hab : a ≤ b)
    (hv_cont_ab : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hv_lip_ab : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith L (v t) (closedBall 0 R))
    (hv_growth_ab : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : E, ‖v t x‖ ≤ C * (1 + ‖x‖))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) :
    nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth s t x =
      nonautLinearGrowthFlow v a b hab hv_cont_ab hv_lip_ab hv_growth_ab s t x := by
  rw [nonautLinearGrowthFlowGlobal_def]
  let T₀ := max |s| |t|; let T := max (max |a| |b|) T₀
  have hT₀ : 0 ≤ T₀ := (abs_nonneg s).trans (le_max_left _ _)
  have hT : 0 ≤ T := hT₀.trans (le_max_right _ _)
  exact (nonautLinearGrowthFlow_mono v (neg_le_neg (le_max_right _ _)) (by linarith)
    (le_max_right _ _) (by linarith) hv_cont.continuousOn (hv_lip T hT) (hv_growth T hT)
    hv_cont.continuousOn (hv_lip T₀ hT₀) (hv_growth T₀ hT₀)
    (abs_le.1 (le_max_left _ _)) (abs_le.1 (le_max_right _ _)) x).trans
    (nonautLinearGrowthFlow_mono v (abs_le.1 ((le_max_left |a| |b|).trans (le_max_left _ _))).1
      hab (abs_le.1 ((le_max_right |a| |b|).trans (le_max_left _ _))).2 (by linarith)
      hv_cont.continuousOn (hv_lip T hT) (hv_growth T hT)
      hv_cont_ab hv_lip_ab hv_growth_ab hs ht x).symm

/-- Global derivative on `ℝ` for `ODE.nonautLinearGrowthFlowGlobal`. -/
theorem hasDerivAt_nonautLinearGrowthFlowGlobal (s t : ℝ) (x : E) :
    HasDerivAt (fun u ↦ nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth s u x)
      (v t (nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth s t x)) t := by
  let T := max |s| |t| + 1; have hT : 0 ≤ T := by positivity
  have h1 : |s| ≤ T := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have htT : t ∈ Ioo (-T) T := abs_lt.1 (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one)
  have heq : ∀ u ∈ Ioo (-T) T, nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth s u x =
      nonautLinearGrowthFlow v (-T) T (by linarith) hv_cont.continuousOn (hv_lip T hT)
        (hv_growth T hT) s u x := fun _ hu ↦ nonautLinearGrowthFlowGlobal_eq_Icc v hv_cont
    hv_lip hv_growth (by linarith) hv_cont.continuousOn (hv_lip T hT) (hv_growth T hT)
    (abs_le.1 h1) (Ioo_subset_Icc_self hu) x
  have hd := hasDerivAt_nonautLinearGrowthFlow v (by linarith) hv_cont.continuousOn
    (hv_lip T hT) (hv_growth T hT) (abs_le.1 h1) htT x
  rw [heq t htT]
  exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds htT.1 htT.2) heq)

/-- Global uniqueness on `ℝ` for `ODE.nonautLinearGrowthFlowGlobal`. -/
theorem eq_nonautLinearGrowthFlowGlobal {γ : ℝ → E}
    (hγ : ∀ τ : ℝ, HasDerivAt γ (v τ (γ τ)) τ) (s t : ℝ) :
    γ t = nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth s t (γ s) := by
  let T := max |s| |t|; have hT : 0 ≤ T := by positivity
  rw [nonautLinearGrowthFlowGlobal_eq_Icc v hv_cont hv_lip hv_growth (by linarith)
    hv_cont.continuousOn (hv_lip T hT) (hv_growth T hT) (abs_le.1 (le_max_left _ _))
    (abs_le.1 (le_max_right _ _)) (γ s)]
  exact eq_nonautLinearGrowthFlow v (by linarith) hv_cont.continuousOn (hv_lip T hT)
    (hv_growth T hT) (fun τ _ ↦ (hγ τ).continuousAt.continuousWithinAt) (fun τ _ ↦ hγ τ)
    (abs_le.1 (le_max_left _ _)) (abs_le.1 (le_max_right _ _))

/-- Global two-time cocycle law on `ℝ` for `ODE.nonautLinearGrowthFlowGlobal`. -/
@[simp]
theorem nonautLinearGrowthFlowGlobal_trans (r s t : ℝ) (x : E) :
    nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth s t
        (nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth r s x) =
      nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth r t x :=
  (eq_nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth
    (fun τ ↦ hasDerivAt_nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth r τ x) s t).symm

/-- Global joint continuity on `(ℝ × ℝ) × E` for `ODE.nonautLinearGrowthFlowGlobal`. -/
theorem continuous_nonautLinearGrowthFlowGlobal :
    Continuous fun p : (ℝ × ℝ) × E ↦
      nonautLinearGrowthFlowGlobal v hv_cont hv_lip hv_growth p.1.1 p.1.2 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨⟨s₀, t₀⟩, x₀⟩
  let T := max |s₀| |t₀| + 1; have hT : 0 ≤ T := by positivity
  have hc := continuousOn_nonautLinearGrowthFlow v (by linarith) hv_cont.continuousOn
    (hv_lip T hT) (hv_growth T hT)
  have hU : ((Icc (-T) T ×ˢ Icc (-T) T) ×ˢ (univ : Set E)) ∈ 𝓝 ((s₀, t₀), x₀) :=
    mem_of_superset (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
      ⟨⟨abs_lt.1 (lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one),
        abs_lt.1 (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one)⟩, mem_univ _⟩)
      fun _ ⟨⟨hs, ht⟩, hx⟩ ↦ ⟨⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self ht⟩, hx⟩
  exact ((hc ((s₀, t₀), x₀) (mem_of_mem_nhds hU)).continuousAt hU).congr
    (Filter.eventuallyEq_of_mem hU fun p hp ↦
      (nonautLinearGrowthFlowGlobal_eq_Icc v hv_cont hv_lip hv_growth (by linarith)
        hv_cont.continuousOn (hv_lip T hT) (hv_growth T hT) hp.1.1 hp.1.2 p.2).symm)

end GlobalFlow

private lemma continuous_v_max_zero {E : Type*} [NormedAddCommGroup E] {v : ℝ → E → E}
    (hv_cont : ContinuousOn (uncurry v) (Ici 0 ×ˢ univ)) :
    Continuous (uncurry fun t x ↦ v (max t 0) x) :=
  hv_cont.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
    fun p ↦ ⟨le_max_right p.1 0, mem_univ _⟩

private lemma lip_v_max_zero {E : Type*} [NormedAddCommGroup E] {v : ℝ → E → E}
    (hv_lip : ∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith L (v t) (closedBall 0 R))
    (T : ℝ) (hT : 0 ≤ T) (R : ℝ) (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc (-T) T, LipschitzOnWith L (v (max t 0)) (closedBall 0 R) :=
  let ⟨L, hL⟩ := hv_lip T hT R hR; ⟨L, fun _ ht ↦ hL _ ⟨le_max_right _ _, max_le ht.2 hT⟩⟩

private lemma growth_v_max_zero {E : Type*} [NormedAddCommGroup E] {v : ℝ → E → E}
    (hv_growth : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x : E,
      ‖v t x‖ ≤ C * (1 + ‖x‖)) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-T) T, ∀ x : E, ‖v (max t 0) x‖ ≤ C * (1 + ‖x‖) :=
  let ⟨C, hC0, hC⟩ := hv_growth T hT
  ⟨C, hC0, fun _ ht x ↦ hC _ ⟨le_max_right _ _, max_le ht.2 hT⟩ x⟩

section GlobalRayFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (v : ℝ → E → E) (hv_cont : ContinuousOn (uncurry v) (Ici 0 ×ˢ univ))
  (hv_lip : ∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R →
    ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith L (v t) (closedBall 0 R))
  (hv_growth : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x : E,
    ‖v t x‖ ≤ C * (1 + ‖x‖))

/-- **Global flow on `[0, ∞)`** for a locally Lipschitz field with linear growth on `[0, T]`. -/
def nonautLinearGrowthFlowIci (s t : ℝ) (x : E) : E :=
  nonautLinearGrowthFlowGlobal (fun τ y ↦ v (max τ 0) y) (continuous_v_max_zero hv_cont)
    (lip_v_max_zero hv_lip) (growth_v_max_zero hv_growth) s t x

/-- Defining formula for `ODE.nonautLinearGrowthFlowIci`. -/
theorem nonautLinearGrowthFlowIci_def (s t : ℝ) (x : E) :
    nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s t x =
      nonautLinearGrowthFlowGlobal (fun τ y ↦ v (max τ 0) y)
        (hv_cont.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
          fun p ↦ ⟨le_max_right p.1 0, mem_univ _⟩)
        (fun T hT R hR ↦ let ⟨L, hL⟩ := hv_lip T hT R hR
          ⟨L, fun _ ht ↦ hL _ ⟨le_max_right _ _, max_le ht.2 hT⟩⟩)
        (fun T hT ↦ let ⟨C, hC0, hC⟩ := hv_growth T hT
          ⟨C, hC0, fun _ ht x ↦ hC _ ⟨le_max_right _ _, max_le ht.2 hT⟩ x⟩) s t x := by rfl

@[simp, grind =]
theorem nonautLinearGrowthFlowIci_self (s : ℝ) (x : E) :
    nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s s x = x :=
  nonautLinearGrowthFlowGlobal_self _ (continuous_v_max_zero hv_cont)
    (lip_v_max_zero hv_lip) (growth_v_max_zero hv_growth) s x

/-- Forward derivative within `[0, ∞)` of `ODE.nonautLinearGrowthFlowIci`. -/
theorem hasDerivWithinAt_nonautLinearGrowthFlowIci (s : ℝ) {t : ℝ} (ht : t ∈ Ici 0) (x : E) :
    HasDerivWithinAt (fun u ↦ nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s u x)
      (v t (nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s t x)) (Ici 0) t := by
  dsimp only [nonautLinearGrowthFlowIci]
  simpa only [max_eq_left ht] using (hasDerivAt_nonautLinearGrowthFlowGlobal _
    (continuous_v_max_zero hv_cont) (lip_v_max_zero hv_lip)
    (growth_v_max_zero hv_growth) s t x).hasDerivWithinAt

/-- Interior derivative of `ODE.nonautLinearGrowthFlowIci` on `(0, ∞)`. -/
theorem hasDerivAt_nonautLinearGrowthFlowIci (s : ℝ) {t : ℝ} (ht : t ∈ Ioi 0) (x : E) :
    HasDerivAt (fun u ↦ nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s u x)
      (v t (nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s t x)) t := by
  dsimp only [nonautLinearGrowthFlowIci]
  simpa only [max_eq_left ht.le] using hasDerivAt_nonautLinearGrowthFlowGlobal _
    (continuous_v_max_zero hv_cont) (lip_v_max_zero hv_lip) (growth_v_max_zero hv_growth) s t x

/-- Joint continuity of `ODE.nonautLinearGrowthFlowIci` on `(Ici 0 ×ˢ Ici 0) ×ˢ univ`. -/
theorem continuousOn_nonautLinearGrowthFlowIci :
    ContinuousOn (fun p : (ℝ × ℝ) × E ↦
      nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth p.1.1 p.1.2 p.2)
      ((Ici 0 ×ˢ Ici 0) ×ˢ univ) :=
  (continuous_nonautLinearGrowthFlowGlobal _ (continuous_v_max_zero hv_cont)
    (lip_v_max_zero hv_lip) (growth_v_max_zero hv_growth)).continuousOn

/-- Consistency of `ODE.nonautLinearGrowthFlowIci` with `ODE.nonautLinearGrowthFlow` on
`[0, T]`. -/
theorem nonautLinearGrowthFlowIci_eq_Icc {T : ℝ} (hT : 0 ≤ T) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (x : E) :
    nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s t x =
      nonautLinearGrowthFlow v 0 T hT (hv_cont.mono (prod_mono_left Icc_subset_Ici_self))
        (hv_lip T hT) (hv_growth T hT) s t x := by
  have hc : ContinuousOn (fun u ↦ nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s u x)
      (Icc 0 T) := (continuousOn_nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth).comp
    (((continuous_const (y := s)).prodMk continuous_id).prodMk
      (continuous_const (y := x))).continuousOn fun _ hτ ↦ ⟨⟨hs.1, hτ.1⟩, mem_univ _⟩
  simpa only [nonautLinearGrowthFlowIci_self] using eq_nonautLinearGrowthFlow v hT _ _ _ hc
    (fun τ hτ ↦ hasDerivAt_nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s hτ.1 x) hs ht

/-- A priori linear-growth bound on `[0, T]` for `ODE.nonautLinearGrowthFlowIci`. -/
theorem norm_nonautLinearGrowthFlowIci_le {T C : ℝ} (hT : 0 ≤ T)
    (hC : ∀ τ ∈ Icc 0 T, ∀ z : E, ‖v τ z‖ ≤ C * (1 + ‖z‖))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : E) :
    1 + ‖nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s t x‖ ≤
      (1 + ‖x‖) * Real.exp (C * |t - s|) := by
  rw [nonautLinearGrowthFlowIci_eq_Icc v hv_cont hv_lip hv_growth hT hs ht x]
  exact norm_nonautLinearGrowthFlow_le v hT _ _ _ hC hs ht x

/-- Global uniqueness on `[0, ∞)` for `ODE.nonautLinearGrowthFlowIci`. -/
theorem eq_nonautLinearGrowthFlowIci {γ : ℝ → E} (hγ_cont : ContinuousOn γ (Ici 0))
    (hγ_deriv : ∀ τ ∈ Ioi 0, HasDerivAt γ (v τ (γ τ)) τ) {s t : ℝ} (hs : s ∈ Ici 0)
    (ht : t ∈ Ici 0) : γ t = nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s t (γ s) := by
  rw [nonautLinearGrowthFlowIci_eq_Icc v hv_cont hv_lip hv_growth (le_trans hs (le_max_left _ _))
    ⟨hs, le_max_left _ _⟩ ⟨ht, le_max_right _ _⟩ (γ s)]
  exact eq_nonautLinearGrowthFlow v _ _ _ _ (hγ_cont.mono Icc_subset_Ici_self)
    (fun τ hτ ↦ hγ_deriv τ hτ.1) ⟨hs, le_max_left _ _⟩ ⟨ht, le_max_right _ _⟩

/-- Two-time cocycle law on `[0, ∞)` for `ODE.nonautLinearGrowthFlowIci`. -/
@[simp]
theorem nonautLinearGrowthFlowIci_trans (r s t : ℝ) (x : E) :
    nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth s t
        (nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth r s x) =
      nonautLinearGrowthFlowIci v hv_cont hv_lip hv_growth r t x :=
  nonautLinearGrowthFlowGlobal_trans _ (continuous_v_max_zero hv_cont)
    (lip_v_max_zero hv_lip) (growth_v_max_zero hv_growth) r s t x

end GlobalRayFlow

/-! ### 5. Active and Sharpness Witnesses -/

section Witnesses

/-- Active witness on any real Banach space `E`: `v _ x = x` has flow `exp (t - s) • x`. -/
theorem nonautLinearGrowthFlow_smul_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) :
    nonautLinearGrowthFlow (fun (_ : ℝ) (y : E) ↦ y) a b hab continuous_snd.continuousOn
        (fun _ _ ↦ ⟨1, fun _ _ ↦ LipschitzWith.id.lipschitzOnWith⟩)
        ⟨1, zero_le_one, fun _ _ y ↦ by linarith [norm_nonneg y]⟩ s t x =
      Real.exp (t - s) • x := by
  simpa only [sub_self, Real.exp_zero, one_smul] using
    (eq_nonautLinearGrowthFlow (fun _ y ↦ y) hab continuous_snd.continuousOn
      (fun _ _ ↦ ⟨1, fun _ _ ↦ LipschitzWith.id.lipschitzOnWith⟩)
      ⟨1, zero_le_one, fun _ _ y ↦ by linarith [norm_nonneg y]⟩
      (γ := fun u ↦ Real.exp (u - s) • x) (Continuous.continuousOn (by fun_prop))
      (fun τ _ ↦ (((hasDerivAt_id τ).sub_const s).exp.congr_deriv (mul_one _)).smul_const x)
      hs ht).symm

/-- Active nonautonomous witness: `v t x = t • x` has global flow `exp ((t^2 - s^2)/2) • x`. -/
theorem nonautLinearGrowthFlowGlobal_time_smul_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s t : ℝ) (x : E) :
    ∃ (hv_cont : Continuous (uncurry fun (τ : ℝ) (y : E) ↦ τ • y))
      (hv_lip : ∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R →
        ∃ L : ℝ≥0, ∀ τ ∈ Icc (-T) T, LipschitzOnWith L (fun y : E ↦ τ • y) (closedBall 0 R))
      (hv_growth : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc (-T) T, ∀ y : E,
        ‖τ • y‖ ≤ C * (1 + ‖y‖)),
      nonautLinearGrowthFlowGlobal (fun (τ : ℝ) (y : E) ↦ τ • y)
        hv_cont hv_lip hv_growth s t x = Real.exp ((t ^ 2 - s ^ 2) / 2) • x := by
  let hc : Continuous (uncurry fun (τ : ℝ) (y : E) ↦ τ • y) := continuous_fst.smul continuous_snd
  let hl : ∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ τ ∈ Icc (-T) T, LipschitzOnWith L (fun y : E ↦ τ • y) (closedBall 0 R) :=
    fun T hT _ _ ↦ ⟨⟨T, hT⟩, fun τ hτ ↦ LipschitzOnWith.of_dist_le_mul fun y₁ _ y₂ _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hτ) (norm_nonneg _)⟩
  let hg : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc (-T) T, ∀ y : E,
      ‖τ • y‖ ≤ C * (1 + ‖y‖) :=
    fun T hT ↦ ⟨T, hT, fun τ hτ y ↦ by
      rw [norm_smul, Real.norm_eq_abs]; have := abs_le.2 hτ; nlinarith [norm_nonneg y]⟩
  refine ⟨hc, hl, hg, ?_⟩
  have h := eq_nonautLinearGrowthFlowGlobal (fun (τ : ℝ) (y : E) ↦ τ • y) hc hl hg
    (fun τ ↦ ((((hasDerivAt_pow 2 τ).sub_const (s ^ 2)).div_const 2).exp.smul_const x).congr_deriv
      (by rw [smul_smul]; congr 1; simp; ring)) s t
  simp only [sub_self, zero_div, Real.exp_zero, one_smul] at h
  exact h.symm

/-- Sharpness witness on `[0, 2]`: `v t x = x ^ 2` is locally Lipschitz, fails linear growth,
and has no solution on `[0, 2]` with `γ 0 = 1`. -/
theorem not_exists_sol_Icc_zero_two_sq_witness :
    Continuous (uncurry fun (_ : ℝ) (y : ℝ) ↦ y ^ 2) ∧
    (∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 2, LipschitzOnWith L (fun y : ℝ ↦ y ^ 2) (closedBall 0 R)) ∧
    (¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ y : ℝ, ‖y ^ 2‖ ≤ C * (1 + ‖y‖)) ∧
    (¬ ∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 2) ∧ γ 0 = 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt γ ((γ t) ^ 2) t) := by
  refine ⟨by fun_prop, fun R hR ↦ ⟨⟨2 * R, by positivity⟩, fun _ _ ↦
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ha hb
    rw [Real.dist_eq, Real.dist_eq, show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (by change |a + b| ≤ 2 * R; linarith [abs_add_le a b])
      (abs_nonneg _)
  · rintro ⟨C, hC0, hC⟩; have h1 := hC 0 ⟨le_rfl, by norm_num⟩ (C + 2)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (by linarith)] at h1; nlinarith
  · rintro ⟨γ, hγ_cont, hγ0, hγd⟩
    have hmono : MonotoneOn γ (Icc 0 2) := monotoneOn_of_deriv_nonneg (convex_Icc 0 2) hγ_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs; exact (hγd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hγd s hs).deriv]; exact sq_nonneg _)
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ γ t := fun t ht ↦ by
      linarith [hmono ⟨le_rfl, by norm_num⟩ ⟨ht.1, by linarith [ht.2]⟩ ht.1, hγ0]
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun t ↦ (γ t)⁻¹ + t - 1)
      (f' := fun _ ↦ (0 : ℝ)) (δ := 0) (K := 0) (ε := 0) (a := 0) (b := 1) (t₀ := 0)
      ⟨le_rfl, zero_le_one⟩ (((ContinuousOn.inv₀ (hγ_cont.mono (Icc_subset_Icc le_rfl
        (by norm_num))) fun t ht ↦ by linarith [hpos t ht]).add continuousOn_id).sub
        continuousOn_const)
      (fun t ht ↦ by
        have hne : γ t ≠ 0 := by linarith [hpos t (Ioo_subset_Icc_self ht)]
        have hi := (hγd t ⟨ht.1, by linarith [ht.2]⟩).inv hne
        rw [neg_div, div_self (pow_ne_zero 2 hne)] at hi
        simpa only [Pi.inv_apply, neg_add_cancel] using
          (hi.fun_add (hasDerivAt_id' t)).sub_const 1)
      (by simp [hγ0]) (fun _ _ ↦ by simp) 1 ⟨zero_le_one, le_rfl⟩
    rw [gronwallBound_ε0_δ0, norm_le_zero_iff, sub_eq_zero] at hgr
    have : 0 < (γ 1)⁻¹ := inv_pos.2 (by linarith [hpos 1 ⟨zero_le_one, le_rfl⟩]); linarith

end Witnesses

end ODE
