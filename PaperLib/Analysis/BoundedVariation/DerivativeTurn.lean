/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.ContinuousOn

/-!
# Derivative Total Variation and Graph-Lift Curve Turn

Derivative total variation on real normed spaces and unit-tangent total turn on Euclidean graph
lifts `WithLp 2 (E × ℝ)`:

1. **Derivative total variation (`Analysis`)**: `eDerivVariationOn` and `derivVariationOn` with
   congruence, interval monotonicity, scaling homogeneity, negation invariance, continuous linear
   pushforward, affine time-rescaling, and time-reversal invariance.
2. **Graph-lift curve turn (`Analysis`)**: `graphLift`, `eCurveTurnOn`, and `curveTurnOn` with
   differentiability and speed characterizations (`differentiableAt_graphLift_iff`,
   `deriv_graphLift`, `norm_deriv_graphLift_eq_sqrt`), congruence, interval monotonicity, affine
   reparameterization invariance, time-reversal invariance, and affine line vanishing
   (`curveTurnOn_linear_zero`).

## Main declarations

* `Analysis.eDerivVariationOn`, `Analysis.derivVariationOn`, `Analysis.eDerivVariationOn_def`,
  `Analysis.derivVariationOn_def`, `Analysis.eDerivVariationOn_congr`,
  `Analysis.derivVariationOn_congr`, `Analysis.eDerivVariationOn_mono_interval`,
  `Analysis.eDerivVariationOn_zero_of_le`, `Analysis.eDerivVariationOn_self`,
  `Analysis.derivVariationOn_zero_of_le`, `Analysis.eDerivVariationOn_const`,
  `Analysis.eDerivVariationOn_zero`, `Analysis.derivVariationOn_const`,
  `Analysis.eDerivVariationOn_smul`, `Analysis.derivVariationOn_smul`,
  `Analysis.eDerivVariationOn_neg`, `Analysis.derivVariationOn_neg`,
  `Analysis.eDerivVariationOn_comp_continuousLinearMap_le`,
  `Analysis.eDerivVariationOn_comp_affine`, `Analysis.derivVariationOn_comp_affine`,
  `Analysis.eDerivVariationOn_comp_add`, `Analysis.eDerivVariationOn_comp_sub`.
* `Analysis.graphLift`, `Analysis.eCurveTurnOn`, `Analysis.curveTurnOn`,
  `Analysis.graphLift_def`, `Analysis.graphLift_fst`, `Analysis.graphLift_snd`,
  `Analysis.eCurveTurnOn_def`, `Analysis.curveTurnOn_def`,
  `Analysis.differentiableAt_graphLift_iff`, `Analysis.deriv_graphLift`,
  `Analysis.norm_deriv_graphLift_eq_sqrt`, `Analysis.eCurveTurnOn_congr`,
  `Analysis.curveTurnOn_congr`, `Analysis.eCurveTurnOn_mono_interval`,
  `Analysis.eCurveTurnOn_zero_of_le`, `Analysis.eCurveTurnOn_self`,
  `Analysis.curveTurnOn_zero_of_le`, `Analysis.curveTurnOn_self`,
  `Analysis.eCurveTurnOn_comp_affine`, `Analysis.curveTurnOn_comp_affine`,
  `Analysis.eCurveTurnOn_comp_sub`, `Analysis.curveTurnOn_comp_sub`,
  `Analysis.curveTurnOn_linear_zero`.
-/

@[expose] public section

open scoped Topology ENNReal NNReal
open Filter Set

namespace Analysis

private lemma ioo_subset_ioo_of_icc_subset_icc {a b c d : ℝ}
    (h : Set.Icc c d ⊆ Set.Icc a b) : Set.Ioo c d ⊆ Set.Ioo a b := by
  intro t ht
  have hcd : c ≤ d := (ht.1.trans ht.2).le
  exact ⟨(h (Set.left_mem_Icc.mpr hcd)).1.trans_lt ht.1,
    ht.2.trans_le (h (Set.right_mem_Icc.mpr hcd)).2⟩

private lemma eVariationOn_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (g : ℝ → F) (s : Set ℝ) :
    eVariationOn (fun t ↦ c • g t) s = (‖c‖₊ : ℝ≥0∞) * eVariationOn g s := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, nnNorm_zero, ENNReal.coe_zero, zero_mul]
    exact eVariationOn.constant_on (fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ ↦ h1.symm.trans h2)
  · simp only [eVariationOn, ENNReal.mul_iSup]
    congr 1 with p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [edist_smul₀]; rfl

private lemma differentiableAt_comp_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) (c s t : ℝ) (hs : s ≠ 0) :
    DifferentiableAt ℝ (fun x ↦ h (c + s * x)) t ↔ DifferentiableAt ℝ h (c + s * t) := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ hd.comp t ((differentiableAt_id.const_mul s).const_add c)⟩
  let φ : ℝ → ℝ := fun x ↦ c + s * x
  let ψ : ℝ → ℝ := fun u ↦ (u - c) / s
  have hψ_eq : ψ (φ t) = t := by
    simp only [φ, ψ, add_sub_cancel_left]; exact mul_div_cancel_left₀ t hs
  have hd' : DifferentiableAt ℝ (h ∘ φ) (ψ (φ t)) := hψ_eq.symm ▸ hd
  have hcomp : DifferentiableAt ℝ ((h ∘ φ) ∘ ψ) (φ t) :=
    hd'.comp (φ t) ((differentiableAt_id.sub_const c).div_const s)
  have heq : (h ∘ φ) ∘ ψ = h := funext fun u ↦ by
    simp only [Function.comp_apply, φ, ψ]; rw [mul_div_cancel₀ _ hs, add_sub_cancel]
  exact heq ▸ hcomp

private lemma image_affine_sep (P : ℝ → Prop) (a b c s : ℝ) (hs : 0 < s) :
    (fun t ↦ c + s * t) '' {t ∈ Set.Ioo a b | P (c + s * t)} =
      {u ∈ Set.Ioo (c + s * a) (c + s * b) | P u} := by
  ext u; simp only [Set.mem_image, Set.mem_sep_iff]
  constructor
  · rintro ⟨t, ⟨⟨hta, htb⟩, hdt⟩, rfl⟩; exact ⟨⟨by nlinarith, by nlinarith⟩, hdt⟩
  · rintro ⟨⟨hua, hub⟩, hdu⟩
    have hinv : c + s * ((u - c) / s) = u := by rw [mul_div_cancel₀ _ hs.ne', add_sub_cancel]
    refine ⟨(u - c) / s, ⟨⟨(lt_div_iff₀ hs).mpr (by linarith),
      (div_lt_iff₀ hs).mpr (by linarith)⟩, ?_⟩, hinv⟩
    rwa [hinv]

private lemma image_sub_sep (P : ℝ → Prop) (a b : ℝ) :
    (fun t ↦ a + b - t) '' {t ∈ Set.Ioo a b | P (a + b - t)} =
      {u ∈ Set.Ioo a b | P u} := by
  ext u; simp only [Set.mem_image, Set.mem_sep_iff]
  constructor
  · rintro ⟨t, ⟨⟨hta, htb⟩, hdt⟩, rfl⟩; exact ⟨⟨by linarith, by linarith⟩, hdt⟩
  · rintro ⟨⟨hua, hub⟩, hdu⟩
    refine ⟨a + b - u, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩
    simpa [sub_sub_cancel] using hdu

section DerivVariation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extended total variation of the derivative `deriv f` over the set of differentiability points
of `f` in the open interval `(a, b)`. -/
noncomputable def eDerivVariationOn (f : ℝ → F) (a b : ℝ) : ℝ≥0∞ :=
  eVariationOn (deriv f) {t ∈ Set.Ioo a b | DifferentiableAt ℝ f t}

/-- Real-valued total variation of the derivative `deriv f` over the set of differentiability
points of `f` in `(a, b)` (defaulting to `0` when infinite). -/
noncomputable def derivVariationOn (f : ℝ → F) (a b : ℝ) : ℝ :=
  (eDerivVariationOn f a b).toReal

/-- Definitional formula for `Analysis.eDerivVariationOn`. -/
theorem eDerivVariationOn_def (f : ℝ → F) (a b : ℝ) :
    eDerivVariationOn f a b = eVariationOn (deriv f) {t ∈ Set.Ioo a b | DifferentiableAt ℝ f t} :=
  rfl

/-- Definitional formula for `Analysis.derivVariationOn`. -/
theorem derivVariationOn_def (f : ℝ → F) (a b : ℝ) :
    derivVariationOn f a b = (eDerivVariationOn f a b).toReal :=
  rfl

/-- Congruence of `Analysis.eDerivVariationOn` under agreement on `(a, b)`. -/
theorem eDerivVariationOn_congr {f g : ℝ → F} {a b : ℝ} (hfg : Set.EqOn f g (Set.Ioo a b)) :
    eDerivVariationOn f a b = eDerivVariationOn g a b := by
  have hev : ∀ t ∈ Set.Ioo a b, f =ᶠ[𝓝 t] g :=
    fun t ht ↦ Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hfg
  have hset : {t ∈ Set.Ioo a b | DifferentiableAt ℝ f t} =
      {t ∈ Set.Ioo a b | DifferentiableAt ℝ g t} := by
    ext t; simp only [Set.mem_sep_iff, and_congr_right_iff]
    exact fun ht ↦ (hev t ht).differentiableAt_iff
  rw [eDerivVariationOn_def, eDerivVariationOn_def, hset]
  exact eVariationOn.congr fun t ht ↦ (hev t ht.1).deriv_eq

/-- Congruence of `Analysis.derivVariationOn` under agreement on `(a, b)`. -/
theorem derivVariationOn_congr {f g : ℝ → F} {a b : ℝ} (hfg : Set.EqOn f g (Set.Ioo a b)) :
    derivVariationOn f a b = derivVariationOn g a b := by
  rw [derivVariationOn_def, derivVariationOn_def, eDerivVariationOn_congr hfg]

/-- Interval monotonicity of `Analysis.eDerivVariationOn`: `[c, d] ⊆ [a, b]` implies
`eDerivVariationOn f c d ≤ eDerivVariationOn f a b`. -/
theorem eDerivVariationOn_mono_interval (f : ℝ → F) {a b c d : ℝ}
    (h : Set.Icc c d ⊆ Set.Icc a b) :
    eDerivVariationOn f c d ≤ eDerivVariationOn f a b :=
  eVariationOn.mono (deriv f) fun _ ht ↦ ⟨ioo_subset_ioo_of_icc_subset_icc h ht.1, ht.2⟩

/-- When `b ≤ a`, the open interval `(a, b)` is empty and `Analysis.eDerivVariationOn` vanishes. -/
theorem eDerivVariationOn_zero_of_le (f : ℝ → F) {a b : ℝ} (h : b ≤ a) :
    eDerivVariationOn f a b = 0 := by
  simp [eDerivVariationOn_def, Set.Ioo_eq_empty_of_le h]

/-- On a degenerate interval `[a, a]`, `Analysis.eDerivVariationOn` vanishes. -/
@[simp]
theorem eDerivVariationOn_self (f : ℝ → F) (a : ℝ) : eDerivVariationOn f a a = 0 :=
  eDerivVariationOn_zero_of_le f le_rfl

/-- When `b ≤ a`, `Analysis.derivVariationOn` vanishes. -/
@[simp]
theorem derivVariationOn_zero_of_le (f : ℝ → F) {a b : ℝ} (h : b ≤ a) :
    derivVariationOn f a b = 0 := by
  simp [derivVariationOn_def, eDerivVariationOn_zero_of_le f h]

/-- Constant functions have zero extended derivative variation. -/
@[simp]
theorem eDerivVariationOn_const (c : F) (a b : ℝ) :
    eDerivVariationOn (fun _ ↦ c) a b = 0 := by
  refine eVariationOn.constant_on ?_
  rintro _ ⟨t₁, _, rfl⟩ _ ⟨t₂, _, rfl⟩; simp

/-- The zero function has zero extended derivative variation. -/
@[simp]
theorem eDerivVariationOn_zero (a b : ℝ) : eDerivVariationOn (0 : ℝ → F) a b = 0 :=
  eDerivVariationOn_const 0 a b

/-- Constant functions have zero derivative variation. -/
@[simp]
theorem derivVariationOn_const (c : F) (a b : ℝ) : derivVariationOn (fun _ ↦ c) a b = 0 := by
  simp [derivVariationOn_def]

/-- Scaling homogeneity of `Analysis.eDerivVariationOn`. -/
theorem eDerivVariationOn_smul (c : ℝ) (f : ℝ → F) (a b : ℝ) :
    eDerivVariationOn (c • f) a b = (‖c‖₊ : ℝ≥0∞) * eDerivVariationOn f a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hdiff : ∀ t, DifferentiableAt ℝ (c • f) t ↔ DifferentiableAt ℝ f t := fun t ↦
      ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.const_smul c⁻¹, fun h ↦ h.const_smul c⟩
    have hset : {t ∈ Set.Ioo a b | DifferentiableAt ℝ (c • f) t} =
        {t ∈ Set.Ioo a b | DifferentiableAt ℝ f t} := by ext t; simp [hdiff t]
    rw [eDerivVariationOn_def, eDerivVariationOn_def, hset, ← eVariationOn_smul]
    exact eVariationOn.congr fun t ht ↦ deriv_const_smul c ht.2

/-- Scaling homogeneity of `Analysis.derivVariationOn`. -/
theorem derivVariationOn_smul (c : ℝ) (f : ℝ → F) (a b : ℝ) :
    derivVariationOn (c • f) a b = ‖c‖ * derivVariationOn f a b := by
  rw [derivVariationOn_def, derivVariationOn_def, eDerivVariationOn_smul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, coe_nnNorm]

/-- Negation invariance of `Analysis.eDerivVariationOn`. -/
@[simp]
theorem eDerivVariationOn_neg (f : ℝ → F) (a b : ℝ) :
    eDerivVariationOn (-f) a b = eDerivVariationOn f a b := by
  have h : (-f : ℝ → F) = (-1 : ℝ) • f := funext fun _ ↦ by simp
  rw [h, eDerivVariationOn_smul]; simp

/-- Negation invariance of `Analysis.derivVariationOn`. -/
@[simp]
theorem derivVariationOn_neg (f : ℝ → F) (a b : ℝ) :
    derivVariationOn (-f) a b = derivVariationOn f a b := by
  simp [derivVariationOn_def]

/-- Continuous linear pushforward bound on `Analysis.eDerivVariationOn` when `f` is
differentiable throughout `(a, b)`. -/
theorem eDerivVariationOn_comp_continuousLinearMap_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (T : F →L[ℝ] G) {f : ℝ → F} {a b : ℝ}
    (hf : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ f t) :
    eDerivVariationOn (T ∘ f) a b ≤ (‖T‖₊ : ℝ≥0∞) * eDerivVariationOn f a b := by
  have hS₁ : {t ∈ Set.Ioo a b | DifferentiableAt ℝ (T ∘ f) t} = Set.Ioo a b := by
    ext t; simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
    exact fun ht ↦ T.differentiableAt.comp t (hf t ht)
  have hS₂ : {t ∈ Set.Ioo a b | DifferentiableAt ℝ f t} = Set.Ioo a b := by
    ext t; simp only [Set.mem_sep_iff, and_iff_left_iff_imp]; exact hf t
  rw [eDerivVariationOn_def, eDerivVariationOn_def, hS₁, hS₂]
  have hderiv : Set.EqOn (deriv (T ∘ f)) (fun t ↦ T (deriv f t)) (Set.Ioo a b) :=
    fun t ht ↦ (T.hasFDerivAt.comp_hasDerivAt t (hf t ht).hasDerivAt).deriv
  rw [eVariationOn.congr hderiv]
  simp only [eVariationOn, ENNReal.mul_iSup]
  refine iSup_le fun p ↦ le_iSup_of_le p ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ T.lipschitzWith (deriv f (p.2.1 (i + 1))) (deriv f (p.2.1 i))

/-- Affine time-rescaling and translation transformation law for `Analysis.eDerivVariationOn`:
for `0 < s`, rescaling `t ↦ c + s * t` multiplies the derivative variation on `(a, b)` by `s`
relative to `(c + s * a, c + s * b)`. -/
theorem eDerivVariationOn_comp_affine (f : ℝ → F) (a b c : ℝ) {s : ℝ} (hs : 0 < s) :
    eDerivVariationOn (fun t ↦ f (c + s * t)) a b =
      ENNReal.ofReal s * eDerivVariationOn f (c + s * a) (c + s * b) := by
  let φ : ℝ → ℝ := fun t ↦ c + s * t
  have hφ_diff : ∀ t, HasDerivAt φ s t := fun t ↦ by
    simpa [φ] using ((hasDerivAt_id t).const_mul s).const_add c
  let S₁ : Set ℝ := {t ∈ Set.Ioo a b | DifferentiableAt ℝ f (φ t)}
  have hset : {t ∈ Set.Ioo a b | DifferentiableAt ℝ (f ∘ φ) t} = S₁ := by
    ext t; simp only [Set.mem_sep_iff, and_congr_right_iff, S₁]
    exact fun _ ↦ differentiableAt_comp_affine f c s t hs.ne'
  have hderiv : Set.EqOn (deriv (f ∘ φ)) (fun t ↦ s • deriv f (φ t)) S₁ :=
    fun t ht ↦ (ht.2.hasDerivAt.scomp t (hφ_diff t)).deriv
  have hmono : MonotoneOn φ S₁ := fun x _ y _ hxy ↦ by dsimp [φ]; nlinarith
  have hcomp : eVariationOn (fun t ↦ deriv f (φ t)) S₁ = eVariationOn (deriv f) (φ '' S₁) :=
    eVariationOn.comp_eq_of_monotoneOn (deriv f) φ hmono
  have him : φ '' S₁ = {u ∈ Set.Ioo (c + s * a) (c + s * b) | DifferentiableAt ℝ f u} :=
    image_affine_sep (DifferentiableAt ℝ f) a b c s hs
  change eDerivVariationOn (f ∘ φ) a b =
    ENNReal.ofReal s * eDerivVariationOn f (c + s * a) (c + s * b)
  rw [eDerivVariationOn_def, eDerivVariationOn_def, hset, eVariationOn.congr hderiv,
    eVariationOn_smul, hcomp, him, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    Real.norm_of_nonneg hs.le]

/-- Affine time-rescaling law for `Analysis.derivVariationOn`. -/
theorem derivVariationOn_comp_affine (f : ℝ → F) (a b c : ℝ) {s : ℝ} (hs : 0 < s) :
    derivVariationOn (fun t ↦ f (c + s * t)) a b =
      s * derivVariationOn f (c + s * a) (c + s * b) := by
  rw [derivVariationOn_def, derivVariationOn_def, eDerivVariationOn_comp_affine f a b c hs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le]

/-- Translation invariance of `Analysis.eDerivVariationOn`. -/
theorem eDerivVariationOn_comp_add (f : ℝ → F) (a b c : ℝ) :
    eDerivVariationOn (fun t ↦ f (c + t)) a b = eDerivVariationOn f (c + a) (c + b) := by
  simpa using eDerivVariationOn_comp_affine f a b c zero_lt_one

/-- Time-reversal invariance of `Analysis.eDerivVariationOn`. -/
theorem eDerivVariationOn_comp_sub (f : ℝ → F) (a b : ℝ) :
    eDerivVariationOn (fun t ↦ f (a + b - t)) a b = eDerivVariationOn f a b := by
  let ψ : ℝ → ℝ := fun t ↦ a + b - t
  have hψ_diff : ∀ t, HasDerivAt ψ (-1) t := fun t ↦ by
    simpa [ψ] using (hasDerivAt_id t).const_sub (a + b)
  let S₁ : Set ℝ := {t ∈ Set.Ioo a b | DifferentiableAt ℝ f (ψ t)}
  have hset : {t ∈ Set.Ioo a b | DifferentiableAt ℝ (f ∘ ψ) t} = S₁ := by
    ext t; simp only [Set.mem_sep_iff, and_congr_right_iff, S₁]; intro _
    simpa [Function.comp_def, ψ, sub_eq_add_neg] using
      differentiableAt_comp_affine f (a + b) (-1) t (by norm_num)
  have hderiv : Set.EqOn (deriv (f ∘ ψ)) (fun t ↦ (-1 : ℝ) • deriv f (ψ t)) S₁ :=
    fun t ht ↦ (ht.2.hasDerivAt.scomp t (hψ_diff t)).deriv
  have hanti : AntitoneOn ψ S₁ := fun x _ y _ hxy ↦ by dsimp [ψ]; linarith
  have hcomp : eVariationOn (fun t ↦ deriv f (ψ t)) S₁ = eVariationOn (deriv f) (ψ '' S₁) :=
    eVariationOn.comp_eq_of_antitoneOn (deriv f) ψ hanti
  change eDerivVariationOn (f ∘ ψ) a b = eDerivVariationOn f a b
  rw [eDerivVariationOn_def, eDerivVariationOn_def, hset, eVariationOn.congr hderiv,
    eVariationOn_smul, hcomp, image_sub_sep (DifferentiableAt ℝ f) a b]
  simp

end DerivVariation

section CurveTurn

variable {E : Type*}

/-- Lift of a curve `r : ℝ → E` to the graph of `f : E → ℝ` inside the `ℓ²` product
`WithLp 2 (E × ℝ)`. -/
def graphLift (f : E → ℝ) (r : ℝ → E) (t : ℝ) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (r t, f (r t))

/-- Definitional formula for `Analysis.graphLift`. -/
theorem graphLift_def (f : E → ℝ) (r : ℝ → E) (t : ℝ) :
    graphLift f r t = WithLp.toLp 2 (r t, f (r t)) :=
  rfl

/-- First coordinate of `Analysis.graphLift`. -/
@[simp]
theorem graphLift_fst (f : E → ℝ) (r : ℝ → E) (t : ℝ) : (graphLift f r t).fst = r t :=
  rfl

/-- Second coordinate of `Analysis.graphLift`. -/
@[simp]
theorem graphLift_snd (f : E → ℝ) (r : ℝ → E) (t : ℝ) : (graphLift f r t).snd = f (r t) :=
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended total turn (variation of the unit tangent vector) of the lifted graph curve
`t ↦ (r t, f (r t))` over the differentiability locus of `r` and `f ∘ r` in `(a, b)`. -/
noncomputable def eCurveTurnOn (f : E → ℝ) (r : ℝ → E) (a b : ℝ) : ℝ≥0∞ :=
  eVariationOn (fun t ↦ ‖deriv (graphLift f r) t‖⁻¹ • deriv (graphLift f r) t)
    {t ∈ Set.Ioo a b | DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (f ∘ r) t}

/-- Real-valued total turn of the lifted graph curve `t ↦ (r t, f (r t))` on `(a, b)`. -/
noncomputable def curveTurnOn (f : E → ℝ) (r : ℝ → E) (a b : ℝ) : ℝ :=
  (eCurveTurnOn f r a b).toReal

/-- Definitional formula for `Analysis.eCurveTurnOn`. -/
theorem eCurveTurnOn_def (f : E → ℝ) (r : ℝ → E) (a b : ℝ) :
    eCurveTurnOn f r a b =
      eVariationOn (fun t ↦ ‖deriv (graphLift f r) t‖⁻¹ • deriv (graphLift f r) t)
        {t ∈ Set.Ioo a b | DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (f ∘ r) t} :=
  rfl

/-- Definitional formula for `Analysis.curveTurnOn`. -/
theorem curveTurnOn_def (f : E → ℝ) (r : ℝ → E) (a b : ℝ) :
    curveTurnOn f r a b = (eCurveTurnOn f r a b).toReal :=
  rfl

/-- Differentiability of `Analysis.graphLift f r` at `t` is equivalent to joint
differentiability of `r` and `f ∘ r` at `t`. -/
theorem differentiableAt_graphLift_iff (f : E → ℝ) (r : ℝ → E) (t : ℝ) :
    DifferentiableAt ℝ (graphLift f r) t ↔
      DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (f ∘ r) t := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hr, hfr⟩ ↦ ?_⟩
  · exact (WithLp.fstL 2 ℝ E ℝ).differentiableAt.comp t h
  · exact (WithLp.sndL 2 ℝ E ℝ).differentiableAt.comp t h
  · exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.differentiableAt.comp t (hr.prodMk hfr)

/-- Derivative formula for `Analysis.graphLift f r` at a point where `r` and `f ∘ r` are
differentiable. -/
theorem deriv_graphLift {f : E → ℝ} {r : ℝ → E} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hfr : DifferentiableAt ℝ (f ∘ r) t) :
    deriv (graphLift f r) t = WithLp.toLp 2 (deriv r t, deriv (f ∘ r) t) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hr.hasDerivAt.prodMk hfr.hasDerivAt)).deriv

/-- Speed formula `‖deriv (graphLift f r) t‖ = √(1 + (deriv (f ∘ r) t) ^ 2)` along a unit-speed
parameterization `‖deriv r t‖ = 1` where `f ∘ r` is differentiable. -/
theorem norm_deriv_graphLift_eq_sqrt {f : E → ℝ} {r : ℝ → E} {t : ℝ}
    (hfr : DifferentiableAt ℝ (f ∘ r) t) (hr : ‖deriv r t‖ = 1) :
    ‖deriv (graphLift f r) t‖ = Real.sqrt (1 + (deriv (f ∘ r) t) ^ 2) := by
  have hdr : DifferentiableAt ℝ r t := by
    by_contra h
    rw [deriv_zero_of_not_differentiableAt h, norm_zero] at hr
    exact zero_ne_one hr
  rw [deriv_graphLift hdr hfr, WithLp.prod_norm_eq_of_L2]
  simp [hr, Real.norm_eq_abs, sq_abs]

/-- Congruence of `Analysis.eCurveTurnOn` when two curve parameterizations agree on `(a, b)`. -/
theorem eCurveTurnOn_congr (f : E → ℝ) {r₁ r₂ : ℝ → E} {a b : ℝ}
    (hr : Set.EqOn r₁ r₂ (Set.Ioo a b)) :
    eCurveTurnOn f r₁ a b = eCurveTurnOn f r₂ a b := by
  have hev_r : ∀ t ∈ Set.Ioo a b, r₁ =ᶠ[𝓝 t] r₂ :=
    fun t ht ↦ Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hr
  have hev_fr : ∀ t ∈ Set.Ioo a b, (f ∘ r₁) =ᶠ[𝓝 t] (f ∘ r₂) :=
    fun t ht ↦ Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by simp [hr hs]
  have hev_gl : ∀ t ∈ Set.Ioo a b, graphLift f r₁ =ᶠ[𝓝 t] graphLift f r₂ :=
    fun t ht ↦ Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
      simp [graphLift_def, hr hs]
  have hset : {t ∈ Set.Ioo a b | DifferentiableAt ℝ r₁ t ∧ DifferentiableAt ℝ (f ∘ r₁) t} =
      {t ∈ Set.Ioo a b | DifferentiableAt ℝ r₂ t ∧ DifferentiableAt ℝ (f ∘ r₂) t} := by
    ext t; simp only [Set.mem_sep_iff, and_congr_right_iff]; intro ht
    rw [(hev_r t ht).differentiableAt_iff, (hev_fr t ht).differentiableAt_iff]
  rw [eCurveTurnOn_def, eCurveTurnOn_def, hset]
  exact eVariationOn.congr fun t ht ↦ by rw [(hev_gl t ht.1).deriv_eq]

/-- Congruence of `Analysis.curveTurnOn` when two curve parameterizations agree on `(a, b)`. -/
theorem curveTurnOn_congr (f : E → ℝ) {r₁ r₂ : ℝ → E} {a b : ℝ}
    (hr : Set.EqOn r₁ r₂ (Set.Ioo a b)) :
    curveTurnOn f r₁ a b = curveTurnOn f r₂ a b := by
  rw [curveTurnOn_def, curveTurnOn_def, eCurveTurnOn_congr f hr]

/-- Interval monotonicity of `Analysis.eCurveTurnOn`. -/
theorem eCurveTurnOn_mono_interval (f : E → ℝ) (r : ℝ → E) {a b c d : ℝ}
    (h : Set.Icc c d ⊆ Set.Icc a b) :
    eCurveTurnOn f r c d ≤ eCurveTurnOn f r a b :=
  eVariationOn.mono _ fun _ ht ↦ ⟨ioo_subset_ioo_of_icc_subset_icc h ht.1, ht.2⟩

/-- When `b ≤ a`, `Analysis.eCurveTurnOn` vanishes. -/
theorem eCurveTurnOn_zero_of_le (f : E → ℝ) (r : ℝ → E) {a b : ℝ} (h : b ≤ a) :
    eCurveTurnOn f r a b = 0 := by
  simp [eCurveTurnOn_def, Set.Ioo_eq_empty_of_le h]

/-- On a degenerate interval `[a, a]`, `Analysis.eCurveTurnOn` vanishes. -/
@[simp]
theorem eCurveTurnOn_self (f : E → ℝ) (r : ℝ → E) (a : ℝ) : eCurveTurnOn f r a a = 0 :=
  eCurveTurnOn_zero_of_le f r le_rfl

/-- When `b ≤ a`, `Analysis.curveTurnOn` vanishes. -/
@[simp]
theorem curveTurnOn_zero_of_le (f : E → ℝ) (r : ℝ → E) {a b : ℝ} (h : b ≤ a) :
    curveTurnOn f r a b = 0 := by
  simp [curveTurnOn_def, eCurveTurnOn_zero_of_le f r h]

/-- On a degenerate interval `[a, a]`, `Analysis.curveTurnOn` vanishes. -/
theorem curveTurnOn_self (f : E → ℝ) (r : ℝ → E) (a : ℝ) : curveTurnOn f r a a = 0 :=
  curveTurnOn_zero_of_le f r le_rfl

/-- Positive affine time-rescaling invariance of `Analysis.eCurveTurnOn`. -/
theorem eCurveTurnOn_comp_affine (f : E → ℝ) (r : ℝ → E) (a b c : ℝ) {s : ℝ} (hs : 0 < s) :
    eCurveTurnOn f (fun t ↦ r (c + s * t)) a b =
      eCurveTurnOn f r (c + s * a) (c + s * b) := by
  let φ : ℝ → ℝ := fun t ↦ c + s * t
  have hφ_diff : ∀ t, HasDerivAt φ s t := fun t ↦ by
    simpa [φ] using ((hasDerivAt_id t).const_mul s).const_add c
  let S₁ : Set ℝ := {t ∈ Set.Ioo a b | DifferentiableAt ℝ (graphLift f r) (φ t)}
  let S₂ : Set ℝ :=
    {u ∈ Set.Ioo (c + s * a) (c + s * b) | DifferentiableAt ℝ (graphLift f r) u}
  have hS₁ :
      {t ∈ Set.Ioo a b | DifferentiableAt ℝ (r ∘ φ) t ∧ DifferentiableAt ℝ (f ∘ (r ∘ φ)) t} =
        S₁ := by
    ext t; simp only [Set.mem_sep_iff, and_congr_right_iff, S₁]; intro _
    rw [← differentiableAt_graphLift_iff f (r ∘ φ) t]
    exact differentiableAt_comp_affine (graphLift f r) c s t hs.ne'
  have hS₂ :
      {u ∈ Set.Ioo (c + s * a) (c + s * b) |
        DifferentiableAt ℝ r u ∧ DifferentiableAt ℝ (f ∘ r) u} = S₂ := by
    ext u; simp only [Set.mem_sep_iff, and_congr_right_iff, S₂]; intro _
    exact (differentiableAt_graphLift_iff f r u).symm
  have hderiv : Set.EqOn
      (fun t ↦ ‖deriv (graphLift f (r ∘ φ)) t‖⁻¹ • deriv (graphLift f (r ∘ φ)) t)
      ((fun u ↦ ‖deriv (graphLift f r) u‖⁻¹ • deriv (graphLift f r) u) ∘ φ) S₁ := by
    intro t ht
    have hdt : deriv (graphLift f r ∘ φ) t = s • deriv (graphLift f r) (φ t) :=
      (ht.2.hasDerivAt.scomp t (hφ_diff t)).deriv
    change ‖deriv (graphLift f r ∘ φ) t‖⁻¹ • deriv (graphLift f r ∘ φ) t =
      ‖deriv (graphLift f r) (φ t)‖⁻¹ • deriv (graphLift f r) (φ t)
    rw [hdt, norm_smul, Real.norm_of_nonneg hs.le, mul_inv, smul_smul]
    congr 1; ring_nf; rw [mul_inv_cancel₀ hs.ne', one_mul]
  have hmono : MonotoneOn φ S₁ := fun x _ y _ hxy ↦ by dsimp [φ]; nlinarith
  change eCurveTurnOn f (r ∘ φ) a b = eCurveTurnOn f r (c + s * a) (c + s * b)
  rw [eCurveTurnOn_def, eCurveTurnOn_def, hS₁, hS₂, eVariationOn.congr hderiv,
    eVariationOn.comp_eq_of_monotoneOn _ φ hmono]
  exact congrArg (eVariationOn _) (image_affine_sep (DifferentiableAt ℝ (graphLift f r)) a b c s hs)

/-- Positive affine time-rescaling invariance of `Analysis.curveTurnOn`. -/
theorem curveTurnOn_comp_affine (f : E → ℝ) (r : ℝ → E) (a b c : ℝ) {s : ℝ} (hs : 0 < s) :
    curveTurnOn f (fun t ↦ r (c + s * t)) a b =
      curveTurnOn f r (c + s * a) (c + s * b) := by
  rw [curveTurnOn_def, curveTurnOn_def, eCurveTurnOn_comp_affine f r a b c hs]

/-- Time-reversal invariance of `Analysis.eCurveTurnOn`. -/
theorem eCurveTurnOn_comp_sub (f : E → ℝ) (r : ℝ → E) (a b : ℝ) :
    eCurveTurnOn f (fun t ↦ r (a + b - t)) a b = eCurveTurnOn f r a b := by
  let ψ : ℝ → ℝ := fun t ↦ a + b - t
  have hψ_diff : ∀ t, HasDerivAt ψ (-1) t := fun t ↦ by
    simpa [ψ] using (hasDerivAt_id t).const_sub (a + b)
  let S₁ : Set ℝ := {t ∈ Set.Ioo a b | DifferentiableAt ℝ (graphLift f r) (ψ t)}
  let S₂ : Set ℝ := {u ∈ Set.Ioo a b | DifferentiableAt ℝ (graphLift f r) u}
  have hS₁ :
      {t ∈ Set.Ioo a b | DifferentiableAt ℝ (r ∘ ψ) t ∧ DifferentiableAt ℝ (f ∘ (r ∘ ψ)) t} =
        S₁ := by
    ext t; simp only [Set.mem_sep_iff, and_congr_right_iff, S₁]; intro _
    rw [← differentiableAt_graphLift_iff f (r ∘ ψ) t]
    change DifferentiableAt ℝ (graphLift f r ∘ ψ) t ↔ DifferentiableAt ℝ (graphLift f r) (ψ t)
    simpa [Function.comp_def, ψ, sub_eq_add_neg] using
      differentiableAt_comp_affine (graphLift f r) (a + b) (-1) t (by norm_num)
  have hS₂ :
      {u ∈ Set.Ioo a b | DifferentiableAt ℝ r u ∧ DifferentiableAt ℝ (f ∘ r) u} = S₂ := by
    ext u; simp only [Set.mem_sep_iff, and_congr_right_iff, S₂]; intro _
    exact (differentiableAt_graphLift_iff f r u).symm
  have hderiv : Set.EqOn
      (fun t ↦ ‖deriv (graphLift f (r ∘ ψ)) t‖⁻¹ • deriv (graphLift f (r ∘ ψ)) t)
      (fun t ↦ (-1 : ℝ) •
        (‖deriv (graphLift f r) (ψ t)‖⁻¹ • deriv (graphLift f r) (ψ t))) S₁ := by
    intro t ht
    have hdt : deriv (graphLift f r ∘ ψ) t = (-1 : ℝ) • deriv (graphLift f r) (ψ t) :=
      (ht.2.hasDerivAt.scomp t (hψ_diff t)).deriv
    change ‖deriv (graphLift f r ∘ ψ) t‖⁻¹ • deriv (graphLift f r ∘ ψ) t =
      (-1 : ℝ) • (‖deriv (graphLift f r) (ψ t)‖⁻¹ • deriv (graphLift f r) (ψ t))
    rw [hdt, norm_smul, norm_neg, norm_one, one_mul, smul_comm]
  have hanti : AntitoneOn ψ S₁ := fun x _ y _ hxy ↦ by dsimp [ψ]; linarith
  have hcomp :
      eVariationOn (fun t ↦ ‖deriv (graphLift f r) (ψ t)‖⁻¹ • deriv (graphLift f r) (ψ t)) S₁ =
      eVariationOn (fun u ↦ ‖deriv (graphLift f r) u‖⁻¹ • deriv (graphLift f r) u) (ψ '' S₁) :=
    eVariationOn.comp_eq_of_antitoneOn
      (fun u ↦ ‖deriv (graphLift f r) u‖⁻¹ • deriv (graphLift f r) u) ψ hanti
  have him : ψ '' S₁ = S₂ := image_sub_sep (DifferentiableAt ℝ (graphLift f r)) a b
  change eCurveTurnOn f (r ∘ ψ) a b = eCurveTurnOn f r a b
  rw [eCurveTurnOn_def, eCurveTurnOn_def, hS₁, hS₂, eVariationOn.congr hderiv, eVariationOn_smul,
    hcomp, him]
  simp

/-- Time-reversal invariance of `Analysis.curveTurnOn`. -/
theorem curveTurnOn_comp_sub (f : E → ℝ) (r : ℝ → E) (a b : ℝ) :
    curveTurnOn f (fun t ↦ r (a + b - t)) a b = curveTurnOn f r a b := by
  rw [curveTurnOn_def, curveTurnOn_def, eCurveTurnOn_comp_sub]

/-- Witness: an affine graph line `t ↦ (t, m * t + c)` has zero curve turn. -/
theorem curveTurnOn_linear_zero (m c a b : ℝ) :
    curveTurnOn (fun x : ℝ ↦ m * x + c) id a b = 0 := by
  have hderiv : ∀ t : ℝ, deriv (graphLift (fun x : ℝ ↦ m * x + c) id) t =
      WithLp.toLp 2 ((1 : ℝ), m) := by
    intro t
    have hfr : DifferentiableAt ℝ ((fun x : ℝ ↦ m * x + c) ∘ id) t :=
      (differentiableAt_id.const_mul m).add_const c
    have hd1 : deriv id t = 1 := deriv_id t
    have hd2 : deriv ((fun x : ℝ ↦ m * x + c) ∘ id) t = m := by simp
    rw [deriv_graphLift differentiableAt_id hfr, hd1, hd2]
  have he : eCurveTurnOn (fun x : ℝ ↦ m * x + c) id a b = 0 := by
    rw [eCurveTurnOn_def]
    refine eVariationOn.constant_on ?_
    rintro _ ⟨t₁, _, rfl⟩ _ ⟨t₂, _, rfl⟩
    dsimp only
    rw [hderiv t₁, hderiv t₂]
  simp [curveTurnOn_def, he]

end CurveTurn

end Analysis
