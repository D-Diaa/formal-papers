module

public import PaperLib.Analysis.Bifurcation.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Local One-Dimensional Bifurcations: Saddle-Node, Transcritical, Pitchfork, and Period-Doubling

This module develops the classical codimension-one local bifurcation theory for smooth
one-parameter families of scalar vector fields `f : ℝ × ℝ → ℝ` (with state `x` first and
parameter `μ` second) and scalar discrete maps `g : ℝ × ℝ → ℝ`, including persistence of
hyperbolic equilibria, saddle-node (fold), transcritical (exchange of stability),
`ℤ₂`-symmetric pitchfork (supercritical and subcritical), and period-doubling (flip)
bifurcations, together with concrete non-vacuity witnesses.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Topology

namespace Dynamics.LocalBifurcation

/-! ## Section 1: Linearized Stability and Nondegeneracy Predicates -/
/-- An equilibrium `(x₀, μ₀)` of `f(x, μ) = 0` is *hyperbolic* if the spatial derivative
`∂ₓ f(x₀, μ₀)` is nonzero. -/
def IsHyperbolicEquilibrium (f : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) : Prop :=
  f (x₀, μ₀) = 0 ∧ deriv (fun x ↦ f (x, μ₀)) x₀ ≠ 0
/-- An equilibrium `(x₀, μ₀)` of `f(x, μ) = 0` is *linearly stable* if `∂ₓ f(x₀, μ₀) < 0`. -/
def IsLinearlyStable (f : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) : Prop :=
  f (x₀, μ₀) = 0 ∧ deriv (fun x ↦ f (x, μ₀)) x₀ < 0
/-- An equilibrium `(x₀, μ₀)` of `f(x, μ) = 0` is *linearly unstable* if `0 < ∂ₓ f(x₀, μ₀)`. -/
def IsLinearlyUnstable (f : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) : Prop :=
  f (x₀, μ₀) = 0 ∧ 0 < deriv (fun x ↦ f (x, μ₀)) x₀
/-- The Schwarzian-type cubic nondegeneracy coefficient
`½ (∂ₓ² g(x₀, μ₀))² + ⅓ ∂ₓ³ g(x₀, μ₀)` governing the criticality of a period-doubling
(flip) bifurcation of a scalar map `g(x, μ)`. -/
noncomputable def schwarzianNondegCoeff (g : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv (deriv (fun x ↦ g (x, μ₀))) x₀) ^ 2 +
    (1 / 3 : ℝ) * iteratedDeriv 3 (fun x ↦ g (x, μ₀)) x₀
theorem isHyperbolicEquilibrium_def (f : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) :
    IsHyperbolicEquilibrium f x₀ μ₀ = (f (x₀, μ₀) = 0 ∧ deriv (fun x ↦ f (x, μ₀)) x₀ ≠ 0) := by rfl
@[simp, grind =] theorem isHyperbolicEquilibrium_iff (f : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) :
    IsHyperbolicEquilibrium f x₀ μ₀ ↔ f (x₀, μ₀) = 0 ∧ deriv (fun x ↦ f (x, μ₀)) x₀ ≠ 0 := by rfl
theorem isLinearlyStable_def (f : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) :
    IsLinearlyStable f x₀ μ₀ = (f (x₀, μ₀) = 0 ∧ deriv (fun x ↦ f (x, μ₀)) x₀ < 0) := by rfl
@[simp, grind =] theorem isLinearlyStable_iff (f : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) :
    IsLinearlyStable f x₀ μ₀ ↔ f (x₀, μ₀) = 0 ∧ deriv (fun x ↦ f (x, μ₀)) x₀ < 0 := by rfl
theorem isLinearlyUnstable_def (f : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) :
    IsLinearlyUnstable f x₀ μ₀ = (f (x₀, μ₀) = 0 ∧ 0 < deriv (fun x ↦ f (x, μ₀)) x₀) := by rfl
@[simp, grind =] theorem isLinearlyUnstable_iff (f : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) :
    IsLinearlyUnstable f x₀ μ₀ ↔ f (x₀, μ₀) = 0 ∧ 0 < deriv (fun x ↦ f (x, μ₀)) x₀ := by rfl
theorem schwarzianNondegCoeff_def :
    schwarzianNondegCoeff = fun (g : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) ↦
      (1 / 2 : ℝ) * (deriv (deriv (fun x ↦ g (x, μ₀))) x₀) ^ 2 +
        (1 / 3 : ℝ) * iteratedDeriv 3 (fun x ↦ g (x, μ₀)) x₀ := by rfl
@[simp, grind =] theorem schwarzianNondegCoeff_apply (g : ℝ × ℝ → ℝ) (x₀ μ₀ : ℝ) :
    schwarzianNondegCoeff g x₀ μ₀ =
      (1 / 2 : ℝ) * (deriv (deriv (fun x ↦ g (x, μ₀))) x₀) ^ 2 +
        (1 / 3 : ℝ) * iteratedDeriv 3 (fun x ↦ g (x, μ₀)) x₀ := by rfl
theorem IsLinearlyStable.isHyperbolicEquilibrium {f : ℝ × ℝ → ℝ} {x₀ μ₀ : ℝ}
    (h : IsLinearlyStable f x₀ μ₀) : IsHyperbolicEquilibrium f x₀ μ₀ := by
  rw [isLinearlyStable_iff] at h; exact ⟨h.1, ne_of_lt h.2⟩
theorem IsLinearlyUnstable.isHyperbolicEquilibrium {f : ℝ × ℝ → ℝ} {x₀ μ₀ : ℝ}
    (h : IsLinearlyUnstable f x₀ μ₀) : IsHyperbolicEquilibrium f x₀ μ₀ := by
  rw [isLinearlyUnstable_iff] at h; exact ⟨h.1, ne_of_gt h.2⟩
theorem isHyperbolicEquilibrium_iff_stable_or_unstable {f : ℝ × ℝ → ℝ} {x₀ μ₀ : ℝ} :
    IsHyperbolicEquilibrium f x₀ μ₀ ↔ IsLinearlyStable f x₀ μ₀ ∨ IsLinearlyUnstable f x₀ μ₀ := by
  simp only [isHyperbolicEquilibrium_iff, isLinearlyStable_iff, isLinearlyUnstable_iff]
  refine ⟨fun ⟨h0, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨h0, ·⟩) (⟨h0, ·⟩), ?_⟩
  rintro (⟨h0, hlt⟩ | ⟨h0, hgt⟩)
  · exact ⟨h0, ne_of_lt hlt⟩
  · exact ⟨h0, ne_of_gt hgt⟩
theorem not_isLinearlyStable_and_unstable {f : ℝ × ℝ → ℝ} {x₀ μ₀ : ℝ} :
    ¬ (IsLinearlyStable f x₀ μ₀ ∧ IsLinearlyUnstable f x₀ μ₀) := by
  rintro ⟨⟨_, hlt⟩, ⟨_, hgt⟩⟩; exact lt_asymm hlt hgt

/-! ## Private Calculus and Geometry Helpers -/
private lemma Ioo_sub_le {c r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    Ioo (c - r₁) (c + r₁) ⊆ Ioo (c - r₂) (c + r₂) :=
  Ioo_subset_Ioo (by linarith) (by linarith)
private lemma mem_ball_of_Ioo {c r₁ r₂ x : ℝ} (h : r₁ ≤ r₂)
    (hx : x ∈ Ioo (c - r₁) (c + r₁)) : x ∈ Metric.ball c r₂ := by
  rw [Real.ball_eq_Ioo]; exact Ioo_sub_le h hx
private lemma partial_fst_eq_fderiv {f : ℝ × ℝ → ℝ} {x μ : ℝ} (hf : DifferentiableAt ℝ f (x, μ)) :
    deriv (fun y ↦ f (y, μ)) x = fderiv ℝ f (x, μ) (1, 0) := by
  have hγ : HasDerivAt (fun y : ℝ ↦ (y, μ)) (1, 0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x μ)
  exact (hf.hasFDerivAt.comp_hasDerivAt x hγ).deriv
private lemma partial_snd_eq_fderiv {f : ℝ × ℝ → ℝ} {x μ : ℝ} (hf : DifferentiableAt ℝ f (x, μ)) :
    deriv (fun ν ↦ f (x, ν)) μ = fderiv ℝ f (x, μ) (0, 1) := by
  have hγ : HasDerivAt (fun ν : ℝ ↦ (x, ν)) (0, 1) μ :=
    (hasDerivAt_const μ x).prodMk (hasDerivAt_id' μ)
  exact (hf.hasFDerivAt.comp_hasDerivAt μ hγ).deriv
private lemma continuousOn_partial_fst {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f (y, p.2)) p.1) Ω :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
    (hf.fderiv_of_isOpen hΩ (m := 0) (by norm_num)).continuousOn).congr fun _ hp ↦
    partial_fst_eq_fderiv ((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero)
private lemma continuousOn_partial_snd {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun ν ↦ f (p.1, ν)) p.2) Ω :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
    (hf.fderiv_of_isOpen hΩ (m := 0) (by norm_num)).continuousOn).congr fun _ hp ↦
    partial_snd_eq_fderiv ((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero)
private lemma isInvertible_real_clm {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) : L.IsInvertible := by
  have hmul : ∀ x : ℝ, L x = x * L 1 := fun x ↦ by simpa [smul_eq_mul] using L.map_smul x (1 : ℝ)
  exact ⟨ContinuousLinearEquiv.equivOfInverse L ((L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]; rw [hmul x]; field_simp [hL])
    (fun y ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]; rw [hmul ((L 1)⁻¹ * y)]; field_simp [hL]),
    rfl⟩
private lemma real_clm_inverse_apply_one {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.inverse 1 = (L 1)⁻¹ := by
  rcases isInvertible_real_clm hL with ⟨e, rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  have h3 : e (e.symm 1) = e.symm 1 * e 1 := by
    simpa [smul_eq_mul] using e.map_smul (e.symm 1) (1 : ℝ)
  exact eq_inv_of_mul_eq_one_left (h3.symm.trans (e.apply_symm_apply 1))
private lemma sign_mul_self_pos {c : ℝ} (hc : c ≠ 0) : 0 < Real.sign c * c := by
  rcases lt_or_gt_of_ne hc with h | h <;>
    [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;> linarith
private lemma sign_ne_zero {c : ℝ} (hc : c ≠ 0) : Real.sign c ≠ 0 := by
  rcases lt_or_gt_of_ne hc with h | h <;>
    [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;> norm_num
private lemma sign_sq_eq_one {c : ℝ} (hc : c ≠ 0) : (Real.sign c) ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hc with h | h <;>
    [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;> norm_num
private lemma eventually_mul_pos_of_hasDerivAt_zero {φ : ℝ → ℝ} {μ₀ c : ℝ}
    (hφ0 : φ μ₀ = 0) (hφ : HasDerivAt φ c μ₀) (hc : c ≠ 0) :
    ∀ᶠ μ in 𝓝 μ₀, μ ≠ μ₀ → 0 < c * (μ - μ₀) * φ μ := by
  have hev : ∀ᶠ μ in 𝓝[≠] μ₀, 0 < c * slope φ μ₀ μ :=
    (tendsto_const_nhds.mul (hasDerivAt_iff_tendsto_slope.mp hφ)).eventually
      (Ioi_mem_nhds (mul_self_pos.mpr hc))
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with μ hμ hne
  have hs := hμ hne; rw [slope_def_field, hφ0, sub_zero] at hs
  have hne' : μ - μ₀ ≠ 0 := sub_ne_zero.mpr hne
  have hprod := mul_pos (sq_pos_of_ne_zero hne') hs
  have heq : (μ - μ₀) ^ 2 * (c * (φ μ / (μ - μ₀))) = c * (μ - μ₀) * φ μ := by field_simp [hne']
  linarith
private lemma prod_Ioo_mem_nhds {x₀ μ₀ : ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 (x₀, μ₀)) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), Ioo (x₀ - ε) (x₀ + ε) ×ˢ Ioo (μ₀ - η) (μ₀ + η) ⊆ U := by
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
  rcases hU with ⟨s, hs, t, ht, hst⟩
  rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hε, hεs⟩
  rcases Metric.mem_nhds_iff.mp ht with ⟨η, hη, hηt⟩
  exact ⟨ε, hε, η, hη, fun _ hp ↦ hst ⟨hεs (mem_ball_of_Ioo le_rfl hp.1),
    hηt (mem_ball_of_Ioo le_rfl hp.2)⟩⟩
private lemma parabolic_curve_level_sets {γ : ℝ → ℝ} {x₀ μ₀ ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η)
    (hγ : ContDiffOn ℝ 2 γ (Ioo (x₀ - ε) (x₀ + ε)))
    (hγ0 : γ x₀ = μ₀) (hγ' : deriv γ x₀ = 0) (hγ'' : deriv (deriv γ) x₀ ≠ 0) :
    let s := Real.sign (deriv (deriv γ) x₀)
    ∃ ε' ∈ Ioc (0 : ℝ) ε, ∃ η₀ ∈ Ioo (0 : ℝ) η,
      StrictAntiOn (fun x ↦ s * γ x) (Ioc (x₀ - ε') x₀) ∧
      StrictMonoOn (fun x ↦ s * γ x) (Ico x₀ (x₀ + ε')) ∧
      (∀ x ∈ Ioo (x₀ - ε') x₀, s * deriv γ x < 0) ∧
      (∀ x ∈ Ioo x₀ (x₀ + ε'), 0 < s * deriv γ x) ∧
      (∀ x ∈ Ioo (x₀ - ε') (x₀ + ε'), x ≠ x₀ → 0 < s * (γ x - μ₀)) ∧
      (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), s * (μ - μ₀) < 0 →
        ∀ x ∈ Ioo (x₀ - ε') (x₀ + ε'), γ x ≠ μ) ∧
      {x ∈ Ioo (x₀ - ε') (x₀ + ε') | γ x = μ₀} = {x₀} ∧
      ∀ μ ∈ Ioo (μ₀ - η₀) (μ₀ + η₀), 0 < s * (μ - μ₀) →
        ∃ x₁ ∈ Ioo (x₀ - ε') x₀, ∃ x₂ ∈ Ioo x₀ (x₀ + ε'),
          {x ∈ Ioo (x₀ - ε') (x₀ + ε') | γ x = μ} = {x₁, x₂} := by
  intro s
  have hγ1 : ContDiffOn ℝ 1 γ (Ioo (x₀ - ε) (x₀ + ε)) := hγ.of_le one_le_two
  have hdγ1 : ContDiffOn ℝ 1 (deriv γ) (Ioo (x₀ - ε) (x₀ + ε)) :=
    hγ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdd_cont : ContinuousAt (deriv (deriv γ)) x₀ :=
    (hdγ1.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  rcases Metric.mem_nhds_iff.mp ((continuousAt_const.mul hdd_cont).eventually
    (Ioi_mem_nhds (sign_mul_self_pos hγ''))) with ⟨δ, hδ, hδ_sub⟩
  set ε' := min ε δ
  have hε'_pos : 0 < ε' := lt_min hε hδ
  have hsub := Ioo_sub_le (c := x₀) (min_le_left ε δ)
  have hd_mono : StrictMonoOn (fun x ↦ s * deriv γ x) (Ioo (x₀ - ε') (x₀ + ε')) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (continuousOn_const.mul (hdγ1.continuousOn.mono hsub)) fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [deriv_const_mul _ ((hdγ1.contDiffAt (isOpen_Ioo.mem_nhds (hsub hx))).differentiableAt
      one_ne_zero)]
    exact hδ_sub (mem_ball_of_Ioo (min_le_right _ _) hx)
  have hx0' : x₀ ∈ Ioo (x₀ - ε') (x₀ + ε') := ⟨by linarith, by linarith⟩
  have hderiv_neg : ∀ x ∈ Ioo (x₀ - ε') x₀, s * deriv γ x < 0 := fun x hx ↦ by
    simpa [hγ'] using hd_mono ⟨hx.1, by linarith [hx.2]⟩ hx0' hx.2
  have hderiv_pos : ∀ x ∈ Ioo x₀ (x₀ + ε'), 0 < s * deriv γ x := fun x hx ↦ by
    simpa [hγ'] using hd_mono hx0' ⟨by linarith [hx.1], hx.2⟩ hx.1
  have hanti : StrictAntiOn (fun x ↦ s * γ x) (Ioc (x₀ - ε') x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (continuousOn_const.mul (hγ1.continuousOn.mono fun x hx ↦ hsub ⟨hx.1, by linarith [hx.2]⟩))
      fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [deriv_const_mul _ ((hγ1.contDiffAt (isOpen_Ioo.mem_nhds
      (hsub ⟨hx.1, by linarith [hx.2]⟩))).differentiableAt one_ne_zero)]
    exact hderiv_neg x hx
  have hmono : StrictMonoOn (fun x ↦ s * γ x) (Ico x₀ (x₀ + ε')) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (continuousOn_const.mul (hγ1.continuousOn.mono fun x hx ↦ hsub ⟨by linarith [hx.1], hx.2⟩))
      fun x hx ↦ ?_
    rw [interior_Ico] at hx
    rw [deriv_const_mul _ ((hγ1.contDiffAt (isOpen_Ioo.mem_nhds
      (hsub ⟨by linarith [hx.1], hx.2⟩))).differentiableAt one_ne_zero)]
    exact hderiv_pos x hx
  have hgt_mu0 : ∀ x ∈ Ioo (x₀ - ε') (x₀ + ε'), x ≠ x₀ → 0 < s * (γ x - μ₀) := fun x hx hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hanti ⟨hx.1, le_of_lt hlt⟩ ⟨by linarith, le_rfl⟩ hlt
      dsimp only at h; rw [hγ0] at h; linarith
    · have h := hmono ⟨le_rfl, by linarith⟩ ⟨le_of_lt hgt, hx.2⟩ hgt
      dsimp only at h; rw [hγ0] at h; linarith
  have h_no_root : ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), s * (μ - μ₀) < 0 →
      ∀ x ∈ Ioo (x₀ - ε') (x₀ + ε'), γ x ≠ μ := fun μ _ hμ x hx heq ↦ by
    by_cases hxeq : x = x₀
    · subst hxeq; rw [hγ0] at heq; subst heq; linarith
    · have := hgt_mu0 x hx hxeq; rw [heq] at this; linarith
  have h_zero_root : {x ∈ Ioo (x₀ - ε') (x₀ + ε') | γ x = μ₀} = {x₀} := by
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hx, heq⟩ ↦ by_contra fun hne ↦ ?_, by rintro rfl; exact ⟨hx0', hγ0⟩⟩
    have := hgt_mu0 x hx hne; rw [heq] at this; linarith
  have hlv : 0 < s * (γ (x₀ - ε' / 2) - μ₀) := hgt_mu0 _ ⟨by linarith, by linarith⟩ (by linarith)
  have hrv : 0 < s * (γ (x₀ + ε' / 2) - μ₀) := hgt_mu0 _ ⟨by linarith, by linarith⟩ (by linarith)
  set η₀ := min (η / 2) (min (s * (γ (x₀ - ε' / 2) - μ₀)) (s * (γ (x₀ + ε' / 2) - μ₀)))
  refine ⟨ε', ⟨hε'_pos, min_le_left _ _⟩, η₀,
    ⟨lt_min (by linarith) (lt_min hlv hrv), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩,
    hanti, hmono, hderiv_neg, hderiv_pos, hgt_mu0, h_no_root, h_zero_root, ?_⟩
  intro μ hμ hμ_side
  have hs_abs : s * (μ - μ₀) < η₀ := by
    rcases lt_or_gt_of_ne hγ'' with hlt | hgt
    · rw [show s = -1 from Real.sign_of_neg hlt]; linarith [hμ.1]
    · rw [show s = 1 from Real.sign_of_pos hgt]; linarith [hμ.2]
  have hμl : s * μ < s * γ (x₀ - ε' / 2) := by
    have h1 : η₀ ≤ s * (γ (x₀ - ε' / 2) - μ₀) := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hμr : s * μ < s * γ (x₀ + ε' / 2) := by
    have h1 : η₀ ≤ s * (γ (x₀ + ε' / 2) - μ₀) := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hcl : ContinuousOn (fun x ↦ s * γ x) (Icc (x₀ - ε' / 2) x₀) := continuousOn_const.mul
    (hγ1.continuousOn.mono fun x hx ↦ hsub ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hcr : ContinuousOn (fun x ↦ s * γ x) (Icc x₀ (x₀ + ε' / 2)) := continuousOn_const.mul
    (hγ1.continuousOn.mono fun x hx ↦ hsub ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rcases intermediate_value_Icc' (by linarith : x₀ - ε' / 2 ≤ x₀) hcl
    (by rw [hγ0]; exact ⟨by linarith, le_of_lt hμl⟩) with ⟨x₁, hx₁_Icc, hx₁_eq⟩
  rcases intermediate_value_Icc (by linarith : x₀ ≤ x₀ + ε' / 2) hcr
    (by rw [hγ0]; exact ⟨by linarith, le_of_lt hμr⟩) with ⟨x₂, hx₂_Icc, hx₂_eq⟩
  have hγx₁ : γ x₁ = μ := mul_left_cancel₀ (sign_ne_zero hγ'') hx₁_eq
  have hγx₂ : γ x₂ = μ := mul_left_cancel₀ (sign_ne_zero hγ'') hx₂_eq
  have hx₁_lt : x₁ < x₀ := lt_of_le_of_ne hx₁_Icc.2 fun h ↦ by
    rw [h, hγ0] at hγx₁; rw [← hγx₁] at hμ_side; linarith
  have hx₂_gt : x₀ < x₂ := lt_of_le_of_ne hx₂_Icc.1 fun h ↦ by
    rw [← h, hγ0] at hγx₂; rw [← hγx₂] at hμ_side; linarith
  refine ⟨x₁, ⟨by linarith [hx₁_Icc.1], hx₁_lt⟩, x₂, ⟨hx₂_gt, by linarith [hx₂_Icc.2]⟩, ?_⟩
  ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hx, heq⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · exact Or.inl (hanti.injOn ⟨hx.1, le_of_lt hlt⟩ ⟨by linarith [hx₁_Icc.1], le_of_lt hx₁_lt⟩
        (by rw [heq, hγx₁]))
    · rw [hγ0] at heq; rw [← heq] at hμ_side; linarith
    · exact Or.inr (hmono.injOn ⟨le_of_lt hgt, hx.2⟩ ⟨le_of_lt hx₂_gt, by linarith [hx₂_Icc.2]⟩
        (by rw [heq, hγx₂]))
  · rintro (rfl | rfl)
    · exact ⟨⟨by linarith [hx₁_Icc.1], by linarith⟩, hγx₁⟩
    · exact ⟨⟨by linarith, by linarith [hx₂_Icc.2]⟩, hγx₂⟩

/-! ## Section 2: Persistence of Hyperbolic Equilibria -/
/-- Smooth persistence of hyperbolic equilibria without bifurcation: if `f(x₀, μ₀) = 0` and
`∂ₓ f(x₀, μ₀) ≠ 0`, then locally `f(x, μ) = 0` is the graph of a unique `C^k` branch
`x = xBranch μ` with `deriv xBranch μ₀ = -∂_μ f(x₀, μ₀) / ∂_x f(x₀, μ₀)`, and the sign of
`∂_x f(xBranch μ, μ)` persists along the branch. -/
theorem implicitFunction_nonhyperbolic_persistence
    {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {x₀ μ₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (x₀, μ₀) ∈ Ω) (hk : 1 ≤ k) (hf : ContDiffOn ℝ k f Ω)
    (hf0 : f (x₀, μ₀) = 0) (hfx : deriv (fun x ↦ f (x, μ₀)) x₀ ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      Ioo (x₀ - ε) (x₀ + ε) ×ˢ Ioo (μ₀ - η) (μ₀ + η) ⊆ Ω ∧
      ∃ xBranch : ℝ → ℝ,
        ContDiffOn ℝ k xBranch (Ioo (μ₀ - η) (μ₀ + η)) ∧
        xBranch μ₀ = x₀ ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), xBranch μ ∈ Ioo (x₀ - ε) (x₀ + ε)) ∧
        (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
          f (x, μ) = 0 ↔ x = xBranch μ) ∧
        deriv xBranch μ₀ =
          -deriv (fun μ ↦ f (x₀, μ)) μ₀ / deriv (fun x ↦ f (x, μ₀)) x₀ ∧
        ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
          deriv (fun x ↦ f (x, μ)) (xBranch μ) ≠ 0 ∧
          Real.sign (deriv (fun x ↦ f (x, μ)) (xBranch μ)) =
            Real.sign (deriv (fun x ↦ f (x, μ₀)) x₀) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ f (p.2, p.1)
  have hΩ_swap : IsOpen (Prod.swap ⁻¹' Ω) := hΩ.preimage continuous_swap
  have hF_on : ContDiffOn ℝ k F (Prod.swap ⁻¹' Ω) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (mapsTo_preimage Prod.swap Ω)
  have hF_at : ContDiffAt ℝ (k : WithTop ℕ∞) F (μ₀, x₀) := hF_on.contDiffAt (hΩ_swap.mem_nhds hmem)
  have hk_ne : (k : WithTop ℕ∞) ≠ 0 := fun h0 ↦
    not_le_of_gt zero_lt_one ((WithTop.coe_eq_zero.mp h0) ▸ hk)
  have hF_diff : DifferentiableAt ℝ F (μ₀, x₀) := hF_at.differentiableAt hk_ne
  let L₂ : ℝ →L[ℝ] ℝ := fderiv ℝ F (μ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL₂_one : L₂ 1 = deriv (fun x ↦ f (x, μ₀)) x₀ := (partial_snd_eq_fderiv hF_diff).symm
  have hif₂ : L₂.IsInvertible := isInvertible_real_clm (hL₂_one.symm ▸ hfx)
  let xBranch : ℝ → ℝ := hF_at.implicitFunction hk_ne hif₂
  have hxB0 : xBranch μ₀ = x₀ := hF_at.implicitFunction_apply_self hk_ne hif₂
  have hxB_cd : ContDiffAt ℝ (k : WithTop ℕ∞) xBranch μ₀ :=
    hF_at.contDiffAt_implicitFunction hk_ne hif₂
  have hxB_deriv : deriv xBranch μ₀ =
      -deriv (fun μ ↦ f (x₀, μ)) μ₀ / deriv (fun x ↦ f (x, μ₀)) x₀ := by
    rw [(hF_at.hasStrictFDerivAt_implicitFunction hk_ne hif₂).hasFDerivAt.hasDerivAt.deriv]
    simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [(partial_fst_eq_fderiv hF_diff).symm]
    have hmap : L₂.inverse (deriv (fun μ ↦ f (x₀, μ)) μ₀) =
        deriv (fun μ ↦ f (x₀, μ)) μ₀ * L₂.inverse 1 := by
      simpa [smul_eq_mul] using L₂.inverse.map_smul (deriv (fun μ ↦ f (x₀, μ)) μ₀) (1 : ℝ)
    rw [hmap, real_clm_inverse_apply_one (hL₂_one.symm ▸ hfx), hL₂_one]; ring
  have hev_iff : ∀ᶠ p in 𝓝 (μ₀, x₀), F p = 0 ↔ xBranch p.1 = p.2 := by
    simpa [F, hf0] using hF_at.eventually_apply_eq_iff_implicitFunction hk_ne hif₂
  have h2_mem : {p : ℝ × ℝ | f p = 0 ↔ p.1 = xBranch p.2} ∈ 𝓝 (x₀, μ₀) := by
    filter_upwards [(continuous_swap.continuousAt :
      Tendsto Prod.swap (𝓝 (x₀, μ₀)) (𝓝 (μ₀, x₀))).eventually hev_iff] with p hp
    simpa [F, eq_comm] using hp
  rcases prod_Ioo_mem_nhds (Filter.inter_mem (hΩ.mem_nhds hmem) h2_mem) with
    ⟨ε, hε, η₁, hη₁, hrect₁⟩
  have hfx_cont : ContinuousAt (fun μ ↦ deriv (fun x ↦ f (x, μ)) (xBranch μ)) μ₀ :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ deriv (fun y ↦ f (y, p.2)) p.1)
      (f := fun μ ↦ (xBranch μ, μ))
      (by rw [hxB0]; exact (continuousOn_partial_fst hΩ
        (hf.of_le (WithTop.coe_le_coe.mpr hk))).continuousAt (hΩ.mem_nhds hmem))
      (hxB_cd.continuousAt.prodMk continuousAt_id)
  have hsign_ev : ∀ᶠ μ in 𝓝 μ₀,
      deriv (fun x ↦ f (x, μ)) (xBranch μ) ≠ 0 ∧
      Real.sign (deriv (fun x ↦ f (x, μ)) (xBranch μ)) =
        Real.sign (deriv (fun x ↦ f (x, μ₀)) x₀) := by
    rcases lt_or_gt_of_ne hfx with hlt | hgt
    · filter_upwards [hfx_cont.eventually (Iio_mem_nhds (by simpa [hxB0] using hlt))] with μ hμ
      exact ⟨ne_of_lt hμ, by rw [Real.sign_of_neg hμ, Real.sign_of_neg hlt]⟩
    · filter_upwards [hfx_cont.eventually (Ioi_mem_nhds (by simpa [hxB0] using hgt))] with μ hμ
      exact ⟨ne_of_gt hμ, by rw [Real.sign_of_pos hμ, Real.sign_of_pos hgt]⟩
  have hmem_ev : ∀ᶠ μ in 𝓝 μ₀, xBranch μ ∈ Ioo (x₀ - ε) (x₀ + ε) :=
    hxB_cd.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hxB0]; exact ⟨by linarith,
      by linarith⟩))
  rcases Metric.mem_nhds_iff.mp (hmem_ev.and hsign_ev) with ⟨η₃, hη₃, hη₃_sub⟩
  set η := min η₁ η₃
  have hsub_Ω : Ioo (x₀ - ε) (x₀ + ε) ×ˢ Ioo (μ₀ - η) (μ₀ + η) ⊆ Ω := fun _ hp ↦
    (hrect₁ ⟨hp.1, Ioo_sub_le (min_le_left _ _) hp.2⟩).1
  have hmem_xB : ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), xBranch μ ∈ Ioo (x₀ - ε) (x₀ + ε) := fun _ hμ ↦
    (hη₃_sub (mem_ball_of_Ioo (min_le_right _ _) hμ)).1
  have hiff_box : ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
      f (x, μ) = 0 ↔ x = xBranch μ := fun _ hx _ hμ ↦
    (hrect₁ ⟨hx, Ioo_sub_le (min_le_left _ _) hμ⟩).2
  have hsign_box : ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
      deriv (fun x ↦ f (x, μ)) (xBranch μ) ≠ 0 ∧
      Real.sign (deriv (fun x ↦ f (x, μ)) (xBranch μ)) =
        Real.sign (deriv (fun x ↦ f (x, μ₀)) x₀) := fun _ hμ ↦
    (hη₃_sub (mem_ball_of_Ioo (min_le_right _ _) hμ)).2
  have hcd_box : ContDiffOn ℝ k xBranch (Ioo (μ₀ - η) (μ₀ + η)) := fun μ hμ ↦ by
    have hF_μ : ContDiffAt ℝ (k : WithTop ℕ∞) F (μ, xBranch μ) :=
      hF_on.contDiffAt (hΩ_swap.mem_nhds (hsub_Ω ⟨hmem_xB μ hμ, hμ⟩))
    let Lμ : ℝ →L[ℝ] ℝ := fderiv ℝ F (μ, xBranch μ) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
    have hLμ_one : Lμ 1 = deriv (fun x ↦ f (x, μ)) (xBranch μ) :=
      (partial_snd_eq_fderiv (hF_μ.differentiableAt hk_ne)).symm
    have hifμ : Lμ.IsInvertible := isInvertible_real_clm (hLμ_one.symm ▸ (hsign_box μ hμ).1)
    let gμ := hF_μ.implicitFunction hk_ne hifμ
    have hgμ_cd : ContDiffAt ℝ (k : WithTop ℕ∞) gμ μ := hF_μ.contDiffAt_implicitFunction hk_ne hifμ
    have hgμ_0 : gμ μ = xBranch μ := hF_μ.implicitFunction_apply_self hk_ne hifμ
    have hfμ0 : F (μ, xBranch μ) = 0 := (hiff_box (xBranch μ) (hmem_xB μ hμ) μ hμ).mpr rfl
    have hev_gμ : ∀ᶠ ν in 𝓝 μ, F (ν, gμ ν) = 0 := by
      simpa [hfμ0] using hF_μ.eventually_apply_implicitFunction hk_ne hifμ
    have hgμ_eq : xBranch =ᶠ[𝓝 μ] gμ := by
      filter_upwards [isOpen_Ioo.mem_nhds hμ,
        hgμ_cd.continuousAt.eventually (isOpen_Ioo.mem_nhds (hgμ_0 ▸ hmem_xB μ hμ)), hev_gμ]
        with ν hν hgν hFν
      exact ((hiff_box (gμ ν) hgν ν hν).mp hFν).symm
    exact (hgμ_cd.congr_of_eventuallyEq hgμ_eq).contDiffWithinAt
  exact ⟨ε, hε, η, lt_min hη₁ hη₃, hsub_Ω, xBranch, hcd_box, hxB0, hmem_xB, hiff_box, hxB_deriv,
    hsign_box⟩
/-- A hyperbolic equilibrium branch admits no local bifurcation point. -/
theorem not_isBifurcationPointAlong_of_hyperbolic
    {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {xBranch : ℝ → ℝ} {μ₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (xBranch μ₀, μ₀) ∈ Ω) (hk : 1 ≤ k) (hf : ContDiffOn ℝ k f Ω)
    (hbranch : ∀ᶠ μ in 𝓝 μ₀, f (xBranch μ, μ) = 0)
    (hcont : ContinuousAt xBranch μ₀)
    (hfx : deriv (fun x ↦ f (x, μ₀)) (xBranch μ₀) ≠ 0) :
    ¬ Bifurcation.IsBifurcationPointAlong (fun p ↦ f (p.2, p.1)) xBranch μ₀ := by
  rcases implicitFunction_nonhyperbolic_persistence hΩ hmem hk hf hbranch.self_of_nhds hfx with
    ⟨ε, hε, η, hη, _, xB, _, _, _, hiff, _, _⟩
  intro hbif
  rw [Bifurcation.isBifurcationPointAlong_iff_forall_prod_nhds] at hbif
  have h1 : ∀ᶠ μ in 𝓝 μ₀, μ ∈ Ioo (μ₀ - η) (μ₀ + η) :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have h2 : ∀ᶠ μ in 𝓝 μ₀, xBranch μ ∈ Ioo (xBranch μ₀ - ε) (xBranch μ₀ + ε) :=
    hcont.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hV : Ioo (xBranch μ₀ - ε) (xBranch μ₀ + ε) ∈ 𝓝 (xBranch μ₀) :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  rcases hbif.2 _ (h1.and (h2.and hbranch)) _ hV with ⟨μ, ⟨hμ, hxB, hfB⟩, x, hx, hfx0, hne⟩
  exact hne (((hiff x hx μ hμ).mp hfx0).trans ((hiff (xBranch μ) hxB μ hμ).mp hfB).symm)

/-! ## Section 3: Saddle-Node (Fold) Bifurcation -/
/-- General `C^k` (`2 ≤ k`) saddle-node (fold) bifurcation for a scalar family `f(x, μ)`:
when `f(x₀, μ₀) = 0`, `∂ₓ f(x₀, μ₀) = 0`, `∂_μ f(x₀, μ₀) ≠ 0`, and `∂ₓ² f(x₀, μ₀) ≠ 0`,
locally the zero set is a `C^k` fold graph `μ = μCurve x` with `μCurve' x₀ = 0` and
`μCurve'' x₀ = -∂ₓ² f / ∂_μ f`. On one side of `μ₀` there are no local equilibria, at `μ₀`
there is the unique equilibrium `{x₀}`, and on the other side a linearly stable and a linearly
unstable equilibrium emerge. -/
theorem saddleNode_bifurcation_branches
    {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {x₀ μ₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (x₀, μ₀) ∈ Ω) (hk : 2 ≤ k) (hf : ContDiffOn ℝ k f Ω)
    (hf0 : f (x₀, μ₀) = 0) (hfx : deriv (fun x ↦ f (x, μ₀)) x₀ = 0)
    (hfμ : deriv (fun μ ↦ f (x₀, μ)) μ₀ ≠ 0)
    (hfxx : deriv (deriv (fun x ↦ f (x, μ₀))) x₀ ≠ 0) :
    let s := Real.sign (-deriv (deriv (fun x ↦ f (x, μ₀))) x₀ / deriv (fun μ ↦ f (x₀, μ)) μ₀)
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      Ioo (x₀ - ε) (x₀ + ε) ×ˢ Ioo (μ₀ - η) (μ₀ + η) ⊆ Ω ∧
      ∃ μCurve : ℝ → ℝ,
        ContDiffOn ℝ k μCurve (Ioo (x₀ - ε) (x₀ + ε)) ∧
        μCurve x₀ = μ₀ ∧
        deriv μCurve x₀ = 0 ∧
        deriv (deriv μCurve) x₀ =
          -deriv (deriv (fun x ↦ f (x, μ₀))) x₀ / deriv (fun μ ↦ f (x₀, μ)) μ₀ ∧
        (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), μCurve x ∈ Ioo (μ₀ - η) (μ₀ + η)) ∧
        (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
          f (x, μ) = 0 ↔ μ = μCurve x) ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), s * (μ - μ₀) < 0 →
          ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), f (x, μ) ≠ 0) ∧
        {x ∈ Ioo (x₀ - ε) (x₀ + ε) | f (x, μ₀) = 0} = {x₀} ∧
        ∃ η₀ ∈ Ioo (0 : ℝ) η,
          ∀ μ ∈ Ioo (μ₀ - η₀) (μ₀ + η₀), 0 < s * (μ - μ₀) →
            ∃ x_s ∈ Ioo (x₀ - ε) (x₀ + ε), ∃ x_u ∈ Ioo (x₀ - ε) (x₀ + ε),
              {x ∈ Ioo (x₀ - ε) (x₀ + ε) | f (x, μ) = 0} = {x_s, x_u} ∧
              IsLinearlyStable f x_s μ ∧ IsLinearlyUnstable f x_u μ := by
  intro s
  let F : ℝ × ℝ → ℝ := fun p ↦ f (p.2, p.1)
  have hF_on : ContDiffOn ℝ k F (Prod.swap ⁻¹' Ω) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (mapsTo_preimage Prod.swap Ω)
  rcases Bifurcation.exists_saddleNode_branch (hΩ.preimage continuous_swap) hmem hk hF_on hf0 hfx
    hfμ hfxx with ⟨ε₁, hε₁, η, hη, hsub₁, μCurve, hμC_cd, hμC0, hμC_mem, hiff₁, hdμC0, hddμC0,
      hddμC_ne, hderiv_rel⟩
  have hμC_cd2 : ContDiffOn ℝ 2 μCurve (Ioo (x₀ - ε₁) (x₀ + ε₁)) :=
    hμC_cd.of_le (WithTop.coe_le_coe.mpr hk)
  have hf1 : ContDiffOn ℝ 1 f Ω := hf.of_le (le_trans one_le_two (WithTop.coe_le_coe.mpr hk))
  have hpfμ_cont : ContinuousAt (fun x ↦ deriv (fun ν ↦ f (x, ν)) (μCurve x)) x₀ :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ deriv (fun ν ↦ f (p.1, ν)) p.2)
      (f := fun x ↦ (x, μCurve x))
      (by rw [hμC0]; exact (continuousOn_partial_snd hΩ hf1).continuousAt (hΩ.mem_nhds hmem))
      (continuousAt_id.prodMk
        (hμC_cd2.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)))
  have hfμ_sq : 0 < deriv (fun ν ↦ f (x₀, ν)) μ₀ * deriv (fun ν ↦ f (x₀, ν)) (μCurve x₀) := by
    rw [hμC0]; exact mul_self_pos.mpr hfμ
  have hev_fμ : ∀ᶠ x in 𝓝 x₀,
      0 < deriv (fun ν ↦ f (x₀, ν)) μ₀ * deriv (fun ν ↦ f (x, ν)) (μCurve x) :=
    (continuousAt_const.mul hpfμ_cont).eventually (Ioi_mem_nhds hfμ_sq)
  rcases Metric.mem_nhds_iff.mp hev_fμ with ⟨δ, hδ, hδ_sub⟩
  rcases parabolic_curve_level_sets (lt_min hε₁ hδ) hη
    (hμC_cd2.mono (Ioo_sub_le (min_le_left ε₁ δ))) hμC0 hdμC0 hddμC_ne with
    ⟨ε, ⟨hε_pos, hε_le₂⟩, η₀, hη₀_mem, _, _, hderiv_neg, hderiv_pos, _, h_no_root, h_zero_root,
      h_two_roots⟩
  have hε_le₁ : ε ≤ ε₁ := le_trans hε_le₂ (min_le_left _ _)
  have hε_leδ : ε ≤ δ := le_trans hε_le₂ (min_le_right _ _)
  have hs_eq : s = Real.sign (deriv (deriv μCurve) x₀) := by rw [hddμC0]
  have hiff_box : ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
      f (x, μ) = 0 ↔ μ = μCurve x := fun x hx μ hμ ↦ hiff₁ μ hμ x (Ioo_sub_le hε_le₁ hx)
  refine ⟨ε, hε_pos, η, hη,
    fun ⟨x, μ⟩ ⟨hx, hμ⟩ ↦ show (μ, x) ∈ Prod.swap ⁻¹' Ω from hsub₁ ⟨hμ, Ioo_sub_le hε_le₁ hx⟩,
    μCurve, hμC_cd.mono (Ioo_sub_le hε_le₁), hμC0, hdμC0, hddμC0,
    fun x hx ↦ hμC_mem x (Ioo_sub_le hε_le₁ hx), hiff_box,
    fun μ hμ hside x hx hf0' ↦ h_no_root μ hμ (hs_eq ▸ hside) x hx
      ((hiff_box x hx μ hμ).mp hf0').symm, ?_, η₀, hη₀_mem, ?_⟩
  · have hμ0_mem : μ₀ ∈ Ioo (μ₀ - η) (μ₀ + η) := ⟨by linarith, by linarith⟩
    rw [← h_zero_root]; ext x; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, ((hiff_box x hx μ₀ hμ0_mem).mp h).symm⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, (hiff_box x hx μ₀ hμ0_mem).mpr h.symm⟩⟩
  · intro μ hμ hside
    have hμ_η : μ ∈ Ioo (μ₀ - η) (μ₀ + η) := Ioo_sub_le (le_of_lt hη₀_mem.2) hμ
    rcases h_two_roots μ hμ (hs_eq ▸ hside) with ⟨x₁, hx₁, x₂, hx₂, hset⟩
    have hx₁_Ioo : x₁ ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨hx₁.1, by linarith [hx₁.2]⟩
    have hx₂_Ioo : x₂ ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith [hx₂.1], hx₂.2⟩
    have hset_f : {x ∈ Ioo (x₀ - ε) (x₀ + ε) | f (x, μ) = 0} = {x₁, x₂} := by
      rw [← hset]; ext x; simp only [mem_ofPred_eq]
      exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, ((hiff_box x hx μ hμ_η).mp h).symm⟩,
        fun ⟨hx, h⟩ ↦ ⟨hx, (hiff_box x hx μ hμ_η).mpr h.symm⟩⟩
    have hγx₁ : μCurve x₁ = μ := (show x₁ ∈ {x ∈ Ioo (x₀ - ε) (x₀ + ε) | μCurve x = μ} by
      rw [hset]; simp).2
    have hγx₂ : μCurve x₂ = μ := (show x₂ ∈ {x ∈ Ioo (x₀ - ε) (x₀ + ε) | μCurve x = μ} by
      rw [hset]; simp).2
    have hrel₁ : deriv (fun y ↦ f (y, μ)) x₁ = -deriv (fun ν ↦ f (x₁, ν)) μ * deriv μCurve x₁ := by
      simpa [F, hγx₁] using hderiv_rel x₁ (Ioo_sub_le hε_le₁ hx₁_Ioo)
    have hrel₂ : deriv (fun y ↦ f (y, μ)) x₂ = -deriv (fun ν ↦ f (x₂, ν)) μ * deriv μCurve x₂ := by
      simpa [F, hγx₂] using hderiv_rel x₂ (Ioo_sub_le hε_le₁ hx₂_Ioo)
    have hpos₁ : 0 < deriv (fun ν ↦ f (x₀, ν)) μ₀ * deriv (fun ν ↦ f (x₁, ν)) μ :=
      hγx₁ ▸ hδ_sub (mem_ball_of_Ioo hε_leδ hx₁_Ioo)
    have hpos₂ : 0 < deriv (fun ν ↦ f (x₀, ν)) μ₀ * deriv (fun ν ↦ f (x₂, ν)) μ :=
      hγx₂ ▸ hδ_sub (mem_ball_of_Ioo hε_leδ hx₂_Ioo)
    have hfμ_prod : 0 < deriv (fun ν ↦ f (x₁, ν)) μ * deriv (fun ν ↦ f (x₂, ν)) μ :=
      pos_of_mul_pos_right (by nlinarith [mul_pos hpos₁ hpos₂]) (le_of_lt (sq_pos_of_ne_zero hfμ))
    have hdμC_prod : deriv μCurve x₁ * deriv μCurve x₂ < 0 := by
      have hsq := sign_sq_eq_one hddμC_ne
      nlinarith [mul_neg_of_neg_of_pos (hderiv_neg x₁ hx₁) (hderiv_pos x₂ hx₂)]
    have hfx_prod : deriv (fun y ↦ f (y, μ)) x₁ * deriv (fun y ↦ f (y, μ)) x₂ < 0 := by
      rw [hrel₁, hrel₂]; nlinarith [mul_neg_of_pos_of_neg hfμ_prod hdμC_prod]
    have hf_x₁ : f (x₁, μ) = 0 := (hiff_box x₁ hx₁_Ioo μ hμ_η).mpr hγx₁.symm
    have hf_x₂ : f (x₂, μ) = 0 := (hiff_box x₂ hx₂_Ioo μ hμ_η).mpr hγx₂.symm
    by_cases hlt1 : deriv (fun y ↦ f (y, μ)) x₁ < 0
    · exact ⟨x₁, hx₁_Ioo, x₂, hx₂_Ioo, hset_f, ⟨hf_x₁, hlt1⟩,
        ⟨hf_x₂, pos_of_mul_neg_right hfx_prod (le_of_lt hlt1)⟩⟩
    · have hgt1 : 0 < deriv (fun y ↦ f (y, μ)) x₁ :=
        (lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hfx_prod))).resolve_left hlt1
      exact ⟨x₂, hx₂_Ioo, x₁, hx₁_Ioo, by rw [hset_f, Set.pair_comm],
        ⟨hf_x₂, neg_of_mul_neg_right hfx_prod (le_of_lt hgt1)⟩, ⟨hf_x₁, hgt1⟩⟩

/-! ## Section 4: Transcritical Bifurcation (Exchange of Stability) -/
/-- General `C^{k+1}` (`1 ≤ k`) transcritical bifurcation for a scalar family `f(x, μ)` with
trivial branch `f(0, μ) = 0`: when `∂ₓ f(0, μ₀) = 0`, `∂_μ ∂ₓ f(0, μ₀) ≠ 0`, and
`∂ₓ² f(0, μ₀) ≠ 0`, a transverse `C^k` branch `x = xBranch μ` intersects the trivial branch
at `(0, μ₀)` with `deriv xBranch μ₀ = -2 ∂_μ ∂ₓ f / ∂ₓ² f`, and the two branches exchange
linearized stability across `μ₀`. -/
theorem transcritical_stabilityExchange_branches
    {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : ((0 : ℝ), μ₀) ∈ Ω) (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ (k + 1 : ℕ∞) f Ω)
    (hf0 : ∀ μ, ((0 : ℝ), μ) ∈ Ω → f (0, μ) = 0)
    (hfx : deriv (fun x ↦ f (x, μ₀)) 0 = 0)
    (hfxμ : deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) μ₀ ≠ 0)
    (hfxx : deriv (deriv (fun x ↦ f (x, μ₀))) 0 ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      Ioo (-ε) ε ×ˢ Ioo (μ₀ - η) (μ₀ + η) ⊆ Ω ∧
      ∃ xBranch : ℝ → ℝ,
        ContDiffOn ℝ k xBranch (Ioo (μ₀ - η) (μ₀ + η)) ∧
        xBranch μ₀ = 0 ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), xBranch μ ∈ Ioo (-ε) ε) ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), μ ≠ μ₀ → xBranch μ ≠ 0) ∧
        deriv xBranch μ₀ =
          -2 * deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) μ₀ /
            deriv (deriv (fun x ↦ f (x, μ₀))) 0 ∧
        (∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
          f (x, μ) = 0 ↔ x = 0 ∨ x = xBranch μ) ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), μ ≠ μ₀ →
          deriv (fun x ↦ f (x, μ)) 0 * deriv (fun x ↦ f (x, μ)) (xBranch μ) < 0) ∧
        ∀ μ₁ ∈ Ioo (μ₀ - η) μ₀, ∀ μ₂ ∈ Ioo μ₀ (μ₀ + η),
          deriv (fun x ↦ f (x, μ₁)) 0 * deriv (fun x ↦ f (x, μ₂)) 0 < 0 ∧
          deriv (fun x ↦ f (x, μ₁)) (xBranch μ₁) *
            deriv (fun x ↦ f (x, μ₂)) (xBranch μ₂) < 0 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ f (p.2, p.1)
  have hF_on : ContDiffOn ℝ (k + 1 : ℕ∞) F (Prod.swap ⁻¹' Ω) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (mapsTo_preimage Prod.swap Ω)
  rcases Bifurcation.exists_transcritical_branch (hΩ.preimage continuous_swap) hmem hk hF_on hf0
    hfx hfxμ hfxx with ⟨ε, hε, η₁, hη₁, hsub₁, xBranch, hxB_cd, hxB0, hxB_mem, hxB_ne, _, hiff₁,
      hxB_deriv, _, hd0, hdB, hopp⟩
  set α := deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) μ₀
  have hev0 := eventually_mul_pos_of_hasDerivAt_zero
    (φ := fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) hfx hd0 hfxμ
  have hevB := eventually_mul_pos_of_hasDerivAt_zero
    (φ := fun μ ↦ deriv (fun x ↦ f (x, μ)) (xBranch μ)) (by rw [hxB0]; exact hfx) hdB
    (neg_ne_zero.mpr hfxμ)
  rcases Metric.mem_nhds_iff.mp (hev0.and hevB) with ⟨η₂, hη₂, hη₂_sub⟩
  set η := min η₁ η₂
  have hIoo_sub₁ := Ioo_sub_le (c := μ₀) (min_le_left η₁ η₂)
  refine ⟨ε, hε, η, lt_min hη₁ hη₂,
    fun p hp ↦ show (p.2, p.1) ∈ Prod.swap ⁻¹' Ω from hsub₁ ⟨hIoo_sub₁ hp.2, hp.1⟩, xBranch,
    hxB_cd.mono hIoo_sub₁, hxB0, fun μ hμ ↦ hxB_mem μ (hIoo_sub₁ hμ),
    fun μ hμ hne ↦ hxB_ne μ (hIoo_sub₁ hμ) hne, hxB_deriv,
    fun x hx μ hμ ↦ hiff₁ μ (hIoo_sub₁ hμ) x hx, fun μ hμ hne ↦ hopp μ (hIoo_sub₁ hμ) hne, ?_⟩
  intro μ₁ hμ₁ μ₂ hμ₂
  have hb1 : μ₁ ∈ Metric.ball μ₀ η₂ :=
    mem_ball_of_Ioo (min_le_right η₁ η₂) ⟨hμ₁.1, by linarith [hμ₁.2, lt_min hη₁ hη₂]⟩
  have hb2 : μ₂ ∈ Metric.ball μ₀ η₂ :=
    mem_ball_of_Ioo (min_le_right η₁ η₂) ⟨by linarith [hμ₂.1, lt_min hη₁ hη₂], hμ₂.2⟩
  have h0_pos := mul_pos ((hη₂_sub hb1).1 (ne_of_lt hμ₁.2)) ((hη₂_sub hb2).1 (ne_of_gt hμ₂.1))
  have hB_pos := mul_pos ((hη₂_sub hb1).2 (ne_of_lt hμ₁.2)) ((hη₂_sub hb2).2 (ne_of_gt hμ₂.1))
  have hcoeff : α ^ 2 * ((μ₁ - μ₀) * (μ₂ - μ₀)) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hfxμ)
      (mul_neg_of_neg_of_pos (sub_neg.mpr hμ₁.2) (sub_pos.mpr hμ₂.1))
  exact ⟨neg_of_mul_pos_right (by nlinarith) (le_of_lt hcoeff),
    neg_of_mul_pos_right (by nlinarith) (le_of_lt hcoeff)⟩

/-! ## Section 5: Pitchfork Bifurcation (Supercritical and Subcritical) -/
/-- General pitchfork bifurcation without assuming oddness: given `f(0, μ) = 0`,
`∂ₓ f(0, μ₀) = 0`, `∂_μ ∂ₓ f(0, μ₀) ≠ 0`, `∂ₓ² f(0, μ₀) = 0`, and `∂ₓ³ f(0, μ₀) ≠ 0`,
a `C^k` secondary branch `μ = μCurve x` bifurcates quadratically from `(0, μ₀)` with
linearized stability opposite to that of the trivial branch. -/
private lemma general_pitchfork_branches
    {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : ((0 : ℝ), μ₀) ∈ Ω) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ (k + 1 : ℕ∞) f Ω)
    (hf0 : ∀ μ, ((0 : ℝ), μ) ∈ Ω → f (0, μ) = 0)
    (hfx : deriv (fun x ↦ f (x, μ₀)) 0 = 0)
    (hfxμ : deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) μ₀ ≠ 0)
    (hfxx : deriv (deriv (fun x ↦ f (x, μ₀))) 0 = 0)
    (hfxxx : iteratedDeriv 3 (fun x ↦ f (x, μ₀)) 0 ≠ 0) :
    let s := Real.sign (-iteratedDeriv 3 (fun x ↦ f (x, μ₀)) 0 /
      (3 * deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) μ₀))
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      Ioo (-ε) ε ×ˢ Ioo (μ₀ - η) (μ₀ + η) ⊆ Ω ∧
      ∃ μCurve : ℝ → ℝ,
        ContDiffOn ℝ k μCurve (Ioo (-ε) ε) ∧
        μCurve 0 = μ₀ ∧
        deriv μCurve 0 = 0 ∧
        deriv (deriv μCurve) 0 =
          -iteratedDeriv 3 (fun x ↦ f (x, μ₀)) 0 /
            (3 * deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) μ₀) ∧
        StrictAntiOn (fun x ↦ s * μCurve x) (Ioc (-ε) 0) ∧
        StrictMonoOn (fun x ↦ s * μCurve x) (Ico 0 ε) ∧
        (∀ x ∈ Ioo (-ε) ε, μCurve x ∈ Ioo (μ₀ - η) (μ₀ + η)) ∧
        (∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
          Bifurcation.dividedSlope (fun p : ℝ × ℝ ↦ f (p.2, p.1)) (μ, x) = 0 ↔
            μ = μCurve x) ∧
        (∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
          f (x, μ) = 0 ↔ x = 0 ∨ μ = μCurve x) ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), s * (μ - μ₀) ≤ 0 →
          {x ∈ Ioo (-ε) ε | f (x, μ) = 0} = {0}) ∧
        (∀ x ∈ Ioo (-ε) ε, x ≠ 0 →
          deriv (fun y ↦ f (y, μCurve x)) 0 * deriv (fun y ↦ f (y, μCurve x)) x < 0) ∧
        ∃ η₀ ∈ Ioo (0 : ℝ) η,
          ∀ μ ∈ Ioo (μ₀ - η₀) (μ₀ + η₀), 0 < s * (μ - μ₀) →
            ∃ u₁ ∈ Ioo (-ε) 0, ∃ u₂ ∈ Ioo 0 ε,
              {x ∈ Ioo (-ε) ε | f (x, μ) = 0} = {0, u₁, u₂} := by
  intro s
  let F : ℝ × ℝ → ℝ := fun p ↦ f (p.2, p.1)
  have hΩ_swap : IsOpen (Prod.swap ⁻¹' Ω) := hΩ.preimage continuous_swap
  have hF_on : ContDiffOn ℝ (k + 1 : ℕ∞) F (Prod.swap ⁻¹' Ω) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (mapsTo_preimage Prod.swap Ω)
  have hk1 : 1 ≤ k := le_trans one_le_two hk
  rcases Bifurcation.exists_secondary_branch_of_dividedSlope hΩ_swap hmem hk1 hF_on hf0 hfx hfxμ
    with ⟨ε₁, hε₁, η₁, hη₁, hsub₁, μCurve, hμC_cd, hμC0, hμC_mem, _, hG_iff, hF_iff, _⟩
  have h3_le : (3 : WithTop ℕ∞) ≤ (k + 1 : ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_trans (by norm_num) (add_le_add_left hk 1))
  have hμC_cd2 : ContDiffOn ℝ 2 μCurve (Ioo (-ε₁) ε₁) := hμC_cd.of_le (WithTop.coe_le_coe.mpr hk)
  have hev_G0 : ∀ᶠ u in 𝓝 (0 : ℝ), Bifurcation.dividedSlope F (μCurve u, u) = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Ioo (-ε₁) ε₁)]
      with u hu
    exact (hG_iff (μCurve u) (hμC_mem u hu) u hu).mpr rfl
  rcases Bifurcation.deriv_deriv_secondary_branch_of_pitchfork hΩ_swap hmem (hF_on.of_le h3_le)
    hf0 hfxμ hfxx hfxxx (hμC_cd2.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩))
    hμC0 hev_G0 with ⟨hdμC0, hddμC0, hddμC_ne⟩
  let U : Set (ℝ × ℝ) := Ioo (μ₀ - η₁) (μ₀ + η₁) ×ˢ Ioo (-ε₁) ε₁
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU_star : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (p.1, t * p.2) ∈ U := fun p hp t ht ↦
    ⟨hp.1, by nlinarith [hp.2.1, hp.2.2, ht.1, ht.2], by nlinarith [hp.2.1, hp.2.2, ht.1, ht.2]⟩
  let G : ℝ × ℝ → ℝ := Bifurcation.dividedSlope F
  have hG_cd1 : ContDiffOn ℝ 1 G U :=
    (Bifurcation.contDiffOn_dividedSlope hU_open hU_star (hF_on.mono hsub₁)).of_le
      (WithTop.coe_le_coe.mpr hk1)
  have hF_cd1 : ContDiffOn ℝ 1 F U :=
    (hF_on.mono hsub₁).of_le (le_trans (by norm_num : (1 : WithTop ℕ∞) ≤ 3) h3_le)
  have hμC_cd1 : ContDiffOn ℝ 1 μCurve (Ioo (-ε₁) ε₁) := hμC_cd2.of_le one_le_two
  set α := deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) μ₀
  have hG_fst0 : deriv (fun ν ↦ G (ν, 0)) μ₀ = α := Bifurcation.deriv_dividedSlope_fst_zero F μ₀
  have hμC_cont0 : ContinuousAt μCurve 0 :=
    hμC_cd1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hG_cont_fst : ContinuousAt (fun u ↦ deriv (fun ν ↦ G (ν, u)) (μCurve u)) 0 :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ deriv (fun ν ↦ G (ν, p.2)) p.1)
      (f := fun u ↦ (μCurve u, u))
      ((continuousOn_partial_fst hU_open hG_cd1).continuousAt
        (hU_open.mem_nhds (by rw [hμC0]; exact ⟨⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩⟩))) (hμC_cont0.prodMk continuousAt_id)
  have hφ_deriv : HasDerivAt (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) α μ₀ := by
    have hdiff : DifferentiableAt ℝ G (μ₀, 0) :=
      (hG_cd1.contDiffAt (hU_open.mem_nhds ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩)).differentiableAt one_ne_zero
    have hγ : HasDerivAt (fun μ : ℝ ↦ (μ, (0 : ℝ))) (1, 0) μ₀ :=
      (hasDerivAt_id' μ₀).prodMk (hasDerivAt_const μ₀ (0 : ℝ))
    have h1 := hdiff.hasFDerivAt.comp_hasDerivAt μ₀ hγ
    rw [← partial_fst_eq_fderiv hdiff, hG_fst0] at h1
    exact h1.congr_of_eventuallyEq
      (Eventually.of_forall fun μ ↦ (Bifurcation.dividedSlope_zero_right F μ).symm)
  rcases Metric.mem_nhds_iff.mp (eventually_mul_pos_of_hasDerivAt_zero
    (φ := fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) hfx hφ_deriv hfxμ) with ⟨η₂, hη₂, hη₂_sub⟩
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  have hα_pos : 0 < α * deriv (fun ν ↦ G (ν, 0)) (μCurve 0) := by
    rw [hμC0, hG_fst0]; exact mul_self_pos.mpr hfxμ
  have hev_Gfst : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < α * deriv (fun ν ↦ G (ν, u)) (μCurve u) :=
    (continuousAt_const.mul hG_cont_fst).eventually (Ioi_mem_nhds hα_pos)
  have hμC_in_η : ∀ᶠ u in 𝓝 (0 : ℝ), μCurve u ∈ Ioo (μ₀ - η) (μ₀ + η) :=
    hμC_cont0.eventually (isOpen_Ioo.mem_nhds (by rw [hμC0]; exact ⟨by linarith, by linarith⟩))
  rcases Metric.mem_nhds_iff.mp (hev_Gfst.and hμC_in_η) with ⟨δ, hδ, hδ_sub⟩
  have hμC_cd2' : ContDiffOn ℝ 2 μCurve (Ioo ((0 : ℝ) - min ε₁ δ) ((0 : ℝ) + min ε₁ δ)) := by
    simpa [zero_sub, zero_add] using hμC_cd2.mono
      (Ioo_subset_Ioo (by linarith [min_le_left ε₁ δ]) (by linarith [min_le_left ε₁ δ]))
  rcases parabolic_curve_level_sets (lt_min hε₁ hδ) hη hμC_cd2' hμC0 hdμC0 hddμC_ne with
    ⟨ε, ⟨hε_pos, hε_le₂⟩, η₀, hη₀_mem, hanti, hmono, hderiv_neg, hderiv_pos,
      hgt_mu0, _, _, h_two_roots⟩
  simp only [zero_sub, zero_add] at hanti hmono hderiv_neg hderiv_pos hgt_mu0 h_two_roots
  have hε_le₁ : ε ≤ ε₁ := le_trans hε_le₂ (min_le_left _ _)
  have hε_leδ : ε ≤ δ := le_trans hε_le₂ (min_le_right _ _)
  have hs_eq : s = Real.sign (deriv (deriv μCurve) 0) := by rw [hddμC0]
  have hx_sub₁ : Ioo (-ε) ε ⊆ Ioo (-ε₁) ε₁ := Ioo_subset_Ioo (by linarith) (by linarith)
  have hμ_sub₁ : Ioo (μ₀ - η) (μ₀ + η) ⊆ Ioo (μ₀ - η₁) (μ₀ + η₁) := Ioo_sub_le (min_le_left _ _)
  have hx_ball : ∀ x ∈ Ioo (-ε) ε, x ∈ Metric.ball (0 : ℝ) δ := fun x hx ↦
    mem_ball_of_Ioo hε_leδ (by simpa [zero_sub, zero_add] using hx)
  have hμC_mem' : ∀ x ∈ Ioo (-ε) ε, μCurve x ∈ Ioo (μ₀ - η) (μ₀ + η) :=
    fun x hx ↦ (hδ_sub (hx_ball x hx)).2
  have hG_iff' : ∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), G (μ, x) = 0 ↔ μ = μCurve x :=
    fun x hx μ hμ ↦ hG_iff μ (hμ_sub₁ hμ) x (hx_sub₁ hx)
  have hF_iff' : ∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
      f (x, μ) = 0 ↔ x = 0 ∨ μ = μCurve x := fun x hx μ hμ ↦ hF_iff μ (hμ_sub₁ hμ) x (hx_sub₁ hx)
  have hstab : ∀ x ∈ Ioo (-ε) ε, x ≠ 0 →
      deriv (fun y ↦ f (y, μCurve x)) 0 * deriv (fun y ↦ f (y, μCurve x)) x < 0 := by
    intro x hx hxne
    have hμx_η := hμC_mem' x hx
    have hG_diff_x : DifferentiableAt ℝ G (μCurve x, x) :=
      (hG_cd1.contDiffAt (hU_open.mem_nhds ⟨hμ_sub₁ hμx_η,
        hx_sub₁ hx⟩)).differentiableAt one_ne_zero
    have hμC_diff_x : DifferentiableAt ℝ μCurve x :=
      (hμC_cd1.contDiffAt (isOpen_Ioo.mem_nhds (hx_sub₁ hx))).differentiableAt one_ne_zero
    have hG_comp0 : deriv (fun v ↦ G (μCurve v, v)) x = 0 := by
      have hev : (fun v ↦ G (μCurve v, v)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with v hv
        exact (hG_iff' v hv (μCurve v) (hμC_mem' v hv)).mpr rfl
      rw [hev.deriv_eq, deriv_const]
    have hG_snd_eq : deriv (fun y ↦ G (μCurve x, y)) x =
        -deriv (fun ν ↦ G (ν, x)) (μCurve x) * deriv μCurve x := by
      have hpair : HasDerivAt (fun v ↦ (μCurve v, v)) (deriv μCurve x, (1 : ℝ)) x :=
        hμC_diff_x.hasDerivAt.prodMk (hasDerivAt_id' x)
      have hchain := (HasFDerivAt.comp_hasDerivAt (l := G) (f := fun v ↦ (μCurve v, v))
        x hG_diff_x.hasFDerivAt hpair).deriv
      have hdecomp : (deriv μCurve x, (1 : ℝ)) =
          deriv μCurve x • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have h1 : deriv (fun v ↦ G (μCurve v, v)) x =
          deriv (fun ν ↦ G (ν, x)) (μCurve x) * deriv μCurve x +
            deriv (fun y ↦ G (μCurve x, y)) x := by
        change deriv (G ∘ fun v ↦ (μCurve v, v)) x = _
        rw [hchain, hdecomp, map_add, map_smul, smul_eq_mul,
          ← partial_fst_eq_fderiv hG_diff_x, ← partial_snd_eq_fderiv hG_diff_x]; ring
      linarith
    have hfx_eq : deriv (fun y ↦ f (y, μCurve x)) x =
        -deriv (fun ν ↦ G (ν, x)) (μCurve x) * (x * deriv μCurve x) := by
      have hev_f : (fun y ↦ f (y, μCurve x)) =ᶠ[𝓝 x] fun y ↦ y * G (μCurve x, y) := by
        filter_upwards [isOpen_Ioo.mem_nhds (hx_sub₁ hx)] with y hy
        exact Bifurcation.eq_mul_dividedSlope hU_open hF_cd1
          (fun t ht ↦ hU_star (μCurve x, y) ⟨hμ_sub₁ hμx_η, hy⟩ t ht)
          (hf0 (μCurve x) (show (μCurve x, (0 : ℝ)) ∈ Prod.swap ⁻¹' Ω from
            hsub₁ ⟨hμ_sub₁ hμx_η, ⟨by linarith, by linarith⟩⟩))
      rw [hev_f.deriv_eq]
      have hGy : DifferentiableAt ℝ (fun y ↦ G (μCurve x, y)) x :=
        hG_diff_x.comp x ((differentiableAt_const (μCurve x)).prodMk differentiableAt_id)
      rw [((hasDerivAt_id' x).fun_mul hGy.hasDerivAt).deriv,
        (hG_iff' x hx (μCurve x) hμx_η).mpr rfl, hG_snd_eq]; ring
    have hF2 : 0 < s * (x * deriv μCurve x) := by
      rw [hs_eq]; rcases lt_or_gt_of_ne hxne with hlt | hgt
      · linarith [mul_pos_of_neg_of_neg hlt (hderiv_neg x ⟨hx.1, hlt⟩)]
      · linarith [mul_pos hgt (hderiv_pos x ⟨hgt, hx.2⟩)]
    have hA_neg : (α * s) * deriv (fun y ↦ f (y, μCurve x)) x < 0 := by
      rw [hfx_eq]; nlinarith [mul_pos (hδ_sub (hx_ball x hx)).1 hF2]
    have hμ_gt : 0 < s * (μCurve x - μ₀) := hs_eq ▸ hgt_mu0 x hx hxne
    have hμ_ne : μCurve x ≠ μ₀ :=
      fun heq ↦ by rw [heq, sub_self, mul_zero] at hμ_gt; exact lt_irrefl 0 hμ_gt
    have hφ_pos := hη₂_sub (mem_ball_of_Ioo (min_le_right _ _) hμx_η) hμ_ne
    have hB_pos : 0 < (α * s) * deriv (fun y ↦ f (y, μCurve x)) 0 :=
      pos_of_mul_pos_right (by nlinarith [mul_pos hφ_pos hμ_gt])
        (le_of_lt (sq_pos_of_ne_zero (sub_ne_zero.mpr hμ_ne)))
    exact neg_of_mul_neg_right (by nlinarith [mul_neg_of_pos_of_neg hB_pos hA_neg])
      (le_of_lt (sq_pos_of_ne_zero (mul_ne_zero hfxμ (hs_eq ▸ sign_ne_zero hddμC_ne))))
  refine ⟨ε, hε_pos, η, hη,
    fun ⟨x, μ⟩ ⟨hx, hμ⟩ ↦ show (μ, x) ∈ Prod.swap ⁻¹' Ω from hsub₁ ⟨hμ_sub₁ hμ, hx_sub₁ hx⟩,
    μCurve, hμC_cd.mono hx_sub₁, hμC0, hdμC0, hddμC0, by rwa [hs_eq], by rwa [hs_eq], hμC_mem',
    hG_iff', hF_iff', ?_, hstab, η₀, hη₀_mem, ?_⟩
  · intro μ hμ hside; ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hx, hfx0⟩ ↦ ?_, ?_⟩
    · rcases (hF_iff' x hx μ hμ).mp hfx0 with rfl | hμeq
      · rfl
      · exact by_contra fun hxne ↦ by
          have hpos : 0 < s * (μCurve x - μ₀) := hs_eq ▸ hgt_mu0 x hx hxne
          rw [← hμeq] at hpos; linarith
    · rintro rfl
      exact ⟨⟨by linarith, by linarith⟩,
        (hF_iff' 0 ⟨by linarith, by linarith⟩ μ hμ).mpr (Or.inl rfl)⟩
  · intro μ hμ hside
    have hμ_η : μ ∈ Ioo (μ₀ - η) (μ₀ + η) := Ioo_sub_le (le_of_lt hη₀_mem.2) hμ
    rcases h_two_roots μ hμ (hs_eq ▸ hside) with ⟨u₁, hu₁, u₂, hu₂, hset⟩
    refine ⟨u₁, hu₁, u₂, hu₂, ?_⟩
    ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hx, hfx0⟩ ↦ ?_, ?_⟩
    · rcases (hF_iff' x hx μ hμ_η).mp hfx0 with rfl | hμeq
      · exact Or.inl rfl
      · right; have hm : x ∈ {x ∈ Ioo (-ε) ε | μCurve x = μ} := ⟨hx, hμeq.symm⟩
        rw [hset] at hm; simpa using hm
    · rintro (rfl | hx1 | hx2)
      · exact ⟨⟨by linarith, by linarith⟩,
          (hF_iff' 0 ⟨by linarith, by linarith⟩ μ hμ_η).mpr (Or.inl rfl)⟩
      · have hm : u₁ ∈ {x ∈ Ioo (-ε) ε | μCurve x = μ} := by rw [hset]; simp
        rw [hx1]; exact ⟨hm.1, (hF_iff' u₁ hm.1 μ hμ_η).mpr (Or.inr hm.2.symm)⟩
      · have hm : u₂ ∈ {x ∈ Ioo (-ε) ε | μCurve x = μ} := by rw [hset]; simp
        rw [hx2]; exact ⟨hm.1, (hF_iff' u₂ hm.1 μ hμ_η).mpr (Or.inr hm.2.symm)⟩
/-- General `C^{k+1}` (`2 ≤ k`) `ℤ₂`-symmetric pitchfork bifurcation (covering both supercritical
and subcritical cases via `s = sign(-∂ₓ³ f / (3 ∂_μ ∂ₓ f))`): oddness `f(-x, μ) = -f(x, μ)`
forces `f(0, μ) = 0` and `∂ₓ² f(0, μ₀) = 0`, yields an even `C^k` secondary curve
`μCurve(-x) = μCurve x` with `μCurve'' 0 = -∂ₓ³ f / (3 ∂_μ ∂ₓ f)`, a unique equilibrium `{0}`
for `s(μ - μ₀) ≤ 0`, a symmetric triple `{0, -u, u}` for `0 < s(μ - μ₀)` with identical
derivatives at `±u`, and linearized stability exchange between `0` and `±u`. -/
theorem pitchfork_symmetryBreaking_branches
    {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {μ₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : ((0 : ℝ), μ₀) ∈ Ω) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ (k + 1 : ℕ∞) f Ω)
    (hodd : ∀ x μ, (x, μ) ∈ Ω → (-x, μ) ∈ Ω ∧ f (-x, μ) = -f (x, μ))
    (hfx : deriv (fun x ↦ f (x, μ₀)) 0 = 0)
    (hfxμ : deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) μ₀ ≠ 0)
    (hfxxx : iteratedDeriv 3 (fun x ↦ f (x, μ₀)) 0 ≠ 0) :
    let s := Real.sign (-iteratedDeriv 3 (fun x ↦ f (x, μ₀)) 0 /
      (3 * deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) μ₀))
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      Ioo (-ε) ε ×ˢ Ioo (μ₀ - η) (μ₀ + η) ⊆ Ω ∧
      ∃ μCurve : ℝ → ℝ,
        ContDiffOn ℝ k μCurve (Ioo (-ε) ε) ∧
        (∀ x ∈ Ioo (-ε) ε, μCurve (-x) = μCurve x) ∧
        μCurve 0 = μ₀ ∧
        deriv μCurve 0 = 0 ∧
        deriv (deriv μCurve) 0 =
          -iteratedDeriv 3 (fun x ↦ f (x, μ₀)) 0 /
            (3 * deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) μ₀) ∧
        (∀ x ∈ Ioo (-ε) ε, μCurve x ∈ Ioo (μ₀ - η) (μ₀ + η)) ∧
        (∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
          f (x, μ) = 0 ↔ x = 0 ∨ μ = μCurve x) ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), s * (μ - μ₀) ≤ 0 →
          {x ∈ Ioo (-ε) ε | f (x, μ) = 0} = {0}) ∧
        ∃ η₀ ∈ Ioo (0 : ℝ) η,
          ∀ μ ∈ Ioo (μ₀ - η₀) (μ₀ + η₀), 0 < s * (μ - μ₀) →
            ∃ u ∈ Ioo (0 : ℝ) ε,
              {x ∈ Ioo (-ε) ε | f (x, μ) = 0} = {0, -u, u} ∧
              deriv (fun x ↦ f (x, μ)) (-u) = deriv (fun x ↦ f (x, μ)) u ∧
              deriv (fun x ↦ f (x, μ)) 0 * deriv (fun x ↦ f (x, μ)) u < 0 := by
  intro s
  have hf0 : ∀ μ, ((0 : ℝ), μ) ∈ Ω → f (0, μ) = 0 := fun μ hμ ↦ by
    have h := (hodd 0 μ hμ).2; rw [neg_zero] at h; linarith
  have hfxx : deriv (deriv (fun x ↦ f (x, μ₀))) 0 = 0 :=
    Bifurcation.deriv_deriv_snd_zero_of_odd (f := fun p : ℝ × ℝ ↦ f (p.2, p.1))
      (hΩ.preimage continuous_swap) hmem (fun y hy ↦ (hodd y μ₀ hy).2)
  rcases general_pitchfork_branches hΩ hmem hk hf hf0 hfx hfxμ hfxx hfxxx with
    ⟨ε, hε, η, hη, hsub_Ω, μCurve, hμC_cd, hμC0, hdμC0, hddμC0, _, _, hμC_mem, hG_iff, hF_iff,
      huniq, hstab, η₀, hη₀_mem, hthree⟩
  have heven : ∀ x ∈ Ioo (-ε) ε, μCurve (-x) = μCurve x :=
    Bifurcation.secondary_branch_even_of_odd (f := fun p : ℝ × ℝ ↦ f (p.2, p.1))
      (hΩ.preimage continuous_swap) (fun p hp ↦ hsub_Ω ⟨hp.2, hp.1⟩)
      (fun μ x hm ↦ (hodd x μ hm).2) hμC_mem (fun μ hμ x hx ↦ hG_iff x hx μ hμ)
  refine ⟨ε, hε, η, hη, hsub_Ω, μCurve, hμC_cd, heven, hμC0, hdμC0, hddμC0, hμC_mem, hF_iff,
    huniq, η₀, hη₀_mem, ?_⟩
  intro μ hμ hside
  have hμ_η : μ ∈ Ioo (μ₀ - η) (μ₀ + η) := Ioo_sub_le (le_of_lt hη₀_mem.2) hμ
  rcases hthree μ hμ hside with ⟨u₁, hu₁, u₂, hu₂, hset⟩
  have hodd_μ : ∀ u ∈ Ioo (-ε) ε, f (-u, μ) = -f (u, μ) :=
    fun u hu ↦ (hodd u μ (hsub_Ω ⟨hu, hμ_η⟩)).2
  have hu₁_eq : u₁ = -u₂ := Bifurcation.pitchfork_roots_neg_eq_of_odd hodd_μ hset
  subst hu₁_eq
  have hu₂_Ioo : u₂ ∈ Ioo (-ε) ε := ⟨by linarith [hu₂.1], hu₂.2⟩
  have hμC_u2 : μCurve u₂ = μ := by
    have hm : u₂ ∈ {x ∈ Ioo (-ε) ε | f (x, μ) = 0} := by rw [hset]; simp
    exact ((hF_iff u₂ hu₂_Ioo μ hμ_η).mp hm.2).resolve_left (ne_of_gt hu₂.1) |>.symm
  have hderiv_eq : deriv (fun x ↦ f (x, μ)) (-u₂) = deriv (fun x ↦ f (x, μ)) u₂ := by
    have hev_neg : (fun y ↦ f (-y, μ)) =ᶠ[𝓝 u₂] fun y ↦ -f (y, μ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu₂_Ioo] with y hy; exact hodd_μ y hy
    have hf1 : ContDiffOn ℝ 1 f Ω :=
      hf.of_le (WithTop.coe_le_coe.mpr (le_trans (by norm_num) (add_le_add_left hk 1)))
    have hdiff_neg : DifferentiableAt ℝ (fun y ↦ f (y, μ)) (-u₂) :=
      ((hf1.contDiffAt (hΩ.mem_nhds (hsub_Ω ⟨⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩,
        hμ_η⟩))).differentiableAt one_ne_zero).comp (-u₂)
        (differentiableAt_id.prodMk (differentiableAt_const μ))
    have h1 : deriv (fun y ↦ f (-y, μ)) u₂ = -deriv (fun y ↦ f (y, μ)) (-u₂) := by
      simpa [Function.comp_def] using (hdiff_neg.hasDerivAt.comp u₂ (hasDerivAt_neg u₂)).deriv
    have h2 : deriv (fun y ↦ -f (y, μ)) u₂ = -deriv (fun y ↦ f (y, μ)) u₂ := deriv.neg
    linarith [hev_neg.deriv_eq]
  exact ⟨u₂, hu₂, hset, hderiv_eq, by simpa [hμC_u2] using hstab u₂ hu₂_Ioo (ne_of_gt hu₂.1)⟩

/-! ## Section 6: Period-Doubling (Flip) Bifurcation -/
private lemma iteratedDeriv_three_eq (φ : ℝ → ℝ) :
    iteratedDeriv 3 φ = deriv (deriv (deriv φ)) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
private lemma deriv_shift_sub_const (φ : ℝ → ℝ) (c d : ℝ) :
    (∀ u, deriv (fun v ↦ φ (v + c) - d) u = deriv φ (u + c)) ∧
    (∀ u, deriv (deriv (fun v ↦ φ (v + c) - d)) u = deriv (deriv φ) (u + c)) ∧
    iteratedDeriv 3 (fun v ↦ φ (v + c) - d) 0 = iteratedDeriv 3 φ c := by
  have h1 : deriv (fun v ↦ φ (v + c) - d) = fun u ↦ deriv φ (u + c) := by
    ext u; rw [deriv_sub_const, deriv_comp_add_const]
  have h2 : deriv (deriv (fun v ↦ φ (v + c) - d)) = fun u ↦ deriv (deriv φ) (u + c) := by
    rw [h1]; ext u; exact deriv_comp_add_const (deriv φ) c u
  refine ⟨fun u ↦ congrFun h1 u, fun u ↦ congrFun h2 u, ?_⟩
  rw [iteratedDeriv_three_eq, iteratedDeriv_three_eq, h2, deriv_comp_add_const, zero_add]
/-- Exact 3-jet identities for `φ ∘ φ` when `φ` is `C³` near `0` with `φ 0 = 0`, `φ' 0 = -1`. -/
private lemma iterate_two_three_jet {φ : ℝ → ℝ} (hφ3 : ContDiffAt ℝ 3 φ 0)
    (hφ0 : φ 0 = 0) (hφ1 : deriv φ 0 = -1) :
    deriv (fun u ↦ φ (φ u)) 0 = 1 ∧
    deriv (deriv (fun u ↦ φ (φ u))) 0 = 0 ∧
    iteratedDeriv 3 (fun u ↦ φ (φ u)) 0 =
      -3 * (deriv (deriv φ) 0) ^ 2 - 2 * iteratedDeriv 3 φ 0 := by
  rcases hφ3.contDiffOn (m := 3) le_rfl (by simp) with ⟨U, hU, hφ_on⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hδ_sub⟩
  have hφ_cd3 : ContDiffOn ℝ 3 φ (Ioo (-δ) δ) :=
    hφ_on.mono fun x hx ↦ hδ_sub (mem_ball_of_Ioo le_rfl (by simpa [zero_sub, zero_add] using hx))
  have hdφ_cd2 : ContDiffOn ℝ 2 (deriv φ) (Ioo (-δ) δ) :=
    hφ_cd3.deriv_of_isOpen isOpen_Ioo (m := 2) (by norm_num)
  have hddφ_cd1 : ContDiffOn ℝ 1 (deriv (deriv φ)) (Ioo (-δ) δ) :=
    hdφ_cd2.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hφ_in : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ Ioo (-δ) δ ∧ φ u ∈ Ioo (-δ) δ :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds h0_mem)
      (hφ3.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rwa [hφ0])))
  have hd_at : ∀ v ∈ Ioo (-δ) δ, DifferentiableAt ℝ φ v := fun v hv ↦
    (hφ_cd3.contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt (by norm_num)
  have hdd_at : ∀ v ∈ Ioo (-δ) δ, DifferentiableAt ℝ (deriv φ) v := fun v hv ↦
    (hdφ_cd2.contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt (by norm_num)
  have hddd_at : ∀ v ∈ Ioo (-δ) δ, DifferentiableAt ℝ (deriv (deriv φ)) v := fun v hv ↦
    (hddφ_cd1.contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt one_ne_zero
  have hev1 : (deriv fun u ↦ φ (φ u)) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ deriv φ (φ u) * deriv φ u := by
    filter_upwards [hφ_in] with u ⟨hu, hφu⟩
    simpa [Function.comp_def] using
      ((hd_at (φ u) hφu).hasDerivAt.comp u (hd_at u hu).hasDerivAt).deriv
  have hev2 : deriv (deriv fun u ↦ φ (φ u)) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ deriv (deriv φ) (φ u) * (deriv φ u) ^ 2 + deriv φ (φ u) * deriv (deriv φ) u := by
    filter_upwards [hφ_in, hev1.eventuallyEq_nhds] with u ⟨hu, hφu⟩ heq
    rw [heq.deriv_eq]
    have hA : HasDerivAt (fun v ↦ deriv φ (φ v)) (deriv (deriv φ) (φ u) * deriv φ u) u := by
      simpa [Function.comp_def] using (hdd_at (φ u) hφu).hasDerivAt.comp u (hd_at u hu).hasDerivAt
    rw [(hA.fun_mul (hdd_at u hu).hasDerivAt).deriv]; ring
  refine ⟨by have h := hev1.self_of_nhds; dsimp only at h; rw [h, hφ0, hφ1]; ring,
    by have h := hev2.self_of_nhds; dsimp only at h; rw [h, hφ0, hφ1]; ring, ?_⟩
  rw [iteratedDeriv_three_eq, iteratedDeriv_three_eq, hev2.deriv_eq]
  have hA : HasDerivAt (fun u ↦ deriv (deriv φ) (φ u))
      (deriv (deriv (deriv φ)) (φ 0) * deriv φ 0) 0 := by
    simpa [Function.comp_def] using
      (hddd_at (φ 0) (by rwa [hφ0])).hasDerivAt.comp 0 (hd_at 0 h0_mem).hasDerivAt
  have hB : HasDerivAt (fun u ↦ (deriv φ u) ^ 2) (2 * deriv φ 0 ^ 1 * deriv (deriv φ) 0) 0 := by
    simpa using (hdd_at 0 h0_mem).hasDerivAt.fun_pow 2
  have hC : HasDerivAt (fun u ↦ deriv φ (φ u)) (deriv (deriv φ) (φ 0) * deriv φ 0) 0 := by
    simpa [Function.comp_def] using
      (hdd_at (φ 0) (by rwa [hφ0])).hasDerivAt.comp 0 (hd_at 0 h0_mem).hasDerivAt
  rw [((hA.fun_mul hB).fun_add (hC.fun_mul (hddd_at 0 h0_mem).hasDerivAt)).deriv, hφ0, hφ1]; ring
/-- General `C^{k+1}` (`2 ≤ k`) one-dimensional period-doubling (flip) bifurcation for a
smooth discrete family `g(x, μ)`: at a fixed point `g(x₀, μ₀) = x₀` with multiplier
`∂ₓ g(x₀, μ₀) = -1`, nonzero transversality `α = ∂_μ ∂ₓ g + ½ ∂ₓ² g · ∂_μ g ≠ 0`, and
nonzero Schwarzian-type coefficient `schwarzianNondegCoeff g x₀ μ₀ ≠ 0`, a unique `C^{k+1}`
fixed-point branch `xStar μ` persists across `μ₀`, and on the side `0 < s(μ - μ₀)`
(`s = sign(-schwarzianNondegCoeff / α)`) a period-2 orbit `{p₁, p₂}` bifurcates from
`xStar μ` with stability opposite to that of `xStar μ`. -/
theorem periodDoubling_flip_branches
    {g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {x₀ μ₀ : ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (x₀, μ₀) ∈ Ω) (hk : 2 ≤ k)
    (hg : ContDiffOn ℝ (k + 1 : ℕ∞) g Ω)
    (hg0 : g (x₀, μ₀) = x₀)
    (hgx : deriv (fun x ↦ g (x, μ₀)) x₀ = -1)
    (htrans : deriv (fun μ ↦ deriv (fun x ↦ g (x, μ)) x₀) μ₀ +
        (1 / 2 : ℝ) * deriv (deriv (fun x ↦ g (x, μ₀))) x₀ *
          deriv (fun μ ↦ g (x₀, μ)) μ₀ ≠ 0)
    (hschwarz : schwarzianNondegCoeff g x₀ μ₀ ≠ 0) :
    let α := deriv (fun μ ↦ deriv (fun x ↦ g (x, μ)) x₀) μ₀ +
      (1 / 2 : ℝ) * deriv (deriv (fun x ↦ g (x, μ₀))) x₀ *
        deriv (fun μ ↦ g (x₀, μ)) μ₀
    let s := Real.sign (-schwarzianNondegCoeff g x₀ μ₀ / α)
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      Ioo (x₀ - ε) (x₀ + ε) ×ˢ Ioo (μ₀ - η) (μ₀ + η) ⊆ Ω ∧
      ∃ xStar : ℝ → ℝ,
        ContDiffOn ℝ (k + 1 : ℕ∞) xStar (Ioo (μ₀ - η) (μ₀ + η)) ∧
        xStar μ₀ = x₀ ∧
        deriv xStar μ₀ = deriv (fun μ ↦ g (x₀, μ)) μ₀ / 2 ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), xStar μ ∈ Ioo (x₀ - ε) (x₀ + ε)) ∧
        (∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
          g (x, μ) = x ↔ x = xStar μ) ∧
        (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), s * (μ - μ₀) ≤ 0 →
          {x ∈ Ioo (x₀ - ε) (x₀ + ε) | g (g (x, μ), μ) = x} = {xStar μ}) ∧
        ∃ η₀ ∈ Ioo (0 : ℝ) η,
          ∀ μ ∈ Ioo (μ₀ - η₀) (μ₀ + η₀), 0 < s * (μ - μ₀) →
            ∃ p₁ ∈ Ioo (x₀ - ε) (xStar μ), ∃ p₂ ∈ Ioo (xStar μ) (x₀ + ε),
              {x ∈ Ioo (x₀ - ε) (x₀ + ε) | g (g (x, μ), μ) = x} = {xStar μ, p₁, p₂} ∧
              g (p₁, μ) = p₂ ∧ g (p₂, μ) = p₁ ∧
              ((deriv (fun x ↦ g (x, μ)) (xStar μ)) ^ 2 - 1) *
                (deriv (fun x ↦ g (g (x, μ), μ)) p₁ - 1) < 0 := by
  intro α s
  have h3_le : (3 : WithTop ℕ∞) ≤ (k + 1 : ℕ∞) :=
    WithTop.coe_le_coe.mpr (show (3 : ℕ∞) ≤
      k + 1 from le_trans (by norm_num) (add_le_add_left hk 1))
  have hk1 : (1 : ℕ∞) ≤ k + 1 := le_trans (by norm_num) (add_le_add_left hk 1)
  have hg3 : ContDiffOn ℝ 3 g Ω := hg.of_le h3_le
  have hg1 : ContDiffOn ℝ 1 g Ω := hg3.of_le (by norm_num)
  have hdg_at : ∀ x μ, (x, μ) ∈ Ω → DifferentiableAt ℝ (fun y ↦ g (y, μ)) x := fun x μ hm ↦
    ((hg1.contDiffAt (hΩ.mem_nhds hm)).differentiableAt one_ne_zero).comp x
      (differentiableAt_id.prodMk (differentiableAt_const μ))
  let h : ℝ × ℝ → ℝ := fun p ↦ g p - p.1
  have hhx : deriv (fun x ↦ h (x, μ₀)) x₀ = -2 := by
    rw [show (fun x ↦ h (x, μ₀)) = fun x ↦ g (x, μ₀) - x from rfl,
      ((hdg_at x₀ μ₀ hmem).hasDerivAt.fun_sub (hasDerivAt_id' x₀)).deriv, hgx]; ring
  rcases implicitFunction_nonhyperbolic_persistence hΩ hmem hk1 (hg.sub contDiff_fst.contDiffOn)
    (sub_eq_zero.mpr hg0) (by rw [hhx]; norm_num) with
    ⟨ε₁, hε₁, η₁, hη₁, hsub₁, xStar, hxS_cd, hxS0, hxS_mem, hxS_iff, hxS_deriv, _⟩
  have hxS_d0 : deriv xStar μ₀ = deriv (fun μ ↦ g (x₀, μ)) μ₀ / 2 := by
    rw [hxS_deriv, hhx, show deriv (fun μ ↦ h (x₀, μ)) μ₀ = deriv (fun μ ↦ g (x₀, μ)) μ₀ from
      deriv_sub_const _]; ring
  let gTilde : ℝ × ℝ → ℝ := fun p ↦ g (p.1 + xStar p.2, p.2) - xStar p.2
  let F : ℝ × ℝ → ℝ := fun p ↦ gTilde (gTilde p, p.2) - p.1
  have hF_d0_of : ∀ μ, (xStar μ, μ) ∈ Ω → g (xStar μ, μ) = xStar μ →
      deriv (fun u ↦ F (u, μ)) 0 = (deriv (fun x ↦ g (x, μ)) (xStar μ)) ^ 2 - 1 := by
    intro μ hgm hfix
    have hdg' : HasDerivAt (fun x ↦ g (x, μ)) (deriv (fun x ↦ g (x, μ)) (xStar μ))
        ((fun u ↦ u + xStar μ) 0) := by simpa using (hdg_at (xStar μ) μ hgm).hasDerivAt
    have hd_gT : HasDerivAt (fun u ↦ gTilde (u, μ)) (deriv (fun x ↦ g (x, μ)) (xStar μ)) 0 := by
      simpa [gTilde, Function.comp_def] using
        (hdg'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const (xStar μ))).sub_const (xStar μ)
    have hd_gT' : HasDerivAt (fun u ↦ gTilde (u, μ)) (deriv (fun x ↦ g (x, μ)) (xStar μ))
        (gTilde (0, μ)) := by simpa [gTilde, hfix] using hd_gT
    simpa [F, Function.comp_def, sq] using
      ((hd_gT'.comp (0 : ℝ) hd_gT).fun_sub (hasDerivAt_id' (0 : ℝ))).deriv
  have hxS_cont : ContinuousAt xStar μ₀ :=
    (hxS_cd.of_le (le_trans (by norm_num : (1 : WithTop ℕ∞) ≤ 3) h3_le)).continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hshift_cont : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 + xStar p.2, p.2)) (0, μ₀) :=
    (continuousAt_fst.add (hxS_cont.comp continuousAt_snd)).prodMk continuousAt_snd
  have hg_cont0 : ContinuousAt g (x₀, μ₀) := hg1.continuousOn.continuousAt (hΩ.mem_nhds hmem)
  have hcomp_cont : ContinuousAt (fun p : ℝ × ℝ ↦ (g (p.1 + xStar p.2, p.2), p.2)) (0, μ₀) :=
    (ContinuousAt.comp (g := g) (f := fun p : ℝ × ℝ ↦ (p.1 + xStar p.2, p.2))
      (by simpa [hxS0] using hg_cont0) hshift_cont).prodMk continuousAt_snd
  have hU_nhds : {p : ℝ × ℝ | p.2 ∈ Ioo (μ₀ - η₁) (μ₀ + η₁) ∧
      (p.1 + xStar p.2, p.2) ∈ Ω ∧ (g (p.1 + xStar p.2, p.2), p.2) ∈ Ω} ∈ 𝓝 ((0 : ℝ), μ₀) :=
    Filter.inter_mem (continuousAt_snd.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩))
      (Filter.inter_mem (hshift_cont.eventually (hΩ.mem_nhds (by simpa [hxS0] using hmem)))
        (hcomp_cont.eventually (hΩ.mem_nhds (by simpa [hxS0, hg0] using hmem))))
  rcases prod_Ioo_mem_nhds hU_nhds with ⟨δ_u, hδ_u, δ_μ, hδ_μ, hU_sub⟩
  simp only [zero_sub, zero_add] at hU_sub
  let U_F : Set (ℝ × ℝ) := Ioo (-δ_u) δ_u ×ˢ Ioo (μ₀ - δ_μ) (μ₀ + δ_μ)
  have hxS_snd : ContDiffOn ℝ (k + 1 : ℕ∞) (fun p : ℝ × ℝ ↦ xStar p.2) U_F :=
    hxS_cd.comp contDiff_snd.contDiffOn fun p hp ↦ (hU_sub hp).1
  have hgT_cd : ContDiffOn ℝ (k + 1 : ℕ∞) gTilde U_F :=
    (hg.comp ((contDiff_fst.contDiffOn.add hxS_snd).prodMk contDiff_snd.contDiffOn)
      fun p hp ↦ (hU_sub hp).2.1).sub hxS_snd
  have hF_cd : ContDiffOn ℝ (k + 1 : ℕ∞) F U_F :=
    (((hg.comp ((hgT_cd.add hxS_snd).prodMk contDiff_snd.contDiffOn) fun p hp ↦ by
      simpa [gTilde, sub_add_cancel] using (hU_sub hp).2.2).sub hxS_snd).sub
        contDiff_fst.contDiffOn).congr fun _ _ ↦ rfl
  have hF0 : ∀ μ, ((0 : ℝ), μ) ∈ U_F → F (0, μ) = 0 := fun μ hμ ↦ by
    have hμ₁ := (hU_sub hμ).1
    have hfix : g (xStar μ, μ) = xStar μ :=
      sub_eq_zero.mp ((hxS_iff (xStar μ) (hxS_mem μ hμ₁) μ hμ₁).mpr rfl)
    simp [F, gTilde, hfix]
  let φ : ℝ → ℝ := fun u ↦ g (u + x₀, μ₀) - x₀
  have hφ_cd3 : ContDiffAt ℝ 3 φ 0 :=
    ((hg3.contDiffAt (hΩ.mem_nhds (by simpa using hmem))).comp 0
      (((contDiff_id.add contDiff_const).prodMk contDiff_const).contDiffAt)).sub contDiffAt_const
  have hshift := deriv_shift_sub_const (fun x ↦ g (x, μ₀)) x₀ x₀
  have hφ0 : φ 0 = 0 := by simp [φ, hg0]
  have hjet := iterate_two_three_jet hφ_cd3 hφ0 (by rw [hshift.1 0, zero_add, hgx])
  have hφφ3 : ContDiffAt ℝ 3 (fun u ↦ φ (φ u)) 0 :=
    (by rwa [hφ0] : ContDiffAt ℝ 3 φ (φ 0)).comp 0 hφ_cd3
  have hF_slice : (fun u ↦ F (u, μ₀)) = fun u ↦ φ (φ u) - u := by ext u; simp [F, gTilde, φ, hxS0]
  have hev_Fs1 : deriv (fun u ↦ φ (φ u) - u) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ deriv (fun v ↦ φ (φ v)) u - 1 := by
    filter_upwards [hφφ3.eventually (by norm_num)] with u hu
    exact ((hu.differentiableAt (by norm_num)).hasDerivAt.fun_sub (hasDerivAt_id' u)).deriv
  have hF_u0 : deriv (fun u ↦ F (u, μ₀)) 0 = 0 := by
    rw [hF_slice]; have h := hev_Fs1.self_of_nhds; dsimp only at h; rw [h, hjet.1]; ring
  have hF_uu0 : deriv (deriv (fun u ↦ F (u, μ₀))) 0 = 0 := by
    rw [hF_slice, hev_Fs1.deriv_eq, deriv_sub_const, hjet.2.1]
  have hF_uuu0 : iteratedDeriv 3 (fun u ↦ F (u, μ₀)) 0 = -6 * schwarzianNondegCoeff g x₀ μ₀ := by
    rw [hF_slice, iteratedDeriv_three_eq]
    have hev2 : deriv (deriv (fun u ↦ φ (φ u) - u)) =ᶠ[𝓝 (0 : ℝ)]
        deriv (deriv (fun u ↦ φ (φ u))) := by
      filter_upwards [hev_Fs1.eventuallyEq_nhds] with u hu; rw [hu.deriv_eq, deriv_sub_const]
    rw [hev2.deriv_eq, ← iteratedDeriv_three_eq, hjet.2.2, hshift.2.1 0, zero_add, hshift.2.2,
      schwarzianNondegCoeff_apply]; ring
  have hF_uμ_val : deriv (fun μ ↦ deriv (fun u ↦ F (u, μ)) 0) μ₀ = -2 * α := by
    have hev_Fu : (fun μ ↦ deriv (fun u ↦ F (u, μ)) 0) =ᶠ[𝓝 μ₀]
        fun μ ↦ (deriv (fun x ↦ g (x, μ)) (xStar μ)) ^ 2 - 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (⟨by linarith, by linarith⟩ : μ₀ ∈ Ioo (μ₀ - δ_μ) (μ₀ + δ_μ))] with μ hμ
      have h0μ : ((0 : ℝ), μ) ∈ U_F := ⟨⟨by linarith, by linarith⟩, hμ⟩
      have hμ₁ := (hU_sub h0μ).1
      exact hF_d0_of μ (by simpa using (hU_sub h0μ).2.1)
        (sub_eq_zero.mp ((hxS_iff (xStar μ) (hxS_mem μ hμ₁) μ hμ₁).mpr rfl))
    rw [hev_Fu.deriv_eq]
    have hG1_cd1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ g (y, p.2)) p.1) Ω :=
      (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
        (hg3.fderiv_of_isOpen hΩ (m := 2) (by norm_num))).of_le one_le_two).congr fun _ hp ↦
        partial_fst_eq_fderiv ((hg1.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero)
    have hG1_diff := (hG1_cd1.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt one_ne_zero
    have hxS_diff : DifferentiableAt ℝ xStar μ₀ :=
      ((hxS_cd.of_le (le_trans (by norm_num : (1 : WithTop ℕ∞) ≤ 3) h3_le)).contDiffAt
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).differentiableAt one_ne_zero
    have hG1_comp : HasDerivAt (fun μ ↦ deriv (fun x ↦ g (x, μ)) (xStar μ)) α μ₀ := by
      have hpair : HasDerivAt (fun μ ↦ (xStar μ, μ)) (deriv xStar μ₀, (1 : ℝ)) μ₀ :=
        hxS_diff.hasDerivAt.prodMk (hasDerivAt_id' μ₀)
      have hc := HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ ↦ deriv (fun y ↦ g (y, p.2)) p.1)
        (f := fun μ ↦ (xStar μ, μ)) μ₀ (by simpa [hxS0] using hG1_diff.hasFDerivAt) hpair
      have hval : fderiv ℝ (fun p : ℝ × ℝ ↦ deriv (fun y ↦ g (y, p.2)) p.1) (x₀, μ₀)
          (deriv xStar μ₀, (1 : ℝ)) = α := by
        have hdec : (deriv xStar μ₀, (1 : ℝ)) =
            deriv xStar μ₀ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hdec, map_add, map_smul, smul_eq_mul,
          ← partial_fst_eq_fderiv hG1_diff, ← partial_snd_eq_fderiv hG1_diff, hxS_d0]; ring
      simpa [hxS0, hval, Function.comp_def] using hc
    rw [((hG1_comp.fun_pow 2).sub_const 1).deriv, hxS0, hgx]; ring
  rcases general_pitchfork_branches (isOpen_Ioo.prod isOpen_Ioo)
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ hk hF_cd hF0 hF_u0
    (by rw [hF_uμ_val]; exact mul_ne_zero (by norm_num) htrans) hF_uu0
    (by rw [hF_uuu0]; exact mul_ne_zero (by norm_num) hschwarz) with
    ⟨ε_F, hε_F, η_F, hη_F, _, μCurve, _, hμC0, _, _, hanti, hmono, _, _, hF_iff, huniq_F,
      hstab_F, η₀_F, hη₀_F, hthree_F⟩
  have hs_F : Real.sign (-iteratedDeriv 3 (fun u ↦ F (u, μ₀)) 0 /
      (3 * deriv (fun μ ↦ deriv (fun u ↦ F (u, μ)) 0) μ₀)) = s := by
    rw [show -iteratedDeriv 3 (fun u ↦ F (u, μ₀)) 0 /
      (3 * deriv (fun μ ↦ deriv (fun u ↦ F (u, μ)) 0) μ₀) = -schwarzianNondegCoeff g x₀ μ₀ / α
      by rw [hF_uuu0, hF_uμ_val]; field_simp [htrans]; ring]
  rw [hs_F] at hanti hmono huniq_F hthree_F
  set ε := min ε₁ (ε_F / 2)
  have hε_pos : 0 < ε := lt_min hε₁ (by linarith)
  rcases prod_Ioo_mem_nhds (hg_cont0.eventually (isOpen_Ioo.mem_nhds
    (show g (x₀, μ₀) ∈ Ioo (x₀ - ε) (x₀ + ε) by rw [hg0]; exact ⟨by linarith, by linarith⟩))) with
    ⟨δ_g0, hδ_g0, η_g, hη_g, hg_box⟩
  set δ_g := min δ_g0 (ε / 2)
  have hδ_g_pos : 0 < δ_g := lt_min hδ_g0 (by linarith)
  rcases Metric.mem_nhds_iff.mp (hxS_cont.eventually (isOpen_Ioo.mem_nhds
    (show xStar μ₀ ∈ Ioo (x₀ - δ_g / 2) (x₀ + δ_g / 2) by
      rw [hxS0]; exact ⟨by linarith, by linarith⟩))) with ⟨η_c, hη_c, hη_c_sub⟩
  set η := min η₁ (min η_F (min η_g η_c))
  have hη_pos : 0 < η := lt_min hη₁ (lt_min hη_F (lt_min hη_g hη_c))
  have hη_le₁ : η ≤ η₁ := min_le_left _ _
  have hη_leF : η ≤ η_F := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le2 : η ≤ min η_g η_c := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsub_Ω : Ioo (x₀ - ε) (x₀ + ε) ×ˢ Ioo (μ₀ - η) (μ₀ + η) ⊆ Ω := fun _ hp ↦
    hsub₁ ⟨Ioo_sub_le (min_le_left _ _) hp.1, Ioo_sub_le hη_le₁ hp.2⟩
  have hxS_small : ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), xStar μ ∈ Ioo (x₀ - δ_g / 2) (x₀ + δ_g / 2) :=
    fun _ hμ ↦ hη_c_sub (mem_ball_of_Ioo (le_trans hη_le2 (min_le_right _ _)) hμ)
  have hshift_in : ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
      x - xStar μ ∈ Ioo (-ε_F) ε_F := fun x hx μ hμ ↦
    ⟨by linarith [hx.1, (hxS_small μ hμ).2, min_le_right ε₁ (ε_F / 2), min_le_right δ_g0 (ε / 2)],
     by linarith [hx.2, (hxS_small μ hμ).1, min_le_right ε₁ (ε_F / 2), min_le_right δ_g0 (ε / 2)]⟩
  have hF_eq_g2 : ∀ x μ, F (x - xStar μ, μ) = g (g (x, μ), μ) - x :=
    fun _ _ ↦ by simp [F, gTilde, sub_add_cancel]
  have hlp : 0 < s * (μCurve (-(δ_g / 2)) - μ₀) := by
    have hlt := hanti ⟨by linarith [min_le_right ε₁ (ε_F / 2), min_le_right δ_g0 (ε / 2)],
      by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : -(δ_g / 2) < 0)
    dsimp only at hlt; rw [hμC0] at hlt; linarith
  have hrp : 0 < s * (μCurve (δ_g / 2) - μ₀) := by
    have hlt := hmono ⟨le_rfl, by linarith⟩
      ⟨by linarith, by linarith [min_le_right ε₁ (ε_F / 2), min_le_right δ_g0 (ε / 2)]⟩
      (by linarith : 0 < δ_g / 2)
    dsimp only at hlt; rw [hμC0] at hlt; linarith
  set η₀ := min (min η₀_F (η / 2))
    (min (s * (μCurve (-(δ_g / 2)) - μ₀)) (s * (μCurve (δ_g / 2) - μ₀)))
  have hη₀_lt : η₀ < η :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hxS_fix : ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η),
      g (x, μ) = x ↔ x = xStar μ := fun x hx μ hμ ↦ by
    rw [← sub_eq_zero]; exact hxS_iff x (Ioo_sub_le (min_le_left _ _) hx) μ (Ioo_sub_le hη_le₁ hμ)
  have hxS_in : ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), xStar μ ∈ Ioo (x₀ - ε) (x₀ + ε) := fun μ hμ ↦
    ⟨by linarith [(hxS_small μ hμ).1, min_le_right δ_g0 (ε / 2)],
     by linarith [(hxS_small μ hμ).2, min_le_right δ_g0 (ε / 2)]⟩
  refine ⟨ε, hε_pos, η, hη_pos, hsub_Ω, xStar, hxS_cd.mono (Ioo_sub_le hη_le₁), hxS0, hxS_d0,
    hxS_in, hxS_fix, ?_, η₀, ⟨lt_min (lt_min hη₀_F.1 (by linarith)) (lt_min hlp hrp), hη₀_lt⟩, ?_⟩
  · intro μ hμ hside
    have hset0 := huniq_F μ (Ioo_sub_le hη_leF hμ) hside
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hx, hg2⟩ ↦ ?_, by
      rintro rfl; have hf := (hxS_fix (xStar μ) (hxS_in μ hμ) μ hμ).mpr rfl
      exact ⟨hxS_in μ hμ, by rw [hf, hf]⟩⟩
    have hu : x - xStar μ ∈ {u ∈ Ioo (-ε_F) ε_F | F (u, μ) = 0} :=
      ⟨hshift_in x hx μ hμ, by rw [hF_eq_g2, hg2, sub_self]⟩
    rw [hset0, mem_singleton_iff] at hu; linarith
  · intro μ hμ hside
    have hμ_η : μ ∈ Ioo (μ₀ - η) (μ₀ + η) := Ioo_sub_le (le_of_lt hη₀_lt) hμ
    have hμ_F : μ ∈ Ioo (μ₀ - η_F) (μ₀ + η_F) := Ioo_sub_le hη_leF hμ_η
    rcases hthree_F μ (Ioo_sub_le (le_trans (min_le_left _ _) (min_le_left _ _)) hμ) hside with
      ⟨u₁, hu₁, u₂, hu₂, hsetF⟩
    have hu₁_Ioo : u₁ ∈ Ioo (-ε_F) ε_F := ⟨hu₁.1, by linarith [hu₁.2]⟩
    have hu₂_Ioo : u₂ ∈ Ioo (-ε_F) ε_F := ⟨by linarith [hu₂.1], hu₂.2⟩
    have hμC_u1 : μCurve u₁ = μ := ((hF_iff u₁ hu₁_Ioo μ hμ_F).mp
      (show u₁ ∈ {u ∈ Ioo (-ε_F) ε_F | F (u, μ) = 0} by rw [hsetF]; simp).2).resolve_left
      (ne_of_lt hu₁.2) |>.symm
    have hμC_u2 : μCurve u₂ = μ := ((hF_iff u₂ hu₂_Ioo μ hμ_F).mp
      (show u₂ ∈ {u ∈ Ioo (-ε_F) ε_F | F (u, μ) = 0} by rw [hsetF]; simp).2).resolve_left
      (ne_of_gt hu₂.1) |>.symm
    have hs_lt : s * (μ - μ₀) < η₀ := by
      rcases lt_or_gt_of_ne (div_ne_zero (neg_ne_zero.mpr hschwarz) htrans) with hlt | hgt
      · rw [show s = -1 from Real.sign_of_neg hlt]; linarith [hμ.1]
      · rw [show s = 1 from Real.sign_of_pos hgt]; linarith [hμ.2]
    have hu₁_gt : -(δ_g / 2) < u₁ := by
      by_contra hle; push Not at hle
      have hge := hanti.antitoneOn ⟨hu₁.1, le_of_lt hu₁.2⟩
        ⟨by linarith [min_le_right ε₁ (ε_F / 2), min_le_right δ_g0 (ε / 2)], by linarith⟩ hle
      have h1 : η₀ ≤ s * (μCurve (-(δ_g / 2)) - μ₀) := le_trans (min_le_right _ _) (min_le_left _ _)
      rw [hμC_u1] at hge; linarith
    have hu₂_lt : u₂ < δ_g / 2 := by
      by_contra hle; push Not at hle
      have hge := hmono.monotoneOn
        ⟨by linarith, by linarith [min_le_right ε₁ (ε_F / 2), min_le_right δ_g0 (ε / 2)]⟩
        ⟨le_of_lt hu₂.1, hu₂.2⟩ hle
      have h1 : η₀ ≤ s * (μCurve (δ_g / 2) - μ₀) := le_trans (min_le_right _ _) (min_le_right _ _)
      rw [hμC_u2] at hge; linarith
    set p₁ := u₁ + xStar μ; set p₂ := u₂ + xStar μ
    have hxs := hxS_small μ hμ_η; have hδ_leε : δ_g ≤ ε / 2 := min_le_right _ _
    have hp₁_δ : p₁ ∈ Ioo (x₀ - δ_g) (x₀ + δ_g) := ⟨by linarith [hxs.1], by linarith [hxs.2, hu₁.2]⟩
    have hp₁_mem : p₁ ∈ Ioo (x₀ - ε) (xStar μ) := ⟨by linarith [hp₁_δ.1], by linarith [hu₁.2]⟩
    have hp₂_mem : p₂ ∈ Ioo (xStar μ) (x₀ + ε) := ⟨by linarith [hu₂.1], by linarith [hxs.2]⟩
    have hp₁_Ioo : p₁ ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨hp₁_mem.1, by linarith [hp₁_mem.2, hxs.2]⟩
    have hp₂_Ioo : p₂ ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith [hp₂_mem.1, hxs.1], hp₂_mem.2⟩
    have hxS_Ioo := hxS_in μ hμ_η
    have hset_g2 : {x ∈ Ioo (x₀ - ε) (x₀ + ε) | g (g (x, μ), μ) = x} = {xStar μ, p₁, p₂} := by
      ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨hx, hg2⟩ ↦ ?_, ?_⟩
      · have hu : x - xStar μ ∈ {u ∈ Ioo (-ε_F) ε_F | F (u, μ) = 0} :=
          ⟨hshift_in x hx μ hμ_η, by rw [hF_eq_g2, hg2, sub_self]⟩
        rw [hsetF] at hu; simp only [mem_insert_iff, mem_singleton_iff] at hu
        rcases hu with h0 | h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))
      · rintro (rfl | rfl | rfl)
        · have hf := (hxS_fix (xStar μ) hxS_Ioo μ hμ_η).mpr rfl; exact ⟨hxS_Ioo, by rw [hf, hf]⟩
        · have h0' : F (p₁ - xStar μ, μ) = 0 := by
            simpa [p₁] using (show u₁ ∈ {u ∈ Ioo (-ε_F) ε_F | F (u, μ) = 0} by rw [hsetF]; simp).2
          rw [hF_eq_g2, sub_eq_zero] at h0'; exact ⟨hp₁_Ioo, h0'⟩
        · have h0' : F (p₂ - xStar μ, μ) = 0 := by
            simpa [p₂] using (show u₂ ∈ {u ∈ Ioo (-ε_F) ε_F | F (u, μ) = 0} by rw [hsetF]; simp).2
          rw [hF_eq_g2, sub_eq_zero] at h0'; exact ⟨hp₂_Ioo, h0'⟩
    have hgp₁_Ioo : g (p₁, μ) ∈ Ioo (x₀ - ε) (x₀ + ε) :=
      hg_box ⟨Ioo_sub_le (min_le_left _ _) hp₁_δ,
        Ioo_sub_le (le_trans hη_le2 (min_le_left _ _)) hμ_η⟩
    have hg2_p1 : g (g (p₁, μ), μ) = p₁ :=
      (show p₁ ∈ {x ∈ Ioo (x₀ - ε) (x₀ + ε) | g (g (x, μ), μ) = x} by rw [hset_g2]; simp).2
    have hgp₁_eq : g (p₁, μ) = p₂ := by
      have hin : g (p₁, μ) ∈ ({xStar μ, p₁, p₂} : Set ℝ) := by
        rw [← hset_g2]; exact ⟨hgp₁_Ioo, by rw [hg2_p1]⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hin
      rcases hin with hS | h1 | h2
      · have hf := (hxS_fix (xStar μ) hxS_Ioo μ hμ_η).mpr rfl
        have : p₁ = xStar μ := by rw [← hg2_p1, hS, hf]
        linarith [hp₁_mem.2]
      · linarith [(hxS_fix p₁ hp₁_Ioo μ hμ_η).mp h1, hp₁_mem.2]
      · exact h2
    have hstab_val : ((deriv (fun x ↦ g (x, μ)) (xStar μ)) ^ 2 - 1) *
        (deriv (fun x ↦ g (g (x, μ), μ)) p₁ - 1) < 0 := by
      have hst := hstab_F u₁ hu₁_Ioo (ne_of_lt hu₁.2); rw [hμC_u1] at hst
      have hF_d0 := hF_d0_of μ (hsub_Ω ⟨hxS_Ioo, hμ_η⟩)
        ((hxS_fix (xStar μ) hxS_Ioo μ hμ_η).mpr rfl)
      have hF_du1 : deriv (fun v ↦ F (v, μ)) u₁ = deriv (fun x ↦ g (g (x, μ), μ)) p₁ - 1 := by
        rw [show (fun v ↦ F (v, μ)) = fun v ↦ g (g (v + xStar μ, μ), μ) - (v + xStar μ) from by
          ext v; simp [F, gTilde, sub_add_cancel]; ring]
        have hd_gg : DifferentiableAt ℝ (fun x ↦ g (g (x, μ), μ)) p₁ :=
          DifferentiableAt.comp (g := fun x ↦ g (x, μ)) (f := fun x ↦ g (x, μ)) p₁
            (hdg_at (g (p₁, μ)) μ (hsub_Ω ⟨hgp₁_Ioo, hμ_η⟩))
            (hdg_at p₁ μ (hsub_Ω ⟨hp₁_Ioo, hμ_η⟩))
        have ha : HasDerivAt (fun v ↦ v + xStar μ) 1 u₁ := (hasDerivAt_id' u₁).add_const (xStar μ)
        have h1 : HasDerivAt (fun v ↦ g (g (v + xStar μ, μ), μ))
            (deriv (fun x ↦ g (g (x, μ), μ)) p₁) u₁ := by
          simpa [p₁, Function.comp_def] using hd_gg.hasDerivAt.comp u₁ ha
        exact (h1.fun_sub ha).deriv
      rwa [hF_d0, hF_du1] at hst
    exact ⟨p₁, hp₁_mem, p₂, hp₂_mem, hset_g2, hgp₁_eq, by rw [← hgp₁_eq, hg2_p1], hstab_val⟩

/-! ## Section 7: Concrete Non-Vacuity Witnesses -/
/-- Non-vacuity witness for hyperbolic equilibrium persistence: `f(x, μ) = x - μ` at `(0, 0)`. -/
theorem witness_hyperbolic_persistence :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
    IsHyperbolicEquilibrium f 0 0 ∧
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ xBranch : ℝ → ℝ,
        xBranch 0 = 0 ∧ deriv xBranch 0 = 1 ∧
        ∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (-η) η, f (x, μ) = 0 ↔ x = xBranch μ := by
  intro f
  have hfx : deriv (fun x ↦ f (x, 0)) 0 = 1 := by
    rw [show (fun x : ℝ ↦ f (x, 0)) = id from by ext x; simp [f]]; exact deriv_id 0
  have hfμ : deriv (fun μ ↦ f (0, μ)) 0 = -1 := by
    rw [show (fun μ : ℝ ↦ f (0, μ)) = fun μ ↦ -μ from by ext μ; simp [f]]
    exact (hasDerivAt_neg (0 : ℝ)).deriv
  rcases implicitFunction_nonhyperbolic_persistence (f := f) (x₀ := 0) (μ₀ := 0) (k := 2)
    isOpen_univ (mem_univ _) one_le_two (contDiff_fst.sub contDiff_snd).contDiffOn
    (by simp [f]) (by rw [hfx]; norm_num) with ⟨ε, hε, η, hη, _, xB, _, hxB0, _, hiff, hd, _⟩
  exact ⟨⟨by simp [f], by rw [hfx]; norm_num⟩, ε, hε, η, hη, xB, hxB0,
    by rw [hd, hfμ, hfx]; norm_num, fun x hx μ hμ ↦ by
      simpa [zero_sub, zero_add] using hiff x (by simpa using hx) μ (by simpa using hμ)⟩
/-- Non-vacuity witness for saddle-node bifurcation: `f(x, μ) = μ - x² - x³` at `(0, 0)`. -/
theorem witness_saddleNode_cubic :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.2 - p.1 ^ 2 - p.1 ^ 3
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ μCurve : ℝ → ℝ,
      μCurve 0 = 0 ∧ deriv μCurve 0 = 0 ∧ deriv (deriv μCurve) 0 = 2 ∧
      (∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (-η) η, f (x, μ) = 0 ↔ μ = μCurve x) ∧
      (∀ μ ∈ Ioo (-η) 0, ∀ x ∈ Ioo (-ε) ε, f (x, μ) ≠ 0) ∧
      {x ∈ Ioo (-ε) ε | f (x, 0) = 0} = {0} ∧
      ∃ η₀ ∈ Ioo (0 : ℝ) η, ∀ μ ∈ Ioo 0 η₀, ∃ x_s ∈ Ioo (-ε) ε, ∃ x_u ∈ Ioo (-ε) ε,
        {x ∈ Ioo (-ε) ε | f (x, μ) = 0} = {x_s, x_u} ∧
        IsLinearlyStable f x_s μ ∧ IsLinearlyUnstable f x_u μ := by
  intro f
  have hdx : deriv (fun x ↦ f (x, 0)) = fun x ↦ -2 * x - 3 * x ^ 2 := by
    ext x; rw [show (fun y ↦ f (y, 0)) = fun y ↦ -(y ^ 2) - y ^ 3 from by ext y; simp [f],
      ((hasDerivAt_pow 2 x).fun_neg.fun_sub (hasDerivAt_pow 3 x)).deriv]; ring
  have hfxx : deriv (deriv (fun x ↦ f (x, 0))) 0 = -2 := by
    rw [hdx, (((hasDerivAt_id' (0 : ℝ)).const_mul (-2)).fun_sub
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3)).deriv]; norm_num
  have hfμ : deriv (fun μ ↦ f (0, μ)) 0 = 1 := by
    rw [show (fun μ ↦ f (0, μ)) = id from by ext μ; simp [f]]; exact deriv_id 0
  rcases saddleNode_bifurcation_branches (f := f) (x₀ := 0) (μ₀ := 0) (k := 2) isOpen_univ
    (mem_univ _) le_rfl
    ((contDiff_snd.sub (contDiff_fst.pow 2)).sub (contDiff_fst.pow 3)).contDiffOn
    (by simp [f]) (by rw [hdx]; norm_num) (by rw [hfμ]; norm_num) (by rw [hfxx]; norm_num) with
    ⟨ε, hε, η, hη, _, μC, _, h0, hd0, hdd0, _, hiff, hno, hzero, η₀, hη₀, htwo⟩
  have hs1 : Real.sign (-deriv (deriv (fun x ↦ f (x, 0))) 0 / deriv (fun μ ↦ f (0, μ)) 0) = 1 := by
    rw [hfxx, hfμ]; exact Real.sign_of_pos (by norm_num)
  refine ⟨ε, hε, η, hη, μC, h0, hd0, by rw [hdd0, hfxx, hfμ]; norm_num,
    fun x hx μ hμ ↦ by
      simpa [zero_sub, zero_add] using hiff x (by simpa using hx) μ (by simpa using hμ),
    fun μ hμ x hx ↦ hno μ ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
      (by rw [hs1]; linarith [hμ.2]) x (by simpa using hx),
    by simpa [zero_sub, zero_add] using hzero, η₀, hη₀, fun μ hμ ↦ by
      simpa [zero_sub, zero_add] using htwo μ ⟨by linarith [hμ.1, hη₀.1], by linarith [hμ.2]⟩
        (by rw [hs1]; linarith [hμ.1])⟩
/-- Non-vacuity witness for transcritical bifurcation: `f(x, μ) = μ x - x²` at `(0, 0)`. -/
theorem witness_transcritical_quadratic :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.2 * p.1 - p.1 ^ 2
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ xBranch : ℝ → ℝ,
      xBranch 0 = 0 ∧ deriv xBranch 0 = 1 ∧
      (∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (-η) η, f (x, μ) = 0 ↔ x = 0 ∨ x = xBranch μ) ∧
      (∀ μ ∈ Ioo (-η) η, μ ≠ 0 →
        deriv (fun x ↦ f (x, μ)) 0 * deriv (fun x ↦ f (x, μ)) (xBranch μ) < 0) ∧
      ∀ μ₁ ∈ Ioo (-η) 0, ∀ μ₂ ∈ Ioo 0 η,
        deriv (fun x ↦ f (x, μ₁)) 0 * deriv (fun x ↦ f (x, μ₂)) 0 < 0 ∧
        deriv (fun x ↦ f (x, μ₁)) (xBranch μ₁) * deriv (fun x ↦ f (x, μ₂)) (xBranch μ₂) < 0 := by
  intro f
  have hdx : ∀ μ x, deriv (fun y ↦ f (y, μ)) x = μ - 2 * x := fun μ x ↦ by
    rw [show (fun y ↦ f (y, μ)) = fun y ↦ μ * y - y ^ 2 from rfl,
      (((hasDerivAt_id' x).const_mul μ).fun_sub (hasDerivAt_pow 2 x)).deriv]; ring
  have hfxμ : deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) 0 = 1 := by
    rw [show (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) =
      id from by ext μ; rw [hdx]; simp]; exact deriv_id 0
  have hfxx : deriv (deriv (fun x ↦ f (x, 0))) 0 = -2 := by
    rw [show deriv (fun x ↦ f (x, 0)) = fun x ↦ -2 * x from by ext x; rw [hdx]; ring,
      ((hasDerivAt_id' (0 : ℝ)).const_mul (-2)).deriv]; norm_num
  rcases transcritical_stabilityExchange_branches (f := f) (μ₀ := 0) (k := 1) isOpen_univ
    (mem_univ _) le_rfl ((contDiff_snd.mul contDiff_fst).sub (contDiff_fst.pow 2)).contDiffOn
    (fun μ _ ↦ by simp [f]) (by rw [hdx]; norm_num) (by rw [hfxμ]; norm_num)
    (by rw [hfxx]; norm_num) with ⟨ε, hε, η, hη, _, xB, _, hxB0, _, _, hdB, hiff, hopp, hexch⟩
  exact ⟨ε, hε, η, hη, xB, hxB0, by rw [hdB, hfxμ, hfxx]; norm_num,
    fun x hx μ hμ ↦ hiff x hx μ (by simpa [zero_sub, zero_add] using hμ),
    fun μ hμ hne ↦ hopp μ (by simpa [zero_sub, zero_add] using hμ) hne,
    fun μ₁ h₁ μ₂ h₂ ↦ hexch μ₁ (by simpa [zero_sub] using h₁) μ₂ (by simpa [zero_add] using h₂)⟩
private lemma witness_pitchfork_cubic (c : ℝ) (hc : c ≠ 0) :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.2 * p.1 + c * p.1 ^ 3
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ μCurve : ℝ → ℝ,
      μCurve 0 = 0 ∧ deriv (deriv μCurve) 0 = -2 * c ∧
      (∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (-η) η, f (x, μ) = 0 ↔ x = 0 ∨ μ = μCurve x) ∧
      (∀ μ ∈ Ioo (-η) η, Real.sign (-2 * c) * μ ≤ 0 → {x ∈ Ioo (-ε) ε | f (x, μ) = 0} = {0}) ∧
      ∃ η₀ ∈ Ioo (0 : ℝ) η, ∀ μ ∈ Ioo (-η₀) η₀, 0 < Real.sign (-2 * c) * μ →
        ∃ u ∈ Ioo 0 ε, {x ∈ Ioo (-ε) ε | f (x, μ) = 0} = {0, -u, u} ∧
          deriv (fun x ↦ f (x, μ)) 0 * deriv (fun x ↦ f (x, μ)) u < 0 := by
  intro f
  have hdx : ∀ μ x, deriv (fun y ↦ f (y, μ)) x = μ + 3 * c * x ^ 2 := fun μ x ↦ by
    rw [show (fun y ↦ f (y, μ)) = fun y ↦ μ * y + c * y ^ 3 from rfl,
      (((hasDerivAt_id' x).const_mul μ).fun_add ((hasDerivAt_pow 3 x).const_mul c)).deriv]; ring
  have hfxμ : deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) 0 = 1 := by
    rw [show (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) =
      id from by ext μ; rw [hdx]; simp]; exact deriv_id 0
  have hfxxx : iteratedDeriv 3 (fun x ↦ f (x, 0)) 0 = 6 * c := by
    rw [iteratedDeriv_three_eq,
      show deriv (fun x ↦ f (x, 0)) = fun x ↦ (3 * c) * x ^ 2 from by ext x; rw [hdx]; ring,
      show deriv (fun x : ℝ ↦ (3 * c) * x ^ 2) = fun x ↦ (6 * c) * x from by
        ext x; rw [((hasDerivAt_pow 2 x).const_mul (3 * c)).deriv]; ring,
      ((hasDerivAt_id' (0 : ℝ)).const_mul (6 * c)).deriv]; ring
  rcases pitchfork_symmetryBreaking_branches (f := f) (μ₀ := 0) (k := 2) isOpen_univ (mem_univ _)
    le_rfl
    ((contDiff_snd.mul contDiff_fst).add (contDiff_const.mul (contDiff_fst.pow 3))).contDiffOn
    (fun x μ _ ↦ ⟨mem_univ _, by simp [f]; ring⟩) (by rw [hdx]; ring)
    (by rw [hfxμ]; norm_num) (by rw [hfxxx]; exact mul_ne_zero (by norm_num) hc) with
    ⟨ε, hε, η, hη, _, μC, _, _, h0, _, hdd0, _, hiff, huniq, η₀, hη₀, htri⟩
  have hq : -iteratedDeriv 3 (fun x ↦ f (x, 0)) 0 /
      (3 * deriv (fun μ ↦ deriv (fun x ↦ f (x, μ)) 0) 0) = -2 * c := by rw [hfxxx, hfxμ]; ring
  refine ⟨ε, hε, η, hη, μC, h0, by rw [hdd0, hfxxx, hfxμ]; ring,
    fun x hx μ hμ ↦ hiff x hx μ (by simpa [zero_sub, zero_add] using hμ),
    fun μ hμ hs ↦ huniq μ (by simpa [zero_sub, zero_add] using hμ) (by rwa [hq, sub_zero]),
    η₀, hη₀, fun μ hμ hs ↦ ?_⟩
  rcases htri μ (by simpa [zero_sub, zero_add] using hμ) (by rwa [hq, sub_zero]) with
    ⟨u, hu, hset, _, hst⟩
  exact ⟨u, hu, hset, hst⟩
/-- Supercritical pitchfork non-vacuity witness: `f(x, μ) = μ x - x³` at `(0, 0)`. -/
theorem witness_pitchfork_supercritical :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.2 * p.1 - p.1 ^ 3
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ μCurve : ℝ → ℝ,
      μCurve 0 = 0 ∧ deriv (deriv μCurve) 0 = 2 ∧
      (∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (-η) η, f (x, μ) = 0 ↔ x = 0 ∨ μ = μCurve x) ∧
      (∀ μ ∈ Ioo (-η) 0, {x ∈ Ioo (-ε) ε | f (x, μ) = 0} = {0}) ∧
      ∃ η₀ ∈ Ioo (0 : ℝ) η, ∀ μ ∈ Ioo 0 η₀, ∃ u ∈ Ioo 0 ε,
        {x ∈ Ioo (-ε) ε | f (x, μ) = 0} = {0, -u, u} ∧
        deriv (fun x ↦ f (x, μ)) 0 * deriv (fun x ↦ f (x, μ)) u < 0 := by
  have heq : (fun p : ℝ × ℝ ↦ p.2 * p.1 - p.1 ^ 3) = fun p ↦ p.2 * p.1 + (-1) * p.1 ^ 3 := by
    ext p; ring
  have hs : Real.sign (-2 * (-1 : ℝ)) = 1 := Real.sign_of_pos (by norm_num)
  rcases witness_pitchfork_cubic (-1) (by norm_num) with
    ⟨ε, hε, η, hη, μC, h0, hdd0, hiff, huniq, η₀, hη₀, htri⟩
  refine ⟨ε, hε, η, hη, μC, h0, by linarith, fun x hx μ hμ ↦ by rw [heq]; exact hiff x hx μ hμ,
    fun μ hμ ↦ by rw [heq]; exact huniq μ ⟨hμ.1, by linarith [hμ.2]⟩ (by rw [hs]; linarith [hμ.2]),
    η₀, hη₀, fun μ hμ ↦ by
      rw [heq]; exact htri μ ⟨by linarith [hμ.1, hη₀.1], hμ.2⟩ (by rw [hs]; linarith [hμ.1])⟩
/-- Non-vacuity witness for subcritical pitchfork bifurcation: `f(x, μ) = μ x + x³` at `(0, 0)`. -/
theorem witness_pitchfork_subcritical :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.2 * p.1 + p.1 ^ 3
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ μCurve : ℝ → ℝ,
      μCurve 0 = 0 ∧ deriv (deriv μCurve) 0 = -2 ∧
      (∀ x ∈ Ioo (-ε) ε, ∀ μ ∈ Ioo (-η) η, f (x, μ) = 0 ↔ x = 0 ∨ μ = μCurve x) ∧
      (∀ μ ∈ Ioo 0 η, {x ∈ Ioo (-ε) ε | f (x, μ) = 0} = {0}) ∧
      ∃ η₀ ∈ Ioo (0 : ℝ) η, ∀ μ ∈ Ioo (-η₀) 0, ∃ u ∈ Ioo 0 ε,
        {x ∈ Ioo (-ε) ε | f (x, μ) = 0} = {0, -u, u} ∧
        deriv (fun x ↦ f (x, μ)) 0 * deriv (fun x ↦ f (x, μ)) u < 0 := by
  have heq : (fun p : ℝ × ℝ ↦ p.2 * p.1 + p.1 ^ 3) = fun p ↦ p.2 * p.1 + 1 * p.1 ^ 3 := by
    ext p; ring
  have hs : Real.sign (-2 * (1 : ℝ)) = -1 := Real.sign_of_neg (by norm_num)
  rcases witness_pitchfork_cubic 1 one_ne_zero with
    ⟨ε, hε, η, hη, μC, h0, hdd0, hiff, huniq, η₀, hη₀, htri⟩
  refine ⟨ε, hε, η, hη, μC, h0, by linarith, fun x hx μ hμ ↦ by rw [heq]; exact hiff x hx μ hμ,
    fun μ hμ ↦ by rw [heq]; exact huniq μ ⟨by linarith [hμ.1], hμ.2⟩ (by rw [hs]; linarith [hμ.1]),
    η₀, hη₀, fun μ hμ ↦ by
      rw [heq]; exact htri μ ⟨hμ.1, by linarith [hμ.2, hη₀.1]⟩ (by rw [hs]; linarith [hμ.2])⟩
/-- Non-vacuity witness for period-doubling bifurcation: the logistic map
`g(x, μ) = μ x (1 - x)` at `(x₀, μ₀) = (2/3, 3)`, where `schwarzianNondegCoeff = 18` and
a linearly stable period-2 orbit (`|∂ₓ(g ∘ g)(p₁, μ)| < 1`) emerges for `μ > 3`. -/
theorem witness_logistic_periodDoubling :
    let g : ℝ × ℝ → ℝ := fun p ↦ p.2 * p.1 * (1 - p.1)
    schwarzianNondegCoeff g (2 / 3) 3 = 18 ∧
      ∃ ε > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∃ xStar : ℝ → ℝ,
        xStar 3 = 2 / 3 ∧ (∀ μ ∈ Ioo (3 - η₀) (3 + η₀), g (xStar μ, μ) = xStar μ) ∧
        ∀ μ ∈ Ioo 3 (3 + η₀),
          ∃ p₁ ∈ Ioo (2 / 3 - ε) (xStar μ), ∃ p₂ ∈ Ioo (xStar μ) (2 / 3 + ε),
            g (p₁, μ) = p₂ ∧ g (p₂, μ) = p₁ ∧ |deriv (fun x ↦ g (g (x, μ), μ)) p₁| < 1 := by
  intro g
  have hdg : ∀ μ x, HasDerivAt (fun y ↦ g (y, μ)) (μ * (1 - 2 * x)) x := fun μ x ↦ by
    have h := ((hasDerivAt_id' x).const_mul μ).fun_sub ((hasDerivAt_pow 2 x).const_mul μ)
    convert h using 1 <;> [ext y; skip] <;> [simp [g]; skip] <;> ring
  have hgx_all : ∀ μ x, deriv (fun y ↦ g (y, μ)) x = μ * (1 - 2 * x) := fun μ x ↦ (hdg μ x).deriv
  have hgxx_all : deriv (deriv (fun x ↦ g (x, 3))) = fun _ ↦ -6 := by
    rw [show deriv (fun x ↦ g (x, 3)) = fun x ↦ 3 - 6 * x from by ext x; rw [hgx_all]; ring]
    ext x
    rw [((hasDerivAt_const x (3 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 6)).deriv]; norm_num
  have hschwarz_val : schwarzianNondegCoeff g (2 / 3) 3 = 18 := by
    rw [schwarzianNondegCoeff_apply, iteratedDeriv_three_eq, hgxx_all, deriv_const]; norm_num
  have hgxμ : deriv (fun μ ↦ deriv (fun x ↦ g (x, μ)) (2 / 3)) 3 = -1 / 3 := by
    rw [show (fun μ ↦ deriv (fun x ↦ g (x, μ)) (2 / 3)) = fun μ ↦ (-1 / 3 : ℝ) * μ from by
      ext μ; rw [hgx_all]; ring, ((hasDerivAt_id' (3 : ℝ)).const_mul (-1 / 3 : ℝ)).deriv]; norm_num
  have hgμ : deriv (fun μ ↦ g (2 / 3, μ)) 3 = 2 / 9 := by
    rw [show (fun μ ↦ g (2 / 3, μ)) = fun μ ↦ (2 / 9 : ℝ) * μ from by ext μ; simp [g]; ring,
      ((hasDerivAt_id' (3 : ℝ)).const_mul (2 / 9 : ℝ)).deriv]; norm_num
  have hα_val : deriv (fun μ ↦ deriv (fun x ↦ g (x, μ)) (2 / 3)) 3 +
      (1 / 2 : ℝ) * deriv (deriv (fun x ↦ g (x, 3))) (2 / 3) *
        deriv (fun μ ↦ g (2 / 3, μ)) 3 = -1 := by rw [hgxμ, hgxx_all, hgμ]; norm_num
  rcases periodDoubling_flip_branches (g := g) (x₀ := 2 / 3) (μ₀ := 3) (k := 2) isOpen_univ
    (mem_univ _) le_rfl
    ((contDiff_snd.mul contDiff_fst).mul (contDiff_const.sub contDiff_fst)).contDiffOn
    (by simp [g]; norm_num) (by rw [hgx_all]; norm_num) (by rw [hα_val]; norm_num)
    (by rw [hschwarz_val]; norm_num) with
    ⟨ε, hε, η, _, _, xStar, _, hxS0, _, hxS_mem, hxS_iff, _, η₀, hη₀, hper⟩
  set η₁ := min η₀ (1 / 4 : ℝ)
  refine ⟨hschwarz_val, ε, hε, η₁, lt_min hη₀.1 (by norm_num), xStar, hxS0, fun μ hμ ↦ ?_,
    fun μ hμ ↦ ?_⟩
  · have hμ' : μ ∈ Ioo (3 - η) (3 + η) := ⟨by linarith [hμ.1, min_le_left η₀ (1 / 4), hη₀.2],
      by linarith [hμ.2, min_le_left η₀ (1 / 4), hη₀.2]⟩
    exact (hxS_iff (xStar μ) (hxS_mem μ hμ') μ hμ').mpr rfl
  · have hs1 : Real.sign (-schwarzianNondegCoeff g (2 / 3) 3 /
        (deriv (fun μ ↦ deriv (fun x ↦ g (x, μ)) (2 / 3)) 3 +
          (1 / 2 : ℝ) * deriv (deriv (fun x ↦ g (x, 3))) (2 / 3) *
            deriv (fun μ ↦ g (2 / 3, μ)) 3)) = 1 := by
      rw [hschwarz_val, hα_val]; exact Real.sign_of_pos (by norm_num)
    rcases hper μ ⟨by linarith [hμ.1, hη₀.1], by linarith [hμ.2, min_le_left η₀ (1 / 4)]⟩
      (by rw [hs1]; linarith [hμ.1]) with ⟨p₁, hp₁, p₂, hp₂, _, h12, h21, _⟩
    have hne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr (lt_trans hp₁.2 hp₂.1).ne
    have h1 : μ * p₁ * (1 - p₁) = p₂ := h12; have h2 : μ * p₂ * (1 - p₂) = p₁ := h21
    have hsum : μ * (p₁ + p₂) = μ + 1 := by
      have hdiff : (p₁ - p₂) * (μ * (p₁ + p₂) - (μ + 1)) = 0 := by linear_combination h2 - h1
      linarith [(mul_eq_zero.mp hdiff).resolve_left hne]
    have hprod : μ ^ 2 * (p₁ * p₂) = μ + 1 := by
      have hsq : 2 * (μ ^ 2 * (p₁ * p₂) - (μ + 1)) = 0 := by
        linear_combination μ * (h1 + h2) + (μ * (p₁ + p₂) + 2) * hsum
      linarith
    have hmult : deriv (fun x ↦ g (g (x, μ), μ)) p₁ = 4 + 2 * μ - μ ^ 2 := by
      have hcomp := (hdg μ (g (p₁, μ))).comp p₁ (hdg μ p₁)
      rw [show (fun x ↦ g (g (x, μ), μ)) = (fun y ↦ g (y, μ)) ∘ (fun x ↦ g (x, μ)) from rfl,
        hcomp.deriv, h12]; linear_combination -2 * μ * hsum + 4 * hprod
    have hμ_ub : μ < 3 + 1 / 4 := lt_of_lt_of_le hμ.2 (by linarith [min_le_right η₀ (1 / 4)])
    exact ⟨p₁, hp₁, p₂, hp₂, h12, h21, by rw [hmult, abs_lt]; constructor <;> nlinarith [hμ.1]⟩

end Dynamics.LocalBifurcation
