/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.Interaction
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Heisenberg Evolution and Quadratic-Form Differential Identities

This module develops the Heisenberg-picture observable evolution
`LinearPMap.heisenbergEvol U t s A = U(t, s)† ∘L A ∘L U(t, s)` for bounded operators `A : H →L[ℂ] H`
along a two-parameter propagator `U` and specializes to the interaction-picture propagator
`LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb`:
1. **Positivity, Loewner monotonicity, and norm bounds** (`LinearPMap.heisenbergEvol`,
   `LinearPMap.heisenbergEvol_nonneg`, `LinearPMap.heisenbergEvol_mono`,
   `LinearPMap.heisenbergEvol_le_smul_one`, `LinearPMap.norm_heisenbergEvol_apply_le`,
   `LinearPMap.norm_heisenbergEvol_apply_le_of_norm_le_one`).
2. **Heisenberg derivative and integrated quadratic-form identities on all of `H`**
   (`LinearPMap.hasDerivAt_inner_heisenbergEvol`,
   `LinearPMap.inner_heisenbergEvol_sub_eq_integral_polarized`,
   `LinearPMap.inner_heisenbergEvol_sub_eq_integral`,
   `LinearPMap.heisenbergEvol_sub_le_integral_bound`): established for **all** `x, y : H` and
   **all** strongly continuous, locally operator-norm bounded self-adjoint perturbations `V`
   (without requiring `V` to be norm-differentiable), by passing to the interaction frame
   `U₀(-τ) ∘L A(τ) ∘L U₀(τ)`, differentiating on `H₀.domain`, and extending by density.

## Main declarations

* **Heisenberg evolution & Loewner/norm properties:** `LinearPMap.heisenbergEvol`,
  `LinearPMap.heisenbergEvol_def`, `LinearPMap.heisenbergEvol_apply`,
  `LinearPMap.heisenbergEvol_self`, `LinearPMap.heisenbergEvol_nonneg`,
  `LinearPMap.heisenbergEvol_mono`, `LinearPMap.heisenbergEvol_le_smul_one`,
  `LinearPMap.norm_heisenbergEvol_apply_le`,
  `LinearPMap.norm_heisenbergEvol_apply_le_of_norm_le_one`.
* **Heisenberg differential & integral identities:**
  `LinearPMap.hasDerivAt_inner_heisenbergEvol`,
  `LinearPMap.inner_heisenbergEvol_sub_eq_integral_polarized`,
  `LinearPMap.inner_heisenbergEvol_sub_eq_integral`,
  `LinearPMap.heisenbergEvol_sub_le_integral_bound`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap Interval

namespace LinearPMap

section HeisenbergEvolution

open intervalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Heisenberg evolution `U(t, s)† ∘L A ∘L U(t, s)` of a bounded observable `A`. -/
def heisenbergEvol (U : ℝ → ℝ → H →L[ℂ] H) (t s : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (U t s).adjoint ∘L A ∘L U t s

theorem heisenbergEvol_def (U : ℝ → ℝ → H →L[ℂ] H) (t s : ℝ) (A : H →L[ℂ] H) :
    heisenbergEvol U t s A = (U t s).adjoint ∘L A ∘L U t s := rfl

theorem heisenbergEvol_apply (U : ℝ → ℝ → H →L[ℂ] H) (t s : ℝ) (A : H →L[ℂ] H) (x : H) :
    heisenbergEvol U t s A x = (U t s).adjoint (A (U t s x)) := rfl

@[simp] theorem heisenbergEvol_self {U : ℝ → ℝ → H →L[ℂ] H} {s : ℝ} (hU : U s s = 1)
    (A : H →L[ℂ] H) : heisenbergEvol U s s A = A := by
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [heisenbergEvol_apply, hU, ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self,
    one_apply_eq_self]

/-- Positivity preservation `0 ≤ A → 0 ≤ heisenbergEvol U t s A` in the Loewner order. -/
theorem heisenbergEvol_nonneg (U : ℝ → ℝ → H →L[ℂ] H) (t s : ℝ) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    0 ≤ heisenbergEvol U t s A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hA ⊢
  exact hA.adjoint_conj (U t s)

/-- Loewner monotonicity `A ≤ B → heisenbergEvol U t s A ≤ heisenbergEvol U t s B`. -/
theorem heisenbergEvol_mono (U : ℝ → ℝ → H →L[ℂ] H) (t s : ℝ) {A B : H →L[ℂ] H} (hAB : A ≤ B) :
    heisenbergEvol U t s A ≤ heisenbergEvol U t s B := by
  rw [ContinuousLinearMap.le_def] at hAB ⊢
  have hsub : heisenbergEvol U t s B - heisenbergEvol U t s A = heisenbergEvol U t s (B - A) := by
    ext x; simp [heisenbergEvol_apply]
  rw [hsub]; exact hAB.adjoint_conj (U t s)

/-- Contractive unitality bound: if `‖U t s‖ ≤ 1`, `0 ≤ c`, and `A ≤ c • 1`, then
`heisenbergEvol U t s A ≤ c • 1`. -/
theorem heisenbergEvol_le_smul_one {U : ℝ → ℝ → H →L[ℂ] H} {t s : ℝ} (hU : ‖U t s‖ ≤ 1)
    {A : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c) (hA : A ≤ (c : ℂ) • (1 : H →L[ℂ] H)) :
    heisenbergEvol U t s A ≤ (c : ℂ) • (1 : H →L[ℂ] H) := by
  refine (heisenbergEvol_mono U t s hA).trans ?_
  rw [ContinuousLinearMap.le_def]
  refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun x ↦ ?_
  have hval : ⟪((c : ℂ) • (1 : H →L[ℂ] H) -
        heisenbergEvol U t s ((c : ℂ) • (1 : H →L[ℂ] H))) x, x⟫_ℂ =
      ((c * (‖x‖ ^ 2 - ‖U t s x‖ ^ 2) : ℝ) : ℂ) := by
    simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, heisenbergEvol_apply,
      ContinuousLinearMap.map_smul, inner_sub_left, inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, Complex.conj_ofReal, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_pow]
    simp [inner_self_eq_norm_sq_to_K]; ring
  rw [hval, RCLike.re_to_complex, Complex.ofReal_re]
  refine ⟨rfl, mul_nonneg hc (sub_nonneg.2 ?_)⟩
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    (((U t s).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hU))

theorem norm_heisenbergEvol_apply_le (U : ℝ → ℝ → H →L[ℂ] H) (t s : ℝ) (A : H →L[ℂ] H) (x : H) :
    ‖heisenbergEvol U t s A x‖ ≤ ‖U t s‖ ^ 2 * ‖A‖ * ‖x‖ := by
  calc ‖heisenbergEvol U t s A x‖
      = ‖(U t s).adjoint (A (U t s x))‖ := rfl
    _ ≤ ‖(U t s).adjoint‖ * ‖A (U t s x)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖U t s‖ * ‖A (U t s x)‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖U t s‖ * (‖A‖ * ‖U t s x‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖U t s‖ * (‖A‖ * (‖U t s‖ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((U t s).le_opNorm x) (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖U t s‖ ^ 2 * ‖A‖ * ‖x‖ := by ring

theorem norm_heisenbergEvol_apply_le_of_norm_le_one {U : ℝ → ℝ → H →L[ℂ] H} {t s : ℝ}
    (hU : ‖U t s‖ ≤ 1) (A : H →L[ℂ] H) (x : H) :
    ‖heisenbergEvol U t s A x‖ ≤ ‖A‖ * ‖x‖ := by
  refine (norm_heisenbergEvol_apply_le U t s A x).trans ?_
  have hsq : ‖U t s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (U t s)]
  calc ‖U t s‖ ^ 2 * ‖A‖ * ‖x‖ ≤ 1 * ‖A‖ * ‖x‖ := by gcongr
    _ = ‖A‖ * ‖x‖ := by ring

private lemma eq_of_dense_inner_left_heisenberg {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) {x y : H}
    (h : ∀ z : H₀.domain, ⟪(z : H), x⟫_ℂ = ⟪(z : H), y⟫_ℂ) : x = y := by
  refine ext_inner_left ℂ fun w ↦ ?_
  have hcl : _root_.IsClosed {v : H | ⟪v, x⟫_ℂ = ⟪v, y⟫_ℂ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  exact hcl.closure_subset_iff.2 (fun v hv ↦ h ⟨v, hv⟩) (hH₀.dense_domain w)

private lemma continuous_heisenbergEvol_inner {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    {F : ℝ → H →L[ℂ] H} (hF : Continuous F) (s : ℝ) (x y : H) :
    Continuous (fun τ : ℝ ↦
      ⟪x, heisenbergEvol (interactionTimeDepPropagator H₀ hH₀ V hVs hVb) τ s (F τ) y⟫_ℂ) := by
  simp_rw [heisenbergEvol_apply, ContinuousLinearMap.adjoint_inner_right]
  exact ((continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb x).comp
    (continuous_id.prodMk continuous_const)).inner
    (hF.clm_apply ((continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb y).comp
      (continuous_id.prodMk continuous_const)))

private lemma continuous_heisenbergGenerator {V A dA commH₀A : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hA : ∀ τ, HasDerivAt A (dA τ) τ) (hdA_cont : Continuous dA)
    (hcomm_cont : Continuous commH₀A) (y : ℝ → H) (hy : Continuous y) :
    Continuous (fun τ ↦
      (dA τ + Complex.I • (commH₀A τ + (V τ ∘L A τ - A τ ∘L V τ))) (y τ)) := by
  have hA_cont : Continuous A := continuous_iff_continuousAt.2 fun τ ↦ (hA τ).continuousAt
  have h1 : Continuous (fun τ ↦ (dA τ + Complex.I • commH₀A τ) (y τ)) :=
    (hdA_cont.add ((continuous_const (y := Complex.I)).smul hcomm_cont)).clm_apply hy
  have h2 : Continuous (fun τ ↦ V τ (A τ (y τ))) :=
    continuous_apply_of_strong hVs hVb continuous_id (hA_cont.clm_apply hy)
  have h3 : Continuous (fun τ ↦ A τ (V τ (y τ))) :=
    hA_cont.clm_apply (continuous_apply_of_strong hVs hVb continuous_id hy)
  refine (h1.add ((continuous_const (y := Complex.I)).smul (h2.sub h3))).congr fun τ ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply, _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, smul_add, smul_sub]
  abel

private lemma hasDerivAt_inner_freePropagator_observable {H₀ : H →ₗ.[ℂ] H}
    (hH₀ : IsSelfAdjoint H₀) {A dA commH₀A : ℝ → H →L[ℂ] H}
    (hA : ∀ τ, HasDerivAt A (dA τ) τ)
    (hcomm : ∀ τ (u v : H₀.domain),
      ⟪H₀ u, A τ (v : H)⟫_ℂ - ⟪(A τ).adjoint (u : H), H₀ v⟫_ℂ =
        ⟪(u : H), commH₀A τ (v : H)⟫_ℂ)
    (r : ℝ) (u v : H₀.domain) :
    HasDerivAt
      (fun σ : ℝ ↦ ⟪freePropagator H₀ hH₀ σ (u : H), A σ (freePropagator H₀ hH₀ σ (v : H))⟫_ℂ)
      (⟪(u : H), interactionPotential H₀ hH₀ (fun τ ↦ dA τ + Complex.I • commH₀A τ) r (v : H)⟫_ℂ)
      r := by
  refine ((hasDerivAt_freePropagator H₀ hH₀ u r).inner ℂ
    (hasDerivAt_clm_apply_real (hA r) (hasDerivAt_freePropagator H₀ hH₀ v r))).congr_deriv ?_
  let u_r : H₀.domain := ⟨freePropagator H₀ hH₀ r (u : H), freePropagator_mem_domain H₀ hH₀ r u⟩
  let v_r : H₀.domain := ⟨freePropagator H₀ hH₀ r (v : H), freePropagator_mem_domain H₀ hH₀ r v⟩
  have hAt_adj : ⟪(u_r : H), A r (H₀ v_r)⟫_ℂ = ⟪(A r).adjoint (u_r : H), H₀ v_r⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left (A r) (H₀ v_r) (u_r : H)).symm
  simp only [interactionPotential_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, inner_add_right, inner_smul_left,
    inner_smul_right, _root_.map_neg, Complex.conj_I, neg_neg, ← freePropagator_adjoint H₀ hH₀ r,
    ContinuousLinearMap.adjoint_inner_right]
  rw [hAt_adj, ← hcomm r u_r v_r]
  ring

private lemma hasDerivAt_interactionPotential_observable_apply {H₀ : H →ₗ.[ℂ] H}
    (hH₀ : IsSelfAdjoint H₀) {A dA commH₀A : ℝ → H →L[ℂ] H}
    (hA : ∀ τ, HasDerivAt A (dA τ) τ) (hdA_cont : Continuous dA)
    (hcomm_cont : Continuous commH₀A)
    (hcomm : ∀ τ (u v : H₀.domain),
      ⟪H₀ u, A τ (v : H)⟫_ℂ - ⟪(A τ).adjoint (u : H), H₀ v⟫_ℂ =
        ⟪(u : H), commH₀A τ (v : H)⟫_ℂ)
    (t : ℝ) (z : H) :
    HasDerivAt (fun τ : ℝ ↦ interactionPotential H₀ hH₀ A τ z)
      (interactionPotential H₀ hH₀ (fun σ ↦ dA σ + Complex.I • commH₀A σ) t z) t := by
  let G : ℝ → H →L[ℂ] H := fun σ ↦ dA σ + Complex.I • commH₀A σ
  have hG_cont : Continuous G :=
    hdA_cont.add ((continuous_const (y := Complex.I)).smul hcomm_cont)
  have hGs := stronglyContinuous_of_continuous hG_cont
  have hGb := locallyNormBounded_of_continuous hG_cont
  have hdiff (τ : ℝ) (w : H) :
      interactionPotential H₀ hH₀ A τ w - interactionPotential H₀ hH₀ A t w =
        ∫ r in t..τ, interactionPotential H₀ hH₀ G r w := by
    have hdom_v (v : H₀.domain) :
        interactionPotential H₀ hH₀ A τ (v : H) - interactionPotential H₀ hH₀ A t (v : H) =
          ∫ r in t..τ, interactionPotential H₀ hH₀ G r (v : H) := by
      refine eq_of_dense_inner_left_heisenberg hH₀ fun u ↦ ?_
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hasDerivAt_inner_freePropagator_observable hH₀ hA hcomm r u v)
        ((continuous_const.inner
          (continuous_interactionPotential_apply H₀ hH₀ hGs hGb (v : H))).intervalIntegrable
            (μ := volume) t τ)
      have hcomm_int := ((innerSL ℂ (u : H)).restrictScalars ℝ).intervalIntegral_comp_comm
        ((continuous_interactionPotential_apply H₀ hH₀ hGs hGb (v : H)).intervalIntegrable
          (μ := volume) t τ)
      have hid (r : ℝ) :
          ⟪freePropagator H₀ hH₀ r (u : H), A r (freePropagator H₀ hH₀ r (v : H))⟫_ℂ =
          ⟪(u : H), interactionPotential H₀ hH₀ A r (v : H)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right (freePropagator H₀ hH₀ r),
          freePropagator_adjoint, interactionPotential_apply]
      rw [hid τ, hid t, ← inner_sub_right] at hint
      change ⟪(u : H), _⟫_ℂ = ((innerSL ℂ (u : H)).restrictScalars ℝ) _
      rw [← hcomm_int]
      exact hint.symm
    have hLHS : Continuous (fun w : H ↦
        interactionPotential H₀ hH₀ A τ w - interactionPotential H₀ hH₀ A t w) :=
      (interactionPotential H₀ hH₀ A τ).continuous.sub (interactionPotential H₀ hH₀ A t).continuous
    have hRHS : Continuous (fun w : H ↦ ∫ r in t..τ, interactionPotential H₀ hH₀ G r w) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (continuous_interactionPotential_comp H₀ hH₀ hGs hGb continuous_snd continuous_fst) t τ
    have hcl : _root_.IsClosed {w : H |
        interactionPotential H₀ hH₀ A τ w - interactionPotential H₀ hH₀ A t w =
          ∫ r in t..τ, interactionPotential H₀ hH₀ G r w} := isClosed_eq hLHS hRHS
    exact hcl.closure_subset_iff.2 (fun v hv ↦ hdom_v ⟨v, hv⟩) (hH₀.dense_domain w)
  have hftc := ((continuous_interactionPotential_apply H₀ hH₀ hGs hGb z).integral_hasStrictDerivAt
    t t).hasDerivAt
  refine (hftc.const_add (interactionPotential H₀ hH₀ A t z)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [← hdiff τ z, add_sub_cancel]

/-- **Heisenberg derivative identity on all of `H`** for strongly continuous, locally
operator-norm bounded self-adjoint perturbations `V`, `C¹` observables `A`, and bounded form
commutator `commH₀A`:
`d/dτ ⟪x, U(τ, s)† A(τ) U(τ, s) y⟫` equals
`⟪x, U(t, s)† (dA(t) + i (commH₀A(t) + [V(t), A(t)])) U(t, s) y⟫` at `τ = t` for all `x, y : H`. -/
theorem hasDerivAt_inner_heisenbergEvol
    {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    {A dA commH₀A : ℝ → H →L[ℂ] H} (hA : ∀ τ, HasDerivAt A (dA τ) τ)
    (hdA_cont : Continuous dA) (hcomm_cont : Continuous commH₀A)
    (hcomm : ∀ τ (u v : H₀.domain),
      ⟪H₀ u, A τ (v : H)⟫_ℂ - ⟪(A τ).adjoint (u : H), H₀ v⟫_ℂ =
        ⟪(u : H), commH₀A τ (v : H)⟫_ℂ)
    (t s : ℝ) (x y : H) :
    HasDerivAt
      (fun τ : ℝ ↦
        ⟪x, heisenbergEvol (interactionTimeDepPropagator H₀ hH₀ V hVs hVb) τ s (A τ) y⟫_ℂ)
      ⟪x, heisenbergEvol (interactionTimeDepPropagator H₀ hH₀ V hVs hVb) t s
        (dA t + Complex.I • (commH₀A t + (V t ∘L A t - A t ∘L V t))) y⟫_ℂ t := by
  set U := interactionTimeDepPropagator H₀ hH₀ V hVs hVb
  set UI := interactionPropagator H₀ hH₀ V hVs hVb
  let x₀ : H := freePropagator H₀ hH₀ (-s) x
  let y₀ : H := freePropagator H₀ hH₀ (-s) y
  have heq : (fun τ : ℝ ↦ ⟪x, heisenbergEvol U τ s (A τ) y⟫_ℂ) =
      fun τ ↦ ⟪UI τ s x₀, interactionPotential H₀ hH₀ A τ (UI τ s y₀)⟫_ℂ := funext fun τ ↦ by
    rw [heisenbergEvol_apply, ContinuousLinearMap.adjoint_inner_right,
      interactionTimeDepPropagator_apply, interactionTimeDepPropagator_apply,
      ← ContinuousLinearMap.adjoint_inner_right, freePropagator_adjoint, interactionPotential_apply]
  have hA_cont : Continuous A := continuous_iff_continuousAt.2 fun τ ↦ (hA τ).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA_cont.continuousOn (s := Icc (t - 1) (t + 1)))
  have hC : ∀ σ ∈ Metric.ball t 1, ‖interactionPotential H₀ hH₀ A σ‖ ≤ M := fun σ hσ ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hσ
    have habs := abs_lt.1 hσ
    rw [norm_interactionPotential]
    exact hM σ ⟨by linarith, by linarith⟩
  have hd_right := hasDerivAt_clm_apply_of_strong zero_lt_one hC
    (continuous_interactionPotential_apply H₀ hH₀ (stronglyContinuous_of_continuous hA_cont)
      (locallyNormBounded_of_continuous hA_cont) _).continuousOn
    (hasDerivAt_interactionPotential_observable_apply hH₀ hA hdA_cont hcomm_cont hcomm t)
    (hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb t s y₀)
  rw [heq]
  refine ((hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb t s x₀).inner ℂ
    hd_right).congr_deriv ?_
  set xt : H := U t s x
  set yt : H := U t s y
  have hVt_sym : ⟪V t xt, A t yt⟫_ℂ = ⟪xt, (V t ∘L A t) yt⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.1 (hV_sa t), ContinuousLinearMap.comp_apply]
  have hxt :
      freePropagator H₀ hH₀ t (interactionPropagator H₀ hH₀ V hVs hVb t s x₀) = xt := rfl
  have hyt :
      freePropagator H₀ hH₀ t (interactionPropagator H₀ hH₀ V hVs hVb t s y₀) = yt := rfl
  have hpull (w : H) :
      ⟪interactionPropagator H₀ hH₀ V hVs hVb t s x₀, freePropagator H₀ hH₀ (-t) w⟫_ℂ =
        ⟪xt, w⟫_ℂ := by
    rw [← freePropagator_adjoint H₀ hH₀ t, ContinuousLinearMap.adjoint_inner_right]; rfl
  rw [heisenbergEvol_apply, ContinuousLinearMap.adjoint_inner_right]
  simp only [interactionPotential_apply, _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    inner_add_right, inner_smul_left, inner_smul_right, _root_.map_neg, Complex.conj_I, neg_neg,
    ← freePropagator_add_apply, add_neg_cancel, freePropagator_zero, one_apply_eq_self]
  rw [hpull, hpull, hpull, inner_freePropagator H₀ hH₀ (-t), hxt, hyt, hVt_sym,
    ContinuousLinearMap.comp_apply, inner_sub_right]
  ring

/-- Polarized integrated Heisenberg quadratic-form identity for all `x, y : H`. -/
theorem inner_heisenbergEvol_sub_eq_integral_polarized
    {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    {A dA commH₀A : ℝ → H →L[ℂ] H}
    (hA : ∀ τ, HasDerivAt A (dA τ) τ) (hdA_cont : Continuous dA)
    (hcomm_cont : Continuous commH₀A)
    (hcomm : ∀ τ (u v : H₀.domain),
      ⟪H₀ u, A τ (v : H)⟫_ℂ - ⟪(A τ).adjoint (u : H), H₀ v⟫_ℂ =
        ⟪(u : H), commH₀A τ (v : H)⟫_ℂ)
    (t s : ℝ) (x y : H) :
    ⟪x, heisenbergEvol (interactionTimeDepPropagator H₀ hH₀ V hVs hVb) t s (A t) y⟫_ℂ -
        ⟪x, A s y⟫_ℂ =
      ∫ τ in s..t,
        ⟪x, heisenbergEvol (interactionTimeDepPropagator H₀ hH₀ V hVs hVb) τ s
          (dA τ + Complex.I • (commH₀A τ + (V τ ∘L A τ - A τ ∘L V τ))) y⟫_ℂ := by
  set U := interactionTimeDepPropagator H₀ hH₀ V hVs hVb
  let D : ℝ → H →L[ℂ] H := fun τ ↦
    dA τ + Complex.I • (commH₀A τ + (V τ ∘L A τ - A τ ∘L V τ))
  have hcont : Continuous (fun τ : ℝ ↦ ⟪x, heisenbergEvol U τ s (D τ) y⟫_ℂ) := by
    simp_rw [heisenbergEvol_apply, ContinuousLinearMap.adjoint_inner_right]
    exact ((continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb x).comp
      (continuous_id.prodMk continuous_const)).inner
      (continuous_heisenbergGenerator hVs hVb hA hdA_cont hcomm_cont
        (fun τ ↦ U τ s y)
        ((continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb y).comp
          (continuous_id.prodMk continuous_const)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_inner_heisenbergEvol hH₀ hVs hVb hV_sa hA hdA_cont hcomm_cont hcomm
      τ s x y)
    (hcont.intervalIntegrable s t)
  simpa [U, D, interactionTimeDepPropagator_self] using hint.symm

/-- Integrated Heisenberg quadratic-form identity for all `x : H`. -/
theorem inner_heisenbergEvol_sub_eq_integral
    {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    {A dA commH₀A : ℝ → H →L[ℂ] H}
    (hA : ∀ τ, HasDerivAt A (dA τ) τ) (hdA_cont : Continuous dA)
    (hcomm_cont : Continuous commH₀A)
    (hcomm : ∀ τ (u v : H₀.domain),
      ⟪H₀ u, A τ (v : H)⟫_ℂ - ⟪(A τ).adjoint (u : H), H₀ v⟫_ℂ =
        ⟪(u : H), commH₀A τ (v : H)⟫_ℂ)
    (t s : ℝ) (x : H) :
    ⟪x, heisenbergEvol (interactionTimeDepPropagator H₀ hH₀ V hVs hVb) t s (A t) x⟫_ℂ -
        ⟪x, A s x⟫_ℂ =
      ∫ τ in s..t,
        ⟪x, heisenbergEvol (interactionTimeDepPropagator H₀ hH₀ V hVs hVb) τ s
          (dA τ + Complex.I • (commH₀A τ + (V τ ∘L A τ - A τ ∘L V τ))) x⟫_ℂ :=
  inner_heisenbergEvol_sub_eq_integral_polarized hH₀ hVs hVb hV_sa hA hdA_cont hcomm_cont hcomm
    t s x x

/-- **Loewner comparison corollary**: if
`dA τ + i (commH₀A τ + [V τ, A τ]) ≤ B τ` on `[s, t]` (`s ≤ t`), then the Heisenberg increment
is bounded in quadratic form by `∫ τ in s..t, Re ⟪x, heisenbergEvol U τ s (B τ) x⟫`. -/
theorem heisenbergEvol_sub_le_integral_bound
    {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    {A dA commH₀A B : ℝ → H →L[ℂ] H}
    (hA : ∀ τ, HasDerivAt A (dA τ) τ) (hdA_cont : Continuous dA)
    (hcomm_cont : Continuous commH₀A) (hB_cont : Continuous B)
    (hcomm : ∀ τ (u v : H₀.domain),
      ⟪H₀ u, A τ (v : H)⟫_ℂ - ⟪(A τ).adjoint (u : H), H₀ v⟫_ℂ =
        ⟪(u : H), commH₀A τ (v : H)⟫_ℂ)
    {s t : ℝ} (hst : s ≤ t)
    (hle : ∀ τ ∈ Icc s t, dA τ + Complex.I • (commH₀A τ + (V τ ∘L A τ - A τ ∘L V τ)) ≤ B τ)
    (x : H) :
    (⟪x, heisenbergEvol (interactionTimeDepPropagator H₀ hH₀ V hVs hVb) t s (A t) x⟫_ℂ).re -
        (⟪x, A s x⟫_ℂ).re ≤
      ∫ τ in s..t,
        (⟪x, heisenbergEvol (interactionTimeDepPropagator H₀ hH₀ V hVs hVb) τ s (B τ) x⟫_ℂ).re := by
  set U := interactionTimeDepPropagator H₀ hH₀ V hVs hVb
  let D : ℝ → H →L[ℂ] H := fun τ ↦
    dA τ + Complex.I • (commH₀A τ + (V τ ∘L A τ - A τ ∘L V τ))
  have hid := inner_heisenbergEvol_sub_eq_integral hH₀ hVs hVb hV_sa hA hdA_cont hcomm_cont hcomm
    t s x
  have hre_id := congrArg Complex.re hid
  have hcontD : Continuous (fun τ : ℝ ↦ ⟪x, heisenbergEvol U τ s (D τ) x⟫_ℂ) := by
    simp_rw [heisenbergEvol_apply, ContinuousLinearMap.adjoint_inner_right]
    exact ((continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb x).comp
      (continuous_id.prodMk continuous_const)).inner
      (continuous_heisenbergGenerator hVs hVb hA hdA_cont hcomm_cont
        (fun τ ↦ U τ s x)
        ((continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb x).comp
          (continuous_id.prodMk continuous_const)))
  have hcontB := continuous_heisenbergEvol_inner hH₀ hVs hVb hB_cont s x x
  have hreD : (∫ τ in s..t, ⟪x, heisenbergEvol U τ s (D τ) x⟫_ℂ).re =
      ∫ τ in s..t, (⟪x, heisenbergEvol U τ s (D τ) x⟫_ℂ).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hcontD.intervalIntegrable s t)).symm
  rw [Complex.sub_re, hreD] at hre_id
  rw [hre_id]
  refine intervalIntegral.integral_mono_on hst
    ((Complex.continuous_re.comp hcontD).intervalIntegrable s t)
    ((Complex.continuous_re.comp hcontB).intervalIntegrable s t) fun τ hτ ↦ ?_
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.1
    (heisenbergEvol_nonneg U τ s (sub_nonneg.2 (hle τ hτ)))
  have hpos_re := hpos.re_inner_nonneg_right x
  have hdiff_eq : heisenbergEvol U τ s (B τ - D τ) =
      heisenbergEvol U τ s (B τ) - heisenbergEvol U τ s (D τ) := by
    ext z; simp [heisenbergEvol_apply]
  rw [hdiff_eq, _root_.sub_apply, inner_sub_right, RCLike.re_to_complex,
    Complex.sub_re] at hpos_re
  linarith

end HeisenbergEvolution

end LinearPMap

end
