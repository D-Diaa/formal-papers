/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.FreeStone

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Interaction-Picture Potential and Strong Dyson Propagator

This module develops the interaction-picture potential `LinearPMap.interactionPotential` and
propagator `LinearPMap.interactionPropagator` for an arbitrary self-adjoint operator
`H₀ : H →ₗ.[ℂ] H` perturbed by a **strongly continuous and locally operator-norm bounded** family
`V : ℝ → H →L[ℂ] H`:
1. **Strong-potential utilities** (`LinearPMap.stronglyContinuous_of_continuous`,
   `LinearPMap.locallyNormBounded_of_continuous`, `LinearPMap.continuous_apply_of_strong`,
   `LinearPMap.localOpNormBound`, `LinearPMap.norm_le_localOpNormBound`).
2. **Interaction potential** (`LinearPMap.interactionPotential`): defines
   `V_I(τ) = U₀(-τ) ∘L V(τ) ∘L U₀(τ)`, preserving self-adjointness and operator norm and
   inheriting strong continuity.
3. **Strong Dyson series and interaction propagator** (`LinearPMap.dysonStrongTermFun`,
   `LinearPMap.dysonStrongTerm`, `LinearPMap.interactionPropagator`): builds the iterated Bochner
   Dyson terms and norm-convergent series `U_I(t, s)`, proving the forward/backward strong ODEs,
   Volterra–Dyson integral equation, Grönwall uniqueness, Chapman–Kolmogorov groupoid law,
   unitarity and adjoint reversal for self-adjoint `V`, and joint strong continuity.

## Main declarations

* **Strong-potential utilities:** `LinearPMap.stronglyContinuous_of_continuous`,
  `LinearPMap.locallyNormBounded_of_continuous`, `LinearPMap.continuous_apply_of_strong`,
  `LinearPMap.localOpNormBound`, `LinearPMap.norm_le_localOpNormBound`.
* **Interaction potential:** `LinearPMap.interactionPotential`,
  `LinearPMap.interactionPotential_def`, `LinearPMap.interactionPotential_apply`,
  `LinearPMap.isSelfAdjoint_interactionPotential`, `LinearPMap.norm_interactionPotential`,
  `LinearPMap.continuous_interactionPotential_comp`,
  `LinearPMap.continuous_interactionPotential_apply`.
* **Strong Dyson terms:** `LinearPMap.dysonStrongTermFun`,
  `LinearPMap.continuous_dysonStrongTermFun`, `LinearPMap.dysonStrongTermFun_add`,
  `LinearPMap.dysonStrongTermFun_smul`, `LinearPMap.norm_dysonStrongTermFun_le`,
  `LinearPMap.dysonStrongTerm`, `LinearPMap.dysonStrongTerm_apply`,
  `LinearPMap.dysonStrongTerm_zero`, `LinearPMap.dysonStrongTerm_succ_apply`,
  `LinearPMap.dysonStrongTerm_succ_self`, `LinearPMap.continuous_dysonStrongTerm_apply`,
  `LinearPMap.norm_dysonStrongTerm_le`, `LinearPMap.norm_dysonStrongTerm_opNorm_le`,
  `LinearPMap.summable_dysonStrongTerm`.
* **Interaction propagator:** `LinearPMap.interactionPropagator`,
  `LinearPMap.interactionPropagator_def`, `LinearPMap.interactionPropagator_apply`,
  `LinearPMap.interactionPropagator_self`,
  `LinearPMap.hasDerivAt_interactionPropagator_left_apply`,
  `LinearPMap.interactionPropagator_eq_one_sub_integral_apply`,
  `LinearPMap.eq_interactionPropagator_apply`, `LinearPMap.interactionPropagator_comp`,
  `LinearPMap.inner_interactionPropagator`, `LinearPMap.interactionPropagator_adjoint`,
  `LinearPMap.norm_interactionPropagator_apply`, `LinearPMap.norm_interactionPropagator_le_one`,
  `LinearPMap.continuous_interactionPropagator_apply`,
  `LinearPMap.hasDerivAt_interactionPropagator_right_apply`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap Interval

namespace LinearPMap

section StrongPotential

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A norm-continuous family `V : ℝ → H →L[ℂ] H` is strongly continuous. -/
theorem stronglyContinuous_of_continuous {V : ℝ → H →L[ℂ] H} (hV : Continuous V) :
    ∀ z : H, Continuous (fun τ ↦ V τ z) :=
  fun z ↦ (ContinuousLinearMap.apply ℂ H z).continuous.comp hV

/-- A norm-continuous family `V : ℝ → H →L[ℂ] H` is locally operator-norm bounded on every
compact interval `uIcc a b`. -/
theorem locallyNormBounded_of_continuous {V : ℝ → H →L[ℂ] H} (hV : Continuous V) :
    ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M :=
  fun _ _ ↦ isCompact_uIcc.exists_bound_of_continuousOn hV.continuousOn

/-- Joint strong evaluation continuity: if `V : ℝ → H →L[ℂ] H` is strongly continuous and
locally operator-norm bounded, and `f : X → ℝ`, `u : X → H` are continuous, then
`x ↦ V (f x) (u x)` is continuous. -/
theorem continuous_apply_of_strong {X : Type*} [TopologicalSpace X] {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    {f : X → ℝ} (hf : Continuous f) {u : X → H} (hu : Continuous u) :
    Continuous (fun x ↦ V (f x) (u x)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨M, hM⟩ := hVb (f x₀ - 1) (f x₀ + 1)
  have hmem : uIcc (f x₀ - 1) (f x₀ + 1) ∈ 𝓝 (f x₀) := by
    rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
  exact tendsto_clm_apply_of_norm_le
    (eventually_of_mem (hf.continuousAt.tendsto hmem) fun _ hx ↦ hM _ hx)
    ((hVs (u x₀)).continuousAt.comp (hf.continuousAt (x := x₀))) (hu.continuousAt (x := x₀))

/-- Uniform local operator-norm bound `max (sup_{τ ∈ uIcc s t} ‖V τ‖) 0`. -/
def localOpNormBound (V : ℝ → H →L[ℂ] H) (t s : ℝ) : ℝ :=
  max (sSup ((fun τ : ℝ ↦ ‖V τ‖) '' uIcc s t)) 0

/-- Operator-norm bound on `uIcc s t` by `localOpNormBound V t s`. -/
theorem norm_le_localOpNormBound {V : ℝ → H →L[ℂ] H}
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) :
    ∀ τ ∈ uIcc s t, ‖V τ‖ ≤ localOpNormBound V t s := fun τ hτ ↦ by
  obtain ⟨M, hM⟩ := hVb s t
  exact le_max_of_le_left <| le_csSup ⟨M, by rintro _ ⟨r, hr, rfl⟩; exact hM r hr⟩ ⟨τ, hτ, rfl⟩

private lemma exists_bound_Icc_of_hVb {V : ℝ → H →L[ℂ] H}
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc (-R) R, ‖V τ‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hVb (-R) R
  refine ⟨max M₀ 0, le_max_right _ _, fun τ hτ ↦ ?_⟩
  rw [← uIcc_of_le (by linarith : -R ≤ R)] at hτ
  exact (hM₀ τ hτ).trans (le_max_left _ _)

end StrongPotential

section InteractionDyson

open intervalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Time-dependent interaction-picture potential `V_I(τ) = U₀(-τ) ∘L V(τ) ∘L U₀(τ)`. -/
def interactionPotential (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (V : ℝ → H →L[ℂ] H)
    (τ : ℝ) : H →L[ℂ] H :=
  freePropagator H₀ hH₀ (-τ) ∘L V τ ∘L freePropagator H₀ hH₀ τ

theorem interactionPotential_def (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (τ : ℝ) :
    interactionPotential H₀ hH₀ V τ =
      freePropagator H₀ hH₀ (-τ) ∘L V τ ∘L freePropagator H₀ hH₀ τ := rfl

theorem interactionPotential_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (τ : ℝ) (x : H) :
    interactionPotential H₀ hH₀ V τ x =
      freePropagator H₀ hH₀ (-τ) (V τ (freePropagator H₀ hH₀ τ x)) := rfl

/-- Self-adjointness of `interactionPotential H₀ hH₀ V τ` when `V τ` is self-adjoint. -/
theorem isSelfAdjoint_interactionPotential (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} {τ : ℝ} (hV_sa : _root_.IsSelfAdjoint (V τ)) :
    _root_.IsSelfAdjoint (interactionPotential H₀ hH₀ V τ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', interactionPotential_def,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, freePropagator_adjoint,
    freePropagator_adjoint, neg_neg, ContinuousLinearMap.isSelfAdjoint_iff'.1 hV_sa,
    ContinuousLinearMap.comp_assoc]

/-- Isometric invariance of operator norm for `interactionPotential`. -/
theorem norm_interactionPotential (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (τ : ℝ) : ‖interactionPotential H₀ hH₀ V τ‖ = ‖V τ‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_)
  · rw [interactionPotential_apply, norm_freePropagator_apply]
    exact (V τ).le_opNorm_of_le (norm_freePropagator_apply H₀ hH₀ τ x).le
  · have hy : V τ y = freePropagator H₀ hH₀ τ
        (interactionPotential H₀ hH₀ V τ (freePropagator H₀ hH₀ (-τ) y)) := by
      simp [interactionPotential_apply, ← freePropagator_add_apply]
    conv_lhs => rw [hy, norm_freePropagator_apply]
    exact (interactionPotential H₀ hH₀ V τ).le_opNorm_of_le
      (norm_freePropagator_apply H₀ hH₀ (-τ) y).le

/-- Joint strong continuity of `x ↦ interactionPotential H₀ hH₀ V (f x) (u x)` for strongly
continuous, locally norm-bounded `V`. -/
theorem continuous_interactionPotential_comp {X : Type*} [TopologicalSpace X]
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    {f : X → ℝ} (hf : Continuous f) {u : X → H} (hu : Continuous u) :
    Continuous (fun x ↦ interactionPotential H₀ hH₀ V (f x) (u x)) := by
  have h1 : Continuous (fun x ↦ freePropagator H₀ hH₀ (f x) (u x)) :=
    continuous_iff_continuousAt.2 fun x₀ ↦
      tendsto_freePropagator_apply H₀ hH₀ (hf.continuousAt (x := x₀)) (hu.continuousAt (x := x₀))
  have h2 := continuous_apply_of_strong hVs hVb hf h1
  exact continuous_iff_continuousAt.2 fun x₀ ↦
    tendsto_freePropagator_apply H₀ hH₀ (hf.continuousAt (x := x₀)).neg (h2.continuousAt (x := x₀))

/-- Strong continuity of `τ ↦ interactionPotential H₀ hH₀ V τ x`. -/
theorem continuous_interactionPotential_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (x : H) :
    Continuous (fun τ : ℝ ↦ interactionPotential H₀ hH₀ V τ x) :=
  continuous_interactionPotential_comp H₀ hH₀ hVs hVb continuous_id continuous_const

/-- Raw pointwise strong Dyson terms before packaging as bounded operators. -/
def dysonStrongTermFun (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) : ℕ → ℝ → ℝ → H → H
  | 0, _, _, x => x
  | k + 1, t, s, x => (-Complex.I) • ∫ τ in s..t,
      interactionPotential H₀ hH₀ V τ (dysonStrongTermFun H₀ hH₀ V k τ s x)

/-- Joint strong continuity of `(t, s) ↦ dysonStrongTermFun H₀ hH₀ V k t s x`. -/
theorem continuous_dysonStrongTermFun (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (k : ℕ) (x : H) :
    Continuous (fun p : ℝ × ℝ ↦ dysonStrongTermFun H₀ hH₀ V k p.1 p.2 x) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hg : Continuous (Function.uncurry fun s τ ↦
        interactionPotential H₀ hH₀ V τ (dysonStrongTermFun H₀ hH₀ V k τ s x)) :=
      continuous_interactionPotential_comp H₀ hH₀ hVs hVb continuous_snd
        (ih.comp (continuous_snd.prodMk continuous_fst))
    exact continuous_const.smul (continuous_intervalIntegral_endpoints
      (fun p : ℝ × ℝ ↦ fun τ ↦ interactionPotential H₀ hH₀ V τ
        (dysonStrongTermFun H₀ hH₀ V k τ p.2 x))
      (hg.comp (continuous_fst.snd.prodMk continuous_snd)) continuous_snd continuous_fst)

/-- Additivity of `dysonStrongTermFun H₀ hH₀ V k t s` in the vector argument. -/
theorem dysonStrongTermFun_add (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (k : ℕ) (t s : ℝ) (x y : H) :
    dysonStrongTermFun H₀ hH₀ V k t s (x + y) =
      dysonStrongTermFun H₀ hH₀ V k t s x + dysonStrongTermFun H₀ hH₀ V k t s y := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have hcont (z : H) : Continuous (fun τ ↦
        interactionPotential H₀ hH₀ V τ (dysonStrongTermFun H₀ hH₀ V k τ s z)) :=
      continuous_interactionPotential_comp H₀ hH₀ hVs hVb continuous_id
        ((continuous_dysonStrongTermFun H₀ hH₀ hVs hVb k z).comp
          (continuous_id.prodMk continuous_const))
    change (-Complex.I) • ∫ τ in s..t, interactionPotential H₀ hH₀ V τ
        (dysonStrongTermFun H₀ hH₀ V k τ s (x + y)) = _
    simp_rw [ih, ContinuousLinearMap.map_add]
    rw [intervalIntegral.integral_add ((hcont x).intervalIntegrable s t)
      ((hcont y).intervalIntegrable s t), smul_add]; rfl

/-- Complex homogeneity of `dysonStrongTermFun H₀ hH₀ V k t s`. -/
theorem dysonStrongTermFun_smul (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (k : ℕ) (t s : ℝ) (c : ℂ) (x : H) :
    dysonStrongTermFun H₀ hH₀ V k t s (c • x) = c • dysonStrongTermFun H₀ hH₀ V k t s x := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    change (-Complex.I) • ∫ τ in s..t, interactionPotential H₀ hH₀ V τ
        (dysonStrongTermFun H₀ hH₀ V k τ s (c • x)) = _
    simp_rw [ih, ContinuousLinearMap.map_smul]; rw [intervalIntegral.integral_smul, smul_comm]; rfl

/-- Factorial norm bound on `dysonStrongTermFun` over `uIcc s t₀`. -/
theorem norm_dysonStrongTermFun_le (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} {s t₀ M : ℝ} (hM : ∀ τ ∈ uIcc s t₀, ‖V τ‖ ≤ M)
    (k : ℕ) {t : ℝ} (ht : t ∈ uIcc s t₀) (x : H) :
    ‖dysonStrongTermFun H₀ hH₀ V k t s x‖ ≤ (M ^ k * |t - s| ^ k / (k.factorial : ℝ)) * ‖x‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg (V s)).trans (hM s left_mem_uIcc)
  induction k generalizing t with
  | zero => simp [dysonStrongTermFun]
  | succ k ih =>
    change ‖(-Complex.I) • ∫ τ in s..t, interactionPotential H₀ hH₀ V τ
        (dysonStrongTermFun H₀ hH₀ V k τ s x)‖ ≤ _
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    set K : ℝ := M ^ (k + 1) * ‖x‖ / (k.factorial : ℝ)
    have hbd : ∀ τ ∈ Ι s t, ‖interactionPotential H₀ hH₀ V τ
        (dysonStrongTermFun H₀ hH₀ V k τ s x)‖ ≤ K * |τ - s| ^ k := fun τ hτ ↦ by
      have hτ_u : τ ∈ uIcc s t₀ := uIcc_subset_uIcc left_mem_uIcc ht (Set.uIoc_subset_uIcc hτ)
      calc ‖interactionPotential H₀ hH₀ V τ (dysonStrongTermFun H₀ hH₀ V k τ s x)‖
          ≤ ‖interactionPotential H₀ hH₀ V τ‖ * ‖dysonStrongTermFun H₀ hH₀ V k τ s x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ((M ^ k * |τ - s| ^ k / (k.factorial : ℝ)) * ‖x‖) := by
            refine mul_le_mul ?_ (ih hτ_u) (norm_nonneg _) hM0
            rw [norm_interactionPotential]; exact hM τ hτ_u
        _ = K * |τ - s| ^ k := by dsimp only [K]; ring
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc hbd)
      ((by fun_prop : Continuous fun τ ↦ K * |τ - s| ^ k).intervalIntegrable s t)).trans_eq ?_
    have hint : |∫ τ in s..t, |τ - s| ^ k| = |t - s| ^ (k + 1) / (k + 1) := by
      rw [intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc,
        abs_of_nonneg (by positivity)]
    rw [intervalIntegral.integral_const_mul, abs_mul, hint, abs_of_nonneg (by positivity),
      Nat.factorial_succ]
    dsimp only [K]; push_cast; field_simp

/-- The `k`-th strong Dyson series term for `interactionPotential H₀ hH₀ V`, packaged as a bounded
operator `H →L[ℂ] H`. -/
def dysonStrongTerm (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (k : ℕ) (t s : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := dysonStrongTermFun H₀ hH₀ V k t s
      map_add' := fun x y ↦ dysonStrongTermFun_add H₀ hH₀ hVs hVb k t s x y
      map_smul' := fun c x ↦ dysonStrongTermFun_smul H₀ hH₀ V k t s c x }
    (localOpNormBound V t s ^ k * |t - s| ^ k / (k.factorial : ℝ))
    fun x ↦ norm_dysonStrongTermFun_le H₀ hH₀ (norm_le_localOpNormBound hVb t s) k right_mem_uIcc x

theorem dysonStrongTerm_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (V : ℝ → H →L[ℂ] H)
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (k : ℕ) (t s : ℝ) (x : H) :
    dysonStrongTerm H₀ hH₀ V hVs hVb k t s x = dysonStrongTermFun H₀ hH₀ V k t s x :=
  LinearMap.mkContinuous_apply _ _ _ x

@[simp] theorem dysonStrongTerm_zero (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) :
    dysonStrongTerm H₀ hH₀ V hVs hVb 0 t s = 1 := by
  ext x; simp [dysonStrongTerm_apply, dysonStrongTermFun]

theorem dysonStrongTerm_succ_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (k : ℕ) (t s : ℝ) (x : H) :
    dysonStrongTerm H₀ hH₀ V hVs hVb (k + 1) t s x = (-Complex.I) • ∫ τ in s..t,
      interactionPotential H₀ hH₀ V τ (dysonStrongTerm H₀ hH₀ V hVs hVb k τ s x) := by
  simp [dysonStrongTerm_apply, dysonStrongTermFun]

@[simp] theorem dysonStrongTerm_succ_self (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (k : ℕ) (s : ℝ) :
    dysonStrongTerm H₀ hH₀ V hVs hVb (k + 1) s s = 0 := by
  ext x; simp [dysonStrongTerm_succ_apply]

/-- Joint strong continuity of `(t, s) ↦ dysonStrongTerm H₀ hH₀ V hVs hVb k t s x`. -/
theorem continuous_dysonStrongTerm_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (k : ℕ) (x : H) :
    Continuous (fun p : ℝ × ℝ ↦ dysonStrongTerm H₀ hH₀ V hVs hVb k p.1 p.2 x) := by
  simp_rw [dysonStrongTerm_apply]; exact continuous_dysonStrongTermFun H₀ hH₀ hVs hVb k x

/-- Factorial bound on the `k`-th strong Dyson term over compact `uIcc s t₀`. -/
theorem norm_dysonStrongTerm_le (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) {s t₀ M : ℝ}
    (hM : ∀ τ ∈ uIcc s t₀, ‖V τ‖ ≤ M) (k : ℕ) {t : ℝ} (ht : t ∈ uIcc s t₀) (x : H) :
    ‖dysonStrongTerm H₀ hH₀ V hVs hVb k t s x‖ ≤
      (M ^ k * |t - s| ^ k / (k.factorial : ℝ)) * ‖x‖ := by
  rw [dysonStrongTerm_apply]; exact norm_dysonStrongTermFun_le H₀ hH₀ hM k ht x

/-- Operator-norm factorial bound on `dysonStrongTerm` over `uIcc s t₀`. -/
theorem norm_dysonStrongTerm_opNorm_le (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) {s t₀ M : ℝ}
    (hM : ∀ τ ∈ uIcc s t₀, ‖V τ‖ ≤ M) (k : ℕ) {t : ℝ} (ht : t ∈ uIcc s t₀) :
    ‖dysonStrongTerm H₀ hH₀ V hVs hVb k t s‖ ≤ M ^ k * |t - s| ^ k / (k.factorial : ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg (V s)).trans (hM s left_mem_uIcc)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    norm_dysonStrongTerm_le H₀ hH₀ V hVs hVb hM k ht x

/-- Operator-norm summability of the strong Dyson series. -/
theorem summable_dysonStrongTerm (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) :
    Summable (fun k : ℕ ↦ dysonStrongTerm H₀ hH₀ V hVs hVb k t s) :=
  (Real.summable_pow_div_factorial (localOpNormBound V t s * |t - s|)).of_norm_bounded fun k ↦ by
    rw [mul_pow]
    exact norm_dysonStrongTerm_opNorm_le H₀ hH₀ V hVs hVb
      (norm_le_localOpNormBound hVb t s) k right_mem_uIcc

/-- The interaction-picture propagator `U_I(t, s) : H →L[ℂ] H`, defined as the norm-convergent
strong Dyson series `∑' k, dysonStrongTerm H₀ hH₀ V hVs hVb k t s`. -/
def interactionPropagator (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) : H →L[ℂ] H :=
  ∑' k : ℕ, dysonStrongTerm H₀ hH₀ V hVs hVb k t s

theorem interactionPropagator_def (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (V : ℝ → H →L[ℂ] H)
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) :
    interactionPropagator H₀ hH₀ V hVs hVb t s =
      ∑' k : ℕ, dysonStrongTerm H₀ hH₀ V hVs hVb k t s := rfl

theorem interactionPropagator_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (V : ℝ → H →L[ℂ] H)
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) (x : H) :
    interactionPropagator H₀ hH₀ V hVs hVb t s x =
      ∑' k : ℕ, dysonStrongTerm H₀ hH₀ V hVs hVb k t s x :=
  (ContinuousLinearMap.apply ℂ H x).map_tsum (summable_dysonStrongTerm H₀ hH₀ V hVs hVb t s)

@[simp] theorem interactionPropagator_self (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (V : ℝ → H →L[ℂ] H) (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (s : ℝ) :
    interactionPropagator H₀ hH₀ V hVs hVb s s = 1 := by
  rw [interactionPropagator_def, tsum_eq_single 0 fun k hk ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact dysonStrongTerm_succ_self H₀ hH₀ V hVs hVb k s]
  exact dysonStrongTerm_zero H₀ hH₀ V hVs hVb s s

private lemma hasDerivAt_dysonStrongTerm_succ (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (k : ℕ) (s τ : ℝ) (x : H) :
    HasDerivAt (fun r ↦ dysonStrongTerm H₀ hH₀ V hVs hVb (k + 1) r s x)
      ((-Complex.I) • interactionPotential H₀ hH₀ V τ
        (dysonStrongTerm H₀ hH₀ V hVs hVb k τ s x)) τ := by
  have hcont : Continuous (fun r ↦
      interactionPotential H₀ hH₀ V r (dysonStrongTerm H₀ hH₀ V hVs hVb k r s x)) :=
    continuous_interactionPotential_comp H₀ hH₀ hVs hVb continuous_id
      ((continuous_dysonStrongTerm_apply H₀ hH₀ V hVs hVb k x).comp
        (continuous_id.prodMk continuous_const))
  exact (((hcont.integral_hasStrictDerivAt s τ).hasDerivAt).const_smul
    (-Complex.I)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦
      (dysonStrongTerm_succ_apply H₀ hH₀ V hVs hVb k r s x).symm)

private lemma summable_dysonStrongTerm_ball_bound (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    {s R M : ℝ} (hR : |s| ≤ R) (hM0 : 0 ≤ M) (hM : ∀ r ∈ Icc (-R) R, ‖V r‖ ≤ M) (x : H) :
    Summable (fun k : ℕ ↦ M * (M ^ k * (2 * R) ^ k / (k.factorial : ℝ)) * ‖x‖) ∧
      ∀ (k : ℕ) (τ : ℝ), τ ∈ Metric.ball (0 : ℝ) R →
        ‖(-Complex.I) • interactionPotential H₀ hH₀ V τ
            (dysonStrongTerm H₀ hH₀ V hVs hVb k τ s x)‖ ≤
          M * (M ^ k * (2 * R) ^ k / (k.factorial : ℝ)) * ‖x‖ := by
  have hs_mem : s ∈ Icc (-R) R := abs_le.1 hR
  have hsum : Summable (fun k : ℕ ↦ M * (M ^ k * (2 * R) ^ k / (k.factorial : ℝ)) * ‖x‖) := by
    rw [show (fun k : ℕ ↦ M * (M ^ k * (2 * R) ^ k / (k.factorial : ℝ)) * ‖x‖) =
        fun k ↦ (M * ‖x‖) * ((M * (2 * R)) ^ k / (k.factorial : ℝ)) from
      funext fun k ↦ by rw [mul_pow]; ring]
    exact (Real.summable_pow_div_factorial (M * (2 * R))).mul_left (M * ‖x‖)
  refine ⟨hsum, fun k τ hτ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
  have hτs : |τ - s| ≤ 2 * R := (abs_sub τ s).trans (by linarith [hτ.le, abs_le.2 hs_mem])
  have hTτ : ‖dysonStrongTerm H₀ hH₀ V hVs hVb k τ s x‖ ≤
      (M ^ k * (2 * R) ^ k / (k.factorial : ℝ)) * ‖x‖ :=
    (norm_dysonStrongTerm_le H₀ hH₀ V hVs hVb (fun r hr ↦
      hM r (uIcc_subset_Icc hs_mem (abs_le.1 hτ.le) hr)) k right_mem_uIcc x).trans (by gcongr)
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
    (by rw [norm_interactionPotential]; exact hM τ (abs_le.1 hτ.le))
    hTτ (norm_nonneg _) hM0)).trans_eq (by ring)

private lemma tsum_dysonStrongTerm_deriv_eq (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) (x : H) :
    ((fun τ : ℝ ↦ interactionPropagator H₀ hH₀ V hVs hVb τ s x) =
      fun τ ↦ x + ∑' k : ℕ, dysonStrongTerm H₀ hH₀ V hVs hVb (k + 1) τ s x) ∧
    (∑' k : ℕ, (-Complex.I) • interactionPotential H₀ hH₀ V t
        (dysonStrongTerm H₀ hH₀ V hVs hVb k t s x) =
      -Complex.I • interactionPotential H₀ hH₀ V t
        (interactionPropagator H₀ hH₀ V hVs hVb t s x)) := by
  refine ⟨funext fun τ ↦ ?_, ?_⟩
  · rw [interactionPropagator_apply]
    simpa [dysonStrongTerm_zero, one_apply_eq_self] using
      ((ContinuousLinearMap.apply ℂ H x).summable
        (summable_dysonStrongTerm H₀ hH₀ V hVs hVb τ s)).tsum_eq_zero_add
  · let T : H →L[ℂ] H := (-Complex.I) • interactionPotential H₀ hH₀ V t
    simpa [T, interactionPropagator_apply] using
      (T.map_tsum ((ContinuousLinearMap.apply ℂ H x).summable
        (summable_dysonStrongTerm H₀ hH₀ V hVs hVb t s))).symm

/-- Forward strong derivative of the interaction propagator:
`d/dτ (U_I(τ, s) x) = -i V_I(t) (U_I(t, s) x)` at `τ = t`. -/
theorem hasDerivAt_interactionPropagator_left_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) (x : H) :
    HasDerivAt (fun τ : ℝ ↦ interactionPropagator H₀ hH₀ V hVs hVb τ s x)
      (-Complex.I • interactionPotential H₀ hH₀ V t
        (interactionPropagator H₀ hH₀ V hVs hVb t s x)) t := by
  set R : ℝ := max |s| |t| + 1
  obtain ⟨M, hM0, hM⟩ := exists_bound_Icc_of_hVb hVb (by positivity : 0 ≤ R)
  obtain ⟨hu, hbound⟩ := summable_dysonStrongTerm_ball_bound H₀ hH₀ hVs hVb
    (le_trans (le_max_left _ _) (by linarith)) hM0 hM x
  have ht_ball : t ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (le_max_right _ _) (by linarith)
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun k τ _ ↦ hasDerivAt_dysonStrongTerm_succ H₀ hH₀ hVs hVb k s τ x) hbound ht_ball
    ((summable_nat_add_iff 1).2 <| (ContinuousLinearMap.apply ℂ H x).summable
      (summable_dysonStrongTerm H₀ hH₀ V hVs hVb t s)) ht_ball
  obtain ⟨hsplit, hrhs⟩ := tsum_dysonStrongTerm_deriv_eq H₀ hH₀ hVs hVb t s x
  rw [hsplit]
  exact (htsum.const_add x).congr_deriv hrhs

/-- Volterra–Dyson integral equation for `interactionPropagator`. -/
theorem interactionPropagator_eq_one_sub_integral_apply (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) {V : ℝ → H →L[ℂ] H}
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) (x : H) :
    interactionPropagator H₀ hH₀ V hVs hVb t s x = x - Complex.I • ∫ τ in s..t,
      interactionPotential H₀ hH₀ V τ (interactionPropagator H₀ hH₀ V hVs hVb τ s x) := by
  have hderiv (τ : ℝ) := hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb τ s x
  have hcont : Continuous (fun τ ↦ (-Complex.I) • interactionPotential H₀ hH₀ V τ
      (interactionPropagator H₀ hH₀ V hVs hVb τ s x)) :=
    continuous_const.smul (continuous_interactionPotential_comp H₀ hH₀ hVs hVb continuous_id
      (continuous_iff_continuousAt.2 fun τ ↦ (hderiv τ).continuousAt))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
    (hcont.intervalIntegrable s t)
  rw [interactionPropagator_self, one_apply_eq_self, intervalIntegral.integral_smul] at hint
  exact (eq_add_of_sub_eq hint.symm).trans (by rw [add_comm, neg_smul, ← sub_eq_add_neg])

/-- **Grönwall uniqueness for `x'(t) = -i V_I(t) x(t)`**: every solution of the interaction-picture
ODE equals `U_I(t, s) (ψ s)`. -/
theorem eq_interactionPropagator_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) {ψ : ℝ → H}
    (hψ : ∀ t, HasDerivAt ψ ((-Complex.I) • interactionPotential H₀ hH₀ V t (ψ t)) t)
    (t s : ℝ) : ψ t = interactionPropagator H₀ hH₀ V hVs hVb t s (ψ s) := by
  let φ : ℝ → H := fun τ ↦ ψ τ - interactionPropagator H₀ hH₀ V hVs hVb τ s (ψ s)
  have hφ_deriv (τ : ℝ) :
      HasDerivAt φ ((-Complex.I) • interactionPotential H₀ hH₀ V τ (φ τ)) τ :=
    ((hψ τ).sub (hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb τ s (ψ s))).congr_deriv
      (by simp only [φ, ContinuousLinearMap.map_sub, smul_sub])
  obtain ⟨M, hM⟩ := hVb (min s t) (max s t)
  have hbd : ∀ τ ∈ Icc (min s t) (max s t),
      ‖(-Complex.I) • interactionPotential H₀ hH₀ V τ (φ τ)‖ ≤ M * ‖φ τ‖ := fun τ hτ ↦ by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_interactionPotential, ← uIcc_of_le (min_le_max : min s t ≤ max s t)] at *
    exact mul_le_mul_of_nonneg_right (hM τ hτ) (norm_nonneg _)
  exact sub_eq_zero.1 <| TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (fun τ _ ↦ (hφ_deriv τ).hasDerivWithinAt) hbd ⟨min_le_left s t, le_max_left s t⟩
    (by simp [φ]) t ⟨min_le_right s t, le_max_right s t⟩

/-- Chapman–Kolmogorov groupoid law for `interactionPropagator`. -/
theorem interactionPropagator_comp (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (V : ℝ → H →L[ℂ] H)
    (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t r s : ℝ) :
    interactionPropagator H₀ hH₀ V hVs hVb t r ∘L interactionPropagator H₀ hH₀ V hVs hVb r s =
      interactionPropagator H₀ hH₀ V hVs hVb t s :=
  ContinuousLinearMap.ext fun x ↦ (eq_interactionPropagator_apply H₀ hH₀ hVs hVb
    (fun τ ↦ hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb τ s x) t r).symm

/-- Inner-product preservation (unitarity) for `interactionPropagator`. -/
theorem inner_interactionPropagator (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) (t s : ℝ) (x y : H) :
    ⟪interactionPropagator H₀ hH₀ V hVs hVb t s x,
      interactionPropagator H₀ hH₀ V hVs hVb t s y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let φ : ℝ → ℂ := fun τ ↦
    ⟪interactionPropagator H₀ hH₀ V hVs hVb τ s x,
      interactionPropagator H₀ hH₀ V hVs hVb τ s y⟫_ℂ
  have hderiv (τ : ℝ) : HasDerivAt φ 0 τ := by
    refine ((hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb τ s x).inner ℂ
      (hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb τ s y)).congr_deriv ?_
    have hsym := ContinuousLinearMap.adjoint_inner_right (interactionPotential H₀ hH₀ V τ)
      (interactionPropagator H₀ hH₀ V hVs hVb τ s x)
      (interactionPropagator H₀ hH₀ V hVs hVb τ s y)
    rw [ContinuousLinearMap.isSelfAdjoint_iff'.1
      (isSelfAdjoint_interactionPotential H₀ hH₀ (hV_sa τ))] at hsym
    simp only [inner_smul_left, inner_smul_right, _root_.map_neg, Complex.conj_I, neg_neg, hsym]
    ring
  simpa [φ] using is_const_of_deriv_eq_zero (fun τ ↦ (hderiv τ).differentiableAt)
    (fun τ ↦ (hderiv τ).deriv) t s

/-- Adjoint reversal `(U_I t s)† = U_I s t` for `interactionPropagator`. -/
theorem interactionPropagator_adjoint (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) (t s : ℝ) :
    (interactionPropagator H₀ hH₀ V hVs hVb t s).adjoint =
      interactionPropagator H₀ hH₀ V hVs hVb s t := by
  ext x; refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  calc ⟪x, interactionPropagator H₀ hH₀ V hVs hVb t s y⟫_ℂ
      = ⟪interactionPropagator H₀ hH₀ V hVs hVb t s (interactionPropagator H₀ hH₀ V hVs hVb s t x),
          interactionPropagator H₀ hH₀ V hVs hVb t s y⟫_ℂ := by
        rw [← ContinuousLinearMap.comp_apply, interactionPropagator_comp,
          interactionPropagator_self, one_apply_eq_self]
    _ = ⟪interactionPropagator H₀ hH₀ V hVs hVb s t x, y⟫_ℂ :=
        inner_interactionPropagator H₀ hH₀ hVs hVb hV_sa t s _ y

@[simp] theorem norm_interactionPropagator_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) (t s : ℝ) (x : H) :
    ‖interactionPropagator H₀ hH₀ V hVs hVb t s x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hin := congrArg Complex.re (inner_interactionPropagator H₀ hH₀ hVs hVb hV_sa t s x x)
  rwa [← RCLike.re_to_complex, inner_self_eq_norm_sq, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq] at hin

/-- Uniform operator-norm bound `‖U_I(t, s)‖ ≤ 1` when each `V(τ)` is self-adjoint. -/
theorem norm_interactionPropagator_le_one (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ)) (t s : ℝ) :
    ‖interactionPropagator H₀ hH₀ V hVs hVb t s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_interactionPropagator_apply H₀ hH₀ hVs hVb hV_sa]

/-- Joint strong continuity of `(t, s) ↦ U_I(t, s) x` on `ℝ × ℝ`. -/
theorem continuous_interactionPropagator_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (x : H) :
    Continuous (fun p : ℝ × ℝ ↦ interactionPropagator H₀ hH₀ V hVs hVb p.1 p.2 x) := by
  rw [continuous_iff_continuousAt]; intro ⟨t₀, s₀⟩
  set R : ℝ := max |t₀| |s₀| + 1
  obtain ⟨M, _, hM⟩ := exists_bound_Icc_of_hVb hVb (by positivity : 0 ≤ R)
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hK_nhds : K ∈ 𝓝 (t₀, s₀) := prod_mem_nhds
    (Icc_mem_nhds (by linarith [neg_abs_le t₀, le_max_left |t₀| |s₀|])
      (by linarith [le_abs_self t₀, le_max_left |t₀| |s₀|]))
    (Icc_mem_nhds (by linarith [neg_abs_le s₀, le_max_right |t₀| |s₀|])
      (by linarith [le_abs_self s₀, le_max_right |t₀| |s₀|]))
  let u : ℕ → ℝ := fun k ↦ (M ^ k * (2 * R) ^ k / (k.factorial : ℝ)) * ‖x‖
  have hu : Summable u := by
    simpa [u, mul_pow] using (Real.summable_pow_div_factorial (M * (2 * R))).mul_right ‖x‖
  have hbound (k : ℕ) (p : ℝ × ℝ) (hp : p ∈ K) :
      ‖dysonStrongTerm H₀ hH₀ V hVs hVb k p.1 p.2 x‖ ≤ u k := by
    have hts : |p.1 - p.2| ≤ 2 * R := abs_le.2 ⟨by linarith [hp.1.1, hp.2.2],
      by linarith [hp.1.2, hp.2.1]⟩
    refine (norm_dysonStrongTerm_le H₀ hH₀ V hVs hVb
      (fun τ hτ ↦ hM τ (uIcc_subset_Icc hp.2 hp.1 hτ)) k right_mem_uIcc x).trans ?_
    dsimp only [u]; gcongr
  have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦
      ∑' k : ℕ, dysonStrongTerm H₀ hH₀ V hVs hVb k p.1 p.2 x) K :=
    continuousOn_tsum
      (fun k ↦ (continuous_dysonStrongTerm_apply H₀ hH₀ V hVs hVb k x).continuousOn) hu hbound
  exact (hcont_on.continuousAt hK_nhds).congr (Eventually.of_forall fun p ↦
    (interactionPropagator_apply H₀ hH₀ V hVs hVb p.1 p.2 x).symm)

private lemma norm_interactionPropagator_le_of_bound (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    {t s M : ℝ} (hM : ∀ τ ∈ uIcc s t, ‖V τ‖ ≤ M) :
    ‖interactionPropagator H₀ hH₀ V hVs hVb t s‖ ≤ Real.exp (M * |t - s|) := by
  rw [interactionPropagator_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_of_norm_bounded (Real.summable_pow_div_factorial (M * |t - s|)).hasSum fun k ↦ ?_
  rw [mul_pow]; exact norm_dysonStrongTerm_opNorm_le H₀ hH₀ V hVs hVb hM k right_mem_uIcc

/-- Backward strong derivative of `interactionPropagator`:
`d/dσ (U_I(t, σ) x) = i U_I(t, s) (V_I(s) x)` at `σ = s`. -/
theorem hasDerivAt_interactionPropagator_right_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M) (t s : ℝ) (x : H) :
    HasDerivAt (fun σ : ℝ ↦ interactionPropagator H₀ hH₀ V hVs hVb t σ x)
      (Complex.I • interactionPropagator H₀ hH₀ V hVs hVb t s
        (interactionPotential H₀ hH₀ V s x)) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun σ : ℝ ↦
      ((σ - s)⁻¹ : ℝ) • (interactionPropagator H₀ hH₀ V hVs hVb σ s x - x)) (𝓝[≠] s)
      (𝓝 (-(Complex.I • interactionPotential H₀ hH₀ V s x))) := by
    have hd := hasDerivAt_iff_tendsto_slope.1
      (hasDerivAt_interactionPropagator_left_apply H₀ hH₀ hVs hVb s s x)
    rw [neg_smul, interactionPropagator_self, one_apply_eq_self] at hd
    exact hd.congr fun σ ↦ by
      simp only [slope_def_module, interactionPropagator_self, one_apply_eq_self]
  set R : ℝ := max |t| (|s| + 1) + 1
  obtain ⟨M, hM0, hM⟩ := exists_bound_Icc_of_hVb hVb (by positivity : 0 ≤ R)
  have hbd : ∀ᶠ σ in 𝓝[≠] s,
      ‖interactionPropagator H₀ hH₀ V hVs hVb t σ‖ ≤ Real.exp (M * (2 * R)) := by
    refine Filter.Eventually.mono (nhdsWithin_le_nhds (Metric.ball_mem_nhds s one_pos))
      fun σ hσ ↦ ?_
    rw [Real.dist_eq] at hσ
    have hσ_abs : |σ| ≤ R := by
      have := abs_add_le (σ - s) s; simp only [sub_add_cancel] at this
      linarith [le_max_right |t| (|s| + 1)]
    have ht_abs : |t| ≤ R := le_trans (le_max_left _ _) (by linarith)
    exact (norm_interactionPropagator_le_of_bound H₀ hH₀ hVs hVb (fun τ hτ ↦
      hM τ (uIcc_subset_Icc (abs_le.1 hσ_abs) (abs_le.1 ht_abs) hτ))).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        ((abs_sub t σ).trans (by linarith [ht_abs, hσ_abs])) hM0))
  have h2 := (tendsto_clm_apply_of_norm_le hbd
    (((continuous_interactionPropagator_apply H₀ hH₀ hVs hVb _).comp
      (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) h1).neg
  rw [ContinuousLinearMap.map_neg, neg_neg, ContinuousLinearMap.map_smul] at h2
  refine h2.congr fun σ ↦ ?_
  simp only [slope_def_module]
  rw [LinearMapClass.map_smul_of_tower, ← smul_neg, ← ContinuousLinearMap.map_neg, neg_sub,
    ContinuousLinearMap.map_sub, ← ContinuousLinearMap.comp_apply, interactionPropagator_comp]

end InteractionDyson

end LinearPMap
