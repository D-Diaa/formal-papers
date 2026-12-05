/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Riemannian Contraction and Perturbation Robustness

Differential Lyapunov contraction theory in time- and state-dependent Riemannian metrics on
`EuclideanSpace ℝ (Fin m)`, following Lohmiller and Slotine (1998, Section 3.7), Wang and Slotine
(2005), and Del Vecchio and Slotine (2012). All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The perturbation-bound theorems are formulated with an explicit `C²` homotopy `γ` in `S` connecting
the nominal and perturbed trajectories and a directional variation hypothesis `hM_var` requiring
`∂_x M` along the disturbance to be negative semidefinite on `S` (automatically satisfied for
state-independent metrics).

## Main definitions

- `Dynamics.metricForm`, `Dynamics.metricNormSq`: bilinear form `(u, v) ↦ uᵀ M v` and quadratic
  form `v ↦ vᵀ M v` induced by a real `m × m` matrix `M`.
- `Dynamics.orbitalMatrixDeriv`: orbital derivative
  `Ṁ_f(x, t) = ∂_t M(x, t) + (∂_x M(x, t))[f(x, t)]` of a matrix field along a vector field.
- `Dynamics.IsContractingOn`: differential Lyapunov contraction predicate on a set `S` at rate `lam`
  (`0 < lam` for strict exponential contraction, `lam = 0` for semi-contraction).

## Main results

- `Dynamics.metricForm_symm`: symmetry of `metricForm M` for symmetric matrices `M`.
- `Dynamics.isContractingOn_of_matrix_ineq`: symmetric matrix inequality criterion for differential
  Lyapunov contraction.
- `Dynamics.contracting_perturbation_bound`: exponential perturbation robustness bound for strictly
  contracting systems (given a `C²` homotopy `γ` and `hM_var`).
- `Dynamics.semiContracting_timeVarying_bound`, `Dynamics.semiContracting_perturbation_bound`:
  perturbation bounds for semi-contracting systems (`lam = 0`) with time-varying or constant
  disturbance envelopes (given a `C²` homotopy `γ` and `hM_var`).
- `Dynamics.local_contracting_ball_bound`: global forward-invariance and exponential trajectory
  bound on a closed ball from local contraction.
- `Dynamics.partiallyContracting_perturbation_bound`: perturbation robustness for partially
  contracting systems via a virtual contracting system (given a `C²` homotopy `γ` and `hM_var`).

## References

- W. Lohmiller and J.-J. E. Slotine, "On contraction analysis for non-linear systems",
  *Automatica* **34** (1998), no. 6, 683–696. `doi:10.1016/S0005-1098(98)00019-3`.
- W. Wang and J.-J. E. Slotine, "On partial contraction analysis for coupled nonlinear
  oscillators", *Biological Cybernetics* **92** (2005), no. 1, 38–53.
  `doi:10.1007/s00422-004-0527-x`.
- D. Del Vecchio and J.-J. E. Slotine, "A contraction theory approach to singularly perturbed
  systems", *IEEE Transactions on Automatic Control* **58** (2013), no. 3, 752–757.
  `doi:10.1109/TAC.2012.2211454`.
-/

public section

namespace Dynamics

open scoped Matrix Matrix.Norms.Elementwise

variable {m : ℕ}

/-! ### Riemannian metric bilinear and quadratic forms -/

/-- Bilinear form `(u, v) ↦ uᵀ M v` induced by a matrix `M` on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def metricForm (M : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) : ℝ := dotProduct u.ofLp (M *ᵥ v.ofLp)

/-- Definitional identity for `Dynamics.metricForm`. -/
theorem metricForm_def (M : Matrix (Fin m) (Fin m) ℝ) :
    metricForm M = fun u v ↦ dotProduct u.ofLp (M *ᵥ v.ofLp) := rfl

/-- Pointwise evaluation of `Dynamics.metricForm`. -/
@[simp, grind =]
theorem metricForm_apply (M : Matrix (Fin m) (Fin m) ℝ) (u v : EuclideanSpace ℝ (Fin m)) :
    metricForm M u v = dotProduct u.ofLp (M *ᵥ v.ofLp) := rfl

private lemma metricForm_expand (B : Matrix (Fin m) (Fin m) ℝ) (u v : EuclideanSpace ℝ (Fin m)) :
    metricForm B u v = ∑ i : Fin m, ∑ j : Fin m, u.ofLp i * (B i j * v.ofLp j) := by
  simp only [metricForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Symmetry of `Dynamics.metricForm` when `M` is symmetric. -/
theorem metricForm_symm {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ (Fin m)) : metricForm M u v = metricForm M v u := by
  rw [metricForm_apply, metricForm_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hM.eq, dotProduct_comm]

/-- Quadratic form `v ↦ vᵀ M v` associated with a real `m × m` matrix `M`. -/
@[expose] noncomputable def metricNormSq (M : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : ℝ := metricForm M v v

/-- Definitional identity for `Dynamics.metricNormSq`. -/
theorem metricNormSq_def (M : Matrix (Fin m) (Fin m) ℝ) :
    metricNormSq M = fun v ↦ metricForm M v v := rfl

/-- Pointwise evaluation of `Dynamics.metricNormSq`. -/
@[simp, grind =]
theorem metricNormSq_apply (M : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    metricNormSq M v = metricForm M v v := rfl

private lemma metricForm_le_sqrt_mul_sqrt {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (hpsd : ∀ w : EuclideanSpace ℝ (Fin m), 0 ≤ metricNormSq M w)
    (u v : EuclideanSpace ℝ (Fin m)) :
    metricForm M u v ≤ Real.sqrt (metricNormSq M u) * Real.sqrt (metricNormSq M v) := by
  have hexp (r : ℝ) :
      0 ≤ metricNormSq M u - 2 * r * metricForm M u v + r ^ 2 * metricNormSq M v := by
    have h0 := hpsd (u - r • v)
    have hsym := metricForm_symm hM v u
    simp only [metricNormSq_apply, metricForm_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
      sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul] at h0 hsym ⊢
    rw [hsym] at h0
    linarith [show r * (r * (v.ofLp ⬝ᵥ M *ᵥ v.ofLp)) = r ^ 2 * (v.ofLp ⬝ᵥ M *ᵥ v.ofLp) by ring]
  have hsq : metricForm M u v ^ 2 ≤ metricNormSq M u * metricNormSq M v := by
    by_cases hv : metricNormSq M v = 0
    · have huv : metricForm M u v = 0 := by
        by_contra hne
        have h0 := hexp ((metricNormSq M u + 1) / (2 * metricForm M u v))
        rw [hv, mul_zero, add_zero] at h0
        have hr : 2 * ((metricNormSq M u + 1) / (2 * metricForm M u v)) * metricForm M u v =
            metricNormSq M u + 1 := by
          field_simp [hne]
        linarith
      rw [huv, hv]
      norm_num
    · have hv_pos : 0 < metricNormSq M v := lt_of_le_of_ne (hpsd v) (Ne.symm hv)
      have h0 := hexp (metricForm M u v / metricNormSq M v)
      have hr : 2 * (metricForm M u v / metricNormSq M v) * metricForm M u v -
          (metricForm M u v / metricNormSq M v) ^ 2 * metricNormSq M v =
          metricForm M u v ^ 2 / metricNormSq M v := by
        field_simp [hv]
        ring
      exact (div_le_iff₀ hv_pos).mp (by linarith)
  calc metricForm M u v ≤ |metricForm M u v| := le_abs_self _
    _ = Real.sqrt (metricForm M u v ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (metricNormSq M u * metricNormSq M v) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (metricNormSq M u) * Real.sqrt (metricNormSq M v) := Real.sqrt_mul (hpsd u) _

/-! ### Orbital matrix derivative and differential Lyapunov contraction -/

/-- Orbital derivative `Ṁ_f(x, t) = ∂_t M(x, t) + (∂_x M(x, t))[f(x, t)]` of a state- and
time-dependent matrix field `M` along a vector field `f`. -/
@[expose] noncomputable def orbitalMatrixDeriv
    (M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fderiv ℝ (fun τ ↦ M x τ) t 1 + fderiv ℝ (fun z ↦ M z t) x (f x t)

/-- Definitional identity for `Dynamics.orbitalMatrixDeriv`. -/
theorem orbitalMatrixDeriv_def (M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)) :
    orbitalMatrixDeriv M f =
      fun x t ↦ fderiv ℝ (fun τ ↦ M x τ) t 1 + fderiv ℝ (fun z ↦ M z t) x (f x t) := rfl

/-- Pointwise evaluation of `Dynamics.orbitalMatrixDeriv`. -/
@[simp, grind =]
theorem orbitalMatrixDeriv_apply (M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    orbitalMatrixDeriv M f x t =
      fderiv ℝ (fun τ ↦ M x τ) t 1 + fderiv ℝ (fun z ↦ M z t) x (f x t) := rfl

/-- Differential Lyapunov contraction predicate on `S` at rate `lam` (`0 < lam` for strict
contraction, `lam = 0` for semi-contraction). -/
@[expose] def IsContractingOn (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    (M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin m))) (lam : ℝ) : Prop :=
  ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin m),
    metricForm (orbitalMatrixDeriv M f x t) v v +
      2 * metricForm (M x t) v (fderiv ℝ (fun z ↦ f z t) x v) ≤
      -2 * lam * metricNormSq (M x t) v

/-- Definitional identity for `Dynamics.IsContractingOn`. -/
theorem isContractingOn_def (f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    (M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin m))) (lam : ℝ) :
    IsContractingOn f M S lam =
      ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin m),
        metricForm (orbitalMatrixDeriv M f x t) v v +
          2 * metricForm (M x t) v (fderiv ℝ (fun z ↦ f z t) x v) ≤
          -2 * lam * metricNormSq (M x t) v := rfl

/-- Characterization of `Dynamics.IsContractingOn`. -/
theorem isContractingOn_iff {f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))} {lam : ℝ} :
    IsContractingOn f M S lam ↔
      ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin m),
        metricForm (orbitalMatrixDeriv M f x t) v v +
          2 * metricForm (M x t) v (fderiv ℝ (fun z ↦ f z t) x v) ≤
          -2 * lam * metricNormSq (M x t) v := Iff.rfl

/-- Symmetric matrix inequality criterion for differential Lyapunov contraction. -/
theorem isContractingOn_of_matrix_ineq {f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))} {lam : ℝ}
    (J : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hM_symm : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → (M x t).IsSymm)
    (hJ : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin m),
      (fderiv ℝ (fun z ↦ f z t) x v).ofLp = J x t *ᵥ v.ofLp)
    (hineq : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin m),
      metricForm (orbitalMatrixDeriv M f x t + M x t * J x t + (J x t)ᵀ * M x t) v v ≤
        metricForm ((-2 * lam) • M x t) v v) :
    IsContractingOn f M S lam := by
  intro x hx t ht v
  have h1 : metricForm (M x t * J x t) v v =
      metricForm (M x t) v (fderiv ℝ (fun z ↦ f z t) x v) := by
    simp only [metricForm_apply, Matrix.mulVec_mulVec, hJ x hx t ht v]
  have h2 : metricForm ((J x t)ᵀ * M x t) v v =
      metricForm (M x t) v (fderiv ℝ (fun z ↦ f z t) x v) := by
    rw [metricForm_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← hJ x hx t ht v,
      ← metricForm_apply, metricForm_symm (hM_symm x hx t ht)]
  have h3 := hineq x hx t ht v
  simp only [metricForm_apply, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, metricNormSq_apply] at h1 h2 h3 ⊢
  linarith

/-! ### Perturbation robustness and semi-contraction bounds -/

private lemma comp_hasDerivAt' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {g' : E →L[ℝ] F} {c : ℝ → E}
    {c' : E} {t : ℝ} (hc : HasDerivAt c c' t) (hg : HasFDerivAt g g' (c t)) :
    HasDerivAt (fun τ ↦ g (c τ)) (g' c') t := hg.comp_hasDerivAt t hc

private lemma comp_hasFDerivAt' {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {g' : F →L[ℝ] G} {c : E → F} {c' : E →L[ℝ] F} {x : E}
    (hc : HasFDerivAt c c' x) (hg : HasFDerivAt g g' (c x)) :
    HasFDerivAt (fun z ↦ g (c z)) (g'.comp c') x := hg.comp x hc

private lemma hasDerivAt_uncurry_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E → F}
    (hg : Differentiable ℝ (Function.uncurry g)) (s : ℝ) (t : E) :
    HasDerivAt (fun u ↦ g u t) (fderiv ℝ (Function.uncurry g) (s, t) (1, 0)) s :=
  comp_hasDerivAt' ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)) (hg (s, t)).hasFDerivAt

private lemma hasDerivAt_uncurry_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → ℝ → F}
    (hg : Differentiable ℝ (Function.uncurry g)) (x : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ g x τ) (fderiv ℝ (Function.uncurry g) (x, t) (0, 1)) t :=
  comp_hasDerivAt' ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)) (hg (x, t)).hasFDerivAt

private lemma fderiv_uncurry_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → ℝ → F}
    (hg : Differentiable ℝ (Function.uncurry g)) (x v : E) (t : ℝ) :
    fderiv ℝ (fun z ↦ g z t) x v = fderiv ℝ (Function.uncurry g) (x, t) (v, 0) :=
  congr_arg (fun L : E →L[ℝ] F ↦ L v)
    (comp_hasFDerivAt' ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
      (hg (x, t)).hasFDerivAt).fderiv

private lemma hasDerivAt_metricNormSq {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin m)} {A' : Matrix (Fin m) (Fin m) ℝ}
    {w' : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hA : HasDerivAt A A' t) (hw : HasDerivAt w w' t) (hA_symm : (A t).IsSymm) :
    HasDerivAt (fun τ ↦ metricNormSq (A τ) (w τ))
      (metricForm A' (w t) (w t) + 2 * metricForm (A t) (w t) w') t := by
  have hcoord (i : Fin m) : HasDerivAt (fun τ ↦ (w τ).ofLp i) (w'.ofLp i) t :=
    comp_hasDerivAt' hw (EuclideanSpace.proj i).hasFDerivAt
  have hmat (i j : Fin m) : HasDerivAt (fun τ ↦ A τ i j) (A' i j) t :=
    (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hA) i)) j
  have hsum : HasDerivAt
      (fun τ ↦ ∑ i : Fin m, ∑ j : Fin m, (w τ).ofLp i * (A τ i j * (w τ).ofLp j))
      (∑ i : Fin m, ∑ j : Fin m, (w'.ofLp i * (A t i j * (w t).ofLp j) +
        (w t).ofLp i * (A' i j * (w t).ofLp j + A t i j * w'.ofLp j))) t :=
    HasDerivAt.fun_sum fun i _ ↦
      HasDerivAt.fun_sum fun j _ ↦ (hcoord i).mul ((hmat i j).mul (hcoord j))
  rw [show (fun τ ↦ metricNormSq (A τ) (w τ)) =
    fun τ ↦ ∑ i : Fin m, ∑ j : Fin m, (w τ).ofLp i * (A τ i j * (w τ).ofLp j) from
    funext fun τ ↦ (metricNormSq_apply _ _).trans (metricForm_expand _ _ _)]
  convert hsum using 1
  simp only [metricForm_expand, Finset.sum_add_distrib]
  have hcross : (∑ i : Fin m, ∑ j : Fin m, w'.ofLp i * (A t i j * (w t).ofLp j)) =
      ∑ i : Fin m, ∑ j : Fin m, (w t).ofLp i * (A t i j * w'.ofLp j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A t j i = A t i j := congr_fun (congr_fun hA_symm.eq i) j
    rw [hij]
    ring
  rw [hcross]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasDerivAt_matrix_along_curve
    {M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hM : Differentiable ℝ (Function.uncurry M)) (hc : HasDerivAt c v t) :
    HasDerivAt (fun τ ↦ M (c τ) τ)
      (fderiv ℝ (fun τ ↦ M (c t) τ) t 1 + fderiv ℝ (fun z ↦ M z t) (c t) v) t := by
  have h1 := comp_hasDerivAt' (hc.prodMk (hasDerivAt_id t)) (hM (c t, t)).hasFDerivAt
  have h_time : fderiv ℝ (fun τ ↦ M (c t) τ) t 1 =
      fderiv ℝ (Function.uncurry M) (c t, t) (0, 1) := by
    have ht := comp_hasDerivAt' ((hasDerivAt_const t (c t)).prodMk (hasDerivAt_id t))
      (hM (c t, t)).hasFDerivAt
    exact (congr_arg (fun L : ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ ↦ L 1)
      ht.hasFDerivAt.fderiv).trans
      ((ContinuousLinearMap.toSpanSingleton_apply ℝ _ (1 : ℝ)).trans (one_smul _ _))
  have h_space : fderiv ℝ (fun z ↦ M z t) (c t) v =
      fderiv ℝ (Function.uncurry M) (c t, t) (v, 0) := fderiv_uncurry_fst hM (c t) v t
  rw [h_time, h_space, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  exact h1

private lemma hasDerivAt_variational_vec {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {d_t : ℝ → EuclideanSpace ℝ (Fin m)} {T s t : ℝ}
    (hγ : ContDiff ℝ 2 (Function.uncurry γ))
    (hf_diff : ∀ τ ∈ Set.Icc 0 T, Differentiable ℝ (fun z ↦ f z τ))
    (hγ_ode : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc 0 T,
      deriv (fun r ↦ γ u r) τ = f (γ u τ) τ + u • d_t τ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun τ ↦ deriv (fun u ↦ γ u τ) s)
      (fderiv ℝ (fun z ↦ f z t) (γ s t) (deriv (fun u ↦ γ u t) s) + d_t t) t := by
  set Γ := Function.uncurry γ
  have hΓ_diff : Differentiable ℝ Γ := hγ.differentiable (by norm_num)
  have hΓ'_diff : Differentiable ℝ (fderiv ℝ Γ) :=
    (hγ.fderiv_right (by norm_num)).differentiable one_ne_zero
  -- Step 1: Symmetry of mixed second partial derivatives of Γ at (s, t)
  have hsymm : fderiv ℝ (fderiv ℝ Γ) (s, t) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ Γ) (s, t) (0, 1) (1, 0) :=
    second_derivative_symmetric (fun p ↦ (hΓ_diff p).hasFDerivAt)
      (hΓ'_diff (s, t)).hasFDerivAt (1, 0) (0, 1)
  have hds_eq (u τ : ℝ) : deriv (fun r ↦ γ r τ) u = fderiv ℝ Γ (u, τ) (1, 0) :=
    (hasDerivAt_uncurry_fst hΓ_diff u τ).deriv
  have hw_deriv_t : HasDerivAt (fun τ ↦ deriv (fun r ↦ γ r τ) s)
      (fderiv ℝ (fderiv ℝ Γ) (s, t) (0, 1) (1, 0)) t := by
    have h1 := comp_hasDerivAt' ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
      (hΓ'_diff (s, t)).hasFDerivAt
    convert h1.clm_apply (hasDerivAt_const t (1, 0)) using 1
    · funext τ; exact hds_eq s τ
    · simp
  -- Step 2: Differentiate the homotopy ODE ∂_t γ(u, t) = f(γ(u, t), t) + u • d_t(t) in u
  have h_u_lhs : HasDerivAt (fun u ↦ fderiv ℝ Γ (u, t) (0, 1))
      (fderiv ℝ (fderiv ℝ Γ) (s, t) (1, 0) (0, 1)) s := by
    have h1 := comp_hasDerivAt' ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
      (hΓ'_diff (s, t)).hasFDerivAt
    convert h1.clm_apply (hasDerivAt_const s (0, 1)) using 1
    · rfl
    · rw [map_zero, add_zero]
  have h_u_rhs : HasDerivAt (fun u ↦ f (γ u t) t + u • d_t t)
      (fderiv ℝ (fun z ↦ f z t) (γ s t) (deriv (fun u ↦ γ u t) s) + d_t t) s := by
    have hγ_u : HasDerivAt (fun u ↦ γ u t) (deriv (fun u ↦ γ u t) s) s := by
      rw [hds_eq]
      exact hasDerivAt_uncurry_fst hΓ_diff s t
    convert (comp_hasDerivAt' hγ_u (hf_diff t ht (γ s t)).hasFDerivAt).add
      ((hasDerivAt_id s).smul_const (d_t t)) using 1
    · rfl
    · rw [one_smul]
  have h_u_lhs' : HasDerivWithinAt (fun u ↦ f (γ u t) t + u • d_t t)
      (fderiv ℝ (fderiv ℝ Γ) (s, t) (1, 0) (0, 1)) (Set.Icc (0 : ℝ) 1) s :=
    h_u_lhs.hasDerivWithinAt.congr
      (fun u hu ↦ (hγ_ode u hu t ht).symm.trans (hasDerivAt_uncurry_snd hΓ_diff u t).deriv)
      ((hγ_ode s hs t ht).symm.trans (hasDerivAt_uncurry_snd hΓ_diff s t).deriv)
  have heq_deriv : fderiv ℝ (fderiv ℝ Γ) (s, t) (1, 0) (0, 1) =
      fderiv ℝ (fun z ↦ f z t) (γ s t) (deriv (fun u ↦ γ u t) s) + d_t t :=
    (h_u_lhs'.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)).symm.trans
      (h_u_rhs.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs))
  rw [← hsymm, heq_deriv] at hw_deriv_t
  exact hw_deriv_t

private lemma tendsto_sqrt_add_inv_sq (a : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (a + (1 / (n + 1 : ℝ)) ^ 2))
      Filter.atTop (nhds (Real.sqrt a)) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ a + (1 / (n + 1 : ℝ)) ^ 2)
      Filter.atTop (nhds (a + 0 ^ 2)) :=
    tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat).pow 2)
  rw [sq, mul_zero, add_zero] at h0; exact (Real.continuous_sqrt.tendsto _).comp h0

private lemma reg_sqrt_props {V V' : ℝ → ℝ} {T ε : ℝ} (hε : 0 < ε)
    (hV_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ V t) (hV_der : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (V' t) t) :
    let Φ : ℝ → ℝ := fun τ ↦ Real.sqrt (V τ + ε ^ 2)
    (∀ τ ∈ Set.Icc 0 T, 0 < Φ τ) ∧ (∀ τ ∈ Set.Icc 0 T, ε ≤ Φ τ) ∧
    (∀ τ ∈ Set.Icc 0 T, Real.sqrt (V τ) ≤ Φ τ) ∧
    (∀ τ ∈ Set.Icc 0 T, HasDerivAt Φ (V' τ / (2 * Φ τ)) τ) ∧ ContinuousOn Φ (Set.Icc 0 T) := by
  intro Φ
  have hder : ∀ τ ∈ Set.Icc 0 T, HasDerivAt Φ (V' τ / (2 * Φ τ)) τ := fun τ hτ ↦
    ((hV_der τ hτ).add_const (ε ^ 2)).sqrt (by have := hV_nn τ hτ; positivity)
  exact ⟨fun τ hτ ↦ Real.sqrt_pos.mpr (by have := hV_nn τ hτ; positivity),
    fun τ hτ ↦ (Real.sqrt_sq (le_of_lt hε)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [hV_nn τ hτ])),
    fun _ _ ↦ Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]), hder,
    fun τ hτ ↦ (hder τ hτ).continuousAt.continuousWithinAt⟩

private lemma energy_sqrt_bound_exp {V V' : ℝ → ℝ} {lam μ_max D T : ℝ}
    (hlam : 0 < lam) (hD : 0 ≤ D) (hV_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ V t)
    (hV_der : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (V' t) t)
    (hV_ineq : ∀ t ∈ Set.Icc 0 T,
      V' t ≤ -2 * lam * V t + 2 * Real.sqrt (V t) * (Real.sqrt μ_max * D)) :
    ∀ t ∈ Set.Icc 0 T,
      Real.sqrt (V t) ≤ Real.sqrt (V 0) * Real.exp (-lam * t) + Real.sqrt μ_max * D / lam := by
  intro t ht
  have h_eps (ε : ℝ) (hε : 0 < ε) : Real.sqrt (V t + ε ^ 2) ≤
      Real.sqrt (V 0 + ε ^ 2) * Real.exp (-lam * t) + (lam * ε + Real.sqrt μ_max * D) / lam := by
    obtain ⟨hΦ_pos, hΦ_ge, hsqrt_le, hΦ_deriv, hΦ_cont⟩ := reg_sqrt_props hε hV_nn hV_der
    set Φ : ℝ → ℝ := fun τ ↦ Real.sqrt (V τ + ε ^ 2)
    have hΦ_bound : ∀ τ ∈ Set.Ico 0 t,
        V' τ / (2 * Φ τ) ≤ (-lam) * Φ τ + (lam * ε + Real.sqrt μ_max * D) := fun τ hτ ↦ by
      have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, le_trans (le_of_lt hτ.2) ht.2⟩
      have hp := hΦ_pos τ hτT; have hge := hΦ_ge τ hτT; have h1 := hV_ineq τ hτT
      have hsq : Φ τ ^ 2 = V τ + ε ^ 2 := Real.sq_sqrt (by have := hV_nn τ hτT; positivity)
      have h2 : Real.sqrt (V τ) * (Real.sqrt μ_max * D) ≤ Φ τ * (Real.sqrt μ_max * D) :=
        mul_le_mul_of_nonneg_right (hsqrt_le τ hτT) (by positivity)
      have h3 : lam * ε ^ 2 ≤ lam * (Φ τ * ε) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hlam)
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hgron := le_gronwallBound_of_liminf_deriv_right_le
      (hΦ_cont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun τ hτ _ hr ↦ (hΦ_deriv τ ⟨hτ.1, le_trans (le_of_lt hτ.2) ht.2⟩).hasDerivWithinAt
        |>.liminf_right_slope_le hr) le_rfl hΦ_bound t ⟨ht.1, le_rfl⟩
    rw [sub_zero, gronwallBound_of_K_ne_0 (neg_ne_zero.mpr (ne_of_gt hlam))] at hgron
    have hC_nn : 0 ≤ lam * ε + Real.sqrt μ_max * D := by positivity
    have hexp_nn : 0 ≤ Real.exp (-lam * t) := Real.exp_nonneg _
    have heq : (lam * ε + Real.sqrt μ_max * D) / (-lam) * (Real.exp (-lam * t) - 1) =
        ((lam * ε + Real.sqrt μ_max * D) / lam) * (1 - Real.exp (-lam * t)) := by
      field_simp [ne_of_gt hlam]; ring
    have htail : (lam * ε + Real.sqrt μ_max * D) / (-lam) * (Real.exp (-lam * t) - 1) ≤
        (lam * ε + Real.sqrt μ_max * D) / lam := by
      rw [heq]; nlinarith [div_nonneg hC_nn (le_of_lt hlam)]
    exact le_trans hgron (by linarith)
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (lam * (1 / (n + 1 : ℝ)) + Real.sqrt μ_max * D) / lam)
      Filter.atTop (nhds ((lam * 0 + Real.sqrt μ_max * D) / lam)) :=
    ((tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat).add
      tendsto_const_nhds).div_const lam
  rw [mul_zero, zero_add] at h2
  exact le_of_tendsto_of_tendsto' (tendsto_sqrt_add_inv_sq (V t))
    (((tendsto_sqrt_add_inv_sq (V 0)).mul_const (Real.exp (-lam * t))).add h2)
    fun n ↦ h_eps _ (by positivity)

private lemma energy_sqrt_bound_zero {V V' : ℝ → ℝ} {D_fn : ℝ → ℝ} {μ_max T : ℝ}
    (hT : 0 ≤ T) (hV_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ V t)
    (hV_der : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (V' t) t) (hV'_cont : ContinuousOn V' (Set.Icc 0 T))
    (hD_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ D_fn t)
    (hD_int : IntervalIntegrable D_fn MeasureTheory.volume 0 T)
    (hV_ineq : ∀ t ∈ Set.Icc 0 T, V' t ≤ 2 * Real.sqrt (V t) * (Real.sqrt μ_max * D_fn t)) :
    Real.sqrt (V T) ≤ Real.sqrt (V 0) + Real.sqrt μ_max * (∫ t in (0 : ℝ)..T, D_fn t) := by
  have h_eps (ε : ℝ) (hε : 0 < ε) : Real.sqrt (V T + ε ^ 2) ≤
      Real.sqrt (V 0 + ε ^ 2) + Real.sqrt μ_max * (∫ t in (0 : ℝ)..T, D_fn t) := by
    obtain ⟨hΦ_pos, _, hsqrt_le, hΦ_deriv, hΦ_cont⟩ := reg_sqrt_props hε hV_nn hV_der
    set Φ : ℝ → ℝ := fun τ ↦ Real.sqrt (V τ + ε ^ 2)
    have hΦ'_cont : ContinuousOn (fun τ ↦ V' τ / (2 * Φ τ)) (Set.Icc 0 T) :=
      hV'_cont.div ((continuousOn_const (c := (2 : ℝ))).mul hΦ_cont) fun τ hτ ↦
        mul_ne_zero two_ne_zero (ne_of_gt (hΦ_pos τ hτ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hΦ_deriv τ (by rwa [Set.uIcc_of_le hT] at hτ))
      (hΦ'_cont.intervalIntegrable_of_Icc hT)
    have hle : ∀ τ ∈ Set.Icc 0 T, V' τ / (2 * Φ τ) ≤ Real.sqrt μ_max * D_fn τ := fun τ hτ ↦ by
      have hp := hΦ_pos τ hτ; have hD_τ := hD_nn τ hτ; have h1 := hV_ineq τ hτ
      have h2 : Real.sqrt (V τ) * (Real.sqrt μ_max * D_fn τ) ≤
          Φ τ * (Real.sqrt μ_max * D_fn τ) :=
        mul_le_mul_of_nonneg_right (hsqrt_le τ hτ) (by positivity)
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hint_le := intervalIntegral.integral_mono_on hT
      (hΦ'_cont.intervalIntegrable_of_Icc hT) (hD_int.const_mul _) hle
    rw [hftc, intervalIntegral.integral_const_mul] at hint_le; linarith
  exact le_of_tendsto_of_tendsto' (tendsto_sqrt_add_inv_sq (V T))
    ((tendsto_sqrt_add_inv_sq (V 0)).add tendsto_const_nhds) fun n ↦ h_eps _ (by positivity)

private lemma variational_energy_setup {f : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))} {x x_p : ℝ → EuclideanSpace ℝ (Fin m)}
    {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin m)} {d_t : ℝ → EuclideanSpace ℝ (Fin m)}
    {D_fn : ℝ → ℝ} {lam μ_min μ_max T s : ℝ}
    (hμ_min : 0 < μ_min) (hμ_le : μ_min ≤ μ_max) (h_cont : IsContractingOn f M S lam)
    (hM_diff : ContDiff ℝ 1 (Function.uncurry M))
    (hM_symm : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → (M z t).IsSymm)
    (hM_bounds : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin m),
      μ_min * ‖v‖ ^ 2 ≤ metricNormSq (M z t) v ∧ metricNormSq (M z t) v ≤ μ_max * ‖v‖ ^ 2)
    (hf_diff : ∀ t ∈ Set.Icc 0 T, Differentiable ℝ (fun z ↦ f z t))
    (h_dist : ∀ t ∈ Set.Icc 0 T, ‖d_t t‖ ≤ D_fn t)
    (hγ_smooth : ContDiff ℝ 2 (Function.uncurry γ))
    (hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T, γ u t ∈ S)
    (hγ_init : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u 0 = (1 - u) • x 0 + u • x_p 0)
    (hγ_ode : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ γ u τ) t = f (γ u t) t + u • d_t t)
    (hM_var : ∀ z ∈ S, ∀ t ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ v : EuclideanSpace ℝ (Fin m), u * metricForm (fderiv ℝ (fun y ↦ M y t) z (d_t t)) v v ≤ 0)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let V : ℝ → ℝ := fun t ↦ metricNormSq (M (γ s t) t) (deriv (fun u ↦ γ u t) s)
    let V' : ℝ → ℝ := fun t ↦
      metricForm (fderiv ℝ (fun r ↦ M (γ s t) r) t 1 +
        fderiv ℝ (fun z ↦ M z t) (γ s t) (f (γ s t) t + s • d_t t))
        (deriv (fun u ↦ γ u t) s) (deriv (fun u ↦ γ u t) s) +
      2 * metricForm (M (γ s t) t) (deriv (fun u ↦ γ u t) s)
        (fderiv ℝ (fun z ↦ f z t) (γ s t) (deriv (fun u ↦ γ u t) s) + d_t t)
    (∀ t ∈ Set.Icc 0 T, 0 ≤ V t) ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt V (V' t) t) ∧
    (∀ t ∈ Set.Icc 0 T, V' t ≤ -2 * lam * V t + 2 * Real.sqrt (V t) * (Real.sqrt μ_max * D_fn t)) ∧
    (0 ≤ T → Real.sqrt (V 0) ≤ Real.sqrt μ_max * ‖x 0 - x_p 0‖) := by
  intro V V'
  have hΓ_diff : Differentiable ℝ (Function.uncurry γ) := hγ_smooth.differentiable (by norm_num)
  refine ⟨fun t ht ↦ le_trans (by positivity)
    (hM_bounds (γ s t) (hγ_mem s hs t ht) t ht.1 (deriv (fun u ↦ γ u t) s)).1, ?_, ?_, ?_⟩
  · intro t ht
    have hγ_t : HasDerivAt (fun τ ↦ γ s τ) (f (γ s t) t + s • d_t t) t := by
      rw [← hγ_ode s hs t ht, (hasDerivAt_uncurry_snd hΓ_diff s t).deriv]
      exact hasDerivAt_uncurry_snd hΓ_diff s t
    exact hasDerivAt_metricNormSq
      (hasDerivAt_matrix_along_curve (hM_diff.differentiable one_ne_zero) hγ_t)
      (hasDerivAt_variational_vec hγ_smooth hf_diff hγ_ode hs ht)
      (hM_symm (γ s t) (hγ_mem s hs t ht) t ht.1)
  · intro t ht
    set w := deriv (fun u ↦ γ u t) s; have hmem := hγ_mem s hs t ht
    have hsym := hM_symm (γ s t) hmem t ht.1
    have hpsd : ∀ v : EuclideanSpace ℝ (Fin m), 0 ≤ metricNormSq (M (γ s t) t) v := fun v ↦
      le_trans (by positivity) (hM_bounds (γ s t) hmem t ht.1 v).1
    have hV'_eq : V' t =
        (metricForm (orbitalMatrixDeriv M f (γ s t) t) w w +
          2 * metricForm (M (γ s t) t) w (fderiv ℝ (fun z ↦ f z t) (γ s t) w)) +
        s * metricForm (fderiv ℝ (fun z ↦ M z t) (γ s t) (d_t t)) w w +
        2 * metricForm (M (γ s t) t) w (d_t t) := by
      dsimp only [V', w, orbitalMatrixDeriv_apply]
      rw [map_add, map_smul]; simp only [metricForm_apply, WithLp.ofLp_add, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have h1 := h_cont (γ s t) hmem t ht.1 w; have h2 := hM_var (γ s t) hmem t ht s hs w
    have hd_norm_sq : metricNormSq (M (γ s t) t) (d_t t) ≤ μ_max * D_fn t ^ 2 := by
      have hd_le : ‖d_t t‖ ^ 2 ≤ D_fn t ^ 2 := by
        have := h_dist t ht; nlinarith [norm_nonneg (d_t t)]
      exact le_trans (hM_bounds (γ s t) hmem t ht.1 (d_t t)).2
        (mul_le_mul_of_nonneg_left hd_le (le_trans (le_of_lt hμ_min) hμ_le))
    have hd_sqrt : Real.sqrt (metricNormSq (M (γ s t) t) (d_t t)) ≤ Real.sqrt μ_max * D_fn t :=
      (Real.sqrt_le_sqrt hd_norm_sq).trans_eq (by
        rw [Real.sqrt_mul (le_trans (le_of_lt hμ_min) hμ_le),
          Real.sqrt_sq (le_trans (norm_nonneg _) (h_dist t ht))])
    have h3 := le_trans (metricForm_le_sqrt_mul_sqrt hsym hpsd w (d_t t))
      (mul_le_mul_of_nonneg_left hd_sqrt (Real.sqrt_nonneg _))
    rw [hV'_eq]
    change _ ≤ -2 * lam * metricNormSq (M (γ s t) t) w +
      2 * Real.sqrt (metricNormSq (M (γ s t) t) w) * (Real.sqrt μ_max * D_fn t)
    linarith
  · intro hT
    have hw0 : deriv (fun u ↦ γ u 0) s = x_p 0 - x 0 := by
      have h1 := hasDerivAt_uncurry_fst hΓ_diff s (0 : ℝ)
      have hd1 : HasDerivWithinAt (fun u ↦ γ u 0) (deriv (fun u ↦ γ u 0) s) (Set.Icc 0 1) s := by
        rw [h1.deriv]; exact h1.hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun u : ℝ ↦ (1 - u) • x 0 + u • x_p 0)
          (x_p 0 - x 0) (Set.Icc 0 1) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ (1 - u) • x 0 + u • x_p 0)
            ((0 - 1 : ℝ) • x 0 + (1 : ℝ) • x_p 0) s :=
          (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const (x 0)).add
            ((hasDerivAt_id s).smul_const (x_p 0))
        convert hlin.hasDerivWithinAt using 1; module
      rw [← (hd1.congr (fun u hu ↦ (hγ_init u hu).symm) (hγ_init s hs).symm).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs), hd2.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    have hb0 :=
      (hM_bounds (γ s 0) (hγ_mem s hs 0 ⟨le_rfl, hT⟩) 0 le_rfl (deriv (fun u ↦ γ u 0) s)).2
    rw [hw0, norm_sub_rev] at hb0
    change Real.sqrt (metricNormSq (M (γ s 0) 0) (deriv (fun u ↦ γ u 0) s)) ≤ _; rw [hw0]
    exact (Real.sqrt_le_sqrt hb0).trans_eq (by
      rw [Real.sqrt_mul (le_trans (le_of_lt hμ_min) hμ_le), Real.sqrt_sq (norm_nonneg _)])

private lemma norm_sub_le_of_variational_bound
    {M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))} {x x_p : ℝ → EuclideanSpace ℝ (Fin m)}
    {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin m)} {μ_min μ_max χ T t B_bound : ℝ}
    (hμ_min : 0 < μ_min) (hμ_le : μ_min ≤ μ_max)
    (hχ : Real.sqrt (μ_max / μ_min) ≤ χ) (hB : 0 ≤ B_bound)
    (hM_bounds : ∀ z ∈ S, ∀ τ : ℝ, 0 ≤ τ → ∀ v : EuclideanSpace ℝ (Fin m),
      μ_min * ‖v‖ ^ 2 ≤ metricNormSq (M z τ) v ∧ metricNormSq (M z τ) v ≤ μ_max * ‖v‖ ^ 2)
    (hγ_smooth : ContDiff ℝ 2 (Function.uncurry γ))
    (hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc 0 T, γ s τ ∈ S)
    (hγ_zero : ∀ τ ∈ Set.Icc 0 T, γ 0 τ = x τ) (hγ_one : ∀ τ ∈ Set.Icc 0 T, γ 1 τ = x_p τ)
    (ht : t ∈ Set.Icc 0 T) (hV_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (metricNormSq (M (γ s t) t) (deriv (fun u ↦ γ u t) s)) ≤
        Real.sqrt μ_max * B_bound) :
    ‖x t - x_p t‖ ≤ χ * B_bound := by
  have hΓ_diff : Differentiable ℝ (Function.uncurry γ) := hγ_smooth.differentiable (by norm_num)
  have hΓ'_diff : Differentiable ℝ (fderiv ℝ (Function.uncurry γ)) :=
    (hγ_smooth.fderiv_right (by norm_num)).differentiable one_ne_zero
  set w : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ deriv (fun u ↦ γ u t) s
  have heq : w = fun s ↦ fderiv ℝ (Function.uncurry γ) (s, t) (1, 0) :=
    funext fun s ↦ (hasDerivAt_uncurry_fst hΓ_diff s t).deriv
  have hw_cont : ContinuousOn w (Set.Icc 0 1) := by
    rw [heq]; exact ((hΓ'_diff.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const).continuousOn
  have hw_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖w s‖ ≤ χ * B_bound := fun s hs ↦ by
    have hsqrt_low : Real.sqrt μ_min * ‖w s‖ ≤ Real.sqrt (metricNormSq (M (γ s t) t) (w s)) := by
      rw [← Real.sqrt_sq (norm_nonneg (w s)), ← Real.sqrt_mul (le_of_lt hμ_min)]
      exact Real.sqrt_le_sqrt (hM_bounds (γ s t) (hγ_mem s hs t ht) t ht.1 (w s)).1
    have hdiv : ‖w s‖ ≤ (Real.sqrt μ_max / Real.sqrt μ_min) * B_bound := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀' (Real.sqrt_pos.mpr hμ_min)).mpr (le_trans hsqrt_low (hV_bound s hs))
    rw [← Real.sqrt_div (le_trans (le_of_lt hμ_min) hμ_le)] at hdiv
    exact le_trans hdiv (mul_le_mul_of_nonneg_right hχ hB)
  have hftc : ∫ s in (0 : ℝ)..1, w s = γ 1 t - γ 0 t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
      rw [heq]; exact hasDerivAt_uncurry_fst hΓ_diff s t)
      (hw_cont.intervalIntegrable_of_Icc zero_le_one)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := χ * B_bound)
    (fun s hs ↦ hw_norm s (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le zero_le_one] at hs)))
  rw [hftc, hγ_one t ht, hγ_zero t ht, norm_sub_rev] at hint; simpa using hint

/-- **Perturbation robustness of contracting systems** (Lohmiller and Slotine 1998, Section 3.7).
Assumes an explicit `C²` homotopy `γ` in `S` connecting the nominal trajectory `x` to the perturbed
trajectory `x_p`, and a directional variation condition `hM_var` requiring the spatial derivative
`∂_x M` along the disturbance to be negative semidefinite on `S` (automatically satisfied when `M`
is state-independent). -/
theorem contracting_perturbation_bound
    {f d : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))} {x x_p : ℝ → EuclideanSpace ℝ (Fin m)}
    {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin m)} {lam μ_min μ_max χ D T : ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lam) (hμ_min : 0 < μ_min) (hμ_le : μ_min ≤ μ_max)
    (hχ : Real.sqrt (μ_max / μ_min) ≤ χ) (hD : 0 ≤ D) (hS_conv : Convex ℝ S)
    (h_cont : IsContractingOn f M S lam) (hM_diff : ContDiff ℝ 1 (Function.uncurry M))
    (hM_symm : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → (M z t).IsSymm)
    (hM_bounds : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin m),
      μ_min * ‖v‖ ^ 2 ≤ metricNormSq (M z t) v ∧ metricNormSq (M z t) v ≤ μ_max * ‖v‖ ^ 2)
    (hf_diff : ∀ t ∈ Set.Icc 0 T, Differentiable ℝ (fun z ↦ f z t))
    (hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ S) (hxp_mem : ∀ t ∈ Set.Icc 0 T, x_p t ∈ S)
    (hx_ode : ∀ t ∈ Set.Icc 0 T, deriv x t = f (x t) t)
    (hxp_ode : ∀ t ∈ Set.Icc 0 T, deriv x_p t = f (x_p t) t + d (x_p t) t)
    (h_dist : ∀ t ∈ Set.Icc 0 T, ‖d (x_p t) t‖ ≤ D)
    (hγ_smooth : ContDiff ℝ 2 (Function.uncurry γ))
    (hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T, γ s t ∈ S)
    (hγ_zero : ∀ t ∈ Set.Icc 0 T, γ 0 t = x t) (hγ_one : ∀ t ∈ Set.Icc 0 T, γ 1 t = x_p t)
    (hγ_init : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s 0 = (1 - s) • x 0 + s • x_p 0)
    (hγ_ode : ∀ s : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun τ ↦ γ s τ) t = f (γ s t) t + s • d (x_p t) t)
    (hM_var : ∀ z ∈ S, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ v : EuclideanSpace ℝ (Fin m),
      s * metricForm (fderiv ℝ (fun y ↦ M y t) z (d (x_p t) t)) v v ≤ 0) :
    ∀ t ∈ Set.Icc 0 T,
      ‖x t - x_p t‖ ≤ χ * ‖x 0 - x_p 0‖ * Real.exp (-lam * t) + D * χ / lam := by
  -- Endpoint ODE and convexity hypotheses are kept for API compatibility; γ encodes them on [0, T]
  have _ := hS_conv (hx_mem 0 ⟨le_rfl, hT⟩) (hxp_mem 0 ⟨le_rfl, hT⟩)
  have _ := hx_ode 0 ⟨le_rfl, hT⟩
  have _ := hxp_ode 0 ⟨le_rfl, hT⟩
  intro t ht
  have hχ_nn : 0 ≤ χ := le_trans (Real.sqrt_nonneg _) hχ
  have hB_nn : 0 ≤ ‖x 0 - x_p 0‖ * Real.exp (-lam * t) + D / lam := by positivity
  have hV_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (metricNormSq (M (γ s t) t) (deriv (fun u ↦ γ u t) s)) ≤
        Real.sqrt μ_max * (‖x 0 - x_p 0‖ * Real.exp (-lam * t) + D / lam) := fun s hs ↦ by
    obtain ⟨hV_nn, hV_der, hV_ineq, hV0⟩ := variational_energy_setup (D_fn := fun _ ↦ D)
      hμ_min hμ_le h_cont hM_diff hM_symm hM_bounds hf_diff h_dist hγ_smooth hγ_mem hγ_init
      (fun u _ ↦ hγ_ode u) hM_var hs
    have hgron := energy_sqrt_bound_exp hlam hD hV_nn hV_der hV_ineq t ht
    have h0 := hV0 hT
    calc Real.sqrt (metricNormSq (M (γ s t) t) (deriv (fun u ↦ γ u t) s))
        ≤ Real.sqrt (metricNormSq (M (γ s 0) 0) (deriv (fun u ↦ γ u 0) s)) * Real.exp (-lam * t) +
            Real.sqrt μ_max * D / lam := hgron
      _ ≤ (Real.sqrt μ_max * ‖x 0 - x_p 0‖) * Real.exp (-lam * t) + Real.sqrt μ_max * D / lam := by
          gcongr
      _ = Real.sqrt μ_max * (‖x 0 - x_p 0‖ * Real.exp (-lam * t) + D / lam) := by ring
  exact (norm_sub_le_of_variational_bound hμ_min hμ_le hχ hB_nn hM_bounds hγ_smooth hγ_mem
    hγ_zero hγ_one ht hV_bound).trans_eq (by ring)

/-- **Semi-contracting perturbation bound with time-varying disturbance envelope**.
Assumes an explicit `C²` homotopy `γ` in `S` connecting `x` and `x_p`, and a directional variation
condition `hM_var` requiring the spatial derivative `∂_x M` along the disturbance to be negative
semidefinite on `S` (automatically satisfied when `M` is state-independent). -/
theorem semiContracting_timeVarying_bound
    {f d : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))} {x x_p : ℝ → EuclideanSpace ℝ (Fin m)}
    {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin m)} {D_fn : ℝ → ℝ} {μ_min μ_max χ T : ℝ}
    (hT : 0 ≤ T) (hμ_min : 0 < μ_min) (hμ_le : μ_min ≤ μ_max)
    (hχ : Real.sqrt (μ_max / μ_min) ≤ χ) (h_cont : IsContractingOn f M S 0)
    (hM_diff : ContDiff ℝ 1 (Function.uncurry M))
    (hM_symm : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → (M z t).IsSymm)
    (hM_bounds : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin m),
      μ_min * ‖v‖ ^ 2 ≤ metricNormSq (M z t) v ∧ metricNormSq (M z t) v ≤ μ_max * ‖v‖ ^ 2)
    (hf_smooth : ContDiff ℝ 1 (Function.uncurry f))
    (hD_int : IntervalIntegrable D_fn MeasureTheory.volume 0 T)
    (h_dist : ∀ t ∈ Set.Icc 0 T, ‖d (x_p t) t‖ ≤ D_fn t)
    (hγ_smooth : ContDiff ℝ 2 (Function.uncurry γ))
    (hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T, γ s t ∈ S)
    (hγ_zero : ∀ t ∈ Set.Icc 0 T, γ 0 t = x t) (hγ_one : ∀ t ∈ Set.Icc 0 T, γ 1 t = x_p t)
    (hγ_init : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s 0 = (1 - s) • x 0 + s • x_p 0)
    (hγ_ode : ∀ s : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun τ ↦ γ s τ) t = f (γ s t) t + s • d (x_p t) t)
    (hM_var : ∀ z ∈ S, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ v : EuclideanSpace ℝ (Fin m),
      s * metricForm (fderiv ℝ (fun y ↦ M y t) z (d (x_p t) t)) v v ≤ 0) :
    ‖x T - x_p T‖ ≤ χ * ‖x 0 - x_p 0‖ + χ * (∫ t in (0 : ℝ)..T, D_fn t) := by
  have hf_diff : ∀ t ∈ Set.Icc 0 T, Differentiable ℝ (fun z ↦ f z t) := fun t _ z ↦
    (comp_hasFDerivAt' ((hasFDerivAt_id z).prodMk (hasFDerivAt_const t z))
      (hf_smooth.differentiable one_ne_zero (z, t)).hasFDerivAt).differentiableAt
  have hD_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ D_fn t := fun t ht ↦ le_trans (norm_nonneg _) (h_dist t ht)
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, D_fn t := intervalIntegral.integral_nonneg hT hD_nn
  have hB_nn : 0 ≤ ‖x 0 - x_p 0‖ + ∫ t in (0 : ℝ)..T, D_fn t := by positivity
  have hΓ_diff : Differentiable ℝ (Function.uncurry γ) := hγ_smooth.differentiable (by norm_num)
  have hΓ'_c1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry γ)) :=
    hγ_smooth.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hV_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (metricNormSq (M (γ s T) T) (deriv (fun u ↦ γ u T) s)) ≤
        Real.sqrt μ_max * (‖x 0 - x_p 0‖ + ∫ t in (0 : ℝ)..T, D_fn t) := fun s hs ↦ by
    obtain ⟨hV_nn, hV_der, hV_ineq, hV0⟩ := variational_energy_setup hμ_min hμ_le h_cont hM_diff
      hM_symm hM_bounds hf_diff h_dist hγ_smooth hγ_mem hγ_init (fun u _ ↦ hγ_ode u) hM_var hs
    have hγ_c1 : ContDiff ℝ 1 (fun t ↦ γ s t) :=
      (hγ_smooth.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    have hw_c1 : ContDiff ℝ 1 (fun t ↦ deriv (fun u ↦ γ u t) s) := by
      rw [show (fun t ↦ deriv (fun u ↦ γ u t) s) =
        fun t ↦ fderiv ℝ (Function.uncurry γ) (s, t) (1, 0) from
        funext fun t ↦ (hasDerivAt_uncurry_fst hΓ_diff s t).deriv]
      exact (hΓ'_c1.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    have hM_c1 : ContDiff ℝ 1 (fun t ↦ M (γ s t) t) := hM_diff.comp (hγ_c1.prodMk contDiff_id)
    have hV_c1 : ContDiff ℝ 1 (fun t ↦ metricNormSq (M (γ s t) t) (deriv (fun u ↦ γ u t) s)) := by
      rw [show (fun t ↦ metricNormSq (M (γ s t) t) (deriv (fun u ↦ γ u t) s)) =
        fun t ↦ ∑ i : Fin m, ∑ j : Fin m,
          (EuclideanSpace.proj i (deriv (fun u ↦ γ u t) s)) *
            (M (γ s t) t i j * (EuclideanSpace.proj j (deriv (fun u ↦ γ u t) s))) from
        funext fun t ↦ (metricNormSq_apply _ _).trans (metricForm_expand _ _ _)]
      refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
      exact ((EuclideanSpace.proj i).contDiff.comp hw_c1).mul
        (((contDiff_pi.mp ((contDiff_pi.mp hM_c1) i)) j).mul
          ((EuclideanSpace.proj j).contDiff.comp hw_c1))
    have hV'_cont := (hV_c1.continuous_deriv le_rfl).continuousOn.congr fun t ht ↦
      (hV_der t ht).deriv.symm
    have hgron := energy_sqrt_bound_zero hT hV_nn hV_der hV'_cont hD_nn hD_int
      (fun t ht ↦ by have := hV_ineq t ht; linarith)
    have h0 := hV0 hT
    calc Real.sqrt (metricNormSq (M (γ s T) T) (deriv (fun u ↦ γ u T) s))
        ≤ Real.sqrt (metricNormSq (M (γ s 0) 0) (deriv (fun u ↦ γ u 0) s)) +
            Real.sqrt μ_max * (∫ t in (0 : ℝ)..T, D_fn t) := hgron
      _ ≤ Real.sqrt μ_max * ‖x 0 - x_p 0‖ + Real.sqrt μ_max * (∫ t in (0 : ℝ)..T, D_fn t) := by
          gcongr
      _ = Real.sqrt μ_max * (‖x 0 - x_p 0‖ + ∫ t in (0 : ℝ)..T, D_fn t) := by ring
  exact (norm_sub_le_of_variational_bound hμ_min hμ_le hχ hB_nn hM_bounds hγ_smooth hγ_mem
    hγ_zero hγ_one ⟨hT, le_rfl⟩ hV_bound).trans_eq (by ring)

/-- **Semi-contracting perturbation bound with constant disturbance bound**.
Assumes an explicit `C²` homotopy `γ` in `S` connecting `x` and `x_p`, and a directional variation
condition `hM_var` requiring the spatial derivative `∂_x M` along the disturbance to be negative
semidefinite on `S` (automatically satisfied when `M` is state-independent). -/
theorem semiContracting_perturbation_bound
    {f d : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))} {x x_p : ℝ → EuclideanSpace ℝ (Fin m)}
    {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin m)} {μ_min μ_max χ D T : ℝ}
    (hT : 0 ≤ T) (hμ_min : 0 < μ_min) (hμ_le : μ_min ≤ μ_max)
    (hχ : Real.sqrt (μ_max / μ_min) ≤ χ) (h_cont : IsContractingOn f M S 0)
    (hM_diff : ContDiff ℝ 1 (Function.uncurry M))
    (hM_symm : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → (M z t).IsSymm)
    (hM_bounds : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin m),
      μ_min * ‖v‖ ^ 2 ≤ metricNormSq (M z t) v ∧ metricNormSq (M z t) v ≤ μ_max * ‖v‖ ^ 2)
    (hf_smooth : ContDiff ℝ 1 (Function.uncurry f))
    (h_dist : ∀ t ∈ Set.Icc 0 T, ‖d (x_p t) t‖ ≤ D)
    (hγ_smooth : ContDiff ℝ 2 (Function.uncurry γ))
    (hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T, γ s t ∈ S)
    (hγ_zero : ∀ t ∈ Set.Icc 0 T, γ 0 t = x t) (hγ_one : ∀ t ∈ Set.Icc 0 T, γ 1 t = x_p t)
    (hγ_init : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s 0 = (1 - s) • x 0 + s • x_p 0)
    (hγ_ode : ∀ s : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun τ ↦ γ s τ) t = f (γ s t) t + s • d (x_p t) t)
    (hM_var : ∀ z ∈ S, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ v : EuclideanSpace ℝ (Fin m),
      s * metricForm (fderiv ℝ (fun y ↦ M y t) z (d (x_p t) t)) v v ≤ 0) :
    ‖x T - x_p T‖ ≤ χ * (‖x 0 - x_p 0‖ + D * T) := by
  have h := semiContracting_timeVarying_bound (D_fn := fun _ ↦ D) hT hμ_min hμ_le hχ h_cont
    hM_diff hM_symm hM_bounds hf_smooth intervalIntegrable_const h_dist
    hγ_smooth hγ_mem hγ_zero hγ_one hγ_init hγ_ode hM_var
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  linarith

/-! ### Local contraction invariant-ball theorem and partial contraction -/

/-- **Local contraction invariant-ball theorem**: if `x t ∈ Metric.ball x_c b` for `t ≥ 0`,
`‖x 0 - x_p 0‖ ≤ b`, `‖x_p 0 - x_c‖ < B`, `lam > 0`, `χ ≥ 1`, `D ≥ 0`,
`B ≥ b * (χ + 1) + χ * D / lam`, and perturbation robustness holds on `[0, T]` whenever both
trajectories stay in `Metric.closedBall x_c B`, then `x_p t ∈ Metric.closedBall x_c B` and the
exponential bound holds for all `t ≥ 0`. -/
theorem local_contracting_ball_bound
    {x x_p : ℝ → EuclideanSpace ℝ (Fin m)} {x_c : EuclideanSpace ℝ (Fin m)}
    {b B lam χ D : ℝ} (hlam : 0 < lam) (hχ : 1 ≤ χ) (hD : 0 ≤ D)
    (hxp_cont : ContinuousOn x_p (Set.Ici 0))
    (hx_ball : ∀ t : ℝ, 0 ≤ t → x t ∈ Metric.ball x_c b)
    (h_init_diff : ‖x 0 - x_p 0‖ ≤ b) (hxp_init : ‖x_p 0 - x_c‖ < B)
    (hB : b * (χ + 1) + χ * D / lam ≤ B)
    (h_rob : ∀ T : ℝ, 0 ≤ T →
      (∀ t ∈ Set.Icc 0 T, x t ∈ Metric.closedBall x_c B ∧ x_p t ∈ Metric.closedBall x_c B) →
      ∀ t ∈ Set.Icc 0 T, ‖x t - x_p t‖ ≤ χ * ‖x 0 - x_p 0‖ * Real.exp (-lam * t) + D * χ / lam) :
    (∀ t : ℝ, 0 ≤ t → x_p t ∈ Metric.closedBall x_c B) ∧
      (∀ t : ℝ, 0 ≤ t → ‖x t - x_p t‖ ≤ χ * ‖x 0 - x_p 0‖ * Real.exp (-lam * t) + D * χ / lam) := by
  -- Step 1: Positivity of b and containment of the nominal trajectory x inside closedBall x_c B
  have hb_pos : 0 < b := lt_of_le_of_lt (norm_nonneg _)
    (by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball 0 le_rfl)
  have hx_closed : ∀ t : ℝ, 0 ≤ t → x t ∈ Metric.closedBall x_c B := fun t ht ↦ by
    have h1 := hx_ball t ht
    rw [Metric.mem_ball, dist_eq_norm] at h1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h2 : 0 ≤ b * χ + χ * D / lam := by positivity
    linarith
  -- Step 2: Forward invariance of closedBall x_c B for x_p via first exit time T = sInf E
  have h_inv : ∀ t : ℝ, 0 ≤ t → x_p t ∈ Metric.closedBall x_c B := by
    by_contra h_not
    push Not at h_not
    set E : Set ℝ := {t : ℝ | 0 ≤ t ∧ B < ‖x_p t - x_c‖}
    have hE_ne : E.Nonempty := by
      obtain ⟨t₁, ht₁, hnot_mem⟩ := h_not
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot_mem
      exact ⟨t₁, ht₁, hnot_mem⟩
    have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1⟩
    set T : ℝ := sInf E
    have hT_nonneg : 0 ≤ T := le_csInf hE_ne fun _ ht ↦ ht.1
    have hnorm_cont : ContinuousOn (fun t ↦ ‖x_p t - x_c‖) (Set.Ici 0) :=
      (hxp_cont.sub continuousOn_const).norm
    -- Step 3: Continuity implies 0 < T and ‖x_p T - x_c‖ = B
    have hT_pos : 0 < T := by
      obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousWithinAt_iff.mp (hnorm_cont 0 le_rfl))
        (B - ‖x_p 0 - x_c‖) (sub_pos.mpr hxp_init)
      refine lt_of_lt_of_le hδ_pos (le_csInf hE_ne fun t ht ↦ ?_)
      by_contra hlt
      push Not at hlt
      have hltB := hδ ht.1 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact hlt)
      rw [Real.dist_eq, abs_lt] at hltB
      linarith [ht.2]
    have h_before : ∀ t ∈ Set.Ico 0 T, ‖x_p t - x_c‖ ≤ B := fun t ht ↦ by
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge (csInf_le hE_bdd ⟨ht.1, hgt⟩) ht.2
    have h_at_T_le : ‖x_p T - x_c‖ ≤ B := by
      have hseq : Filter.Tendsto (fun n : ℕ ↦ T - T / (n + 2 : ℝ)) Filter.atTop (nhds T) := by
        have hdiv : Filter.Tendsto (fun n : ℕ ↦ T / (n + 2 : ℝ)) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun n : ℕ ↦ T * (1 / ((n + 1 : ℕ) + 1 : ℝ)))
              Filter.atTop (nhds (T * 0)) := tendsto_const_nhds.mul
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
          rw [mul_zero] at h1
          exact h1.congr fun n ↦ by push_cast; ring
        simpa using tendsto_const_nhds.sub hdiv
      have hseq_mem : ∀ n : ℕ, T - T / (n + 2 : ℝ) ∈ Set.Ico 0 T := fun n ↦ by
        have hn_pos : (0 : ℝ) < n + 2 := by positivity
        have hdiv_pos : 0 < T / (n + 2 : ℝ) := div_pos hT_pos hn_pos
        have hdiv_lt : T / (n + 2 : ℝ) < T := (div_lt_iff₀ hn_pos).mpr (by nlinarith)
        exact ⟨by linarith, by linarith⟩
      exact le_of_tendsto' ((hnorm_cont T hT_nonneg).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Filter.Eventually.of_forall fun n ↦ (hseq_mem n).1))) fun n ↦ h_before _ (hseq_mem n)
    have h_at_T_eq : ‖x_p T - x_c‖ = B := by
      refine le_antisymm h_at_T_le ?_
      by_contra hltB
      push Not at hltB
      obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousWithinAt_iff.mp (hnorm_cont T hT_nonneg))
        (B - ‖x_p T - x_c‖) (sub_pos.mpr hltB)
      have h_le_inf : T + δ ≤ T := by
        refine le_csInf hE_ne fun t ht ↦ ?_
        by_contra hlt
        push Not at hlt
        by_cases htT : t < T
        · exact not_lt_of_ge (h_before t ⟨ht.1, htT⟩) ht.2
        · push Not at htT
          have h1 := hδ ht.1 (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htT)]; linarith)
          rw [Real.dist_eq, abs_lt] at h1
          linarith [ht.2]
      linarith
    -- Step 4: Apply the perturbation bound on [0, T] to obtain the contradiction B < B
    have h_stay : ∀ t ∈ Set.Icc 0 T,
        x t ∈ Metric.closedBall x_c B ∧ x_p t ∈ Metric.closedBall x_c B := fun t ht ↦ by
      refine ⟨hx_closed t ht.1, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · exact h_before t ⟨ht.1, hlt⟩
      · exact h_at_T_le
    have hbound := h_rob T hT_nonneg h_stay T ⟨hT_nonneg, le_rfl⟩
    have hexp_le : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hdiff_le : ‖x T - x_p T‖ ≤ χ * b + D * χ / lam := by
      have hχ_nn : 0 ≤ χ := by linarith
      have h1 : χ * ‖x 0 - x_p 0‖ * Real.exp (-lam * T) ≤ χ * b * 1 :=
        le_trans (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hχ_nn (norm_nonneg _)))
          (by nlinarith)
      linarith
    have hxT := hx_ball T hT_nonneg
    rw [Metric.mem_ball, dist_eq_norm] at hxT
    have htri : ‖x_p T - x_c‖ ≤ ‖x T - x_p T‖ + ‖x T - x_c‖ := by
      calc ‖x_p T - x_c‖ = ‖(x_p T - x T) + (x T - x_c)‖ := by abel_nf
        _ ≤ ‖x_p T - x T‖ + ‖x T - x_c‖ := norm_add_le _ _
        _ = ‖x T - x_p T‖ + ‖x T - x_c‖ := by rw [norm_sub_rev]
    have hmul : χ * D / lam = D * χ / lam := by ring
    linarith
  exact ⟨h_inv, fun t ht ↦ h_rob t ht (fun τ hτ ↦ ⟨hx_closed τ hτ.1, h_inv τ hτ.1⟩) t ⟨ht, le_rfl⟩⟩

/-- **Partial contraction perturbation robustness** (Wang and Slotine 2005).
Assumes an explicit `C²` homotopy `γ` in `S` connecting `x` and `x_p` via the virtual system, and
a directional variation condition `hM_var` requiring the spatial derivative `∂_x M` along the
disturbance to be negative semidefinite on `S` (automatically satisfied when `M` is
state-independent). -/
theorem partiallyContracting_perturbation_bound
    {f d : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin m) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))} {x x_p : ℝ → EuclideanSpace ℝ (Fin m)}
    {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin m)} {lam μ_min μ_max χ D T : ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lam) (hμ_min : 0 < μ_min) (hμ_le : μ_min ≤ μ_max)
    (hχ : Real.sqrt (μ_max / μ_min) ≤ χ) (hD : 0 ≤ D) (hS_conv : Convex ℝ S)
    (hg_diag : ∀ z : EuclideanSpace ℝ (Fin m), ∀ t : ℝ, g z z t = f z t)
    (h_cont : IsContractingOn (fun y t ↦ g y (x t) t) M S lam)
    (hM_diff : ContDiff ℝ 1 (Function.uncurry M))
    (hM_symm : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → (M z t).IsSymm)
    (hM_bounds : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin m),
      μ_min * ‖v‖ ^ 2 ≤ metricNormSq (M z t) v ∧ metricNormSq (M z t) v ≤ μ_max * ‖v‖ ^ 2)
    (hg_diff : ∀ t ∈ Set.Icc 0 T, Differentiable ℝ (fun y ↦ g y (x t) t))
    (hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ S) (hxp_mem : ∀ t ∈ Set.Icc 0 T, x_p t ∈ S)
    (hx_ode : ∀ t ∈ Set.Icc 0 T, deriv x t = f (x t) t)
    (hxp_ode : ∀ t ∈ Set.Icc 0 T, deriv x_p t = f (x_p t) t + d (x_p t) t)
    (h_dist : ∀ t ∈ Set.Icc 0 T, ‖(f (x_p t) t - g (x_p t) (x t) t) + d (x_p t) t‖ ≤ D)
    (hγ_smooth : ContDiff ℝ 2 (Function.uncurry γ))
    (hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 T, γ s t ∈ S)
    (hγ_zero : ∀ t ∈ Set.Icc 0 T, γ 0 t = x t) (hγ_one : ∀ t ∈ Set.Icc 0 T, γ 1 t = x_p t)
    (hγ_init : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s 0 = (1 - s) • x 0 + s • x_p 0)
    (hγ_ode : ∀ s : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ γ s τ) t =
        g (γ s t) (x t) t + s • ((f (x_p t) t - g (x_p t) (x t) t) + d (x_p t) t))
    (hM_var : ∀ z ∈ S, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ v : EuclideanSpace ℝ (Fin m),
      s * metricForm (fderiv ℝ (fun y ↦ M y t) z
        ((f (x_p t) t - g (x_p t) (x t) t) + d (x_p t) t)) v v ≤ 0) :
    ∀ t ∈ Set.Icc 0 T,
      ‖x t - x_p t‖ ≤ χ * ‖x 0 - x_p 0‖ * Real.exp (-lam * t) + D * χ / lam := by
  refine contracting_perturbation_bound (f := fun y t ↦ g y (x t) t)
    (d := fun y t ↦ (f y t - g y (x t) t) + d y t) hT hlam hμ_min hμ_le hχ hD hS_conv h_cont
    hM_diff hM_symm hM_bounds hg_diff hx_mem hxp_mem ?_ ?_ h_dist hγ_smooth hγ_mem hγ_zero
    hγ_one hγ_init hγ_ode hM_var
  · intro t ht; rw [hx_ode t ht, hg_diag]
  · intro t ht; rw [hxp_ode t ht]; abel

end Dynamics
