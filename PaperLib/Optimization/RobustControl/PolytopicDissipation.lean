/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.RobustControl.BoundedReal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Polytopic Vertex LMIs, Quadratic $\mathcal{L}_2$-Gain Dissipation, and Witnesses

For affine matrix-valued parameterizations on convex hulls and time-varying continuous-time linear
parameter-varying (LPV) state-space realizations `(A(t), B(t), C(t), D(t))` over `ℝ`, this module
establishes polytopic vertex sufficiency and necessity for strict negative definiteness and
negative semidefiniteness of matrix LMIs, pointwise and finite-horizon integral quadratic
$\mathcal{L}_2$-gain dissipation inequalities along differentiable trajectories, and concrete
two-state $\mathcal{H}_\infty$ benchmark and sharpness witnesses on `Fin 2`.

## Main declarations

- **Polytopic LMIs and quadratic dissipation**: `Matrix.forall_mem_convexHull_neg_posDef_iff`,
  `Matrix.forall_mem_convexHull_le_zero_iff`, `Matrix.lpv_quadratic_dissipation_pointwise`, and
  `Matrix.lpv_quadratic_dissipation_integral`.
- **Two-state benchmark and sharpness witnesses on `Fin 2`**: `Matrix.brlWitnessA`,
  `Matrix.brlWitnessB`, `Matrix.brlWitnessC`, `Matrix.brlWitnessD` (with `_def`/`_apply` lemmas),
  `Matrix.isHurwitzStable_brlWitnessA`, `Matrix.freqResponseMatrix_brlWitness_apply`,
  `Matrix.l2_opNorm_freqResponseMatrix_brlWitness_zero`,
  `Matrix.l2_opNorm_freqResponseMatrix_brlWitness_le_one`,
  `Matrix.exists_posDef_brlThreeBlockMatrix_brlWitness_of_gt`,
  `Matrix.exists_posDef_brlThreeBlockMatrix_brlWitness_two`,
  `Matrix.not_exists_posDef_brlThreeBlockMatrix_brlWitness_of_mem_Ioc`, and
  `Matrix.not_exists_posDef_brlThreeBlockMatrix_brlWitness_one`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix MatrixOrder ComplexOrder

namespace Matrix

/-! ### 1. Polytopic Vertex Equivalence and Quadratic $\mathcal{L}_2$-Gain Dissipation -/

section PolytopicAndDissipation

/-- **Polytopic strict LMI vertex equivalence**: for an affine matrix-valued map
`M : E →ᵃ[ℝ] Matrix q q ℝ` and a vertex set `V : Set E`, `(-M ρ).PosDef` holds for all
`ρ ∈ convexHull ℝ V` if and only if `(-M v).PosDef` holds at every vertex `v ∈ V`. -/
theorem forall_mem_convexHull_neg_posDef_iff {E q : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E →ᵃ[ℝ] Matrix q q ℝ) (V : Set E) :
    (∀ ρ ∈ convexHull ℝ V, (-M ρ).PosDef) ↔ ∀ v ∈ V, (-M v).PosDef :=
  ⟨fun h v hv ↦ h v (subset_convexHull ℝ V hv),
   fun hV ↦ convexHull_min (fun v hv ↦ hV v hv) (Convex.affine_preimage M convex_setOf_neg_posDef)⟩

/-- **Polytopic non-strict LMI vertex equivalence**: for an affine matrix-valued map
`M : E →ᵃ[ℝ] Matrix q q ℝ` and a vertex set `V : Set E`, `M ρ ≤ 0` holds for all
`ρ ∈ convexHull ℝ V` if and only if `M v ≤ 0` holds at every vertex `v ∈ V`. -/
theorem forall_mem_convexHull_le_zero_iff {E q : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E →ᵃ[ℝ] Matrix q q ℝ) (V : Set E) :
    (∀ ρ ∈ convexHull ℝ V, M ρ ≤ 0) ↔ ∀ v ∈ V, M v ≤ 0 :=
  ⟨fun h v hv ↦ h v (subset_convexHull ℝ V hv),
   fun hV ↦ convexHull_min (fun v hv ↦ hV v hv) (Convex.affine_preimage M convex_setOf_le_zero)⟩

/-- **Pointwise quadratic $\mathcal{L}_2$-gain dissipation**: along a differentiable trajectory
`e' t = A t *ᵥ e t + B t *ᵥ w t` with output `ε t = C t *ᵥ e t + D t *ᵥ w t`, if `X.PosDef` and
`brlMatrix (A t) (B t) (C t) (D t) γ X ≤ 0`, then the quadratic storage `V(s) = e s ⬝ᵥ (X *ᵥ e s)`
satisfies `HasDerivAt` with derivative at most `γ ^ 2 * ‖WithLp.toLp 2 (w t)‖ ^ 2 -
‖WithLp.toLp 2 (ε t)‖ ^ 2`. -/
theorem lpv_quadratic_dissipation_pointwise
    {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {C : ℝ → Matrix p n ℝ} {D : ℝ → Matrix p m ℝ}
    {γ : ℝ} {X : Matrix n n ℝ} (hX : X.PosDef)
    {e : ℝ → n → ℝ} {w : ℝ → m → ℝ} {ε : ℝ → p → ℝ} {t : ℝ}
    (hBRL : brlMatrix (A t) (B t) (C t) (D t) γ X ≤ 0)
    (he : HasDerivAt e (A t *ᵥ e t + B t *ᵥ w t) t)
    (hε : ε t = C t *ᵥ e t + D t *ᵥ w t) :
    HasDerivAt (fun s ↦ e s ⬝ᵥ (X *ᵥ e s))
      ((A t *ᵥ e t + B t *ᵥ w t) ⬝ᵥ (X *ᵥ e t) + e t ⬝ᵥ (X *ᵥ (A t *ᵥ e t + B t *ᵥ w t))) t ∧
      (A t *ᵥ e t + B t *ᵥ w t) ⬝ᵥ (X *ᵥ e t) + e t ⬝ᵥ (X *ᵥ (A t *ᵥ e t + B t *ᵥ w t)) ≤
        γ ^ 2 * ‖WithLp.toLp 2 (w t)‖ ^ 2 - ‖WithLp.toLp 2 (ε t)‖ ^ 2 := by
  have hX_symm : X.IsSymm := isHermitian_iff_isSelfAdjoint.mp hX.isHermitian
  refine ⟨?_, ?_⟩
  · have hcoord : ∀ i : n, HasDerivAt (fun s ↦ e s i) ((A t *ᵥ e t + B t *ᵥ w t) i) t := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t he
    have hterm : ∀ i : n, HasDerivAt (fun s ↦ e s i * (X *ᵥ e s) i)
        ((A t *ᵥ e t + B t *ᵥ w t) i * (X *ᵥ e t) i +
          e t i * (X *ᵥ (A t *ᵥ e t + B t *ᵥ w t)) i) t := fun i ↦ by
      have hrow : HasDerivAt (fun s ↦ ∑ j : n, X i j * e s j)
          (∑ j : n, X i j * (A t *ᵥ e t + B t *ᵥ w t) j) t :=
        HasDerivAt.fun_sum fun j _ ↦ (hcoord j).const_mul (X i j)
      simpa only [Matrix.mulVec, dotProduct] using (hcoord i).fun_mul hrow
    simpa only [dotProduct, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  · let z : (n ⊕ m) → ℝ := Sum.elim (e t) (w t)
    have hneg_psd : (-brlMatrix (A t) (B t) (C t) (D t) γ X).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (by simpa using sub_nonneg.mpr hBRL)
    have hquad_nonpos : z ⬝ᵥ (brlMatrix (A t) (B t) (C t) (D t) γ X *ᵥ z) ≤ 0 := by
      have hnonneg := hneg_psd.dotProduct_mulVec_nonneg z
      rw [star_trivial, neg_mulVec, dotProduct_neg] at hnonneg
      linarith
    have hε_norm : ‖WithLp.toLp 2 (ε t)‖ ^ 2 = ε t ⬝ᵥ ε t := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sq_abs, sq]
    have hw_norm : ‖WithLp.toLp 2 (w t)‖ ^ 2 = w t ⬝ᵥ w t := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sq_abs, sq]
    have hquad_split :
        z ⬝ᵥ (brlMatrix (A t) (B t) (C t) (D t) γ X *ᵥ z) =
          e t ⬝ᵥ ((X * A t + (A t)ᵀ * X + (C t)ᵀ * C t) *ᵥ e t) +
            e t ⬝ᵥ ((X * B t + (C t)ᵀ * D t) *ᵥ w t) +
            w t ⬝ᵥ (((B t)ᵀ * X + (D t)ᵀ * C t) *ᵥ e t) +
            w t ⬝ᵥ (((D t)ᵀ * D t - γ ^ 2 • (1 : Matrix m m ℝ)) *ᵥ w t) := by
      simp only [z, brlMatrix_def, Fintype.sum_sum_type, dotProduct, mulVec,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Sum.elim_inl, Sum.elim_inr, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      abel
    have hdotT_nn : ∀ (M : Matrix n n ℝ) (u v : n → ℝ), u ⬝ᵥ (Mᵀ *ᵥ v) = (M *ᵥ u) ⬝ᵥ v :=
      fun M u v ↦ by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hdotT_nm : ∀ (M : Matrix n m ℝ) (u : m → ℝ) (v : n → ℝ), u ⬝ᵥ (Mᵀ *ᵥ v) = (M *ᵥ u) ⬝ᵥ v :=
      fun M u v ↦ by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hdotT_pn : ∀ (M : Matrix p n ℝ) (u : n → ℝ) (v : p → ℝ), u ⬝ᵥ (Mᵀ *ᵥ v) = (M *ᵥ u) ⬝ᵥ v :=
      fun M u v ↦ by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hdotT_pm : ∀ (M : Matrix p m ℝ) (u : m → ℝ) (v : p → ℝ), u ⬝ᵥ (Mᵀ *ᵥ v) = (M *ᵥ u) ⬝ᵥ v :=
      fun M u v ↦ by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h11 : e t ⬝ᵥ ((X * A t + (A t)ᵀ * X + (C t)ᵀ * C t) *ᵥ e t) =
        (A t *ᵥ e t) ⬝ᵥ (X *ᵥ e t) + e t ⬝ᵥ (X *ᵥ (A t *ᵥ e t)) +
          (C t *ᵥ e t) ⬝ᵥ (C t *ᵥ e t) := by
      rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
        ← Matrix.mulVec_mulVec (M := X), ← Matrix.mulVec_mulVec (M := (A t)ᵀ),
        ← Matrix.mulVec_mulVec (M := (C t)ᵀ), hdotT_nn (A t), hdotT_pn (C t)]
      abel
    have h12 : e t ⬝ᵥ ((X * B t + (C t)ᵀ * D t) *ᵥ w t) =
        (B t *ᵥ w t) ⬝ᵥ (X *ᵥ e t) + (C t *ᵥ e t) ⬝ᵥ (D t *ᵥ w t) := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec (M := X),
        ← Matrix.mulVec_mulVec (M := (C t)ᵀ), hdotT_pn (C t)]
      refine congrArg (· + (C t *ᵥ e t) ⬝ᵥ (D t *ᵥ w t)) ?_
      rw [← hX_symm.eq, hdotT_nn X, dotProduct_comm, hX_symm.eq]
    have h21 : w t ⬝ᵥ (((B t)ᵀ * X + (D t)ᵀ * C t) *ᵥ e t) =
        e t ⬝ᵥ (X *ᵥ (B t *ᵥ w t)) + (C t *ᵥ e t) ⬝ᵥ (D t *ᵥ w t) := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec (M := (B t)ᵀ),
        ← Matrix.mulVec_mulVec (M := (D t)ᵀ), hdotT_nm (B t), hdotT_pm (D t)]
      refine congrArg₂ (· + ·) ?_ (dotProduct_comm _ _)
      rw [← hX_symm.eq, hdotT_nn X, dotProduct_comm, hX_symm.eq]
    have h22 : w t ⬝ᵥ (((D t)ᵀ * D t - γ ^ 2 • (1 : Matrix m m ℝ)) *ᵥ w t) =
        (D t *ᵥ w t) ⬝ᵥ (D t *ᵥ w t) - γ ^ 2 * (w t ⬝ᵥ w t) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec (M := (D t)ᵀ),
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hderiv_split :
        (A t *ᵥ e t + B t *ᵥ w t) ⬝ᵥ (X *ᵥ e t) + e t ⬝ᵥ (X *ᵥ (A t *ᵥ e t + B t *ᵥ w t)) =
          (A t *ᵥ e t) ⬝ᵥ (X *ᵥ e t) + (B t *ᵥ w t) ⬝ᵥ (X *ᵥ e t) +
            e t ⬝ᵥ (X *ᵥ (A t *ᵥ e t)) + e t ⬝ᵥ (X *ᵥ (B t *ᵥ w t)) := by
      rw [add_dotProduct, Matrix.mulVec_add, dotProduct_add]; ring
    have heps_split :
        ε t ⬝ᵥ ε t = (C t *ᵥ e t) ⬝ᵥ (C t *ᵥ e t) + 2 * ((C t *ᵥ e t) ⬝ᵥ (D t *ᵥ w t)) +
          (D t *ᵥ w t) ⬝ᵥ (D t *ᵥ w t) := by
      rw [hε, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm (D t *ᵥ w t) (C t *ᵥ e t)]; ring
    rw [hε_norm, hw_norm]
    linarith only [hquad_nonpos, hquad_split, h11, h12, h21, h22, hderiv_split, heps_split]

/-- **Integral quadratic $\mathcal{L}_2$-gain dissipation on `[0, T]`**: if `0 ≤ T`, `X.PosDef`,
`brlMatrix (A t) (B t) (C t) (D t) γ X ≤ 0` on `Set.Icc 0 T`, `A, B, C, D, w` are continuous on
`Set.Icc 0 T`, and `e' t = A t *ᵥ e t + B t *ᵥ w t`, `ε t = C t *ᵥ e t + D t *ᵥ w t` on
`Set.Icc 0 T`, then
`e T ⬝ᵥ (X *ᵥ e T) + ∫ t in 0..T, ‖WithLp.toLp 2 (ε t)‖ ^ 2 ≤
  e 0 ⬝ᵥ (X *ᵥ e 0) + γ ^ 2 * ∫ t in 0..T, ‖WithLp.toLp 2 (w t)‖ ^ 2`. -/
theorem lpv_quadratic_dissipation_integral
    {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {C : ℝ → Matrix p n ℝ} {D : ℝ → Matrix p m ℝ}
    {γ T : ℝ} (hT : 0 ≤ T) {X : Matrix n n ℝ} (hX : X.PosDef)
    {e : ℝ → n → ℝ} {w : ℝ → m → ℝ} {ε : ℝ → p → ℝ}
    (hA_cont : ContinuousOn A (Set.Icc 0 T)) (hB_cont : ContinuousOn B (Set.Icc 0 T))
    (hC_cont : ContinuousOn C (Set.Icc 0 T)) (hD_cont : ContinuousOn D (Set.Icc 0 T))
    (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hBRL : ∀ t ∈ Set.Icc 0 T, brlMatrix (A t) (B t) (C t) (D t) γ X ≤ 0)
    (he : ∀ t ∈ Set.Icc 0 T, HasDerivAt e (A t *ᵥ e t + B t *ᵥ w t) t)
    (hε : ∀ t ∈ Set.Icc 0 T, ε t = C t *ᵥ e t + D t *ᵥ w t) :
    e T ⬝ᵥ (X *ᵥ e T) + ∫ t in (0 : ℝ)..T, ‖WithLp.toLp 2 (ε t)‖ ^ 2 ≤
      e 0 ⬝ᵥ (X *ᵥ e 0) + γ ^ 2 * ∫ t in (0 : ℝ)..T, ‖WithLp.toLp 2 (w t)‖ ^ 2 := by
  let V : ℝ → ℝ := fun s ↦ e s ⬝ᵥ (X *ᵥ e s)
  let dV : ℝ → ℝ := fun t ↦
    (A t *ᵥ e t + B t *ᵥ w t) ⬝ᵥ (X *ᵥ e t) + e t ⬝ᵥ (X *ᵥ (A t *ᵥ e t + B t *ᵥ w t))
  have he_cont : ContinuousOn e (Set.Icc 0 T) :=
    fun t ht ↦ (he t ht).continuousAt.continuousWithinAt
  have hdV_cont : ContinuousOn dV (Set.Icc 0 T) := by dsimp [dV]; fun_prop
  have hw_sq_cont : ContinuousOn (fun t ↦ ‖WithLp.toLp 2 (w t)‖ ^ 2) (Set.Icc 0 T) := by
    have heq : (fun t ↦ ‖WithLp.toLp 2 (w t)‖ ^ 2) = fun t ↦ ∑ j : m, w t j ^ 2 := by
      funext t; rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    rw [heq]; fun_prop
  have hε_sq_cont : ContinuousOn (fun t ↦ ‖WithLp.toLp 2 (ε t)‖ ^ 2) (Set.Icc 0 T) := by
    refine ContinuousOn.congr (by fun_prop : ContinuousOn
        (fun t ↦ ∑ i : p, (C t *ᵥ e t + D t *ᵥ w t) i ^ 2) (Set.Icc 0 T)) fun t ht ↦ ?_
    rw [hε t ht, EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have hdV_int : IntervalIntegrable dV volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdV_cont.integrableOn_Icc
  have hw_int : IntervalIntegrable (fun t ↦ ‖WithLp.toLp 2 (w t)‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hw_sq_cont.integrableOn_Icc
  have hε_int : IntervalIntegrable (fun t ↦ ‖WithLp.toLp 2 (ε t)‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hε_sq_cont.integrableOn_Icc
  have hftc : ∫ t in (0 : ℝ)..T, dV t = V T - V 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) hdV_int
    rw [Set.uIcc_of_le hT] at ht
    exact (lpv_quadratic_dissipation_pointwise hX (hBRL t ht) (he t ht) (hε t ht)).1
  have hmono : ∫ t in (0 : ℝ)..T, dV t ≤
      ∫ t in (0 : ℝ)..T, (γ ^ 2 * ‖WithLp.toLp 2 (w t)‖ ^ 2 - ‖WithLp.toLp 2 (ε t)‖ ^ 2) :=
    intervalIntegral.integral_mono_on hT hdV_int ((hw_int.const_mul _).sub hε_int) fun t ht ↦
      (lpv_quadratic_dissipation_pointwise hX (hBRL t ht) (he t ht) (hε t ht)).2
  rw [hftc, intervalIntegral.integral_sub (hw_int.const_mul _) hε_int,
    intervalIntegral.integral_const_mul] at hmono
  dsimp [V] at hmono; linarith only [hmono]

end PolytopicAndDissipation

/-! ### 2. Concrete Two-State $\mathcal{H}_\infty$ Benchmark and Sharpness Witnesses on `Fin 2` -/

section FinTwoWitnesses

open scoped Matrix.Norms.L2Operator

/-- Decoupled Hurwitz state matrix `diagonal ![-1, -2]` for the two-state $\mathcal{H}_\infty$
benchmark. -/
@[expose] def brlWitnessA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), -2]

/-- Definitional expansion of `Matrix.brlWitnessA`. -/
theorem brlWitnessA_def : brlWitnessA = Matrix.diagonal ![(-1 : ℝ), -2] := rfl

/-- Single-channel input matrix `[[1], [1]]` for the two-state $\mathcal{H}_\infty$ benchmark. -/
@[expose] def brlWitnessB : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `Matrix.brlWitnessB`. -/
theorem brlWitnessB_def : brlWitnessB = Matrix.of fun _ _ ↦ 1 := rfl

/-- Entrywise evaluation of `Matrix.brlWitnessB`. -/
@[simp, grind =]
theorem brlWitnessB_apply (i : Fin 2) (j : Fin 1) : brlWitnessB i j = 1 := rfl

/-- First-coordinate output matrix `[[1, 0]]` for the two-state $\mathcal{H}_\infty$ benchmark. -/
@[expose] def brlWitnessC : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional expansion of `Matrix.brlWitnessC`. -/
theorem brlWitnessC_def : brlWitnessC = Matrix.of fun _ j ↦ if j = 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.brlWitnessC`. -/
@[simp, grind =]
theorem brlWitnessC_apply (i : Fin 1) (j : Fin 2) : brlWitnessC i j = if j = 0 then 1 else 0 := rfl

/-- Zero feedthrough matrix `0 : Matrix (Fin 1) (Fin 1) ℝ` for the two-state $\mathcal{H}_\infty$
benchmark. -/
@[expose] def brlWitnessD : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Definitional expansion of `Matrix.brlWitnessD`. -/
theorem brlWitnessD_def : brlWitnessD = (0 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Entrywise evaluation of `Matrix.brlWitnessD`. -/
@[simp, grind =]
theorem brlWitnessD_apply (i j : Fin 1) : brlWitnessD i j = 0 := rfl

/-- The benchmark drift matrix `brlWitnessA` is Hurwitz stable. -/
theorem isHurwitzStable_brlWitnessA : brlWitnessA.IsHurwitzStable := by
  rw [brlWitnessA_def, isHurwitzStable_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- Exact scalar entry `(Complex.I * ω + 1)⁻¹` of the frequency-response matrix of
`(brlWitnessA, brlWitnessB, brlWitnessC, brlWitnessD)`. -/
theorem freqResponseMatrix_brlWitness_apply (ω : ℝ) (i j : Fin 1) :
    freqResponseMatrix brlWitnessA brlWitnessB brlWitnessC brlWitnessD ω i j =
      (Complex.I * (ω : ℂ) + 1)⁻¹ := by
  fin_cases i; fin_cases j; let s : ℂ := Complex.I * (ω : ℂ)
  have hdiag :
      s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - brlWitnessA.map (algebraMap ℝ ℂ) =
        Matrix.diagonal ![s + 1, s + 2] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [brlWitnessA_def, s, sub_eq_add_neg]
  have hinv_diag :
      (Matrix.diagonal ![s + 1, s + 2])⁻¹ = Matrix.diagonal ![(s + 1)⁻¹, (s + 2)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    have hs1 : s + 1 ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp [s] at hre
    have hs2 : s + 2 ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp [s] at hre
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hs1, mul_inv_cancel₀ hs2]
  rw [freqResponseMatrix_def, transferMatrix_def, hdiag, hinv_diag]
  simp [brlWitnessB_def, brlWitnessC_def, brlWitnessD_def, Matrix.mul_apply, Fin.sum_univ_two, s]

private lemma l2_opNorm_fin_one_eq_norm_apply (M : Matrix (Fin 1) (Fin 1) ℂ) : ‖M‖ = ‖M 0 0‖ := by
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.sum_univ_one,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have h0 : (M.toEuclideanLin x).ofLp 0 = M 0 0 * x.ofLp 0 := by
      simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct]
    change ‖(M.toEuclideanLin x).ofLp 0‖ ≤ ‖M 0 0‖ * ‖x.ofLp 0‖
    rw [h0, norm_mul]
  · simpa using Matrix.norm_apply_le_l2_opNorm M 0 0

/-- At zero frequency `ω = 0`, the frequency response of `(brlWitnessA, brlWitnessB, brlWitnessC,
brlWitnessD)` has `ℓ₂` operator norm `1`. -/
theorem l2_opNorm_freqResponseMatrix_brlWitness_zero :
    ‖freqResponseMatrix brlWitnessA brlWitnessB brlWitnessC brlWitnessD 0‖ = 1 := by
  rw [l2_opNorm_fin_one_eq_norm_apply, freqResponseMatrix_brlWitness_apply]; simp

/-- For all `ω : ℝ`, the frequency response of `(brlWitnessA, brlWitnessB, brlWitnessC,
brlWitnessD)` has `ℓ₂` operator norm at most `1`. -/
theorem l2_opNorm_freqResponseMatrix_brlWitness_le_one (ω : ℝ) :
    ‖freqResponseMatrix brlWitnessA brlWitnessB brlWitnessC brlWitnessD ω‖ ≤ 1 := by
  rw [l2_opNorm_fin_one_eq_norm_apply, freqResponseMatrix_brlWitness_apply, norm_inv]
  exact inv_le_one_of_one_le₀ (by simpa using Complex.abs_re_le_norm (Complex.I * (ω : ℂ) + 1))

/-- For every attenuation bound `γ > 1`, the three-block Bounded Real Lemma LMI is feasible on
`(brlWitnessA, brlWitnessB, brlWitnessC)`. -/
theorem exists_posDef_brlThreeBlockMatrix_brlWitness_of_gt {γ : ℝ} (hγ : 1 < γ) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      X.PosDef ∧ (-brlThreeBlockMatrix brlWitnessA brlWitnessB brlWitnessC γ X).PosDef := by
  refine (boundedReal_iff_exists_posDef_brlThreeBlockMatrix (zero_lt_one.trans hγ)).mp
    ⟨isHurwitzStable_brlWitnessA, (γ - 1) / 2, ⟨by linarith, by linarith⟩, fun ω ↦ ?_⟩
  have h1 := l2_opNorm_freqResponseMatrix_brlWitness_le_one ω
  rw [← brlWitnessD_def]; linarith

/-- Concrete feasibility witness at `γ = 2` for the three-block Bounded Real Lemma LMI on
`(brlWitnessA, brlWitnessB, brlWitnessC)`. -/
theorem exists_posDef_brlThreeBlockMatrix_brlWitness_two :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      X.PosDef ∧ (-brlThreeBlockMatrix brlWitnessA brlWitnessB brlWitnessC 2 X).PosDef :=
  exists_posDef_brlThreeBlockMatrix_brlWitness_of_gt (by norm_num)

/-- For every `γ ∈ (0, 1]`, the three-block Bounded Real Lemma LMI is infeasible on
`(brlWitnessA, brlWitnessB, brlWitnessC)`. -/
theorem not_exists_posDef_brlThreeBlockMatrix_brlWitness_of_mem_Ioc
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      X.PosDef ∧ (-brlThreeBlockMatrix brlWitnessA brlWitnessB brlWitnessC γ X).PosDef := by
  intro hfeas
  obtain ⟨-, δ, ⟨hδ₀, _⟩, hbound⟩ :=
    (boundedReal_iff_exists_posDef_brlThreeBlockMatrix hγ.1).mpr hfeas
  have h0 := hbound 0
  rw [← brlWitnessD_def, l2_opNorm_freqResponseMatrix_brlWitness_zero] at h0
  linarith [hγ.2]

/-- Concrete sharpness/infeasibility witness at `γ = 1` for the three-block Bounded Real Lemma LMI
on `(brlWitnessA, brlWitnessB, brlWitnessC)`. -/
theorem not_exists_posDef_brlThreeBlockMatrix_brlWitness_one :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      X.PosDef ∧ (-brlThreeBlockMatrix brlWitnessA brlWitnessB brlWitnessC 1 X).PosDef :=
  not_exists_posDef_brlThreeBlockMatrix_brlWitness_of_mem_Ioc ⟨zero_lt_one, le_rfl⟩

end FinTwoWitnesses

end Matrix
