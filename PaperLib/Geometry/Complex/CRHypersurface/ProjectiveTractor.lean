/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.LinearHolomorphicFrobenius
public import PaperLib.Geometry.Complex.CRHypersurface.C2CottonDuality
public import PaperLib.Geometry.Complex.CRHypersurface.HyperplaneSegreRigidity
public import PaperLib.Geometry.Complex.CRHypersurface.ThomasWeylCotton

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Projective Tractor Connection, Holomorphic Straightening, and CR Pseudosphericity

This module constructs the rank-`(n + 2)` linear projective tractor connection associated to a
trace-free symmetric normal Thomas projective connection `P_conn` on `(Fin n → ℂ) × ℂ`, proves its
local Frobenius integrability whenever `projWeyl P_conn = 0` and `projCotton P_conn = 0`, and
straightens any complexified CR graphing function `Θ` whose second `z`-partials equal
`thomasJetPoly P_conn` into an affine-linear-in-`Z` graphing function via rank-`(n + 1)` sheet ODE
uniqueness, establishing the sufficiency half of both the `ℂ²` and `ℂ^{n+1}` criteria.

## Main definitions and results
* `PaperLib.Geometry.Complex.CRHypersurface.tractorDirCLM`, `tractorConnCLM`
* `PaperLib.Geometry.Complex.CRHypersurface.isFrobeniusIntegrableAt_tractorConnCLM`
* `PaperLib.Geometry.Complex.CRHypersurface.isSomePseudoSphericalAt_of_thomasJetPoly_flat`
* `PaperLib.Geometry.Complex.CRHypersurface.isSomePseudoSphericalAt_zero_of_isSegreHachtroudiFlatAt`
* `PaperLib.Geometry.Complex.CRHypersurface.isSphericalAt_zero_of_isSegreSphericalAt`

## References
* T. Y. Thomas, *On the projective and equi-projective geometries of paths*, PNAS 11 (1925).
* M. Hachtroudi, *Les espaces d'éléments à connexion projective normale*, Hermann, Paris (1937).
* S. S. Chern and J. K. Moser, *Real hypersurfaces in complex manifolds*, Acta Math. 133 (1974).
-/

public section

open Complex Filter Function Matrix Metric Set Topology

namespace PaperLib.Geometry.Complex.CRHypersurface

open PaperLib.Geometry.CRHypersurface (IsSegreHachtroudiFlatAt IsSegreSphericalAt
  hachtroudiOperator kroneckerDelta kroneckerDelta_def sum_kroneckerDelta_right_mul)

/-! ### Part 1: Rank-`(n + 2)` Linear Projective Tractor Connection and Flatness -/

section TractorConnection

private noncomputable def elemCLM {m : ℕ} (A B : Fin m) : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    if i = A then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) B else 0

private lemma elemCLM_apply {m : ℕ} (A B : Fin m) (y : Fin m → ℂ) (i : Fin m) :
    elemCLM A B y i = if i = A then y B else 0 := by
  simp only [elemCLM, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

private noncomputable def smulRightConstCLM (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (φ : E →L[ℂ] ℂ) : G →L[ℂ] (E →L[ℂ] G) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ φ.smulRight g
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ smul_add _ _ _
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ smul_comm _ _ _ }
    ‖φ‖ fun g ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg φ) (norm_nonneg g)) fun v ↦ by
        change ‖(φ.smulRight g) v‖ ≤ ‖φ‖ * ‖g‖ * ‖v‖
        rw [ContinuousLinearMap.smulRight_apply, norm_smul]
        exact (mul_le_mul_of_nonneg_right (φ.le_opNorm v) (norm_nonneg g)).trans_eq (by ring)

private lemma smulRightConstCLM_apply {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (φ : E →L[ℂ] ℂ) (g : G) (v : E) :
    smulRightConstCLM E G φ g v = φ v • g := rfl

private noncomputable def constSmulCLM (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    (g₀ : G) : ℂ →L[ℂ] G :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight g₀

private lemma constSmulCLM_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (g₀ : G) (c : ℂ) : constSmulCLM G g₀ c = c • g₀ := rfl

private def baseVec {n : ℕ} (α : Fin (n + 1)) : (Fin n → ℂ) × ℂ :=
  Fin.lastCases (0, 1) (fun j ↦ (Pi.single j 1, 0)) α

private noncomputable def baseCoord {n : ℕ} (α : Fin (n + 1)) : ((Fin n → ℂ) × ℂ) →L[ℂ] ℂ :=
  Fin.lastCases (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ)
    (fun j ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).comp
      (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)) α

private lemma baseCoord_apply_last {n : ℕ} (v : (Fin n → ℂ) × ℂ) :
    baseCoord (Fin.last n) v = v.2 := by
  change (Fin.lastCases _ _ (Fin.last n) : _ →L[ℂ] ℂ) v = v.2
  rw [Fin.lastCases_last]; rfl

private lemma baseCoord_apply_castSucc {n : ℕ} (j : Fin n) (v : (Fin n → ℂ) × ℂ) :
    baseCoord (Fin.castSucc j) v = v.1 j := by
  change (Fin.lastCases _ _ (Fin.castSucc j) : _ →L[ℂ] ℂ) v = v.1 j
  rw [Fin.lastCases_castSucc]; rfl

private lemma eq_sum_baseCoord_smul {n : ℕ} (v : (Fin n → ℂ) × ℂ) :
    v = ∑ α : Fin (n + 1), baseCoord α v • baseVec α := by
  refine Prod.ext (funext fun k ↦ ?_) ?_
  · rw [Prod.fst_sum, Finset.sum_apply, Fin.sum_univ_castSucc, baseCoord_apply_last]
    simp [baseCoord_apply_castSucc, baseVec, Pi.single_apply]
  · rw [Prod.snd_sum, Fin.sum_univ_castSucc, baseCoord_apply_last]
    simp [baseCoord_apply_castSucc, baseVec]

/-- Directional matrix operator `M_α(z, w)` of the rank-`(n + 2)` linear projective tractor
connection along base coordinate `α : Fin (n + 1)`. -/
noncomputable def tractorDirCLM {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (α : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) :
    (Fin (n + 2) → ℂ) →L[ℂ] (Fin (n + 2) → ℂ) :=
  elemCLM 0 α.succ +
    ∑ β : Fin (n + 1),
      (constSmulCLM _ (elemCLM β.succ 0) (projSchouten P_conn α β zw) +
        ∑ γ : Fin (n + 1), constSmulCLM _ (elemCLM β.succ γ.succ) (P_conn γ α β zw))

/-- Evaluation of `tractorDirCLM` at component `0`. -/
@[simp]
theorem tractorDirCLM_apply_zero {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (α : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) (y : Fin (n + 2) → ℂ) :
    tractorDirCLM P_conn α zw y 0 = y α.succ := by
  have h0s : ∀ b : Fin (n + 1), (0 : Fin (n + 2)) ≠ b.succ := fun b ↦ (Fin.succ_ne_zero b).symm
  simp [tractorDirCLM, constSmulCLM_apply, elemCLM_apply, h0s]

/-- Evaluation of `tractorDirCLM` at component `β.succ`. -/
@[simp]
theorem tractorDirCLM_apply_succ {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (α β : Fin (n + 1)) (zw : (Fin n → ℂ) × ℂ) (y : Fin (n + 2) → ℂ) :
    tractorDirCLM P_conn α zw y β.succ =
      projSchouten P_conn α β zw * y 0 + ∑ γ : Fin (n + 1), P_conn γ α β zw * y γ.succ := by
  simp only [tractorDirCLM, add_apply, sum_apply, smul_apply,
    Pi.add_apply, Finset.sum_apply, constSmulCLM_apply, Pi.smul_apply, elemCLM_apply,
    Fin.succ_ne_zero, ↓reduceIte, zero_add, Fin.succ_inj, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single β]
  · simp only [↓reduceIte]
  · intro b _ hb
    have hne : ¬(β = b) := fun h ↦ hb h.symm
    simp only [hne, ↓reduceIte, Finset.sum_const_zero, add_zero]
  · intro h; exact False.elim (h (Finset.mem_univ β))

/-- Bundled linear projective tractor connection operator
`M : (Fin n → ℂ) × ℂ → ((Fin n → ℂ) × ℂ) →L[ℂ] (Fin (n + 2) → ℂ) →L[ℂ] (Fin (n + 2) → ℂ)`. -/
noncomputable def tractorConnCLM {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (zw : (Fin n → ℂ) × ℂ) :
    ((Fin n → ℂ) × ℂ) →L[ℂ] (Fin (n + 2) → ℂ) →L[ℂ] (Fin (n + 2) → ℂ) :=
  ∑ α : Fin (n + 1), smulRightConstCLM _ _ (baseCoord α) (tractorDirCLM P_conn α zw)

private lemma tractorConnCLM_apply {n : ℕ}
    (P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ)
    (zw : (Fin n → ℂ) × ℂ) (v : (Fin n → ℂ) × ℂ) (y : Fin (n + 2) → ℂ) :
    tractorConnCLM P_conn zw v y =
      ∑ α : Fin (n + 1), baseCoord α v • tractorDirCLM P_conn α zw y := by
  simp only [tractorConnCLM, sum_apply, smulRightConstCLM_apply, smul_apply]

/-- Analyticity of `tractorDirCLM` (`1 ≤ n`) wherever `P_conn` is complex-analytic. -/
theorem analyticAt_tractorDirCLM {n : ℕ} (hn : 1 ≤ n)
    {P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ}
    {zw : (Fin n → ℂ) × ℂ} (hP : ∀ γ α β, AnalyticAt ℂ (P_conn γ α β) zw)
    (α : Fin (n + 1)) :
    AnalyticAt ℂ (tractorDirCLM P_conn α) zw := by
  refine analyticAt_const.add (Finset.analyticAt_fun_sum Finset.univ fun β _ ↦ ?_)
  refine (((constSmulCLM _ (elemCLM β.succ 0)).analyticAt _).comp
    (analyticAt_projSchouten hn hP α β)).add ?_
  exact Finset.analyticAt_fun_sum Finset.univ fun γ _ ↦
    ((constSmulCLM _ (elemCLM β.succ γ.succ)).analyticAt _).comp (hP γ α β)

/-- Analyticity of `tractorConnCLM` (`1 ≤ n`) wherever `P_conn` is complex-analytic. -/
theorem analyticAt_tractorConnCLM {n : ℕ} (hn : 1 ≤ n)
    {P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ}
    {zw : (Fin n → ℂ) × ℂ} (hP : ∀ γ α β, AnalyticAt ℂ (P_conn γ α β) zw) :
    AnalyticAt ℂ (tractorConnCLM P_conn) zw :=
  Finset.analyticAt_fun_sum Finset.univ fun α _ ↦
    ((smulRightConstCLM ((Fin n → ℂ) × ℂ) ((Fin (n + 2) → ℂ) →L[ℂ] (Fin (n + 2) → ℂ))
      (baseCoord α)).analyticAt _).comp (analyticAt_tractorDirCLM hn hP α)

/-- **Frobenius flatness of `tractorConnCLM` from Weyl and Cotton vanishing.** If `1 ≤ n` and
`P_conn` is complex-analytic at `zw`, symmetric, trace-free near `zw`, and satisfies
`projWeyl P_conn = 0` and `projCotton P_conn = 0` at `zw`, then
`linearFrobeniusField (tractorConnCLM P_conn)` is complex Frobenius integrable at `(zw, y)` for
every `y : Fin (n + 2) → ℂ`. -/
theorem isFrobeniusIntegrableAt_tractorConnCLM {n : ℕ} (hn : 1 ≤ n)
    {P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ}
    {zw : (Fin n → ℂ) × ℂ}
    (hP_an : ∀ γ α β, AnalyticAt ℂ (P_conn γ α β) zw)
    (hP_symm : ∀ γ α β, P_conn γ α β = P_conn γ β α)
    (hP_tr : ∀ α, ∀ᶠ q in 𝓝 zw, ∑ γ : Fin (n + 1), P_conn γ α γ q = 0)
    (hW : ∀ ε β δ α, projWeyl P_conn ε β δ α zw = 0)
    (hC : ∀ δ α β, projCotton P_conn δ α β zw = 0)
    (y : Fin (n + 2) → ℂ) :
    TauCeti.IsFrobeniusIntegrableAt
      (PaperLib.Analysis.ODE.linearFrobeniusField (tractorConnCLM P_conn)) (zw, y) := by
  have hd_dir : ∀ α : Fin (n + 1), HasFDerivAt (tractorDirCLM P_conn α)
      (∑ β : Fin (n + 1),
        ((constSmulCLM _ (elemCLM β.succ 0)).comp (fderiv ℂ (projSchouten P_conn α β) zw) +
          ∑ γ : Fin (n + 1),
            (constSmulCLM _ (elemCLM β.succ γ.succ)).comp (fderiv ℂ (P_conn γ α β) zw))) zw := by
    intro α
    have hsum := HasFDerivAt.sum fun β (_ : β ∈ Finset.univ) ↦
      ((constSmulCLM _ (elemCLM β.succ 0)).hasFDerivAt.comp zw
        (analyticAt_projSchouten hn hP_an α β).differentiableAt.hasFDerivAt).add
        ((HasFDerivAt.sum fun γ (_ : γ ∈ Finset.univ) ↦
          (constSmulCLM _ (elemCLM β.succ γ.succ)).hasFDerivAt.comp zw
            (hP_an γ α β).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          (show (fun q ↦ ∑ γ : Fin (n + 1), constSmulCLM _ (elemCLM β.succ γ.succ)
            (P_conn γ α β q)) =ᶠ[𝓝 zw] _ from
              Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply]; rfl))
    have h0 := (hasFDerivAt_const (elemCLM 0 α.succ) zw).add
      (hsum.congr_of_eventuallyEq (show (fun q ↦ ∑ β : Fin (n + 1),
        (constSmulCLM _ (elemCLM β.succ 0) (projSchouten P_conn α β q) +
          ∑ γ : Fin (n + 1), constSmulCLM _ (elemCLM β.succ γ.succ) (P_conn γ α β q))) =ᶠ[𝓝 zw] _
        from Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply]; rfl))
    simpa only [zero_add] using h0.congr_of_eventuallyEq
      (show tractorDirCLM P_conn α =ᶠ[𝓝 zw] _ from Eventually.of_forall fun _ ↦ rfl)
  have hd_conn : HasFDerivAt (tractorConnCLM P_conn)
      (∑ α : Fin (n + 1),
        (smulRightConstCLM _ _ (baseCoord α)).comp (fderiv ℂ (tractorDirCLM P_conn α) zw)) zw := by
    have hsum := HasFDerivAt.sum fun α (_ : α ∈ Finset.univ) ↦
      (smulRightConstCLM _ _ (baseCoord α)).hasFDerivAt.comp zw
        (analyticAt_tractorDirCLM hn hP_an α).differentiableAt.hasFDerivAt
    exact hsum.congr_of_eventuallyEq (show tractorConnCLM P_conn =ᶠ[𝓝 zw] _ from
      Eventually.of_forall fun _ ↦ by simp only [tractorConnCLM, Finset.sum_apply]; rfl)
  have hd_eval_zero : ∀ δ α : Fin (n + 1),
      fderiv ℂ (tractorDirCLM P_conn α) zw (baseVec δ) y 0 = 0 := fun δ α ↦ by
    have h0s : ∀ b : Fin (n + 1), (0 : Fin (n + 2)) ≠ b.succ := fun b ↦ (Fin.succ_ne_zero b).symm
    rw [(hd_dir α).fderiv]; simp [constSmulCLM_apply, elemCLM_apply, h0s]
  have hd_eval_succ : ∀ δ α β : Fin (n + 1),
      fderiv ℂ (tractorDirCLM P_conn α) zw (baseVec δ) y β.succ =
        basePartial δ (projSchouten P_conn α β) zw * y 0 +
          ∑ γ : Fin (n + 1), basePartial δ (P_conn γ α β) zw * y γ.succ := fun δ α β ↦ by
    rw [(hd_dir α).fderiv]
    simp only [sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Pi.add_apply, Finset.sum_apply, constSmulCLM_apply,
      Pi.smul_apply, elemCLM_apply, Fin.succ_inj, smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single β]
    · simp only [↓reduceIte, basePartial_def, baseVec]
    · intro b _ hb
      have hne : ¬(β = b) := fun h ↦ hb h.symm
      simp only [hne, ↓reduceIte, Finset.sum_const_zero, add_zero]
    · intro h; exact False.elim (h (Finset.mem_univ β))
  have hcurv_basis : ∀ δ α : Fin (n + 1),
      fderiv ℂ (tractorDirCLM P_conn α) zw (baseVec δ) y +
          tractorDirCLM P_conn α zw (tractorDirCLM P_conn δ zw y) =
        fderiv ℂ (tractorDirCLM P_conn δ) zw (baseVec α) y +
          tractorDirCLM P_conn δ zw (tractorDirCLM P_conn α zw y) := by
    intro δ α
    ext A
    refine Fin.cases ?_ (fun β ↦ ?_) A
    · simp only [Pi.add_apply, hd_eval_zero, zero_add, tractorDirCLM_apply_zero,
        tractorDirCLM_apply_succ]
      rw [projSchouten_symm hP_an hP_symm hP_tr δ α]
      congr 1
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [hP_symm γ δ α]
    · simp only [Pi.add_apply, hd_eval_succ, tractorDirCLM_apply_succ, tractorDirCLM_apply_zero]
      apply eq_of_sub_eq_zero
      have hdiff :
          (basePartial δ (projSchouten P_conn α β) zw * y 0 +
              (∑ γ, basePartial δ (P_conn γ α β) zw * y γ.succ) +
            (projSchouten P_conn α β zw * y δ.succ +
              ∑ γ, P_conn γ α β zw *
                (projSchouten P_conn δ γ zw * y 0 + ∑ ε, P_conn ε δ γ zw * y ε.succ))) -
          (basePartial α (projSchouten P_conn δ β) zw * y 0 +
              (∑ γ, basePartial α (P_conn γ δ β) zw * y γ.succ) +
            (projSchouten P_conn δ β zw * y α.succ +
              ∑ γ, P_conn γ δ β zw *
                (projSchouten P_conn α γ zw * y 0 + ∑ ε, P_conn ε α γ zw * y ε.succ))) =
          projCotton P_conn δ α β zw * y 0 +
            ∑ ε : Fin (n + 1), projWeyl P_conn ε β δ α zw * y ε.succ := by
        have hkd_δ : projSchouten P_conn α β zw * y δ.succ =
            ∑ ε : Fin (n + 1),
              kroneckerDelta δ ε * projSchouten P_conn α β zw * y ε.succ := by
          simp_rw [mul_assoc, sum_kroneckerDelta_right_mul]
        have hkd_α : projSchouten P_conn δ β zw * y α.succ =
            ∑ ε : Fin (n + 1),
              kroneckerDelta α ε * projSchouten P_conn δ β zw * y ε.succ := by
          simp_rw [mul_assoc, sum_kroneckerDelta_right_mul]
        have hquad : ∀ μ₁ μ₂ : Fin (n + 1),
            (∑ γ : Fin (n + 1), P_conn γ μ₁ β zw *
              (projSchouten P_conn μ₂ γ zw * y 0 +
                ∑ ε : Fin (n + 1), P_conn ε μ₂ γ zw * y ε.succ)) =
            (∑ γ : Fin (n + 1), P_conn γ μ₁ β zw * projSchouten P_conn μ₂ γ zw) * y 0 +
              ∑ ε : Fin (n + 1),
                (∑ γ : Fin (n + 1), P_conn ε μ₂ γ zw * P_conn γ μ₁ β zw) * y ε.succ := by
          intro μ₁ μ₂
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have hw_term : ∀ ε : Fin (n + 1), projWeyl P_conn ε β δ α zw * y ε.succ =
            basePartial δ (P_conn ε α β) zw * y ε.succ -
              basePartial α (P_conn ε δ β) zw * y ε.succ +
              (∑ γ, P_conn ε δ γ zw * P_conn γ α β zw) * y ε.succ -
              (∑ γ, P_conn ε α γ zw * P_conn γ δ β zw) * y ε.succ +
              kroneckerDelta δ ε * projSchouten P_conn α β zw * y ε.succ -
              kroneckerDelta α ε * projSchouten P_conn δ β zw * y ε.succ := fun ε ↦ by
          rw [projWeyl_def, projRiemann_def, Finset.sum_sub_distrib]; ring
        rw [hkd_δ, hkd_α, hquad α δ, hquad δ α, projCotton_def]
        simp_rw [hw_term]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      rw [hdiff, hC δ α β, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun ε _ ↦ by rw [hW ε β δ α, zero_mul]
  refine PaperLib.Analysis.ODE.isFrobeniusIntegrableAt_linearFrobeniusField
    (analyticAt_tractorConnCLM hn hP_an).differentiableAt fun v w ↦ ?_
  have hexp : ∀ u₁ u₂ : (Fin n → ℂ) × ℂ,
      fderiv ℂ (tractorConnCLM P_conn) zw u₁ u₂ y +
        tractorConnCLM P_conn zw u₂ (tractorConnCLM P_conn zw u₁ y) =
      ∑ δ : Fin (n + 1), ∑ α : Fin (n + 1), (baseCoord δ u₁ * baseCoord α u₂) •
        (fderiv ℂ (tractorDirCLM P_conn α) zw (baseVec δ) y +
          tractorDirCLM P_conn α zw (tractorDirCLM P_conn δ zw y)) := by
    intro u₁ u₂
    have hu₁ := eq_sum_baseCoord_smul u₁
    rw [hd_conn.fderiv]
    conv_lhs =>
      arg 1; arg 1; arg 1; arg 2; rw [hu₁]
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      smulRightConstCLM_apply, smul_apply, map_sum, map_smul, tractorConnCLM_apply,
      Finset.smul_sum, smul_add, smul_smul]
    rw [Finset.sum_comm]
    conv_lhs => arg 1; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
  rw [hexp v w, hexp w v, Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun δ _ ↦ by
    rw [mul_comm (baseCoord α w) (baseCoord δ v), hcurv_basis δ α]

end TractorConnection

/-! ### Part 2: Conjugation Helpers and Projective Tractor Straightening -/

section ProjectiveStraightening

private noncomputable def conjCLM_Cn1 (n : ℕ) :
    ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × ℂ) :=
  LinearMap.mkContinuous
    { toFun := star
      map_add' := fun _ _ ↦ star_add _ _
      map_smul' := fun r p ↦ Prod.ext
        (funext fun j ↦ by simp [Complex.real_smul])
        (by simp [Complex.real_smul]) }
    1 fun p ↦ by
      rw [one_mul, Prod.norm_def, Prod.norm_def]
      have h1 : ‖star p.1‖ = ‖p.1‖ := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg p.1)).mpr fun j ↦ ?_)
          ((pi_norm_le_iff_of_nonneg (norm_nonneg (star p.1))).mpr fun j ↦ ?_)
        · simpa using norm_le_pi_norm p.1 j
        · simpa using norm_le_pi_norm (star p.1) j
      change max ‖(star p).1‖ ‖(star p).2‖ ≤ max ‖p.1‖ ‖p.2‖
      rw [Prod.fst_star, Prod.snd_star, h1, norm_star]

private lemma norm_star_Cn1 {n : ℕ} (p : (Fin n → ℂ) × ℂ) : ‖star p‖ = ‖p‖ := by simp

private lemma hasFDerivAt_star_comp_star_Cn1 {n : ℕ} {g : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ}
    {L : ((Fin n → ℂ) × ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)} {x : (Fin n → ℂ) × ℂ}
    (hg : HasFDerivAt g L (star x)) :
    ∃ L' : ((Fin n → ℂ) × ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ),
      HasFDerivAt (fun q ↦ star (g (star q))) L' x ∧
      ∀ v, L' v = star (L (star v)) := by
  let L' : ((Fin n → ℂ) × ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ star (L (star v))
        map_add' := fun u v ↦ by rw [star_add, map_add, star_add]
        map_smul' := fun c v ↦ by
          have hst : ∀ (a : ℂ) (w : (Fin n → ℂ) × ℂ), star (a • w) = star a • star w :=
            fun a w ↦ Prod.ext (funext fun j ↦ by simp) (by simp)
          rw [hst, map_smul, hst, star_star]; rfl }
      ‖L‖ fun v ↦ by
        change ‖star (L (star v))‖ ≤ ‖L‖ * ‖v‖
        rw [norm_star_Cn1, ← norm_star_Cn1 v]
        exact L.le_opNorm (star v)
  have hdR : HasFDerivAt (fun q ↦ conjCLM_Cn1 n (g (conjCLM_Cn1 n q)))
      ((conjCLM_Cn1 n).comp ((L.restrictScalars ℝ).comp (conjCLM_Cn1 n))) x :=
    (conjCLM_Cn1 n).hasFDerivAt.comp x ((hg.restrictScalars ℝ).comp x (conjCLM_Cn1 n).hasFDerivAt)
  exact ⟨L', PaperLib.Analysis.ODE.hasFDerivAt_of_restrictScalars
    (hdR.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)), fun _ ↦ rfl⟩

private lemma analyticAt_star_comp_star_Cn1 {n : ℕ} {g : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ}
    {x₀ : (Fin n → ℂ) × ℂ} (hg : AnalyticAt ℂ g (star x₀)) :
    AnalyticAt ℂ (fun q ↦ star (g (star q))) x₀ := by
  obtain ⟨U, hU_nhds, hgU⟩ := hg.exists_mem_nhds_analyticOnNhd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hdiff : DifferentiableOn ℂ (fun q ↦ star (g (star q))) (ball x₀ r) := fun x hx ↦ by
    have hst : star x ∈ ball (star x₀) r := by
      rw [mem_ball, dist_eq_norm, ← star_sub, norm_star_Cn1, ← dist_eq_norm, ← mem_ball]
      exact hx
    obtain ⟨L', hL', _⟩ :=
      hasFDerivAt_star_comp_star_Cn1 (hgU (star x) (hball hst)).differentiableAt.hasFDerivAt
    exact hL'.differentiableAt.differentiableWithinAt
  exact _root_.DifferentiableOn.analyticAt_of_finiteDimensional hdiff (Metric.ball_mem_nhds x₀ hr)

private lemma analyticAt_conjGraphingFunCn1_zero {n : ℕ}
    {F : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (TauCeti.conjGraphingFunCn1 n F) 0 := by
  let conjDom : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) →L[ℝ] ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ (fun j ↦ star (x.1 j), fun μ ↦ star (x.2 μ))
        map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ star_add _ _) (funext fun _ ↦ star_add _ _)
        map_smul' := fun r x ↦ Prod.ext
          (funext fun _ ↦ by simp [Complex.real_smul])
          (funext fun _ ↦ by simp [Complex.real_smul]) }
      1 fun x ↦ by
        rw [one_mul, Prod.norm_def, Prod.norm_def]
        refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j ↦ ?_)
          ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun μ ↦ ?_)
        · exact (norm_star (x.1 j)).le.trans ((norm_le_pi_norm x.1 j).trans (le_max_left _ _))
        · exact (norm_star (x.2 μ)).le.trans ((norm_le_pi_norm x.2 μ).trans (le_max_right _ _))
  obtain ⟨U, hU_nhds, hFU⟩ := hF.exists_mem_nhds_analyticOnNhd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hdiff : DifferentiableOn ℂ (TauCeti.conjGraphingFunCn1 n F) (ball 0 r) := fun x hx ↦ by
    have hcx : conjDom x ∈ ball 0 r := by
      rw [mem_ball_zero_iff] at hx ⊢
      exact ((conjDom.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
          (norm_nonneg x))).trans_lt (by linarith)
    let S := fderiv ℂ F (conjDom x)
    let L : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun v ↦ star (S (conjDom v))
          map_add' := fun u v ↦ by rw [map_add, map_add, star_add]
          map_smul' := fun c v ↦ by
            have hst : conjDom (c • v) = star c • conjDom v :=
              Prod.ext (funext fun _ ↦ by simp [conjDom])
                (funext fun _ ↦ by simp [conjDom])
            rw [hst, map_smul, smul_eq_mul, star_mul', star_star]; rfl }
        ‖S‖ fun v ↦ by
          change ‖star (S (conjDom v))‖ ≤ ‖S‖ * ‖v‖
          rw [norm_star]
          exact (S.le_opNorm (conjDom v)).trans (mul_le_mul_of_nonneg_left
            (((conjDom.le_opNorm v).trans (mul_le_mul_of_nonneg_right
              (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg v))).trans_eq
              (one_mul _)) (norm_nonneg S))
    have hdR : HasFDerivAt (fun y ↦ Complex.conjCLE (F (conjDom y)))
        (Complex.conjCLE.toContinuousLinearMap.comp ((S.restrictScalars ℝ).comp conjDom)) x :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
        (((hFU (conjDom x) (hball hcx)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
          conjDom.hasFDerivAt)
    have hdL : HasFDerivAt (TauCeti.conjGraphingFunCn1 n F) (L.restrictScalars ℝ) x :=
      hdR.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact (PaperLib.Analysis.ODE.hasFDerivAt_of_restrictScalars
      hdL).differentiableAt.differentiableWithinAt
  let _ : FiniteDimensional ℂ ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) := inferInstance
  exact (hdiff.analyticOnNhd_of_finiteDimensional isOpen_ball) 0 (mem_ball_self hr)

/-- **Projective tractor straightening of a flat cubic-projective Segre 2-jet system (`1 ≤ n`).**
Suppose `U₀ ⊆ (Fin n → ℂ) × ℂ` is open, `0 ∈ graphedHypersurfaceTBar n Θ U₀`, `Θ` is
complex-analytic, intrinsically real, and Segre–Levi nondegenerate at `0`, and `P_conn` is a
symmetric trace-free connection analytic at `0` with `projWeyl P_conn =ᶠ[𝓝 0] 0`,
`projCotton P_conn =ᶠ[𝓝 0] 0`, and
`∂_{z_a} ∂_{z_b} Θ x = thomasJetPoly P_conn a b (segreJetMap n Θ x)` near `0`. Then
`graphedHypersurfaceTBar n Θ U₀` is locally pseudospherical at `0`. -/
theorem isSomePseudoSphericalAt_of_thomasJetPoly_flat {n : ℕ} (hn : 1 ≤ n)
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {P_conn : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (Fin n → ℂ) × ℂ → ℂ}
    (hU₀ : IsOpen U₀) (h0 : (0 : (Fin n → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar n Θ U₀)
    (hΘ : AnalyticAt ℂ Θ 0)
    (hreal : TauCeti.IsRealGraphingFunCn1At n Θ 0)
    (hlevi : TauCeti.IsLeviNondegenerateCn1At n Θ 0)
    (hP_an : ∀ γ α β, AnalyticAt ℂ (P_conn γ α β) 0)
    (hP_symm : ∀ γ α β, P_conn γ α β = P_conn γ β α)
    (hP_tr : ∀ α zw, ∑ γ : Fin (n + 1), P_conn γ α γ zw = 0)
    (hW_zero : ∀ ε β δ α, projWeyl P_conn ε β δ α =ᶠ[𝓝 0] 0)
    (hC_zero : ∀ δ α β, projCotton P_conn δ α β =ᶠ[𝓝 0] 0)
    (hΘ_zz : ∀ a b : Fin n, ∀ᶠ x in 𝓝 (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)),
      TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x =
        thomasJetPoly P_conn a b (segreJetMap n Θ x)) :
    TauCeti.IsSomePseudoSphericalAt n (TauCeti.graphedHypersurfaceTBar n Θ U₀) 0 := by
  have hΘ0 : Θ 0 = 0 := by
    have hp := (TauCeti.mem_graphedHypersurfaceTBar_iff.mp h0).2
    rwa [TauCeti.conjTBar_zero, eq_comm] at hp
  -- Step 1: Integrate `tractorConnCLM P_conn` on an open ball `ball 0 r` (`r > 0`).
  have hzw_good : ∀ᶠ zw : (Fin n → ℂ) × ℂ in 𝓝 0,
      (∀ γ α β, AnalyticAt ℂ (P_conn γ α β) zw) ∧
      (∀ ε β δ α, projWeyl P_conn ε β δ α zw = 0) ∧
      (∀ δ α β, projCotton P_conn δ α β zw = 0) :=
    (Filter.eventually_all.mpr fun γ ↦ Filter.eventually_all.mpr fun α ↦
      Filter.eventually_all.mpr fun β ↦ (hP_an γ α β).eventually_analyticAt).and
      ((Filter.eventually_all.mpr fun ε ↦ Filter.eventually_all.mpr fun β ↦
        Filter.eventually_all.mpr fun δ ↦ Filter.eventually_all.mpr fun α ↦ hW_zero ε β δ α).and
        (Filter.eventually_all.mpr fun δ ↦ Filter.eventually_all.mpr fun α ↦
          Filter.eventually_all.mpr fun β ↦ hC_zero δ α β))
  obtain ⟨W_zw, hWzw_sub, hWzw_open, h0_Wzw⟩ := _root_.mem_nhds_iff.mp hzw_good
  have hM_an : AnalyticOnNhd ℂ (tractorConnCLM P_conn) W_zw := fun zw hzw ↦
    analyticAt_tractorConnCLM hn (hWzw_sub hzw).1
  have hM_int : ∀ᶠ zw in 𝓝 (0 : (Fin n → ℂ) × ℂ), ∀ y : Fin (n + 2) → ℂ,
      TauCeti.IsFrobeniusIntegrableAt
        (PaperLib.Analysis.ODE.linearFrobeniusField (tractorConnCLM P_conn)) (zw, y) := by
    filter_upwards [hWzw_open.mem_nhds h0_Wzw] with zw hzw y
    exact isFrobeniusIntegrableAt_tractorConnCLM hn (hWzw_sub hzw).1 hP_symm
      (fun α ↦ Eventually.of_forall (hP_tr α)) (hWzw_sub hzw).2.1 (hWzw_sub hzw).2.2 y
  obtain ⟨r, hr, Y, hball_Wzw, hY_an, hY_0, hY_sol⟩ :=
    PaperLib.Analysis.ODE.exists_ball_fundamental_solutions_linear hM_an
      (hWzw_open.mem_nhds h0_Wzw) hM_int
  have h0_ball_r : (0 : (Fin n → ℂ) × ℂ) ∈ ball 0 r := mem_ball_self hr
  -- Step 2: Projective tractor coordinate chart `Φ_tr` and `e_tr : OpenPartialHomeomorph`.
  let Φ_tr : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun zw ↦
    (fun j ↦ Y (Fin.castSucc j).succ zw 0 / Y 0 zw 0, Y (Fin.last n).succ zw 0 / Y 0 zw 0)
  have hY00_one : Y 0 0 0 = 1 := by rw [hY_0 0]; simp
  have hYsucc_0 : ∀ α : Fin (n + 1), Y α.succ 0 0 = 0 := fun α ↦ by
    rw [hY_0 α.succ, Pi.single_eq_of_ne (Fin.succ_ne_zero α).symm]
  have hΦ_tr_0 : Φ_tr 0 = 0 :=
    Prod.ext (funext fun j ↦ by dsimp only [Φ_tr]; rw [hYsucc_0, zero_div]; rfl)
      (by dsimp only [Φ_tr]; rw [hYsucc_0, zero_div]; rfl)
  have hY_comp0_an : ∀ A : Fin (n + 2), AnalyticOnNhd ℂ (fun zw ↦ Y A zw 0) (ball 0 r) :=
    fun A zw hzw ↦
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 2) ↦ ℂ) 0).analyticAt _).comp
        (hY_an A zw hzw)
  have hΦ_tr_an : AnalyticAt ℂ Φ_tr 0 := by
    have hy0_ne : Y 0 0 0 ≠ 0 := hY00_one.symm ▸ one_ne_zero
    refine (analyticAt_pi_iff.mpr fun j ↦
      (hY_comp0_an (Fin.castSucc j).succ 0 h0_ball_r).div
        (hY_comp0_an 0 0 h0_ball_r) hy0_ne).prod
      ((hY_comp0_an (Fin.last n).succ 0 h0_ball_r).div (hY_comp0_an 0 0 h0_ball_r) hy0_ne)
  have hd_Y_comp0 : ∀ α : Fin (n + 1),
      HasFDerivAt (fun zw ↦ Y α.succ zw 0 / Y 0 zw 0) (baseCoord α) 0 := by
    intro α
    have hd_num : HasFDerivAt (fun zw ↦ Y α.succ zw 0) (baseCoord α) 0 := by
      have hd1 := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 2) ↦ ℂ) 0).hasFDerivAt
        (x := Y α.succ 0)).comp 0 (hY_sol α.succ 0 h0_ball_r)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      refine hd1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        PaperLib.Analysis.ODE.linearFrobeniusField_apply, tractorConnCLM_apply, hY_0,
        Finset.sum_apply, Pi.smul_apply, tractorDirCLM_apply_zero, smul_eq_mul, Pi.single_apply,
        Fin.succ_inj]
      rw [Finset.sum_eq_single α (fun b _ hb ↦ by simp [hb])
        (fun h ↦ False.elim (h (Finset.mem_univ α)))]; simp
    have hd_den : HasFDerivAt (fun zw ↦ Y 0 zw 0) (0 : ((Fin n → ℂ) × ℂ) →L[ℂ] ℂ) 0 := by
      have hd1 := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 2) ↦ ℂ) 0).hasFDerivAt
        (x := Y 0 0)).comp 0 (hY_sol 0 0 h0_ball_r)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      refine hd1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        PaperLib.Analysis.ODE.linearFrobeniusField_apply, tractorConnCLM_apply, hY_0,
        Finset.sum_apply, Pi.smul_apply, tractorDirCLM_apply_zero,
        Pi.single_eq_of_ne (Fin.succ_ne_zero _), smul_zero, Finset.sum_const_zero, zero_apply]
    have hd_inv := (hasFDerivAt_inv (hY00_one.symm ▸ one_ne_zero)).comp 0 hd_den
    have hd_div := (hd_num.mul hd_inv).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
    refine hd_div.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hY00_one, hYsucc_0]
  have hfd_Φ_tr : HasFDerivAt Φ_tr
      (ContinuousLinearEquiv.refl ℂ ((Fin n → ℂ) × ℂ) : _ →L[ℂ] _) 0 := by
    have hd1 := hasFDerivAt_pi.mpr fun j : Fin n ↦ hd_Y_comp0 (Fin.castSucc j)
    have hd := hd1.prodMk (hd_Y_comp0 (Fin.last n))
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_)
    · simp [baseCoord_apply_castSucc]
    · simp [baseCoord_apply_last]
  obtain ⟨e_tr, he_tr_coe, h0_etr_src, _, he_tr_an, he_tr_symm_an⟩ :=
    hΦ_tr_an.exists_openPartialHomeomorph hfd_Φ_tr.fderiv univ_mem
  have he_tr_0 : e_tr 0 = 0 := by rw [he_tr_coe]; exact hΦ_tr_0
  have h0_etr_tgt : (0 : (Fin n → ℂ) × ℂ) ∈ e_tr.target := he_tr_0 ▸ e_tr.map_source h0_etr_src
  -- Step 3: Rank-`(n + 1)` sheet Frobenius ODE along `z ↦ (z, Θ(z, ut))` on `ball 0 r₁`.
  have hx_good : ∀ᶠ x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) in 𝓝 0,
      AnalyticAt ℂ Θ x ∧ (x.1, Θ x) ∈ ball (0 : (Fin n → ℂ) × ℂ) r ∧
      Y 0 (x.1, Θ x) 0 ≠ 0 ∧ (x.1, Θ x) ∈ e_tr.source ∧
      ∀ a b : Fin n, TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x =
        thomasJetPoly P_conn a b (segreJetMap n Θ x) := by
    have hlim_gr : Tendsto (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ (x.1, Θ x))
        (𝓝 0) (𝓝 0) := by
      have hc_gr : ContinuousAt (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ (x.1, Θ x)) 0 :=
        continuousAt_fst.prodMk hΘ.continuousAt
      have hgr0 : ((0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)).1, Θ 0) = 0 := Prod.ext rfl hΘ0
      have h := hc_gr.tendsto; rwa [hgr0] at h
    have hy0_ev : ∀ᶠ zw in 𝓝 (0 : (Fin n → ℂ) × ℂ), Y 0 zw 0 ≠ 0 :=
      (hY_comp0_an 0 0 h0_ball_r).continuousAt.eventually_ne (hY00_one.symm ▸ one_ne_zero)
    exact hΘ.eventually_analyticAt.and
      ((hlim_gr.eventually (Metric.ball_mem_nhds 0 hr)).and
        ((hlim_gr.eventually hy0_ev).and
          ((hlim_gr.eventually (e_tr.open_source.mem_nhds h0_etr_src)).and
            (Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ hΘ_zz a b))))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hx_good
  have hmem_ball₁ : ∀ {z : Fin n → ℂ} {ut : Fin (n + 1) → ℂ},
      z ∈ ball 0 r₁ → ut ∈ ball 0 r₁ → (z, ut) ∈ ball 0 r₁ := fun hz hut ↦ by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hut⟩
  let p_ut : (Fin (n + 1) → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) :=
    fun ut z a ↦ TauCeti.partialDerivZCn1 a Θ (z, ut)
  let sheetDirCLM : (Fin (n + 1) → ℂ) → Fin n → (Fin n → ℂ) →
      (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) := fun ut b z ↦
    elemCLM 0 b.succ +
      ∑ a : Fin n,
        (constSmulCLM _ (elemCLM a.succ 0)
            (∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
              projTangentVec (p_ut ut z) b α * projTangentVec (p_ut ut z) a β *
                projSchouten P_conn α β (z, Θ (z, ut))) +
          ∑ m : Fin n, constSmulCLM _ (elemCLM a.succ m.succ)
            (∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
              projTangentVec (p_ut ut z) b α * projTangentVec (p_ut ut z) a β *
                P_conn (Fin.castSucc m) α β (z, Θ (z, ut))))
  let sheetConnCLM : (Fin (n + 1) → ℂ) → (Fin n → ℂ) →
      (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) := fun ut z ↦
    ∑ b : Fin n,
      smulRightConstCLM _ _ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) b)
        (sheetDirCLM ut b z)
  let S_sol : Fin (n + 2) → (Fin (n + 1) → ℂ) → (Fin n → ℂ) → (Fin (n + 1) → ℂ) :=
    fun A ut z ↦ Fin.cases (Y A (z, Θ (z, ut)) 0)
      (fun a ↦ Y A (z, Θ (z, ut)) (Fin.castSucc a).succ +
        p_ut ut z a * Y A (z, Θ (z, ut)) (Fin.last n).succ)
  have hsheet_an : ∀ {ut : Fin (n + 1) → ℂ}, ut ∈ ball 0 r₁ →
      AnalyticOnNhd ℂ (sheetConnCLM ut) (ball 0 r₁) := by
    intro ut hut z hz
    have hzu := hmem_ball₁ hz hut
    have hΘ_zu : AnalyticAt ℂ (fun z' ↦ Θ (z', ut)) z :=
      (hball₁ hzu).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hzw_an : AnalyticAt ℂ (fun z' ↦ (z', Θ (z', ut))) z := analyticAt_id.prod hΘ_zu
    have hP_zw := (hWzw_sub (hball_Wzw (hball₁ hzu).2.1)).1
    have hp_an : ∀ c : Fin n, AnalyticAt ℂ (fun z' ↦ p_ut ut z' c) z := fun c ↦
      (TauCeti.analyticAt_partialDerivZCn1 (hball₁ hzu).1 c).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl
    have htv_an : ∀ (c : Fin n) (α : Fin (n + 1)),
        AnalyticAt ℂ (fun z' ↦ projTangentVec (p_ut ut z') c α) z := fun c α ↦
      Fin.lastCases (by simpa [projTangentVec_last] using hp_an c)
        (fun d ↦ by simpa [projTangentVec_castSucc] using analyticAt_const) α
    refine Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
      ((smulRightConstCLM (Fin n → ℂ) ((Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) b)).analyticAt _).comp <|
          analyticAt_const.add (Finset.analyticAt_fun_sum Finset.univ fun a _ ↦ ?_)
    refine (((constSmulCLM _ (elemCLM a.succ 0)).analyticAt _).comp
      (Finset.analyticAt_fun_sum Finset.univ fun α _ ↦
        Finset.analyticAt_fun_sum Finset.univ fun β _ ↦
          (((htv_an b α).mul (htv_an a β)).mul
            ((analyticAt_projSchouten hn hP_zw α β).comp_of_eq hzw_an rfl)))).add ?_
    exact Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
      ((constSmulCLM _ (elemCLM a.succ m.succ)).analyticAt _).comp
        (Finset.analyticAt_fun_sum Finset.univ fun α _ ↦
          Finset.analyticAt_fun_sum Finset.univ fun β _ ↦
            (((htv_an b α).mul (htv_an a β)).mul
              ((hP_zw (Fin.castSucc m) α β).comp_of_eq hzw_an rfl)))
  have hS_sol_ode : ∀ (A : Fin (n + 2)) {ut : Fin (n + 1) → ℂ}, ut ∈ ball 0 r₁ →
      ∀ z ∈ ball 0 r₁, HasFDerivAt (S_sol A ut)
        (PaperLib.Analysis.ODE.linearFrobeniusField (sheetConnCLM ut) (z, S_sol A ut z)) z := by
    intro A ut hut z hz
    have hzu := hmem_ball₁ hz hut
    obtain ⟨hΘ_zu, hzw_ball, _, _, hzz_eq⟩ := hball₁ hzu
    let emb_ut : (Fin n → ℂ) → (Fin n → ℂ) × (Fin (n + 1) → ℂ) := fun z' ↦ (z', ut)
    have hd_emb : HasFDerivAt emb_ut (ContinuousLinearMap.inl ℂ (Fin n → ℂ) (Fin (n + 1) → ℂ)) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const ut z)
    have hd_w : HasFDerivAt (fun z' ↦ Θ (z', ut))
        ((fderiv ℂ Θ (z, ut)).comp (ContinuousLinearMap.inl ℂ _ _)) z :=
      hΘ_zu.differentiableAt.hasFDerivAt.comp z hd_emb
    have hd_zw : HasFDerivAt (fun z' ↦ (z', Θ (z', ut)))
        ((ContinuousLinearMap.id ℂ (Fin n → ℂ)).prod
          ((fderiv ℂ Θ (z, ut)).comp (ContinuousLinearMap.inl ℂ _ _))) z :=
      (hasFDerivAt_id z).prodMk hd_w
    let L_Y := fun B : Fin (n + 2) ↦
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 2) ↦ ℂ) B).comp
        (PaperLib.Analysis.ODE.linearFrobeniusField (tractorConnCLM P_conn)
          ((z, Θ (z, ut)), Y A (z, Θ (z, ut))))).comp
        ((ContinuousLinearMap.id ℂ (Fin n → ℂ)).prod
          ((fderiv ℂ Θ (z, ut)).comp (ContinuousLinearMap.inl ℂ _ _))))
    let L_p := fun a : Fin n ↦
      (fderiv ℂ (TauCeti.partialDerivZCn1 a Θ) (z, ut)).comp (ContinuousLinearMap.inl ℂ _ _)
    have hd_YA : ∀ B : Fin (n + 2), HasFDerivAt (fun z' ↦ Y A (z', Θ (z', ut)) B) (L_Y B) z :=
      fun B ↦ ((((ContinuousLinearMap.proj (R := ℂ) B).hasFDerivAt).comp _
        (hY_sol A _ hzw_ball)).comp z hd_zw).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
    have hd_pa : ∀ a : Fin n, HasFDerivAt (fun z' ↦ p_ut ut z' a) (L_p a) z := fun a ↦
      ((TauCeti.analyticAt_partialDerivZCn1 hΘ_zu a).differentiableAt.hasFDerivAt.comp z
        hd_emb).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd_S : HasFDerivAt (S_sol A ut)
        (ContinuousLinearMap.pi (Fin.cases (L_Y 0) fun a ↦
          L_Y (Fin.castSucc a).succ +
            (p_ut ut z a • L_Y (Fin.last n).succ +
              Y A (z, Θ (z, ut)) (Fin.last n).succ • L_p a))) z :=
      hasFDerivAt_pi.mpr (Fin.cases (by simpa only [S_sol, Fin.cases_zero] using hd_YA 0)
        fun a ↦ by
          rw [Fin.cases_succ]
          exact ((hd_YA (Fin.castSucc a).succ).add ((hd_pa a).mul (hd_YA (Fin.last n).succ)))
            |>.congr_of_eventuallyEq
            (show (fun z' ↦ S_sol A ut z' a.succ) =ᶠ[𝓝 z] _ from
              Eventually.of_forall fun _ ↦ rfl))
    refine hd_S.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hv_sum : v = ∑ b : Fin n, v b • Pi.single b 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => arg 2; rw [hv_sum]
    conv_rhs => rw [PaperLib.Analysis.ODE.linearFrobeniusField_apply]; arg 1; rw [hv_sum]
    simp only [map_sum, map_smul, sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun b _ ↦
      congr_arg (fun f : Fin (n + 1) → ℂ ↦ v b • f) (funext fun idx ↦ ?_)
    have hbc_eb : ∀ α : Fin (n + 1),
        baseCoord α (Pi.single b 1, fderiv ℂ Θ (z, ut) (Pi.single b 1, 0)) =
          projTangentVec (p_ut ut z) b α := fun α ↦ by
      have hw_eb : fderiv ℂ Θ (z, ut) (Pi.single b 1, 0) = p_ut ut z b := by
        dsimp [p_ut]; rw [TauCeti.partialDerivZCn1_def, TauCeti.dirDeriv_def, TauCeti.dirZCn1_def]
      rw [hw_eb]
      refine Fin.lastCases (by rw [baseCoord_apply_last, projTangentVec_last]) (fun d ↦ ?_) α
      rw [baseCoord_apply_castSucc, projTangentVec_castSucc]
      simp [kroneckerDelta_def, Pi.single_apply, eq_comm]
    have hpa_eb : ∀ a : Fin n,
        fderiv ℂ (TauCeti.partialDerivZCn1 a Θ) (z, ut) (Pi.single b 1, 0) =
          thomasJetPoly P_conn b a (z, (Θ (z, ut), p_ut ut z)) := fun a ↦ by
      have h1 : fderiv ℂ (TauCeti.partialDerivZCn1 a Θ) (z, ut) (Pi.single b 1, 0) =
          TauCeti.partialDerivZCn1 b (TauCeti.partialDerivZCn1 a Θ) (z, ut) := by
        conv_rhs => rw [TauCeti.partialDerivZCn1_def, TauCeti.dirDeriv_def, TauCeti.dirZCn1_def]
      rw [h1, hzz_eq b a, segreJetMap_def]
    refine Fin.cases ?_ (fun a ↦ ?_) idx
    · have h0s : ∀ c : Fin n, (0 : Fin (n + 1)) ≠ c.succ := fun c ↦ (Fin.succ_ne_zero c).symm
      have hrhs0 : sheetConnCLM ut z (Pi.single b 1) (S_sol A ut z) 0 = S_sol A ut z b.succ := by
        simp only [sheetConnCLM, sum_apply, smulRightConstCLM_apply, smul_apply,
          Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply]
        rw [Finset.sum_eq_single b (fun c _ hcb ↦ by simp [Pi.single_eq_of_ne hcb])
          (fun hb ↦ False.elim (hb (Finset.mem_univ b)))]
        simp [sheetDirCLM, constSmulCLM_apply, elemCLM_apply, h0s]
      rw [hrhs0]
      simp only [L_Y, ContinuousLinearMap.pi_apply, Fin.cases_zero, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.proj_apply, PaperLib.Analysis.ODE.linearFrobeniusField_apply,
        tractorConnCLM_apply, hbc_eb, Fin.sum_univ_castSucc, projTangentVec_castSucc,
        projTangentVec_last, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        tractorDirCLM_apply_zero, smul_eq_mul, S_sol, Fin.cases_succ]
      congr 1
      rw [Finset.sum_eq_single b
        (fun x _ hxb ↦ by simp [kroneckerDelta_def, Ne.symm hxb])
        (fun hb ↦ False.elim (hb (Finset.mem_univ b)))]
      simp
    · simp only [L_Y, L_p, ContinuousLinearMap.pi_apply, Fin.cases_succ, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.proj_apply,
        PaperLib.Analysis.ODE.linearFrobeniusField_apply, tractorConnCLM_apply, Finset.sum_apply,
        Pi.smul_apply, tractorDirCLM_apply_succ, hbc_eb, smul_apply, smul_eq_mul, hpa_eb]
      -- Simplify RHS `(sheetConnCLM ut z (Pi.single b 1) (S_sol A ut z)) a.succ`.
      have hrhs : sheetConnCLM ut z (Pi.single b 1) (S_sol A ut z) a.succ =
          (∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
              projTangentVec (p_ut ut z) b α * projTangentVec (p_ut ut z) a β *
                projSchouten P_conn α β (z, Θ (z, ut))) * S_sol A ut z 0 +
            ∑ m : Fin n, (∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
              projTangentVec (p_ut ut z) b α * projTangentVec (p_ut ut z) a β *
                P_conn (Fin.castSucc m) α β (z, Θ (z, ut))) * S_sol A ut z m.succ := by
        simp only [sheetConnCLM, sum_apply, smulRightConstCLM_apply,
          smul_apply, Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply]
        rw [Finset.sum_eq_single b (fun c _ hcb ↦ by simp [Pi.single_eq_of_ne hcb])
          (fun hb ↦ False.elim (hb (Finset.mem_univ b)))]
        rw [Pi.single_eq_same, one_smul]
        simp only [sheetDirCLM, constSmulCLM_apply, add_apply, sum_apply, smul_apply,
          Pi.add_apply, Finset.sum_apply, Pi.smul_apply, elemCLM_apply, Fin.succ_ne_zero,
          ↓reduceIte, zero_add, Fin.succ_inj, smul_eq_mul, mul_ite, mul_zero]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
        · intro c _ hca
          have hne : ¬(a = c) := fun h ↦ hca h.symm
          simp only [hne, ↓reduceIte, Finset.sum_const_zero, add_zero]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      rw [hrhs, thomasJetPoly_def]
      set zw := (z, Θ (z, ut))
      set p := p_ut ut z
      have hu_decomp : ∀ γ : Fin (n + 1),
          Y A zw γ.succ = Fin.lastCases 0 (fun m ↦ S_sol A ut z m.succ) γ +
            projNormalCovec p γ * Y A zw (Fin.last n).succ := fun γ ↦
        Fin.lastCases (by simp [projNormalCovec_last])
          (fun m ↦ by simp [S_sol, projNormalCovec_castSucc]; ring) γ
      have hcomb_β : ∀ g : Fin (n + 1) → ℂ,
          g (Fin.castSucc a) + p a * g (Fin.last n) =
            ∑ β : Fin (n + 1), projTangentVec p a β * g β := fun g ↦ by
        rw [Fin.sum_univ_castSucc]
        simp only [projTangentVec_castSucc, projTangentVec_last,
          sum_kroneckerDelta_right_mul]
      have hlhs_1 :
          (∑ α, projTangentVec p b α *
              (projSchouten P_conn α (Fin.castSucc a) zw * Y A zw 0 +
                ∑ γ, P_conn γ α (Fin.castSucc a) zw * Y A zw γ.succ)) +
            p a * (∑ α, projTangentVec p b α *
              (projSchouten P_conn α (Fin.last n) zw * Y A zw 0 +
                ∑ γ, P_conn γ α (Fin.last n) zw * Y A zw γ.succ)) =
          ∑ β : Fin (n + 1), projTangentVec p a β *
            (∑ α : Fin (n + 1), projTangentVec p b α *
              (projSchouten P_conn α β zw * S_sol A ut z 0 +
                ∑ γ : Fin (n + 1), P_conn γ α β zw *
                  (Fin.lastCases 0 (fun m ↦ S_sol A ut z m.succ) γ +
                    projNormalCovec p γ * Y A zw (Fin.last n).succ))) := by
        rw [hcomb_β (fun β ↦ ∑ α, projTangentVec p b α *
          (projSchouten P_conn α β zw * Y A zw 0 + ∑ γ, P_conn γ α β zw * Y A zw γ.succ))]
        refine Finset.sum_congr rfl fun β _ ↦ congr_arg (projTangentVec p a β * ·)
          (Finset.sum_congr rfl fun α _ ↦ congr_arg (projTangentVec p b α * ·) ?_)
        have hY0 : Y A zw 0 = S_sol A ut z 0 := rfl
        rw [hY0]
        congr 1
        exact Finset.sum_congr rfl fun γ _ ↦ by rw [hu_decomp γ]
      -- Combine with the `thomasJetPoly` term!
      change (∑ α, projTangentVec p b α *
          (projSchouten P_conn α (Fin.castSucc a) zw * Y A zw 0 +
            ∑ γ, P_conn γ α (Fin.castSucc a) zw * Y A zw γ.succ)) +
        (p a * (∑ α, projTangentVec p b α *
            (projSchouten P_conn α (Fin.last n) zw * Y A zw 0 +
              ∑ γ, P_conn γ α (Fin.last n) zw * Y A zw γ.succ)) +
          Y A zw (Fin.last n).succ *
            (-(∑ ε, ∑ α, ∑ β, projNormalCovec p ε * P_conn ε α β zw *
              projTangentVec p b α * projTangentVec p a β))) = _
      have hlhs_rearr :
          (∑ α, projTangentVec p b α *
              (projSchouten P_conn α (Fin.castSucc a) zw * Y A zw 0 +
                 ∑ γ, P_conn γ α (Fin.castSucc a) zw * Y A zw γ.succ)) +
            (p a * (∑ α, projTangentVec p b α *
                (projSchouten P_conn α (Fin.last n) zw * Y A zw 0 +
                  ∑ γ, P_conn γ α (Fin.last n) zw * Y A zw γ.succ)) +
              Y A zw (Fin.last n).succ *
                (-(∑ ε, ∑ α, ∑ β, projNormalCovec p ε * P_conn ε α β zw *
                  projTangentVec p b α * projTangentVec p a β))) =
          ((∑ α, projTangentVec p b α *
              (projSchouten P_conn α (Fin.castSucc a) zw * Y A zw 0 +
                ∑ γ, P_conn γ α (Fin.castSucc a) zw * Y A zw γ.succ)) +
            p a * ∑ α, projTangentVec p b α *
              (projSchouten P_conn α (Fin.last n) zw * Y A zw 0 +
                ∑ γ, P_conn γ α (Fin.last n) zw * Y A zw γ.succ)) -
          (∑ ε, ∑ α, ∑ β, projNormalCovec p ε * P_conn ε α β zw *
            projTangentVec p b α * projTangentVec p a β) * Y A zw (Fin.last n).succ := by ring
      rw [hlhs_rearr, hlhs_1]
      have hsplit_γ : ∀ α β : Fin (n + 1),
          (∑ γ : Fin (n + 1), P_conn γ α β zw *
            (Fin.lastCases 0 (fun m ↦ S_sol A ut z m.succ) γ +
              projNormalCovec p γ * Y A zw (Fin.last n).succ)) =
          (∑ m : Fin n, P_conn (Fin.castSucc m) α β zw * S_sol A ut z m.succ) +
            (∑ γ : Fin (n + 1), projNormalCovec p γ * P_conn γ α β zw) *
              Y A zw (Fin.last n).succ := fun α β ↦ by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Fin.sum_univ_castSucc]; simp
        · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hsplit_γ, mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      have hterm1 : (∑ β, projTangentVec p a β *
          ∑ α, projTangentVec p b α * (projSchouten P_conn α β zw * S_sol A ut z 0)) =
          (∑ α, ∑ β, projTangentVec p b α * projTangentVec p a β * projSchouten P_conn α β zw) *
            S_sol A ut z 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hterm2 : (∑ β, projTangentVec p a β *
          ∑ α, projTangentVec p b α * ∑ m, P_conn (Fin.castSucc m) α β zw * S_sol A ut z m.succ) =
          ∑ m, (∑ α, ∑ β, projTangentVec p b α * projTangentVec p a β *
            P_conn (Fin.castSucc m) α β zw) * S_sol A ut z m.succ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        simp_rw [Finset.sum_comm (t := Finset.univ (α := Fin n))]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hterm3 : (∑ β, projTangentVec p a β *
          ∑ α, projTangentVec p b α * ((∑ γ, projNormalCovec p γ * P_conn γ α β zw) *
            Y A zw (Fin.last n).succ)) =
          (∑ γ, ∑ α, ∑ β, projNormalCovec p γ * P_conn γ α β zw *
            projTangentVec p b α * projTangentVec p a β) * Y A zw (Fin.last n).succ := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => arg 2; ext β; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => arg 2; ext γ; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hterm1, hterm2, hterm3]; ring
  -- Step 4: Initial-value matrix `Q_mat ut` at `z = 0` and affine straightening on `ball 0 r₂`!
  let Q_mat : (Fin (n + 1) → ℂ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun ut ↦ Matrix.of fun i j ↦ S_sol (Fin.castSucc j) ut 0 i
  have hQ_0 : Q_mat 0 = 1 := by
    ext i j
    simp only [Q_mat, Matrix.of_apply, Matrix.one_apply]
    have hzw0 : ((0 : Fin n → ℂ), Θ (0, 0)) = 0 := Prod.ext rfl hΘ0
    have hlast_zero : Y (Fin.castSucc j) 0 (Fin.last n).succ = 0 := by
      rw [hY_0, show (Fin.last n).succ = Fin.last (n + 1) from rfl,
        Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm]
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · simp only [S_sol, Fin.cases_zero, hzw0, hY_0, Pi.single_apply]
      have hiff : (0 : Fin (n + 2)) = Fin.castSucc j ↔ (0 : Fin (n + 1)) = j :=
        ⟨fun h ↦ Fin.castSucc_injective _ h, fun h ↦ by rw [← h]; rfl⟩
      simp only [hiff]
    · dsimp only [S_sol, Fin.cases_succ]
      rw [hzw0, hlast_zero, mul_zero, add_zero, hY_0, Pi.single_apply]
      have hcs : (Fin.castSucc a).succ = Fin.castSucc a.succ := (Fin.succ_castSucc a).symm
      simp only [hcs, Fin.castSucc_inj]
  have hS0_an : ∀ (A : Fin (n + 2)) (i : Fin (n + 1)),
      AnalyticAt ℂ (fun ut ↦ S_sol A ut 0 i) 0 := by
    intro A i
    have hΘ_ut : AnalyticAt ℂ (fun ut ↦ Θ (0, ut)) 0 :=
      hΘ.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hzw_ut : AnalyticAt ℂ (fun ut : Fin (n + 1) → ℂ ↦ ((0 : Fin n → ℂ), Θ (0, ut))) 0 :=
      analyticAt_const.prod hΘ_ut
    have hzw_ut0 : ((0 : Fin n → ℂ), Θ (0, 0)) = 0 := Prod.ext rfl hΘ0
    have hYA_ut : ∀ B : Fin (n + 2), AnalyticAt ℂ (fun ut ↦ Y A (0, Θ (0, ut)) B) 0 := fun B ↦
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 2) ↦ ℂ) B).analyticAt _).comp
        (hY_an A 0 h0_ball_r)).comp_of_eq hzw_ut hzw_ut0
    refine Fin.cases (hYA_ut 0) (fun a ↦ (hYA_ut (Fin.castSucc a).succ).add <|
      ((TauCeti.analyticAt_partialDerivZCn1 hΘ a).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).mul (hYA_ut (Fin.last n).succ)) i
  have hdetQ_an : AnalyticAt ℂ (fun ut ↦ (Q_mat ut).det) 0 := by
    have hfn : (fun ut ↦ (Q_mat ut).det) = fun ut ↦
        ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin (n + 1), S_sol (Fin.castSucc i) ut 0 (σ i) :=
      funext fun ut ↦ by
        rw [Matrix.det_apply]; simp only [Q_mat, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    rw [hfn]
    exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦
      analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
        hS0_an (Fin.castSucc i) (σ i))
  have hdetQ_0 : (Q_mat 0).det ≠ 0 := by rw [hQ_0, Matrix.det_one]; exact one_ne_zero
  let c_vec : (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ) :=
    fun ut ↦ (Q_mat ut)⁻¹.mulVec (S_sol (Fin.last (n + 1)) ut 0)
  have hc_vec_an : ∀ j : Fin (n + 1), AnalyticAt ℂ (fun ut ↦ c_vec ut j) 0 := by
    intro j
    have hadj_an : ∀ k : Fin (n + 1), AnalyticAt ℂ (fun ut ↦ (Q_mat ut).adjugate j k) 0 := by
      intro k
      have hfn : (fun ut ↦ (Q_mat ut).adjugate j k) = fun ut ↦
          ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin (n + 1), (Q_mat ut).updateRow k (Pi.single j 1) (σ i) i :=
        funext fun ut ↦ by
          rw [Matrix.adjugate_apply, Matrix.det_apply]
          simp only [Units.smul_def, zsmul_eq_mul]
      rw [hfn]
      refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦
        analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ ?_)
      by_cases hsk : σ i = k
      · rw [hsk]; simp only [Matrix.updateRow_self]; exact analyticAt_const
      · simp only [Matrix.updateRow_ne hsk]; exact hS0_an (Fin.castSucc i) (σ i)
    have hfn : (fun ut ↦ c_vec ut j) =ᶠ[𝓝 0] fun ut ↦
        (∑ k : Fin (n + 1), (Q_mat ut).adjugate j k * S_sol (Fin.last (n + 1)) ut 0 k) /
          (Q_mat ut).det := by
      filter_upwards [hdetQ_an.continuousAt.eventually_ne hdetQ_0] with ut _
      dsimp only [c_vec]
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec]
      simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, div_eq_inv_mul]
    exact (analyticAt_congr hfn).mpr
      ((Finset.analyticAt_fun_sum Finset.univ fun k _ ↦
        (hadj_an k).mul (hS0_an (Fin.last (n + 1)) k)).div hdetQ_an hdetQ_0)
  obtain ⟨r₂_raw, hr₂_raw, hball_det⟩ :=
    Metric.mem_nhds_iff.mp (hdetQ_an.continuousAt.eventually_ne hdetQ_0)
  let r₂ := min r₁ r₂_raw
  have hr₂ : 0 < r₂ := lt_min hr₁ hr₂_raw
  have hΦ_aff : ∀ {z : Fin n → ℂ} {ut : Fin (n + 1) → ℂ},
      z ∈ ball 0 r₂ → ut ∈ ball 0 r₂ →
      (Φ_tr (z, Θ (z, ut))).2 =
        c_vec ut 0 + ∑ a : Fin n, c_vec ut a.succ * (Φ_tr (z, Θ (z, ut))).1 a := by
    intro z ut hz hut
    have hz₁ : z ∈ ball 0 r₁ := ball_subset_ball (min_le_left _ _) hz
    have hut₁ : ut ∈ ball 0 r₁ := ball_subset_ball (min_le_left _ _) hut
    have hut_det : IsUnit (Q_mat ut).det :=
      (hball_det (ball_subset_ball (min_le_right _ _) hut)).isUnit
    let U_sol : (Fin n → ℂ) → (Fin (n + 1) → ℂ) := fun z' ↦
      S_sol (Fin.last (n + 1)) ut z' - ∑ j : Fin (n + 1), c_vec ut j • S_sol (Fin.castSucc j) ut z'
    have hU_0 : U_sol 0 = 0 := by
      have hmv_eq : (Q_mat ut).mulVec (c_vec ut) = S_sol (Fin.last (n + 1)) ut 0 := by
        dsimp [c_vec]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hut_det, Matrix.one_mulVec]
      ext i
      have hmv := congr_fun hmv_eq i
      simp only [U_sol, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simp only [Matrix.mulVec, dotProduct, Q_mat, Matrix.of_apply] at hmv
      rw [sub_eq_zero, ← hmv]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hU_ode : ∀ z' ∈ ball 0 r₁, HasFDerivAt U_sol
        (PaperLib.Analysis.ODE.linearFrobeniusField (sheetConnCLM ut) (z', U_sol z')) z' := by
      intro z' hz'
      have hd_sum := (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
        (hS_sol_ode (Fin.castSucc j) hut₁ z' hz').const_smul (c_vec ut j)).congr_of_eventuallyEq
        (show (fun q ↦ ∑ j : Fin (n + 1), c_vec ut j • S_sol (Fin.castSucc j) ut q) =ᶠ[𝓝 z'] _ from
          Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])
      refine (((hS_sol_ode (Fin.last (n + 1)) hut₁ z' hz').sub hd_sum).congr_of_eventuallyEq
        (show U_sol =ᶠ[𝓝 z'] _ from Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
      ext w i
      simp [U_sol, PaperLib.Analysis.ODE.linearFrobeniusField_apply, map_sub, map_sum, map_smul,
        Finset.sum_apply]
    have h0_ode : ∀ z' ∈ ball 0 r₁, HasFDerivAt (fun _ : Fin n → ℂ ↦ (0 : Fin (n + 1) → ℂ))
        (PaperLib.Analysis.ODE.linearFrobeniusField (sheetConnCLM ut) (z', 0)) z' := fun z' _ ↦
      (hasFDerivAt_const 0 z').congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp)
    have hU_zero : U_sol z = 0 :=
      PaperLib.Analysis.ODE.eqOn_ball_of_hasFDerivAt_linear hr₁ (hsheet_an hut₁) hU_ode h0_ode hU_0
        hz₁
    have hc0 := congr_fun hU_zero 0
    simp only [U_sol, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, S_sol, Fin.cases_zero,
      smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hc0
    rw [Fin.sum_univ_succ] at hc0
    have hy0_ne : Y 0 (z, Θ (z, ut)) 0 ≠ 0 := (hball₁ (hmem_ball₁ hz₁ hut₁)).2.2.1
    have hcs0 : Fin.castSucc (0 : Fin (n + 1)) = (0 : Fin (n + 2)) := rfl
    have hcs_succ : ∀ a : Fin n, Fin.castSucc a.succ = (Fin.castSucc a).succ :=
      fun a ↦ Fin.succ_castSucc a
    rw [hcs0] at hc0
    simp_rw [hcs_succ] at hc0
    dsimp [Φ_tr]
    rw [div_eq_iff hy0_ne, add_mul, Finset.sum_mul, hc0]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_assoc, div_mul_cancel₀ _ hy0_ne]
  have hc_vec_00 : c_vec 0 0 = 0 := by
    have h := hΦ_aff (mem_ball_self hr₂) (mem_ball_self hr₂)
    have h00 : ((0 : Fin n → ℂ), (0 : Fin (n + 1) → ℂ)) = 0 := rfl
    have h0zw : ((0 : Fin n → ℂ), (0 : ℂ)) = 0 := rfl
    rw [h00, hΘ0, h0zw, hΦ_tr_0] at h
    simpa using h.symm
  -- Step 5: Implicit local injectivity of `F_imp (zw, ut) = 0 ↔ zw.2 = Θ(zw.1, ut)` near `0`!
  let F_imp : ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ) → ℂ := fun p ↦
    (Φ_tr p.1).2 - c_vec p.2 0 - ∑ a : Fin n, c_vec p.2 a.succ * (Φ_tr p.1).1 a
  let G_imp : ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ) →
      ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ) := fun p ↦ ((p.1.1, F_imp p), p.2)
  have hF_imp_an : AnalyticAt ℂ F_imp 0 := by
    have hΦ1 : AnalyticAt ℂ (fun p : ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ) ↦ Φ_tr p.1) 0 :=
      hΦ_tr_an.comp_of_eq analyticAt_fst rfl
    refine ((analyticAt_snd.comp hΦ1).sub ((hc_vec_an 0).comp_of_eq analyticAt_snd rfl)).sub ?_
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ ↦
      ((hc_vec_an a.succ).comp_of_eq analyticAt_snd rfl).mul
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) a).analyticAt _).comp
          (analyticAt_fst.comp hΦ1))
  have hG_imp_an : AnalyticAt ℂ G_imp 0 :=
    ((analyticAt_fst.comp analyticAt_fst).prod hF_imp_an).prod analyticAt_snd
  let L_c0 : (Fin (n + 1) → ℂ) →L[ℂ] ℂ := fderiv ℂ (fun ut ↦ c_vec ut 0) 0
  let L_G : (((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ)) ≃L[ℂ]
      (((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ)) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v ↦
          ((v.1.1, v.1.2 - L_c0 v.2 - ∑ a : Fin n, c_vec 0 a.succ * v.1.1 a), v.2)
        map_add' := fun u v ↦ Prod.ext (Prod.ext rfl (by
          simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add]
          have hs : (∑ a : Fin n, c_vec 0 a.succ * (u.1.1 a + v.1.1 a)) =
              (∑ a : Fin n, c_vec 0 a.succ * u.1.1 a) +
                ∑ a : Fin n, c_vec 0 a.succ * v.1.1 a := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hs]; ring)) rfl
        map_smul' := fun c v ↦ Prod.ext (Prod.ext rfl (by
          simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, map_smul, smul_eq_mul,
            RingHom.id_apply]
          have hs : (∑ a : Fin n, c_vec 0 a.succ * (c * v.1.1 a)) =
              c * ∑ a : Fin n, c_vec 0 a.succ * v.1.1 a := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hs]; ring)) rfl
        invFun := fun w ↦
          ((w.1.1, w.1.2 + L_c0 w.2 + ∑ a : Fin n, c_vec 0 a.succ * w.1.1 a), w.2)
        left_inv := fun v ↦ Prod.ext (Prod.ext rfl (by ring)) rfl
        right_inv := fun w ↦ Prod.ext (Prod.ext rfl (by ring)) rfl }
  have hfd_G_imp : fderiv ℂ G_imp 0 = (L_G : _ →L[ℂ] _) := by
    let p0 : ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ) := 0
    have hd_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ _ _) p0 := hasFDerivAt_fst
    have hd_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ _ _) p0 := hasFDerivAt_snd
    have hd_Φp : HasFDerivAt (fun p : ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ) ↦ Φ_tr p.1)
        (ContinuousLinearMap.fst ℂ _ _) p0 :=
      ((hfd_Φ_tr.comp p0 hd_fst).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hd_Φ2 : HasFDerivAt (fun p : ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ) ↦ (Φ_tr p.1).2)
        ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).comp (ContinuousLinearMap.fst ℂ _ _)) p0 :=
      ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).hasFDerivAt.comp p0 hd_Φp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hd_c0 : HasFDerivAt (fun p : ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ) ↦ c_vec p.2 0)
        (L_c0.comp (ContinuousLinearMap.snd ℂ _ _)) p0 :=
      ((hc_vec_an 0).differentiableAt.hasFDerivAt.comp p0 hd_snd).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hd_sum := (HasFDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦
      (((hc_vec_an a.succ).differentiableAt.hasFDerivAt.comp p0 hd_snd).congr_of_eventuallyEq
        (show (fun p : ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ) ↦ c_vec p.2 a.succ) =ᶠ[𝓝 p0] _ from
          Eventually.of_forall fun _ ↦ rfl)).mul
        ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) a).hasFDerivAt.comp _
          ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).hasFDerivAt.comp p0 hd_Φp)))
          |>.congr_of_eventuallyEq
          (show (fun p : ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ) ↦ (Φ_tr p.1).1 a) =ᶠ[𝓝 p0] _ from
            Eventually.of_forall fun _ ↦ rfl))).congr_of_eventuallyEq
      (show (fun p : ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ) ↦
        ∑ a : Fin n, c_vec p.2 a.succ * (Φ_tr p.1).1 a) =ᶠ[𝓝 p0] _ from
        Eventually.of_forall fun _ ↦ by simp)
    have hd_F := ((hd_Φ2.sub hd_c0).sub hd_sum).congr_of_eventuallyEq
      (show F_imp =ᶠ[𝓝 p0] _ from Eventually.of_forall fun _ ↦ rfl)
    have hd_G := ((((ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).hasFDerivAt.comp p0
      hd_fst).prodMk hd_F).prodMk hd_snd).congr_of_eventuallyEq
      (show G_imp =ᶠ[𝓝 p0] _ from Eventually.of_forall fun _ ↦ rfl)
    rw [show (0 : ((Fin n → ℂ) × ℂ) × (Fin (n + 1) → ℂ)) = p0 from rfl, hd_G.fderiv]
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext (Prod.ext (funext fun _ ↦ rfl) ?_) rfl
    dsimp [L_G]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', sum_apply, show p0.1 = 0 from rfl, hΦ_tr_0]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp [smul_apply, show p0.2 = 0 from rfl]
  obtain ⟨e_G, he_G_coe, h0_eG_src, _, _, _⟩ :=
    hG_imp_an.exists_openPartialHomeomorph hfd_G_imp univ_mem
  -- Step 6: Dual coordinate inverse `ψ_inv_ut`, affine graphing function `Θ'`, and CR chart!
  let snocE := snocLinearEquivComplex n
  have hsnocE_eq : ∀ p : (Fin n → ℂ) × ℂ, snocE p = Fin.snoc p.1 p.2 := fun p ↦
    funext fun μ ↦ Fin.lastCases (by simp [snocE]) (fun _ ↦ by simp [snocE]) μ
  have hsnocE_symm : ∀ z : Fin (n + 1) → ℂ,
      snocE.symm z = (fun j ↦ z (Fin.castSucc j), z (Fin.last n)) := fun z ↦
    snocE.injective (by
      rw [snocE.apply_symm_apply]; ext μ
      exact Fin.lastCases (by simp [snocE]) (fun _ ↦ by simp [snocE]) μ)
  let ψ_ut : (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ) :=
    fun ut ↦ snocE (star (e_tr (star (snocE.symm ut))))
  let ψ_inv_ut : (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ) :=
    fun ut' ↦ snocE (star (e_tr.symm (star (snocE.symm ut'))))
  have hψ_ut_an : AnalyticAt ℂ ψ_ut 0 := by
    have h1 : AnalyticAt ℂ (fun q ↦ star (e_tr (star q))) 0 := by
      rw [he_tr_coe]
      exact analyticAt_star_comp_star_Cn1 (by simpa using he_tr_an 0 h0_etr_src)
    exact (snocE.analyticAt _).comp (h1.comp_of_eq (snocE.symm.analyticAt 0) (map_zero _))
  have hψ_inv_an : AnalyticAt ℂ ψ_inv_ut 0 := by
    have h1 : AnalyticAt ℂ (fun q ↦ star (e_tr.symm (star q))) 0 :=
      analyticAt_star_comp_star_Cn1 (by simpa using he_tr_symm_an 0 h0_etr_tgt)
    exact (snocE.analyticAt _).comp (h1.comp_of_eq (snocE.symm.analyticAt 0) (map_zero _))
  have hψ_inv_0 : ψ_inv_ut 0 = 0 := by
    have hsymm0 : e_tr.symm 0 = 0 :=
      calc e_tr.symm 0 = e_tr.symm (e_tr 0) := congr_arg _ he_tr_0.symm
        _ = 0 := e_tr.left_inv h0_etr_src
    simp [ψ_inv_ut, map_zero, hsymm0]
  let b₀' : (Fin (n + 1) → ℂ) → ℂ := fun ut' ↦ c_vec (ψ_inv_ut ut') 0
  let b' : Fin n → (Fin (n + 1) → ℂ) → ℂ := fun a ut' ↦ c_vec (ψ_inv_ut ut') a.succ
  let Θ' : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ :=
    fun x' ↦ b₀' x'.2 + ∑ a : Fin n, b' a x'.2 * x'.1 a
  have hb₀'_an : AnalyticAt ℂ b₀' 0 := (hc_vec_an 0).comp_of_eq hψ_inv_an hψ_inv_0
  have hb'_an : ∀ a : Fin n, AnalyticAt ℂ (b' a) 0 :=
    fun a ↦ (hc_vec_an a.succ).comp_of_eq hψ_inv_an hψ_inv_0
  -- Shrink to a ball `ball 0 r₃` in `(Fin n → ℂ) × ℂ` where all local conditions hold!
  have hq_good : ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 0,
      q ∈ U₀ ∧ q ∈ e_tr.source ∧ q.1 ∈ ball (0 : Fin n → ℂ) r₂ ∧
      (TauCeti.conjTBar n q).2 ∈ ball (0 : Fin (n + 1) → ℂ) r₂ ∧
      (q, (TauCeti.conjTBar n q).2) ∈ e_G.source ∧
      ((q.1, Θ (TauCeti.conjTBar n q)), (TauCeti.conjTBar n q).2) ∈ e_G.source := by
    have hc_κ : ContinuousAt (TauCeti.conjTBar n) 0 := (TauCeti.continuous_conjTBar n).continuousAt
    have hκ0 : TauCeti.conjTBar n 0 = 0 := TauCeti.conjTBar_zero n
    have hlim_κ : Tendsto (TauCeti.conjTBar n) (𝓝 0) (𝓝 0) := by
      have h := hc_κ.tendsto; rwa [hκ0] at h
    have hc_κ2 : ContinuousAt (fun q : (Fin n → ℂ) × ℂ ↦ (TauCeti.conjTBar n q).2) 0 :=
      continuousAt_snd.comp hc_κ
    have hlim_G1 : Tendsto (fun q : (Fin n → ℂ) × ℂ ↦ (q, (TauCeti.conjTBar n q).2))
        (𝓝 0) (𝓝 0) := by
      have hc_G1 : ContinuousAt (fun q : (Fin n → ℂ) × ℂ ↦ (q, (TauCeti.conjTBar n q).2)) 0 :=
        continuousAt_id.prodMk hc_κ2
      have hG1_0 : ((0 : (Fin n → ℂ) × ℂ), (TauCeti.conjTBar n 0).2) = 0 := by simp
      have h := hc_G1.tendsto; rwa [hG1_0] at h
    have hlim_G2 : Tendsto
        (fun q : (Fin n → ℂ) × ℂ ↦ ((q.1, Θ (TauCeti.conjTBar n q)), (TauCeti.conjTBar n q).2))
        (𝓝 0) (𝓝 0) := by
      have hc_G2 : ContinuousAt
          (fun q : (Fin n → ℂ) × ℂ ↦ ((q.1, Θ (TauCeti.conjTBar n q)), (TauCeti.conjTBar n q).2))
          0 :=
        (continuousAt_fst.prodMk (hΘ.continuousAt.comp_of_eq hc_κ hκ0)).prodMk hc_κ2
      have hG2_0 : (((0 : (Fin n → ℂ) × ℂ).1, Θ (TauCeti.conjTBar n 0)),
          (TauCeti.conjTBar n 0).2) = 0 := by simp [hΘ0]
      have h := hc_G2.tendsto; rwa [hG2_0] at h
    exact Filter.Eventually.and (hU₀.mem_nhds h0.1) <|
      Filter.Eventually.and (e_tr.open_source.mem_nhds h0_etr_src) <|
        Filter.Eventually.and (continuousAt_fst.preimage_mem_nhds (Metric.ball_mem_nhds 0 hr₂)) <|
          (hlim_κ.eventually
            (continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds 0 hr₂))).and <|
            (hlim_G1.eventually (e_G.open_source.mem_nhds h0_eG_src)).and <|
              hlim_G2.eventually (e_G.open_source.mem_nhds h0_eG_src)
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.mp hq_good
  let e_loc := e_tr.restrOpen (ball 0 r₃) isOpen_ball
  let W₀ : Set ((Fin n → ℂ) × ℂ) := e_loc.source
  let U' : Set ((Fin n → ℂ) × ℂ) := e_loc.target
  have hW₀_open : IsOpen W₀ := e_loc.open_source
  have hU'_open : IsOpen U' := e_loc.open_target
  have h0_W₀ : (0 : (Fin n → ℂ) × ℂ) ∈ W₀ := ⟨h0_etr_src, mem_ball_self hr₃⟩
  have hW₀_sub_U₀ : W₀ ⊆ U₀ := fun q hq ↦ (hball₃ hq.2).1
  have hsnoc_star : ∀ p : (Fin n → ℂ) × ℂ,
      star (snocE.symm ((TauCeti.conjTBar n p).2)) = p := fun p ↦ by
    rw [hsnocE_symm]; exact Prod.ext (funext fun j ↦ by simp) (by simp)
  have hmaps_gr : ∀ q ∈ W₀,
      q ∈ TauCeti.graphedHypersurfaceTBar n Θ W₀ ↔
        e_loc q ∈ TauCeti.graphedHypersurfaceTBar n Θ' U' := by
    intro q hq
    obtain ⟨_, hq_etr, hq1_r2, hqut_r2, hqG1, hqG2⟩ := hball₃ hq.2
    have hq'_U' : e_loc q ∈ U' := e_loc.map_source hq
    have heloc_eq : e_loc q = Φ_tr q := by
      change e_tr q = Φ_tr q; rw [he_tr_coe]
    have hψ_q : ψ_inv_ut ((TauCeti.conjTBar n (e_loc q)).2) = (TauCeti.conjTBar n q).2 := by
      dsimp [ψ_inv_ut]
      rw [hsnoc_star (e_loc q)]
      have hleft : e_tr.symm (e_loc q) = q := e_tr.left_inv hq_etr
      rw [hleft]
      ext μ
      exact Fin.lastCases (by simp [snocE]) (fun _ ↦ by simp [snocE]) μ
    rw [TauCeti.mem_graphedHypersurfaceTBar_iff, TauCeti.mem_graphedHypersurfaceTBar_iff,
      and_iff_right hq, and_iff_right hq'_U']
    have hrhs_iff : (e_loc q).2 = Θ' (TauCeti.conjTBar n (e_loc q)) ↔
        F_imp (q, (TauCeti.conjTBar n q).2) = 0 := by
      dsimp [Θ', b₀', b', F_imp]
      rw [hψ_q, heloc_eq, sub_sub, sub_eq_zero]
    rw [hrhs_iff]
    constructor
    · intro hq_eq
      have h1 := hΦ_aff hq1_r2 hqut_r2
      have hpair : (q.1, Θ (q.1, (TauCeti.conjTBar n q).2)) = q :=
        Prod.ext rfl hq_eq.symm
      rw [hpair] at h1
      dsimp [F_imp]; linear_combination h1
    · intro hF0
      have h1 := hΦ_aff hq1_r2 hqut_r2
      have hκ_eta : (q.1, (TauCeti.conjTBar n q).2) = TauCeti.conjTBar n q := Prod.ext rfl rfl
      rw [hκ_eta] at h1
      have hF_gr : F_imp ((q.1, Θ (TauCeti.conjTBar n q)), (TauCeti.conjTBar n q).2) = 0 := by
        dsimp [F_imp]; exact sub_eq_zero.mpr (sub_eq_iff_eq_add.mpr (by linear_combination h1))
      have hG_eq : e_G (q, (TauCeti.conjTBar n q).2) =
          e_G ((q.1, Θ (TauCeti.conjTBar n q)), (TauCeti.conjTBar n q).2) := by
        rw [he_G_coe]; dsimp [G_imp]; rw [hF0, hF_gr]
      exact (Prod.ext_iff.mp (Prod.ext_iff.mp (e_G.injOn hqG1 hqG2 hG_eq)).1).2
  let e_bihol : PaperLib.LocalBiholomorphismAt ((Fin n → ℂ) × ℂ)
      (TauCeti.graphedHypersurfaceTBar n Θ W₀)
      (TauCeti.graphedHypersurfaceTBar n Θ' U') 0 0 :=
    { toOpenPartialHomeomorph := e_loc
      mem_source := h0_W₀
      map_pt := he_tr_0
      analyticOnNhd_toFun := fun x hx ↦ by
        change AnalyticAt ℂ e_tr x; rw [he_tr_coe]; exact he_tr_an x hx.1
      analyticOnNhd_invFun := fun y hy ↦ by
        have hsymm : e_loc.symm y ∈ e_loc.source := e_loc.map_target hy
        have h1 : e_tr (e_loc.symm y) = y := e_loc.right_inv hy
        exact he_tr_symm_an y (h1 ▸ e_tr.map_source hsymm.1)
      maps_hypersurface := hmaps_gr }
  have h0_grW₀ : (0 : (Fin n → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar n Θ W₀ :=
    ⟨h0_W₀, h0.2⟩
  have h0_grU' : (0 : (Fin n → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar n Θ' U' :=
    he_tr_0 ▸ (hmaps_gr 0 h0_W₀).mp h0_grW₀
  have hΘ'_an : AnalyticAt ℂ Θ' 0 :=
    (hb₀'_an.comp_of_eq analyticAt_snd rfl).add
      (Finset.analyticAt_fun_sum Finset.univ fun a _ ↦
        ((hb'_an a).comp_of_eq analyticAt_snd rfl).mul
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) a).analyticAt
            0).comp_of_eq analyticAt_fst rfl))
  have hΘ'0 : Θ' 0 = 0 := by simpa [Θ', b₀', hψ_inv_0] using hc_vec_00
  -- Step 7: Transfer `IsRealGraphingFunCn1At` to `Θ'` via identity uniqueness on `W₀`!
  have hreal' : TauCeti.IsRealGraphingFunCn1At n Θ' 0 := by
    let H_real' : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ := fun x' ↦
      TauCeti.conjGraphingFunCn1 n Θ'
        (fun j ↦ x'.2 (Fin.castSucc j), Fin.snoc x'.1 (Θ' x')) - x'.2 (Fin.last n)
    have hH_real'_an : AnalyticAt ℂ H_real' 0 := by
      have harg_an : AnalyticAt ℂ
          (fun x' : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
            (fun j ↦ x'.2 (Fin.castSucc j), snocE (x'.1, Θ' x'))) 0 :=
        (analyticAt_pi_iff.mpr fun j ↦
          ((ContinuousLinearMap.proj (R := ℂ) (Fin.castSucc j)).analyticAt 0).comp_of_eq
            analyticAt_snd rfl).prod
          ((snocE.analyticAt _).comp (analyticAt_fst.prod hΘ'_an))
      have harg_0 : (fun j : Fin n ↦ (0 : Fin (n + 1) → ℂ) (Fin.castSucc j),
          snocE ((0 : Fin n → ℂ), Θ' 0)) = 0 :=
        Prod.ext rfl (by rw [hΘ'0, show ((0 : Fin n → ℂ), (0 : ℂ)) = 0 from rfl, map_zero]; rfl)
      exact (((analyticAt_conjGraphingFunCn1_zero hΘ'_an).comp_of_eq harg_an harg_0).sub
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ)
          (Fin.last n)).analyticAt 0).comp_of_eq analyticAt_snd rfl)).congr
        (Eventually.of_forall fun x' ↦ by dsimp [H_real']; rw [hsnocE_eq])
    let Ψ_pair : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → (Fin n → ℂ) × (Fin (n + 1) → ℂ) :=
      fun x ↦ ((Φ_tr (x.1, Θ x)).1, ψ_ut x.2)
    have hΨ_pair_0 : Ψ_pair 0 = 0 :=
      Prod.ext
        (by
          change (Φ_tr (0, Θ 0)).1 = 0
          rw [hΘ0, show ((0 : Fin n → ℂ), (0 : ℂ)) = 0 from rfl, hΦ_tr_0]
          rfl)
        (by simp [Ψ_pair, ψ_ut, map_zero, he_tr_0])
    have hΨ_pair_an : AnalyticAt ℂ Ψ_pair 0 :=
      ((analyticAt_fst.comp (hΦ_tr_an.comp_of_eq (analyticAt_fst.prod hΘ) (Prod.ext rfl hΘ0)))).prod
        (hψ_ut_an.comp_of_eq analyticAt_snd rfl)
    have hfd_Ψ_pair : fderiv ℂ Ψ_pair 0 =
        (ContinuousLinearEquiv.refl ℂ ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) : _ →L[ℂ] _) := by
      have hd1 : HasFDerivAt (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ (Φ_tr (x.1, Θ x)).1)
          (ContinuousLinearMap.fst ℂ _ _) 0 := by
        let g_in : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → (Fin n → ℂ) × ℂ := fun x ↦ (x.1, Θ x)
        have hd_in : HasFDerivAt g_in
            ((ContinuousLinearMap.fst ℂ _ _).prod (fderiv ℂ Θ 0)) 0 :=
          (hasFDerivAt_fst (𝕜 := ℂ)).prodMk hΘ.differentiableAt.hasFDerivAt
        have hfd_tr0 : HasFDerivAt Φ_tr
            (ContinuousLinearEquiv.refl ℂ ((Fin n → ℂ) × ℂ) : _ →L[ℂ] _) (g_in 0) := by
          have h0g : g_in 0 = 0 := Prod.ext rfl hΘ0
          rw [h0g]; exact hfd_Φ_tr
        have hd_c := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).hasFDerivAt.comp 0
          (hfd_tr0.comp 0 hd_in)
        exact (hd_c.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
      have hd2 : HasFDerivAt (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ ψ_ut x.2)
          (ContinuousLinearMap.snd ℂ _ _) 0 := by
        obtain ⟨L_st, hd_st, hLst_eq⟩ := hasFDerivAt_star_comp_star_Cn1 (g := e_tr) (x := 0)
          (by rw [star_zero, he_tr_coe]; exact hfd_Φ_tr)
        have hd_st0 : HasFDerivAt (fun q ↦ star (e_tr (star q))) L_st (snocE.symm 0) := by
          rw [map_zero]; exact hd_st
        have hd_u : HasFDerivAt ψ_ut (snocE.toContinuousLinearMap.comp
            (L_st.comp snocE.symm.toContinuousLinearMap)) 0 :=
          (snocE.hasFDerivAt.comp 0 (hd_st0.comp 0 snocE.symm.hasFDerivAt)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        refine ((hd_u.comp 0 (hasFDerivAt_snd (𝕜 := ℂ) (E := Fin n → ℂ)
          (F := Fin (n + 1) → ℂ))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [hLst_eq]
      rw [(hd1.prodMk hd2).fderiv]
      exact ContinuousLinearMap.ext fun _ ↦ Prod.ext rfl rfl
    obtain ⟨e_pair, he_pair_coe, h0_epair_src, _, _, he_pair_symm_an⟩ :=
      hΨ_pair_an.exists_openPartialHomeomorph hfd_Ψ_pair univ_mem
    have he_pair_0 : e_pair 0 = 0 := by rw [he_pair_coe]; exact hΨ_pair_0
    have h0_epair_tgt : (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) ∈ e_pair.target :=
      he_pair_0 ▸ e_pair.map_source h0_epair_src
    have hvan_gr : ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 0,
        q ∈ TauCeti.graphedHypersurfaceTBar n Θ W₀ →
          (H_real' ∘ Ψ_pair) (TauCeti.conjTBar n q) = 0 := by
      filter_upwards [hW₀_open.mem_nhds h0_W₀] with q hqW₀ hq_gr
      have hq'_gr : e_loc q ∈ TauCeti.graphedHypersurfaceTBar n Θ' U' :=
        (hmaps_gr q hqW₀).mp hq_gr
      have hΨ_κ : Ψ_pair (TauCeti.conjTBar n q) = TauCeti.conjTBar n (e_loc q) := by
        have heloc : e_loc q = Φ_tr q := by change e_tr q = Φ_tr q; rw [he_tr_coe]
        refine Prod.ext (by simp [Ψ_pair, ← hq_gr.2, heloc]) ?_
        dsimp [Ψ_pair, ψ_ut]
        rw [hsnoc_star q, show e_tr q = e_loc q from rfl]
        ext μ
        exact Fin.lastCases (by simp [snocE]) (fun _ ↦ by simp [snocE]) μ
      rw [Function.comp_apply, hΨ_κ]
      set q' := e_loc q
      dsimp [H_real']
      rw [← hq'_gr.2]
      have harg_q' : (fun j : Fin n ↦ (TauCeti.conjTBar n q').2 (Fin.castSucc j),
          Fin.snoc (α := fun _ ↦ ℂ) q'.1 q'.2) =
          (star q'.1, Fin.snoc q'.1 q'.2) :=
        Prod.ext (funext fun _ ↦ by simp) rfl
      rw [harg_q', TauCeti.conjGraphingFunCn1_def, TauCeti.conjTBar_snd_last]
      have harg2 : (fun j : Fin n ↦ star ((star q'.1) j),
          fun μ : Fin (n + 1) ↦ star (Fin.snoc (α := fun _ ↦ ℂ) q'.1 q'.2 μ)) =
          TauCeti.conjTBar n q' :=
        Prod.ext (funext fun _ ↦ by simp)
          (funext fun μ ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) μ)
      rw [harg2, ← hq'_gr.2, sub_self]
    have hcomp_zero : H_real' ∘ Ψ_pair =ᶠ[𝓝 0] 0 :=
      eventuallyEq_zero_of_graphedHypersurfaceTBar hW₀_open h0_grW₀ hΘ hreal
        (hH_real'_an.comp_of_eq hΨ_pair_an hΨ_pair_0) hvan_gr
    have hlim_symm : Tendsto e_pair.symm (𝓝 0) (𝓝 0) := by
      have hc_symm : ContinuousAt e_pair.symm 0 :=
        (he_pair_symm_an 0 h0_epair_tgt).continuousAt
      have hsymm_0 : e_pair.symm 0 = 0 :=
        calc e_pair.symm 0 = e_pair.symm (e_pair 0) := congr_arg _ he_pair_0.symm
          _ = 0 := e_pair.left_inv h0_epair_src
      have h := hc_symm.tendsto; rwa [hsymm_0] at h
    rw [TauCeti.isRealGraphingFunCn1At_iff]
    filter_upwards [e_pair.open_target.mem_nhds h0_epair_tgt,
      hlim_symm.eventually hcomp_zero] with x' hx'_tgt hx'_0
    have hright : Ψ_pair (e_pair.symm x') = x' := by
      rw [← he_pair_coe, e_pair.right_inv hx'_tgt]
    have h0_val : H_real' x' = 0 := by simpa [Function.comp_apply, hright] using hx'_0
    exact sub_eq_zero.mp h0_val
  -- Step 8: Transfer `IsLeviNondegenerateCn1At` and conclude local pseudosphericity!
  have hlevi' : TauCeti.IsLeviNondegenerateCn1At n Θ' 0 := by
    have hnd_W₀ : PaperLib.IsCRLeviNondegenerateAt
        (TauCeti.graphedHypersurfaceTBar n Θ W₀) 0 :=
      (TauCeti.isCRLeviNondegenerateAt_graphedHypersurfaceTBar_iff_isLeviNondegenerateCn1At
        hW₀_open h0_grW₀ (by simpa using hΘ) (by simpa using hreal)).mpr (by simpa using hlevi)
    have hnd_U' := e_bihol.isCRLeviNondegenerateAt_iff.mp hnd_W₀
    have hiff' :=
      TauCeti.isCRLeviNondegenerateAt_graphedHypersurfaceTBar_iff_isLeviNondegenerateCn1At
        hU'_open h0_grU' (by simpa using hΘ'_an) (by simpa using hreal')
    simpa using hiff'.mp hnd_U'
  have hps_U' := isSomePseudoSphericalAt_of_affineLinearZ hn hU'_open h0_grU' hb₀'_an hb'_an
    (fun _ ↦ rfl) hreal' hlevi'
  have hps_W₀ := hps_U'.of_isLocallyBiholomorphicAt ⟨e_bihol⟩
  have hinter_eq : TauCeti.graphedHypersurfaceTBar n Θ W₀ =
      TauCeti.graphedHypersurfaceTBar n Θ U₀ ∩ W₀ := by
    ext q; simp only [TauCeti.mem_graphedHypersurfaceTBar_iff, mem_inter_iff]
    exact ⟨fun ⟨hqW, hq⟩ ↦ ⟨⟨hW₀_sub_U₀ hqW, hq⟩, hqW⟩, fun ⟨⟨_, hq⟩, hqW⟩ ↦ ⟨hqW, hq⟩⟩
  rwa [hinter_eq, TauCeti.isSomePseudoSphericalAt_inter_open_iff hW₀_open h0_W₀] at hps_W₀

end ProjectiveStraightening

/-! ### Part 3: Sufficiency (`←`) for `2 ≤ n` and `n = 1` at the Origin -/

section SufficiencyTheorems

/-- **Sufficiency of `IsSegreHachtroudiFlatAt` at `0` for local pseudosphericity (`2 ≤ n`).** -/
theorem isSomePseudoSphericalAt_zero_of_isSegreHachtroudiFlatAt {n : ℕ} (hn : 2 ≤ n)
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hU₀ : IsOpen U₀) (h0 : (0 : (Fin n → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar n Θ U₀)
    (hΘ : AnalyticAt ℂ Θ 0) (hreal : TauCeti.IsRealGraphingFunCn1At n Θ 0)
    (hlevi : TauCeti.IsLeviNondegenerateCn1At n Θ 0)
    (hflat : IsSegreHachtroudiFlatAt n Θ 0) :
    TauCeti.IsSomePseudoSphericalAt n (TauCeti.graphedHypersurfaceTBar n Θ U₀) 0 := by
  have hΘ0 : Θ 0 = 0 := by
    have hp := (TauCeti.mem_graphedHypersurfaceTBar_iff.mp h0).2
    rwa [TauCeti.conjTBar_zero, eq_comm] at hp
  obtain ⟨eJ, heJ_coe, h0_src, _, hsrc, heJ_an, heJ_symm_an⟩ :=
    exists_segreJetOpenPartialHomeomorph hΘ0 hΘ hlevi
  let p₀ : Fin n → ℂ := (eJ 0).2.2
  have heJ0_eq : eJ 0 = (0, (0, p₀)) := Prod.ext (by rw [heJ_coe, segreJetMap_def]; rfl)
    (Prod.ext (by rw [heJ_coe, segreJetMap_def]; exact hΘ0) rfl)
  let Φ : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ :=
    fun a b y ↦ TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) (eJ.symm y)
  have hy₀_tgt : eJ 0 ∈ eJ.target := eJ.map_source h0_src
  have hΦ_an : ∀ a b : Fin n, AnalyticAt ℂ (Φ a b) (0, (0, p₀)) := fun a b ↦ by
    rw [← heJ0_eq]; exact (TauCeti.analyticAt_partialDerivZCn1
      (TauCeti.analyticAt_partialDerivZCn1 (hsrc _ (eJ.map_target hy₀_tgt)).1 b) a).comp
      (heJ_symm_an _ hy₀_tgt)
  have hΦ_symm : ∀ a b : Fin n, Φ a b =ᶠ[𝓝 (0, (0, p₀))] Φ b a := fun a b ↦ by
    rw [← heJ0_eq]; filter_upwards [eJ.open_target.mem_nhds hy₀_tgt] with y hy
    exact partialDerivZCn1_comm (hsrc _ (eJ.map_target hy)).1 a b
  have hH_zero : ∀ k₁ k₂ l₁ l₂ : Fin n, (fun y ↦ hachtroudiOperator
      (fun a b c d ↦ jetPartialP c (jetPartialP d (Φ a b)) y) k₁ k₂ l₁ l₂) =ᶠ[𝓝 (0, (0, p₀))]
      0 := by
    have h1 := (isSegreHachtroudiFlatAt_iff_jetPartialP heJ_coe h0_src hsrc heJ_an
      heJ_symm_an).mp hflat
    intro k₁ k₂ l₁ l₂; rw [← heJ0_eq]; exact h1 k₁ k₂ l₁ l₂
  obtain ⟨A₀, A₁, B₂, C₃, hA₀_an, hA₁_an, hB₂_an, hC₃_an, hA₀_symm, hA₁_symm, hΦ_cub⟩ :=
    exists_cubicProjective_of_hachtroudi_zero hn hΦ_an hΦ_symm hH_zero
  let P_conn := thomasConnection A₀ A₁ B₂ C₃
  have hP_an := analyticAt_thomasConnection hA₀_an hA₁_an hB₂_an hC₃_an
  have hP_symm : ∀ γ α β, P_conn γ α β = P_conn γ β α := fun γ α β ↦
    funext (thomasConnection_symm B₂ C₃ hA₀_symm hA₁_symm γ α β)
  have hP_tr := sum_thomasConnection_trace A₀ A₁ B₂ C₃
  have hΦ_poly : ∀ a b : Fin n, Φ a b =ᶠ[𝓝 (0, (0, p₀))] thomasJetPoly P_conn a b := fun a b ↦
    (hΦ_cub a b).symm.trans
      (Eventually.of_forall fun y ↦ (thomasJetPoly_thomasConnection A₀ A₁ B₂ C₃ a b y).symm)
  have hcomm : ∀ a b c : Fin n,
      jetTotalDerivZ Φ c (Φ a b) =ᶠ[𝓝 (0, (0, p₀))] jetTotalDerivZ Φ b (Φ a c) := fun a b c ↦ by
    rw [← heJ0_eq]; filter_upwards [eJ.open_target.mem_nhds hy₀_tgt] with y hy
    exact (jetTotalDerivZ_comm_of_segreJet heJ_coe hsrc heJ_symm_an).2.2 y hy a b c
  obtain ⟨hW_zero, hC_zero⟩ :=
    projWeyl_and_projCotton_eventuallyEq_zero_of_comm hn hP_an hP_symm hP_tr hΦ_poly hcomm
  have hΘ_zz : ∀ a b : Fin n, ∀ᶠ x in 𝓝 (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)),
      TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x =
        thomasJetPoly P_conn a b (segreJetMap n Θ x) := fun a b ↦ by
    have hlim_eJ : Tendsto eJ (𝓝 0) (𝓝 (0, (0, p₀))) := by
      have h := (heJ_an 0 h0_src).continuousAt.tendsto; rwa [heJ0_eq] at h
    filter_upwards [eJ.open_source.mem_nhds h0_src, hlim_eJ.eventually (hΦ_poly a b)] with x hx hp
    have hval : Φ a b (eJ x) = TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x := by
      dsimp [Φ]; rw [eJ.left_inv hx]
    rw [← hval, hp, heJ_coe]
  exact isSomePseudoSphericalAt_of_thomasJetPoly_flat (by omega) hU₀ h0 hΘ hreal hlevi hP_an
    hP_symm hP_tr hW_zero hC_zero hΘ_zz

/-- **Sufficiency of `IsSegreSphericalAt` at `0` for local sphericity in `ℂ²`.** -/
theorem isSphericalAt_zero_of_isSegreSphericalAt {U : Set (ℂ × ℂ)} {Θ₂ : ℂ × ℂ × ℂ → ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ × ℂ) ∈ TauCeti.graphedHypersurface Θ₂ U)
    (hΘ₂ : AnalyticAt ℂ Θ₂ 0) (hreal₂ : TauCeti.IsRealGraphingFunC2At Θ₂ 0)
    (hlevi₂ : TauCeti.IsLeviNondegenerateC2At Θ₂ 0) (hsph₂ : IsSegreSphericalAt Θ₂ 0) :
    TauCeti.IsSphericalAt (TauCeti.graphedHypersurface Θ₂ U) 0 := by
  let U₀ : Set ((Fin 1 → ℂ) × ℂ) := TauCeti.equivFinOneCn1 ⁻¹' U
  let Θ : (Fin 1 → ℂ) × (Fin 2 → ℂ) → ℂ := Θ₂ ∘ TauCeti.equivFinOneGraphArg
  have hU₀ : IsOpen U₀ := hU.preimage TauCeti.equivFinOneCn1.continuous
  have himg := TauCeti.equivFinOneCn1_image_graphedHypersurfaceTBar Θ₂ U
  have hpt : TauCeti.equivFinOneGraphArg 0 = 0 := map_zero _
  have h0_gr : (0 : (Fin 1 → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar 1 Θ U₀ :=
    TauCeti.equivFinOneCn1_mem_graphedHypersurface_iff.mp (by rwa [map_zero])
  have hΘ₂0 : Θ₂ 0 = 0 := by
    have h := (TauCeti.mem_graphedHypersurface_iff.mp h0).2
    have h1 : Θ₂ (0, 0, 0) = 0 := by simpa using h.symm
    exact h1
  have hΘ0 : Θ 0 = 0 := by change Θ₂ (TauCeti.equivFinOneGraphArg 0) = 0; rw [hpt, hΘ₂0]
  have hΘ_an : AnalyticAt ℂ Θ 0 := hΘ₂.comp_of_eq (TauCeti.equivFinOneGraphArg.analyticAt 0) hpt
  have hreal : TauCeti.IsRealGraphingFunCn1At 1 Θ 0 :=
    TauCeti.isRealGraphingFunCn1At_one_comp_equivFinOneGraphArg_iff.mpr (hpt.symm ▸ hreal₂)
  have hlevi : TauCeti.IsLeviNondegenerateCn1At 1 Θ 0 :=
    (TauCeti.isLeviNondegenerateCn1At_one_comp_equivFinOneGraphArg_iff Θ₂ 0).mpr (hpt.symm ▸ hlevi₂)
  obtain ⟨eJ, heJ_coe, h0_src, _, hsrc, heJ_an, heJ_symm_an⟩ :=
    exists_segreJetOpenPartialHomeomorph hΘ0 hΘ_an hlevi
  let p₀ : Fin 1 → ℂ := (eJ 0).2.2
  have heJ0_eq : eJ 0 = (0, (0, p₀)) := Prod.ext (by rw [heJ_coe, segreJetMap_def]; rfl)
    (Prod.ext (by rw [heJ_coe, segreJetMap_def]; exact hΘ0) rfl)
  let Φ : Fin 1 → Fin 1 → (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ :=
    fun a b y ↦ TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) (eJ.symm y)
  have hy₀_tgt : eJ 0 ∈ eJ.target := eJ.map_source h0_src
  have hΦ_an : ∀ a b : Fin 1, AnalyticAt ℂ (Φ a b) (0, (0, p₀)) := fun a b ↦ by
    rw [← heJ0_eq]; exact (TauCeti.analyticAt_partialDerivZCn1
      (TauCeti.analyticAt_partialDerivZCn1 (hsrc _ (eJ.map_target hy₀_tgt)).1 b) a).comp
      (heJ_symm_an _ hy₀_tgt)
  have h4_zero :
      jetPartialP 0 (jetPartialP 0 (jetPartialP 0 (jetPartialP 0 (Φ 0 0)))) =ᶠ[𝓝 (0, (0, p₀))]
        0 := by
    rw [← heJ0_eq]
    exact (isSegreSphericalAt_iff_jetPartialP_four heJ_coe h0_src hsrc heJ_an heJ_symm_an).mp hsph₂
  obtain ⟨A₀, A₁, B₂, C₃, hA₀_an, hA₁_an, hB₂_an, hC₃_an, hA₀_symm, hA₁_symm, hΦ_cub⟩ :=
    exists_cubicProjective_of_jetPartialP_four_zero hΦ_an h4_zero
  let P_conn := thomasConnection A₀ A₁ B₂ C₃
  have hP_an := analyticAt_thomasConnection hA₀_an hA₁_an hB₂_an hC₃_an
  have hP_symm : ∀ γ α β, P_conn γ α β = P_conn γ β α := fun γ α β ↦
    funext (thomasConnection_symm B₂ C₃ hA₀_symm hA₁_symm γ α β)
  have hP_tr := sum_thomasConnection_trace A₀ A₁ B₂ C₃
  have hΦ_poly_eJ : ∀ a b : Fin 1, Φ a b =ᶠ[𝓝 (eJ 0)] thomasJetPoly P_conn a b := fun a b ↦ by
    rw [heJ0_eq]; exact (hΦ_cub a b).symm.trans
      (Eventually.of_forall fun y ↦ (thomasJetPoly_thomasConnection A₀ A₁ B₂ C₃ a b y).symm)
  have hW_zero : ∀ ε β δ α, projWeyl P_conn ε β δ α =ᶠ[𝓝 0] 0 := fun ε β δ α ↦ by
    filter_upwards [Filter.eventually_all.mpr fun γ ↦ Filter.eventually_all.mpr fun a ↦
      Filter.eventually_all.mpr fun b ↦ (hP_an γ a b).eventually_analyticAt] with zw hzw
    exact projWeyl_one_eq_zero hzw hP_symm (fun a ↦ Eventually.of_forall (hP_tr a)) ε β δ α
  have hC_zero : ∀ δ α β, projCotton P_conn δ α β =ᶠ[𝓝 0] 0 :=
    projCotton_eventuallyEq_zero_of_isSegreSphericalAt hΘ₂0 hΘ₂ hreal₂ hlevi₂ hsph₂ heJ_coe h0_src
      hsrc heJ_symm_an hP_an hP_symm hP_tr hΦ_poly_eJ
  have hΘ_zz : ∀ a b : Fin 1, ∀ᶠ x in 𝓝 (0 : (Fin 1 → ℂ) × (Fin 2 → ℂ)),
      TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x =
        thomasJetPoly P_conn a b (segreJetMap 1 Θ x) := fun a b ↦ by
    filter_upwards [eJ.open_source.mem_nhds h0_src,
      (heJ_an 0 h0_src).continuousAt.tendsto.eventually (hΦ_poly_eJ a b)] with x hx hpoly
    have hval : Φ a b (eJ x) = TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x := by
      dsimp [Φ]; rw [eJ.left_inv hx]
    rw [← hval, hpoly, heJ_coe]
  have hps := isSomePseudoSphericalAt_of_thomasJetPoly_flat (le_refl 1) hU₀ h0_gr hΘ_an hreal hlevi
    hP_an hP_symm hP_tr hW_zero hC_zero hΘ_zz
  rwa [TauCeti.isSomePseudoSphericalAt_one_iff_isSphericalAt, himg, map_zero] at hps

end SufficiencyTheorems

end PaperLib.Geometry.Complex.CRHypersurface
