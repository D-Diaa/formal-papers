module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Optimization.Control.Riccati.RealPBH

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Sqrt

/-!
# State-Dependent Algebraic Riccati Equations, Smooth Parameter Dependence, and SDRE Stability

This module develops the canonical stabilizing continuous-time algebraic Riccati equation (CARE)
selector, smooth parameter dependence via the implicit function theorem, and Mracek–Cloutier local
exponential and asymptotic stability for state-dependent Riccati equation (SDRE) feedback control:

1. **State-dependent stabilizing CARE selector (`Matrix.stabilizingCARE`)**:
   - Canonical selector `Matrix.stabilizingCARE A B R Q` with uniqueness
     (`Matrix.stabilizingCARE_eq_of_isStabilizingCARE`), positive semidefiniteness
     (`Matrix.posSemidef_stabilizingCARE`), closed-loop CARE satisfaction
     (`Matrix.isStabilizingCARE_stabilizingCARE`,
     `Matrix.posSemidef_and_isStabilizingCARE_stabilizingCARE`), and strict positive definiteness
     under observability (`Matrix.posDef_stabilizingCARE_of_isObservable`).
2. **Local persistence and `C^k` smooth dependence**:
   - `Matrix.eventually_isStabilizingCARE`, `Matrix.contDiffAt_stabilizingCARE` (entrywise `C^k`
     regularity for all `k : ℕ∞ω`), and `Matrix.continuousAt_stabilizingCARE` proved via
     `ContDiffAt.implicitFunction` on the symmetric matrix subspace.
3. **Mracek–Cloutier SDRE local exponential and asymptotic stability (`ODE`)**:
   - Closed-loop SDRE vector field `ODE.sdreClosedLoopField`, Fréchet differentiability at `0` from
     matrix continuity (`ODE.hasFDerivAt_mulVec_zero_of_continuousAt`,
     `ODE.hasFDerivAt_sdreClosedLoopField`), local ball exponential decay
     (`ODE.exists_ball_localExpDecay_sdre`), `ODE.isExpStableOn_sdre`, and
     `ODE.isAsympStableOn_sdre` (both under point continuity and `C^1` interior-domain assumptions).
4. **Concrete `Fin 2` positive and sharpness witnesses**:
   - Explicit smooth state-dependent CARE and SDRE stability witness on `Fin 2`
     (`Matrix.stateDependentCARE_fin_two_witness`), and an explicit unobservable unstable-mode
     detectability counterexample on `Fin 2` (`Matrix.not_isContinuousDetectable_fin_two_witness`).

## Main declarations

- `Matrix.stabilizingCARE`, `Matrix.stabilizingCARE_def`,
  `Matrix.stabilizingCARE_eq_of_isStabilizingCARE`, `Matrix.posSemidef_stabilizingCARE`,
  `Matrix.isStabilizingCARE_stabilizingCARE`,
  `Matrix.posSemidef_and_isStabilizingCARE_stabilizingCARE`,
  `Matrix.posDef_stabilizingCARE_of_isObservable`, `Matrix.eventually_isStabilizingCARE`,
  `Matrix.contDiffAt_stabilizingCARE`, `Matrix.continuousAt_stabilizingCARE`.
- `ODE.sdreClosedLoopField`, `ODE.sdreClosedLoopField_def`, `ODE.sdreClosedLoopField_apply`,
  `ODE.sdreClosedLoopField_zero`, `ODE.hasFDerivAt_mulVec_zero_of_continuousAt`,
  `ODE.hasFDerivAt_sdreClosedLoopField`, `ODE.exists_ball_localExpDecay_sdre`,
  `ODE.isExpStableOn_sdre`, `ODE.isAsympStableOn_sdre`, `ODE.isAsympStableOn_sdre_of_contDiffOn`.
- `Matrix.stateDependentCARE_fin_two_witness`, `Matrix.not_isContinuousDetectable_fin_two_witness`.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff Matrix MatrixOrder

namespace Matrix

/-! ### 1. State-Dependent Stabilizing CARE Selector and Smooth Dependence -/

section StabilizingCARESelector

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Canonical selector for the unique positive-semidefinite stabilizing solution of the
continuous-time algebraic Riccati equation `Aᵀ P + P A - P B R⁻¹ Bᵀ P + Q = 0` (returning `0`
when no positive-semidefinite stabilizing solution exists). -/
@[expose] noncomputable def stabilizingCARE (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q : Matrix n n ℝ) : Matrix n n ℝ := by
  classical
  exact if h : ∃ P : Matrix n n ℝ, P.PosSemidef ∧ IsStabilizingCARE A B R Q P then
    Classical.choose h
  else 0

/-- Definitional unfolding of `Matrix.stabilizingCARE`. -/
theorem stabilizingCARE_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q : Matrix n n ℝ) :
    stabilizingCARE A B R Q = by
      classical
      exact if h : ∃ P : Matrix n n ℝ, P.PosSemidef ∧ IsStabilizingCARE A B R Q P then
        Classical.choose h
      else 0 := rfl

/-- Uniqueness evaluation for `Matrix.stabilizingCARE`: whenever `R.IsSymm`, any positive
semidefinite stabilizing CARE solution `P` coincides with `stabilizingCARE A B R Q`. -/
theorem stabilizingCARE_eq_of_isStabilizingCARE {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.IsSymm) (hP_psd : P.PosSemidef)
    (hP_stab : IsStabilizingCARE A B R Q P) :
    stabilizingCARE A B R Q = P := by
  classical
  have hex : ∃ P' : Matrix n n ℝ, P'.PosSemidef ∧ IsStabilizingCARE A B R Q P' :=
    ⟨P, hP_psd, hP_stab⟩
  rw [stabilizingCARE_def, dite_eq_left hex]
  exact eq_of_isStabilizingCARE hR (Classical.choose_spec hex).2 hP_stab

/-- When a positive-semidefinite stabilizing CARE solution exists, `stabilizingCARE A B R Q` is
positive semidefinite. -/
theorem posSemidef_stabilizingCARE {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hex : ∃ P : Matrix n n ℝ, P.PosSemidef ∧ IsStabilizingCARE A B R Q P) :
    (stabilizingCARE A B R Q).PosSemidef := by
  classical
  rw [stabilizingCARE_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- When a positive-semidefinite stabilizing CARE solution exists, `stabilizingCARE A B R Q`
solves `Matrix.IsStabilizingCARE A B R Q`. -/
theorem isStabilizingCARE_stabilizingCARE {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hex : ∃ P : Matrix n n ℝ, P.PosSemidef ∧ IsStabilizingCARE A B R Q P) :
    IsStabilizingCARE A B R Q (stabilizingCARE A B R Q) := by
  classical
  rw [stabilizingCARE_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- Under `R.PosDef`, `Q.PosSemidef`, continuous stabilizability of `(A, B)`, and continuous
detectability of `(A, CFC.sqrt Q)`, `stabilizingCARE A B R Q` is positive semidefinite and solves
`Matrix.IsStabilizingCARE A B R Q`. -/
theorem posSemidef_and_isStabilizingCARE_stabilizingCARE
    {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hQ : Q.PosSemidef) (hstab : IsContinuousStabilizable A B)
    (hdet : IsContinuousDetectable A (CFC.sqrt Q)) :
    (stabilizingCARE A B R Q).PosSemidef ∧
      IsStabilizingCARE A B R Q (stabilizingCARE A B R Q) := by
  let C : Matrix n n ℝ := (CFC.sqrt Q)ᵀ
  have hC_eq : Cᵀ * C = Q := by
    dsimp [C]
    rw [transpose_transpose]
    exact hQ.sqrt_mul_transpose_sqrt
  have hsq : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Cᵀ * C := by
    have hsymm : (CFC.sqrt Q).IsSymm :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.isSymm
    calc (CFC.sqrt Q)ᵀ * CFC.sqrt Q
        = CFC.sqrt Q * (CFC.sqrt Q)ᵀ := by rw [hsymm.eq]
      _ = Q := hQ.sqrt_mul_transpose_sqrt
      _ = Cᵀ * C := hC_eq.symm
  have hdetC : IsContinuousDetectable A C :=
    (isContinuousDetectable_of_transpose_mul_eq hsq).mp hdet
  obtain ⟨P, ⟨hP_psd, hP_stab⟩, _⟩ :=
    existsUnique_isStabilizingCARE_of_isContinuousStabilizable hR hstab hdetC
  rw [hC_eq] at hP_stab
  have hex : ∃ P' : Matrix n n ℝ, P'.PosSemidef ∧ IsStabilizingCARE A B R Q P' :=
    ⟨P, hP_psd, hP_stab⟩
  exact ⟨posSemidef_stabilizingCARE hex, isStabilizingCARE_stabilizingCARE hex⟩

/-- Under `R.PosDef`, `Q.PosSemidef`, continuous stabilizability of `(A, B)`, and observability of
`(A, CFC.sqrt Q)`, `stabilizingCARE A B R Q` is strictly positive definite. -/
theorem posDef_stabilizingCARE_of_isObservable
    {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hQ : Q.PosSemidef) (hstab : IsContinuousStabilizable A B)
    (hobs : IsObservable A (CFC.sqrt Q)) :
    (stabilizingCARE A B R Q).PosDef := by
  let C : Matrix n n ℝ := (CFC.sqrt Q)ᵀ
  have hC_eq : Cᵀ * C = Q := by
    dsimp [C]
    rw [transpose_transpose]
    exact hQ.sqrt_mul_transpose_sqrt
  have hobsC : IsObservable A C := by
    have hsq : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Cᵀ * C := by
      have hsymm : (CFC.sqrt Q).IsSymm :=
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.isSymm
      calc (CFC.sqrt Q)ᵀ * CFC.sqrt Q
          = CFC.sqrt Q * (CFC.sqrt Q)ᵀ := by rw [hsymm.eq]
        _ = Q := hQ.sqrt_mul_transpose_sqrt
        _ = Cᵀ * C := hC_eq.symm
    exact (isObservable_of_transpose_mul_eq hsq).mp hobs
  obtain ⟨⟨P, ⟨hP_pos, hP_care⟩, _⟩, hall_stab⟩ :=
    existsUnique_posDef_isContinuousARE_of_isObservable hR hstab hobsC
  have hP_stab := hall_stab P hP_pos hP_care
  rw [hC_eq] at hP_stab
  rwa [stabilizingCARE_eq_of_isStabilizingCARE hR.isHermitian.isSymm hP_pos.posSemidef hP_stab]

end StabilizingCARESelector

section StabilizingCARESmoothness

open scoped Matrix.Norms.Elementwise

private noncomputable def symmPart {k : Type*} (M : Matrix k k ℝ) : Matrix k k ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

private lemma isSymm_symmPart {k : Type*} (M : Matrix k k ℝ) : (symmPart M).IsSymm := by
  dsimp [IsSymm]
  rw [symmPart, transpose_smul, transpose_add, transpose_transpose, add_comm]

private lemma symmPart_eq_self {k : Type*} {M : Matrix k k ℝ} (hM : M.IsSymm) :
    symmPart M = M := by
  rw [symmPart, hM.eq, ← two_smul ℝ M, smul_smul]
  norm_num

private def symmSubmodule (n : Type*) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {M : Matrix n n ℝ | M.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.smul c

private lemma norm_symmPart_le {k : Type*} [Fintype k] (M : Matrix k k ℝ) :
    ‖symmPart M‖ ≤ 1 * ‖M‖ := by
  rw [one_mul, Matrix.norm_le_iff (norm_nonneg M)]
  intro i j
  rw [symmPart, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |M i j| ≤ ‖M‖ := Matrix.norm_apply_le_norm M
  have h2 : |M j i| ≤ ‖M‖ := Matrix.norm_apply_le_norm M
  linarith [abs_add_le (M i j) (M j i)]

private noncomputable def symmProjCLM (n : Type*) [Fintype n] :
    Matrix n n ℝ →L[ℝ] symmSubmodule n :=
  let f : Matrix n n ℝ →ₗ[ℝ] symmSubmodule n :=
    { toFun := fun M ↦ ⟨symmPart M, isSymm_symmPart M⟩
      map_add' := fun M N ↦ Subtype.ext <| by
        simp only [symmPart, transpose_add]
        ext i j; simp; ring
      map_smul' := fun c M ↦ Subtype.ext <| by
        simp only [symmPart, transpose_smul, RingHom.id_apply, SetLike.val_smul]
        ext i j; simp; ring }
  LinearMap.mkContinuous f 1 norm_symmPart_le

private lemma symmProjCLM_apply_of_isSymm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) :
    (symmProjCLM n M : Matrix n n ℝ) = M :=
  symmPart_eq_self hM

private noncomputable def symmHalfCLM (m : Type*) [Fintype m] :
    Matrix m m ℝ →L[ℝ] Matrix m m ℝ :=
  let f : Matrix m m ℝ →ₗ[ℝ] Matrix m m ℝ :=
    { toFun := symmPart
      map_add' := fun _ _ ↦ by ext i j; simp [symmPart]; ring
      map_smul' := fun _ _ ↦ by ext i j; simp [symmPart]; ring }
  LinearMap.mkContinuous f 1 norm_symmPart_le

private noncomputable def zeroRowCLM {a : Type*} [Fintype a] [DecidableEq a] (j : a) :
    Matrix a a ℝ →L[ℝ] Matrix a a ℝ :=
  let f : Matrix a a ℝ →ₗ[ℝ] Matrix a a ℝ :=
    { toFun := fun M ↦ M.updateRow j 0
      map_add' := fun M N ↦ by
        ext r c; by_cases hr : r = j <;> simp [Matrix.updateRow_apply, hr]
      map_smul' := fun c M ↦ by
        ext r c; by_cases hr : r = j <;> simp [Matrix.updateRow_apply, hr] }
  LinearMap.mkContinuous f 1 fun M ↦ by
    rw [one_mul, Matrix.norm_le_iff (norm_nonneg M)]
    intro r c
    change ‖M.updateRow j 0 r c‖ ≤ ‖M‖
    by_cases hr : r = j
    · simp [Matrix.updateRow_apply, hr]
    · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]
      exact Matrix.norm_apply_le_norm M

private lemma zeroRowCLM_apply {a : Type*} [Fintype a] [DecidableEq a] (j : a)
    (M : Matrix a a ℝ) :
    zeroRowCLM j M = M.updateRow j 0 := rfl

private noncomputable def lyapCLM {n : Type*} [Fintype n] (Acl : Matrix n n ℝ) :
    symmSubmodule n →L[ℝ] symmSubmodule n :=
  let f : symmSubmodule n →ₗ[ℝ] symmSubmodule n :=
    { toFun := fun H ↦ ⟨Aclᵀ * H.1 + H.1 * Acl, by
        have hH : H.1.IsSymm := H.2
        change (Aclᵀ * H.1 + H.1 * Acl)ᵀ = Aclᵀ * H.1 + H.1 * Acl
        rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hH.eq, add_comm]⟩
      map_add' := fun H₁ H₂ ↦ Subtype.ext <| by simp [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c H ↦ Subtype.ext <| by simp [smul_add] }
  LinearMap.mkContinuous f (2 * (Fintype.card n : ℝ) * ‖Acl‖) fun H ↦ by
    change ‖Aclᵀ * H.1 + H.1 * Acl‖ ≤ 2 * (Fintype.card n : ℝ) * ‖Acl‖ * ‖H.1‖
    rw [Matrix.norm_le_iff (by positivity)]
    intro i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Real.norm_eq_abs]
    have h1 : |∑ k : n, Aclᵀ i k * H.1 k j| ≤ (Fintype.card n : ℝ) * ‖Acl‖ * ‖H.1‖ := by
      calc |∑ k : n, Aclᵀ i k * H.1 k j|
          ≤ ∑ k : n, |Aclᵀ i k * H.1 k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : n, ‖Acl‖ * ‖H.1‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, transpose_apply]
            exact mul_le_mul (Matrix.norm_apply_le_norm Acl) (Matrix.norm_apply_le_norm H.1)
              (abs_nonneg _) (norm_nonneg _)
        _ = (Fintype.card n : ℝ) * ‖Acl‖ * ‖H.1‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : |∑ k : n, H.1 i k * Acl k j| ≤ (Fintype.card n : ℝ) * ‖Acl‖ * ‖H.1‖ := by
      calc |∑ k : n, H.1 i k * Acl k j|
          ≤ ∑ k : n, |H.1 i k * Acl k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : n, ‖Acl‖ * ‖H.1‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul (Matrix.norm_apply_le_norm Acl) (Matrix.norm_apply_le_norm H.1)
              (abs_nonneg _) (norm_nonneg _)
        _ = (Fintype.card n : ℝ) * ‖Acl‖ * ‖H.1‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith [abs_add_le (∑ k : n, Aclᵀ i k * H.1 k j) (∑ k : n, H.1 i k * Acl k j)]

private lemma contDiff_matrix_entry {a b : Type*} [Fintype a] [Fintype b] (i : a) (j : b) :
    ContDiff ℝ ⊤ (fun M : Matrix a b ℝ ↦ M i j) := by
  let f : Matrix a b ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (LinearMap.mkContinuous f 1 fun M ↦ by
    rw [one_mul, Real.norm_eq_abs]
    exact Matrix.norm_apply_le_norm M).contDiff

private lemma contDiff_finset_prod {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_matrix_det {a : Type*} [Fintype a] [DecidableEq a] :
    ContDiff ℝ ⊤ (fun M : Matrix a a ℝ ↦ M.det) := by
  have heq : (fun M : Matrix a a ℝ ↦ M.det) =
      fun M ↦ ∑ σ : Equiv.Perm a, (Equiv.Perm.sign σ : ℝ) * ∏ i : a, M (σ i) i := by
    ext M
    exact Matrix.det_apply' M
  rw [heq]
  exact ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const
    (contDiff_finset_prod Finset.univ fun i _ ↦ contDiff_matrix_entry (σ i) i)

private lemma contDiff_matrix_adjugate {a : Type*} [Fintype a] [DecidableEq a] :
    ContDiff ℝ ⊤ (fun M : Matrix a a ℝ ↦ M.adjugate) := by
  let E : a → a → Matrix a a ℝ := fun i j ↦
    Matrix.of fun r c ↦ if r = i ∧ c = j then (1 : ℝ) else 0
  have heq : (fun M : Matrix a a ℝ ↦ M.adjugate) =
      fun M ↦ ∑ i : a, ∑ j : a, (zeroRowCLM j M + E j i).det • E i j := by
    ext M r c
    have hentry : ∀ i j : a, M.adjugate i j = (zeroRowCLM j M + E j i).det := by
      intro i j
      rw [Matrix.adjugate_apply, zeroRowCLM_apply]
      congr 1
      ext x y
      by_cases hx : x = j
      · subst hx
        simp [E, Matrix.updateRow_apply, Pi.single_apply, eq_comm]
      · simp [E, Matrix.updateRow_apply, hx]
    simp_rw [← hentry]
    rw [Matrix.sum_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
    simp [ite_and]
  rw [heq]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  exact (contDiff_matrix_det.comp ((zeroRowCLM j).contDiff.add contDiff_const)).smul contDiff_const

private lemma contDiffAt_matrix_inv {a : Type*} [Fintype a] [DecidableEq a]
    {R₀ : Matrix a a ℝ} (hR₀ : R₀.det ≠ 0) :
    ContDiffAt ℝ ⊤ (fun R : Matrix a a ℝ ↦ R⁻¹) R₀ := by
  have heq : (fun R : Matrix a a ℝ ↦ R⁻¹) = fun R ↦ R.det⁻¹ • R.adjugate := by
    ext R
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((contDiffAt_inv ℝ hR₀).comp R₀ contDiff_matrix_det.contDiffAt).smul
    contDiff_matrix_adjugate.contDiffAt

private lemma contDiffAt_matrix_mul {X a b c : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype a] [Fintype b] [Fintype c]
    {f : X → Matrix a b ℝ} {g : X → Matrix b c ℝ} {x₀ : X}
    (hf : ContDiffAt ℝ ⊤ f x₀) (hg : ContDiffAt ℝ ⊤ g x₀) :
    ContDiffAt ℝ ⊤ (fun x ↦ f x * g x) x₀ := by
  let f₀ : Matrix a b ℝ →ₗ[ℝ] (Matrix b c ℝ →ₗ[ℝ] Matrix a c ℝ) :=
    { toFun := fun A ↦
        { toFun := fun M ↦ A * M
          map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
          map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
      map_add' := fun A₁ A₂ ↦ by ext M i j; simp [Matrix.add_mul]
      map_smul' := fun r A ↦ by ext M i j; simp [Matrix.smul_mul] }
  let B : Matrix a b ℝ →L[ℝ] Matrix b c ℝ →L[ℝ] Matrix a c ℝ :=
    LinearMap.mkContinuous₂ f₀ (Fintype.card b : ℝ) fun A M ↦ by
      change ‖A * M‖ ≤ (Fintype.card b : ℝ) * ‖A‖ * ‖M‖
      rw [Matrix.norm_le_iff (by positivity)]
      intro i j
      rw [Matrix.mul_apply, Real.norm_eq_abs]
      calc |∑ k : b, A i k * M k j|
          ≤ ∑ k : b, |A i k * M k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : b, ‖A‖ * ‖M‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm M)
              (abs_nonneg _) (norm_nonneg _)
        _ = (Fintype.card b : ℝ) * ‖A‖ * ‖M‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  exact (B.contDiff.contDiffAt.comp x₀ hf).clm_apply hg

private lemma contDiffAt_matrix_transpose {X a b : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype a] [Fintype b]
    {f : X → Matrix a b ℝ} {x₀ : X} (hf : ContDiffAt ℝ ⊤ f x₀) :
    ContDiffAt ℝ ⊤ (fun x ↦ (f x)ᵀ) x₀ := by
  let f₀ : Matrix a b ℝ →ₗ[ℝ] Matrix b a ℝ :=
    { toFun := Matrix.transpose
      map_add' := fun _ _ ↦ Matrix.transpose_add _ _
      map_smul' := fun r A ↦ Matrix.transpose_smul r A }
  let T : Matrix a b ℝ →L[ℝ] Matrix b a ℝ :=
    LinearMap.mkContinuous f₀ 1 fun A ↦ by
      change ‖Aᵀ‖ ≤ 1 * ‖A‖
      rw [one_mul, Matrix.norm_le_iff (norm_nonneg A)]
      intro i j
      exact Matrix.norm_apply_le_norm A
  exact T.contDiff.contDiffAt.comp x₀ hf

private abbrev CareParams (n m : Type*) :=
  Matrix n n ℝ × Matrix n m ℝ × Matrix m m ℝ × symmSubmodule n

private noncomputable def careResidualMap (n m : Type*)
    [Fintype n] [Fintype m] [DecidableEq m]
    (u : CareParams n m × symmSubmodule n) : symmSubmodule n :=
  ⟨careResidual u.1.1 u.1.2.1 (symmPart u.1.2.2.1⁻¹) u.1.2.2.2.1 u.2.1,
    isSymm_careResidual u.1.1 u.1.2.1 (isSymm_symmPart _) u.1.2.2.2.2 u.2.2⟩

private lemma contDiffAt_careResidualMap {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq m]
    {u₀ : CareParams n m × symmSubmodule n} (hR₀ : u₀.1.2.2.1.det ≠ 0) :
    ContDiffAt ℝ ⊤ (careResidualMap n m) u₀ := by
  let valN : symmSubmodule n →L[ℝ] Matrix n n ℝ := (symmSubmodule n).subtypeL
  have hA : ContDiffAt ℝ ⊤ (fun u : CareParams n m × symmSubmodule n ↦ u.1.1) u₀ :=
    contDiffAt_fst.fst
  have hB : ContDiffAt ℝ ⊤ (fun u : CareParams n m × symmSubmodule n ↦ u.1.2.1) u₀ :=
    contDiffAt_fst.snd.fst
  have hRinv : ContDiffAt ℝ ⊤ (fun u : CareParams n m × symmSubmodule n ↦ u.1.2.2.1⁻¹) u₀ :=
    (contDiffAt_matrix_inv hR₀).comp u₀ contDiffAt_fst.snd.snd.fst
  have hW : ContDiffAt ℝ ⊤
      (fun u : CareParams n m × symmSubmodule n ↦ symmPart u.1.2.2.1⁻¹) u₀ :=
    (symmHalfCLM m).contDiff.contDiffAt.comp u₀ hRinv
  have hQ : ContDiffAt ℝ ⊤ (fun u : CareParams n m × symmSubmodule n ↦ u.1.2.2.2.1) u₀ :=
    valN.contDiff.contDiffAt.comp u₀ contDiffAt_fst.snd.snd.snd
  have hP : ContDiffAt ℝ ⊤ (fun u : CareParams n m × symmSubmodule n ↦ u.2.1) u₀ :=
    valN.contDiff.contDiffAt.comp u₀ contDiffAt_snd
  have hres : ContDiffAt ℝ ⊤
      (fun u : CareParams n m × symmSubmodule n ↦
        careResidual u.1.1 u.1.2.1 (symmPart u.1.2.2.1⁻¹) u.1.2.2.2.1 u.2.1) u₀ := by
    simp only [careResidual_def]
    exact (((contDiffAt_matrix_mul (contDiffAt_matrix_transpose hA) hP).add
      (contDiffAt_matrix_mul hP hA)).sub
      (contDiffAt_matrix_mul
        (contDiffAt_matrix_mul (contDiffAt_matrix_mul (contDiffAt_matrix_mul hP hB) hW)
          (contDiffAt_matrix_transpose hB)) hP)).add hQ
  have hcomp : careResidualMap n m = fun u ↦
      symmProjCLM n (careResidual u.1.1 u.1.2.1 (symmPart u.1.2.2.1⁻¹) u.1.2.2.2.1 u.2.1) := by
    ext u i j
    exact congr_fun₂ (symmPart_eq_self (isSymm_careResidual u.1.1 u.1.2.1 (isSymm_symmPart _)
      u.1.2.2.2.2 u.2.2)).symm i j
  rw [hcomp]
  exact (symmProjCLM n).contDiff.contDiffAt.comp u₀ hres

private lemma hasFDerivAt_careResidualMap_snd {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq m]
    {A₀ : Matrix n n ℝ} {B₀ : Matrix n m ℝ} {R₀ : Matrix m m ℝ}
    (hR₀ : R₀.IsSymm) (Q₀ P₀ : symmSubmodule n) :
    let u₀ : CareParams n m × symmSubmodule n := ((A₀, B₀, R₀, Q₀), P₀)
    let Acl := careClosedLoop A₀ B₀ R₀ P₀.1
    HasFDerivAt (fun H : symmSubmodule n ↦ careResidualMap n m (u₀.1, H))
      (lyapCLM Acl) P₀ := by
  intro u₀ Acl
  let W₀ : Matrix n n ℝ := B₀ * R₀⁻¹ * B₀ᵀ
  have hW₀_symm : W₀.IsSymm := by
    dsimp [IsSymm]
    rw [transpose_mul, transpose_mul, transpose_transpose, hR₀.inv.eq]
    exact (Matrix.mul_assoc B₀ R₀⁻¹ B₀ᵀ).symm
  have hAcl : Acl = A₀ - W₀ * P₀.1 := by
    dsimp [Acl, W₀]
    rw [careClosedLoop_def, careGain_def]
    simp only [Matrix.mul_assoc]
  have hAclT : Aclᵀ = A₀ᵀ - P₀.1 * W₀ := by
    have hP₀ : P₀.1.IsSymm := P₀.2
    rw [hAcl, transpose_sub, transpose_mul, hP₀.eq, hW₀_symm.eq]
  have hRinv_symm : symmPart R₀⁻¹ = R₀⁻¹ := symmPart_eq_self hR₀.inv
  have hexpand : ∀ H : symmSubmodule n,
      (careResidualMap n m (u₀.1, P₀ + H) : Matrix n n ℝ) -
        (careResidualMap n m (u₀.1, P₀) : Matrix n n ℝ) -
        (lyapCLM Acl H : Matrix n n ℝ) =
        -(H.1 * W₀ * H.1) := by
    intro H
    change (careResidual A₀ B₀ (symmPart R₀⁻¹) Q₀.1 (P₀.1 + H.1)) -
        (careResidual A₀ B₀ (symmPart R₀⁻¹) Q₀.1 P₀.1) -
        (Aclᵀ * H.1 + H.1 * Acl) = -(H.1 * W₀ * H.1)
    rw [hRinv_symm, hAclT, hAcl, careResidual_def, careResidual_def]
    have hW_assoc : ∀ X Y : Matrix n n ℝ, X * B₀ * R₀⁻¹ * B₀ᵀ * Y = X * W₀ * Y := fun X Y ↦ by
      simp only [W₀, Matrix.mul_assoc]
    rw [hW_assoc (P₀.1 + H.1) (P₀.1 + H.1), hW_assoc P₀.1 P₀.1]
    noncomm_ring
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have hquad : (fun H : symmSubmodule n ↦
      careResidualMap n m (u₀.1, P₀ + H) -
        careResidualMap n m (u₀.1, P₀) - lyapCLM Acl H) =O[𝓝 0]
      fun H : symmSubmodule n ↦ ‖H‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound ((Fintype.card n : ℝ) ^ 2 * ‖W₀‖) ?_
    filter_upwards with H
    have hcoe : ‖careResidualMap n m (u₀.1, P₀ + H) -
        careResidualMap n m (u₀.1, P₀) - lyapCLM Acl H‖ =
        ‖(careResidualMap n m (u₀.1, P₀ + H) : Matrix n n ℝ) -
          (careResidualMap n m (u₀.1, P₀) : Matrix n n ℝ) -
          (lyapCLM Acl H : Matrix n n ℝ)‖ := rfl
    rw [hcoe, hexpand H, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
    change ‖H.1 * W₀ * H.1‖ ≤ (Fintype.card n : ℝ) ^ 2 * ‖W₀‖ * ‖H.1‖ ^ 2
    rw [Matrix.norm_le_iff (by positivity)]
    intro i j
    rw [Matrix.mul_apply, Real.norm_eq_abs]
    have hmul : ∀ p q : Matrix n n ℝ, ∀ r s : n,
        |(p * q) r s| ≤ (Fintype.card n : ℝ) * ‖p‖ * ‖q‖ := by
      intro p q r s
      rw [Matrix.mul_apply]
      calc |∑ k : n, p r k * q k s|
          ≤ ∑ k : n, |p r k * q k s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : n, ‖p‖ * ‖q‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (Matrix.norm_apply_le_norm p) (Matrix.norm_apply_le_norm q)
              (abs_nonneg _) (norm_nonneg _)
        _ = (Fintype.card n : ℝ) * ‖p‖ * ‖q‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc |∑ k : n, (H.1 * W₀) i k * H.1 k j|
        ≤ ∑ k : n, |(H.1 * W₀) i k * H.1 k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : n, ((Fintype.card n : ℝ) * ‖H.1‖ * ‖W₀‖) * ‖H.1‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hmul H.1 W₀ i k) (Matrix.norm_apply_le_norm H.1)
            (abs_nonneg _) (by positivity)
      _ = (Fintype.card n : ℝ) ^ 2 * ‖W₀‖ * ‖H.1‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  refine hquad.trans_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : symmSubmodule n) hc] with H hH
  rw [mem_ball_zero_iff] at hH
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hH.le (norm_nonneg H)

private lemma exists_implicit_stabilizingCARE {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A₀ Q₀ : Matrix n n ℝ} {B₀ : Matrix n m ℝ} {R₀ : Matrix m m ℝ}
    (hR₀ : R₀.PosDef) (hQ₀ : Q₀.PosSemidef)
    (hstab₀ : IsContinuousStabilizable A₀ B₀)
    (hdet₀ : IsContinuousDetectable A₀ (CFC.sqrt Q₀)) :
    let P₀ := stabilizingCARE A₀ B₀ R₀ Q₀
    ∃ ψ : CareParams n m → symmSubmodule n,
      ψ (A₀, B₀, R₀, ⟨Q₀, hQ₀.isHermitian.isSymm⟩) =
        ⟨P₀, (posSemidef_stabilizingCARE
          ⟨P₀, posSemidef_and_isStabilizingCARE_stabilizingCARE hR₀ hQ₀ hstab₀ hdet₀⟩
          ).isHermitian.isSymm⟩ ∧
      ContDiffAt ℝ ⊤ ψ (A₀, B₀, R₀, ⟨Q₀, hQ₀.isHermitian.isSymm⟩) ∧
      ∀ᶠ u in 𝓝 (A₀, B₀, R₀, ⟨Q₀, hQ₀.isHermitian.isSymm⟩),
        careResidualMap n m (u, ψ u) = 0 ∧
        (careClosedLoop u.1 u.2.1 u.2.2.1 (ψ u).1).IsHurwitzStable := by
  intro P₀
  obtain ⟨hP₀_psd, hP₀_stab⟩ :=
    posSemidef_and_isStabilizingCARE_stabilizingCARE hR₀ hQ₀ hstab₀ hdet₀
  have hP₀_symm : P₀ ∈ symmSubmodule n := hP₀_psd.isHermitian.isSymm
  have hQ₀_symm : Q₀ ∈ symmSubmodule n := hQ₀.isHermitian.isSymm
  have hR₀_symm : R₀.IsSymm := hR₀.isHermitian.isSymm
  let q₀ : symmSubmodule n := ⟨Q₀, hQ₀_symm⟩
  let x₀ : CareParams n m := (A₀, B₀, R₀, q₀)
  let y₀ : symmSubmodule n := ⟨P₀, hP₀_symm⟩
  have hcdf : ContDiffAt ℝ ⊤ (careResidualMap n m) (x₀, y₀) :=
    contDiffAt_careResidualMap ((Matrix.isUnit_iff_isUnit_det R₀).mp hR₀.isUnit).ne_zero
  let Acl₀ : Matrix n n ℝ := careClosedLoop A₀ B₀ R₀ P₀
  let D₂ : symmSubmodule n →L[ℝ] symmSubmodule n := lyapCLM Acl₀
  have hd₂_snd : HasFDerivAt (fun H : symmSubmodule n ↦ careResidualMap n m (x₀, H)) D₂ y₀ :=
    hasFDerivAt_careResidualMap_snd hR₀_symm q₀ y₀
  have hd_full : HasFDerivAt (careResidualMap n m) (fderiv ℝ (careResidualMap n m) (x₀, y₀))
      (x₀, y₀) :=
    (hcdf.differentiableAt (by simp)).hasFDerivAt
  have hd₂_comp : HasFDerivAt (fun H : symmSubmodule n ↦ careResidualMap n m (x₀, H))
      (fderiv ℝ (careResidualMap n m) (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ (CareParams n m)
        (symmSubmodule n)) y₀ :=
    hd_full.comp y₀ ((hasFDerivAt_const x₀ y₀).prodMk (hasFDerivAt_id y₀))
  have hD₂_eq : fderiv ℝ (careResidualMap n m) (x₀, y₀) ∘L
      ContinuousLinearMap.inr ℝ (CareParams n m) (symmSubmodule n) = D₂ :=
    hd₂_comp.unique hd₂_snd
  have hD₂_inj : Function.Injective D₂ := by
    rw [injective_iff_map_eq_zero]
    intro H hH
    have hv : Acl₀ᵀ * H.1 + H.1 * Acl₀ = 0 := congrArg Subtype.val hH
    have hlyap : Acl₀ᵀ * H.1 + H.1 * Acl₀ᵀᵀ = 0 := by rwa [transpose_transpose]
    exact Subtype.ext (hP₀_stab.2.transpose.eq_zero_of_mul_add_mul_transpose_eq_zero hlyap)
  have hD₂_bij : Function.Bijective D₂ :=
    ⟨hD₂_inj, LinearMap.injective_iff_surjective.mp hD₂_inj⟩
  let e₂ : symmSubmodule n ≃L[ℝ] symmSubmodule n :=
    (LinearEquiv.ofBijective D₂.toLinearMap hD₂_bij).toContinuousLinearEquiv
  have hinv₂ : (fderiv ℝ (careResidualMap n m) (x₀, y₀) ∘L
      ContinuousLinearMap.inr ℝ (CareParams n m) (symmSubmodule n)).IsInvertible := by
    rw [hD₂_eq]
    exact ⟨e₂, rfl⟩
  let ψ : CareParams n m → symmSubmodule n := hcdf.implicitFunction (by simp) hinv₂
  have hψ_self : ψ x₀ = y₀ := hcdf.implicitFunction_apply_self (by simp) hinv₂
  have hψ_cd : ContDiffAt ℝ ⊤ ψ x₀ := hcdf.contDiffAt_implicitFunction (by simp) hinv₂
  have hψ_ev : ∀ᶠ u in 𝓝 x₀, careResidualMap n m (u, ψ u) = careResidualMap n m (x₀, y₀) :=
    hcdf.eventually_apply_implicitFunction (by simp) hinv₂
  have h0_eq : careResidualMap n m (x₀, y₀) = 0 := Subtype.ext <| by
    simp only [careResidualMap, x₀, y₀, symmPart_eq_self hR₀_symm.inv]
    exact hP₀_stab.1.2
  have hcl_cont : ContinuousAt
      (fun u : CareParams n m ↦ careClosedLoop u.1 u.2.1 u.2.2.1 (ψ u).1) x₀ := by
    have hR₀_det : R₀.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det R₀).mp hR₀.isUnit).ne_zero
    have h1 : ContDiffAt ℝ ⊤ (fun u : CareParams n m ↦ u.1) x₀ := contDiffAt_fst
    have h2 : ContDiffAt ℝ ⊤ (fun u : CareParams n m ↦ u.2.1) x₀ := contDiffAt_snd.fst
    have h3 : ContDiffAt ℝ ⊤ (fun u : CareParams n m ↦ u.2.2.1⁻¹) x₀ :=
      (contDiffAt_matrix_inv hR₀_det).comp x₀ contDiffAt_snd.snd.fst
    have h4 : ContDiffAt ℝ ⊤ (fun u : CareParams n m ↦ (ψ u).1) x₀ :=
      (symmSubmodule n).subtypeL.contDiff.contDiffAt.comp x₀ hψ_cd
    simp only [careClosedLoop_def, careGain_def]
    exact (h1.sub (contDiffAt_matrix_mul h2
      (contDiffAt_matrix_mul (contDiffAt_matrix_mul h3 (contDiffAt_matrix_transpose h2)) h4))
      ).continuousAt
  have hcl_nhds : ∀ᶠ u in 𝓝 x₀, (careClosedLoop u.1 u.2.1 u.2.2.1 (ψ u).1).IsHurwitzStable :=
    hcl_cont (isOpen_isHurwitzStable.mem_nhds (by simpa [x₀, hψ_self, y₀] using hP₀_stab.2))
  refine ⟨ψ, hψ_self, hψ_cd, ?_⟩
  filter_upwards [hψ_ev, hcl_nhds] with u hu hcl
  exact ⟨hu.trans h0_eq, hcl⟩

private lemma stabilizingCARE_spec_of_implicit {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {P : symmSubmodule n} (hxR : R.PosDef) (hxQ : Q.PosSemidef)
    (hres : careResidualMap n m ((A, B, R, symmProjCLM n Q), P) = 0)
    (hcl : (careClosedLoop A B R P.1).IsHurwitzStable) :
    P.1.PosSemidef ∧ IsStabilizingCARE A B R Q P.1 ∧ stabilizingCARE A B R Q = P.1 := by
  have hxR_symm : R.IsSymm := hxR.isHermitian.isSymm
  have hxQ_symm : Q.IsSymm := hxQ.isHermitian.isSymm
  have hcare_res : careResidual A B R⁻¹ Q P.1 = 0 := by
    have hv := congrArg Subtype.val hres
    simpa [careResidualMap, symmPart_eq_self hxR_symm.inv, symmProjCLM_apply_of_isSymm hxQ_symm]
      using hv
  have hstab : IsStabilizingCARE A B R Q P.1 := ⟨⟨P.2, hcare_res⟩, hcl⟩
  have hP_psd : P.1.PosSemidef := by
    let K : Matrix m n ℝ := careGain B R P.1
    let Acl : Matrix n n ℝ := careClosedLoop A B R P.1
    have hRinvR : R⁻¹ * R = 1 :=
      Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hxR.isUnit)
    have hlyap_eq : Aclᵀ * P.1 + P.1 * Acl + (Q + Kᵀ * R * K) = 0 := by
      have hGtR : Kᵀ * R = P.1 * B := by
        dsimp [K]
        rw [careGain_def, transpose_mul, transpose_mul, transpose_transpose, P.2.eq,
          hxR_symm.inv.eq, Matrix.mul_assoc, Matrix.mul_assoc, hRinvR, Matrix.mul_one]
      have hK_quad : Kᵀ * R * K = P.1 * B * R⁻¹ * Bᵀ * P.1 := by
        rw [hGtR]
        dsimp [K]
        rw [careGain_def]
        simp only [Matrix.mul_assoc]
      have hterm1 : (B * (R⁻¹ * Bᵀ * P.1))ᵀ * P.1 = P.1 * B * R⁻¹ * Bᵀ * P.1 := by
        rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, P.2.eq,
          hxR_symm.inv.eq]
        simp only [Matrix.mul_assoc]
      have hcl_expand : Aclᵀ * P.1 + P.1 * Acl =
          Aᵀ * P.1 + P.1 * A - 2 • (P.1 * B * R⁻¹ * Bᵀ * P.1) := by
        dsimp [Acl]
        rw [careClosedLoop_def, careGain_def, transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
          hterm1, two_smul]
        simp only [Matrix.mul_assoc]
        abel
      rw [hcl_expand, hK_quad]
      have hid : Aᵀ * P.1 + P.1 * A - 2 • (P.1 * B * R⁻¹ * Bᵀ * P.1) +
          (Q + P.1 * B * R⁻¹ * Bᵀ * P.1) = careResidual A B R⁻¹ Q P.1 := by
        rw [careResidual_def, two_smul]
        abel
      rw [hid, hcare_res]
    have hneg_psd : (-(Aclᵀ * P.1 + P.1 * Acl)).PosSemidef := by
      have heq : -(Aclᵀ * P.1 + P.1 * Acl) = Q + Kᵀ * R * K :=
        neg_eq_iff_add_eq_zero.mpr hlyap_eq
      rw [heq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hxQ.add (hxR.posSemidef.conjTranspose_mul_mul_same K)
    exact hcl.posSemidef_of_lyapunov_nonpos P.2 hneg_psd
  exact ⟨hP_psd, hstab, stabilizingCARE_eq_of_isStabilizingCARE hxR_symm hP_psd hstab⟩

/-- **Local persistence of stabilizing CARE solutions**: if `A, B, R, Q` are continuous at `x₀`,
`(R x).PosDef` and `(Q x).PosSemidef` near `x₀`, `(A x₀, B x₀)` is continuously stabilizable, and
`(A x₀, CFC.sqrt (Q x₀))` is continuously detectable, then on a neighborhood of `x₀`,
`stabilizingCARE (A x) (B x) (R x) (Q x)` is positive semidefinite and solves
`Matrix.IsStabilizingCARE (A x) (B x) (R x) (Q x)`. -/
theorem eventually_isStabilizingCARE {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {X : Type*} [TopologicalSpace X]
    {A Q : X → Matrix n n ℝ} {B : X → Matrix n m ℝ} {R : X → Matrix m m ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀)
    (hR : ContinuousAt R x₀) (hQ : ContinuousAt Q x₀)
    (hR_pos : ∀ᶠ x in 𝓝 x₀, (R x).PosDef) (hQ_psd : ∀ᶠ x in 𝓝 x₀, (Q x).PosSemidef)
    (hstab₀ : IsContinuousStabilizable (A x₀) (B x₀))
    (hdet₀ : IsContinuousDetectable (A x₀) (CFC.sqrt (Q x₀))) :
    ∀ᶠ x in 𝓝 x₀,
      (stabilizingCARE (A x) (B x) (R x) (Q x)).PosSemidef ∧
        IsStabilizingCARE (A x) (B x) (R x) (Q x) (stabilizingCARE (A x) (B x) (R x) (Q x)) := by
  have hR₀ := hR_pos.self_of_nhds
  have hQ₀ := hQ_psd.self_of_nhds
  obtain ⟨ψ, -, _, hψ_spec⟩ := exists_implicit_stabilizingCARE hR₀ hQ₀ hstab₀ hdet₀
  let φ : X → CareParams n m := fun x ↦ (A x, B x, R x, symmProjCLM n (Q x))
  have hA' : ContinuousAt A x₀ := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (continuousAt_pi.mp (continuousAt_pi.mp hA i) j)
  have hB' : ContinuousAt B x₀ := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (continuousAt_pi.mp (continuousAt_pi.mp hB i) j)
  have hR' : ContinuousAt R x₀ := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (continuousAt_pi.mp (continuousAt_pi.mp hR i) j)
  have hQ' : ContinuousAt Q x₀ := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (continuousAt_pi.mp (continuousAt_pi.mp hQ i) j)
  have hφ_cont : ContinuousAt φ x₀ :=
    hA'.prodMk (hB'.prodMk (hR'.prodMk ((symmProjCLM n).continuous.continuousAt.comp hQ')))
  have hφ₀ : φ x₀ = (A x₀, B x₀, R x₀, ⟨Q x₀, hQ₀.isHermitian.isSymm⟩) := by
    ext <;> simp [φ, symmProjCLM_apply_of_isSymm hQ₀.isHermitian.isSymm]
  have hspec_x : ∀ᶠ x in 𝓝 x₀,
      careResidualMap n m (φ x, ψ (φ x)) = 0 ∧
        (careClosedLoop (A x) (B x) (R x) (ψ (φ x)).1).IsHurwitzStable := by
    filter_upwards [hφ_cont (hφ₀ ▸ hψ_spec)] with x hx
    simpa [φ] using hx
  filter_upwards [hR_pos, hQ_psd, hspec_x] with x hxR hxQ ⟨hres, hcl⟩
  obtain ⟨hP_psd, hstab, hP_eq⟩ := stabilizingCARE_spec_of_implicit hxR hxQ hres hcl
  rw [hP_eq]
  exact ⟨hP_psd, hstab⟩

/-- **Smooth (`C^k`) dependence of `Matrix.stabilizingCARE`** (entrywise form): for any `k : ℕ∞ω`,
if all entries of `A, B, R, Q` are `ContDiffAt ℝ k` at `x₀`, `(R x).PosDef` and `(Q x).PosSemidef`
near `x₀`, `(A x₀, B x₀)` is continuously stabilizable, and `(A x₀, CFC.sqrt (Q x₀))` is
continuously detectable, then every entry of `fun x ↦ stabilizingCARE (A x) (B x) (R x) (Q x)` is
`ContDiffAt ℝ k` at `x₀`. -/
theorem contDiffAt_stabilizingCARE {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A Q : E → Matrix n n ℝ} {B : E → Matrix n m ℝ} {R : E → Matrix m m ℝ}
    {k : ℕ∞ω} {x₀ : E}
    (hA : ∀ i j, ContDiffAt ℝ k (fun x ↦ A x i j) x₀)
    (hB : ∀ i j, ContDiffAt ℝ k (fun x ↦ B x i j) x₀)
    (hR : ∀ i j, ContDiffAt ℝ k (fun x ↦ R x i j) x₀)
    (hQ : ∀ i j, ContDiffAt ℝ k (fun x ↦ Q x i j) x₀)
    (hR_pos : ∀ᶠ x in 𝓝 x₀, (R x).PosDef) (hQ_psd : ∀ᶠ x in 𝓝 x₀, (Q x).PosSemidef)
    (hstab₀ : IsContinuousStabilizable (A x₀) (B x₀))
    (hdet₀ : IsContinuousDetectable (A x₀) (CFC.sqrt (Q x₀))) :
    ∀ i j, ContDiffAt ℝ k (fun x ↦ stabilizingCARE (A x) (B x) (R x) (Q x) i j) x₀ := by
  have hR₀ := hR_pos.self_of_nhds
  have hQ₀ := hQ_psd.self_of_nhds
  obtain ⟨ψ, -, hψ_cd, hψ_spec⟩ := exists_implicit_stabilizingCARE hR₀ hQ₀ hstab₀ hdet₀
  have hA_cd : ContDiffAt ℝ k A x₀ := contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr (hA i)
  have hB_cd : ContDiffAt ℝ k B x₀ := contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr (hB i)
  have hR_cd : ContDiffAt ℝ k R x₀ := contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr (hR i)
  have hQ_cd : ContDiffAt ℝ k Q x₀ := contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr (hQ i)
  let φ : E → CareParams n m := fun x ↦ (A x, B x, R x, symmProjCLM n (Q x))
  have hφ_cd : ContDiffAt ℝ k φ x₀ :=
    hA_cd.prodMk (hB_cd.prodMk (hR_cd.prodMk ((symmProjCLM n).contDiff.contDiffAt.comp x₀ hQ_cd)))
  have hφ₀ : φ x₀ = (A x₀, B x₀, R x₀, ⟨Q x₀, hQ₀.isHermitian.isSymm⟩) := by
    ext <;> simp [φ, symmProjCLM_apply_of_isSymm hQ₀.isHermitian.isSymm]
  have hψ_cd' : ContDiffAt ℝ k ψ (φ x₀) := by
    rw [hφ₀]
    exact hψ_cd.of_le le_top
  have hψ_k : ContDiffAt ℝ k (fun x ↦ (ψ (φ x)).1) x₀ :=
    (symmSubmodule n).subtypeL.contDiff.contDiffAt.comp x₀ (hψ_cd'.comp x₀ hφ_cd)
  have hev : (fun x ↦ stabilizingCARE (A x) (B x) (R x) (Q x)) =ᶠ[𝓝 x₀]
      fun x ↦ (ψ (φ x)).1 := by
    have hspec_x : ∀ᶠ x in 𝓝 x₀,
        careResidualMap n m (φ x, ψ (φ x)) = 0 ∧
          (careClosedLoop (A x) (B x) (R x) (ψ (φ x)).1).IsHurwitzStable := by
      filter_upwards [hφ_cd.continuousAt (hφ₀ ▸ hψ_spec)] with x hx
      simpa [φ] using hx
    filter_upwards [hR_pos, hQ_psd, hspec_x] with x hxR hxQ ⟨hres, hcl⟩
    exact (stabilizingCARE_spec_of_implicit hxR hxQ hres hcl).2.2
  have hP_cd : ContDiffAt ℝ k (fun x ↦ stabilizingCARE (A x) (B x) (R x) (Q x)) x₀ :=
    hψ_k.congr_of_eventuallyEq hev
  exact fun i j ↦ (contDiffAt_pi.mp (contDiffAt_pi.mp hP_cd i)) j

/-- **Continuity of `Matrix.stabilizingCARE`**: if `A, B, R, Q` are continuous at `x₀`,
`(R x).PosDef` and `(Q x).PosSemidef` near `x₀`, `(A x₀, B x₀)` is continuously stabilizable, and
`(A x₀, CFC.sqrt (Q x₀))` is continuously detectable, then
`fun x ↦ stabilizingCARE (A x) (B x) (R x) (Q x)` is continuous at `x₀`. -/
theorem continuousAt_stabilizingCARE {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {X : Type*} [TopologicalSpace X]
    {A Q : X → Matrix n n ℝ} {B : X → Matrix n m ℝ} {R : X → Matrix m m ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀)
    (hR : ContinuousAt R x₀) (hQ : ContinuousAt Q x₀)
    (hR_pos : ∀ᶠ x in 𝓝 x₀, (R x).PosDef) (hQ_psd : ∀ᶠ x in 𝓝 x₀, (Q x).PosSemidef)
    (hstab₀ : IsContinuousStabilizable (A x₀) (B x₀))
    (hdet₀ : IsContinuousDetectable (A x₀) (CFC.sqrt (Q x₀))) :
    ContinuousAt (fun x ↦ stabilizingCARE (A x) (B x) (R x) (Q x)) x₀ := by
  have hR₀ := hR_pos.self_of_nhds
  have hQ₀ := hQ_psd.self_of_nhds
  obtain ⟨ψ, -, hψ_cd, hψ_spec⟩ := exists_implicit_stabilizingCARE hR₀ hQ₀ hstab₀ hdet₀
  let φ : X → CareParams n m := fun x ↦ (A x, B x, R x, symmProjCLM n (Q x))
  have hA' : ContinuousAt A x₀ := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (continuousAt_pi.mp (continuousAt_pi.mp hA i) j)
  have hB' : ContinuousAt B x₀ := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (continuousAt_pi.mp (continuousAt_pi.mp hB i) j)
  have hR' : ContinuousAt R x₀ := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (continuousAt_pi.mp (continuousAt_pi.mp hR i) j)
  have hQ' : ContinuousAt Q x₀ := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (continuousAt_pi.mp (continuousAt_pi.mp hQ i) j)
  have hφ_cont : ContinuousAt φ x₀ :=
    hA'.prodMk (hB'.prodMk (hR'.prodMk ((symmProjCLM n).continuous.continuousAt.comp hQ')))
  have hφ₀ : φ x₀ = (A x₀, B x₀, R x₀, ⟨Q x₀, hQ₀.isHermitian.isSymm⟩) := by
    ext <;> simp [φ, symmProjCLM_apply_of_isSymm hQ₀.isHermitian.isSymm]
  have hψ_cont' : ContinuousAt ψ (φ x₀) := by
    rw [hφ₀]
    exact hψ_cd.continuousAt
  have hψ_cont : ContinuousAt (fun x ↦ (ψ (φ x)).1) x₀ :=
    continuous_subtype_val.continuousAt.comp (hψ_cont'.comp hφ_cont)
  have hev : (fun x ↦ (ψ (φ x)).1) =ᶠ[𝓝 x₀]
      fun x ↦ stabilizingCARE (A x) (B x) (R x) (Q x) := by
    have hspec_x : ∀ᶠ x in 𝓝 x₀,
        careResidualMap n m (φ x, ψ (φ x)) = 0 ∧
          (careClosedLoop (A x) (B x) (R x) (ψ (φ x)).1).IsHurwitzStable := by
      filter_upwards [hφ_cont (hφ₀ ▸ hψ_spec)] with x hx
      simpa [φ] using hx
    filter_upwards [hR_pos, hQ_psd, hspec_x] with x hxR hxQ ⟨hres, hcl⟩
    exact (stabilizingCARE_spec_of_implicit hxR hxQ hres hcl).2.2.symm
  have hP_cont : ContinuousAt (fun x ↦ stabilizingCARE (A x) (B x) (R x) (Q x)) x₀ :=
    hψ_cont.congr hev
  exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (continuousAt_pi.mp (continuousAt_pi.mp hP_cont i) j)

end StabilizingCARESmoothness

end Matrix

/-! ### 2. Mracek–Cloutier SDRE Local Exponential and Asymptotic Stability -/

namespace ODE

section SDREStability

/-- The SDRE closed-loop vector field
`x ↦ Matrix.careClosedLoop (A x) (B x) (R x) (Matrix.stabilizingCARE (A x) (B x) (R x) (Q x)) *ᵥ x`.
-/
@[expose] noncomputable def sdreClosedLoopField {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    (R : (n → ℝ) → Matrix m m ℝ) (Q : (n → ℝ) → Matrix n n ℝ) (x : n → ℝ) : n → ℝ :=
  Matrix.careClosedLoop (A x) (B x) (R x) (Matrix.stabilizingCARE (A x) (B x) (R x) (Q x)) *ᵥ x

/-- Definitional unfolding of `ODE.sdreClosedLoopField`. -/
theorem sdreClosedLoopField_def {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    (R : (n → ℝ) → Matrix m m ℝ) (Q : (n → ℝ) → Matrix n n ℝ) :
    sdreClosedLoopField A B R Q = fun x ↦
      Matrix.careClosedLoop (A x) (B x) (R x)
        (Matrix.stabilizingCARE (A x) (B x) (R x) (Q x)) *ᵥ x := rfl

/-- Evaluation of `ODE.sdreClosedLoopField` at `x : n → ℝ`. -/
@[simp, grind =]
theorem sdreClosedLoopField_apply {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    (R : (n → ℝ) → Matrix m m ℝ) (Q : (n → ℝ) → Matrix n n ℝ) (x : n → ℝ) :
    sdreClosedLoopField A B R Q x =
      Matrix.careClosedLoop (A x) (B x) (R x)
        (Matrix.stabilizingCARE (A x) (B x) (R x) (Q x)) *ᵥ x := rfl

/-- At `x = 0`, `ODE.sdreClosedLoopField` vanishes. -/
theorem sdreClosedLoopField_zero {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    (R : (n → ℝ) → Matrix m m ℝ) (Q : (n → ℝ) → Matrix n n ℝ) :
    sdreClosedLoopField A B R Q 0 = 0 := by
  simp [sdreClosedLoopField_apply]

/-- **Jacobian at the origin for continuous state-dependent linear maps**: if
`M : (n → ℝ) → Matrix n n ℝ` is continuous at `0`, then `x ↦ M x *ᵥ x` has Fréchet derivative
`LinearMap.toContinuousLinearMap (M 0).mulVecLin` at `0`. -/
theorem hasFDerivAt_mulVec_zero_of_continuousAt {n : Type*} [Fintype n]
    {M : (n → ℝ) → Matrix n n ℝ} (hM : ContinuousAt M 0) :
    HasFDerivAt (fun x : n → ℝ ↦ M x *ᵥ x)
      (LinearMap.toContinuousLinearMap (M 0).mulVecLin) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, Matrix.mulVec_zero, sub_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hn : Fintype.card n = 0
  · filter_upwards with x
    have hx0 : x = 0 := funext fun i ↦ (Fintype.card_eq_zero_iff.mp hn).elim i
    simp [hx0]
  · have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let ε : ℝ := c / (Fintype.card n : ℝ)
    have hε : 0 < ε := div_pos hc hn_pos
    have hball : ∀ᶠ x in 𝓝 (0 : n → ℝ), ∀ i j : n, |M x i j - M 0 i j| < ε := by
      refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
      have hij : ContinuousAt (fun x ↦ M x i j) 0 :=
        (continuousAt_pi.mp (continuousAt_pi.mp hM i) j)
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hij.tendsto ε hε
    filter_upwards [hball] with x hx
    have hdiff : M x *ᵥ x - (LinearMap.toContinuousLinearMap (M 0).mulVecLin) x =
        (M x - M 0) *ᵥ x := by
      change M x *ᵥ x - (M 0) *ᵥ x = (M x - M 0) *ᵥ x
      rw [Matrix.sub_mulVec]
    rw [hdiff]
    have hvec : ‖(M x - M 0) *ᵥ x‖ ≤ (Fintype.card n : ℝ) * ε * ‖x‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
      calc |∑ j : n, (M x i j - M 0 i j) * x j|
          ≤ ∑ j : n, |(M x i j - M 0 i j) * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : n, ε * ‖x‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (hx i j).le
              ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm x j)) (abs_nonneg _) hε.le
        _ = (Fintype.card n : ℝ) * ε * ‖x‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hmul : (Fintype.card n : ℝ) * ε = c := mul_div_cancel₀ c hn_pos.ne'
    calc ‖(M x - M 0) *ᵥ x‖ ≤ (Fintype.card n : ℝ) * ε * ‖x‖ := hvec
      _ = c * ‖x‖ := by rw [hmul]

private lemma continuousAt_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {x₀ : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_prod_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {x₀ : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_matrix_inv_elem {a : Type*} [Fintype a] [DecidableEq a]
    {R₀ : Matrix a a ℝ} (hR₀ : R₀.det ≠ 0) :
    ContinuousAt (fun R : Matrix a a ℝ ↦ R⁻¹) R₀ := by
  have hdet_cont : Continuous (fun R : Matrix a a ℝ ↦ R.det) := by
    have heq : (fun R : Matrix a a ℝ ↦ R.det) =
        fun R ↦ ∑ σ : Equiv.Perm a, (Equiv.Perm.sign σ : ℝ) * ∏ i : a, R (σ i) i := by
      ext R
      exact Matrix.det_apply' R
    rw [heq]
    refine continuous_iff_continuousAt.mpr fun R ↦ continuousAt_sum_finset Finset.univ fun σ _ ↦ ?_
    refine (continuousAt_prod_finset Finset.univ
      (f := fun i M ↦ M (σ i) i) (x₀ := R) (fun i _ ↦ ?_)).const_mul _
    exact continuousAt_pi.mp (continuousAt_pi.mp continuousAt_id (σ i)) i
  have hadj : ContinuousAt (fun R : Matrix a a ℝ ↦ R.adjugate) R₀ := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    have heq : (fun R : Matrix a a ℝ ↦ R.adjugate i j) =
        fun R ↦ (R.updateRow j (Pi.single i 1)).det := by
      ext R
      exact Matrix.adjugate_apply R i j
    rw [heq]
    have hupd : Continuous (fun R : Matrix a a ℝ ↦ R.updateRow j (Pi.single i (1 : ℝ))) := by
      refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
      by_cases hr : r = j
      · subst hr
        simp only [Matrix.updateRow_self]
        exact continuous_const
      · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]
        exact (continuous_apply c).comp (continuous_apply r)
    exact (hdet_cont.comp hupd).continuousAt
  have heq : (fun R : Matrix a a ℝ ↦ R⁻¹) = fun R ↦ R.det⁻¹ • R.adjugate := by
    ext R; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (hdet_cont.continuousAt.inv₀ hR₀).smul hadj

private lemma continuousAt_matrix_mul {X a b c : Type*} [TopologicalSpace X] [Fintype b]
    {A : X → Matrix a b ℝ} {B : X → Matrix b c ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀) :
    ContinuousAt (fun x ↦ A x * B x) x₀ := by
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  simpa [Matrix.mul_apply] using continuousAt_sum_finset Finset.univ fun k _ ↦
    (continuousAt_pi.mp (continuousAt_pi.mp hA i) k).mul
      (continuousAt_pi.mp (continuousAt_pi.mp hB k) j)

private lemma continuousAt_matrix_transpose {X a b : Type*} [TopologicalSpace X]
    {A : X → Matrix a b ℝ} {x₀ : X} (hA : ContinuousAt A x₀) :
    ContinuousAt (fun x ↦ (A x)ᵀ) x₀ :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    continuousAt_pi.mp (continuousAt_pi.mp hA j) i

/-- **Fréchet derivative of `ODE.sdreClosedLoopField` at the origin**: under continuity of
`(A, B, R, Q)` at `0` and stabilizability/detectability at `0`, `sdreClosedLoopField A B R Q` is
Fréchet differentiable at `0` with Hurwitz-stable Jacobian matrix
`careClosedLoop (A 0) (B 0) (R 0) (stabilizingCARE (A 0) (B 0) (R 0) (Q 0))`. -/
theorem hasFDerivAt_sdreClosedLoopField {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A Q : (n → ℝ) → Matrix n n ℝ} {B : (n → ℝ) → Matrix n m ℝ}
    {R : (n → ℝ) → Matrix m m ℝ}
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0)
    (hR : ContinuousAt R 0) (hQ : ContinuousAt Q 0)
    (hR_pos : ∀ᶠ x in 𝓝 (0 : n → ℝ), (R x).PosDef)
    (hQ_psd : ∀ᶠ x in 𝓝 (0 : n → ℝ), (Q x).PosSemidef)
    (hstab₀ : Matrix.IsContinuousStabilizable (A 0) (B 0))
    (hdet₀ : Matrix.IsContinuousDetectable (A 0) (CFC.sqrt (Q 0))) :
    let Acl₀ := Matrix.careClosedLoop (A 0) (B 0) (R 0)
      (Matrix.stabilizingCARE (A 0) (B 0) (R 0) (Q 0))
    HasFDerivAt (sdreClosedLoopField A B R Q) (LinearMap.toContinuousLinearMap Acl₀.mulVecLin) 0 ∧
      Acl₀.IsHurwitzStable := by
  intro Acl₀
  have hR₀ := hR_pos.self_of_nhds
  have hQ₀ := hQ_psd.self_of_nhds
  have hP_cont : ContinuousAt (fun x ↦ Matrix.stabilizingCARE (A x) (B x) (R x) (Q x)) 0 :=
    Matrix.continuousAt_stabilizingCARE hA hB hR hQ hR_pos hQ_psd hstab₀ hdet₀
  have hRinv_cont : ContinuousAt (fun x ↦ (R x)⁻¹) 0 :=
    (continuousAt_matrix_inv_elem
      ((Matrix.isUnit_iff_isUnit_det (R 0)).mp hR₀.isUnit).ne_zero).comp hR
  have h1 : ContinuousAt (fun x ↦ B x * (R x)⁻¹) 0 := continuousAt_matrix_mul hB hRinv_cont
  have h2 : ContinuousAt (fun x ↦ (B x * (R x)⁻¹) * (B x)ᵀ) 0 :=
    continuousAt_matrix_mul h1 (continuousAt_matrix_transpose hB)
  have h3 : ContinuousAt
      (fun x ↦ ((B x * (R x)⁻¹) * (B x)ᵀ) * Matrix.stabilizingCARE (A x) (B x) (R x) (Q x)) 0 :=
    continuousAt_matrix_mul h2 hP_cont
  have hAcl_cont : ContinuousAt (fun x ↦
      Matrix.careClosedLoop (A x) (B x) (R x) (Matrix.stabilizingCARE (A x) (B x) (R x) (Q x)))
      0 := by
    have heq : (fun x ↦ Matrix.careClosedLoop (A x) (B x) (R x)
        (Matrix.stabilizingCARE (A x) (B x) (R x) (Q x))) =
        fun x ↦ A x - ((B x * (R x)⁻¹) * (B x)ᵀ) *
          Matrix.stabilizingCARE (A x) (B x) (R x) (Q x) := by
      ext x i j
      simp [Matrix.careGain_def, Matrix.mul_assoc]
    rw [heq]
    exact hA.sub h3
  have hstab_spec :=
    (Matrix.posSemidef_and_isStabilizingCARE_stabilizingCARE hR₀ hQ₀ hstab₀ hdet₀).2
  exact ⟨hasFDerivAt_mulVec_zero_of_continuousAt hAcl_cont, hstab_spec.2⟩

/-- **Mracek–Cloutier SDRE local exponential ball confinement and decay**: for every prescribed
radius `r > 0`, forward solutions of the SDRE closed-loop system starting sufficiently close to `0`
stay inside `Metric.ball 0 r` and decay exponentially to `0`. -/
theorem exists_ball_localExpDecay_sdre {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A Q : (n → ℝ) → Matrix n n ℝ} {B : (n → ℝ) → Matrix n m ℝ}
    {R : (n → ℝ) → Matrix m m ℝ} {r : ℝ} (hr : 0 < r)
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0)
    (hR : ContinuousAt R 0) (hQ : ContinuousAt Q 0)
    (hR_pos : ∀ᶠ x in 𝓝 (0 : n → ℝ), (R x).PosDef)
    (hQ_psd : ∀ᶠ x in 𝓝 (0 : n → ℝ), (Q x).PosSemidef)
    (hstab₀ : Matrix.IsContinuousStabilizable (A 0) (B 0))
    (hdet₀ : Matrix.IsContinuousDetectable (A 0) (CFC.sqrt (Q 0))) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → n → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (sdreClosedLoopField A B R Q (x t)) (Set.Ici 0) t) →
        ‖x 0 - 0‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - 0‖ < r ∧
          ‖x t - 0‖ ≤ K * Real.exp (-α * t) * ‖x 0 - 0‖ := by
  obtain ⟨hfderiv, hhurw⟩ :=
    hasFDerivAt_sdreClosedLoopField hA hB hR hQ hR_pos hQ_psd hstab₀ hdet₀
  exact exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (sdreClosedLoopField_zero A B R Q) hfderiv hhurw

/-- **Mracek–Cloutier SDRE local exponential stability on `D`**. -/
theorem isExpStableOn_sdre {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A Q : (n → ℝ) → Matrix n n ℝ} {B : (n → ℝ) → Matrix n m ℝ}
    {R : (n → ℝ) → Matrix m m ℝ} (D : Set (n → ℝ))
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0)
    (hR : ContinuousAt R 0) (hQ : ContinuousAt Q 0)
    (hR_pos : ∀ᶠ x in 𝓝 (0 : n → ℝ), (R x).PosDef)
    (hQ_psd : ∀ᶠ x in 𝓝 (0 : n → ℝ), (Q x).PosSemidef)
    (hstab₀ : Matrix.IsContinuousStabilizable (A 0) (B 0))
    (hdet₀ : Matrix.IsContinuousDetectable (A 0) (CFC.sqrt (Q 0))) :
    IsExpStableOn (sdreClosedLoopField A B R Q) D 0 := by
  obtain ⟨δ, hδ, K, _, α, hα, hdecay⟩ :=
    exists_ball_localExpDecay_sdre one_pos hA hB hR hQ hR_pos hQ_psd hstab₀ hdet₀
  refine ⟨δ, hδ.1, K, by positivity, α, hα, fun x₀ _ hx₀ x hx t ht ↦ ?_⟩
  rw [dist_zero_right] at hx₀ ⊢
  have hx0' : ‖x 0 - 0‖ < δ := by simpa [hx.apply_zero] using hx₀
  have hle := (hdecay x hx.continuousOn hx.2.2 hx0' t ht).2
  simpa [hx.apply_zero, mul_right_comm] using hle

/-- **Mracek–Cloutier SDRE local asymptotic stability on `D`**. -/
theorem isAsympStableOn_sdre {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A Q : (n → ℝ) → Matrix n n ℝ} {B : (n → ℝ) → Matrix n m ℝ}
    {R : (n → ℝ) → Matrix m m ℝ} (D : Set (n → ℝ))
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0)
    (hR : ContinuousAt R 0) (hQ : ContinuousAt Q 0)
    (hR_pos : ∀ᶠ x in 𝓝 (0 : n → ℝ), (R x).PosDef)
    (hQ_psd : ∀ᶠ x in 𝓝 (0 : n → ℝ), (Q x).PosSemidef)
    (hstab₀ : Matrix.IsContinuousStabilizable (A 0) (B 0))
    (hdet₀ : Matrix.IsContinuousDetectable (A 0) (CFC.sqrt (Q 0))) :
    IsAsympStableOn (sdreClosedLoopField A B R Q) D 0 :=
  (isExpStableOn_sdre D hA hB hR hQ hR_pos hQ_psd hstab₀ hdet₀).isAsympStableOn

private lemma continuousAt_of_contDiffOn_entries {n a b : Type*} [Fintype n]
    {D : Set (n → ℝ)} (hnhds : D ∈ 𝓝 (0 : n → ℝ))
    {M : (n → ℝ) → Matrix a b ℝ} (hM : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ M x i j) D) :
    ContinuousAt M 0 :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (hM i j).continuousOn.continuousAt hnhds

/-- **`C^1` interior-domain Mracek–Cloutier SDRE local asymptotic stability theorem**: if `D`
contains `0` in its interior, `A, B, R, Q` are `C^1` on `D` entrywise with `R.PosDef`,
`Q = Cᵀ * C`, `(A x, B x)` pointwise stabilizable on `D`, and `(A x, C x)` pointwise detectable on
`D`, then the origin is locally asymptotically stable on `D` for `sdreClosedLoopField A B R Q`. -/
theorem isAsympStableOn_sdre_of_contDiffOn {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {A Q : (n → ℝ) → Matrix n n ℝ} {B : (n → ℝ) → Matrix n m ℝ}
    {R : (n → ℝ) → Matrix m m ℝ} {C : (n → ℝ) → Matrix p n ℝ}
    {D : Set (n → ℝ)} (h0 : (0 : n → ℝ) ∈ interior D)
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) D)
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ B x i j) D)
    (hR : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ R x i j) D)
    (hQ : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ Q x i j) D)
    (hR_pos : ∀ x ∈ D, (R x).PosDef) (hQ_fac : ∀ x ∈ D, Q x = (C x)ᵀ * C x)
    (hstab : ∀ x ∈ D, Matrix.IsContinuousStabilizable (A x) (B x))
    (hdet : ∀ x ∈ D, Matrix.IsContinuousDetectable (A x) (C x)) :
    IsAsympStableOn (sdreClosedLoopField A B R Q) D 0 := by
  have hnhds : D ∈ 𝓝 (0 : n → ℝ) := mem_interior_iff_mem_nhds.mp h0
  have h0D : (0 : n → ℝ) ∈ D := interior_subset h0
  have hQ_psd : ∀ᶠ x in 𝓝 (0 : n → ℝ), (Q x).PosSemidef := by
    filter_upwards [hnhds] with x hx
    rw [hQ_fac x hx, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self (C x)
  have hdet₀ : Matrix.IsContinuousDetectable (A 0) (CFC.sqrt (Q 0)) := by
    have hsq : (CFC.sqrt (Q 0))ᵀ * CFC.sqrt (Q 0) = (C 0)ᵀ * C 0 := by
      have hsymm : (CFC.sqrt (Q 0)).IsSymm :=
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Q 0))).isHermitian.isSymm
      calc (CFC.sqrt (Q 0))ᵀ * CFC.sqrt (Q 0)
          = CFC.sqrt (Q 0) * (CFC.sqrt (Q 0))ᵀ := by rw [hsymm.eq]
        _ = Q 0 := (hQ_psd.self_of_nhds).sqrt_mul_transpose_sqrt
        _ = (C 0)ᵀ * C 0 := hQ_fac 0 h0D
    exact (Matrix.isContinuousDetectable_of_transpose_mul_eq hsq).mpr (hdet 0 h0D)
  exact isAsympStableOn_sdre D
    (continuousAt_of_contDiffOn_entries hnhds hA)
    (continuousAt_of_contDiffOn_entries hnhds hB)
    (continuousAt_of_contDiffOn_entries hnhds hR)
    (continuousAt_of_contDiffOn_entries hnhds hQ)
    (Filter.Eventually.mono hnhds fun x hx ↦ hR_pos x hx)
    hQ_psd
    (hstab 0 h0D)
    hdet₀

end SDREStability

end ODE

/-! ### 3. Concrete `Fin 2` Positive and Sharpness Witnesses -/

namespace Matrix

/-- **Positive `Fin 2` state-dependent CARE and SDRE stability witness**: for `A(x) = I₂`,
`B(x) = I₂`, `R(x) = I₂`, and `Q(x) = (1 + x₀²) • I₂`, the unique stabilizing CARE solution is
`P(x) = (1 + √(2 + x₀²)) • I₂`, which is `C^∞` everywhere, and `0` is locally asymptotically
stable for the resulting SDRE closed-loop dynamics. -/
theorem stateDependentCARE_fin_two_witness :
    let A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let R : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Q : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ (1 + x 0 ^ 2) • 1
    let P : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ (1 + Real.sqrt (2 + x 0 ^ 2)) • 1
    (∀ x, stabilizingCARE (A x) (B x) (R x) (Q x) = P x) ∧
      (∀ i j, ContDiff ℝ ⊤ (fun x ↦ stabilizingCARE (A x) (B x) (R x) (Q x) i j)) ∧
      ODE.IsAsympStableOn (ODE.sdreClosedLoopField A B R Q) Set.univ 0 := by
  intro A B R Q P
  have hrad_pos : ∀ x : Fin 2 → ℝ, 0 < 2 + x 0 ^ 2 := fun x ↦ by positivity
  have hP_eq : ∀ x, stabilizingCARE (A x) (B x) (R x) (Q x) = P x := fun x ↦ by
    have hP_psd : (P x).PosSemidef :=
      (PosDef.one.smul (by positivity : 0 < 1 + Real.sqrt (2 + x 0 ^ 2))).posSemidef
    have hP_symm : (P x).IsSymm := isSymm_one.smul _
    have hsq : (1 + Real.sqrt (2 + x 0 ^ 2)) ^ 2 = 2 * (1 + Real.sqrt (2 + x 0 ^ 2)) +
        (1 + x 0 ^ 2) := by
      have hs : Real.sqrt (2 + x 0 ^ 2) ^ 2 = 2 + x 0 ^ 2 :=
        Real.sq_sqrt (hrad_pos x).le
      nlinarith
    have hres : careResidual (A x) (B x) (R x)⁻¹ (Q x) (P x) = 0 := by
      rw [careResidual_def]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, R, Q, P] <;> linear_combination -hsq
    have hcl_eq : careClosedLoop (A x) (B x) (R x) (P x) =
        (-Real.sqrt (2 + x 0 ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [careClosedLoop_def, careGain_def]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, R, P]
    have hcl_hurw : (careClosedLoop (A x) (B x) (R x) (P x)).IsHurwitzStable := by
      rw [hcl_eq, isHurwitzStable_smul_one_iff]
      exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (hrad_pos x))
    exact stabilizingCARE_eq_of_isStabilizingCARE isSymm_one hP_psd ⟨⟨hP_symm, hres⟩, hcl_hurw⟩
  have hcd : ∀ i j, ContDiff ℝ ⊤ (fun x ↦ stabilizingCARE (A x) (B x) (R x) (Q x) i j) := by
    intro i j
    have heq : (fun x ↦ stabilizingCARE (A x) (B x) (R x) (Q x) i j) = fun x ↦ P x i j :=
      funext fun x ↦ congr_fun₂ (hP_eq x) i j
    rw [heq]
    have hx0 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
    have hsqrt : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ Real.sqrt (2 + x 0 ^ 2)) :=
      (contDiff_const.add (hx0.pow 2)).sqrt fun x ↦ (hrad_pos x).ne'
    by_cases hij : i = j
    · subst hij
      simpa [P] using contDiff_const.add hsqrt
    · simpa [P, hij] using (contDiff_const : ContDiff ℝ ⊤ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)))
  have hobs : IsObservable (A 0) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [isObservable_iff_forall_eq_zero]
    intro v hv
    simpa using hv 0
  have hctrl : IsControllable (A 0) (B 0) := by
    rw [isControllable_iff_isObservable_transpose_field]
    simpa [A, B] using hobs
  have hQ_psd : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (Q x).PosSemidef := by
    filter_upwards with x
    exact (PosDef.one.smul (by positivity : 0 < 1 + x 0 ^ 2)).posSemidef
  have hdet₀ : IsContinuousDetectable (A 0) (CFC.sqrt (Q 0)) := by
    have hsq : (CFC.sqrt (Q 0))ᵀ * CFC.sqrt (Q 0) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 := by
      have hsymm : (CFC.sqrt (Q 0)).IsSymm :=
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Q 0))).isHermitian.isSymm
      have hQ0 : Q 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [Q]
      calc (CFC.sqrt (Q 0))ᵀ * CFC.sqrt (Q 0)
          = CFC.sqrt (Q 0) * (CFC.sqrt (Q 0))ᵀ := by rw [hsymm.eq]
        _ = Q 0 := (hQ_psd.self_of_nhds).sqrt_mul_transpose_sqrt
        _ = (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 := by rw [hQ0, transpose_one, Matrix.mul_one]
    exact (isContinuousDetectable_of_transpose_mul_eq hsq).mpr hobs.isContinuousDetectable
  have hQ_cont : ContinuousAt Q 0 := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    ((continuous_const.add ((continuous_apply 0).pow 2)).smul continuous_const).continuousAt
  have hasymp : ODE.IsAsympStableOn (ODE.sdreClosedLoopField A B R Q) Set.univ 0 :=
    ODE.isAsympStableOn_sdre Set.univ continuous_const.continuousAt
      continuous_const.continuousAt continuous_const.continuousAt hQ_cont
      (Eventually.of_forall fun _ ↦ PosDef.one) hQ_psd hctrl.isContinuousStabilizable hdet₀
  exact ⟨hP_eq, hcd, hasymp⟩

/-- **Sharpness witness on `Fin 2` for real PBH detectability**: `A = diag(1, -1)` with
`C = [[0, 1]]` fails `IsContinuousDetectable` because the unstable eigenvector `e₀` with
eigenvalue `1 ≥ 0` lies in `ker C`, whereas `A' = diag(-2, -1)` with the same `C` is
continuously detectable. -/
theorem not_isContinuousDetectable_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let A' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, -1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
    ¬ IsContinuousDetectable A C ∧ IsContinuousDetectable A' C := by
  intro A A' C
  refine ⟨fun hdet ↦ ?_, ⟨0, ?_⟩⟩
  · have hpbh := isContinuousDetectable_real_iff_pbh.mp hdet 1 (Pi.single 0 1)
      (fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa using congrFun h0 0))
      (by ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by norm_num)
    apply hpbh
    ext i
    fin_cases i
    simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Matrix.zero_mul, add_zero, isHurwitzStable_iff_forall_eigenvector]
    intro z v hv hAv
    have h0 := congrFun hAv 0
    have h1 := congrFun hAv 1
    simp only [A', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, Pi.smul_apply, smul_eq_mul] at h0 h1
    norm_num at h0 h1
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h0' ↦ hv (funext fun i ↦ by fin_cases i <;> simp [hv0, h0'])
      have hz : z = -1 := mul_right_cancel₀ hv1 (by linear_combination -h1)
      rw [hz]; norm_num
    · have hz : z = -2 := mul_right_cancel₀ hv0 (by linear_combination -h0)
      rw [hz]; norm_num

end Matrix
