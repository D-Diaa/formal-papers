/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothCuspidalExtension
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enveloping Adjoint Invariants and Smooth Matrix-Valued Orbit Jets

Universal enveloping adjoint action `ueaAdjoint` and Gelfand power-sum Casimir invariants
$\mathrm{tr}(E^k) \in U(\mathfrak{gl}_n(\mathbb{C}))$, together with smooth matrix-valued orbit jet
submodules and complexified real and holomorphic Wirtinger enveloping algebra lifts.

## Main declarations

- `ueaAdjoint`, `ueaAdjoint_ι`, `ueaAdjoint_one`, `ueaAdjoint_mul`, `ueaAdjointReal`,
  `ueaAdjointReal_apply`, `ueaGenMatrix`, `ueaAdjoint_trace_ueaGenMatrix_pow`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm
open PaperLib.AutomorphicForm hiding
  glOfAdicCompletion_val_apply glOfAdicCompletion_val_snd_of_ne
  glOfCompletion_val_apply glOfCompletion_val_fst_of_ne

open BoundedContinuousFunction Filter Function IsDedekindDomain Matrix
open MeasureTheory hiding RightCosetQuotient
open NumberField Set TopologicalSpace Topology TauCeti
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace
open scoped MatrixGroups NNReal NumberField Pointwise Topology

namespace PaperLib

open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CongruenceCompact
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothConv
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothCuspidal

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ArchSmoothJet

/-! ### 1. Universal Enveloping Adjoint Action -/

section EnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

lemma uea_induction {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {P : UniversalEnvelopingAlgebra R L → Prop}
    (halg : ∀ r : R, P (algebraMap R _ r)) (hgen : ∀ X : L, P (UniversalEnvelopingAlgebra.ι R X))
    (hmul : ∀ a b, P a → P b → P (a * b)) (hadd : ∀ a b, P a → P b → P (a + b))
    (Z : UniversalEnvelopingAlgebra R L) : P Z := by
  obtain ⟨t, rfl⟩ := Quotient.exists_rep Z
  change P (UniversalEnvelopingAlgebra.mkAlgHom R L t)
  induction t using TensorAlgebra.induction with
  | algebraMap r => simpa only [AlgHom.commutes] using halg r
  | ι X => exact hgen X
  | mul a b ha hb =>
    rw [map_mul]
    exact hmul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact hadd _ _ ha hb

/-- Adjoint $\mathbb{C}$-algebra action of $\mathrm{GL}_n(\mathbb{C})$ on
$U(\mathfrak{gl}_n(\mathbb{C}))$ extending $X \mapsto g X g^{-1}$. -/
def ueaAdjoint {n : ℕ} (g : GL (Fin n) ℂ) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  UniversalEnvelopingAlgebra.lift ℂ
    ({ toFun X := UniversalEnvelopingAlgebra.ι ℂ (g.val * X * (g⁻¹ : GL (Fin n) ℂ).val)
       map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul, map_add]
       map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]
       map_lie' {X Y} := by
         have hxy (A B : Matrix (Fin n) (Fin n) ℂ) :
             (g.val * A * (g⁻¹ : GL (Fin n) ℂ).val) * (g.val * B * (g⁻¹ : GL (Fin n) ℂ).val) =
               g.val * (A * B) * (g⁻¹ : GL (Fin n) ℂ).val := by
           calc (g.val * A * (g⁻¹ : GL (Fin n) ℂ).val) * (g.val * B * (g⁻¹ : GL (Fin n) ℂ).val)
               = g.val * A * ((g⁻¹ : GL (Fin n) ℂ).val * g.val) * B *
                   (g⁻¹ : GL (Fin n) ℂ).val := by simp only [Matrix.mul_assoc]
             _ = g.val * (A * B) * (g⁻¹ : GL (Fin n) ℂ).val := by
                   rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc g.val A B]
         change UniversalEnvelopingAlgebra.ι ℂ
             (g.val * (X * Y - Y * X) * (g⁻¹ : GL (Fin n) ℂ).val) =
           _
         rw [Matrix.mul_sub, Matrix.sub_mul, ← hxy X Y, ← hxy Y X, ← Ring.lie_def]
         exact (UniversalEnvelopingAlgebra.ι ℂ).map_lie _ _ } :
      Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))

/-- Evaluation of `ueaAdjoint` on Lie algebra generators. -/
theorem ueaAdjoint_ι {n : ℕ} (g : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ueaAdjoint g (UniversalEnvelopingAlgebra.ι ℂ X) =
      UniversalEnvelopingAlgebra.ι ℂ (g.val * X * (g⁻¹ : GL (Fin n) ℂ).val) :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ X

/-- Identity law $\mathrm{Ad}(1)(Z) = Z$ on $U(\mathfrak{gl}_n(\mathbb{C}))$. -/
@[simp, grind =]
theorem ueaAdjoint_one {n : ℕ}
    (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    ueaAdjoint 1 Z = Z := by
  refine uea_induction (P := fun Z ↦ ueaAdjoint 1 Z = Z)
    (fun r ↦ AlgHom.commutes _ r) (fun X ↦ ?_)
    (fun a b ha hb ↦ by rw [map_mul, ha, hb]) (fun a b ha hb ↦ by rw [map_add, ha, hb]) Z
  rw [ueaAdjoint_ι, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]

/-- Multiplicativity $\mathrm{Ad}(g_1 g_2)(Z) = \mathrm{Ad}(g_1)(\mathrm{Ad}(g_2)(Z))$ on
$U(\mathfrak{gl}_n(\mathbb{C}))$. -/
theorem ueaAdjoint_mul {n : ℕ} (g₁ g₂ : GL (Fin n) ℂ)
    (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    ueaAdjoint (g₁ * g₂) Z = ueaAdjoint g₁ (ueaAdjoint g₂ Z) := by
  refine uea_induction (P := fun Z ↦ ueaAdjoint (g₁ * g₂) Z = ueaAdjoint g₁ (ueaAdjoint g₂ Z))
    (fun r ↦ by rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes])
    (fun X ↦ ?_) (fun a b ha hb ↦ by rw [map_mul, map_mul, map_mul, ha, hb])
    (fun a b ha hb ↦ by rw [map_add, map_add, map_add, ha, hb]) Z
  rw [ueaAdjoint_ι, ueaAdjoint_ι, ueaAdjoint_ι, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]

/-- Adjoint $\mathbb{C}$-algebra action of $\mathrm{GL}_n(\mathbb{R})$ on
$U(\mathfrak{gl}_n(\mathbb{C}))$ via $\mathrm{GL}_n(\mathbb{R}) \hookrightarrow
\mathrm{GL}_n(\mathbb{C})$. -/
def ueaAdjointReal {n : ℕ} (g : GL (Fin n) ℝ) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  ueaAdjoint (Matrix.GeneralLinearGroup.map Complex.ofRealHom g)

/-- Defining formula for `ueaAdjointReal`. -/
@[simp, grind =]
theorem ueaAdjointReal_apply {n : ℕ} (g : GL (Fin n) ℝ)
    (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    ueaAdjointReal g Z = ueaAdjoint (Matrix.GeneralLinearGroup.map Complex.ofRealHom g) Z := by
  rfl


/-- Matrix of elementary generators $E_{i j} = \iota(e_{i j})$ in
$M_n(U(\mathfrak{gl}_n(\mathbb{C})))$. -/
@[expose] def ueaGenMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
  fun i j ↦ UniversalEnvelopingAlgebra.ι ℂ (Matrix.single i j 1)

/-- **Gelfand Power-Sum Casimir Invariance**: for every $g \in \mathrm{GL}_n(\mathbb{C})$ and
$k \in \mathbb{N}$, $\mathrm{tr}(E^k) \in U(\mathfrak{gl}_n(\mathbb{C}))$ is fixed by
`ueaAdjoint g` (and hence by `ueaAdjointReal` for all $g \in \mathrm{GL}_n(\mathbb{R})$). -/
theorem ueaAdjoint_trace_ueaGenMatrix_pow {n : ℕ} (g : GL (Fin n) ℂ) (k : ℕ) :
    ueaAdjoint g ((ueaGenMatrix n ^ k).trace) = (ueaGenMatrix n ^ k).trace := by
  let U := UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)
  let E := ueaGenMatrix n
  let A : Matrix (Fin n) (Fin n) ℂ := g.val
  let B : Matrix (Fin n) (Fin n) ℂ := (g⁻¹ : GL (Fin n) ℂ).val
  have hAB : A * B = 1 := Units.mul_inv g
  have hBA : B * A = 1 := Units.inv_mul g
  let P : Matrix (Fin n) (Fin n) U := A.transpose.map (algebraMap ℂ U)
  let Q : Matrix (Fin n) (Fin n) U := B.transpose.map (algebraMap ℂ U)
  have hQP : Q * P = 1 := by
    have hmul : B.transpose * A.transpose = 1 := by
      rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
    ext i j
    simp only [Q, P, Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum]
    change algebraMap ℂ U ((B.transpose * A.transpose) i j) = _
    rw [hmul]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  have hPQ : P * Q = 1 := by
    have hmul : A.transpose * B.transpose = 1 := by
      rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one]
    ext i j
    simp only [P, Q, Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum]
    change algebraMap ℂ U ((A.transpose * B.transpose) i j) = _
    rw [hmul]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  have hE_map : E.map (ueaAdjoint g) = P * E * Q := by
    ext i j
    have hmat : A * Matrix.single i j (1 : ℂ) * B =
        ∑ b : Fin n, ∑ a : Fin n, (A a i * B j b) • Matrix.single a b (1 : ℂ) := by
      ext a' b'
      have h1 (k : Fin n) :
          (A * Matrix.single i j (1 : ℂ)) a' k = if j = k then A a' i else 0 := by
        rw [Matrix.mul_apply]
        have hterm (l : Fin n) : A a' l * Matrix.single i j (1 : ℂ) l k =
            if l = i then (if j = k then A a' i else 0) else 0 := by
          by_cases hl : l = i
          · subst hl
            by_cases hk : j = k
            · subst hk
              simp
            · simp [hk]
          · have hne : i ≠ l := Ne.symm hl
            simp [hl, hne]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hlhs : (A * Matrix.single i j (1 : ℂ) * B) a' b' = A a' i * B j b' := by
        rw [Matrix.mul_apply]
        simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hrhs :
          (∑ b : Fin n, ∑ a : Fin n, (A a i * B j b) • Matrix.single a b (1 : ℂ)) a' b' =
            A a' i * B j b' := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hinner (b : Fin n) :
            ∑ a : Fin n, A a i * B j b * Matrix.single a b (1 : ℂ) a' b' =
              if b = b' then A a' i * B j b' else 0 := by
          by_cases hb : b = b'
          · subst hb
            have ha (a : Fin n) :
                A a i * B j b * Matrix.single a b (1 : ℂ) a' b =
                  if a = a' then A a' i * B j b else 0 := by
              by_cases haa : a = a'
              · subst haa
                simp
              · simp [haa]
            simp only [ha, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · have hzero (a : Fin n) : Matrix.single a b (1 : ℂ) a' b' = 0 := by
              simp [hb]
            simp only [hzero, mul_zero, Finset.sum_const_zero, hb, ↓reduceIte]
        simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hlhs.trans hrhs.symm
    rw [Matrix.map_apply,
      show E i j = UniversalEnvelopingAlgebra.ι ℂ (Matrix.single i j 1) from rfl,
      ueaAdjoint_ι]
    change UniversalEnvelopingAlgebra.ι ℂ (A * Matrix.single i j (1 : ℂ) * B) = (P * E * Q) i j
    rw [hmat, map_sum]
    simp only [map_sum, map_smul, P, Q, Matrix.mul_apply, Matrix.map_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    change ((A a i * B j b) • E a b : U) = algebraMap ℂ U (A a i) * E a b * algebraMap ℂ U (B j b)
    rw [Algebra.smul_def, map_mul, mul_assoc, Algebra.commutes (B j b) (E a b), ← mul_assoc]
  have hpow : ∀ m : ℕ, (E ^ m).map (ueaAdjoint g) = P * E ^ m * Q := fun m ↦ by
    induction m with
    | zero =>
      have h1 : (1 : Matrix (Fin n) (Fin n) U).map (ueaAdjoint g) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp
        · simp [Matrix.one_apply_ne hij]
      rw [pow_zero, h1, Matrix.mul_one, hPQ]
    | succ m ih =>
      have hmap_mul (M₁ M₂ : Matrix (Fin n) (Fin n) U) :
          (M₁ * M₂).map (ueaAdjoint g) = M₁.map (ueaAdjoint g) * M₂.map (ueaAdjoint g) := by
        ext i j
        simp [Matrix.mul_apply, map_sum, map_mul]
      rw [pow_succ, hmap_mul, ih, hE_map]
      calc (P * E ^ m * Q) * (P * E * Q)
          = P * E ^ m * (Q * P) * E * Q := by simp only [Matrix.mul_assoc]
        _ = P * (E ^ m * E) * Q := by rw [hQP, Matrix.mul_one, Matrix.mul_assoc P (E ^ m) E]
        _ = P * E ^ (m + 1) * Q := by rw [← pow_succ]
  change ueaAdjoint g (∑ i : Fin n, (E ^ k) i i) = ∑ a : Fin n, (E ^ k) a a
  rw [map_sum]
  have hdiag : ∑ i : Fin n, ueaAdjoint g ((E ^ k) i i) = ∑ i : Fin n, (P * E ^ k * Q) i i :=
    Finset.sum_congr rfl fun i _ ↦ congrFun (congrFun (hpow k) i) i
  rw [hdiag]
  have hexp (i : Fin n) : (P * E ^ k * Q) i i =
      ∑ a : Fin n, ∑ b : Fin n, (E ^ k) a b * algebraMap ℂ U (A a i * B i b) := by
    simp only [P, Q, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Algebra.commutes (A a i) ((E ^ k) a b), mul_assoc, ← map_mul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  have hsum_b : ∑ b : Fin n, ∑ i : Fin n, (E ^ k) a b * algebraMap ℂ U (A a i * B i b) =
      ∑ b : Fin n, (E ^ k) a b * algebraMap ℂ U (if a = b then 1 else 0) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum, ← map_sum]
    have hab : (∑ i : Fin n, A a i * B i b) = if a = b then 1 else 0 := by
      change (A * B) a b = _
      rw [hAB, Matrix.one_apply]
    rw [hab]
  rw [hsum_b]
  simp

end EnvelopingAlgebra

/-! ### 2. Smooth Matrix-Valued Orbit Jets and Enveloping Algebra Lifts -/

section SmoothVectorJets

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal

/-- Continuous real-linear left matrix multiplication `M ↦ X * M`. -/
@[expose] def matLCLM {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} (X : Matrix (Fin n) (Fin n) 𝕂) :
    Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂 :=
  LinearMap.mkContinuous
    { toFun M := X * M
      map_add' := Matrix.mul_add X
      map_smul' r M := by rw [RingHom.id_apply, Matrix.mul_smul] }
    ‖X‖ fun M ↦ norm_mul_le X M

lemma matLCLM_apply {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (X M : Matrix (Fin n) (Fin n) 𝕂) : matLCLM X M = X * M :=
  rfl

/-- Continuous real-linear right matrix multiplication `M ↦ M * Y`. -/
@[expose] def matRCLM {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} (Y : Matrix (Fin n) (Fin n) 𝕂) :
    Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂 :=
  LinearMap.mkContinuous
    { toFun M := M * Y
      map_add' M₁ M₂ := Matrix.add_mul M₁ M₂ Y
      map_smul' r M := by rw [RingHom.id_apply, Matrix.smul_mul] }
    ‖Y‖ fun M ↦ (norm_mul_le M Y).trans_eq (mul_comm ‖M‖ ‖Y‖)

private lemma matRCLM_apply {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}
    (Y M : Matrix (Fin n) (Fin n) 𝕂) : matRCLM Y M = M * Y :=
  rfl

/-- Submodule of `H`-valued functions smooth on `matUGL 𝕂 n` and zero outside it. -/
@[expose] def SmoothUGLVec (𝕂 : Type*) [RCLike 𝕂] (n : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (Matrix (Fin n) (Fin n) 𝕂 → H) where
  carrier := { f | ContDiffOn ℝ (⊤ : ℕ∞) f (matUGL 𝕂 n) ∧ ∀ M, ¬ IsUnit M → f M = 0 }
  zero_mem' := ⟨contDiffOn_const, fun _ _ ↦ rfl⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, fun M hM ↦ by simp [h₁.2 M hM, h₂.2 M hM]⟩
  smul_mem' c {f} h :=
    ⟨((c • ContinuousLinearMap.id ℂ H).restrictScalars ℝ).contDiff.comp_contDiffOn h.1,
      fun M hM ↦ by simp [h.2 M hM]⟩

/-- Right-invariant directional derivative `M ↦ D_M f(M * X)` on invertible matrices. -/
@[expose] def rightJetDeriv {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (X : Matrix (Fin n) (Fin n) 𝕂) (f : Matrix (Fin n) (Fin n) 𝕂 → H)
    (M : Matrix (Fin n) (Fin n) 𝕂) : H :=
  have := Classical.propDecidable (IsUnit M)
  if IsUnit M then fderiv ℝ f M (M * X) else 0

/-- Evaluation of `rightJetDeriv` on an invertible matrix. -/
theorem rightJetDeriv_of_isUnit {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (X : Matrix (Fin n) (Fin n) 𝕂) (f : Matrix (Fin n) (Fin n) 𝕂 → H)
    {M : Matrix (Fin n) (Fin n) 𝕂} (hM : IsUnit M) :
    rightJetDeriv X f M = fderiv ℝ f M (M * X) := by
  simp only [rightJetDeriv, hM, ↓reduceIte]

/-- Evaluation of `rightJetDeriv` off the invertible locus. -/
theorem rightJetDeriv_of_not_isUnit {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (X : Matrix (Fin n) (Fin n) 𝕂) (f : Matrix (Fin n) (Fin n) 𝕂 → H)
    {M : Matrix (Fin n) (Fin n) 𝕂} (hM : ¬ IsUnit M) :
    rightJetDeriv X f M = 0 := by
  simp only [rightJetDeriv, hM, ↓reduceIte]

private lemma contDiffOn_apply_clm_dir {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set V} (hU : IsOpen U)
    {f : V → E} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (L : V →L[ℝ] V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun M : V ↦ fderiv ℝ f M (L M)) U :=
  isBoundedBilinearMap_apply.contDiff.comp_contDiffOn
    ((hf.fderiv_of_isOpen hU (by simp)).prodMk L.contDiff.contDiffOn)

/-- Right-invariant Lie-algebra endomorphism induced by `rightJetDeriv X` on `SmoothUGLVec`. -/
@[expose] def rightJetEnd {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : Matrix (Fin n) (Fin n) 𝕂) : Module.End ℂ (SmoothUGLVec 𝕂 n H) where
  toFun f :=
    ⟨rightJetDeriv X f.1, by
      exact (contDiffOn_apply_clm_dir (isOpen_matUGL 𝕂 n) f.2.1 (matRCLM X)).congr
        (fun M (hM : IsUnit M) ↦ by simp only [rightJetDeriv, hM, ↓reduceIte, matRCLM_apply]),
      by exact fun M hM ↦ by simp [rightJetDeriv, hM]⟩
  map_add' f₁ f₂ := Subtype.ext <| funext fun M ↦ by
    by_cases hM : IsUnit M
    · have hd₁ : DifferentiableAt ℝ f₁.1 M :=
        (f₁.2.1.contDiffAt ((isOpen_matUGL 𝕂 n).mem_nhds hM)).differentiableAt (by simp)
      have hd₂ : DifferentiableAt ℝ f₂.1 M :=
        (f₂.2.1.contDiffAt ((isOpen_matUGL 𝕂 n).mem_nhds hM)).differentiableAt (by simp)
      have heq : fderiv ℝ (f₁.1 + f₂.1) M = fderiv ℝ f₁.1 M + fderiv ℝ f₂.1 M :=
        (hd₁.hasFDerivAt.add hd₂.hasFDerivAt).fderiv
      change rightJetDeriv X (f₁.1 + f₂.1) M = rightJetDeriv X f₁.1 M + rightJetDeriv X f₂.1 M
      simp only [rightJetDeriv, hM, ↓reduceIte, heq, add_apply]
    · change rightJetDeriv X (f₁.1 + f₂.1) M = rightJetDeriv X f₁.1 M + rightJetDeriv X f₂.1 M
      simp [rightJetDeriv, hM]
  map_smul' c f := Subtype.ext <| funext fun M ↦ by
    by_cases hM : IsUnit M
    · let Lc : H →L[ℝ] H := (c • ContinuousLinearMap.id ℂ H).restrictScalars ℝ
      have hd : DifferentiableAt ℝ f.1 M :=
        (f.2.1.contDiffAt ((isOpen_matUGL 𝕂 n).mem_nhds hM)).differentiableAt (by simp)
      have heq : fderiv ℝ (c • f.1) M = Lc.comp (fderiv ℝ f.1 M) :=
        (Lc.hasFDerivAt.comp M hd.hasFDerivAt).fderiv
      change rightJetDeriv X (c • f.1) M = c • rightJetDeriv X f.1 M
      simp only [rightJetDeriv, hM, ↓reduceIte, heq, ContinuousLinearMap.comp_apply]
      rfl
    · change rightJetDeriv X (c • f.1) M = c • rightJetDeriv X f.1 M
      simp [rightJetDeriv, hM]

private lemma fderiv_apply_clm_at_jet {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V → E} {M : V}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f M) (L : V →L[ℝ] V) (W : V) :
    fderiv ℝ (fun N ↦ fderiv ℝ f N (L N)) M W =
      fderiv ℝ (fderiv ℝ f) M W (L M) + fderiv ℝ f M (L W) := by
  obtain ⟨U, hU_nhds, hfU⟩ := hf.contDiffOn (m := (2 : ℕ)) (by simp) (by simp)
  obtain ⟨U₀, hU₀U, hU₀_open, hMU₀⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ f) M :=
    ((hfU.mono hU₀U).fderiv_of_isOpen hU₀_open
      (m := (1 : ℕ)) le_rfl).differentiableOn_one.differentiableAt (hU₀_open.mem_nhds hMU₀)
  have hprod := (isBoundedBilinearMap_apply.hasFDerivAt (fderiv ℝ f M, L M)).comp M
    (hdf_diff.hasFDerivAt.prodMk L.hasFDerivAt)
  have heq : fderiv ℝ (fun N ↦ fderiv ℝ f N (L N)) M W =
      fderiv ℝ f M (L W) + fderiv ℝ (fderiv ℝ f) M W (L M) := by
    simpa [Function.comp_def] using congrArg (fun D : V →L[ℝ] E ↦ D W) hprod.fderiv
  exact heq.trans (add_comm _ _)

private lemma rightJetEnd_commutator {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X Y : Matrix (Fin n) (Fin n) 𝕂) :
    (rightJetEnd X : Module.End ℂ (SmoothUGLVec 𝕂 n H)) * rightJetEnd Y -
      rightJetEnd Y * rightJetEnd X = rightJetEnd (X * Y - Y * X) := by
  ext f M
  by_cases hM : IsUnit M
  · have hnhds : matUGL 𝕂 n ∈ 𝓝 M := (isOpen_matUGL 𝕂 n).mem_nhds hM
    have hf_at : ContDiffAt ℝ (⊤ : ℕ∞) f.1 M := f.2.1.contDiffAt hnhds
    have hXY : (rightJetEnd X (rightJetEnd Y f)).1 M =
        fderiv ℝ (fderiv ℝ f.1) M (M * X) (M * Y) + fderiv ℝ f.1 M ((M * X) * Y) := by
      have hev : (rightJetEnd Y f).1 =ᶠ[𝓝 M] fun N ↦ fderiv ℝ f.1 N (matRCLM Y N) := by
        filter_upwards [hnhds] with N (hN : IsUnit N)
        change rightJetDeriv Y f.1 N = fderiv ℝ f.1 N (N * Y)
        simp only [rightJetDeriv, hN, ↓reduceIte]
      change rightJetDeriv X (rightJetEnd Y f).1 M = _
      simp only [rightJetDeriv, hM, ↓reduceIte, hev.fderiv_eq]
      exact fderiv_apply_clm_at_jet hf_at (matRCLM Y) (M * X)
    have hYX : (rightJetEnd Y (rightJetEnd X f)).1 M =
        fderiv ℝ (fderiv ℝ f.1) M (M * Y) (M * X) + fderiv ℝ f.1 M ((M * Y) * X) := by
      have hev : (rightJetEnd X f).1 =ᶠ[𝓝 M] fun N ↦ fderiv ℝ f.1 N (matRCLM X N) := by
        filter_upwards [hnhds] with N (hN : IsUnit N)
        change rightJetDeriv X f.1 N = fderiv ℝ f.1 N (N * X)
        simp only [rightJetDeriv, hN, ↓reduceIte]
      change rightJetDeriv Y (rightJetEnd X f).1 M = _
      simp only [rightJetDeriv, hM, ↓reduceIte, hev.fderiv_eq]
      exact fderiv_apply_clm_at_jet hf_at (matRCLM X) (M * Y)
    have hsymm : fderiv ℝ (fderiv ℝ f.1) M (M * X) (M * Y) =
        fderiv ℝ (fderiv ℝ f.1) M (M * Y) (M * X) :=
      (hf_at.isSymmSndFDerivAt (by simp)).eq (M * X) (M * Y)
    change (rightJetEnd X (rightJetEnd Y f)).1 M - (rightJetEnd Y (rightJetEnd X f)).1 M =
      rightJetDeriv (X * Y - Y * X) f.1 M
    rw [hXY, hYX, hsymm]
    simp only [rightJetDeriv, hM, ↓reduceIte, Matrix.mul_sub,
      ← Matrix.mul_assoc M X Y, ← Matrix.mul_assoc M Y X, map_sub]
    abel
  · change rightJetDeriv X (rightJetEnd Y f).1 M - rightJetDeriv Y (rightJetEnd X f).1 M =
      rightJetDeriv (X * Y - Y * X) f.1 M
    simp [rightJetDeriv, hM]

lemma rightJetEnd_map_add {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X Y : Matrix (Fin n) (Fin n) 𝕂) :
    (rightJetEnd (X + Y) : Module.End ℂ (SmoothUGLVec 𝕂 n H)) = rightJetEnd X + rightJetEnd Y := by
  ext f M
  change rightJetDeriv (X + Y) f.1 M = rightJetDeriv X f.1 M + rightJetDeriv Y f.1 M
  by_cases hM : IsUnit M
  · simp [rightJetDeriv, hM, Matrix.mul_add, map_add]
  · simp [rightJetDeriv, hM]

lemma rightJetEnd_map_real_smul {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (r : ℝ) (X : Matrix (Fin n) (Fin n) 𝕂) :
    (rightJetEnd (r • X) : Module.End ℂ (SmoothUGLVec 𝕂 n H)) = (r : ℂ) • rightJetEnd X := by
  ext f M
  change rightJetDeriv (r • X) f.1 M = (r : ℂ) • rightJetDeriv X f.1 M
  by_cases hM : IsUnit M
  · simp only [rightJetDeriv, hM, ↓reduceIte, Matrix.mul_smul, ContinuousLinearMap.map_smul]
    exact (Complex.coe_smul r _).symm
  · simp [rightJetDeriv, hM]

/-- Continuous real-linear matrix conjugation `M ↦ u₀⁻¹ * M * u₀`. -/
@[expose] def conjMatCLM {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} (u₀ : GL (Fin n) 𝕂) :
    Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂 :=
  (matRCLM u₀.val).comp (matLCLM (u₀⁻¹ : GL (Fin n) 𝕂).val)

lemma conjMatCLM_apply {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} (u₀ : GL (Fin n) 𝕂)
    (M : Matrix (Fin n) (Fin n) 𝕂) :
    conjMatCLM u₀ M = (u₀⁻¹ : GL (Fin n) 𝕂).val * M * u₀.val :=
  rfl

/-- Continuous real-linear equivalence `M ↦ u₀⁻¹ * M * u₀` on matrices. -/
@[expose] def conjMatCLE {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} (u₀ : GL (Fin n) 𝕂) :
    Matrix (Fin n) (Fin n) 𝕂 ≃L[ℝ] Matrix (Fin n) (Fin n) 𝕂 :=
  ContinuousLinearEquiv.equivOfInverse (conjMatCLM u₀) (conjMatCLM u₀⁻¹)
    (fun M ↦ by
      simp only [conjMatCLM_apply, inv_inv, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc u₀.val, Units.mul_inv, Matrix.one_mul, Matrix.mul_one])
    (fun M ↦ by
      simp only [conjMatCLM_apply, inv_inv, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u₀⁻¹ : GL (Fin n) 𝕂).val, Units.inv_mul, Matrix.one_mul,
        Matrix.mul_one])

lemma isUnit_conjMatCLM_iff {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} (u₀ : GL (Fin n) 𝕂)
    (M : Matrix (Fin n) (Fin n) 𝕂) :
    IsUnit (conjMatCLM u₀ M) ↔ IsUnit M := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨u₀ * v * u₀⁻¹, ?_⟩
    calc (u₀ * v * u₀⁻¹).val = u₀.val * v.val * (u₀⁻¹ : GL (Fin n) 𝕂).val := rfl
      _ = u₀.val * ((u₀⁻¹ : GL (Fin n) 𝕂).val * M * u₀.val) * (u₀⁻¹ : GL (Fin n) 𝕂).val := by
          rw [hv, conjMatCLM_apply]
      _ = (u₀.val * (u₀⁻¹ : GL (Fin n) 𝕂).val) * M * (u₀.val * (u₀⁻¹ : GL (Fin n) 𝕂).val) := by
          simp only [Matrix.mul_assoc]
      _ = M := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
  · rintro ⟨v, rfl⟩
    exact ⟨u₀⁻¹ * v * u₀, rfl⟩

/-- Linear map on `SmoothUGLVec` conjugating the matrix argument by `u₀` and postcomposing `L`. -/
@[expose] def conjJet {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u₀ : GL (Fin n) 𝕂) (L : H →L[ℂ] H) :
    SmoothUGLVec 𝕂 n H →ₗ[ℂ] SmoothUGLVec 𝕂 n H where
  toFun f :=
    ⟨fun M ↦ L (f.1 (conjMatCLM u₀ M)),
      (L.restrictScalars ℝ).contDiff.comp_contDiffOn
        (f.2.1.comp (conjMatCLM u₀).contDiff.contDiffOn
          fun M hM ↦ (isUnit_conjMatCLM_iff u₀ M).mpr hM),
      fun M hM ↦ by
        dsimp only
        rw [f.2.2 _ (mt (isUnit_conjMatCLM_iff u₀ M).mp hM), map_zero]⟩
  map_add' f₁ f₂ := Subtype.ext <| funext fun M ↦ map_add L _ _
  map_smul' c f := Subtype.ext <| funext fun M ↦ L.map_smul c _

lemma rightJetEnd_conjJet {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u₀ : GL (Fin n) 𝕂) (L : H →L[ℂ] H)
    (X : Matrix (Fin n) (Fin n) 𝕂) (f : SmoothUGLVec 𝕂 n H) :
    rightJetEnd X (conjJet u₀ L f) =
      conjJet u₀ L (rightJetEnd ((u₀⁻¹ : GL (Fin n) 𝕂).val * X * u₀.val) f) := by
  ext M
  by_cases hM : IsUnit M
  · have hCM : IsUnit (conjMatCLM u₀ M) := (isUnit_conjMatCLM_iff u₀ M).mpr hM
    let LR : H →L[ℝ] H := L.restrictScalars ℝ
    have hf_diff : DifferentiableAt ℝ f.1 (conjMatCLM u₀ M) :=
      (f.2.1.contDiffAt ((isOpen_matUGL 𝕂 n).mem_nhds hCM)).differentiableAt (by simp)
    have hchain : fderiv ℝ (fun N ↦ L (f.1 (conjMatCLM u₀ N))) M =
        LR.comp ((fderiv ℝ f.1 (conjMatCLM u₀ M)).comp (conjMatCLM u₀)) :=
      (LR.hasFDerivAt.comp M (hf_diff.hasFDerivAt.comp M (conjMatCLM u₀).hasFDerivAt)).fderiv
    have hmul_eq : conjMatCLM u₀ (M * X) =
        conjMatCLM u₀ M * ((u₀⁻¹ : GL (Fin n) 𝕂).val * X * u₀.val) := by
      simp only [conjMatCLM_apply, Matrix.mul_assoc]
      have h1 : u₀.val * (u₀⁻¹ : GL (Fin n) 𝕂).val = 1 := Units.mul_inv u₀
      rw [← Matrix.mul_assoc u₀.val ((u₀⁻¹ : GL (Fin n) 𝕂).val) (X * u₀.val), h1, Matrix.one_mul]
    change rightJetDeriv X (conjJet u₀ L f).1 M =
      L (rightJetDeriv ((u₀⁻¹ : GL (Fin n) 𝕂).val * X * u₀.val) f.1 (conjMatCLM u₀ M))
    simp only [rightJetDeriv, hM, hCM, ↓reduceIte]
    change fderiv ℝ (fun N ↦ L (f.1 (conjMatCLM u₀ N))) M (M * X) = _
    rw [hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hmul_eq]
    rfl
  · have hCM : ¬ IsUnit (conjMatCLM u₀ M) := mt (isUnit_conjMatCLM_iff u₀ M).mp hM
    change rightJetDeriv X (conjJet u₀ L f).1 M =
      L (rightJetDeriv ((u₀⁻¹ : GL (Fin n) 𝕂).val * X * u₀.val) f.1 (conjMatCLM u₀ M))
    simp [rightJetDeriv, hM, hCM]

/-- Left-translation operator `f ↦ (M ↦ f (u₀ * M))` on `SmoothUGLVec`. -/
@[expose] def leftMulJet {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u₀ : GL (Fin n) 𝕂) :
    SmoothUGLVec 𝕂 n H →ₗ[ℂ] SmoothUGLVec 𝕂 n H where
  toFun f :=
    ⟨fun M ↦ f.1 (matLCLM u₀.val M),
      f.2.1.comp (matLCLM u₀.val).contDiff.contDiffOn (fun M hM ↦ by
        obtain ⟨v, rfl⟩ := hM
        exact ⟨u₀ * v, rfl⟩),
      fun M hM ↦ f.2.2 _ fun ⟨v, hv⟩ ↦ hM ⟨u₀⁻¹ * v, by
        calc (u₀⁻¹ * v).val = (u₀⁻¹ : GL (Fin n) 𝕂).val * v.val := rfl
          _ = (u₀⁻¹ : GL (Fin n) 𝕂).val * (u₀.val * M) := by rw [hv, matLCLM_apply]
          _ = M := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Postcomposition operator `f ↦ (M ↦ L (f M))` on `SmoothUGLVec`. -/
@[expose] def mapCLMJet {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (L : H →L[ℂ] H) :
    SmoothUGLVec 𝕂 n H →ₗ[ℂ] SmoothUGLVec 𝕂 n H where
  toFun f :=
    ⟨fun M ↦ L (f.1 M), (L.restrictScalars ℝ).contDiff.comp_contDiffOn f.2.1,
      fun M hM ↦ by
        dsimp only
        rw [f.2.2 M hM, map_zero]⟩
  map_add' f₁ f₂ := Subtype.ext <| funext fun M ↦ map_add L _ _
  map_smul' c f := Subtype.ext <| funext fun M ↦ L.map_smul c _

private lemma rightJetEnd_leftMulJet {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u₀ : GL (Fin n) 𝕂)
    (X : Matrix (Fin n) (Fin n) 𝕂) (f : SmoothUGLVec 𝕂 n H) :
    rightJetEnd X (leftMulJet u₀ f) = leftMulJet u₀ (rightJetEnd X f) := by
  ext M
  by_cases hM : IsUnit M
  · obtain ⟨v, rfl⟩ := hM
    have huM : IsUnit (matLCLM u₀.val v.val) := ⟨u₀ * v, rfl⟩
    have hf_diff : DifferentiableAt ℝ f.1 (matLCLM u₀.val v.val) :=
      (f.2.1.contDiffAt ((isOpen_matUGL 𝕂 n).mem_nhds huM)).differentiableAt (by simp)
    have hchain : fderiv ℝ (fun N ↦ f.1 (matLCLM u₀.val N)) v.val =
        (fderiv ℝ f.1 (matLCLM u₀.val v.val)).comp (matLCLM u₀.val) :=
      (hf_diff.hasFDerivAt.comp v.val (matLCLM u₀.val).hasFDerivAt).fderiv
    change rightJetDeriv X (leftMulJet u₀ f).1 v.val =
      rightJetDeriv X f.1 (matLCLM u₀.val v.val)
    simp only [rightJetDeriv, v.isUnit, huM, ↓reduceIte]
    change fderiv ℝ (fun N ↦ f.1 (matLCLM u₀.val N)) v.val (v.val * X) = _
    rw [hchain, ContinuousLinearMap.comp_apply, matLCLM_apply, matLCLM_apply, Matrix.mul_assoc]
  · have huM : ¬ IsUnit (matLCLM u₀.val M) := fun ⟨v, hv⟩ ↦ hM ⟨u₀⁻¹ * v, by
      calc (u₀⁻¹ * v).val = (u₀⁻¹ : GL (Fin n) 𝕂).val * v.val := rfl
        _ = (u₀⁻¹ : GL (Fin n) 𝕂).val * (u₀.val * M) := by rw [hv, matLCLM_apply]
        _ = M := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩
    change rightJetDeriv X (leftMulJet u₀ f).1 M = rightJetDeriv X f.1 (matLCLM u₀.val M)
    simp [rightJetDeriv, hM, huM]

private lemma rightJetEnd_mapCLMJet {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (L : H →L[ℂ] H)
    (X : Matrix (Fin n) (Fin n) 𝕂) (f : SmoothUGLVec 𝕂 n H) :
    rightJetEnd X (mapCLMJet L f) = mapCLMJet L (rightJetEnd X f) := by
  ext M
  by_cases hM : IsUnit M
  · let LR : H →L[ℝ] H := L.restrictScalars ℝ
    have hf_diff : DifferentiableAt ℝ f.1 M :=
      (f.2.1.contDiffAt ((isOpen_matUGL 𝕂 n).mem_nhds hM)).differentiableAt (by simp)
    have hchain : fderiv ℝ (fun N ↦ L (f.1 N)) M = LR.comp (fderiv ℝ f.1 M) :=
      (LR.hasFDerivAt.comp M hf_diff.hasFDerivAt).fderiv
    change rightJetDeriv X (mapCLMJet L f).1 M = L (rightJetDeriv X f.1 M)
    simp only [rightJetDeriv, hM, ↓reduceIte]
    change fderiv ℝ (fun N ↦ L (f.1 N)) M (M * X) = _
    rw [hchain, ContinuousLinearMap.comp_apply]
    rfl
  · change rightJetDeriv X (mapCLMJet L f).1 M = L (rightJetDeriv X f.1 M)
    simp [rightJetDeriv, hM]

end SmoothVectorJets

section SmoothJetUEALifts

attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Universal enveloping algebra representation on `SmoothUGLVec ℝ n H` via real derivatives. -/
def ueaJetReal {n : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (SmoothUGLVec ℝ n H) :=
  UniversalEnvelopingAlgebra.lift ℂ (
    { toFun X := rightJetEnd (X.map Complex.re) + Complex.I • rightJetEnd (X.map Complex.im)
      map_add' X Y := by
        have hre : (X + Y).map Complex.re = X.map Complex.re + Y.map Complex.re :=
          Matrix.ext fun _ _ ↦ Complex.add_re _ _
        have him : (X + Y).map Complex.im = X.map Complex.im + Y.map Complex.im :=
          Matrix.ext fun _ _ ↦ Complex.add_im _ _
        rw [hre, him, rightJetEnd_map_add, rightJetEnd_map_add, smul_add]
        abel
      map_smul' c X := by
        have hre : (c • X).map Complex.re = c.re • X.map Complex.re - c.im • X.map Complex.im :=
          Matrix.ext fun _ _ ↦ by simp [Complex.mul_re, sub_eq_add_neg]
        have him : (c • X).map Complex.im = c.re • X.map Complex.im + c.im • X.map Complex.re :=
          Matrix.ext fun _ _ ↦ by simp [Complex.mul_im]
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        rw [RingHom.id_apply, hre, him, sub_eq_add_neg, rightJetEnd_map_add, rightJetEnd_map_add,
          ← neg_smul, rightJetEnd_map_real_smul, rightJetEnd_map_real_smul,
          rightJetEnd_map_real_smul, rightJetEnd_map_real_smul]
        ext f M
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
          Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, Complex.ofReal_neg]
        conv_rhs => rw [hc]
        simp only [smul_add, smul_smul, add_mul, mul_assoc, Complex.I_mul_I]
        module
      map_lie' {X Y} := by
        let XR := X.map Complex.re
        let XI := X.map Complex.im
        let YR := Y.map Complex.re
        let YI := Y.map Complex.im
        have hbr_re : (X * Y - Y * X).map Complex.re =
            (XR * YR - YR * XR) - (XI * YI - YI * XI) :=
          Matrix.ext fun i j ↦ by
            simp only [XR, XI, YR, YI, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
              Complex.sub_re, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
            abel
        have hbr_im : (X * Y - Y * X).map Complex.im =
            (XR * YI - YI * XR) + (XI * YR - YR * XI) :=
          Matrix.ext fun i j ↦ by
            simp only [XR, XI, YR, YI, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
              Matrix.mul_apply, Complex.sub_im, Complex.im_sum, Complex.mul_im,
              Finset.sum_add_distrib]
            abel
        have hneg (A : Matrix (Fin n) (Fin n) ℝ) :
            (rightJetEnd (-A) : Module.End ℂ (SmoothUGLVec ℝ n H)) = -rightJetEnd A := by
          ext f M
          change rightJetDeriv (-A) f.1 M = -rightJetDeriv A f.1 M
          by_cases hM : IsUnit M
          · simp [rightJetDeriv, hM, mul_neg, map_neg]
          · simp [rightJetDeriv, hM]
        change rightJetEnd ((X * Y - Y * X).map Complex.re) +
            Complex.I • rightJetEnd ((X * Y - Y * X).map Complex.im) =
          (rightJetEnd XR + Complex.I • rightJetEnd XI) *
              (rightJetEnd YR + Complex.I • rightJetEnd YI) -
            (rightJetEnd YR + Complex.I • rightJetEnd YI) *
              (rightJetEnd XR + Complex.I • rightJetEnd XI)
        rw [hbr_re, sub_eq_add_neg, rightJetEnd_map_add, hneg, hbr_im, rightJetEnd_map_add,
          ← rightJetEnd_commutator XR YR, ← rightJetEnd_commutator XI YI,
          ← rightJetEnd_commutator XR YI, ← rightJetEnd_commutator XI YR]
        ext f M
        simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, map_add,
          LinearMap.map_smul, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_neg,
          Submodule.coe_smul_of_tower, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
          smul_smul, Complex.I_mul_I]
        module } :
      Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (SmoothUGLVec ℝ n H))

/-- Holomorphic universal enveloping algebra representation on `SmoothUGLVec ℂ n H`. -/
def ueaJetHol {n : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (SmoothUGLVec ℂ n H) :=
  UniversalEnvelopingAlgebra.lift ℂ (
    { toFun X := (2⁻¹ : ℂ) • (rightJetEnd X - Complex.I • rightJetEnd (Complex.I • X))
      map_add' X Y := by
        rw [smul_add, rightJetEnd_map_add, rightJetEnd_map_add, smul_add]
        ext f M
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
        module
      map_smul' c X := by
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have hcX : c • X = c.re • X + c.im • (Complex.I • X) :=
          Matrix.ext fun i j ↦ by
            simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
            conv_lhs => rw [hc]
            ring
        have hIcX : Complex.I • (c • X) = c.re • (Complex.I • X) + (-c.im) • X :=
          Matrix.ext fun i j ↦ by
            simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul,
              Complex.ofReal_neg]
            conv_lhs => rw [hc]
            linear_combination (c.im : ℂ) * X i j * Complex.I_sq
        rw [RingHom.id_apply, hIcX, hcX, rightJetEnd_map_add, rightJetEnd_map_add,
          rightJetEnd_map_real_smul, rightJetEnd_map_real_smul,
          rightJetEnd_map_real_smul, rightJetEnd_map_real_smul]
        ext f M
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.ofReal_neg]
        let u := (rightJetEnd X f).1 M
        let v := (rightJetEnd (Complex.I • X) f).1 M
        change (2⁻¹ : ℂ) • (((c.re : ℂ) • u + (c.im : ℂ) • v) -
            Complex.I • ((c.re : ℂ) • v + (-(c.im : ℂ)) • u)) =
          c • ((2⁻¹ : ℂ) • (u - Complex.I • v))
        have hI : Complex.I • ((c.re : ℂ) • v + (-(c.im : ℂ)) • u) =
            (Complex.I * (c.re : ℂ)) • v - (Complex.I * (c.im : ℂ)) • u := by
          rw [neg_smul, ← sub_eq_add_neg, smul_sub, smul_smul, smul_smul]
        have hu : c • ((2⁻¹ : ℂ) • u) =
            ((2⁻¹ : ℂ) * (c.re : ℂ)) • u + ((2⁻¹ : ℂ) * (Complex.I * (c.im : ℂ))) • u := by
          rw [smul_smul, ← add_smul]
          congr 1
          conv_lhs => rw [hc]
          ring
        have hv : -(c • ((2⁻¹ : ℂ) • (Complex.I • v))) =
            ((2⁻¹ : ℂ) * (c.im : ℂ)) • v - ((2⁻¹ : ℂ) * (Complex.I * (c.re : ℂ))) • v := by
          rw [smul_smul, smul_smul, ← neg_smul, ← sub_smul]
          congr 1
          conv_lhs => rw [hc]
          linear_combination -(2⁻¹ : ℂ) * (c.im : ℂ) * Complex.I_sq
        rw [hI, smul_sub, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
        conv_rhs => rw [smul_sub, smul_sub, sub_eq_add_neg, hu, hv]
        abel
      map_lie' {X Y} := by
        have hb1 : (Complex.I • X) * Y - Y * (Complex.I • X) = Complex.I • (X * Y - Y * X) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
        have hb2 : X * (Complex.I • Y) - (Complex.I • Y) * X = Complex.I • (X * Y - Y * X) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        have hb3 : (Complex.I • X) * (Complex.I • Y) - (Complex.I • Y) * (Complex.I • X) =
            (-1 : ℝ) • (X * Y - Y * X) :=
          Matrix.ext fun i j ↦ by
            simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
              Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            linear_combination (X i k * Y k j - Y i k * X k j) * Complex.I_sq
        have hc0 := rightJetEnd_commutator (H := H) X Y
        have hc1 := hb1 ▸ rightJetEnd_commutator (H := H) (Complex.I • X) Y
        have hc2 := hb2 ▸ rightJetEnd_commutator (H := H) X (Complex.I • Y)
        have hc3 := (hb3 ▸ rightJetEnd_commutator (H := H) (Complex.I • X) (Complex.I • Y)).trans
          (rightJetEnd_map_real_smul (-1) (X * Y - Y * X))
        change (2⁻¹ : ℂ) • (rightJetEnd (X * Y - Y * X) -
            Complex.I • rightJetEnd (Complex.I • (X * Y - Y * X))) =
          ((2⁻¹ : ℂ) • (rightJetEnd X - Complex.I • rightJetEnd (Complex.I • X))) *
              ((2⁻¹ : ℂ) • (rightJetEnd Y - Complex.I • rightJetEnd (Complex.I • Y))) -
            ((2⁻¹ : ℂ) • (rightJetEnd Y - Complex.I • rightJetEnd (Complex.I • Y))) *
              ((2⁻¹ : ℂ) • (rightJetEnd X - Complex.I • rightJetEnd (Complex.I • X)))
        have hexp :
            ((2⁻¹ : ℂ) • (rightJetEnd (H := H) X - Complex.I • rightJetEnd (Complex.I • X))) *
                ((2⁻¹ : ℂ) • (rightJetEnd Y - Complex.I • rightJetEnd (Complex.I • Y))) -
              ((2⁻¹ : ℂ) • (rightJetEnd Y - Complex.I • rightJetEnd (Complex.I • Y))) *
                ((2⁻¹ : ℂ) • (rightJetEnd X - Complex.I • rightJetEnd (Complex.I • X))) =
            (4⁻¹ : ℂ) • ((rightJetEnd X * rightJetEnd Y - rightJetEnd Y * rightJetEnd X) -
              Complex.I • (rightJetEnd (Complex.I • X) * rightJetEnd Y -
                rightJetEnd Y * rightJetEnd (Complex.I • X)) -
              Complex.I • (rightJetEnd X * rightJetEnd (Complex.I • Y) -
                rightJetEnd (Complex.I • Y) * rightJetEnd X) +
              (Complex.I * Complex.I) • (rightJetEnd (Complex.I • X) *
                rightJetEnd (Complex.I • Y) -
                rightJetEnd (Complex.I • Y) * rightJetEnd (Complex.I • X))) := by
          ext f M
          simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.add_apply,
            LinearMap.sub_apply, LinearMap.smul_apply, map_sub, LinearMap.map_smul,
            Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
          module
        rw [hexp, hc0, hc1, hc2, hc3, Complex.I_mul_I]
        ext f M
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.ofReal_neg, Complex.ofReal_one]
        module } :
      Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (SmoothUGLVec ℂ n H))

lemma ueaJetReal_ι {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : Matrix (Fin n) (Fin n) ℂ) :
    ueaJetReal H (UniversalEnvelopingAlgebra.ι ℂ X) =
      rightJetEnd (X.map Complex.re) + Complex.I • rightJetEnd (X.map Complex.im) :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ X

lemma ueaJetHol_ι {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : Matrix (Fin n) (Fin n) ℂ) :
    ueaJetHol H (UniversalEnvelopingAlgebra.ι ℂ X) =
      (2⁻¹ : ℂ) • (rightJetEnd X - Complex.I • rightJetEnd (Complex.I • X)) :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ X

lemma ueaJetReal_conjJet {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u₀ : GL (Fin n) ℝ) (L : H →L[ℂ] H)
    (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    ∀ f : SmoothUGLVec ℝ n H,
      ueaJetReal H Z (conjJet u₀ L f) =
        conjJet u₀ L (ueaJetReal H (ueaAdjointReal u₀⁻¹ Z) f) := by
  refine uea_induction
    (P := fun Z ↦ ∀ f : SmoothUGLVec ℝ n H,
      ueaJetReal H Z (conjJet u₀ L f) = conjJet u₀ L (ueaJetReal H (ueaAdjointReal u₀⁻¹ Z) f))
    (fun r f ↦ by simp [AlgHom.commutes])
    (fun X f ↦ ?_)
    (fun a b ha hb f ↦ by simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, ha, hb])
    (fun a b ha hb f ↦ by simp only [map_add, LinearMap.add_apply, ha, hb]) Z
  have hre : ((((Matrix.GeneralLinearGroup.map (n := Fin n) Complex.ofRealHom u₀)⁻¹ :
        GL (Fin n) ℂ).val * X *
        (Matrix.GeneralLinearGroup.map (n := Fin n) Complex.ofRealHom u₀).val).map Complex.re) =
      (u₀⁻¹ : GL (Fin n) ℝ).val * X.map Complex.re * u₀.val := by
    ext i j
    change ((∑ k : Fin n, (∑ l : Fin n, ((u₀⁻¹ : GL (Fin n) ℝ).val i l : ℂ) * X l k) *
        (u₀.val k j : ℂ))).re =
      ∑ k : Fin n, (∑ l : Fin n, (u₀⁻¹ : GL (Fin n) ℝ).val i l * (X l k).re) * u₀.val k j
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
  have him : ((((Matrix.GeneralLinearGroup.map (n := Fin n) Complex.ofRealHom u₀)⁻¹ :
        GL (Fin n) ℂ).val * X *
        (Matrix.GeneralLinearGroup.map (n := Fin n) Complex.ofRealHom u₀).val).map Complex.im) =
      (u₀⁻¹ : GL (Fin n) ℝ).val * X.map Complex.im * u₀.val := by
    ext i j
    change ((∑ k : Fin n, (∑ l : Fin n, ((u₀⁻¹ : GL (Fin n) ℝ).val i l : ℂ) * X l k) *
        (u₀.val k j : ℂ))).im =
      ∑ k : Fin n, (∑ l : Fin n, (u₀⁻¹ : GL (Fin n) ℝ).val i l * (X l k).im) * u₀.val k j
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Complex.im_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero,
      zero_add]
  rw [ueaAdjointReal_apply, map_inv, ueaAdjoint_ι, inv_inv, ueaJetReal_ι, ueaJetReal_ι]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, rightJetEnd_conjJet, map_add,
    LinearMap.map_smul]
  rw [hre, him]

lemma ueaJetHol_conjJet {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u₀ : GL (Fin n) ℂ) (L : H →L[ℂ] H)
    (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    ∀ f : SmoothUGLVec ℂ n H,
      ueaJetHol H Z (conjJet u₀ L f) = conjJet u₀ L (ueaJetHol H (ueaAdjoint u₀⁻¹ Z) f) := by
  refine uea_induction
    (P := fun Z ↦ ∀ f : SmoothUGLVec ℂ n H,
      ueaJetHol H Z (conjJet u₀ L f) = conjJet u₀ L (ueaJetHol H (ueaAdjoint u₀⁻¹ Z) f))
    (fun r f ↦ by simp [AlgHom.commutes])
    (fun X f ↦ ?_)
    (fun a b ha hb f ↦ by simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, ha, hb])
    (fun a b ha hb f ↦ by simp only [map_add, LinearMap.add_apply, ha, hb]) Z
  have hIX : (u₀⁻¹ : GL (Fin n) ℂ).val * (Complex.I • X) * u₀.val =
      Complex.I • ((u₀⁻¹ : GL (Fin n) ℂ).val * X * u₀.val) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [ueaAdjoint_ι, inv_inv, ueaJetHol_ι, ueaJetHol_ι]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, rightJetEnd_conjJet, hIX,
    LinearMap.map_smul, map_sub]

lemma ueaJetReal_leftMul_mapCLM {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    (∀ (u₀ : GL (Fin n) ℝ) (f : SmoothUGLVec ℝ n H),
      ueaJetReal H Z (leftMulJet u₀ f) = leftMulJet u₀ (ueaJetReal H Z f)) ∧
    (∀ (L : H →L[ℂ] H) (f : SmoothUGLVec ℝ n H),
      ueaJetReal H Z (mapCLMJet L f) = mapCLMJet L (ueaJetReal H Z f)) := by
  refine uea_induction
    (P := fun Z ↦
      (∀ (u₀ : GL (Fin n) ℝ) (f : SmoothUGLVec ℝ n H),
        ueaJetReal H Z (leftMulJet u₀ f) = leftMulJet u₀ (ueaJetReal H Z f)) ∧
      (∀ (L : H →L[ℂ] H) (f : SmoothUGLVec ℝ n H),
        ueaJetReal H Z (mapCLMJet L f) = mapCLMJet L (ueaJetReal H Z f)))
    (fun r ↦ ⟨fun u₀ f ↦ by simp [AlgHom.commutes], fun L f ↦ by simp [AlgHom.commutes]⟩)
    (fun X ↦ ⟨fun u₀ f ↦ ?_, fun L f ↦ ?_⟩)
    (fun a b ha hb ↦ ⟨fun u₀ f ↦ by
        simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, ha.1, hb.1],
      fun L f ↦ by simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, ha.2, hb.2]⟩)
    (fun a b ha hb ↦ ⟨fun u₀ f ↦ by simp only [map_add, LinearMap.add_apply, ha.1, hb.1],
      fun L f ↦ by simp only [map_add, LinearMap.add_apply, ha.2, hb.2]⟩) Z
  · rw [ueaJetReal_ι]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, rightJetEnd_leftMulJet,
      map_add, LinearMap.map_smul]
  · rw [ueaJetReal_ι]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, rightJetEnd_mapCLMJet,
      map_add, LinearMap.map_smul]

lemma ueaJetHol_leftMul_mapCLM {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    (∀ (u₀ : GL (Fin n) ℂ) (f : SmoothUGLVec ℂ n H),
      ueaJetHol H Z (leftMulJet u₀ f) = leftMulJet u₀ (ueaJetHol H Z f)) ∧
    (∀ (L : H →L[ℂ] H) (f : SmoothUGLVec ℂ n H),
      ueaJetHol H Z (mapCLMJet L f) = mapCLMJet L (ueaJetHol H Z f)) := by
  refine uea_induction
    (P := fun Z ↦
      (∀ (u₀ : GL (Fin n) ℂ) (f : SmoothUGLVec ℂ n H),
        ueaJetHol H Z (leftMulJet u₀ f) = leftMulJet u₀ (ueaJetHol H Z f)) ∧
      (∀ (L : H →L[ℂ] H) (f : SmoothUGLVec ℂ n H),
        ueaJetHol H Z (mapCLMJet L f) = mapCLMJet L (ueaJetHol H Z f)))
    (fun r ↦ ⟨fun u₀ f ↦ by simp [AlgHom.commutes], fun L f ↦ by simp [AlgHom.commutes]⟩)
    (fun X ↦ ⟨fun u₀ f ↦ ?_, fun L f ↦ ?_⟩)
    (fun a b ha hb ↦ ⟨fun u₀ f ↦ by
        simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, ha.1, hb.1],
      fun L f ↦ by simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, ha.2, hb.2]⟩)
    (fun a b ha hb ↦ ⟨fun u₀ f ↦ by simp only [map_add, LinearMap.add_apply, ha.1, hb.1],
      fun L f ↦ by simp only [map_add, LinearMap.add_apply, ha.2, hb.2]⟩) Z
  · rw [ueaJetHol_ι]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, rightJetEnd_leftMulJet,
      map_sub, LinearMap.map_smul]
  · rw [ueaJetHol_ι]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, rightJetEnd_mapCLMJet,
      map_sub, LinearMap.map_smul]

end SmoothJetUEALifts

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ArchSmoothJet

end PaperLib
