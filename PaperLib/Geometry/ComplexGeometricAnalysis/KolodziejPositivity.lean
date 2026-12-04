/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure

import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

/-!
# Mixed Wedge Positivity and the Kähler Gradient Identity

This module proves two (under standard Lean axioms) ingredients needed for Kołodziej's
$L^p$–$L^\infty$
Monge–Ampère theorem:

1. **General mixed wedge positivity**: using the spectral theorem for Hermitian forms and
   `LinearMap.det_restrictScalars_nonneg`, the wedge product of any `n` nonnegative `(1,1)`-forms
   evaluates nonnegatively on every positively oriented complex basis, and hence has nonnegative
   top-form integral.
2. **Gradient identity**: on a Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`,
   `(du ∧ realHalfDC E u) ∧ σ^{n-1} = (((n - 1)! / 2) * ‖∇_σ u‖^2) • (σ^n / n!)`.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Algebraic mixed wedge positivity on Hermitian vector spaces -/

section AlgebraicWedge

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Shorthand for real-valued scalar wedge product of continuous alternating maps. -/
private abbrev mulWedge {k l : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin l]→L[ℝ] ℝ) :
    V [⋀^Fin (k + l)]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α β

/-- Ordered wedge product of a tuple of alternating `2`-forms on `V`. -/
private def wedgeProdAlg : {k : ℕ} → (Fin k → V [⋀^Fin 2]→L[ℝ] ℝ) → V [⋀^Fin (2 * k)]→L[ℝ] ℝ
  | 0, _ => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℝ)
  | _ + 1, τ => mulWedge (wedgeProdAlg (Fin.init τ)) (τ (Fin.last _))

private theorem mulWedge_apply_of_right_eq_cast {k a b : ℕ} (h : a = b)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) {A : V [⋀^Fin b]→L[ℝ] ℝ} {B : V [⋀^Fin a]→L[ℝ] ℝ}
    (hAB : ∀ w, A w = B (w ∘ Fin.cast h)) (x : Fin (k + b) → V) :
    mulWedge α A x = mulWedge α B (x ∘ Fin.cast (by omega)) := by
  rw [ContinuousAlternatingMap.pairedWedge_comm _ (fun r s ↦ by simp [mul_comm]),
    ContinuousAlternatingMap.pairedWedge_apply_of_left_eq_smul_cast _ _ h 1
      (fun w ↦ by rw [one_smul]; exact hAB w),
    one_smul,
    ContinuousAlternatingMap.pairedWedge_comm _ (fun r s ↦ by simp [mul_comm])]
  have hpow : k * b = a * k := by subst h; ring
  rw [smul_smul, hpow, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow, one_smul]
  congr 1

/-- Evaluating `(η₁ ∧ η₂) ∧ ψ` on `(u, v, w)` when both `1`-forms `η₁, η₂` vanish on `w`. -/
private theorem wedge_two_oneForms_apply_vecCons_vecCons {l : ℕ}
    (η₁ η₂ : V [⋀^Fin 1]→L[ℝ] ℝ) (ψ : V [⋀^Fin l]→L[ℝ] ℝ)
    (u v : V) (w : Fin l → V) (h₁ : ∀ i, η₁ ![w i] = 0) (h₂ : ∀ i, η₂ ![w i] = 0) :
    mulWedge (mulWedge η₁ η₂) ψ
        (Matrix.vecCons u (Matrix.vecCons v w) ∘ Fin.cast (by omega : 1 + 1 + l = l + 1 + 1)) =
      (η₁ ![u] * η₂ ![v] - η₁ ![v] * η₂ ![u]) * ψ w := by
  let ψ' : V [⋀^Fin (l + 1)]→L[ℝ] ℝ :=
    { toAlternatingMap := (mulWedge η₂ ψ).toAlternatingMap.domDomCongr (finCongr (Nat.add_comm 1 l))
      cont := (mulWedge η₂ ψ).cont.comp (continuous_pi fun _ ↦ continuous_apply _) }
  have hψ' (y : Fin (l + 1) → V) : ψ' y = mulWedge η₂ ψ (y ∘ Fin.cast (Nat.add_comm 1 l)) := rfl
  rw [ContinuousAlternatingMap.pairedWedge_assoc
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (fun a b c ↦ by simp [mul_assoc])]
  rw [mulWedge_apply_of_right_eq_cast (Nat.add_comm (l + 1) 0 ▸ Nat.add_comm l 1) η₁
    (B := ψ') (fun y ↦ by rw [hψ']; congr 1)]
  have harg :
      (((Matrix.vecCons u (Matrix.vecCons v w) ∘ Fin.cast (by omega : 1 + 1 + l = l + 1 + 1)) ∘
        Fin.cast (Nat.add_assoc 1 1 l).symm) ∘ Fin.cast (by omega : 1 + (l + 1) = 1 + (1 + l))) =
      Matrix.vecCons u (Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 l)) := by
    funext i
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ j => rfl
  rw [harg]
  have hcurry := ContinuousAlternatingMap.curryLeftTopological_pairedWedge
    (k := 0) (l := l) (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    η₁ ψ' u (Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 l))
  have hlhs :
      mulWedge η₁ ψ' (Matrix.vecCons u (Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 l))) =
      ContinuousAlternatingMap.curryLeftTopological (n := 0 + 1 + l)
        (mulWedge (k := 0 + 1) (l := l + 1) η₁ ψ') u
        (Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 l)) := by
    rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
  rw [hlhs, hcurry]
  have hterm1 :
      mulWedge (ContinuousAlternatingMap.curryLeftTopological (n := 0) η₁ u) ψ'
        ((Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 l)) ∘
          Fin.cast (show 0 + (l + 1) = 0 + 1 + l by omega)) =
      η₁ ![u] * (η₂ ![v] * ψ w) := by
    rw [ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    simp only [ContinuousLinearMap.mul_apply',
      ContinuousAlternatingMap.curryLeftTopological_apply_apply, hψ']
    have hη₁ : η₁ (Matrix.vecCons u 0) = η₁ ![u] := by
      congr 1; ext i; fin_cases i; rfl
    have ha :
        ((((Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 l)) ∘
          Fin.cast (show 0 + (l + 1) = 0 + 1 + l by omega)) ∘
          Fin.cast (Nat.zero_add (l + 1)).symm) ∘ Fin.cast (Nat.add_comm 1 l)) =
        Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 l) := by
      funext i; rfl
    rw [hη₁, ha, ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall _ _ _ _ v w h₂]
    rfl
  have hterm2 :
      mulWedge η₁ (ContinuousAlternatingMap.curryLeftTopological (n := l) ψ' u)
        (Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 l)) =
      η₁ ![v] * (η₂ ![u] * ψ w) := by
    rw [ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall _ _ _ _ v w h₁]
    simp only [ContinuousLinearMap.mul_apply',
      ContinuousAlternatingMap.curryLeftTopological_apply_apply, hψ']
    have hη₂ := ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ η₂ ψ u w h₂
    simp only [ContinuousLinearMap.mul_apply'] at hη₂
    rw [hη₂]
  rw [hterm1, hterm2]
  simp only [zero_add, pow_one, smul_eq_mul]
  ring

private theorem wedgeProdAlg_cons {k : ℕ} (η : V [⋀^Fin 2]→L[ℝ] ℝ)
    (τ : Fin k → V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin (2 * (k + 1)) → V) :
    wedgeProdAlg (Fin.cons η τ) v =
      mulWedge η (wedgeProdAlg τ) (v ∘ Fin.cast (by omega : 2 + 2 * k = 2 * (k + 1))) := by
  induction k with
  | zero =>
    simp only [wedgeProdAlg]
    rw [ContinuousAlternatingMap.pairedWedge_apply_zero_left,
      ContinuousAlternatingMap.pairedWedge_apply_zero_right]
    simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.constOfIsEmpty_apply,
      one_mul, mul_one, Fin.last_zero, Fin.cons_zero]
  | succ k ih =>
    have hinit : Fin.init (Fin.cons (α := fun _ ↦ V [⋀^Fin 2]→L[ℝ] ℝ) η τ) =
        Fin.cons (α := fun _ ↦ V [⋀^Fin 2]→L[ℝ] ℝ) η (Fin.init τ) := by
      funext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    have hlast : Fin.cons (α := fun _ ↦ V [⋀^Fin 2]→L[ℝ] ℝ) η τ (Fin.last (k + 1)) =
        τ (Fin.last k) := rfl
    change mulWedge (wedgeProdAlg (Fin.init (Fin.cons (α := fun _ ↦ V [⋀^Fin 2]→L[ℝ] ℝ) η τ)))
      (Fin.cons (α := fun _ ↦ V [⋀^Fin 2]→L[ℝ] ℝ) η τ (Fin.last (k + 1))) v = _
    rw [hinit, hlast]
    rw [ContinuousAlternatingMap.pairedWedge_apply_of_left_eq_smul_cast
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (by omega : 2 + 2 * k = 2 * (k + 1)) 1
      (fun u ↦ by rw [one_smul]; exact ih (Fin.init τ) u), one_smul,
      ContinuousAlternatingMap.pairedWedge_assoc
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (fun a b c ↦ by simp [mul_assoc])]
    congr 1

private theorem wedgeProdAlg_update_add {k : ℕ} (τ : Fin k → V [⋀^Fin 2]→L[ℝ] ℝ) (i : Fin k)
    (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeProdAlg (Function.update τ i (α + β)) =
      wedgeProdAlg (Function.update τ i α) + wedgeProdAlg (Function.update τ i β) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have hinit (η : V [⋀^Fin 2]→L[ℝ] ℝ) :
          Fin.init (Function.update τ j.castSucc η) = Function.update (Fin.init τ) j η := by
        funext l
        by_cases hlj : l = j
        · subst hlj; simp [Fin.init]
        · simp [Fin.init, hlj, Fin.castSucc_inj]
      have hlast (η : V [⋀^Fin 2]→L[ℝ] ℝ) :
          Function.update τ j.castSucc η (Fin.last k) = τ (Fin.last k) :=
        Function.update_of_ne (Fin.castSucc_lt_last j).ne' _ _
      simp only [wedgeProdAlg, hinit, hlast, ih (Fin.init τ) j]
      exact ContinuousAlternatingMap.pairedWedge_add_left _ _ _ _ _
    · have hinit (η : V [⋀^Fin 2]→L[ℝ] ℝ) :
          Fin.init (Function.update τ (Fin.last k) η) = Fin.init τ :=
        funext fun l ↦ Function.update_of_ne (Fin.castSucc_lt_last l).ne _ _
      simp only [wedgeProdAlg, hinit, Function.update_self]
      exact ContinuousAlternatingMap.pairedWedge_add_right _ _ _ _ _

private theorem wedgeProdAlg_update_smul {k : ℕ} (τ : Fin k → V [⋀^Fin 2]→L[ℝ] ℝ) (i : Fin k)
    (c : ℝ) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeProdAlg (Function.update τ i (c • α)) = c • wedgeProdAlg (Function.update τ i α) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have hinit (η : V [⋀^Fin 2]→L[ℝ] ℝ) :
          Fin.init (Function.update τ j.castSucc η) = Function.update (Fin.init τ) j η := by
        funext l
        by_cases hlj : l = j
        · subst hlj; simp [Fin.init]
        · simp [Fin.init, hlj, Fin.castSucc_inj]
      have hlast (η : V [⋀^Fin 2]→L[ℝ] ℝ) :
          Function.update τ j.castSucc η (Fin.last k) = τ (Fin.last k) :=
        Function.update_of_ne (Fin.castSucc_lt_last j).ne' _ _
      simp only [wedgeProdAlg, hinit, hlast, ih (Fin.init τ) j]
      exact ContinuousAlternatingMap.pairedWedge_smul_left _ _ _ _ _
    · have hinit (η : V [⋀^Fin 2]→L[ℝ] ℝ) :
          Fin.init (Function.update τ (Fin.last k) η) = Fin.init τ :=
        funext fun l ↦ Function.update_of_ne (Fin.castSucc_lt_last l).ne _ _
      simp only [wedgeProdAlg, hinit, Function.update_self]
      exact ContinuousAlternatingMap.pairedWedge_smul_right _ _ _ _ _

private theorem wedgeProdAlg_update_zero {k : ℕ} (τ : Fin k → V [⋀^Fin 2]→L[ℝ] ℝ) (i : Fin k) :
    wedgeProdAlg (Function.update τ i 0) = 0 := by
  have h := wedgeProdAlg_update_smul τ i (0 : ℝ) 0
  simpa using h

private theorem wedgeProdAlg_update_sum {k : ℕ} {ι : Type*} (s : Finset ι)
    (τ : Fin k → V [⋀^Fin 2]→L[ℝ] ℝ) (i : Fin k) (f : ι → V [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeProdAlg (Function.update τ i (∑ a ∈ s, f a)) =
      ∑ a ∈ s, wedgeProdAlg (Function.update τ i (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedgeProdAlg_update_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, wedgeProdAlg_update_add, ih, Finset.sum_insert ha]

private theorem wedgeProdAlg_compContinuousLinearMap {W : Type*} [AddCommGroup W]
    [Module ℝ W] [TopologicalSpace W] (L : V →L[ℝ] W) :
    ∀ {k : ℕ} (τ : Fin k → W [⋀^Fin 2]→L[ℝ] ℝ),
      (wedgeProdAlg τ).compContinuousLinearMap L =
        wedgeProdAlg (fun i ↦ (τ i).compContinuousLinearMap L)
  | 0, _ => by ext v; simp [wedgeProdAlg]
  | k + 1, τ => by
    ext v
    have hih := congrArg (fun η ↦ η) (wedgeProdAlg_compContinuousLinearMap L (Fin.init τ))
    simp only [wedgeProdAlg, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    change mulWedge (wedgeProdAlg (Fin.init τ)) (τ (Fin.last k)) (L ∘ v) =
      mulWedge (wedgeProdAlg (fun i ↦ (Fin.init τ i).compContinuousLinearMap L))
        ((τ (Fin.last k)).compContinuousLinearMap L) v
    rw [← hih]
    simp only [mulWedge, ContinuousAlternatingMap.pairedWedge_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl

end AlgebraicWedge

section HermitianPositivity

/-- The rank-one nonnegative `(1,1)`-form `Re(f) ∧ Im(f)` induced by a `ℂ`-linear functional `f`. -/
private def rankOneForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] (f : V →L[ℂ] ℂ) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  mulWedge
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
      (Complex.reCLM.comp (f.restrictScalars ℝ)))
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
      (Complex.imCLM.comp (f.restrictScalars ℝ)))

private theorem rankOneForm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] (f : V →L[ℂ] ℂ) (u v : V) :
    rankOneForm f ![u, v] = (f u).re * (f v).im - (f u).im * (f v).re := by
  have h := wedge_two_oneForms_apply_vecCons_vecCons (l := 0)
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
      (Complex.reCLM.comp (f.restrictScalars ℝ)))
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
      (Complex.imCLM.comp (f.restrictScalars ℝ)))
    (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℝ)) u v Fin.elim0
    (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right] at h
  simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.constOfIsEmpty_apply,
    mul_one, ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, Complex.imCLM_apply,
    Matrix.cons_val_zero] at h
  have harg :
      (Matrix.vecCons u (Matrix.vecCons v Fin.elim0) ∘
        Fin.cast (by omega : 1 + 1 + 0 = 0 + 1 + 1)) = ![u, v] := by
    funext i; fin_cases i <;> rfl
  rw [harg] at h
  rw [rankOneForm]
  linarith

private theorem rankOneForm_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (f : W →L[ℂ] ℂ) (L : V →L[ℂ] W) :
    (rankOneForm f).compContinuousLinearMap (L.restrictScalars ℝ) = rankOneForm (f.comp L) := by
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hL : (L.restrictScalars ℝ ∘ ![v 0, v 1]) = ![L (v 0), L (v 1)] := by
    funext i; fin_cases i <;> rfl
  rw [hL, rankOneForm_apply, rankOneForm_apply]
  rfl

/-- Standard Euclidean `(m, m)` volume form `⋀_{j} (dx_j ∧ dy_j)` on `Fin m → ℂ`. -/
private def stdVolForm (m : ℕ) : (Fin m → ℂ) [⋀^Fin (2 * m)]→L[ℝ] ℝ :=
  wedgeProdAlg (fun j : Fin m ↦ rankOneForm (ContinuousLinearMap.proj (R := ℂ) j))

/-- `stdVolForm m` takes value `1` on the canonical complex-to-real basis of `Fin m → ℂ`. -/
private theorem stdVolForm_apply_basis (m : ℕ) :
    stdVolForm m
      ((Pi.basisFun ℂ (Fin m)).complexToReal.reindex (complexRealIndexEquiv m)) = 1 := by
  induction m with
  | zero => simp [stdVolForm, wedgeProdAlg]
  | succ m ih =>
    let eC := Pi.basisFun ℂ (Fin (m + 1))
    let eR := eC.complexToReal.reindex (complexRealIndexEquiv (m + 1))
    let eCm := Pi.basisFun ℂ (Fin m)
    let eRm := eCm.complexToReal.reindex (complexRealIndexEquiv m)
    let emb : (Fin m → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) :=
      ContinuousLinearMap.pi fun j ↦
        Fin.cases 0 (fun k ↦ ContinuousLinearMap.proj (R := ℂ) k) j
    have hsplit : (fun j : Fin (m + 1) ↦
          rankOneForm (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) j)) =
        Fin.cons (α := fun _ ↦ (Fin (m + 1) → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
          (rankOneForm (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) 0))
          (fun k : Fin m ↦
            rankOneForm
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) k.succ)) := by
      funext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    rw [stdVolForm, hsplit, wedgeProdAlg_cons]
    have h0 : eR 0 = eC 0 := by
      have hsymm0 : (complexRealIndexEquiv (m + 1)).symm 0 = (0, 0) :=
        (complexRealIndexEquiv (m + 1)).injective <| by
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl)
      simp [eR, Module.Basis.reindex_apply, hsymm0]
    have h1 : eR 1 = Complex.I • eC 0 := by
      have hsymm1 : (complexRealIndexEquiv (m + 1)).symm 1 = (0, 1) :=
        (complexRealIndexEquiv (m + 1)).injective <| by
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (by rw [complexRealIndexEquiv_apply_val]; rfl)
      simp [eR, Module.Basis.reindex_apply, hsymm1]
    have hrest (r : Fin (2 * m)) :
        (eR ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) (Fin.natAdd 2 r) =
          emb (eRm r) := by
      have hsymm :
          (complexRealIndexEquiv (m + 1)).symm (Fin.cast (by omega) (Fin.natAdd 2 r)) =
            (((complexRealIndexEquiv m).symm r).1.succ, ((complexRealIndexEquiv m).symm r).2) := by
        apply (complexRealIndexEquiv (m + 1)).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        rw [complexRealIndexEquiv_apply_val]
        have hr := congrArg Fin.val ((complexRealIndexEquiv m).apply_symm_apply r)
        rw [complexRealIndexEquiv_apply_val] at hr
        simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
        omega
      simp only [Function.comp_apply, eR, eRm, Module.Basis.reindex_apply, hsymm]
      rcases (complexRealIndexEquiv m).symm r with ⟨p1, p2⟩
      fin_cases p2
      · ext j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp [eC, emb, Pi.basisFun_apply]
        · simp [eC, eCm, emb, Pi.basisFun_apply, Pi.single_apply]
      · ext j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp [eC, emb, Pi.basisFun_apply]
        · simp [eC, eCm, emb, Pi.basisFun_apply, Pi.single_apply]
    have hvec :
        (eR ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) =
        Matrix.vecCons (eC 0) (Matrix.vecCons (Complex.I • eC 0) (fun r ↦ emb (eRm r))) ∘
          Fin.cast (by omega : 1 + 1 + 2 * m = 2 * m + 1 + 1) := by
      funext i
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => exact h0
      | succ i =>
        cases i with
        | zero => exact h1
        | succ r =>
          have hidx : (⟨r + 1 + 1, hi⟩ : Fin (2 + 2 * m)) = Fin.natAdd 2 ⟨r, by omega⟩ :=
            Fin.ext (by simp; omega)
          exact (congrArg (eR ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) hidx).trans
            (hrest ⟨r, by omega⟩)
    rw [show (⇑eR ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1))) =
        Matrix.vecCons (eC 0) (Matrix.vecCons (Complex.I • eC 0) (fun r ↦ emb (eRm r))) ∘
          Fin.cast (by omega : 1 + 1 + 2 * m = 2 * m + 1 + 1) from hvec]
    rw [rankOneForm, wedge_two_oneForms_apply_vecCons_vecCons]
    · have h0re : ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin (m + 1))) (eC 0)).re = 1 := by
        simp [eC, Pi.basisFun_apply]
      have h0im : ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin (m + 1))) (eC 0)).im = 0 := by
        simp [eC, Pi.basisFun_apply]
      have h1re :
          ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin (m + 1))) (Complex.I • eC 0)).re = 0 := by
        simp [eC, Pi.basisFun_apply]
      have h1im :
          ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin (m + 1))) (Complex.I • eC 0)).im = 1 := by
        simp [eC, Pi.basisFun_apply]
      have hpull :
          wedgeProdAlg (fun k : Fin m ↦
              rankOneForm (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) k.succ))
              (fun r ↦ emb (eRm r)) =
            stdVolForm m eRm := by
        have hcomp := congrArg (fun η ↦ η eRm)
          (wedgeProdAlg_compContinuousLinearMap (emb.restrictScalars ℝ)
            (fun k : Fin m ↦
              rankOneForm
                (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) k.succ)))
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hcomp
        change wedgeProdAlg _ ((emb.restrictScalars ℝ) ∘ eRm) = _
        rw [hcomp, stdVolForm]
        congr 1
        congr 1
        funext k
        rw [rankOneForm_comp]
        congr 1
      simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        Complex.reCLM_apply, Complex.imCLM_apply, Matrix.cons_val_zero,
        h0re, h0im, h1re, h1im, hpull]
      have hih : stdVolForm m eRm = 1 := ih
      rw [hih]
      ring
    · intro r
      simp [emb, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    · intro r
      simp [emb, ContinuousAlternatingMap.ofSubsingleton_apply_apply]

/-- The wedge product of `m` rank-one `(1,1)`-forms evaluates nonnegatively on any complex-oriented
real basis. -/
private theorem wedgeProdAlg_rankOneForm_nonneg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    {m : ℕ} (bC : Module.Basis (Fin m) ℂ V) (f : Fin m → (V →L[ℂ] ℂ)) :
    0 ≤ wedgeProdAlg (fun j ↦ rankOneForm (f j))
      (bC.complexToReal.reindex (complexRealIndexEquiv m)) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let L : V →L[ℂ] (Fin m → ℂ) := ContinuousLinearMap.pi f
  have hpull : wedgeProdAlg (fun j ↦ rankOneForm (f j)) =
      (stdVolForm m).compContinuousLinearMap (L.restrictScalars ℝ) := by
    rw [stdVolForm, wedgeProdAlg_compContinuousLinearMap]
    congr 1
    funext j
    rw [rankOneForm_comp]
    rfl
  let eC := Pi.basisFun ℂ (Fin m)
  let eR := eC.complexToReal.reindex (complexRealIndexEquiv m)
  let bR := bC.complexToReal.reindex (complexRealIndexEquiv m)
  let Φ : (Fin m → ℂ) ≃ₗ[ℂ] V := eC.equiv bC (Equiv.refl _)
  have hΦR : ∀ r, (Φ.restrictScalars ℝ) (eR r) = bR r := fun r ↦ by
    simp only [eR, bR, Module.Basis.reindex_apply, LinearEquiv.restrictScalars_apply]
    rcases (complexRealIndexEquiv m).symm r with ⟨p1, p2⟩
    fin_cases p2
    · simp [Φ]
    · simp [Φ]
  let A : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) := L.toLinearMap.comp Φ.toLinearMap
  have hcomp : (fun r ↦ (L.restrictScalars ℝ) (bR r)) =
      fun r ↦ (A.restrictScalars ℝ) (eR r) := by
    funext r
    rw [← hΦR r]
    rfl
  rw [hpull, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change 0 ≤ stdVolForm m (fun r ↦ (L.restrictScalars ℝ) (bR r))
  rw [hcomp, ContinuousAlternatingMap.apply_eq_det_mul (stdVolForm m) eR,
    stdVolForm_apply_basis m, mul_one]
  have hdet : eR.det (fun r ↦ (A.restrictScalars ℝ) (eR r)) = (A.restrictScalars ℝ).det := by
    rw [← LinearMap.det_toMatrix eR, Module.Basis.det_apply]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  rw [hdet]
  exact LinearMap.det_restrictScalars_nonneg A

private lemma alt2_add_left {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (η : V [⋀^Fin 2]→L[ℝ] ℝ) (u₁ u₂ v : V) : η ![u₁ + u₂, v] = η ![u₁, v] + η ![u₂, v] := by
  have h := η.map_update_add ![u₁, v] 0 u₁ u₂
  have h0 (x : V) : Function.update ![u₁, v] 0 x = ![x, v] := by
    funext i; fin_cases i <;> rfl
  simpa only [h0] using h

private lemma alt2_add_right {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (η : V [⋀^Fin 2]→L[ℝ] ℝ) (u v₁ v₂ : V) : η ![u, v₁ + v₂] = η ![u, v₁] + η ![u, v₂] := by
  have h := η.map_update_add ![u, v₁] 1 v₁ v₂
  have h1 (x : V) : Function.update ![u, v₁] 1 x = ![u, x] := by
    funext i; fin_cases i <;> rfl
  simpa only [h1] using h

private lemma alt2_smul_left {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (η : V [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (u v : V) : η ![r • u, v] = r * η ![u, v] := by
  have h := η.map_update_smul ![u, v] 0 r u
  have h0 (x : V) : Function.update ![u, v] 0 x = ![x, v] := by
    funext i; fin_cases i <;> rfl
  simpa only [h0, smul_eq_mul] using h

private lemma alt2_smul_right {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (η : V [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (u v : V) : η ![u, r • v] = r * η ![u, v] := by
  have h := η.map_update_smul ![u, v] 1 r v
  have h1 (x : V) : Function.update ![u, v] 1 x = ![u, x] := by
    funext i; fin_cases i <;> rfl
  simpa only [h1, smul_eq_mul] using h

private lemma alt2_swap {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (η : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) : η ![v, u] = -η ![u, v] := by
  have h := η.map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide)
  have hsw : (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, u] := by
    funext i; fin_cases i <;> rfl
  rwa [hsw] at h

/-- Spectral decomposition of a nonnegative `I`-invariant alternating `2`-form on a Hermitian
inner product space into a nonnegative linear combination of rank-one `(1,1)`-forms. -/
private theorem exists_rankOneForm_sum_of_isNonneg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    {m : ℕ} (hm : Module.finrank ℂ V = m) (η : V [⋀^Fin 2]→L[ℝ] ℝ)
    (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (hnn : ∀ v, 0 ≤ η ![v, Complex.I • v]) :
    ∃ (c : Fin m → ℝ) (f : Fin m → (V →L[ℂ] ℂ)),
      (∀ j, 0 ≤ c j) ∧ η = ∑ j : Fin m, c j • rankOneForm (f j) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  -- For each `v`, `u ↦ η(u, Iv) - I * η(u, v)` is `ℂ`-linear in `u`.
  let φ : V → (V →ₗ[ℂ] ℂ) := fun v ↦
    { toFun := fun u ↦ (η ![u, Complex.I • v] : ℂ) - Complex.I * (η ![u, v] : ℂ)
      map_add' := fun u₁ u₂ ↦ by
        rw [alt2_add_left, alt2_add_left]; push_cast; ring
      map_smul' := fun a u ↦ by
        have hI : η ![Complex.I • u, v] = -η ![u, Complex.I • v] := by
          have h1 := hinv u (Complex.I • v)
          rw [smul_smul, Complex.I_mul_I, neg_one_smul, ← neg_one_smul ℝ v, alt2_smul_right] at h1
          linarith
        have hau : a • u = a.re • u + a.im • (Complex.I • u) :=
          (Complex.re_smul_add_im_smul a u).symm
        have h1 : η ![a • u, Complex.I • v] =
            a.re * η ![u, Complex.I • v] + a.im * η ![u, v] := by
          rw [hau, alt2_add_left, alt2_smul_left, alt2_smul_left, hinv u v]
        have h2 : η ![a • u, v] = a.re * η ![u, v] - a.im * η ![u, Complex.I • v] := by
          rw [hau, alt2_add_left, alt2_smul_left, alt2_smul_left, hI]; ring
        simp only [RingHom.id_apply, smul_eq_mul, h1, h2]
        apply Complex.ext
        · simp
        · simp; ring }
  let Tfun : V → V := fun v ↦ (InnerProductSpace.toDual ℂ V).symm (φ v).toContinuousLinearMap
  have hinner_left (v u : V) :
      inner ℂ (Tfun v) u = (η ![u, Complex.I • v] : ℂ) - Complex.I * (η ![u, v] : ℂ) := by
    simp [Tfun, φ]
  have hinner_right (u v : V) :
      inner ℂ u (Tfun v) = (η ![u, Complex.I • v] : ℂ) + Complex.I * (η ![u, v] : ℂ) := by
    rw [← inner_conj_symm, hinner_left]
    apply Complex.ext <;> simp
  let T : V →ₗ[ℂ] V :=
    { toFun := Tfun
      map_add' := fun v₁ v₂ ↦ by
        refine ext_inner_left ℂ fun u ↦ ?_
        rw [inner_add_right, hinner_right, hinner_right, hinner_right, smul_add,
          alt2_add_right, alt2_add_right]
        push_cast; ring
      map_smul' := fun a v ↦ by
        refine ext_inner_left ℂ fun u ↦ ?_
        rw [inner_smul_right, hinner_right, hinner_right]
        have hI : η ![u, Complex.I • (Complex.I • v)] = -η ![u, v] := by
          rw [smul_smul, Complex.I_mul_I, neg_one_smul, ← neg_one_smul ℝ v, alt2_smul_right]; ring
        have hav : a • v = a.re • v + a.im • (Complex.I • v) :=
          (Complex.re_smul_add_im_smul a v).symm
        have hIav : Complex.I • (a • v) =
            a.re • (Complex.I • v) + a.im • (Complex.I • (Complex.I • v)) := by
          rw [hav, smul_add, smul_comm Complex.I a.re v, smul_comm Complex.I a.im (Complex.I • v)]
        have h1 : η ![u, Complex.I • (a • v)] =
            a.re * η ![u, Complex.I • v] - a.im * η ![u, v] := by
          rw [hIav, alt2_add_right, alt2_smul_right, alt2_smul_right, hI]; ring
        have h2 : η ![u, a • v] = a.re * η ![u, v] + a.im * η ![u, Complex.I • v] := by
          rw [hav, alt2_add_right, alt2_smul_right, alt2_smul_right]
        simp only [RingHom.id_apply, h1, h2]
        apply Complex.ext <;> simp }
  have hTsym : T.IsSymmetric := fun u v ↦ by
    change inner ℂ (Tfun u) v = inner ℂ u (Tfun v)
    rw [hinner_left, hinner_right]
    have hskew : η ![v, u] = -η ![u, v] := alt2_swap η u v
    have hIskew : η ![v, Complex.I • u] = η ![u, Complex.I • v] := by
      have h1 := hinv v (Complex.I • u)
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, ← neg_one_smul ℝ u, alt2_smul_right,
        alt2_swap η u (Complex.I • v)] at h1
      linarith
    rw [hskew, hIskew]; push_cast; ring
  let e := hTsym.eigenvectorBasis hm
  let lam := hTsym.eigenvalues hm
  refine ⟨lam, fun j ↦ innerSL ℂ (e j), fun j ↦ ?_, ?_⟩
  · have heig : T (e j) = (lam j : ℂ) • e j := hTsym.apply_eigenvectorBasis hm j
    have hin : inner ℂ (e j) (Tfun (e j)) = (lam j : ℂ) := by
      change inner ℂ (e j) (T (e j)) = _
      rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
      simp
    have hre : (inner ℂ (e j) (Tfun (e j))).re = lam j := by
      simpa using congrArg Complex.re hin
    rw [hinner_right] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero] at hre
    rw [← hre]
    exact hnn (e j)
  · ext w
    have hw : w = ![w 0, w 1] := (FinVec.etaExpand_eq w).symm
    rw [hw]
    have him : η ![w 0, w 1] = (inner ℂ (w 0) (T (w 1))).im := by
      change _ = (inner ℂ (w 0) (Tfun (w 1))).im
      rw [hinner_right]; simp
    rw [him]
    have hw0 : w 0 = ∑ j : Fin m, inner ℂ (e j) (w 0) • e j := (e.sum_repr' (w 0)).symm
    have hTw1 : T (w 1) = ∑ j : Fin m, ((lam j : ℂ) * inner ℂ (e j) (w 1)) • e j := by
      have hw1 : w 1 = ∑ j : Fin m, inner ℂ (e j) (w 1) • e j := (e.sum_repr' (w 1)).symm
      conv_lhs => rw [hw1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heig : T (e j) = (lam j : ℂ) • e j := hTsym.apply_eigenvectorBasis hm j
      rw [map_smul, heig, smul_smul, mul_comm]
    have hexp : inner ℂ (w 0) (T (w 1)) =
        ∑ j : Fin m, (lam j : ℂ) * (starRingEnd ℂ (inner ℂ (e j) (w 0)) * inner ℂ (e j) (w 1)) := by
      conv_lhs => rw [hw0, hTw1]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
        simp only [one_pow, mul_one, RCLike.ofReal_one]
        ring
      · intro k _ hkj
        rw [inner_smul_left, inner_smul_right, e.orthonormal.2 (Ne.symm hkj)]
        simp
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hexp, Complex.im_sum]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rankOneForm_apply]
    simp only [innerSL_apply_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.conj_re, Complex.conj_im, Complex.mul_re]
    ring

/-- **General algebraic mixed wedge positivity**: the wedge product of `m` nonnegative
`I`-invariant `2`-forms on a Hermitian space of complex dimension `m` evaluates nonnegatively on
any complex-oriented real basis. -/
private theorem wedgeProdAlg_nonneg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    {m : ℕ} (hm : Module.finrank ℂ V = m) (bC : Module.Basis (Fin m) ℂ V)
    (τ : Fin m → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hinv : ∀ i u v, τ i ![Complex.I • u, Complex.I • v] = τ i ![u, v])
    (hnn : ∀ i v, 0 ≤ τ i ![v, Complex.I • v]) :
    0 ≤ wedgeProdAlg τ (bC.complexToReal.reindex (complexRealIndexEquiv m)) := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ m) (η : Fin m → V [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ i : Fin m, r ≤ i.val → ∃ f : V →L[ℂ] ℂ, η i = rankOneForm f) →
      (∀ i : Fin m, i.val < r →
        (∀ u v, η i ![Complex.I • u, Complex.I • v] = η i ![u, v]) ∧
        (∀ v, 0 ≤ η i ![v, Complex.I • v])) →
      0 ≤ wedgeProdAlg η (bC.complexToReal.reindex (complexRealIndexEquiv m)) from
    h m le_rfl τ (fun i hi ↦ absurd i.isLt (not_lt.mpr hi)) (fun i _ ↦ ⟨hinv i, hnn i⟩)
  intro r
  induction r with
  | zero =>
    intro _ η hrank _
    choose f hf using fun i : Fin m ↦ hrank i (Nat.zero_le _)
    have hη : η = fun i ↦ rankOneForm (f i) := funext hf
    rw [hη]
    exact wedgeProdAlg_rankOneForm_nonneg bC f
  | succ r ih =>
    intro hr η hrank hrest
    let idx : Fin m := ⟨r, hr⟩
    obtain ⟨hinv_r, hnn_r⟩ := hrest idx (Nat.lt_succ_self r)
    obtain ⟨c, f, hc, hdecomp⟩ := exists_rankOneForm_sum_of_isNonneg hm (η idx) hinv_r hnn_r
    have hupd : η = Function.update η idx (∑ j : Fin m, c j • rankOneForm (f j)) := by
      rw [← hdecomp, Function.update_eq_self]
    rw [hupd, wedgeProdAlg_update_sum]
    simp only [ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [wedgeProdAlg_update_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    refine mul_nonneg (hc j) (ih (Nat.le_of_succ_le hr)
      (Function.update η idx (rankOneForm (f j))) ?_ ?_)
    · intro i hi
      by_cases hij : i = idx
      · subst hij; exact ⟨f j, by simp⟩
      · have hgt : r + 1 ≤ i.val := by
          have hne : i.val ≠ r := fun heq ↦ hij (Fin.ext heq)
          omega
        simpa [Function.update_of_ne hij] using hrank i hgt
    · intro i hi
      have hij : i ≠ idx := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [idx] at this; omega
      simpa [Function.update_of_ne hij] using hrest i (Nat.lt_succ_of_lt hi)

end HermitianPositivity

/-! ### Part 2: Manifold mixed positivity and the gradient identity -/

section ManifoldPositivity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A smooth real `2`-form is **nonnegative** (of type `(1, 1)`) if it is `J_M`-invariant and
satisfies `τ_x(v, J_M v) ≥ 0` for all `x` and `v`. -/
def SmoothTwoForm.IsNonneg (τ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
    ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
      0 ≤ τ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v]

omit [FiniteDimensional ℂ E] in
theorem SmoothTwoForm.IsKahler.isNonneg {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    σ.IsNonneg := by
  refine ⟨hσ.invariant, fun x v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv
    simp only [map_zero]
    exact ((σ.1 x).map_eq_zero_of_eq (i := (0 : Fin 2)) (j := 1) ![0, 0] rfl Fin.zero_ne_one).ge
  · rw [← SmoothBundleForm.eval₂_apply]
    exact (SmoothTwoForm.tames_iff.mp hσ.tames x v hv).le

omit [FiniteDimensional ℂ E] in
theorem SmoothTwoForm.IsNonneg.add {τ₁ τ₂ : SmoothTwoForm 𝓘(ℝ, E) M}
    (h₁ : τ₁.IsNonneg) (h₂ : τ₂.IsNonneg) : (τ₁ + τ₂).IsNonneg := by
  refine ⟨?_, fun x v ↦ ?_⟩
  · rw [SmoothTwoForm.invariant_iff]
    intro x u v
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
    have e₁ := SmoothTwoForm.invariant_iff.mp h₁.1 x u v
    have e₂ := SmoothTwoForm.invariant_iff.mp h₂.1 x u v
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply] at e₁ e₂
    change τ₁.1 x ![_, _] + τ₂.1 x ![_, _] = τ₁.1 x ![u, v] + τ₂.1 x ![u, v]
    rw [e₁, e₂]
  · change 0 ≤ τ₁.1 x ![v, _] + τ₂.1 x ![v, _]
    exact add_nonneg (h₁.2 x v) (h₂.2 x v)

omit [FiniteDimensional ℂ E] in
theorem SmoothTwoForm.IsNonneg.smul {τ : SmoothTwoForm 𝓘(ℝ, E) M} {c : ℝ} (hc : 0 ≤ c)
    (hτ : τ.IsNonneg) : (c • τ).IsNonneg := by
  refine ⟨?_, fun x v ↦ ?_⟩
  · rw [SmoothTwoForm.invariant_iff]
    intro x u v
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
    have e := SmoothTwoForm.invariant_iff.mp hτ.1 x u v
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply] at e
    change c * τ.1 x ![_, _] = c * τ.1 x ![u, v]
    rw [e]
  · change 0 ≤ c * τ.1 x ![v, _]
    exact mul_nonneg hc (hτ.2 x v)

/-- The smooth `2`-form `du ∧ realHalfDC E v`. -/
def dWedgeRealHalfDC (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : SmoothTwoForm 𝓘(ℝ, E) M :=
  SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E v)

omit [FiniteDimensional ℂ E] in
theorem dWedgeRealHalfDC_def (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    dWedgeRealHalfDC u v =
      SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E v) := rfl

omit [FiniteDimensional ℂ E] in
theorem dWedgeRealHalfDC_apply (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    (a b : TangentSpace 𝓘(ℝ, E) x) :
    (dWedgeRealHalfDC u v).1 x ![a, b] =
      -(2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, E) u x a *
          mvfderiv 𝓘(ℝ, E) v x (SmoothAlmostComplexStructure.ofComplexManifold E M x b) -
        mvfderiv 𝓘(ℝ, E) u x b *
          mvfderiv 𝓘(ℝ, E) v x (SmoothAlmostComplexStructure.ofComplexManifold E M x a)) := by
  rw [dWedgeRealHalfDC, SmoothForm.wedge_apply_one_one, mextDerivₗ_apply,
    SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    realHalfDC_apply, realHalfDC_apply]
  simp only [Matrix.cons_val_zero]
  ring

omit [FiniteDimensional ℂ E] in
theorem dWedgeRealHalfDC_self_isNonneg (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (dWedgeRealHalfDC u u).IsNonneg := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  refine ⟨?_, fun x v ↦ ?_⟩
  · rw [SmoothTwoForm.invariant_iff]
    intro x a b
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
    change (dWedgeRealHalfDC u u).1 x ![J x a, J x b] = (dWedgeRealHalfDC u u).1 x ![a, b]
    rw [dWedgeRealHalfDC_apply, dWedgeRealHalfDC_apply, J.apply_apply, J.apply_apply,
      map_neg, map_neg]
    ring
  · change 0 ≤ (dWedgeRealHalfDC u u).1 x ![v, J x v]
    rw [dWedgeRealHalfDC_apply, J.apply_apply, map_neg]
    have hsq : -(2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, E) u x v * -mvfderiv 𝓘(ℝ, E) u x v -
        mvfderiv 𝓘(ℝ, E) u x (J x v) * mvfderiv 𝓘(ℝ, E) u x (J x v)) =
      (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, E) u x v ^ 2 + mvfderiv 𝓘(ℝ, E) u x (J x v) ^ 2) := by ring
    rw [hsq]
    positivity

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem roughForm_wedge_eq_mulWedge {k l : ℕ}
    (φ : RoughForm 𝓘(ℝ, E) M ℝ k) (ψ : RoughForm 𝓘(ℝ, E) M ℝ l) (x : M) :
    (φ.wedge ψ) x = mulWedge (φ x) (ψ x) := by
  ext v
  rw [RoughForm.wedge_apply, mulWedge, ContinuousAlternatingMap.pairedWedge_apply]
  rfl

omit [FiniteDimensional ℂ E] in
private theorem smoothTwoForm_wedgeProd_coe_eq_wedgeProdAlg :
    ∀ {k : ℕ} (τ : Fin k → SmoothTwoForm 𝓘(ℝ, E) M) (x : M),
      (SmoothTwoForm.wedgeProd τ).1 x = wedgeProdAlg (fun i ↦ (τ i).1 x)
  | 0, _, x => by ext v; simp [SmoothTwoForm.wedgeProd, wedgeProdAlg]
  | k + 1, τ, x => by
    rw [SmoothTwoForm.wedgeProd_succ, SmoothForm.coe_wedge, roughForm_wedge_eq_mulWedge,
      smoothTwoForm_wedgeProd_coe_eq_wedgeProdAlg (Fin.init τ) x]
    rfl

/-- **Pointwise mixed wedge positivity** on a Kähler manifold: the wedge product of `n` nonnegative
`(1,1)`-forms evaluates nonnegatively on every positively oriented tangent basis. -/
theorem wedgeProd_apply_nonneg_of_isNonneg {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (τ : Fin n → SmoothTwoForm 𝓘(ℝ, E) M)
    (hτ : ∀ i, (τ i).IsNonneg) (x : M)
    (c : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hc : c.orientation =
      ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))).orientationAt x) :
    0 ≤ (SmoothTwoForm.wedgeProd τ).1 x c := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have hnR : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  have hfinC : Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = n := by
    have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) =
        2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) := by
      simpa [Complex.finrank_real_complex] using
        (Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)).symm
    omega
  let bC : Module.Basis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    Module.finBasisOfFinrankEq ℂ (TangentSpace 𝓘(ℝ, E) x) hfinC
  let b₀ : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    bC.complexToReal.reindex (complexRealIndexEquiv n)
  -- `b₀` is positively oriented for `complexManifoldOrientation`.
  have hb₀_orient : b₀.orientation =
      ((complexManifoldOrientation E M).reindex
        (finCongr (congrArg (2 * ·) hn))).orientationAt x := by
    -- Compare `b₀` with the standard complex basis `cE` of `E = TangentSpace 𝓘(ℝ, E) x`.
    let cE : Module.Basis (Fin n) ℂ E := Module.finBasisOfFinrankEq ℂ E hn
    let bE : Module.Basis (Fin (2 * n)) ℝ E := cE.complexToReal.reindex (complexRealIndexEquiv n)
    have hbE_orient : bE.orientation =
        ((complexManifoldOrientation E M).reindex
          (finCongr (congrArg (2 * ·) hn))).orientationAt x := by
      rw [Manifold.Orientation.orientationAt_reindex,
        orientationAt_complexManifoldOrientation_eq_complexOrientation,
        Module.Basis.orientation_reindex]
      exact cE.complexOrientation_eq_reindex hn.symm
    rw [← hbE_orient]
    -- The `ℂ`-scalar action on `kahlerTangentInnerProductSpace` agrees with `ofComplexManifold`,
    -- which equals `Complex.I • _` on `E`.
    let castE : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] E :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hsmul_eq : ∀ (a : ℂ) (v : TangentSpace 𝓘(ℝ, E) x),
        castE (a • v) = a • castE v := fun a v ↦ by
      have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
        rw [Complex.real_smul, Complex.real_smul, mul_one]
        exact (Complex.re_add_im a).symm
      have hJ : castE (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
          Complex.I • castE v :=
        SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x (castE v)
      calc castE (a • v)
          = castE ((a.re • (1 : ℂ) + a.im • Complex.I) • v) := by rw [← ha]
        _ = castE (a.re • v + a.im • (Complex.I • v)) := by
            rw [add_smul, smul_assoc, smul_assoc, one_smul]
        _ = a.re • castE v + a.im • castE (Complex.I • v) := by
            rw [map_add, map_smul, map_smul]
        _ = a.re • castE v + a.im • (Complex.I • castE v) := by
            rw [kahlerTangentInnerProductSpace_I_smul hσ x v, hJ]
        _ = (a.re • (1 : ℂ) + a.im • Complex.I) • castE v := by
            rw [add_smul, smul_assoc, smul_assoc, one_smul]
        _ = a • castE v := by rw [← ha]
    -- Hence `bC` is a `ℂ`-basis for the standard `ℂ`-module structure on `E` as well.
    let e_id : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℂ] E :=
      { toFun := castE
        invFun := castE.symm
        left_inv := castE.left_inv
        right_inv := castE.right_inv
        map_add' := castE.map_add
        map_smul' := fun a v ↦ hsmul_eq a v }
    let b₀E : Module.Basis (Fin (2 * n)) ℝ E := b₀
    have hb₀_eq : b₀E = (bC.map e_id).complexToReal.reindex (complexRealIndexEquiv n) := by
      ext r
      change castE (b₀ r) = _
      simp only [b₀, Module.Basis.reindex_apply]
      rcases (complexRealIndexEquiv n).symm r with ⟨p1, p2⟩
      simp only [Module.Basis.complexToReal_apply, Module.Basis.map_apply]
      exact hsmul_eq (Complex.basisOneI p2) (bC p1)
    change b₀E.orientation = bE.orientation
    rw [hb₀_eq, Module.Basis.orientation_reindex, Module.Basis.orientation_reindex,
      (bC.map e_id).complexOrientation_eq_reindex hn.symm, cE.complexOrientation_eq_reindex hn.symm]
  have hdet_pos : 0 < b₀.det c :=
    (b₀.orientation_eq_iff_det_pos c).mp (hb₀_orient.trans hc.symm)
  rw [ContinuousAlternatingMap.apply_eq_det_mul _ b₀ c]
  refine mul_nonneg hdet_pos.le ?_
  rw [smoothTwoForm_wedgeProd_coe_eq_wedgeProdAlg]
  refine wedgeProdAlg_nonneg hfinC bC (fun i ↦ (τ i).1 x) (fun i u v ↦ ?_) (fun i v ↦ ?_)
  · rw [kahlerTangentInnerProductSpace_I_smul hσ x u, kahlerTangentInnerProductSpace_I_smul hσ x v]
    have e := SmoothTwoForm.invariant_iff.mp (hτ i).1 x u v
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply] at e
    exact e
  · rw [kahlerTangentInnerProductSpace_I_smul hσ x v]
    exact (hτ i).2 x v

/-- **Integral mixed wedge positivity**: the top-form integral of a wedge product of `n`
nonnegative `(1,1)`-forms on a Kähler manifold of complex dimension `n ≥ 1` is nonnegative. -/
theorem integralTopForm_wedgeProd_nonneg {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (τ : Fin n → SmoothTwoForm 𝓘(ℝ, E) M) (hτ : ∀ i, (τ i).IsNonneg) :
    0 ≤ integralTopForm
      ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (SmoothTwoForm.wedgeProd τ).1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : NeZero (2 * n) := ⟨by omega⟩
  exact integralTopForm_nonneg _ fun x c hc ↦
    wedgeProd_apply_nonneg_of_isNonneg hσ hn τ hτ x c hc

/-- **Pointwise gradient identity**: for `u ∈ C^∞(M, ℝ)` and a Kähler form `σ` in complex dimension
`n ≥ 1`, `(du ∧ realHalfDC E u) ∧ σ^{n-1} = (((n - 1)! / 2) * ‖∇_σ u‖^2) • (σ^n / n!)`. -/
theorem du_wedge_realHalfDC_wedge_pow_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
    (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 2 + 2 * (n - 1) = 2 * n)
      (SmoothForm.wedge (dWedgeRealHalfDC u u) (σ.wedgePow (n - 1)))).1 x =
      (((n - 1).factorial / 2 : ℝ) * ‖Manifold.mgradient 𝓘(ℝ, E) u x‖ ^ 2) •
        (σ.volumeForm n).1 x := by
  dsimp only
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have hnR : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  have hfinC : Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = n := by
    have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) =
        2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) := by
      simpa [Complex.finrank_real_complex] using
        (Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)).symm
    omega
  set g := Manifold.mgradient 𝓘(ℝ, E) u x
  -- If `g = 0`, then `du_x = 0` and both sides vanish.
  by_cases hg : g = 0
  · have hdu : mvfderiv 𝓘(ℝ, E) u x = 0 := Manifold.mgradient_eq_zero_iff.mp hg
    have hdW : (dWedgeRealHalfDC u u).1 x = 0 := by
      ext v
      have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
      rw [hv, dWedgeRealHalfDC_apply, hdu]
      simp
    rw [hg, norm_zero, sq, mul_zero, mul_zero, zero_smul]
    ext v
    rw [SmoothForm.cast_apply, SmoothForm.coe_wedge, roughForm_wedge_eq_mulWedge, hdW,
      mulWedge, ContinuousAlternatingMap.pairedWedge_zero_left]
    rfl
  · -- Pick a unitary basis `bC` of `T_x M` with `bC 0 = ‖g‖⁻¹ • g`.
    have hg_norm : 0 < ‖g‖ := norm_pos_iff.mpr hg
    let e0 : TangentSpace 𝓘(ℝ, E) x := (‖g‖⁻¹ : ℝ) • g
    have he0_norm : ‖e0‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_norm.le),
        inv_mul_cancel₀ hg_norm.ne']
    have horth_singleton : Orthonormal ℂ
        (Subtype.val : ({e0} : Set (TangentSpace 𝓘(ℝ, E) x)) → TangentSpace 𝓘(ℝ, E) x) := by
      rw [orthonormal_iff_ite]
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Set.mem_singleton_iff] at ha hb
      subst ha; subst hb
      simp only [↓reduceIte]
      apply Complex.ext
      · rw [kahlerTangentInnerProductSpace_re_inner hσ x e0 e0]
        change inner ℝ e0 e0 = 1
        rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
      · simpa using inner_self_im (𝕜 := ℂ) e0
    obtain ⟨w, b0, hw_sub, hb0_eq⟩ := horth_singleton.exists_orthonormalBasis_extension
    have he0_mem : e0 ∈ w := hw_sub (Set.mem_singleton e0)
    have hcard_w : Fintype.card w = n := by
      rw [← hfinC, ← Module.finrank_eq_card_basis b0.toBasis]
    let eIdx0 : w ≃ Fin n :=
      (Fintype.equivFinOfCardEq hcard_w).trans
        (Equiv.swap (Fintype.equivFinOfCardEq hcard_w ⟨e0, he0_mem⟩) ⟨0, hn0⟩)
    let bC : OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x) := b0.reindex eIdx0
    have hbC0 : bC ⟨0, hn0⟩ = e0 := by
      have hsymm : eIdx0.symm ⟨0, hn0⟩ = ⟨e0, he0_mem⟩ := by
        apply eIdx0.injective
        simp [eIdx0]
      rw [OrthonormalBasis.reindex_apply, hsymm, hb0_eq]
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    -- Build the interleaved real basis `(bC 0, J(bC 0), bC 1, J(bC 1), ...)`
    let vPair : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x := fun p ↦
      match p.2 with
      | 0 => bC p.1
      | 1 => J x (bC p.1)
    have hb_re (i j : Fin n) : (inner ℂ (bC i) (bC j)).re = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst h; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, bC.orthonormal.1 i]; norm_num
      · rw [ite_eq_right h, bC.orthonormal.2 h]; simp
    have hb_im (i j : Fin n) : (inner ℂ (bC i) (Complex.I • bC j)).re = 0 := by
      rw [inner_smul_right]; by_cases h : i = j
      · subst h; rw [inner_self_eq_norm_sq_to_K, bC.orthonormal.1 i]; norm_num
      · rw [bC.orthonormal.2 h]; simp
    have hinner_00 (i j : Fin n) :
        hσ.toContMDiffRiemannianMetric.inner x (bC i) (bC j) = if i = j then 1 else 0 := by
      rw [← kahlerTangentInnerProductSpace_re_inner hσ x, hb_re]
    have hinner_01 (i j : Fin n) :
        hσ.toContMDiffRiemannianMetric.inner x (bC i) (J x (bC j)) = 0 := by
      rw [← kahlerTangentInnerProductSpace_re_inner hσ x,
        ← kahlerTangentInnerProductSpace_I_smul hσ x, hb_im]
    have hinner_11 (i j : Fin n) :
        hσ.toContMDiffRiemannianMetric.inner x (J x (bC i)) (J x (bC j)) =
          if i = j then 1 else 0 := by
      rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ,
        SmoothTwoForm.invariant_iff.mp hσ.invariant x (bC i) _,
        ← SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ, hinner_00]
    have horthPair : Orthonormal ℝ vPair := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, a⟩ ⟨j, b⟩
      fin_cases a <;> fin_cases b
      · simp only [Fin.mk_zero, Fin.isValue, vPair, Prod.mk.injEq, and_true]
        exact hinner_00 i j
      · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, vPair, Prod.mk.injEq,
          Fin.zero_ne_one, and_false, ↓reduceIte]
        exact hinner_01 i j
      · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, vPair, Prod.mk.injEq,
          Fin.zero_ne_one.symm, and_false, ↓reduceIte]
        change hσ.toContMDiffRiemannianMetric.inner x (J x (bC i)) (bC j) = 0
        rw [← kahlerTangentInnerProductSpace_re_inner hσ x,
          ← kahlerTangentInnerProductSpace_I_smul hσ x, ← inner_conj_symm, Complex.conj_re, hb_im]
      · simp only [Fin.mk_one, Fin.isValue, vPair, Prod.mk.injEq, and_true]
        exact hinner_11 i j
    have hcard : Fintype.card (Fin n × Fin 2) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
      simp [hnR, mul_comm]
    have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vPair) :=
      (Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card horthPair.linearIndependent).trans hcard)).ge
    let bPair : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      Module.Basis.mk horthPair.linearIndependent hspan
    have hbPair_apply (p : Fin n × Fin 2) : bPair p = vPair p := by simp [bPair]
    have hDarboux : (hσ.isNondegenerate.symplecticFormAt x).IsDarbouxBasis bPair := by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hbPair_apply, hbPair_apply]
        change σ.eval₂ x (bC i) (bC j) = 0
        have h4 : σ.eval₂ x (bC i) (bC j) =
            -hσ.toContMDiffRiemannianMetric.inner x (bC i) (J x (bC j)) := by
          rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ, J.apply_apply,
            SmoothBundleForm.eval₂_neg_right, neg_neg]
        rw [h4, hinner_01, neg_zero]
      · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hbPair_apply, hbPair_apply]
        change σ.eval₂ x (J x (bC i)) (J x (bC j)) = 0
        rw [SmoothTwoForm.invariant_iff.mp hσ.invariant x (bC i) (bC j)]
        have h4 : σ.eval₂ x (bC i) (bC j) =
            -hσ.toContMDiffRiemannianMetric.inner x (bC i) (J x (bC j)) := by
          rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ, J.apply_apply,
            SmoothBundleForm.eval₂_neg_right, neg_neg]
        rw [h4, hinner_01, neg_zero]
      · rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hbPair_apply, hbPair_apply]
        change σ.eval₂ x (bC i) (J x (bC j)) = if i = j then 1 else 0
        rw [← SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ]
        exact hinner_00 i j
    let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
    let bR : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) := bPair.reindex eIdx
    -- Evaluate both sides on `bR` and use `apply_eq_det_mul`.
    have hvol_bR : (σ.volumeForm n).1 x bR = 1 :=
      hσ.isNondegenerate.volumeForm_apply_reindex hDarboux
    have hg_eq : g = ‖g‖ • bC ⟨0, hn0⟩ := by
      rw [hbC0]; simp [e0, smul_smul, hg_norm.ne']
    have hdu_apply (v : TangentSpace 𝓘(ℝ, E) x) :
        mvfderiv 𝓘(ℝ, E) u x v = ‖g‖ * hσ.toContMDiffRiemannianMetric.inner x (bC ⟨0, hn0⟩) v := by
      rw [← Manifold.inner_mgradient (I := 𝓘(ℝ, E)) (f := u) (x := x) v]
      have hmg : Manifold.mgradient 𝓘(ℝ, E) u x = ‖g‖ • bC ⟨0, hn0⟩ := hg_eq
      rw [hmg]
      change inner ℝ (‖g‖ • bC ⟨0, hn0⟩) v = _
      rw [real_inner_smul_left]
      rfl
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    have hsub_eq : m + 1 - 1 = m := by omega
    let bTail : Fin m × Fin 2 → TangentSpace 𝓘(ℝ, E) x := fun p ↦ vPair (p.1.succ, p.2)
    let wTail : Fin (2 * m) → TangentSpace 𝓘(ℝ, E) x :=
      fun r ↦ bTail (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r))
    have hkill_du : ∀ r : Fin (2 * m), mvfderiv 𝓘(ℝ, E) u x (wTail r) = 0 := fun r ↦ by
      rw [hdu_apply]
      dsimp only [wTail, bTail]
      rcases finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r) with ⟨j, a⟩
      fin_cases a
      · change ‖g‖ * hσ.toContMDiffRiemannianMetric.inner x (bC 0) (bC j.succ) = 0
        rw [hinner_00, ite_eq_right (Fin.succ_ne_zero j).symm, mul_zero]
      · change ‖g‖ * hσ.toContMDiffRiemannianMetric.inner x (bC 0) (J x (bC j.succ)) = 0
        rw [hinner_01, mul_zero]
    have hkill_dCu : ∀ r : Fin (2 * m), (realHalfDC E u).1 x ![wTail r] = 0 := fun r ↦ by
      rw [realHalfDC_apply, hdu_apply]
      dsimp only [wTail, bTail]
      rcases finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r) with ⟨j, a⟩
      fin_cases a
      · change -(2⁻¹ : ℝ) *
            (‖g‖ * hσ.toContMDiffRiemannianMetric.inner x (bC 0) (J x (bC j.succ))) = 0
        rw [hinner_01, mul_zero, mul_zero]
      · change -(2⁻¹ : ℝ) *
            (‖g‖ * hσ.toContMDiffRiemannianMetric.inner x (bC 0) (J x (J x (bC j.succ)))) = 0
        rw [J.apply_apply]
        change -(2⁻¹ : ℝ) * (‖g‖ * inner ℝ (bC 0) (-(bC j.succ))) = 0
        rw [inner_neg_right]
        change -(2⁻¹ : ℝ) * (‖g‖ * -hσ.toContMDiffRiemannianMetric.inner x (bC 0) (bC j.succ)) = 0
        rw [hinner_00, ite_eq_right (Fin.succ_ne_zero j).symm, neg_zero, mul_zero, mul_zero]
    have hσ_tail : (σ.1 x).wedgePow m wTail = m.factorial := by
      refine ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv (σ.1 x) bTail
        (fun i j ↦ ?_) (fun i j ↦ ?_)
      · rw [← SmoothBundleForm.eval₂_apply]
        change σ.eval₂ x (bC i.succ) (bC j.succ) = 0
        have h4 : σ.eval₂ x (bC i.succ) (bC j.succ) =
            -hσ.toContMDiffRiemannianMetric.inner x (bC i.succ) (J x (bC j.succ)) := by
          rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ, J.apply_apply,
            SmoothBundleForm.eval₂_neg_right, neg_neg]
        rw [h4, hinner_01, neg_zero]
      · rw [← SmoothBundleForm.eval₂_apply]
        change σ.eval₂ x (bC i.succ) (J x (bC j.succ)) = if i = j then 1 else 0
        rw [← SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hσ, hinner_00]
        simp [Fin.succ_inj]
    have hbR_vec :
        (bR : Fin (2 * (m + 1)) → TangentSpace 𝓘(ℝ, E) x) ∘
            Fin.cast (by omega : 2 + 2 * (m + 1 - 1) = 2 * (m + 1)) =
          Matrix.vecCons (bC 0) (Matrix.vecCons (J x (bC 0)) wTail) ∘
            Fin.cast (by omega : 1 + 1 + 2 * m = 2 * m + 1 + 1) := by
      funext r
      rcases r with ⟨r, hr⟩
      have hval_r : bR ⟨r, by omega⟩ = vPair (finProdFinEquiv.symm ⟨r, by omega⟩) := by
        simp [bR, eIdx, hbPair_apply]
      cases r with
      | zero =>
        change bR ⟨0, by omega⟩ = bC 0
        rw [hval_r]
        have h0 : finProdFinEquiv.symm (⟨0, by omega⟩ : Fin ((m + 1) * 2)) = (0, 0) :=
          finProdFinEquiv.injective (Fin.ext (by simp [finProdFinEquiv]))
        rw [h0]
      | succ r =>
        cases r with
        | zero =>
          change bR ⟨1, by omega⟩ = J x (bC 0)
          rw [hval_r]
          have h1 : finProdFinEquiv.symm (⟨1, by omega⟩ : Fin ((m + 1) * 2)) = (0, 1) :=
            finProdFinEquiv.injective (Fin.ext (by simp [finProdFinEquiv]))
          rw [h1]
        | succ s =>
          change bR ⟨s + 2, by omega⟩ = wTail ⟨s, by omega⟩
          rw [hval_r]
          have hs : finProdFinEquiv.symm (⟨s + 2, by omega⟩ : Fin ((m + 1) * 2)) =
              ((finProdFinEquiv.symm (⟨s, by omega⟩ : Fin (m * 2))).1.succ,
                (finProdFinEquiv.symm (⟨s, by omega⟩ : Fin (m * 2))).2) := by
            apply finProdFinEquiv.injective
            rw [Equiv.apply_symm_apply]
            apply Fin.ext
            have h := congrArg Fin.val
              (finProdFinEquiv.apply_symm_apply (⟨s, by omega⟩ : Fin (m * 2)))
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_succ] at h ⊢
            omega
          rw [hs]; rfl
    have hlhs_bR :
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * (m + 1 - 1) = 2 * (m + 1))
          (SmoothForm.wedge (dWedgeRealHalfDC u u) (σ.wedgePow (m + 1 - 1)))).1 x bR =
        (((m + 1 - 1).factorial / 2 : ℝ) * ‖g‖ ^ 2) * (σ.volumeForm (m + 1)).1 x bR := by
      rw [hvol_bR, mul_one, SmoothForm.cast_apply, SmoothForm.coe_wedge,
        roughForm_wedge_eq_mulWedge, dWedgeRealHalfDC, SmoothForm.coe_wedge,
        roughForm_wedge_eq_mulWedge]
      rw [hbR_vec, wedge_two_oneForms_apply_vecCons_vecCons]
      · rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
          ContinuousAlternatingMap.ofSubsingleton_apply_apply,
          ContinuousAlternatingMap.ofSubsingleton_apply_apply,
          realHalfDC_apply, realHalfDC_apply, J.apply_apply, map_neg,
          SmoothForm.wedgePow_apply]
        have hσ_tail' : ((σ.1 x).wedgePow (m + 1 - 1)) wTail = m.factorial := hσ_tail
        simp only [Matrix.cons_val_zero, hsub_eq, hσ_tail']
        rw [hdu_apply (bC 0), hdu_apply (J x (bC 0)), hinner_00, hinner_01]
        have h0eq : (⟨0, hn0⟩ : Fin (m + 1)) = 0 := rfl
        rw [h0eq, ite_eq_left rfl]
        ring
      · intro r
        rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
          ContinuousAlternatingMap.ofSubsingleton_apply_apply]
        simpa using hkill_du r
      · exact hkill_dCu
    ext v
    rw [ContinuousAlternatingMap.apply_eq_det_mul _ bR v,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.apply_eq_det_mul ((σ.volumeForm (m + 1)).1 x) bR v,
      hlhs_bR]
    ring

/-- **Integral gradient identity** on a compact Kähler manifold. -/
theorem integralTopForm_du_wedge_realHalfDC_wedge_pow [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
    integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * (n - 1) = 2 * n)
          (SmoothForm.wedge (dWedgeRealHalfDC u u) (σ.wedgePow (n - 1)))).1 =
      ((n - 1).factorial / 2 : ℝ) *
        ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) u x‖ ^ 2 ∂hσ.kahlerVolMeasure := by
  dsimp only
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let gσ := hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨gσ.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContinuousRiemannianBundle gσ
  have hcont : Continuous fun x : M ↦ ‖Manifold.mgradient 𝓘(ℝ, E) u x‖ ^ 2 :=
    (Manifold.continuous_norm_mgradient (u.contMDiff.of_le (by simp))).pow 2
  have hint := hσ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0 hcont
  rw [hint, ← integralTopForm_smul]
  congr 1
  funext x
  rw [du_wedge_realHalfDC_wedge_pow_apply hσ hn hn0 u x]
  simp only [Pi.smul_apply, smul_smul]

end ManifoldPositivity


end TauCeti
end
