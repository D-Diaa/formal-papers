/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.LinearAlgebra.Matrix.CofactorMinor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Rectangular Fréchet Jacobian, Piola Identity, and Null-Lagrangian Minors

This module develops the rectangular $n \times m$ Fréchet Jacobian
$(D\varphi(x))_{i\alpha} = \partial_{x_i}\varphi^\alpha(x)$ of smooth vector fields
$\varphi : (\mathrm{Fin}\,n \to \mathbb{R}) \to (\mathrm{Fin}\,m \to \mathbb{R})$, the row-wise
divergence-free Piola identity for cofactors of $A + D\varphi(x)$, and the null-Lagrangian
invariance of arbitrary $s \times s$ submatrix determinants under compactly supported smooth
variations.

## Main declarations

- `Matrix.frobJacobian`, `Matrix.frobJacobian_def`, `Matrix.frobJacobian_apply`,
  `Matrix.frobJacobian_const`, `Matrix.frobJacobian_zero`, `Matrix.frobJacobian_add`,
  `Matrix.frobJacobian_smul`, `Matrix.frobJacobian_eq_zero_of_notMem_tsupport`,
  `Matrix.frobJacobian_vecMulVec`, `Matrix.frobJacobian_continuous`,
  `Matrix.frobJacobian_hasCompactSupport`: rectangular $n \times m$ Fréchet Jacobian and its
  basic algebraic, support, and regularity API.
- `Matrix.integral_frobJacobian_eq_zero`: zero-mean divergence identity
  $\int_{\mathbb{R}^n} D\varphi(x)\,\mathrm{d}x = 0$ for compactly supported $C^1$ vector fields.
- `Matrix.integral_submatrix_det_add_frobJacobian_sub_det`,
  `Matrix.setIntegral_submatrix_det_add_frobJacobian`,
  `Matrix.integral_det_add_frobJacobian_sub_det`, `Matrix.setIntegral_det_add_frobJacobian`:
  null-Lagrangian invariance of all $s \times s$ submatrix determinants and full $n \times n$
  determinants over $\mathbb{R}^n$ and over bounded open sets $D \subset \mathbb{R}^n$.
-/

public section

namespace Matrix

open MeasureTheory Filter Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

/-! ### Rectangular Fréchet Jacobian and coordinate calculus -/

section RectangularJacobian

/-- The rectangular $n \times m$ Fréchet Jacobian matrix
$(D\varphi(x))_{i\alpha} = \partial_{x_i} \varphi^\alpha(x)$ of a map
$\varphi : (\mathrm{Fin}\,n \to \mathbb{R}) \to (\mathrm{Fin}\,m \to \mathbb{R})$. -/
@[expose] noncomputable def frobJacobian {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i α ↦ fderiv ℝ φ x (Pi.single i 1) α

/-- Definitional formula for `Matrix.frobJacobian`. -/
lemma frobJacobian_def {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    frobJacobian φ x = Matrix.of fun i α ↦ fderiv ℝ φ x (Pi.single i 1) α := rfl

/-- Entrywise evaluation of `Matrix.frobJacobian`. -/
@[simp, grind =] lemma frobJacobian_apply {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (i : Fin n) (α : Fin m) :
    frobJacobian φ x i α = fderiv ℝ φ x (Pi.single i 1) α := rfl

/-- `Matrix.frobJacobian` vanishes on constant maps. -/
@[simp] lemma frobJacobian_const {n m : ℕ} (c : Fin m → ℝ) (x : Fin n → ℝ) :
    frobJacobian (fun _ : Fin n → ℝ ↦ c) x = 0 := by ext i α; simp

/-- `Matrix.frobJacobian` vanishes on the zero map. -/
@[simp, grind =] lemma frobJacobian_zero {n m : ℕ} (x : Fin n → ℝ) :
    frobJacobian (0 : (Fin n → ℝ) → (Fin m → ℝ)) x = 0 := frobJacobian_const 0 x

/-- Additivity of `Matrix.frobJacobian` for maps differentiable at $x$. -/
lemma frobJacobian_add {n m : ℕ} {φ ψ : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    frobJacobian (φ + ψ) x = frobJacobian φ x + frobJacobian ψ x := by
  ext i α
  simp only [frobJacobian_apply, Matrix.add_apply]
  rw [fderiv_add hφ hψ]
  rfl

/-- Scalar homogeneity of `Matrix.frobJacobian` for a map differentiable at $x$. -/
lemma frobJacobian_smul {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ} (c : ℝ)
    (hφ : DifferentiableAt ℝ φ x) :
    frobJacobian (c • φ) x = c • frobJacobian φ x := by
  ext i α
  simp only [frobJacobian_apply, Matrix.smul_apply, smul_eq_mul]
  rw [fderiv_const_smul hφ]
  rfl

/-- Outside `tsupport φ`, `Matrix.frobJacobian φ` vanishes identically. -/
lemma frobJacobian_eq_zero_of_notMem_tsupport {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} (hx : x ∉ tsupport φ) : frobJacobian φ x = 0 := by
  ext i α
  rw [frobJacobian_apply,
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)]
  simp

/-- Rank-one outer-product formula for the Jacobian of a scalar-modulated vector field
$y \mapsto f(y) a$. -/
lemma frobJacobian_vecMulVec {n m : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (a : Fin m → ℝ) :
    frobJacobian (fun y ↦ f y • a) x =
      Matrix.vecMulVec (fun i ↦ fderiv ℝ f x (Pi.single i 1)) a := by
  have hcomp : HasFDerivAt (fun y ↦ f y • a)
      ((ContinuousLinearMap.toSpanSingleton ℝ a).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.toSpanSingleton ℝ a).hasFDerivAt.comp x hf.hasFDerivAt
  ext i α
  rw [frobJacobian_apply, hcomp.fderiv]
  simp [Matrix.vecMulVec_apply]

/-- Continuity of `Matrix.frobJacobian φ` for a $C^1$ vector field `φ`. -/
lemma frobJacobian_continuous {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    (hφ : ContDiff ℝ 1 φ) : Continuous (frobJacobian φ) := by
  refine continuous_matrix fun i α ↦ ?_
  have hfd : Continuous (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (continuous_apply α).comp hfd

/-- Compactness of the support of `Matrix.frobJacobian φ` when `φ` has compact support. -/
lemma frobJacobian_hasCompactSupport {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    (hsupp : HasCompactSupport φ) : HasCompactSupport (frobJacobian φ) :=
  HasCompactSupport.of_support_subset_isCompact hsupp fun _ hx ↦
    by_contra fun hnot ↦ hx (frobJacobian_eq_zero_of_notMem_tsupport hnot)

private noncomputable def partialDerivVec {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : Fin n) (g : (Fin n → ℝ) → E) (x : Fin n → ℝ) : E :=
  fderiv ℝ g x (Pi.single k 1)

private lemma partialDerivVec_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin n) (g : (Fin n → ℝ) → E) (x : Fin n → ℝ) :
    partialDerivVec k g x = fderiv ℝ g x (Pi.single k 1) := rfl

private lemma partialDerivVec_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (k : Fin n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDerivVec k (fun y ↦ f y * g y) x =
      partialDerivVec k f x * g x + f x * partialDerivVec k g x := by
  simp only [partialDerivVec, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partialDerivVec_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin n → ℝ) → E} {x : Fin n → ℝ} (k : Fin n) (c : ℝ) (hg : DifferentiableAt ℝ g x) :
    partialDerivVec k (fun y ↦ c • g y) x = c • partialDerivVec k g x := by
  simp [partialDerivVec, fderiv_fun_const_smul hg]

private lemma partialDerivVec_comp_linearMap {n : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {g : (Fin n → ℝ) → E} {x : Fin n → ℝ} (k : Fin n) (hg : DifferentiableAt ℝ g x) :
    partialDerivVec k (fun y ↦ L (g y)) x = L (partialDerivVec k g x) := by
  have hcomp : HasFDerivAt (fun y ↦ L (g y)) (L.comp (fderiv ℝ g x)) x :=
    L.hasFDerivAt.comp x hg.hasFDerivAt
  rw [partialDerivVec, hcomp.fderiv, ContinuousLinearMap.comp_apply, partialDerivVec]

private lemma frobJacobian_apply_eq_partialDerivVec {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} (hφ : DifferentiableAt ℝ φ x) (i : Fin n) (α : Fin m) :
    frobJacobian φ x i α = partialDerivVec i (fun y ↦ φ y α) x := by
  simpa only [frobJacobian_apply, partialDerivVec, ContinuousLinearMap.proj_apply] using
    (partialDerivVec_comp_linearMap (ContinuousLinearMap.proj (R := ℝ) α) i hφ).symm

private lemma integrable_partialDerivVec_of_c1 {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport u) (k : Fin n) : Integrable (partialDerivVec k u) volume :=
  ((show partialDerivVec k u = fun x ↦ fderiv ℝ u x (Pi.single k 1) from rfl) ▸
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp fun _ hx ↦ by_contra fun hnot ↦ hx <| by
      rw [partialDerivVec_def,
        image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_fderiv_subset ℝ h)]
      simp)

private lemma hasDerivAt_insertNth {m' : ℕ} (k : Fin (m' + 1)) (z : Fin m' → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ k.insertNth (α := fun _ ↦ ℝ) s z)
      (Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ)) t := by
  have heq : (fun s : ℝ ↦ k.insertNth (α := fun _ ↦ ℝ) s z) =
      fun s : ℝ ↦ k.insertNth (α := fun _ ↦ ℝ) 0 z + s • Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) := by
    ext s i
    by_cases hi : i = k
    · subst hi; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [Fin.succAbove_ne]
  rw [heq]
  simpa only [one_smul] using
    ((hasDerivAt_id' t).smul_const (Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ))).const_add _

private lemma integral_partialDerivVec_eq_zero {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport u) (k : Fin n) : ∫ x, partialDerivVec k u x = 0 := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m' =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) k
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) k
    have hi {g : (Fin (m' + 1) → ℝ) → ℝ} (hg : Integrable g volume) :
        Integrable (fun p : ℝ × (Fin m' → ℝ) ↦ g (e.symm p)) (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
    have hup := hi (hu.continuous.integrable_of_hasCompactSupport hsupp)
    have hdup := hi (integrable_partialDerivVec_of_c1 hu hsupp k)
    rw [← hmp.symm.integral_comp' (g := partialDerivVec k u), integral_prod_symm _ hdup]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hup.prod_left_ae, hdup.prod_left_ae] with z huz hduz
    exact integral_eq_zero_of_hasDerivAt_of_integrable (fun t ↦ by
      rw [partialDerivVec_def]
      exact ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_insertNth k z t)) hduz huz

/-- Zero-mean Jacobian identity: $\int_{\mathbb{R}^n} D\varphi(x)\,\mathrm{d}x = 0$ for every
compactly supported $C^1$ vector field $\varphi : (\mathrm{Fin}\,n \to \mathbb{R}) \to
(\mathrm{Fin}\,m \to \mathbb{R})$. -/
theorem integral_frobJacobian_eq_zero {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) : ∫ x, frobJacobian φ x = 0 := by
  ext i α
  let evalCLM : Matrix (Fin n) (Fin m) ℝ →L[ℝ] ℝ :=
    ({ toFun := fun A ↦ A i α
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hint := (frobJacobian_continuous hφ).integrable_of_hasCompactSupport (μ := volume)
    (frobJacobian_hasCompactSupport hsupp)
  have h1 : evalCLM (∫ x, frobJacobian φ x) = ∫ x, evalCLM (frobJacobian φ x) :=
    (evalCLM.integral_comp_comm hint).symm
  have h2 : ∫ x, frobJacobian φ x i α = 0 := by
    rw [show (fun x ↦ frobJacobian φ x i α) = partialDerivVec i (fun x ↦ φ x α) from
      funext fun x ↦ frobJacobian_apply_eq_partialDerivVec
        ((hφ.differentiable one_ne_zero) x) i α]
    exact integral_partialDerivVec_eq_zero
      (by change ContDiff ℝ 1 (fun x ↦ (ContinuousLinearMap.proj (R := ℝ) α) (φ x))
          exact (ContinuousLinearMap.proj (R := ℝ) α).contDiff.comp hφ)
      (hsupp.comp_left (g := fun v : Fin m → ℝ ↦ v α) rfl) i
  exact h1.trans h2

end RectangularJacobian

/-! ### Piola cofactor identity and null-Lagrangian invariance of minors -/

section NullLagrangianMinors

private noncomputable def matrixOfCLM (a b : ℕ) :
    (Fin a → Fin b → ℝ) →L[ℝ] Matrix (Fin a) (Fin b) ℝ :=
  ({ toFun := fun f ↦ Matrix.of f
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    (Fin a → Fin b → ℝ) →ₗ[ℝ] Matrix (Fin a) (Fin b) ℝ).toContinuousLinearMap

private lemma contDiff_of_matrix_entry {n a b : ℕ} {M : (Fin n → ℝ) → Matrix (Fin a) (Fin b) ℝ}
    (hM : ∀ i j, ContDiff ℝ 1 (fun x ↦ M x i j)) : ContDiff ℝ 1 M := by
  have heq : M = fun x ↦ matrixOfCLM a b (fun i j ↦ M x i j) := rfl
  rw [heq]
  exact (matrixOfCLM a b).contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hM i j)

private lemma differentiableAt_of_matrix_entry {n a b : ℕ}
    {M : (Fin n → ℝ) → Matrix (Fin a) (Fin b) ℝ} {x : Fin n → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) : DifferentiableAt ℝ M x := by
  have heq : M = fun y ↦ matrixOfCLM a b (fun i j ↦ M y i j) := rfl
  rw [heq]
  exact (matrixOfCLM a b).differentiableAt.comp x
    (differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ hM i j)

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def predOfSuccAbove {s : ℕ} (j : Fin (s + 1)) (i : Fin s) : Fin s :=
  Classical.choose (Fin.exists_succAbove_eq (j.succAbove_ne i).symm)

private lemma succAbove_predOfSuccAbove {s : ℕ} (j : Fin (s + 1)) (i : Fin s) :
    (j.succAbove i).succAbove (predOfSuccAbove j i) = j :=
  Classical.choose_spec (Fin.exists_succAbove_eq (j.succAbove_ne i).symm)

private noncomputable def shiftRowPerm : {s : ℕ} → Fin s → Fin s → Equiv.Perm (Fin s)
  | 0, i, _ => Fin.elim0 i
  | s' + 1, i, i' =>
    if hlt : i < i' then
      shiftRowPerm ⟨i.1 + 1, by omega⟩ i' * Equiv.swap i ⟨i.1 + 1, by omega⟩
    else if hgt : i' < i then
      shiftRowPerm ⟨i.1 - 1, by omega⟩ i' * Equiv.swap ⟨i.1 - 1, by omega⟩ i
    else 1
termination_by _ i i' => (i.1 - i'.1) + (i'.1 - i.1)
decreasing_by
  all_goals simp_wf; omega

private lemma shiftRowPerm_apply_self {s : ℕ} (i i' : Fin s) :
    shiftRowPerm i i' i = i' := by
  fun_induction shiftRowPerm i i' with
  | case1 i _ => exact Fin.elim0 i
  | case2 s' i i' hlt ih =>
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact ih
  | case3 s' i i' hlt hgt ih =>
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact ih
  | case4 s' i i' hlt hgt =>
    have : i = i' := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    simp [this]

private lemma shiftRowPerm_apply_of_lt {s : ℕ} (i i' a : Fin s) (ha : a < i) (hai' : a < i') :
    shiftRowPerm i i' a = a := by
  fun_induction shiftRowPerm i i' with
  | case1 i _ => exact Fin.elim0 i
  | case2 s' i i' hlt ih =>
    have hne1 : a ≠ i := ha.ne
    have hne2 : a ≠ ⟨i.1 + 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact ih a (Fin.lt_def.mpr (by dsimp; omega)) hai'
  | case3 s' i i' hlt hgt ih =>
    have hne1 : a ≠ ⟨i.1 - 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hne2 : a ≠ i := ha.ne
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact ih a (Fin.lt_def.mpr (by dsimp; omega)) hai'
  | case4 s' i i' hlt hgt => rfl

private lemma shiftRowPerm_apply_of_gt {s : ℕ} (i i' a : Fin s) (ha : i < a) (hai' : i' < a) :
    shiftRowPerm i i' a = a := by
  fun_induction shiftRowPerm i i' with
  | case1 i _ => exact Fin.elim0 i
  | case2 s' i i' hlt ih =>
    have hne1 : a ≠ i := ha.ne'
    have hne2 : a ≠ ⟨i.1 + 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact ih a (Fin.lt_def.mpr (by dsimp; omega)) hai'
  | case3 s' i i' hlt hgt ih =>
    have hne1 : a ≠ ⟨i.1 - 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hne2 : a ≠ i := ha.ne'
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact ih a (Fin.lt_def.mpr (by dsimp; omega)) hai'
  | case4 s' i i' hlt hgt => rfl

private lemma shiftRowPerm_sign {s : ℕ} (i i' : Fin s) :
    Equiv.Perm.sign (shiftRowPerm i i') = (-1 : ℤˣ) ^ ((i.1 - i'.1) + (i'.1 - i.1)) := by
  fun_induction shiftRowPerm i i' with
  | case1 i _ => exact Fin.elim0 i
  | case2 s' i i' hlt ih =>
    have hne : i ≠ ⟨i.1 + 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    rw [map_mul, Equiv.Perm.sign_swap hne, ih]
    have hexp : (i.1 - i'.1) + (i'.1 - i.1) =
        ((i.1 + 1 - i'.1) + (i'.1 - (i.1 + 1))) + 1 := by omega
    simp [hexp, pow_add, mul_comm]
  | case3 s' i i' hlt hgt ih =>
    have hne : (⟨i.1 - 1, by omega⟩ : Fin (s' + 1)) ≠ i := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    rw [map_mul, Equiv.Perm.sign_swap hne, ih]
    have hexp : (i.1 - i'.1) + (i'.1 - i.1) =
        ((i.1 - 1 - i'.1) + (i'.1 - (i.1 - 1))) + 1 := by omega
    simp [hexp, pow_add, mul_comm]
  | case4 s' i i' hlt hgt =>
    have : i = i' := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    simp [this]

private lemma shiftRowPerm_strictMono_off {s : ℕ} (i i' : Fin s) {a b : Fin s}
    (ha : a ≠ i) (hb : b ≠ i) (hab : a < b) :
    shiftRowPerm i i' a < shiftRowPerm i i' b := by
  fun_induction shiftRowPerm i i' with
  | case1 i _ => exact Fin.elim0 i
  | case2 s' i i' hlt ih =>
    let i1 : Fin (s' + 1) := ⟨i.1 + 1, by omega⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hi_fix : shiftRowPerm i1 i' i = i :=
      shiftRowPerm_apply_of_lt i1 i' i (Fin.lt_def.mpr (by dsimp [i1]; omega)) hlt
    by_cases ha1 : a = i1
    · have hb1 : b ≠ i1 := by rw [← ha1]; exact hab.ne'
      rw [ha1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb hb1, hi_fix]
      have hbi1 : i1 < b := ha1 ▸ hab
      by_contra hle
      push Not at hle
      have hle_lt : shiftRowPerm i1 i' b < i1 :=
        lt_of_le_of_lt hle (Fin.lt_def.mpr (by dsimp [i1]; omega))
      have hfix_img : shiftRowPerm i1 i' (shiftRowPerm i1 i' b) = shiftRowPerm i1 i' b := by
        apply shiftRowPerm_apply_of_lt i1 i' _ hle_lt
        exact lt_of_lt_of_le hle_lt (Fin.le_def.mpr (by dsimp [i1]; exact hlt))
      have h_eq : shiftRowPerm i1 i' b = b := (shiftRowPerm i1 i').injective hfix_img
      rw [h_eq] at hle_lt
      exact absurd hle_lt (not_lt_of_gt hbi1)
    · by_cases hb1 : b = i1
      · rw [hb1, Equiv.swap_apply_of_ne_of_ne ha ha1, Equiv.swap_apply_right, hi_fix]
        have hai : a < i := by
          have h1' : a.1 < i.1 + 1 := by
            have h := hab
            rw [hb1] at h
            exact h
          have h2' : a.1 ≠ i.1 := Fin.val_ne_of_ne ha
          omega
        rw [shiftRowPerm_apply_of_lt i1 i' a
          (lt_trans hai (Fin.lt_def.mpr (by dsimp [i1]; omega))) (lt_trans hai hlt)]
        exact hai
      · rw [Equiv.swap_apply_of_ne_of_ne ha ha1, Equiv.swap_apply_of_ne_of_ne hb hb1]
        exact ih ha1 hb1 hab
  | case3 s' i i' hlt hgt ih =>
    let i0 : Fin (s' + 1) := ⟨i.1 - 1, by omega⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hi_fix : shiftRowPerm i0 i' i = i :=
      shiftRowPerm_apply_of_gt i0 i' i (Fin.lt_def.mpr (by dsimp [i0]; omega)) hgt
    by_cases ha0 : a = i0
    · have hb0 : b ≠ i0 := by rw [← ha0]; exact hab.ne'
      rw [ha0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hb, hi_fix]
      have hib : i < b := by
        have h1' : i.1 - 1 < b.1 := by
          have h := hab
          rw [ha0] at h
          exact h
        have h2' : b.1 ≠ i.1 := Fin.val_ne_of_ne hb
        omega
      rw [shiftRowPerm_apply_of_gt i0 i' b
        (lt_trans (Fin.lt_def.mpr (by dsimp [i0]; omega)) hib) (lt_trans hgt hib)]
      exact hib
    · by_cases hb0 : b = i0
      · rw [hb0, Equiv.swap_apply_of_ne_of_ne ha0 ha, Equiv.swap_apply_left, hi_fix]
        have hai0 : a < i0 := hb0 ▸ hab
        by_contra hle
        push Not at hle
        have hgt_img : i0 < shiftRowPerm i0 i' a :=
          lt_of_lt_of_le (Fin.lt_def.mpr (by dsimp [i0]; omega)) hle
        have hfix_img : shiftRowPerm i0 i' (shiftRowPerm i0 i' a) = shiftRowPerm i0 i' a := by
          apply shiftRowPerm_apply_of_gt i0 i' _ hgt_img
          have hi'i0 : i' ≤ i0 := by
            refine Fin.le_def.mpr ?_
            dsimp [i0]
            have hlt_val : i'.1 < i.1 := hgt
            omega
          exact lt_of_le_of_lt hi'i0 hgt_img
        have h_eq : shiftRowPerm i0 i' a = a := (shiftRowPerm i0 i').injective hfix_img
        rw [h_eq] at hgt_img
        exact absurd hgt_img (not_lt_of_gt hai0)
      · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha, Equiv.swap_apply_of_ne_of_ne hb0 hb]
        exact ih ha0 hb0 hab
  | case4 s' i i' hlt hgt =>
    simpa using hab

private lemma succAbove_shiftRowPerm_eq {s : ℕ} (j : Fin (s + 1)) (i : Fin s) {a : Fin s}
    (ha : a ≠ i) :
    let j' := j.succAbove i
    let i' := predOfSuccAbove j i
    j'.succAbove (shiftRowPerm i i' a) = j.succAbove a := by
  intro j' i'
  have hj'i' : j'.succAbove i' = j := succAbove_predOfSuccAbove j i
  let f : {x : Fin s // x ≠ i} ↪o Fin (s + 1) :=
    { toFun := fun x ↦ j'.succAbove (shiftRowPerm i i' x.1)
      inj' := fun x y h ↦ Subtype.ext <|
        (shiftRowPerm i i').injective (j'.succAbove_right_injective h)
      map_rel_iff' := fun {x y} ↦ by
        change j'.succAbove (shiftRowPerm i i' x.1) ≤ j'.succAbove (shiftRowPerm i i' y.1) ↔ x ≤ y
        constructor
        · intro h
          by_contra hle
          push Not at hle
          exact not_le_of_gt (j'.succAbove_lt_succAbove_iff.mpr
            (shiftRowPerm_strictMono_off i i' y.2 x.2 hle)) h
        · intro h
          rcases eq_or_lt_of_le h with rfl | hlt
          · exact le_rfl
          · exact (j'.succAbove_lt_succAbove_iff.mpr
              (shiftRowPerm_strictMono_off i i' x.2 y.2 hlt)).le }
  let g : {x : Fin s // x ≠ i} ↪o Fin (s + 1) :=
    { toFun := fun x ↦ j.succAbove x.1
      inj' := fun x y h ↦ Subtype.ext (j.succAbove_right_injective h)
      map_rel_iff' := fun {x y} ↦ by
        change j.succAbove x.1 ≤ j.succAbove y.1 ↔ x ≤ y
        constructor
        · intro h
          by_contra hle
          push Not at hle
          exact not_le_of_gt (j.succAbove_lt_succAbove_iff.mpr hle) h
        · intro h
          rcases eq_or_lt_of_le h with rfl | hlt
          · exact le_rfl
          · exact (j.succAbove_lt_succAbove_iff.mpr hlt).le }
  have hrange : Set.range f = Set.range g := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      have hne1 : f ⟨x, hx⟩ ≠ j' := j'.succAbove_ne _
      have hne2 : f ⟨x, hx⟩ ≠ j := by
        rw [← hj'i']
        have hne_i' : shiftRowPerm i i' x ≠ i' := by
          conv_rhs => rw [← shiftRowPerm_apply_self i i']
          exact (shiftRowPerm i i').injective.ne hx
        exact j'.succAbove_right_injective.ne hne_i'
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hne2
      refine ⟨⟨z, fun hzi ↦ ?_⟩, hz⟩
      subst hzi
      exact hne1 hz.symm
    · rintro ⟨⟨x, hx⟩, rfl⟩
      have hne1 : g ⟨x, hx⟩ ≠ j := j.succAbove_ne x
      have hne2 : g ⟨x, hx⟩ ≠ j' := j.succAbove_right_injective.ne hx
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hne2
      refine ⟨⟨(shiftRowPerm i i').symm z, fun hzi ↦ ?_⟩, ?_⟩
      · have hz' : z = i' := by
          simpa [shiftRowPerm_apply_self] using congr_arg (shiftRowPerm i i') hzi
        subst hz'
        change j'.succAbove i' = g ⟨x, hx⟩ at hz
        rw [hj'i'] at hz
        exact hne1 hz.symm
      · change j'.succAbove (shiftRowPerm i i' ((shiftRowPerm i i').symm z)) = g ⟨x, hx⟩
        rw [Equiv.apply_symm_apply]
        exact hz
  have hfg : f = g := OrderEmbedding.eq_of_range_eq hrange
  exact congr_arg (fun h : {x : Fin s // x ≠ i} ↪o Fin (s + 1) ↦ h ⟨a, ha⟩) hfg

private lemma piola_pair_sign {s : ℕ} (j : Fin (s + 1)) (i : Fin s) :
    let j' := j.succAbove i
    let i' := predOfSuccAbove j i
    (-1 : ℝ) ^ (j.1 + j'.1 + ((i.1 - i'.1) + (i'.1 - i.1))) = -1 := by
  intro j' i'
  have hj'i' : j'.succAbove i' = j := succAbove_predOfSuccAbove j i
  have hrel : j.1 + j'.1 + ((i.1 - i'.1) + (i'.1 - i.1)) =
      2 * (min j.1 j'.1 + ((i.1 - i'.1) + (i'.1 - i.1))) + 1 := by
    by_cases hlt : i.1 < j.1
    · have hj' : j'.1 = i.1 := by
        simpa using congr_arg Fin.val (Fin.succAbove_of_castSucc_lt j i hlt)
      have hi' : i'.1 = j.1 - 1 := by
        have hnot : ¬ (i'.1 < j'.1) := fun h ↦ by
          have h1 := congr_arg Fin.val (Fin.succAbove_of_castSucc_lt j' i' h)
          rw [hj'i'] at h1; simp at h1; omega
        have hge := congr_arg Fin.val (Fin.succAbove_of_le_castSucc j' i' (not_lt.mp hnot))
        rw [hj'i'] at hge; simp at hge; omega
      omega
    · have hj' : j'.1 = i.1 + 1 := by
        simpa using congr_arg Fin.val (Fin.succAbove_of_le_castSucc j i (not_lt.mp hlt))
      have hi' : i'.1 = j.1 := by
        have hlt3 : i'.1 < j'.1 := by
          by_contra hge
          have h1 := congr_arg Fin.val (Fin.succAbove_of_le_castSucc j' i' (not_lt.mp hge))
          rw [hj'i'] at h1; simp at h1; omega
        have h1 := congr_arg Fin.val (Fin.succAbove_of_castSucc_lt j' i' hlt3)
        rw [hj'i'] at h1; simp at h1; omega
      omega
  rw [hrel, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

private lemma piola_cofactor_div_zero {n m s : ℕ} (r : Fin (s + 1) → Fin n)
    (c : Fin (s + 1) → Fin m) (A : Matrix (Fin n) (Fin m) ℝ)
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} (hφ2 : ContDiff ℝ 2 φ) (x : Fin n → ℝ)
    (k : Fin (s + 1)) :
    ∑ j : Fin (s + 1), partialDerivVec (r j)
      (fun y ↦ ((A + frobJacobian φ y).submatrix r c).cofactor j k) x = 0 := by
  let M : (Fin n → ℝ) → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
    fun y ↦ (A + frobJacobian φ y).submatrix r c
  have hM1 : ContDiff ℝ 1 M := by
    refine contDiff_of_matrix_entry fun a b ↦ contDiff_const.add ?_
    change ContDiff ℝ 1 (fun y ↦ (ContinuousLinearMap.proj (R := ℝ) (c b))
      (fderiv ℝ φ y (Pi.single (r a) 1)))
    exact (ContinuousLinearMap.proj (R := ℝ) (c b)).contDiff.comp
      ((hφ2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)
  have hMd : Differentiable ℝ M := hM1.differentiable one_ne_zero
  have hterm (j : Fin (s + 1)) :
      partialDerivVec (r j) (fun y ↦ (M y).cofactor j k) x =
        ∑ i : Fin s, (-1 : ℝ) ^ (j.1 + k.1) *
          (((M x).submatrix j.succAbove k.succAbove).updateRow i
            (fun l ↦ partialDerivVec (r j) (partialDerivVec (r (j.succAbove i))
              (fun y ↦ φ y (c (k.succAbove l)))) x)).det := by
    let N : (Fin n → ℝ) → Matrix (Fin s) (Fin s) ℝ :=
      fun y ↦ (M y).submatrix j.succAbove k.succAbove
    have heq : (fun y ↦ (M y).cofactor j k) =
        fun y ↦ (-1 : ℝ) ^ (j.1 + k.1) • (N y).det := by
      ext y
      rw [Matrix.cofactor_eq_sign_mul_minor_det (M y) j k, smul_eq_mul]
    have hNd : DifferentiableAt ℝ N x :=
      differentiableAt_of_matrix_entry fun a b ↦
        (differentiableAt_pi.mp (differentiableAt_pi.mp (hMd x) (j.succAbove a))) (k.succAbove b)
    have hNdet : DifferentiableAt ℝ (fun y ↦ (N y).det) x :=
      (Matrix.differentiable_det (N x)).comp x hNd
    rw [heq, partialDerivVec_smul (r j) ((-1 : ℝ) ^ (j.1 + k.1)) hNdet, smul_eq_mul]
    have hcomp : HasFDerivAt (fun y ↦ (N y).det)
        ((fderiv ℝ Matrix.det (N x)).comp (fderiv ℝ N x)) x :=
      (Matrix.differentiable_det (N x)).hasFDerivAt.comp x hNd.hasFDerivAt
    rw [partialDerivVec_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      Matrix.fderiv_det_eq_sum_updateRow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin s))) ↦ ?_
    refine congrArg (fun row ↦ (-1 : ℝ) ^ (j.1 + k.1) * ((N x).updateRow i row).det) ?_
    funext l
    let evalMat : Matrix (Fin s) (Fin s) ℝ →L[ℝ] ℝ :=
      ({ toFun := fun A ↦ A i l
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        Matrix (Fin s) (Fin s) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hent : HasFDerivAt (fun y ↦ N y i l) (evalMat.comp (fderiv ℝ N x)) x :=
      evalMat.hasFDerivAt.comp x hNd.hasFDerivAt
    have hval : fderiv ℝ N x (Pi.single (r j) 1) i l =
        partialDerivVec (r j) (fun y ↦ N y i l) x := by
      rw [partialDerivVec_def, hent.fderiv]
      rfl
    rw [hval]
    have hNentry : (fun y ↦ N y i l) =
        fun y ↦ A (r (j.succAbove i)) (c (k.succAbove l)) +
          partialDerivVec (r (j.succAbove i)) (fun z ↦ φ z (c (k.succAbove l))) y := by
      ext y
      simp only [N, M, Matrix.submatrix_apply, Matrix.add_apply,
        frobJacobian_apply_eq_partialDerivVec ((hφ2.differentiable (by decide)) y)]
    rw [hNentry]
    have hpd1 : ContDiff ℝ 1
        (partialDerivVec (r (j.succAbove i)) (fun z ↦ φ z (c (k.succAbove l)))) := by
      change ContDiff ℝ 1 (fun z ↦ fderiv ℝ (fun w ↦ (ContinuousLinearMap.proj (R := ℝ)
        (c (k.succAbove l))) (φ w)) z (Pi.single (r (j.succAbove i)) 1))
      exact (((ContinuousLinearMap.proj (R := ℝ) (c (k.succAbove l))).contDiff.comp hφ2
        ).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    have hdiff : HasFDerivAt (fun y ↦ A (r (j.succAbove i)) (c (k.succAbove l)) +
        partialDerivVec (r (j.succAbove i)) (fun z ↦ φ z (c (k.succAbove l))) y)
        (fderiv ℝ (partialDerivVec (r (j.succAbove i)) (fun z ↦ φ z (c (k.succAbove l)))) x) x :=
      ((hpd1.differentiable one_ne_zero) x).hasFDerivAt.const_add
        (A (r (j.succAbove i)) (c (k.succAbove l)))
    rw [partialDerivVec_def, hdiff.fderiv]
    rfl
  change ∑ j : Fin (s + 1), partialDerivVec (r j) (fun y ↦ (M y).cofactor j k) x = 0
  simp_rw [hterm]
  rw [← Finset.sum_product']
  let term (p : Fin (s + 1) × Fin s) : ℝ :=
    (-1 : ℝ) ^ (p.1.1 + k.1) *
      (((M x).submatrix p.1.succAbove k.succAbove).updateRow p.2
        (fun l ↦ partialDerivVec (r p.1) (partialDerivVec (r (p.1.succAbove p.2))
          (fun y ↦ φ y (c (k.succAbove l)))) x)).det
  let τ (p : Fin (s + 1) × Fin s) : Fin (s + 1) × Fin s :=
    (p.1.succAbove p.2, predOfSuccAbove p.1 p.2)
  have hτ_inv (p : Fin (s + 1) × Fin s) : τ (τ p) = p := by
    rcases p with ⟨j, i⟩
    have hj'i' : (j.succAbove i).succAbove (predOfSuccAbove j i) = j :=
      succAbove_predOfSuccAbove j i
    refine Prod.ext hj'i' ?_
    apply j.succAbove_right_injective
    calc j.succAbove (τ (τ (j, i))).2
        = ((j.succAbove i).succAbove (predOfSuccAbove j i)).succAbove
            (τ (τ (j, i))).2 := by rw [hj'i']
      _ = j.succAbove i := succAbove_predOfSuccAbove _ _
  have hτ_neg (p : Fin (s + 1) × Fin s) : term (τ p) = -term p := by
    rcases p with ⟨j, i⟩
    set j' := j.succAbove i
    set i' := predOfSuccAbove j i
    let σ : Equiv.Perm (Fin s) := shiftRowPerm i i'
    have hmat : ((M x).submatrix j.succAbove k.succAbove).updateRow i
        (fun l ↦ partialDerivVec (r j) (partialDerivVec (r j')
          (fun y ↦ φ y (c (k.succAbove l)))) x) =
        (((M x).submatrix j'.succAbove k.succAbove).updateRow i'
          (fun l ↦ partialDerivVec (r j') (partialDerivVec (r j)
            (fun y ↦ φ y (c (k.succAbove l)))) x)).submatrix σ id := by
      ext a l
      simp only [Matrix.submatrix_apply, id_eq]
      by_cases ha : a = i
      · subst ha
        have hσa : σ a = i' := shiftRowPerm_apply_self a i'
        rw [Matrix.updateRow_self, hσa, Matrix.updateRow_self]
        let u : (Fin n → ℝ) → ℝ := fun y ↦ (ContinuousLinearMap.proj (R := ℝ)
          (c (k.succAbove l))) (φ y)
        have hu2 : ContDiff ℝ 2 u := by
          change ContDiff ℝ 2 (fun y ↦ (ContinuousLinearMap.proj (R := ℝ)
            (c (k.succAbove l))) (φ y))
          exact (ContinuousLinearMap.proj (R := ℝ) (c (k.succAbove l))).contDiff.comp hφ2
        have hfd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
          (((hu2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x).hasFDerivAt
        have hcomp1 : HasFDerivAt (fun y ↦ (fderiv ℝ u y) (Pi.single (r j') 1))
            ((fderiv ℝ u x).comp 0 + (fderiv ℝ (fderiv ℝ u) x).flip (Pi.single (r j') 1)) x :=
          hfd.clm_apply (hasFDerivAt_const (Pi.single (r j') 1) x)
        have hcomp2 : HasFDerivAt (fun y ↦ (fderiv ℝ u y) (Pi.single (r j) 1))
            ((fderiv ℝ u x).comp 0 + (fderiv ℝ (fderiv ℝ u) x).flip (Pi.single (r j) 1)) x :=
          hfd.clm_apply (hasFDerivAt_const (Pi.single (r j) 1) x)
        change fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single (r j') 1)) x (Pi.single (r j) 1) =
          fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single (r j) 1)) x (Pi.single (r j') 1)
        rw [hcomp1.fderiv, hcomp2.fderiv]
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          zero_apply, map_zero, zero_add,
          ContinuousLinearMap.flip_apply]
        exact hu2.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single (r j) 1) (Pi.single (r j') 1)
      · have hσne : σ a ≠ i' := by
          rw [← shiftRowPerm_apply_self i i']
          exact σ.injective.ne ha
        rw [Matrix.updateRow_ne ha, Matrix.updateRow_ne hσne, Matrix.submatrix_apply,
          Matrix.submatrix_apply, succAbove_shiftRowPerm_eq j i ha]
    have hdet : (((M x).submatrix j.succAbove k.succAbove).updateRow i
        (fun l ↦ partialDerivVec (r j) (partialDerivVec (r j')
          (fun y ↦ φ y (c (k.succAbove l)))) x)).det =
        (-1 : ℝ) ^ ((i.1 - i'.1) + (i'.1 - i.1)) *
          (((M x).submatrix j'.succAbove k.succAbove).updateRow i'
            (fun l ↦ partialDerivVec (r j') (partialDerivVec (r j)
              (fun y ↦ φ y (c (k.succAbove l)))) x)).det := by
      rw [hmat, Matrix.det_permute, shiftRowPerm_sign]
      simp
    dsimp only [term, τ]
    change (-1 : ℝ) ^ (j'.1 + k.1) *
        (((M x).submatrix j'.succAbove k.succAbove).updateRow i'
          (fun l ↦ partialDerivVec (r j') (partialDerivVec (r (j'.succAbove i'))
            (fun y ↦ φ y (c (k.succAbove l)))) x)).det =
      -((-1 : ℝ) ^ (j.1 + k.1) *
        (((M x).submatrix j.succAbove k.succAbove).updateRow i
          (fun l ↦ partialDerivVec (r j) (partialDerivVec (r j')
            (fun y ↦ φ y (c (k.succAbove l)))) x)).det)
    have hj'i'_eq : j'.succAbove i' = j := succAbove_predOfSuccAbove j i
    rw [hj'i'_eq, hdet]
    have hsign := piola_pair_sign j i
    dsimp only at hsign
    have hpow : (-1 : ℝ) ^ (j'.1 + k.1) =
        -((-1 : ℝ) ^ (j.1 + k.1) * (-1 : ℝ) ^ ((i.1 - i'.1) + (i'.1 - i.1))) := by
      have hexp : j.1 + k.1 + ((i.1 - i'.1) + (i'.1 - i.1)) + (j'.1 + k.1) =
          (j.1 + j'.1 + ((i.1 - i'.1) + (i'.1 - i.1))) + 2 * k.1 := by omega
      have h1 : (-1 : ℝ) ^ (j.1 + k.1) * (-1 : ℝ) ^ ((i.1 - i'.1) + (i'.1 - i.1)) *
          (-1 : ℝ) ^ (j'.1 + k.1) = -1 := by
        rw [← pow_add, ← pow_add, hexp, pow_add, pow_mul, hsign, neg_one_sq, one_pow, mul_one]
      have hsq2 : ((-1 : ℝ) ^ (j'.1 + k.1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      calc (-1 : ℝ) ^ (j'.1 + k.1) = (-1 : ℝ) ^ (j'.1 + k.1) * 1 := (mul_one _).symm
        _ = (-1 : ℝ) ^ (j'.1 + k.1) * (-(-1 : ℝ)) := by norm_num
        _ = -(((-1 : ℝ) ^ (j.1 + k.1) * (-1 : ℝ) ^ ((i.1 - i'.1) + (i'.1 - i.1)) *
              (-1 : ℝ) ^ (j'.1 + k.1)) * (-1 : ℝ) ^ (j'.1 + k.1)) := by rw [h1]; ring
        _ = -((-1 : ℝ) ^ (j.1 + k.1) * (-1 : ℝ) ^ ((i.1 - i'.1) + (i'.1 - i.1)) *
              ((-1 : ℝ) ^ (j'.1 + k.1)) ^ 2) := by ring
        _ = -((-1 : ℝ) ^ (j.1 + k.1) * (-1 : ℝ) ^ ((i.1 - i'.1) + (i'.1 - i.1))) := by
              rw [hsq2, mul_one]
    rw [hpow]
    ring
  let e : Equiv (Fin (s + 1) × Fin s) (Fin (s + 1) × Fin s) :=
    Equiv.ofBijective τ ⟨fun a b h ↦ by rw [← hτ_inv a, ← hτ_inv b, h],
      fun a ↦ ⟨τ a, hτ_inv a⟩⟩
  have he_apply (p : Fin (s + 1) × Fin s) : e p = τ p := rfl
  have hsum2 : (∑ p : Fin (s + 1) × Fin s, term p) + ∑ p : Fin (s + 1) × Fin s, term p = 0 := by
    conv_lhs =>
      arg 2
      rw [← e.sum_comp term]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [he_apply, hτ_neg p, add_neg_cancel]
  change ∑ p : Fin (s + 1) × Fin s, term p = 0
  linarith

/-- **Null-Lagrangian Identity for Arbitrary $s \times s$ Submatrix Determinants**:
for every $s \in \mathbb{N}$, row selection $r : \mathrm{Fin}\,s \to \mathrm{Fin}\,n$, column
selection $c : \mathrm{Fin}\,s \to \mathrm{Fin}\,m$, $A \in \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,
(\mathrm{Fin}\,m)\,\mathbb{R}$, and $\varphi \in C_c^\infty(\mathbb{R}^n; \mathbb{R}^m)$,
$$\int_{\mathbb{R}^n} \bigl(\det((A + D\varphi(x))_{r, c}) - \det(A_{r, c})\bigr)\,
\mathrm{d}x = 0.$$ -/
theorem integral_submatrix_det_add_frobJacobian_sub_det {n m s : ℕ}
    (r : Fin s → Fin n) (c : Fin s → Fin m) (A : Matrix (Fin n) (Fin m) ℝ)
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∫ x, (((A + frobJacobian φ x).submatrix r c).det - (A.submatrix r c).det) = 0 := by
  induction s with
  | zero =>
    simp [Matrix.det_fin_zero]
  | succ s' ih =>
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    let M : (Fin n → ℝ) → Matrix (Fin (s' + 1)) (Fin (s' + 1)) ℝ :=
      fun x ↦ (A + frobJacobian φ x).submatrix r c
    let M₀ : Matrix (Fin (s' + 1)) (Fin (s' + 1)) ℝ := A.submatrix r c
    have hM1 : ContDiff ℝ 1 M := by
      refine contDiff_of_matrix_entry fun j k ↦ contDiff_const.add ?_
      change ContDiff ℝ 1 (fun x ↦ (ContinuousLinearMap.proj (R := ℝ) (c k))
        (fderiv ℝ φ x (Pi.single (r j) 1)))
      exact (ContinuousLinearMap.proj (R := ℝ) (c k)).contDiff.comp
        ((hφ2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)
    have hcof1 (j k : Fin (s' + 1)) : ContDiff ℝ 1 (fun x ↦ (M x).cofactor j k) := by
      have heq : (fun x ↦ (M x).cofactor j k) =
          fun x ↦ (-1 : ℝ) ^ (j.1 + k.1) * ((M x).submatrix j.succAbove k.succAbove).det := by
        ext x; exact Matrix.cofactor_eq_sign_mul_minor_det (M x) j k
      rw [heq]
      refine contDiff_const.mul (Matrix.contDiff_det.comp ?_)
      refine contDiff_of_matrix_entry fun a b ↦ contDiff_const.add ?_
      change ContDiff ℝ 1 (fun x ↦ (ContinuousLinearMap.proj (R := ℝ) (c (k.succAbove b)))
        (fderiv ℝ φ x (Pi.single (r (j.succAbove a)) 1)))
      exact (ContinuousLinearMap.proj (R := ℝ) (c (k.succAbove b))).contDiff.comp
        ((hφ2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)
    have hφc1 (k : Fin (s' + 1)) : ContDiff ℝ 1 (fun x ↦ φ x (c k)) := by
      change ContDiff ℝ 1 (fun x ↦ (ContinuousLinearMap.proj (R := ℝ) (c k)) (φ x))
      exact (ContinuousLinearMap.proj (R := ℝ) (c k)).contDiff.comp hφ1
    have hprod_supp (j k : Fin (s' + 1)) :
        HasCompactSupport (fun x ↦ φ x (c k) * (M x).cofactor j k) :=
      (hsupp.comp_left (g := fun v : Fin m → ℝ ↦ v (c k)) rfl).mul_right
    have hcof_diff_supp (j k : Fin (s' + 1)) :
        HasCompactSupport (fun x ↦ (M x).cofactor j k - M₀.cofactor j k) :=
      HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦
        by_contra fun hnot ↦ hx <| by
          simp [M, M₀, frobJacobian_eq_zero_of_notMem_tsupport hnot]
    have hcof_diff_int (j k : Fin (s' + 1)) :
        Integrable (fun x ↦ (M x).cofactor j k - M₀.cofactor j k) volume :=
      (((hcof1 j k).continuous.sub continuous_const)).integrable_of_hasCompactSupport
        (hcof_diff_supp j k)
    have hdiv_int (j k : Fin (s' + 1)) :
        Integrable (partialDerivVec (r j) (fun x ↦ φ x (c k) * (M x).cofactor j k)) volume :=
      integrable_partialDerivVec_of_c1 ((hφc1 k).mul (hcof1 j k)) (hprod_supp j k) (r j)
    have halg (x : Fin n → ℝ) :
        ((s' + 1 : ℕ) : ℝ) * ((M x).det - M₀.det) =
          ∑ j : Fin (s' + 1), ∑ k : Fin (s' + 1),
            (partialDerivVec (r j) (fun y ↦ φ y (c k) * (M y).cofactor j k) x +
              A (r j) (c k) * ((M x).cofactor j k - M₀.cofactor j k)) := by
      have hdetM : ((s' + 1 : ℕ) : ℝ) * (M x).det =
          ∑ j : Fin (s' + 1), ∑ k : Fin (s' + 1), M x j k * (M x).cofactor j k := by
        have hrow (j : Fin (s' + 1)) :
            (M x).det = ∑ k : Fin (s' + 1), M x j k * (M x).cofactor j k := by
          rw [Matrix.det_eq_sum_mul_adjugate_row (M x) j]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.cofactor_apply]
        simp_rw [← hrow]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hdetM₀ : ((s' + 1 : ℕ) : ℝ) * M₀.det =
          ∑ j : Fin (s' + 1), ∑ k : Fin (s' + 1), A (r j) (c k) * M₀.cofactor j k := by
        have hrow (j : Fin (s' + 1)) :
            M₀.det = ∑ k : Fin (s' + 1), A (r j) (c k) * M₀.cofactor j k := by
          rw [Matrix.det_eq_sum_mul_adjugate_row M₀ j]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.cofactor_apply]
          rfl
        simp_rw [← hrow]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hprod_exp (j k : Fin (s' + 1)) :
          partialDerivVec (r j) (fun y ↦ φ y (c k) * (M y).cofactor j k) x =
            (M x j k - A (r j) (c k)) * (M x).cofactor j k +
              φ x (c k) * partialDerivVec (r j) (fun y ↦ (M y).cofactor j k) x := by
        rw [partialDerivVec_mul (r j) (((hφc1 k).differentiable one_ne_zero) x)
          (((hcof1 j k).differentiable one_ne_zero) x)]
        have hpd : partialDerivVec (r j) (fun y ↦ φ y (c k)) x = M x j k - A (r j) (c k) := by
          rw [← frobJacobian_apply_eq_partialDerivVec ((hφ.differentiable (by simp)) x)]
          simp [M]
        rw [hpd]
      simp_rw [hprod_exp, Finset.sum_add_distrib]
      have hpiola_sum :
          (∑ j : Fin (s' + 1), ∑ k : Fin (s' + 1),
            φ x (c k) * partialDerivVec (r j) (fun y ↦ (M y).cofactor j k) x) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [← Finset.mul_sum, piola_cofactor_div_zero r c A hφ2 x k, mul_zero]
      rw [mul_sub, hdetM, hdetM₀, hpiola_sum, add_zero]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have htotal : ∫ x, ((s' + 1 : ℕ) : ℝ) * ((M x).det - M₀.det) = 0 := by
      simp_rw [halg]
      rw [integral_finset_sum_fun Finset.univ
        (f := fun j x ↦ ∑ k : Fin (s' + 1),
          (partialDerivVec (r j) (fun y ↦ φ y (c k) * (M y).cofactor j k) x +
            A (r j) (c k) * ((M x).cofactor j k - M₀.cofactor j k)))
        fun j _ ↦ integrable_finset_sum_fun Finset.univ fun k _ ↦
          (hdiv_int j k).add ((hcof_diff_int j k).const_mul _)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_finset_sum_fun Finset.univ
        (f := fun k x ↦ partialDerivVec (r j) (fun y ↦ φ y (c k) * (M y).cofactor j k) x +
          A (r j) (c k) * ((M x).cofactor j k - M₀.cofactor j k))
        fun k _ ↦ (hdiv_int j k).add ((hcof_diff_int j k).const_mul _)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_add (hdiv_int j k) ((hcof_diff_int j k).const_mul _),
        integral_partialDerivVec_eq_zero ((hφc1 k).mul (hcof1 j k)) (hprod_supp j k) (r j),
        integral_const_mul, zero_add]
      have hcof_sub : (fun x ↦ (M x).cofactor j k - M₀.cofactor j k) =
          fun x ↦ (-1 : ℝ) ^ (j.1 + k.1) *
            (((A + frobJacobian φ x).submatrix (r ∘ j.succAbove) (c ∘ k.succAbove)).det -
              (A.submatrix (r ∘ j.succAbove) (c ∘ k.succAbove)).det) := by
        ext x
        rw [Matrix.cofactor_eq_sign_mul_minor_det (M x) j k,
          Matrix.cofactor_eq_sign_mul_minor_det M₀ j k]
        simp only [M, M₀, Matrix.submatrix_submatrix]
        ring
      rw [hcof_sub, integral_const_mul, ih (r ∘ j.succAbove) (c ∘ k.succAbove), mul_zero, mul_zero]
    rw [integral_const_mul] at htotal
    exact (mul_eq_zero.mp htotal).resolve_left (by positivity)

/-- **Bounded-Domain Null-Lagrangian Identity for $s \times s$ Minors**:
for every bounded set $D \subset (\mathrm{Fin}\,n \to \mathbb{R})$ and smooth test field
$\varphi \in C_c^\infty(D; \mathbb{R}^m)$,
$$\int_D \det((A + D\varphi(x))_{r, c})\,\mathrm{d}x
  = \mathrm{vol}(D)\,\det(A_{r, c}).$$ -/
theorem setIntegral_submatrix_det_add_frobJacobian {n m s : ℕ}
    (r : Fin s → Fin n) (c : Fin s → Fin m) (A : Matrix (Fin n) (Fin m) ℝ)
    {D : Set (Fin n → ℝ)} (hDb : Bornology.IsBounded D)
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ D) :
    ∫ x in D, ((A + frobJacobian φ x).submatrix r c).det =
      volume.real D * (A.submatrix r c).det := by
  have hcomp : HasCompactSupport φ :=
    hDb.isCompact_closure.of_isClosed_subset (isClosed_tsupport φ) (hsupp.trans subset_closure)
  have h0 : ∫ x in D, (((A + frobJacobian φ x).submatrix r c).det - (A.submatrix r c).det) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [frobJacobian_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)]]
    exact integral_submatrix_det_add_frobJacobian_sub_det r c A hφ hcomp
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hcont : Continuous (fun x ↦ ((A + frobJacobian φ x).submatrix r c).det) := by
    refine Continuous.matrix_det (continuous_matrix fun a b ↦ ?_)
    exact (continuous_const.add (frobJacobian_continuous hφ1)).matrix_elem (r a) (c b)
  have hint1 : IntegrableOn (fun x ↦ ((A + frobJacobian φ x).submatrix r c).det) D volume :=
    hcont.continuousOn.integrableOn_compact hDb.isCompact_closure |>.mono_set subset_closure
  have hint2 : IntegrableOn (fun _ : Fin n → ℝ ↦ (A.submatrix r c).det) D volume :=
    integrableOn_const (hs := hDb.measure_lt_top.ne)
  rw [integral_sub hint1 hint2, setIntegral_const, smul_eq_mul] at h0
  linarith

/-- **Null-Lagrangian Identity for Full Determinants**:
$\int_{\mathbb{R}^n} (\det(A + D\varphi(x)) - \det A)\,\mathrm{d}x = 0$ for every
$A \in \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,n)\,\mathbb{R}$ and
$\varphi \in C_c^\infty(\mathbb{R}^n; \mathbb{R}^n)$. -/
theorem integral_det_add_frobJacobian_sub_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∫ x, ((A + frobJacobian φ x).det - A.det) = 0 := by
  simpa using integral_submatrix_det_add_frobJacobian_sub_det id id A hφ hsupp

/-- **Bounded-Domain Null-Lagrangian Identity for Full Determinants**:
for every bounded set $D \subset (\mathrm{Fin}\,n \to \mathbb{R})$ and
$\varphi \in C_c^\infty(D; \mathbb{R}^n)$,
$$\int_D \det(A + D\varphi(x))\,\mathrm{d}x = \mathrm{vol}(D)\,\det A.$$ -/
theorem setIntegral_det_add_frobJacobian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {D : Set (Fin n → ℝ)} (hDb : Bornology.IsBounded D)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ D) :
    ∫ x in D, (A + frobJacobian φ x).det = volume.real D * A.det := by
  simpa using setIntegral_submatrix_det_add_frobJacobian id id A hDb hφ hsupp

end NullLagrangianMinors

end Matrix
