/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import PaperLib.Analysis.CStarAlgebra.UniformRoe.Basic
public import PaperLib.RepresentationTheory.PositiveDefinite.Defs

import PaperLib.Analysis.CStarAlgebra.Stinespring
import PaperLib.Analysis.Matrix.GrothendieckFactorization
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology

/-!
# Schur Multipliers on $\mathcal{B}(\ell^2)$, Uniform Roe Algebras, and Reduced Group $C^*$-Algebras

This module develops Schur multipliers on $\mathcal{B}(\ell^2(B), \ell^2(A))$, the uniform Roe
algebra $C^*_u(\Gamma)$, and the reduced group $C^*$-algebra $C^*_r(\Gamma)$: automatic continuity
via the Closed Graph Theorem, invariant restrictions to $C^*_u(\Gamma)$ and $C^*_r(\Gamma)$,
finite-tube cutoffs, the $\ell^1(\Gamma)$ and $\ell^2(\Gamma)$ bounds, Haagerup's completely
positive Schur multiplier theorem, Grothendieck's factorization characterization, and filter/net and
sequential strong operator topology convergence criteria.

## Main declarations

* `CStarAlgebra.IsSchurMultiplier`, `CStarAlgebra.schurMultiplierCLM`,
  `CStarAlgebra.norm_entry_le_norm_schurMultiplierCLM`,
  `CStarAlgebra.isSchurMultiplier_of_finite_propagation`,
  `CStarAlgebra.norm_schurMultiplierCLM_le_of_finite_propagation`.
* `CStarAlgebra.diagKernel`, `CStarAlgebra.IsGroupSchurMultiplier`,
  `CStarAlgebra.schurMultiplierRoe`, `CStarAlgebra.schurMultiplierReduced`,
  `CStarAlgebra.cutoffKernel`, `CStarAlgebra.cutoffFun`, `CStarAlgebra.cutoffSchurMultiplierRoe`,
  `CStarAlgebra.cutoffSchurMultiplierReduced`,
  `CStarAlgebra.isGroupSchurMultiplier_of_summable_norm`,
  `CStarAlgebra.norm_schurMultiplierCLM_diagKernel_le_tsum`,
  `CStarAlgebra.norm_schurMultiplierRoe_diagKernel_le_tsum`,
  `CStarAlgebra.norm_schurMultiplierReduced_diagKernel_le_tsum`.
* `CStarAlgebra.isGroupSchurMultiplier_of_isPositiveType`, `CStarAlgebra.schurMultiplierCP`,
  `CStarAlgebra.schurMultiplierRoeCP`, `CStarAlgebra.schurMultiplierReducedCP`,
  `CStarAlgebra.norm_schurMultiplierCP`, `CStarAlgebra.norm_schurMultiplierCP_cb`,
  `CStarAlgebra.norm_schurMultiplierRoeCP`, `CStarAlgebra.norm_schurMultiplierRoeCP_cb`,
  `CStarAlgebra.norm_schurMultiplierReducedCP`, `CStarAlgebra.norm_schurMultiplierReducedCP_cb`.
* `CStarAlgebra.isSchurMultiplier_of_inner_factorization`,
  `CStarAlgebra.ecbNorm_schurMultiplierCLM_le_of_inner_factorization`,
  `CStarAlgebra.grothendieck_schurMultiplier_tfae`,
  `CStarAlgebra.isGroupSchurMultiplier_of_memℓp_two`,
  `CStarAlgebra.norm_schurMultiplierCLM_diagKernel_le_lp_two`.
* `CStarAlgebra.tendsto_sot_of_eventually_norm_le_of_dense`, `CStarAlgebra.tendsto_sot_iff_dense`,
  `CStarAlgebra.tendsto_sot_schurMultiplierRoe_iff`,
  `CStarAlgebra.tendsto_sot_schurMultiplierRoe_iff_of_eventually_norm_le`,
  `CStarAlgebra.tendsto_sot_schurMultiplierReduced_iff`,
  `CStarAlgebra.tendsto_sot_schurMultiplierReduced_iff_of_eventually_norm_le`.
-/

@[expose] public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix

namespace CStarAlgebra

/-! ### Schur Multipliers on $\mathcal{B}(\ell^2(B), \ell^2(A))$ -/

section SchurMultiplierBasic

variable {A B : Type*}

/-- Predicate asserting that $k : A \to B \to \mathbb{C}$ defines a Schur multiplier on
$\mathcal{B}(\ell^2(B, \mathbb{C}), \ell^2(A, \mathbb{C}))$: every $T$ admits an operator $S$ with
$S(x, y) = k(x, y)\, T(x, y)$. -/
def IsSchurMultiplier (k : A → B → ℂ) : Prop :=
  ∀ T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2,
    ∃ S : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2,
      ∀ x y, opMatrix S x y = k x y * opMatrix T x y

lemma isSchurMultiplier_def (k : A → B → ℂ) :
    IsSchurMultiplier k = (∀ T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2,
      ∃ S : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2,
        ∀ x y, opMatrix S x y = k x y * opMatrix T x y) := rfl
@[simp, grind =] lemma isSchurMultiplier_iff (k : A → B → ℂ) :
    IsSchurMultiplier k ↔ ∀ T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2,
      ∃ S : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2,
        ∀ x y, opMatrix S x y = k x y * opMatrix T x y := Iff.rfl
private lemma continuous_opMatrix_entry (x : A) (y : B) :
    Continuous fun T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2 ↦ opMatrix T x y :=
  continuous_const.inner (ContinuousLinearMap.apply ℂ _ (PaperLib.ell2Basis B y)).continuous

/-- Bounded $\mathbb{C}$-linear Schur multiplier $M_k$ on
$\mathcal{B}(\ell^2(B, \mathbb{C}), \ell^2(A, \mathbb{C}))$ via the Closed Graph Theorem. -/
noncomputable def schurMultiplierCLM (k : A → B → ℂ) (hk : IsSchurMultiplier k) :
    (lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) →L[ℂ]
      (lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := {
      toFun := fun T ↦ (hk T).choose
      map_add' := fun T₁ T₂ ↦ opMatrix_injective <| by
        ext x y; rw [opMatrix_add, (hk (T₁ + T₂)).choose_spec, (hk T₁).choose_spec,
          (hk T₂).choose_spec, opMatrix_add, mul_add]
      map_smul' := fun c T ↦ opMatrix_injective <| by
        ext x y; rw [RingHom.id_apply, opMatrix_smul, (hk (c • T)).choose_spec,
          (hk T).choose_spec, opMatrix_smul]; ring })
    (by
      intro u T S hu hgu
      refine opMatrix_injective <| by
        ext x y
        have h1 : Tendsto (fun n ↦ k x y * opMatrix (u n) x y) atTop (𝓝 (opMatrix S x y)) :=
          (((continuous_opMatrix_entry x y).tendsto S).comp hgu).congr fun n ↦
            (hk (u n)).choose_spec x y
        have h2 : Tendsto (fun n ↦ k x y * opMatrix (u n) x y) atTop
            (𝓝 (k x y * opMatrix T x y)) :=
          tendsto_const_nhds.mul (((continuous_opMatrix_entry x y).tendsto T).comp hu)
        exact (tendsto_nhds_unique h1 h2).trans ((hk T).choose_spec x y).symm)

lemma schurMultiplierCLM_def (k : A → B → ℂ) (hk : IsSchurMultiplier k)
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    schurMultiplierCLM k hk T = (hk T).choose := rfl
@[simp, grind =] lemma opMatrix_schurMultiplierCLM (k : A → B → ℂ) (hk : IsSchurMultiplier k)
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    opMatrix (schurMultiplierCLM k hk T) x y = k x y * opMatrix T x y := (hk T).choose_spec x y

/-- Uniqueness of `schurMultiplierCLM` from its matrix representation. -/
lemma schurMultiplierCLM_eq_of_opMatrix_eq {k : A → B → ℂ} (hk : IsSchurMultiplier k)
    {T S : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2}
    (hS : ∀ x y, opMatrix S x y = k x y * opMatrix T x y) : schurMultiplierCLM k hk T = S :=
  opMatrix_injective <| by ext x y; rw [opMatrix_schurMultiplierCLM, hS]

/-- Entrywise lower bound $|k(x, y)| \le \|M_k\|$ for any Schur multiplier. -/
theorem norm_entry_le_norm_schurMultiplierCLM (k : A → B → ℂ) (hk : IsSchurMultiplier k)
    (x : A) (y : B) : ‖k x y‖ ≤ ‖schurMultiplierCLM k hk‖ := by
  let E := InnerProductSpace.rankOne ℂ (PaperLib.ell2Basis A x) (PaperLib.ell2Basis B y)
  have hEnorm : ‖E‖ = 1 := by
    rw [InnerProductSpace.norm_rankOne, PaperLib.norm_ell2Basis, PaperLib.norm_ell2Basis, mul_one]
  have hEentry : opMatrix E x y = 1 := by
    rw [opMatrix_eq_apply, InnerProductSpace.rankOne_apply, PaperLib.inner_ell2Basis_left,
      PaperLib.ell2Basis_apply_self, one_smul, PaperLib.ell2Basis_apply_self]
  calc ‖k x y‖ = ‖opMatrix (schurMultiplierCLM k hk E) x y‖ := by
        rw [opMatrix_schurMultiplierCLM, hEentry, mul_one]
    _ ≤ ‖schurMultiplierCLM k hk E‖ := norm_opMatrix_le _ x y
    _ ≤ ‖schurMultiplierCLM k hk‖ * ‖E‖ := (schurMultiplierCLM k hk).le_opNorm E
    _ = ‖schurMultiplierCLM k hk‖ := by rw [hEnorm, mul_one]

lemma isSchurMultiplier_zero : IsSchurMultiplier (0 : A → B → ℂ) := fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩
@[simp] lemma schurMultiplierCLM_zero :
    schurMultiplierCLM (0 : A → B → ℂ) isSchurMultiplier_zero = 0 :=
  ContinuousLinearMap.ext fun _ ↦ schurMultiplierCLM_eq_of_opMatrix_eq _ fun _ _ ↦ by simp
lemma isSchurMultiplier_const_one : IsSchurMultiplier (fun (_ : A) (_ : B) ↦ (1 : ℂ)) :=
  fun T ↦ ⟨T, fun _ _ ↦ by simp⟩
@[simp] lemma schurMultiplierCLM_const_one :
    schurMultiplierCLM (fun (_ : A) (_ : B) ↦ (1 : ℂ)) isSchurMultiplier_const_one =
      ContinuousLinearMap.id ℂ _ :=
  ContinuousLinearMap.ext fun _ ↦ schurMultiplierCLM_eq_of_opMatrix_eq _ fun _ _ ↦ by simp
lemma IsSchurMultiplier.add {k₁ k₂ : A → B → ℂ} (hk₁ : IsSchurMultiplier k₁)
    (hk₂ : IsSchurMultiplier k₂) : IsSchurMultiplier (k₁ + k₂) :=
  fun T ↦ ⟨schurMultiplierCLM k₁ hk₁ T + schurMultiplierCLM k₂ hk₂ T, fun _ _ ↦ by simp [add_mul]⟩
lemma schurMultiplierCLM_add {k₁ k₂ : A → B → ℂ} (hk₁ : IsSchurMultiplier k₁)
    (hk₂ : IsSchurMultiplier k₂) : schurMultiplierCLM (k₁ + k₂) (hk₁.add hk₂) =
      schurMultiplierCLM k₁ hk₁ + schurMultiplierCLM k₂ hk₂ :=
  ContinuousLinearMap.ext fun _ ↦ schurMultiplierCLM_eq_of_opMatrix_eq _ fun _ _ ↦ by simp [add_mul]
lemma IsSchurMultiplier.neg {k : A → B → ℂ} (hk : IsSchurMultiplier k) : IsSchurMultiplier (-k) :=
  fun T ↦ ⟨-(schurMultiplierCLM k hk T), fun _ _ ↦ by simp⟩
lemma schurMultiplierCLM_neg {k : A → B → ℂ} (hk : IsSchurMultiplier k) :
    schurMultiplierCLM (-k) hk.neg = -schurMultiplierCLM k hk :=
  ContinuousLinearMap.ext fun _ ↦ schurMultiplierCLM_eq_of_opMatrix_eq _ fun _ _ ↦ by simp
lemma IsSchurMultiplier.sub {k₁ k₂ : A → B → ℂ} (hk₁ : IsSchurMultiplier k₁)
    (hk₂ : IsSchurMultiplier k₂) : IsSchurMultiplier (k₁ - k₂) :=
  fun T ↦ ⟨schurMultiplierCLM k₁ hk₁ T - schurMultiplierCLM k₂ hk₂ T, fun _ _ ↦ by simp [sub_mul]⟩
lemma schurMultiplierCLM_sub {k₁ k₂ : A → B → ℂ} (hk₁ : IsSchurMultiplier k₁)
    (hk₂ : IsSchurMultiplier k₂) : schurMultiplierCLM (k₁ - k₂) (hk₁.sub hk₂) =
      schurMultiplierCLM k₁ hk₁ - schurMultiplierCLM k₂ hk₂ :=
  ContinuousLinearMap.ext fun _ ↦ schurMultiplierCLM_eq_of_opMatrix_eq _ fun _ _ ↦ by simp [sub_mul]
lemma IsSchurMultiplier.smul {k : A → B → ℂ} (hk : IsSchurMultiplier k) (c : ℂ) :
    IsSchurMultiplier (c • k) :=
  fun T ↦ ⟨c • schurMultiplierCLM k hk T, fun _ _ ↦ by simp [mul_assoc]⟩
lemma schurMultiplierCLM_smul {k : A → B → ℂ} (hk : IsSchurMultiplier k) (c : ℂ) :
    schurMultiplierCLM (c • k) (hk.smul c) = c • schurMultiplierCLM k hk :=
  ContinuousLinearMap.ext fun _ ↦
    schurMultiplierCLM_eq_of_opMatrix_eq _ fun _ _ ↦ by simp [mul_assoc]
lemma IsSchurMultiplier.mul {k₁ k₂ : A → B → ℂ} (hk₁ : IsSchurMultiplier k₁)
    (hk₂ : IsSchurMultiplier k₂) : IsSchurMultiplier (fun x y ↦ k₁ x y * k₂ x y) :=
  fun T ↦ ⟨schurMultiplierCLM k₁ hk₁ (schurMultiplierCLM k₂ hk₂ T), fun _ _ ↦ by simp [mul_assoc]⟩
lemma schurMultiplierCLM_mul {k₁ k₂ : A → B → ℂ} (hk₁ : IsSchurMultiplier k₁)
    (hk₂ : IsSchurMultiplier k₂) : schurMultiplierCLM (fun x y ↦ k₁ x y * k₂ x y) (hk₁.mul hk₂) =
      (schurMultiplierCLM k₁ hk₁).comp (schurMultiplierCLM k₂ hk₂) :=
  ContinuousLinearMap.ext fun _ ↦
    schurMultiplierCLM_eq_of_opMatrix_eq _ fun _ _ ↦ by simp [mul_assoc]

end SchurMultiplierBasic

section FinitePropagationKernel

variable {Γ : Type*} [Group Γ]

private lemma exists_finProp_schur_apply (k : Γ → Γ → ℂ) (F : Finset Γ) (M : ℝ) (hM : 0 ≤ M)
    (hsupp : ∀ x y : Γ, k x y ≠ 0 → x * y⁻¹ ∈ F) (hbdd : ∀ x y : Γ, ‖k x y‖ ≤ M)
    (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :
    ∃ S : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2,
      (∀ x y, opMatrix S x y = k x y * opMatrix T x y) ∧ ‖S‖ ≤ ((F.card : ℝ) * M) * ‖T‖ := by
  have hentry : ∀ x y : Γ, ‖k x y * opMatrix T x y‖ ≤ M * ‖T‖ := fun x y ↦ by
    rw [norm_mul]; exact mul_le_mul (hbdd x y) (norm_opMatrix_le T x y) (norm_nonneg _) hM
  refine ⟨clmOfFinitePropagation (fun x y ↦ k x y * opMatrix T x y) F (M * ‖T‖)
      (mul_nonneg hM (norm_nonneg T)) (fun x y h ↦ hsupp x y (left_ne_zero_of_mul h)) hentry,
    fun x y ↦ by rw [opMatrix_clmOfFinitePropagation],
    (norm_clmOfFinitePropagation_le ..).trans_eq (by ring)⟩

/-- Any uniformly bounded kernel supported in $\mathrm{Tube}(F)$ defines a Schur multiplier. -/
theorem isSchurMultiplier_of_finite_propagation (k : Γ → Γ → ℂ) (F : Finset Γ) (M : ℝ)
    (hM : 0 ≤ M) (hsupp : ∀ x y : Γ, k x y ≠ 0 → x * y⁻¹ ∈ F) (hbdd : ∀ x y : Γ, ‖k x y‖ ≤ M) :
    IsSchurMultiplier k := fun T ↦
  let ⟨S, hS, _⟩ := exists_finProp_schur_apply k F M hM hsupp hbdd T; ⟨S, hS⟩

/-- Operator-norm bound $\|M_k\| \le |F|\, M$ for a bounded kernel supported in $\mathrm{Tube}(F)$.
-/
theorem norm_schurMultiplierCLM_le_of_finite_propagation (k : Γ → Γ → ℂ) (F : Finset Γ) (M : ℝ)
    (hM : 0 ≤ M) (hsupp : ∀ x y : Γ, k x y ≠ 0 → x * y⁻¹ ∈ F) (hbdd : ∀ x y : Γ, ‖k x y‖ ≤ M)
    (hk : IsSchurMultiplier k) : ‖schurMultiplierCLM k hk‖ ≤ (F.card : ℝ) * M :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦
    let ⟨_, hS, hnorm⟩ := exists_finProp_schur_apply k F M hM hsupp hbdd T
    (schurMultiplierCLM_eq_of_opMatrix_eq hk hS).symm ▸ hnorm

end FinitePropagationKernel

/-! ### Diagonally Invariant Kernels, Restrictions, Cutoffs, and the $\ell^1$ Bound -/

section CutoffFun

/-- Finite-support cutoff $\mathbf{1}_F f$ of a function $f : \Gamma \to \mathbb{C}$. -/
noncomputable def cutoffFun {Γ : Type*} (F : Finset Γ) (f : Γ → ℂ) (g : Γ) : ℂ := by
  classical exact if g ∈ F then f g else 0

@[simp, grind =] lemma cutoffFun_of_mem {Γ : Type*} (F : Finset Γ) (f : Γ → ℂ) {g : Γ}
    (h : g ∈ F) : cutoffFun F f g = f g := by classical simp [cutoffFun, h]
@[simp, grind =] lemma cutoffFun_of_notMem {Γ : Type*} (F : Finset Γ) (f : Γ → ℂ) {g : Γ}
    (h : g ∉ F) : cutoffFun F f g = 0 := by classical simp [cutoffFun, h]
lemma cutoffFun_apply {Γ : Type*} [DecidableEq Γ] (F : Finset Γ) (f : Γ → ℂ) (g : Γ) :
    cutoffFun F f g = if g ∈ F then f g else 0 := by by_cases h : g ∈ F <;> simp [h]

private lemma summable_equiv_mul_bound {Γ : Type*} {f : Γ → ℂ} (hf : Summable fun g : Γ ↦ ‖f g‖)
    {C : ℝ} (e : Γ ≃ Γ) {a : Γ → ℂ} (ha : ∀ z, ‖a z‖ ≤ C) :
    Summable (fun z : Γ ↦ ‖f (e z) * a z‖ * (1 : ℝ)) ∧
      ∑' z : Γ, ‖f (e z) * a z‖ * (1 : ℝ) ≤ ((∑' g : Γ, ‖f g‖) * C) * 1 := by
  have hsum_e : Summable fun z : Γ ↦ ‖f (e z)‖ * C := (e.summable_iff.mpr hf).mul_right C
  have hle : ∀ z : Γ, ‖f (e z) * a z‖ * (1 : ℝ) ≤ ‖f (e z)‖ * C := fun z ↦ by
    rw [mul_one, norm_mul]; exact mul_le_mul_of_nonneg_left (ha z) (norm_nonneg _)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum_e
  refine ⟨hsum, ?_⟩
  rw [mul_one]
  exact (hsum.tsum_le_tsum hle hsum_e).trans_eq (by rw [tsum_mul_right, e.tsum_eq fun g ↦ ‖f g‖])

end CutoffFun

section GroupSchurMultipliers

variable {Γ : Type*} [Group Γ]

/-- Diagonally invariant kernel $k_f(x, y) = f(x y^{-1})$ on a group $\Gamma$. -/
def diagKernel (f : Γ → ℂ) (x y : Γ) : ℂ := f (x * y⁻¹)
lemma diagKernel_def (f : Γ → ℂ) (x y : Γ) : diagKernel f x y = f (x * y⁻¹) := rfl
@[simp, grind =] lemma diagKernel_apply (f : Γ → ℂ) (x y : Γ) :
    diagKernel f x y = f (x * y⁻¹) := rfl

/-- Predicate asserting that $f : \Gamma \to \mathbb{C}$ induces a Schur multiplier via
$k_f(x, y) = f(x y^{-1})$. -/
abbrev IsGroupSchurMultiplier (f : Γ → ℂ) : Prop := IsSchurMultiplier (diagKernel f)
lemma isGroupSchurMultiplier_def (f : Γ → ℂ) :
    IsGroupSchurMultiplier f = IsSchurMultiplier (diagKernel f) := rfl
lemma isGroupSchurMultiplier_iff (f : Γ → ℂ) :
    IsGroupSchurMultiplier f ↔ IsSchurMultiplier (diagKernel f) := Iff.rfl

/-- Every Schur multiplier $M_k$ on $\mathcal{B}(\ell^2(\Gamma))$ preserves finite propagation. -/
lemma hasFinitePropagation_schurMultiplierCLM (k : Γ → Γ → ℂ) (hk : IsSchurMultiplier k)
    {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2} (hT : HasFinitePropagation T) :
    HasFinitePropagation (schurMultiplierCLM k hk T) :=
  let ⟨F, hF⟩ := hT
  ⟨F, fun x y h ↦ hF x y (right_ne_zero_of_mul (by rwa [opMatrix_schurMultiplierCLM] at h))⟩

/-- Every Schur multiplier $M_k$ on $\mathcal{B}(\ell^2(\Gamma))$ preserves $C^*_u(\Gamma)$. -/
theorem schurMultiplierCLM_mem_uniformRoeSubalgebra (k : Γ → Γ → ℂ) (hk : IsSchurMultiplier k)
    {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2} (hT : T ∈ uniformRoeSubalgebra Γ) :
    schurMultiplierCLM k hk T ∈ uniformRoeSubalgebra Γ := by
  have hsub : (algebraicUniformRoe Γ : Set _) ⊆
      (schurMultiplierCLM k hk) ⁻¹' (uniformRoeSubalgebra Γ : Set _) := fun _ hS ↦
    mem_uniformRoeSubalgebra_of_hasFinitePropagation
      (hasFinitePropagation_schurMultiplierCLM k hk hS)
  exact closure_minimal hsub
    ((instIsClosedUniformRoeSubalgebra Γ).preimage (schurMultiplierCLM k hk).continuous) hT

/-- Restriction of a Schur multiplier $M_k$ to the uniform Roe $C^*$-algebra $C^*_u(\Gamma)$. -/
noncomputable def schurMultiplierRoe (k : Γ → Γ → ℂ) (hk : IsSchurMultiplier k) :
    UniformRoeAlgebra Γ →L[ℂ] UniformRoeAlgebra Γ where
  toFun T := ⟨schurMultiplierCLM k hk T.1, schurMultiplierCLM_mem_uniformRoeSubalgebra k hk T.2⟩
  map_add' T S := Subtype.ext ((schurMultiplierCLM k hk).map_add T.1 S.1)
  map_smul' c T := Subtype.ext ((schurMultiplierCLM k hk).map_smul c T.1)
  cont := ((schurMultiplierCLM k hk).continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =] lemma coe_schurMultiplierRoe (k : Γ → Γ → ℂ) (hk : IsSchurMultiplier k)
    (T : UniformRoeAlgebra Γ) :
    (schurMultiplierRoe k hk T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) =
      schurMultiplierCLM k hk T.1 := rfl
@[grind =] lemma opMatrix_schurMultiplierRoe (k : Γ → Γ → ℂ) (hk : IsSchurMultiplier k)
    (T : UniformRoeAlgebra Γ) (x y : Γ) :
    opMatrix (schurMultiplierRoe k hk T).1 x y = k x y * opMatrix T.1 x y :=
  opMatrix_schurMultiplierCLM k hk T.1 x y

/-- Norm comparison $\|M_k^u\| \le \|M_k\|$. -/
theorem norm_schurMultiplierRoe_le (k : Γ → Γ → ℂ) (hk : IsSchurMultiplier k) :
    ‖schurMultiplierRoe k hk‖ ≤ ‖schurMultiplierCLM k hk‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (schurMultiplierCLM k hk)) fun T ↦
    (schurMultiplierCLM k hk).le_opNorm T.1

/-- Entrywise lower bound $|k(x, y)| \le \|M_k|_{C^*_u(\Gamma)}\|$. -/
theorem norm_entry_le_norm_schurMultiplierRoe (k : Γ → Γ → ℂ) (hk : IsSchurMultiplier k)
    (x y : Γ) : ‖k x y‖ ≤ ‖schurMultiplierRoe k hk‖ := by
  let E : UniformRoeAlgebra Γ := ⟨matrixUnit x y, matrixUnit_mem_uniformRoeSubalgebra x y⟩
  calc ‖k x y‖ = ‖opMatrix (schurMultiplierRoe k hk E).1 x y‖ := by
        rw [opMatrix_schurMultiplierRoe]; simp [E, opMatrix_matrixUnit_self]
    _ ≤ ‖schurMultiplierRoe k hk E‖ := norm_opMatrix_le _ x y
    _ ≤ ‖schurMultiplierRoe k hk‖ * ‖E‖ := (schurMultiplierRoe k hk).le_opNorm E
    _ = ‖schurMultiplierRoe k hk‖ := by rw [show ‖E‖ = 1 from norm_matrixUnit x y, mul_one]

/-- Diagonal action $M_f(\lambda_g) = f(g)\, \lambda_g$ on left regular unitaries. -/
@[simp, grind =] lemma schurMultiplierCLM_diagKernel_leftRegularCLM (f : Γ → ℂ)
    (hf : IsGroupSchurMultiplier f) (g : Γ) :
    schurMultiplierCLM (diagKernel f) hf (PaperLib.leftRegularCLM Γ g) =
      f g • PaperLib.leftRegularCLM Γ g :=
  opMatrix_injective <| by
    ext x y; rw [opMatrix_schurMultiplierCLM, opMatrix_smul, diagKernel_apply]
    by_cases hxy : x = g * y
    · subst hxy; rw [mul_inv_cancel_right, opMatrix_leftRegularCLM_of_eq rfl]
    · rw [opMatrix_leftRegularCLM_of_ne hxy, mul_zero, mul_zero]

/-- A diagonally invariant Schur multiplier preserves constant diagonals. -/
lemma hasConstantDiagonals_schurMultiplierCLM_diagKernel (f : Γ → ℂ)
    (hf : IsGroupSchurMultiplier f) {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : HasConstantDiagonals T) :
    HasConstantDiagonals (schurMultiplierCLM (diagKernel f) hf T) := fun s x y ↦ by
  simp only [opMatrix_schurMultiplierCLM, diagKernel_apply, mul_inv_rev, mul_assoc,
    mul_inv_cancel_left, hT s x y]

/-- Every diagonally invariant Schur multiplier preserves $C^*_r(\Gamma)$. -/
theorem schurMultiplierCLM_diagKernel_mem_reducedGroupCStarSubalgebra (f : Γ → ℂ)
    (hf : IsGroupSchurMultiplier f) {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2}
    (hT : T ∈ PaperLib.reducedGroupCStarSubalgebra Γ) :
    schurMultiplierCLM (diagKernel f) hf T ∈ PaperLib.reducedGroupCStarSubalgebra Γ := by
  have hsub : (algebraicReducedGroupCStar Γ : Set _) ⊆
      (schurMultiplierCLM (diagKernel f) hf) ⁻¹' (PaperLib.reducedGroupCStarSubalgebra Γ : Set _) :=
    fun _ hS ↦ by
      rw [← algebraicReducedGroupCStar_topologicalClosure_eq Γ]
      exact StarSubalgebra.le_topologicalClosure (algebraicReducedGroupCStar Γ)
        ⟨hasFinitePropagation_schurMultiplierCLM _ hf hS.1,
         hasConstantDiagonals_schurMultiplierCLM_diagKernel f hf hS.2⟩
  rw [← algebraicReducedGroupCStar_topologicalClosure_eq Γ] at hT
  exact closure_minimal hsub
    ((PaperLib.instIsClosedReducedGroupCStarSubalgebra Γ).preimage
      (schurMultiplierCLM (diagKernel f) hf).continuous) hT

/-- Restriction of a diagonally invariant Schur multiplier $M_f$ to $C^*_r(\Gamma)$. -/
noncomputable def schurMultiplierReduced (f : Γ → ℂ) (hf : IsGroupSchurMultiplier f) :
    PaperLib.ReducedGroupCStar Γ →L[ℂ] PaperLib.ReducedGroupCStar Γ where
  toFun T := ⟨schurMultiplierCLM (diagKernel f) hf T.1,
    schurMultiplierCLM_diagKernel_mem_reducedGroupCStarSubalgebra f hf T.2⟩
  map_add' T S := Subtype.ext ((schurMultiplierCLM (diagKernel f) hf).map_add T.1 S.1)
  map_smul' c T := Subtype.ext ((schurMultiplierCLM (diagKernel f) hf).map_smul c T.1)
  cont := ((schurMultiplierCLM (diagKernel f) hf).continuous.comp
    continuous_subtype_val).subtype_mk _

@[simp, grind =] lemma coe_schurMultiplierReduced (f : Γ → ℂ) (hf : IsGroupSchurMultiplier f)
    (T : PaperLib.ReducedGroupCStar Γ) :
    (schurMultiplierReduced f hf T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) =
      schurMultiplierCLM (diagKernel f) hf T.1 := rfl
@[grind =] lemma opMatrix_schurMultiplierReduced (f : Γ → ℂ) (hf : IsGroupSchurMultiplier f)
    (T : PaperLib.ReducedGroupCStar Γ) (x y : Γ) :
    opMatrix (schurMultiplierReduced f hf T).1 x y = f (x * y⁻¹) * opMatrix T.1 x y :=
  opMatrix_schurMultiplierCLM (diagKernel f) hf T.1 x y
@[simp, grind =] lemma schurMultiplierReduced_leftRegular (f : Γ → ℂ)
    (hf : IsGroupSchurMultiplier f) (g : Γ) :
    schurMultiplierReduced f hf (PaperLib.leftRegular Γ g) = f g • PaperLib.leftRegular Γ g :=
  Subtype.ext (schurMultiplierCLM_diagKernel_leftRegularCLM f hf g)

/-- Norm comparison $\|M_f^\lambda\| \le \|M_f^u\|$. -/
theorem norm_schurMultiplierReduced_le_roe (f : Γ → ℂ) (hf : IsGroupSchurMultiplier f) :
    ‖schurMultiplierReduced f hf‖ ≤ ‖schurMultiplierRoe (diagKernel f) hf‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (schurMultiplierRoe (diagKernel f) hf))
    fun T ↦ (schurMultiplierRoe (diagKernel f) hf).le_opNorm (reducedToUniformRoe Γ T)

/-- Norm comparison $\|M_f^\lambda\| \le \|M_f\|$. -/
theorem norm_schurMultiplierReduced_le (f : Γ → ℂ) (hf : IsGroupSchurMultiplier f) :
    ‖schurMultiplierReduced f hf‖ ≤ ‖schurMultiplierCLM (diagKernel f) hf‖ :=
  (norm_schurMultiplierReduced_le_roe f hf).trans (norm_schurMultiplierRoe_le (diagKernel f) hf)

private lemma norm_leftRegularCLM_eq_one (g : Γ) : ‖PaperLib.leftRegularCLM Γ g‖ = 1 :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul, PaperLib.norm_leftRegularCLM_apply])
    (by have h := (PaperLib.leftRegularCLM Γ g).le_opNorm (PaperLib.ell2Basis Γ 1)
        rwa [PaperLib.norm_leftRegularCLM_apply, PaperLib.norm_ell2Basis, mul_one] at h)

/-- Entrywise lower bound $|f(g)| \le \|M_f^\lambda\|$. -/
theorem norm_entry_le_norm_schurMultiplierReduced (f : Γ → ℂ) (hf : IsGroupSchurMultiplier f)
    (g : Γ) : ‖f g‖ ≤ ‖schurMultiplierReduced f hf‖ := by
  have hle := (schurMultiplierReduced f hf).le_opNorm (PaperLib.leftRegular Γ g)
  rwa [schurMultiplierReduced_leftRegular, norm_smul,
    show ‖PaperLib.leftRegular Γ g‖ = 1 from norm_leftRegularCLM_eq_one g, mul_one, mul_one] at hle

/-- Finite-tube cutoff $r_F(k)(x, y) = \mathbf{1}_{x y^{-1} \in F}\, k(x, y)$. -/
noncomputable def cutoffKernel (F : Finset Γ) (k : Γ → Γ → ℂ) (x y : Γ) : ℂ := by
  classical exact if x * y⁻¹ ∈ F then k x y else 0

@[simp, grind =] lemma cutoffKernel_of_mem (F : Finset Γ) (k : Γ → Γ → ℂ) {x y : Γ}
    (h : x * y⁻¹ ∈ F) : cutoffKernel F k x y = k x y := by classical simp [cutoffKernel, h]
@[simp, grind =] lemma cutoffKernel_of_notMem (F : Finset Γ) (k : Γ → Γ → ℂ) {x y : Γ}
    (h : x * y⁻¹ ∉ F) : cutoffKernel F k x y = 0 := by classical simp [cutoffKernel, h]
lemma cutoffKernel_apply [DecidableEq Γ] (F : Finset Γ) (k : Γ → Γ → ℂ) (x y : Γ) :
    cutoffKernel F k x y = if x * y⁻¹ ∈ F then k x y else 0 := by
  by_cases h : x * y⁻¹ ∈ F <;> simp [h]
@[simp] lemma diagKernel_cutoffFun (F : Finset Γ) (f : Γ → ℂ) :
    diagKernel (cutoffFun F f) = cutoffKernel F (diagKernel f) := by
  ext x y; by_cases h : x * y⁻¹ ∈ F <;> simp [h]

/-- The finite-tube cutoff of any uniformly bounded kernel is a Schur multiplier. -/
theorem isSchurMultiplier_cutoffKernel_of_bdd (F : Finset Γ) (k : Γ → Γ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hbdd : ∀ x y : Γ, ‖k x y‖ ≤ M) : IsSchurMultiplier (cutoffKernel F k) :=
  isSchurMultiplier_of_finite_propagation (cutoffKernel F k) F M hM
    (fun _ _ h ↦ by_contra fun hnot ↦ h (cutoffKernel_of_notMem F k hnot))
    (fun x y ↦ by
      by_cases h : x * y⁻¹ ∈ F
      · rw [cutoffKernel_of_mem F k h]; exact hbdd x y
      · rw [cutoffKernel_of_notMem F k h, norm_zero]; exact hM)

/-- The finite-tube cutoff of any Schur multiplier kernel is a Schur multiplier. -/
theorem isSchurMultiplier_cutoffKernel (F : Finset Γ) (k : Γ → Γ → ℂ) (hk : IsSchurMultiplier k) :
    IsSchurMultiplier (cutoffKernel F k) :=
  isSchurMultiplier_cutoffKernel_of_bdd F k ‖schurMultiplierCLM k hk‖
    (norm_nonneg (schurMultiplierCLM k hk)) (norm_entry_le_norm_schurMultiplierCLM k hk)

/-- The finite-tube cutoff Schur multiplier $r_F(M_k)$ on $C^*_u(\Gamma)$. -/
noncomputable def cutoffSchurMultiplierRoe (F : Finset Γ) (k : Γ → Γ → ℂ)
    (hk : IsSchurMultiplier k) : UniformRoeAlgebra Γ →L[ℂ] UniformRoeAlgebra Γ :=
  schurMultiplierRoe (cutoffKernel F k) (isSchurMultiplier_cutoffKernel F k hk)

private lemma exists_summable_schur_apply {f : Γ → ℂ} (hf : Summable fun g : Γ ↦ ‖f g‖)
    (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :
    ∃ S : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2,
      (∀ x y, opMatrix S x y = diagKernel f x y * opMatrix T x y) ∧
        ‖S‖ ≤ (∑' g : Γ, ‖f g‖) * ‖T‖ := by
  have htsum : 0 ≤ ∑' g : Γ, ‖f g‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  refine ⟨clmOfWeightedSchurTest (fun x y ↦ diagKernel f x y * opMatrix T x y)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
      ((∑' g : Γ, ‖f g‖) * ‖T‖) ((∑' g : Γ, ‖f g‖) * ‖T‖)
      (mul_nonneg htsum (norm_nonneg T)) (mul_nonneg htsum (norm_nonneg T))
      (fun x ↦ by simpa [diagKernel_apply] using
        summable_equiv_mul_bound hf ((Equiv.inv Γ).trans (Equiv.mulLeft x)) (norm_opMatrix_le T x))
      (fun y ↦ by simpa [diagKernel_apply] using
        summable_equiv_mul_bound hf (Equiv.mulRight y⁻¹) (fun x ↦ norm_opMatrix_le T x y)),
    fun x y ↦ by rw [opMatrix_clmOfWeightedSchurTest],
    (norm_clmOfWeightedSchurTest_le ..).trans_eq
      (Real.sqrt_mul_self (mul_nonneg htsum (norm_nonneg T)))⟩

/-- Every $\ell^1$ function $f : \Gamma \to \mathbb{C}$ induces a group Schur multiplier. -/
theorem isGroupSchurMultiplier_of_summable_norm {f : Γ → ℂ} (hf : Summable fun g : Γ ↦ ‖f g‖) :
    IsGroupSchurMultiplier f := fun T ↦
  let ⟨S, hS, _⟩ := exists_summable_schur_apply hf T; ⟨S, hS⟩

/-- $\ell^1$ Schur multiplier bound $\|M_f\| \le \sum_g |f(g)|$ on $\mathcal{B}(\ell^2(\Gamma))$. -/
theorem norm_schurMultiplierCLM_diagKernel_le_tsum {f : Γ → ℂ} (hf : Summable fun g : Γ ↦ ‖f g‖)
    (hM : IsGroupSchurMultiplier f := isGroupSchurMultiplier_of_summable_norm hf) :
    ‖schurMultiplierCLM (diagKernel f) hM‖ ≤ ∑' g : Γ, ‖f g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun _ ↦ norm_nonneg _) fun T ↦
    let ⟨_, hS, hnorm⟩ := exists_summable_schur_apply hf T
    (schurMultiplierCLM_eq_of_opMatrix_eq hM hS).symm ▸ hnorm

/-- $\ell^1$ Schur multiplier bound $\|M_f^u\| \le \sum_g |f(g)|$ on $C^*_u(\Gamma)$. -/
theorem norm_schurMultiplierRoe_diagKernel_le_tsum {f : Γ → ℂ} (hf : Summable fun g : Γ ↦ ‖f g‖)
    (hM : IsGroupSchurMultiplier f := isGroupSchurMultiplier_of_summable_norm hf) :
    ‖schurMultiplierRoe (diagKernel f) hM‖ ≤ ∑' g : Γ, ‖f g‖ :=
  (norm_schurMultiplierRoe_le (diagKernel f) hM).trans
    (norm_schurMultiplierCLM_diagKernel_le_tsum hf hM)

/-- $\ell^1$ Schur multiplier bound $\|M_f^\lambda\| \le \sum_g |f(g)|$ on $C^*_r(\Gamma)$. -/
theorem norm_schurMultiplierReduced_diagKernel_le_tsum {f : Γ → ℂ}
    (hf : Summable fun g : Γ ↦ ‖f g‖)
    (hM : IsGroupSchurMultiplier f := isGroupSchurMultiplier_of_summable_norm hf) :
    ‖schurMultiplierReduced f hM‖ ≤ ∑' g : Γ, ‖f g‖ :=
  (norm_schurMultiplierReduced_le f hM).trans (norm_schurMultiplierCLM_diagKernel_le_tsum hf hM)

/-- Every element $f \in \ell^1(\Gamma, \mathbb{C})$ induces a group Schur multiplier. -/
theorem isGroupSchurMultiplier_of_memℓp_one (f : lp (fun _ : Γ ↦ ℂ) 1) :
    IsGroupSchurMultiplier (f : Γ → ℂ) :=
  isGroupSchurMultiplier_of_summable_norm <| by
    simpa using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)

/-- Operator-norm bound $\|M_f\| \le \|f\|_1$ for $f \in \ell^1(\Gamma, \mathbb{C})$. -/
theorem norm_schurMultiplierCLM_diagKernel_le_lp_one (f : lp (fun _ : Γ ↦ ℂ) 1) :
    ‖schurMultiplierCLM (diagKernel (f : Γ → ℂ))
      (isGroupSchurMultiplier_of_memℓp_one f)‖ ≤ ‖f‖ := by
  have hsum : Summable fun g : Γ ↦ ‖f g‖ := by
    simpa using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
  exact (norm_schurMultiplierCLM_diagKernel_le_tsum hsum _).trans_eq <| by
    simpa using (lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) f).symm

/-- Every finitely supported cutoff `cutoffFun F f` defines a group Schur multiplier. -/
theorem isGroupSchurMultiplier_cutoffFun (F : Finset Γ) (f : Γ → ℂ) :
    IsGroupSchurMultiplier (cutoffFun F f) :=
  isGroupSchurMultiplier_of_summable_norm <|
    summable_of_ne_finset_zero (s := F) fun g hg ↦ by simp [cutoffFun_of_notMem F f hg]

/-- The finite-support cutoff Schur multiplier $r_F(M_f)$ on $C^*_r(\Gamma)$. -/
noncomputable def cutoffSchurMultiplierReduced (F : Finset Γ) (f : Γ → ℂ) :
    PaperLib.ReducedGroupCStar Γ →L[ℂ] PaperLib.ReducedGroupCStar Γ :=
  schurMultiplierReduced (cutoffFun F f) (isGroupSchurMultiplier_cutoffFun F f)

end GroupSchurMultipliers

/-! ### Hilbert-Space Compression Engine -/

section CompressionEngine

private lemma lp_summable_sq {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (f : lp E 2) : Summable fun i : ι ↦ ‖f i‖ ^ 2 := by
  simpa [Real.rpow_two] using
    (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
private lemma lp_norm_sq_eq_tsum {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (f : lp E 2) : ‖f‖ ^ 2 = ∑' i : ι, ‖f i‖ ^ 2 := by
  simpa [Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f
private lemma lp_memℓp_two_of_summable_sq {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {f : ∀ i, E i} (hf : Summable fun i ↦ ‖f i‖ ^ 2) :
    Memℓp f 2 := (memℓp_gen_iff (by norm_num)).mpr (by simpa [Real.rpow_two] using hf)
private lemma lp_finset_sum_apply {ι κ : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (s : Finset κ) (f : κ → lp E 2) (i : ι) : (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private lemma diagAmplify_summable_sq {A B ι : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (F : lp (fun _ : ι ↦ lp (fun _ : B ↦ ℂ) 2) 2) : Summable fun i : ι ↦ ‖T (F i)‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun i ↦ by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)
    ((lp_summable_sq F).mul_left (‖T‖ ^ 2))
private noncomputable def diagAmplifyCLM {A B : Type*} (ι : Type*)
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    lp (fun _ : ι ↦ lp (fun _ : B ↦ ℂ) 2) 2 →L[ℂ]
      lp (fun _ : ι ↦ lp (fun _ : A ↦ ℂ) 2) 2 :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ ⟨fun i ↦ T (F i), lp_memℓp_two_of_summable_sq (diagAmplify_summable_sq T F)⟩
      map_add' := fun F G ↦ Subtype.ext <| funext fun i ↦ map_add T (F i) (G i)
      map_smul' := fun c F ↦ Subtype.ext <| funext fun i ↦ map_smul T c (F i) }
    ‖T‖
    fun F ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg F))).mp <| by
      let y : lp (fun _ : ι ↦ lp (fun _ : A ↦ ℂ) 2) 2 :=
        ⟨fun i ↦ T (F i), lp_memℓp_two_of_summable_sq (diagAmplify_summable_sq T F)⟩
      change ‖y‖ ^ 2 ≤ (‖T‖ * ‖F‖) ^ 2
      rw [lp_norm_sq_eq_tsum y, mul_pow, lp_norm_sq_eq_tsum F, ← tsum_mul_left]
      exact (diagAmplify_summable_sq T F).tsum_le_tsum (fun i ↦ by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)
        ((lp_summable_sq F).mul_left (‖T‖ ^ 2))
private noncomputable def diagAmplifyStarAlgHom (Γ ι : Type*) :
    (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) →⋆ₐ[ℂ]
      (lp (fun _ : ι ↦ lp (fun _ : Γ ↦ ℂ) 2) 2 →L[ℂ]
        lp (fun _ : ι ↦ lp (fun _ : Γ ↦ ℂ) 2) 2) where
  toFun := diagAmplifyCLM ι
  map_one' := ContinuousLinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl
  map_mul' _ _ := ContinuousLinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl
  map_zero' := ContinuousLinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl
  commutes' c := ContinuousLinearMap.ext fun F ↦ Subtype.ext <| funext fun i ↦ by
    change (algebraMap ℂ (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) c) (F i) = (c • F) i
    rw [Algebra.algebraMap_eq_smul_one]; rfl
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun F G ↦ ?_
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun i ↦ ?_
    change ⟪(star T) (F i), G i⟫_ℂ = ⟪F i, T (G i)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

section FeatureCompression
variable {A H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private noncomputable def featureSlice (b : HilbertBasis ι ℂ H) (φ : A → H) {M : ℝ}
    (hφ : ∀ x, ‖φ x‖ ≤ M) (f : lp (fun _ : A ↦ ℂ) 2) (i : ι) : lp (fun _ : A ↦ ℂ) 2 :=
  ⟨fun x ↦ ⟪b i, φ x⟫_ℂ * f x, lp_memℓp_two_of_summable_sq <|
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ by
      rw [norm_mul, mul_pow]
      have hb : ‖⟪b i, φ x⟫_ℂ‖ ≤ M :=
        (norm_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul]; exact hφ x)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _))
      ((lp_summable_sq f).mul_left (M ^ 2))⟩
private lemma featureSlice_summable_and_le (b : HilbertBasis ι ℂ H) (φ : A → H) {M : ℝ}
    (hφ : ∀ x, ‖φ x‖ ≤ M) (f : lp (fun _ : A ↦ ℂ) 2) :
    Summable (fun i : ι ↦ ‖featureSlice b φ hφ f i‖ ^ 2) ∧
      ∑' i : ι, ‖featureSlice b φ hφ f i‖ ^ 2 ≤ M ^ 2 * ‖f‖ ^ 2 := by
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, ‖featureSlice b φ hφ f i‖ ^ 2 ≤ M ^ 2 * ‖f‖ ^ 2 := fun s ↦ by
    have hterm : ∀ i ∈ s, Summable fun x : A ↦ ‖⟪b i, φ x⟫_ℂ‖ ^ 2 * ‖f x‖ ^ 2 := fun i _ ↦ by
      simpa [featureSlice, norm_mul, mul_pow] using lp_summable_sq (featureSlice b φ hφ f i)
    have hstep : ∑ i ∈ s, ‖featureSlice b φ hφ f i‖ ^ 2 =
        ∑' x : A, (∑ i ∈ s, ‖⟪b i, φ x⟫_ℂ‖ ^ 2) * ‖f x‖ ^ 2 :=
      (Finset.sum_congr rfl fun i _ ↦
        (lp_norm_sq_eq_tsum _).trans (tsum_congr fun x ↦ by simp [featureSlice, mul_pow])).trans <|
      (Summable.tsum_finsetSum hterm).symm.trans (tsum_congr fun x ↦ (Finset.sum_mul ..).symm)
    rw [hstep, lp_norm_sq_eq_tsum f, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right
        ((b.orthonormal.sum_inner_products_le (φ x)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hφ x) 2)) (sq_nonneg _))
      ((summable_sum hterm).congr fun x ↦ (Finset.sum_mul ..).symm)
      ((lp_summable_sq f).mul_left (M ^ 2))
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
private noncomputable def featureCompressionCLM (b : HilbertBasis ι ℂ H) (φ : A → H) {M : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ x, ‖φ x‖ ≤ M) :
    lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ lp (fun _ : A ↦ ℂ) 2) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨featureSlice b φ hφ f,
        lp_memℓp_two_of_summable_sq (featureSlice_summable_and_le b φ hφ f).1⟩
      map_add' := fun f g ↦ Subtype.ext <| funext fun i ↦ Subtype.ext <| funext fun x ↦ by
        change ⟪b i, φ x⟫_ℂ * (f x + g x) = ⟪b i, φ x⟫_ℂ * f x + ⟪b i, φ x⟫_ℂ * g x; ring
      map_smul' := fun c f ↦ Subtype.ext <| funext fun i ↦ Subtype.ext <| funext fun x ↦ by
        change ⟪b i, φ x⟫_ℂ * (c * f x) = c * (⟪b i, φ x⟫_ℂ * f x); ring }
    M
    fun f ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg f))).mp <| by
      let y : lp (fun _ : ι ↦ lp (fun _ : A ↦ ℂ) 2) 2 :=
        ⟨featureSlice b φ hφ f,
          lp_memℓp_two_of_summable_sq (featureSlice_summable_and_le b φ hφ f).1⟩
      change ‖y‖ ^ 2 ≤ (M * ‖f‖) ^ 2
      rw [lp_norm_sq_eq_tsum y, mul_pow]; exact (featureSlice_summable_and_le b φ hφ f).2
private lemma featureCompressionCLM_ell2Basis (b : HilbertBasis ι ℂ H) (φ : A → H) {M : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ x, ‖φ x‖ ≤ M) (x : A) (i : ι) :
    featureCompressionCLM b φ hM hφ (PaperLib.ell2Basis A x) i =
      ⟪b i, φ x⟫_ℂ • PaperLib.ell2Basis A x := by
  ext z; change ⟪b i, φ z⟫_ℂ * PaperLib.ell2Basis A x z = ⟪b i, φ x⟫_ℂ * PaperLib.ell2Basis A x z
  by_cases hzx : z = x
  · subst hzx; rfl
  · rw [PaperLib.ell2Basis_apply_of_ne hzx, mul_zero, mul_zero]
end FeatureCompression

private lemma opMatrix_featureCompression_comp {A B H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (φ : A → H) (ψ : B → H) {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hφ : ∀ x, ‖φ x‖ ≤ M₁) (hψ : ∀ y, ‖ψ y‖ ≤ M₂)
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) (x : A) (y : B) :
    opMatrix ((featureCompressionCLM b φ hM₁ hφ).adjoint.comp
        ((diagAmplifyCLM ι T).comp (featureCompressionCLM b ψ hM₂ hψ))) x y =
      ⟪φ x, ψ y⟫_ℂ * opMatrix T x y := by
  rw [opMatrix_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum]
  have hterm : ∀ i : ι,
      ⟪featureCompressionCLM b φ hM₁ hφ (PaperLib.ell2Basis A x) i,
        diagAmplifyCLM ι T (featureCompressionCLM b ψ hM₂ hψ (PaperLib.ell2Basis B y)) i⟫_ℂ =
      (⟪φ x, b i⟫_ℂ * ⟪b i, ψ y⟫_ℂ) * opMatrix T x y := fun i ↦ by
    change ⟪featureCompressionCLM b φ hM₁ hφ (PaperLib.ell2Basis A x) i,
      T (featureCompressionCLM b ψ hM₂ hψ (PaperLib.ell2Basis B y) i)⟫_ℂ = _
    rw [featureCompressionCLM_ell2Basis, featureCompressionCLM_ell2Basis, map_smul,
      inner_smul_left, inner_smul_right, inner_conj_symm, opMatrix_def]; ring
  simp_rw [hterm, tsum_mul_right, b.tsum_inner_mul_inner]

end CompressionEngine

/-! ### Haagerup's Completely Positive Schur Multiplier Theorem -/

section HaagerupCP

private lemma restrictCP_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] [StarOrderedRing S] (Φ : A →CP A)
    (L : S →ₗ[ℂ] S) (hL : ∀ a : S, (L a : A) = Φ a.1) (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) S) (hM : 0 ≤ M) : 0 ≤ M.map L := by
  have hΦ := Φ.map_cstarMatrix_nonneg _
    (map_nonneg (CStarMatrix.mapₙₐ S.subtype.toNonUnitalStarAlgHom) hM)
  have heq : (M.map L).map S.subtype =
      (CStarMatrix.mapₙₐ S.subtype.toNonUnitalStarAlgHom M).map Φ :=
    CStarMatrix.ext fun i j ↦ hL (M i j)
  rw [← heq, CStarMatrix.nonneg_iff_forall_sum_nonneg] at hΦ
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
  change (0 : A) ≤ S.subtype (∑ i : Fin k, ∑ j : Fin k, star (x i) * (M.map L) i j * x j)
  simpa only [map_sum, map_mul, map_star, CStarMatrix.map_apply] using hΦ (fun i ↦ S.subtype (x i))

private lemma exists_compressionCP_of_isPositiveType {Γ : Type*} [Group Γ] {φ : Γ → ℂ}
    (hφ : Group.IsPositiveType φ) :
    ∃ Φ : (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) →CP
        (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2),
      ∀ T x y, opMatrix (Φ T) x y = diagKernel φ x y * opMatrix T x y := by
  have hpsd := hφ.posSemidef_inv_mul
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ hpsd.KolmogorovSpace
  let v : Γ → hpsd.KolmogorovSpace := fun x ↦ hpsd.kolmogorovFeature x⁻¹
  have hv_norm : ∀ x : Γ, ‖v x‖ ≤ Real.sqrt (φ 1).re := fun x ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (v x)), show ‖v x‖ ^ 2 = (φ 1).re by
      simpa [v] using hpsd.norm_kolmogorovFeature_sq x⁻¹]
  let V := featureCompressionCLM b v (Real.sqrt_nonneg _) hv_norm
  refine ⟨compressionCP (diagAmplifyStarAlgHom Γ ι).toNonUnitalStarAlgHom V, fun T x y ↦ ?_⟩
  change opMatrix (V.adjoint.comp ((diagAmplifyCLM ι T).comp V)) x y = _
  rw [opMatrix_featureCompression_comp]
  dsimp only [v]; rw [hpsd.inner_kolmogorovFeature, Matrix.of_apply, inv_inv, diagKernel_apply]

private lemma norm_cp_of_map_one {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Nontrivial A] (Φ : A →CP A) {c : ℂ} (h1 : Φ 1 = c • 1) : ‖Φ.toContinuousLinearMap‖ = ‖c‖ := by
  rw [CompletelyPositiveMap.norm_toContinuousLinearMap, h1, norm_smul, norm_one, mul_one]

variable {Γ : Type*} [Group Γ]

/-- Every positive-definite function $\varphi : \Gamma \to \mathbb{C}$ induces a group Schur
multiplier on $\mathcal{B}(\ell^2(\Gamma))$. -/
theorem isGroupSchurMultiplier_of_isPositiveType {φ : Γ → ℂ} (hφ : Group.IsPositiveType φ) :
    IsGroupSchurMultiplier φ :=
  let ⟨Φ, hΦ⟩ := exists_compressionCP_of_isPositiveType hφ; fun T ↦ ⟨Φ T, hΦ T⟩

variable (φ : Γ → ℂ) (hφ : Group.IsPositiveType φ)

/-- **Haagerup's completely positive Schur multiplier** on $\mathcal{B}(\ell^2(\Gamma))$. -/
noncomputable def schurMultiplierCP :
    (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) →CP
      (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) where
  toLinearMap := (schurMultiplierCLM (diagKernel φ)
    (isGroupSchurMultiplier_of_isPositiveType hφ)).toLinearMap
  map_cstarMatrix_nonneg' _ M hM := by
    obtain ⟨Φ, hΦ⟩ := exists_compressionCP_of_isPositiveType hφ
    have hmap : M.map (schurMultiplierCLM (diagKernel φ)
        (isGroupSchurMultiplier_of_isPositiveType hφ)).toLinearMap = M.map Φ :=
      CStarMatrix.ext fun i j ↦ schurMultiplierCLM_eq_of_opMatrix_eq _ (hΦ (M i j))
    exact hmap ▸ Φ.map_cstarMatrix_nonneg M hM

@[simp, grind =] lemma schurMultiplierCP_apply
    (T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) : schurMultiplierCP φ hφ T =
      schurMultiplierCLM (diagKernel φ) (isGroupSchurMultiplier_of_isPositiveType hφ) T := rfl
lemma toContinuousLinearMap_schurMultiplierCP : (schurMultiplierCP φ hφ).toContinuousLinearMap =
    schurMultiplierCLM (diagKernel φ) (isGroupSchurMultiplier_of_isPositiveType hφ) :=
  ContinuousLinearMap.ext fun _ ↦ rfl
lemma schurMultiplierCP_one :
    schurMultiplierCP φ hφ 1 = φ 1 • (1 : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) := by
  rw [schurMultiplierCP_apply]; refine schurMultiplierCLM_eq_of_opMatrix_eq _ fun x y ↦ ?_
  rw [opMatrix_smul, diagKernel_apply]
  by_cases hxy : x = y
  · subst hxy; simp [opMatrix_one_self]
  · simp [opMatrix_one_of_ne hxy]

/-- **Haagerup's completely positive Schur multiplier** restricted to $C^*_u(\Gamma)$. -/
noncomputable def schurMultiplierRoeCP : UniformRoeAlgebra Γ →CP UniformRoeAlgebra Γ where
  toLinearMap := (schurMultiplierRoe (diagKernel φ)
    (isGroupSchurMultiplier_of_isPositiveType hφ)).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    exact restrictCP_nonneg (uniformRoeSubalgebra Γ) (schurMultiplierCP φ hφ) _ (fun _ ↦ rfl) k M hM

@[simp, grind =] lemma schurMultiplierRoeCP_apply (T : UniformRoeAlgebra Γ) :
    schurMultiplierRoeCP φ hφ T =
      schurMultiplierRoe (diagKernel φ) (isGroupSchurMultiplier_of_isPositiveType hφ) T := rfl
lemma toContinuousLinearMap_schurMultiplierRoeCP :
    (schurMultiplierRoeCP φ hφ).toContinuousLinearMap =
      schurMultiplierRoe (diagKernel φ) (isGroupSchurMultiplier_of_isPositiveType hφ) :=
  ContinuousLinearMap.ext fun _ ↦ rfl
lemma schurMultiplierRoeCP_one :
    schurMultiplierRoeCP φ hφ 1 = φ 1 • (1 : UniformRoeAlgebra Γ) :=
  Subtype.ext (schurMultiplierCP_one φ hφ)

/-- **Haagerup's completely positive Schur multiplier** restricted to $C^*_r(\Gamma)$. -/
noncomputable def schurMultiplierReducedCP :
    PaperLib.ReducedGroupCStar Γ →CP PaperLib.ReducedGroupCStar Γ where
  toLinearMap := (schurMultiplierReduced φ
    (isGroupSchurMultiplier_of_isPositiveType hφ)).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    exact restrictCP_nonneg (PaperLib.reducedGroupCStarSubalgebra Γ) (schurMultiplierCP φ hφ) _
      (fun _ ↦ rfl) k M hM

@[simp, grind =] lemma schurMultiplierReducedCP_apply (T : PaperLib.ReducedGroupCStar Γ) :
    schurMultiplierReducedCP φ hφ T =
      schurMultiplierReduced φ (isGroupSchurMultiplier_of_isPositiveType hφ) T := rfl
lemma toContinuousLinearMap_schurMultiplierReducedCP :
    (schurMultiplierReducedCP φ hφ).toContinuousLinearMap =
      schurMultiplierReduced φ (isGroupSchurMultiplier_of_isPositiveType hφ) :=
  ContinuousLinearMap.ext fun _ ↦ rfl
lemma schurMultiplierReducedCP_one :
    schurMultiplierReducedCP φ hφ 1 = φ 1 • (1 : PaperLib.ReducedGroupCStar Γ) :=
  Subtype.ext (schurMultiplierCP_one φ hφ)

private lemma nontrivial_subalg (S : StarSubalgebra ℂ (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ]
    lp (fun _ : Γ ↦ ℂ) 2)) : Nontrivial S := ⟨⟨1, 0, fun h ↦ PaperLib.ell2Basis_ne_zero (1 : Γ)
  (by simpa using DFunLike.congr_fun (congrArg Subtype.val h) (PaperLib.ell2Basis Γ 1))⟩⟩

/-- Haagerup norm identity $\|M_\varphi\| = \mathrm{Re}\,\varphi(1)$ on $\mathcal{B}(\ell^2)$. -/
theorem norm_schurMultiplierCP : ‖(schurMultiplierCP φ hφ).toContinuousLinearMap‖ = (φ 1).re := by
  have : Nontrivial (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :=
    ⟨⟨1, 0, fun h ↦ PaperLib.ell2Basis_ne_zero (1 : Γ)
      (by simpa using DFunLike.congr_fun h (PaperLib.ell2Basis Γ 1))⟩⟩
  exact (norm_cp_of_map_one _ (schurMultiplierCP_one φ hφ)).trans hφ.norm_one_eq_re_one
/-- Haagerup cb-norm identity $\|M_\varphi\|_{\mathrm{cb}} = \mathrm{Re}\,\varphi(1)$. -/
theorem norm_schurMultiplierCP_cb :
    ‖(schurMultiplierCP φ hφ).toCompletelyBoundedMap‖ = (φ 1).re :=
  (CompletelyPositiveMap.norm_toCompletelyBoundedMap_eq_opNorm _).trans
    (norm_schurMultiplierCP φ hφ)
/-- Generalized Haagerup norm identity $\|M_\varphi^u\| = \mathrm{Re}\,\varphi(1)$. -/
theorem norm_schurMultiplierRoeCP :
    ‖(schurMultiplierRoeCP φ hφ).toContinuousLinearMap‖ = (φ 1).re := by
  have : Nontrivial (UniformRoeAlgebra Γ) := nontrivial_subalg _
  exact (norm_cp_of_map_one _ (schurMultiplierRoeCP_one φ hφ)).trans hφ.norm_one_eq_re_one
/-- Generalized Haagerup cb-norm identity $\|M_\varphi^u\|_{\mathrm{cb}} = \mathrm{Re}\,\varphi(1)$.
-/
theorem norm_schurMultiplierRoeCP_cb :
    ‖(schurMultiplierRoeCP φ hφ).toCompletelyBoundedMap‖ = (φ 1).re :=
  (CompletelyPositiveMap.norm_toCompletelyBoundedMap_eq_opNorm _).trans
    (norm_schurMultiplierRoeCP φ hφ)
/-- Haagerup norm identity $\|M_\varphi^\lambda\| = \mathrm{Re}\,\varphi(1)$. -/
theorem norm_schurMultiplierReducedCP :
    ‖(schurMultiplierReducedCP φ hφ).toContinuousLinearMap‖ = (φ 1).re := by
  have : Nontrivial (PaperLib.ReducedGroupCStar Γ) := nontrivial_subalg _
  exact (norm_cp_of_map_one _ (schurMultiplierReducedCP_one φ hφ)).trans hφ.norm_one_eq_re_one
/-- Haagerup cb-norm identity $\|M_\varphi^\lambda\|_{\mathrm{cb}} = \mathrm{Re}\,\varphi(1)$. -/
theorem norm_schurMultiplierReducedCP_cb :
    ‖(schurMultiplierReducedCP φ hφ).toCompletelyBoundedMap‖ = (φ 1).re :=
  (CompletelyPositiveMap.norm_toCompletelyBoundedMap_eq_opNorm _).trans
    (norm_schurMultiplierReducedCP φ hφ)

end HaagerupCP

/-! ### Grothendieck's Factorization Characterization of Schur Multipliers -/

section GrothendieckFactorization

open scoped Matrix.Norms.L2Operator

private noncomputable def piLpDiagCLM {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (m : ℕ) (U : E₁ →L[ℂ] E₂) :
    PiLp 2 (fun _ : Fin m ↦ E₁) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ E₂) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ WithLp.toLp 2 (fun p : Fin m ↦ U (ξ p))
      map_add' := fun ξ η ↦ PiLp.ext fun p ↦ map_add U (ξ p) (η p)
      map_smul' := fun c ξ ↦ PiLp.ext fun p ↦ map_smul U c (ξ p) }
    ‖U‖
    fun ξ ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg U) (norm_nonneg ξ))).mp <| by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      change ‖U (ξ p)‖ ^ 2 ≤ ‖U‖ ^ 2 * ‖ξ p‖ ^ 2
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (U.le_opNorm (ξ p)) 2

private lemma piLp_lp_norm_sq_eq_tsum {ι E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (ξ : PiLp 2 (fun _ : Fin k ↦ lp (fun _ : ι ↦ E) 2)) :
    Summable (fun i : ι ↦
      ‖(WithLp.toLp 2 (fun p : Fin k ↦ ξ p i) : PiLp 2 (fun _ : Fin k ↦ E))‖ ^ 2) ∧
      ‖ξ‖ ^ 2 = ∑' i : ι,
        ‖(WithLp.toLp 2 (fun p : Fin k ↦ ξ p i) : PiLp 2 (fun _ : Fin k ↦ E))‖ ^ 2 := by
  have hp : ∀ p : Fin k, Summable fun i : ι ↦ ‖ξ p i‖ ^ 2 := fun p ↦ lp_summable_sq (ξ p)
  refine ⟨(summable_sum (s := Finset.univ) fun p _ ↦ hp p).congr fun i ↦ by
      simp [PiLp.norm_sq_eq_of_L2], ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_congr rfl fun p _ ↦ lp_norm_sq_eq_tsum (ξ p),
    (Summable.tsum_finsetSum (fun p _ ↦ hp p)).symm]
  exact tsum_congr fun i ↦ by simp [PiLp.norm_sq_eq_of_L2]

private lemma norm_blockCLM_diagAmplifyCLM_le {A B : Type*} (ι : Type*) {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) (lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)) :
    ‖ContinuousLinearMap.blockCLM (X.map (diagAmplifyCLM ι))‖ ≤
      ‖ContinuousLinearMap.blockCLM X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
  let ξs : ι → PiLp 2 (fun _ : Fin n ↦ lp (fun _ : B ↦ ℂ) 2) :=
    fun i ↦ WithLp.toLp 2 (fun q : Fin n ↦ ξ q i)
  let Y := ContinuousLinearMap.blockCLM (X.map (diagAmplifyCLM ι)) ξ
  have hY : ∀ i : ι,
      (WithLp.toLp 2 (fun p : Fin m ↦ Y p i) : PiLp 2 (fun _ : Fin m ↦ lp (fun _ : A ↦ ℂ) 2)) =
        ContinuousLinearMap.blockCLM X (ξs i) := fun i ↦ PiLp.ext fun p ↦ by
    change Y p i = _; simp only [Y, ContinuousLinearMap.blockCLM_apply, Matrix.map_apply]
    rw [lp_finset_sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  obtain ⟨hsum_ξ, hnorm_ξ⟩ := piLp_lp_norm_sq_eq_tsum ξ
  obtain ⟨hsum_Y, hnorm_Y⟩ := piLp_lp_norm_sq_eq_tsum Y
  simp_rw [hY] at hsum_Y hnorm_Y
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  change ‖Y‖ ^ 2 ≤ (‖ContinuousLinearMap.blockCLM X‖ * ‖ξ‖) ^ 2
  rw [hnorm_Y, mul_pow, hnorm_ξ, ← tsum_mul_left]
  exact hsum_Y.tsum_le_tsum (fun i ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.blockCLM X).le_opNorm (ξs i)) 2)
    (hsum_ξ.mul_left _)

/-- Any kernel $k : A \to B \to \mathbb{C}$ admitting a bounded Hilbert-space inner-product
factorization $k(x, y) = \langle \varphi_x, \psi_y \rangle$ induces a Schur multiplier. -/
theorem isSchurMultiplier_of_inner_factorization {A B H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : A → B → ℂ} (φ : A → H) (ψ : B → H)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hφ : ∀ x, ‖φ x‖ ≤ M₁) (hψ : ∀ y, ‖ψ y‖ ≤ M₂)
    (hk : ∀ x y, k x y = ⟪φ x, ψ y⟫_ℂ) : IsSchurMultiplier k := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  exact fun T ↦ ⟨(featureCompressionCLM b φ hM₁ hφ).adjoint.comp
      ((diagAmplifyCLM ι T).comp (featureCompressionCLM b ψ hM₂ hψ)),
    fun x y ↦ by rw [opMatrix_featureCompression_comp, hk x y]⟩

/-- Complete-boundedness estimate $\|M_k\|_{\mathrm{cb}} \le M_1 M_2$ from a bounded Hilbert-space
factorization. -/
theorem ecbNorm_schurMultiplierCLM_le_of_inner_factorization {A B H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {k : A → B → ℂ}
    (φ : A → H) (ψ : B → H) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ : ∀ x, ‖φ x‖ ≤ M₁) (hψ : ∀ y, ‖ψ y‖ ≤ M₂) (hk : ∀ x y, k x y = ⟪φ x, ψ y⟫_ℂ)
    (hM : IsSchurMultiplier k :=
      isSchurMultiplier_of_inner_factorization φ ψ hM₁ hM₂ hφ hψ hk) :
    (schurMultiplierCLM k hM).ecbNorm ≤ ENNReal.ofReal (M₁ * M₂) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let V := featureCompressionCLM b φ hM₁ hφ
  let W := featureCompressionCLM b ψ hM₂ hψ
  have hcomp : ∀ T, schurMultiplierCLM k hM T = V.adjoint.comp ((diagAmplifyCLM ι T).comp W) :=
    fun T ↦ schurMultiplierCLM_eq_of_opMatrix_eq hM fun x y ↦ by
      rw [opMatrix_featureCompression_comp, hk x y]
  rw [ContinuousLinearMap.ecbNorm_def]; refine iSup_le fun n ↦ ?_
  have hle : ‖(schurMultiplierCLM k hM).opAmplify n n‖ ≤ M₁ * M₂ := by
    rw [ContinuousLinearMap.norm_opAmplify_le_iff _ (mul_nonneg hM₁ hM₂)]
    intro X; rw [ContinuousLinearMap.matrixNorm_apply, ContinuousLinearMap.matrixNorm_apply]
    have hblock : ContinuousLinearMap.blockCLM (X.map (schurMultiplierCLM k hM)) =
        (piLpDiagCLM n V.adjoint).comp
          ((ContinuousLinearMap.blockCLM (X.map (diagAmplifyCLM ι))).comp (piLpDiagCLM n W)) := by
      refine ContinuousLinearMap.ext fun ξ ↦ PiLp.ext fun p ↦ ?_
      simp only [ContinuousLinearMap.blockCLM_apply, Matrix.map_apply,
        ContinuousLinearMap.comp_apply, piLpDiagCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [hcomp (X p q), ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hV : ‖piLpDiagCLM n V.adjoint‖ ≤ M₁ :=
      (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans <| by
        rw [ContinuousLinearMap.adjoint.norm_map]; exact LinearMap.mkContinuous_norm_le _ hM₁ _
    have hW : ‖piLpDiagCLM n W‖ ≤ M₂ :=
      (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans
        (LinearMap.mkContinuous_norm_le _ hM₂ _)
    rw [hblock]
    exact ((ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _))).trans <|
      (mul_le_mul hV (mul_le_mul (norm_blockCLM_diagAmplifyCLM_le ι X) hW (norm_nonneg _)
        (norm_nonneg _)) (by positivity) hM₁).trans_eq (by ring)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact ENNReal.ofReal_le_ofReal hle

private noncomputable def finsetEmbedCLM {A : Type*} (F : Finset A) :
    EuclideanSpace ℂ F →L[ℂ] lp (fun _ : A ↦ ℂ) 2 := by
  classical
  refine LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun x ↦ if hx : x ∈ F then v.ofLp ⟨x, hx⟩ else 0,
        lp_memℓp_two_of_summable_sq <| summable_of_ne_finset_zero (s := F) fun x hx ↦ by simp [hx]⟩
      map_add' := fun v w ↦ Subtype.ext <| funext fun x ↦ by
        change (if hx : x ∈ F then (v + w).ofLp ⟨x, hx⟩ else 0) =
          (if hx : x ∈ F then v.ofLp ⟨x, hx⟩ else 0) + (if hx : x ∈ F then w.ofLp ⟨x, hx⟩ else 0)
        by_cases hx : x ∈ F <;> simp [hx]
      map_smul' := fun c v ↦ Subtype.ext <| funext fun x ↦ by
        change (if hx : x ∈ F then (c • v).ofLp ⟨x, hx⟩ else 0) =
          c * (if hx : x ∈ F then v.ofLp ⟨x, hx⟩ else 0)
        by_cases hx : x ∈ F <;> simp [hx] }
    1
    fun v ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      let y : lp (fun _ : A ↦ ℂ) 2 := ⟨fun x ↦ if hx : x ∈ F then v.ofLp ⟨x, hx⟩ else 0,
        lp_memℓp_two_of_summable_sq <| summable_of_ne_finset_zero (s := F) fun x hx ↦ by simp [hx]⟩
      change ‖y‖ ^ 2 ≤ ‖v‖ ^ 2
      rw [lp_norm_sq_eq_tsum y, EuclideanSpace.norm_sq_eq,
        tsum_eq_sum (s := F) fun x hx ↦ by simp [y, hx], ← Finset.sum_attach F]
      exact le_of_eq <| Finset.sum_congr rfl fun x _ ↦ by simp [y]

private lemma norm_finsetEmbedCLM_le {A : Type*} (F : Finset A) : ‖finsetEmbedCLM F‖ ≤ 1 := by
  classical exact LinearMap.mkContinuous_norm_le _ zero_le_one _
private lemma finsetEmbedCLM_apply_mem {A : Type*} (F : Finset A) (v : EuclideanSpace ℂ F)
    (x : F) : finsetEmbedCLM F v x.1 = v.ofLp x := by
  classical change (if hx : x.1 ∈ F then v.ofLp ⟨x.1, hx⟩ else 0) = v.ofLp x; simp [x.2]
private lemma finsetEmbedCLM_apply_notMem {A : Type*} (F : Finset A) (v : EuclideanSpace ℂ F)
    {x : A} (hx : x ∉ F) : finsetEmbedCLM F v x = 0 := by
  classical change (if h : x ∈ F then v.ofLp ⟨x, h⟩ else 0) = 0; simp [hx]

private lemma finsetEmbedCLM_adjoint_apply {A : Type*} (F : Finset A) (f : lp (fun _ : A ↦ ℂ) 2)
    (x : F) : ((finsetEmbedCLM F).adjoint f).ofLp x = f x.1 := by
  classical
  let e : EuclideanSpace ℂ F := WithLp.toLp 2 (Pi.single x (1 : ℂ))
  have he : finsetEmbedCLM F e = PaperLib.ell2Basis A x.1 := by
    ext z; by_cases hz : z = x.1
    · subst hz; rw [finsetEmbedCLM_apply_mem F e x, PaperLib.ell2Basis_apply_self]; simp [e]
    · by_cases hmem : z ∈ F
      · have hne : (⟨z, hmem⟩ : F) ≠ x := fun h ↦ hz (congrArg Subtype.val h)
        rw [finsetEmbedCLM_apply_mem F e ⟨z, hmem⟩, PaperLib.ell2Basis_apply_of_ne hz]
        simp [e, Pi.single_eq_of_ne hne]
      · rw [finsetEmbedCLM_apply_notMem F e hmem, PaperLib.ell2Basis_apply_of_ne hz]
  have h1 : ⟪e, (finsetEmbedCLM F).adjoint f⟫_ℂ = ((finsetEmbedCLM F).adjoint f).ofLp x := by
    rw [PiLp.inner_apply, Finset.sum_eq_single x]
    · simp [e]
    · intro y _ hyx; simp [e, Pi.single_eq_of_ne hyx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, he, PaperLib.inner_ell2Basis_left]

private lemma finite_submatrix_schurMultiplierNorm_le {A B : Type*} {k : A → B → ℂ}
    (hk : IsSchurMultiplier k) {C : ℝ} (hC : 0 ≤ C) (hnorm : ‖schurMultiplierCLM k hk‖ ≤ C)
    (F : Finset A) (G : Finset B) [DecidableEq G] :
    (Matrix.of fun (x : F) (y : G) ↦ k x.1 y.1).schurMultiplierNorm ≤ C := by
  classical
  let K : Matrix F G ℂ := Matrix.of fun x y ↦ k x.1 y.1
  refine (Matrix.schurMultiplierNorm_le_iff K).mpr fun M hM ↦ ?_
  let Mclm := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M
  let T := (finsetEmbedCLM F).comp (Mclm.comp (finsetEmbedCLM G).adjoint)
  have hGadj : ‖(finsetEmbedCLM G).adjoint‖ ≤ 1 :=
    (ContinuousLinearMap.adjoint.norm_map _).trans_le (norm_finsetEmbedCLM_le G)
  have hFadj : ‖(finsetEmbedCLM F).adjoint‖ ≤ 1 :=
    (ContinuousLinearMap.adjoint.norm_map _).trans_le (norm_finsetEmbedCLM_le F)
  have hT_norm : ‖T‖ ≤ 1 :=
    ((ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _))).trans <|
      (mul_le_mul (norm_finsetEmbedCLM_le F) (mul_le_mul (by rwa [← Matrix.l2_opNorm_def]) hGadj
        (norm_nonneg _) zero_le_one) (by positivity) zero_le_one).trans_eq (by norm_num)
  have hT_entry : ∀ (x : F) (y : G), opMatrix T x.1 y.1 = M x y := fun x y ↦ by
    rw [opMatrix_eq_apply]
    simp only [T, Mclm, ContinuousLinearMap.comp_apply, finsetEmbedCLM_apply_mem,
      LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single y (fun z _ hzy ↦ by rw [finsetEmbedCLM_adjoint_apply,
        PaperLib.ell2Basis_apply_of_ne (fun h ↦ hzy (Subtype.ext h)), mul_zero])
      (fun hy ↦ absurd (Finset.mem_univ y) hy), finsetEmbedCLM_adjoint_apply,
      PaperLib.ell2Basis_apply_self, mul_one]
  let S := schurMultiplierCLM k hk T
  have hS_norm : ‖S‖ ≤ C := ((schurMultiplierCLM k hk).le_opNorm T).trans
    ((mul_le_mul hnorm hT_norm (norm_nonneg _) hC).trans_eq (mul_one C))
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hcomp : (K ⊙ M).toEuclideanLin v = (finsetEmbedCLM F).adjoint (S (finsetEmbedCLM G v)) := by
    ext x
    rw [finsetEmbedCLM_adjoint_apply, opMatrix_apply_eq_tsum S (finsetEmbedCLM G v) x.1,
      tsum_eq_sum (s := G) (fun y hy ↦ by rw [finsetEmbedCLM_apply_notMem G v hy, mul_zero]),
      ← Finset.sum_attach G]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.hadamard_apply, K,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [opMatrix_schurMultiplierCLM, hT_entry x y, finsetEmbedCLM_apply_mem G v y]
  change ‖(K ⊙ M).toEuclideanLin v‖ ≤ C * ‖v‖; rw [hcomp]
  exact (((finsetEmbedCLM F).adjoint.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _))).trans <|
    (mul_le_mul hFadj (mul_le_mul hS_norm (((finsetEmbedCLM G).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_finsetEmbedCLM_le G) (norm_nonneg v)))
      (norm_nonneg _) hC) (by positivity) zero_le_one).trans_eq (by ring)

private lemma posSemidef_extendByZero {α : Type*} [DecidableEq α] (S : Finset α) (M0 : Matrix S S ℂ)
    (hM0 : M0.PosSemidef) : Matrix.PosSemidef (fun p q : α ↦
      if hp : p ∈ S then if hq : q ∈ S then M0 ⟨p, hp⟩ ⟨q, hq⟩ else 0 else 0) := by
  let K : Matrix α α ℂ := fun p q ↦
    if hp : p ∈ S then if hq : q ∈ S then M0 ⟨p, hp⟩ ⟨q, hq⟩ else 0 else 0
  refine ⟨Matrix.ext fun p q ↦ ?_, fun w ↦ ?_⟩
  · change star (K q p) = K p q
    by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp only [K, hp, hq, ↓reduceDIte, star_zero]
    exact hM0.isHermitian.apply ⟨p, hp⟩ ⟨q, hq⟩
  · let w0 : S →₀ ℂ := Finsupp.equivFunOnFinite.symm fun u ↦ w u.1
    have hK0 : ∀ p q, (p ∉ S ∨ q ∉ S) → K p q = 0 := fun p q h ↦
      h.elim (fun hp ↦ by simp [K, hp]) (fun hq ↦ by by_cases hp : p ∈ S <;> simp [K, hp, hq])
    have hquad : (w.sum fun p wp ↦ w.sum fun q wq ↦ star wp * K p q * wq) =
        w0.sum fun u wu ↦ w0.sum fun v wv ↦ star wu * M0 u v * wv := by
      rw [Finsupp.sum_of_support_subset w (Finset.subset_union_left (s₁ := w.support) (s₂ := S))
        _ (fun _ _ ↦ by simp)]
      have hinner : ∀ p ∈ w.support ∪ S, (w.sum fun q wq ↦ star (w p) * K p q * wq) =
          ∑ q ∈ S, star (w p) * K p q * w q := fun p _ ↦ by
        rw [Finsupp.sum_of_support_subset w
          (Finset.subset_union_left (s₁ := w.support) (s₂ := S)) _ (fun _ _ ↦ by simp)]
        exact (Finset.sum_subset Finset.subset_union_right fun q _ hq ↦ by
          rw [hK0 p q (Or.inr hq), mul_zero, zero_mul]).symm
      rw [Finset.sum_congr rfl hinner, (Finset.sum_subset Finset.subset_union_right fun p _ hp ↦
          Finset.sum_eq_zero fun q _ ↦ by rw [hK0 p q (Or.inl hp), mul_zero, zero_mul]).symm,
        ← Finset.sum_attach S, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [← Finset.sum_attach S, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [K, w0, u.2, v.2]
    exact hquad ▸ hM0.2 w0

private lemma exists_posSemidef_extension_on_finset {A B : Type*} {k : A → B → ℂ}
    (hk : IsSchurMultiplier k) {C : ℝ} (hC : 0 ≤ C) (hnorm : ‖schurMultiplierCLM k hk‖ ≤ C)
    (F : Finset A) (G : Finset B) :
    ∃ K : (A ⊕ B) → (A ⊕ B) → ℂ, Matrix.PosSemidef K ∧ (∀ p, (K p p).re ≤ C) ∧
      (∀ p q, ‖K p q‖ ≤ C) ∧ (∀ x ∈ F, ∀ y ∈ G, K (Sum.inl x) (Sum.inr y) = k x y) := by
  classical
  let K0 : Matrix F G ℂ := Matrix.of fun x y ↦ k x.1 y.1
  obtain ⟨D₁, D₂, hpsd0, hD₁, hD₂⟩ :=
    (Matrix.schurMultiplierNorm_le_iff_exists_posSemidef_fromBlocks K0 hC).mp
      (finite_submatrix_schurMultiplierNorm_le hk hC hnorm F G)
  let S : Finset (A ⊕ B) := F.disjSum G
  let e : S → F ⊕ G := fun p ↦ match p with
    | ⟨Sum.inl x, h⟩ => Sum.inl ⟨x, Finset.inl_mem_disjSum.mp h⟩
    | ⟨Sum.inr y, h⟩ => Sum.inr ⟨y, Finset.inr_mem_disjSum.mp h⟩
  let M0 : Matrix S S ℂ := (Matrix.fromBlocks D₁ K0 K0ᴴ D₂).submatrix e e
  let K : (A ⊕ B) → (A ⊕ B) → ℂ := fun p q ↦
    if hp : p ∈ S then if hq : q ∈ S then M0 ⟨p, hp⟩ ⟨q, hq⟩ else 0 else 0
  have hK_psd : Matrix.PosSemidef K := posSemidef_extendByZero S M0 (hpsd0.submatrix e)
  have hdiag : ∀ p : A ⊕ B, (K p p).re ≤ C := fun p ↦ by
    by_cases hp : p ∈ S
    · rcases p with x | y
      · simpa [K, hp, M0, e] using hD₁ ⟨x, Finset.inl_mem_disjSum.mp hp⟩
      · simpa [K, hp, M0, e] using hD₂ ⟨y, Finset.inr_mem_disjSum.mp hp⟩
    · simpa [K, hp] using hC
  have hf : ∀ r, ‖hK_psd.kolmogorovFeature r‖ ≤ Real.sqrt C := fun r ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), hK_psd.norm_kolmogorovFeature_sq]
    exact Real.sqrt_le_sqrt (hdiag r)
  refine ⟨K, hK_psd, hdiag, fun p q ↦ by
      rw [← hK_psd.inner_kolmogorovFeature p q]
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hf p) (hf q) (norm_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hC)),
    fun x hx y hy ↦ by
      have hxS : Sum.inl x ∈ S := Finset.inl_mem_disjSum.mpr hx
      have hyS : Sum.inr y ∈ S := Finset.inr_mem_disjSum.mpr hy
      simp [K, hxS, hyS, M0, e, K0]⟩

private lemma exists_global_posSemidef_kernel {A B : Type*} {k : A → B → ℂ}
    (hk : IsSchurMultiplier k) {C : ℝ} (hC : 0 ≤ C) (hnorm : ‖schurMultiplierCLM k hk‖ ≤ C) :
    ∃ K : (A ⊕ B) → (A ⊕ B) → ℂ, Matrix.PosSemidef K ∧ (∀ p, (K p p).re ≤ C) ∧
      ∀ x y, K (Sum.inl x) (Sum.inr y) = k x y := by
  let Ω := ((A ⊕ B) × (A ⊕ B)) → ℂ
  let P : Set Ω := Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) C
  let S_global : Set Ω := P ∩ {K : Ω | (∀ p q, star (K (q, p)) = K (p, q)) ∧
    (∀ w : (A ⊕ B) →₀ ℂ, 0 ≤ w.sum fun p wp ↦ w.sum fun q wq ↦ star wp * K (p, q) * wq) ∧
    ∀ p, (K (p, p)).re ≤ C}
  have hS_closed : IsClosed S_global := by
    have hnn : IsClosed {z : ℂ | (0 : ℂ) ≤ z} := by
      rw [show {z : ℂ | (0 : ℂ) ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} by
        ext z; simp [Complex.nonneg_iff, eq_comm]]
      exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq Complex.continuous_im continuous_const)
    have hset : S_global = P ∩ (⋂ p, ⋂ q, {K : Ω | star (K (q, p)) = K (p, q)}) ∩
        (⋂ w : (A ⊕ B) →₀ ℂ, {K : Ω | 0 ≤ w.sum fun p wp ↦ w.sum fun q wq ↦
          star wp * K (p, q) * wq}) ∩ ⋂ p, {K : Ω | (K (p, p)).re ≤ C} := by
      ext K; simp [S_global, and_assoc]
    rw [hset]
    exact (((isClosed_set_pi fun _ _ ↦ Metric.isClosed_closedBall).inter
      (isClosed_iInter fun p ↦ isClosed_iInter fun q ↦
        isClosed_eq (continuous_star.comp (continuous_apply (q, p)))
          (continuous_apply (p, q)))).inter
      (isClosed_iInter fun w ↦ hnn.preimage (by unfold Finsupp.sum; fun_prop))).inter
      (isClosed_iInter fun p ↦
        isClosed_le (Complex.continuous_re.comp (continuous_apply (p, p))) continuous_const)
  let T : (Finset A × Finset B) → Set Ω := fun I ↦
    S_global ∩ {K : Ω | ∀ x ∈ I.1, ∀ y ∈ I.2, K (Sum.inl x, Sum.inr y) = k x y}
  have hT_closed : ∀ I, IsClosed (T I) := fun I ↦ hS_closed.inter <| by
    rw [show {K : Ω | ∀ x ∈ I.1, ∀ y ∈ I.2, K (Sum.inl x, Sum.inr y) = k x y} =
        ⋂ x ∈ I.1, ⋂ y ∈ I.2, {K : Ω | K (Sum.inl x, Sum.inr y) = k x y} by ext; simp]
    exact isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦
      isClosed_eq (continuous_apply (Sum.inl x, Sum.inr y)) continuous_const
  have hT_nonempty : ∀ I, (T I).Nonempty := fun ⟨F, G⟩ ↦ by
    obtain ⟨K, hpsd, hdiag, hentry, hmatch⟩ :=
      exists_posSemidef_extension_on_finset hk hC hnorm F G
    exact ⟨fun pq ↦ K pq.1 pq.2, ⟨fun pq _ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hentry pq.1 pq.2,
      hpsd.isHermitian.apply, hpsd.2, hdiag⟩, hmatch⟩
  have hT_dir : Directed (· ⊇ ·) T := fun ⟨F₁, G₁⟩ ⟨F₂, G₂⟩ ↦ by
    classical
    exact ⟨(F₁ ∪ F₂, G₁ ∪ G₂),
      fun _ hK ↦ ⟨hK.1, fun x hx y hy ↦
        hK.2 x (Finset.mem_union_left F₂ hx) y (Finset.mem_union_left G₂ hy)⟩,
      fun _ hK ↦ ⟨hK.1, fun x hx y hy ↦
        hK.2 x (Finset.mem_union_right F₁ hx) y (Finset.mem_union_right G₁ hy)⟩⟩
  have : Nonempty (Finset A × Finset B) := ⟨(∅, ∅)⟩
  have hP_compact : IsCompact P := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 C
  obtain ⟨K_Ω, hK_Ω⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hT_dir
    hT_nonempty (fun I ↦ hP_compact.of_isClosed_subset (hT_closed I) fun _ hK ↦ hK.1.1) hT_closed
  have h0 := (Set.mem_iInter.mp hK_Ω (∅, ∅)).1.2
  exact ⟨fun p q ↦ K_Ω (p, q), ⟨Matrix.ext h0.1, h0.2.1⟩, h0.2.2, fun x y ↦
    (Set.mem_iInter.mp hK_Ω ({x}, {y})).2 x (Finset.mem_singleton_self x)
      y (Finset.mem_singleton_self y)⟩

private lemma norm_le_of_ecbNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [OperatorSpace ℂ F]
    {u : E →L[ℂ] F} {C : ℝ} (hC : 0 ≤ C) (h : u.ecbNorm ≤ ENNReal.ofReal C) : ‖u‖ ≤ C := by
  have h1 : (‖u‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal C := (ContinuousLinearMap.nnnorm_le_ecbNorm u).trans h
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp h1

universe uA uB in
/-- **Grothendieck's factorization characterization of Schur multipliers**: for arbitrary sets
$A, B$, any kernel $k : A \to B \to \mathbb{C}$, and $C \ge 0$, boundedness $\|M_k\| \le C$,
complete boundedness $\|M_k\|_{\mathrm{cb}} \le C$, and bounded Hilbert-space inner-product
factorization $k(x, y) = \langle \varphi_x, \psi_y \rangle$ with
$(\sup_x \|\varphi_x\|)(\sup_y \|\psi_y\|) \le C$ are equivalent. -/
theorem grothendieck_schurMultiplier_tfae {A : Type uA} {B : Type uB} (k : A → B → ℂ)
    {C : ℝ} (hC : 0 ≤ C) :
    List.TFAE [
      ∃ hk : IsSchurMultiplier k, ‖schurMultiplierCLM k hk‖ ≤ C,
      ∃ hk : IsSchurMultiplier k, (schurMultiplierCLM k hk).IsCompletelyBounded ℂ ∧
        (schurMultiplierCLM k hk).ecbNorm ≤ ENNReal.ofReal C,
      ∃ (H : Type (max uA uB)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (φ : A → H) (ψ : B → H),
        BddAbove (Set.range fun x ↦ ‖φ x‖) ∧ BddAbove (Set.range fun y ↦ ‖ψ y‖) ∧
          (⨆ x : A, ‖φ x‖) * (⨆ y : B, ‖ψ y‖) ≤ C ∧ ∀ x y, k x y = ⟪φ x, ψ y⟫_ℂ] := by
  tfae_have 2 → 1 := fun ⟨hk, _, hcb⟩ ↦ ⟨hk, norm_le_of_ecbNorm_le hC hcb⟩
  tfae_have 3 → 2 := fun ⟨_, _, _, _, φ, ψ, hbddφ, hbddψ, hprod, hinner⟩ ↦ by
    have hM₁ : 0 ≤ ⨆ x : A, ‖φ x‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have hM₂ : 0 ≤ ⨆ y : B, ‖ψ y‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    have hk := isSchurMultiplier_of_inner_factorization φ ψ hM₁ hM₂
      (fun x ↦ le_ciSup hbddφ x) (fun y ↦ le_ciSup hbddψ y) hinner
    have hecb : (schurMultiplierCLM k hk).ecbNorm ≤ ENNReal.ofReal C :=
      (ecbNorm_schurMultiplierCLM_le_of_inner_factorization φ ψ hM₁ hM₂
        (fun x ↦ le_ciSup hbddφ x) (fun y ↦ le_ciSup hbddψ y) hinner hk).trans
        (ENNReal.ofReal_le_ofReal hprod)
    exact ⟨hk, hecb.trans_lt ENNReal.ofReal_lt_top, hecb⟩
  tfae_have 1 → 3 := fun ⟨hk, hnorm⟩ ↦ by
    obtain ⟨K, hpsd, hdiag, hmatch⟩ := exists_global_posSemidef_kernel hk hC hnorm
    have hf : ∀ p, ‖hpsd.kolmogorovFeature p‖ ≤ Real.sqrt C := fun p ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), hpsd.norm_kolmogorovFeature_sq]
      exact Real.sqrt_le_sqrt (hdiag p)
    exact ⟨hpsd.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
      fun x ↦ hpsd.kolmogorovFeature (Sum.inl x), fun y ↦ hpsd.kolmogorovFeature (Sum.inr y),
      ⟨Real.sqrt C, by rintro _ ⟨x, rfl⟩; exact hf (Sum.inl x)⟩,
      ⟨Real.sqrt C, by rintro _ ⟨y, rfl⟩; exact hf (Sum.inr y)⟩,
      (mul_le_mul (Real.iSup_le (fun x ↦ hf (Sum.inl x)) (Real.sqrt_nonneg C))
        (Real.iSup_le (fun y ↦ hf (Sum.inr y)) (Real.sqrt_nonneg C))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg C)).trans_eq
        (Real.mul_self_sqrt hC),
      fun x y ↦ (hmatch x y).symm ▸ (hpsd.inner_kolmogorovFeature (Sum.inl x) (Sum.inr y)).symm⟩
  tfae_finish

/-- Every $f \in \ell^2(\Gamma, \mathbb{C})$ induces a group Schur multiplier. -/
theorem isGroupSchurMultiplier_of_memℓp_two {Γ : Type*} [Group Γ] (f : lp (fun _ : Γ ↦ ℂ) 2) :
    IsGroupSchurMultiplier (f : Γ → ℂ) :=
  isSchurMultiplier_of_inner_factorization
    (fun x : Γ ↦ PaperLib.ell2Basis Γ x) (fun y : Γ ↦ PaperLib.rightRegularCLM Γ y⁻¹ f)
    zero_le_one (norm_nonneg f) (fun _ ↦ by rw [PaperLib.norm_ell2Basis])
    (fun _ ↦ by rw [PaperLib.norm_rightRegularCLM_apply])
    fun _ _ ↦ by
      rw [PaperLib.inner_ell2Basis_left, PaperLib.rightRegularCLM_apply, diagKernel_apply]

/-- Operator-norm bound $\|M_f\| \le \|f\|_2$ for every $f \in \ell^2(\Gamma, \mathbb{C})$. -/
theorem norm_schurMultiplierCLM_diagKernel_le_lp_two {Γ : Type*} [Group Γ]
    (f : lp (fun _ : Γ ↦ ℂ) 2) :
    ‖schurMultiplierCLM (diagKernel (f : Γ → ℂ))
      (isGroupSchurMultiplier_of_memℓp_two f)‖ ≤ ‖f‖ :=
  norm_le_of_ecbNorm_le (norm_nonneg f) <| by
    simpa [one_mul] using ecbNorm_schurMultiplierCLM_le_of_inner_factorization
      (fun x : Γ ↦ PaperLib.ell2Basis Γ x) (fun y : Γ ↦ PaperLib.rightRegularCLM Γ y⁻¹ f)
      zero_le_one (norm_nonneg f) (fun _ ↦ by rw [PaperLib.norm_ell2Basis])
      (fun _ ↦ by rw [PaperLib.norm_rightRegularCLM_apply])
      (fun _ _ ↦ by
        rw [PaperLib.inner_ell2Basis_left, PaperLib.rightRegularCLM_apply, diagKernel_apply])
      (isGroupSchurMultiplier_of_memℓp_two f)

end GrothendieckFactorization

/-! ### Strong Operator Topology Convergence Criteria -/

section StrongOperatorTopology

/-- Filter/net SOT convergence from a dense subspace under an eventual uniform norm bound. -/
theorem tendsto_sot_of_eventually_norm_le_of_dense {𝕜 X Y ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {D : Submodule 𝕜 X} (hD : Dense (D : Set X)) {l : Filter ι}
    {T : ι → X →L[𝕜] Y} {T₀ : X →L[𝕜] Y} {C : ℝ}
    (hbound : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (hlim : ∀ x ∈ D, Tendsto (fun i ↦ T i x) l (𝓝 (T₀ x))) :
    ∀ x : X, Tendsto (fun i ↦ T i x) l (𝓝 (T₀ x)) := by
  intro x; rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := max C 0 + ‖T₀‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨d, hd_ball, hdD⟩ := Metric.dense_iff.mp hD x (ε / (2 * M)) (by positivity)
  have hd_norm : ‖x - d‖ < ε / (2 * M) := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd_ball; exact hd_ball
  have hTd : ∀ᶠ i in l, ‖T i d - T₀ d‖ < ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp (hlim d hdD) (ε / 2) (by positivity)] with i hi
    simpa [dist_eq_norm] using hi
  filter_upwards [hbound, hTd] with i hTi hdiff
  rw [dist_eq_norm]
  have htri : ‖T i x - T₀ x‖ ≤ ‖T i (x - d)‖ + ‖T i d - T₀ d‖ + ‖T₀ (x - d)‖ := by
    rw [show T i x - T₀ x = T i (x - d) + (T i d - T₀ d) - T₀ (x - d) by
      rw [map_sub, map_sub]; abel]
    linarith [norm_sub_le (T i (x - d) + (T i d - T₀ d)) (T₀ (x - d)),
      norm_add_le (T i (x - d)) (T i d - T₀ d)]
  have ha : ‖T i (x - d)‖ ≤ max C 0 * ‖x - d‖ :=
    ((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hTi.trans (le_max_left C 0))
      (norm_nonneg _))
  have hb : ‖T₀ (x - d)‖ ≤ ‖T₀‖ * ‖x - d‖ := T₀.le_opNorm _
  have h2 : (max C 0 + ‖T₀‖) * ‖x - d‖ < ε / 2 :=
    calc (max C 0 + ‖T₀‖) * ‖x - d‖
        ≤ (max C 0 + ‖T₀‖) * (ε / (2 * M)) := mul_le_mul_of_nonneg_left hd_norm.le (by positivity)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (by positivity)
      _ = ε / 2 := by field_simp [hM.ne']
  linarith

/-- **Uniform Boundedness Principle for SOT convergence**: on a Banach space $X$ with dense
subspace $D \subseteq X$, $T_n \to T_0$ strongly iff $(\|T_n\|)$ is bounded and $T_n x \to T_0 x$
for all $x \in D$. -/
theorem tendsto_sot_iff_dense {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {D : Submodule 𝕜 X} (hD : Dense (D : Set X)) {T : ℕ → X →L[𝕜] Y} {T₀ : X →L[𝕜] Y} :
    (∀ x : X, Tendsto (fun n ↦ T n x) atTop (𝓝 (T₀ x))) ↔
      (∃ C : ℝ, ∀ n, ‖T n‖ ≤ C) ∧ ∀ x ∈ D, Tendsto (fun n ↦ T n x) atTop (𝓝 (T₀ x)) :=
  ⟨fun h ↦ ⟨ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise h, fun x _ ↦ h x⟩,
   fun ⟨⟨_, hC⟩, hDlim⟩ ↦
     tendsto_sot_of_eventually_norm_le_of_dense hD (Eventually.of_forall hC) hDlim⟩

section GroupSOT

variable {Γ : Type*} [Group Γ]

/-- Filter/net SOT convergence of group Schur multipliers on $C^*_u(\Gamma)$ from an eventual
uniform norm bound and pointwise symbol convergence. -/
theorem tendsto_sot_schurMultiplierRoe_of_eventually_norm_le {ι : Type*}
    {l : Filter ι} {φ : ι → Γ → ℂ} {ψ : Γ → ℂ}
    (hφ : ∀ i, IsGroupSchurMultiplier (φ i)) (hψ : IsGroupSchurMultiplier ψ) {C : ℝ}
    (hbound : ∀ᶠ i in l, ‖schurMultiplierRoe (diagKernel (φ i)) (hφ i)‖ ≤ C)
    (hpt : ∀ g : Γ, Tendsto (fun i ↦ φ i g) l (𝓝 (ψ g))) :
    ∀ T : UniformRoeAlgebra Γ,
      Tendsto (fun i ↦ schurMultiplierRoe (diagKernel (φ i)) (hφ i) T) l
        (𝓝 (schurMultiplierRoe (diagKernel ψ) hψ T)) := by
  let D : Submodule ℂ (UniformRoeAlgebra Γ) :=
    { carrier := {T | HasFinitePropagation T.1}
      add_mem' := fun hT hS ↦ hT.add hS
      zero_mem' := hasFinitePropagation_zero
      smul_mem' := fun c _ hT ↦ hT.smul c }
  have hD : Dense (D : Set (UniformRoeAlgebra Γ)) := by
    rw [dense_iff_closure_eq]; ext ⟨T, hT⟩
    simp only [Set.mem_univ, iff_true]; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨S, hS, hdist⟩ := Metric.mem_closure_iff.mp hT ε hε
    exact ⟨⟨S, mem_uniformRoeSubalgebra_of_hasFinitePropagation hS⟩, hS, hdist⟩
  refine tendsto_sot_of_eventually_norm_le_of_dense hD hbound fun T ⟨F, hF⟩ ↦ ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := (F.card : ℝ) * ‖T.1‖ + 1
  have hM : 0 < M := by positivity
  have hev : ∀ᶠ i in l, ∀ g ∈ F, ‖φ i g - ψ g‖ < ε / M :=
    (Filter.eventually_all_finset F).mpr fun g _ ↦ by
      filter_upwards [Metric.tendsto_nhds.mp (hpt g) (ε / M) (by positivity)] with i hi
      simpa [dist_eq_norm] using hi
  filter_upwards [hev] with i hi
  rw [dist_eq_norm]
  let Δ := (schurMultiplierRoe (diagKernel (φ i)) (hφ i) T -
    schurMultiplierRoe (diagKernel ψ) hψ T).1
  change ‖Δ‖ < ε
  have hΔ : ∀ x y : Γ, opMatrix Δ x y = (φ i (x * y⁻¹) - ψ (x * y⁻¹)) * opMatrix T.1 x y :=
    fun x y ↦ by simp [Δ, sub_mul]
  have hsup : opMatrixSupNorm Δ ≤ (ε / M) * ‖T.1‖ :=
    (opMatrixSupNorm_le_iff Δ (by positivity)).mpr fun x y ↦ by
      rw [hΔ]; by_cases hmem : x * y⁻¹ ∈ F
      · rw [norm_mul]
        exact mul_le_mul (hi _ hmem).le (norm_opMatrix_le T.1 x y) (norm_nonneg _) (by positivity)
      · rw [show opMatrix T.1 x y = 0 from by_contra fun hne ↦ hmem (hF x y hne), mul_zero,
          norm_zero]; positivity
  calc ‖Δ‖ ≤ (F.card : ℝ) * opMatrixSupNorm Δ :=
        norm_le_card_mul_opMatrixSupNorm Δ F fun x y h ↦
          hF x y (right_ne_zero_of_mul (by rwa [hΔ] at h))
    _ ≤ ((F.card : ℝ) * ‖T.1‖) * (ε / M) :=
        (mul_le_mul_of_nonneg_left hsup (Nat.cast_nonneg _)).trans_eq (by ring)
    _ < M * (ε / M) := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (by positivity)
    _ = ε := by field_simp [hM.ne']

/-- SOT convergence of group Schur multipliers on $C^*_u(\Gamma)$ implies pointwise convergence. -/
theorem tendsto_pointwise_of_tendsto_sot_schurMultiplierRoe {ι : Type*}
    {l : Filter ι} {φ : ι → Γ → ℂ} {ψ : Γ → ℂ}
    (hφ : ∀ i, IsGroupSchurMultiplier (φ i)) (hψ : IsGroupSchurMultiplier ψ)
    (hsot : ∀ T : UniformRoeAlgebra Γ,
      Tendsto (fun i ↦ schurMultiplierRoe (diagKernel (φ i)) (hφ i) T) l
        (𝓝 (schurMultiplierRoe (diagKernel ψ) hψ T))) :
    ∀ g : Γ, Tendsto (fun i ↦ φ i g) l (𝓝 (ψ g)) := fun g ↦ by
  let E : UniformRoeAlgebra Γ := ⟨matrixUnit g 1, matrixUnit_mem_uniformRoeSubalgebra g 1⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp (hsot E))
  have hentry : opMatrix (schurMultiplierRoe (diagKernel (φ i)) (hφ i) E -
      schurMultiplierRoe (diagKernel ψ) hψ E).1 g 1 = φ i g - ψ g := by
    simp [E, opMatrix_matrixUnit_self]
  exact hentry ▸ norm_opMatrix_le _ g 1

/-- Filter/net SOT convergence equivalence on $C^*_u(\Gamma)$ under an eventual norm bound. -/
theorem tendsto_sot_schurMultiplierRoe_iff_of_eventually_norm_le {ι : Type*}
    {l : Filter ι} {φ : ι → Γ → ℂ} {ψ : Γ → ℂ}
    (hφ : ∀ i, IsGroupSchurMultiplier (φ i)) (hψ : IsGroupSchurMultiplier ψ) {C : ℝ}
    (hbound : ∀ᶠ i in l, ‖schurMultiplierRoe (diagKernel (φ i)) (hφ i)‖ ≤ C) :
    (∀ T : UniformRoeAlgebra Γ,
      Tendsto (fun i ↦ schurMultiplierRoe (diagKernel (φ i)) (hφ i) T) l
        (𝓝 (schurMultiplierRoe (diagKernel ψ) hψ T))) ↔
      ∀ g : Γ, Tendsto (fun i ↦ φ i g) l (𝓝 (ψ g)) :=
  ⟨tendsto_pointwise_of_tendsto_sot_schurMultiplierRoe hφ hψ,
   tendsto_sot_schurMultiplierRoe_of_eventually_norm_le hφ hψ hbound⟩

/-- **SOT convergence criterion on $C^*_u(\Gamma)$**: $M_{\varphi_n}^u \to M_\psi^u$ strongly iff
$(\|M_{\varphi_n}^u\|)$ is bounded and $\varphi_n \to \psi$ pointwise. -/
theorem tendsto_sot_schurMultiplierRoe_iff {φ : ℕ → Γ → ℂ} {ψ : Γ → ℂ}
    (hφ : ∀ n, IsGroupSchurMultiplier (φ n)) (hψ : IsGroupSchurMultiplier ψ) :
    (∀ T : UniformRoeAlgebra Γ,
      Tendsto (fun n ↦ schurMultiplierRoe (diagKernel (φ n)) (hφ n) T) atTop
        (𝓝 (schurMultiplierRoe (diagKernel ψ) hψ T))) ↔
      (∃ C : ℝ, ∀ n, ‖schurMultiplierRoe (diagKernel (φ n)) (hφ n)‖ ≤ C) ∧
        ∀ g : Γ, Tendsto (fun n ↦ φ n g) atTop (𝓝 (ψ g)) :=
  ⟨fun hsot ↦ ⟨ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise hsot,
      tendsto_pointwise_of_tendsto_sot_schurMultiplierRoe hφ hψ hsot⟩,
   fun ⟨⟨_, hC⟩, hpt⟩ ↦
      tendsto_sot_schurMultiplierRoe_of_eventually_norm_le hφ hψ (Eventually.of_forall hC) hpt⟩

/-- Filter/net SOT convergence of group Schur multipliers on $C^*_r(\Gamma)$ from an eventual
uniform norm bound and pointwise symbol convergence. -/
theorem tendsto_sot_schurMultiplierReduced_of_eventually_norm_le {ι : Type*}
    {l : Filter ι} {φ : ι → Γ → ℂ} {ψ : Γ → ℂ}
    (hφ : ∀ i, IsGroupSchurMultiplier (φ i)) (hψ : IsGroupSchurMultiplier ψ) {C : ℝ}
    (hbound : ∀ᶠ i in l, ‖schurMultiplierReduced (φ i) (hφ i)‖ ≤ C)
    (hpt : ∀ g : Γ, Tendsto (fun i ↦ φ i g) l (𝓝 (ψ g))) :
    ∀ T : PaperLib.ReducedGroupCStar Γ,
      Tendsto (fun i ↦ schurMultiplierReduced (φ i) (hφ i) T) l
        (𝓝 (schurMultiplierReduced ψ hψ T)) := by
  have hD : Dense (Submodule.span ℂ (Set.range (PaperLib.leftRegular Γ)) :
      Set (PaperLib.ReducedGroupCStar Γ)) := by
    rw [dense_iff_closure_eq]; ext ⟨T, hT⟩
    simp only [Set.mem_univ, iff_true]; rw [Metric.mem_closure_iff]; intro ε hε
    rw [← algebraicReducedGroupCStar_topologicalClosure_eq Γ] at hT
    obtain ⟨S, ⟨⟨F, hF⟩, hdiag⟩, hdist⟩ := Metric.mem_closure_iff.mp hT ε hε
    let S' : PaperLib.ReducedGroupCStar Γ := ∑ g ∈ F, opMatrix S g 1 • PaperLib.leftRegular Γ g
    have hS'_val : (S' : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) = S := by
      rw [eq_sum_leftRegularCLM_of_constantDiagonals F hF hdiag]; simp [S']
    exact ⟨S', Submodule.sum_mem _ fun g _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩), by
      simpa [Subtype.dist_eq, hS'_val] using hdist⟩
  refine tendsto_sot_of_eventually_norm_le_of_dense hD hbound fun T hT ↦ ?_
  refine Submodule.span_induction ?_ (by simp [tendsto_const_nhds])
    (fun _ _ _ _ hx hy ↦ by simp_rw [map_add]; exact hx.add hy)
    (fun c _ _ hx ↦ by simp_rw [map_smul]; exact hx.const_smul c) hT
  rintro _ ⟨g, rfl⟩; simp_rw [schurMultiplierReduced_leftRegular]
  exact (hpt g).smul_const (PaperLib.leftRegular Γ g)

/-- SOT convergence of group Schur multipliers on $C^*_r(\Gamma)$ implies pointwise convergence. -/
theorem tendsto_pointwise_of_tendsto_sot_schurMultiplierReduced {ι : Type*}
    {l : Filter ι} {φ : ι → Γ → ℂ} {ψ : Γ → ℂ}
    (hφ : ∀ i, IsGroupSchurMultiplier (φ i)) (hψ : IsGroupSchurMultiplier ψ)
    (hsot : ∀ T : PaperLib.ReducedGroupCStar Γ,
      Tendsto (fun i ↦ schurMultiplierReduced (φ i) (hφ i) T) l
        (𝓝 (schurMultiplierReduced ψ hψ T))) :
    ∀ g : Γ, Tendsto (fun i ↦ φ i g) l (𝓝 (ψ g)) := fun g ↦ by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (hsot (PaperLib.leftRegular Γ g))).congr fun i ↦ ?_
  rw [schurMultiplierReduced_leftRegular, schurMultiplierReduced_leftRegular, ← sub_smul,
    norm_smul, show ‖PaperLib.leftRegular Γ g‖ = 1 from norm_leftRegularCLM_eq_one g, mul_one]

/-- Filter/net SOT convergence equivalence on $C^*_r(\Gamma)$ under an eventual norm bound. -/
theorem tendsto_sot_schurMultiplierReduced_iff_of_eventually_norm_le {ι : Type*}
    {l : Filter ι} {φ : ι → Γ → ℂ} {ψ : Γ → ℂ}
    (hφ : ∀ i, IsGroupSchurMultiplier (φ i)) (hψ : IsGroupSchurMultiplier ψ) {C : ℝ}
    (hbound : ∀ᶠ i in l, ‖schurMultiplierReduced (φ i) (hφ i)‖ ≤ C) :
    (∀ T : PaperLib.ReducedGroupCStar Γ,
      Tendsto (fun i ↦ schurMultiplierReduced (φ i) (hφ i) T) l
        (𝓝 (schurMultiplierReduced ψ hψ T))) ↔
      ∀ g : Γ, Tendsto (fun i ↦ φ i g) l (𝓝 (ψ g)) :=
  ⟨tendsto_pointwise_of_tendsto_sot_schurMultiplierReduced hφ hψ,
   tendsto_sot_schurMultiplierReduced_of_eventually_norm_le hφ hψ hbound⟩

/-- **SOT convergence criterion on $C^*_r(\Gamma)$**: $M_{\varphi_n}^\lambda \to M_\psi^\lambda$
strongly iff $(\|M_{\varphi_n}^\lambda\|)$ is bounded and $\varphi_n \to \psi$ pointwise. -/
theorem tendsto_sot_schurMultiplierReduced_iff {φ : ℕ → Γ → ℂ} {ψ : Γ → ℂ}
    (hφ : ∀ n, IsGroupSchurMultiplier (φ n)) (hψ : IsGroupSchurMultiplier ψ) :
    (∀ T : PaperLib.ReducedGroupCStar Γ,
      Tendsto (fun n ↦ schurMultiplierReduced (φ n) (hφ n) T) atTop
        (𝓝 (schurMultiplierReduced ψ hψ T))) ↔
      (∃ C : ℝ, ∀ n, ‖schurMultiplierReduced (φ n) (hφ n)‖ ≤ C) ∧
        ∀ g : Γ, Tendsto (fun n ↦ φ n g) atTop (𝓝 (ψ g)) :=
  ⟨fun hsot ↦ ⟨ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise hsot,
      tendsto_pointwise_of_tendsto_sot_schurMultiplierReduced hφ hψ hsot⟩,
   fun ⟨⟨_, hC⟩, hpt⟩ ↦
      tendsto_sot_schurMultiplierReduced_of_eventually_norm_le hφ hψ (Eventually.of_forall hC) hpt⟩

end GroupSOT

end StrongOperatorTopology

/-! ### Concrete Witnesses -/

section ConcreteWitnesses

/-- Positive non-vacuity witness: `Group.signCharZMod2` on
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ induces completely positive Schur multipliers on
$\mathcal{B}(\ell^2)$, $C^*_u$, and $C^*_r$ with all cb-norms equal to $1$, sending $\lambda_1$ to
$-\lambda_1$. -/
theorem signCharZMod2_schurMultiplier_witness :
    ‖(schurMultiplierCP Group.signCharZMod2
        Group.isPositiveType_signCharZMod2).toCompletelyBoundedMap‖ = 1 ∧
      ‖(schurMultiplierRoeCP Group.signCharZMod2
        Group.isPositiveType_signCharZMod2).toCompletelyBoundedMap‖ = 1 ∧
      ‖(schurMultiplierReducedCP Group.signCharZMod2
        Group.isPositiveType_signCharZMod2).toCompletelyBoundedMap‖ = 1 ∧
      schurMultiplierReduced Group.signCharZMod2
          (isGroupSchurMultiplier_of_isPositiveType Group.isPositiveType_signCharZMod2)
          (PaperLib.leftRegular (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)) =
        -(PaperLib.leftRegular (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)) := by
  have h1 : (Group.signCharZMod2 1).re = 1 := by simp [Group.signCharZMod2_apply]
  have hgen : Group.signCharZMod2 (Multiplicative.ofAdd 1) = -1 := by
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp [Group.signCharZMod2_apply, Group.signRepZMod2_apply, hne]
  exact ⟨by rw [norm_schurMultiplierCP_cb, h1], by rw [norm_schurMultiplierRoeCP_cb, h1],
    by rw [norm_schurMultiplierReducedCP_cb, h1],
    by rw [schurMultiplierReduced_leftRegular, hgen, neg_one_smul]⟩

end ConcreteWitnesses

end CStarAlgebra
