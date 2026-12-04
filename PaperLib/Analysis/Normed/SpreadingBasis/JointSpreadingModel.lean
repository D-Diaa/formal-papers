/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.SpreadingBasis.AsymptoticModel
public import PaperLib.Analysis.Normed.SpreadingBasis.Basic
public import Mathlib.Analysis.Normed.Module.Bases

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Defs

/-!
# Joint Spreading Models and Uniform $\ell_p$ Equivalence

This module develops joint spreading models of finite arrays of sequences via strict plegma
families (Argyros–Georgiou–Lagos–Motakis) on top of
`PaperLib.Analysis.Normed.SpreadingBasis.AsymptoticModel`:

1. `PaperLib.NormedSpace.GeneratesJointSpreadingModel`, diagonal specialization to asymptotic
   models, `PaperLib.NormedSpace.AdmitsUniformlyUniqueJointSpreadingModel`, and
   `PaperLib.NormedSpace.AdmitsUniformlyUniqueJointSpreadingModelLp`.
2. Infinite-Ramsey stabilization along strict plegmas and extraction of a subsequence generating a
   joint spreading model (`PaperLib.NormedSpace.exists_subseq_generatesJointSpreadingModel`).
3. Equivalence with uniform strict-plegma $\ell_p$ bounds
   (`PaperLib.NormedSpace.admitsUniformlyUniqueJointSpreadingModelLp_iff`) and specializations to
   `PaperLib.NormedSpace.normalizedBlockSeqs` and `PaperLib.NormedSpace.normalizedWeaklyNullSeqs`.
4. Implication
   `PaperLib.NormedSpace.AdmitsUniformlyUniqueJointSpreadingModelLp.admitsAsymptoticModelEquivLp`
   and uniqueness of asymptotic models.

## Main declarations

- `PaperLib.NormedSpace.GeneratesJointSpreadingModel`,
  `PaperLib.NormedSpace.AdmitsUniformlyUniqueJointSpreadingModel`,
  `PaperLib.NormedSpace.AdmitsUniformlyUniqueJointSpreadingModelLp`
- `PaperLib.NormedSpace.exists_subseq_generatesJointSpreadingModel`,
  `PaperLib.NormedSpace.admitsUniformlyUniqueJointSpreadingModelLp_iff`,
  `PaperLib.NormedSpace.admitsUniformlyUniqueJointSpreadingModelLp_iff_normalizedBlockSeqs`,
  `PaperLib.NormedSpace.admitsUniformlyUniqueJointSpreadingModelLp_iff_normalizedWeaklyNullSeqs`
- `PaperLib.NormedSpace.admitsAsymptoticModelEquivLp_of_forall_plegma_lp_bounds`,
  `PaperLib.NormedSpace.AdmitsUniformlyUniqueJointSpreadingModelLp.admitsAsymptoticModelEquivLp`,
  `PaperLib.NormedSpace.AdmitsUniformlyUniqueJointSpreadingModelLp.admitsUniqueAsymptoticModel`
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped BigOperators NNReal

namespace PaperLib

namespace NormedSpace

namespace JointSeqSpaceAux

private structure SeqSpace (α : Type) (tag : Type*) : Type where
  val : α →₀ ℝ

private def seqEquiv (α : Type) (tag : Type*) : SeqSpace α tag ≃ (α →₀ ℝ) where
  toFun := SeqSpace.val
  invFun := SeqSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instAddCommGroup (α : Type) (tag : Type*) :
    AddCommGroup (SeqSpace α tag) := (seqEquiv α tag).addCommGroup

private noncomputable instance instModule (α : Type) (tag : Type*) :
    Module ℝ (SeqSpace α tag) where
  smul r x := ⟨r • x.val⟩
  one_smul x := by rcases x with ⟨_⟩; exact congrArg SeqSpace.mk (one_smul ℝ _)
  mul_smul r s x := by rcases x with ⟨_⟩; exact congrArg SeqSpace.mk (mul_smul r s _)
  smul_zero r := congrArg SeqSpace.mk (smul_zero r)
  smul_add r x y := by
    rcases x with ⟨_⟩; rcases y with ⟨_⟩; exact congrArg SeqSpace.mk (smul_add r _ _)
  add_smul r s x := by rcases x with ⟨_⟩; exact congrArg SeqSpace.mk (add_smul r s _)
  zero_smul x := by rcases x with ⟨_⟩; exact congrArg SeqSpace.mk (zero_smul ℝ _)

@[simp] private lemma smul_mk (α : Type) (tag : Type*) (r : ℝ) (x : α →₀ ℝ) :
    r • (⟨x⟩ : SeqSpace α tag) = ⟨r • x⟩ := rfl

private lemma sum_mk (α : Type) (tag : Type*) {ι : Type*} (s : Finset ι) (f : ι → (α →₀ ℝ)) :
    (∑ i ∈ s, (⟨f i⟩ : SeqSpace α tag)) = ⟨∑ i ∈ s, f i⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih]; rfl

end JointSeqSpaceAux

/-! ### 5. Joint Spreading Models (AGLM) and Lemma `ell_p` Equivalent Form -/

section JointSpreadingModels

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite array `x : Fin l → ℕ → X` *generates a joint spreading model* `e : Fin l → ℕ → E`
if for every `ε > 0` and `n : ℕ` there exists `k₀ : ℕ` such that for every strict plegma
`s : Fin l → Fin n → ℕ` with `∀ i j, k₀ ≤ s i j` and every `a : Fin l → Fin n → ℝ` with
`|a i j| ≤ 1`, `|‖∑ i j, a i j • x i (s i j)‖ - ‖∑ i j, a i j • e i j‖| < ε`. -/
@[expose] def GeneratesJointSpreadingModel {l : ℕ} (x : Fin l → ℕ → X) {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin l → ℕ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ k₀ : ℕ, ∀ s : Fin l → Fin n → ℕ,
    Finset.IsStrictPlegma s → (∀ i j, k₀ ≤ s i j) →
    ∀ a : Fin l → Fin n → ℝ, (∀ i j, |a i j| ≤ 1) →
      |‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ -
        ‖∑ i : Fin l, ∑ j : Fin n, a i j • e i j.1‖| < ε

/-- Definitional equality for `PaperLib.NormedSpace.GeneratesJointSpreadingModel`. -/
theorem generatesJointSpreadingModel_def {l : ℕ} (x : Fin l → ℕ → X) {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin l → ℕ → E) :
    GeneratesJointSpreadingModel x e = (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ k₀ : ℕ,
      ∀ s : Fin l → Fin n → ℕ, Finset.IsStrictPlegma s → (∀ i j, k₀ ≤ s i j) →
      ∀ a : Fin l → Fin n → ℝ, (∀ i j, |a i j| ≤ 1) →
        |‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ -
          ‖∑ i : Fin l, ∑ j : Fin n, a i j • e i j.1‖| < ε) := rfl

/-- Characterization of `PaperLib.NormedSpace.GeneratesJointSpreadingModel`. -/
@[grind =] theorem generatesJointSpreadingModel_iff {l : ℕ} {x : Fin l → ℕ → X} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {e : Fin l → ℕ → E} :
    GeneratesJointSpreadingModel x e ↔ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ k₀ : ℕ,
      ∀ s : Fin l → Fin n → ℕ, Finset.IsStrictPlegma s → (∀ i j, k₀ ≤ s i j) →
      ∀ a : Fin l → Fin n → ℝ, (∀ i j, |a i j| ≤ 1) →
        |‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ -
          ‖∑ i : Fin l, ∑ j : Fin n, a i j • e i j.1‖| < ε := Iff.rfl

/-- Passing to a common column subsequence preserves the generated joint spreading model. -/
theorem GeneratesJointSpreadingModel.comp_strictMono {l : ℕ} {x : Fin l → ℕ → X} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {e : Fin l → ℕ → E}
    (hx : GeneratesJointSpreadingModel x e) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    GeneratesJointSpreadingModel (fun i j ↦ x i (σ j)) e := by
  intro ε hε n; obtain ⟨k₀, hk₀⟩ := hx ε hε n
  exact ⟨k₀, fun s hs hs0 a ha ↦ hk₀ (fun i j ↦ σ (s i j)) (hs.comp_strictMono hσ)
    (fun i j ↦ (hs0 i j).trans (hσ.id_le (s i j))) a ha⟩

/-- A `1`-row joint spreading model whose limit sequence is basic is a spreading model. -/
theorem GeneratesJointSpreadingModel.isSpreadingModel_of_one {x : Fin 1 → ℕ → X} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {e : Fin 1 → ℕ → E}
    (he : GeneratesJointSpreadingModel x e) (hb : IsBasicSequence (e 0)) :
    IsSpreadingModel (x 0) (e 0) := by
  rw [isSpreadingModel_iff]; refine ⟨hb, fun k a ε hε ↦ ?_⟩
  let M : ℝ := ((Finset.univ.sup (fun i : Fin k ↦ ‖a i‖₊) : NNReal) : ℝ) + 1
  have hM : 0 < M := by positivity
  obtain ⟨k₀, hk₀⟩ := he (ε / M) (div_pos hε hM) k
  refine ⟨k₀, fun j hj hj0 ↦ ?_⟩
  let a' : Fin 1 → Fin k → ℝ := fun _ i ↦ a i / M
  have ha' (_ : Fin 1) (r : Fin k) : |a' 0 r| ≤ 1 := by
    rw [abs_div, abs_of_pos hM, div_le_one hM]
    have hle : |a r| ≤ ((Finset.univ.sup (fun i : Fin k ↦ ‖a i‖₊) : NNReal) : ℝ) := by
      simpa only [← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe] using
        Finset.le_sup (f := fun i : Fin k ↦ ‖a i‖₊) (Finset.mem_univ r)
    linarith
  have happrox := hk₀ (fun _ i ↦ j i) ⟨fun _ ↦ hj, fun _ _ _ _ h ↦ hj h,
    fun {i₁ i₂} _ h ↦ absurd h (by omega)⟩ (fun _ r ↦ hj0 r) a' ha'
  have hnorm1 : ‖∑ i : Fin 1, ∑ r : Fin k, a' i r • x i (j r)‖ =
      M⁻¹ * ‖∑ r : Fin k, a r • x 0 (j r)‖ := by
    simp only [Fin.sum_univ_one, a', div_eq_inv_mul, mul_smul, ← Finset.smul_sum, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hM).le]
  have hnorm2 : ‖∑ i : Fin 1, ∑ r : Fin k, a' i r • e i r.1‖ =
      M⁻¹ * ‖∑ r : Fin k, a r • e 0 r.1‖ := by
    simp only [Fin.sum_univ_one, a', div_eq_inv_mul, mul_smul, ← Finset.smul_sum, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hM).le]
  rw [hnorm1, hnorm2, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hM),
    inv_mul_lt_iff₀ hM, mul_div_cancel₀ _ hM.ne'] at happrox
  exact happrox

end JointSpreadingModels

section JointSpreadingModelDefs

/-- `X` *admits a uniformly unique joint spreading model* with respect to `F` if there exists
`C > 0` such that any two `l`-arrays in `F` generating joint spreading models generate
`C`-equivalent arrays. -/
@[expose] def AdmitsUniformlyUniqueJointSpreadingModel (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (F : Set (ℕ → X)) : Prop :=
  ∃ C > 0, ∀ {l : ℕ} (x₁ x₂ : Fin l → ℕ → X), (∀ i, x₁ i ∈ F) → (∀ i, x₂ i ∈ F) →
    ∀ {E₁ E₂ : Type} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e₁ : Fin l → ℕ → E₁) (e₂ : Fin l → ℕ → E₂),
      GeneratesJointSpreadingModel x₁ e₁ → GeneratesJointSpreadingModel x₂ e₂ →
        ∀ (n : ℕ) (a : Fin l → Fin n → ℝ),
          C⁻¹ * ‖∑ i : Fin l, ∑ j : Fin n, a i j • e₁ i j.1‖ ≤
              ‖∑ i : Fin l, ∑ j : Fin n, a i j • e₂ i j.1‖ ∧
            ‖∑ i : Fin l, ∑ j : Fin n, a i j • e₂ i j.1‖ ≤
              C * ‖∑ i : Fin l, ∑ j : Fin n, a i j • e₁ i j.1‖

/-- Definitional equality for `PaperLib.NormedSpace.AdmitsUniformlyUniqueJointSpreadingModel`. -/
theorem admitsUniformlyUniqueJointSpreadingModel_def (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (F : Set (ℕ → X)) :
    AdmitsUniformlyUniqueJointSpreadingModel X F = (∃ C > 0, ∀ {l : ℕ} (x₁ x₂ : Fin l → ℕ → X),
      (∀ i, x₁ i ∈ F) → (∀ i, x₂ i ∈ F) →
        ∀ {E₁ E₂ : Type} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
          [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
          (e₁ : Fin l → ℕ → E₁) (e₂ : Fin l → ℕ → E₂),
          GeneratesJointSpreadingModel x₁ e₁ → GeneratesJointSpreadingModel x₂ e₂ →
            ∀ (n : ℕ) (a : Fin l → Fin n → ℝ),
              C⁻¹ * ‖∑ i : Fin l, ∑ j : Fin n, a i j • e₁ i j.1‖ ≤
                  ‖∑ i : Fin l, ∑ j : Fin n, a i j • e₂ i j.1‖ ∧
                ‖∑ i : Fin l, ∑ j : Fin n, a i j • e₂ i j.1‖ ≤
                  C * ‖∑ i : Fin l, ∑ j : Fin n, a i j • e₁ i j.1‖) := rfl

/-- `X` *admits `\ell_p` as a uniformly unique joint spreading model* with respect to `F` if
`1 ≤ p` and there exist `c, C > 0` such that every joint spreading model generated by any finite
array in `F` is `(c, C)`-equivalent to `\ell_p`. -/
@[expose] def AdmitsUniformlyUniqueJointSpreadingModelLp (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (F : Set (ℕ → X)) (p : ℝ) : Prop :=
  1 ≤ p ∧ ∃ c > 0, ∃ C > 0,
    ∀ {l : ℕ} (x : Fin l → ℕ → X), (∀ i, x i ∈ F) →
      ∀ {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin l → ℕ → E),
        GeneratesJointSpreadingModel x e → ∀ (n : ℕ) (a : Fin l → Fin n → ℝ),
          c * lpFinProdNorm p a ≤ ‖∑ i : Fin l, ∑ j : Fin n, a i j • e i j.1‖ ∧
            ‖∑ i : Fin l, ∑ j : Fin n, a i j • e i j.1‖ ≤ C * lpFinProdNorm p a

/-- Definitional equality for
`PaperLib.NormedSpace.AdmitsUniformlyUniqueJointSpreadingModelLp`. -/
theorem admitsUniformlyUniqueJointSpreadingModelLp_def (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (F : Set (ℕ → X)) (p : ℝ) :
    AdmitsUniformlyUniqueJointSpreadingModelLp X F p = (1 ≤ p ∧ ∃ c > 0, ∃ C > 0,
      ∀ {l : ℕ} (x : Fin l → ℕ → X), (∀ i, x i ∈ F) →
        ∀ {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin l → ℕ → E),
          GeneratesJointSpreadingModel x e → ∀ (n : ℕ) (a : Fin l → Fin n → ℝ),
            c * lpFinProdNorm p a ≤ ‖∑ i : Fin l, ∑ j : Fin n, a i j • e i j.1‖ ∧
              ‖∑ i : Fin l, ∑ j : Fin n, a i j • e i j.1‖ ≤ C * lpFinProdNorm p a) := rfl

end JointSpreadingModelDefs

section JointSpreadingModels

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform `\ell_p` joint spreading models imply a uniformly unique joint spreading model. -/
theorem AdmitsUniformlyUniqueJointSpreadingModelLp.admitsUniformlyUniqueJointSpreadingModel
    {F : Set (ℕ → X)} {p : ℝ} (hX : AdmitsUniformlyUniqueJointSpreadingModelLp X F p) :
    AdmitsUniformlyUniqueJointSpreadingModel X F := by
  obtain ⟨_, c, hc, C, hC, hbound⟩ := hX
  refine ⟨max (C / c) 1, lt_max_of_lt_right zero_lt_one,
    fun x₁ x₂ hx₁ hx₂ E₁ _ _ E₂ _ _ e₁ e₂ he₁ he₂ n a ↦ ?_⟩
  have h1 := hbound x₁ hx₁ e₁ he₁ n a; have h2 := hbound x₂ hx₂ e₂ he₂ n a
  have hK1 : C / c ≤ max (C / c) 1 := le_max_left _ _
  have hK2 : (max (C / c) 1)⁻¹ ≤ c / C := by
    have hi := inv_anti₀ (div_pos hC hc) hK1; rwa [inv_div] at hi
  refine ⟨?_, ?_⟩
  · calc (max (C / c) 1)⁻¹ * ‖∑ i, ∑ j, a i j • e₁ i j.1‖
        ≤ (c / C) * ‖∑ i, ∑ j, a i j • e₁ i j.1‖ :=
          mul_le_mul_of_nonneg_right hK2 (norm_nonneg _)
      _ ≤ (c / C) * (C * lpFinProdNorm p a) := mul_le_mul_of_nonneg_left h1.2 (div_pos hc hC).le
      _ = c * lpFinProdNorm p a := by field_simp [hC.ne']
      _ ≤ ‖∑ i, ∑ j, a i j • e₂ i j.1‖ := h2.1
  · calc ‖∑ i, ∑ j, a i j • e₂ i j.1‖ ≤ C * lpFinProdNorm p a := h2.2
      _ = (C / c) * (c * lpFinProdNorm p a) := by field_simp [hc.ne']
      _ ≤ (C / c) * ‖∑ i, ∑ j, a i j • e₁ i j.1‖ :=
          mul_le_mul_of_nonneg_left h1.1 (div_pos hC hc).le
      _ ≤ max (C / c) 1 * ‖∑ i, ∑ j, a i j • e₁ i j.1‖ :=
          mul_le_mul_of_nonneg_right hK1 (norm_nonneg _)

private lemma exists_subseq_cauchy_plegma {l : ℕ} {x : Fin l → ℕ → X} {B : ℝ} (hB : 0 < B)
    (hx_bdd : ∀ i j, ‖x i j‖ ≤ B) {L : Set ℕ} (hL : L.Infinite) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, m n ∈ L) ∧
      ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ), ∃ k₀ : ℕ, ∀ (s₁ s₂ : Fin l → Fin n → ℕ),
        Finset.IsStrictPlegma s₁ → Finset.IsStrictPlegma s₂ →
        (∀ i j, k₀ ≤ s₁ i j) → (∀ i j, k₀ ≤ s₂ i j) →
        ∀ a : Fin l → Fin n → ℝ, (∀ i j, |a i j| ≤ 1) →
          |‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (m (s₁ i j))‖ -
            ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (m (s₂ i j))‖| < ε := by
  classical
  have : Nonempty (ℕ × (Σ n : ℕ, Fin l → Fin n → ℚ)) := ⟨(0, ⟨0, fun _ ↦ Fin.elim0⟩)⟩
  obtain ⟨task, htask_surj⟩ := exists_surjective_nat (ℕ × (Σ n : ℕ, Fin l → Fin n → ℚ))
  have hstep (t : ℕ) (S : {A : Set ℕ // A ⊆ L ∧ A.Infinite}) :
      ∃ S' : {A : Set ℕ // A ⊆ L ∧ A.Infinite}, S'.1 ⊆ S.1 ∧
        let p := (task t).1; let n := (task t).2.1; let q := (task t).2.2
        ∀ (A₁ A₂ : Finset ℕ) (h₁ : A₁.card = n * l) (h₂ : A₂.card = n * l),
          (↑A₁ : Set ℕ) ⊆ S'.1 → (↑A₂ : Set ℕ) ⊆ S'.1 →
          |‖∑ i : Fin l, ∑ j : Fin n, (q i j : ℝ) •
              x i (Finset.strictPlegmaOfFinset A₁ h₁ i j)‖ -
            ‖∑ i : Fin l, ∑ j : Fin n, (q i j : ℝ) •
              x i (Finset.strictPlegmaOfFinset A₂ h₂ i j)‖| ≤ 1 / ((p : ℝ) + 1) := by
    set p := (task t).1; set n := (task t).2.1; set q := (task t).2.2
    set step : ℝ := 1 / ((p : ℝ) + 1); have hstep_pos : 0 < step := by positivity
    set bound : ℝ := (∑ i : Fin l, ∑ j : Fin n, |(q i j : ℝ)|) * B
    set Q : ℕ := ⌈bound / step⌉₊ + 2
    let val (A : Finset ℕ) (hA : A.card = n * l) : ℝ :=
      ‖∑ i : Fin l, ∑ j : Fin n, (q i j : ℝ) • x i (Finset.strictPlegmaOfFinset A hA i j)‖
    have hval_nn (A : Finset ℕ) (hA : A.card = n * l) : 0 ≤ val A hA := norm_nonneg _
    have hval_le (A : Finset ℕ) (hA : A.card = n * l) : val A hA ≤ bound := by
      calc val A hA ≤ ∑ i : Fin l, ∑ j : Fin n, |(q i j : ℝ)| * B :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (hx_bdd _ _) (abs_nonneg _)))
        _ = bound := by simp [bound, Finset.sum_mul]
    have hfloor_lt (A : Finset ℕ) (hA : A.card = n * l) : ⌊val A hA / step⌋₊ < Q - 1 := by
      have hdiv := div_le_div_of_nonneg_right (hval_le A hA) hstep_pos.le
      have hQ1 : ((Q - 1 : ℕ) : ℝ) = (⌈bound / step⌉₊ : ℝ) + 1 := by
        rw [show Q - 1 = ⌈bound / step⌉₊ + 1 by omega]; push_cast; rfl
      exact (Nat.floor_lt (div_nonneg (hval_nn A hA) hstep_pos.le)).mpr
        (by linarith [Nat.le_ceil (bound / step)])
    let c : {A : Finset ℕ // A.card = n * l} → Fin Q := fun ⟨A, hA⟩ ↦
      ⟨min (Q - 1) ⌊val A hA / step⌋₊, by omega⟩
    obtain ⟨H, col, hHS, hHinf, hHmono⟩ :=
      PaperLib.Set.Infinite.exists_monochromatic_finset S.2.2 (n * l) c
    refine ⟨⟨H, hHS.trans S.2.1, hHinf⟩, hHS, fun A₁ A₂ h₁ h₂ hA₁ hA₂ ↦ ?_⟩
    have heq := congrArg Fin.val ((hHmono A₁ h₁ hA₁).trans (hHmono A₂ h₂ hA₂).symm)
    simp only [c, min_eq_right (hfloor_lt A₁ h₁).le, min_eq_right (hfloor_lt A₂ h₂).le] at heq
    have hfl₁ := Nat.floor_le (div_nonneg (hval_nn A₁ h₁) hstep_pos.le)
    have hlt₁ := Nat.lt_floor_add_one (val A₁ h₁ / step)
    have hfl₂ := Nat.floor_le (div_nonneg (hval_nn A₂ h₂) hstep_pos.le)
    have hlt₂ := Nat.lt_floor_add_one (val A₂ h₂ / step)
    rw [heq] at hfl₁ hlt₁
    have habs : |val A₁ h₁ / step - val A₂ h₂ / step| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rwa [← sub_div, abs_div, abs_of_pos hstep_pos, div_le_one hstep_pos] at habs
  choose nextS hnext_sub hnext_osc using hstep
  let Sseq : ℕ → {A : Set ℕ // A ⊆ L ∧ A.Infinite} :=
    Nat.rec ⟨L, Subset.rfl, hL⟩ fun t S ↦ nextS t S
  have hS_anti : Antitone (fun t ↦ (Sseq t).1) :=
    antitone_nat_of_succ_le fun t ↦ hnext_sub t (Sseq t)
  let pickNext (t prev : ℕ) : ℕ := (((Sseq (t + 1)).2.2).sdiff (finite_Iic prev)).nonempty.choose
  have hpick_spec (t prev : ℕ) : pickNext t prev ∈ (Sseq (t + 1)).1 \ Iic prev :=
    (((Sseq (t + 1)).2.2).sdiff (finite_Iic prev)).nonempty.choose_spec
  let m : ℕ → ℕ := Nat.rec ((Sseq 0).2.2.nonempty.choose) fun t prev ↦ pickNext t prev
  have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun t ↦ by
    have hnot : ¬ m (t + 1) ≤ m t := (hpick_spec t (m t)).2; omega
  have hm_mem (t k : ℕ) (htk : t ≤ k) : m k ∈ (Sseq t).1 := by
    rcases k with _ | k'
    · obtain rfl : t = 0 := by omega
      exact (Sseq 0).2.2.nonempty.choose_spec
    · exact hS_anti (by omega : t ≤ k' + 1) (hpick_spec k' (m k')).1
  refine ⟨m, hm_mono, fun n ↦ (Sseq 0).2.1 (hm_mem 0 n (Nat.zero_le n)), fun ε hε n ↦ ?_⟩
  let M : ℕ := ⌈4 * ((l * n : ℕ) + 1) * B / ε⌉₊ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_inv : 1 / (M : ℝ) ≤ ε / (4 * ((l * n : ℕ) + 1) * B) := by
    have hceil : 4 * ((l * n : ℕ) + 1) * B / ε ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by simp only [M]; push_cast; linarith)
    rw [div_le_div_iff₀ hM_pos (by positivity), one_mul]
    calc 4 * ((l * n : ℕ) + 1) * B = (4 * ((l * n : ℕ) + 1) * B / ε) * ε := by field_simp [hε.ne']
      _ ≤ ε * (M : ℝ) := by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_right hceil hε.le
  let grid : Finset ℚ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun z : ℤ ↦ (z : ℚ) / (M : ℚ))
  obtain ⟨p, hp⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  let tOf (g : Fin l → Fin n → ↑grid) : ℕ := (htask_surj (p, ⟨n, fun i j ↦ (g i j).1⟩)).choose
  have htOf_spec (g : Fin l → Fin n → ↑grid) : task (tOf g) = (p, ⟨n, fun i j ↦ (g i j).1⟩) :=
    (htask_surj (p, ⟨n, fun i j ↦ (g i j).1⟩)).choose_spec
  refine ⟨Finset.univ.sup tOf + 1, fun s₁ s₂ hs₁ hs₂ hs₁0 hs₂0 a ha ↦ ?_⟩
  have hmem_grid (i : Fin l) (j : Fin n) : ((⌊a i j * (M : ℝ)⌋ : ℤ) : ℚ) / (M : ℚ) ∈ grid := by
    refine Finset.mem_image.mpr ⟨⌊a i j * (M : ℝ)⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [Int.le_floor]; push_cast; nlinarith [(abs_le.mp (ha i j)).1, hM_pos.le]
    · rw [← @Int.cast_le ℝ]; push_cast
      exact (Int.floor_le _).trans (by nlinarith [(abs_le.mp (ha i j)).2, hM_pos.le])
  let g : Fin l → Fin n → ↑grid :=
    fun i j ↦ ⟨((⌊a i j * (M : ℝ)⌋ : ℤ) : ℚ) / (M : ℚ), hmem_grid i j⟩
  have hg_close (i : Fin l) (j : Fin n) : |a i j - ((g i j).1 : ℝ)| ≤ 1 / (M : ℝ) := by
    have hmul : a i j - ((g i j).1 : ℝ) =
        (a i j * (M : ℝ) - (⌊a i j * (M : ℝ)⌋ : ℝ)) / (M : ℝ) := by
      simp only [g, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]; field_simp [hM_pos.ne']
    rw [hmul, abs_div, abs_of_pos hM_pos, div_le_div_iff_of_pos_right hM_pos, abs_le]
    exact ⟨by linarith [Int.floor_le (a i j * (M : ℝ))],
      by linarith [Int.lt_floor_add_one (a i j * (M : ℝ))]⟩
  have hpack (s : Fin l → Fin n → ℕ) (hs : Finset.IsStrictPlegma s)
      (hs0 : ∀ i j, Finset.univ.sup tOf + 1 ≤ s i j) :
      ∃ (A : Finset ℕ) (hA : A.card = n * l), (↑A : Set ℕ) ⊆ (Sseq (tOf g + 1)).1 ∧
        Finset.strictPlegmaOfFinset A hA = fun i j ↦ m (s i j) := by
    have hms := hs.comp_strictMono hm_mono
    refine ⟨Finset.univ.image (fun p : Fin l × Fin n ↦ m (s p.1 p.2)), hms.toFinset_card,
      fun z hz ↦ ?_, Finset.strictPlegmaOfFinset_image_eq hms⟩
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hz
    exact hm_mem (tOf g + 1) (s i j)
      ((Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ g)) 1).trans (hs0 i j))
  obtain ⟨A₁, hA₁, hA₁_sub, hA₁_eq⟩ := hpack s₁ hs₁ hs₁0
  obtain ⟨A₂, hA₂, hA₂_sub, hA₂_eq⟩ := hpack s₂ hs₂ hs₂0
  have hosc_raw := hnext_osc (tOf g) (Sseq (tOf g))
  change ∀ (A₁' A₂' : Finset ℕ) (h₁' : A₁'.card = (task (tOf g)).2.1 * l)
      (h₂' : A₂'.card = (task (tOf g)).2.1 * l),
      (↑A₁' : Set ℕ) ⊆ (Sseq (tOf g + 1)).1 → (↑A₂' : Set ℕ) ⊆ (Sseq (tOf g + 1)).1 → _ at hosc_raw
  rw [htOf_spec g] at hosc_raw
  have hq_osc := hosc_raw A₁ A₂ hA₁ hA₂ hA₁_sub hA₂_sub
  rw [hA₁_eq, hA₂_eq] at hq_osc
  have happrox_g (s : Fin l → Fin n → ℕ) :
      |‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (m (s i j))‖ -
        ‖∑ i : Fin l, ∑ j : Fin n, ((g i j).1 : ℝ) • x i (m (s i j))‖| ≤ ε / 4 := by
    calc |‖∑ i, ∑ j, a i j • x i (m (s i j))‖ - ‖∑ i, ∑ j, ((g i j).1 : ℝ) • x i (m (s i j))‖|
        ≤ ‖∑ i : Fin l, ∑ j : Fin n, (a i j - ((g i j).1 : ℝ)) • x i (m (s i j))‖ := by
          refine (abs_norm_sub_norm_le _ _).trans_eq (congrArg norm ?_)
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
      _ ≤ ∑ i : Fin l, ∑ j : Fin n, (1 / (M : ℝ)) * B :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (hg_close i j) (hx_bdd _ _) (norm_nonneg _) (by positivity)))
      _ = ((l * n : ℕ) : ℝ) * (1 / (M : ℝ) * B) := by simp [mul_assoc]
      _ ≤ ((l * n : ℕ) : ℝ) * (ε / (4 * ((l * n : ℕ) + 1) * B) * B) := by gcongr
      _ ≤ ε / 4 := by
          calc ((l * n : ℕ) : ℝ) * (ε / (4 * ((l * n : ℕ) + 1) * B) * B)
              = (((l * n : ℕ) : ℝ) / (((l * n : ℕ) + 1 : ℕ) : ℝ)) * (ε / 4) := by
                push_cast; field_simp [hB.ne']
            _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right
                ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr (Nat.le_succ _))) (by positivity)
            _ = ε / 4 := one_mul _
  have htri1 := abs_sub_le ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (m (s₁ i j))‖
    ‖∑ i : Fin l, ∑ j : Fin n, ((g i j).1 : ℝ) • x i (m (s₁ i j))‖
    ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (m (s₂ i j))‖
  have htri2 := abs_sub_le ‖∑ i : Fin l, ∑ j : Fin n, ((g i j).1 : ℝ) • x i (m (s₁ i j))‖
    ‖∑ i : Fin l, ∑ j : Fin n, ((g i j).1 : ℝ) • x i (m (s₂ i j))‖
    ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (m (s₂ i j))‖
  rw [abs_sub_comm ‖∑ i : Fin l, ∑ j : Fin n, ((g i j).1 : ℝ) • x i (m (s₂ i j))‖] at htri2
  linarith [happrox_g s₁, happrox_g s₂]

/-- **Ramsey extraction of joint spreading models.** Every bounded finite array `x : Fin l → ℕ → X`
admits a subsequence inside any infinite set `L : Set ℕ` generating a joint spreading model. -/
theorem exists_subseq_generatesJointSpreadingModel {l : ℕ} (x : Fin l → ℕ → X) {B : ℝ}
    (hx_bdd : ∀ i j, ‖x i j‖ ≤ B) {L : Set ℕ} (hL : L.Infinite) :
    ∃ (m : ℕ → ℕ) (E : Type) (_ : SeminormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (e : Fin l → ℕ → E), StrictMono m ∧ (∀ k, m k ∈ L) ∧
        GeneratesJointSpreadingModel (fun i j ↦ x i (m j)) e := by
  classical
  set B' : ℝ := max B 1
  obtain ⟨m, hm, hmL, hcauchy⟩ := exists_subseq_cauchy_plegma
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (fun i j ↦ (hx_bdd i j).trans (le_max_left _ _)) hL
  let u : Fin l → ℕ → X := fun i j ↦ x i (m j)
  let seqNorm (c : (Fin l × ℕ) →₀ ℝ) (k : ℕ) : ℝ :=
    ‖c.sum fun p r ↦ r • u p.1 (k + p.2 * l + p.1.1)‖
  let shiftPlegma (k n : ℕ) : Fin l → Fin n → ℕ := fun i j ↦ k + j.1 * l + i.1
  have hshift_strict (k n : ℕ) : Finset.IsStrictPlegma (shiftPlegma k n) := by
    refine ⟨fun i a b hab ↦ ?_, fun i₁ i₂ j₁ j₂ hj ↦ ?_,
      fun {i₁ i₂} j hi ↦ Nat.add_lt_add_left hi _⟩
    · dsimp [shiftPlegma]; have := Nat.mul_lt_mul_of_pos_right hab i.pos; omega
    · dsimp [shiftPlegma]
      have hmul : (j₁.1 + 1) * l ≤ j₂.1 * l := Nat.mul_le_mul_right l hj
      have hi1 : i₁.1 < l := i₁.2
      calc k + j₁.1 * l + i₁.1 < k + j₁.1 * l + l := by omega
        _ = k + (j₁.1 + 1) * l := by ring
        _ ≤ k + j₂.1 * l + i₂.1 := by omega
  let ofFin {n : ℕ} (a : Fin l → Fin n → ℝ) : (Fin l × ℕ) →₀ ℝ :=
    ∑ i : Fin l, ∑ j : Fin n, Finsupp.single (i, j.1) (a i j)
  have hofFin_apply {n : ℕ} (a : Fin l → Fin n → ℝ) (p : Fin l × ℕ) :
      ofFin a p = if hp : p.2 < n then a p.1 ⟨p.2, hp⟩ else 0 := by
    simp only [ofFin, Finset.sum_apply', Finsupp.single_apply]; split_ifs with hp
    · exact (Finset.sum_eq_single p.1 (fun i _ hi ↦ Finset.sum_eq_zero fun r _ ↦ by
        simp [Prod.ext_iff, hi]) (fun h ↦ absurd (Finset.mem_univ _) h)).trans
        ((Finset.sum_eq_single ⟨p.2, hp⟩
          (fun r _ hr ↦ by simp [Prod.ext_iff, Fin.ext_iff.not.mp hr])
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp))
    · exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun r _ ↦ by
        simp [Prod.ext_iff, show r.1 ≠ p.2 by omega]
  have hseq_ofFin {n : ℕ} (a : Fin l → Fin n → ℝ) (k : ℕ) :
      seqNorm (ofFin a) k = ‖∑ i : Fin l, ∑ j : Fin n, a i j • u i (shiftPlegma k n i j)‖ := by
    dsimp only [seqNorm]; congr 1; rw [Finsupp.sum]
    have hsupp : (ofFin a).support ⊆ Finset.univ ×ˢ Finset.range n := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr <| by
        by_contra! hge
        exact (Finsupp.mem_support_iff.mp hp) (by simp [hofFin_apply, not_lt.mpr hge])⟩
    rw [Finset.sum_subset hsupp fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, zero_smul],
      Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (ofFin a) (i, j) • u i (k + j * l + i.1)) n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hofFin_apply, dite_eq_left_of_eq_true (eq_true j.2)]
  have hseq_eq_fin (c : (Fin l × ℕ) →₀ ℝ) (n : ℕ) (hn : ∀ p ∈ c.support, p.2 < n) (k : ℕ) :
      seqNorm c k = ‖∑ i : Fin l, ∑ j : Fin n, c (i, j.1) • u i (shiftPlegma k n i j)‖ := by
    have heq : ofFin (fun i : Fin l ↦ fun j : Fin n ↦ c (i, j.1)) = c := by
      ext p; rw [hofFin_apply]; split_ifs with hp
      · rfl
      · exact (Finsupp.notMem_support_iff.mp fun hm ↦ hp (hn p hm)).symm
    have h := hseq_ofFin (fun i : Fin l ↦ fun j : Fin n ↦ c (i, j.1)) k; rwa [heq] at h
  have hcauchy_seq (c : (Fin l × ℕ) →₀ ℝ) : CauchySeq (seqNorm c) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let n : ℕ := c.support.sup (fun p ↦ p.2 + 1)
    let S : ℝ := ((c.support.sup fun p ↦ ‖c p‖₊ : NNReal) : ℝ) + 1
    have hS : 0 < S := by positivity
    obtain ⟨k₀, hk₀⟩ := hcauchy (ε / S) (div_pos hε hS) n
    refine ⟨k₀, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    have hn (p : Fin l × ℕ) (hp : p ∈ c.support) : p.2 < n := by
      have := Finset.le_sup (f := fun q : Fin l × ℕ ↦ q.2 + 1) hp; omega
    rw [Real.dist_eq, hseq_eq_fin c n hn k₁, hseq_eq_fin c n hn k₂]
    let a : Fin l → Fin n → ℝ := fun i j ↦ c (i, j.1) / S
    have ha (i : Fin l) (j : Fin n) : |a i j| ≤ 1 := by
      rw [abs_div, abs_of_pos hS, div_le_one hS]
      by_cases hij : (i, j.1) ∈ c.support
      · have hle : |c (i, j.1)| ≤ ((c.support.sup fun p ↦ ‖c p‖₊ : NNReal) : ℝ) := by
          simpa only [← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe] using
            Finset.le_sup (f := fun p : Fin l × ℕ ↦ ‖c p‖₊) hij
        linarith
      · rw [Finsupp.notMem_support_iff.mp hij, abs_zero]; linarith
    have happrox := hk₀ (shiftPlegma k₁ n) (shiftPlegma k₂ n)
      (hshift_strict k₁ n) (hshift_strict k₂ n)
      (fun i j ↦ hk₁.trans (by dsimp [shiftPlegma]; omega))
      (fun i j ↦ hk₂.trans (by dsimp [shiftPlegma]; omega)) a ha
    have hsmul (k : ℕ) : ‖∑ i : Fin l, ∑ j : Fin n, a i j • u i (shiftPlegma k n i j)‖ =
        S⁻¹ * ‖∑ i : Fin l, ∑ j : Fin n, c (i, j.1) • u i (shiftPlegma k n i j)‖ := by
      simp only [a, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hS).le]
    rw [hsmul k₁, hsmul k₂, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hS),
      inv_mul_lt_iff₀ hS, mul_div_cancel₀ _ hS.ne'] at happrox
    exact happrox
  let ν (c : (Fin l × ℕ) →₀ ℝ) : ℝ := (cauchySeq_tendsto_of_complete (hcauchy_seq c)).choose
  have hν_lim (c : (Fin l × ℕ) →₀ ℝ) : Tendsto (seqNorm c) atTop (𝓝 (ν c)) :=
    (cauchySeq_tendsto_of_complete (hcauchy_seq c)).choose_spec
  have hν_smul (r : ℝ) (c : (Fin l × ℕ) →₀ ℝ) : ν (r • c) = |r| * ν c := by
    have heq : seqNorm (r • c) = fun k ↦ |r| * seqNorm c k := by
      ext k; dsimp only [seqNorm]
      have h1 : (r • c).sum (fun p s ↦ s • u p.1 (k + p.2 * l + p.1.1)) =
          r • c.sum (fun p s ↦ s • u p.1 (k + p.2 * l + p.1.1)) := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · simp only [Finsupp.sum, Finsupp.support_smul_eq hr0, Finsupp.coe_smul, Pi.smul_apply,
            smul_eq_mul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_smul r _ _
      rw [h1, norm_smul, Real.norm_eq_abs]
    exact tendsto_nhds_unique (hν_lim (r • c)) (heq ▸ (hν_lim c).const_mul |r|)
  have hν_tri (c d : (Fin l × ℕ) →₀ ℝ) : ν (c + d) ≤ ν c + ν d :=
    le_of_tendsto_of_tendsto' (hν_lim (c + d)) ((hν_lim c).add (hν_lim d)) fun k ↦ by
      dsimp only [seqNorm]
      have hsum : (c + d).sum (fun p r ↦ r • u p.1 (k + p.2 * l + p.1.1)) =
          c.sum (fun p r ↦ r • u p.1 (k + p.2 * l + p.1.1)) +
            d.sum (fun p r ↦ r • u p.1 (k + p.2 * l + p.1.1)) :=
        Finsupp.sum_add_index' (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)
      rw [hsum]; exact norm_add_le _ _
  let _ : SeminormedAddCommGroup (JointSeqSpaceAux.SeqSpace (Fin l × ℕ) (Fin l)) :=
    AddGroupSeminorm.toSeminormedAddCommGroup
      { toFun := fun z ↦ ν z.val
        map_zero' := tendsto_nhds_unique (hν_lim 0) (by simp [seqNorm])
        add_le' := fun y z ↦ hν_tri y.val z.val
        neg' := fun z ↦ by
          change ν (-z.val) = ν z.val
          simpa only [← neg_one_smul ℝ z.val, abs_neg, abs_one, one_mul] using
            hν_smul (-1 : ℝ) z.val }
  let _ : NormedSpace ℝ (JointSeqSpaceAux.SeqSpace (Fin l × ℕ) (Fin l)) :=
    { norm_smul_le := fun r z ↦ by
        change ν (r • z.val) ≤ ‖r‖ * ν z.val; rw [hν_smul, Real.norm_eq_abs] }
  let e : Fin l → ℕ → JointSeqSpaceAux.SeqSpace (Fin l × ℕ) (Fin l) :=
    fun i j ↦ ⟨Finsupp.single (i, j) 1⟩
  refine ⟨m, JointSeqSpaceAux.SeqSpace (Fin l × ℕ) (Fin l),
    inferInstance, inferInstance, e, hm, hmL, ?_⟩
  intro ε hε n; obtain ⟨k₀, hk₀⟩ := hcauchy (ε / 2) (half_pos hε) n
  refine ⟨k₀, fun s hs hs0 a ha ↦ ?_⟩
  have hsmul_e (i : Fin l) (j : Fin n) : a i j • e i j.1 =
      (⟨Finsupp.single (i, j.1) (a i j)⟩ : JointSeqSpaceAux.SeqSpace (Fin l × ℕ) (Fin l)) := by
    rw [JointSeqSpaceAux.smul_mk]; congr 1; ext p; simp [Finsupp.single_apply]
  have hsum_e : (∑ i : Fin l, ∑ j : Fin n, a i j • e i j.1) = ⟨ofFin a⟩ := by
    simp_rw [hsmul_e, JointSeqSpaceAux.sum_mk]; rfl
  have hnorm_e : ‖∑ i : Fin l, ∑ j : Fin n, a i j • e i j.1‖ = ν (ofFin a) := by rw [hsum_e]; rfl
  rw [hnorm_e]
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp (hν_lim (ofFin a)) (ε / 2) (half_pos hε)
  let k : ℕ := max k₀ k₁
  have hk_lim := hk₁ k (le_max_right k₀ k₁); rw [Real.dist_eq, hseq_ofFin a k] at hk_lim
  have hdiff := hk₀ s (shiftPlegma k n) hs (hshift_strict k n) hs0
    (fun i j ↦ (le_max_left k₀ k₁).trans (by dsimp [shiftPlegma]; omega)) a ha
  have htri := abs_sub_le ‖∑ i : Fin l, ∑ j : Fin n, a i j • u i (s i j)‖
    ‖∑ i : Fin l, ∑ j : Fin n, a i j • u i (shiftPlegma k n i j)‖ (ν (ofFin a))
  linarith

/-- **Lemma (`\ell_p` as a uniformly unique joint spreading model: equivalent form).**
For any subsequence-closed norm-bounded family `F : Set (ℕ → X)` and `1 ≤ p`, `X` admits `\ell_p`
as a uniformly unique joint spreading model with respect to `F` iff there exist `c, C > 0` such
that every finite array in `F` has an infinite `M ⊆ ℕ` whose strict plegmas are
`(c, C)`-`\ell_p`. -/
theorem admitsUniformlyUniqueJointSpreadingModelLp_iff {F : Set (ℕ → X)}
    (hF_sub : ∀ x ∈ F, ∀ σ : ℕ → ℕ, StrictMono σ → (x ∘ σ) ∈ F)
    (hF_bdd : ∀ x ∈ F, Bornology.IsBounded (Set.range x)) {p : ℝ} (hp : 1 ≤ p) :
    AdmitsUniformlyUniqueJointSpreadingModelLp X F p ↔
      ∃ c > 0, ∃ C > 0, ∀ (l n : ℕ) (x : Fin l → ℕ → X), (∀ i, x i ∈ F) →
        ∃ M : Set ℕ, M.Infinite ∧ ∀ s : Fin l → Fin n → ℕ, Finset.IsStrictPlegmaOn M s →
          ∀ a : Fin l → Fin n → ℝ,
            c * lpFinProdNorm p a ≤ ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ ∧
              ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ ≤ C * lpFinProdNorm p a := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  constructor
  · rintro ⟨_, c, hc, C, hC, hbound⟩
    refine ⟨c / 2, half_pos hc, C + c / 2, by positivity, fun l n x hx ↦ ?_⟩
    have hbdd_all : ∃ B : ℝ, ∀ i j, ‖x i j‖ ≤ B := by
      choose Bi hBi using fun i : Fin l ↦
        Metric.isBounded_iff_subset_closedBall 0 |>.mp (hF_bdd (x i) (hx i))
      refine ⟨((Finset.univ.sup fun i : Fin l ↦ ‖Bi i‖₊ : NNReal) : ℝ) + 1, fun i j ↦ ?_⟩
      have hmem : ‖x i j‖ ≤ Bi i := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hBi i (Set.mem_range_self j)
      have hle : |Bi i| ≤ ((Finset.univ.sup fun r : Fin l ↦ ‖Bi r‖₊ : NNReal) : ℝ) := by
        simpa only [← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe] using
          Finset.le_sup (f := fun r : Fin l ↦ ‖Bi r‖₊) (Finset.mem_univ i)
      linarith [le_abs_self (Bi i)]
    obtain ⟨B, hB⟩ := hbdd_all
    obtain ⟨m, E, _, _, e, hm, _, he⟩ :=
      exists_subseq_generatesJointSpreadingModel x hB Set.infinite_univ
    have hy : ∀ i, (fun j ↦ x i (m j)) ∈ F := fun i ↦ hF_sub (x i) (hx i) m hm
    obtain ⟨k₀, hk₀⟩ := he (c / 2) (half_pos hc) n
    refine ⟨m '' Set.Ici k₀, (Set.Ici_infinite k₀).image hm.injective.injOn, fun s hs a ↦ ?_⟩
    rcases eq_or_ne (lpFinProdNorm p a) 0 with ha0 | ha_ne
    · rw [(lpFinProdNorm_eq_zero_iff hp0 a).mp ha0]; simp [lpFinProdNorm_zero]
    · have hna_pos : 0 < lpFinProdNorm p a :=
        lt_of_le_of_ne (lpFinProdNorm_nonneg p a) (Ne.symm ha_ne)
      let N := lpFinProdNorm p a; let a' : Fin l → Fin n → ℝ := fun i j ↦ N⁻¹ * a i j
      have ha'_norm : lpFinProdNorm p a' = 1 := by
        rw [lpFinProdNorm_smul, abs_of_pos (inv_pos.mpr hna_pos), inv_mul_cancel₀ hna_pos.ne']
      choose r hr_ge hr_eq using fun i j ↦ hs.2 i j
      have hr_strict : Finset.IsStrictPlegma r :=
        ⟨fun i _ _ h ↦ hm.lt_iff_lt.mp (by rw [hr_eq, hr_eq]; exact hs.1.1 i h),
          fun i₁ i₂ _ _ h ↦ hm.lt_iff_lt.mp (by rw [hr_eq, hr_eq]; exact hs.1.2.1 i₁ i₂ h),
          fun j h ↦ hm.lt_iff_lt.mp (by rw [hr_eq, hr_eq]; exact hs.1.2.2 j h)⟩
      have happrox := hk₀ r hr_strict hr_ge a' fun i j ↦
        (abs_apply_le_lpFinProdNorm hp0 a' i j).trans_eq ha'_norm
      have hx_eq : ∑ i : Fin l, ∑ j : Fin n, a' i j • x i (m (r i j)) =
          N⁻¹ • ∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hr_eq i j, mul_smul]
      rw [hx_eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hna_pos).le] at happrox
      have he_b := hbound (fun i j ↦ x i (m j)) hy e he n a'
      rw [ha'_norm, mul_one, mul_one] at he_b
      have hlo : c / 2 ≤ N⁻¹ * ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ := by
        change c / 2 ≤ (lpFinProdNorm p a)⁻¹ * _
        linarith [(abs_lt.mp happrox).1, he_b.1]
      have hhi : N⁻¹ * ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ ≤ C + c / 2 := by
        change (lpFinProdNorm p a)⁻¹ * _ ≤ _
        linarith [(abs_lt.mp happrox).2, he_b.2]
      exact ⟨by rw [mul_comm]; exact (le_inv_mul_iff₀ hna_pos).mp hlo,
        by rw [mul_comm]; exact (inv_mul_le_iff₀ hna_pos).mp hhi⟩
  · rintro ⟨c, hc, C, hC, hM⟩
    refine ⟨hp, c, hc, C, hC, fun {l} x hx E _ _ e he n a ↦ ?_⟩
    rcases eq_or_ne (lpFinProdNorm p a) 0 with ha0 | ha_ne
    · rw [(lpFinProdNorm_eq_zero_iff hp0 a).mp ha0]; simp [lpFinProdNorm_zero]
    · have hna_pos : 0 < lpFinProdNorm p a :=
        lt_of_le_of_ne (lpFinProdNorm_nonneg p a) (Ne.symm ha_ne)
      let N := lpFinProdNorm p a; let a' : Fin l → Fin n → ℝ := fun i j ↦ N⁻¹ * a i j
      have ha'_norm : lpFinProdNorm p a' = 1 := by
        rw [lpFinProdNorm_smul, abs_of_pos (inv_pos.mpr hna_pos), inv_mul_cancel₀ hna_pos.ne']
      obtain ⟨M, hMinf, hMbound⟩ := hM l n x hx
      have hclose (ε : ℝ) (hε : 0 < ε) : c - ε ≤ ‖∑ i : Fin l, ∑ j : Fin n, a' i j • e i j.1‖ ∧
          ‖∑ i : Fin l, ∑ j : Fin n, a' i j • e i j.1‖ ≤ C + ε := by
        obtain ⟨k₀, hk₀⟩ := he ε hε n
        obtain ⟨s, hs, hs0⟩ := Finset.exists_strictPlegmaOn_of_infinite hMinf l n k₀
        have happrox := hk₀ s hs.1 hs0 a' fun i j ↦
          (abs_apply_le_lpFinProdNorm hp0 a' i j).trans_eq ha'_norm
        have hMb := hMbound s hs a'; rw [ha'_norm, mul_one, mul_one] at hMb
        exact ⟨by linarith [(abs_lt.mp happrox).2], by linarith [(abs_lt.mp happrox).1]⟩
      have hlo : c ≤ ‖∑ i : Fin l, ∑ j : Fin n, a' i j • e i j.1‖ := by
        by_contra! hlt
        obtain ⟨h1, _⟩ := hclose
          ((c - ‖∑ i : Fin l, ∑ j : Fin n, a' i j • e i j.1‖) / 2) (by linarith)
        linarith
      have hhi : ‖∑ i : Fin l, ∑ j : Fin n, a' i j • e i j.1‖ ≤ C := by
        by_contra! hlt
        obtain ⟨_, h2⟩ := hclose
          ((‖∑ i : Fin l, ∑ j : Fin n, a' i j • e i j.1‖ - C) / 2) (by linarith)
        linarith
      have he_eq : ∑ i : Fin l, ∑ j : Fin n, a' i j • e i j.1 =
          N⁻¹ • ∑ i : Fin l, ∑ j : Fin n, a i j • e i j.1 := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_smul _ _ _
      rw [he_eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hna_pos).le] at hlo hhi
      exact ⟨by rw [mul_comm]; exact (le_inv_mul_iff₀ hna_pos).mp hlo,
        by rw [mul_comm]; exact (inv_mul_le_iff₀ hna_pos).mp hhi⟩

/-- Equivalent strict-plegma `\ell_p` criterion for normalized block sequences. -/
theorem admitsUniformlyUniqueJointSpreadingModelLp_iff_normalizedBlockSeqs
    (b : SchauderBasis ℝ X) {p : ℝ} (hp : 1 ≤ p) :
    AdmitsUniformlyUniqueJointSpreadingModelLp X (normalizedBlockSeqs b) p ↔
      ∃ c > 0, ∃ C > 0, ∀ (l n : ℕ) (x : Fin l → ℕ → X), (∀ i, x i ∈ normalizedBlockSeqs b) →
        ∃ M : Set ℕ, M.Infinite ∧ ∀ s : Fin l → Fin n → ℕ, Finset.IsStrictPlegmaOn M s →
          ∀ a : Fin l → Fin n → ℝ,
            c * lpFinProdNorm p a ≤ ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ ∧
              ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ ≤ C * lpFinProdNorm p a :=
  admitsUniformlyUniqueJointSpreadingModelLp_iff
    (fun _ hx _ hσ ↦ normalizedBlockSeqs_comp_strictMono hx hσ)
    (fun _ hx ↦ Metric.isBounded_iff_subset_closedBall 0 |>.mpr
      ⟨1, by rintro _ ⟨n, rfl⟩; simp [hx.2 n]⟩) hp

/-- Equivalent strict-plegma `\ell_p` criterion for normalized weakly null sequences. -/
theorem admitsUniformlyUniqueJointSpreadingModelLp_iff_normalizedWeaklyNullSeqs
    {p : ℝ} (hp : 1 ≤ p) :
    AdmitsUniformlyUniqueJointSpreadingModelLp X (normalizedWeaklyNullSeqs X) p ↔
      ∃ c > 0, ∃ C > 0, ∀ (l n : ℕ) (x : Fin l → ℕ → X), (∀ i, x i ∈ normalizedWeaklyNullSeqs X) →
        ∃ M : Set ℕ, M.Infinite ∧ ∀ s : Fin l → Fin n → ℕ, Finset.IsStrictPlegmaOn M s →
          ∀ a : Fin l → Fin n → ℝ,
            c * lpFinProdNorm p a ≤ ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ ∧
              ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ ≤ C * lpFinProdNorm p a :=
  admitsUniformlyUniqueJointSpreadingModelLp_iff
    (fun _ hx _ hσ ↦ normalizedWeaklyNullSeqs_comp_strictMono hx hσ)
    (fun _ hx ↦ Metric.isBounded_iff_subset_closedBall 0 |>.mpr
      ⟨1, by rintro _ ⟨n, rfl⟩; simp [hx.1 n]⟩) hp

/-- Uniform strict-plegma `\ell_p` bounds yield uniform `\ell_p` asymptotic models. -/
theorem admitsAsymptoticModelEquivLp_of_forall_plegma_lp_bounds {F : Set (ℕ → X)} {p : ℝ}
    (hp : 1 ≤ p) (hM : ∃ c > 0, ∃ C > 0, ∀ (l n : ℕ) (x : Fin l → ℕ → X), (∀ i, x i ∈ F) →
      ∃ M : Set ℕ, M.Infinite ∧ ∀ s : Fin l → Fin n → ℕ, Finset.IsStrictPlegmaOn M s →
        ∀ a : Fin l → Fin n → ℝ,
          c * lpFinProdNorm p a ≤ ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ ∧
            ‖∑ i : Fin l, ∑ j : Fin n, a i j • x i (s i j)‖ ≤ C * lpFinProdNorm p a) :
    AdmitsAsymptoticModelEquivLp X F p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨c, hc, C, hC, hbound⟩ := hM
  refine ⟨hp, c, hc, C, hC, fun x hx E _ _ e he a ↦ ?_⟩
  let n : ℕ := a.support.sup (· + 1)
  have hn (i : ℕ) (hi : i ∈ a.support) : i < n := by
    have := Finset.le_sup (f := (· + 1)) hi; omega
  have ha_eq : lpFinsuppNorm p a = lpFinNorm p (fun i : Fin n ↦ a i.1) :=
    lpFinsuppNorm_eq_lpFinNorm_of_lt p hn
  have hsum_e : ∑ i ∈ a.support, a i • e i = ∑ i : Fin n, a i.1 • e i.1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ a i • e i) n]
    exact Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (hn i hi)) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  rw [ha_eq, hsum_e]
  let a' : Fin n → ℝ := fun i ↦ a i.1
  rcases eq_or_ne (lpFinNorm p a') 0 with hna0 | hna_ne
  · have ha'0 : a' = 0 := (lpFinNorm_eq_zero_iff hp0 a').mp hna0
    have ha_zero (i : Fin n) : a i.1 = 0 := congrFun ha'0 i
    have h0 : (fun i : Fin n ↦ a i.1) = 0 := funext ha_zero
    rw [h0, lpFinNorm_zero]; simp [ha_zero]
  · have hna_pos : 0 < lpFinNorm p a' := lt_of_le_of_ne (lpFinNorm_nonneg p a') (Ne.symm hna_ne)
    let N := lpFinNorm p a'; let b : Fin n → ℝ := fun i ↦ N⁻¹ * a' i
    have hb_norm : lpFinNorm p b = 1 := by
      rw [lpFinNorm_smul, abs_of_pos (inv_pos.mpr hna_pos), inv_mul_cancel₀ hna_pos.ne']
    obtain ⟨M, hMinf, hM_s⟩ := hbound n 1 (fun i ↦ x i.1) (fun i ↦ hx i.1)
    have hclose (ε : ℝ) (hε : 0 < ε) :
        c - ε ≤ ‖∑ i : Fin n, b i • e i.1‖ ∧ ‖∑ i : Fin n, b i • e i.1‖ ≤ C + ε := by
      obtain ⟨k₀, hk₀⟩ := he ε hε n
      obtain ⟨s, hs, hs0⟩ := Finset.exists_strictPlegmaOn_of_infinite hMinf n 1 k₀
      have hk_approx := hk₀ (fun i ↦ s i 0) (Finset.isStrictPlegma_finOne_iff.mp hs.1)
        (fun i ↦ hs0 i 0) b fun i ↦ (abs_apply_le_lpFinNorm hp0 b i).trans_eq hb_norm
      have hMb := hM_s s hs (fun i _ ↦ b i)
      have hlp_b : lpFinProdNorm p (fun i (_ : Fin 1) ↦ b i) = 1 := by
        rw [lpFinProdNorm_of_pos hp0]; simpa [lpFinNorm_of_pos hp0] using hb_norm
      rw [hlp_b, mul_one, mul_one] at hMb
      simp only [Fin.sum_univ_one] at hMb
      exact ⟨by linarith [(abs_lt.mp hk_approx).2], by linarith [(abs_lt.mp hk_approx).1]⟩
    have hlo : c ≤ ‖∑ i : Fin n, b i • e i.1‖ := by
      by_contra! hlt
      obtain ⟨h1, _⟩ := hclose ((c - ‖∑ i : Fin n, b i • e i.1‖) / 2) (by linarith)
      linarith
    have hhi : ‖∑ i : Fin n, b i • e i.1‖ ≤ C := by
      by_contra! hlt
      obtain ⟨_, h2⟩ := hclose ((‖∑ i : Fin n, b i • e i.1‖ - C) / 2) (by linarith)
      linarith
    have he_eq : ∑ i : Fin n, b i • e i.1 = N⁻¹ • ∑ i : Fin n, a i.1 • e i.1 := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [b, a', mul_smul]
    rw [he_eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hna_pos).le] at hlo hhi
    exact ⟨by rw [mul_comm]; exact (le_inv_mul_iff₀ hna_pos).mp hlo,
      by rw [mul_comm]; exact (inv_mul_le_iff₀ hna_pos).mp hhi⟩

/-- Uniform `\ell_p` joint spreading models yield uniform `\ell_p` asymptotic models. -/
theorem AdmitsUniformlyUniqueJointSpreadingModelLp.admitsAsymptoticModelEquivLp
    {F : Set (ℕ → X)} (hF_sub : ∀ x ∈ F, ∀ σ : ℕ → ℕ, StrictMono σ → (x ∘ σ) ∈ F)
    (hF_bdd : ∀ x ∈ F, Bornology.IsBounded (Set.range x)) {p : ℝ} (hp : 1 ≤ p)
    (hX : AdmitsUniformlyUniqueJointSpreadingModelLp X F p) :
    AdmitsAsymptoticModelEquivLp X F p :=
  admitsAsymptoticModelEquivLp_of_forall_plegma_lp_bounds hp
    ((admitsUniformlyUniqueJointSpreadingModelLp_iff hF_sub hF_bdd hp).mp hX)

/-- Uniform `\ell_p` joint spreading models imply a unique asymptotic model. -/
theorem AdmitsUniformlyUniqueJointSpreadingModelLp.admitsUniqueAsymptoticModel
    {F : Set (ℕ → X)} (hF_sub : ∀ x ∈ F, ∀ σ : ℕ → ℕ, StrictMono σ → (x ∘ σ) ∈ F)
    (hF_bdd : ∀ x ∈ F, Bornology.IsBounded (Set.range x)) {p : ℝ} (hp : 1 ≤ p)
    (hX : AdmitsUniformlyUniqueJointSpreadingModelLp X F p) :
    AdmitsUniqueAsymptoticModel X F :=
  (hX.admitsAsymptoticModelEquivLp hF_sub hF_bdd hp).admitsUniqueAsymptoticModel

end JointSpreadingModels

end NormedSpace

end PaperLib
