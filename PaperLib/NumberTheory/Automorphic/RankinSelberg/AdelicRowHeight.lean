/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.LocalIwasawa
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ParabolicTelescoping

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Instances.Matrix
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Adelic Row Heights, Mahler Quotient Heights, and Projective Finiteness
-/

public noncomputable section

open Filter Function IsDedekindDomain Matrix NumberField Set Topology ValuativeRel
open NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal
open scoped NumberField NumberField.AdeleRing Pointwise RestrictedProduct WithZero nonZeroDivisors

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

attribute [local instance] Classical.propDecidable

/-! ### 1. Adelic Row Height, Mahler Quotient Height, and Balanced Archimedean Torus -/

section Definitions

private def archRowNormSq {F : Type*} [Field F] (w : InfinitePlace F) {n : ℕ}
    (y : Fin n → w.Completion) : ℝ :=
  ∑ j : Fin n, ‖y j‖ ^ 2

private def archRowFactor {F : Type*} [Field F] (w : InfinitePlace F) {n : ℕ}
    (y : Fin n → w.Completion) : ℝ :=
  (Real.sqrt (archRowNormSq w y)) ^ w.mult

private def finRowFactor {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {n : ℕ} (y : Fin n → v.adicCompletion F) : ℝ :=
  ((((Finset.univ : Finset (Fin n)).sup fun j ↦ (‖y j‖₊ : ℝ≥0)) : ℝ≥0) : ℝ)

private def archCoordMat {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) : Matrix (Fin n) (Fin n) w.Completion :=
  Matrix.of fun i j ↦ (M i j).1 w

private def finCoordMat {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {n : ℕ} (M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    Matrix (Fin n) (Fin n) (v.adicCompletion F) :=
  Matrix.of fun i j ↦ (M i j).2 v

/-- Global adelic row height $H_g(\xi)$ of a row vector $\xi \in F^n$ twisted by
$g \in \mathrm{GL}_n(\mathbb{A}_F)$, equal to $0$ at $\xi = 0$ and
$(\prod_{w \mid \infty} \|\xi g_w\|_{2, w}^{d_w}) (\prod'_{v < \infty} \max_j \|(\xi g_v)_j\|_v)$
for $\xi \ne 0$. -/
def adelicRowHeight {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (ξ : Fin n → F) : ℝ :=
  if ξ = 0 then 0
  else
    (∏ w : InfinitePlace F,
      archRowFactor w ((fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ* archCoordMat w g.val)) *
    (∏ᶠ v : HeightOneSpectrum (𝓞 F),
      finRowFactor v ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v g.val))

@[simp, grind =]
theorem adelicRowHeight_zero {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicRowHeight g 0 = 0 := by simp [adelicRowHeight]

theorem adelicRowHeight_eq_of_ne_zero {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {ξ : Fin n → F} (hξ : ξ ≠ 0) :
    adelicRowHeight g ξ =
      (∏ w : InfinitePlace F,
        (Real.sqrt (∑ j : Fin n,
          ‖∑ i : Fin n, algebraMap F w.Completion (ξ i) * (g.val i j).1 w‖ ^ 2)) ^ w.mult) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        ((((Finset.univ : Finset (Fin n)).sup fun j ↦
          (‖∑ i : Fin n,
            algebraMap F (v.adicCompletion F) (ξ i) * (g.val i j).2 v‖₊ : ℝ≥0)) : ℝ≥0) : ℝ)) := by
  simp only [adelicRowHeight, hξ, ↓reduceIte]
  rfl

/-- Global Mahler quotient height
$\mathcal{M}_n(g) := \|\det g\|_{\mathbb{A}_F}^{1 / n} / \inf_{0 \ne \xi \in F^n} H_g(\xi)$
(normalized to $1$ when $n = 0$). -/
def mahlerHeight {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) : ℝ :=
  if n = 0 then 1
  else
    (((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹)) /
      sInf {r : ℝ | ∃ ξ : Fin n → F, ξ ≠ 0 ∧ r = adelicRowHeight g ξ}

@[simp, grind =]
theorem mahlerHeight_zero_rank {F : Type*} [Field F] [NumberField F]
    (g : GL (Fin 0) (AdeleRing (𝓞 F) F)) :
    mahlerHeight g = 1 := by simp [mahlerHeight]

theorem mahlerHeight_of_ne_zero {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : n ≠ 0)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    mahlerHeight g =
      (((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹)) /
        sInf {r : ℝ | ∃ ξ : Fin n → F, ξ ≠ 0 ∧ r = adelicRowHeight g ξ} := by
  simp only [mahlerHeight, hn, ↓reduceIte]

/-- Balanced archimedean real torus matrix $a_F(t) \in \mathrm{GL}_n(\mathbb{A}_F)$ for
$t : \mathrm{Fin}\,n \to \mathbb{R}_{>0}^\times$, with trivial finite part and $i$-th diagonal
idele `radialIdele F (t i)` of idele norm $t_i$. -/
def realArchDiagGL {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (t : Fin n → ℝ≥0ˣ) : GL (Fin n) (AdeleRing (𝓞 F) F) :=
  diagonalGL (fun i ↦ radialIdele F (t i))

@[simp, grind =]
theorem coe_realArchDiagGL {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (t : Fin n → ℝ≥0ˣ) :
    (realArchDiagGL (F := F) t : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) =
      Matrix.diagonal (fun i ↦ (radialIdele F (t i) : AdeleRing (𝓞 F) F)) := by
  unfold realArchDiagGL
  exact coe_diagonalGL _

@[simp, grind =]
theorem realArchDiagGL_one {F : Type*} [Field F] [NumberField F] {n : ℕ} :
    realArchDiagGL (1 : Fin n → ℝ≥0ˣ) = (1 : GL (Fin n) (AdeleRing (𝓞 F) F)) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [realArchDiagGL]
  rw [coe_diagonalGL]
  by_cases hij : i = j
  · subst hij
    simp [map_one]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

theorem realArchDiagGL_mul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (t s : Fin n → ℝ≥0ˣ) :
    realArchDiagGL (F := F) (t * s) = realArchDiagGL t * realArchDiagGL s := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [realArchDiagGL]
  rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, coe_diagonalGL,
    Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp [Pi.mul_apply, map_mul]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The finite-adele projection of `realArchDiagGL t` is `1`. -/
theorem glFinProj_realArchDiagGL {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (t : Fin n → ℝ≥0ˣ) :
    glFinProj F n (realArchDiagGL t) = 1 := by
  rw [glFinProj_def]
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  change ((realArchDiagGL (F := F) t).val i j).2 =
    (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) i j
  dsimp only [realArchDiagGL]
  rw [coe_diagonalGL]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have hfin := congrArg Units.val (toFiniteIdele_radialIdele F (t i))
    rwa [IdeleGroup.coe_toFiniteIdele, Units.val_one] at hfin
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rfl

end Definitions

/-! ### 2. Local Row Norm Properties and Projective Northcott Finiteness -/

section HeightAndFiniteness

private lemma continuous_sum_finset {X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {ι : Type*} (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_sum_le_card_mul_sum_sq_fin {n : ℕ} (a : Fin n → ℝ) :
    (∑ i : Fin n, a i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, a i ^ 2 := by
  have hdiff_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : (∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2) =
      2 * ((n : ℝ) * ∑ i : Fin n, a i ^ 2 - (∑ i : Fin n, a i) ^ 2) := by
    have hterm : ∀ i j : Fin n, (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * (a i * a j) :=
      fun _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma archCoordMat_mul {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    archCoordMat w (A * B) = archCoordMat w A * archCoordMat w B := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [archCoordMat]
  let ev : AdeleRing (𝓞 F) F →+* w.Completion :=
    (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
  change ev ((A * B) i j) = ∑ l : Fin n, ev (A i l) * ev (B l j)
  rw [Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ map_mul ev _ _

private lemma archCoordMat_one {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F)
    (n : ℕ) : archCoordMat w (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [archCoordMat]
  let ev : AdeleRing (𝓞 F) F →+* w.Completion :=
    (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
  change ev ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j) =
    (1 : Matrix (Fin n) (Fin n) w.Completion) i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]

private lemma finCoordMat_mul {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    finCoordMat v (A * B) = finCoordMat v A * finCoordMat v B := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [finCoordMat]
  let ev : AdeleRing (𝓞 F) F →+* v.adicCompletion F :=
    (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
  change ev ((A * B) i j) = ∑ l : Fin n, ev (A i l) * ev (B l j)
  rw [Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ map_mul ev _ _

private lemma finCoordMat_one {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ) : finCoordMat v (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [finCoordMat]
  let ev : AdeleRing (𝓞 F) F →+* v.adicCompletion F :=
    (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
  change ev ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j) =
    (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]

private lemma finCoordMat_eq_adicComponentGL {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    finCoordMat v g.val = (adicComponentGL n v g).val := by
  rfl

private lemma archRowFactor_pos {F : Type*} [Field F] (w : InfinitePlace F)
    {n : ℕ} {y : Fin n → w.Completion} (hy : y ≠ 0) :
    0 < archRowFactor w y := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, y j ≠ 0 := Function.ne_iff.mp hy
  have hpos_sq : 0 < archRowNormSq w y :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj₀))
      (Finset.single_le_sum (f := fun j ↦ ‖y j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j₀))
  exact pow_pos (Real.sqrt_pos.mpr hpos_sq) _

private lemma archRowFactor_smul {F : Type*} [Field F] (w : InfinitePlace F)
    {n : ℕ} (z : w.Completion) (y : Fin n → w.Completion) :
    archRowFactor w (fun j ↦ z * y j) = completionNormalizedAbsValue w z * archRowFactor w y := by
  dsimp only [archRowFactor, archRowNormSq]
  have hsum : (∑ j : Fin n, ‖z * y j‖ ^ 2) = ‖z‖ ^ 2 * ∑ j : Fin n, ‖y j‖ ^ 2 := by
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg ‖z‖), Real.sqrt_sq (norm_nonneg z), mul_pow,
    completionNormalizedAbsValue_apply]

private lemma archRowFactor_single {F : Type*} [Field F] (w : InfinitePlace F)
    {n : ℕ} (i₀ : Fin n) (z : w.Completion) :
    archRowFactor w (Pi.single i₀ z) = completionNormalizedAbsValue w z := by
  dsimp only [archRowFactor, archRowNormSq]
  rw [Finset.sum_eq_single i₀
    (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  rw [Pi.single_eq_same, Real.sqrt_sq (norm_nonneg z), completionNormalizedAbsValue_apply]

private lemma finRowFactor_pos {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {n : ℕ} {y : Fin n → v.adicCompletion F} (hy : y ≠ 0) :
    0 < finRowFactor v y := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, y j ≠ 0 := Function.ne_iff.mp hy
  dsimp only [finRowFactor]
  exact_mod_cast lt_of_lt_of_le (nnNorm_pos.mpr hj₀)
    (Finset.le_sup (f := fun j : Fin n ↦ (‖y j‖₊ : ℝ≥0)) (Finset.mem_univ j₀))

private lemma finRowFactor_smul {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {n : ℕ} (z : v.adicCompletion F) (y : Fin n → v.adicCompletion F) :
    finRowFactor v (fun j ↦ z * y j) = ‖z‖ * finRowFactor v y := by
  dsimp only [finRowFactor]
  rw [← coe_nnNorm, ← NNReal.coe_mul]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j hj ↦ ?_
    rw [nnNorm_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup (f := fun i : Fin n ↦ (‖y i‖₊ : ℝ≥0)) hj) zero_le
  · by_cases hz : ‖z‖₊ = 0
    · simp [hz]
    · refine (le_div_iff₀' (pos_iff_ne_zero.mpr hz)).mp ?_
      refine Finset.sup_le fun j hj ↦ ?_
      rw [le_div_iff₀' (pos_iff_ne_zero.mpr hz), ← nnNorm_mul]
      exact Finset.le_sup (f := fun i : Fin n ↦ (‖z * y i‖₊ : ℝ≥0)) hj

private lemma finRowFactor_single {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (i₀ : Fin n) (z : v.adicCompletion F) :
    finRowFactor v (Pi.single i₀ z) = ‖z‖ := by
  dsimp only [finRowFactor]
  rw [← coe_nnNorm]
  congr 1
  refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
  · by_cases hij : j = i₀
    · subst hij
      simp
    · simp [Pi.single_eq_of_ne hij]
  · simpa only [Pi.single_eq_same] using
      Finset.le_sup
        (f := fun j : Fin n ↦ (‖Pi.single (M := fun _ ↦ v.adicCompletion F) i₀ z j‖₊ : ℝ≥0))
        (Finset.mem_univ i₀)

private lemma norm_adicCompletion_le_one_iff {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hx]
    have hgt : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    rw [zpow_le_one_iff_right₀ hgt, ← WithZero.exp_le_exp, WithZero.exp_log
      ((Valuation.ne_zero_iff _).mpr hx), WithZero.exp_zero]

private lemma norm_add_le_max_adicCompletion {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x y : v.adicCompletion F) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have _ : IsUltrametricDist (v.adicCompletion F) := inferInstance
  simpa only [dist_eq_norm, sub_neg_eq_add, sub_zero, zero_add, zero_sub, norm_neg] using
    dist_triangle_max x 0 (-y)

private lemma nnNorm_sum_le_sup_adicCompletion {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {ι : Type*} (s : Finset ι) (f : ι → v.adicCompletion F) :
    (‖∑ i ∈ s, f i‖₊ : ℝ≥0) ≤ s.sup fun i ↦ (‖f i‖₊ : ℝ≥0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    have htri : (‖f a + ∑ i ∈ t, f i‖₊ : ℝ) ≤ max (‖f a‖₊ : ℝ) (‖∑ i ∈ t, f i‖₊ : ℝ) :=
      norm_add_le_max_adicCompletion v _ _
    have htri' : ‖f a + ∑ i ∈ t, f i‖₊ ≤ max ‖f a‖₊ ‖∑ i ∈ t, f i‖₊ := by exact_mod_cast htri
    exact htri'.trans (sup_le le_sup_left (ih.trans le_sup_right))

private lemma finRowFactor_vecMul_le {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (y : Fin n → v.adicCompletion F)
    (M : Matrix (Fin n) (Fin n) (v.adicCompletion F)) (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ i j : Fin n, ‖M i j‖ ≤ C) :
    finRowFactor v (y ᵥ* M) ≤ C * finRowFactor v y := by
  dsimp only [finRowFactor]
  let C_nn : ℝ≥0 := ⟨C, hC⟩
  have hle_nn : ((Finset.univ : Finset (Fin n)).sup fun j ↦ (‖(y ᵥ* M) j‖₊ : ℝ≥0)) ≤
      C_nn * ((Finset.univ : Finset (Fin n)).sup fun i ↦ (‖y i‖₊ : ℝ≥0)) := by
    refine Finset.sup_le fun j _ ↦ ?_
    calc (‖(y ᵥ* M) j‖₊ : ℝ≥0)
        = ‖∑ i : Fin n, y i * M i j‖₊ := rfl
      _ ≤ (Finset.univ : Finset (Fin n)).sup fun i ↦ (‖y i * M i j‖₊ : ℝ≥0) :=
          nnNorm_sum_le_sup_adicCompletion v _ _
      _ ≤ C_nn * ((Finset.univ : Finset (Fin n)).sup fun i ↦ (‖y i‖₊ : ℝ≥0)) := by
          refine Finset.sup_le fun i hi ↦ ?_
          rw [nnNorm_mul, mul_comm]
          have hM_nn : ‖M i j‖₊ ≤ C_nn := by exact_mod_cast hM i j
          exact mul_le_mul' hM_nn (Finset.le_sup (f := fun l : Fin n ↦ (‖y l‖₊ : ℝ≥0)) hi)
  exact_mod_cast hle_nn

private lemma finRowFactor_vecMul_hyperspecial {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (y : Fin n → v.adicCompletion F)
    {k : GL (Fin n) (v.adicCompletion F)} (hk : k ∈ localHyperspecialSubgroup F n v) :
    finRowFactor v (y ᵥ* k.val) = finRowFactor v y := by
  have hk_inv : k⁻¹ ∈ localHyperspecialSubgroup F n v := Subgroup.inv_mem _ hk
  have hent_k : ∀ i j : Fin n, ‖k.val i j‖ ≤ 1 := fun i j ↦
    (norm_adicCompletion_le_one_iff v _).mpr
      (((mem_localHyperspecialSubgroup_iff k).mp hk).1 i j)
  have hent_ki : ∀ i j : Fin n, ‖(k⁻¹).val i j‖ ≤ 1 := fun i j ↦
    (norm_adicCompletion_le_one_iff v _).mpr
      (((mem_localHyperspecialSubgroup_iff k⁻¹).mp hk_inv).1 i j)
  refine le_antisymm ?_ ?_
  · simpa only [one_mul] using finRowFactor_vecMul_le v y k.val 1 zero_le_one hent_k
  · have hy_eq : y = (y ᵥ* k.val) ᵥ* (k⁻¹).val := by
      rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
    conv_lhs => rw [hy_eq]
    simpa only [one_mul] using
      finRowFactor_vecMul_le v (y ᵥ* k.val) (k⁻¹).val 1 zero_le_one hent_ki

private lemma hasFiniteMulSupport_finRowFactor {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {ξ : Fin n → F} (hξ : ξ ≠ 0) :
    HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
      finRowFactor v
        ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v g.val) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, ξ i ≠ 0 := Function.ne_iff.mp hξ
  have hg_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ i j : Fin n, ‖(finCoordMat v g.val) i j‖ ≤ 1 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    filter_upwards [((g.val i j).2).2] with v hv
    exact (norm_adicCompletion_le_one_iff v _).mpr
      ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp hv)
  have hgi_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ i j : Fin n, ‖(finCoordMat v (g⁻¹).val) i j‖ ≤ 1 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    filter_upwards [(((g⁻¹).val i j).2).2] with v hv
    exact (norm_adicCompletion_le_one_iff v _).mpr
      ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp hv)
  have hξ_le : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ i : Fin n, ‖algebraMap F (v.adicCompletion F) (ξ i)‖ ≤ 1 := by
    rw [Filter.eventually_all]
    intro i
    by_cases h0 : ξ i = 0
    · simp [h0]
    · filter_upwards [Filter.eventually_cofinite.mpr (hasFiniteMulSupport_adicAbv h0)] with v hv
      have h1 : normalizedAbsValue (Sum.inl v) (ξ i) = 1 := by
        simpa only [normalizedAbsValue_inl] using hv
      rw [normalizedAbsValue_inl_eq_norm_coe] at h1
      exact le_of_eq h1
  have hξ_i₀ : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ‖algebraMap F (v.adicCompletion F) (ξ i₀)‖ = 1 := by
    filter_upwards [Filter.eventually_cofinite.mpr (hasFiniteMulSupport_adicAbv hi₀)] with v hv
    have h1 : normalizedAbsValue (Sum.inl v) (ξ i₀) = 1 := by
      simpa only [normalizedAbsValue_inl] using hv
    rwa [normalizedAbsValue_inl_eq_norm_coe] at h1
  refine Filter.eventually_cofinite.mp ?_
  filter_upwards [hg_ev, hgi_ev, hξ_le, hξ_i₀] with v hgv hgiv hξv hξ0
  let x_v : Fin n → v.adicCompletion F := fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)
  have hfx_eq : finRowFactor v x_v = 1 := by
    dsimp only [finRowFactor]
    have hsup1 : ((Finset.univ : Finset (Fin n)).sup fun i ↦ (‖x_v i‖₊ : ℝ≥0)) = 1 := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
      · exact_mod_cast hξv i
      · have hi₀_eq : (‖x_v i₀‖₊ : ℝ≥0) = 1 := NNReal.eq hξ0
        rw [← hi₀_eq]
        exact Finset.le_sup (f := fun i : Fin n ↦ (‖x_v i‖₊ : ℝ≥0)) (Finset.mem_univ i₀)
    exact_mod_cast hsup1
  refine le_antisymm ?_ ?_
  · calc finRowFactor v (x_v ᵥ* finCoordMat v g.val)
        ≤ 1 * finRowFactor v x_v := finRowFactor_vecMul_le v x_v _ 1 zero_le_one hgv
      _ = 1 := by rw [one_mul, hfx_eq]
  · have hx_inv : x_v = (x_v ᵥ* finCoordMat v g.val) ᵥ* finCoordMat v (g⁻¹).val := by
      rw [Matrix.vecMul_vecMul, ← finCoordMat_mul, Units.mul_inv, finCoordMat_one,
        Matrix.vecMul_one]
    calc (1 : ℝ) = finRowFactor v x_v := hfx_eq.symm
      _ = finRowFactor v ((x_v ᵥ* finCoordMat v g.val) ᵥ* finCoordMat v (g⁻¹).val) := by
          rw [← hx_inv]
      _ ≤ 1 * finRowFactor v (x_v ᵥ* finCoordMat v g.val) :=
          finRowFactor_vecMul_le v _ _ 1 zero_le_one hgiv
      _ = finRowFactor v (x_v ᵥ* finCoordMat v g.val) := one_mul _

/-- Every nonzero row vector $\xi \in F^n \setminus \{0\}$ has strictly positive adelic row height
$H_g(\xi) > 0$. -/
theorem adelicRowHeight_pos {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {ξ : Fin n → F} (hξ : ξ ≠ 0) :
    0 < adelicRowHeight g ξ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, ξ i ≠ 0 := Function.ne_iff.mp hξ
  simp only [adelicRowHeight, hξ, ↓reduceIte]
  refine mul_pos (Finset.prod_pos fun w _ ↦ archRowFactor_pos w ?_) ?_
  · intro hzero
    have hrec : (fun i ↦ algebraMap F w.Completion (ξ i)) =
        ((fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ* archCoordMat w g.val) ᵥ*
          archCoordMat w (g⁻¹).val := by
      rw [Matrix.vecMul_vecMul, ← archCoordMat_mul, Units.mul_inv, archCoordMat_one,
        Matrix.vecMul_one]
    rw [hzero, Matrix.zero_vecMul] at hrec
    have hi₀_0 : algebraMap F w.Completion (ξ i₀) = algebraMap F w.Completion 0 :=
      (congrFun hrec i₀).trans (map_zero _).symm
    exact hi₀ ((RingHom.injective (algebraMap F w.Completion)) hi₀_0)
  · rw [finprod_eq_prod _ (hasFiniteMulSupport_finRowFactor g hξ)]
    refine Finset.prod_pos fun v _ ↦ finRowFactor_pos v ?_
    intro hzero
    have hrec : (fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) =
        ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v g.val) ᵥ*
          finCoordMat v (g⁻¹).val := by
      rw [Matrix.vecMul_vecMul, ← finCoordMat_mul, Units.mul_inv, finCoordMat_one,
        Matrix.vecMul_one]
    rw [hzero, Matrix.zero_vecMul] at hrec
    have hi₀_0 : algebraMap F (v.adicCompletion F) (ξ i₀) = algebraMap F (v.adicCompletion F) 0 :=
      (congrFun hrec i₀).trans (map_zero _).symm
    exact hi₀ ((RingHom.injective (algebraMap F (v.adicCompletion F))) hi₀_0)

/-- Scaling $\xi$ by a nonzero field scalar $c \in F^\times$ leaves $H_g(\xi)$ invariant. -/
theorem adelicRowHeight_smul_unit {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (c : Fˣ) (ξ : Fin n → F) :
    adelicRowHeight g ((c : F) • ξ) = adelicRowHeight g ξ := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · have hcξ : (c : F) • ξ ≠ 0 := smul_ne_zero c.ne_zero hξ
    simp only [adelicRowHeight, hcξ, hξ, ↓reduceIte]
    let u_c : IdeleGroup (𝓞 F) F := IdeleGroup.unitEmbedding (𝓞 F) F c
    have harch : ∀ w : InfinitePlace F,
        archRowFactor w
          ((fun i ↦ algebraMap F w.Completion (((c : F) • ξ) i)) ᵥ* archCoordMat w g.val) =
          completionNormalizedAbsValue w (w.ideleInfiniteCoord u_c) *
          archRowFactor w ((fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ* archCoordMat w g.val) := by
      intro w
      have hvec : (fun i ↦ algebraMap F w.Completion (((c : F) • ξ) i)) ᵥ* archCoordMat w g.val =
          fun j ↦ algebraMap F w.Completion (c : F) *
            (((fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ* archCoordMat w g.val) j) := by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Matrix.vecMul, dotProduct,
          mul_assoc, Finset.mul_sum]
      have hcoord : ((w.ideleInfiniteCoord u_c : w.Completionˣ) : w.Completion) =
          algebraMap F w.Completion (c : F) := by
        rw [InfinitePlace.coe_ideleInfiniteCoord]
        rfl
      rw [hvec, archRowFactor_smul, hcoord]
    have hfin : ∀ v : HeightOneSpectrum (𝓞 F),
        finRowFactor v
          ((fun i ↦ algebraMap F (v.adicCompletion F) (((c : F) • ξ) i)) ᵥ* finCoordMat v g.val) =
          ‖(v.ideleFiniteCoord u_c : v.adicCompletion F)‖ *
          finRowFactor v
            ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v g.val) := by
      intro v
      have hvec : (fun i ↦ algebraMap F (v.adicCompletion F) (((c : F) • ξ) i)) ᵥ*
            finCoordMat v g.val =
          fun j ↦ algebraMap F (v.adicCompletion F) (c : F) *
            (((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v g.val) j) := by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Matrix.vecMul, dotProduct,
          mul_assoc, Finset.mul_sum]
      have hcoord : (v.ideleFiniteCoord u_c : v.adicCompletion F) =
          algebraMap F (v.adicCompletion F) (c : F) := by
        rw [HeightOneSpectrum.coe_ideleFiniteCoord]
        rfl
      rw [hvec, finRowFactor_smul, hcoord]
    simp_rw [harch, hfin]
    rw [Finset.prod_mul_distrib,
      finprod_mul_distrib (hasFiniteMulSupport_norm_ideleFiniteCoord u_c)
        (hasFiniteMulSupport_finRowFactor g hξ)]
    set P₁ : ℝ := ∏ w : InfinitePlace F,
      completionNormalizedAbsValue w (w.ideleInfiniteCoord u_c)
    set P₂ : ℝ := ∏ w : InfinitePlace F,
      archRowFactor w ((fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ* archCoordMat w g.val)
    set Q₁ : ℝ := ∏ᶠ v : HeightOneSpectrum (𝓞 F),
      ‖(v.ideleFiniteCoord u_c : v.adicCompletion F)‖
    set Q₂ : ℝ := ∏ᶠ v : HeightOneSpectrum (𝓞 F),
      finRowFactor v ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v g.val)
    have hprod_one : P₁ * Q₁ = 1 := by
      dsimp only [P₁, Q₁, u_c]
      rw [← coe_ideleNorm, ideleNorm_unitEmbedding, Units.val_one, NNReal.coe_one]
    calc (P₁ * P₂) * (Q₁ * Q₂)
        = (P₁ * Q₁) * (P₂ * Q₂) := by ring
      _ = 1 * (P₂ * Q₂) := by rw [hprod_one]
      _ = P₂ * Q₂ := one_mul _

/-- Left multiplication by $\gamma \in \mathrm{GL}_n(F)$ shifts the row vector argument by
$\xi \mapsto \xi \gamma$. -/
theorem adelicRowHeight_rationalGL_mul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (ξ : Fin n → F) :
    adelicRowHeight (rationalGLHom (𝓞 F) F n γ * g) ξ =
      adelicRowHeight g (ξ ᵥ* γ.val) := by
  have hzero_iff : ξ ᵥ* γ.val = 0 ↔ ξ = 0 := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
    calc ξ = (ξ ᵥ* γ.val) ᵥ* (γ⁻¹).val := by
          rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
      _ = 0 := by rw [h0, Matrix.zero_vecMul]
  by_cases hξ : ξ = 0
  · rw [hξ, Matrix.zero_vecMul, adelicRowHeight_zero, adelicRowHeight_zero]
  · have hξγ : ξ ᵥ* γ.val ≠ 0 := mt hzero_iff.mp hξ
    simp only [adelicRowHeight, hξ, hξγ, ↓reduceIte]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ congrArg (archRowFactor w) ?_
      rw [Units.val_mul, archCoordMat_mul, ← Matrix.vecMul_vecMul]
      congr 1
      funext j
      change _ = algebraMap F w.Completion ((ξ ᵥ* γ.val) j)
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
      exact Finset.sum_congr rfl fun i _ ↦ rfl
    · refine finprod_congr fun v ↦ congrArg (finRowFactor v) ?_
      rw [Units.val_mul, finCoordMat_mul, ← Matrix.vecMul_vecMul]
      congr 1
      funext j
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
      exact Finset.sum_congr rfl fun i _ ↦ rfl

/-- Left multiplication by a central scalar matrix $z I_n$ ($z \in \mathbb{A}_F^\times$) scales
$H_g(\xi)$ by $\|z\|_{\mathbb{A}_F}$. -/
theorem adelicRowHeight_scalar_mul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (ξ : Fin n → F) :
    adelicRowHeight (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) ξ =
      ((ideleNorm z : ℝ≥0) : ℝ) * adelicRowHeight g ξ := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · simp only [adelicRowHeight, hξ, ↓reduceIte]
    have harch : ∀ w : InfinitePlace F,
        archRowFactor w
          ((fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ*
            archCoordMat w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g).val) =
          completionNormalizedAbsValue w (w.ideleInfiniteCoord z) *
            archRowFactor w
              ((fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ* archCoordMat w g.val) := by
      intro w
      have hsc : archCoordMat w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g).val =
          ((w.ideleInfiniteCoord z : w.Completionˣ) : w.Completion) • archCoordMat w g.val := by
        refine Matrix.ext fun i j ↦ ?_
        rw [Units.val_mul, archCoordMat_mul, Matrix.mul_apply]
        change (∑ l, ((Matrix.diagonal fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) i l).1 w *
          (g.val l j).1 w) = _
        rw [Finset.sum_eq_single i
          (fun l _ hl ↦ by
            have h0 : ((Matrix.diagonal fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) i l).1 w = 0 := by
              rw [Matrix.diagonal_apply_ne _ hl.symm]
              rfl
            rw [h0, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
          InfinitePlace.coe_ideleInfiniteCoord]
        rfl
      have hsm : (fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ*
            (((w.ideleInfiniteCoord z : w.Completionˣ) : w.Completion) • archCoordMat w g.val) =
          fun j ↦ ((w.ideleInfiniteCoord z : w.Completionˣ) : w.Completion) *
            (((fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ* archCoordMat w g.val) j) := by
        funext j
        simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsc, hsm, archRowFactor_smul]
    have hfin : ∀ v : HeightOneSpectrum (𝓞 F),
        finRowFactor v
          ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ*
            finCoordMat v (Matrix.GeneralLinearGroup.scalar (Fin n) z * g).val) =
          ‖(v.ideleFiniteCoord z : v.adicCompletion F)‖ *
            finRowFactor v
              ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v g.val) := by
      intro v
      have hsc : finCoordMat v (Matrix.GeneralLinearGroup.scalar (Fin n) z * g).val =
          ((v.ideleFiniteCoord z : (v.adicCompletion F)ˣ) : v.adicCompletion F) •
            finCoordMat v g.val := by
        refine Matrix.ext fun i j ↦ ?_
        rw [Units.val_mul, finCoordMat_mul, Matrix.mul_apply]
        change (∑ l, ((Matrix.diagonal fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) i l).2 v *
          (g.val l j).2 v) = _
        rw [Finset.sum_eq_single i
          (fun l _ hl ↦ by
            have h0 : ((Matrix.diagonal fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) i l).2 v = 0 := by
              rw [Matrix.diagonal_apply_ne _ hl.symm]
              rfl
            rw [h0, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
          HeightOneSpectrum.coe_ideleFiniteCoord]
        rfl
      have hsm : (fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ*
            (((v.ideleFiniteCoord z : (v.adicCompletion F)ˣ) : v.adicCompletion F) •
              finCoordMat v g.val) =
          fun j ↦ ((v.ideleFiniteCoord z : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
            (((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v g.val) j) := by
        funext j
        simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsc, hsm, finRowFactor_smul]
    simp_rw [harch, hfin]
    rw [Finset.prod_mul_distrib,
      finprod_mul_distrib (hasFiniteMulSupport_norm_ideleFiniteCoord z)
        (hasFiniteMulSupport_finRowFactor g hξ),
      coe_ideleNorm]
    ring

/-- Uniform upper bound on $H_{g h}(\xi) \le C_\Omega H_g(\xi)$ as $h$ varies over any compact
subset $\Omega \subseteq \mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem exists_compact_rightMul_height_bound {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {Ω : Set (GL (Fin n) (AdeleRing (𝓞 F) F))} (hΩ : IsCompact Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ω, ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (ξ : Fin n → F),
      adelicRowHeight (g * h) ξ ≤ C * adelicRowHeight g ξ := by
  have hval_cont : Continuous (fun h : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
      (h.val : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))) := Units.continuous_val
  have hopen_S : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      IsOpen {h : GL (Fin n) (AdeleRing (𝓞 F) F) |
        ∀ v ∉ S, ∀ i j : Fin n, ‖(finCoordMat v h.val) i j‖ ≤ 1} := by
    intro S
    have hS_filt : (Filter.cofinite : Filter (HeightOneSpectrum (𝓞 F))) ≤ 𝓟 (S : Set _)ᶜ := by
      rw [Filter.le_principal_iff, Filter.mem_cofinite, compl_compl]
      exact S.finite_toSet
    let U_S : Set (FiniteAdeleRing (𝓞 F) F) :=
      Set.range (RestrictedProduct.inclusion
        (fun v ↦ v.adicCompletion F) (fun v ↦ (v.adicCompletionIntegers F : Set _)) hS_filt)
    have hUS_open : IsOpen U_S :=
      (RestrictedProduct.isOpenEmbedding_inclusion_principal
        (fun _ ↦ Valued.isOpen_valuationSubring _) hS_filt).isOpen_range
    have heq_set : {h : GL (Fin n) (AdeleRing (𝓞 F) F) |
          ∀ v ∉ S, ∀ i j : Fin n, ‖(finCoordMat v h.val) i j‖ ≤ 1} =
        ⋂ i : Fin n, ⋂ j : Fin n,
          {h : GL (Fin n) (AdeleRing (𝓞 F) F) | (h.val i j).2 ∈ U_S} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, U_S]
      constructor
      · intro hh i j
        refine ⟨⟨fun v ↦ (h.val i j).2 v, Filter.eventually_principal.mpr fun v hv ↦ ?_⟩, rfl⟩
        exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr
          ((norm_adicCompletion_le_one_iff v _).mp (hh v hv i j))
      · intro hh v hv i j
        obtain ⟨z, hz⟩ := hh i j
        have hm := Filter.eventually_principal.mp z.2 v hv
        have he := congrArg (fun a : FiniteAdeleRing (𝓞 F) F ↦ a v) hz
        dsimp only [finCoordMat]
        simp only [Matrix.of_apply]
        exact (norm_adicCompletion_le_one_iff v _).mpr
          ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (he ▸ hm))
    rw [heq_set]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    exact hUS_open.preimage
      (continuous_snd.comp ((continuous_apply j).comp ((continuous_apply i).comp hval_cont)))
  have hh_ev : ∀ h : GL (Fin n) (AdeleRing (𝓞 F) F),
      {v : HeightOneSpectrum (𝓞 F) | ¬ ∀ i j : Fin n, ‖(finCoordMat v h.val) i j‖ ≤ 1}.Finite := by
    intro h
    refine Filter.eventually_cofinite.mp ?_
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    filter_upwards [((h.val i j).2).2] with v hv
    exact (norm_adicCompletion_le_one_iff v _).mpr
      ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp hv)
  let S_of : GL (Fin n) (AdeleRing (𝓞 F) F) → Finset (HeightOneSpectrum (𝓞 F)) :=
    fun h ↦ (hh_ev h).toFinset
  have hcov : Ω ⊆ ⋃ h₀ ∈ Ω,
      {h : GL (Fin n) (AdeleRing (𝓞 F) F) |
        ∀ v ∉ S_of h₀, ∀ i j : Fin n, ‖(finCoordMat v h.val) i j‖ ≤ 1} := by
    intro h₀ hh₀
    refine Set.mem_biUnion hh₀ fun v hv ↦ ?_
    by_contra hnot
    exact hv ((Set.Finite.mem_toFinset _).mpr hnot)
  obtain ⟨t_Ω, _, ht_fin, ht_sub⟩ := hΩ.elim_finite_subcover_image
    (fun h₀ _ ↦ hopen_S (S_of h₀)) hcov
  let S_bad : Finset (HeightOneSpectrum (𝓞 F)) := ht_fin.toFinset.biUnion S_of
  have hS_out : ∀ h ∈ Ω, ∀ v ∉ S_bad, ∀ i j : Fin n, ‖(finCoordMat v h.val) i j‖ ≤ 1 := by
    intro h hh v hv
    obtain ⟨h₀, hh₀_t, hh_mem⟩ := Set.mem_iUnion₂.mp (ht_sub hh)
    have hv_not : v ∉ S_of h₀ := fun hm ↦
      hv (Finset.mem_biUnion.mpr ⟨h₀, ht_fin.mem_toFinset.mpr hh₀_t, hm⟩)
    exact hh_mem v hv_not
  have harch_bnd : ∀ w : InfinitePlace F, ∃ C_w : ℝ, 1 ≤ C_w ∧
      ∀ h ∈ Ω, ∀ y : Fin n → w.Completion,
        archRowFactor w (y ᵥ* archCoordMat w h.val) ≤ C_w * archRowFactor w y := by
    intro w
    have hcont_w : Continuous (fun h : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
        ∑ i : Fin n, ∑ j : Fin n, ‖(archCoordMat w h.val) i j‖ ^ 2) :=
      continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦
        (continuous_pow 2).comp (continuous_norm.comp ((continuous_apply w).comp
          (continuous_fst.comp ((continuous_apply j).comp ((continuous_apply i).comp hval_cont)))))
    obtain ⟨M₀, hM₀⟩ := hΩ.bddAbove_image hcont_w.continuousOn
    let M_w : ℝ := max 0 M₀
    let C_w : ℝ := max 1 ((Real.sqrt ((n : ℝ) * M_w)) ^ w.mult)
    refine ⟨C_w, le_max_left _ _, fun h hh y ↦ ?_⟩
    have hsum_le : (∑ i : Fin n, ∑ j : Fin n, ‖(archCoordMat w h.val) i j‖ ^ 2) ≤ M_w :=
      (hM₀ ⟨h, hh, rfl⟩).trans (le_max_right 0 M₀)
    have hsq_le : archRowNormSq w (y ᵥ* archCoordMat w h.val) ≤
        ((n : ℝ) * M_w) * archRowNormSq w y := by
      dsimp only [archRowNormSq]
      calc (∑ j : Fin n, ‖(y ᵥ* archCoordMat w h.val) j‖ ^ 2)
          ≤ ∑ j : Fin n, ((n : ℝ) * ∑ i : Fin n, ‖y i‖ ^ 2 * ‖(archCoordMat w h.val) i j‖ ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have htri : ‖∑ i : Fin n, y i * (archCoordMat w h.val) i j‖ ≤
                ∑ i : Fin n, ‖y i * (archCoordMat w h.val) i j‖ := norm_sum_le _ _
            calc ‖(y ᵥ* archCoordMat w h.val) j‖ ^ 2
                ≤ (∑ i : Fin n, ‖y i * (archCoordMat w h.val) i j‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) htri 2
              _ ≤ (n : ℝ) * ∑ i : Fin n, ‖y i * (archCoordMat w h.val) i j‖ ^ 2 :=
                  sq_sum_le_card_mul_sum_sq_fin _
              _ = (n : ℝ) * ∑ i : Fin n, ‖y i‖ ^ 2 * ‖(archCoordMat w h.val) i j‖ ^ 2 := by
                  simp [norm_mul, mul_pow]
        _ = (n : ℝ) * ∑ i : Fin n, ‖y i‖ ^ 2 * ∑ j : Fin n, ‖(archCoordMat w h.val) i j‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ (n : ℝ) * ∑ i : Fin n, ‖y i‖ ^ 2 * M_w := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n)
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact (Finset.single_le_sum (f := fun i' : Fin n ↦
              ∑ j : Fin n, ‖(archCoordMat w h.val) i' j‖ ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i)).trans hsum_le
        _ = ((n : ℝ) * M_w) * ∑ i : Fin n, ‖y i‖ ^ 2 := by
            rw [← Finset.sum_mul]
            ring
    have hM_nn : 0 ≤ (n : ℝ) * M_w :=
      mul_nonneg (Nat.cast_nonneg n) (le_max_left 0 M₀)
    calc archRowFactor w (y ᵥ* archCoordMat w h.val)
        ≤ (Real.sqrt (((n : ℝ) * M_w) * archRowNormSq w y)) ^ w.mult :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hsq_le) _
      _ = (Real.sqrt ((n : ℝ) * M_w)) ^ w.mult * archRowFactor w y := by
          rw [Real.sqrt_mul hM_nn, mul_pow]
          rfl
      _ ≤ C_w * archRowFactor w y :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (pow_nonneg (Real.sqrt_nonneg _) _)
  choose C_w hCw_ge hCw_le using harch_bnd
  have hfin_max : ∀ v : HeightOneSpectrum (𝓞 F), ∃ C_v : ℝ, 1 ≤ C_v ∧
      (v ∉ S_bad → C_v = 1) ∧
      ∀ h ∈ Ω, ∀ i j : Fin n, ‖(finCoordMat v h.val) i j‖ ≤ C_v := by
    intro v
    by_cases hv : v ∈ S_bad
    · have hcont_v : Continuous (fun h : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
          ∑ i : Fin n, ∑ j : Fin n, ‖(finCoordMat v h.val) i j‖) :=
        continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦
          continuous_norm.comp ((RestrictedProduct.continuous_eval v).comp
            (continuous_snd.comp ((continuous_apply j).comp
              ((continuous_apply i).comp hval_cont))))
      obtain ⟨M₀, hM₀⟩ := hΩ.bddAbove_image hcont_v.continuousOn
      refine ⟨max 1 M₀, le_max_left 1 M₀, fun hnot ↦ absurd hv hnot, fun h hh i j ↦ ?_⟩
      have h1 : ‖(finCoordMat v h.val) i j‖ ≤ ∑ j' : Fin n, ‖(finCoordMat v h.val) i j'‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ j' : Fin n, ‖(finCoordMat v h.val) i j'‖) ≤
          ∑ i' : Fin n, ∑ j' : Fin n, ‖(finCoordMat v h.val) i' j'‖ :=
        Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ i)
      exact (h1.trans h2).trans ((hM₀ ⟨h, hh, rfl⟩).trans (le_max_right 1 M₀))
    · exact ⟨1, le_rfl, fun _ ↦ rfl, fun h hh i j ↦ hS_out h hh v hv i j⟩
  choose C_v hCv_ge hCv_out hCv_ent using hfin_max
  have hCv_supp : HasFiniteMulSupport C_v := by
    refine S_bad.finite_toSet.subset fun v hv ↦ ?_
    by_contra hnot
    exact hv (hCv_out v hnot)
  let C_tot : ℝ := (∏ w : InfinitePlace F, C_w w) * (∏ᶠ v : HeightOneSpectrum (𝓞 F), C_v v)
  have hC_pos : 0 < C_tot := by
    refine mul_pos (Finset.prod_pos fun w _ ↦ zero_lt_one.trans_le (hCw_ge w)) ?_
    rw [finprod_eq_prod _ hCv_supp]
    exact Finset.prod_pos fun v _ ↦ zero_lt_one.trans_le (hCv_ge v)
  refine ⟨C_tot, hC_pos, fun h hh g ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · simp only [adelicRowHeight, hξ, ↓reduceIte]
    have ha_le : (∏ w : InfinitePlace F,
          archRowFactor w
            ((fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ* archCoordMat w (g * h).val))
        ≤ (∏ w : InfinitePlace F, C_w w) *
            ∏ w : InfinitePlace F,
              archRowFactor w
                ((fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ* archCoordMat w g.val) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (s := Finset.univ)
        (fun w _ ↦ pow_nonneg (Real.sqrt_nonneg _) _) fun w _ ↦ ?_
      rw [Units.val_mul, archCoordMat_mul, ← Matrix.vecMul_vecMul]
      exact hCw_le w h hh _
    let f_gh : HeightOneSpectrum (𝓞 F) → ℝ := fun v ↦
      finRowFactor v
        ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v (g * h).val)
    let f_g : HeightOneSpectrum (𝓞 F) → ℝ := fun v ↦
      finRowFactor v ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v g.val)
    have hf_le : (∏ᶠ v, f_gh v) ≤ (∏ᶠ v, C_v v) * (∏ᶠ v, f_g v) := by
      let T : Finset (HeightOneSpectrum (𝓞 F)) :=
        (hasFiniteMulSupport_finRowFactor (g * h) hξ).toFinset ∪
        ((hasFiniteMulSupport_finRowFactor g hξ).toFinset ∪ hCv_supp.toFinset)
      rw [finprod_eq_prod_of_mulSupport_subset f_gh (s := T) (fun v hv ↦
          Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hv))),
        finprod_eq_prod_of_mulSupport_subset C_v (s := T) (fun v hv ↦
          Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hv)))),
        finprod_eq_prod_of_mulSupport_subset f_g (s := T) (fun v hv ↦
          Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hv)))),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (s := T)
        (fun v _ ↦ by
          dsimp only [f_gh, finRowFactor]
          exact NNReal.coe_nonneg _)
        fun v _ ↦ ?_
      change finRowFactor v
          ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v (g * h).val) ≤
        C_v v * finRowFactor v
          ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v g.val)
      rw [Units.val_mul, finCoordMat_mul, ← Matrix.vecMul_vecMul]
      exact finRowFactor_vecMul_le v _ _ (C_v v) (zero_le_one.trans (hCv_ge v)) (hCv_ent v h hh)
    calc (∏ w, archRowFactor w ((fun i ↦ algebraMap F _ (ξ i)) ᵥ* archCoordMat w (g * h).val)) *
          (∏ᶠ v, f_gh v)
        ≤ ((∏ w, C_w w) * ∏ w, archRowFactor w _) * ((∏ᶠ v, C_v v) * ∏ᶠ v, f_g v) :=
          mul_le_mul ha_le hf_le
            (finprod_nonneg fun v ↦ by
              dsimp only [f_gh, finRowFactor]
              exact NNReal.coe_nonneg _)
            (mul_nonneg (Finset.prod_nonneg fun w _ ↦ zero_le_one.trans (hCw_ge w))
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _))
      _ = C_tot * ((∏ w, archRowFactor w _) * (∏ᶠ v, f_g v)) := by
          dsimp only [C_tot]
          ring

/-- Right invariance of $H_g(\xi)$ under matrices preserving archimedean row $L^2$-norms and lying
in hyperspecial subgroups at all finite places. -/
theorem adelicRowHeight_mul_right_of_isometry {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g k : GL (Fin n) (AdeleRing (𝓞 F) F))
    (harch : ∀ (w : InfinitePlace F) (y : Fin n → w.Completion),
      (∑ j : Fin n, ‖∑ i : Fin n, y i * (k.val i j).1 w‖ ^ 2) = ∑ j : Fin n, ‖y j‖ ^ 2)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 F),
      adicComponentGL n v k ∈ localHyperspecialSubgroup F n v)
    (ξ : Fin n → F) :
    adelicRowHeight (g * k) ξ = adelicRowHeight g ξ := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · simp only [adelicRowHeight, hξ, ↓reduceIte]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Units.val_mul, archCoordMat_mul, ← Matrix.vecMul_vecMul]
      dsimp only [archRowFactor, archRowNormSq]
      congr 2
      exact harch w ((fun i ↦ algebraMap F w.Completion (ξ i)) ᵥ* archCoordMat w g.val)
    · refine finprod_congr fun v ↦ ?_
      rw [Units.val_mul, finCoordMat_mul, ← Matrix.vecMul_vecMul]
      let y_v : Fin n → v.adicCompletion F :=
        (fun i ↦ algebraMap F (v.adicCompletion F) (ξ i)) ᵥ* finCoordMat v g.val
      change finRowFactor v (y_v ᵥ* finCoordMat v k.val) = finRowFactor v y_v
      rw [finCoordMat_eq_adicComponentGL v k]
      exact finRowFactor_vecMul_hyperspecial v y_v (hfin v)

/-- Evaluation of $H_{u\,\mathrm{diag}(a)}(e_{m + 1}) = \|a_{m + 1}\|_{\mathbb{A}_F}$ for an upper
unipotent matrix $u \in U_{m + 1}(\mathbb{A}_F)$. -/
theorem adelicRowHeight_upperUnipotent_diag_bottom {F : Type*} [Field F] [NumberField F] {m : ℕ}
    {u : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F)} (hu : IsUpperUnipotent u)
    (a : Fin (m + 1) → IdeleGroup (𝓞 F) F) :
    adelicRowHeight (u * diagonalGL a) (Pi.single (M := fun _ ↦ F) (Fin.last m) 1) =
      ((ideleNorm (a (Fin.last m)) : ℝ≥0) : ℝ) := by
  obtain ⟨hu_diag, hu_low⟩ := (isUpperUnipotent_iff _).mp hu
  let e_last : Fin (m + 1) → F := Pi.single (M := fun _ ↦ F) (Fin.last m) 1
  have hne : e_last ≠ 0 :=
    fun h ↦ one_ne_zero ((Pi.single_eq_same (M := fun _ ↦ F) (Fin.last m) (1 : F)).symm.trans
      (congrFun h (Fin.last m)))
  change adelicRowHeight (u * diagonalGL a) e_last = _
  simp only [adelicRowHeight, hne, ↓reduceIte]
  rw [coe_ideleNorm]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hvec : (fun i ↦ algebraMap F w.Completion (e_last i)) ᵥ*
          archCoordMat w (u * diagonalGL a).val =
        Pi.single (M := fun _ ↦ w.Completion) (Fin.last m)
          ((w.ideleInfiniteCoord (a (Fin.last m)) : w.Completionˣ) : w.Completion) := by
      rw [Units.val_mul, archCoordMat_mul, ← Matrix.vecMul_vecMul]
      have hu_last : (fun i ↦ algebraMap F w.Completion (e_last i)) ᵥ*
            archCoordMat w u.val = Pi.single (M := fun _ ↦ w.Completion) (Fin.last m) 1 := by
        funext j
        rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (Fin.last m)
          (fun i _ hi ↦ by
            rw [show e_last i = 0 from Pi.single_eq_of_ne (M := fun _ ↦ F) hi 1, map_zero,
              zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [e_last, Pi.single_eq_same, map_one, one_mul]
        by_cases hj : j = Fin.last m
        · subst hj
          have h1w : ((1 : AdeleRing (𝓞 F) F).1 w) = 1 := rfl
          simp [archCoordMat, hu_diag (Fin.last m), h1w]
        · have hlt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hj
          have h0w : ((0 : AdeleRing (𝓞 F) F).1 w) = 0 := rfl
          simp [archCoordMat, hu_low (Fin.last m) j hlt, Pi.single_eq_of_ne hj, h0w]
      rw [hu_last, Matrix.single_vecMul]
      funext j
      by_cases hj : j = Fin.last m
      · subst hj
        simp [archCoordMat, coe_diagonalGL, InfinitePlace.coe_ideleInfiniteCoord]
      · have h0w : ((0 : AdeleRing (𝓞 F) F).1 w) = 0 := rfl
        simp [archCoordMat, coe_diagonalGL, Matrix.diagonal_apply_ne _ (Ne.symm hj),
          Pi.single_eq_of_ne hj, h0w]
    rw [hvec, archRowFactor_single]
  · refine finprod_congr fun v ↦ ?_
    have hvec : (fun i ↦ algebraMap F (v.adicCompletion F) (e_last i)) ᵥ*
          finCoordMat v (u * diagonalGL a).val =
        Pi.single (M := fun _ ↦ v.adicCompletion F) (Fin.last m)
          ((v.ideleFiniteCoord (a (Fin.last m)) : (v.adicCompletion F)ˣ) : v.adicCompletion F) := by
      rw [Units.val_mul, finCoordMat_mul, ← Matrix.vecMul_vecMul]
      have hu_last : (fun i ↦ algebraMap F (v.adicCompletion F) (e_last i)) ᵥ*
            finCoordMat v u.val =
          Pi.single (M := fun _ ↦ v.adicCompletion F) (Fin.last m) 1 := by
        funext j
        rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (Fin.last m)
          (fun i _ hi ↦ by
            rw [show e_last i = 0 from Pi.single_eq_of_ne (M := fun _ ↦ F) hi 1, map_zero,
              zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [e_last, Pi.single_eq_same, map_one, one_mul]
        by_cases hj : j = Fin.last m
        · subst hj
          simp [finCoordMat, hu_diag (Fin.last m)]
        · have hlt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hj
          simp [finCoordMat, hu_low (Fin.last m) j hlt, Pi.single_eq_of_ne hj]
      rw [hu_last, Matrix.single_vecMul]
      funext j
      by_cases hj : j = Fin.last m
      · subst hj
        simp [finCoordMat, coe_diagonalGL, HeightOneSpectrum.coe_ideleFiniteCoord]
      · simp [finCoordMat, coe_diagonalGL, Matrix.diagonal_apply_ne _ (Ne.symm hj),
          Pi.single_eq_of_ne hj]
    rw [hvec, finRowFactor_single]

/-- Finite multiplicative support of the nonarchimedean local row factors in $H_g(\xi)$ for any
nonzero row vector $\xi \in F^n \setminus \{0\}$. -/
theorem hasFiniteMulSupport_adelicRowHeight_fin {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {ξ : Fin n → F} (hξ : ξ ≠ 0) :
    HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
      ((((Finset.univ : Finset (Fin n)).sup fun j ↦
        (‖∑ i : Fin n,
          algebraMap F (v.adicCompletion F) (ξ i) * (g.val i j).2 v‖₊ : ℝ≥0)) : ℝ≥0) : ℝ) :=
  hasFiniteMulSupport_finRowFactor g hξ

private lemma finite_primes_absNorm_le {F : Type*} [Field F] [NumberField F] (M : ℕ) :
    {v : HeightOneSpectrum (𝓞 F) | Ideal.absNorm v.asIdeal ≤ M}.Finite := by
  have hfib : ∀ m : ℕ, {I : Ideal (𝓞 F) | Ideal.absNorm I = m}.Finite := fun m ↦ by
    have _ : Finite {I : Ideal (𝓞 F) // Ideal.absNorm I = m} :=
      Ring.HasFiniteQuotients.finite_absNorm_eq m
    exact Set.toFinite _
  have hI_fin : {I : Ideal (𝓞 F) | Ideal.absNorm I ≤ M}.Finite := by
    have heq : {I : Ideal (𝓞 F) | Ideal.absNorm I ≤ M} =
        ⋃ m ∈ Finset.range (M + 1), {I : Ideal (𝓞 F) | Ideal.absNorm I = m} := by
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun h ↦ ⟨Ideal.absNorm I, h, rfl⟩, fun ⟨_, hm, he⟩ ↦ he ▸ hm⟩
    rw [heq]
    exact Finset.finite_toSet _ |>.biUnion fun m _ ↦ hfib m
  exact (hI_fin.preimage (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)).subset fun v hv ↦ hv

private theorem _v436_infPlace_algebraMap_apply {K : Type*} [Field K] (v : InfinitePlace K)
    (k : K) : algebraMap K v.Completion k = ((WithAbs.toAbs v.1 k : WithAbs v.1) : v.Completion) :=
  AbsoluteValue.Completion.algebraMap_def v.1 k

/-- **Projective Northcott Finiteness for Adelic Row Heights**: for every
$g \in \mathrm{GL}_n(\mathbb{A}_F)$ and threshold $B \in \mathbb{R}$, finitely many nonzero vectors
represent all projective classes $[\xi] \in (F^n \setminus \{0\}) / F^\times$ with
$H_g(\xi) \le B$. -/
theorem finite_projective_adelicRowHeight_le {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (B : ℝ) :
    ∃ R_fin : Finset {ξ : Fin n → F // ξ ≠ 0},
      ∀ (ξ : Fin n → F), ξ ≠ 0 → adelicRowHeight g ξ ≤ B →
        ∃ (c : Fˣ) (η : {ξ : Fin n → F // ξ ≠ 0}), η ∈ R_fin ∧ ξ = (c : F) • η.1 := by
  obtain ⟨C_inv, hC_pos, hC_inv⟩ :=
    exists_compact_rightMul_height_bound (isCompact_singleton (x := g⁻¹))
  let B₁ : ℝ := max 1 (C_inv * max B 0)
  have hB₁_ge_one : 1 ≤ B₁ := le_max_left _ _
  let M_nat : ℕ := Nat.ceil B₁
  have hS_fin : {w : FinitePlace F | w.maximalIdeal.asIdeal.absNorm ≤ M_nat}.Finite := by
    refine ((finite_primes_absNorm_le (F := F) M_nat).preimage
      (fun w₁ _ w₂ _ hw ↦ (FinitePlace.maximalIdeal_inj w₁ w₂).mp hw)).subset fun w hw ↦ hw
  let T_places : Finset (FinitePlace F) := hS_fin.toFinset
  obtain ⟨d₀, hd₀_ne, hd₀_clear⟩ := NumberField.FinitePlace.exists_ne_zero_forall_mul_apply_le
    T_places (R := fun _ ↦ B₁) (fun _ _ ↦ zero_le_one.trans hB₁_ge_one)
  have hd₀_F : (algebraMap (𝓞 F) F d₀) ≠ 0 :=
    (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 F) F).not.mpr hd₀_ne
  let L₁ := idealLattice F 1
  have _ : DiscreteTopology L₁ := inferInstance
  have _ : DiscreteTopology L₁.toAddSubgroup := inferInstanceAs (DiscreteTopology L₁)
  have hL₁_disc : IsDiscrete (L₁ : Set (mixedSpace F)) := DiscreteTopology.isDiscrete
  have hL₁_cl : IsClosed (L₁ : Set (mixedSpace F)) := L₁.toAddSubgroup.isClosed_of_discreteTopology
  let R_arch : ℝ := ‖mixedEmbedding F (algebraMap (𝓞 F) F d₀)‖ * (B₁ + 1)
  have hball_fin : (Metric.closedBall (0 : mixedSpace F) R_arch ∩
      (L₁ : Set (mixedSpace F))).Finite :=
    Metric.finite_isBounded_inter_isClosed hL₁_disc Metric.isBounded_closedBall hL₁_cl
  have hcoord_fin : {x : F | x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      mixedEmbedding F x ∈ Metric.closedBall (0 : mixedSpace F) R_arch}.Finite := by
    refine (hball_fin.preimage (mixedEmbedding_injective F).injOn).subset fun x ⟨hx1, hxb⟩ ↦
      ⟨hxb, (mem_idealLattice F 1).mpr ⟨x, hx1, rfl⟩⟩
  let S_coord : Finset F := hcoord_fin.toFinset
  let R_vec : Finset (Fin n → F) := Fintype.piFinset fun _ : Fin n ↦ S_coord
  let R_fin : Finset {ξ : Fin n → F // ξ ≠ 0} := R_vec.subtype fun ξ ↦ ξ ≠ 0
  refine ⟨R_fin, fun ξ hξ hle ↦ ?_⟩
  let one_G : GL (Fin n) (AdeleRing (𝓞 F) F) := 1
  have hH1_le : adelicRowHeight one_G ξ ≤ B₁ := by
    have hmul_inv : g * g⁻¹ = one_G := mul_inv_cancel g
    calc adelicRowHeight one_G ξ
        = adelicRowHeight (g * g⁻¹) ξ := by rw [hmul_inv]
      _ ≤ C_inv * adelicRowHeight g ξ := hC_inv g⁻¹ (Set.mem_singleton g⁻¹) g ξ
      _ ≤ C_inv * max B 0 := mul_le_mul_of_nonneg_left (hle.trans (le_max_left B 0)) hC_pos.le
      _ ≤ B₁ := le_max_right _ _
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, ξ i ≠ 0 := Function.ne_iff.mp hξ
  let c₀ : Fˣ := Units.mk0 (ξ i₀) hi₀
  let ξ' : Fin n → F := (c₀⁻¹ : Fˣ) • ξ
  have hξ'_ne : ξ' ≠ 0 := fun h0 ↦ hξ <| by
    have h1 := congrArg (c₀ • ·) h0
    simpa only [ξ', smul_smul, mul_inv_cancel, one_smul, smul_zero] using h1
  have hξ'_i₀ : ξ' i₀ = 1 := by
    change ((c₀⁻¹ : Fˣ) : F) * ξ i₀ = 1
    exact inv_mul_cancel₀ hi₀
  have hH1_ξ' : adelicRowHeight one_G ξ' ≤ B₁ := by
    have hsm : adelicRowHeight one_G ξ' = adelicRowHeight one_G ξ :=
      adelicRowHeight_smul_unit one_G c₀⁻¹ ξ
    exact hsm.trans_le hH1_le
  simp only [adelicRowHeight, hξ'_ne, ↓reduceIte] at hH1_ξ'
  have harch_ge_one : ∀ w : InfinitePlace F,
      1 ≤ archRowFactor w
        ((fun i ↦ algebraMap F w.Completion (ξ' i)) ᵥ* archCoordMat w one_G.val) := by
    intro w
    rw [Units.val_one, archCoordMat_one, Matrix.vecMul_one]
    have hsq_ge : 1 ≤ archRowNormSq w (fun i ↦ algebraMap F w.Completion (ξ' i)) := by
      dsimp only [archRowNormSq]
      calc (1 : ℝ) = ‖algebraMap F w.Completion (ξ' i₀)‖ ^ 2 := by
            rw [hξ'_i₀, map_one, norm_one, one_pow]
        _ ≤ ∑ j : Fin n, ‖algebraMap F w.Completion (ξ' j)‖ ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin n ↦ ‖algebraMap F w.Completion (ξ' j)‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    exact one_le_pow₀ (Real.le_sqrt_of_sq_le (by simpa using hsq_ge))
  have hfin_ge_one : ∀ v : HeightOneSpectrum (𝓞 F),
      1 ≤ finRowFactor v
        ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ' i)) ᵥ*
          finCoordMat v one_G.val) := by
    intro v
    rw [Units.val_one, finCoordMat_one, Matrix.vecMul_one]
    dsimp only [finRowFactor]
    have h1 : (1 : ℝ≥0) ≤ (Finset.univ : Finset (Fin n)).sup
        fun j ↦ (‖algebraMap F (v.adicCompletion F) (ξ' j)‖₊ : ℝ≥0) := by
      calc (1 : ℝ≥0) = ‖algebraMap F (v.adicCompletion F) (ξ' i₀)‖₊ := by
            rw [hξ'_i₀, map_one, nnNorm_one]
        _ ≤ _ := Finset.le_sup
            (f := fun j : Fin n ↦ (‖algebraMap F (v.adicCompletion F) (ξ' j)‖₊ : ℝ≥0))
            (Finset.mem_univ i₀)
    exact_mod_cast h1
  have harch_each_le : ∀ (w : InfinitePlace F) (j : Fin n),
      ‖algebraMap F w.Completion (ξ' j)‖ ≤ B₁ := by
    intro w₀ j
    have hfac_le : archRowFactor w₀ (fun i ↦ algebraMap F w₀.Completion (ξ' i)) ≤ B₁ := by
      have hfin_prod_ge : 1 ≤ ∏ᶠ v : HeightOneSpectrum (𝓞 F),
          finRowFactor v ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ' i)) ᵥ*
            finCoordMat v one_G.val) := by
        rw [finprod_eq_prod _ (hasFiniteMulSupport_finRowFactor one_G hξ'_ne)]
        exact Finset.one_le_prod₀ fun v _ ↦ hfin_ge_one v
      let fa : InfinitePlace F → ℝ := fun w ↦
        archRowFactor w ((fun i ↦ algebraMap F w.Completion (ξ' i)) ᵥ* archCoordMat w one_G.val)
      have hw₀_le : fa w₀ ≤ ∏ w : InfinitePlace F, fa w := by
        rw [← Finset.prod_singleton fa w₀]
        exact Finset.prod_mono_of_subset_of_one_le₀
          (Finset.singleton_subset_iff.mpr (Finset.mem_univ w₀))
          (fun w _ ↦ zero_le_one.trans (harch_ge_one w))
          (fun _ _ ↦ le_rfl)
          (fun w _ _ ↦ harch_ge_one w)
      have ha_eq : fa w₀ = archRowFactor w₀ (fun i ↦ algebraMap F w₀.Completion (ξ' i)) := by
        dsimp only [fa]
        rw [Units.val_one, archCoordMat_one, Matrix.vecMul_one]
      rw [← ha_eq]
      exact (hw₀_le.trans (le_mul_of_one_le_right
        (Finset.prod_nonneg fun w _ ↦ zero_le_one.trans (harch_ge_one w)) hfin_prod_ge)).trans
        hH1_ξ'
    have hsqrt_ge : ‖algebraMap F w₀.Completion (ξ' j)‖ ≤
        Real.sqrt (archRowNormSq w₀ (fun i ↦ algebraMap F w₀.Completion (ξ' i))) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      dsimp only [archRowNormSq]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun i : Fin n ↦ ‖algebraMap F w₀.Completion (ξ' i)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    by_cases hle1 : Real.sqrt (archRowNormSq w₀ (fun i ↦ algebraMap F w₀.Completion (ξ' i))) ≤ 1
    · exact (hsqrt_ge.trans hle1).trans hB₁_ge_one
    · have hgt1 : 1 ≤ Real.sqrt (archRowNormSq w₀ (fun i ↦ algebraMap F w₀.Completion (ξ' i))) :=
        le_of_not_ge hle1
      have hpow_ge : Real.sqrt (archRowNormSq w₀ (fun i ↦ algebraMap F w₀.Completion (ξ' i))) ≤
          archRowFactor w₀ (fun i ↦ algebraMap F w₀.Completion (ξ' i)) := by
        dsimp only [archRowFactor]
        exact le_self_pow₀ hgt1 InfinitePlace.mult_ne_zero
      exact (hsqrt_ge.trans hpow_ge).trans hfac_le
  have hfin_each_le : ∀ (v : HeightOneSpectrum (𝓞 F)) (j : Fin n),
      ‖algebraMap F (v.adicCompletion F) (ξ' j)‖ ≤ B₁ := by
    intro v₀ j
    have hfv_le : finRowFactor v₀ (fun i ↦ algebraMap F (v₀.adicCompletion F) (ξ' i)) ≤ B₁ := by
      have ha_prod_ge : 1 ≤ ∏ w : InfinitePlace F,
          archRowFactor w ((fun i ↦ algebraMap F w.Completion (ξ' i)) ᵥ*
            archCoordMat w one_G.val) :=
        Finset.one_le_prod₀ fun w _ ↦ harch_ge_one w
      let S_ξ' := (hasFiniteMulSupport_finRowFactor one_G hξ'_ne).toFinset
      let ff : HeightOneSpectrum (𝓞 F) → ℝ := fun v ↦
        finRowFactor v ((fun i ↦ algebraMap F (v.adicCompletion F) (ξ' i)) ᵥ*
          finCoordMat v one_G.val)
      have hfv_prod : ff v₀ ≤ ∏ᶠ v : HeightOneSpectrum (𝓞 F), ff v := by
        rw [finprod_eq_prod _ (hasFiniteMulSupport_finRowFactor one_G hξ'_ne)]
        by_cases hv₀ : v₀ ∈ S_ξ'
        · rw [← Finset.prod_singleton ff v₀]
          exact Finset.prod_mono_of_subset_of_one_le₀
            (Finset.singleton_subset_iff.mpr hv₀)
            (fun v _ ↦ zero_le_one.trans (hfin_ge_one v))
            (fun _ _ ↦ le_rfl)
            (fun v _ _ ↦ hfin_ge_one v)
        · have heq1 : ff v₀ = 1 := by
            by_contra hne1
            exact hv₀ ((Set.Finite.mem_toFinset _).mpr hne1)
          rw [heq1]
          exact Finset.one_le_prod₀ fun v _ ↦ hfin_ge_one v
      have h1_eq : finRowFactor v₀ ((fun i ↦ algebraMap F (v₀.adicCompletion F) (ξ' i)) ᵥ*
          finCoordMat v₀ one_G.val) =
          finRowFactor v₀ (fun i ↦ algebraMap F (v₀.adicCompletion F) (ξ' i)) := by
        rw [Units.val_one, finCoordMat_one, Matrix.vecMul_one]
      rw [← h1_eq]
      have hfv_nn : 0 ≤ finRowFactor v₀ ((fun i ↦ algebraMap F (v₀.adicCompletion F) (ξ' i)) ᵥ*
          finCoordMat v₀ one_G.val) := by
        dsimp only [finRowFactor]
        exact NNReal.coe_nonneg _
      exact (le_mul_of_one_le_left hfv_nn ha_prod_ge).trans
        ((mul_le_mul_of_nonneg_left hfv_prod (zero_le_one.trans ha_prod_ge)).trans hH1_ξ')
    have hj_le : (‖algebraMap F (v₀.adicCompletion F) (ξ' j)‖₊ : ℝ) ≤
        finRowFactor v₀ (fun i ↦ algebraMap F (v₀.adicCompletion F) (ξ' i)) := by
      dsimp only [finRowFactor]
      exact_mod_cast Finset.le_sup
        (f := fun i : Fin n ↦ (‖algebraMap F (v₀.adicCompletion F) (ξ' i)‖₊ : ℝ≥0))
        (Finset.mem_univ j)
    simpa only [coe_nnNorm] using hj_le.trans hfv_le
  let d_unit : Fˣ := Units.mk0 (algebraMap (𝓞 F) F d₀) hd₀_F
  let η_vec : Fin n → F := (d_unit : F) • ξ'
  have hη_ne : η_vec ≠ 0 := smul_ne_zero d_unit.ne_zero hξ'_ne
  have hη_mem_coord : ∀ j : Fin n, η_vec j ∈ S_coord := by
    intro j
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · rw [FractionalIdeal.mem_one_iff]
      refine (forall_normalizedAbsValue_inl_le_one_iff (η_vec j)).mp fun v ↦ ?_
      rw [normalizedAbsValue_inl_eq_norm_coe]
      change ‖algebraMap F (v.adicCompletion F) (η_vec j)‖ ≤ 1
      dsimp only [η_vec, Pi.smul_apply, smul_eq_mul, d_unit, Units.val_mk0]
      rw [map_mul, norm_mul]
      by_cases hvM : Ideal.absNorm v.asIdeal ≤ M_nat
      · let w_v : FinitePlace F := FinitePlace.mk v
        have hwT : w_v ∈ T_places := by
          rw [Set.Finite.mem_toFinset]
          simpa [w_v, FinitePlace.maximalIdeal_mk] using hvM
        have hcl := hd₀_clear w_v hwT
        have hwd : w_v (d₀ : F) = ‖algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d₀)‖ := by
          simp [w_v, RingOfIntegers.coe_eq_algebraMap, FinitePlace.embedding_apply]
        rw [← hwd]
        exact (mul_le_mul_of_nonneg_left (hfin_each_le v j) (apply_nonneg w_v _)).trans hcl
      · have hgt_M : (M_nat : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
          exact_mod_cast not_le.mp hvM
        have hB₁_lt : B₁ < (Ideal.absNorm v.asIdeal : ℝ) :=
          (Nat.le_ceil B₁).trans_lt hgt_M
        have hξ_le_one : ‖algebraMap F (v.adicCompletion F) (ξ' j)‖ ≤ 1 := by
          by_contra hgt1
          have hnz : algebraMap F (v.adicCompletion F) (ξ' j) ≠ 0 := by
            intro h0
            rw [h0, norm_zero] at hgt1
            linarith
          have hzpow := FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hnz
          have h1lt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
            exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
          have hexp_pos : 0 < WithZero.log
              (Valued.v (algebraMap F (v.adicCompletion F) (ξ' j))) := by
            by_contra hle0
            exact hgt1 (hzpow.trans_le (zpow_le_one_of_nonpos₀ h1lt.le (not_lt.mp hle0)))
          have hge_q : (Ideal.absNorm v.asIdeal : ℝ) ≤
              ‖algebraMap F (v.adicCompletion F) (ξ' j)‖ := by
            rw [hzpow]
            simpa only [zpow_one] using zpow_le_zpow_right₀ h1lt.le (by omega : (1 : ℤ) ≤ _)
          linarith [hfin_each_le v j]
        have hd_le_one : ‖algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d₀)‖ ≤ 1 := by
          rw [norm_adicCompletion_le_one_iff]
          exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v
            (algebraMap (𝓞 F) F d₀)).trans_le (v.valuation_le_one d₀)
        exact (mul_le_mul hd_le_one hξ_le_one (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [η_vec, Pi.smul_apply, smul_eq_mul, d_unit, Units.val_mk0]
      rw [map_mul]
      calc ‖mixedEmbedding F (algebraMap (𝓞 F) F d₀) * mixedEmbedding F (ξ' j)‖
          ≤ ‖mixedEmbedding F (algebraMap (𝓞 F) F d₀)‖ * ‖mixedEmbedding F (ξ' j)‖ :=
            norm_mul_le _ _
        _ ≤ ‖mixedEmbedding F (algebraMap (𝓞 F) F d₀)‖ * (B₁ + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hmx_le : ‖mixedEmbedding F (ξ' j)‖ ≤ B₁ := by
              have hme_eq : mixedEmbedding F (ξ' j) =
                  InfiniteAdeleRing.ringEquiv_mixedSpace F
                    (algebraMap F (InfiniteAdeleRing F) (ξ' j)) := by
                rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
              rw [hme_eq, Prod.norm_def]
              refine max_le ?_ ?_
              · rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans hB₁_ge_one)]
                intro w
                have hw_eq : ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F
                    (algebraMap F (InfiniteAdeleRing F) (ξ' j))).1 w‖ =
                    ‖algebraMap F w.1.Completion (ξ' j)‖ := by
                  simpa only [InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
                    InfiniteAdeleRing.algebraMap_apply, _v436_infPlace_algebraMap_apply,
                    dist_zero_right, map_zero] using
                    (Completion.isometry_extensionEmbeddingOfIsReal w.2).dist_eq
                      (algebraMap F w.1.Completion (ξ' j)) 0
                exact hw_eq.trans_le (harch_each_le w.1 j)
              · rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans hB₁_ge_one)]
                intro w
                have hw_eq : ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F
                    (algebraMap F (InfiniteAdeleRing F) (ξ' j))).2 w‖ =
                    ‖algebraMap F w.1.Completion (ξ' j)‖ := by
                  simpa only [InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
                    InfiniteAdeleRing.algebraMap_apply, _v436_infPlace_algebraMap_apply,
                    dist_zero_right, map_zero] using
                    (Completion.isometry_extensionEmbedding w.1).dist_eq
                      (algebraMap F w.1.Completion (ξ' j)) 0
                exact hw_eq.trans_le (harch_each_le w.1 j)
            linarith
  have hη_Rvec : η_vec ∈ R_vec := Fintype.mem_piFinset.mpr hη_mem_coord
  refine ⟨c₀ * d_unit⁻¹, ⟨η_vec, hη_ne⟩, Finset.mem_subtype.mpr hη_Rvec, ?_⟩
  funext j
  dsimp only [η_vec, ξ', Pi.smul_apply, Units.smul_def, smul_eq_mul]
  rw [Units.val_mul, mul_assoc, ← mul_assoc ((d_unit⁻¹ : Fˣ) : F), Units.inv_mul, one_mul,
    ← mul_assoc, Units.mul_inv, one_mul]

/-- When $1 \le n$, $\inf_{0 \ne \xi \in F^n} H_g(\xi) > 0$ is attained at some nonzero row vector
$\xi_0 \in F^n \setminus \{0\}$. -/
theorem exists_min_adelicRowHeight {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    ∃ ξ₀ : Fin n → F, ξ₀ ≠ 0 ∧
      adelicRowHeight g ξ₀ = sInf {r : ℝ | ∃ ξ : Fin n → F, ξ ≠ 0 ∧ r = adelicRowHeight g ξ} ∧
      ∀ ξ : Fin n → F, ξ ≠ 0 → adelicRowHeight g ξ₀ ≤ adelicRowHeight g ξ := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → F := Pi.single (M := fun _ ↦ F) i₀ 1
  have he₀ : e₀ ≠ 0 := fun h ↦
    one_ne_zero ((Pi.single_eq_same (M := fun _ ↦ F) i₀ (1 : F)).symm.trans (congrFun h i₀))
  obtain ⟨R_fin, hR_fin⟩ := finite_projective_adelicRowHeight_le g (adelicRowHeight g e₀)
  let R' : Finset {ξ : Fin n → F // ξ ≠ 0} := insert ⟨e₀, he₀⟩ R_fin
  obtain ⟨η₀, _, hη₀_min⟩ :=
    R'.exists_min_image (fun η ↦ adelicRowHeight g η.1) ⟨⟨e₀, he₀⟩, Finset.mem_insert_self _ _⟩
  have hall_ge : ∀ ξ : Fin n → F, ξ ≠ 0 → adelicRowHeight g η₀.1 ≤ adelicRowHeight g ξ := by
    intro ξ hξ
    by_cases hle : adelicRowHeight g ξ ≤ adelicRowHeight g e₀
    · obtain ⟨c, η, hηR, rfl⟩ := hR_fin ξ hξ hle
      rw [adelicRowHeight_smul_unit]
      exact hη₀_min η (Finset.mem_insert_of_mem hηR)
    · exact (hη₀_min ⟨e₀, he₀⟩ (Finset.mem_insert_self _ _)).trans (le_of_not_ge hle)
  have hsInf_eq : sInf {r : ℝ | ∃ ξ : Fin n → F, ξ ≠ 0 ∧ r = adelicRowHeight g ξ} =
      adelicRowHeight g η₀.1 := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨η₀.1, η₀.2, rfl⟩
      rintro _ ⟨ξ, hξ, rfl⟩
      exact (adelicRowHeight_pos g hξ).le
    · refine le_csInf ⟨adelicRowHeight g η₀.1, η₀.1, η₀.2, rfl⟩ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hall_ge ξ hξ
  exact ⟨η₀.1, η₀.2, hsInf_eq.symm, hall_ge⟩

/-- Positivity of the global Mahler quotient height $\mathcal{M}_n(g) > 0$. -/
theorem mahlerHeight_pos {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    0 < mahlerHeight g := by
  by_cases hn0 : n = 0
  · simp [mahlerHeight, hn0]
  · rw [mahlerHeight_of_ne_zero hn0]
    obtain ⟨ξ₀, hξ₀_ne, hξ₀_eq, _⟩ := exists_min_adelicRowHeight (Nat.one_le_iff_ne_zero.mpr hn0) g
    rw [← hξ₀_eq]
    have hdet_pos : (0 : ℝ) < ((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (ideleNorm (Matrix.GeneralLinearGroup.det g)).ne_zero.bot_lt
    exact div_pos (Real.rpow_pos_of_pos hdet_pos _) (adelicRowHeight_pos g hξ₀_ne)

/-- Left $\mathrm{GL}_n(F)$-invariance of the Mahler quotient height $\mathcal{M}_n(\gamma g) =
\mathcal{M}_n(g)$. -/
theorem mahlerHeight_rationalGL_mul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    mahlerHeight (rationalGLHom (𝓞 F) F n γ * g) = mahlerHeight g := by
  by_cases hn0 : n = 0
  · simp [mahlerHeight, hn0]
  · rw [mahlerHeight_of_ne_zero hn0, mahlerHeight_of_ne_zero hn0]
    have hdet : ideleNorm (Matrix.GeneralLinearGroup.det (rationalGLHom (𝓞 F) F n γ * g)) =
        ideleNorm (Matrix.GeneralLinearGroup.det g) := by
      have hdet_γ : Matrix.GeneralLinearGroup.det (rationalGLHom (𝓞 F) F n γ) =
          IdeleGroup.unitEmbedding (𝓞 F) F (Matrix.GeneralLinearGroup.det γ) := by
        apply Units.ext
        change (rationalGLHom (𝓞 F) F n γ).val.det = algebraMap F _ γ.val.det
        exact (RingHom.map_det (algebraMap F (AdeleRing (𝓞 F) F)) γ.val).symm
      rw [map_mul, map_mul, hdet_γ, ideleNorm_unitEmbedding, one_mul]
    have hset : {r : ℝ | ∃ ξ : Fin n → F, ξ ≠ 0 ∧
          r = adelicRowHeight (rationalGLHom (𝓞 F) F n γ * g) ξ} =
        {r : ℝ | ∃ ξ : Fin n → F, ξ ≠ 0 ∧ r = adelicRowHeight g ξ} := by
      ext r
      simp only [Set.mem_ofPred_eq, adelicRowHeight_rationalGL_mul]
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        refine ⟨ξ ᵥ* γ.val, fun h0 ↦ hξ ?_, rfl⟩
        calc ξ = (ξ ᵥ* γ.val) ᵥ* (γ⁻¹).val := by
              rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
          _ = 0 := by rw [h0, Matrix.zero_vecMul]
      · rintro ⟨η, hη, rfl⟩
        refine ⟨η ᵥ* (γ⁻¹).val, fun h0 ↦ hη ?_, ?_⟩
        · calc η = (η ᵥ* (γ⁻¹).val) ᵥ* γ.val := by
                rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
            _ = 0 := by rw [h0, Matrix.zero_vecMul]
        · rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
    rw [hdet, hset]

/-- Left central-idele invariance of the Mahler quotient height
$\mathcal{M}_n(z g) = \mathcal{M}_n(g)$. -/
theorem mahlerHeight_scalar_mul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    mahlerHeight (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = mahlerHeight g := by
  by_cases hn0 : n = 0
  · simp [mahlerHeight, hn0]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    obtain ⟨ξ₀, hξ₀_ne, hξ₀_eq, hξ₀_min⟩ := exists_min_adelicRowHeight hn1 g
    rw [mahlerHeight_of_ne_zero hn0, mahlerHeight_of_ne_zero hn0, ← hξ₀_eq]
    have hz_pos : (0 : ℝ) < ((ideleNorm z : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (ideleNorm z).ne_zero.bot_lt
    have hsInf_z : sInf {r : ℝ | ∃ ξ : Fin n → F, ξ ≠ 0 ∧
          r = adelicRowHeight (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) ξ} =
        ((ideleNorm z : ℝ≥0) : ℝ) * adelicRowHeight g ξ₀ := by
      refine le_antisymm ?_ ?_
      · refine csInf_le ⟨0, ?_⟩ ⟨ξ₀, hξ₀_ne, (adelicRowHeight_scalar_mul z g ξ₀).symm⟩
        rintro _ ⟨ξ, hξ, rfl⟩
        exact (adelicRowHeight_pos _ hξ).le
      · refine le_csInf ⟨_, ξ₀, hξ₀_ne, rfl⟩ ?_
        rintro _ ⟨ξ, hξ, rfl⟩
        rw [adelicRowHeight_scalar_mul]
        exact mul_le_mul_of_nonneg_left (hξ₀_min ξ hξ) hz_pos.le
    have hdet_z : Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
        z ^ n * Matrix.GeneralLinearGroup.det g := by
      apply Units.ext
      change ((Matrix.diagonal fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) * g.val).det = _
      rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
      rfl
    have hnum_z : (((ideleNorm (Matrix.GeneralLinearGroup.det
          (Matrix.GeneralLinearGroup.scalar (Fin n) z * g)) : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹)) =
        ((ideleNorm z : ℝ≥0) : ℝ) *
          (((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹)) := by
      have hg_nn : (0 : ℝ) ≤ ((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ) :=
        NNReal.coe_nonneg _
      rw [hdet_z, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, NNReal.coe_mul,
        NNReal.coe_pow, Real.mul_rpow (pow_nonneg hz_pos.le n) hg_nn, ← Real.rpow_natCast,
        ← Real.rpow_mul hz_pos.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), Real.rpow_one]
    rw [hsInf_z, hnum_z, mul_div_mul_left _ _ hz_pos.ne']

end HeightAndFiniteness

end AutomorphicForm.RankinSelberg
end PaperLib
