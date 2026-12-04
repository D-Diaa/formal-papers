/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicRowHeight

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Instances.Matrix
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Global Adelic Iwasawa Decomposition and Maximal Compact Subgroup

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicRowHeight`, this
module constructs the global maximal compact subgroup $K_{\max}(F, n) \subseteq
\mathrm{GL}_n(\mathbb{A}_F)$ and establishes the global adelic Iwasawa decomposition via
reversed-row Gram–Schmidt orthonormalization at archimedean places and hyperspecial Iwasawa
factorization at finite places:

1. **Maximal compact subgroup, global Iwasawa decomposition, and bottom-row transitivity**:
   `AutomorphicForm.IsMaxCompactAdelicGL`, `AutomorphicForm.isMaxCompactAdelicGL_one`,
   `AutomorphicForm.isMaxCompactAdelicGL_mul`, `AutomorphicForm.isCompact_maxCompactAdelicGL`,
   `AutomorphicForm.adelicRowHeight_mul_maxCompact`,
   `AutomorphicForm.ideleNorm_det_of_isMaxCompact`,
   `AutomorphicForm.exists_global_iwasawa`, `AutomorphicForm.adelicRowHeight_bottom_iwasawa`, and
   `AutomorphicForm.exists_rationalGL_bottom_row`.

## Main declarations

- `AutomorphicForm.IsMaxCompactAdelicGL`, `AutomorphicForm.isMaxCompactAdelicGL_one`,
  `AutomorphicForm.isMaxCompactAdelicGL_mul`, `AutomorphicForm.isCompact_maxCompactAdelicGL`,
  `AutomorphicForm.adelicRowHeight_mul_maxCompact`, `AutomorphicForm.ideleNorm_det_of_isMaxCompact`,
  `AutomorphicForm.exists_global_iwasawa`, `AutomorphicForm.adelicRowHeight_bottom_iwasawa`,
  `AutomorphicForm.exists_rationalGL_bottom_row`.

## Source clarifications

None.
-/

public noncomputable section

open Filter Function IsDedekindDomain Matrix NumberField Set Topology ValuativeRel
open NumberField.InfinitePlace
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate Matrix MatrixGroups NNReal
open scoped NumberField NumberField.AdeleRing RestrictedProduct WithZero

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

attribute [local instance] Classical.propDecidable

section GlobalIwasawa

private lemma continuous_sum_finset_ai {X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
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

private def archCoordMatI {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) : Matrix (Fin n) (Fin n) w.Completion :=
  Matrix.of fun i j ↦ (M i j).1 w

private lemma archCoordMatI_mul {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    archCoordMatI w (A * B) = archCoordMatI w A * archCoordMatI w B := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [archCoordMatI]
  let ev : AdeleRing (𝓞 F) F →+* w.Completion :=
    (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
  change ev ((A * B) i j) = ∑ l : Fin n, ev (A i l) * ev (B l j)
  rw [Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ map_mul ev _ _

private lemma archCoordMatI_one {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F)
    (n : ℕ) : archCoordMatI w (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [archCoordMatI]
  let ev : AdeleRing (𝓞 F) F →+* w.Completion :=
    (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
  change ev ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j) =
    (1 : Matrix (Fin n) (Fin n) w.Completion) i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]

private def finCoordMatI {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {n : ℕ} (M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    Matrix (Fin n) (Fin n) (v.adicCompletion F) :=
  Matrix.of fun i j ↦ (M i j).2 v

private lemma finCoordMatI_mul {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    finCoordMatI v (A * B) = finCoordMatI v A * finCoordMatI v B := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [finCoordMatI]
  let ev : AdeleRing (𝓞 F) F →+* v.adicCompletion F :=
    (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
  change ev ((A * B) i j) = ∑ l : Fin n, ev (A i l) * ev (B l j)
  rw [Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ map_mul ev _ _

private lemma finCoordMatI_one {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ) : finCoordMatI v (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [finCoordMatI]
  let ev : AdeleRing (𝓞 F) F →+* v.adicCompletion F :=
    (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
  change ev ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j) =
    (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]

private lemma norm_adicCompletion_le_one_iff_ai {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hx]
    have hgt : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    rw [zpow_le_one_iff_right₀ hgt, ← WithZero.exp_le_exp, WithZero.exp_log
      ((Valuation.ne_zero_iff Valued.v).mpr hx), WithZero.exp_zero]

private lemma rclike_unitary_props {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {k : GL (Fin n) 𝕜} (hk : k.val * k.val.conjTranspose = 1) :
    (∀ v : Fin n → 𝕜, (∑ j : Fin n, ‖(v ᵥ* k.val) j‖ ^ 2) = ∑ j : Fin n, ‖v j‖ ^ 2) ∧
    (∀ i j : Fin n, ‖k.val i j‖ ≤ 1 ∧ ‖(k⁻¹).val i j‖ ≤ 1) ∧
    ‖k.val.det‖ = 1 := by
  have hmul_conj : ∀ z : 𝕜, algebraMap ℝ 𝕜 (‖z‖ ^ 2) = z * star z := fun z ↦ by
    rw [map_pow, ← starRingEnd_apply]
    exact (RCLike.mul_conj z).symm
  have hiso : ∀ v : Fin n → 𝕜,
      (∑ j : Fin n, ‖(v ᵥ* k.val) j‖ ^ 2) = ∑ j : Fin n, ‖v j‖ ^ 2 := by
    intro v
    apply RingHom.injective (algebraMap ℝ 𝕜)
    rw [map_sum, map_sum]
    simp_rw [hmul_conj]
    calc (∑ j : Fin n, ((v ᵥ* k.val) j) * star ((v ᵥ* k.val) j))
        = ∑ j : Fin n, (∑ i : Fin n, v i * k.val i j) *
            (∑ l : Fin n, star (k.val l j) * star (v l)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.vecMul, dotProduct, star_sum]
          congr 1
          exact Finset.sum_congr rfl fun l _ ↦ star_mul (v l) (k.val l j)
      _ = ∑ j : Fin n, ∑ i : Fin n, ∑ l : Fin n,
            (v i * (k.val i j * star (k.val l j)) * star (v l)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ i : Fin n, ∑ l : Fin n,
            v i * (∑ j : Fin n, k.val i j * k.val.conjTranspose j l) * star (v l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ rfl
      _ = ∑ i : Fin n, ∑ l : Fin n, v i * ((k.val * k.val.conjTranspose) i l) * star (v l) := rfl
      _ = ∑ i : Fin n, v i * star (v i) := by
          rw [hk]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i
            (fun l _ hli ↦ by simp [Matrix.one_apply_ne (Ne.symm hli)])
            (fun h ↦ absurd (Finset.mem_univ i) h)]
          simp
  have hbnd_val : ∀ i j : Fin n, ‖k.val i j‖ ≤ 1 := by
    intro i j
    let e_i : Fin n → 𝕜 := Pi.single (M := fun _ ↦ 𝕜) i 1
    have hsq : ‖k.val i j‖ ^ 2 ≤ 1 := by
      have hev : (e_i ᵥ* k.val) j = k.val i j := by
        dsimp only [e_i]
        rw [Matrix.single_vecMul, Pi.smul_apply, one_smul, Matrix.row_apply]
      rw [← hev]
      calc ‖(e_i ᵥ* k.val) j‖ ^ 2
          ≤ ∑ l : Fin n, ‖(e_i ᵥ* k.val) l‖ ^ 2 :=
            Finset.single_le_sum (f := fun l : Fin n ↦ ‖(e_i ᵥ* k.val) l‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        _ = ∑ l : Fin n, ‖e_i l‖ ^ 2 := hiso e_i
        _ = 1 := by
            rw [Finset.sum_eq_single i
              (fun l _ hl ↦ by
                dsimp only [e_i]
                rw [Pi.single_eq_of_ne (M := fun _ ↦ 𝕜) hl 1, norm_zero, sq, mul_zero])
              (fun h ↦ absurd (Finset.mem_univ i) h)]
            dsimp only [e_i]
            rw [Pi.single_eq_same, norm_one, one_pow]
    nlinarith [norm_nonneg (k.val i j)]
  have hki_eq : (k⁻¹).val = k.val.conjTranspose := left_inv_eq_right_inv k.inv_val hk
  refine ⟨hiso, fun i j ↦ ⟨hbnd_val i j, ?_⟩, ?_⟩
  · rw [hki_eq, Matrix.conjTranspose_apply, norm_star]
    exact hbnd_val j i
  · have hdet1 := congrArg Matrix.det hk
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet1
    have hsq1 : ‖k.val.det‖ ^ 2 = 1 := by
      apply RingHom.injective (algebraMap ℝ 𝕜)
      rw [hmul_conj, hdet1, map_one]
    nlinarith [norm_nonneg k.val.det]

private lemma rclike_iwasawa_decomp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (g : GL (Fin n) 𝕜) :
    ∃ (u : GL (Fin n) 𝕜) (d : Fin n → ℝ≥0ˣ) (k : GL (Fin n) 𝕜),
      IsUpperUnipotent u ∧
      k.val * k.val.conjTranspose = 1 ∧
      g = u * diagonalGL (fun i ↦ Units.mk0 (algebraMap ℝ 𝕜 ((d i : ℝ≥0) : ℝ))
        ((RingHom.injective (algebraMap ℝ 𝕜)).ne_iff' (map_zero _) |>.mpr
          (NNReal.coe_ne_zero.mpr (d i).ne_zero))) * k := by
  let f : Fin n → EuclideanSpace 𝕜 (Fin n) :=
    fun m ↦ WithLp.toLp 2 (fun l ↦ g.val (Fin.rev m) l)
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis finrank_euclideanSpace f
  let Q_mat : Matrix (Fin n) (Fin n) 𝕜 :=
    Matrix.of fun l j ↦ star (WithLp.ofLp (b (Fin.rev j)) l)
  have hQ_ct_mul : Q_mat.conjTranspose * Q_mat = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply]
    have hin : (∑ l : Fin n, (Q_mat.conjTranspose i l) * Q_mat l j) =
        inner 𝕜 (b (Fin.rev j)) (b (Fin.rev i)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      dsimp only [Q_mat, dotProduct]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [Matrix.conjTranspose_apply]
    rw [hin, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hij : i = j
    · subst hij
      simp
    · have hrev_ne : Fin.rev j ≠ Fin.rev i := fun h ↦ hij (Fin.rev_injective h).symm
      simp [hrev_ne, Matrix.one_apply_ne hij]
  have hQ_det : IsUnit Q_mat.det := by
    have hmul1 : Q_mat.conjTranspose.det * Q_mat.det = 1 := by
      rw [← Matrix.det_mul, hQ_ct_mul, Matrix.det_one]
    exact ⟨⟨Q_mat.det, Q_mat.conjTranspose.det,
      mul_comm Q_mat.det Q_mat.conjTranspose.det ▸ hmul1, hmul1⟩, rfl⟩
  have hQ_mul_ct : Q_mat * Q_mat.conjTranspose = 1 := by
    have heq : Q_mat.conjTranspose = Q_mat⁻¹ :=
      left_inv_eq_right_inv hQ_ct_mul (Matrix.mul_nonsing_inv Q_mat hQ_det)
    rw [heq]
    exact Matrix.mul_nonsing_inv Q_mat hQ_det
  let Q_gl : GL (Fin n) 𝕜 := ⟨Q_mat, Q_mat.conjTranspose, hQ_mul_ct, hQ_ct_mul⟩
  let B : GL (Fin n) 𝕜 := g * Q_gl
  have hB_up : B.val.BlockTriangular id := by
    intro i j hji
    have hlt_rev : Fin.rev i < Fin.rev j := Fin.rev_lt_rev.mpr hji
    have h0 := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular
      finrank_euclideanSpace f hlt_rev
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
    change (g.val * Q_mat) i j = 0
    rw [Matrix.mul_apply]
    convert h0 using 1
    dsimp only [f, b, Q_mat, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Fin.rev_rev]
  have hB_diag_ne : ∀ i : Fin n, B.val i i ≠ 0 := by
    intro i h0
    apply (Matrix.isUnits_det_units B).ne_zero
    rw [Matrix.det_of_isUpperTriangular hB_up]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  let d : Fin n → ℝ≥0ˣ := fun i ↦ Units.mk0 ‖B.val i i‖₊ (nnNorm_ne_zero_iff.mpr (hB_diag_ne i))
  have hd_K_ne : ∀ i : Fin n, algebraMap ℝ 𝕜 ((d i : ℝ≥0) : ℝ) ≠ 0 := fun i ↦
    (RingHom.injective (algebraMap ℝ 𝕜)).ne_iff' (map_zero _) |>.mpr
      (NNReal.coe_ne_zero.mpr (d i).ne_zero)
  let d_K : Fin n → 𝕜ˣ := fun i ↦ Units.mk0 (algebraMap ℝ 𝕜 ((d i : ℝ≥0) : ℝ)) (hd_K_ne i)
  let phase : Fin n → 𝕜ˣ := fun i ↦ Units.mk0 (B.val i i) (hB_diag_ne i) * (d_K i)⁻¹
  have hphase_norm : ∀ i : Fin n, (phase i : 𝕜) * star (phase i : 𝕜) = 1 := by
    intro i
    have hp_val : (phase i : 𝕜) = B.val i i * (algebraMap ℝ 𝕜 ‖B.val i i‖)⁻¹ := rfl
    have hconj_real : star (algebraMap ℝ 𝕜 ‖B.val i i‖) = algebraMap ℝ 𝕜 ‖B.val i i‖ := by
      rw [← starRingEnd_apply]
      exact RCLike.conj_ofReal ‖B.val i i‖
    have hmul_conj : B.val i i * star (B.val i i) = (algebraMap ℝ 𝕜 ‖B.val i i‖) ^ 2 := by
      rw [← starRingEnd_apply]
      exact RCLike.mul_conj (B.val i i)
    rw [hp_val, star_mul', star_inv₀, hconj_real]
    have hne : algebraMap ℝ 𝕜 ‖B.val i i‖ ≠ 0 := hd_K_ne i
    calc B.val i i * (algebraMap ℝ 𝕜 ‖B.val i i‖)⁻¹ *
          (star (B.val i i) * (algebraMap ℝ 𝕜 ‖B.val i i‖)⁻¹)
        = (B.val i i * star (B.val i i)) * ((algebraMap ℝ 𝕜 ‖B.val i i‖)⁻¹ ^ 2) := by ring
      _ = (algebraMap ℝ 𝕜 ‖B.val i i‖) ^ 2 * ((algebraMap ℝ 𝕜 ‖B.val i i‖) ^ 2)⁻¹ := by
          rw [hmul_conj, inv_pow]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hne)
  let P_gl : GL (Fin n) 𝕜 := diagonalGL phase
  have hP_unit : P_gl.val * P_gl.val.conjTranspose = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    dsimp only [P_gl]
    rw [coe_diagonalGL, Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i
        (fun l _ hl ↦ by simp [Matrix.diagonal_apply_ne _ hl.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      rw [Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
        hphase_norm i]
      exact (Matrix.one_apply_eq i).symm
    · refine (Finset.sum_eq_zero fun l _ ↦ ?_).trans (Matrix.one_apply_ne hij).symm
      by_cases hil : i = l
      · subst hil
        have hjl : j ≠ i := Ne.symm hij
        simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hjl]
      · simp [Matrix.diagonal_apply_ne _ hil]
  let k : GL (Fin n) 𝕜 := P_gl * Q_gl⁻¹
  have hk_unit : k.val * k.val.conjTranspose = 1 := by
    have hQi_val : (Q_gl⁻¹).val = Q_mat.conjTranspose := rfl
    dsimp only [k]
    rw [Units.val_mul, Matrix.conjTranspose_mul, hQi_val, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q_mat.conjTranspose, hQ_ct_mul, Matrix.one_mul,
      hP_unit]
  let u : GL (Fin n) 𝕜 := B * (diagonalGL d_K * P_gl)⁻¹
  have hu_unip : IsUpperUnipotent u := by
    have hdP_eq : diagonalGL d_K * P_gl =
        diagonalGL (fun i ↦ Units.mk0 (B.val i i) (hB_diag_ne i)) := by
      apply Units.ext
      refine Matrix.ext fun i j ↦ ?_
      dsimp only [P_gl]
      rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, coe_diagonalGL,
        Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        have hmul_u : d_K i * phase i = Units.mk0 (B.val i i) (hB_diag_ne i) := by
          dsimp only [phase]
          exact mul_comm (d_K i) _ ▸ inv_mul_cancel_right (Units.mk0 (B.val i i) (hB_diag_ne i))
            (d_K i)
        exact congrArg Units.val hmul_u
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hinv_val : ((diagonalGL (fun i ↦ Units.mk0 (B.val i i) (hB_diag_ne i)))⁻¹).val =
        Matrix.diagonal (fun i ↦ (B.val i i)⁻¹) := by
      have hprod : diagonalGL (fun i ↦ Units.mk0 (B.val i i) (hB_diag_ne i)) *
          diagonalGL (fun i ↦ (Units.mk0 (B.val i i) (hB_diag_ne i))⁻¹) = 1 := by
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
        by_cases hij : i = j
        · subst hij
          simp [mul_inv_cancel₀ (hB_diag_ne i)]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [inv_eq_of_mul_eq_one_right hprod, coe_diagonalGL]
      rfl
    dsimp only [u]
    rw [hdP_eq]
    refine (isUpperUnipotent_iff _).mpr ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
    · rw [Units.val_mul, hinv_val, Matrix.mul_diagonal]
      exact mul_inv_cancel₀ (hB_diag_ne i)
    · rw [Units.val_mul, hinv_val, Matrix.mul_diagonal, hB_up hji, zero_mul]
  refine ⟨u, d, k, hu_unip, hk_unit, ?_⟩
  change g = u * diagonalGL d_K * k
  dsimp only [u, k, B]
  group

/-- Predicate defining the global maximal compact subgroup $K_{\max}(F, n) \subseteq
\mathrm{GL}_n(\mathbb{A}_F)$: archimedean components preserve row $L^2$-norms with bounded entries
and unit determinant norm at every $w \mid \infty$, and finite components lie in
$\mathrm{GL}_n(\mathcal{O}_{F, v})$ at every $v < \infty$. -/
@[expose]
def IsMaxCompactAdelicGL {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (k : GL (Fin n) (AdeleRing (𝓞 F) F)) : Prop :=
  (∀ w : InfinitePlace F,
    (∀ y : Fin n → w.Completion,
      (∑ j : Fin n, ‖∑ i : Fin n, y i * (k.val i j).1 w‖ ^ 2) = ∑ j : Fin n, ‖y j‖ ^ 2) ∧
    (∀ i j : Fin n, ‖(k.val i j).1 w‖ ≤ 1 ∧ ‖((k⁻¹).val i j).1 w‖ ≤ 1) ∧
    ‖(Matrix.of fun i j : Fin n ↦ (k.val i j).1 w).det‖ = 1) ∧
  (∀ v : HeightOneSpectrum (𝓞 F), adicComponentGL n v k ∈ localHyperspecialSubgroup F n v)

theorem isMaxCompactAdelicGL_one {F : Type*} [Field F] [NumberField F] (n : ℕ) :
    IsMaxCompactAdelicGL (1 : GL (Fin n) (AdeleRing (𝓞 F) F)) := by
  refine ⟨fun w ↦ ⟨fun y ↦ ?_, fun i j ↦ ?_, ?_⟩, fun v ↦ ?_⟩
  · have h1w : ((1 : AdeleRing (𝓞 F) F).1 w) = 1 := rfl
    have h0w : ((0 : AdeleRing (𝓞 F) F).1 w) = 0 := rfl
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum : (∑ i : Fin n, y i * ((1 : GL (Fin n) (AdeleRing (𝓞 F) F)).val i j).1 w) = y j := by
      rw [Units.val_one, Finset.sum_eq_single j
        (fun i _ hij ↦ by rw [Matrix.one_apply_ne hij, h0w, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      rw [Matrix.one_apply_eq, h1w, mul_one]
    rw [hsum]
  · have h1w : ((1 : AdeleRing (𝓞 F) F).1 w) = 1 := rfl
    have h0w : ((0 : AdeleRing (𝓞 F) F).1 w) = 0 := rfl
    rw [inv_one, Units.val_one]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, h1w, norm_one]
      exact ⟨le_rfl, le_rfl⟩
    · rw [Matrix.one_apply_ne hij, h0w, norm_zero]
      exact ⟨zero_le_one, zero_le_one⟩
  · change ‖(archCoordMatI w (1 : GL (Fin n) (AdeleRing (𝓞 F) F)).val).det‖ = 1
    rw [Units.val_one, archCoordMatI_one, Matrix.det_one, norm_one]
  · rw [map_one]
    exact Subgroup.one_mem _

theorem isMaxCompactAdelicGL_mul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {k₁ k₂ : GL (Fin n) (AdeleRing (𝓞 F) F)}
    (hk₁ : IsMaxCompactAdelicGL k₁) (hk₂ : IsMaxCompactAdelicGL k₂) :
    IsMaxCompactAdelicGL (k₁ * k₂) := by
  have hiso_vec : ∀ {k : GL (Fin n) (AdeleRing (𝓞 F) F)}, IsMaxCompactAdelicGL k →
      ∀ (w : InfinitePlace F) (y : Fin n → w.Completion),
        (∑ j : Fin n, ‖(y ᵥ* archCoordMatI w k.val) j‖ ^ 2) = ∑ j : Fin n, ‖y j‖ ^ 2 :=
    fun hk w y ↦ (hk.1 w).1 y
  refine ⟨fun w ↦ ⟨fun y ↦ ?_, fun i j ↦ ?_, ?_⟩, fun v ↦ ?_⟩
  · change (∑ j : Fin n, ‖(y ᵥ* archCoordMatI w (k₁ * k₂).val) j‖ ^ 2) = _
    rw [Units.val_mul, archCoordMatI_mul, ← Matrix.vecMul_vecMul, hiso_vec hk₂ w, hiso_vec hk₁ w]
  · let e_i : Fin n → w.Completion := Pi.single (M := fun _ ↦ w.Completion) i 1
    have he_sum : (∑ l : Fin n, ‖e_i l‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single i
        (fun l _ hl ↦ by
          dsimp only [e_i]
          rw [Pi.single_eq_of_ne (M := fun _ ↦ w.Completion) hl 1, norm_zero, sq, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      dsimp only [e_i]
      rw [Pi.single_eq_same, norm_one, one_pow]
    constructor
    · have hnorm_le : ‖(e_i ᵥ* archCoordMatI w (k₁ * k₂).val) j‖ ^ 2 ≤ 1 := by
        calc ‖(e_i ᵥ* archCoordMatI w (k₁ * k₂).val) j‖ ^ 2
            ≤ ∑ l : Fin n, ‖(e_i ᵥ* archCoordMatI w (k₁ * k₂).val) l‖ ^ 2 :=
              Finset.single_le_sum
                (f := fun l : Fin n ↦ ‖(e_i ᵥ* archCoordMatI w (k₁ * k₂).val) l‖ ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
          _ = ∑ l : Fin n, ‖e_i l‖ ^ 2 := by
              rw [Units.val_mul, archCoordMatI_mul, ← Matrix.vecMul_vecMul, hiso_vec hk₂ w,
                hiso_vec hk₁ w]
          _ = 1 := he_sum
      have h1 : ‖(e_i ᵥ* archCoordMatI w (k₁ * k₂).val) j‖ = ‖((k₁ * k₂).val i j).1 w‖ := by
        dsimp only [e_i]
        rw [Matrix.single_vecMul, Pi.smul_apply, one_smul]
        rfl
      rw [h1] at hnorm_le
      nlinarith [norm_nonneg (((k₁ * k₂).val i j).1 w)]
    · let z := e_i ᵥ* archCoordMatI w ((k₁ * k₂)⁻¹).val
      have hinv_norm_eq : (∑ l : Fin n, ‖z l‖ ^ 2) = 1 := by
        calc (∑ l : Fin n, ‖z l‖ ^ 2)
            = ∑ l : Fin n, ‖(z ᵥ* archCoordMatI w (k₁ * k₂).val) l‖ ^ 2 := by
              rw [Units.val_mul, archCoordMatI_mul, ← Matrix.vecMul_vecMul, hiso_vec hk₂ w,
                hiso_vec hk₁ w]
          _ = ∑ l : Fin n, ‖e_i l‖ ^ 2 := by
              dsimp only [z]
              rw [Matrix.vecMul_vecMul, ← archCoordMatI_mul, Units.inv_mul, archCoordMatI_one,
                Matrix.vecMul_one]
          _ = 1 := he_sum
      have hle_sq : ‖(((k₁ * k₂)⁻¹).val i j).1 w‖ ^ 2 ≤ 1 := by
        have h1 : ‖z j‖ = ‖(((k₁ * k₂)⁻¹).val i j).1 w‖ := by
          dsimp only [z, e_i]
          rw [Matrix.single_vecMul, Pi.smul_apply, one_smul]
          rfl
        rw [← h1, ← hinv_norm_eq]
        exact Finset.single_le_sum (f := fun l : Fin n ↦ ‖z l‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      nlinarith [norm_nonneg ((((k₁ * k₂)⁻¹).val i j).1 w)]
  · have hd1 : ‖(archCoordMatI w k₁.val).det‖ = 1 := (hk₁.1 w).2.2
    have hd2 : ‖(archCoordMatI w k₂.val).det‖ = 1 := (hk₂.1 w).2.2
    change ‖(archCoordMatI w (k₁ * k₂).val).det‖ = 1
    rw [Units.val_mul, archCoordMatI_mul, Matrix.det_mul, norm_mul, hd1, hd2, mul_one]
  · rw [map_mul]
    exact Subgroup.mul_mem _ (hk₁.2 v) (hk₂.2 v)

/-- Right multiplication by $k \in K_{\max}(F, n)$ preserves $H_g(\xi)$. -/
theorem adelicRowHeight_mul_maxCompact {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) {k : GL (Fin n) (AdeleRing (𝓞 F) F)}
    (hk : IsMaxCompactAdelicGL k) (ξ : Fin n → F) :
    adelicRowHeight (g * k) ξ = adelicRowHeight g ξ :=
  adelicRowHeight_mul_right_of_isometry g k (fun w y ↦ (hk.1 w).1 y) hk.2 ξ

/-- Every $k \in K_{\max}(F, n)$ satisfies $\|\det k\|_{\mathbb{A}_F} = 1$. -/
theorem ideleNorm_det_of_isMaxCompact {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {k : GL (Fin n) (AdeleRing (𝓞 F) F)} (hk : IsMaxCompactAdelicGL k) :
    ideleNorm (Matrix.GeneralLinearGroup.det k) = 1 := by
  refine Units.ext (NNReal.eq ?_)
  change ((ideleNorm (Matrix.GeneralLinearGroup.det k) : ℝ≥0) : ℝ) = 1
  rw [coe_ideleNorm]
  have ha : ∀ w : InfinitePlace F,
      completionNormalizedAbsValue w (w.ideleInfiniteCoord (Matrix.GeneralLinearGroup.det k)) =
        1 := by
    intro w
    rw [completionNormalizedAbsValue_apply, InfinitePlace.coe_ideleInfiniteCoord]
    have hdet_w : ((Matrix.GeneralLinearGroup.det k : IdeleGroup (𝓞 F) F) :
        AdeleRing (𝓞 F) F).1 w = (archCoordMatI w k.val).det := by
      let ev : AdeleRing (𝓞 F) F →+* w.Completion :=
        (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
      change ev k.val.det = (ev.mapMatrix k.val).det
      exact RingHom.map_det ev k.val
    have hd_w : ‖(archCoordMatI w k.val).det‖ = 1 := (hk.1 w).2.2
    rw [hdet_w, hd_w, one_pow]
  have hf : ∀ v : HeightOneSpectrum (𝓞 F),
      ‖(v.ideleFiniteCoord (Matrix.GeneralLinearGroup.det k) : v.adicCompletion F)‖ = 1 := by
    intro v
    rw [HeightOneSpectrum.coe_ideleFiniteCoord]
    have hdet_v : ((Matrix.GeneralLinearGroup.det k : IdeleGroup (𝓞 F) F) :
        AdeleRing (𝓞 F) F).2 v = (adicComponentGL n v k).val.det := by
      let ev : AdeleRing (𝓞 F) F →+* v.adicCompletion F :=
        (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
      change ev k.val.det = (ev.mapMatrix k.val).det
      exact RingHom.map_det ev k.val
    have hval1 := ((mem_localHyperspecialSubgroup_iff _).mp (hk.2 v)).2
    rw [hdet_v]
    have hnz : (adicComponentGL n v k).val.det ≠ 0 :=
      (Matrix.isUnits_det_units (adicComponentGL n v k)).ne_zero
    rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hnz, hval1, WithZero.log_one, zpow_zero]
  rw [Finset.prod_eq_one fun w _ ↦ ha w, finprod_eq_one_of_forall_eq_one hf, mul_one]

/-- Compactness of $K_{\max}(F, n)$ in $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem isCompact_maxCompactAdelicGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    IsCompact {k : GL (Fin n) (AdeleRing (𝓞 F) F) | IsMaxCompactAdelicGL k} := by
  have hcomp_ball : ∀ w : InfinitePlace F, IsCompact (Metric.closedBall (0 : w.Completion) 1) := by
    intro w
    have hpre : Metric.closedBall (0 : w.Completion) 1 =
        Completion.extensionEmbedding w ⁻¹' Metric.closedBall (0 : ℂ) 1 := by
      ext z
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      have hiso : ‖Completion.extensionEmbedding w z‖ = ‖z‖ := by
        simpa only [dist_zero_right, map_zero] using
          (Completion.isometry_extensionEmbedding w).dist_eq z 0
      rw [hiso]
    rw [hpre]
    exact (Completion.isometry_extensionEmbedding w).isClosedEmbedding.isCompact_preimage
      (isCompact_closedBall (0 : ℂ) 1)
  let B_inf : Set (Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun w ↦
      Metric.closedBall (0 : w.Completion) 1
  have hB_inf_comp : IsCompact B_inf :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun w ↦ hcomp_ball w
  let B_fin : Set (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
      (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))
  have hB_fin_comp : IsCompact B_fin :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 F) (K := F)
  let B_ad : Set (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :=
    {M | M.map Prod.fst ∈ B_inf ∧ M.map Prod.snd ∈ B_fin}
  have hB_ad_comp : IsCompact B_ad := by
    let e_mat : (Matrix (Fin n) (Fin n) (InfiniteAdeleRing F) ×
        Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) →
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
      fun p i j ↦ (p.1 i j, p.2 i j)
    have he_cont : Continuous e_mat :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).prodMk
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)))
    have heq_im : B_ad = e_mat '' (B_inf ×ˢ B_fin) := by
      ext M
      simp only [B_ad, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨M.map Prod.fst, M.map Prod.snd, ⟨h1, h2⟩, ?_⟩, ?_⟩
      · refine Matrix.ext fun i j ↦ ?_
        exact Prod.eta (M i j)
      · rintro ⟨M₁, M₂, ⟨h1, h2⟩, rfl⟩
        exact ⟨h1, h2⟩
    rw [heq_im]
    exact (hB_inf_comp.prod hB_fin_comp).image he_cont
  let S_outer : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    {k | k.val ∈ B_ad ∧ (k⁻¹).val ∈ B_ad}
  have hS_outer_comp : IsCompact S_outer := by
    let P_set : Set (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ×
        (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))ᵐᵒᵖ) :=
      (B_ad ×ˢ (MulOpposite.op '' B_ad)) ∩
        Set.range (Units.embedProduct (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)))
    have hP_comp : IsCompact P_set :=
      (hB_ad_comp.prod (hB_ad_comp.image MulOpposite.continuous_op)).inter_right
        Units.isClosedEmbedding_embedProduct.isClosed_range
    have him : Units.embedProduct _ ⁻¹' P_set = S_outer := by
      ext k
      simp only [P_set, S_outer, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_image, Set.mem_range, exists_apply_eq_apply, and_true,
        Units.embedProduct_apply, MulOpposite.op_inj, exists_eq_right]
      rfl
    rw [← him]
    exact Units.isClosedEmbedding_embedProduct.isCompact_preimage hP_comp
  have hsub : {k : GL (Fin n) (AdeleRing (𝓞 F) F) | IsMaxCompactAdelicGL k} ⊆ S_outer := by
    intro k hk
    have hmem_fin : ∀ g₀ : GL (Fin n) (AdeleRing (𝓞 F) F),
        (∀ v, adicComponentGL n v g₀ ∈ localHyperspecialSubgroup F n v) →
        g₀.val.map Prod.snd ∈ B_fin := by
      intro g₀ hall i _ j _
      rw [SetLike.mem_coe, FiniteAdeleRing.mem_integralAdeles]
      intro v
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr
        (((mem_localHyperspecialSubgroup_iff _).mp (hall v)).1 i j)
    refine ⟨⟨?_, hmem_fin k hk.2⟩, ⟨?_, hmem_fin k⁻¹ fun v ↦ ?_⟩⟩
    · intro i _ j _ w _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((hk.1 w).2.1 i j).1
    · intro i _ j _ w _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((hk.1 w).2.1 i j).2
    · rw [map_inv]
      exact Subgroup.inv_mem _ (hk.2 v)
  refine IsCompact.of_isClosed_subset hS_outer_comp ?_ hsub
  have hval_cont : Continuous (fun k : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
      (k.val : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))) := Units.continuous_val
  have hinv_cont : Continuous (fun k : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
      ((k⁻¹).val : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))) := Units.continuous_coe_inv
  have harch_entry_cont : ∀ (w : InfinitePlace F) (i j : Fin n),
      Continuous (fun k : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ (k.val i j).1 w) :=
    fun w i j ↦ (continuous_apply w).comp
      (continuous_fst.comp ((continuous_apply j).comp ((continuous_apply i).comp hval_cont)))
  have harch_inv_cont : ∀ (w : InfinitePlace F) (i j : Fin n),
      Continuous (fun k : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ ((k⁻¹).val i j).1 w) :=
    fun w i j ↦ (continuous_apply w).comp
      (continuous_fst.comp ((continuous_apply j).comp ((continuous_apply i).comp hinv_cont)))
  have hfin_entry_cont : ∀ (v : HeightOneSpectrum (𝓞 F)) (i j : Fin n),
      Continuous (fun k : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ (adicComponentGL n v k).val i j) :=
    fun v i j ↦ (RestrictedProduct.continuous_eval v).comp
      (continuous_snd.comp ((continuous_apply j).comp ((continuous_apply i).comp hval_cont)))
  have hcl_arch : IsClosed {k : GL (Fin n) (AdeleRing (𝓞 F) F) |
      ∀ w : InfinitePlace F,
        (∀ y : Fin n → w.Completion,
          (∑ j : Fin n, ‖∑ i : Fin n, y i * (k.val i j).1 w‖ ^ 2) = ∑ j : Fin n, ‖y j‖ ^ 2) ∧
        (∀ i j : Fin n, ‖(k.val i j).1 w‖ ≤ 1 ∧ ‖((k⁻¹).val i j).1 w‖ ≤ 1) ∧
        ‖(archCoordMatI w k.val).det‖ = 1} := by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun w ↦ (isClosed_iInter fun y ↦ ?_).inter
      ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_).inter ?_)
    · refine isClosed_eq ?_ continuous_const
      refine continuous_sum_finset_ai _ fun j _ ↦ (continuous_pow 2).comp (continuous_norm.comp ?_)
      exact continuous_sum_finset_ai _ fun i _ ↦ continuous_const.mul (harch_entry_cont w i j)
    · exact (isClosed_le (continuous_norm.comp (harch_entry_cont w i j)) continuous_const).inter
        (isClosed_le (continuous_norm.comp (harch_inv_cont w i j)) continuous_const)
    · have hmat_w : Continuous (fun k : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ archCoordMatI w k.val) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ harch_entry_cont w i j
      exact isClosed_eq (continuous_norm.comp (Continuous.matrix_det hmat_w)) continuous_const
  have hcl_fin : IsClosed {k : GL (Fin n) (AdeleRing (𝓞 F) F) |
      ∀ v : HeightOneSpectrum (𝓞 F), adicComponentGL n v k ∈ localHyperspecialSubgroup F n v} := by
    simp only [Set.ofPred_forall, mem_localHyperspecialSubgroup_iff, Set.ofPred_and]
    refine isClosed_iInter fun v ↦ (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_).inter ?_
    · have hset_eq : {k : GL (Fin n) (AdeleRing (𝓞 F) F) |
          Valued.v ((adicComponentGL n v k).val i j) ≤ 1} =
          {k | ‖(adicComponentGL n v k).val i j‖ ≤ 1} := by
        ext k
        simp only [Set.mem_ofPred_eq, norm_adicCompletion_le_one_iff_ai]
      rw [hset_eq]
      exact isClosed_le (continuous_norm.comp (hfin_entry_cont v i j)) continuous_const
    · have hmat_v : Continuous (fun k : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
          (adicComponentGL n v k).val) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ hfin_entry_cont v i j
      have hdet_eq : {k : GL (Fin n) (AdeleRing (𝓞 F) F) |
          Valued.v ((adicComponentGL n v k).val.det) = 1} =
          {k | ‖(adicComponentGL n v k).val.det‖ = 1} := by
        ext k
        simp only [Set.mem_ofPred_eq]
        have hnz : (adicComponentGL n v k).val.det ≠ 0 :=
          (Matrix.isUnits_det_units (adicComponentGL n v k)).ne_zero
        have hgt : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
          exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
        constructor
        · intro hv1
          rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hnz, hv1, WithZero.log_one,
            zpow_zero]
        · intro hn1
          rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hnz,
            ← zpow_zero (v.asIdeal.absNorm : ℝ),
            (zpow_right_strictMono₀ hgt).injective.eq_iff] at hn1
          have hexp := congrArg WithZero.exp hn1
          rwa [WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).mpr hnz),
            WithZero.exp_zero] at hexp
      rw [hdet_eq]
      exact isClosed_eq (continuous_norm.comp (Continuous.matrix_det hmat_v)) continuous_const
  exact hcl_arch.inter hcl_fin

private lemma exists_uniformizer_adicCompletion {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ ϖ : (v.adicCompletion F)ˣ, TauCeti.IsUniformizer (v.adicCompletion F) ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hπ_ne : algebraMap F (v.adicCompletion F) π ≠ 0 := by
    intro h0
    have hπ0 : π = 0 := (RingHom.injective (algebraMap F (v.adicCompletion F)))
      (h0.trans (map_zero _).symm)
    rw [hπ0, Valuation.map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  refine ⟨Units.mk0 (algebraMap F (v.adicCompletion F) π) hπ_ne,
    v.isUniformizer_iff_valued_eq_exp_neg_one.mpr ?_⟩
  rw [Units.val_mk0]
  have hval : Valued.v (algebraMap F (v.adicCompletion F) π) = v.valuation F π :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π
  exact hval.trans hπ

private lemma valued_det_le_one_of_entries {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (M : Matrix (Fin n) (Fin n) (v.adicCompletion F))
    (hM : ∀ i j : Fin n, Valued.v (M i j) ≤ 1) :
    Valued.v M.det ≤ 1 := by
  let M_int : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
    Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have heq : (v.adicCompletionIntegers F).subtype.mapMatrix M_int = M := by
    refine Matrix.ext fun i j ↦ ?_
    rfl
  have hdet : M.det = (v.adicCompletionIntegers F).subtype M_int.det := by
    rw [← heq]
    exact (RingHom.map_det (v.adicCompletionIntegers F).subtype M_int).symm
  rw [hdet]
  exact M_int.det.2

private lemma arch_place_iwasawa {F : Type*} [Field F] {n : ℕ}
    (w : InfinitePlace F) (g_w : GL (Fin n) w.Completion) :
    ∃ (u_w : GL (Fin n) w.Completion) (a_w : Fin n → w.Completionˣ)
      (k_w : GL (Fin n) w.Completion),
      IsUpperUnipotent u_w ∧
      (∀ y : Fin n → w.Completion,
        (∑ j : Fin n, ‖(y ᵥ* k_w.val) j‖ ^ 2) = ∑ j : Fin n, ‖y j‖ ^ 2) ∧
      (∀ i j : Fin n, ‖k_w.val i j‖ ≤ 1 ∧ ‖(k_w⁻¹).val i j‖ ≤ 1) ∧
      ‖k_w.val.det‖ = 1 ∧
      g_w = u_w * diagonalGL a_w * k_w := by
  by_cases hw : w.IsReal
  · let eR := Completion.ringEquivRealOfIsReal hw
    let g_R : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.map eR.toRingHom g_w
    obtain ⟨u_R, d_R, k_R, hu_R, hk_R, hg_R⟩ := rclike_iwasawa_decomp g_R
    obtain ⟨hk_R_iso, hk_R_bnd, hk_R_det⟩ := rclike_unitary_props hk_R
    let u_w := Matrix.GeneralLinearGroup.map eR.symm.toRingHom u_R
    let k_w := Matrix.GeneralLinearGroup.map eR.symm.toRingHom k_R
    let d_R_unit : Fin n → ℝˣ := fun i ↦
      Units.mk0 (algebraMap ℝ ℝ ((d_R i : ℝ≥0) : ℝ))
        ((RingHom.injective (algebraMap ℝ ℝ)).ne_iff' (map_zero _) |>.mpr
          (NNReal.coe_ne_zero.mpr (d_R i).ne_zero))
    let a_w : Fin n → w.Completionˣ := fun i ↦ Units.map eR.symm.toMonoidHom (d_R_unit i)
    have hiso_fwd : ∀ z : w.Completion, ‖eR z‖ = ‖z‖ := fun z ↦ by
      simpa only [eR, Completion.ringEquivRealOfIsReal_apply, dist_zero_right, map_zero] using
        (Completion.isometry_extensionEmbeddingOfIsReal hw).dist_eq z 0
    have hiso : ∀ z : ℝ, ‖eR.symm z‖ = ‖z‖ := fun z ↦ by
      rw [← hiso_fwd (eR.symm z), eR.apply_symm_apply]
    refine ⟨u_w, a_w, k_w, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨hu_R1, hu_R2⟩ := (isUpperUnipotent_iff _).mp hu_R
      refine (isUpperUnipotent_iff _).mpr ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
      · change eR.symm (u_R.val i i) = 1
        rw [hu_R1 i, map_one]
      · change eR.symm (u_R.val i j) = 0
        rw [hu_R2 i j hji, map_zero]
    · intro y
      have hy_eq : ∀ j : Fin n, ‖(y ᵥ* k_w.val) j‖ = ‖((fun i ↦ eR (y i)) ᵥ* k_R.val) j‖ := by
        intro j
        rw [← hiso_fwd]
        congr 1
        change eR (∑ i, y i * eR.symm (k_R.val i j)) = ∑ i, eR (y i) * k_R.val i j
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, RingEquiv.apply_symm_apply]
      simp_rw [hy_eq, ← hiso_fwd (y _)]
      exact hk_R_iso (fun i ↦ eR (y i))
    · intro i j
      refine ⟨?_, ?_⟩
      · change ‖eR.symm (k_R.val i j)‖ ≤ 1
        rw [hiso]
        exact (hk_R_bnd i j).1
      · have hki_w : (k_w⁻¹).val i j = eR.symm ((k_R⁻¹).val i j) := by
          rw [← map_inv]
          rfl
        rw [hki_w, hiso]
        exact (hk_R_bnd i j).2
    · have hdet_eq : k_w.val.det = eR.symm k_R.val.det :=
        (RingHom.map_det eR.symm.toRingHom k_R.val).symm
      rw [hdet_eq, hiso]
      exact hk_R_det
    · have hg_eq : g_w = Matrix.GeneralLinearGroup.map eR.symm.toRingHom g_R := by
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        exact (eR.symm_apply_apply (g_w.val i j)).symm
      rw [hg_eq, hg_R, map_mul, map_mul]
      congr 2
      apply Units.ext
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        change eR.symm ((diagonalGL d_R_unit).val i i) = (diagonalGL a_w).val i i
        rw [coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        rfl
      · change eR.symm ((diagonalGL d_R_unit).val i j) = (diagonalGL a_w).val i j
        rw [coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_apply_ne _ hij,
          Matrix.diagonal_apply_ne _ hij, map_zero]
  · have hwc : w.IsComplex := not_isReal_iff_isComplex.mp hw
    let eC := Completion.ringEquivComplexOfIsComplex hwc
    let g_C : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.map eC.toRingHom g_w
    obtain ⟨u_C, d_C, k_C, hu_C, hk_C, hg_C⟩ := rclike_iwasawa_decomp g_C
    obtain ⟨hk_C_iso, hk_C_bnd, hk_C_det⟩ := rclike_unitary_props hk_C
    let u_w := Matrix.GeneralLinearGroup.map eC.symm.toRingHom u_C
    let k_w := Matrix.GeneralLinearGroup.map eC.symm.toRingHom k_C
    let d_C_unit : Fin n → ℂˣ := fun i ↦
      Units.mk0 (algebraMap ℝ ℂ ((d_C i : ℝ≥0) : ℝ))
        ((RingHom.injective (algebraMap ℝ ℂ)).ne_iff' (map_zero _) |>.mpr
          (NNReal.coe_ne_zero.mpr (d_C i).ne_zero))
    let a_w : Fin n → w.Completionˣ := fun i ↦ Units.map eC.symm.toMonoidHom (d_C_unit i)
    have hiso_fwd : ∀ z : w.Completion, ‖eC z‖ = ‖z‖ := fun z ↦ by
      simpa only [eC, Completion.ringEquivComplexOfIsComplex_apply, dist_zero_right, map_zero] using
        (Completion.isometry_extensionEmbedding w).dist_eq z 0
    have hiso : ∀ z : ℂ, ‖eC.symm z‖ = ‖z‖ := fun z ↦ by
      rw [← hiso_fwd (eC.symm z), eC.apply_symm_apply]
    refine ⟨u_w, a_w, k_w, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨hu_C1, hu_C2⟩ := (isUpperUnipotent_iff _).mp hu_C
      refine (isUpperUnipotent_iff _).mpr ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
      · change eC.symm (u_C.val i i) = 1
        rw [hu_C1 i, map_one]
      · change eC.symm (u_C.val i j) = 0
        rw [hu_C2 i j hji, map_zero]
    · intro y
      have hy_eq : ∀ j : Fin n, ‖(y ᵥ* k_w.val) j‖ = ‖((fun i ↦ eC (y i)) ᵥ* k_C.val) j‖ := by
        intro j
        rw [← hiso_fwd]
        congr 1
        change eC (∑ i, y i * eC.symm (k_C.val i j)) = ∑ i, eC (y i) * k_C.val i j
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, RingEquiv.apply_symm_apply]
      simp_rw [hy_eq, ← hiso_fwd (y _)]
      exact hk_C_iso (fun i ↦ eC (y i))
    · intro i j
      refine ⟨?_, ?_⟩
      · change ‖eC.symm (k_C.val i j)‖ ≤ 1
        rw [hiso]
        exact (hk_C_bnd i j).1
      · have hki_w : (k_w⁻¹).val i j = eC.symm ((k_C⁻¹).val i j) := by
          rw [← map_inv]
          rfl
        rw [hki_w, hiso]
        exact (hk_C_bnd i j).2
    · have hdet_eq : k_w.val.det = eC.symm k_C.val.det :=
        (RingHom.map_det eC.symm.toRingHom k_C.val).symm
      rw [hdet_eq, hiso]
      exact hk_C_det
    · have hg_eq : g_w = Matrix.GeneralLinearGroup.map eC.symm.toRingHom g_C := by
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        exact (eC.symm_apply_apply (g_w.val i j)).symm
      rw [hg_eq, hg_C, map_mul, map_mul]
      congr 2
      apply Units.ext
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        change eC.symm ((diagonalGL d_C_unit).val i i) = (diagonalGL a_w).val i i
        rw [coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        rfl
      · change eC.symm ((diagonalGL d_C_unit).val i j) = (diagonalGL a_w).val i j
        rw [coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_apply_ne _ hij,
          Matrix.diagonal_apply_ne _ hij, map_zero]

/-- **Global Adelic Iwasawa Decomposition**: every $g \in \mathrm{GL}_n(\mathbb{A}_F)$ decomposes
as $g = u\,\mathrm{diag}(a)\,k$ with $u \in U_n(\mathbb{A}_F)$ upper unipotent,
$a : \mathrm{Fin}\,n \to \mathbb{A}_F^\times$, and $k \in K_{\max}(F, n)$. -/
theorem exists_global_iwasawa {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    ∃ (u : GL (Fin n) (AdeleRing (𝓞 F) F)) (a : Fin n → IdeleGroup (𝓞 F) F)
      (k : GL (Fin n) (AdeleRing (𝓞 F) F)),
      IsUpperUnipotent u ∧
      IsMaxCompactAdelicGL k ∧
      g = u * diagonalGL a * k := by
  let g_w : ∀ w : InfinitePlace F, GL (Fin n) w.Completion :=
    fun w ↦ Matrix.GeneralLinearGroup.map
      ((Pi.evalRingHom _ w).comp (RingHom.fst (InfiniteAdeleRing F) _)) g
  choose u_w a_w k_w hu_w hk_norm hk_bnd hk_det hg_w using fun w ↦ arch_place_iwasawa w (g_w w)
  have hg_int_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      adicComponentGL n v g ∈ localHyperspecialSubgroup F n v := by
    have hval_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
        ∀ i j : Fin n, Valued.v ((adicComponentGL n v g).val i j) ≤ 1 := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      filter_upwards [((g.val i j).2).2] with v hv
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp hv
    have hinv_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
        ∀ i j : Fin n, Valued.v ((adicComponentGL n v g⁻¹).val i j) ≤ 1 := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      filter_upwards [(((g⁻¹).val i j).2).2] with v hv
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp hv
    filter_upwards [hval_ev, hinv_ev] with v hv1 hv2
    rw [mem_localHyperspecialSubgroup_iff]
    refine ⟨hv1, le_antisymm ?_ ?_⟩
    · exact valued_det_le_one_of_entries v _ hv1
    · have hdet_inv : Valued.v ((adicComponentGL n v g⁻¹).val.det) ≤ 1 :=
        valued_det_le_one_of_entries v _ hv2
      have hmul1 : (adicComponentGL n v g).val.det * (adicComponentGL n v g⁻¹).val.det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, Matrix.det_one]
      have hval_mul : Valued.v ((adicComponentGL n v g).val.det) *
          Valued.v ((adicComponentGL n v g⁻¹).val.det) = 1 := by
        rw [← map_mul, hmul1, map_one]
      calc (1 : WithZero (Multiplicative ℤ))
          = Valued.v ((adicComponentGL n v g).val.det) *
              Valued.v ((adicComponentGL n v g⁻¹).val.det) := hval_mul.symm
        _ ≤ Valued.v ((adicComponentGL n v g).val.det) * 1 := mul_le_mul_right hdet_inv _
        _ = Valued.v ((adicComponentGL n v g).val.det) := mul_one _
  let S_ram := (Filter.eventually_cofinite.mp hg_int_ev).toFinset
  choose ϖ_v hϖ_v using
    fun v : HeightOneSpectrum (𝓞 F) ↦ exists_uniformizer_adicCompletion (F := F) v
  have hloc_iw : ∀ v : HeightOneSpectrum (𝓞 F),
      ∃ (u_v : GL (Fin n) (v.adicCompletion F)) (a_v : Fin n → (v.adicCompletion F)ˣ)
        (k_v : GL (Fin n) (v.adicCompletion F)),
        IsUpperUnipotent u_v ∧ k_v ∈ localHyperspecialSubgroup F n v ∧
        adicComponentGL n v g = u_v * diagonalGL a_v * k_v ∧
        (v ∉ S_ram → u_v = 1 ∧ a_v = 1 ∧ k_v = adicComponentGL n v g) := by
    intro v
    by_cases hv : v ∈ S_ram
    · obtain ⟨u_v, lam_v, k_v, hu_v, hk_v, hgv⟩ :=
        (local_iwasawa_decomp v (hϖ_v v) (adicComponentGL n v g)).1
      have hcd : coweightDiag (ϖ_v v) lam_v = diagonalGL (fun i ↦ ϖ_v v ^ lam_v i) :=
        Units.ext (by rw [coe_coweightDiag, coe_diagonalGL])
      rw [hcd] at hgv
      refine ⟨u_v, fun i ↦ ϖ_v v ^ lam_v i, k_v, hu_v, hk_v, hgv, fun hnot ↦ absurd hv hnot⟩
    · have hmem : adicComponentGL n v g ∈ localHyperspecialSubgroup F n v := by
        by_contra hnot
        exact hv ((Set.Finite.mem_toFinset _).mpr hnot)
      refine ⟨1, 1, adicComponentGL n v g, isUpperUnipotent_one, hmem, ?_,
        fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
      have hd1 : diagonalGL (1 : Fin n → (v.adicCompletion F)ˣ) = 1 := by
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [hd1, one_mul, one_mul]
  choose u_v a_v k_v hu_v hk_v hg_v hout_v using hloc_iw
  let mkFinMat : (M : ∀ v : HeightOneSpectrum (𝓞 F), Matrix (Fin n) (Fin n) (v.adicCompletion F)) →
      (∀ᶠ v in Filter.cofinite, ∀ i j : Fin n, Valued.v (M v i j) ≤ 1) →
      Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
    fun M hM i j ↦ ⟨fun v ↦ M v i j, by
      filter_upwards [hM] with v hv
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr (hv i j)⟩
  have hS_compl : (S_ram : Set (HeightOneSpectrum (𝓞 F)))ᶜ ∈ Filter.cofinite := by
    rw [Filter.mem_cofinite, compl_compl]
    exact S_ram.finite_toSet
  have hu_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ i j : Fin n, Valued.v ((u_v v).val i j) ≤ 1 := by
    filter_upwards [hS_compl] with v hv i j
    rw [(hout_v v (fun hm ↦ hv (Finset.mem_coe.mpr hm))).1, Units.val_one]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  have hui_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ i j : Fin n, Valued.v (((u_v v)⁻¹).val i j) ≤ 1 := by
    filter_upwards [hS_compl] with v hv i j
    rw [(hout_v v (fun hm ↦ hv (Finset.mem_coe.mpr hm))).1, inv_one, Units.val_one]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  let u_val : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    Matrix.of fun i j ↦ (fun w ↦ (u_w w).val i j, mkFinMat (fun v ↦ (u_v v).val) hu_ev i j)
  let u_inv : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    Matrix.of fun i j ↦
      (fun w ↦ ((u_w w)⁻¹).val i j, mkFinMat (fun v ↦ ((u_v v)⁻¹).val) hui_ev i j)
  let u : GL (Fin n) (AdeleRing (𝓞 F) F) :=
    { val := u_val
      inv := u_inv
      val_inv := by
        refine Matrix.ext fun i j ↦
          Prod.ext (funext fun w ↦ ?_) (FiniteAdeleRing.ext F fun v ↦ ?_)
        · have hm := congrFun (congrFun (archCoordMatI_mul w u_val u_inv) i) j
          have h1 := congrFun (congrFun (archCoordMatI_one w n) i) j
          have heq : archCoordMatI w u_val * archCoordMatI w u_inv = 1 := (u_w w).val_inv
          exact hm.trans ((congrFun (congrFun heq i) j).trans h1.symm)
        · have hm := congrFun (congrFun (finCoordMatI_mul v u_val u_inv) i) j
          have h1 := congrFun (congrFun (finCoordMatI_one v n) i) j
          have heq : finCoordMatI v u_val * finCoordMatI v u_inv = 1 := (u_v v).val_inv
          exact hm.trans ((congrFun (congrFun heq i) j).trans h1.symm)
      inv_val := by
        refine Matrix.ext fun i j ↦
          Prod.ext (funext fun w ↦ ?_) (FiniteAdeleRing.ext F fun v ↦ ?_)
        · have hm := congrFun (congrFun (archCoordMatI_mul w u_inv u_val) i) j
          have h1 := congrFun (congrFun (archCoordMatI_one w n) i) j
          have heq : archCoordMatI w u_inv * archCoordMatI w u_val = 1 := (u_w w).inv_val
          exact hm.trans ((congrFun (congrFun heq i) j).trans h1.symm)
        · have hm := congrFun (congrFun (finCoordMatI_mul v u_inv u_val) i) j
          have h1 := congrFun (congrFun (finCoordMatI_one v n) i) j
          have heq : finCoordMatI v u_inv * finCoordMatI v u_val = 1 := (u_v v).inv_val
          exact hm.trans ((congrFun (congrFun heq i) j).trans h1.symm) }
  have hk_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ i j : Fin n, Valued.v ((k_v v).val i j) ≤ 1 :=
    Filter.Eventually.of_forall fun v i j ↦
      ((mem_localHyperspecialSubgroup_iff _).mp (hk_v v)).1 i j
  have hki_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ i j : Fin n, Valued.v (((k_v v)⁻¹).val i j) ≤ 1 :=
    Filter.Eventually.of_forall fun v i j ↦
      ((mem_localHyperspecialSubgroup_iff _).mp (Subgroup.inv_mem _ (hk_v v))).1 i j
  let k_val : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    Matrix.of fun i j ↦ (fun w ↦ (k_w w).val i j, mkFinMat (fun v ↦ (k_v v).val) hk_ev i j)
  let k_inv : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    Matrix.of fun i j ↦
      (fun w ↦ ((k_w w)⁻¹).val i j, mkFinMat (fun v ↦ ((k_v v)⁻¹).val) hki_ev i j)
  let k : GL (Fin n) (AdeleRing (𝓞 F) F) :=
    { val := k_val
      inv := k_inv
      val_inv := by
        refine Matrix.ext fun i j ↦
          Prod.ext (funext fun w ↦ ?_) (FiniteAdeleRing.ext F fun v ↦ ?_)
        · have hm := congrFun (congrFun (archCoordMatI_mul w k_val k_inv) i) j
          have h1 := congrFun (congrFun (archCoordMatI_one w n) i) j
          have heq : archCoordMatI w k_val * archCoordMatI w k_inv = 1 := (k_w w).val_inv
          exact hm.trans ((congrFun (congrFun heq i) j).trans h1.symm)
        · have hm := congrFun (congrFun (finCoordMatI_mul v k_val k_inv) i) j
          have h1 := congrFun (congrFun (finCoordMatI_one v n) i) j
          have heq : finCoordMatI v k_val * finCoordMatI v k_inv = 1 := (k_v v).val_inv
          exact hm.trans ((congrFun (congrFun heq i) j).trans h1.symm)
      inv_val := by
        refine Matrix.ext fun i j ↦
          Prod.ext (funext fun w ↦ ?_) (FiniteAdeleRing.ext F fun v ↦ ?_)
        · have hm := congrFun (congrFun (archCoordMatI_mul w k_inv k_val) i) j
          have h1 := congrFun (congrFun (archCoordMatI_one w n) i) j
          have heq : archCoordMatI w k_inv * archCoordMatI w k_val = 1 := (k_w w).inv_val
          exact hm.trans ((congrFun (congrFun heq i) j).trans h1.symm)
        · have hm := congrFun (congrFun (finCoordMatI_mul v k_inv k_val) i) j
          have h1 := congrFun (congrFun (finCoordMatI_one v n) i) j
          have heq : finCoordMatI v k_inv * finCoordMatI v k_val = 1 := (k_v v).inv_val
          exact hm.trans ((congrFun (congrFun heq i) j).trans h1.symm) }
  have ha_ev : ∀ i : Fin n, ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      (a_v v i : v.adicCompletion F) ∈ v.adicCompletionIntegers F := fun i ↦ by
    filter_upwards [hS_compl] with v hv
    rw [(hout_v v (fun hm ↦ hv (Finset.mem_coe.mpr hm))).2.1, Pi.one_apply, Units.val_one]
    exact (v.adicCompletionIntegers F).one_mem
  have hai_ev : ∀ i : Fin n, ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ((a_v v i)⁻¹ : v.adicCompletion F) ∈ v.adicCompletionIntegers F := fun i ↦ by
    filter_upwards [hS_compl] with v hv
    rw [(hout_v v (fun hm ↦ hv (Finset.mem_coe.mpr hm))).2.1, Pi.one_apply, Units.val_one,
      inv_one]
    exact (v.adicCompletionIntegers F).one_mem
  let a : Fin n → IdeleGroup (𝓞 F) F := fun i ↦
    { val := (fun w ↦ (a_w w i : w.Completion), ⟨fun v ↦ (a_v v i : v.adicCompletion F), ha_ev i⟩)
      inv := (fun w ↦ ((a_w w i)⁻¹ : w.Completion),
        ⟨fun v ↦ ((a_v v i)⁻¹ : v.adicCompletion F), hai_ev i⟩)
      val_inv := Prod.ext
        (funext fun w ↦ by
          change (a_w w i : w.Completion) * ((a_w w i)⁻¹ : w.Completion) = 1
          exact mul_inv_cancel₀ (a_w w i).ne_zero)
        (FiniteAdeleRing.ext F fun v ↦ by
          change (a_v v i : v.adicCompletion F) * ((a_v v i)⁻¹ : v.adicCompletion F) = 1
          exact mul_inv_cancel₀ (a_v v i).ne_zero)
      inv_val := Prod.ext
        (funext fun w ↦ by
          change ((a_w w i)⁻¹ : w.Completion) * (a_w w i : w.Completion) = 1
          exact inv_mul_cancel₀ (a_w w i).ne_zero)
        (FiniteAdeleRing.ext F fun v ↦ by
          change ((a_v v i)⁻¹ : v.adicCompletion F) * (a_v v i : v.adicCompletion F) = 1
          exact inv_mul_cancel₀ (a_v v i).ne_zero) }
  refine ⟨u, a, k, ?_, ?_, ?_⟩
  · refine (isUpperUnipotent_iff _).mpr
      ⟨fun i ↦ Prod.ext (funext fun w ↦ ((isUpperUnipotent_iff _).mp (hu_w w)).1 i)
        (FiniteAdeleRing.ext F fun v ↦ ((isUpperUnipotent_iff _).mp (hu_v v)).1 i),
       fun i j hji ↦ Prod.ext (funext fun w ↦ ((isUpperUnipotent_iff _).mp (hu_w w)).2 i j hji)
        (FiniteAdeleRing.ext F fun v ↦ ((isUpperUnipotent_iff _).mp (hu_v v)).2 i j hji)⟩
  · refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
    · refine ⟨fun y ↦ hk_norm w y, fun i j ↦ hk_bnd w i j, ?_⟩
      change ‖(archCoordMatI w k.val).det‖ = 1
      exact hk_det w
    · have hkv_eq : adicComponentGL n v k = k_v v := by
        apply Units.ext
        rfl
      rw [hkv_eq]
      exact hk_v v
  · apply Units.ext
    refine Matrix.ext fun i j ↦
      Prod.ext (funext fun w ↦ ?_) (FiniteAdeleRing.ext F fun v ↦ ?_)
    · have hmat : archCoordMatI w g.val = archCoordMatI w (u * diagonalGL a * k).val := by
        have hg_eq : archCoordMatI w g.val = (g_w w).val := rfl
        have hu_eq : archCoordMatI w u.val = (u_w w).val := rfl
        have hk_eq : archCoordMatI w k.val = (k_w w).val := rfl
        have hd_eq : archCoordMatI w (diagonalGL a).val = (diagonalGL (a_w w)).val := by
          refine Matrix.ext fun a₁ b₁ ↦ ?_
          by_cases hab : a₁ = b₁
          · subst hab
            rw [coe_diagonalGL, coe_diagonalGL]
            dsimp only [archCoordMatI]
            simp only [Matrix.of_apply, Matrix.diagonal_apply_eq]
            rfl
          · have h0w : ((0 : AdeleRing (𝓞 F) F).1 w) = 0 := rfl
            rw [coe_diagonalGL, coe_diagonalGL]
            dsimp only [archCoordMatI]
            simp only [Matrix.of_apply, Matrix.diagonal_apply_ne _ hab, h0w]
        change archCoordMatI w g.val = archCoordMatI w (u.val * (diagonalGL a).val * k.val)
        rw [hg_eq, archCoordMatI_mul, archCoordMatI_mul, hu_eq, hd_eq, hk_eq]
        exact congrArg Units.val (hg_w w)
      exact congrFun (congrFun hmat i) j
    · have hmat : finCoordMatI v g.val = finCoordMatI v (u * diagonalGL a * k).val := by
        have hg_eq : finCoordMatI v g.val = (adicComponentGL n v g).val := rfl
        have hu_eq : finCoordMatI v u.val = (u_v v).val := rfl
        have hk_eq : finCoordMatI v k.val = (k_v v).val := rfl
        have hd_eq : finCoordMatI v (diagonalGL a).val = (diagonalGL (a_v v)).val := by
          refine Matrix.ext fun a₁ b₁ ↦ ?_
          by_cases hab : a₁ = b₁
          · subst hab
            rw [coe_diagonalGL, coe_diagonalGL]
            dsimp only [finCoordMatI]
            simp only [Matrix.of_apply, Matrix.diagonal_apply_eq]
            rfl
          · have h0v : ((0 : AdeleRing (𝓞 F) F).2 v) = 0 := rfl
            rw [coe_diagonalGL, coe_diagonalGL]
            dsimp only [finCoordMatI]
            simp only [Matrix.of_apply, Matrix.diagonal_apply_ne _ hab, h0v]
        change finCoordMatI v g.val = finCoordMatI v (u.val * (diagonalGL a).val * k.val)
        rw [hg_eq, finCoordMatI_mul, finCoordMatI_mul, hu_eq, hd_eq, hk_eq]
        exact congrArg Units.val (hg_v v)
      exact congrFun (congrFun hmat i) j

/-- Bottom-row adelic row height in global Iwasawa coordinates:
$H_{u\,\mathrm{diag}(a)\,k}(e_{m + 1}) = \|a_{m + 1}\|_{\mathbb{A}_F}$. -/
theorem adelicRowHeight_bottom_iwasawa {F : Type*} [Field F] [NumberField F] {m : ℕ}
    {u k : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F)} {a : Fin (m + 1) → IdeleGroup (𝓞 F) F}
    (hu : IsUpperUnipotent u) (hk : IsMaxCompactAdelicGL k) :
    adelicRowHeight (u * diagonalGL a * k) (Pi.single (M := fun _ ↦ F) (Fin.last m) 1) =
      ((ideleNorm (a (Fin.last m)) : ℝ≥0) : ℝ) := by
  rw [adelicRowHeight_mul_maxCompact _ hk]
  exact adelicRowHeight_upperUnipotent_diag_bottom hu a

/-- Transitivity of right $\mathrm{GL}_{m + 1}(F)$-multiplication on nonzero row vectors
$\xi \in F^{m + 1} \setminus \{0\}$ starting from $e_{m + 1}$. -/
theorem exists_rationalGL_bottom_row {F : Type*} [Field F] {m : ℕ}
    {ξ : Fin (m + 1) → F} (hξ : ξ ≠ 0) :
    ∃ γ : GL (Fin (m + 1)) F,
      Pi.single (M := fun _ ↦ F) (Fin.last m) 1 ᵥ* γ.val = ξ := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin (m + 1), ξ j ≠ 0 := Function.ne_iff.mp hξ
  let σ := Equiv.swap j₀ (Fin.last m)
  let ξ_sw : Fin (m + 1) → F := fun j ↦ ξ (σ j)
  have hlast_ne : ξ_sw (Fin.last m) ≠ 0 := by
    dsimp only [ξ_sw, σ]
    rw [Equiv.swap_apply_right]
    exact hj₀
  let N_sh : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    Matrix.of fun i j ↦
      if i = Fin.last m ∧ j ≠ Fin.last m then ξ_sw j * (ξ_sw (Fin.last m))⁻¹ else 0
  have hN_sq : N_sh * N_sh = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l = Fin.last m
    · subst hl
      simp [N_sh]
    · simp [N_sh, hl]
  let u_sh : GL (Fin (m + 1)) F :=
    { val := 1 + N_sh
      inv := 1 - N_sh
      val_inv := by
        calc (1 + N_sh) * (1 - N_sh) = 1 - N_sh * N_sh := by noncomm_ring
          _ = 1 := by rw [hN_sq, sub_zero]
      inv_val := by
        calc (1 - N_sh) * (1 + N_sh) = 1 - N_sh * N_sh := by noncomm_ring
          _ = 1 := by rw [hN_sq, sub_zero] }
  let d_sc : GL (Fin (m + 1)) F :=
    diagonalGL (fun i ↦ if i = Fin.last m then Units.mk0 (ξ_sw (Fin.last m)) hlast_ne else 1)
  let P_mat : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    Matrix.of fun i j ↦ if σ i = j then (1 : F) else 0
  have hP_sq : P_mat * P_mat = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ i)
      (fun l _ hl ↦ by simp [P_mat, Ne.symm hl])
      (fun h ↦ absurd (Finset.mem_univ (σ i)) h)]
    by_cases hij : i = j
    · subst hij
      simp [P_mat, σ]
    · have hne : σ (σ i) ≠ j := by simpa [σ] using hij
      simp [P_mat, hne, Matrix.one_apply_ne hij]
  let perm_mat : GL (Fin (m + 1)) F :=
    { val := P_mat
      inv := P_mat
      val_inv := hP_sq
      inv_val := hP_sq }
  refine ⟨d_sc * u_sh * perm_mat, ?_⟩
  funext j
  rw [Units.val_mul, Units.val_mul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  have h1 : Pi.single (M := fun _ ↦ F) (Fin.last m) (1 : F) ᵥ* d_sc.val =
      Pi.single (M := fun _ ↦ F) (Fin.last m) (ξ_sw (Fin.last m)) := by
    funext l
    rw [Matrix.single_vecMul]
    by_cases hl : l = Fin.last m
    · subst hl
      simp [d_sc, coe_diagonalGL]
    · dsimp only [d_sc]
      rw [coe_diagonalGL, one_smul, Matrix.row_apply, Matrix.diagonal_apply_ne _ (Ne.symm hl),
        Pi.single_eq_of_ne (M := fun _ ↦ F) hl]
  have h2 : Pi.single (M := fun _ ↦ F) (Fin.last m) (ξ_sw (Fin.last m)) ᵥ* u_sh.val = ξ_sw := by
    funext l
    rw [Matrix.single_vecMul]
    change ξ_sw (Fin.last m) * ((1 + N_sh) (Fin.last m) l) = ξ_sw l
    by_cases hl : l = Fin.last m
    · subst hl
      simp [N_sh]
    · simp [N_sh, hl, Matrix.one_apply_ne (Ne.symm hl), mul_comm (ξ_sw l),
        mul_inv_cancel_left₀ hlast_ne]
  rw [h1, h2]
  change (∑ i : Fin (m + 1), ξ_sw i * P_mat i j) = ξ j
  rw [Finset.sum_eq_single (σ j)
    (fun i _ hi ↦ by
      have hne : σ i ≠ j := fun h ↦ hi (by simpa [σ] using congrArg σ h)
      simp [P_mat, hne])
    (fun h ↦ absurd (Finset.mem_univ (σ j)) h)]
  have hσj : σ (σ j) = j := Equiv.swap_apply_self j₀ (Fin.last m) j
  simp [P_mat, ξ_sw, σ, hσj]

end GlobalIwasawa

end AutomorphicForm.RankinSelberg
end PaperLib
