/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SymplecticStiefel.Metric
public import PaperLib.Optimization.FirstOrder.NonmonotoneGradient.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Symplectic Stiefel Retractions: Cayley, Sherman--Morrison--Woodbury, and Quasi-Geodesic Maps

This module develops local and global first-order retractions on the real symplectic Stiefel
manifold `Matrix.symplecticStiefel m l ℝ` and its `Fin`-indexed counterpart
`PaperLib.Matrix.spStiefelFinSet n k` in `namespace PaperLib.Matrix`, connecting directly to
`PaperLib.Optimization.IsLocalRetractionOn` from
`PaperLib.Optimization.FirstOrder.NonmonotoneGradient.Basic`.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.spCayleyG`, `PaperLib.Matrix.spCayleyS`, `PaperLib.Matrix.spCayleyDom`,
  `PaperLib.Matrix.spCayleyRetract`: symplectic Cayley generator, domain, and local retraction.
* `PaperLib.Matrix.spCayleySMWU`, `PaperLib.Matrix.spCayleySMWV`, `PaperLib.Matrix.spCayleyH`,
  `PaperLib.Matrix.spCayleyK`: `4m × 4m` Sherman--Morrison--Woodbury and `2m × 2m`
  Bendokat--Zimmermann reduced factors.
* `PaperLib.Matrix.spQGeoBlock`, `PaperLib.Matrix.spQGeoRetract`: Hamiltonian block generator and
  global quasi-geodesic retraction.
* `PaperLib.Matrix.spTangentFinSubspace`, `PaperLib.Matrix.spCayleyDomFin`,
  `PaperLib.Matrix.spCayleyRetractFin`, `PaperLib.Matrix.spQGeoRetractFin`: `Fin`-indexed
  counterparts on `PaperLib.Matrix.spStiefelFinSet n k`.

## Main results

* **Cayley retraction**: `PaperLib.Matrix.spCayleyTransform_mem_symplecticGroup`,
  `PaperLib.Matrix.symplecticGroup_mul_mem_symplecticStiefel`, `PaperLib.Matrix.isSymm_spCayleyS`,
  `PaperLib.Matrix.spCayleyS_mul_stdSymplecticJ_mul_eq_spCanonicalProj`,
  `PaperLib.Matrix.isOpen_spCayleyDom`, `PaperLib.Matrix.spCayleyRetract_zero`,
  `PaperLib.Matrix.spCayleyRetract_mem_symplecticStiefel`,
  `PaperLib.Matrix.contDiffOn_spCayleyRetract`, `PaperLib.Matrix.hasDerivAt_spCayleyRetract`,
  `PaperLib.Matrix.isLocalRetractionOn_spCayleyRetract`.
* **Low-rank and `2m × 2m` Cayley factorizations**:
  `PaperLib.Matrix.spCayleySMWU_mul_spCayleySMWV`,
  `PaperLib.Matrix.isUnit_one_sub_half_spCayleySMW_iff_mem_spCayleyDom`,
  `PaperLib.Matrix.spCayley_eq_smw`, `PaperLib.Matrix.det_spCayley_eq_det_spCayleyK`,
  `PaperLib.Matrix.isUnit_spCayleyK_iff_mem_spCayleyDom`,
  `PaperLib.Matrix.spCayleyRetract_eq_bendZ`.
* **Quasi-geodesic retraction**: `PaperLib.Matrix.exp_mem_symplecticGroup_of_hamiltonian`,
  `PaperLib.Matrix.spQGeoRetract_zero`, `PaperLib.Matrix.spQGeoRetract_smul`,
  `PaperLib.Matrix.spQGeoRetract_mem_symplecticStiefel`,
  `PaperLib.Matrix.contDiff_spQGeoRetract`, `PaperLib.Matrix.hasDerivAt_spQGeoRetract`,
  `PaperLib.Matrix.isLocalRetractionOn_spQGeoRetract`.
* **`Fin`-indexed counterparts**:
  `PaperLib.Matrix.isLocalRetractionOn_spCayleyRetractFin`,
  `PaperLib.Matrix.isLocalRetractionOn_spQGeoRetractFin`.

## References

* Bin Gao, Nguyen Thanh Son, Pierre-Antoine Absil, and Tatjana Stykel,
  *Riemannian Optimization on the Symplectic Stiefel Manifold*, SIAM Journal on Optimization
  (2021), `doi:10.1137/20m1348522`.
* Zaiwen Wen and Wotao Yin, *A feasible method for optimization with orthogonality constraints*,
  Mathematical Programming (2013), `doi:10.1007/s10107-012-0584-1`.
* Maurice A. de Gosson and Franz Luef, *Metaplectic group, symplectic Cayley transform, and
  fractional Fourier transforms*, Journal of Mathematical Analysis and Applications (2014),
  `doi:10.1016/j.jmaa.2014.03.013`.
* Ernst Hairer, Christian Lubich, and Gerhard Wanner, *Geometric Numerical Integration*,
  Springer (2006), `doi:10.1007/3-540-30666-8`.
* Maurice A. de Gosson, *Symplectic Geometry and Quantum Mechanics*, Birkhäuser (2006),
  `doi:10.1007/3-7643-7575-2`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 0. Internal Matrix Calculus, Exponential, and SMW Helpers -/

section InternalHelpers
private lemma mul_inv_and_inv_mul_of_isUnit {p R : Type*} [Fintype p] [DecidableEq p] [CommRing R]
    {A : Matrix p p R} (hA : IsUnit A) : A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 :=
  let hd := (Matrix.isUnit_iff_isUnit_det A).mp hA; ⟨mul_nonsing_inv A hd, nonsing_inv_mul A hd⟩

section FrobeniusHelpers
open scoped Matrix.Norms.Frobenius
private noncomputable def matrixEntriesCLE (p q : Type*) [Fintype p] [Fintype q] :
    (p → q → ℝ) ≃L[ℝ] Matrix p q ℝ :=
  (Matrix.ofLinearEquiv ℝ : (p → q → ℝ) ≃ₗ[ℝ] Matrix p q ℝ).toContinuousLinearEquiv
variable {E p q s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype p] [Fintype q] [Fintype s] {z : E} {r : WithTop ℕ∞}
private lemma contDiffAt_matrix_of_entries {F : E → Matrix p q ℝ}
    (hF : ∀ i j, ContDiffAt ℝ r (fun x ↦ F x i j) z) : ContDiffAt ℝ r F z :=
  (matrixEntriesCLE p q).contDiff.contDiffAt.comp z
    (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hF i j)

private lemma contDiffAt_entry_of_matrix {F : E → Matrix p q ℝ}
    (hF : ContDiffAt ℝ r F z) (i : p) (j : q) : ContDiffAt ℝ r (fun x ↦ F x i j) z :=
  (contDiffAt_pi.mp ((contDiffAt_pi.mp
    ((matrixEntriesCLE p q).symm.contDiff.contDiffAt.comp z hF)) i)) j

private lemma contDiffAt_matrix_add {F G : E → Matrix p q ℝ}
    (hF : ContDiffAt ℝ r F z) (hG : ContDiffAt ℝ r G z) : ContDiffAt ℝ r (fun x ↦ F x + G x) z :=
  contDiffAt_matrix_of_entries fun i j ↦
    (contDiffAt_entry_of_matrix hF i j).add (contDiffAt_entry_of_matrix hG i j)

private lemma contDiffAt_matrix_sub {F G : E → Matrix p q ℝ}
    (hF : ContDiffAt ℝ r F z) (hG : ContDiffAt ℝ r G z) : ContDiffAt ℝ r (fun x ↦ F x - G x) z :=
  contDiffAt_matrix_of_entries fun i j ↦
    (contDiffAt_entry_of_matrix hF i j).sub (contDiffAt_entry_of_matrix hG i j)

private lemma contDiffAt_matrix_const_smul (c : ℝ) {F : E → Matrix p q ℝ}
    (hF : ContDiffAt ℝ r F z) : ContDiffAt ℝ r (fun x ↦ c • F x) z :=
  contDiffAt_matrix_of_entries fun i j ↦ (contDiffAt_entry_of_matrix hF i j).const_smul c

private lemma contDiffAt_matrix_mul {F : E → Matrix p q ℝ} {G : E → Matrix q s ℝ}
    (hF : ContDiffAt ℝ r F z) (hG : ContDiffAt ℝ r G z) : ContDiffAt ℝ r (fun x ↦ F x * G x) z :=
  contDiffAt_matrix_of_entries fun i k ↦ by
    simp only [Matrix.mul_apply]; exact ContDiffAt.sum fun j _ ↦
      (contDiffAt_entry_of_matrix hF i j).mul (contDiffAt_entry_of_matrix hG j k)

private lemma contDiffAt_matrix_transpose {F : E → Matrix p q ℝ}
    (hF : ContDiffAt ℝ r F z) : ContDiffAt ℝ r (fun x ↦ (F x)ᵀ) z :=
  contDiffAt_matrix_of_entries fun i j ↦ contDiffAt_entry_of_matrix hF j i

private lemma contDiffAt_finset_prod_real {ι : Type*} (u : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ k ∈ u, ContDiffAt ℝ r (f k) z) : ContDiffAt ℝ r (fun x ↦ ∏ k ∈ u, f k x) z := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
  | insert a u ha ih =>
    rw [show (fun x ↦ ∏ k ∈ insert a u, f k x) = fun x ↦ f a x * ∏ k ∈ u, f k x by
      ext x; exact Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma contDiffAt_matrix_det [DecidableEq p] {M : E → Matrix p p ℝ}
    (hM : ContDiffAt ℝ r M z) : ContDiffAt ℝ r (fun x ↦ (M x).det) z := by
  classical
  rw [show (fun x ↦ (M x).det) = fun x ↦ ∑ σ : Equiv.Perm p,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : p, M x (σ k) k by ext x; simp [Matrix.det_apply']]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul <|
    contDiffAt_finset_prod_real Finset.univ fun k _ ↦ contDiffAt_entry_of_matrix hM (σ k) k

private lemma contDiffAt_matrix_inv [DecidableEq p] {M : E → Matrix p p ℝ}
    (hM : ContDiffAt ℝ r M z) (hU : IsUnit (M z)) : ContDiffAt ℝ r (fun x ↦ (M x)⁻¹) z := by
  classical
  have hadj : ∀ i j : p, ContDiffAt ℝ r (fun x ↦ (M x).adjugate i j) z := fun i j ↦ by
    rw [show (fun x ↦ (M x).adjugate i j) =
      fun x ↦ (Matrix.updateRow (M x) j (Pi.single i 1)).det by ext x; rw [Matrix.adjugate_apply]]
    refine contDiffAt_matrix_det (contDiffAt_matrix_of_entries fun a b ↦ ?_)
    by_cases h : a = j <;> simp only [Matrix.updateRow_apply, h, ↓reduceIte]
    exacts [contDiffAt_const, contDiffAt_entry_of_matrix hM a b]
  have hdet_ne : (M z).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  refine contDiffAt_matrix_of_entries fun i j ↦ ?_
  rw [show (fun x ↦ (M x)⁻¹ i j) = fun x ↦ (M x).det⁻¹ * (M x).adjugate i j by
    ext x; simp [Matrix.inv_def]]
  exact ((contDiffAt_matrix_det hM).inv hdet_ne).mul (hadj i j)

omit [Fintype p] [Fintype q] in
private lemma hasDerivAt_matrix_of_entries [Finite p] [Finite q]
    {γ : ℝ → Matrix p q ℝ} {V : Matrix p q ℝ} {t₀ : ℝ}
    (h : ∀ i j, HasDerivAt (fun t ↦ γ t i j) (V i j) t₀) : HasDerivAt γ V t₀ := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  let L : ℝ →L[ℝ] (p → q → ℝ) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V i j)
  have h1 : HasFDerivAt (fun t i j ↦ γ t i j) L t₀ :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (h i j).hasFDerivAt
  have hL1 : L 1 = fun i j ↦ V i j := by ext i j; simp [L]
  exact (((matrixEntriesCLE p q).hasFDerivAt.comp t₀ h1).hasDerivAt).congr_deriv
    (by rw [ContinuousLinearMap.comp_apply, hL1]; rfl)
end FrobeniusHelpers

private lemma hasDerivAt_real_add {f g : ℝ → ℝ} {f' g' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ f t + g t) (f' + g') t₀ := hf.add hg

private lemma hasDerivAt_real_mul {f g : ℝ → ℝ} {f' g' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ f t * g t) (f' * g t₀ + f t₀ * g') t₀ := hf.mul hg

private lemma hasDerivAt_matrix_mul_entry {p q s : Type*} [Fintype q]
    {F : ℝ → Matrix p q ℝ} {G : ℝ → Matrix q s ℝ} {F' : Matrix p q ℝ} {G' : Matrix q s ℝ}
    {t₀ : ℝ} (hF : ∀ i k, HasDerivAt (fun t ↦ F t i k) (F' i k) t₀)
    (hG : ∀ k j, HasDerivAt (fun t ↦ G t k j) (G' k j) t₀) (i : p) (j : s) :
    HasDerivAt (fun t ↦ (F t * G t) i j) ((F' * G t₀ + F t₀ * G') i j) t₀ := by
  have htot := HasDerivAt.sum (u := Finset.univ) fun k _ ↦ hasDerivAt_real_mul (hF i k) (hG k j)
  rw [show (∑ k ∈ Finset.univ, fun t : ℝ ↦ F t i k * G t k j) = fun t ↦ (F t * G t) i j by
    ext t; simp [Matrix.mul_apply]] at htot
  exact htot.congr_deriv (by simp [Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_apply])

private lemma hasDerivAt_exp_smul_entry {q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix q q ℝ) (i j : q) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) i j) (A i j) 0 := by
  open scoped Matrix.Norms.Frobenius in
  let ev : Matrix q q ℝ →L[ℝ] ℝ := ((ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.proj i)).comp (matrixEntriesCLE q q).symm.toContinuousLinearMap
  open scoped Matrix.Norms.Frobenius in
  have hd : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) (NormedSpace.exp ((0 : ℝ) • A) * A)
      0 := hasDerivAt_exp_smul_const A (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at hd
  exact ev.hasFDerivAt.comp_hasDerivAt 0 hd

private lemma transpose_exp_mul_self_of_skew {p : Type*} [Fintype p] [DecidableEq p]
    {A M : Matrix p p ℝ} (h : Aᵀ * M + M * A = 0) :
    (NormedSpace.exp A)ᵀ * M * NormedSpace.exp A = M := by
  open scoped Matrix.Norms.Frobenius in
  have hsemi : SemiconjBy M A (-Aᵀ) := by
    rw [SemiconjBy, Matrix.neg_mul, eq_neg_iff_add_eq_zero, add_comm]; exact h
  open scoped Matrix.Norms.Frobenius in
  have hexp : NormedSpace.exp (- -Aᵀ) * M * NormedSpace.exp A = M :=
    hsemi.exp_neg_mul_mul_exp_eq_self
  rw [neg_neg] at hexp
  exact (congrArg (fun E ↦ E * M * NormedSpace.exp A) (Matrix.exp_transpose A)).symm.trans hexp

private lemma smw_isUnit_and_cayley {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (U : Matrix p q ℝ) (V : Matrix q p ℝ) :
    (IsUnit (1 - (1 / 2 : ℝ) • (V * U)) ↔ IsUnit (1 - (1 / 2 : ℝ) • (U * V))) ∧
      (IsUnit (1 - (1 / 2 : ℝ) • (U * V)) →
        (1 - (1 / 2 : ℝ) • (U * V))⁻¹ * (1 + (1 / 2 : ℝ) • (U * V)) =
          1 + U * (1 - (1 / 2 : ℝ) • (V * U))⁻¹ * V) := by
  have hdet : (1 - (1 / 2 : ℝ) • (V * U)).det = (1 - (1 / 2 : ℝ) • (U * V)).det := by
    rw [← Matrix.smul_mul, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul,
      Matrix.smul_mul]
  have hiff : IsUnit (1 - (1 / 2 : ℝ) • (V * U)) ↔ IsUnit (1 - (1 / 2 : ℝ) • (U * V)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hdet]
  refine ⟨hiff, fun hUV ↦ ?_⟩
  obtain ⟨hVU_r, _⟩ := mul_inv_and_inv_mul_of_isUnit (hiff.mpr hUV)
  obtain ⟨_, hUV_l⟩ := mul_inv_and_inv_mul_of_isUnit hUV
  have hmul : (1 - (1 / 2 : ℝ) • (U * V)) * (1 + U * (1 - (1 / 2 : ℝ) • (V * U))⁻¹ * V) =
      1 + (1 / 2 : ℝ) • (U * V) := by
    calc (1 - (1 / 2 : ℝ) • (U * V)) * (1 + U * (1 - (1 / 2 : ℝ) • (V * U))⁻¹ * V)
        = 1 - (1 / 2 : ℝ) • (U * V) +
            U * ((1 - (1 / 2 : ℝ) • (V * U)) * (1 - (1 / 2 : ℝ) • (V * U))⁻¹) * V := by
          simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
            Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = 1 + (1 / 2 : ℝ) • (U * V) := by rw [hVU_r, Matrix.mul_one]; ext i j; simp; ring
  calc (1 - (1 / 2 : ℝ) • (U * V))⁻¹ * (1 + (1 / 2 : ℝ) • (U * V))
      = (1 - (1 / 2 : ℝ) • (U * V))⁻¹ *
          ((1 - (1 / 2 : ℝ) • (U * V)) * (1 + U * (1 - (1 / 2 : ℝ) • (V * U))⁻¹ * V)) := by
        rw [hmul]
    _ = _ := by rw [← Matrix.mul_assoc, hUV_l, Matrix.one_mul]

private lemma isLocalRetractionOn_of_cle {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M₁ : Set E₁} {T₁ : E₁ → Submodule ℝ E₁} {dom₁ U₁ : Set (E₁ × E₁)} {R₁ : E₁ → E₁ → E₁}
    {M₂ : Set E₂} {T₂ : E₂ → Submodule ℝ E₂} {dom₂ U₂ : Set (E₂ × E₂)} {R₂ : E₂ → E₂ → E₂}
    (L : E₁ ≃L[ℝ] E₂) (hR₁ : PaperLib.Optimization.IsLocalRetractionOn M₁ T₁ dom₁ U₁ R₁)
    (hM : ∀ x, x ∈ M₂ ↔ L.symm x ∈ M₁) (hT : ∀ x z, z ∈ T₂ x ↔ L.symm z ∈ T₁ (L.symm x))
    (hdom : ∀ p, p ∈ dom₂ ↔ (L.symm p.1, L.symm p.2) ∈ dom₁)
    (hU : ∀ p, p ∈ U₂ ↔ (L.symm p.1, L.symm p.2) ∈ U₁)
    (hR : ∀ x z, R₂ x z = L (R₁ (L.symm x) (L.symm z))) :
    PaperLib.Optimization.IsLocalRetractionOn M₂ T₂ dom₂ U₂ R₂ := by
  let Ls := L.symm.toContinuousLinearMap; let LP : E₂ × E₂ →L[ℝ] E₁ × E₁ := Ls.prodMap Ls
  have hU_eq : U₂ = LP ⁻¹' U₁ := Set.ext hU; rw [PaperLib.Optimization.isLocalRetractionOn_iff]
  refine ⟨hU_eq ▸ hR₁.isOpen.preimage LP.continuous, fun p hp ↦ (hdom p).mpr
    (hR₁.subset_dom ((hU p).mp hp)), ?_, fun x hx ↦ ?_, fun x hx v hv hp ↦ ?_,
    fun x hx v hv ↦ ?_⟩
  · rw [show Function.uncurry R₂ = L ∘ Function.uncurry R₁ ∘ LP by ext ⟨x, z⟩; exact hR x z]
    exact L.contDiff.comp_contDiffOn (hR₁.contDiffOn.comp LP.contDiff.contDiffOn
      fun p hp ↦ (hU p).mp hp)
  · rw [hR, map_zero, hR₁.apply_zero ((hM x).mp hx), L.apply_symm_apply]
  · rw [hR, hM, L.symm_apply_apply]
    exact hR₁.mem_manifold ((hM x).mp hx) ((hT x v).mp hv) ((hdom (x, v)).mp hp)
  · rw [show (fun t : ℝ ↦ R₂ x (t • v)) =
        (L : E₁ → E₂) ∘ fun t : ℝ ↦ R₁ (L.symm x) (t • L.symm v) by
      ext t; simp [Function.comp_apply, hR, map_smul]]
    exact (L.hasFDerivAt.comp_hasDerivAt 0
      (hR₁.hasDerivAt ((hM x).mp hx) ((hT x v).mp hv))).congr_deriv (L.apply_symm_apply v)
end InternalHelpers

/-! ### 1. Symplectic Cayley Retraction -/

section CayleyTransform
variable {l : Type*} [DecidableEq l] [Fintype l]

/-- For any symmetric `2l × 2l` matrix `S` with
`IsUnit (1 - (1 / 2) • (S * stdSymplecticJ l ℝ))`, its symplectic Cayley transform belongs to
`Matrix.symplecticGroup l ℝ`. -/
theorem spCayleyTransform_mem_symplecticGroup {S : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hS : S.IsSymm)
    (hu : IsUnit (1 - (1 / 2 : ℝ) • (S * stdSymplecticJ l ℝ))) :
    (1 - (1 / 2 : ℝ) • (S * stdSymplecticJ l ℝ))⁻¹ *
      (1 + (1 / 2 : ℝ) • (S * stdSymplecticJ l ℝ)) ∈ symplecticGroup l ℝ := by
  have hBT : ((1 / 2 : ℝ) • (S * stdSymplecticJ l ℝ))ᵀ * stdSymplecticJ l ℝ =
      -(stdSymplecticJ l ℝ * ((1 / 2 : ℝ) • (S * stdSymplecticJ l ℝ))) := by
    simp only [transpose_smul, transpose_mul, transpose_stdSymplecticJ, hS.eq, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_assoc, smul_neg]
  generalize (1 / 2 : ℝ) • (S * stdSymplecticJ l ℝ) = B at hu hBT ⊢
  generalize hAn : 1 - B = A_neg at hu ⊢; generalize hAp : 1 + B = A_pos
  obtain ⟨hinv_r, hinv_l⟩ := mul_inv_and_inv_mul_of_isUnit hu
  have hcomm : A_neg * A_pos = A_pos * A_neg := by
    rw [← hAn, ← hAp]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one]; abel
  have hC_comm : A_neg⁻¹ * A_pos = A_pos * A_neg⁻¹ := by
    calc A_neg⁻¹ * A_pos = A_neg⁻¹ * (A_pos * (A_neg * A_neg⁻¹)) := by rw [hinv_r, Matrix.mul_one]
      _ = (A_neg⁻¹ * A_neg) * A_pos * A_neg⁻¹ := by
          rw [← Matrix.mul_assoc A_pos A_neg, ← hcomm]; simp only [Matrix.mul_assoc]
      _ = A_pos * A_neg⁻¹ := by rw [hinv_l, Matrix.one_mul]
  have hposT : A_posᵀ * stdSymplecticJ l ℝ = stdSymplecticJ l ℝ * A_neg := by
    rw [← hAp, ← hAn, transpose_add, transpose_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hBT, sub_eq_add_neg]
  have hnegT : stdSymplecticJ l ℝ * A_pos = A_negᵀ * stdSymplecticJ l ℝ := by
    rw [← hAp, ← hAn, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_one, hBT, sub_neg_eq_add]
  have hinvT : (A_neg⁻¹)ᵀ * A_negᵀ = 1 := by rw [← transpose_mul, hinv_r, transpose_one]
  rw [mem_symplecticGroup_iff_stdSymplecticJ']
  calc (A_neg⁻¹ * A_pos)ᵀ * stdSymplecticJ l ℝ * (A_neg⁻¹ * A_pos)
      = (A_neg⁻¹)ᵀ * (A_posᵀ * stdSymplecticJ l ℝ) * A_neg⁻¹ * A_pos := by
        nth_rw 1 [hC_comm]; rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (A_neg⁻¹)ᵀ * stdSymplecticJ l ℝ * (A_neg * A_neg⁻¹) * A_pos := by
        rw [hposT]; simp only [Matrix.mul_assoc]
    _ = ((A_neg⁻¹)ᵀ * A_negᵀ) * stdSymplecticJ l ℝ := by
        rw [hinv_r, Matrix.mul_one, Matrix.mul_assoc, hnegT, ← Matrix.mul_assoc]
    _ = stdSymplecticJ l ℝ := by rw [hinvT, Matrix.one_mul]

/-- Left action of `Matrix.symplecticGroup l ℝ` preserves `Matrix.symplecticStiefel m l ℝ`. -/
theorem symplecticGroup_mul_mem_symplecticStiefel {m : Type*} [DecidableEq m]
    {C : Matrix (l ⊕ l) (l ⊕ l) ℝ} {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hC : C ∈ symplecticGroup l ℝ) (hX : X ∈ symplecticStiefel m l ℝ) :
    C * X ∈ symplecticStiefel m l ℝ := by
  rw [mem_symplecticStiefel_iff, transpose_mul]
  calc Xᵀ * Cᵀ * stdSymplecticJ l ℝ * (C * X) =
        Xᵀ * (Cᵀ * stdSymplecticJ l ℝ * C) * X := by simp only [Matrix.mul_assoc]
    _ = stdSymplecticJ m ℝ := by
        rw [mem_symplecticGroup_iff_stdSymplecticJ'.mp hC, mem_symplecticStiefel_iff.mp hX]
end CayleyTransform

section CayleyRetraction
variable {l m : Type*} [DecidableEq l] [DecidableEq m] [Fintype l] [Fintype m]

/-- Auxiliary `2l × 2l` matrix
`1 - (1 / 2) • (X * stdSymplecticJ m ℝ * Xᵀ * (stdSymplecticJ l ℝ)ᵀ)`. -/
noncomputable def spCayleyG (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ :=
  1 - (1 / 2 : ℝ) • (X * stdSymplecticJ m ℝ * Xᵀ * (stdSymplecticJ l ℝ)ᵀ)

/-- Symmetric `2l × 2l` generator
`spCayleyG X * Y * (X * stdSymplecticJ m ℝ)ᵀ + X * stdSymplecticJ m ℝ * ...`. -/
noncomputable def spCayleyS (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ :=
  spCayleyG X * Y * (X * stdSymplecticJ m ℝ)ᵀ + X * stdSymplecticJ m ℝ * (spCayleyG X * Y)ᵀ

variable (l m) in
/-- Domain `{(X, Z) | IsUnit (1 - (1 / 2) • (spCayleyS X Z * stdSymplecticJ l ℝ))}` of the
Cayley map. -/
def spCayleyDom : Set (Matrix (l ⊕ l) (m ⊕ m) ℝ × Matrix (l ⊕ l) (m ⊕ m) ℝ) :=
  {p | IsUnit (1 - (1 / 2 : ℝ) • (spCayleyS p.1 p.2 * stdSymplecticJ l ℝ))}

/-- The **symplectic Cayley retraction** on `Matrix.symplecticStiefel m l ℝ`. -/
noncomputable def spCayleyRetract (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) : Matrix (l ⊕ l) (m ⊕ m) ℝ :=
  (1 - (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ))⁻¹ *
    (1 + (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ)) * X

theorem spCayleyG_def (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleyG X = 1 - (1 / 2 : ℝ) • (X * stdSymplecticJ m ℝ * Xᵀ * (stdSymplecticJ l ℝ)ᵀ) := by
  rfl

theorem spCayleyS_def (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleyS X Y =
      spCayleyG X * Y * (X * stdSymplecticJ m ℝ)ᵀ +
        X * stdSymplecticJ m ℝ * (spCayleyG X * Y)ᵀ := by rfl

theorem spCayleyDom_def : spCayleyDom l m = {p : Matrix (l ⊕ l) (m ⊕ m) ℝ ×
    Matrix (l ⊕ l) (m ⊕ m) ℝ |
    IsUnit (1 - (1 / 2 : ℝ) • (spCayleyS p.1 p.2 * stdSymplecticJ l ℝ))} := by rfl

@[simp, grind =] theorem mem_spCayleyDom_iff {p : Matrix (l ⊕ l) (m ⊕ m) ℝ ×
    Matrix (l ⊕ l) (m ⊕ m) ℝ} :
    p ∈ spCayleyDom l m ↔
      IsUnit (1 - (1 / 2 : ℝ) • (spCayleyS p.1 p.2 * stdSymplecticJ l ℝ)) := Iff.rfl

theorem spCayleyRetract_def (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleyRetract X Z = (1 - (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ))⁻¹ *
      (1 + (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ)) * X := by rfl

@[simp, grind =] theorem spCayleyG_zero : spCayleyG (0 : Matrix (l ⊕ l) (m ⊕ m) ℝ) = 1 := by
  simp [spCayleyG_def]

theorem spCayleyG_eq_one_sub_half_mul_symplecticLeftInv (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleyG X = 1 - (1 / 2 : ℝ) • (X * symplecticLeftInv X) := by
  rw [spCayleyG_def, symplecticLeftInv_def, transpose_stdSymplecticJ,
    transpose_stdSymplecticJ]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

@[simp, grind =] theorem spCayleyS_zero_right (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleyS X 0 = 0 := by simp [spCayleyS_def]

@[simp] theorem spCayleyS_smul_right (c : ℝ) (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleyS X (c • Y) = c • spCayleyS X Y := by
  simp [spCayleyS_def, Matrix.mul_smul, Matrix.smul_mul, smul_add]

private lemma isSymm_mul_transpose_add {p q : Type*} [Fintype q] (B C : Matrix p q ℝ) :
    (B * Cᵀ + C * Bᵀ).IsSymm := by
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, add_comm]

/-- `PaperLib.Matrix.spCayleyS X Y` is symmetric for all `X` and `Y`. -/
theorem isSymm_spCayleyS (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) : (spCayleyS X Y).IsSymm :=
  isSymm_mul_transpose_add (spCayleyG X * Y) (X * stdSymplecticJ m ℝ)

/-- `PaperLib.Matrix.spCayleyS X Y * stdSymplecticJ l ℝ` is Hamiltonian
(`stdSymplecticJ`-skew-adjoint). -/
theorem spCayleyS_mul_stdSymplecticJ_skewAdjoint (X Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    (spCayleyS X Y * stdSymplecticJ l ℝ)ᵀ * stdSymplecticJ l ℝ +
      stdSymplecticJ l ℝ * (spCayleyS X Y * stdSymplecticJ l ℝ) = 0 := by
  rw [transpose_mul, transpose_stdSymplecticJ, (isSymm_spCayleyS X Y).eq]
  simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]

/-- For `X ∈ symplecticStiefel m l ℝ`,
`spCayleyS X Y * stdSymplecticJ l ℝ * X = spCanonicalProj X Y`. -/
theorem spCayleyS_mul_stdSymplecticJ_mul_eq_spCanonicalProj {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Y : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleyS X Y * stdSymplecticJ l ℝ * X = spCanonicalProj X Y := by
  have hXJ : Xᵀ * stdSymplecticJ l ℝ * X = stdSymplecticJ m ℝ :=
    mem_symplecticStiefel_iff.mp hX
  have h1 : (X * stdSymplecticJ m ℝ)ᵀ * stdSymplecticJ l ℝ * X = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hXJ,
      transpose_stdSymplecticJ_mul_self]
  have h2 : (spCayleyG X)ᵀ * stdSymplecticJ l ℝ * X = (1 / 2 : ℝ) • (stdSymplecticJ l ℝ * X) := by
    have hprod : stdSymplecticJ l ℝ * X * (stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * X =
        stdSymplecticJ l ℝ * X := by
      calc stdSymplecticJ l ℝ * X * (stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * X
          = stdSymplecticJ l ℝ * X * ((stdSymplecticJ m ℝ)ᵀ * (Xᵀ * stdSymplecticJ l ℝ * X)) := by
            simp only [Matrix.mul_assoc]
        _ = stdSymplecticJ l ℝ * X := by
            rw [hXJ, transpose_stdSymplecticJ_mul_self, Matrix.mul_one]
    rw [spCayleyG_def, transpose_sub, transpose_one, transpose_smul, transpose_mul, transpose_mul,
      transpose_mul, transpose_transpose, transpose_transpose, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
      show stdSymplecticJ l ℝ * (X * ((stdSymplecticJ m ℝ)ᵀ * Xᵀ)) * stdSymplecticJ l ℝ * X =
        stdSymplecticJ l ℝ * X * (stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * X by
        simp only [Matrix.mul_assoc], hprod]
    ext i j; simp; ring
  calc spCayleyS X Y * stdSymplecticJ l ℝ * X
      = spCayleyG X * Y * ((X * stdSymplecticJ m ℝ)ᵀ * stdSymplecticJ l ℝ * X) +
          X * stdSymplecticJ m ℝ * Yᵀ * ((spCayleyG X)ᵀ * stdSymplecticJ l ℝ * X) := by
        rw [spCayleyS_def, transpose_mul (spCayleyG X) Y]
        simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = spCanonicalProj X Y := by
        rw [h1, Matrix.mul_one, h2, spCayleyG_def, spCanonicalProj_def, spCanonicalProjPerp_def,
          transpose_stdSymplecticJ]
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc, neg_smul,
          sub_neg_eq_add]; ext i j; simp [Matrix.add_apply]; ring

/-- For `X ∈ symplecticStiefel m l ℝ` and `Z ∈ spTangentSubspace X`,
`spCayleyS X Z * stdSymplecticJ l ℝ * X = Z`. -/
theorem spCayleyS_mul_stdSymplecticJ_mul_eq_self_of_mem_spTangent {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (hZ : Z ∈ spTangentSubspace X) :
    spCayleyS X Z * stdSymplecticJ l ℝ * X = Z := by
  rw [spCayleyS_mul_stdSymplecticJ_mul_eq_spCanonicalProj hX, spCanonicalProj_eq_self_of_mem hZ]

/-- Every `(X, 0)` belongs to `PaperLib.Matrix.spCayleyDom l m`. -/
theorem mem_spCayleyDom_zero (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    (X, 0) ∈ spCayleyDom l m := by simp [mem_spCayleyDom_iff]

/-- At the zero tangent vector, `spCayleyRetract X 0 = X`. -/
@[simp, grind =] theorem spCayleyRetract_zero (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleyRetract X 0 = X := by simp [spCayleyRetract_def]

/-- `PaperLib.Matrix.spCayleyRetract` maps `Matrix.symplecticStiefel m l ℝ` into itself on
`spCayleyDom l m`. -/
theorem spCayleyRetract_mem_symplecticStiefel {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (hdom : (X, Z) ∈ spCayleyDom l m) :
    spCayleyRetract X Z ∈ symplecticStiefel m l ℝ := by
  have hu : IsUnit (1 - (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ)) := hdom
  have hC := spCayleyTransform_mem_symplecticGroup (isSymm_spCayleyS X Z) hu
  rw [spCayleyRetract_def]
  generalize (1 - (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ))⁻¹ *
    (1 + (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ)) = C at hC ⊢
  exact symplecticGroup_mul_mem_symplecticStiefel hC hX

open scoped Matrix.Norms.Frobenius in
private lemma contDiffAt_spCayleySJ_pair
    (p : Matrix (l ⊕ l) (m ⊕ m) ℝ × Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    ContDiffAt ℝ ⊤ (fun q : Matrix (l ⊕ l) (m ⊕ m) ℝ × Matrix (l ⊕ l) (m ⊕ m) ℝ ↦
      spCayleyS q.1 q.2 * stdSymplecticJ l ℝ) p := by
  have hG : ContDiffAt ℝ ⊤ (fun q : Matrix (l ⊕ l) (m ⊕ m) ℝ × Matrix (l ⊕ l) (m ⊕ m) ℝ ↦
      spCayleyG q.1) p :=
    contDiffAt_matrix_sub (contDiffAt_const (c := (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ)))
      (contDiffAt_matrix_const_smul (1 / 2 : ℝ)
        (contDiffAt_matrix_mul (contDiffAt_matrix_mul
          (contDiffAt_matrix_mul contDiffAt_fst (contDiffAt_const (c := stdSymplecticJ m ℝ)))
          (contDiffAt_matrix_transpose contDiffAt_fst))
          (contDiffAt_const (c := (stdSymplecticJ l ℝ)ᵀ))))
  have hGY := contDiffAt_matrix_mul hG contDiffAt_snd
  have hXJ : ContDiffAt ℝ ⊤ (fun q : Matrix (l ⊕ l) (m ⊕ m) ℝ × Matrix (l ⊕ l) (m ⊕ m) ℝ ↦
      q.1 * stdSymplecticJ m ℝ) p := contDiffAt_matrix_mul contDiffAt_fst contDiffAt_const
  exact contDiffAt_matrix_mul (contDiffAt_matrix_add
    (contDiffAt_matrix_mul hGY (contDiffAt_matrix_transpose hXJ))
    (contDiffAt_matrix_mul hXJ (contDiffAt_matrix_transpose hGY)))
    (contDiffAt_const (c := stdSymplecticJ l ℝ))

/-- The Cayley retraction domain `PaperLib.Matrix.spCayleyDom l m` is open. -/
theorem isOpen_spCayleyDom : IsOpen (spCayleyDom l m) := by
  open scoped Matrix.Norms.Frobenius in
  have hdet : Continuous (fun p : Matrix (l ⊕ l) (m ⊕ m) ℝ × Matrix (l ⊕ l) (m ⊕ m) ℝ ↦
      (1 - (1 / 2 : ℝ) • (spCayleyS p.1 p.2 * stdSymplecticJ l ℝ)).det) :=
    continuous_iff_continuousAt.mpr fun p ↦ (contDiffAt_matrix_det (contDiffAt_matrix_sub
      (contDiffAt_const (c := (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ)))
      (contDiffAt_matrix_const_smul (1 / 2 : ℝ) (contDiffAt_spCayleySJ_pair p)))).continuousAt
  rw [show spCayleyDom l m = (fun p : Matrix (l ⊕ l) (m ⊕ m) ℝ × Matrix (l ⊕ l) (m ⊕ m) ℝ ↦
      (1 - (1 / 2 : ℝ) • (spCayleyS p.1 p.2 * stdSymplecticJ l ℝ)).det) ⁻¹' {(0 : ℝ)}ᶜ by
    ext p; simp [mem_spCayleyDom_iff, Matrix.isUnit_iff_isUnit_det]]
  exact isOpen_compl_singleton.preimage hdet

open scoped Matrix.Norms.Frobenius in
/-- `PaperLib.Matrix.spCayleyRetract` is smooth (`C^∞`) on `PaperLib.Matrix.spCayleyDom l m`. -/
theorem contDiffOn_spCayleyRetract :
    ContDiffOn ℝ ⊤ (Function.uncurry (spCayleyRetract (l := l) (m := m))) (spCayleyDom l m) := by
  intro p hp
  refine ( ?_ : ContDiffAt ℝ ⊤ (Function.uncurry spCayleyRetract) p ).contDiffWithinAt
  have hSJ := contDiffAt_spCayleySJ_pair p
  have hneg := contDiffAt_matrix_sub (contDiffAt_const (c := (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ)))
    (contDiffAt_matrix_const_smul (1 / 2 : ℝ) hSJ)
  have hpos := contDiffAt_matrix_add (contDiffAt_const (c := (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ)))
    (contDiffAt_matrix_const_smul (1 / 2 : ℝ) hSJ)
  exact contDiffAt_matrix_mul (contDiffAt_matrix_mul
    (contDiffAt_matrix_inv hneg (mem_spCayleyDom_iff.mp hp)) hpos) contDiffAt_fst

open scoped Matrix.Norms.Frobenius in
/-- First-order tangency `(d/dt)|_{t=0} spCayleyRetract X (t • Z) = Z`. -/
theorem hasDerivAt_spCayleyRetract {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (hZ : Z ∈ spTangentSubspace X) :
    HasDerivAt (fun t : ℝ ↦ spCayleyRetract X (t • Z)) Z 0 := by
  let B : Matrix (l ⊕ l) (l ⊕ l) ℝ := (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ)
  have hlin : ∀ t : ℝ, (1 - t • B)⁻¹ * (1 + t • B) * X = spCayleyRetract X (t • Z) := fun t ↦ by
    have hB : t • B = (1 / 2 : ℝ) • (spCayleyS X (t • Z) * stdSymplecticJ l ℝ) := by
      dsimp only [B]; rw [spCayleyS_smul_right, Matrix.smul_mul, smul_smul, smul_smul, mul_comm]
    rw [spCayleyRetract_def, hB]
  have h1B_cd : ContDiffAt ℝ 1 (fun t : ℝ ↦ 1 - t • B) 0 :=
    contDiffAt_matrix_sub (contDiffAt_const (c := (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ)))
      (contDiffAt_matrix_of_entries fun i j ↦ contDiffAt_id.mul contDiffAt_const)
  have hU0 : IsUnit ((fun t : ℝ ↦ 1 - t • B) 0) := by simp
  have hev_unit : ∀ᶠ t : ℝ in nhds 0, IsUnit (1 - t • B) :=
    h1B_cd.continuousAt.eventually (Units.isOpen.mem_nhds hU0)
  have hprod_cont : ContinuousAt (fun t : ℝ ↦ (2 : ℝ) • ((1 - t • B)⁻¹ * B * X)) 0 :=
    (contDiffAt_matrix_const_smul (2 : ℝ) (contDiffAt_matrix_mul
      (contDiffAt_matrix_mul (contDiffAt_matrix_inv h1B_cd hU0) (contDiffAt_const (c := B)))
      (contDiffAt_const (c := X)))).continuousAt
  have hval0 : (2 : ℝ) • (((1 - (0 : ℝ) • B)⁻¹ * B) * X) = Z := by
    rw [zero_smul, sub_zero, inv_eq_right_inv (Matrix.mul_one 1), Matrix.one_mul]; dsimp only [B]
    rw [Matrix.smul_mul, smul_smul]; norm_num
    exact spCayleyS_mul_stdSymplecticJ_mul_eq_self_of_mem_spTangent hX hZ
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  have hlim : Filter.Tendsto (fun t : ℝ ↦ (2 : ℝ) • ((1 - t • B)⁻¹ * B * X))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds Z) :=
    hval0 ▸ hprod_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hev_unit, self_mem_nhdsWithin] with t htU ht0
  rw [slope_def_module, sub_zero, zero_smul, spCayleyRetract_zero, ← hlin t]
  have hsub : (1 + t • B) - (1 - t • B) = (t * 2) • B := by ext i j; simp; ring
  generalize 1 - t • B = A_neg at htU hsub
  obtain ⟨_, hinv_l⟩ := mul_inv_and_inv_mul_of_isUnit htU
  have hdiff : A_neg⁻¹ * (1 + t • B) * X - X = t • ((2 : ℝ) • (A_neg⁻¹ * B * X)) := by
    calc A_neg⁻¹ * (1 + t • B) * X - X = A_neg⁻¹ * ((1 + t • B) - A_neg) * X := by
          rw [Matrix.mul_sub, hinv_l, Matrix.sub_mul, Matrix.one_mul]
      _ = t • ((2 : ℝ) • (A_neg⁻¹ * B * X)) := by
          rw [hsub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  rw [hdiff, smul_smul, inv_mul_cancel₀ ht0, one_smul]

open scoped Matrix.Norms.Frobenius in
/-- `PaperLib.Matrix.spCayleyRetract` is a local retraction on
`Matrix.symplecticStiefel m l ℝ`. -/
theorem isLocalRetractionOn_spCayleyRetract :
    PaperLib.Optimization.IsLocalRetractionOn (symplecticStiefel m l ℝ) spTangentSubspace
      (spCayleyDom l m) (spCayleyDom l m) spCayleyRetract := by
  rw [PaperLib.Optimization.isLocalRetractionOn_iff]
  exact ⟨isOpen_spCayleyDom, Set.Subset.rfl, contDiffOn_spCayleyRetract.of_le le_top,
    fun X _ ↦ spCayleyRetract_zero X,
    fun _ hX _ _ hdom ↦ spCayleyRetract_mem_symplecticStiefel hX hdom,
    fun _ hX _ hZ ↦ hasDerivAt_spCayleyRetract hX hZ⟩

/-! ### 2. `4m × 4m` Sherman--Morrison--Woodbury and `2m × 2m` Bendokat--Zimmermann Formulas -/

/-- Left `2l × 4m` factor `[spCayleyG X * Z, X * stdSymplecticJ m ℝ]` of
`spCayleyS X Z * stdSymplecticJ l ℝ`. -/
noncomputable def spCayleySMWU (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix (l ⊕ l) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ :=
  Matrix.of fun i j ↦
    Sum.elim (fun k ↦ (spCayleyG X * Z) i k) (fun k ↦ (X * stdSymplecticJ m ℝ) i k) j

/-- Right `4m × 2l` factor
`[(X * stdSymplecticJ m ℝ)ᵀ * stdSymplecticJ l ℝ; (spCayleyG X * Z)ᵀ * stdSymplecticJ l ℝ]`. -/
noncomputable def spCayleySMWV (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix ((m ⊕ m) ⊕ (m ⊕ m)) (l ⊕ l) ℝ :=
  Matrix.of fun j i ↦ Sum.elim (fun k ↦ ((X * stdSymplecticJ m ℝ)ᵀ * stdSymplecticJ l ℝ) k i)
    (fun k ↦ ((spCayleyG X * Z)ᵀ * stdSymplecticJ l ℝ) k i) j

theorem spCayleySMWU_def (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleySMWU X Z = Matrix.of fun i j ↦
      Sum.elim (fun k ↦ (spCayleyG X * Z) i k) (fun k ↦ (X * stdSymplecticJ m ℝ) i k) j := by rfl

theorem spCayleySMWV_def (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleySMWV X Z = Matrix.of fun j i ↦
      Sum.elim (fun k ↦ ((X * stdSymplecticJ m ℝ)ᵀ * stdSymplecticJ l ℝ) k i)
        (fun k ↦ ((spCayleyG X * Z)ᵀ * stdSymplecticJ l ℝ) k i) j := by rfl

@[simp, grind =] theorem spCayleySMWU_apply_inl (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ)
    (i : l ⊕ l) (k : m ⊕ m) : spCayleySMWU X Z i (Sum.inl k) = (spCayleyG X * Z) i k := by rfl

@[simp, grind =] theorem spCayleySMWU_apply_inr (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ)
    (i : l ⊕ l) (k : m ⊕ m) :
    spCayleySMWU X Z i (Sum.inr k) = (X * stdSymplecticJ m ℝ) i k := by rfl

@[simp, grind =] theorem spCayleySMWV_apply_inl (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ)
    (k : m ⊕ m) (i : l ⊕ l) :
    spCayleySMWV X Z (Sum.inl k) i =
      ((X * stdSymplecticJ m ℝ)ᵀ * stdSymplecticJ l ℝ) k i := by rfl

@[simp, grind =] theorem spCayleySMWV_apply_inr (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ)
    (k : m ⊕ m) (i : l ⊕ l) :
    spCayleySMWV X Z (Sum.inr k) i = ((spCayleyG X * Z)ᵀ * stdSymplecticJ l ℝ) k i := by rfl

/-- Low-rank factorization
`spCayleySMWU X Z * spCayleySMWV X Z = spCayleyS X Z * stdSymplecticJ l ℝ`. -/
theorem spCayleySMWU_mul_spCayleySMWV (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleySMWU X Z * spCayleySMWV X Z = spCayleyS X Z * stdSymplecticJ l ℝ := by
  ext i₁ i₂; rw [Matrix.mul_apply, Fintype.sum_sum_type, spCayleyS_def, Matrix.add_mul,
    Matrix.add_apply]
  simp only [spCayleySMWU_apply_inl, spCayleySMWU_apply_inr, spCayleySMWV_apply_inl,
    spCayleySMWV_apply_inr, Matrix.mul_assoc, ← Matrix.mul_apply]

/-- Membership in `PaperLib.Matrix.spCayleyDom l m` is equivalent to invertibility of the `4m × 4m`
capacitance matrix `1 - (1 / 2) • (spCayleySMWV X Z * spCayleySMWU X Z)`. -/
theorem isUnit_one_sub_half_spCayleySMW_iff_mem_spCayleyDom (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    IsUnit (1 - (1 / 2 : ℝ) • (spCayleySMWV X Z * spCayleySMWU X Z)) ↔
      (X, Z) ∈ spCayleyDom l m := by
  rw [mem_spCayleyDom_iff, ← spCayleySMWU_mul_spCayleySMWV]
  exact (smw_isUnit_and_cayley (spCayleySMWU X Z) (spCayleySMWV X Z)).1

/-- **`4m × 4m` Sherman--Morrison--Woodbury formula** for `PaperLib.Matrix.spCayleyRetract`. -/
theorem spCayley_eq_smw {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hdom : (X, Z) ∈ spCayleyDom l m) :
    spCayleyRetract X Z = X + spCayleySMWU X Z *
      (1 - (1 / 2 : ℝ) • (spCayleySMWV X Z * spCayleySMWU X Z))⁻¹ * (spCayleySMWV X Z * X) := by
  have hUV : IsUnit (1 - (1 / 2 : ℝ) • (spCayleySMWU X Z * spCayleySMWV X Z)) := by
    rwa [spCayleySMWU_mul_spCayleySMWV]
  rw [spCayleyRetract_def, ← spCayleySMWU_mul_spCayleySMWV,
    (smw_isUnit_and_cayley (spCayleySMWU X Z) (spCayleySMWV X Z)).2 hUV,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- Horizontal component `Z - X * (stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * Z`. -/
def spCayleyH (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) : Matrix (l ⊕ l) (m ⊕ m) ℝ :=
  Z - X * (stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * Z

/-- The `2m × 2m` Bendokat--Zimmermann Cayley factor `spCayleyK X Z`. -/
noncomputable def spCayleyK (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) : Matrix (m ⊕ m) (m ⊕ m) ℝ :=
  (1 / 4 : ℝ) • ((stdSymplecticJ m ℝ)ᵀ * (spCayleyH X Z)ᵀ * stdSymplecticJ l ℝ * spCayleyH X Z) -
    (1 / 2 : ℝ) • ((stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * Z) + 1

theorem spCayleyH_def (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleyH X Z = Z - X * (stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * Z := by rfl

theorem spCayleyK_def (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) : spCayleyK X Z =
    (1 / 4 : ℝ) •
        ((stdSymplecticJ m ℝ)ᵀ * (spCayleyH X Z)ᵀ * stdSymplecticJ l ℝ * spCayleyH X Z) -
      (1 / 2 : ℝ) • ((stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * Z) + 1 := by rfl

@[simp, grind =] theorem spCayleyH_zero_right (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleyH X 0 = 0 := by simp [spCayleyH_def]

@[simp, grind =] theorem spCayleyK_zero_right (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spCayleyK X 0 = 1 := by simp [spCayleyK_def]

/-- Symplectic orthogonality `Xᵀ * stdSymplecticJ l ℝ * spCayleyH X Z = 0` for
`X ∈ symplecticStiefel m l ℝ`. -/
theorem transpose_mul_stdSymplecticJ_mul_spCayleyH_eq_zero {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Xᵀ * stdSymplecticJ l ℝ * spCayleyH X Z = 0 := by
  rw [spCayleyH_def, Matrix.mul_sub]
  calc Xᵀ * stdSymplecticJ l ℝ * Z -
        Xᵀ * stdSymplecticJ l ℝ * (X * (stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * Z)
      = Xᵀ * stdSymplecticJ l ℝ * Z -
          ((Xᵀ * stdSymplecticJ l ℝ * X) * (stdSymplecticJ m ℝ)ᵀ) *
            (Xᵀ * stdSymplecticJ l ℝ * Z) := by simp only [Matrix.mul_assoc]
    _ = 0 := by
        rw [mem_symplecticStiefel_iff.mp hX, self_mul_transpose_stdSymplecticJ,
          Matrix.one_mul, sub_self]

private lemma spCayleyH_right_orth {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Xᵀ * (stdSymplecticJ l ℝ * X) = stdSymplecticJ m ℝ ∧
      Xᵀ * (stdSymplecticJ l ℝ * spCayleyH X Z) = 0 ∧
      (spCayleyH X Z)ᵀ * (stdSymplecticJ l ℝ * X) = 0 := by
  have hXH := transpose_mul_stdSymplecticJ_mul_spCayleyH_eq_zero hX Z
  have htr := congrArg Matrix.transpose hXH
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_stdSymplecticJ,
    transpose_zero, Matrix.neg_mul, Matrix.mul_neg, neg_eq_zero] at htr
  exact ⟨by rw [← Matrix.mul_assoc, mem_symplecticStiefel_iff.mp hX],
    by rwa [← Matrix.mul_assoc], htr⟩

private lemma spCayleyS_mul_stdSymplecticJ_decomp_of_mem_spTangent
    {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hZ : Z ∈ spTangentSubspace X) :
    spCayleyS X Z * stdSymplecticJ l ℝ =
      -spCayleyH X Z * stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ +
        X * stdSymplecticJ m ℝ * (spCayleyH X Z)ᵀ * stdSymplecticJ l ℝ +
        X * stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * Z) *
          stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ := by
  set W := Xᵀ * stdSymplecticJ l ℝ * Z
  have hW : Wᵀ = W := isSymm_transpose_mul_sympJ_mul_of_mem_spTangent hZ
  have hGZ : spCayleyG X * Z = spCayleyH X Z - (1 / 2 : ℝ) • (X * stdSymplecticJ m ℝ * W) := by
    rw [spCayleyG_def, spCayleyH_def, transpose_stdSymplecticJ, transpose_stdSymplecticJ]
    simp only [W, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_neg,
      Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc]; ext i j; simp; ring
  have hS : spCayleyS X Z = -spCayleyH X Z * stdSymplecticJ m ℝ * Xᵀ +
      X * stdSymplecticJ m ℝ * (spCayleyH X Z)ᵀ +
      X * stdSymplecticJ m ℝ * W * stdSymplecticJ m ℝ * Xᵀ := by
    rw [spCayleyS_def, hGZ, transpose_sub, transpose_smul, transpose_mul X,
      transpose_mul (X * stdSymplecticJ m ℝ) W, transpose_mul X (stdSymplecticJ m ℝ),
      transpose_stdSymplecticJ, hW]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; ext i j; simp [Matrix.add_apply]; ring
  rw [hS]; simp only [Matrix.add_mul, Matrix.mul_assoc]

private lemma one_sub_half_spCayleyS_mul_bendZ_rhs {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (hZ : Z ∈ spTangentSubspace X) :
    (1 - (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ)) * (spCayleyH X Z + (2 : ℝ) • X) =
      (2 : ℝ) • (X * spCayleyK X Z) := by
  obtain ⟨hXJ, hXH, hHX⟩ := spCayleyH_right_orth hX Z
  have hS_H : (spCayleyS X Z * stdSymplecticJ l ℝ) * spCayleyH X Z =
      -(X * ((stdSymplecticJ m ℝ)ᵀ * (spCayleyH X Z)ᵀ * stdSymplecticJ l ℝ * spCayleyH X Z)) := by
    rw [spCayleyS_mul_stdSymplecticJ_decomp_of_mem_spTangent hZ, Matrix.add_mul, Matrix.add_mul,
      transpose_stdSymplecticJ]
    simp only [Matrix.mul_assoc, hXH, Matrix.mul_zero, add_zero, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, neg_zero, zero_add]
  have hS_X : (spCayleyS X Z * stdSymplecticJ l ℝ) * X =
      spCayleyH X Z + X * ((stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * Z) := by
    rw [spCayleyS_mul_stdSymplecticJ_decomp_of_mem_spTangent hZ, Matrix.add_mul, Matrix.add_mul,
      transpose_stdSymplecticJ]
    simp only [Matrix.mul_assoc, hXJ, hHX, stdSymplecticJ_mul_stdSymplecticJ, Matrix.mul_zero,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg, add_zero]
  rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hS_H, hS_X, spCayleyK_def]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, smul_add,
    smul_sub, smul_smul, smul_neg, Matrix.mul_assoc]; ext i j; simp; ring

/-- Exact determinant identity
`(1 - (1/2) • (spCayleyS X Z * stdSymplecticJ l ℝ)).det = (spCayleyK X Z).det`
for `X ∈ symplecticStiefel m l ℝ` and `Z ∈ spTangentSubspace X`. -/
theorem det_spCayley_eq_det_spCayleyK {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (hZ : Z ∈ spTangentSubspace X) :
    (1 - (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ)).det = (spCayleyK X Z).det := by
  obtain ⟨hXJ, hXH, hHX⟩ := spCayleyH_right_orth hX Z
  let P : Matrix (l ⊕ l) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ :=
    Matrix.of fun i j ↦ Sum.elim (fun k ↦ X i k) (fun k ↦ spCayleyH X Z i k) j
  let Q₁ : Matrix (m ⊕ m) (l ⊕ l) ℝ := (1 / 2 : ℝ) •
    (stdSymplecticJ m ℝ * (spCayleyH X Z)ᵀ * stdSymplecticJ l ℝ +
      stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * Z) *
        stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ)
  let Q₂ : Matrix (m ⊕ m) (l ⊕ l) ℝ :=
    (1 / 2 : ℝ) • (-stdSymplecticJ m ℝ * Xᵀ * stdSymplecticJ l ℝ)
  let Q : Matrix ((m ⊕ m) ⊕ (m ⊕ m)) (l ⊕ l) ℝ :=
    Matrix.of fun j i ↦ Sum.elim (fun k ↦ Q₁ k i) (fun k ↦ Q₂ k i) j
  have hPQ : P * Q = (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ) := by
    rw [show P * Q = X * Q₁ + spCayleyH X Z * Q₂ by
      ext i₁ i₂; rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.mul_apply,
        Matrix.mul_apply]; rfl, spCayleyS_mul_stdSymplecticJ_decomp_of_mem_spTangent hZ]
    simp only [Q₁, Q₂, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
      smul_add, Matrix.mul_assoc]; abel
  have hQP : 1 - Q * P = Matrix.fromBlocks
      (1 - (1 / 2 : ℝ) • ((stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * Z))
      ((1 / 2 : ℝ) • ((stdSymplecticJ m ℝ)ᵀ * (spCayleyH X Z)ᵀ *
        stdSymplecticJ l ℝ * spCayleyH X Z))
      (-(1 / 2 : ℝ) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ)) 1 := by
    rw [show Q * P = Matrix.fromBlocks (Q₁ * X) (Q₁ * spCayleyH X Z) (Q₂ * X)
      (Q₂ * spCayleyH X Z) by ext (r₁ | r₁) (r₂ | r₂) <;> rfl,
      show Q₁ * X = (1 / 2 : ℝ) • ((stdSymplecticJ m ℝ)ᵀ * Xᵀ * stdSymplecticJ l ℝ * Z) by
        simp only [Q₁, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc,
          transpose_stdSymplecticJ, Matrix.neg_mul, hHX, Matrix.mul_zero, zero_add, hXJ,
          stdSymplecticJ_mul_stdSymplecticJ, Matrix.mul_neg, Matrix.mul_one],
      show Q₁ * spCayleyH X Z = -(1 / 2 : ℝ) •
          ((stdSymplecticJ m ℝ)ᵀ * (spCayleyH X Z)ᵀ * stdSymplecticJ l ℝ * spCayleyH X Z) by
        simp only [Q₁, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc,
          transpose_stdSymplecticJ, Matrix.neg_mul, neg_smul, smul_neg, neg_neg, hXH,
          Matrix.mul_zero, add_zero],
      show Q₂ * X = (1 / 2 : ℝ) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ) by
        simp only [Q₂, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, hXJ,
          stdSymplecticJ_mul_stdSymplecticJ, neg_neg],
      show Q₂ * spCayleyH X Z = 0 by
        simp only [Q₂, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, hXH, Matrix.mul_zero,
          neg_zero, smul_zero],
      sub_eq_add_neg, ← fromBlocks_one, fromBlocks_neg, fromBlocks_add]
    simp [neg_smul, sub_eq_add_neg]
  rw [← hPQ, det_one_sub_mul_comm, hQP, det_fromBlocks_one₂₂]
  congr 1; rw [spCayleyK_def]; simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
  ext i j; simp; ring

/-- For `X ∈ symplecticStiefel m l ℝ` and `Z ∈ spTangentSubspace X`, `spCayleyK X Z` is
invertible if and only if `(X, Z) ∈ spCayleyDom l m`. -/
theorem isUnit_spCayleyK_iff_mem_spCayleyDom {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (hZ : Z ∈ spTangentSubspace X) :
    IsUnit (spCayleyK X Z) ↔ (X, Z) ∈ spCayleyDom l m := by
  rw [mem_spCayleyDom_iff, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    det_spCayley_eq_det_spCayleyK hX hZ]

/-- **`2m × 2m` Bendokat--Zimmermann Cayley retraction formula**. -/
theorem spCayleyRetract_eq_bendZ {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (hZ : Z ∈ spTangentSubspace X)
    (hdom : (X, Z) ∈ spCayleyDom l m) :
    spCayleyRetract X Z = -X + (spCayleyH X Z + (2 : ℝ) • X) * (spCayleyK X Z)⁻¹ := by
  have hK : IsUnit (spCayleyK X Z) := (isUnit_spCayleyK_iff_mem_spCayleyDom hX hZ).mpr hdom
  have hA : IsUnit (1 - (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ)) := hdom
  have hrel := one_sub_half_spCayleyS_mul_bendZ_rhs hX hZ
  rw [spCayleyRetract_def, show 1 + (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ) =
      (2 : ℝ) • (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ) -
        (1 - (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ)) by ext i j; simp; ring]
  generalize 1 - (1 / 2 : ℝ) • (spCayleyS X Z * stdSymplecticJ l ℝ) = A_neg at hA hrel ⊢
  generalize spCayleyK X Z = K at hK hrel ⊢; generalize spCayleyH X Z = H at hrel ⊢
  obtain ⟨hK_r, _⟩ := mul_inv_and_inv_mul_of_isUnit hK
  obtain ⟨_, hA_l⟩ := mul_inv_and_inv_mul_of_isUnit hA
  have h2X : (2 : ℝ) • (A_neg⁻¹ * X) = (H + (2 : ℝ) • X) * K⁻¹ := by
    calc (2 : ℝ) • (A_neg⁻¹ * X)
        = A_neg⁻¹ * ((2 : ℝ) • (X * (K * K⁻¹))) := by rw [hK_r, Matrix.mul_one, Matrix.mul_smul]
      _ = ((A_neg⁻¹ * A_neg) * (H + (2 : ℝ) • X)) * K⁻¹ := by
          rw [← Matrix.mul_assoc X, ← Matrix.smul_mul, ← hrel]; simp only [Matrix.mul_assoc]
      _ = (H + (2 : ℝ) • X) * K⁻¹ := by rw [hA_l, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, hA_l, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, h2X, sub_eq_neg_add]
end CayleyRetraction

/-! ### 3. Symplectic Quasi-Geodesic Retraction -/

section HamiltonianExp
variable {m : Type*} [DecidableEq m] [Fintype m]

/-- The matrix exponential of any Hamiltonian (`stdSymplecticJ`-skew-adjoint) matrix belongs to
`Matrix.symplecticGroup m ℝ`. -/
theorem exp_mem_symplecticGroup_of_hamiltonian {B : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hB : Bᵀ * stdSymplecticJ m ℝ + stdSymplecticJ m ℝ * B = 0) :
    NormedSpace.exp B ∈ symplecticGroup m ℝ :=
  mem_symplecticGroup_iff_stdSymplecticJ'.mpr (transpose_exp_mul_self_of_skew hB)
end HamiltonianExp

section QuasiGeodesicRetraction
variable {l m : Type*} [DecidableEq l] [DecidableEq m] [Fintype l] [Fintype m]

/-- The `4m × 4m` block generator for the symplectic quasi-geodesic retraction. -/
def spQGeoBlock (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix ((m ⊕ m) ⊕ (m ⊕ m)) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ :=
  Matrix.fromBlocks (-(stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * Z)))
    (stdSymplecticJ m ℝ * (Zᵀ * stdSymplecticJ l ℝ * Z)) 1
    (-(stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * Z)))

/-- The **symplectic quasi-geodesic retraction** on `Matrix.symplecticStiefel m l ℝ`. -/
noncomputable def spQGeoRetract (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) : Matrix (l ⊕ l) (m ⊕ m) ℝ :=
  (X * (NormedSpace.exp (spQGeoBlock X Z)).toBlocks₁₁ +
    Z * (NormedSpace.exp (spQGeoBlock X Z)).toBlocks₂₁) *
    NormedSpace.exp (stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * Z))

theorem spQGeoBlock_def (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) : spQGeoBlock X Z =
    Matrix.fromBlocks (-(stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * Z)))
      (stdSymplecticJ m ℝ * (Zᵀ * stdSymplecticJ l ℝ * Z)) 1
      (-(stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * Z))) := by rfl

theorem spQGeoRetract_def (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) : spQGeoRetract X Z =
    (X * (NormedSpace.exp (spQGeoBlock X Z)).toBlocks₁₁ +
      Z * (NormedSpace.exp (spQGeoBlock X Z)).toBlocks₂₁) *
      NormedSpace.exp (stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * Z)) := by rfl

@[simp, grind =] theorem spQGeoBlock_zero_right (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spQGeoBlock X 0 = Matrix.fromBlocks 0 0 1 0 := by simp [spQGeoBlock_def]

private lemma exp_fromBlocks_zero_zero_one_zero {q : Type*} [DecidableEq q] [Fintype q] :
    NormedSpace.exp (Matrix.fromBlocks (0 : Matrix q q ℝ) (0 : Matrix q q ℝ)
      (1 : Matrix q q ℝ) (0 : Matrix q q ℝ)) =
      Matrix.fromBlocks (1 : Matrix q q ℝ) (0 : Matrix q q ℝ)
        (1 : Matrix q q ℝ) (1 : Matrix q q ℝ) := by
  let N₀ : Matrix (q ⊕ q) (q ⊕ q) ℝ := Matrix.fromBlocks 0 0 1 0
  have hsq : N₀ ^ 2 = 0 := by rw [sq, fromBlocks_multiply]; simp
  have hpow : ∀ n ∉ Finset.range 2, (n.factorial⁻¹ : ℝ) • N₀ ^ n = 0 := fun n hn ↦ by
    rw [← Nat.sub_add_cancel (not_lt.mp (Finset.mem_range.not.mp hn)), pow_add, hsq,
      Matrix.mul_zero, smul_zero]
  open scoped Matrix.Norms.Frobenius in
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) N₀).unique
    (hasSum_sum_of_ne_finset_zero hpow)
  exact hsum.trans (by rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [N₀, ← fromBlocks_one,
    fromBlocks_add])

/-- At the zero tangent vector, `spQGeoRetract X 0 = X`. -/
@[simp, grind =] theorem spQGeoRetract_zero (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spQGeoRetract X 0 = X := by
  rw [spQGeoRetract_def, spQGeoBlock_zero_right, exp_fromBlocks_zero_zero_one_zero]
  simp [NormedSpace.exp_zero]

/-- Ray scaling identity for `PaperLib.Matrix.spQGeoRetract`. -/
theorem spQGeoRetract_smul (t : ℝ) (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    spQGeoRetract X (t • Z) =
      (X * (NormedSpace.exp (t • spQGeoBlock X Z)).toBlocks₁₁ +
        Z * (NormedSpace.exp (t • spQGeoBlock X Z)).toBlocks₂₁) *
        NormedSpace.exp (t • (stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * Z))) := by
  by_cases ht : t = 0
  · subst ht; rw [zero_smul, spQGeoRetract_zero]
    have h11 : (1 : Matrix ((m ⊕ m) ⊕ (m ⊕ m)) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ).toBlocks₁₁ = 1 := by
      rw [← fromBlocks_one]; rfl
    have h21 : (1 : Matrix ((m ⊕ m) ⊕ (m ⊕ m)) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ).toBlocks₂₁ = 0 := by
      rw [← fromBlocks_one]; rfl
    simp [zero_smul, NormedSpace.exp_zero, h11, h21]
  · let D : Matrix ((m ⊕ m) ⊕ (m ⊕ m)) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ := Matrix.fromBlocks 1 0 0 (t • 1)
    let Dinv : Matrix ((m ⊕ m) ⊕ (m ⊕ m)) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ :=
      Matrix.fromBlocks 1 0 0 (t⁻¹ • 1)
    let u : (Matrix ((m ⊕ m) ⊕ (m ⊕ m)) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ)ˣ :=
      ⟨D, Dinv, by rw [fromBlocks_multiply]; simp [smul_smul, ht],
        by rw [fromBlocks_multiply]; simp [smul_smul, ht]⟩
    have hconj : spQGeoBlock X (t • Z) = Dinv * (t • spQGeoBlock X Z) * D := by
      dsimp only [D, Dinv]; rw [spQGeoBlock_def, spQGeoBlock_def, fromBlocks_smul,
        fromBlocks_multiply, fromBlocks_multiply]
      simp [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht]
    have hexp : NormedSpace.exp (spQGeoBlock X (t • Z)) =
        Dinv * NormedSpace.exp (t • spQGeoBlock X Z) * D :=
      hconj ▸ Matrix.exp_units_conj' u (t • spQGeoBlock X Z)
    let F := NormedSpace.exp (t • spQGeoBlock X Z)
    have hb1 : (Dinv * F * D).toBlocks₁₁ = F.toBlocks₁₁ := by
      conv_lhs => rw [(fromBlocks_toBlocks F).symm]
      dsimp only [D, Dinv]; rw [fromBlocks_multiply, fromBlocks_multiply]; simp
    have hb2 : (Dinv * F * D).toBlocks₂₁ = t⁻¹ • F.toBlocks₂₁ := by
      conv_lhs => rw [(fromBlocks_toBlocks F).symm]
      dsimp only [D, Dinv]; rw [fromBlocks_multiply, fromBlocks_multiply]; simp
    rw [spQGeoRetract_def, hexp, hb1, hb2, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_inv_cancel₀ ht, one_smul, Matrix.mul_smul, Matrix.mul_smul]

/-- For every `X ∈ symplecticStiefel m l ℝ` and `Z ∈ spTangentSubspace X`, `spQGeoRetract X Z`
belongs to `Matrix.symplecticStiefel m l ℝ`. -/
theorem spQGeoRetract_mem_symplecticStiefel {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (hZ : Z ∈ spTangentSubspace X) :
    spQGeoRetract X Z ∈ symplecticStiefel m l ℝ := by
  set W := Xᵀ * stdSymplecticJ l ℝ * Z; set Q := Zᵀ * stdSymplecticJ l ℝ * Z
  have hXJ : Xᵀ * stdSymplecticJ l ℝ * X = stdSymplecticJ m ℝ :=
    mem_symplecticStiefel_iff.mp hX
  have hW_symm : Wᵀ = W := isSymm_transpose_mul_sympJ_mul_of_mem_spTangent hZ
  have hZX : Zᵀ * stdSymplecticJ l ℝ * X = -W :=
    eq_neg_of_add_eq_zero_left (mem_spTangentSubspace_iff.mp hZ)
  have hQ_skew : Qᵀ = -Q := by
    simp only [Q, transpose_mul, transpose_transpose, transpose_stdSymplecticJ, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  have hJW_ham : (stdSymplecticJ m ℝ * W)ᵀ * stdSymplecticJ m ℝ +
      stdSymplecticJ m ℝ * (stdSymplecticJ m ℝ * W) = 0 := by
    rw [transpose_mul (stdSymplecticJ m ℝ) W, transpose_stdSymplecticJ, hW_symm]
    calc W * -stdSymplecticJ m ℝ * stdSymplecticJ m ℝ +
          stdSymplecticJ m ℝ * (stdSymplecticJ m ℝ * W)
        = -(W * (stdSymplecticJ m ℝ * stdSymplecticJ m ℝ)) +
            (stdSymplecticJ m ℝ * stdSymplecticJ m ℝ) * W := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [stdSymplecticJ_mul_stdSymplecticJ]; simp
  let M : Matrix ((m ⊕ m) ⊕ (m ⊕ m)) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ :=
    Matrix.fromBlocks (stdSymplecticJ m ℝ) W (-W) Q
  have hAM_skew : (spQGeoBlock X Z)ᵀ * M + M * spQGeoBlock X Z = 0 := by
    rw [show spQGeoBlock X Z =
        Matrix.fromBlocks (-(stdSymplecticJ m ℝ * W)) (stdSymplecticJ m ℝ * Q) 1
          (-(stdSymplecticJ m ℝ * W)) from rfl,
      fromBlocks_transpose, transpose_neg, transpose_mul (stdSymplecticJ m ℝ) W,
      transpose_mul (stdSymplecticJ m ℝ) Q, transpose_one, transpose_stdSymplecticJ,
      hW_symm, hQ_skew]
    dsimp only [M]; rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
    have hb11 : W * stdSymplecticJ m ℝ * stdSymplecticJ m ℝ + -W +
        (-(stdSymplecticJ m ℝ * (stdSymplecticJ m ℝ * W)) + W) = 0 := by
      rw [Matrix.mul_assoc W, ← Matrix.mul_assoc (stdSymplecticJ m ℝ),
        stdSymplecticJ_mul_stdSymplecticJ]; simp
    have hb12 : W * stdSymplecticJ m ℝ * W + Q +
        (stdSymplecticJ m ℝ * (stdSymplecticJ m ℝ * Q) +
          -(W * (stdSymplecticJ m ℝ * W))) = 0 := by
      rw [← Matrix.mul_assoc (stdSymplecticJ m ℝ), stdSymplecticJ_mul_stdSymplecticJ]
      simp [Matrix.mul_assoc]
    have hb21 : Q * stdSymplecticJ m ℝ * stdSymplecticJ m ℝ +
        -(W * stdSymplecticJ m ℝ * W) + (W * (stdSymplecticJ m ℝ * W) + Q) = 0 := by
      rw [Matrix.mul_assoc Q, stdSymplecticJ_mul_stdSymplecticJ]; simp [Matrix.mul_assoc]
    have hb22 : Q * stdSymplecticJ m ℝ * W + W * stdSymplecticJ m ℝ * Q +
        (-(W * (stdSymplecticJ m ℝ * Q)) + -(Q * (stdSymplecticJ m ℝ * W))) = 0 := by
      simp only [Matrix.mul_assoc]; abel
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.one_mul, Matrix.mul_one,
      hb11, hb12, hb21, hb22, fromBlocks_zero]
  let E := NormedSpace.exp (spQGeoBlock X Z)
  have hEME : (Eᵀ * M * E).toBlocks₁₁ = stdSymplecticJ m ℝ := by
    rw [transpose_exp_mul_self_of_skew hAM_skew]; rfl
  have hY₁ : X * E.toBlocks₁₁ + Z * E.toBlocks₂₁ ∈ symplecticStiefel m l ℝ := by
    rw [mem_symplecticStiefel_iff]
    have h11 : (Eᵀ * M * E).toBlocks₁₁ =
        E.toBlocks₁₁ᵀ * stdSymplecticJ m ℝ * E.toBlocks₁₁ + E.toBlocks₁₁ᵀ * W * E.toBlocks₂₁ -
          E.toBlocks₂₁ᵀ * W * E.toBlocks₁₁ + E.toBlocks₂₁ᵀ * Q * E.toBlocks₂₁ := by
      conv_lhs => rw [(fromBlocks_toBlocks E).symm]
      rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp only [toBlocks_fromBlocks₁₁, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
        sub_eq_add_neg, Matrix.mul_assoc]; abel
    calc (X * E.toBlocks₁₁ + Z * E.toBlocks₂₁)ᵀ * stdSymplecticJ l ℝ *
          (X * E.toBlocks₁₁ + Z * E.toBlocks₂₁)
        = E.toBlocks₁₁ᵀ * (Xᵀ * stdSymplecticJ l ℝ * X) * E.toBlocks₁₁ +
            E.toBlocks₁₁ᵀ * (Xᵀ * stdSymplecticJ l ℝ * Z) * E.toBlocks₂₁ +
            E.toBlocks₂₁ᵀ * (Zᵀ * stdSymplecticJ l ℝ * X) * E.toBlocks₁₁ +
            E.toBlocks₂₁ᵀ * (Zᵀ * stdSymplecticJ l ℝ * Z) * E.toBlocks₂₁ := by
          simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
      _ = _ := by
          rw [hXJ, hZX, h11]; simp only [W, Q, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
      _ = stdSymplecticJ m ℝ := hEME
  rw [spQGeoRetract_def]
  exact mul_mem_symplecticStiefel hY₁
    (mem_symplecticStiefel_self_iff.mpr (exp_mem_symplecticGroup_of_hamiltonian hJW_ham))

open scoped Matrix.Norms.Frobenius in
/-- `PaperLib.Matrix.spQGeoRetract` is globally smooth (`C^∞`). -/
theorem contDiff_spQGeoRetract :
    ContDiff ℝ ⊤ (Function.uncurry (spQGeoRetract (l := l) (m := m))) := by
  refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
  have hexp₄ : ContDiff ℝ ⊤ (NormedSpace.exp :
      Matrix ((m ⊕ m) ⊕ (m ⊕ m)) ((m ⊕ m) ⊕ (m ⊕ m)) ℝ → _) :=
    contDiff_iff_contDiffAt.mpr fun A ↦ (NormedSpace.exp_analytic A).contDiffAt
  have hexp₂ : ContDiff ℝ ⊤ (NormedSpace.exp : Matrix (m ⊕ m) (m ⊕ m) ℝ → _) :=
    contDiff_iff_contDiffAt.mpr fun A ↦ (NormedSpace.exp_analytic A).contDiffAt
  have hJW : ContDiffAt ℝ ⊤ (fun x : Matrix (l ⊕ l) (m ⊕ m) ℝ × Matrix (l ⊕ l) (m ⊕ m) ℝ ↦
      stdSymplecticJ m ℝ * (x.1ᵀ * stdSymplecticJ l ℝ * x.2)) p :=
    contDiffAt_matrix_mul (contDiffAt_const (c := stdSymplecticJ m ℝ)) (contDiffAt_matrix_mul
      (contDiffAt_matrix_mul (contDiffAt_matrix_transpose contDiffAt_fst)
        (contDiffAt_const (c := stdSymplecticJ l ℝ))) contDiffAt_snd)
  have hJQ : ContDiffAt ℝ ⊤ (fun x : Matrix (l ⊕ l) (m ⊕ m) ℝ × Matrix (l ⊕ l) (m ⊕ m) ℝ ↦
      stdSymplecticJ m ℝ * (x.2ᵀ * stdSymplecticJ l ℝ * x.2)) p :=
    contDiffAt_matrix_mul (contDiffAt_const (c := stdSymplecticJ m ℝ)) (contDiffAt_matrix_mul
      (contDiffAt_matrix_mul (contDiffAt_matrix_transpose contDiffAt_snd)
        (contDiffAt_const (c := stdSymplecticJ l ℝ))) contDiffAt_snd)
  have hBlock : ContDiffAt ℝ ⊤ (fun x : Matrix (l ⊕ l) (m ⊕ m) ℝ × Matrix (l ⊕ l) (m ⊕ m) ℝ ↦
      spQGeoBlock x.1 x.2) p := contDiffAt_matrix_of_entries fun r₁ r₂ ↦ by
    rcases r₁ with r₁ | r₁ <;> rcases r₂ with r₂ | r₂
    exacts [(contDiffAt_entry_of_matrix hJW r₁ r₂).neg, contDiffAt_entry_of_matrix hJQ r₁ r₂,
      contDiffAt_const, (contDiffAt_entry_of_matrix hJW r₁ r₂).neg]
  have hExpB := hexp₄.contDiffAt.comp p hBlock
  have hB11 := contDiffAt_matrix_of_entries fun i j ↦
    contDiffAt_entry_of_matrix hExpB (Sum.inl i) (Sum.inl j)
  have hB21 := contDiffAt_matrix_of_entries fun i j ↦
    contDiffAt_entry_of_matrix hExpB (Sum.inr i) (Sum.inl j)
  exact contDiffAt_matrix_mul (contDiffAt_matrix_add (contDiffAt_matrix_mul contDiffAt_fst hB11)
    (contDiffAt_matrix_mul contDiffAt_snd hB21)) (hexp₂.contDiffAt.comp p hJW)

open scoped Matrix.Norms.Frobenius in
/-- First-order tangency `(d/dt)|_{t=0} spQGeoRetract X (t • Z) = Z`. -/
theorem hasDerivAt_spQGeoRetract (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    HasDerivAt (fun t : ℝ ↦ spQGeoRetract X (t • Z)) Z 0 := by
  rw [show (fun t : ℝ ↦ spQGeoRetract X (t • Z)) = fun t : ℝ ↦
      (X * (NormedSpace.exp (t • spQGeoBlock X Z)).toBlocks₁₁ +
        Z * (NormedSpace.exp (t • spQGeoBlock X Z)).toBlocks₂₁) *
        NormedSpace.exp (t • (stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * Z))) from
    funext fun t ↦ spQGeoRetract_smul t X Z]
  set JW := stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * Z); set A := spQGeoBlock X Z
  have h11 : ∀ s k, HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • A)).toBlocks₁₁ s k)
      ((-JW) s k) 0 := fun s k ↦ by
    simpa [A, JW, spQGeoBlock_def, toBlocks₁₁] using
      hasDerivAt_exp_smul_entry A (Sum.inl s) (Sum.inl k)
  have h21 : ∀ s k, HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • A)).toBlocks₂₁ s k)
      ((1 : Matrix (m ⊕ m) (m ⊕ m) ℝ) s k) 0 := fun s k ↦ by
    simpa [A, spQGeoBlock_def, toBlocks₂₁] using
      hasDerivAt_exp_smul_entry A (Sum.inr s) (Sum.inl k)
  have hdL : ∀ i k, HasDerivAt (fun t : ℝ ↦
      (X * (NormedSpace.exp (t • A)).toBlocks₁₁ +
        Z * (NormedSpace.exp (t • A)).toBlocks₂₁) i k) ((-(X * JW) + Z) i k) 0 := fun i k ↦ by
    have ha := hasDerivAt_matrix_mul_entry (F := fun _ ↦ X) (F' := 0)
      (fun r c ↦ hasDerivAt_const 0 (X r c)) h11 i k
    have hb := hasDerivAt_matrix_mul_entry (F := fun _ ↦ Z) (F' := 0)
      (fun r c ↦ hasDerivAt_const 0 (Z r c)) h21 i k
    exact (hasDerivAt_real_add ha hb).congr_deriv (by simp [Matrix.mul_neg])
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  have htot := hasDerivAt_matrix_mul_entry hdL (hasDerivAt_exp_smul_entry JW) i j
  refine htot.congr_deriv ?_
  have hE11 : (NormedSpace.exp ((0 : ℝ) • A)).toBlocks₁₁ = 1 := by
    rw [zero_smul, NormedSpace.exp_zero, ← fromBlocks_one]; rfl
  have hE21 : (NormedSpace.exp ((0 : ℝ) • A)).toBlocks₂₁ = 0 := by
    rw [zero_smul, NormedSpace.exp_zero, ← fromBlocks_one]; rfl
  rw [hE11, hE21, zero_smul, NormedSpace.exp_zero]; simp

open scoped Matrix.Norms.Frobenius in
/-- `PaperLib.Matrix.spQGeoRetract` is a global retraction (`dom = U = Set.univ`) on
`Matrix.symplecticStiefel m l ℝ`. -/
theorem isLocalRetractionOn_spQGeoRetract :
    PaperLib.Optimization.IsLocalRetractionOn (symplecticStiefel m l ℝ) spTangentSubspace
      Set.univ Set.univ spQGeoRetract := by
  rw [PaperLib.Optimization.isLocalRetractionOn_iff]
  exact ⟨isOpen_univ, Set.Subset.rfl, contDiff_spQGeoRetract.contDiffOn.of_le le_top,
    fun X _ ↦ spQGeoRetract_zero X,
    fun _ hX _ hZ _ ↦ spQGeoRetract_mem_symplecticStiefel hX hZ,
    fun X _ Z _ ↦ hasDerivAt_spQGeoRetract X Z⟩
end QuasiGeodesicRetraction

/-! ### 4. `Fin`-Indexed Counterparts -/

section FinCounterparts
variable {n k : ℕ}

/-- The `Fin`-indexed tangent space `{Z | Zᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * Z = 0}`
to `PaperLib.Matrix.spStiefelFinSet n k` at `X`. -/
def spTangentFinSubspace (X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    Submodule ℝ (Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) where
  carrier := {Z | Zᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * Z = 0}
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * (A + B) = 0
    have hA' : Aᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * A = 0 := hA
    have hB' : Bᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * B = 0 := hB
    rw [transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
      show Aᵀ * sympJFin n ℝ * X + Bᵀ * sympJFin n ℝ * X +
        (Xᵀ * sympJFin n ℝ * A + Xᵀ * sympJFin n ℝ * B) =
        (Aᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * A) +
        (Bᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * B) by abel, hA', hB', add_zero]
  zero_mem' := by
    change (0 : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ)ᵀ * sympJFin n ℝ * X +
      Xᵀ * sympJFin n ℝ * 0 = 0; simp
  smul_mem' c {A} hA := by
    change (c • A)ᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * (c • A) = 0
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      show Aᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * A = 0 from hA, smul_zero]

theorem spTangentFinSubspace_def (X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    (spTangentFinSubspace X : Set (Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ)) =
      {Z | Zᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * Z = 0} := by rfl

@[simp, grind =] theorem mem_spTangentFinSubspace_iff
    {X Z : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ} :
    Z ∈ spTangentFinSubspace X ↔ Zᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * Z = 0 := Iff.rfl

theorem mem_spTangentFinSubspace_iff_reindex {X Z : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ} :
    Z ∈ spTangentFinSubspace X ↔
      Z.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k) ∈
        spTangentSubspace (X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k)) := by
  have heq : (Z.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))ᵀ *
        stdSymplecticJ (Fin n) ℝ *
        X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k) +
      (X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))ᵀ * stdSymplecticJ (Fin n) ℝ *
        Z.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k) =
      (Zᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * Z).reindex
        (finTwoMulEquivSum k) (finTwoMulEquivSum k) := by
    rw [← sympJFin_reindex n ℝ]; simp only [reindex_apply, transpose_submatrix, submatrix_mul_equiv]
    rfl
  rw [mem_spTangentFinSubspace_iff, mem_spTangentSubspace_iff, heq]
  exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by
    ext i j; simpa using congrFun (congrFun h (finTwoMulEquivSum k i)) (finTwoMulEquivSum k j)⟩

private lemma reindex_symm_reindex_self {p₁ p₂ q₁ q₂ : Type*} (e₁ : p₁ ≃ p₂) (e₂ : q₁ ≃ q₂)
    (M : Matrix p₂ q₂ ℝ) : (M.reindex e₁.symm e₂.symm).reindex e₁ e₂ = M := by ext i j; simp

/-- `Fin`-indexed domain of the symplectic Cayley retraction via
`PaperLib.Matrix.finTwoMulEquivSum`. -/
def spCayleyDomFin (n k : ℕ) :
    Set (Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ × Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :=
  {p | (p.1.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k),
    p.2.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k)) ∈ spCayleyDom (Fin n) (Fin k)}

/-- `Fin`-indexed symplectic Cayley retraction on `PaperLib.Matrix.spStiefelFinSet n k`. -/
noncomputable def spCayleyRetractFin (X Z : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ :=
  (spCayleyRetract (X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))
    (Z.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))).reindex
    (finTwoMulEquivSum n).symm (finTwoMulEquivSum k).symm

/-- `Fin`-indexed symplectic quasi-geodesic retraction on `PaperLib.Matrix.spStiefelFinSet n k`. -/
noncomputable def spQGeoRetractFin (X Z : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ :=
  (spQGeoRetract (X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))
    (Z.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))).reindex
    (finTwoMulEquivSum n).symm (finTwoMulEquivSum k).symm

theorem spCayleyDomFin_def (n k : ℕ) : spCayleyDomFin n k =
    {p : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ × Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ |
      (p.1.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k),
        p.2.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k)) ∈
        spCayleyDom (Fin n) (Fin k)} := by rfl

@[simp, grind =] theorem mem_spCayleyDomFin_iff
    {p : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ × Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ} :
    p ∈ spCayleyDomFin n k ↔
      (p.1.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k),
        p.2.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k)) ∈
        spCayleyDom (Fin n) (Fin k) := Iff.rfl

theorem spCayleyRetractFin_def (X Z : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    spCayleyRetractFin X Z =
      (spCayleyRetract (X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))
        (Z.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))).reindex
        (finTwoMulEquivSum n).symm (finTwoMulEquivSum k).symm := by rfl

theorem spQGeoRetractFin_def (X Z : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    spQGeoRetractFin X Z =
      (spQGeoRetract (X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))
        (Z.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))).reindex
        (finTwoMulEquivSum n).symm (finTwoMulEquivSum k).symm := by rfl

@[simp, grind =] theorem spCayleyRetractFin_zero (X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    spCayleyRetractFin X 0 = X := by rw [spCayleyRetractFin_def]; simp

@[simp, grind =] theorem spQGeoRetractFin_zero (X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    spQGeoRetractFin X 0 = X := by rw [spQGeoRetractFin_def]; simp

theorem spCayleyRetractFin_mem_spStiefelFinSet {X Z : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ}
    (hX : X ∈ spStiefelFinSet n k) (hdom : (X, Z) ∈ spCayleyDomFin n k) :
    spCayleyRetractFin X Z ∈ spStiefelFinSet n k := by
  have hdom' : (X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k),
      Z.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k)) ∈ spCayleyDom (Fin n) (Fin k) := hdom
  have hmem := spCayleyRetract_mem_symplecticStiefel (mem_spStiefelFinSet_iff_reindex.mp hX) hdom'
  rw [spCayleyRetractFin_def]
  generalize spCayleyRetract (X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))
    (Z.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k)) = Y at hmem ⊢
  rwa [mem_spStiefelFinSet_iff_reindex, reindex_symm_reindex_self]

theorem spQGeoRetractFin_mem_spStiefelFinSet {X Z : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ}
    (hX : X ∈ spStiefelFinSet n k) (hZ : Z ∈ spTangentFinSubspace X) :
    spQGeoRetractFin X Z ∈ spStiefelFinSet n k := by
  have hmem := spQGeoRetract_mem_symplecticStiefel (mem_spStiefelFinSet_iff_reindex.mp hX)
    (mem_spTangentFinSubspace_iff_reindex.mp hZ)
  rw [spQGeoRetractFin_def]
  generalize spQGeoRetract (X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k))
    (Z.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k)) = Y at hmem ⊢
  rwa [mem_spStiefelFinSet_iff_reindex, reindex_symm_reindex_self]

open scoped Matrix.Norms.Frobenius in
/-- `PaperLib.Matrix.spCayleyRetractFin` is a local retraction on
`PaperLib.Matrix.spStiefelFinSet n k`. -/
theorem isLocalRetractionOn_spCayleyRetractFin (n k : ℕ) :
    PaperLib.Optimization.IsLocalRetractionOn (spStiefelFinSet n k) spTangentFinSubspace
      (spCayleyDomFin n k) (spCayleyDomFin n k) spCayleyRetractFin :=
  let L := (Matrix.reindexLinearEquiv ℝ ℝ (finTwoMulEquivSum n).symm
    (finTwoMulEquivSum k).symm).toContinuousLinearEquiv
  isLocalRetractionOn_of_cle L isLocalRetractionOn_spCayleyRetract
    (fun _ ↦ mem_spStiefelFinSet_iff_reindex) (fun _ _ ↦ mem_spTangentFinSubspace_iff_reindex)
    (fun _ ↦ mem_spCayleyDomFin_iff) (fun _ ↦ mem_spCayleyDomFin_iff) spCayleyRetractFin_def

open scoped Matrix.Norms.Frobenius in
/-- `PaperLib.Matrix.spQGeoRetractFin` is a global retraction on
`PaperLib.Matrix.spStiefelFinSet n k`. -/
theorem isLocalRetractionOn_spQGeoRetractFin (n k : ℕ) :
    PaperLib.Optimization.IsLocalRetractionOn (spStiefelFinSet n k) spTangentFinSubspace
      Set.univ Set.univ spQGeoRetractFin :=
  let L := (Matrix.reindexLinearEquiv ℝ ℝ (finTwoMulEquivSum n).symm
    (finTwoMulEquivSum k).symm).toContinuousLinearEquiv
  isLocalRetractionOn_of_cle L isLocalRetractionOn_spQGeoRetract
    (fun _ ↦ mem_spStiefelFinSet_iff_reindex) (fun _ _ ↦ mem_spTangentFinSubspace_iff_reindex)
    (fun _ ↦ by simp) (fun _ ↦ by simp) spQGeoRetractFin_def
end FinCounterparts

/-! ### 5. Explicit Non-Degenerate Witnesses and Cayley Domain Separation -/

section Witnesses
/-- Explicit non-degenerate retraction witnesses on `Sp(2, 4)` (`Fin 2 ⊕ Fin 2` × `Fin 1 ⊕ Fin 1`)
together with sharp Cayley vs. quasi-geodesic domain separation on `Fin 1 ⊕ Fin 1`. -/
private theorem spRetraction_witness_fin2_fin1 :
    let X : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun i j ↦ match i, j with
      | Sum.inl 0, Sum.inl 0 => 1 | Sum.inl 1, Sum.inl 0 => 1
      | Sum.inr 0, Sum.inr 0 => 1 | _, _ => 0
    let Z₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun i j ↦ match i, j with
      | Sum.inr 1, Sum.inl 0 => 1 | Sum.inl 0, Sum.inr 0 => 1
      | Sum.inl 1, Sum.inr 0 => 1 | _, _ => 0
    let Z₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-2 : ℝ)))
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 1 ⊕ Fin 1) ∧
      X ∈ symplecticStiefel (Fin 1) (Fin 2) ℝ ∧ Xᵀ * X ≠ 1 ∧ Z₀ ≠ 0 ∧
      Z₀ ∈ spTangentSubspace X ∧
      (X, Z₀) ∈ spCayleyDom (Fin 2) (Fin 1) ∧ IsUnit (spCayleyK X Z₀) ∧
      spCayleyRetract X Z₀ ∈ symplecticStiefel (Fin 1) (Fin 2) ℝ ∧
      spCayleyRetract X Z₀ ≠ X ∧
      spQGeoRetract X Z₀ ∈ symplecticStiefel (Fin 1) (Fin 2) ℝ ∧
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈ symplecticStiefel (Fin 1) (Fin 1) ℝ ∧
      Z₁ ∈ spTangentSubspace (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∧
      ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ), Z₁) ∉ spCayleyDom (Fin 1) (Fin 1) ∧
      spQGeoRetract (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) Z₁ ∈
        symplecticStiefel (Fin 1) (Fin 1) ℝ := by
  intro X Z₀ Z₁
  have hX : X ∈ symplecticStiefel (Fin 1) (Fin 2) ℝ := by
    rw [mem_symplecticStiefel_iff]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [X, stdSymplecticJ_def, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
  have hZ₀_tan : Z₀ ∈ spTangentSubspace X := by
    rw [mem_spTangentSubspace_iff]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [X, Z₀, stdSymplecticJ_def, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
  have hZ₀_ne : Z₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrFun h (Sum.inr 1)) (Sum.inl 0); simp [Z₀] at h1
  have hH_eq : spCayleyH X Z₀ = Matrix.of fun i j ↦ match i, j with
      | Sum.inr 0, Sum.inl 0 => -1 | Sum.inr 1, Sum.inl 0 => 1 | _, _ => 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [spCayleyH_def, X, Z₀, stdSymplecticJ_def, Matrix.mul_apply,
        Fintype.sum_sum_type, Function.swap]
  have hK_eq : spCayleyK X Z₀ = Matrix.of fun i j ↦ match i, j with
      | Sum.inl 0, Sum.inl 0 => 1 | Sum.inl 0, Sum.inr 0 => -1 / 2
      | Sum.inr 0, Sum.inl 0 => -1 / 2 | Sum.inr 0, Sum.inr 0 => 1 := by
    rw [spCayleyK_def, hH_eq]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [X, Z₀, stdSymplecticJ_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Function.swap] <;> norm_num
  have hK_unit : IsUnit (spCayleyK X Z₀) := by
    let Kinv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun i j ↦ match i, j with
      | Sum.inl 0, Sum.inl 0 => 4 / 3 | Sum.inl 0, Sum.inr 0 => 2 / 3
      | Sum.inr 0, Sum.inl 0 => 2 / 3 | Sum.inr 0, Sum.inr 0 => 4 / 3
    refine ⟨⟨spCayleyK X Z₀, Kinv, ?_, ?_⟩, rfl⟩ <;>
      { rw [hK_eq]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [Kinv, Matrix.mul_apply, Fintype.sum_sum_type] <;> norm_num }
  have hdom₀ : (X, Z₀) ∈ spCayleyDom (Fin 2) (Fin 1) :=
    (isUnit_spCayleyK_iff_mem_spCayleyDom hX hZ₀_tan).mp hK_unit
  have hCay_ne : spCayleyRetract X Z₀ ≠ X := fun heq ↦ by
    rw [spCayleyRetract_eq_bendZ hX hZ₀_tan hdom₀] at heq
    have hK_l := (mul_inv_and_inv_mul_of_isUnit hK_unit).2
    have hmul := congrArg (· * spCayleyK X Z₀) heq
    generalize hK_gen : spCayleyK X Z₀ = K at hK_l hmul
    rw [Matrix.add_mul, Matrix.mul_assoc, hK_l, Matrix.mul_one, ← hK_gen] at hmul
    have hentry := congrFun (congrFun hmul (Sum.inr 1)) (Sum.inl 0)
    rw [hH_eq, hK_eq] at hentry; simp [X, Matrix.mul_apply] at hentry
  have h1_mem : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈
      symplecticStiefel (Fin 1) (Fin 1) ℝ := by simp [mem_symplecticStiefel_iff]
  have hZ₁_tan : Z₁ ∈ spTangentSubspace (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    rw [mem_spTangentSubspace_iff]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Z₁, stdSymplecticJ_def, Matrix.mul_apply, Fintype.sum_sum_type]
  have hZ₁_not_dom :
      ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ), Z₁) ∉ spCayleyDom (Fin 1) (Fin 1) := by
    rw [← isUnit_spCayleyK_iff_mem_spCayleyDom h1_mem hZ₁_tan]; rintro ⟨u, hu⟩
    have hrow := congrFun (congrFun u.val_inv (Sum.inl 0)) (Sum.inl 0)
    rw [hu, Matrix.mul_apply, Fintype.sum_sum_type] at hrow
    simp [spCayleyK_def, spCayleyH_def, Z₁, stdSymplecticJ_def, Matrix.mul_apply,
      Fintype.sum_sum_type] at hrow
  exact ⟨inferInstance, inferInstance, hX,
    fun h ↦ by have h00 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
               simp [X, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap] at h00,
    hZ₀_ne, hZ₀_tan, hdom₀, hK_unit, spCayleyRetract_mem_symplecticStiefel hX hdom₀, hCay_ne,
    spQGeoRetract_mem_symplecticStiefel hX hZ₀_tan, h1_mem, hZ₁_tan, hZ₁_not_dom,
    spQGeoRetract_mem_symplecticStiefel h1_mem hZ₁_tan⟩
end Witnesses

end PaperLib.Matrix
