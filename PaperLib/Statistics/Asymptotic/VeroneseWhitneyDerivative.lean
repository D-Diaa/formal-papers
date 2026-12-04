/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Asymptotic.VeroneseWhitney

import Mathlib.Analysis.Calculus.Implicit

/-!
# Smoothness and Fréchet Derivative of the Veronese–Whitney Farthest-Point Projection

This module establishes local $\alpha$-nonfocality and Fréchet differentiability of the
farthest-point projection onto the Veronese–Whitney image of complex projective space
`TauCeti.ComplexProjectiveSpace q` at Hermitian matrices with a simple smallest eigenvalue,
together with its explicit spectral-gap differential operator in Kent's real orthonormal basis.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `ProbabilityTheory.vwFarthestFDeriv`: explicit continuous `ℝ`-linear differential operator of
  the farthest-point projection at a Hermitian matrix `v = u diag(eig) uᴴ` with simple smallest
  eigenvalue `eig 0`.

## Main results

- `ProbabilityTheory.vwFarthestFDeriv_val`: matrix-entry evaluation of `vwFarthestFDeriv`.
- `ProbabilityTheory.eventually_isAlphaNonfocal_veroneseWhitneyEmbed`: spectral-gap perturbation
  showing `IsAlphaNonfocal (veroneseWhitneyEmbed q)` holds on a neighborhood of `v`.
- `ProbabilityTheory.hasFDerivAt_farthestProj_veroneseWhitneyEmbed`: Fréchet differentiability of
  `farthestProj (Set.range (veroneseWhitneyEmbed q))` at `v` with derivative
  `vwFarthestFDeriv q eig u`.
- `ProbabilityTheory.vwFarthestFDeriv_kentBasisDiag`,
  `ProbabilityTheory.vwFarthestFDeriv_kentBasisSym`,
  `ProbabilityTheory.vwFarthestFDeriv_kentBasisSkew`: action and diagonalization of
  `vwFarthestFDeriv q eig u` on the unitary-rotated Kent orthonormal basis.
- `ProbabilityTheory.exists_vwFarthestFDeriv_witness_cp1`: active non-vacuity witness on `ℂP¹`
  (`q = 1`) at `v = diag(0, 1)`.

## References

- J. T. Kent, *The complex Bingham distribution and shape analysis*, J. R. Stat. Soc. Ser. B
  Stat. Methodol. **56** (1994), 285–299, doi:10.1111/j.2517-6161.1994.tb01978.x.
- R. Bhattacharya and V. Patrangenaru, *Large sample theory of intrinsic and extrinsic sample
  means on manifolds—II*, Ann. Statist. **33** (2005), 1225–1259,
  doi:10.1214/009053605000000093.
- A. Bhattacharya and R. Bhattacharya, *Nonparametric Inference on Manifolds*, Cambridge
  University Press, 2012, doi:10.1017/cbo9781139094764.
- V. Patrangenaru and L. Ellingson, *Nonparametric Statistics on Manifolds and Their Applications
  to Object Data Analysis*, CRC Press, 2015, doi:10.1201/b18969.
- I. L. Dryden and K. V. Mardia, *Statistical Shape Analysis, with Applications in R*, Wiley,
  2016, doi:10.1002/9781119072492.
- Y. Wang, V. Patrangenaru, and R. Guo, *A central limit theorem for extrinsic antimeans and
  estimation of Veronese–Whitney means and antimeans on planar Kendall shape spaces*,
  J. Multivariate Anal. **178** (2020), 104600, doi:10.1016/j.jmva.2020.104600.
-/

public section

open Matrix Metric Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace ProbabilityTheory

private lemma star_dotProduct_mulVec_conj {q : ℕ} (H : HermitianMatrix q)
    (x y : Fin (q + 1) → ℂ) :
    star (star y ⬝ᵥ H.val *ᵥ x) = star x ⬝ᵥ H.val *ᵥ y := by
  have hH : ∀ i j, star (H.val i j) = H.val j i := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun H.isHermitian.eq j) i
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, hH, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma star_dotProduct_self_of_mem_sphere {q : ℕ}
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    star z.1.ofLp ⬝ᵥ z.1.ofLp = 1 := by
  have h1 : ⟪z.1, z.1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp z.2]; simp
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
  exact h1

private noncomputable def normalizeToSphere {q : ℕ} (v : Fin (q + 1) → ℂ) (hv : v ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1 :=
  let vLp : EuclideanSpace ℂ (Fin (q + 1)) := WithLp.toLp 2 v
  have hvLp : vLp ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  ⟨(‖vLp‖⁻¹ : ℝ) • vLp, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvLp)]⟩

private lemma normalizeToSphere_ofLp {q : ℕ} (v : Fin (q + 1) → ℂ) (hv : v ≠ 0) :
    (normalizeToSphere v hv).1.ofLp = (‖WithLp.toLp 2 v‖⁻¹ : ℝ) • v := rfl

private lemma exists_unit_mem_minEigenspace {q : ℕ} (A : HermitianMatrix q) :
    ∃ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1,
      z.1.ofLp ∈ A.isHermitian.minEigenspace := by
  have hpos : 0 < Module.finrank ℂ A.isHermitian.minEigenspace :=
    A.isHermitian.finrank_minEigenspace_pos
  have hne_bot : A.isHermitian.minEigenspace ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨normalizeToSphere v hv_ne, ?_⟩
  rw [normalizeToSphere_ofLp, ← Complex.coe_smul]
  exact A.isHermitian.minEigenspace.smul_mem _ hv_mem

/-! ### Smoothness and Fréchet Derivative of `farthestProj` -/

section FarthestFDerivDef

/-- The continuous `ℝ`-linear Fréchet derivative of the Veronese–Whitney farthest-point
projection at a Hermitian matrix `v = u diag(eig) uᴴ` with simple smallest eigenvalue `eig 0`. -/
@[expose]
noncomputable def vwFarthestFDeriv (q : ℕ) (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) :
    HermitianMatrix q →L[ℝ] HermitianMatrix q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦
        { val := -∑ a : Fin q,
            (((eig a.succ - eig 0)⁻¹ : ℝ) : ℂ) •
              ((star (u.val.col a.succ) ⬝ᵥ H.val *ᵥ u.val.col 0) •
                  Matrix.vecMulVec (u.val.col a.succ) (star (u.val.col 0)) +
                (star (u.val.col 0) ⬝ᵥ H.val *ᵥ u.val.col a.succ) •
                  Matrix.vecMulVec (u.val.col 0) (star (u.val.col a.succ)))
          isHermitian := by
            rw [Matrix.IsHermitian]; ext i j
            have hconj (a : Fin q) :
                star (star (u.val.col a.succ) ⬝ᵥ H.val *ᵥ u.val.col 0) =
                  star (u.val.col 0) ⬝ᵥ H.val *ᵥ u.val.col a.succ :=
              star_dotProduct_mulVec_conj H (u.val.col 0) (u.val.col a.succ)
            have hconj' (a : Fin q) :
                star (star (u.val.col 0) ⬝ᵥ H.val *ᵥ u.val.col a.succ) =
                  star (u.val.col a.succ) ⬝ᵥ H.val *ᵥ u.val.col 0 := by
              rw [← hconj a]; exact star_star _
            simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.sum_apply,
              Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
              smul_eq_mul, star_neg, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
              starRingEnd_self_apply, star_add, hconj, hconj']
            congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring }
      map_add' := fun H₁ H₂ ↦ by
        apply HermitianMatrix.ext; ext i j
        simp only [HermitianMatrix.add_val, Matrix.add_mulVec, dotProduct_add,
          Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
          ← Finset.sum_add_distrib, ← neg_add]
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
      map_smul' := fun r H ↦ by
        apply HermitianMatrix.ext; ext i j
        simp only [HermitianMatrix.smul_val, Matrix.smul_mulVec, dotProduct_smul,
          RingHom.id_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.add_apply, smul_eq_mul, Finset.mul_sum, mul_neg]
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring }

/-- Matrix-entry evaluation of `vwFarthestFDeriv q eig u H`. -/
theorem vwFarthestFDeriv_val (q : ℕ) (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (H : HermitianMatrix q) :
    (vwFarthestFDeriv q eig u H).val =
      -∑ a : Fin q,
        (((eig a.succ - eig 0)⁻¹ : ℝ) : ℂ) •
          ((star (u.val.col a.succ) ⬝ᵥ H.val *ᵥ u.val.col 0) •
              Matrix.vecMulVec (u.val.col a.succ) (star (u.val.col 0)) +
            (star (u.val.col 0) ⬝ᵥ H.val *ᵥ u.val.col a.succ) •
              Matrix.vecMulVec (u.val.col 0) (star (u.val.col a.succ))) := by
  simp [vwFarthestFDeriv]

private lemma star_dotProduct_comm {q : ℕ} (x y : Fin (q + 1) → ℂ) :
    star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
  simp [dotProduct, mul_comm]

private lemma unitary_star_col_dotProduct_col {q : ℕ}
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (i j : Fin (q + 1)) :
    star (u.val.col i) ⬝ᵥ u.val.col j = if i = j then 1 else 0 := by
  have hu : u.valᴴ * u.val = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp u.2
  have hij := congrFun (congrFun hu i) j
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using hij

private lemma unitary_conjTranspose_mulVec_col {q : ℕ}
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (c : Fin (q + 1)) :
    u.valᴴ *ᵥ u.val.col c = Pi.single c 1 := by
  ext i
  have h := unitary_star_col_dotProduct_col u i c
  simpa [Matrix.conjTranspose_apply, mulVec, dotProduct, Pi.single_apply] using h

private lemma unitary_col_completeness {q : ℕ}
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (x : Fin (q + 1) → ℂ) :
    ∑ i : Fin (q + 1), (star (u.val.col i) ⬝ᵥ x) • u.val.col i = x := by
  have hu : u.val * u.valᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp u.2
  ext r
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, dotProduct, Pi.star_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (k : Fin (q + 1)) :
      ∑ i : Fin (q + 1), star (u.val k i) * x k * u.val r i =
        (u.val * u.valᴴ) r k * x k := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  simp_rw [hinner, hu, Matrix.one_apply]; simp

private lemma unitaryConj_single_eq_vecMulVec {q : ℕ}
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (a b : Fin (q + 1)) :
    u.val * Matrix.single a b 1 * u.valᴴ =
      Matrix.vecMulVec (u.val.col a) (star (u.val.col b)) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.col_apply, ite_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul]

private lemma unitaryConj_single_mulVec_col {q : ℕ}
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (a b c : Fin (q + 1)) :
    (u.val * Matrix.single a b 1 * u.valᴴ) *ᵥ u.val.col c =
      (if b = c then 1 else 0) • u.val.col a := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    unitary_conjTranspose_mulVec_col]
  ext i
  by_cases hbc : b = c
  · subst hbc; simp [Matrix.single_apply, mulVec, dotProduct, Pi.single_apply]
  · simp [Matrix.single_apply, mulVec, dotProduct, Pi.single_apply, hbc]

private lemma diag_mulVec_col {q : ℕ} (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (v : HermitianMatrix q)
    (hv : v.val = u.val * Matrix.diagonal (RCLike.ofReal ∘ eig) * u.valᴴ) (i : Fin (q + 1)) :
    v.val *ᵥ u.val.col i = (eig i : ℂ) • u.val.col i := by
  rw [hv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitary_conjTranspose_mulVec_col]
  have h2 : Matrix.diagonal (RCLike.ofReal ∘ eig) *ᵥ Pi.single i (1 : ℂ) =
      (eig i : ℂ) • Pi.single i 1 := by
    ext k; by_cases hki : k = i <;> simp [hki]
  rw [h2, Matrix.mulVec_smul]
  congr 1; ext r; simp [mulVec, dotProduct, Pi.single_apply]

private noncomputable def bilinInnerRe (q : ℕ) :
    (Fin (q + 1) → ℂ) →L[ℝ] (Fin (q + 1) → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun y ↦ RCLike.re (star x ⬝ᵥ y)
            map_add' := fun y₁ y₂ ↦ by simp [dotProduct_add]
            map_smul' := fun r y ↦ by simp [dotProduct_smul] }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [star_add, add_dotProduct]
      map_smul' := fun r x ↦ by
        ext y
        change RCLike.re (star ((r : ℂ) • x) ⬝ᵥ y) = r * RCLike.re (star x ⬝ᵥ y)
        simp [smul_dotProduct] }

private lemma bilinInnerRe_symm {q : ℕ} (x y : Fin (q + 1) → ℂ) :
    bilinInnerRe q x y = bilinInnerRe q y x := by
  simp only [bilinInnerRe, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [← star_dotProduct_comm y x, RCLike.star_def, RCLike.conj_re]

private lemma bilinInnerRe_self_eq_norm_sq {q : ℕ} (w : Fin (q + 1) → ℂ) :
    bilinInnerRe q w w = ‖WithLp.toLp 2 w‖ ^ 2 := by
  simp only [bilinInnerRe, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hreal : (star w ⬝ᵥ w).im = 0 := by simp [dotProduct, mul_comm]
  have heq : ((RCLike.re (star w ⬝ᵥ w) : ℝ) : ℂ) = star w ⬝ᵥ w :=
    Complex.ext rfl hreal.symm
  rw [← Complex.ofReal_inj, heq, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ 2).symm

private lemma exists_spectral_gap {m : ℕ} {eig : Fin (m + 2) → ℝ}
    (hgap : ∀ a : Fin (m + 1), eig 0 < eig a.succ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin (m + 1), eig 0 + δ ≤ eig a.succ := by
  refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun a : Fin (m + 1) ↦ eig a.succ - eig 0), ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]; intro a _; linarith [hgap a]
  · intro a
    have hle := Finset.inf'_le (f := fun b : Fin (m + 1) ↦ eig b.succ - eig 0) (Finset.mem_univ a)
    linarith

private lemma rayleigh_gap_col_zero_bound {m : ℕ} (eig : Fin (m + 2) → ℝ)
    (u : Matrix.unitaryGroup (Fin (m + 2)) ℂ) (v : HermitianMatrix (m + 1))
    (hv : v.val = u.val * Matrix.diagonal (RCLike.ofReal ∘ eig) * u.valᴴ)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ a : Fin (m + 1), eig 0 + δ ≤ eig a.succ)
    {A : HermitianMatrix (m + 1)} (hA : ‖A - v‖ < δ / 4)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1)
    (hz : z.1.ofLp ∈ A.isHermitian.minEigenspace) :
    1 / 2 < ‖star (u.val.col 0) ⬝ᵥ z.1.ofLp‖ ^ 2 := by
  let u₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 :=
    ⟨WithLp.toLp 2 (u.val.col 0), by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        ← bilinInnerRe_self_eq_norm_sq]
      simp [bilinInnerRe, unitary_star_col_dotProduct_col]⟩
  have hquad (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1) :
      |RCLike.re (star w.1.ofLp ⬝ᵥ (A - v).val *ᵥ w.1.ofLp)| ≤ ‖A - v‖ := by
    have hinner : RCLike.re (star w.1.ofLp ⬝ᵥ (A - v).val *ᵥ w.1.ofLp) =
        ⟪A - v, veroneseWhitneyEmbed (m + 1) (TauCeti.ComplexProjectiveSpace.mk _ w)⟫_ℝ := by
      rw [HermitianMatrix.inner_eq_re_trace_mul, veroneseWhitneyEmbed_mk]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hinner]
    calc |⟪A - v, veroneseWhitneyEmbed (m + 1) (TauCeti.ComplexProjectiveSpace.mk _ w)⟫_ℝ|
        ≤ ‖A - v‖ * ‖veroneseWhitneyEmbed (m + 1) (TauCeti.ComplexProjectiveSpace.mk _ w)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖A - v‖ := by rw [norm_veroneseWhitneyEmbed, mul_one]
  have hmin_le : A.isHermitian.minEigenvalue ≤ eig 0 + ‖A - v‖ := by
    have h1 := minEigenvalue_le_re_dotProduct_mulVec A u₀
    have hv0 : RCLike.re (star u₀.1.ofLp ⬝ᵥ v.val *ᵥ u₀.1.ofLp) = eig 0 := by
      change RCLike.re (star (u.val.col 0) ⬝ᵥ v.val *ᵥ u.val.col 0) = eig 0
      rw [diag_mulVec_col eig u v hv 0, dotProduct_smul, unitary_star_col_dotProduct_col]; simp
    have hb := (abs_le.mp (hquad u₀)).2
    simp only [HermitianMatrix.sub_val, Matrix.sub_mulVec, dotProduct_sub, map_sub] at hb
    linarith
  have hmin_eq : A.isHermitian.minEigenvalue = RCLike.re (star z.1.ofLp ⬝ᵥ A.val *ᵥ z.1.ofLp) :=
    ((re_dotProduct_mulVec_eq_minEigenvalue_iff A z).mpr hz).symm
  have hdecomp : z.1.ofLp =
      ∑ i : Fin (m + 2), (star (u.val.col i) ⬝ᵥ z.1.ofLp) • u.val.col i :=
    (unitary_col_completeness u z.1.ofLp).symm
  have hv_apply : v.val *ᵥ z.1.ofLp =
      ∑ i : Fin (m + 2),
        (star (u.val.col i) ⬝ᵥ z.1.ofLp * (eig i : ℂ)) • u.val.col i := by
    conv_lhs => rw [hdecomp]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, diag_mulVec_col eig u v hv, smul_smul]
  have hre_v : RCLike.re (star z.1.ofLp ⬝ᵥ v.val *ᵥ z.1.ofLp) =
      ∑ i : Fin (m + 2), eig i * ‖star (u.val.col i) ⬝ᵥ z.1.ofLp‖ ^ 2 := by
    rw [hv_apply, dotProduct_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, ← star_dotProduct_comm (u.val.col i) z.1.ofLp]
    have hst : star (u.val.col i) ⬝ᵥ z.1.ofLp * (eig i : ℂ) *
          star (star (u.val.col i) ⬝ᵥ z.1.ofLp) =
        (((eig i * ‖star (u.val.col i) ⬝ᵥ z.1.ofLp‖ ^ 2 : ℝ)) : ℂ) := by
      rw [mul_right_comm, Complex.star_def, RCLike.mul_conj, mul_comm, Complex.ofReal_mul]; simp
    rw [hst]; rfl
  have hsum1 : ∑ i : Fin (m + 2), ‖star (u.val.col i) ⬝ᵥ z.1.ofLp‖ ^ 2 = 1 := by
    have h1 : ((∑ i : Fin (m + 2), ‖star (u.val.col i) ⬝ᵥ z.1.ofLp‖ ^ 2 : ℝ) : ℂ) =
        star z.1.ofLp ⬝ᵥ z.1.ofLp := by
      calc ((∑ i : Fin (m + 2), ‖star (u.val.col i) ⬝ᵥ z.1.ofLp‖ ^ 2 : ℝ) : ℂ)
          = ∑ i : Fin (m + 2), star (u.val.col i) ⬝ᵥ z.1.ofLp *
              star (star (u.val.col i) ⬝ᵥ z.1.ofLp) := by
            rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Complex.star_def, RCLike.mul_conj]; norm_cast
        _ = star z.1.ofLp ⬝ᵥ ∑ i : Fin (m + 2),
              (star (u.val.col i) ⬝ᵥ z.1.ofLp) • u.val.col i := by
            rw [dotProduct_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [dotProduct_smul, smul_eq_mul, ← star_dotProduct_comm (u.val.col i) z.1.ofLp]
        _ = star z.1.ofLp ⬝ᵥ z.1.ofLp := by rw [← hdecomp]
    rw [star_dotProduct_self_of_mem_sphere] at h1
    exact Complex.ofReal_injective (h1.trans Complex.ofReal_one.symm)
  rw [Fin.sum_univ_succ] at hre_v hsum1
  set rest := ∑ a : Fin (m + 1), ‖star (u.val.col a.succ) ⬝ᵥ z.1.ofLp‖ ^ 2
  have hvz_ge : eig 0 + δ * rest ≤ RCLike.re (star z.1.ofLp ⬝ᵥ v.val *ᵥ z.1.ofLp) := by
    rw [hre_v]
    have hrest_le : (eig 0 + δ) * rest ≤
        ∑ a : Fin (m + 1), eig a.succ * ‖star (u.val.col a.succ) ⬝ᵥ z.1.ofLp‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hgap a) (sq_nonneg _)
    have h0_eq : eig 0 * ‖star (u.val.col 0) ⬝ᵥ z.1.ofLp‖ ^ 2 = eig 0 * (1 - rest) := by
      congr 1; linarith
    linarith
  have hb_z := (abs_le.mp (hquad z)).1
  simp only [HermitianMatrix.sub_val, Matrix.sub_mulVec, dotProduct_sub, map_sub] at hb_z
  have hrest_lt : rest < 1 / 2 := (mul_lt_mul_iff_right₀ hδ).mp (by linarith)
  linarith

/-- Spectral gap perturbation: if `v = u diag(eig) uᴴ` has `eig 0 < eig a.succ` for all `a`, then
`IsAlphaNonfocal (veroneseWhitneyEmbed q)` holds on a neighborhood of `v`. -/
theorem eventually_isAlphaNonfocal_veroneseWhitneyEmbed {q : ℕ} (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (v : HermitianMatrix q)
    (hv : v.val = u.val * Matrix.diagonal (RCLike.ofReal ∘ eig) * u.valᴴ)
    (hgap : ∀ a : Fin q, eig 0 < eig a.succ) :
    ∀ᶠ A in 𝓝 v, IsAlphaNonfocal (veroneseWhitneyEmbed q) A := by
  cases q with
  | zero =>
    refine Filter.Eventually.of_forall fun A ↦ ?_
    rw [isAlphaNonfocal_veroneseWhitneyEmbed_iff]
    have hle := Submodule.finrank_le A.isHermitian.minEigenspace
    rw [Module.finrank_fin_fun] at hle
    have hpos := A.isHermitian.finrank_minEigenspace_pos
    omega
  | succ m =>
    obtain ⟨δ, hδ, hgap_δ⟩ := exists_spectral_gap hgap
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ / 4, by positivity, fun A hA ↦ ?_⟩
    rw [dist_eq_norm] at hA; rw [isAlphaNonfocal_veroneseWhitneyEmbed_iff]
    have hpos : 0 < Module.finrank ℂ A.isHermitian.minEigenspace :=
      A.isHermitian.finrank_minEigenspace_pos
    let f : A.isHermitian.minEigenspace →ₗ[ℂ] ℂ :=
      { toFun := fun y ↦ star (u.val.col 0) ⬝ᵥ y.1
        map_add' := fun y₁ y₂ ↦ dotProduct_add _ _ _
        map_smul' := fun c y ↦ by simp [dotProduct_smul] }
    have hker : LinearMap.ker f = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro y hy; by_contra hy_ne
      have hy1_ne : y.1 ≠ 0 := fun h ↦ hy_ne (Subtype.ext h)
      let z := normalizeToSphere y.1 hy1_ne
      have hz_mem : z.1.ofLp ∈ A.isHermitian.minEigenspace := by
        rw [normalizeToSphere_ofLp, ← Complex.coe_smul]
        exact A.isHermitian.minEigenspace.smul_mem _ y.2
      have hgt := rayleigh_gap_col_zero_bound eig u v hv hδ hgap_δ hA z hz_mem
      have h0 : star (u.val.col 0) ⬝ᵥ y.1 = 0 := hy
      have hz0 : star (u.val.col 0) ⬝ᵥ z.1.ofLp = 0 := by
        simp [z, normalizeToSphere_ofLp, dotProduct_smul, h0]
      rw [hz0] at hgt; norm_num at hgt
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    rw [hker, finrank_bot, add_zero] at hrank
    have hle1 : Module.finrank ℂ (LinearMap.range f) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range f)
    omega

private noncomputable def linDotCol {q : ℕ} (w : Fin (q + 1) → ℂ) :
    (Fin (q + 1) → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ star w ⬝ᵥ x, map_add' := fun x y ↦ dotProduct_add _ _ _,
      map_smul' := fun r x ↦ by simp [dotProduct_smul] }

private noncomputable def bilinMatMulVec (q : ℕ) :
    HermitianMatrix q →L[ℝ] (Fin (q + 1) → ℂ) →L[ℝ] (Fin (q + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ H.val *ᵥ w, map_add' := fun w₁ w₂ ↦ Matrix.mulVec_add _ _ _,
          map_smul' := fun r w ↦ by
            change H.val *ᵥ ((r : ℂ) • w) = (r : ℂ) • (H.val *ᵥ w); rw [Matrix.mulVec_smul] }
      map_add' := fun H₁ H₂ ↦ by ext w i; simp [HermitianMatrix.add_val, Matrix.add_mulVec]
      map_smul' := fun r H ↦ by
        ext w i
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          HermitianMatrix.smul_val, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply,
          Matrix.smul_mulVec]
        rfl }

private noncomputable def bilinCplxSmulVec (q : ℕ) :
    ℂ →L[ℝ] (Fin (q + 1) → ℂ) →L[ℝ] (Fin (q + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ c • w, map_add' := fun w₁ w₂ ↦ smul_add c w₁ w₂,
          map_smul' := fun r w ↦ smul_comm c r w }
      map_add' := fun c₁ c₂ ↦ by ext w i; simp [add_smul]
      map_smul' := fun r c ↦ by
        ext w i
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        change ((r : ℂ) * c) * w i = (r : ℂ) * (c * w i); ring }

private noncomputable def bilinSymVecMulVec (q : ℕ) :
    (Fin (q + 1) → ℂ) →L[ℝ] (Fin (q + 1) → ℂ) →L[ℝ] HermitianMatrix q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun y ↦
            ({ val := ((1 / 2 : ℝ) : ℂ) •
                (Matrix.vecMulVec x (star y) + Matrix.vecMulVec y (star x))
               isHermitian := by
                 rw [Matrix.IsHermitian]; ext i j
                 simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
                   Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul', star_add,
                   Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
                 ring } : HermitianMatrix q)
          map_add' := fun y₁ y₂ ↦ by
            apply HermitianMatrix.ext; ext i j; simp [Matrix.vecMulVec_apply]; ring
          map_smul' := fun r y ↦ by
            apply HermitianMatrix.ext; ext i j; simp [Matrix.vecMulVec_apply]; ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y i j
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, HermitianMatrix.add_val, Matrix.smul_apply,
          Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.add_apply,
          Pi.star_apply, star_add]
        ring
      map_smul' := fun r x ↦ by
        ext y i j
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply,
          HermitianMatrix.smul_val, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, Pi.star_apply, Complex.real_smul, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        ring }

private lemma bilinSymVecMulVec_self {q : ℕ} (w : Fin (q + 1) → ℂ) :
    (bilinSymVecMulVec q w w).val = Matrix.vecMulVec w (star w) := by
  ext i j
  simp only [bilinSymVecMulVec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private noncomputable def vwEigenvectorLin (q : ℕ) (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) :
    HermitianMatrix q →L[ℝ] (Fin (q + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ -∑ a : Fin q,
        ((((eig a.succ - eig 0)⁻¹ : ℝ) : ℂ) *
          (star (u.val.col a.succ) ⬝ᵥ H.val *ᵥ u.val.col 0)) • u.val.col a.succ
      map_add' := fun H₁ H₂ ↦ by
        simp only [HermitianMatrix.add_val, Matrix.add_mulVec, dotProduct_add, mul_add, add_smul,
          Finset.sum_add_distrib, neg_add]
      map_smul' := fun r H ↦ by
        simp only [HermitianMatrix.smul_val, Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply,
          Finset.smul_sum, smul_neg]
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
        change ((((eig a.succ - eig 0)⁻¹ : ℝ) : ℂ) * ((r : ℂ) * _)) • u.val.col a.succ =
          (r : ℂ) • (((((eig a.succ - eig 0)⁻¹ : ℝ) : ℂ) * _) • u.val.col a.succ)
        rw [smul_smul]; ring_nf }

private lemma exists_local_eigenvector_map {q : ℕ} (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (v : HermitianMatrix q)
    (hv : v.val = u.val * Matrix.diagonal (RCLike.ofReal ∘ eig) * u.valᴴ)
    (hgap : ∀ a : Fin q, eig 0 < eig a.succ) :
    ∃ w : HermitianMatrix q → Fin (q + 1) → ℂ,
      w v = u.val.col 0 ∧
      HasStrictFDerivAt w (vwEigenvectorLin q eig u) v ∧
      ∀ᶠ A in 𝓝 v,
        (∀ a : Fin q,
          star (u.val.col a.succ) ⬝ᵥ
            ((A.val - (star (u.val.col 0) ⬝ᵥ A.val *ᵥ w A) • 1) *ᵥ w A) = 0) ∧
        star (u.val.col 0) ⬝ᵥ w A = 1 := by
  let u₀ : Fin (q + 1) → ℂ := u.val.col 0
  have hu₀_dot : star u₀ ⬝ᵥ u₀ = 1 := by
    simpa [u₀] using unitary_star_col_dotProduct_col u 0 0
  have hv_u₀ : v.val *ᵥ u₀ = (eig 0 : ℂ) • u₀ := diag_mulVec_col eig u v hv 0
  have hv_ua (a : Fin q) : v.val *ᵥ u.val.col a.succ = (eig a.succ : ℂ) • u.val.col a.succ :=
    diag_mulVec_col eig u v hv a.succ
  let L₀ : (Fin (q + 1) → ℂ) →L[ℝ] ℂ := linDotCol u₀
  let La (a : Fin q) : (Fin (q + 1) → ℂ) →L[ℝ] ℂ := linDotCol (u.val.col a.succ)
  let Bmv := bilinMatMulVec q; let Bsv := bilinCplxSmulVec q
  have hmv := Bmv.isBoundedBilinearMap.hasStrictFDerivAt (v, u₀)
  have hμ := L₀.hasStrictFDerivAt.comp (v, u₀) hmv
  let μ₀ : ℂ := L₀ (Bmv v u₀)
  have hsc := (Bsv.isBoundedBilinearMap.hasStrictFDerivAt (μ₀, u₀)).comp (v, u₀)
    (hμ.prodMk hasStrictFDerivAt_snd)
  let G : HermitianMatrix q × (Fin (q + 1) → ℂ) → (Fin q → ℂ) × ℂ :=
    fun p ↦ (fun a : Fin q ↦ La a (Bmv p.1 p.2 - Bsv (L₀ (Bmv p.1 p.2)) p.2), L₀ p.2 - 1)
  have hG1 := hasStrictFDerivAt_pi.mpr fun a : Fin q ↦
    (La a).hasStrictFDerivAt.comp (v, u₀) (hmv.sub hsc)
  have hG2 := (L₀.hasStrictFDerivAt.comp (v, u₀) hasStrictFDerivAt_snd).sub_const 1
  have hG_strict := hG1.prodMk hG2
  have hμ_vu₀ : μ₀ = (eig 0 : ℂ) := by
    simp [μ₀, L₀, linDotCol, Bmv, bilinMatMulVec, hv_u₀, hu₀_dot]
  let D₁ : HermitianMatrix q →L[ℝ] (Fin q → ℂ) × ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun H ↦ (fun a : Fin q ↦ star (u.val.col a.succ) ⬝ᵥ H.val *ᵥ u₀, 0)
        map_add' := fun H₁ H₂ ↦ Prod.ext
          (funext fun a ↦ by simp [HermitianMatrix.add_val, Matrix.add_mulVec, dotProduct_add])
          (by simp)
        map_smul' := fun r H ↦ Prod.ext
          (funext fun a ↦ by simp [HermitianMatrix.smul_val, Matrix.smul_mulVec, dotProduct_smul])
          (by simp) }
  let D₂ : (Fin (q + 1) → ℂ) →L[ℝ] (Fin q → ℂ) × ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ξ ↦
          (fun a : Fin q ↦ ((eig a.succ - eig 0 : ℝ) : ℂ) * (star (u.val.col a.succ) ⬝ᵥ ξ),
            star u₀ ⬝ᵥ ξ)
        map_add' := fun ξ₁ ξ₂ ↦ Prod.ext
          (funext fun a ↦ by simp [dotProduct_add, mul_add])
          (by simp [dotProduct_add])
        map_smul' := fun r ξ ↦ Prod.ext
          (funext fun a ↦ by simp [dotProduct_smul]; ring)
          (by simp [dotProduct_smul]) }
  let D₂_inv : (Fin q → ℂ) × ℂ →L[ℝ] (Fin (q + 1) → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦
          z.2 • u₀ + ∑ a : Fin q,
            ((((eig a.succ - eig 0)⁻¹ : ℝ) : ℂ) * z.1 a) • u.val.col a.succ
        map_add' := fun z₁ z₂ ↦ by
          simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_smul, mul_add,
            Finset.sum_add_distrib]
          abel
        map_smul' := fun r z ↦ by
          ext i
          simp only [Prod.smul_snd, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
            Prod.smul_fst, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.sum_apply, col_apply,
            RingHom.id_apply, smul_add, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr (M := ℂ) rfl fun a _ ↦ ?_
            ring }
  have hD₂_left : ∀ ξ, D₂_inv (D₂ ξ) = ξ := by
    intro ξ
    simp only [D₂_inv, D₂, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    have hterm (a : Fin q) :
        ((((eig a.succ - eig 0)⁻¹ : ℝ) : ℂ) *
          (((eig a.succ - eig 0 : ℝ) : ℂ) * (star (u.val.col a.succ) ⬝ᵥ ξ))) •
            u.val.col a.succ =
          (star (u.val.col a.succ) ⬝ᵥ ξ) • u.val.col a.succ := by
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (hgap a).ne'),
        Complex.ofReal_one, one_mul]
    simp_rw [hterm]
    have hc := unitary_col_completeness u ξ; rw [Fin.sum_univ_succ] at hc; exact hc
  have hD₂_right : ∀ z, D₂ (D₂_inv z) = z := by
    intro z; ext a
    · simp only [D₂, D₂_inv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, dotProduct_add, dotProduct_sum, dotProduct_smul, u₀]
      simp_rw [unitary_star_col_dotProduct_col]
      simp only [Fin.succ_ne_zero, Fin.succ_inj, ↓reduceIte, smul_eq_mul, mul_zero, zero_add,
        mul_ite, mul_one]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (sub_ne_zero.mpr (hgap a).ne'), Complex.ofReal_one, one_mul]
    · simp only [D₂, D₂_inv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, dotProduct_add, dotProduct_sum, dotProduct_smul, u₀]
      simp_rw [unitary_star_col_dotProduct_col]
      simp only [(Fin.succ_ne_zero _).symm, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
        Finset.sum_const_zero, add_zero]
  let D₂_equiv : (Fin (q + 1) → ℂ) ≃L[ℝ] (Fin q → ℂ) × ℂ :=
    { D₂ with invFun := D₂_inv, left_inv := hD₂_left, right_inv := hD₂_right }
  have hDG_eq : ∀ p : HermitianMatrix q × (Fin (q + 1) → ℂ),
      (fderiv ℝ G (v, u₀)) p = D₁ p.1 + D₂ p.2 := by
    intro ⟨H, ξ⟩
    have hf : (fderiv ℝ G (v, u₀)) (H, ξ) = _ :=
      DFunLike.congr_fun hG_strict.hasFDerivAt.fderiv (H, ξ)
    rw [hf]; ext a
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.coe_comp, FunLike.coe_sub, Function.comp_apply,
        Pi.sub_apply, IsBoundedBilinearMap.deriv_apply,
        Bmv, Bsv, bilinMatMulVec, bilinCplxSmulVec, L₀, La, linDotCol, hμ_vu₀,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        D₁, D₂, Prod.fst_add, Pi.add_apply]
      have horth_a0 : star (u.val.col a.succ) ⬝ᵥ u₀ = 0 := by
        simpa [u₀] using unitary_star_col_dotProduct_col u a.succ 0
      have hv_sym : star (u.val.col a.succ) ⬝ᵥ v.val *ᵥ ξ =
          (eig a.succ : ℂ) * (star (u.val.col a.succ) ⬝ᵥ ξ) := by
        have h1 := star_dotProduct_mulVec_conj v (u.val.col a.succ) ξ
        have h2 : star (star ξ ⬝ᵥ v.val *ᵥ u.val.col a.succ) =
            (eig a.succ : ℂ) * (star (u.val.col a.succ) ⬝ᵥ ξ) := by
          rw [hv_ua a, dotProduct_smul, smul_eq_mul, star_mul',
            Complex.star_def, Complex.conj_ofReal, starRingEnd_apply,
            star_dotProduct_comm ξ (u.val.col a.succ)]
        exact h1.symm.trans h2
      simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, horth_a0, hv_sym, smul_eq_mul,
        mul_zero, add_zero]; push_cast; ring
    · simp [L₀, linDotCol, D₁, D₂]
  let Φ : HermitianMatrix q × (Fin (q + 1) → ℂ) → HermitianMatrix q × ((Fin q → ℂ) × ℂ) :=
    fun p ↦ (p.1, G p)
  let DΦ_equiv : (HermitianMatrix q × (Fin (q + 1) → ℂ)) ≃L[ℝ]
      (HermitianMatrix q × ((Fin q → ℂ) × ℂ)) :=
    { toFun := fun p ↦ (p.1, D₁ p.1 + D₂ p.2)
      invFun := fun r ↦ (r.1, D₂_equiv.symm (r.2 - D₁ r.1))
      left_inv := fun ⟨H, ξ⟩ ↦ Prod.ext rfl (by
        change D₂_equiv.symm (D₁ H + D₂_equiv ξ - D₁ H) = ξ
        rw [add_sub_cancel_left, D₂_equiv.symm_apply_apply])
      right_inv := fun ⟨H, z⟩ ↦ Prod.ext rfl (by
        change D₁ H + D₂_equiv (D₂_equiv.symm (z - D₁ H)) = z
        rw [D₂_equiv.apply_symm_apply, add_sub_cancel])
      map_add' := fun p₁ p₂ ↦ by ext <;> simp [map_add] <;> abel
      map_smul' := fun r p ↦ by ext <;> simp [map_smul]
      continuous_toFun := continuous_fst.prodMk
        ((D₁.continuous.comp continuous_fst).add (D₂.continuous.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (D₂_equiv.symm.continuous.comp (continuous_snd.sub (D₁.continuous.comp continuous_fst))) }
  have hΦ_strict : HasStrictFDerivAt Φ (DΦ_equiv : _ →L[ℝ] _) (v, u₀) := by
    have h1 := hasStrictFDerivAt_fst.prodMk hG_strict
    rw [← hG_strict.hasFDerivAt.fderiv] at h1
    convert h1 using 1
    refine ContinuousLinearMap.ext fun ⟨H, ξ⟩ ↦ Prod.ext rfl (hDG_eq (H, ξ)).symm
  have hΦ_vu₀ : Φ (v, u₀) = (v, 0) := by
    ext; · rfl
    · simp [Φ, G, L₀, La, linDotCol, Bmv, Bsv, bilinMatMulVec, bilinCplxSmulVec, hv_u₀, hu₀_dot]
    · simp [Φ, G, L₀, linDotCol, hu₀_dot]
  let e := hΦ_strict.toOpenPartialHomeomorph Φ
  let w : HermitianMatrix q → Fin (q + 1) → ℂ := fun A ↦ (e.symm (A, 0)).2
  refine ⟨w, ?_, ?_, ?_⟩
  · have h1 : e.symm (Φ (v, u₀)) = (v, u₀) :=
      e.left_inv hΦ_strict.mem_toOpenPartialHomeomorph_source
    rw [hΦ_vu₀] at h1; exact congrArg Prod.snd h1
  · have hinv : HasStrictFDerivAt e.symm DΦ_equiv.symm.toContinuousLinearMap (v, 0) := by
      rw [← hΦ_vu₀]; exact hΦ_strict.to_localInverse
    have hsnd : HasStrictFDerivAt (Prod.snd : HermitianMatrix q × (Fin (q + 1) → ℂ) → _)
        (ContinuousLinearMap.snd ℝ (HermitianMatrix q) (Fin (q + 1) → ℂ))
        (e.symm (v, (0 : (Fin q → ℂ) × ℂ))) :=
      (ContinuousLinearMap.snd ℝ (HermitianMatrix q) (Fin (q + 1) → ℂ)).hasStrictFDerivAt
    have hpair : HasStrictFDerivAt (fun A : HermitianMatrix q ↦ (A, (0 : (Fin q → ℂ) × ℂ)))
        ((ContinuousLinearMap.id ℝ (HermitianMatrix q)).prod 0) v :=
      (hasStrictFDerivAt_id v).prodMk (hasStrictFDerivAt_const _ v)
    have hcomp := (hsnd.comp (v, (0 : (Fin q → ℂ) × ℂ)) hinv).comp v hpair
    convert hcomp using 1
    ext H i
    change (vwEigenvectorLin q eig u H) i = (D₂_inv (0 - D₁ H)) i
    simp [D₂_inv, D₁, vwEigenvectorLin, u₀]
  · have hcont : ContinuousAt (fun A : HermitianMatrix q ↦ (A, (0 : (Fin q → ℂ) × ℂ))) v :=
      continuousAt_id.prodMk continuousAt_const
    have hmem : ∀ᶠ A in 𝓝 v, (A, (0 : (Fin q → ℂ) × ℂ)) ∈ e.target := by
      apply hcont.preimage_mem_nhds
      rw [← hΦ_vu₀]
      exact e.open_target.mem_nhds (e.map_source hΦ_strict.mem_toOpenPartialHomeomorph_source)
    filter_upwards [hmem] with A hA
    have hright : Φ (e.symm (A, 0)) = (A, 0) := e.right_inv hA
    have hfst : (e.symm (A, 0)).1 = A := congrArg Prod.fst hright
    have hsnd : G (e.symm (A, 0)) = 0 := congrArg Prod.snd hright
    have hG_A : G (A, w A) = 0 := by
      have hp : (A, w A) = e.symm (A, 0) := Prod.ext hfst.symm rfl
      rw [hp]; exact hsnd
    refine ⟨fun a ↦ ?_, sub_eq_zero.mp (congrArg Prod.snd hG_A)⟩
    have ha := congrFun (congrArg Prod.fst hG_A) a
    simpa [G, La, L₀, linDotCol, Bmv, Bsv, bilinMatMulVec, bilinCplxSmulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, u₀] using ha

private lemma ray_norm_sub_normalizeToSphere_le {q : ℕ} {w u₀ : Fin (q + 1) → ℂ}
    (hu₀ : ‖WithLp.toLp 2 u₀‖ = 1) (hclose : ‖WithLp.toLp 2 w - WithLp.toLp 2 u₀‖ < 1 / 6)
    (hw_ne : w ≠ 0) :
    ‖WithLp.toLp 2 u₀ - (normalizeToSphere w hw_ne).1‖ ≤ 2 / 5 := by
  let z := normalizeToSphere w hw_ne
  have hw_norm : ‖WithLp.toLp 2 w‖ > 5 / 6 := by
    have := norm_sub_norm_le (WithLp.toLp 2 u₀) (WithLp.toLp 2 w)
    rw [norm_sub_rev] at this; linarith
  have hz_eq : z.1 - WithLp.toLp 2 u₀ =
      (‖WithLp.toLp 2 w‖⁻¹ : ℝ) • (WithLp.toLp 2 w - WithLp.toLp 2 u₀) +
        (‖WithLp.toLp 2 w‖⁻¹ - 1) • WithLp.toLp 2 u₀ := by
    ext i; simp [z, normalizeToSphere, sub_smul, smul_sub]
  have hpos_w : 0 < ‖WithLp.toLp 2 w‖ := by linarith
  have hup : ‖WithLp.toLp 2 w‖ < 7 / 6 := by
    have := norm_sub_norm_le (WithLp.toLp 2 w) (WithLp.toLp 2 u₀); linarith
  have h_inv_diff : |‖WithLp.toLp 2 w‖⁻¹ - 1| ≤ 1 / 5 := by
    rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_inv_comm₀ (by norm_num) hpos_w]; linarith
    · rw [sub_le_iff_le_add, inv_le_comm₀ hpos_w (by norm_num)]; linarith
  rw [norm_sub_rev]
  calc ‖z.1 - WithLp.toLp 2 u₀‖
      ≤ ‖(‖WithLp.toLp 2 w‖⁻¹ : ℝ) • (WithLp.toLp 2 w - WithLp.toLp 2 u₀)‖ +
          ‖(‖WithLp.toLp 2 w‖⁻¹ - 1) • WithLp.toLp 2 u₀‖ := by
        rw [hz_eq]; exact norm_add_le _ _
    _ = ‖WithLp.toLp 2 w‖⁻¹ * ‖WithLp.toLp 2 w - WithLp.toLp 2 u₀‖ +
          |‖WithLp.toLp 2 w‖⁻¹ - 1| * 1 := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          Real.norm_eq_abs, hu₀]
    _ ≤ (6 / 5) * (1 / 6) + (1 / 5) * 1 := by
        have hinv_le : ‖WithLp.toLp 2 w‖⁻¹ ≤ 6 / 5 := by
          rw [inv_le_comm₀ hpos_w (by norm_num)]; linarith
        nlinarith [norm_nonneg (WithLp.toLp 2 w - WithLp.toLp 2 u₀)]
    _ = 2 / 5 := by norm_num

private lemma mem_minEigenspace_of_unit_eigvec_close {q : ℕ} (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (v : HermitianMatrix q)
    (hv : v.val = u.val * Matrix.diagonal (RCLike.ofReal ∘ eig) * u.valᴴ)
    (hgap : ∀ a : Fin q, eig 0 < eig a.succ) :
    ∀ᶠ A in 𝓝 v, ∀ (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) (μ : ℝ),
      A.val *ᵥ z.1.ofLp = (μ : ℂ) • z.1.ofLp →
      ‖WithLp.toLp 2 (u.val.col 0) - z.1‖ ≤ 2 / 5 →
      Module.finrank ℂ A.isHermitian.minEigenspace = 1 →
      z.1.ofLp ∈ A.isHermitian.minEigenspace := by
  cases q with
  | zero =>
    refine Filter.Eventually.of_forall fun A z _ _ _ hdim1 ↦ ?_
    have htop : A.isHermitian.minEigenspace = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq; rw [Module.finrank_fin_fun]; exact hdim1
    rw [htop]; trivial
  | succ m =>
    obtain ⟨δ, hδ, hgap_δ⟩ := exists_spectral_gap hgap
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ / 4, by positivity, fun A hA z μ hz_eig hnorm_z_u₀ _ ↦ ?_⟩
    rw [dist_eq_norm] at hA
    by_contra hz_not_min
    have hne_eig : μ ≠ A.isHermitian.minEigenvalue := fun heq ↦
      hz_not_min ((A.isHermitian.mem_minEigenspace_iff _).mpr (by simpa [heq] using hz_eig))
    obtain ⟨ymin, hymin⟩ := exists_unit_mem_minEigenspace A
    have hymin_eig : A.val *ᵥ ymin.1.ofLp = (A.isHermitian.minEigenvalue : ℂ) • ymin.1.ofLp :=
      (A.isHermitian.mem_minEigenspace_iff _).mp hymin
    have horth_yz : star z.1.ofLp ⬝ᵥ ymin.1.ofLp = 0 := by
      have h1 := star_dotProduct_mulVec_conj A z.1.ofLp ymin.1.ofLp
      rw [hymin_eig, hz_eig, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_apply,
        star_dotProduct_comm ymin.1.ofLp z.1.ofLp] at h1
      have hdiff : ((A.isHermitian.minEigenvalue - μ : ℝ) : ℂ) *
          (star z.1.ofLp ⬝ᵥ ymin.1.ofLp) = 0 := by push_cast; linear_combination -h1
      exact (mul_eq_zero.mp hdiff).resolve_left
        (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne_eig.symm))
    have hgt := rayleigh_gap_col_zero_bound eig u v hv hδ hgap_δ hA ymin hymin
    have hdot_le : ‖star (u.val.col 0) ⬝ᵥ ymin.1.ofLp‖ ≤ 2 / 5 := by
      have heq : star (u.val.col 0) ⬝ᵥ ymin.1.ofLp =
          ⟪WithLp.toLp 2 (u.val.col 0) - z.1, ymin.1⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        simp only [WithLp.ofLp_sub, star_sub]
        rw [dotProduct_sub, dotProduct_comm _ (star z.1.ofLp), horth_yz, sub_zero]
      rw [heq]
      calc ‖⟪WithLp.toLp 2 (u.val.col 0) - z.1, ymin.1⟫_ℂ‖
          ≤ ‖WithLp.toLp 2 (u.val.col 0) - z.1‖ * ‖ymin.1‖ := norm_inner_le_norm _ _
        _ ≤ 2 / 5 := by rw [mem_sphere_zero_iff_norm.mp ymin.2, mul_one]; exact hnorm_z_u₀
    nlinarith [norm_nonneg (star (u.val.col 0) ⬝ᵥ ymin.1.ofLp)]

private lemma farthestProj_eventually_eq_projRay {q : ℕ} (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (v : HermitianMatrix q)
    (hv : v.val = u.val * Matrix.diagonal (RCLike.ofReal ∘ eig) * u.valᴴ)
    (hgap : ∀ a : Fin q, eig 0 < eig a.succ)
    {w : HermitianMatrix q → Fin (q + 1) → ℂ} (hw_v : w v = u.val.col 0)
    (hw_strict : HasStrictFDerivAt w (vwEigenvectorLin q eig u) v)
    (hw_sol : ∀ᶠ A in 𝓝 v,
      (∀ a : Fin q,
        star (u.val.col a.succ) ⬝ᵥ
          ((A.val - (star (u.val.col 0) ⬝ᵥ A.val *ᵥ w A) • 1) *ᵥ w A) = 0) ∧
      star (u.val.col 0) ⬝ᵥ w A = 1) :
    ∀ᶠ A in 𝓝 v,
      farthestProj (Set.range (veroneseWhitneyEmbed q)) A =
        (bilinInnerRe q (w A) (w A))⁻¹ • bilinSymVecMulVec q (w A) (w A) := by
  let u₀ : Fin (q + 1) → ℂ := u.val.col 0
  have hnorm_u₀ : ‖WithLp.toLp 2 u₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← bilinInnerRe_self_eq_norm_sq]
    simp [bilinInnerRe, u₀, unitary_star_col_dotProduct_col]
  have hw_near : ∀ᶠ A in 𝓝 v, ‖WithLp.toLp 2 (w A) - WithLp.toLp 2 u₀‖ < 1 / 6 := by
    let eLp := (WithLp.linearEquiv 2 ℂ (Fin (q + 1) → ℂ)).symm.toContinuousLinearEquiv
    have h1 : ContinuousAt (fun A ↦ ‖WithLp.toLp 2 (w A) - WithLp.toLp 2 u₀‖) v :=
      ((eLp.continuousAt.comp hw_strict.continuousAt).sub continuousAt_const).norm
    have h0 : ‖WithLp.toLp 2 (w v) - WithLp.toLp 2 u₀‖ < 1 / 6 := by
      rw [hw_v, sub_self, norm_zero]; norm_num
    exact h1.eventually (gt_mem_nhds h0)
  filter_upwards [eventually_isAlphaNonfocal_veroneseWhitneyEmbed eig u v hv hgap,
    hw_sol, hw_near, mem_minEigenspace_of_unit_eigvec_close eig u v hv hgap]
    with A hnonfocal hG_A hclose hmem_min
  have hdim1 : Module.finrank ℂ A.isHermitian.minEigenspace = 1 :=
    (isAlphaNonfocal_veroneseWhitneyEmbed_iff A).mp hnonfocal
  have hw_ne : w A ≠ 0 := by
    intro h0; rw [h0] at hclose
    simp only [WithLp.toLp_zero, zero_sub, norm_neg, hnorm_u₀] at hclose; norm_num at hclose
  let zA := normalizeToSphere (w A) hw_ne
  have hP_eq :
      (bilinInnerRe q (w A) (w A))⁻¹ • bilinSymVecMulVec q (w A) (w A) =
        veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q zA) := by
    apply HermitianMatrix.ext
    rw [veroneseWhitneyEmbed_mk, normalizeToSphere_ofLp]
    simp only [HermitianMatrix.smul_val, bilinSymVecMulVec_self, bilinInnerRe_self_eq_norm_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
      Complex.real_smul, smul_eq_mul, star_mul', Complex.star_def, map_inv₀,
      Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_pow]
    ring
  rw [hP_eq]
  apply farthestProj_veroneseWhitneyEmbed_eq_mk_of_mem_minEigenspace A zA _ hdim1
  rcases hG_A with ⟨ha_orth, hdot0⟩
  let cA : ℂ := star u₀ ⬝ᵥ A.val *ᵥ w A
  let rA : Fin (q + 1) → ℂ := (A.val - cA • 1) *ᵥ w A
  have hrA_zero : rA = 0 := by
    rw [← unitary_col_completeness u rA, Fin.sum_univ_succ]
    have h0 : star u₀ ⬝ᵥ rA = 0 := by
      simp only [rA, cA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hdot0]; ring
    simp only [u₀, h0, zero_smul, zero_add]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have ha : star (u.val.col a.succ) ⬝ᵥ rA = 0 := ha_orth a
    simp [ha]
  have heig_vec : A.val *ᵥ w A = cA • w A :=
    sub_eq_zero.mp (by simpa [rA, Matrix.sub_mulVec, Matrix.smul_mulVec] using hrA_zero)
  have hcA_real : cA = (cA.re : ℂ) := by
    have hsym := star_dotProduct_mulVec_conj A (w A) (w A)
    rw [heig_vec, dotProduct_smul, smul_eq_mul, star_mul',
      star_dotProduct_comm (w A) (w A)] at hsym
    have hw_dot_ne : star (w A) ⬝ᵥ w A ≠ 0 := by
      intro h0
      have hsq : ‖WithLp.toLp 2 (w A)‖ ^ 2 = 0 := by
        rw [← bilinInnerRe_self_eq_norm_sq]; simp [bilinInnerRe, h0]
      exact hw_ne (congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
    have hc_eq : star cA = cA := mul_right_cancel₀ hw_dot_ne hsym
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hc_eq
      simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢; linarith)
  have hzA_eig : A.val *ᵥ zA.1.ofLp = (cA.re : ℂ) • zA.1.ofLp := by
    rw [normalizeToSphere_ofLp, ← Complex.coe_smul, Matrix.mulVec_smul, heig_vec, hcA_real,
      Complex.ofReal_re, smul_comm]
  exact hmem_min zA cA.re hzA_eig (ray_norm_sub_normalizeToSphere_le hnorm_u₀ hclose hw_ne) hdim1

private lemma hasStrictFDerivAt_projRay {q : ℕ} (u₀ : Fin (q + 1) → ℂ)
    (hu₀_dot : star u₀ ⬝ᵥ u₀ = 1) :
    let B₁ := bilinInnerRe q
    let B₂ := bilinSymVecMulVec q
    let diagCLM := (ContinuousLinearMap.id ℝ (Fin (q + 1) → ℂ)).prod
      (ContinuousLinearMap.id ℝ (Fin (q + 1) → ℂ))
    HasStrictFDerivAt (fun x ↦ (B₁ x x)⁻¹ • B₂ x x)
      ((B₁ u₀ u₀)⁻¹ • (B₂.isBoundedBilinearMap.deriv (u₀, u₀)).comp diagCLM +
        ((-ContinuousLinearMap.id ℝ ℝ).comp
          ((B₁.isBoundedBilinearMap.deriv (u₀, u₀)).comp diagCLM)).smulRight
          (B₂ u₀ u₀)) u₀ := by
  let B₁ := bilinInnerRe q; let B₂ := bilinSymVecMulVec q
  let diagCLM := (ContinuousLinearMap.id ℝ (Fin (q + 1) → ℂ)).prod
    (ContinuousLinearMap.id ℝ (Fin (q + 1) → ℂ))
  have hB₁_u₀ : B₁ u₀ u₀ = 1 := by simp [B₁, bilinInnerRe, hu₀_dot]
  have hinv_one : HasStrictFDerivAt (fun t : ℝ ↦ t⁻¹) (-ContinuousLinearMap.id ℝ ℝ) 1 := by
    convert hasStrictFDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0) using 1
    exact ContinuousLinearMap.ext fun t ↦ by simp
  have hdiag_strict : HasStrictFDerivAt (fun x : Fin (q + 1) → ℂ ↦ (x, x)) diagCLM u₀ :=
    (hasStrictFDerivAt_id u₀).prodMk (hasStrictFDerivAt_id u₀)
  have hB₁_strict : HasStrictFDerivAt (fun x ↦ B₁ x x)
      ((B₁.isBoundedBilinearMap.deriv (u₀, u₀)).comp diagCLM) u₀ :=
    HasStrictFDerivAt.comp (g := fun p : (Fin (q + 1) → ℂ) × (Fin (q + 1) → ℂ) ↦ B₁ p.1 p.2)
      (f := fun x ↦ (x, x)) u₀ (B₁.isBoundedBilinearMap.hasStrictFDerivAt (u₀, u₀)) hdiag_strict
  have hB₂_strict : HasStrictFDerivAt (fun x ↦ B₂ x x)
      ((B₂.isBoundedBilinearMap.deriv (u₀, u₀)).comp diagCLM) u₀ :=
    HasStrictFDerivAt.comp (g := fun p : (Fin (q + 1) → ℂ) × (Fin (q + 1) → ℂ) ↦ B₂ p.1 p.2)
      (f := fun x ↦ (x, x)) u₀ (B₂.isBoundedBilinearMap.hasStrictFDerivAt (u₀, u₀)) hdiag_strict
  have hinv_one_B₁ : HasStrictFDerivAt (fun t : ℝ ↦ t⁻¹) (-ContinuousLinearMap.id ℝ ℝ)
      (B₁ u₀ u₀) := by rwa [hB₁_u₀]
  exact (HasStrictFDerivAt.comp (g := fun t : ℝ ↦ t⁻¹) (f := fun x ↦ B₁ x x) u₀
    hinv_one_B₁ hB₁_strict).smul hB₂_strict

private lemma projRay_fderiv_comp_vwEigenvectorLin {q : ℕ} (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) :
    let u₀ : Fin (q + 1) → ℂ := u.val.col 0
    let B₁ := bilinInnerRe q
    let B₂ := bilinSymVecMulVec q
    let diagCLM := (ContinuousLinearMap.id ℝ (Fin (q + 1) → ℂ)).prod
      (ContinuousLinearMap.id ℝ (Fin (q + 1) → ℂ))
    ((B₁ u₀ u₀)⁻¹ • (B₂.isBoundedBilinearMap.deriv (u₀, u₀)).comp diagCLM +
      ((-ContinuousLinearMap.id ℝ ℝ).comp
        ((B₁.isBoundedBilinearMap.deriv (u₀, u₀)).comp diagCLM)).smulRight
        (B₂ u₀ u₀)).comp (vwEigenvectorLin q eig u) = vwFarthestFDeriv q eig u := by
  let u₀ : Fin (q + 1) → ℂ := u.val.col 0
  let B₁ := bilinInnerRe q; let B₂ := bilinSymVecMulVec q
  let diagCLM := (ContinuousLinearMap.id ℝ (Fin (q + 1) → ℂ)).prod
    (ContinuousLinearMap.id ℝ (Fin (q + 1) → ℂ))
  have hB₁_u₀ : B₁ u₀ u₀ = 1 := by
    simp [B₁, bilinInnerRe, u₀, unitary_star_col_dotProduct_col]
  ext H i j
  set ξ := vwEigenvectorLin q eig u H
  have hξ_dot0 : star u₀ ⬝ᵥ ξ = 0 := by
    rw [show ξ = vwEigenvectorLin q eig u H from rfl]
    simp only [vwEigenvectorLin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, u₀, dotProduct_neg, dotProduct_sum, dotProduct_smul,
      unitary_star_col_dotProduct_col, (Fin.succ_ne_zero _).symm, ↓reduceIte,
      smul_eq_mul, mul_zero, Finset.sum_const_zero, neg_zero]
  have hB₁_ξ : (B₁.isBoundedBilinearMap.deriv (u₀, u₀)).comp diagCLM ξ = 0 := by
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, diagCLM,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      IsBoundedBilinearMap.deriv_apply]
    rw [bilinInnerRe_symm ξ u₀, ← two_mul]
    simp [B₁, bilinInnerRe, hξ_dot0]
  have hlhs_eval :
      (((B₁ u₀ u₀)⁻¹ • (B₂.isBoundedBilinearMap.deriv (u₀, u₀)).comp diagCLM +
        ((-ContinuousLinearMap.id ℝ ℝ).comp
          ((B₁.isBoundedBilinearMap.deriv (u₀, u₀)).comp diagCLM)).smulRight
          (B₂ u₀ u₀)).comp (vwEigenvectorLin q eig u)) H =
      B₂ u₀ ξ + B₂ ξ u₀ := by
    change ((B₁ u₀ u₀)⁻¹ • (B₂.isBoundedBilinearMap.deriv (u₀, u₀)).comp diagCLM +
        ((-ContinuousLinearMap.id ℝ ℝ).comp
          ((B₁.isBoundedBilinearMap.deriv (u₀, u₀)).comp diagCLM)).smulRight
          (B₂ u₀ u₀)) ξ = B₂ u₀ ξ + B₂ ξ u₀
    rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply,
      hB₁_u₀, inv_one, one_smul, ContinuousLinearMap.coe_comp, Function.comp_apply,
      hB₁_ξ, map_zero, zero_smul, add_zero]
    simp [diagCLM]
  rw [hlhs_eval]
  simp only [B₂, bilinSymVecMulVec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, HermitianMatrix.add_val, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply, vwFarthestFDeriv_val,
    Matrix.neg_apply, Matrix.sum_apply, ξ, vwEigenvectorLin, Finset.sum_apply,
    Pi.neg_apply, Pi.smul_apply, star_neg, star_sum, star_mul', star_smul,
    Complex.star_def, Complex.conj_ofReal, u₀]
  have hconj (a : Fin q) :
      starRingEnd ℂ (star (u.val.col a.succ) ⬝ᵥ H.val *ᵥ u.val.col 0) =
        star (u.val.col 0) ⬝ᵥ H.val *ᵥ u.val.col a.succ :=
    star_dotProduct_mulVec_conj H (u.val.col 0) (u.val.col a.succ)
  simp_rw [hconj]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  push_cast
  ring

/-- **Fréchet differentiability of the Veronese–Whitney farthest-point projection**: at any
Hermitian matrix `v = u diag(eig) uᴴ` with simple smallest eigenvalue `eig 0 < eig a.succ`
(`a : Fin q`), `farthestProj (Set.range (veroneseWhitneyEmbed q))` is Fréchet differentiable at
`v` with derivative `vwFarthestFDeriv q eig u`. -/
theorem hasFDerivAt_farthestProj_veroneseWhitneyEmbed {q : ℕ} (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (v : HermitianMatrix q)
    (hv : v.val = u.val * Matrix.diagonal (RCLike.ofReal ∘ eig) * u.valᴴ)
    (hgap : ∀ a : Fin q, eig 0 < eig a.succ) :
    HasFDerivAt (farthestProj (Set.range (veroneseWhitneyEmbed q)))
      (vwFarthestFDeriv q eig u) v := by
  -- Step 1: Construct a local minimal eigenvector map `w` and identify `farthestProj` with ray.
  obtain ⟨w, hw_v, hw_strict, hw_sol⟩ := exists_local_eigenvector_map eig u v hv hgap
  have hP_proj := farthestProj_eventually_eq_projRay eig u v hv hgap hw_v hw_strict hw_sol
  -- Step 2: Differentiate the ray-projection map `x ↦ (B₁ x x)⁻¹ • B₂ x x` at `u.val.col 0`.
  have hu₀_dot : star (u.val.col 0) ⬝ᵥ u.val.col 0 = 1 :=
    unitary_star_col_dotProduct_col u 0 0
  have hP_fderiv := (hasStrictFDerivAt_projRay (u.val.col 0) hu₀_dot).hasFDerivAt
  -- Step 3: Compose with `w` and match the derivative against `vwFarthestFDeriv q eig u`.
  have hcomp := HasFDerivAt.comp (g := fun x ↦ (bilinInnerRe q x x)⁻¹ • bilinSymVecMulVec q x x)
    v (by rw [hw_v]; exact hP_fderiv) hw_strict.hasFDerivAt
  rw [projRay_fderiv_comp_vwEigenvectorLin eig u] at hcomp
  exact hcomp.congr_of_eventuallyEq hP_proj

private lemma vwFarthestFDeriv_apply_eq_zero_of_mulVec_col_zero {q : ℕ} (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) {H : HermitianMatrix q}
    (hzero : H.val *ᵥ u.val.col 0 = 0) :
    vwFarthestFDeriv q eig u H = 0 := by
  ext i j; rw [vwFarthestFDeriv_val]
  have hzero' (k : Fin q) :
      star (u.val.col 0) ⬝ᵥ H.val *ᵥ u.val.col k.succ = 0 := by
    rw [← star_dotProduct_mulVec_conj, hzero, dotProduct_zero, star_zero]
  simp only [hzero, dotProduct_zero, zero_smul, hzero', zero_add, smul_zero,
    Finset.sum_const_zero, neg_zero, HermitianMatrix.zero_val]

/-- `vwFarthestFDeriv` vanishes on every rotated diagonal Kent basis element
`unitaryConj u (kentBasisDiag q a)`. -/
@[simp]
theorem vwFarthestFDeriv_kentBasisDiag (q : ℕ) (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (a : Fin (q + 1)) :
    vwFarthestFDeriv q eig u (HermitianMatrix.unitaryConj u (kentBasisDiag q a)) = 0 := by
  by_cases ha : a = 0
  · subst ha; ext i j; rw [vwFarthestFDeriv_val]
    have hterm (k : Fin q) :
        (star (u.val.col k.succ) ⬝ᵥ
          (HermitianMatrix.unitaryConj u (kentBasisDiag q 0)).val *ᵥ u.val.col 0) •
          Matrix.vecMulVec (u.val.col k.succ) (star (u.val.col 0)) +
        (star (u.val.col 0) ⬝ᵥ
          (HermitianMatrix.unitaryConj u (kentBasisDiag q 0)).val *ᵥ u.val.col k.succ) •
          Matrix.vecMulVec (u.val.col 0) (star (u.val.col k.succ)) = 0 := by
      simp only [HermitianMatrix.unitaryConj_val, kentBasisDiag_val, unitaryConj_single_mulVec_col,
        dotProduct_smul, unitary_star_col_dotProduct_col, Fin.succ_ne_zero,
        (Fin.succ_ne_zero _).symm, ↓reduceIte, smul_zero, dotProduct_zero, zero_smul, add_zero]
    simp only [hterm, smul_zero, Finset.sum_const_zero, neg_zero, HermitianMatrix.zero_val]
  · apply vwFarthestFDeriv_apply_eq_zero_of_mulVec_col_zero
    simp [HermitianMatrix.unitaryConj_val, kentBasisDiag_val, unitaryConj_single_mulVec_col, ha]

/-- Evaluation of `vwFarthestFDeriv` on rotated symmetric off-diagonal Kent basis elements
`unitaryConj u (kentBasisSym q a b)` for `a < b`: it is an eigenvector with eigenvalue
`-(eig b - eig 0)⁻¹` when `a = 0`, and vanishes when `0 < a`. -/
theorem vwFarthestFDeriv_kentBasisSym (q : ℕ) (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) {a b : Fin (q + 1)} (hab : a < b) :
    vwFarthestFDeriv q eig u (HermitianMatrix.unitaryConj u (kentBasisSym q a b)) =
      if a = 0 then (-(eig b - eig 0)⁻¹) • HermitianMatrix.unitaryConj u (kentBasisSym q 0 b)
      else 0 := by
  have hmul_col (x y c : Fin (q + 1)) :
      (HermitianMatrix.unitaryConj u (kentBasisSym q x y)).val *ᵥ u.val.col c =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          ((if y = c then 1 else 0) • u.val.col x + (if x = c then 1 else 0) • u.val.col y) := by
    simp only [HermitianMatrix.unitaryConj_val, kentBasisSym_val, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.smul_mulVec, Matrix.add_mulVec,
      unitaryConj_single_mulVec_col]
  by_cases ha0 : a = 0
  · subst ha0; obtain ⟨c, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hab.ne'
    simp only [↓reduceIte]; ext i j; rw [vwFarthestFDeriv_val]
    have hterm (k : Fin q) :
        (star (u.val.col k.succ) ⬝ᵥ
          (HermitianMatrix.unitaryConj u (kentBasisSym q 0 c.succ)).val *ᵥ u.val.col 0) •
          Matrix.vecMulVec (u.val.col k.succ) (star (u.val.col 0)) +
        (star (u.val.col 0) ⬝ᵥ
          (HermitianMatrix.unitaryConj u (kentBasisSym q 0 c.succ)).val *ᵥ u.val.col k.succ) •
          Matrix.vecMulVec (u.val.col 0) (star (u.val.col k.succ)) =
        if k = c then ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          (Matrix.vecMulVec (u.val.col c.succ) (star (u.val.col 0)) +
            Matrix.vecMulVec (u.val.col 0) (star (u.val.col c.succ))) else 0 := by
      rw [hmul_col, hmul_col]
      simp only [dotProduct_smul, dotProduct_add, unitary_star_col_dotProduct_col,
        Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj, ↓reduceIte]
      by_cases hkc : k = c
      · subst hkc; simp [smul_add]
      · simp [hkc, Ne.symm hkc]
    have hsum : ∑ k : Fin q,
        (((eig k.succ - eig 0)⁻¹ : ℝ) : ℂ) •
          ((star (u.val.col k.succ) ⬝ᵥ
            (HermitianMatrix.unitaryConj u (kentBasisSym q 0 c.succ)).val *ᵥ u.val.col 0) •
            Matrix.vecMulVec (u.val.col k.succ) (star (u.val.col 0)) +
          (star (u.val.col 0) ⬝ᵥ
            (HermitianMatrix.unitaryConj u (kentBasisSym q 0 c.succ)).val *ᵥ u.val.col k.succ) •
            Matrix.vecMulVec (u.val.col 0) (star (u.val.col k.succ))) =
        (((eig c.succ - eig 0)⁻¹ : ℝ) : ℂ) •
          (((1 / Real.sqrt 2 : ℝ) : ℂ) •
            (Matrix.vecMulVec (u.val.col c.succ) (star (u.val.col 0)) +
              Matrix.vecMulVec (u.val.col 0) (star (u.val.col c.succ)))) := by
      simp_rw [hterm, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ]; simp
    have hbasis : (HermitianMatrix.unitaryConj u (kentBasisSym q 0 c.succ)).val =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          (Matrix.vecMulVec (u.val.col c.succ) (star (u.val.col 0)) +
            Matrix.vecMulVec (u.val.col 0) (star (u.val.col c.succ))) := by
      simp only [HermitianMatrix.unitaryConj_val, kentBasisSym_val, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, unitaryConj_single_eq_vecMulVec, add_comm]
    rw [hsum, HermitianMatrix.smul_val, hbasis]
    simp only [Complex.ofReal_neg, Complex.ofReal_inv, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul]; ring
  · simp only [ha0, ↓reduceIte]
    have hb0 : b ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) hab).ne'
    apply vwFarthestFDeriv_apply_eq_zero_of_mulVec_col_zero
    rw [hmul_col]; simp [ha0, hb0]

/-- Evaluation of `vwFarthestFDeriv` on rotated skew-symmetric off-diagonal Kent basis elements
`unitaryConj u (kentBasisSkew q a b)` for `a < b`: it is an eigenvector with eigenvalue
`-(eig b - eig 0)⁻¹` when `a = 0`, and vanishes when `0 < a`. -/
theorem vwFarthestFDeriv_kentBasisSkew (q : ℕ) (eig : Fin (q + 1) → ℝ)
    (u : Matrix.unitaryGroup (Fin (q + 1)) ℂ) {a b : Fin (q + 1)} (hab : a < b) :
    vwFarthestFDeriv q eig u (HermitianMatrix.unitaryConj u (kentBasisSkew q a b)) =
      if a = 0 then (-(eig b - eig 0)⁻¹) • HermitianMatrix.unitaryConj u (kentBasisSkew q 0 b)
      else 0 := by
  have hmul_col (x y c : Fin (q + 1)) :
      (HermitianMatrix.unitaryConj u (kentBasisSkew q x y)).val *ᵥ u.val.col c =
        (Complex.I / (Real.sqrt 2 : ℂ)) •
          ((if y = c then 1 else 0) • u.val.col x - (if x = c then 1 else 0) • u.val.col y) := by
    simp only [HermitianMatrix.unitaryConj_val, kentBasisSkew_val, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mulVec, Matrix.sub_mulVec,
      unitaryConj_single_mulVec_col]
  by_cases ha0 : a = 0
  · subst ha0; obtain ⟨c, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hab.ne'
    simp only [↓reduceIte]; ext i j; rw [vwFarthestFDeriv_val]
    have hterm (k : Fin q) :
        (star (u.val.col k.succ) ⬝ᵥ
          (HermitianMatrix.unitaryConj u (kentBasisSkew q 0 c.succ)).val *ᵥ u.val.col 0) •
          Matrix.vecMulVec (u.val.col k.succ) (star (u.val.col 0)) +
        (star (u.val.col 0) ⬝ᵥ
          (HermitianMatrix.unitaryConj u (kentBasisSkew q 0 c.succ)).val *ᵥ u.val.col k.succ) •
          Matrix.vecMulVec (u.val.col 0) (star (u.val.col k.succ)) =
        if k = c then (Complex.I / (Real.sqrt 2 : ℂ)) •
          (Matrix.vecMulVec (u.val.col 0) (star (u.val.col c.succ)) -
            Matrix.vecMulVec (u.val.col c.succ) (star (u.val.col 0))) else 0 := by
      rw [hmul_col, hmul_col]
      simp only [dotProduct_smul, dotProduct_sub, unitary_star_col_dotProduct_col,
        Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj, ↓reduceIte]
      by_cases hkc : k = c
      · subst hkc; simp only [↓reduceIte]; ext r s; simp [Matrix.vecMulVec_apply]; ring
      · simp [hkc, Ne.symm hkc]
    have hsum : ∑ k : Fin q,
        (((eig k.succ - eig 0)⁻¹ : ℝ) : ℂ) •
          ((star (u.val.col k.succ) ⬝ᵥ
            (HermitianMatrix.unitaryConj u (kentBasisSkew q 0 c.succ)).val *ᵥ u.val.col 0) •
            Matrix.vecMulVec (u.val.col k.succ) (star (u.val.col 0)) +
          (star (u.val.col 0) ⬝ᵥ
            (HermitianMatrix.unitaryConj u (kentBasisSkew q 0 c.succ)).val *ᵥ u.val.col k.succ) •
            Matrix.vecMulVec (u.val.col 0) (star (u.val.col k.succ))) =
        (((eig c.succ - eig 0)⁻¹ : ℝ) : ℂ) •
          ((Complex.I / (Real.sqrt 2 : ℂ)) •
            (Matrix.vecMulVec (u.val.col 0) (star (u.val.col c.succ)) -
              Matrix.vecMulVec (u.val.col c.succ) (star (u.val.col 0)))) := by
      simp_rw [hterm, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ]; simp
    have hbasis : (HermitianMatrix.unitaryConj u (kentBasisSkew q 0 c.succ)).val =
        (Complex.I / (Real.sqrt 2 : ℂ)) •
          (Matrix.vecMulVec (u.val.col 0) (star (u.val.col c.succ)) -
            Matrix.vecMulVec (u.val.col c.succ) (star (u.val.col 0))) := by
      simp only [HermitianMatrix.unitaryConj_val, kentBasisSkew_val, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, unitaryConj_single_eq_vecMulVec]
    rw [hsum, HermitianMatrix.smul_val, hbasis]
    simp only [Complex.ofReal_neg, Complex.ofReal_inv, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul]; ring
  · simp only [ha0, ↓reduceIte]
    have hb0 : b ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) hab).ne'
    apply vwFarthestFDeriv_apply_eq_zero_of_mulVec_col_zero
    rw [hmul_col]; simp [ha0, hb0]

/-- Active non-vacuity witness on `ℂP¹` (`q = 1`): at the diagonal Hermitian matrix
`v = diag(0, 1)`, `v` is $\alpha$-nonfocal, `farthestProj` is Fréchet differentiable at `v`
with derivative `vwFarthestFDeriv 1 ![0, 1] 1`, and `vwFarthestFDeriv 1 ![0, 1] 1` annihilates
`kentBasisDiag 1 0` while acting as `-1` on `kentBasisSym 1 0 1` and `kentBasisSkew 1 0 1`. -/
theorem exists_vwFarthestFDeriv_witness_cp1 :
    ∃ (v : HermitianMatrix 1),
      v.val = Matrix.diagonal (RCLike.ofReal ∘ (![0, 1] : Fin 2 → ℝ)) ∧
      IsAlphaNonfocal (veroneseWhitneyEmbed 1) v ∧
      HasFDerivAt (farthestProj (Set.range (veroneseWhitneyEmbed 1)))
        (vwFarthestFDeriv 1 ![0, 1] 1) v ∧
      vwFarthestFDeriv 1 ![0, 1] 1 (kentBasisDiag 1 0) = 0 ∧
      vwFarthestFDeriv 1 ![0, 1] 1 (kentBasisSym 1 0 1) = (-1 : ℝ) • kentBasisSym 1 0 1 ∧
      vwFarthestFDeriv 1 ![0, 1] 1 (kentBasisSkew 1 0 1) = (-1 : ℝ) • kentBasisSkew 1 0 1 := by
  let eig : Fin 2 → ℝ := ![0, 1]
  let v : HermitianMatrix 1 :=
    { val := Matrix.diagonal (RCLike.ofReal ∘ eig)
      isHermitian := by
        rw [Matrix.IsHermitian]; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, eig] }
  have hv : v.val = (1 : Matrix.unitaryGroup (Fin 2) ℂ).val *
      Matrix.diagonal (RCLike.ofReal ∘ eig) * (1 : Matrix.unitaryGroup (Fin 2) ℂ).valᴴ := by
    simp [v]
  have hgap : ∀ a : Fin 1, eig 0 < eig a.succ := fun a ↦ by fin_cases a; norm_num [eig]
  refine ⟨v, rfl,
    (eventually_isAlphaNonfocal_veroneseWhitneyEmbed eig 1 v hv hgap).self_of_nhds,
    hasFDerivAt_farthestProj_veroneseWhitneyEmbed eig 1 v hv hgap, ?_, ?_, ?_⟩
  · simpa using vwFarthestFDeriv_kentBasisDiag 1 eig 1 0
  · have h := vwFarthestFDeriv_kentBasisSym 1 eig 1 (a := 0) (b := 1) (by decide)
    simpa [eig] using h
  · have h := vwFarthestFDeriv_kentBasisSkew 1 eig 1 (a := 0) (b := 1) (by decide)
    simpa [eig] using h

end FarthestFDerivDef

end ProbabilityTheory
