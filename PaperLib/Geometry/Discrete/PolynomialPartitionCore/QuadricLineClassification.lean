module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.QuadricCanonicalForms
public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.ElekesSharir

import PaperLib.Geometry.Discrete.PolynomialPartitionCore.SurfaceNonFlatness

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Line Classification of Irreducible Real Quadrics

This module classifies all real lines contained in an arbitrary irreducible quadric surface
`{y | eval y P = 0}` in `ℝ³` under standard Lean axioms:
1. `IsPlaneZeroLocus` and `not_isPlaneZeroLocus_of_smooth_real_point`.
2. `quadric_lines_classification`: every irreducible quadric (`P.totalDegree = 2`) has either at
   most `1` real line, all lines parallel, all lines passing through a unique cone vertex, or
   two doubly-ruled families of pairwise disjoint lines (obtained via orthogonal diagonalization
   of `quadMatrix P` and reduction to `QuadricCanonicalForms`).
3. `card_elekesSharirLines_subset_quadric_le`: at most `4 * Q_pts.card` Elekes–Sharir lines lie
   on any irreducible quadric surface.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset Filter Set
open scoped Matrix

/-- A polynomial `P : MvPolynomial (Fin 3) ℝ` has planar zero locus if `{y | eval y P = 0}` is
contained in some affine plane `{y | ∑ i, a i * y i = c}` with `a ≠ 0`. -/
def IsPlaneZeroLocus (P : MvPolynomial (Fin 3) ℝ) : Prop :=
  ∃ (a : Fin 3 → ℝ) (c : ℝ), a ≠ 0 ∧
    {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0} ⊆ {y : Fin 3 → ℝ | ∑ i, a i * y i = c}

/-- Definitional expansion of `IsPlaneZeroLocus`. -/
theorem isPlaneZeroLocus_def (P : MvPolynomial (Fin 3) ℝ) :
    IsPlaneZeroLocus P = (∃ (a : Fin 3 → ℝ) (c : ℝ), a ≠ 0 ∧
      {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0} ⊆ {y : Fin 3 → ℝ | ∑ i, a i * y i = c}) := by
  unfold IsPlaneZeroLocus; rfl

/-- Characterization of `IsPlaneZeroLocus`. -/
theorem isPlaneZeroLocus_iff (P : MvPolynomial (Fin 3) ℝ) :
    IsPlaneZeroLocus P ↔ ∃ (a : Fin 3 → ℝ) (c : ℝ), a ≠ 0 ∧
      {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0} ⊆ {y : Fin 3 → ℝ | ∑ i, a i * y i = c} := by
  unfold IsPlaneZeroLocus; exact Iff.rfl

/-- An irreducible real surface of degree `≥ 2` with a smooth real point cannot lie inside a
single affine plane. -/
theorem not_isPlaneZeroLocus_of_smooth_real_point {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 2 ≤ P.totalDegree) {x₀ : Fin 3 → ℝ}
    (hx₀ : MvPolynomial.eval x₀ P = 0)
    (hgrad : ∃ i : Fin 3, MvPolynomial.eval x₀ (MvPolynomial.pderiv i P) ≠ 0) :
    ¬ IsPlaneZeroLocus P := by
  rintro ⟨a, c, ha, hsub⟩
  let L : MvPolynomial (Fin 3) ℝ :=
    ∑ i : Fin 3, MvPolynomial.C (a i) * MvPolynomial.X i - MvPolynomial.C c
  obtain ⟨Q, hQ⟩ := dvd_of_eventually_zero_on_zeroLocus (Q := L) hP hx₀ hgrad
    (Filter.Eventually.of_forall fun y hy ↦ by
      have hy' : ∑ i : Fin 3, a i * y i = c := hsub hy
      simp only [L, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        sub_eq_zero]
      exact hy')
  have hL_ne : L ≠ 0 := fun h0 ↦ ha <| funext fun i ↦ by
    have hv0 := congrArg (MvPolynomial.eval (0 : Fin 3 → ℝ)) h0
    have hvi := congrArg (MvPolynomial.eval (Pi.single i 1)) h0
    simp only [L, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, mul_zero, sum_const_zero, zero_sub, map_zero] at hv0 hvi
    have hc0 : c = 0 := by linarith
    have hs : (∑ j : Fin 3, a j * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) = a i := by
      rw [Fintype.sum_eq_single i]
      · simp
      · intro j hj; simp [Pi.single_eq_of_ne hj]
    rw [hs, hc0, sub_zero] at hvi
    exact hvi
  have hL_deg : L.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    rw [Fin.sum_univ_three]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp))))
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  have hd := congrArg MvPolynomial.totalDegree hQ
  rw [MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero
    (right_ne_zero_of_mul (hQ ▸ hL_ne))] at hd
  omega

private noncomputable def quadMatrix (P : MvPolynomial (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) * MvPolynomial.eval 0 (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))

private lemma quadric_repr {P : MvPolynomial (Fin 3) ℝ} (hdeg : P.totalDegree ≤ 2) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x P =
      (∑ i : Fin 3, ∑ j : Fin 3, quadMatrix P i j * x i * x j) +
        (∑ i : Fin 3, MvPolynomial.eval 0 (MvPolynomial.pderiv i P) * x i) +
        MvPolynomial.eval 0 P := by
  let q := lineEvalPoly (0 : Fin 3 → ℝ) x P
  have hq_deg : q.natDegree ≤ 2 := by
    have hq_eq : q = ∑ s ∈ P.support, Polynomial.C (P.coeff s) *
        s.prod fun i k ↦ (Polynomial.C (x i) * Polynomial.X) ^ k := by
      dsimp only [q]
      rw [lineEvalPoly_def]
      conv_lhs => rw [P.as_sum]
      simp only [Pi.zero_apply, map_zero, zero_add, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_monomial]
    rw [hq_eq]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    have hs_deg : ∑ i : Fin 3, s i ≤ 2 := by
      have hmem := MvPolynomial.le_totalDegree hs
      simpa [Finsupp.sum_fintype] using hmem.trans hdeg
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ s.support, ((Polynomial.C (x i) * Polynomial.X) ^ s i).natDegree
        ≤ ∑ i ∈ s.support, s i * (Polynomial.C (x i) * Polynomial.X : Polynomial ℝ).natDegree := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Polynomial.natDegree_pow_le
      _ ≤ ∑ i : Fin 3, s i := by
          rw [← Finset.sum_subset (Finset.subset_univ s.support) fun i _ hi ↦ by
            simp [Finsupp.notMem_support_iff.mp hi]]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : (Polynomial.C (x i) * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
            (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          nlinarith
      _ ≤ 2 := hs_deg
  have hev : MvPolynomial.eval x P = q.coeff 0 + q.coeff 1 + q.coeff 2 := by
    have h1 := eval_lineEvalPoly (1 : ℝ) 0 x P
    simp only [Pi.zero_apply, zero_add, one_mul] at h1
    rw [← h1, Polynomial.eval_eq_sum_range]
    rw [Finset.sum_subset (Finset.range_mono (by omega : q.natDegree + 1 ≤ 3))
      fun i hi hni ↦ by
        have hi' : q.natDegree < i := by simp at hi hni; omega
        change q.coeff i * (1 : ℝ) ^ i = 0
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi', zero_mul]]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, mul_one]
    ring
  rw [hev, lineEvalPoly_coeff_zero, lineEvalPoly_coeff_one]
  have h2 := two_mul_lineEvalPoly_coeff_two (0 : Fin 3 → ℝ) x P
  have hc1 : MvPolynomial.eval 0 (dirDeriv x P) =
      ∑ i : Fin 3, MvPolynomial.eval 0 (MvPolynomial.pderiv i P) * x i := by
    simp [dirDeriv_def, mul_comm]
  have hc2 : q.coeff 2 = ∑ i : Fin 3, ∑ j : Fin 3, quadMatrix P i j * x i * x j := by
    have hdd : MvPolynomial.eval 0 (dirDeriv x (dirDeriv x P)) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          x i * x j * MvPolynomial.eval 0 (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) := by
      simp only [dirDeriv_def, map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
        zero_add, map_mul, MvPolynomial.eval_C]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.pderiv_comm]; ring
    rw [hdd] at h2
    have hq2 : q.coeff 2 = (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        x i * x j * MvPolynomial.eval 0 (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) := by
      linarith
    rw [hq2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [quadMatrix]; ring
  rw [hc1, hc2]; ring

private lemma exists_perm_sort_fin3 (f : Fin 3 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 0) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 2) := by
  by_cases h01 : f 0 ≤ f 1 <;> by_cases h12 : f 1 ≤ f 2 <;> by_cases h02 : f 0 ≤ f 2
  · exact ⟨Equiv.refl _, h01, h12⟩
  · exact ⟨Equiv.refl _, h01, h12⟩
  · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
    · rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,
        show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide]; exact h02
    · rw [show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide,
        show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide]; omega
  · let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    refine ⟨τ, ?_, ?_⟩
    · rw [show τ 0 = 2 by decide, show τ 1 = 0 by decide]; omega
    · rw [show τ 1 = 0 by decide, show τ 2 = 1 by decide]; exact h01
  · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
    · rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide,
        show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide]; omega
    · rw [show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide,
        show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]; exact h02
  · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    refine ⟨τ, ?_, ?_⟩
    · rw [show τ 0 = 1 by decide, show τ 1 = 2 by decide]; exact h12
    · rw [show τ 1 = 2 by decide, show τ 2 = 0 by decide]; omega
  · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
    · rw [show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide,
        show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]; omega
    · rw [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
        show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide]; omega
  · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
    · rw [show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide,
        show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]; omega
    · rw [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
        show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide]; omega

private lemma quadricDiag_spectral {P : MvPolynomial (Fin 3) ℝ} (hdeg : P.totalDegree = 2) :
    let A := quadMatrix P
    let hA : A.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, A, quadMatrix, Matrix.of_apply,
        MvPolynomial.pderiv_comm]
    let U : Matrix (Fin 3) (Fin 3) ℝ := hA.eigenvectorUnitary
    let U' : Matrix (Fin 3) (Fin 3) ℝ := star U
    U * U' = 1 ∧ U' * U = 1 ∧
      affineSubst U 0 P =
        quadricDiag hA.eigenvalues (U' *ᵥ fun i ↦ MvPolynomial.eval 0 (MvPolynomial.pderiv i P))
          (MvPolynomial.eval 0 P) ∧
      hA.eigenvalues ≠ 0 := by
  intro A hA U U'
  have hUU' : U * U' = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hU'U : U' * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * U' := by
    have hsp := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    have hd : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
        Matrix.diagonal hA.eigenvalues := by
      ext i j; simp [Matrix.diagonal]
    simpa [U, U', hd] using hsp
  have hdiag : U' * A * U = Matrix.diagonal hA.eigenvalues := by
    calc U' * A * U
        = U' * (U * Matrix.diagonal hA.eigenvalues * U') * U :=
          congrArg (fun M ↦ U' * M * U) hspec
      _ = (U' * U) * Matrix.diagonal hA.eigenvalues * (U' * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hA.eigenvalues := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
  let g₀ : Fin 3 → ℝ := fun i ↦ MvPolynomial.eval 0 (MvPolynomial.pderiv i P)
  have heq : affineSubst U 0 P = quadricDiag hA.eigenvalues (U' *ᵥ g₀) (MvPolynomial.eval 0 P) := by
    apply MvPolynomial.funext; intro x
    rw [eval_affineSubst, add_zero, quadric_repr (le_of_eq hdeg) (U *ᵥ x), eval_quadricDiag]
    have hdot (z : Fin 3 → ℝ) : dotProduct (U *ᵥ x) z = dotProduct x (U' *ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec, U', Matrix.star_apply, star_trivial,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hquad : (∑ i : Fin 3, ∑ j : Fin 3, A i j * (U *ᵥ x) i * (U *ᵥ x) j) =
        ∑ i : Fin 3, hA.eigenvalues i * x i ^ 2 := by
      let y := U *ᵥ x
      have h1 : (∑ i : Fin 3, ∑ j : Fin 3, A i j * y i * y j) = dotProduct y (A *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      change (∑ i : Fin 3, ∑ j : Fin 3, A i j * y i * y j) = _
      rw [h1]
      dsimp only [y]
      rw [hdot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hlin : (∑ i : Fin 3, g₀ i * (U *ᵥ x) i) = ∑ i : Fin 3, (U' *ᵥ g₀) i * x i := by
      have h1 : (∑ i : Fin 3, g₀ i * (U *ᵥ x) i) = dotProduct (U *ᵥ x) g₀ := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [h1, hdot]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hquad, hlin]
  have hd_ne : hA.eigenvalues ≠ 0 := by
    intro h0
    have hA0 : A = 0 := by rw [hspec, h0]; simp
    have hP_lin : P = (∑ i : Fin 3, MvPolynomial.C (g₀ i) * MvPolynomial.X i) +
        MvPolynomial.C (MvPolynomial.eval 0 P) := by
      apply MvPolynomial.funext; intro x
      rw [quadric_repr (le_of_eq hdeg) x]
      simp [A, hA0, g₀]
    have hP_deg : P.totalDegree ≤ 1 := by
      rw [hP_lin]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      rw [Fin.sum_univ_three]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp))))
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    omega
  exact ⟨hUU', hU'U, heq, hd_ne⟩

private lemma quadricDiag_diag_norm_pos {d b : Fin 3 → ℝ} {c : ℝ}
    (hIrr : Irreducible (quadricDiag d b c)) (hd_ne : d ≠ 0)
    (hcnt : (Finset.univ.filter fun i : Fin 3 ↦ d i < 0).card ≤
      (Finset.univ.filter fun i : Fin 3 ↦ 0 < d i).card) :
    QuadricLineClass (quadricDiag d b c) := by
  let score : Fin 3 → ℕ := fun i ↦ if 0 < d i then 0 else if d i < 0 then 1 else 2
  obtain ⟨σ, hσ01, hσ12⟩ := exists_perm_sort_fin3 score
  let Pσ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  let Qσ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = σ.symm j then 1 else 0
  have hPQ : Pσ * Qσ = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Pσ, Qσ, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp [Equiv.apply_symm_apply]
    · intro j _ hj; simp [show i ≠ σ j from fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQP : Qσ * Pσ = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Pσ, Qσ, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp [Equiv.symm_apply_apply]
    · intro j _ hj
      simp [show i ≠ σ.symm j from fun h ↦ hj (by rw [h, Equiv.apply_symm_apply])]
    · intro h; exact absurd (Finset.mem_univ _) h
  let d' := d ∘ σ
  let b' := b ∘ σ
  have heq_perm : affineSubst Pσ 0 (quadricDiag d b c) = quadricDiag d' b' c := by
    apply MvPolynomial.funext; intro x
    rw [eval_affineSubst, add_zero, eval_quadricDiag, eval_quadricDiag]
    have hmul (i : Fin 3) : (Pσ *ᵥ x) i = x (σ.symm i) := by
      simp only [Matrix.mulVec, dotProduct, Pσ, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ.symm i)]
      · simp
      · intro j _ hj; simp [show i ≠ σ j from fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hmul]
    have hq : (∑ i : Fin 3, d i * x (σ.symm i) ^ 2) = ∑ j : Fin 3, d' j * x j ^ 2 := by
      simpa [d'] using (Fintype.sum_equiv σ (fun j ↦ d' j * x j ^ 2)
        (fun i ↦ d i * x (σ.symm i) ^ 2) fun j ↦ by simp [d']).symm
    have hl : (∑ i : Fin 3, b i * x (σ.symm i)) = ∑ j : Fin 3, b' j * x j := by
      simpa [b'] using (Fintype.sum_equiv σ (fun j ↦ b' j * x j)
        (fun i ↦ b i * x (σ.symm i)) fun j ↦ by simp [b']).symm
    rw [hq, hl]
  refine quadricLineClass_of_affineSubst Pσ Qσ hPQ hQP 0 ?_
  rw [heq_perm]
  have hIrr' : Irreducible (quadricDiag d' b' c) :=
    heq_perm ▸ irreducible_affineSubst hPQ hQP 0 hIrr
  let α : Fin 3 → ℝ := fun i ↦ if d' i = 0 then 1 else (Real.sqrt |d' i|)⁻¹
  let β : Fin 3 → ℝ := fun i ↦ if d' i = 0 then 0 else -(b' i / (2 * d' i))
  have hα_ne (i : Fin 3) : α i ≠ 0 := by
    by_cases h0 : d' i = 0 <;> simp [α, h0]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal α
  let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i ↦ (α i)⁻¹
  have hMN : M * N = 1 := by
    ext i j; simp only [M, N, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with h <;> simp [hα_ne i]
  have hNM : N * M = 1 := by
    ext i j; simp only [M, N, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with h <;> simp [hα_ne i]
  let s : Fin 3 → ℝ := fun i ↦ if 0 < d' i then 1 else if d' i < 0 then -1 else 0
  let b'' : Fin 3 → ℝ := fun i ↦ if d' i = 0 then b' i else 0
  let c'' : ℝ := c - ∑ i : Fin 3, if d' i = 0 then 0 else b' i ^ 2 / (4 * d' i)
  have heq_scale : affineSubst M β (quadricDiag d' b' c) = quadricDiag s b'' c'' := by
    apply MvPolynomial.funext; intro x
    rw [eval_affineSubst, eval_quadricDiag, eval_quadricDiag]
    have hterm (i : Fin 3) : d' i * ((M *ᵥ x) i + β i) ^ 2 + b' i * ((M *ᵥ x) i + β i) +
        (if d' i = 0 then 0 else b' i ^ 2 / (4 * d' i)) = s i * x i ^ 2 + b'' i * x i := by
      simp only [M, Matrix.mulVec_diagonal]
      rcases lt_trichotomy (d' i) 0 with hneg | hzero | hpos
      · have hne : d' i ≠ 0 := hneg.ne
        have ha : Real.sqrt |d' i| ^ 2 = -d' i := by
          rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg hneg]
        have hs0 : Real.sqrt |d' i| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hne)).ne'
        simp only [α, β, s, b'', hne, hneg, not_lt_of_gt hneg, ↓reduceIte]
        have hα2 : d' i * ((Real.sqrt |d' i|)⁻¹) ^ 2 = -1 := by field_simp [hs0]; linarith
        have hb0 : b' i + 2 * d' i * -(b' i / (2 * d' i)) = 0 := by field_simp [hne]; ring
        have hc0 : d' i * (-(b' i / (2 * d' i))) ^ 2 + b' i * -(b' i / (2 * d' i)) +
            b' i ^ 2 / (4 * d' i) = 0 := by field_simp [hne]; ring
        calc d' i * ((Real.sqrt |d' i|)⁻¹ * x i + -(b' i / (2 * d' i))) ^ 2 +
              b' i * ((Real.sqrt |d' i|)⁻¹ * x i + -(b' i / (2 * d' i))) +
              b' i ^ 2 / (4 * d' i)
            = (d' i * ((Real.sqrt |d' i|)⁻¹) ^ 2) * x i ^ 2 +
                (b' i + 2 * d' i * -(b' i / (2 * d' i))) * ((Real.sqrt |d' i|)⁻¹ * x i) +
                (d' i * (-(b' i / (2 * d' i))) ^ 2 +
                  b' i * -(b' i / (2 * d' i)) + b' i ^ 2 / (4 * d' i)) := by ring
          _ = -1 * x i ^ 2 + 0 * ((Real.sqrt |d' i|)⁻¹ * x i) + 0 := by rw [hα2, hb0, hc0]
          _ = -1 * x i ^ 2 + 0 * x i := by ring
      · simp [α, β, s, b'', hzero]
      · have hne : d' i ≠ 0 := hpos.ne'
        have ha : Real.sqrt |d' i| ^ 2 = d' i := by
          rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hpos]
        have hs0 : Real.sqrt |d' i| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hne)).ne'
        simp only [α, β, s, b'', hne, hpos, ↓reduceIte]
        have hα2 : d' i * ((Real.sqrt |d' i|)⁻¹) ^ 2 = 1 := by field_simp [hs0]; linarith
        have hb0 : b' i + 2 * d' i * -(b' i / (2 * d' i)) = 0 := by field_simp [hne]; ring
        have hc0 : d' i * (-(b' i / (2 * d' i))) ^ 2 + b' i * -(b' i / (2 * d' i)) +
            b' i ^ 2 / (4 * d' i) = 0 := by field_simp [hne]; ring
        calc d' i * ((Real.sqrt |d' i|)⁻¹ * x i + -(b' i / (2 * d' i))) ^ 2 +
              b' i * ((Real.sqrt |d' i|)⁻¹ * x i + -(b' i / (2 * d' i))) +
              b' i ^ 2 / (4 * d' i)
            = (d' i * ((Real.sqrt |d' i|)⁻¹) ^ 2) * x i ^ 2 +
                (b' i + 2 * d' i * -(b' i / (2 * d' i))) * ((Real.sqrt |d' i|)⁻¹ * x i) +
                (d' i * (-(b' i / (2 * d' i))) ^ 2 +
                  b' i * -(b' i / (2 * d' i)) + b' i ^ 2 / (4 * d' i)) := by ring
          _ = 1 * x i ^ 2 + 0 * ((Real.sqrt |d' i|)⁻¹ * x i) + 0 := by rw [hα2, hb0, hc0]
          _ = 1 * x i ^ 2 + 0 * x i := by ring
    have hsum : (∑ i : Fin 3, (d' i * ((M *ᵥ x) i + β i) ^ 2 + b' i * ((M *ᵥ x) i + β i) +
          (if d' i = 0 then 0 else b' i ^ 2 / (4 * d' i)))) =
        ∑ i : Fin 3, (s i * x i ^ 2 + b'' i * x i) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    simp only [Finset.sum_add_distrib] at hsum
    simp only [Pi.add_apply]
    dsimp [c'']; linarith
  refine quadricLineClass_of_affineSubst M N hMN hNM β ?_
  rw [heq_scale]
  have hIrr'' : Irreducible (quadricDiag s b'' c'') :=
    heq_scale ▸ irreducible_affineSubst hMN hNM β hIrr'
  have hnneg_le : (Finset.univ.filter fun i : Fin 3 ↦ d' i < 0).card ≤
      (Finset.univ.filter fun i : Fin 3 ↦ 0 < d' i).card := by
    have he1 : (Finset.univ.filter fun i : Fin 3 ↦ d' i < 0).card =
        (Finset.univ.filter fun i : Fin 3 ↦ d i < 0).card :=
      Finset.card_equiv σ (by intro i; simp [d'])
    have he2 : (Finset.univ.filter fun i : Fin 3 ↦ 0 < d' i).card =
        (Finset.univ.filter fun i : Fin 3 ↦ 0 < d i).card :=
      Finset.card_equiv σ (by intro i; simp [d'])
    rw [he1, he2]; exact hcnt
  have hd'_ne : d' ≠ 0 := fun h ↦ hd_ne (funext fun i ↦
    by simpa [d'] using congrFun h (σ.symm i))
  have hpos_card : 1 ≤ (Finset.univ.filter fun i : Fin 3 ↦ 0 < d' i).card := by
    by_contra h0
    have hnpos : (Finset.univ.filter fun i : Fin 3 ↦ 0 < d' i).card = 0 := by omega
    have hnneg : (Finset.univ.filter fun i : Fin 3 ↦ d' i < 0).card = 0 := by omega
    apply hd'_ne; funext i; change d' i = 0
    have hnp : ¬ 0 < d' i := fun hp ↦ by
      have : 0 < (Finset.univ.filter fun j : Fin 3 ↦ 0 < d' j).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      omega
    have hnn : ¬ d' i < 0 := fun hn ↦ by
      have : 0 < (Finset.univ.filter fun j : Fin 3 ↦ d' j < 0).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
      omega
    linarith
  have hd0_pos : 0 < d' 0 := by
    rcases Finset.card_pos.mp hpos_card with ⟨j, hj⟩
    rw [Finset.mem_filter] at hj
    have hsj : score (σ j) = 0 := by
      change (if 0 < d' j then 0 else if d' j < 0 then 1 else 2) = 0
      simp [hj.2]
    have hs0 : score (σ 0) ≤ score (σ j) := by
      fin_cases j
      · exact le_rfl
      · exact hσ01
      · exact hσ01.trans hσ12
    rw [hsj] at hs0
    change (if 0 < d' 0 then 0 else if d' 0 < 0 then 1 else 2) ≤ 0 at hs0
    by_contra h0; simp only [h0, ↓reduceIte] at hs0; split_ifs at hs0 <;> omega
  have hsc12 : score (σ 1) ≤ score (σ 2) := hσ12
  rcases lt_trichotomy (d' 1) 0 with hd1_neg | hd1_zero | hd1_pos
  · have hd2_zero : d' 2 = 0 := by
      by_contra hd2_ne
      rcases lt_trichotomy (d' 2) 0 with hd2_neg | hd2_zero' | hd2_pos
      · have hn2 : 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ d' i < 0).card := by
          have hsub : ({1, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter fun i : Fin 3 ↦ d' i < 0 := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> simp [Finset.mem_filter, hd1_neg, hd2_neg]
          exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
        have hp1 : (Finset.univ.filter fun i : Fin 3 ↦ 0 < d' i).card ≤ 1 := by
          have hsub : (Finset.univ.filter fun i : Fin 3 ↦ 0 < d' i) ⊆ {0} := fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
            fin_cases i
            · rfl
            · exact absurd hi.2 (not_lt_of_gt hd1_neg)
            · exact absurd hi.2 (not_lt_of_gt hd2_neg)
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      · exact hd2_ne hd2_zero'
      · change (if 0 < d' 1 then 0 else if d' 1 < 0 then 1 else 2) ≤
            (if 0 < d' 2 then 0 else if d' 2 < 0 then 1 else 2) at hsc12
        simp only [not_lt_of_gt hd1_neg, ↓reduceIte, hd1_neg, hd2_pos] at hsc12
        omega
    have hs_eq : s = ![1, -1, 0] := funext fun i ↦ by
      fin_cases i <;> simp [s, hd0_pos, hd1_neg, not_lt_of_gt hd1_neg, hd2_zero]
    have hb_eq : b'' = ![0, 0, b'' 2] := funext fun i ↦ by
      fin_cases i <;> simp [b'', hd0_pos.ne', hd1_neg.ne]
    rw [hs_eq, hb_eq] at hIrr'' ⊢
    exact quadricLineClass_hyperbolic hIrr''
  · have hd2_zero : d' 2 = 0 := by
      change (if 0 < d' 1 then 0 else if d' 1 < 0 then 1 else 2) ≤
          (if 0 < d' 2 then 0 else if d' 2 < 0 then 1 else 2) at hsc12
      simp only [hd1_zero, lt_self_iff_false, ↓reduceIte] at hsc12
      split_ifs at hsc12 with h2p h2n
      · omega
      · omega
      · by_contra h2ne
        rcases lt_trichotomy (d' 2) 0 with h | h | h <;> contradiction
    have hs_eq : s = ![1, 0, 0] := funext fun i ↦ by
      fin_cases i <;> simp [s, hd0_pos, hd1_zero, hd2_zero]
    have hb_eq : b'' = ![0, b'' 1, b'' 2] := funext fun i ↦ by
      fin_cases i <;> simp [b'', hd0_pos.ne']
    rw [hs_eq, hb_eq] at hIrr'' ⊢
    exact quadricLineClass_parabolic_cyl hIrr''
  · rcases lt_trichotomy (d' 2) 0 with hd2_neg | hd2_zero | hd2_pos
    · have hs_eq : s = ![1, 1, -1] := funext fun i ↦ by
        fin_cases i <;> simp [s, hd0_pos, hd1_pos, hd2_neg, not_lt_of_gt hd2_neg]
      have hb_eq : b'' = 0 := funext fun i ↦ by
        fin_cases i <;> simp [b'', hd0_pos.ne', hd1_pos.ne', hd2_neg.ne]
      rw [hs_eq, hb_eq]
      exact quadricLineClass_hyperboloid c''
    · have hs_eq : s = ![1, 1, 0] := funext fun i ↦ by
        fin_cases i <;> simp [s, hd0_pos, hd1_pos, hd2_zero]
      have hb_eq : b'' = ![0, 0, b'' 2] := funext fun i ↦ by
        fin_cases i <;> simp [b'', hd0_pos.ne', hd1_pos.ne']
      rw [hs_eq, hb_eq]
      exact quadricLineClass_elliptic_cyl (b'' 2) c''
    · have hs_eq : s = ![1, 1, 1] := funext fun i ↦ by
        fin_cases i <;> simp [s, hd0_pos, hd1_pos, hd2_pos]
      have hb_eq : b'' = 0 := funext fun i ↦ by
        fin_cases i <;> simp [b'', hd0_pos.ne', hd1_pos.ne', hd2_pos.ne']
      rw [hs_eq, hb_eq]
      exact quadricLineClass_ellipsoid c''

private lemma exists_quadricLineClass {P : MvPolynomial (Fin 3) ℝ}
    (hIrr : Irreducible P) (hdeg : P.totalDegree = 2) : QuadricLineClass P := by
  let A := quadMatrix P
  let hA : A.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, A, quadMatrix, Matrix.of_apply,
      MvPolynomial.pderiv_comm]
  let U : Matrix (Fin 3) (Fin 3) ℝ := hA.eigenvectorUnitary
  let U' : Matrix (Fin 3) (Fin 3) ℝ := star U
  obtain ⟨hUU', hU'U, heq, hd_ne⟩ := quadricDiag_spectral hdeg
  let b₀ : Fin 3 → ℝ := U' *ᵥ fun i ↦ MvPolynomial.eval 0 (MvPolynomial.pderiv i P)
  let c₀ : ℝ := MvPolynomial.eval 0 P
  refine quadricLineClass_of_affineSubst U U' hUU' hU'U 0 ?_
  rw [heq]
  have hIrr₀ : Irreducible (quadricDiag hA.eigenvalues b₀ c₀) :=
    heq ▸ irreducible_affineSubst hUU' hU'U 0 hIrr
  by_cases hcnt : (Finset.univ.filter fun i : Fin 3 ↦ hA.eigenvalues i < 0).card ≤
      (Finset.univ.filter fun i : Fin 3 ↦ 0 < hA.eigenvalues i).card
  · exact quadricDiag_diag_norm_pos hIrr₀ hd_ne hcnt
  · refine quadricLineClass_of_C_mul (r := -1) (by norm_num) ?_
    have hmul : MvPolynomial.C (-1 : ℝ) * quadricDiag hA.eigenvalues b₀ c₀ =
        quadricDiag (-hA.eigenvalues) (-b₀) (-c₀) := by
      apply MvPolynomial.funext; intro x
      simp only [map_mul, MvPolynomial.eval_C, eval_quadricDiag, Fin.sum_univ_three,
        Pi.neg_apply]
      ring
    rw [hmul]
    have hIrr₁ : Irreducible (quadricDiag (-hA.eigenvalues) (-b₀) (-c₀)) :=
      hmul ▸ irreducible_neg_one_mul hIrr₀
    have hd_ne₁ : -hA.eigenvalues ≠ 0 := fun h ↦ hd_ne (neg_eq_zero.mp h)
    have hcnt₁ : (Finset.univ.filter fun i : Fin 3 ↦ (-hA.eigenvalues) i < 0).card ≤
        (Finset.univ.filter fun i : Fin 3 ↦ 0 < (-hA.eigenvalues) i).card := by
      have he1 : (Finset.univ.filter fun i : Fin 3 ↦ (-hA.eigenvalues) i < 0) =
          (Finset.univ.filter fun i : Fin 3 ↦ 0 < hA.eigenvalues i) := by
        ext i; simp [Pi.neg_apply]
      have he2 : (Finset.univ.filter fun i : Fin 3 ↦ 0 < (-hA.eigenvalues) i) =
          (Finset.univ.filter fun i : Fin 3 ↦ hA.eigenvalues i < 0) := by
        ext i; simp [Pi.neg_apply]
      rw [he1, he2]; omega
    exact quadricDiag_diag_norm_pos hIrr₁ hd_ne₁ hcnt₁

/-- Classification of real lines contained in an irreducible quadric surface `{y | eval y P = 0}`:
either at most one line lies on the surface, all lines are parallel (cylinder), all lines pass
through a common vertex (cone), or the lines split into two doubly-ruled families of pairwise
disjoint lines. -/
theorem quadric_lines_classification {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : P.totalDegree = 2) :
    ((linesInZeroLocus P).Finite ∧ (linesInZeroLocus P).ncard ≤ 1) ∨
    (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∀ ℓ ∈ linesInZeroLocus P, ℓ.direction = Submodule.span ℝ {v}) ∨
    (∃ p₀ : Fin 3 → ℝ, ∀ ℓ ∈ linesInZeroLocus P, p₀ ∈ ℓ) ∨
    (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
      (∀ ℓ ∈ linesInZeroLocus P, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
      (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
      (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
      (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
      (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) := by
  rcases (quadricLineClass_iff P).mp (exists_quadricLineClass hP hdeg) with h1 | h2 | h3 |
    ⟨ℱ₁, ℱ₂, hcov, hd1, hd2, hdj1, hdj2, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr ⟨ℱ₁, ℱ₂, hcov, hd1, hd2, hdj1, hdj2⟩))

private lemma card_doublyRuled_branch_le (Q_pts : Finset (EuclideanSpace ℝ (Fin 2)))
    (L₀ : Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (ℱ 𝒢 : Set (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hL₀ : ↑L₀ ⊆ ℱ) (hL₀_es : L₀ ⊆ elekesSharirLines Q_pts)
    (hd : ∀ m ∈ 𝒢, Module.finrank ℝ m.direction = 1)
    (hdj : ∀ m₁ ∈ 𝒢, ∀ m₂ ∈ 𝒢, m₁ ≠ m₂ → Disjoint (m₁ : Set (Fin 3 → ℝ)) m₂)
    (hcr : ∀ ℓ ∈ ℱ, {m ∈ 𝒢 | Disjoint (ℓ : Set (Fin 3 → ℝ)) m}.Finite)
    (hinf : 𝒢.Infinite) : L₀.card ≤ 2 * Q_pts.card := by
  classical
  let bad : Set (AffineSubspace ℝ (Fin 3 → ℝ)) :=
    ⋃ ℓ ∈ (L₀ : Set (AffineSubspace ℝ (Fin 3 → ℝ))),
      {m ∈ 𝒢 | Disjoint (ℓ : Set (Fin 3 → ℝ)) m}
  have hbad_fin : bad.Finite := L₀.finite_toSet.biUnion fun ℓ hℓ ↦ hcr ℓ (hL₀ hℓ)
  have hgood_inf : (𝒢 \ bad).Infinite := hinf.sdiff hbad_fin
  obtain ⟨m₁, hm₁⟩ := hgood_inf.nonempty
  obtain ⟨m₂, hm₂⟩ := (hgood_inf.sdiff (Set.finite_singleton m₁)).nonempty
  obtain ⟨m₃, hm₃⟩ := (hgood_inf.sdiff ((Set.finite_singleton m₂).insert m₁)).nonempty
  have hm₁G : m₁ ∈ 𝒢 := hm₁.1
  have hm₂G : m₂ ∈ 𝒢 := hm₂.1.1
  have hm₃G : m₃ ∈ 𝒢 := hm₃.1.1
  have h12 : m₁ ≠ m₂ := fun h ↦ hm₂.2 (Set.mem_singleton_iff.mpr h.symm)
  have h13 : m₁ ≠ m₃ := fun h ↦ hm₃.2 (Set.mem_insert_iff.mpr (Or.inl h.symm))
  have h23 : m₂ ≠ m₃ :=
    fun h ↦ hm₃.2 (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h.symm)))
  have hmeet (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) (hℓ : ℓ ∈ L₀) (m : AffineSubspace ℝ (Fin 3 → ℝ))
      (hm : m ∈ 𝒢 \ bad) : ((ℓ : Set (Fin 3 → ℝ)) ∩ m).Nonempty := by
    rw [← Set.not_disjoint_iff_nonempty_inter]
    intro hdisj
    apply hm.2
    exact Set.mem_biUnion (Finset.mem_coe.mpr hℓ) ⟨hm.1, hdisj⟩
  have hsub : L₀ ⊆ (elekesSharirLines Q_pts).filter (fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      ((ℓ : Set (Fin 3 → ℝ)) ∩ m₁).Nonempty ∧
      ((ℓ : Set (Fin 3 → ℝ)) ∩ m₂).Nonempty ∧
      ((ℓ : Set (Fin 3 → ℝ)) ∩ m₃).Nonempty) := fun ℓ hℓ ↦
    Finset.mem_filter.mpr
      ⟨hL₀_es hℓ, hmeet ℓ hℓ m₁ hm₁, hmeet ℓ hℓ m₂ hm₂.1, hmeet ℓ hℓ m₃ hm₃.1⟩
  refine (Finset.card_le_card hsub).trans ?_
  exact card_elekesSharirLines_meet_three_skew_le Q_pts
    (hd m₁ hm₁G) (hd m₂ hm₂G) (hd m₃ hm₃G)
    (hdj m₁ hm₁G m₂ hm₂G h12) (hdj m₁ hm₁G m₃ hm₃G h13) (hdj m₂ hm₂G m₃ hm₃G h23)

/-- Any irreducible quadric surface `{y | eval y P = 0}` contains at most `4 * Q_pts.card`
Elekes–Sharir lines of `elekesSharirLines Q_pts`. -/
theorem card_elekesSharirLines_subset_quadric_le {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : P.totalDegree = 2)
    (Q_pts : Finset (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0}] :
    ((elekesSharirLines Q_pts).filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0}).card ≤
      4 * Q_pts.card := by
  classical
  let L := (elekesSharirLines Q_pts).filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
    (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | MvPolynomial.eval y P = 0}
  change L.card ≤ 4 * Q_pts.card
  have hL_sub : ∀ ℓ ∈ L, ℓ ∈ linesInZeroLocus P := fun ℓ hℓ ↦ by
    obtain ⟨hES, hsub⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨p, _, q, _, rfl⟩ := mem_elekesSharirLines_iff.mp hES
    exact (mem_linesInZeroLocus_iff P _).mpr ⟨finrank_direction_elekesSharirLine p q, hsub⟩
  rcases (quadricLineClass_iff P).mp (exists_quadricLineClass hP hdeg) with
    ⟨hfin, hnc⟩ | ⟨v, hv, hdir⟩ | ⟨p₀, hp₀⟩ |
    ⟨ℱ₁, ℱ₂, hcov, hd1, hd2, hdj1, hdj2, hcr1, hcr2, hinf1, hinf2⟩
  · by_cases hQ : Q_pts = ∅
    · subst hQ
      have hempty : L = ∅ := by
        ext ℓ; simp only [L, Finset.notMem_empty, iff_false, Finset.mem_filter,
          mem_elekesSharirLines_iff]
        rintro ⟨⟨p, hp, _⟩, _⟩; exact hp
      rw [hempty]; simp
    · have hcard : 1 ≤ Q_pts.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hQ)
      have hnc_le : L.card ≤ 1 := by
        rw [← Set.ncard_coe_finset L]
        exact (Set.ncard_le_ncard (fun ℓ hℓ ↦ hL_sub ℓ hℓ) hfin).trans hnc
      omega
  · have h_dir_v2 : ∀ p q : EuclideanSpace ℝ (Fin 2), elekesSharirLine p q ∈ L →
        v 2 ≠ 0 ∧ q 0 = p 0 + (2 / v 2) * v 1 ∧ q 1 = p 1 - (2 / v 2) * v 0 := by
      intro p q hℓ
      have hdir_eq : (elekesSharirLine p q).direction = Submodule.span ℝ {v} :=
        hdir _ (hL_sub _ hℓ)
      let x₀ : Fin 3 → ℝ := ![(p 0 + q 0) / 2, (p 1 + q 1) / 2, 0]
      let x₂ : Fin 3 → ℝ := ![(p 0 + q 0) / 2 - (q 1 - p 1), (p 1 + q 1) / 2 + (q 0 - p 0), 2]
      have hx₀ : x₀ ∈ elekesSharirLine p q := by
        rw [mem_elekesSharirLine_iff]; dsimp [x₀]; constructor <;> ring
      have hx₂ : x₂ ∈ elekesSharirLine p q := by
        rw [mem_elekesSharirLine_iff]; dsimp [x₂]; constructor <;> ring
      have hv_mem : x₂ -ᵥ x₀ ∈ Submodule.span ℝ {v} := by
        rw [← hdir_eq]; exact AffineSubspace.vsub_mem_direction hx₂ hx₀
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
      have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
      simp only [Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply, x₂, x₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      have hv2 : v 2 ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at h2; linarith
      have hc_eq : c = 2 / v 2 := by field_simp [hv2]; linarith
      rw [hc_eq] at h0 h1
      refine ⟨hv2, by linarith, by linarith⟩
    by_cases hv2 : v 2 = 0
    · have hempty : L = ∅ := by
        ext ℓ; simp only [Finset.notMem_empty, iff_false]
        intro hℓ
        obtain ⟨p, _, q, _, rfl⟩ := mem_elekesSharirLines_iff.mp (Finset.mem_filter.mp hℓ).1
        exact (h_dir_v2 p q hℓ).1 hv2
      rw [hempty]; simp
    · let q_of : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0 + (2 / v 2) * v 1, p 1 - (2 / v 2) * v 0]
      have hsub_img : L ⊆ Q_pts.image fun p ↦ elekesSharirLine p (q_of p) := by
        intro ℓ hℓ
        obtain ⟨p, hp, q, _, rfl⟩ := mem_elekesSharirLines_iff.mp (Finset.mem_filter.mp hℓ).1
        obtain ⟨_, hq0, hq1⟩ := h_dir_v2 p q hℓ
        refine Finset.mem_image.mpr ⟨p, hp, ?_⟩
        congr 1
        refine PiLp.ext fun i ↦ ?_
        fin_cases i
        · simpa [q_of] using hq0.symm
        · simpa [q_of] using hq1.symm
      exact ((Finset.card_le_card hsub_img).trans Finset.card_image_le).trans (by omega)
  · refine (Finset.card_le_card fun ℓ hℓ ↦ ?_).trans
      ((card_elekesSharirLines_through_point_le Q_pts p₀).trans (by omega))
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓ).1, hp₀ ℓ (hL_sub ℓ hℓ)⟩
  · let L₁ := L.filter fun ℓ ↦ ℓ ∈ ℱ₁
    let L₂ := L.filter fun ℓ ↦ ℓ ∈ ℱ₂
    have hcovL : L ⊆ L₁ ∪ L₂ := fun ℓ hℓ ↦ by
      rcases hcov ℓ (hL_sub ℓ hℓ) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hℓ, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ, h2⟩)
    have h1 : L₁.card ≤ 2 * Q_pts.card :=
      card_doublyRuled_branch_le Q_pts L₁ ℱ₁ ℱ₂
        (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2)
        (fun ℓ hℓ ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1)
        hd2 hdj2 (fun ℓ hℓ ↦ (hcr1 ℓ hℓ).1) hinf2
    have h2 : L₂.card ≤ 2 * Q_pts.card :=
      card_doublyRuled_branch_le Q_pts L₂ ℱ₂ ℱ₁
        (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2)
        (fun ℓ hℓ ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1)
        hd1 hdj1 (fun ℓ hℓ ↦ by
          simpa only [disjoint_comm] using (hcr2 ℓ hℓ).1) hinf1
    calc L.card ≤ (L₁ ∪ L₂).card := Finset.card_le_card hcovL
      _ ≤ L₁.card + L₂.card := Finset.card_union_le _ _
      _ ≤ 2 * Q_pts.card + 2 * Q_pts.card := add_le_add h1 h2
      _ = 4 * Q_pts.card := by ring

end PaperLib.PlanarIncidence.PolynomialPartitionCore
