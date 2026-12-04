/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module


import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Dual Schur polynomials, extended Weyl traces, and integral grid interpolation

This module establishes the algebraic and number-theoretic toolkit underlying the Schur–Lefschetz
transfer for unitary PEL Shimura varieties:

1. **Extended `GL_a(E)` Weyl coefficient system**: given a CM type `Ψ₀`, weight `κ : Weight E`, and
   rank `a`, constructs the determinant-norm twisted representation `extendedWeylRep Ψ₀ κ a N` of
   `GL_a(E)` whose restriction along `entryConj : U(1)(E) → GL_a(E)` agrees identically with the
   definite unitary weight representation `(stdSpace E (Fin a)).weightRep κ.1 κ.2`.
2. **Dual Schur characters and Lagrange–Schur identities**: expresses
   `(∏ r_i)^M · tr(schur κ₀ (diag r⁻¹))` as a symmetric polynomial `dualSchurEsymmPoly` in the
   elementary symmetric functions `e_1, ..., e_a`, and proves the two Lagrange–Vandermonde–Leibniz
   Kronecker extraction identities (`sum_coeff_lagrange_mul_schur_u` and
   `sum_coeff_lagrange_mul_schur_v`) covering both complex-embedding orientations.
3. **Number-field integral grid interpolation and Weyl trace factorization**: proves that monomial
   coefficients of any bounded-degree multivariate polynomial in `MvPolynomial (E →+* ℂ) ℂ[X]` are
   extracted by a fixed finite `ℂ`-linear combination of evaluations on a scaled integral basis
   grid in `𝓞 E`, and factors `(extendedWeylRep Ψ₀ κ a N y⁻¹).trace` into per-place dual Schur
   characters of the roots of `y.val.charpoly`.

## Main definitions

* `PaperLib.Transfer.weightShiftExponent`, `PaperLib.Transfer.dualShiftExponent`: per-place
  nonnegative integer determinant shifts ensuring polynomiality of the dual Schur character.
* `PaperLib.Transfer.detNormTwist`, `PaperLib.Transfer.extendedWeylRep`: the determinant-norm
  character and extended algebraic representation `ξ` of `GL_a(E)` on `WeylIndex (Fin a) κ.1 → ℂ`.
* `PaperLib.Transfer.dualColumnCounts`, `PaperLib.Transfer.schurTrace`,
  `PaperLib.Transfer.dualSchurMvPoly`, `PaperLib.Transfer.dualSchurEsymmPoly`: dual Young diagram
  column counts, diagonal Schur trace, and elementary-symmetric polynomial presentation.
* `PaperLib.Transfer.localSchurPoly`, `PaperLib.Transfer.markingCount`,
  `PaperLib.Transfer.weightShift`: local symmetric polynomials, the positive abelian fibre-power
  multiplicity `m ≥ 1`, and the jump-independent integer Hodge–Tate weight shift `μ`.

## Main results

* `PaperLib.Transfer.extendedWeylRep_apply_entryConj`: restriction of `extendedWeylRep` to
  `U(1)(E)` agrees identically with `(stdSpace E (Fin a)).weightRep κ.1 κ.2`.
* `PaperLib.Transfer.dual_schur_character`: Weyl character inversion formula expressing
  `(∏ r_i)^M · schurTrace κ₀ r⁻¹` in terms of `dualColumnCounts κ₀ a`.
* `PaperLib.Transfer.aeval_dualSchurEsymmPoly`, `PaperLib.Transfer.aeval_dualSchurEsymmPoly_X_mul`,
  `PaperLib.Transfer.eval_aeval_dualSchurEsymmPoly`: elementary-symmetric evaluation identities.
* `PaperLib.Transfer.sum_coeff_lagrange_mul_schur_u`,
  `PaperLib.Transfer.sum_coeff_lagrange_mul_schur_v`: Lagrange–Schur Kronecker extraction at every
  Hodge–Tate jump for both orientations.
* `PaperLib.Transfer.exists_grid_coeff_extractor`: finite integral grid coefficient extraction in
  `MvPolynomial (E →+* ℂ) ℂ[X]`.
* `PaperLib.Transfer.trace_extendedWeylRep_inv_eq_prod`: per-place factorization of
  `(extendedWeylRep Ψ₀ κ a (weightShiftExponent κ a) y⁻¹).trace`.
* `PaperLib.Transfer.weightShift_add_jump_nonneg`: nonnegativity of `z + weightShift Ψ₀ κ a v₀`
  at every Hodge–Tate jump `z ∈ jumps κ a (Ψ₁.Φ v₀)`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in Mathematics
  **129**, Springer (1991), DOI 10.1007/978-1-4612-0979-9.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Mathematical
  Monographs, Oxford University Press (1995), ISBN 978-0-19-853489-1.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies **151**, Princeton University Press (2001),
  DOI 10.1515/9781400837205.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
-/

public section

noncomputable section

namespace PaperLib.Transfer

/-! ## Section 1: Extended `GL_a(E)` Weyl coefficient system -/

section ExtendedCoeffSystem

open Matrix Finset


end ExtendedCoeffSystem

/-! ## Section 2: Dual Schur characters and Lagrange–Vandermonde–Leibniz identities -/

section DualSchurAndLagrange

open Matrix Finset Equiv

/-- Dual Young diagram column counts for rank `a`: `κ^∨(h) = κ(a - h)` for `0 < h < a`. -/
def dualColumnCounts (κ₀ : ℕ → ℕ) (a : ℕ) (h : ℕ) : ℕ :=
  if 0 < h ∧ h < a then κ₀ (a - h) else 0


/-- Split `∏ k ∈ univ.erase j, g k` into `∏ k < j, g k` times `∏ k > j, g k`. -/
private lemma prod_erase_eq_prod_Iio_mul_prod_Ioi {R : Type*} [CommRing R] {a : ℕ} (j : Fin a)
    (g : Fin a → R) :
    ∏ k ∈ Finset.univ.erase j, g k = (∏ k ∈ Finset.Iio j, g k) * ∏ k ∈ Finset.Ioi j, g k := by
  have h_disj : Disjoint (Finset.Iio j) (Finset.Ioi j) := by
    rw [Finset.disjoint_left]; intro k hk₁ hk₂
    exact lt_asymm (Finset.mem_Iio.mp hk₁) (Finset.mem_Ioi.mp hk₂)
  rw [← Finset.prod_union h_disj]
  congr 1; ext k
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
    Finset.mem_Ioi]
  exact ne_iff_lt_or_gt


/-- Strict monotonicity of the shifted dual exponents `w' t = M - λ(t) + t`. -/
private lemma strictMono_dualExponents {a : ℕ} (κ₀ : ℕ → ℕ) (M : ℕ)
    (hM : ∑ h ∈ Finset.Ioo 0 a, κ₀ h ≤ M) :
    StrictMono (fun t : Fin a ↦ M - ∑ h ∈ Finset.Ioo t.1 a, κ₀ h + t.1) := by
  intro t₁ t₂ ht; dsimp only
  have h_sum : ∑ h ∈ Finset.Ioo t₂.1 a, κ₀ h ≤ ∑ h ∈ Finset.Ioo t₁.1 a, κ₀ h :=
    Finset.sum_le_sum_of_subset (Finset.Ioo_subset_Ioo ht.le le_rfl)
  have h_le₁ : ∑ h ∈ Finset.Ioo t₁.1 a, κ₀ h ≤ M :=
    (Finset.sum_le_sum_of_subset (Finset.Ioo_subset_Ioo (Nat.zero_le _) le_rfl)).trans hM
  omega


end DualSchurAndLagrange

/-! ## Section 3: Integral grid interpolation and extended Weyl trace factorization -/

section GridInterpolationAndWeylTrace

open Matrix Finset Equiv


/-- Total degree of a finite sum of multivariate polynomials is bounded by the `Finset.sup` of
their total degrees. -/
private lemma totalDegree_sum_le {σ ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

private lemma totalDegree_prod_le {σ ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)


end GridInterpolationAndWeylTrace

end PaperLib.Transfer

end
