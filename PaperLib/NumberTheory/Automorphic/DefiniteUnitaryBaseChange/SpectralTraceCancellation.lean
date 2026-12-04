/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectral Side Trace Expansion, Intertwining Cancellation, and Hecke Spectral Isolation

Under standard Lean axioms, this module formalizes the spectral side of the Arthur--Labesse
standard and twisted trace formulas, intertwining-operator cancellation for cuspidal/Lefschetz
test functions, algebraic Artin--Dedekind / Lagrange separation of unramified Hecke characters,
spectral base-change extraction for definite unitary groups, low-rank realizations, and
sharpness counterexamples:

1. **Discrete & twisted discrete automorphic spectral side (§1)**:
   finite-support discrete spectral trace functionals `discreteSpectralTrace` with non-negative
   integer multiplicities, central-character decomposition and finite-group character-averaging
   projection, positivity/non-cancellation for positive-type test functions, block-matrix proof
   that non-`θ`-fixed isotypic blocks contribute zero to the twisted trace
   (`twistedBlockTrace_eq_sum_fixed`, `twistedIntertwinerProd_trace_eq_sum_fixed`), and twisted
   discrete spectral expansions `twistedDiscreteSpectralTrace` with involution-orbit pairing.
2. **Arthur--Labesse spectral Levi & intertwining-operator expansion (§2)**:
   Weyl hyperplane determinant factors `weylHyperplaneDet` and `twistedWeylHyperplaneDet` on
   Levi torus Lie algebras (`det(s - 1) ≠ 0` iff `s` has no nonzero fixed vector), standard and
   `θ`-twisted fine spectral expansions `arthurSpectralExpansion` and
   `twistedArthurSpectralExpansion`, and exact cancellation of all proper Levi (`M ⊊ G`)
   continuous/intertwining terms for cuspidal/supercuspidal or Lefschetz test functions.
3. **Linear independence of unramified Hecke characters & spectral separation (§3)**:
   explicit algebraic Lagrange separating Hecke elements `exists_heckeLagrangeSeparator` over
   arbitrary `K`-algebras, single-operator Lagrange polynomials `heckeLagrangeElement` and
   Vandermonde power-moment inversion, Artin--Dedekind linear independence
   `heckeCharacters_linearIndependent`, and unramified character fiber isolation
   `heckeFiberWeight_eq_of_spectral_eq` and `heckePullbackFiber_eq_of_hom_eq`.
4. **Trace-formula spectral transfer & non-vanishing base-change extraction (§4)**:
   factorized spectral traces `factorizedDiscreteTrace` and `factorizedTwistedTrace`,
   endoscopic spectral sums `endoscopicSpectralSum` with proper-endoscopic cancellation,
   pullback fiber equality `spectralTransfer_fiber_eq`, unconditional `θ`-stable base-change
   extraction (`exists_thetaStable_baseChange_lift_of_fiber_ne_zero`,
   `exists_thetaStable_baseChange_lift_of_pos_mem`,
   `exists_thetaStable_baseChange_lift_of_arthur_endoscopic`), and uniqueness under strong
   multiplicity one.
5. **Low-rank realizations (`U(1)`, `U(2)`, `U(3)`) & sharpness counterexamples (§5)**:
   closed-form rank-`1`, `2`, `3` realizations of twisted pairing cancellation, Weyl hyperplane
   factors (`|det(-1 - 1)| = 2` for `U(2)`, `|det(w_3 - 1)| = 3` and `det(r_{12} - 1) = 0` for
   `U(3)`), Lagrange/Vandermonde separation, and four unconditional drop-one-hypothesis
   sharpness counterexamples.

## References

- J. Arthur, *The invariant trace formula. II. Global theory*, J. Amer. Math. Soc. 1 (1988).
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies 120, Princeton Univ. Press, 1989, Ch. 1--2.
- J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), Ch. 4.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, in *On the Stabilization of the
  Trace Formula*, Vol. 1, International Press, 2011, Ch. 4--5.
- J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Annals of
  Mathematics Studies 123, Princeton Univ. Press, 1990, Ch. 4.
-/

public noncomputable section

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-!
## §1. Discrete & Twisted Discrete Automorphic Spectral Side
-/

section DiscreteSpectral

variable {ι T Ω : Type*} [AddCommGroup T] [Module ℂ T]

/-- Finite-support discrete automorphic spectral trace functional
`I_disc(f) = ∑_{π ∈ s} m(π) tr π(f)` with non-negative integer multiplicities `m : ι → ℕ` and
linear distribution characters `tr : ι → (T →ₗ[ℂ] ℂ)`. -/
def discreteSpectralTrace (s : Finset ι) (m : ι → ℕ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) : T →ₗ[ℂ] ℂ :=
  ∑ π ∈ s, ((m π : ℂ) • tr π)

@[simp]
theorem discreteSpectralTrace_apply (s : Finset ι) (m : ι → ℕ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (f : T) :
    discreteSpectralTrace s m tr f = ∑ π ∈ s, (m π : ℂ) * tr π f := by
  simp only [discreteSpectralTrace, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]

/-- Linearity of `discreteSpectralTrace` on finite complex linear combinations of test
functions. -/
theorem discreteSpectralTrace_sum_smul {κ : Type*} (s : Finset ι) (m : ι → ℕ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (u : Finset κ) (a : κ → ℂ) (f : κ → T) :
    discreteSpectralTrace s m tr (∑ k ∈ u, a k • f k) =
      ∑ k ∈ u, a k * discreteSpectralTrace s m tr (f k) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Restricting the discrete spectral sum to representations with strictly positive multiplicity
leaves `discreteSpectralTrace` unchanged. -/
theorem discreteSpectralTrace_filter_pos (s : Finset ι) (m : ι → ℕ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (f : T) :
    discreteSpectralTrace (s.filter fun π ↦ 0 < m π) m tr f =
      discreteSpectralTrace s m tr f := by
  rw [discreteSpectralTrace_apply, discreteSpectralTrace_apply]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun π hπ hnot ↦ ?_
  have hzero : m π = 0 := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hπ, Nat.pos_of_ne_zero hne⟩)
  simp only [hzero, Nat.cast_zero, zero_mul]

/-- Central-character decomposition of the discrete automorphic spectral trace: grouping `s` by
a central-character map `ω : ι → Ω` splits `I_disc(f)` into a sum over distinct central
characters in `s.image ω`. -/
theorem discreteSpectralTrace_centralChar_decomp (s : Finset ι) (m : ι → ℕ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (ω : ι → Ω) (f : T) :
    discreteSpectralTrace s m tr f =
      ∑ χ ∈ @Finset.image _ _ (fun a b ↦ Classical.propDecidable (a = b)) ω s,
        discreteSpectralTrace
          (@Finset.filter _ (fun π ↦ ω π = χ) (fun a ↦ Classical.propDecidable (ω a = χ)) s)
          m tr f := by
  classical
  simp only [discreteSpectralTrace_apply]
  exact (Finset.sum_fiberwise_of_maps_to (s := s) (g := ω)
    (fun π hπ ↦ Finset.mem_image_of_mem ω hπ) (fun π ↦ (m π : ℂ) * tr π f)).symm

/-- Character orthogonality for identical homomorphisms `χ : Z →* ℂˣ` on a finite group `Z`. -/
theorem finiteGroup_centralChar_orthogonality_eq {Z : Type*} [Group Z] [Fintype Z]
    (χ : Z →* ℂˣ) :
    ∑ z : Z, ((χ z)⁻¹ : ℂˣ).val * (χ z).val = (Fintype.card Z : ℂ) := by
  have h1 : ∀ z : Z, ((χ z)⁻¹ : ℂˣ).val * (χ z).val = 1 := fun z ↦ by
    rw [Units.val_inv_eq_inv_val]
    exact inv_mul_cancel₀ (Units.ne_zero (χ z))
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Character orthogonality for distinct homomorphisms `χ ≠ χ₀ : Z →* ℂˣ` on a finite group `Z`:
the character inner product `∑ z : Z, (χ₀ z)⁻¹ * χ z` vanishes. -/
theorem finiteGroup_centralChar_orthogonality_ne {Z : Type*} [Group Z] [Fintype Z]
    (χ₀ χ : Z →* ℂˣ) (hne : χ ≠ χ₀) :
    ∑ z : Z, ((χ₀ z)⁻¹ : ℂˣ).val * (χ z).val = 0 := by
  have hex : ∃ z₀ : Z, χ z₀ ≠ χ₀ z₀ := by
    by_contra hall
    push Not at hall
    exact hne (MonoidHom.ext hall)
  rcases hex with ⟨z₀, hz₀⟩
  set S : ℂ := ∑ z : Z, ((χ₀ z)⁻¹ : ℂˣ).val * (χ z).val
  set c : ℂ := ((χ₀ z₀)⁻¹ : ℂˣ).val * (χ z₀).val
  have hc_ne : c ≠ 1 := by
    intro hc1
    apply hz₀
    apply Units.ext
    have hmul : (χ₀ z₀ : ℂ) * c = (χ₀ z₀ : ℂ) * 1 := congrArg ((χ₀ z₀ : ℂ) * ·) hc1
    have hsimp : (χ₀ z₀ : ℂ) * c = (χ z₀ : ℂ) := by
      simp only [c, Units.val_inv_eq_inv_val, ← mul_assoc,
        mul_inv_cancel₀ (Units.ne_zero (χ₀ z₀)), one_mul]
    rw [hsimp, mul_one] at hmul
    exact hmul
  have hshift : c * S = S := by
    calc
      c * S = ∑ z : Z, c * (((χ₀ z)⁻¹ : ℂˣ).val * (χ z).val) := Finset.mul_sum _ _ _
      _ = ∑ z : Z, ((χ₀ (z₀ * z))⁻¹ : ℂˣ).val * (χ (z₀ * z)).val := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [c, map_mul, Units.val_inv_eq_inv_val, Units.val_mul, mul_inv]
        ring
      _ = S := Fintype.sum_equiv (Equiv.mulLeft z₀) _ _ (fun _ ↦ rfl)
  exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self])).resolve_left
    (sub_ne_zero.mpr hc_ne)

/-- Central-character averaging of a test-function family `fAct : Z → T` against `χ₀⁻¹` isolates
the `ω π = χ₀` summand of `discreteSpectralTrace` up to the group order `|Z|`. -/
theorem discreteSpectralTrace_centralChar_projection {Z : Type*} [Group Z] [Fintype Z]
    (s : Finset ι) (m : ι → ℕ) (tr : ι → (T →ₗ[ℂ] ℂ))
    (ω : ι → (Z →* ℂˣ)) (χ₀ : Z →* ℂˣ) (f₀ : T) (fAct : Z → T)
    (hcov : ∀ π ∈ s, ∀ z : Z, tr π (fAct z) = (ω π z : ℂ) * tr π f₀) :
    discreteSpectralTrace s m tr (∑ z : Z, ((χ₀ z)⁻¹ : ℂˣ).val • fAct z) =
      (Fintype.card Z : ℂ) *
        discreteSpectralTrace
          (@Finset.filter _ (fun π ↦ ω π = χ₀) (fun a ↦ Classical.propDecidable (ω a = χ₀)) s)
          m tr f₀ := by
  classical
  rw [discreteSpectralTrace_apply, discreteSpectralTrace_apply]
  have hterm :
      ∀ π ∈ s,
        (m π : ℂ) * tr π (∑ z : Z, ((χ₀ z)⁻¹ : ℂˣ).val • fAct z) =
          if ω π = χ₀ then (Fintype.card Z : ℂ) * ((m π : ℂ) * tr π f₀) else 0 := by
    intro π hπ
    have hsum :
        tr π (∑ z : Z, ((χ₀ z)⁻¹ : ℂˣ).val • fAct z) =
          tr π f₀ * ∑ z : Z, ((χ₀ z)⁻¹ : ℂˣ).val * (ω π z : ℂ) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [map_smul, smul_eq_mul, hcov π hπ z]
      ring
    rw [hsum]
    by_cases hEq : ω π = χ₀
    · rw [hEq, finiteGroup_centralChar_orthogonality_eq χ₀]
      simp only [↓reduceIte]
      ring
    · rw [finiteGroup_centralChar_orthogonality_ne χ₀ (ω π) hEq]
      simp only [hEq, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]

/-- Real part of `discreteSpectralTrace` expands as a real sum weighted by `m π ∈ ℕ`. -/
theorem discreteSpectralTrace_re (s : Finset ι) (m : ι → ℕ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (f : T) :
    (discreteSpectralTrace s m tr f).re = ∑ π ∈ s, (m π : ℝ) * (tr π f).re := by
  rw [discreteSpectralTrace_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]

/-- Imaginary part of `discreteSpectralTrace` expands as a real sum weighted by `m π ∈ ℕ`. -/
theorem discreteSpectralTrace_im (s : Finset ι) (m : ι → ℕ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (f : T) :
    (discreteSpectralTrace s m tr f).im = ∑ π ∈ s, (m π : ℝ) * (tr π f).im := by
  rw [discreteSpectralTrace_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]

/-- Positivity of the unitary discrete spectral trace: for a positive-type test function `f`
(`0 ≤ (tr π f).re` and `(tr π f).im = 0` on `s`), `discreteSpectralTrace s m tr f` is real and
non-negative. -/
theorem discreteSpectralTrace_re_nonneg_and_im_zero (s : Finset ι) (m : ι → ℕ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (f : T)
    (hre : ∀ π ∈ s, 0 ≤ (tr π f).re) (him : ∀ π ∈ s, (tr π f).im = 0) :
    0 ≤ (discreteSpectralTrace s m tr f).re ∧ (discreteSpectralTrace s m tr f).im = 0 := by
  constructor
  · rw [discreteSpectralTrace_re]
    exact Finset.sum_nonneg fun π hπ ↦ mul_nonneg (Nat.cast_nonneg (m π)) (hre π hπ)
  · rw [discreteSpectralTrace_im]
    exact Finset.sum_eq_zero fun π hπ ↦ by rw [him π hπ, mul_zero]

/-- Vanishing criterion for positive-type discrete traces: under `0 ≤ (tr π f).re`, the real part
of `I_disc(f)` vanishes iff every `π ∈ s` has `m π = 0` or `(tr π f).re = 0`. -/
theorem discreteSpectralTrace_re_eq_zero_iff (s : Finset ι) (m : ι → ℕ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (f : T) (hre : ∀ π ∈ s, 0 ≤ (tr π f).re) :
    (discreteSpectralTrace s m tr f).re = 0 ↔
      ∀ π ∈ s, m π = 0 ∨ (tr π f).re = 0 := by
  rw [discreteSpectralTrace_re,
    Finset.sum_eq_zero_iff_of_nonneg (fun π hπ ↦ mul_nonneg (Nat.cast_nonneg (m π)) (hre π hπ))]
  refine ⟨fun h π hπ ↦ ?_, fun h π hπ ↦ ?_⟩
  · rcases mul_eq_zero.mp (h π hπ) with hm | htr
    · exact Or.inl (Nat.cast_eq_zero.mp hm)
    · exact Or.inr htr
  · rcases h π hπ with hm | htr
    · rw [hm, Nat.cast_zero, zero_mul]
    · rw [htr, mul_zero]

/-- Non-cancellation on unitary discrete spectra: if `f` is positive-type on `s` and a single
representation `π₀ ∈ s` has `0 < m π₀` and `0 < (tr π₀ f).re`, then `I_disc(f)` has strictly
positive real part and is nonzero. -/
theorem discreteSpectralTrace_re_pos_of_mem (s : Finset ι) (m : ι → ℕ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (f : T) (π₀ : ι) (hπ₀ : π₀ ∈ s)
    (hm₀ : 0 < m π₀) (htr₀ : 0 < (tr π₀ f).re) (hre : ∀ π ∈ s, 0 ≤ (tr π f).re) :
    0 < (discreteSpectralTrace s m tr f).re ∧ discreteSpectralTrace s m tr f ≠ 0 := by
  classical
  have hpos : 0 < (discreteSpectralTrace s m tr f).re := by
    rw [discreteSpectralTrace_re,
      ← Finset.add_sum_erase s (fun π ↦ (m π : ℝ) * (tr π f).re) hπ₀]
    have h1 : 0 < (m π₀ : ℝ) * (tr π₀ f).re := mul_pos (Nat.cast_pos.mpr hm₀) htr₀
    have h2 : 0 ≤ ∑ π ∈ s.erase π₀, (m π : ℝ) * (tr π f).re :=
      Finset.sum_nonneg fun π hπ ↦
        mul_nonneg (Nat.cast_nonneg (m π)) (hre π (Finset.mem_of_mem_erase hπ))
    linarith
  refine ⟨hpos, fun hzero ↦ ?_⟩
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end DiscreteSpectral

section TwistedInvolutionTrace

/-- Block-matrix trace theorem for involution-intertwining operators: if a linear operator `M`
on a direct sum `⨁_{i : ι} ℂ^{d i}` sends each isotypic block `i` into block `θ i`
(`j ≠ θ i → M ⟨j, b⟩ ⟨i, a⟩ = 0`), then every non-`θ`-fixed block (`θ i ≠ i`) contributes
identically zero to `Matrix.trace M`. -/
theorem twistedBlockTrace_eq_sum_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (θ : ι → ι)
    (M : Matrix (Σ i : ι, Fin (d i)) (Σ i : ι, Fin (d i)) ℂ)
    (hblock : ∀ i (a : Fin (d i)) j (b : Fin (d j)), j ≠ θ i → M ⟨j, b⟩ ⟨i, a⟩ = 0) :
    Matrix.trace M =
      ∑ i ∈ Finset.univ.filter (fun i ↦ θ i = i), ∑ a : Fin (d i), M ⟨i, a⟩ ⟨i, a⟩ := by
  rw [Matrix.trace, Fintype.sum_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hfix : θ i = i
  · simp only [hfix, ↓reduceIte, Matrix.diag_apply]
  · simp only [hfix, ↓reduceIte, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun a _ ↦ hblock i a i a (Ne.symm hfix)

/-- Twisted trace of an intertwining composition `I_θ * B`: when `B` is block-diagonal across
isotypic components and `I_θ` maps block `i` into block `θ i`, `Matrix.trace (I_θ * B)`
restricts purely to `θ`-fixed components (`θ i = i`). -/
theorem twistedIntertwinerProd_trace_eq_sum_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (θ : ι → ι)
    (Iθ B : Matrix (Σ i : ι, Fin (d i)) (Σ i : ι, Fin (d i)) ℂ)
    (hI : ∀ i (a : Fin (d i)) j (b : Fin (d j)), j ≠ θ i → Iθ ⟨j, b⟩ ⟨i, a⟩ = 0)
    (hB : ∀ i (a : Fin (d i)) j (b : Fin (d j)), j ≠ i → B ⟨j, b⟩ ⟨i, a⟩ = 0) :
    Matrix.trace (Iθ * B) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ θ i = i),
        ∑ a : Fin (d i), ∑ c : Fin (d i), Iθ ⟨i, a⟩ ⟨i, c⟩ * B ⟨i, c⟩ ⟨i, a⟩ := by
  have hprod :
      ∀ i (a : Fin (d i)) j (b : Fin (d j)), j ≠ θ i → (Iθ * B) ⟨j, b⟩ ⟨i, a⟩ = 0 := by
    intro i a j b hj
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      rw [hI k c j b hj, zero_mul]
    · rw [hB i a k c hki, mul_zero]
  rw [twistedBlockTrace_eq_sum_fixed d θ (Iθ * B) hprod]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · intro k _ hki
    exact Finset.sum_eq_zero fun c _ ↦ by rw [hB i a k c hki, mul_zero]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

/-- Off-diagonal `2 × 2` block trace vanishing: for any `2`-cycle pair `{V_ρ, V_{θρ}}` swapped
by `I_θ`, the composite `[[0, X], [Y, 0]]` has trace `0`. -/
theorem offDiagBlock_trace_zero {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin m) ℂ) :
    Matrix.trace (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) X Y
      (0 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  simp only [Matrix.diag_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Finset.sum_const_zero, add_zero]

variable {ι T Ω : Type*} [AddCommGroup T] [Module ℂ T]

/-- Finite-support `θ`-twisted discrete automorphic spectral trace
`I_disc^θ(φ) = ∑_{ρ ∈ s, θ ρ = ρ} m_θ(ρ) tr_θ ρ(φ)`, incorporating the involution-pairing
cancellation of all non-`θ`-fixed representations (`θ ρ ≠ ρ`). -/
def twistedDiscreteSpectralTrace (s : Finset ι) (θ : ι → ι) (m : ι → ℤ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) : T →ₗ[ℂ] ℂ :=
  ∑ ρ ∈ @Finset.filter _ (fun ρ ↦ θ ρ = ρ) (fun ρ ↦ Classical.propDecidable (θ ρ = ρ)) s,
    ((m ρ : ℂ) • tr ρ)

@[simp]
theorem twistedDiscreteSpectralTrace_apply (s : Finset ι) (θ : ι → ι) (m : ι → ℤ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (φ : T) :
    twistedDiscreteSpectralTrace s θ m tr φ =
      ∑ ρ ∈ s, @ite _ (θ ρ = ρ) (Classical.propDecidable (θ ρ = ρ)) ((m ρ : ℂ) * tr ρ φ) 0 := by
  classical
  rw [twistedDiscreteSpectralTrace, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  by_cases hfix : θ ρ = ρ
  · simp only [hfix, ↓reduceIte, LinearMap.smul_apply, smul_eq_mul]
  · simp only [hfix, ↓reduceIte]

/-- Equivalence with a full-support twisted trace functional whose non-`θ`-fixed representations
have vanishing twisted character (`θ ρ ≠ ρ → tr ρ φ = 0`). -/
theorem twistedDiscreteSpectralTrace_eq_full_sum (s : Finset ι) (θ : ι → ι) (m : ι → ℤ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (φ : T) (hvan : ∀ ρ ∈ s, θ ρ ≠ ρ → tr ρ φ = 0) :
    twistedDiscreteSpectralTrace s θ m tr φ = ∑ ρ ∈ s, (m ρ : ℂ) * tr ρ φ := by
  classical
  rw [twistedDiscreteSpectralTrace_apply]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  by_cases hfix : θ ρ = ρ
  · simp only [hfix, ↓reduceIte]
  · simp only [hfix, ↓reduceIte, hvan ρ hρ hfix, mul_zero]

/-- Central-character decomposition of the `θ`-twisted discrete spectral trace. -/
theorem twistedDiscreteSpectralTrace_centralChar_decomp (s : Finset ι) (θ : ι → ι) (m : ι → ℤ)
    (tr : ι → (T →ₗ[ℂ] ℂ)) (ω : ι → Ω) (φ : T) :
    twistedDiscreteSpectralTrace s θ m tr φ =
      ∑ χ ∈ @Finset.image _ _ (fun a b ↦ Classical.propDecidable (a = b)) ω s,
        twistedDiscreteSpectralTrace
          (@Finset.filter _ (fun ρ ↦ ω ρ = χ) (fun a ↦ Classical.propDecidable (ω a = χ)) s)
          θ m tr φ := by
  classical
  simp only [twistedDiscreteSpectralTrace_apply]
  exact (Finset.sum_fiberwise_of_maps_to (s := s) (g := ω)
    (fun ρ hρ ↦ Finset.mem_image_of_mem ω hρ)
    (fun ρ ↦ if θ ρ = ρ then (m ρ : ℂ) * tr ρ φ else 0)).symm

/-- Involution-orbit pairing on a `θ`-stable finite set `s`: any weight whose values cancel on
non-fixed `2`-orbits (`w ρ + w (θ ρ) = 0` for `θ ρ ≠ ρ`) sums purely over the `θ`-fixed subset. -/
theorem involution_orbit_pairing_sum {R : Type*} [AddCommMonoid R]
    (s : Finset ι) (θ : ι → ι) (w : ι → R)
    (hinv : Function.Involutive θ) (hstab : ∀ ρ ∈ s, θ ρ ∈ s)
    (hpair : ∀ ρ ∈ s, θ ρ ≠ ρ → w ρ + w (θ ρ) = 0) :
    ∑ ρ ∈ s, w ρ =
      ∑ ρ ∈ @Finset.filter _ (fun ρ ↦ θ ρ = ρ) (fun ρ ↦ Classical.propDecidable (θ ρ = ρ)) s,
        w ρ := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ ↦ θ ρ = ρ) w]
  suffices haux : ∀ n (t : Finset ι), t.card = n →
      (∀ ρ ∈ t, θ ρ ∈ t) → (∀ ρ ∈ t, θ ρ ≠ ρ) → (∀ ρ ∈ t, w ρ + w (θ ρ) = 0) →
      ∑ ρ ∈ t, w ρ = 0 by
    rw [haux _ (s.filter (fun ρ ↦ θ ρ ≠ ρ)) rfl
      (fun ρ hρ ↦ by
        rcases Finset.mem_filter.mp hρ with ⟨hρs, hne⟩
        exact Finset.mem_filter.mpr ⟨hstab ρ hρs, by rw [hinv ρ]; exact Ne.symm hne⟩)
      (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
      (fun ρ hρ ↦ hpair ρ (Finset.mem_filter.mp hρ).1 (Finset.mem_filter.mp hρ).2), add_zero]
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hcard ht_stab ht_ne ht_pair
    rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Finset.sum_empty
    · have hθx : θ x ∈ t.erase x := Finset.mem_erase.mpr ⟨ht_ne x hx, ht_stab x hx⟩
      set t' := (t.erase x).erase (θ x)
      have hcard' : t'.card < n := hcard ▸
        lt_trans (Finset.card_erase_lt_of_mem hθx) (Finset.card_erase_lt_of_mem hx)
      have hsub : t' ⊆ t := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hstab' : ∀ ρ ∈ t', θ ρ ∈ t' := fun ρ hρ ↦ by
        rcases Finset.mem_erase.mp hρ with ⟨hneθ, hρ1⟩
        rcases Finset.mem_erase.mp hρ1 with ⟨hnex, hρt⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ hnex (hinv.injective h),
          Finset.mem_erase.mpr ⟨fun h ↦ hneθ (by rw [← h, hinv ρ]), ht_stab ρ hρt⟩⟩
      rw [← Finset.add_sum_erase t w hx, ← Finset.add_sum_erase (t.erase x) w hθx,
        ← add_assoc, ht_pair x hx, zero_add]
      exact ih t'.card hcard' t' rfl hstab'
        (fun ρ hρ ↦ ht_ne ρ (hsub hρ)) (fun ρ hρ ↦ ht_pair ρ (hsub hρ))

/-- Existence of a `θ`-stable contributor: whenever `I_disc^θ(φ) ≠ 0`, there exists a `θ`-fixed
representation `ρ ∈ s` (`θ ρ = ρ`) with `m ρ ≠ 0` and `tr ρ φ ≠ 0`. -/
theorem twistedDiscreteSpectralTrace_exists_fixed_of_ne_zero (s : Finset ι) (θ : ι → ι)
    (m : ι → ℤ) (tr : ι → (T →ₗ[ℂ] ℂ)) (φ : T)
    (hne : twistedDiscreteSpectralTrace s θ m tr φ ≠ 0) :
    ∃ ρ ∈ s, θ ρ = ρ ∧ m ρ ≠ 0 ∧ tr ρ φ ≠ 0 := by
  classical
  rw [twistedDiscreteSpectralTrace_apply] at hne
  obtain ⟨ρ, hρ, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases hfix : θ ρ = ρ
  · simp only [hfix, ↓reduceIte] at hterm
    refine ⟨ρ, hρ, hfix, ?_, ?_⟩
    · intro hm
      exact hterm (by rw [hm, Int.cast_zero, zero_mul])
    · intro htr
      exact hterm (by rw [htr, mul_zero])
  · simp only [hfix, ↓reduceIte] at hterm
    exact absurd rfl hterm

end TwistedInvolutionTrace

/-!
## §2. Arthur--Labesse Spectral Levi & Intertwining-Operator Expansion
-/

section WeylDeterminantFactor

/-- Weyl hyperplane determinant factor `det(s - 1)` for a linear automorphism `s` acting on a
Levi torus Lie algebra `𝔞_M^G ≃ ℂ^r`. -/
def weylHyperplaneDet {r : ℕ} (s : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  Matrix.det (s - 1)

/-- Twisted Weyl hyperplane determinant factor `det(s ∘ θ - 1)` on a `θ`-stable Levi torus
Lie algebra `𝔞_M^G ≃ ℂ^r`. -/
def twistedWeylHyperplaneDet {r : ℕ} (s θMat : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  Matrix.det (s * θMat - 1)

/-- Real modulus `|det(s - 1)|` in the denominator of Arthur's fine spectral expansion. -/
def weylDetWeight {r : ℕ} (s : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  ‖weylHyperplaneDet s‖

/-- Real modulus `|det(s ∘ θ - 1)|` in the denominator of the twisted fine spectral expansion. -/
def twistedWeylDetWeight {r : ℕ} (s θMat : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  ‖twistedWeylHyperplaneDet s θMat‖

/-- Arthur's regularity criterion on Levi torus hyperplanes: `det(s - 1) ≠ 0` holds iff `s` fixes
no nonzero vector in `𝔞_M^G` (`(𝔞_M^G)^s = 0`). -/
theorem weylHyperplaneDet_ne_zero_iff_no_fixed_nonzero {r : ℕ}
    (s : Matrix (Fin r) (Fin r) ℂ) :
    weylHyperplaneDet s ≠ 0 ↔ ∀ v : Fin r → ℂ, s.mulVec v = v → v = 0 := by
  unfold weylHyperplaneDet
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro hno v hv
    by_contra hv0
    exact hno ⟨v, hv0, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_self]⟩
  · intro hfix ⟨v, hv0, hmul⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul
    exact hv0 (hfix v hmul)

/-- Twisted regularity criterion on Levi torus hyperplanes: `det(s ∘ θ - 1) ≠ 0` iff `s ∘ θ`
fixes no nonzero vector in `𝔞_M^G` (`(𝔞_M^G)^{sθ} = 0`). -/
theorem twistedWeylHyperplaneDet_ne_zero_iff {r : ℕ}
    (s θMat : Matrix (Fin r) (Fin r) ℂ) :
    twistedWeylHyperplaneDet s θMat ≠ 0 ↔
      ∀ v : Fin r → ℂ, s.mulVec (θMat.mulVec v) = v → v = 0 := by
  have h := weylHyperplaneDet_ne_zero_iff_no_fixed_nonzero (s * θMat)
  unfold twistedWeylHyperplaneDet weylHyperplaneDet at *
  rw [h]
  exact ⟨fun hno v hv ↦ hno v (by rw [← Matrix.mulVec_mulVec, hv]),
    fun hno v hv ↦ hno v (by rw [Matrix.mulVec_mulVec, hv])⟩

/-- Non-regular Weyl elements (fixing a nonzero vector in `𝔞_M^G`) satisfy `det(s - 1) = 0`. -/
theorem weylHyperplaneDet_eq_zero_of_fixed_nonzero {r : ℕ}
    (s : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ) (hv0 : v ≠ 0) (hfix : s.mulVec v = v) :
    weylHyperplaneDet s = 0 := by
  by_contra hne
  exact hv0 ((weylHyperplaneDet_ne_zero_iff_no_fixed_nonzero s).mp hne v hfix)

/-- Positivity of the Arthur determinant factor `|det(s - 1)|⁻¹ > 0` for every regular Weyl
element `s ∈ W(M)_reg`. -/
theorem weylDetWeight_inv_pos_of_regular {r : ℕ} (s : Matrix (Fin r) (Fin r) ℂ)
    (hreg : ∀ v : Fin r → ℂ, s.mulVec v = v → v = 0) :
    0 < (weylDetWeight s)⁻¹ := by
  rw [inv_pos, weylDetWeight, norm_pos_iff]
  exact (weylHyperplaneDet_ne_zero_iff_no_fixed_nonzero s).mpr hreg

/-- For the whole group `M = G` (`r = 0`, `𝔞_G^G = 0`), `det(s - 1) = 1` and `|det(s - 1)| = 1`. -/
@[simp]
theorem weylHyperplaneDet_fin_zero (s : Matrix (Fin 0) (Fin 0) ℂ) :
    weylHyperplaneDet s = 1 ∧ weylDetWeight s = 1 :=
  ⟨by simp only [weylHyperplaneDet, Matrix.det_fin_zero],
    by simp only [weylDetWeight, weylHyperplaneDet, Matrix.det_fin_zero, norm_one]⟩

/-- For the opposite involution `s = -1` on a rank-`r` Levi torus `𝔞_M^G ≃ ℂ^r`,
`det(-1 - 1) = (-2)^r` and `|det(-1 - 1)| = 2^r`. -/
theorem weylHyperplaneDet_neg_one (r : ℕ) :
    weylHyperplaneDet (-1 : Matrix (Fin r) (Fin r) ℂ) = (-2 : ℂ) ^ r ∧
      weylDetWeight (-1 : Matrix (Fin r) (Fin r) ℂ) = (2 : ℝ) ^ r := by
  have hmat : (-1 : Matrix (Fin r) (Fin r) ℂ) - 1 = (-2 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        smul_eq_mul, mul_one]
      ring
    · simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_ne h, Matrix.smul_apply,
        smul_eq_mul, mul_zero, neg_zero, sub_zero]
  have hdet : weylHyperplaneDet (-1 : Matrix (Fin r) (Fin r) ℂ) = (-2 : ℂ) ^ r := by
    rw [weylHyperplaneDet, hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  refine ⟨hdet, ?_⟩
  rw [weylDetWeight, hdet, norm_pow, norm_neg]
  norm_num

/-- Conjugacy invariance of the Weyl hyperplane determinant: for any invertible change of basis
`g` on `𝔞_M^G`, `det(g s g⁻¹ - 1) = det(s - 1)`. -/
theorem weylHyperplaneDet_conj_invariant {r : ℕ}
    (g s : Matrix (Fin r) (Fin r) ℂ) (hg : IsUnit g.det) :
    weylHyperplaneDet (g * s * g⁻¹) = weylHyperplaneDet s := by
  unfold weylHyperplaneDet
  have hmul : g * s * g⁻¹ - 1 = g * (s - 1) * g⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_nonsing_inv g hg]
  rw [hmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hgne : g.det ≠ 0 := hg.ne_zero
  field_simp [hgne]

end WeylDeterminantFactor

section ArthurLeviExpansion

/-- Spectral Levi component in the Arthur--Labesse fine spectral expansion for a standard Levi
subgroup `M`, recording `weylCardM = |W_0^M|`, `weylCardG = |W_0^G|`, `regWeyl = W(M)_reg`,
hyperplane determinant weights `detWeight`, and intertwining traces `s ↦ tr(M_P(s) I_P(·))`. -/
structure SpectralLeviComponent (W T : Type*) [AddCommGroup T] [Module ℂ T] where
  /-- Order `|W_0^M|` of the Levi Weyl group. -/
  weylCardM : ℕ
  /-- Order `|W_0^G|` of the ambient Weyl group. -/
  weylCardG : ℕ
  /-- Finite set `W(M)_reg` (or `W^θ(M)_reg`) of regular Weyl elements. -/
  regWeyl : Finset W
  /-- Hyperplane determinant modulus `|det(s - 1)|` (or `|det(sθ - 1)|`). -/
  detWeight : W → ℝ
  /-- Intertwining trace functional `f ↦ tr(M_P(s) I_P(f))` for each `s ∈ W`. -/
  intertwiningTrace : W → (T →ₗ[ℂ] ℂ)

variable {ι W T : Type*} [AddCommGroup T] [Module ℂ T]

/-- Single-Levi contribution
`(|W_0^M| / |W_0^G|) ∑_{s ∈ W(M)_reg} |det(s - 1)|⁻¹ tr(M_P(s) I_P(f))`
to the Arthur--Labesse fine spectral expansion. -/
def leviSpectralTerm (comp : SpectralLeviComponent W T) : T →ₗ[ℂ] ℂ :=
  ((comp.weylCardM : ℂ) / (comp.weylCardG : ℂ)) •
    ∑ s ∈ comp.regWeyl, (((comp.detWeight s)⁻¹ : ℝ) : ℂ) • comp.intertwiningTrace s

@[simp]
theorem leviSpectralTerm_apply (comp : SpectralLeviComponent W T) (f : T) :
    leviSpectralTerm comp f =
      ((comp.weylCardM : ℂ) / (comp.weylCardG : ℂ)) *
        ∑ s ∈ comp.regWeyl, (((comp.detWeight s)⁻¹ : ℝ) : ℂ) * comp.intertwiningTrace s f := by
  simp only [leviSpectralTerm, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
    smul_eq_mul]

/-- If the intertwining trace vanishes on every regular Weyl element of `M`, the Levi term is
identically `0`. -/
theorem leviSpectralTerm_eq_zero_of_intertwining_zero (comp : SpectralLeviComponent W T) (f : T)
    (hvan : ∀ s ∈ comp.regWeyl, comp.intertwiningTrace s f = 0) :
    leviSpectralTerm comp f = 0 := by
  rw [leviSpectralTerm_apply,
    Finset.sum_eq_zero fun s hs ↦ by rw [hvan s hs, mul_zero], mul_zero]

/-- Operator-level Jacquet vanishing on a Levi component: if the intertwining traces on `M` are
realized as `LinearMap.trace ℂ V ((M_P s).comp (I_P f))` and the parabolically induced operator
`I_P f = 0`, then `leviSpectralTerm comp f = 0`. -/
theorem leviSpectralTerm_eq_zero_of_induced_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (comp : SpectralLeviComponent W T) (M_P : W → (V →ₗ[ℂ] V)) (I_P : T → (V →ₗ[ℂ] V)) (f : T)
    (hrep : ∀ s ∈ comp.regWeyl,
      comp.intertwiningTrace s f = LinearMap.trace ℂ V ((M_P s).comp (I_P f)))
    (hIP : I_P f = 0) :
    leviSpectralTerm comp f = 0 := by
  refine leviSpectralTerm_eq_zero_of_intertwining_zero comp f fun s hs ↦ ?_
  rw [hrep s hs, hIP, LinearMap.comp_zero, map_zero]

/-- Arthur--Labesse fine spectral expansion summed over a finite set `levis` of standard Levi
subgroups `M ∈ ℒ`. -/
def arthurSpectralExpansion (levis : Finset ι)
    (comp : ι → SpectralLeviComponent W T) : T →ₗ[ℂ] ℂ :=
  ∑ M ∈ levis, leviSpectralTerm (comp M)

@[simp]
theorem arthurSpectralExpansion_apply (levis : Finset ι)
    (comp : ι → SpectralLeviComponent W T) (f : T) :
    arthurSpectralExpansion levis comp f = ∑ M ∈ levis, leviSpectralTerm (comp M) f := by
  simp only [arthurSpectralExpansion, LinearMap.coe_sum, Finset.sum_apply]

/-- Coarse splitting of the Arthur--Labesse spectral expansion into the ambient group `M = G₀`
and the sum over all proper standard Levi subgroups `M ⊊ G₀`. -/
theorem arthurSpectralExpansion_split_top_proper [DecidableEq ι]
    (levis : Finset ι) (G₀ : ι) (hG₀ : G₀ ∈ levis)
    (comp : ι → SpectralLeviComponent W T) (f : T) :
    arthurSpectralExpansion levis comp f =
      leviSpectralTerm (comp G₀) f +
        ∑ M ∈ levis.erase G₀, leviSpectralTerm (comp M) f := by
  rw [arthurSpectralExpansion_apply,
    ← Finset.add_sum_erase levis (fun M ↦ leviSpectralTerm (comp M) f) hG₀]

/-- Cancellation of all proper Levi intertwining terms: when `f` has a cuspidal/supercuspidal
or discrete-series Lefschetz component annihilating all proper Levi intertwining traces,
`arthurSpectralExpansion` collapses to the top term `M = G₀`. -/
theorem arthurSpectralExpansion_eq_top_of_cuspidal [DecidableEq ι]
    (levis : Finset ι) (G₀ : ι) (hG₀ : G₀ ∈ levis)
    (comp : ι → SpectralLeviComponent W T) (f : T)
    (hcusp : ∀ M ∈ levis.erase G₀, ∀ s ∈ (comp M).regWeyl,
      (comp M).intertwiningTrace s f = 0) :
    arthurSpectralExpansion levis comp f = leviSpectralTerm (comp G₀) f := by
  rw [arthurSpectralExpansion_split_top_proper levis G₀ hG₀ comp f]
  have hzero : ∑ M ∈ levis.erase G₀, leviSpectralTerm (comp M) f = 0 :=
    Finset.sum_eq_zero fun M hM ↦
      leviSpectralTerm_eq_zero_of_intertwining_zero (comp M) f (hcusp M hM)
  rw [hzero, add_zero]

/-- Collapse of the Arthur--Labesse spectral expansion to `discreteSpectralTrace` when `f` is
cuspidal/Lefschetz on proper Levis and the `M = G₀` term has `|W_0^G| ≠ 0`, `regWeyl = {s₀}`,
`detWeight s₀ = 1` (`𝔞_G^G = 0`), and `intertwiningTrace s₀ = discreteSpectralTrace`. -/
theorem arthurSpectralExpansion_eq_discrete_of_cuspidal [DecidableEq ι] {ρ : Type*}
    (levis : Finset ι) (G₀ : ι) (hG₀ : G₀ ∈ levis)
    (comp : ι → SpectralLeviComponent W T) (s₀ : W)
    (spec : Finset ρ) (m : ρ → ℕ) (tr : ρ → (T →ₗ[ℂ] ℂ)) (f : T)
    (hweyl_eq : (comp G₀).weylCardM = (comp G₀).weylCardG)
    (hweyl_ne : (comp G₀).weylCardG ≠ 0)
    (hreg : (comp G₀).regWeyl = {s₀})
    (hdet : (comp G₀).detWeight s₀ = 1)
    (htop : (comp G₀).intertwiningTrace s₀ f = discreteSpectralTrace spec m tr f)
    (hcusp : ∀ M ∈ levis.erase G₀, ∀ s ∈ (comp M).regWeyl,
      (comp M).intertwiningTrace s f = 0) :
    arthurSpectralExpansion levis comp f = discreteSpectralTrace spec m tr f := by
  rw [arthurSpectralExpansion_eq_top_of_cuspidal levis G₀ hG₀ comp f hcusp,
    leviSpectralTerm_apply, hweyl_eq, hreg, Finset.sum_singleton, hdet, htop,
    div_self (Nat.cast_ne_zero.mpr hweyl_ne), one_mul, inv_one, Complex.ofReal_one, one_mul]

/-- `θ`-twisted Arthur--Labesse fine spectral expansion summed over `θ`-stable standard Levi
subgroups `M ∈ ℒ^θ` (`θLevi M = M`). -/
def twistedArthurSpectralExpansion [DecidableEq ι] (levis : Finset ι) (θLevi : ι → ι)
    (comp : ι → SpectralLeviComponent W T) : T →ₗ[ℂ] ℂ :=
  ∑ M ∈ levis.filter (fun M ↦ θLevi M = M), leviSpectralTerm (comp M)

@[simp]
theorem twistedArthurSpectralExpansion_apply [DecidableEq ι] (levis : Finset ι) (θLevi : ι → ι)
    (comp : ι → SpectralLeviComponent W T) (φ : T) :
    twistedArthurSpectralExpansion levis θLevi comp φ =
      ∑ M ∈ levis.filter (fun M ↦ θLevi M = M), leviSpectralTerm (comp M) φ := by
  simp only [twistedArthurSpectralExpansion, LinearMap.coe_sum, Finset.sum_apply]

/-- Collapse of the `θ`-twisted Arthur--Labesse spectral expansion to `I_disc^θ(φ)` when `φ` has
a twisted cuspidal/Lefschetz component annihilating all proper `θ`-stable Levi intertwining
traces (Arthur--Clozel Ch. 1, Labesse 1999 Ch. 4, Labesse 2011 [L.IV.A] Thm. 4.4). -/
theorem twistedArthurSpectralExpansion_eq_discrete_of_cuspidal [DecidableEq ι] {ρ : Type*}
    (levis : Finset ι) (θLevi : ι → ι) (G₀ : ι) (hG₀ : G₀ ∈ levis) (hG₀_fix : θLevi G₀ = G₀)
    (comp : ι → SpectralLeviComponent W T) (s₀ : W)
    (spec : Finset ρ) (θRep : ρ → ρ) (m : ρ → ℤ) (tr : ρ → (T →ₗ[ℂ] ℂ)) (φ : T)
    (hweyl_eq : (comp G₀).weylCardM = (comp G₀).weylCardG)
    (hweyl_ne : (comp G₀).weylCardG ≠ 0)
    (hreg : (comp G₀).regWeyl = {s₀})
    (hdet : (comp G₀).detWeight s₀ = 1)
    (htop : (comp G₀).intertwiningTrace s₀ φ = twistedDiscreteSpectralTrace spec θRep m tr φ)
    (hcusp : ∀ M ∈ levis.erase G₀, θLevi M = M → ∀ s ∈ (comp M).regWeyl,
      (comp M).intertwiningTrace s φ = 0) :
    twistedArthurSpectralExpansion levis θLevi comp φ =
      twistedDiscreteSpectralTrace spec θRep m tr φ := by
  have hmem : G₀ ∈ levis.filter (fun M ↦ θLevi M = M) := Finset.mem_filter.mpr ⟨hG₀, hG₀_fix⟩
  rw [twistedArthurSpectralExpansion_apply,
    ← Finset.add_sum_erase (levis.filter (fun M ↦ θLevi M = M))
      (fun M ↦ leviSpectralTerm (comp M) φ) hmem]
  have hzero :
      ∑ M ∈ (levis.filter (fun M ↦ θLevi M = M)).erase G₀, leviSpectralTerm (comp M) φ = 0 := by
    refine Finset.sum_eq_zero fun M hM ↦ ?_
    rcases Finset.mem_erase.mp hM with ⟨hne, hMf⟩
    rcases Finset.mem_filter.mp hMf with ⟨hMl, hfix⟩
    exact leviSpectralTerm_eq_zero_of_intertwining_zero (comp M) φ
      (hcusp M (Finset.mem_erase.mpr ⟨hne, hMl⟩) hfix)
  rw [hzero, add_zero, leviSpectralTerm_apply, hweyl_eq, hreg, Finset.sum_singleton, hdet, htop,
    div_self (Nat.cast_ne_zero.mpr hweyl_ne), one_mul, inv_one, Complex.ofReal_one, one_mul]

end ArthurLeviExpansion

/-!
## §3. Linear Independence of Unramified Hecke Characters & Spectral Separation
-/

section HeckeCharacterSeparation

variable {K H ι : Type*} [Field K] [Ring H] [Algebra K H]

/-- Elementary two-character Hecke separator
`e_{j, i}(x) = (λ_j(x) - λ_i(x))⁻¹ • (x - λ_i(x) · 1_H) ∈ H`,
taking value `1` at `λ_j` (whenever `λ_i(x) ≠ λ_j(x)`) and `0` at `λ_i`. -/
def heckePairSeparator (lam : ι → (H →ₐ[K] K)) (i j : ι) (x : H) : H :=
  (lam j x - lam i x)⁻¹ • (x - algebraMap K H (lam i x))

theorem heckePairSeparator_apply_left (lam : ι → (H →ₐ[K] K)) (i j : ι) (x : H) :
    lam i (heckePairSeparator lam i j x) = 0 := by
  simp only [heckePairSeparator, map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, sub_self, smul_zero]

theorem heckePairSeparator_apply_right (lam : ι → (H →ₐ[K] K)) (i j : ι) (x : H)
    (hne : lam i x ≠ lam j x) :
    lam j (heckePairSeparator lam i j x) = 1 := by
  simp only [heckePairSeparator, map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, smul_eq_mul]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne))

/-- Explicit algebraic Artin--Dedekind / Lagrange separator in an arbitrary `K`-algebra `H`:
given finitely many pairwise distinct unramified Hecke characters `λ_i : H →ₐ[K] K` on `s`,
for each `j ∈ s` there exists `h ∈ H` with `λ_i(h) = δ_{i,j}` for all `i ∈ s`. -/
theorem exists_heckeLagrangeSeparator [DecidableEq ι] (s : Finset ι) (lam : ι → (H →ₐ[K] K))
    (hInj : Set.InjOn lam (s : Set ι)) (j : ι) (hj : j ∈ s) :
    ∃ h : H, ∀ i ∈ s, lam i h = if i = j then 1 else 0 := by
  have hsep_pair : ∀ i ∈ s.erase j, ∃ x : H, lam i x ≠ lam j x := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, his⟩
    have hlam : lam i ≠ lam j := fun hEq ↦ hne (hInj his hj hEq)
    by_contra hall
    push Not at hall
    exact hlam (AlgHom.ext hall)
  choose wit hwit using hsep_pair
  let factor : ι → H := fun i ↦
    if hi : i ∈ s.erase j then heckePairSeparator lam i j (wit i hi) else 1
  refine ⟨((s.erase j).toList.map factor).prod, fun i hi ↦ ?_⟩
  rw [map_list_prod]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine List.prod_eq_one fun y hy ↦ ?_
    rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hu with ⟨k, hk, rfl⟩
    have hk' : k ∈ s.erase i := Finset.mem_toList.mp hk
    simp only [factor, hk', ↓reduceDIte]
    exact heckePairSeparator_apply_right lam k i (wit k hk') (hwit k hk')
  · simp only [hij, ↓reduceIte]
    have hi_erase : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
    refine List.prod_eq_zero (List.mem_map.mpr
      ⟨factor i, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi_erase, rfl⟩, ?_⟩)
    simp only [factor, hi_erase, ↓reduceDIte]
    exact heckePairSeparator_apply_left lam i j (wit i hi_erase)

/-- Simultaneous Lagrange separating family `sep : ι → H` satisfying `λ_i(sep j) = δ_{i,j}` for
all `i, j ∈ s`. -/
theorem exists_heckeLagrangeBasis [DecidableEq ι] (s : Finset ι) (lam : ι → (H →ₐ[K] K))
    (hInj : Set.InjOn lam (s : Set ι)) :
    ∃ sep : ι → H, ∀ j ∈ s, ∀ i ∈ s, lam i (sep j) = if i = j then 1 else 0 := by
  have hall : ∀ j : ι, ∃ h : H, j ∈ s → ∀ i ∈ s, lam i h = if i = j then 1 else 0 := by
    intro j
    by_cases hj : j ∈ s
    · rcases exists_heckeLagrangeSeparator s lam hInj j hj with ⟨h, hh⟩
      exact ⟨h, fun _ ↦ hh⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose sep hsep using hall
  exact ⟨sep, fun j hj ↦ hsep j hj⟩

/-- Single-generator Lagrange interpolating polynomial
`P_j(X) = ∏_{i ∈ s \ {j}} (ev j - ev i)⁻¹ (X - ev i) ∈ K[X]`
for separating distinct eigenvalues of a single spherical Hecke operator `T ∈ H`. -/
def heckeLagrangePoly [DecidableEq ι] (s : Finset ι) (ev : ι → K) (j : ι) :
    Polynomial K :=
  ∏ i ∈ s.erase j, Polynomial.C (ev j - ev i)⁻¹ * (Polynomial.X - Polynomial.C (ev i))

/-- Evaluation of the single-generator Lagrange polynomial at a Hecke operator `T ∈ H`. -/
def heckeLagrangeElement [DecidableEq ι] (s : Finset ι) (ev : ι → K) (T : H) (j : ι) : H :=
  Polynomial.aeval T (heckeLagrangePoly s ev j)

theorem heckeLagrangePoly_eval_self [DecidableEq ι] (s : Finset ι) (ev : ι → K)
    (hInj : Set.InjOn ev (s : Set ι)) (j : ι) (hj : j ∈ s) :
    Polynomial.eval (ev j) (heckeLagrangePoly s ev j) = 1 := by
  rw [heckeLagrangePoly, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  rcases Finset.mem_erase.mp hi with ⟨hne, his⟩
  have hev : ev j - ev i ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hne (hInj his hj hEq.symm)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  exact inv_mul_cancel₀ hev

theorem heckeLagrangePoly_eval_ne [DecidableEq ι] (s : Finset ι) (ev : ι → K)
    (i j : ι) (hi : i ∈ s) (hne : i ≠ j) :
    Polynomial.eval (ev i) (heckeLagrangePoly s ev j) = 0 := by
  rw [heckeLagrangePoly, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hi⟩) ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    sub_self, mul_zero]

/-- Explicit single-operator Lagrange separation: whenever a single Hecke operator `T ∈ H`
takes pairwise distinct eigenvalues `λ_i(T)` on `s`, `heckeLagrangeElement` satisfies
`λ_i(h_j) = δ_{i,j}`. -/
theorem lam_heckeLagrangeElement [DecidableEq ι] (s : Finset ι) (lam : ι → (H →ₐ[K] K))
    (T : H) (hInj : Set.InjOn (fun k ↦ lam k T) (s : Set ι)) (j i : ι) (hi : i ∈ s) :
    lam i (heckeLagrangeElement s (fun k ↦ lam k T) T j) = if i = j then 1 else 0 := by
  rw [heckeLagrangeElement, ← Polynomial.aeval_algHom_apply]
  have heval :
      Polynomial.aeval (lam i T) (heckeLagrangePoly s (fun k ↦ lam k T) j) =
        Polynomial.eval (lam i T) (heckeLagrangePoly s (fun k ↦ lam k T) j) := by
    rw [Polynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  rw [heval]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    exact heckeLagrangePoly_eval_self s (fun k ↦ lam k T) hInj i hi
  · simp only [hij, ↓reduceIte]
    exact heckeLagrangePoly_eval_ne s (fun k ↦ lam k T) i j hi hij

/-- Vandermonde power-moment inversion: if a single Hecke operator `T ∈ H` takes pairwise
distinct eigenvalues `λ_i(T)` and the first `n` power moments `∑ i, c i * λ_i(T)^k` all vanish,
then every coefficient `c i = 0`. -/
theorem heckePowerMoments_eq_zero_imp {n : ℕ} (lam : Fin n → (H →ₐ[K] K))
    (T : H) (c : Fin n → K) (hInj : Function.Injective (fun i ↦ lam i T))
    (hmom : ∀ k : Fin n, ∑ i : Fin n, c i * (lam i T) ^ k.val = 0) :
    ∀ i : Fin n, c i = 0 := by
  have hdet : (Matrix.vandermonde (fun i ↦ lam i T)).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hInj
  have hmul : (Matrix.vandermonde (fun i ↦ lam i T)).transpose.mulVec c = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    simpa only [mul_comm] using hmom k
  have hc0 : c = 0 := by
    by_contra hcne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hcne, hmul⟩)
  exact fun i ↦ congrFun hc0 i

/-- Coefficient vanishing for finite linear combinations of pairwise distinct Hecke characters:
if `∑ i ∈ s, c i * λ_i(h) = 0` for all `h ∈ H`, then `c j = 0` for all `j ∈ s`. -/
theorem heckeCharSum_eq_zero_imp (s : Finset ι) (lam : ι → (H →ₐ[K] K)) (c : ι → K)
    (hInj : Set.InjOn lam (s : Set ι))
    (hzero : ∀ h : H, ∑ i ∈ s, c i * lam i h = 0) :
    ∀ j ∈ s, c j = 0 := by
  classical
  intro j hj
  rcases exists_heckeLagrangeSeparator s lam hInj j hj with ⟨h, hh⟩
  have heval := hzero h
  have hcollapse : ∑ i ∈ s, c i * lam i h = c j := by
    rw [Finset.sum_eq_single j]
    · simp only [hh j hj, ↓reduceIte, mul_one]
    · intro i his hij
      simp only [hh i his, hij, ↓reduceIte, mul_zero]
    · intro hnot
      exact absurd hj hnot
  rwa [hcollapse] at heval

/-- Artin--Dedekind linear independence of unramified Hecke characters: any injective family of
`K`-algebra homomorphisms `λ : ι → (H →ₐ[K] K)` is `K`-linearly independent inside `H →ₗ[K] K`. -/
theorem heckeCharacters_linearIndependent (lam : ι → (H →ₐ[K] K))
    (hInj : Function.Injective lam) :
    LinearIndependent K (fun i ↦ (lam i).toLinearMap) := by
  rw [linearIndependent_iff']
  intro s c hsum j hj
  refine heckeCharSum_eq_zero_imp s lam c hInj.injOn (fun h ↦ ?_) j hj
  have happ := congrArg (fun f : H →ₗ[K] K ↦ f h) hsum
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    smul_eq_mul, LinearMap.zero_apply] at happ
  exact happ

/-- Unramified Hecke character fiber weight `∑_{i ∈ s, λ_i = μ} c_i` aggregating all
automorphic multiplicities/traces sharing the same unramified Hecke character `μ : H →ₐ[K] K`. -/
def heckeFiberWeight (s : Finset ι) (c : ι → K) (lam : ι → (H →ₐ[K] K))
    (μ : H →ₐ[K] K) : K :=
  ∑ i ∈ @Finset.filter _ (fun i ↦ lam i = μ)
    (fun i ↦ Classical.propDecidable (lam i = μ)) s, c i

/-- Regrouping a spectral Hecke linear form by its image unramified Hecke characters. -/
theorem heckeSpectralSum_eq_sum_fibers (s : Finset ι) (c : ι → K) (lam : ι → (H →ₐ[K] K))
    (h : H) :
    ∑ i ∈ s, c i * lam i h =
      ∑ μ ∈ @Finset.image _ _ (fun a b ↦ Classical.propDecidable (a = b)) lam s,
        heckeFiberWeight s c lam μ * μ h := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (g := lam)
    (fun i hi ↦ Finset.mem_image_of_mem lam hi) (fun i ↦ c i * lam i h)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [heckeFiberWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- Auxiliary lemma: `heckeFiberWeight` vanishes outside the image `s.image lam`. -/
theorem heckeFiberWeight_eq_zero_of_not_mem_image (s : Finset ι) (c : ι → K)
    (lam : ι → (H →ₐ[K] K)) (μ : H →ₐ[K] K)
    (hnot : μ ∉ @Finset.image _ _ (fun a b ↦ Classical.propDecidable (a = b)) lam s) :
    heckeFiberWeight s c lam μ = 0 := by
  classical
  rw [heckeFiberWeight]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rcases Finset.mem_filter.mp hi with ⟨his, hEq⟩
  exact absurd (Finset.mem_image.mpr ⟨i, his, hEq⟩) hnot

/-- Spectral fiber isolation: if two finite spectral linear forms on `H` agree on every
unramified Hecke operator `h ∈ H`, then their fiber weights agree identically on EVERY
unramified character `μ : H →ₐ[K] K`. -/
theorem heckeFiberWeight_eq_of_spectral_eq {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (c₁ : ι₁ → K) (lam₁ : ι₁ → (H →ₐ[K] K))
    (s₂ : Finset ι₂) (c₂ : ι₂ → K) (lam₂ : ι₂ → (H →ₐ[K] K))
    (heq : ∀ h : H, ∑ i ∈ s₁, c₁ i * lam₁ i h = ∑ k ∈ s₂, c₂ k * lam₂ k h)
    (μ : H →ₐ[K] K) :
    heckeFiberWeight s₁ c₁ lam₁ μ = heckeFiberWeight s₂ c₂ lam₂ μ := by
  classical
  set U : Finset (H →ₐ[K] K) := (s₁.image lam₁) ∪ (s₂.image lam₂)
  by_cases hμ : μ ∈ U
  · have hzero :
        ∀ h : H,
          ∑ ν ∈ U, (heckeFiberWeight s₁ c₁ lam₁ ν - heckeFiberWeight s₂ c₂ lam₂ ν) * ν h = 0 := by
      intro h
      have h1 : ∑ ν ∈ U, heckeFiberWeight s₁ c₁ lam₁ ν * ν h = ∑ i ∈ s₁, c₁ i * lam₁ i h := by
        rw [heckeSpectralSum_eq_sum_fibers s₁ c₁ lam₁ h]
        refine (Finset.sum_subset Finset.subset_union_left fun ν _ hnot ↦ ?_).symm
        rw [heckeFiberWeight_eq_zero_of_not_mem_image s₁ c₁ lam₁ ν hnot, zero_mul]
      have h2 : ∑ ν ∈ U, heckeFiberWeight s₂ c₂ lam₂ ν * ν h = ∑ k ∈ s₂, c₂ k * lam₂ k h := by
        rw [heckeSpectralSum_eq_sum_fibers s₂ c₂ lam₂ h]
        refine (Finset.sum_subset Finset.subset_union_right fun ν _ hnot ↦ ?_).symm
        rw [heckeFiberWeight_eq_zero_of_not_mem_image s₂ c₂ lam₂ ν hnot, zero_mul]
      calc
        ∑ ν ∈ U, (heckeFiberWeight s₁ c₁ lam₁ ν - heckeFiberWeight s₂ c₂ lam₂ ν) * ν h
            = (∑ ν ∈ U, heckeFiberWeight s₁ c₁ lam₁ ν * ν h) -
                ∑ ν ∈ U, heckeFiberWeight s₂ c₂ lam₂ ν * ν h := by
              simp only [sub_mul, Finset.sum_sub_distrib]
        _ = (∑ i ∈ s₁, c₁ i * lam₁ i h) - ∑ k ∈ s₂, c₂ k * lam₂ k h := by rw [h1, h2]
        _ = 0 := sub_eq_zero.mpr (heq h)
    exact sub_eq_zero.mp (heckeCharSum_eq_zero_imp U id
      (fun ν ↦ heckeFiberWeight s₁ c₁ lam₁ ν - heckeFiberWeight s₂ c₂ lam₂ ν)
      (Set.injOn_id _) hzero μ hμ)
  · rw [heckeFiberWeight_eq_zero_of_not_mem_image s₁ c₁ lam₁ μ
        (fun h ↦ hμ (Finset.mem_union_left _ h)),
      heckeFiberWeight_eq_zero_of_not_mem_image s₂ c₂ lam₂ μ
        (fun h ↦ hμ (Finset.mem_union_right _ h))]

/-- Existence of a matching spectral constituent on the right-hand side whenever a character
fiber has nonzero weight on the left-hand side. -/
theorem heckeFiber_nonempty_of_weight_ne_zero {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (c₁ : ι₁ → K) (lam₁ : ι₁ → (H →ₐ[K] K))
    (s₂ : Finset ι₂) (c₂ : ι₂ → K) (lam₂ : ι₂ → (H →ₐ[K] K))
    (heq : ∀ h : H, ∑ i ∈ s₁, c₁ i * lam₁ i h = ∑ k ∈ s₂, c₂ k * lam₂ k h)
    (μ : H →ₐ[K] K) (hne : heckeFiberWeight s₁ c₁ lam₁ μ ≠ 0) :
    ∃ k ∈ s₂, lam₂ k = μ ∧ c₂ k ≠ 0 := by
  classical
  have h2 : heckeFiberWeight s₂ c₂ lam₂ μ ≠ 0 := by
    rw [← heckeFiberWeight_eq_of_spectral_eq s₁ c₁ lam₁ s₂ c₂ lam₂ heq μ]
    exact hne
  rw [heckeFiberWeight] at h2
  obtain ⟨k, hk, hck⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  rcases Finset.mem_filter.mp hk with ⟨hks, hlam⟩
  exact ⟨k, hks, hlam, hck⟩

/-- Pullback spectral fiber isolation along an unramified Hecke algebra homomorphism
`b : H₁ →ₐ[K] H₂`: equality `∑ i ∈ s₁, c₁ i * λ₁ i (b h) = ∑ k ∈ s₂, c₂ k * λ₂ k h` for all
`h ∈ H₁` forces equality of fiber weights on every pullback character `μ : H₁ →ₐ[K] K`. -/
theorem heckePullbackFiber_eq_of_hom_eq {H₁ H₂ ι₁ ι₂ : Type*}
    [Ring H₁] [Algebra K H₁] [Ring H₂] [Algebra K H₂]
    (b : H₁ →ₐ[K] H₂)
    (s₁ : Finset ι₁) (c₁ : ι₁ → K) (lam₁ : ι₁ → (H₂ →ₐ[K] K))
    (s₂ : Finset ι₂) (c₂ : ι₂ → K) (lam₂ : ι₂ → (H₁ →ₐ[K] K))
    (heq : ∀ h : H₁, ∑ i ∈ s₁, c₁ i * lam₁ i (b h) = ∑ k ∈ s₂, c₂ k * lam₂ k h)
    (μ : H₁ →ₐ[K] K) :
    heckeFiberWeight s₁ c₁ (fun i ↦ (lam₁ i).comp b) μ = heckeFiberWeight s₂ c₂ lam₂ μ :=
  heckeFiberWeight_eq_of_spectral_eq s₁ c₁ (fun i ↦ (lam₁ i).comp b) s₂ c₂ lam₂ heq μ

end HeckeCharacterSeparation

/-!
## §4. Trace-Formula Spectral Transfer & Non-Vanishing Base-Change Extraction
-/

section SpectralTransferExtraction

variable {ιU ιGL TS TGL HU HGL : Type*}
  [AddCommGroup TS] [Module ℂ TS] [AddCommGroup TGL] [Module ℂ TGL]
  [Ring HU] [Algebra ℂ HU] [Ring HGL] [Algebra ℂ HGL]

/-- Factorized definite unitary discrete spectral trace for a decomposable test function
`f = f_S ⊗ h^S`: `I_disc^{U(V)}(f_S ⊗ h^S) = ∑_{π ∈ sU} m(π) tr π_S(f_S) λ_π(h^S)`. -/
def factorizedDiscreteTrace (sU : Finset ιU) (mU : ιU → ℕ)
    (trSU : ιU → (TS →ₗ[ℂ] ℂ)) (lamU : ιU → (HU →ₐ[ℂ] ℂ)) (fS : TS) (h : HU) : ℂ :=
  ∑ π ∈ sU, ((mU π : ℂ) * trSU π fS) * lamU π h

/-- Factorized `θ`-twisted `GL_n(E)` discrete spectral trace for a decomposable test function
`φ = φ_S ⊗ h^S`:
`I_disc^{GL_n, θ}(φ_S ⊗ h^S) = ∑_{ρ ∈ sGL, θ ρ = ρ} m_θ(ρ) tr_θ ρ_S(φ_S) λ_ρ(h^S)`. -/
def factorizedTwistedTrace (sGL : Finset ιGL) (θ : ιGL → ιGL) (mGL : ιGL → ℤ)
    (trSGL : ιGL → (TGL →ₗ[ℂ] ℂ)) (lamGL : ιGL → (HGL →ₐ[ℂ] ℂ)) (φS : TGL) (h : HGL) : ℂ :=
  ∑ ρ ∈ sGL,
    @ite _ (θ ρ = ρ) (Classical.propDecidable (θ ρ = ρ))
      (((mGL ρ : ℂ) * trSGL ρ φS) * lamGL ρ h) 0

/-- Identification of `factorizedDiscreteTrace` with `discreteSpectralTrace` evaluated on the
Hecke-scaled local traces `π ↦ λ_π(h) • tr π_S`. -/
theorem factorizedDiscreteTrace_eq_discreteSpectralTrace (sU : Finset ιU) (mU : ιU → ℕ)
    (trSU : ιU → (TS →ₗ[ℂ] ℂ)) (lamU : ιU → (HU →ₐ[ℂ] ℂ)) (fS : TS) (h : HU) :
    factorizedDiscreteTrace sU mU trSU lamU fS h =
      discreteSpectralTrace sU mU (fun π ↦ lamU π h • trSU π) fS := by
  rw [factorizedDiscreteTrace, discreteSpectralTrace_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Identification of `factorizedTwistedTrace` with `twistedDiscreteSpectralTrace` evaluated on
the Hecke-scaled local twisted traces `ρ ↦ λ_ρ(h) • tr_θ ρ_S`. -/
theorem factorizedTwistedTrace_eq_twistedDiscreteSpectralTrace (sGL : Finset ιGL) (θ : ιGL → ιGL)
    (mGL : ιGL → ℤ) (trSGL : ιGL → (TGL →ₗ[ℂ] ℂ)) (lamGL : ιGL → (HGL →ₐ[ℂ] ℂ))
    (φS : TGL) (h : HGL) :
    factorizedTwistedTrace sGL θ mGL trSGL lamGL φS h =
      twistedDiscreteSpectralTrace sGL θ mGL (fun ρ ↦ lamGL ρ h • trSGL ρ) φS := by
  classical
  rw [factorizedTwistedTrace, twistedDiscreteSpectralTrace_apply]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  by_cases hfix : θ ρ = ρ
  · simp only [hfix, ↓reduceIte, LinearMap.smul_apply, smul_eq_mul]
    ring
  · simp only [hfix, ↓reduceIte]

/-- Endoscopic spectral expansion `∑_{e ∈ endo} ι(G, H_e) S_disc^{H_e}(φ^{H_e})` over a finite
family of elliptic twisted endoscopic groups `e ∈ endo`. -/
def endoscopicSpectralSum {ε T : Type*} [AddCommGroup T] [Module ℂ T]
    (endo : Finset ε) (coeff : ε → ℂ) (stableTrace : ε → (T →ₗ[ℂ] ℂ)) : T →ₗ[ℂ] ℂ :=
  ∑ e ∈ endo, coeff e • stableTrace e

@[simp]
theorem endoscopicSpectralSum_apply {ε T : Type*} [AddCommGroup T] [Module ℂ T]
    (endo : Finset ε) (coeff : ε → ℂ) (stableTrace : ε → (T →ₗ[ℂ] ℂ)) (φ : T) :
    endoscopicSpectralSum endo coeff stableTrace φ = ∑ e ∈ endo, coeff e * stableTrace e φ := by
  simp only [endoscopicSpectralSum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]

/-- Cancellation of proper endoscopic spectral terms: when the principal endoscopic group `e₀`
has coefficient `1` (`ι(GL_n, U(V)) = 1`) and every proper elliptic endoscopic group
`e ∈ endo.erase e₀` receives a vanishing local transfer (`stableTrace e φ = 0`, e.g. for a
supercuspidal or simple test function), `endoscopicSpectralSum` collapses to `stableTrace e₀ φ`. -/
theorem endoscopicSpectralSum_eq_principal_of_cuspidal {ε T : Type*} [DecidableEq ε]
    [AddCommGroup T] [Module ℂ T]
    (endo : Finset ε) (e₀ : ε) (he₀ : e₀ ∈ endo)
    (coeff : ε → ℂ) (stableTrace : ε → (T →ₗ[ℂ] ℂ)) (φ : T)
    (hcoeff : coeff e₀ = 1) (hproper : ∀ e ∈ endo.erase e₀, stableTrace e φ = 0) :
    endoscopicSpectralSum endo coeff stableTrace φ = stableTrace e₀ φ := by
  rw [endoscopicSpectralSum_apply,
    ← Finset.add_sum_erase endo (fun e ↦ coeff e * stableTrace e φ) he₀, hcoeff, one_mul]
  have hzero : ∑ e ∈ endo.erase e₀, coeff e * stableTrace e φ = 0 :=
    Finset.sum_eq_zero fun e he ↦ by rw [hproper e he, mul_zero]
  rw [hzero, add_zero]

/-- Spectral fiber equality under base-change transfer (Labesse [L.IV.A] §5, Arthur--Clozel Ch. 2):
if `I_disc^{U(V)}(f_S ⊗ b^S(h)) = I_disc^{GL_n, θ}(φ_S ⊗ h)` holds for all `h ∈ H^S(GL_n(E))`,
then for every unramified `GL_n(E)`-Hecke character `μ`, the unitary pullback fiber weight
equals the `θ`-fixed twisted `GL_n(E)` fiber weight. -/
theorem spectralTransfer_fiber_eq (b : HGL →ₐ[ℂ] HU)
    (sU : Finset ιU) (mU : ιU → ℕ) (trSU : ιU → (TS →ₗ[ℂ] ℂ)) (lamU : ιU → (HU →ₐ[ℂ] ℂ))
    (sGL : Finset ιGL) (θ : ιGL → ιGL) (mGL : ιGL → ℤ)
    (trSGL : ιGL → (TGL →ₗ[ℂ] ℂ)) (lamGL : ιGL → (HGL →ₐ[ℂ] ℂ))
    (fS : TS) (φS : TGL)
    (htrace : ∀ h : HGL,
      factorizedDiscreteTrace sU mU trSU lamU fS (b h) =
        factorizedTwistedTrace sGL θ mGL trSGL lamGL φS h)
    (μ : HGL →ₐ[ℂ] ℂ) :
    heckeFiberWeight sU (fun π ↦ (mU π : ℂ) * trSU π fS) (fun π ↦ (lamU π).comp b) μ =
      heckeFiberWeight sGL
        (fun ρ ↦ @ite _ (θ ρ = ρ) (Classical.propDecidable (θ ρ = ρ))
          ((mGL ρ : ℂ) * trSGL ρ φS) 0)
        lamGL μ := by
  classical
  refine heckePullbackFiber_eq_of_hom_eq b sU (fun π ↦ (mU π : ℂ) * trSU π fS) lamU
    sGL (fun ρ ↦ if θ ρ = ρ then (mGL ρ : ℂ) * trSGL ρ φS else 0) lamGL (fun h ↦ ?_) μ
  have heq := htrace h
  rw [factorizedDiscreteTrace, factorizedTwistedTrace] at heq
  rw [heq]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  by_cases hfix : θ ρ = ρ
  · simp only [hfix, ↓reduceIte]
  · simp only [hfix, ↓reduceIte, zero_mul]

/-- Non-vanishing `θ`-stable base-change extraction (Labesse *Astérisque* 336 / [L.IV.A] Cor. 5.3,
Arthur--Clozel Ch. 2): whenever a unitary unramified packet fiber over `λ₀ ∘ b^S` has nonzero
weighted trace `∑_{π ∈ F} m(π) tr π_S(f_S) ≠ 0`, there exists a `θ`-stable (`θ ρ = ρ`) twisted
discrete automorphic representation `ρ ∈ sGL` with `λ_ρ = λ₀ ∘ b^S`, `m_θ(ρ) ≠ 0`, and
`tr_θ ρ_S(φ_S) ≠ 0`. -/
theorem exists_thetaStable_baseChange_lift_of_fiber_ne_zero (b : HGL →ₐ[ℂ] HU)
    (sU : Finset ιU) (mU : ιU → ℕ) (trSU : ιU → (TS →ₗ[ℂ] ℂ)) (lamU : ιU → (HU →ₐ[ℂ] ℂ))
    (sGL : Finset ιGL) (θ : ιGL → ιGL) (mGL : ιGL → ℤ)
    (trSGL : ιGL → (TGL →ₗ[ℂ] ℂ)) (lamGL : ιGL → (HGL →ₐ[ℂ] ℂ))
    (fS : TS) (φS : TGL) (lam₀ : HU →ₐ[ℂ] ℂ)
    (htrace : ∀ h : HGL,
      factorizedDiscreteTrace sU mU trSU lamU fS (b h) =
        factorizedTwistedTrace sGL θ mGL trSGL lamGL φS h)
    (hfiber : heckeFiberWeight sU (fun π ↦ (mU π : ℂ) * trSU π fS)
      (fun π ↦ (lamU π).comp b) (lam₀.comp b) ≠ 0) :
    ∃ ρ ∈ sGL, θ ρ = ρ ∧ lamGL ρ = lam₀.comp b ∧ mGL ρ ≠ 0 ∧ trSGL ρ φS ≠ 0 := by
  classical
  have hGL_ne :
      heckeFiberWeight sGL
        (fun ρ ↦ if θ ρ = ρ then (mGL ρ : ℂ) * trSGL ρ φS else 0)
        lamGL (lam₀.comp b) ≠ 0 := by
    rw [← spectralTransfer_fiber_eq b sU mU trSU lamU sGL θ mGL trSGL lamGL fS φS htrace
      (lam₀.comp b)]
    exact hfiber
  rw [heckeFiberWeight] at hGL_ne
  obtain ⟨ρ, hρf, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hGL_ne
  rcases Finset.mem_filter.mp hρf with ⟨hρs, hlam⟩
  by_cases hfix : θ ρ = ρ
  · simp only [hfix, ↓reduceIte] at hterm
    exact ⟨ρ, hρs, hfix, hlam,
      fun hm ↦ hterm (by rw [hm, Int.cast_zero, zero_mul]),
      fun htr ↦ hterm (by rw [htr, mul_zero])⟩
  · simp only [hfix, ↓reduceIte] at hterm
    exact absurd rfl hterm

/-- Unconditional non-cancellation base-change extraction for definite unitary groups: given a
positive-type ramified test function `f_S` (`0 ≤ (tr π_S(f_S)).re` on `sU`) and any single
definite unitary representation `π₀ ∈ sU` with `0 < m(π₀)` and `0 < (tr π₀_S(f_S)).re`, no
cancellation can occur in its unramified fiber, so a `θ`-stable base-change lift `ρ ∈ sGL` with
`λ_ρ = λ_{π₀} ∘ b^S` exists unconditionally. -/
theorem exists_thetaStable_baseChange_lift_of_pos_mem (b : HGL →ₐ[ℂ] HU)
    (sU : Finset ιU) (mU : ιU → ℕ) (trSU : ιU → (TS →ₗ[ℂ] ℂ)) (lamU : ιU → (HU →ₐ[ℂ] ℂ))
    (sGL : Finset ιGL) (θ : ιGL → ιGL) (mGL : ιGL → ℤ)
    (trSGL : ιGL → (TGL →ₗ[ℂ] ℂ)) (lamGL : ιGL → (HGL →ₐ[ℂ] ℂ))
    (fS : TS) (φS : TGL) (π₀ : ιU) (hπ₀ : π₀ ∈ sU)
    (hm₀ : 0 < mU π₀) (htr₀ : 0 < (trSU π₀ fS).re)
    (hre : ∀ π ∈ sU, 0 ≤ (trSU π fS).re)
    (htrace : ∀ h : HGL,
      factorizedDiscreteTrace sU mU trSU lamU fS (b h) =
        factorizedTwistedTrace sGL θ mGL trSGL lamGL φS h) :
    ∃ ρ ∈ sGL, θ ρ = ρ ∧ lamGL ρ = (lamU π₀).comp b ∧ mGL ρ ≠ 0 ∧ trSGL ρ φS ≠ 0 := by
  classical
  refine exists_thetaStable_baseChange_lift_of_fiber_ne_zero b sU mU trSU lamU sGL θ mGL
    trSGL lamGL fS φS (lamU π₀) htrace ?_
  set F : Finset ιU := sU.filter (fun π ↦ (lamU π).comp b = (lamU π₀).comp b)
  have hfib_eq :
      heckeFiberWeight sU (fun π ↦ (mU π : ℂ) * trSU π fS)
        (fun π ↦ (lamU π).comp b) ((lamU π₀).comp b) =
        discreteSpectralTrace F mU trSU fS := by
    rw [heckeFiberWeight, discreteSpectralTrace_apply]
  rw [hfib_eq]
  exact (discreteSpectralTrace_re_pos_of_mem F mU trSU fS π₀
    (Finset.mem_filter.mpr ⟨hπ₀, rfl⟩) hm₀ htr₀
    (fun π hπ ↦ hre π (Finset.mem_filter.mp hπ).1)).2

/-- End-to-end Arthur--Labesse + endoscopic spectral extraction theorem uniting §§1--4: from
cuspidal collapse of the unitary and `θ`-twisted Arthur--Labesse Levi expansions, proper
endoscopic cancellation (`endo.erase e₀`), and a positive-type local witness `π₀ ∈ sU`, deduce
the existence of a `θ`-stable twisted discrete automorphic base-change lift `ρ ∈ sGL`. -/
theorem exists_thetaStable_baseChange_lift_of_arthur_endoscopic
    {LU LGL WU WGL ε : Type*} [DecidableEq LU] [DecidableEq LGL] [DecidableEq ε]
    (b : HGL →ₐ[ℂ] HU)
    (levisU : Finset LU) (GU : LU) (hGU : GU ∈ levisU) (wU₀ : WU)
    (compU : HGL → LU → SpectralLeviComponent WU TS) (levisGL : Finset LGL)
    (θLevi : LGL → LGL) (GGL : LGL) (hGGL : GGL ∈ levisGL) (hGGL_fix : θLevi GGL = GGL)
    (wGL₀ : WGL) (compGL : HGL → LGL → SpectralLeviComponent WGL TGL)
    (endo : Finset ε) (e₀ : ε) (he₀ : e₀ ∈ endo) (coeff : ε → ℂ)
    (stableTrace : HGL → ε → (TGL →ₗ[ℂ] ℂ)) (sU : Finset ιU) (mU : ιU → ℕ)
    (trSU : ιU → (TS →ₗ[ℂ] ℂ)) (lamU : ιU → (HU →ₐ[ℂ] ℂ)) (sGL : Finset ιGL) (θ : ιGL → ιGL)
    (mGL : ιGL → ℤ) (trSGL : ιGL → (TGL →ₗ[ℂ] ℂ)) (lamGL : ιGL → (HGL →ₐ[ℂ] ℂ))
    (fS : TS) (φS : TGL) (π₀ : ιU) (hπ₀ : π₀ ∈ sU) (hm₀ : 0 < mU π₀)
    (htr₀ : 0 < (trSU π₀ fS).re) (hre : ∀ π ∈ sU, 0 ≤ (trSU π fS).re) (hcoeff : coeff e₀ = 1)
    (hcompU_top : ∀ h : HGL, (compU h GU).weylCardM = (compU h GU).weylCardG ∧
      (compU h GU).weylCardG ≠ 0 ∧ (compU h GU).regWeyl = {wU₀} ∧
      (compU h GU).detWeight wU₀ = 1 ∧
      (compU h GU).intertwiningTrace wU₀ fS =
        discreteSpectralTrace sU mU (fun π ↦ lamU π (b h) • trSU π) fS)
    (hcuspU : ∀ h : HGL, ∀ M ∈ levisU.erase GU, ∀ s ∈ (compU h M).regWeyl,
      (compU h M).intertwiningTrace s fS = 0)
    (hcompGL_top : ∀ h : HGL, (compGL h GGL).weylCardM = (compGL h GGL).weylCardG ∧
      (compGL h GGL).weylCardG ≠ 0 ∧ (compGL h GGL).regWeyl = {wGL₀} ∧
      (compGL h GGL).detWeight wGL₀ = 1 ∧
      (compGL h GGL).intertwiningTrace wGL₀ φS =
        twistedDiscreteSpectralTrace sGL θ mGL (fun ρ ↦ lamGL ρ h • trSGL ρ) φS)
    (hcuspGL : ∀ h : HGL, ∀ M ∈ levisGL.erase GGL, θLevi M = M →
      ∀ s ∈ (compGL h M).regWeyl, (compGL h M).intertwiningTrace s φS = 0)
    (hproperEndo : ∀ h : HGL, ∀ e ∈ endo.erase e₀, stableTrace h e φS = 0)
    (hprinc : ∀ h : HGL, stableTrace h e₀ φS = arthurSpectralExpansion levisU (compU h) fS)
    (hstab : ∀ h : HGL,
      twistedArthurSpectralExpansion levisGL θLevi (compGL h) φS =
        endoscopicSpectralSum endo coeff (stableTrace h) φS) :
    ∃ ρ ∈ sGL, θ ρ = ρ ∧ lamGL ρ = (lamU π₀).comp b ∧ mGL ρ ≠ 0 ∧ trSGL ρ φS ≠ 0 := by
  refine exists_thetaStable_baseChange_lift_of_pos_mem b sU mU trSU lamU sGL θ mGL trSGL lamGL
    fS φS π₀ hπ₀ hm₀ htr₀ hre fun h ↦ ?_
  rcases hcompU_top h with ⟨hwU1, hwU2, hwU3, hwU4, hwU5⟩
  rcases hcompGL_top h with ⟨hwG1, hwG2, hwG3, hwG4, hwG5⟩
  have hU : arthurSpectralExpansion levisU (compU h) fS =
      factorizedDiscreteTrace sU mU trSU lamU fS (b h) := by
    rw [factorizedDiscreteTrace_eq_discreteSpectralTrace]
    exact arthurSpectralExpansion_eq_discrete_of_cuspidal levisU GU hGU (compU h) wU₀ sU mU
      (fun π ↦ lamU π (b h) • trSU π) fS hwU1 hwU2 hwU3 hwU4 hwU5 (hcuspU h)
  have hGL : twistedArthurSpectralExpansion levisGL θLevi (compGL h) φS =
      factorizedTwistedTrace sGL θ mGL trSGL lamGL φS h := by
    rw [factorizedTwistedTrace_eq_twistedDiscreteSpectralTrace]
    exact twistedArthurSpectralExpansion_eq_discrete_of_cuspidal levisGL θLevi GGL hGGL hGGL_fix
      (compGL h) wGL₀ sGL θ mGL (fun ρ ↦ lamGL ρ h • trSGL ρ) φS hwG1 hwG2 hwG3 hwG4 hwG5
      (hcuspGL h)
  have hEndo : endoscopicSpectralSum endo coeff (stableTrace h) φS = stableTrace h e₀ φS :=
    endoscopicSpectralSum_eq_principal_of_cuspidal endo e₀ he₀ coeff (stableTrace h) φS
      hcoeff (hproperEndo h)
  rw [← hU, ← hprinc h, ← hEndo, ← hstab h, hGL]

/-- Uniqueness and exact character-trace identity under strong multiplicity one on `GL_n(E)`:
if `lamGL` is injective on the active `θ`-stable support, then the lifted `θ`-stable
representation `ρ` over `μ` is unique and its weighted trace equals the unitary fiber sum. -/
theorem thetaStable_baseChange_unique_of_strong_mult_one (b : HGL →ₐ[ℂ] HU)
    (sU : Finset ιU) (mU : ιU → ℕ) (trSU : ιU → (TS →ₗ[ℂ] ℂ)) (lamU : ιU → (HU →ₐ[ℂ] ℂ))
    (sGL : Finset ιGL) (θ : ιGL → ιGL) (mGL : ιGL → ℤ)
    (trSGL : ιGL → (TGL →ₗ[ℂ] ℂ)) (lamGL : ιGL → (HGL →ₐ[ℂ] ℂ))
    (fS : TS) (φS : TGL) (μ : HGL →ₐ[ℂ] ℂ) (ρ₀ : ιGL)
    (hρ₀ : ρ₀ ∈ sGL) (hfix₀ : θ ρ₀ = ρ₀) (hlam₀ : lamGL ρ₀ = μ)
    (htrace : ∀ h : HGL,
      factorizedDiscreteTrace sU mU trSU lamU fS (b h) =
        factorizedTwistedTrace sGL θ mGL trSGL lamGL φS h)
    (hsmo : ∀ ρ ∈ sGL, θ ρ = ρ → lamGL ρ = μ → mGL ρ ≠ 0 → trSGL ρ φS ≠ 0 → ρ = ρ₀) :
    (mGL ρ₀ : ℂ) * trSGL ρ₀ φS =
      heckeFiberWeight sU (fun π ↦ (mU π : ℂ) * trSU π fS) (fun π ↦ (lamU π).comp b) μ := by
  classical
  rw [spectralTransfer_fiber_eq b sU mU trSU lamU sGL θ mGL trSGL lamGL fS φS htrace μ,
    heckeFiberWeight]
  symm
  rw [Finset.sum_eq_single ρ₀]
  · simp only [hfix₀, ↓reduceIte]
  · intro ρ hρ hne
    rcases Finset.mem_filter.mp hρ with ⟨hρs, hlam⟩
    by_cases hfix : θ ρ = ρ
    · simp only [hfix, ↓reduceIte]
      by_cases hm : mGL ρ = 0
      · rw [hm, Int.cast_zero, zero_mul]
      · by_cases htr : trSGL ρ φS = 0
        · rw [htr, mul_zero]
        · exact absurd (hsmo ρ hρs hfix hlam hm htr) hne
    · simp only [hfix, ↓reduceIte]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hρ₀, hlam₀⟩) hnot

end SpectralTransferExtraction

/-!
## §5. Low-Rank Realizations (`U(1)`, `U(2)`, `U(3)`) & Sharpness Counterexamples
-/

section LowRankRealizations

/-- Rank-1 `U(1) → GL_1(E)` realization: for the involution `θ₁` fixing `0` and swapping `1 ↔ 2`
on `Fin 3`, the twisted trace drops the swapped pair `{1, 2}` identically, and pullback along the
norm Hecke map `X ↦ X²` on `ℂ[X]` sends `Polynomial.aeval α` to `Polynomial.aeval (α²)`. -/
theorem unitaryRank1_twisted_pairing_and_baseChange (α c₀ c₁ c₂ : ℂ) :
    let θ₁ : Fin 3 → Fin 3 := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 1
    let b₁ : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ := Polynomial.aeval (Polynomial.X ^ 2)
    twistedDiscreteSpectralTrace Finset.univ θ₁ (fun _ ↦ (1 : ℤ))
      (fun i ↦ (![c₀, c₁, c₂] i) • LinearMap.id) (1 : ℂ) = c₀ ∧
      ((Polynomial.aeval α : Polynomial ℂ →ₐ[ℂ] ℂ).comp b₁) Polynomial.X = α ^ 2 := by
  dsimp only
  constructor
  · rw [twistedDiscreteSpectralTrace_apply, Fin.sum_univ_three]
    norm_num
  · simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_pow]

/-- Rank-2 `U(2) → GL_2(E)` realization: the Weyl reflection `s = -1` on the `1`-dimensional
Levi torus `𝔞_T^{U(2)} ≃ ℂ¹` has hyperplane determinant `-2`, modulus `2`, and exact Arthur
Levi coefficient `(|W_0^T| / |W_0^G|) |det(s - 1)|⁻¹ = 1/4`; distinct Satake eigenvalues
`a₁ ≠ a₂` are explicitly separated by `heckeLagrangeElement`. -/
theorem unitaryRank2_weylFactor_and_lagrange_sep (a₁ a₂ : ℂ) (hne : a₁ ≠ a₂) :
    let s₂ : Matrix (Fin 1) (Fin 1) ℂ := -1
    let lam : Fin 2 → (Polynomial ℂ →ₐ[ℂ] ℂ) := fun i ↦ Polynomial.aeval (![a₁, a₂] i)
    weylHyperplaneDet s₂ = -2 ∧
      ((1 : ℂ) / 2) * (((weylDetWeight s₂)⁻¹ : ℝ) : ℂ) = 1 / 4 ∧
      lam 0 (heckeLagrangeElement Finset.univ (fun k ↦ lam k Polynomial.X) Polynomial.X 0) = 1 ∧
      lam 1 (heckeLagrangeElement Finset.univ (fun k ↦ lam k Polynomial.X) Polynomial.X 0) = 0 := by
  dsimp only
  have hw := weylHyperplaneDet_neg_one 1
  let lam : Fin 2 → (Polynomial ℂ →ₐ[ℂ] ℂ) := fun i ↦ Polynomial.aeval (![a₁, a₂] i)
  have hInj : Set.InjOn (fun k : Fin 2 ↦ lam k Polynomial.X) (Finset.univ : Finset (Fin 2)) := by
    intro i _ j _ hEq
    simp only [lam, Polynomial.aeval_X] at hEq
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hEq hne | exact absurd hEq.symm hne
  refine ⟨by simpa using hw.1, by rw [hw.2]; norm_num, ?_, ?_⟩
  · simpa [lam] using lam_heckeLagrangeElement (Finset.univ : Finset (Fin 2)) lam Polynomial.X
      hInj 0 0 (Finset.mem_univ 0)
  · simpa [lam] using lam_heckeLagrangeElement (Finset.univ : Finset (Fin 2)) lam Polynomial.X
      hInj 0 1 (Finset.mem_univ 1)

/-- Rank-3 `U(3) → GL_3(E)` realization (Rogawski 1990 Ch. 4): on `𝔞_T^{U(3)} ≃ ℂ²`, the
order-3 Coxeter cycle `w₃ = !![0, -1; 1, -1]` is regular with `det(w₃ - 1) = 3` and
`|det(w₃ - 1)|⁻¹ = 1/3`, whereas the simple reflection `r₁₂ = !![0, 1; 1, 0]` fixes `![1, 1] ≠ 0`
and has `det(r₁₂ - 1) = 0`. -/
theorem unitaryRank3_coxeter_weylDet_and_reflection :
    let w₃ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, -1]
    let r₁₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    weylHyperplaneDet w₃ = 3 ∧
      (weylDetWeight w₃)⁻¹ = (3 : ℝ)⁻¹ ∧
      (∀ v : Fin 2 → ℂ, w₃.mulVec v = v → v = 0) ∧
      weylHyperplaneDet r₁₂ = 0 := by
  dsimp only
  have hdet3 : weylHyperplaneDet !![(0 : ℂ), -1; 1, -1] = 3 := by
    rw [weylHyperplaneDet, Matrix.det_fin_two]
    norm_num
  have hreg3 : ∀ v : Fin 2 → ℂ, (!![(0 : ℂ), -1; 1, -1]).mulVec v = v → v = 0 :=
    (weylHyperplaneDet_ne_zero_iff_no_fixed_nonzero _).mp (by rw [hdet3]; norm_num)
  have hfix12 : (!![(0 : ℂ), 1; 1, 0]).mulVec ![1, 1] = ![1, 1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have hvne : (![(1 : ℂ), 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
    have := congrFun h 0
    norm_num at this
  refine ⟨hdet3, ?_, hreg3, weylHyperplaneDet_eq_zero_of_fixed_nonzero _ _ hvne hfix12⟩
  rw [weylDetWeight, hdet3]
  norm_num

/-- Rank-3 Vandermonde power-moment separation for three pairwise distinct `U(3)` Hecke
eigenvalues `a₀, a₁, a₂ : ℂ`. -/
theorem unitaryRank3_vandermonde_separation (a₀ a₁ a₂ : ℂ) (c : Fin 3 → ℂ)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (hmom : ∀ k : Fin 3, ∑ i : Fin 3, c i * (![a₀, a₁, a₂] i) ^ k.val = 0) :
    ∀ i : Fin 3, c i = 0 := by
  let lam : Fin 3 → (Polynomial ℂ →ₐ[ℂ] ℂ) := fun i ↦ Polynomial.aeval (![a₀, a₁, a₂] i)
  have hInj : Function.Injective (fun i : Fin 3 ↦ lam i Polynomial.X) := by
    intro i j hEq
    simp only [lam, Polynomial.aeval_X] at hEq
    fin_cases i <;> fin_cases j <;>
      first
        | rfl | exact absurd hEq h01 | exact absurd hEq h02 | exact absurd hEq h12
        | exact absurd hEq.symm h01 | exact absurd hEq.symm h02 | exact absurd hEq.symm h12
  refine heckePowerMoments_eq_zero_imp lam Polynomial.X c hInj fun k ↦ ?_
  simpa only [lam, Polynomial.aeval_X] using hmom k

end LowRankRealizations

section SharpnessCounterexamples

/-- Sharpness counterexample 1: dropping pairwise distinctness of unramified Hecke characters
breaks both Artin--Dedekind linear independence and Lagrange separation. -/
theorem sharpness_nonDistinct_heckeChars_break_separation :
    ∃ (lam : Fin 2 → (Polynomial ℂ →ₐ[ℂ] ℂ)) (c : Fin 2 → ℂ),
      c 0 ≠ 0 ∧ (∀ h : Polynomial ℂ, ∑ i : Fin 2, c i * lam i h = 0) ∧
        ¬ ∃ h : Polynomial ℂ, lam 0 h = 1 ∧ lam 1 h = 0 := by
  refine ⟨fun _ ↦ Polynomial.aeval (0 : ℂ), ![1, -1], by norm_num, fun h ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rintro ⟨h, h0, h1⟩
    rw [h0] at h1
    norm_num at h1

/-- Sharpness counterexample 2: dropping cuspidal/Lefschetz vanishing on proper Levis leaves a
nonzero proper-Levi intertwining contribution in the Arthur--Labesse fine spectral expansion. -/
theorem sharpness_nonCuspidal_leaves_nonzero_levi_term :
    ∃ (comp : Fin 2 → SpectralLeviComponent Unit ℂ) (f : ℂ),
      arthurSpectralExpansion (Finset.univ : Finset (Fin 2)) comp f ≠
        leviSpectralTerm (comp 0) f := by
  let cG : SpectralLeviComponent Unit ℂ :=
    ⟨2, 2, {()}, fun _ ↦ 1, fun _ ↦ LinearMap.id⟩
  let cM : SpectralLeviComponent Unit ℂ :=
    ⟨1, 2, {()}, fun _ ↦ 2, fun _ ↦ LinearMap.id⟩
  refine ⟨![cG, cM], (1 : ℂ), ?_⟩
  rw [arthurSpectralExpansion_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    leviSpectralTerm_apply, cG, cM, Finset.sum_singleton, LinearMap.id_apply]
  norm_num

/-- Sharpness counterexample 3: dropping `θ`-invariance (`θ ρ = ρ`) yields representations with
nonzero untwisted discrete trace (`2`) whose twisted discrete trace and involutive off-diagonal
`θ`-intertwiner trace (`Iθ * Iθ = 1`, `j ≠ θ i → Iθ j i = 0`) both vanish identically (`0`). -/
theorem sharpness_nonFixed_involution_zero_twisted_trace :
    ∃ (θ : Fin 2 → Fin 2) (m : Fin 2 → ℕ) (tr : Fin 2 → (ℂ →ₗ[ℂ] ℂ))
      (Iθ : Matrix (Fin 2) (Fin 2) ℂ),
      Function.Involutive θ ∧ Iθ * Iθ = 1 ∧
        (∀ i j : Fin 2, j ≠ θ i → Iθ j i = 0) ∧
        discreteSpectralTrace Finset.univ m tr (1 : ℂ) ≠ 0 ∧
        twistedDiscreteSpectralTrace Finset.univ θ (fun i ↦ (m i : ℤ)) tr (1 : ℂ) = 0 ∧
        Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 ∧
        Matrix.trace (Iθ * (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  refine ⟨fun i ↦ if i = 0 then 1 else 0, fun _ ↦ 1, fun _ ↦ LinearMap.id,
    !![0, 1; 1, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ by fin_cases i <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hij
  · rw [discreteSpectralTrace_apply, Fin.sum_univ_two]
    norm_num
  · rw [twistedDiscreteSpectralTrace_apply, Fin.sum_univ_two]
    norm_num
  · rw [Matrix.trace_one, Fintype.card_fin]
    norm_num
  · rw [Matrix.mul_one, Matrix.trace, Fin.sum_univ_two]
    norm_num

/-- Sharpness counterexample 4: dropping non-negativity of unitary multiplicities allows signed
multiplicities (`+1` and `-1`) on a nonempty unramified fiber to cancel to `0`, hiding active
constituents from spectral fiber extraction. -/
theorem sharpness_signed_mult_cancels_nonempty_fiber :
    ∃ (lam : Fin 2 → (Polynomial ℂ →ₐ[ℂ] ℂ)) (m : Fin 2 → ℤ) (μ : Polynomial ℂ →ₐ[ℂ] ℂ),
      lam 0 = μ ∧ m 0 ≠ 0 ∧
        heckeFiberWeight (Finset.univ : Finset (Fin 2)) (fun i ↦ (m i : ℂ)) lam μ = 0 := by
  refine ⟨fun _ ↦ Polynomial.aeval (0 : ℂ), ![1, -1], Polynomial.aeval (0 : ℂ),
    rfl, by norm_num, ?_⟩
  classical
  rw [heckeFiberWeight, Finset.filter_true_of_mem (fun _ _ ↦ rfl), Fin.sum_univ_two]
  norm_num

end SharpnessCounterexamples

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
