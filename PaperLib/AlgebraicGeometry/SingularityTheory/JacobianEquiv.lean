/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.WeightedJacobian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Right Equivalence of Weighted Homogeneous Polynomials with Equal Jacobian Ideals

This module develops right equivalence (`R`-equivalence) for multivariate polynomials over
$\mathbb{C}$ and proves Ahmed's theorem that two weighted-homogeneous polynomials of positive
degree and positive integer weights with identical Jacobian ideals are right equivalent.

1. **Right equivalence (`MvPolynomial.IsRightEquivalent`)**: equivalence of polynomials on
   $\mathbb{C}^N$ under global real $C^\infty$ diffeomorphisms, reflexivity/symmetry/transitivity,
   and transport to `EuclideanSpace ℂ (Fin N)` via `MvPolynomial.withLpDiffeomorph`.
2. **Weighted block decomposition (`MvPolynomial.higherWeightJacobianIdeal`,
   `MvPolynomial.exists_linearEquiv_jacobian_block`)**: homogeneity of the Jacobian ideal splits
   partial derivatives along constant-weight blocks modulo higher-weight partial derivatives,
   producing an invertible constant linear change of frame on each weight block.
3. **Homotopy path, linear ODE, and variation of constants
   (`MvPolynomial.isRightEquivalent_of_jacobianIdeal_eq`)**: choosing a quadratic complex path
   $\gamma(s)$ avoiding the determinant polynomial roots, solving the triangular time-dependent
   vector field via back-substitution, solving each block's linear matrix ODE via Dyson series,
   integrating the variation-of-constants flow as a polynomial automorphism, and proving constancy
   along the flow via the fundamental theorem of calculus.
4. **Non-vacuity and sharpness witnesses**: concrete positive equivalence for
   $X_0^3 + X_1^2$ and $2 X_0^3 + 3 X_1^2$, and sharpness at degree $d = 0$.

## Main declarations

- `MvPolynomial.IsRightEquivalent`, `MvPolynomial.isRightEquivalent_def`,
  `MvPolynomial.isRightEquivalent_refl`, `MvPolynomial.IsRightEquivalent.symm`,
  `MvPolynomial.IsRightEquivalent.trans`, `MvPolynomial.isRightEquivalent_equivalence`.
- `MvPolynomial.withLpDiffeomorph`, `MvPolynomial.withLpDiffeomorph_def`,
  `MvPolynomial.isRightEquivalent_iff_euclideanSpace`.
- `MvPolynomial.higherWeightJacobianIdeal`, `MvPolynomial.higherWeightJacobianIdeal_def`,
  `MvPolynomial.higherWeightJacobianIdeal_eq_of_jacobianIdeal_eq`,
  `MvPolynomial.exists_linearEquiv_jacobian_block`.
- `MvPolynomial.isRightEquivalent_of_jacobianIdeal_eq`,
  `MvPolynomial.isRightEquivalent_of_jacobianIdeal_eq_euclideanSpace`.
- `MvPolynomial.cusp_jacobianIdeal_rightEquivalent_witness`,
  `MvPolynomial.degree_zero_not_isRightEquivalent_witness`.
-/

@[expose] public section

open scoped Manifold ContDiff

namespace MvPolynomial

/-! ### Right equivalence and Euclidean space bridge -/

section RightEquivalence

/-- Two polynomials $f, g \in \mathbb{C}[z_0, \dots, z_{N-1}]$ are *right equivalent* if there
exists a smooth real diffeomorphism $\psi : \mathbb{C}^N \xrightarrow{\sim} \mathbb{C}^N$ such
that $f(\psi(z)) = g(z)$ for all $z \in \mathbb{C}^N$. -/
def IsRightEquivalent {N : ℕ} (f g : MvPolynomial (Fin N) ℂ) : Prop :=
  ∃ ψ : (Fin N → ℂ) ≃ₘ⟮𝓘(ℝ, Fin N → ℂ), 𝓘(ℝ, Fin N → ℂ)⟯ (Fin N → ℂ),
    ∀ z, eval (ψ z) f = eval z g

/-- Definitional unfolding of `MvPolynomial.IsRightEquivalent`. -/
theorem isRightEquivalent_def {N : ℕ} (f g : MvPolynomial (Fin N) ℂ) :
    IsRightEquivalent f g ↔
      ∃ ψ : (Fin N → ℂ) ≃ₘ⟮𝓘(ℝ, Fin N → ℂ), 𝓘(ℝ, Fin N → ℂ)⟯ (Fin N → ℂ),
        ∀ z, eval (ψ z) f = eval z g :=
  Iff.rfl

/-- Right equivalence is reflexive. -/
theorem isRightEquivalent_refl {N : ℕ} (f : MvPolynomial (Fin N) ℂ) : IsRightEquivalent f f :=
  ⟨Diffeomorph.refl 𝓘(ℝ, Fin N → ℂ) (Fin N → ℂ) ∞, fun _ ↦ rfl⟩

/-- Right equivalence is symmetric. -/
theorem IsRightEquivalent.symm {N : ℕ} {f g : MvPolynomial (Fin N) ℂ}
    (h : IsRightEquivalent f g) : IsRightEquivalent g f :=
  let ⟨ψ, hψ⟩ := h; ⟨ψ.symm, fun z ↦ by rw [← hψ (ψ.symm z), ψ.apply_symm_apply]⟩

/-- Right equivalence is transitive. -/
theorem IsRightEquivalent.trans {N : ℕ} {f g h : MvPolynomial (Fin N) ℂ}
    (h₁ : IsRightEquivalent f g) (h₂ : IsRightEquivalent g h) : IsRightEquivalent f h := by
  obtain ⟨ψ₁, hψ₁⟩ := h₁; obtain ⟨ψ₂, hψ₂⟩ := h₂
  exact ⟨ψ₂.trans ψ₁, fun z ↦ by rw [Diffeomorph.coe_trans, Function.comp_apply, hψ₁, hψ₂]⟩

/-- `MvPolynomial.IsRightEquivalent` forms an equivalence relation on $\mathbb{C}[z_0, \dots,
z_{N-1}]$. -/
theorem isRightEquivalent_equivalence (N : ℕ) : Equivalence (IsRightEquivalent (N := N)) :=
  ⟨isRightEquivalent_refl, IsRightEquivalent.symm, IsRightEquivalent.trans⟩

/-- The canonical real diffeomorphism `WithLp.equiv 2 (Fin N → ℂ)` identifying
`EuclideanSpace ℂ (Fin N)` with `Fin N → ℂ`. -/
noncomputable def withLpDiffeomorph (N : ℕ) :
    EuclideanSpace ℂ (Fin N) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℂ (Fin N)), 𝓘(ℝ, Fin N → ℂ)⟯ (Fin N → ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℂ)).toDiffeomorph

/-- Definitional characterization of `MvPolynomial.withLpDiffeomorph`. -/
theorem withLpDiffeomorph_def (N : ℕ) :
    withLpDiffeomorph N = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℂ)).toDiffeomorph := rfl

@[simp]
theorem withLpDiffeomorph_toEquiv (N : ℕ) :
    (withLpDiffeomorph N).toEquiv = WithLp.equiv 2 (Fin N → ℂ) := rfl

@[simp]
theorem withLpDiffeomorph_apply (N : ℕ) (z : EuclideanSpace ℂ (Fin N)) :
    withLpDiffeomorph N z = WithLp.equiv 2 (Fin N → ℂ) z := rfl

@[simp]
theorem withLpDiffeomorph_symm_apply (N : ℕ) (z : Fin N → ℂ) :
    (withLpDiffeomorph N).symm z = (WithLp.equiv 2 (Fin N → ℂ)).symm z := rfl

/-- Right equivalence on `Fin N → ℂ` is equivalent to right equivalence via a real
diffeomorphism of `EuclideanSpace ℂ (Fin N)`. -/
theorem isRightEquivalent_iff_euclideanSpace {N : ℕ} (f g : MvPolynomial (Fin N) ℂ) :
    IsRightEquivalent f g ↔
      ∃ ψ : EuclideanSpace ℂ (Fin N) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℂ (Fin N)),
          𝓘(ℝ, EuclideanSpace ℂ (Fin N))⟯ EuclideanSpace ℂ (Fin N),
        ∀ z, eval (ψ z) f = eval z g :=
  ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(withLpDiffeomorph N).trans (ψ.trans (withLpDiffeomorph N).symm), fun z ↦ by
    simpa [withLpDiffeomorph_apply] using hψ (WithLp.equiv 2 (Fin N → ℂ) z)⟩,
   fun ⟨ψ, hψ⟩ ↦ ⟨(withLpDiffeomorph N).symm.trans (ψ.trans (withLpDiffeomorph N)), fun z ↦ by
    simpa [withLpDiffeomorph_apply] using hψ ((WithLp.equiv 2 (Fin N → ℂ)).symm z)⟩⟩

end RightEquivalence

/-! ### Weighted block decomposition of equal Jacobian ideals -/

section WeightedBlockDecomposition

/-- The ideal generated by coordinate partial derivatives $\partial_{X_k} f$ over variables of
weight strictly exceeding $W$. -/
noncomputable def higherWeightJacobianIdeal {N : ℕ} {k : Type*} [CommRing k] (w : Fin N → ℕ)
    (f : MvPolynomial (Fin N) k) (W : ℕ) : Ideal (MvPolynomial (Fin N) k) :=
  Ideal.span (Set.range fun i : {i : Fin N // W < w i} ↦ pderiv i.1 f)

/-- Definitional unfolding of `MvPolynomial.higherWeightJacobianIdeal`. -/
theorem higherWeightJacobianIdeal_def {N : ℕ} {k : Type*} [CommRing k] (w : Fin N → ℕ)
    (f : MvPolynomial (Fin N) k) (W : ℕ) :
    higherWeightJacobianIdeal w f W =
      Ideal.span (Set.range fun i : {i : Fin N // W < w i} ↦ pderiv i.1 f) :=
  rfl

/-- Every partial derivative $\partial_{X_i} f$ with $w_i > W$ belongs to
`higherWeightJacobianIdeal w f W`. -/
@[simp]
theorem pderiv_mem_higherWeightJacobianIdeal {N : ℕ} {k : Type*} [CommRing k] {w : Fin N → ℕ}
    {f : MvPolynomial (Fin N) k} {W : ℕ} {i : Fin N} (hi : W < w i) :
    pderiv i f ∈ higherWeightJacobianIdeal w f W :=
  Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- `higherWeightJacobianIdeal w f W` is contained in `jacobianIdeal f`. -/
theorem higherWeightJacobianIdeal_le_jacobianIdeal {N : ℕ} {k : Type*} [CommRing k]
    (w : Fin N → ℕ) (f : MvPolynomial (Fin N) k) (W : ℕ) :
    higherWeightJacobianIdeal w f W ≤ jacobianIdeal f := by
  rw [higherWeightJacobianIdeal_def, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := k)) f i.1

private lemma weight_eq_zero_iff_eq_zero {σ : Type*} {w : σ → ℕ} (hw : ∀ i, 0 < w i)
    (d : σ →₀ ℕ) : Finsupp.weight w d = 0 ↔ d = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hdi
  have hle : d i * w i ≤ Finsupp.weight w d := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simpa [smul_eq_mul] using
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j * w j)) (Finsupp.mem_support_iff.mpr hdi)
  have hpos : 0 < d i * w i := Nat.mul_pos (Nat.pos_of_ne_zero hdi) (hw i)
  omega

private lemma isWeightedHomogeneous_zero_eq_C {σ k : Type*} [CommSemiring k] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {p : MvPolynomial σ k} (hp : p.IsWeightedHomogeneous w 0) :
    p = C (p.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · subst hd; simp
  · rw [coeff_C, ite_eq_right fun h ↦ absurd h.symm hd]
    by_contra hnz
    exact hd ((weight_eq_zero_iff_eq_zero hw d).mp (hp hnz))

private lemma sum_subtype_eq_sum_dite {N : ℕ} {M : Type*} [AddCommMonoid M] (p : Fin N → Prop)
    [DecidablePred p] (F : ∀ j : Fin N, p j → M) :
    (∑ j : {j : Fin N // p j}, F j.1 j.2) = ∑ j : Fin N, if hj : p j then F j hj else 0 := by
  let G : Fin N → M := fun j ↦ if hj : p j then F j hj else 0
  have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ p j), G j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ dite_eq_right fun h ↦ absurd h (Finset.mem_filter.mp hj).2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p G, hzero, add_zero]
  exact Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩,
      Finset.mem_univ _, rfl⟩) fun j _ ↦ by simp [G, j.2]

private lemma pderiv_weighted_expansion {N : ℕ} {k : Type*} [CommRing k] {w : Fin N → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} {f g : MvPolynomial (Fin N) k}
    (hf : f.IsWeightedHomogeneous w d) (hg : g.IsWeightedHomogeneous w d)
    (hmem : ∀ i, pderiv i g ∈ jacobianIdeal f) (i : Fin N) :
    ∃ (c : {j : Fin N // w j = w i} → k)
      (q : {l : Fin N // w i < w l} → MvPolynomial (Fin N) k),
      pderiv i g =
        (∑ j : {j : Fin N // w j = w i}, c j • pderiv j.1 f) +
          (∑ l : {l : Fin N // w i < w l}, q l * pderiv l.1 f) ∧
      ∀ l : {l : Fin N // w i < w l}, (q l).IsWeightedHomogeneous w (w l.1 - w i) := by
  classical
  by_cases hdi : d < w i
  · refine ⟨0, 0, ?_, fun _ ↦ isWeightedHomogeneous_zero k w _⟩
    rw [pderiv_eq_zero_of_lt_weight hg hdi]
    have hfz : ∀ j : {j : Fin N // w j = w i}, pderiv j.1 f = 0 :=
      fun j ↦ pderiv_eq_zero_of_lt_weight hf (by omega)
    have hfl : ∀ l : {l : Fin N // w i < w l}, pderiv l.1 f = 0 :=
      fun l ↦ pderiv_eq_zero_of_lt_weight hf (by omega)
    simp [hfz, hfl]
  · have hid : w i ≤ d := Nat.le_of_not_lt hdi
    let S := {j : Fin N // w j ≤ d}
    have hJ : jacobianIdeal f = Ideal.span (Set.range fun j : S ↦ pderiv j.1 f) := by
      refine le_antisymm (RingTheory.jacobianIdeal_le_iff.mpr fun j ↦ ?_) (Ideal.span_le.mpr ?_)
      · by_cases hj : w j ≤ d
        · exact Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩
        · rw [pderiv_eq_zero_of_lt_weight hf (Nat.lt_of_not_ge hj)]; exact Ideal.zero_mem _
      · rintro _ ⟨j, rfl⟩
        exact RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := k)) f j.1
    obtain ⟨h, hsum, hwt⟩ := exists_finsupp_sum_mul_eq_weightedHomogeneousComponent
      (fun j : S ↦ hf.pderiv_nat j.1) (hJ ▸ hmem i) (d - w i)
    simp only [weightedHomogeneousComponent_of_mem (hg.pderiv_nat i), ite_true] at hsum
    have hzero_lt : ∀ j : S, w j.1 < w i → h j = 0 := fun j hj ↦ by
      ext e; by_contra hne
      have he := hwt j e (mem_support_iff.mpr (by simpa using hne)); have := j.2; omega
    have hhom_gt : ∀ j : S, w i < w j.1 → (h j).IsWeightedHomogeneous w (w j.1 - w i) :=
      fun j hj e he ↦ by have := hwt j e (mem_support_iff.mpr he); have := j.2; omega
    have hC_eq : ∀ j : S, w j.1 = w i → h j = C ((h j).coeff 0) := fun j hj ↦
      isWeightedHomogeneous_zero_eq_C hw fun e he ↦ by
        have := hwt j e (mem_support_iff.mpr he); have := j.2; omega
    let H : Fin N → MvPolynomial (Fin N) k := fun j ↦ if hj : w j ≤ d then h ⟨j, hj⟩ else 0
    let c : {j : Fin N // w j = w i} → k := fun j ↦ (h ⟨j.1, le_of_eq_of_le j.2 hid⟩).coeff 0
    let q : {l : Fin N // w i < w l} → MvPolynomial (Fin N) k :=
      fun l ↦ if hl : w l.1 ≤ d then h ⟨l.1, hl⟩ else 0
    refine ⟨c, q, ?_, fun l ↦ ?_⟩
    · rw [← hsum, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hsub : (∑ j : S, h j * pderiv j.1 f) = ∑ j : Fin N, H j * pderiv j f :=
        (sum_subtype_eq_sum_dite (fun j ↦ w j ≤ d) (fun j hj ↦ h ⟨j, hj⟩ * pderiv j f)).trans
          (Finset.sum_congr rfl fun j _ ↦ by by_cases hj : w j ≤ d <;> simp [H, hj])
      rw [hsub]
      have hsplit : ∀ j : Fin N, H j * pderiv j f =
          (if hj : w j = w i then c ⟨j, hj⟩ • pderiv j f else 0) +
            (if hj : w i < w j then q ⟨j, hj⟩ * pderiv j f else 0) := fun j ↦ by
        rcases lt_trichotomy (w j) (w i) with hlt | heq | hgt
        · have hHz : H j = 0 := by
            dsimp only [H]; split_ifs with hj
            · exact hzero_lt ⟨j, hj⟩ hlt
            · rfl
          simp [hHz, hlt.ne, not_lt.mpr hlt.le]
        · have hH : H j = C (c ⟨j, heq⟩) := by
            have hjle : w j ≤ d := le_of_eq_of_le heq hid
            dsimp only [H, c]; rw [dite_eq_left hjle]; exact hC_eq ⟨j, hjle⟩ heq
          rw [dite_eq_left heq, dite_eq_right (not_lt.mpr heq.le), add_zero, hH, smul_eq_C_mul]
        · rw [dite_eq_right hgt.ne', dite_eq_left hgt, zero_add]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [sum_subtype_eq_sum_dite (fun j ↦ w j = w i) (fun j hj ↦ c ⟨j, hj⟩ • pderiv j f),
        sum_subtype_eq_sum_dite (fun j ↦ w i < w j) (fun j hj ↦ q ⟨j, hj⟩ * pderiv j f)]
    · dsimp only [q]; split_ifs with hl
      · exact hhom_gt ⟨l.1, hl⟩ l.2
      · exact isWeightedHomogeneous_zero k w _

/-- Under equal Jacobian ideals for weighted-homogeneous polynomials of common degree and
positive weights, the higher-weight Jacobian ideals coincide at every weight cutoff $W$. -/
theorem higherWeightJacobianIdeal_eq_of_jacobianIdeal_eq {N : ℕ} {k : Type*} [CommRing k]
    {w : Fin N → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f g : MvPolynomial (Fin N) k}
    (hf : f.IsWeightedHomogeneous w d) (hg : g.IsWeightedHomogeneous w d)
    (hJ : jacobianIdeal f = jacobianIdeal g) (W : ℕ) :
    higherWeightJacobianIdeal w f W = higherWeightJacobianIdeal w g W := by
  have hle : ∀ {f₁ g₁ : MvPolynomial (Fin N) k},
      f₁.IsWeightedHomogeneous w d → g₁.IsWeightedHomogeneous w d →
      jacobianIdeal f₁ = jacobianIdeal g₁ →
      higherWeightJacobianIdeal w g₁ W ≤ higherWeightJacobianIdeal w f₁ W := by
    intro f₁ g₁ hf₁ hg₁ hJ₁
    rw [higherWeightJacobianIdeal_def, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : ∀ r, pderiv r g₁ ∈ jacobianIdeal f₁ := fun r ↦
      hJ₁ ▸ RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := k)) g₁ r
    obtain ⟨c, q, hdec, _⟩ := pderiv_weighted_expansion hw hf₁ hg₁ hmem i.1
    dsimp only; rw [hdec]
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun j _ ↦ ?_) (Ideal.sum_mem _ fun l _ ↦ ?_)
    · rw [smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _
        (pderiv_mem_higherWeightJacobianIdeal (lt_of_lt_of_eq i.2 j.2.symm))
    · exact Ideal.mul_mem_left _ _ (pderiv_mem_higherWeightJacobianIdeal (lt_trans i.2 l.2))
  exact le_antisymm (hle hg hf hJ.symm) (hle hf hg hJ)

private lemma exists_linearEquiv_of_range_eq {k V Q : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [AddCommGroup Q] [Module k Q]
    {Φ Ψ : V →ₗ[k] Q} (hrange : LinearMap.range Φ = LinearMap.range Ψ) :
    ∃ C : V ≃ₗ[k] V, Φ.comp C.toLinearMap = Ψ := by
  classical
  obtain ⟨UΦ, hUΦ⟩ := Submodule.exists_isCompl (LinearMap.ker Φ)
  obtain ⟨UΨ, hUΨ⟩ := Submodule.exists_isCompl (LinearMap.ker Ψ)
  let mkRange : ∀ {F : V →ₗ[k] Q} {U : Submodule k V},
      IsCompl (LinearMap.ker F) U → (U ≃ₗ[k] LinearMap.range F) := fun {F U} hU ↦
    LinearEquiv.ofBijective
      (LinearMap.codRestrict (LinearMap.range F) (F.domRestrict U) fun u ↦ ⟨u.1, rfl⟩)
      ⟨fun u₁ u₂ hu ↦ by
        have hsub : u₁.1 - u₂.1 ∈ LinearMap.ker F ⊓ U := by
          rw [Submodule.mem_inf, LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact ⟨congrArg Subtype.val hu, U.sub_mem u₁.2 u₂.2⟩
        rw [hU.disjoint.eq_bot, Submodule.mem_bot] at hsub
        exact Subtype.ext (sub_eq_zero.mp hsub),
      fun ⟨y, v, hv⟩ ↦ by
        obtain ⟨k₀, hk₀, u₀, hu₀, hkv⟩ := Submodule.mem_sup.mp
          (show v ∈ LinearMap.ker F ⊔ U by rw [hU.codisjoint.eq_top]; trivial)
        refine ⟨⟨u₀, hu₀⟩, Subtype.ext ?_⟩
        change F u₀ = y; rw [← hv, ← hkv, map_add, LinearMap.mem_ker.mp hk₀, zero_add]⟩
  let eΦ := mkRange hUΦ; let eΨ := mkRange hUΨ
  let eU : UΨ ≃ₗ[k] UΦ := eΨ.trans ((LinearEquiv.ofEq _ _ hrange.symm).trans eΦ.symm)
  have heU_eq : ∀ u : UΨ, Φ (eU u).1 = Ψ u.1 := fun u ↦
    congrArg Subtype.val (eΦ.apply_symm_apply ((LinearEquiv.ofEq _ _ hrange.symm) (eΨ u)))
  have hfinΦ : Module.finrank k (LinearMap.ker Φ) + Module.finrank k UΦ = Module.finrank k V := by
    rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl _ _ hUΦ).finrank_eq]
  have hfinΨ : Module.finrank k (LinearMap.ker Ψ) + Module.finrank k UΨ = Module.finrank k V := by
    rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl _ _ hUΨ).finrank_eq]
  let eKer : LinearMap.ker Ψ ≃ₗ[k] LinearMap.ker Φ :=
    LinearEquiv.ofFinrankEq _ _ (by have := eU.finrank_eq; omega)
  let C := (Submodule.prodEquivOfIsCompl _ _ hUΨ).symm.trans
    ((eKer.prodCongr eU).trans (Submodule.prodEquivOfIsCompl _ _ hUΦ))
  refine ⟨C, LinearMap.ext fun v ↦ ?_⟩
  let ku := (Submodule.prodEquivOfIsCompl _ _ hUΨ).symm v
  have hv : v = ku.1.1 + ku.2.1 := by
    have h := (Submodule.prodEquivOfIsCompl _ _ hUΨ).apply_symm_apply v
    change (Submodule.prodEquivOfIsCompl _ _ hUΨ) ku = v at h
    rw [Submodule.coe_prodEquivOfIsCompl'] at h; exact h.symm
  change Φ (C v) = Ψ v
  rw [show C v = (eKer ku.1).1 + (eU ku.2).1 by simp [C, ku, Submodule.coe_prodEquivOfIsCompl'],
    map_add, LinearMap.mem_ker.mp (eKer ku.1).2, zero_add, heU_eq, hv, map_add,
    LinearMap.mem_ker.mp ku.1.2, zero_add]

private noncomputable def blockDerivMap {N : ℕ} {k Q : Type*} [CommRing k] [AddCommGroup Q]
    [Module k Q] (w : Fin N → ℕ) (W : ℕ) (mkQ : MvPolynomial (Fin N) k →ₗ[k] Q)
    (p : MvPolynomial (Fin N) k) : ({i : Fin N // w i = W} → k) →ₗ[k] Q where
  toFun v := ∑ j : {i : Fin N // w i = W}, v j • mkQ (pderiv j.1 p)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [smul_smul, Finset.smul_sum]

private lemma range_block_le {N : ℕ} {k : Type*} [Field k] {w : Fin N → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} {f₁ g₁ : MvPolynomial (Fin N) k}
    (hf₁ : f₁.IsWeightedHomogeneous w d) (hg₁ : g₁.IsWeightedHomogeneous w d)
    (hJ₁ : jacobianIdeal f₁ = jacobianIdeal g₁) (W : ℕ)
    {I : Ideal (MvPolynomial (Fin N) k)} (hI : higherWeightJacobianIdeal w f₁ W ≤ I) :
    let mkQ : MvPolynomial (Fin N) k →ₗ[k] (MvPolynomial (Fin N) k ⧸ I) :=
      (I.restrictScalars k).mkQ
    LinearMap.range (blockDerivMap w W mkQ g₁) ≤ LinearMap.range (blockDerivMap w W mkQ f₁) := by
  classical
  intro mkQ; let B := {i : Fin N // w i = W}
  rw [LinearMap.range_le_iff_comap, ← top_le_iff]; intro v _
  have hv : v = ∑ i : B, v i • (Pi.single i (1 : k) : B → k) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [Submodule.mem_comap, LinearMap.mem_range]
  have hmem₁ : ∀ r, pderiv r g₁ ∈ jacobianIdeal f₁ := fun r ↦
    hJ₁ ▸ RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := k)) g₁ r
  obtain ⟨c, q, hdec, _⟩ := pderiv_weighted_expansion hw hf₁ hg₁ hmem₁ i.1
  let c' : B → k := fun j ↦ c ⟨j.1, by rw [j.2, i.2]⟩
  refine ⟨c', ?_⟩; dsimp only [blockDerivMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hsingle : ∀ j : B, (Pi.single i (1 : k) : B → k) j • mkQ (pderiv j.1 g₁) =
      if j = i then mkQ (pderiv i.1 g₁) else 0 := fun j ↦ by by_cases hj : j = i <;> simp [hj]
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hq_zero : mkQ (∑ l : {l : Fin N // w i.1 < w l}, q l * pderiv l.1 f₁) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _
      (hI (pderiv_mem_higherWeightJacobianIdeal (lt_of_eq_of_lt i.2.symm l.2))))
  rw [hdec, map_add, hq_zero, add_zero, map_sum]
  exact (Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by rw [i.2]) _ _ fun j ↦ by
    simp [c']).symm

/-- On each weight block $B_W = \{i : w_i = W\}$, equal Jacobian ideals yield a constant
$k$-linear equivalence $C_W : (B_W \to k) \simeq_k (B_W \to k)$ transforming
$\partial_{X_j} f$ into $\partial_{X_i} g$ modulo `higherWeightJacobianIdeal w f W`. -/
theorem exists_linearEquiv_jacobian_block {N : ℕ} {k : Type*} [Field k] {w : Fin N → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} {f g : MvPolynomial (Fin N) k}
    (hf : f.IsWeightedHomogeneous w d) (hg : g.IsWeightedHomogeneous w d)
    (hJ : jacobianIdeal f = jacobianIdeal g) (W : ℕ) :
    ∃ C : ({i : Fin N // w i = W} → k) ≃ₗ[k] ({i : Fin N // w i = W} → k),
      ∀ i : {i : Fin N // w i = W},
        pderiv i.1 g - ∑ j : {i : Fin N // w i = W}, C (Pi.single i 1) j • pderiv j.1 f ∈
          higherWeightJacobianIdeal w f W := by
  classical
  let IW := higherWeightJacobianIdeal w f W
  let mkQ : MvPolynomial (Fin N) k →ₗ[k] (MvPolynomial (Fin N) k ⧸ IW) :=
    (IW.restrictScalars k).mkQ
  have hIW : higherWeightJacobianIdeal w g W ≤ IW :=
    (higherWeightJacobianIdeal_eq_of_jacobianIdeal_eq hw hf hg hJ W).symm.le
  obtain ⟨C, hC⟩ := exists_linearEquiv_of_range_eq
    (le_antisymm (range_block_le hw hg hf hJ.symm W hIW) (range_block_le hw hf hg hJ W le_rfl))
  refine ⟨C, fun i ↦ ?_⟩
  have hCi := LinearMap.congr_fun hC (Pi.single i (1 : k))
  change blockDerivMap w W mkQ f (C (Pi.single i 1)) =
    blockDerivMap w W mkQ g (Pi.single i 1) at hCi
  have hΨi : blockDerivMap w W mkQ g (Pi.single i (1 : k)) = mkQ (pderiv i.1 g) := by
    simp [blockDerivMap, Pi.single_apply]
  have hΦi : blockDerivMap w W mkQ f (C (Pi.single i (1 : k))) =
      mkQ (∑ j : {i : Fin N // w i = W}, C (Pi.single i (1 : k)) j • pderiv j.1 f) := by
    simp [blockDerivMap, map_sum, map_smul]
  rw [hΨi, hΦi, eq_comm, ← sub_eq_zero, ← map_sub] at hCi
  exact (Submodule.Quotient.mk_eq_zero _).mp hCi

end WeightedBlockDecomposition

/-! ### Homotopy path, triangular linear ODE, and Ahmed's theorem -/

section HomotopyAndFlow

private lemma exists_avoiding_quadratic_path (P : Polynomial ℂ)
    (h0 : P.eval 0 ≠ 0) (h1 : P.eval 1 ≠ 0) :
    ∃ c : ℝ, ∀ s : ℝ,
      P.eval ((s : ℂ) + Complex.I * (c : ℂ) * (s : ℂ) * (1 - (s : ℂ))) ≠ 0 := by
  classical
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  let bad : Finset ℝ := P.roots.toFinset.image fun r ↦ r.im / (r.re * (1 - r.re))
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
  refine ⟨c, fun s hroot ↦ ?_⟩
  let z : ℂ := (s : ℂ) + Complex.I * (c : ℂ) * (s : ℂ) * (1 - (s : ℂ))
  have hz_mem : z ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hroot)
  have hz_re : z.re = s := by simp [z, mul_assoc]
  have hz_im : z.im = c * s * (1 - s) := by simp [z, mul_assoc]
  by_cases hs0 : s = 0
  · exact h0 ((by simp [z, hs0] : z = 0) ▸ hroot)
  · by_cases hs1 : s = 1
    · exact h1 ((by simp [z, hs1] : z = 1) ▸ hroot)
    · have hden : s * (1 - s) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr (Ne.symm hs1))
      have hbad : z.im / (z.re * (1 - z.re)) = c := by rw [hz_re, hz_im]; field_simp [hden]
      exact hc (hbad ▸ Finset.mem_image_of_mem _ hz_mem)

private noncomputable def constC : ℂ →+* C(ℝ, ℂ) where
  toFun z := ContinuousMap.const ℝ z
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private noncomputable def evalC (s : ℝ) : C(ℝ, ℂ) →+* ℂ where
  toFun φ := φ s
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private noncomputable def evalTime {N : ℕ} (s : ℝ) :
    MvPolynomial (Fin N) C(ℝ, ℂ) →+* MvPolynomial (Fin N) ℂ := MvPolynomial.map (evalC s)

private noncomputable def liftC {N : ℕ} :
    MvPolynomial (Fin N) ℂ →+* MvPolynomial (Fin N) C(ℝ, ℂ) := MvPolynomial.map constC

private lemma evalTime_liftC {N : ℕ} (s : ℝ) (p : MvPolynomial (Fin N) ℂ) :
    evalTime s (liftC p) = p := by
  rw [evalTime, liftC, MvPolynomial.map_map]
  have hcomp : (evalC s).comp constC = RingHom.id ℂ := RingHom.ext fun _ ↦ rfl
  rw [hcomp, MvPolynomial.map_id]

private lemma liftC_isWeightedHomogeneous {N : ℕ} {w : Fin N → ℕ} {m : ℕ}
    {p : MvPolynomial (Fin N) ℂ} (hp : p.IsWeightedHomogeneous w m) :
    (liftC p).IsWeightedHomogeneous w m := fun _ hd ↦ hp fun h0 ↦ by
  rw [liftC, coeff_map] at hd; exact hd (by simp [h0])

private noncomputable def coeffInt (c : C(ℝ, ℂ)) : C(ℝ, ℂ) :=
  ⟨fun s ↦ ∫ u in (0 : ℝ)..s, c u,
    intervalIntegral.continuous_primitive (fun _ _ ↦ c.continuous.intervalIntegrable _ _) 0⟩

private noncomputable def integratePolyC {N : ℕ} (P : MvPolynomial (Fin N) C(ℝ, ℂ)) :
    MvPolynomial (Fin N) C(ℝ, ℂ) := ∑ d ∈ P.support, monomial d (coeffInt (P.coeff d))

private lemma eval_evalTime_integratePolyC {N : ℕ} (P : MvPolynomial (Fin N) C(ℝ, ℂ))
    (s : ℝ) (z : Fin N → ℂ) :
    eval z (evalTime s (integratePolyC P)) = ∫ u in (0 : ℝ)..s, eval z (evalTime u P) := by
  have heval_sum : ∀ u : ℝ, eval z (evalTime u P) =
      ∑ d ∈ P.support, P.coeff d u * (d.prod fun i n ↦ z i ^ n) := fun u ↦ by
    conv_lhs => rw [P.as_sum]
    simp only [evalTime, map_sum, map_monomial, eval_monomial, Finsupp.prod]; rfl
  rw [integratePolyC, map_sum, map_sum]
  have hint : ∀ d ∈ P.support, IntervalIntegrable
      (fun u ↦ P.coeff d u * (d.prod fun i n ↦ z i ^ n)) MeasureTheory.volume 0 s :=
    fun d _ ↦ ((P.coeff d).continuous.mul continuous_const).intervalIntegrable 0 s
  simp_rw [heval_sum, intervalIntegral.integral_finsetSum hint, intervalIntegral.integral_mul_const]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [evalTime, map_monomial, eval_monomial, Finsupp.prod]; rfl

private lemma eval_evalTime_eval₂ {N : ℕ} (P_arg : Fin N → MvPolynomial (Fin N) C(ℝ, ℂ))
    (p : MvPolynomial (Fin N) C(ℝ, ℂ)) (u : ℝ) (z : Fin N → ℂ) :
    eval (fun k ↦ eval z (evalTime u (P_arg k))) (evalTime u p) =
      eval z (evalTime u (eval₂ C P_arg p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalTime]
  | add p q hp hq => simp only [evalTime, map_add, eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [evalTime, map_mul, map_X, eval₂_mul, eval₂_X, eval_X] at hp ⊢; rw [hp]

private lemma continuous_eval_evalTime {N : ℕ} (P : MvPolynomial (Fin N) C(ℝ, ℂ))
    (z : Fin N → ℂ) : Continuous fun u ↦ eval z (evalTime u P) := by
  conv => arg 1; ext u; rw [P.as_sum]
  simp only [evalTime, map_sum, map_monomial, eval_monomial, evalC]
  exact continuous_finsetSum _ fun d _ ↦ (P.coeff d).continuous.mul continuous_const

private lemma continuous_matrix_inv_entry {α : Type*} [Fintype α] [DecidableEq α]
    (L : ℝ → Matrix α α ℂ) (hL : ∀ i j, Continuous fun s ↦ L s i j)
    (hdet : ∀ s, (L s).det ≠ 0) (i j : α) : Continuous fun s ↦ (L s)⁻¹ i j := by
  have hdet_c : Continuous fun s ↦ (L s).det := by
    simp_rw [Matrix.det_apply']
    exact continuous_finsetSum _ fun σ _ ↦
      continuous_const.mul (continuous_finsetProd _ fun k _ ↦ hL _ _)
  have hadj_c : Continuous fun s ↦ (L s).adjugate i j := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine continuous_finsetSum _ fun σ _ ↦
      continuous_const.mul (continuous_finsetProd _ fun k _ ↦ ?_)
    simp_rw [Matrix.updateRow_apply]; split_ifs <;> [exact continuous_const; exact hL _ _]
  have heq : (fun s ↦ (L s)⁻¹ i j) = fun s ↦ ((L s).det)⁻¹ * (L s).adjugate i j :=
    funext fun s ↦ by
      rw [Matrix.nonsing_inv_apply _ (Ne.isUnit (hdet s)), Matrix.smul_apply, smul_eq_mul,
        Units.val_inv_eq_inv_val]; rfl
  rw [heq]; exact (hdet_c.inv₀ hdet).mul hadj_c

private lemma exists_homotopy_block_data {N : ℕ} {w : Fin N → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ}
    {f g : MvPolynomial (Fin N) ℂ} (hf : f.IsWeightedHomogeneous w d)
    (hg : g.IsWeightedHomogeneous w d) (hJ : jacobianIdeal f = jacobianIdeal g) :
    ∃ (M : Fin N → Fin N → ℂ) (q : Fin N → Fin N → MvPolynomial (Fin N) ℂ)
      (γ γ' : C(ℝ, ℂ)) (K : Fin N → Fin N → C(ℝ, ℂ)),
      γ 0 = 0 ∧ γ 1 = 1 ∧ (∀ s : ℝ, HasDerivAt γ (γ' s) s) ∧
      (∀ i j, w j ≠ w i → M i j = 0) ∧ (∀ i l, ¬ w i < w l → q i l = 0) ∧
      (∀ i l, w i < w l → (q i l).IsWeightedHomogeneous w (w l - w i)) ∧
      (∀ i, pderiv i g = (∑ j : Fin N, M i j • pderiv j f) + ∑ l : Fin N, q i l * pderiv l f) ∧
      (∀ i j, w j ≠ w i → K i j = 0) ∧
      (∀ i j : Fin N,
        ∑ k : Fin N, K i k * ((if k = j then 1 - γ else 0) + constC (M k j) * γ) =
          if i = j then 1 else 0) := by
  classical
  have hblk := fun W : ℕ ↦ exists_linearEquiv_jacobian_block hw hf hg hJ W
  let C_W : ∀ W : ℕ, ({i : Fin N // w i = W} → ℂ) ≃ₗ[ℂ] ({i : Fin N // w i = W} → ℂ) :=
    fun W ↦ Classical.choose (hblk W)
  have hC_W : ∀ W i, pderiv i.1 g - ∑ j, C_W W (Pi.single i 1) j • pderiv j.1 f ∈
      higherWeightJacobianIdeal w f W := fun W ↦ Classical.choose_spec (hblk W)
  let M_mat (W : ℕ) : Matrix {i : Fin N // w i = W} {i : Fin N // w i = W} ℂ :=
    Matrix.of fun i j ↦ C_W W (Pi.single i 1) j
  have hM_det : ∀ W, (M_mat W).det ≠ 0 := fun W ↦ by
    let Minv : Matrix {i : Fin N // w i = W} {i : Fin N // w i = W} ℂ :=
      Matrix.of fun i j ↦ (C_W W).symm (Pi.single i 1) j
    have hmul : M_mat W * Minv = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum : (∑ k, C_W W (Pi.single i 1) k * (C_W W).symm (Pi.single k 1) j) =
          (C_W W).symm (∑ k, C_W W (Pi.single i 1) k • Pi.single k 1) j := by
        simp [map_sum, map_smul, Finset.sum_apply]
      have hvec : (∑ k : {k : Fin N // w k = W}, C_W W (Pi.single i 1) k • Pi.single k (1 : ℂ)) =
          C_W W (Pi.single i 1) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [show (∑ x, M_mat W i x * Minv x j) =
          ∑ k, C_W W (Pi.single i 1) k * (C_W W).symm (Pi.single k 1) j from rfl,
        hsum, hvec, (C_W W).symm_apply_apply, Pi.single_apply]
      simp [eq_comm]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet; exact left_ne_zero_of_mul_eq_one hdet
  let L_poly (W : ℕ) : Matrix {i : Fin N // w i = W} {i : Fin N // w i = W} (Polynomial ℂ) :=
    Matrix.of fun i j ↦
      (if i = j then 1 - Polynomial.X else 0) + Polynomial.C (M_mat W i j) * Polynomial.X
  let weights : Finset ℕ := Finset.univ.image w
  let P_det : Polynomial ℂ := ∏ W ∈ weights, (L_poly W).det
  have hP0 : P_det.eval 0 ≠ 0 := by
    have hev : ∀ W, (L_poly W).det.eval 0 = 1 := fun W ↦ by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      rw [show ((Polynomial.evalRingHom (0 : ℂ)).mapMatrix (L_poly W)) = 1 from by
        ext i j; by_cases hij : i = j <;> simp [L_poly, hij, Matrix.one_apply], Matrix.det_one]
    simp [P_det, Polynomial.eval_prod, hev]
  have hP1 : P_det.eval 1 ≠ 0 := by
    have hev : ∀ W, (L_poly W).det.eval 1 = (M_mat W).det := fun W ↦ by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      rw [show ((Polynomial.evalRingHom (1 : ℂ)).mapMatrix (L_poly W)) = M_mat W from by
        ext i j; by_cases hij : i = j <;> simp [L_poly, hij]]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun W _ ↦ by rw [hev W]; exact hM_det W
  obtain ⟨c, hc⟩ := exists_avoiding_quadratic_path P_det hP0 hP1
  let γ : C(ℝ, ℂ) :=
    ⟨fun s ↦ (s : ℂ) + Complex.I * (c : ℂ) * (s : ℂ) * (1 - (s : ℂ)), by fun_prop⟩
  let γ' : C(ℝ, ℂ) := ⟨fun s ↦ 1 + Complex.I * (c : ℂ) * (1 - 2 * (s : ℂ)), by fun_prop⟩
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (γ' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h4 := (h1.mul (h1.const_sub 1)).const_mul (Complex.I * (c : ℂ))
    refine ((h1.add h4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp [γ, mul_assoc])).congr_deriv (by simp only [γ', ContinuousMap.coe_mk]; ring)
  let L_mat (W : ℕ) (s : ℝ) : Matrix {i : Fin N // w i = W} {i : Fin N // w i = W} ℂ :=
    Matrix.of fun i j ↦ (if i = j then 1 - γ s else 0) + M_mat W i j * γ s
  have hL_det : ∀ (W : ℕ) (s : ℝ), (L_mat W s).det ≠ 0 := fun W s ↦ by
    by_cases hW : W ∈ weights
    · have hev : (L_mat W s).det = (L_poly W).det.eval (γ s) := by
        rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
        congr 1; ext i j; by_cases hij : i = j <;> simp [L_mat, L_poly, hij]
      rw [hev]; intro h0; apply hc s
      change P_det.eval (γ s) = 0; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hW h0
    · let _ : IsEmpty {i : Fin N // w i = W} :=
        ⟨fun i ↦ hW (Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, i.2⟩)⟩
      rw [Matrix.det_isEmpty]; exact one_ne_zero
  have hL_cont : ∀ (W : ℕ) (i j : {i : Fin N // w i = W}), Continuous fun s ↦ L_mat W s i j :=
    fun W i j ↦ (continuous_if_const _ (fun _ ↦ continuous_const.sub γ.continuous)
      (fun _ ↦ continuous_const)).add (continuous_const.mul γ.continuous)
  let K_mat (W : ℕ) (i j : {i : Fin N // w i = W}) : C(ℝ, ℂ) :=
    ⟨fun s ↦ (L_mat W s)⁻¹ i j, continuous_matrix_inv_entry (L_mat W) (hL_cont W) (hL_det W) i j⟩
  let M : Fin N → Fin N → ℂ :=
    fun i j ↦ if hj : w j = w i then M_mat (w i) ⟨i, rfl⟩ ⟨j, hj⟩ else 0
  let K : Fin N → Fin N → C(ℝ, ℂ) :=
    fun i j ↦ if hj : w j = w i then K_mat (w i) ⟨i, rfl⟩ ⟨j, hj⟩ else 0
  have hq_ex : ∀ i : Fin N, ∃ q_i : Fin N → MvPolynomial (Fin N) ℂ,
      (∀ l, ¬ w i < w l → q_i l = 0) ∧
      (∀ l, w i < w l → (q_i l).IsWeightedHomogeneous w (w l - w i)) ∧
      pderiv i g - ∑ j : Fin N, M i j • pderiv j f = ∑ l : Fin N, q_i l * pderiv l f := by
    intro i; let diff := pderiv i g - ∑ j : Fin N, M i j • pderiv j f
    have hdiff_mem : diff ∈ higherWeightJacobianIdeal w f (w i) := by
      have hsum_eq : (∑ j : {j : Fin N // w j = w i},
          C_W (w i) (Pi.single ⟨i, rfl⟩ 1) j • pderiv j.1 f) = ∑ j : Fin N, M i j • pderiv j f := by
        rw [sum_subtype_eq_sum_dite (fun j ↦ w j = w i)
          (fun j hj ↦ C_W (w i) (Pi.single ⟨i, rfl⟩ 1) ⟨j, hj⟩ • pderiv j f)]
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : w j = w i <;> simp [M, M_mat, hj]
      simpa [diff, hsum_eq] using hC_W (w i) ⟨i, rfl⟩
    by_cases hdi : d < w i
    · refine ⟨0, fun _ _ ↦ rfl, fun l _ ↦ isWeightedHomogeneous_zero ℂ w _, ?_⟩
      have hfz : ∀ j : Fin N, M i j • pderiv j f = 0 := fun j ↦ by
        by_cases hj : w j = w i
        · rw [pderiv_eq_zero_of_lt_weight hf (hj.symm ▸ hdi), smul_zero]
        · simp [M, hj]
      simp [pderiv_eq_zero_of_lt_weight hg hdi, hfz]
    · have hid : w i ≤ d := Nat.le_of_not_lt hdi; let T := {l : Fin N // w i < w l ∧ w l ≤ d}
      have hIW : higherWeightJacobianIdeal w f (w i) =
          Ideal.span (Set.range fun l : T ↦ pderiv l.1 f) := by
        refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨l, hl⟩ ↦ hl ▸
          pderiv_mem_higherWeightJacobianIdeal l.2.1)
        rw [higherWeightJacobianIdeal_def, Ideal.span_le]; rintro _ ⟨l, rfl⟩
        by_cases hld : w l.1 ≤ d
        · exact Ideal.subset_span ⟨⟨l.1, l.2, hld⟩, rfl⟩
        · dsimp only; rw [pderiv_eq_zero_of_lt_weight hf (Nat.lt_of_not_ge hld)]
          exact Ideal.zero_mem _
      have hdiff_hom : diff.IsWeightedHomogeneous w (d - w i) := by
        refine (hg.pderiv_nat i).sub (IsWeightedHomogeneous.sum _ _ _ fun j _ ↦ ?_)
        by_cases hj : w j = w i
        · rw [← hj, smul_eq_C_mul]
          simpa using (isWeightedHomogeneous_C w (M i j)).mul (hf.pderiv_nat j)
        · simp [M, hj, isWeightedHomogeneous_zero]
      obtain ⟨h, hsum, hwt⟩ := exists_finsupp_sum_mul_eq_weightedHomogeneousComponent
        (fun l : T ↦ hf.pderiv_nat l.1) (hIW ▸ hdiff_mem) (d - w i)
      simp only [weightedHomogeneousComponent_of_mem hdiff_hom, ite_true] at hsum
      let q_i : Fin N → MvPolynomial (Fin N) ℂ :=
        fun l ↦ if hl : w i < w l ∧ w l ≤ d then h ⟨l, hl⟩ else 0
      refine ⟨q_i, fun l hl ↦ by simp [q_i, hl], fun l hl ↦ ?_, ?_⟩
      · dsimp only [q_i]; split_ifs with hld
        · intro e he; have hwt_e := hwt ⟨l, hld⟩ e (mem_support_iff.mpr he)
          dsimp only at hwt_e; have := hld.1; have := hld.2; omega
        · exact isWeightedHomogeneous_zero ℂ w _
      · change diff = ∑ l : Fin N, q_i l * pderiv l f
        rw [← hsum, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), sum_subtype_eq_sum_dite
          (fun l ↦ w i < w l ∧ w l ≤ d) (fun l hl ↦ h ⟨l, hl⟩ * pderiv l f)]
        exact Finset.sum_congr rfl fun l _ ↦ by split_ifs with hl <;> simp [q_i, hl]
  let q := fun i ↦ Classical.choose (hq_ex i)
  have hq_spec := fun i ↦ Classical.choose_spec (hq_ex i)
  refine ⟨M, q, γ, γ', K, by simp [γ], by simp [γ], hγ_deriv, fun i j hj ↦ by simp [M, hj],
    fun i ↦ (hq_spec i).1, fun i ↦ (hq_spec i).2.1,
    fun i ↦ (eq_add_of_sub_eq (hq_spec i).2.2).trans (add_comm _ _),
    fun i j hj ↦ by simp [K, hj], fun i j ↦ ?_⟩
  by_cases hij_w : w i = w j
  · ext s
    have hM_eq : ∀ {W} {a b : Fin N} (ha : w a = W) (hb : w b = W),
        M a b = M_mat W ⟨a, ha⟩ ⟨b, hb⟩ := fun ha hb ↦ by subst ha; simp [M, hb]
    have hmul_s := congrArg (fun m ↦ m ⟨i, rfl⟩ ⟨j, hij_w.symm⟩)
      (Matrix.nonsing_inv_mul (L_mat (w i) s) (Ne.isUnit (hL_det (w i) s)))
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul_s
    have hsum_eq : (∑ k : Fin N, K i k s * ((if k = j then 1 - γ s else 0) + M k j * γ s)) =
        ∑ k : {k : Fin N // w k = w i}, (L_mat (w i) s)⁻¹ ⟨i, rfl⟩ k *
          L_mat (w i) s k ⟨j, hij_w.symm⟩ := by
      symm
      rw [sum_subtype_eq_sum_dite (fun k ↦ w k = w i)
        (fun k hk ↦ (L_mat (w i) s)⁻¹ ⟨i, rfl⟩ ⟨k, hk⟩ * L_mat (w i) s ⟨k, hk⟩ ⟨j, hij_w.symm⟩)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : w k = w i
      · rw [dite_eq_left hk]; congr 1
        · simp [K, K_mat, hk]
        · simp only [L_mat, Matrix.of_apply, hM_eq hk hij_w.symm]
          split_ifs with h1 h2 h2 <;> [rfl; exact absurd (Subtype.ext_iff.mp h1) h2;
            exact absurd (Subtype.ext h2) h1; rfl]
      · simp [K, hk]
    have hlhs : (∑ k : Fin N, K i k * ((if k = j then 1 - γ else 0) + constC (M k j) * γ)) s =
        ∑ k : Fin N, K i k s * ((if k = j then 1 - γ s else 0) + M k j * γ s) := by
      simp only [Finset.sum_apply, ContinuousMap.coe_sum, ContinuousMap.mul_apply,
        ContinuousMap.add_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · rw [ite_eq_left hkj, ite_eq_left hkj]; rfl
      · rw [ite_eq_right hkj, ite_eq_right hkj]; rfl
    rw [hlhs, hsum_eq, hmul_s]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i, rfl⟩ : {k : Fin N // w k = w i}) ≠ ⟨j, hij_w.symm⟩ :=
        fun h ↦ hij (congrArg Subtype.val h)
      rw [ite_eq_right hij, ite_eq_right hne]; rfl
  · have hij : i ≠ j := fun h ↦ hij_w (congrArg w h); rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : w k = w i
    · have hkj : w j ≠ w k := fun h ↦ hij_w (h.trans hki).symm
      have hne_kj : k ≠ j := fun h ↦ hkj (congrArg w h).symm
      simp [M, hkj, hne_kj]
    · simp [K, hki]

private noncomputable def backSubstU {N : ℕ} (w : Fin N → ℕ)
    (q : Fin N → Fin N → MvPolynomial (Fin N) ℂ) (γ : C(ℝ, ℂ))
    (K : Fin N → Fin N → C(ℝ, ℂ)) : ℕ → Fin N → Fin N → MvPolynomial (Fin N) C(ℝ, ℂ)
  | 0, _, _ => 0
  | t + 1, j, m =>
    let W_max := Finset.univ.sup w + 1
    if W_max - (t + 1) ≤ w j then
      if W_max - t ≤ w j then backSubstU w q γ K t j m
      else C (K j m) - ∑ l : Fin N,
        (C γ * ∑ k : Fin N, C (K j k) * liftC (q k l)) * backSubstU w q γ K t l m
    else 0

private lemma backSubstU_spec {N : ℕ} {w : Fin N → ℕ} {f g : MvPolynomial (Fin N) ℂ}
    {M : Fin N → Fin N → ℂ} {q : Fin N → Fin N → MvPolynomial (Fin N) ℂ}
    {γ : C(ℝ, ℂ)} {K : Fin N → Fin N → C(ℝ, ℂ)}
    (hq_zero : ∀ i l, ¬ w i < w l → q i l = 0)
    (hq_hom : ∀ i l, w i < w l → (q i l).IsWeightedHomogeneous w (w l - w i))
    (hderiv_g : ∀ i, pderiv i g =
      (∑ j : Fin N, M i j • pderiv j f) + ∑ l : Fin N, q i l * pderiv l f)
    (hK_zero : ∀ i j, w j ≠ w i → K i j = 0)
    (hKL : ∀ i j : Fin N,
      ∑ k : Fin N, K i k * ((if k = j then 1 - γ else 0) + constC (M k j) * γ) =
        if i = j then 1 else 0) :
    let F_C : MvPolynomial (Fin N) C(ℝ, ℂ) := C (1 - γ) * liftC f + C γ * liftC g
    ∀ t : ℕ,
      (∀ j m, Finset.univ.sup w + 1 - t ≤ w j → w m < w j → backSubstU w q γ K t j m = 0) ∧
      (∀ j m, Finset.univ.sup w + 1 - t ≤ w j → w j ≤ w m →
        (backSubstU w q γ K t j m).IsWeightedHomogeneous w (w m - w j)) ∧
      (∀ j, Finset.univ.sup w + 1 - t ≤ w j →
        liftC (pderiv j f) = ∑ m : Fin N, backSubstU w q γ K t j m * pderiv m F_C) := by
  classical
  intro F_C t
  let W_max := Finset.univ.sup w + 1
  have hW_lt : ∀ j : Fin N, w j < W_max :=
    fun j ↦ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))
  have hpderiv_FC : ∀ k : Fin N,
      pderiv k F_C =
        (∑ r : Fin N, C ((if k = r then 1 - γ else 0) + constC (M k r) * γ) *
          liftC (pderiv r f)) + C γ * ∑ l : Fin N, liftC (q k l) * liftC (pderiv l f) := by
    intro k
    have hF : pderiv k F_C = C (1 - γ) * liftC (pderiv k f) + C γ * liftC (pderiv k g) := by
      simp [F_C, map_add, liftC, pderiv_map]
    rw [hF, hderiv_g k, map_add, map_sum, map_sum, mul_add, ← add_assoc]
    congr 1
    · have h1 : C (1 - γ) * liftC (pderiv k f) =
          ∑ r : Fin N, C (if k = r then 1 - γ else 0) * liftC (pderiv r f) := by
        simp_rw [apply_ite (C : C(ℝ, ℂ) → MvPolynomial (Fin N) C(ℝ, ℂ)), map_zero, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have h2 : C γ * ∑ r : Fin N, liftC (M k r • pderiv r f) =
          ∑ r : Fin N, C (constC (M k r) * γ) * liftC (pderiv r f) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [smul_eq_C_mul, map_mul, liftC, map_C, map_mul]; ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [← add_mul, map_add]
    · exact congrArg (C γ * ·) (Finset.sum_congr rfl fun l _ ↦ map_mul liftC _ _)
  induction t with
  | zero =>
    exact ⟨fun j _ hj ↦ absurd hj (not_le.mpr (hW_lt j)),
      fun j _ hj ↦ absurd hj (not_le.mpr (hW_lt j)), fun j hj ↦ absurd hj (not_le.mpr (hW_lt j))⟩
  | succ t ih =>
    rcases ih with ⟨ih_zero, ih_hom, ih_exp⟩
    have hstep_eq : ∀ j m, W_max - (t + 1) ≤ w j → ¬ W_max - t ≤ w j →
        backSubstU w q γ K (t + 1) j m = C (K j m) - ∑ l : Fin N,
          (C γ * ∑ k : Fin N, C (K j k) * liftC (q k l)) * backSubstU w q γ K t l m := by
      intro j m hj hlt
      change (if W_max - (t + 1) ≤ w j then if W_max - t ≤ w j then backSubstU w q γ K t j m
        else C (K j m) - ∑ l, (C γ * ∑ k, C (K j k) * liftC (q k l)) * backSubstU w q γ K t l m
        else 0) = _
      rw [ite_eq_left hj, ite_eq_right hlt]
    have hstep_old : ∀ j m, W_max - t ≤ w j →
        backSubstU w q γ K (t + 1) j m = backSubstU w q γ K t j m := by
      intro j m hj
      change (if W_max - (t + 1) ≤ w j then
        if W_max - t ≤ w j then backSubstU w q γ K t j m else _ else 0) = _
      rw [ite_eq_left (le_trans (Nat.sub_le_sub_left (Nat.le_succ t) W_max) hj), ite_eq_left hj]
    have hkq_zero : ∀ j l : Fin N, ¬ w j < w l →
        ∑ k : Fin N, C (K j k) * liftC (q k l) = 0 := fun j l hjl ↦
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hkj : w k = w j
        · rw [hq_zero k l (hkj.symm ▸ hjl), map_zero, mul_zero]
        · rw [hK_zero j k hkj, map_zero, zero_mul]
    refine ⟨?_, ?_, ?_⟩
    · intro j m hj hm; by_cases hlt : W_max - t ≤ w j
      · rw [hstep_old j m hlt]; exact ih_zero j m hlt hm
      · rw [hstep_eq j m hj hlt, hK_zero j m hm.ne, map_zero, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun l _ ↦ by
          by_cases hjl : w j < w l
          · rw [ih_zero l m (by omega) (lt_trans hm hjl), mul_zero]
          · rw [hkq_zero j l hjl, mul_zero, zero_mul]
    · intro j m hj hm; by_cases hlt : W_max - t ≤ w j
      · rw [hstep_old j m hlt]; exact ih_hom j m hlt hm
      · rw [hstep_eq j m hj hlt]
        refine IsWeightedHomogeneous.sub ?_ (IsWeightedHomogeneous.sum _ _ _ fun l _ ↦ ?_)
        · by_cases hjm : w j = w m
          · rw [← hjm, Nat.sub_self]; exact isWeightedHomogeneous_C w _
          · rw [hK_zero j m (Ne.symm hjm), map_zero]; exact isWeightedHomogeneous_zero _ w _
        · by_cases hjl : w j < w l
          · have hl_ge : W_max - t ≤ w l := by omega
            by_cases hlm : w l ≤ w m
            · have hsum_hom : (C γ * ∑ k : Fin N, C (K j k) * liftC (q k l)).IsWeightedHomogeneous
                  w (w l - w j) := by
                simpa using (isWeightedHomogeneous_C w γ).mul (IsWeightedHomogeneous.sum _ _ _
                  fun k _ ↦ by
                    by_cases hkj : w k = w j
                    · rw [← hkj]; simpa using (isWeightedHomogeneous_C w (K j k)).mul
                        (liftC_isWeightedHomogeneous (hq_hom k l (hkj.symm ▸ hjl)))
                    · rw [hK_zero j k hkj, map_zero, zero_mul]
                      exact isWeightedHomogeneous_zero _ w _)
              have hprod := hsum_hom.mul (ih_hom l m hl_ge hlm)
              rwa [add_comm, Nat.sub_add_sub_cancel hlm hjl.le] at hprod
            · rw [ih_zero l m hl_ge (Nat.lt_of_not_ge hlm), mul_zero]
              exact isWeightedHomogeneous_zero _ w _
          · rw [hkq_zero j l hjl, mul_zero, zero_mul]; exact isWeightedHomogeneous_zero _ w _
    · intro j hj; by_cases hlt : W_max - t ≤ w j
      · simp_rw [hstep_old j _ hlt]; exact ih_exp j hlt
      · have hKsum : ∑ k : Fin N, C (K j k) * pderiv k F_C = liftC (pderiv j f) +
            ∑ l : Fin N, (C γ * ∑ k : Fin N, C (K j k) * liftC (q k l)) * liftC (pderiv l f) := by
          simp_rw [hpderiv_FC, mul_add, Finset.sum_add_distrib]; congr 1
          · simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]; rw [Finset.sum_comm]
            have hr : ∀ r, (∑ k, C (K j k * ((if k = r then 1 - γ else 0) + constC (M k r) * γ)) *
                liftC (pderiv r f)) = (if j = r then 1 else 0) * liftC (pderiv r f) := fun r ↦ by
              rw [← Finset.sum_mul, ← map_sum, hKL j r]; split_ifs <;> simp
            simp_rw [hr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
            exact congrArg (· * liftC (pderiv l f)) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        have hl_sub : ∑ l : Fin N, (C γ * ∑ k : Fin N, C (K j k) * liftC (q k l)) *
              liftC (pderiv l f) =
            ∑ m : Fin N, (∑ l : Fin N, (C γ * ∑ k : Fin N, C (K j k) * liftC (q k l)) *
              backSubstU w q γ K t l m) * pderiv m F_C := by
          have hl_term : ∀ l : Fin N, (C γ * ∑ k : Fin N, C (K j k) * liftC (q k l)) *
              liftC (pderiv l f) = (C γ * ∑ k : Fin N, C (K j k) * liftC (q k l)) *
                ∑ m : Fin N, backSubstU w q γ K t l m * pderiv m F_C := fun l ↦ by
            by_cases hjl : w j < w l
            · rw [ih_exp l (by omega)]
            · rw [hkq_zero j l hjl, mul_zero, zero_mul, zero_mul]
          simp_rw [hl_term, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hl_sub] at hKsum; rw [eq_sub_of_add_eq hKsum.symm, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [hstep_eq j m hj hlt, sub_mul]

private lemma prod_X_mul_eq_subst_var_lt {N : ℕ} {w : Fin N → ℕ} (hw : ∀ i, 0 < w i)
    {W : ℕ} {j : Fin N} (hj : w j < W) {P : MvPolynomial (Fin N) C(ℝ, ℂ)}
    (hP : P.IsWeightedHomogeneous w (W - w j)) {e : Fin N →₀ ℕ}
    (he : e ∈ (X j * P).support) {r : Fin N} (hr : e r ≠ 0) : w r < W := by
  classical
  rw [mem_support_iff, coeff_mul] at he
  obtain ⟨⟨e₁, e₂⟩, hadd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have he₁ : e₁ = Finsupp.single j 1 := by
    by_contra hne₁; exact hne (by simp [coeff_X, Ne.symm hne₁])
  have he₂ : e₂ ∈ P.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hsum : e₁ + e₂ = e := Finset.mem_antidiagonal.mp hadd
  subst he₁; rw [← hsum] at hr
  have hwt_e₂ : Finsupp.weight w e₂ = W - w j := hP (mem_support_iff.mp he₂)
  by_cases hrj : r = j
  · exact hrj ▸ hj
  · have her : e₂ r ≠ 0 := by simpa [Finsupp.single_apply, Ne.symm hrj] using hr
    have hle : e₂ r * w r ≤ Finsupp.weight w e₂ := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      simpa [smul_eq_mul] using
        Finset.single_le_sum (fun k _ ↦ Nat.zero_le (e₂ k * w k))
          (Finsupp.mem_support_iff.mpr her)
    have hwr_le : w r ≤ e₂ r * w r := Nat.le_mul_of_pos_left (w r) (Nat.pos_of_ne_zero her)
    have hpos := hw j
    omega

private lemma eval_evalTime_congr_of_lt {N : ℕ} {w : Fin N → ℕ} {W : ℕ}
    {P : MvPolynomial (Fin N) C(ℝ, ℂ)}
    (hvars : ∀ e ∈ P.support, ∀ r : Fin N, e r ≠ 0 → w r < W) (u : ℝ)
    {z₁ z₂ : Fin N → ℂ} (hz : ∀ r, w r < W → z₁ r = z₂ r) :
    eval z₁ (evalTime u P) = eval z₂ (evalTime u P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [evalTime, map_sum, map_monomial, eval_monomial]
  refine Finset.sum_congr rfl fun e he ↦ congrArg _ (Finset.prod_congr rfl fun r hr ↦ ?_)
  exact congrArg (· ^ e r) (hz r (hvars e he r (Finsupp.mem_support_iff.mp hr)))

private lemma nat_rec_block_stable {N : ℕ} (w : Fin N → ℕ) {α : Type*}
    (base : α → Fin N → ℂ) (step : ℕ → (α → Fin N → ℂ) → α → Fin N → ℂ)
    (hstep : ∀ W prev x i, w i ≠ W → step W prev x i = prev x i) :
    ∀ (W W' : ℕ), W ≤ W' → ∀ x i, w i < W →
      Nat.rec (motive := fun _ ↦ α → Fin N → ℂ) base step W' x i =
        Nat.rec (motive := fun _ ↦ α → Fin N → ℂ) base step W x i := by
  intro W W' hWW' x i hi
  induction W' with
  | zero => omega
  | succ W' ih =>
    rcases Nat.eq_or_lt_of_le hWW' with rfl | hlt
    · rfl
    · exact (hstep W' _ x i (by omega)).trans (ih (Nat.lt_succ_iff.mp hlt))

private lemma integral_block_poly_eval {N : ℕ} {w : Fin N → ℕ} {W : ℕ}
    (Ψ_W : ℝ → ({i : Fin N // w i = W} → ℂ) →L[ℂ] ({i : Fin N // w i = W} → ℂ))
    (hΨ_cont : Continuous Ψ_W)
    (Ψ_coeff : {i : Fin N // w i = W} → {i : Fin N // w i = W} → C(ℝ, ℂ))
    (hΨ_expand : ∀ (u : ℝ) (v : {i : Fin N // w i = W} → ℂ) (m : {i : Fin N // w i = W}),
      Ψ_W u v m = ∑ j : {i : Fin N // w i = W}, Ψ_coeff m j u * v j)
    (R_poly : Fin N → MvPolynomial (Fin N) C(ℝ, ℂ))
    (P_arg : Fin N → MvPolynomial (Fin N) C(ℝ, ℂ))
    (arg : ℝ → (Fin N → ℂ) → Fin N → ℂ)
    (harg : ∀ u z i, arg u z i = eval z (evalTime u (P_arg i)))
    (j : {i : Fin N // w i = W}) (s : ℝ) (z : Fin N → ℂ) :
    (∫ u in (0 : ℝ)..s, Ψ_W u (fun m ↦ eval (arg u z) (evalTime u (R_poly m.1)))) j =
      eval z (evalTime s (integratePolyC (∑ m : {i : Fin N // w i = W},
        C (Ψ_coeff j m) * eval₂ C P_arg (R_poly m.1)))) := by
  have hR_poly : ∀ (m : {i : Fin N // w i = W}) (u : ℝ),
      eval (arg u z) (evalTime u (R_poly m.1)) =
        eval z (evalTime u (eval₂ C P_arg (R_poly m.1))) := fun m u ↦ by
    rw [show arg u z = fun k ↦ eval z (evalTime u (P_arg k)) from funext (harg u z)]
    exact eval_evalTime_eval₂ P_arg (R_poly m.1) u z
  have hcont : Continuous fun u ↦ Ψ_W u (fun m ↦ eval (arg u z) (evalTime u (R_poly m.1))) :=
    hΨ_cont.clm_apply (continuous_pi fun m ↦ by
      simp_rw [hR_poly m]; exact continuous_eval_evalTime _ z)
  have hproj := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : {i : Fin N // w i = W} ↦ ℂ) j).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
  change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {i : Fin N // w i = W} ↦ ℂ) j)
    (∫ u in (0 : ℝ)..s, Ψ_W u (fun m ↦ eval (arg u z) (evalTime u (R_poly m.1)))) = _
  rw [← hproj, eval_evalTime_integratePolyC]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [ContinuousLinearMap.proj_apply, hΨ_expand]
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hR_poly m u]; simp only [evalTime, map_C, eval_C]; rfl

private lemma clm_pi_expand {B : Type*} [Fintype B] [DecidableEq B]
    (T : ℝ → (B → ℂ) →L[ℂ] (B → ℂ)) (hT : Continuous T) :
    let coeff : B → B → C(ℝ, ℂ) := fun m j ↦
      ⟨fun s ↦ T s (Pi.single j (1 : ℂ)) m,
        (continuous_apply m).comp (hT.clm_apply continuous_const)⟩
    ∀ s v m, T s v m = ∑ j : B, coeff m j s * v j := by
  intro coeff s v m
  have hv : v = ∑ j : B, v j • Pi.single j (1 : ℂ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff,
    ContinuousMap.coe_mk]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (v j) _

private lemma exists_flow_diffeo_of_poly_system {N : ℕ} {w : Fin N → ℕ}
    {f g : MvPolynomial (Fin N) ℂ} (γ γ' : C(ℝ, ℂ)) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = 1)
    (hγ_deriv : ∀ s : ℝ, HasDerivAt γ (γ' s) s)
    (V_poly R_poly : Fin N → MvPolynomial (Fin N) C(ℝ, ℂ))
    (A_entry : Fin N → Fin N → C(ℝ, ℂ))
    (hMaster : ∑ m : Fin N, V_poly m * pderiv m (C (1 - γ) * liftC f + C γ * liftC g) =
      C (-γ') * (liftC g - liftC f))
    (hV_split : ∀ m : Fin N,
      V_poly m = (∑ j : Fin N, C (A_entry m j) * X j) + R_poly m)
    (hA_zero : ∀ m j, w j ≠ w m → A_entry m j = 0)
    (hR_vars : ∀ m : Fin N, ∀ e ∈ (R_poly m).support, ∀ r : Fin N, e r ≠ 0 → w r < w m) :
    IsRightEquivalent f g := by
  classical
  let F_C : MvPolynomial (Fin N) C(ℝ, ℂ) := C (1 - γ) * liftC f + C γ * liftC g
  let elem (W : ℕ) (m j : {i : Fin N // w i = W}) :
      ({i : Fin N // w i = W} → ℂ) →L[ℂ] ({i : Fin N // w i = W} → ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : {i : Fin N // w i = W} ↦ ℂ) j).smulRight
      (Pi.single m (1 : ℂ))
  let A_op (W : ℕ) (s : ℝ) : ({i : Fin N // w i = W} → ℂ) →L[ℂ] ({i : Fin N // w i = W} → ℂ) :=
    ∑ m : {i : Fin N // w i = W}, ∑ j : {i : Fin N // w i = W}, (A_entry m.1 j.1 s) • elem W m j
  have hA_cont : ∀ W, Continuous (A_op W) := fun W ↦
    continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun j _ ↦
      (A_entry m.1 j.1).continuous.smul continuous_const
  have hA_apply : ∀ (W : ℕ) (s : ℝ) (v : {i : Fin N // w i = W} → ℂ) (m : {i : Fin N // w i = W}),
      A_op W s v m = ∑ j : {i : Fin N // w i = W}, A_entry m.1 j.1 s * v j := fun W s v m ↦ by
    have helem : ∀ a b : {i : Fin N // w i = W}, elem W a b v m = if m = a then v b else 0 := by
      intro a b; simp [elem]
      by_cases hm : m = a <;> simp [hm]
    simp only [A_op, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, helem, mul_ite, mul_zero]
    rw [Finset.sum_comm]; simp
  let Φ_W (W : ℕ) : ℝ → (({i : Fin N // w i = W} → ℂ) →L[ℂ] ({i : Fin N // w i = W} → ℂ)) :=
    TauCeti.dysonSeriesLeft (A_op W)
  let Ψ_W (W : ℕ) : ℝ → (({i : Fin N // w i = W} → ℂ) →L[ℂ] ({i : Fin N // w i = W} → ℂ)) :=
    TauCeti.dysonSeries (-(A_op W))
  have hΦ_cont : ∀ W, Continuous (Φ_W W) := fun W ↦ TauCeti.continuous_dysonSeriesLeft (hA_cont W)
  have hΨ_cont : ∀ W, Continuous (Ψ_W W) := fun W ↦ TauCeti.continuous_dysonSeries (hA_cont W).neg
  have hΦΨ : ∀ W s, Φ_W W s * Ψ_W W s = 1 :=
    fun W s ↦ TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (hA_cont W) s
  have hΨΦ : ∀ W s, Ψ_W W s * Φ_W W s = 1 :=
    fun W s ↦ TauCeti.dysonSeries_neg_mul_dysonSeriesLeft (hA_cont W) s
  let Φ_coeff (W : ℕ) (m j : {i : Fin N // w i = W}) : C(ℝ, ℂ) :=
    ⟨fun s ↦ Φ_W W s (Pi.single j (1 : ℂ)) m,
      (continuous_apply m).comp ((hΦ_cont W).clm_apply continuous_const)⟩
  let Ψ_coeff (W : ℕ) (m j : {i : Fin N // w i = W}) : C(ℝ, ℂ) :=
    ⟨fun s ↦ Ψ_W W s (Pi.single j (1 : ℂ)) m,
      (continuous_apply m).comp ((hΨ_cont W).clm_apply continuous_const)⟩
  have hΦ_expand : ∀ W s v m, Φ_W W s v m = ∑ j, Φ_coeff W m j s * v j :=
    fun W ↦ clm_pi_expand (Φ_W W) (hΦ_cont W)
  have hΨ_expand : ∀ W u v m, Ψ_W W u v m = ∑ j, Ψ_coeff W m j u * v j :=
    fun W ↦ clm_pi_expand (Ψ_W W) (hΨ_cont W)
  let R_fun (W : ℕ) (u : ℝ) (z : Fin N → ℂ) : {i : Fin N // w i = W} → ℂ :=
    fun m ↦ eval z (evalTime u (R_poly m.1))
  let ψ_step : ℕ → (ℝ × (Fin N → ℂ) → Fin N → ℂ) → ℝ × (Fin N → ℂ) → Fin N → ℂ :=
    fun W prev p i ↦ if hi : w i = W then
      (Φ_W W p.1 ((fun j : {j : Fin N // w j = W} ↦ p.2 j.1) +
        ∫ u in (0 : ℝ)..p.1, Ψ_W W u (R_fun W u (prev (u, p.2))))) ⟨i, hi⟩
    else prev p i
  let ψ_upTo : ℕ → ℝ → (Fin N → ℂ) → Fin N → ℂ := fun W s z₀ ↦
    Nat.rec (motive := fun _ ↦ ℝ × (Fin N → ℂ) → Fin N → ℂ) (fun p ↦ p.2) ψ_step W (s, z₀)
  let W_max := Finset.univ.sup w + 1
  let ψ : ℝ → (Fin N → ℂ) → Fin N → ℂ := ψ_upTo W_max
  have hψ_poly : ∀ W : ℕ, ∃ P : Fin N → MvPolynomial (Fin N) C(ℝ, ℂ),
      ∀ s z₀ i, ψ_upTo W s z₀ i = eval z₀ (evalTime s (P i)) := by
    intro W; induction W with
    | zero => exact ⟨X, fun s z₀ i ↦ by simp [ψ_upTo, evalTime]⟩
    | succ W ih =>
      obtain ⟨P_W, hP_W⟩ := ih
      let I_poly (j : {i : Fin N // w i = W}) : MvPolynomial (Fin N) C(ℝ, ℂ) :=
        integratePolyC (∑ m, C (Ψ_coeff W j m) * eval₂ C P_W (R_poly m.1))
      refine ⟨fun i ↦ if hi : w i = W then
        ∑ j, C (Φ_coeff W ⟨i, hi⟩ j) * (X j.1 + I_poly j) else P_W i, fun s z₀ i ↦ ?_⟩
      change (if hi : w i = W then _ else ψ_upTo W s z₀ i) = _; dsimp only
      by_cases hi : w i = W
      · rw [dite_eq_left hi, dite_eq_left hi, hΦ_expand, map_sum]
        simp only [evalTime, map_sum, map_mul, map_add, map_C, map_X, eval_C, eval_X, Pi.add_apply]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (Φ_coeff W ⟨i, hi⟩ j s * ·) ?_
        exact congrArg (z₀ j.1 + ·) (integral_block_poly_eval (Ψ_W W) (hΨ_cont W) (Ψ_coeff W)
          (hΨ_expand W) R_poly P_W (ψ_upTo W) hP_W j s z₀)
      · rw [dite_eq_right hi, dite_eq_right hi, hP_W]
  obtain ⟨P_max, hP_max⟩ := hψ_poly W_max
  have hψ_stable : ∀ (W W' : ℕ), W ≤ W' → ∀ s z₀ i, w i < W →
      ψ_upTo W' s z₀ i = ψ_upTo W s z₀ i := fun W W' hWW' s z₀ i hi ↦
    nat_rec_block_stable w (fun p : ℝ × (Fin N → ℂ) ↦ p.2) ψ_step
      (fun W₀ _ p i hne ↦ by simp [ψ_step, hne]) W W' hWW' (s, z₀) i hi
  have hψ_coord : ∀ (W : ℕ) (s : ℝ) (z₀ : Fin N → ℂ) (i : {i : Fin N // w i = W}),
      ψ s z₀ i.1 = Φ_W W s ((fun j ↦ z₀ j.1) +
        ∫ u in (0 : ℝ)..s, Ψ_W W u (R_fun W u (ψ_upTo W u z₀))) i := fun W s z₀ i ↦ by
    have hlt : W < W_max := i.2 ▸ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i.1))
    dsimp only [ψ]
    rw [hψ_stable (W + 1) W_max hlt s z₀ i.1 (i.2.symm ▸ Nat.lt_succ_self W)]
    change (if hi : w i.1 = W then _ else _) = _; rw [dite_eq_left i.2]
  have hψ_congr : ∀ (W : ℕ) (u : ℝ) (z₁ z₂ : Fin N → ℂ),
      (∀ r, w r < W → z₁ r = z₂ r) → ∀ r, w r < W → ψ_upTo W u z₁ r = ψ_upTo W u z₂ r := by
    intro W u z₁ z₂ hz r hr; induction W generalizing r u with
    | zero => omega
    | succ W ih =>
      by_cases hrW : w r = W
      · have hR_eq : ∀ v, R_fun W v (ψ_upTo W v z₁) = R_fun W v (ψ_upTo W v z₂) := fun v ↦ by
          ext m; exact eval_evalTime_congr_of_lt (hR_vars m.1) v fun k hk ↦
            ih v (fun a ha ↦ hz a (Nat.lt_succ_of_lt ha)) k (m.2.symm ▸ hk)
        change (if h : w r = W then _ else _) = (if h : w r = W then _ else _)
        rw [dite_eq_left hrW, dite_eq_left hrW]
        refine congrArg (fun v : {i : Fin N // w i = W} → ℂ ↦ Φ_W W u v ⟨r, hrW⟩) (congrArg₂ (· + ·)
          (funext fun j ↦ hz j.1 (j.2.symm ▸ Nat.lt_succ_self W))
          (intervalIntegral.integral_congr fun v _ ↦ by rw [hR_eq v]))
      · change (if h : w r = W then _ else ψ_upTo W u z₁ r) =
          (if h : w r = W then _ else ψ_upTo W u z₂ r)
        rw [dite_eq_right hrW, dite_eq_right hrW]
        exact ih u (fun a ha ↦ hz a (Nat.lt_succ_of_lt ha)) r
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hrW)
  let χ_step : ℕ → ((Fin N → ℂ) → Fin N → ℂ) → (Fin N → ℂ) → Fin N → ℂ :=
    fun W prev z₁ i ↦ if hi : w i = W then
      (Ψ_W W 1 (fun j ↦ z₁ j.1) -
        ∫ u in (0 : ℝ)..1, Ψ_W W u (R_fun W u (ψ_upTo W u (prev z₁)))) ⟨i, hi⟩
    else prev z₁ i
  let χ_upTo : ℕ → (Fin N → ℂ) → Fin N → ℂ :=
    Nat.rec (motive := fun _ ↦ (Fin N → ℂ) → Fin N → ℂ) (fun z₁ ↦ z₁) χ_step
  let χ : (Fin N → ℂ) → Fin N → ℂ := χ_upTo W_max
  have hχ_poly : ∀ W : ℕ, ∃ Q : Fin N → MvPolynomial (Fin N) ℂ,
      ∀ z₁ i, χ_upTo W z₁ i = eval z₁ (Q i) := by
    intro W; induction W with
    | zero => exact ⟨X, fun z₁ i ↦ by simp [χ_upTo]⟩
    | succ W ih =>
      obtain ⟨Q_W, hQ_W⟩ := ih; obtain ⟨P_W, hP_W⟩ := hψ_poly W
      let PQ := fun k ↦ eval₂ C (fun r ↦ liftC (Q_W r)) (P_W k)
      have hPQ : ∀ u z₁ k, ψ_upTo W u (χ_upTo W z₁) k = eval z₁ (evalTime u (PQ k)) :=
        fun u z₁ k ↦ by
          rw [hP_W]
          have hq : χ_upTo W z₁ = fun r ↦ eval z₁ (evalTime u (liftC (Q_W r))) :=
            funext fun r ↦ by rw [evalTime_liftC, hQ_W]
          rw [hq]; exact eval_evalTime_eval₂ (fun r ↦ liftC (Q_W r)) (P_W k) u z₁
      let I_poly (j : {i : Fin N // w i = W}) : MvPolynomial (Fin N) C(ℝ, ℂ) :=
        integratePolyC (∑ m, C (Ψ_coeff W j m) * eval₂ C PQ (R_poly m.1))
      refine ⟨fun i ↦ if hi : w i = W then
        (∑ j, C (Ψ_coeff W ⟨i, hi⟩ j 1) * X j.1) - evalTime 1 (I_poly ⟨i, hi⟩)
        else Q_W i, fun z₁ i ↦ ?_⟩
      change (if hi : w i = W then _ else χ_upTo W z₁ i) = _; dsimp only
      by_cases hi : w i = W
      · rw [dite_eq_left hi, dite_eq_left hi, Pi.sub_apply, hΨ_expand, map_sub, map_sum,
          integral_block_poly_eval (Ψ_W W) (hΨ_cont W) (Ψ_coeff W) (hΨ_expand W) R_poly PQ
            (fun u z ↦ ψ_upTo W u (χ_upTo W z)) hPQ ⟨i, hi⟩ 1 z₁]
        simp only [eval_mul, eval_C, eval_X]; rfl
      · rw [dite_eq_right hi, dite_eq_right hi, hQ_W]
  obtain ⟨Q_max, hQ_max⟩ := hχ_poly W_max
  have hχ_stable : ∀ (W W' : ℕ), W ≤ W' → ∀ z₁ i, w i < W → χ_upTo W' z₁ i = χ_upTo W z₁ i :=
    nat_rec_block_stable w (fun z₁ ↦ z₁) χ_step (fun W₀ _ z₁ i hne ↦ by simp [χ_step, hne])
  have hχ_left : ∀ z₀, χ (ψ 1 z₀) = z₀ := fun z₀ ↦ by
    have hlt : ∀ W : ℕ, ∀ i, w i < W → χ_upTo W (ψ 1 z₀) i = z₀ i := fun W ↦ by
      induction W with
      | zero => intro i hi; omega
      | succ W ih =>
        intro i hi; by_cases hiW : w i = W
        · have hR_eq : ∀ u, Ψ_W W u (R_fun W u (ψ_upTo W u (χ_upTo W (ψ 1 z₀)))) =
              Ψ_W W u (R_fun W u (ψ_upTo W u z₀)) := fun u ↦ congrArg (Ψ_W W u) (by
            ext m; exact eval_evalTime_congr_of_lt (hR_vars m.1) u fun k hk ↦
              hψ_congr W u _ _ (fun r hr ↦ ih r hr) k (m.2.symm ▸ hk))
          have h1 : (fun j : {j : Fin N // w j = W} ↦ ψ 1 z₀ j.1) =
              Φ_W W 1 ((fun j ↦ z₀ j.1) +
                ∫ u in (0 : ℝ)..1, Ψ_W W u (R_fun W u (ψ_upTo W u z₀))) :=
            funext fun j ↦ hψ_coord W 1 z₀ j
          have hcomp : Ψ_W W 1 (Φ_W W 1 ((fun j : {j : Fin N // w j = W} ↦ z₀ j.1) +
              ∫ u in (0 : ℝ)..1, Ψ_W W u (R_fun W u (ψ_upTo W u z₀)))) =
              (fun j ↦ z₀ j.1) + ∫ u in (0 : ℝ)..1, Ψ_W W u (R_fun W u (ψ_upTo W u z₀)) := by
            rw [← mul_apply_eq_comp, hΨΦ, one_apply_eq_self]
          change (if hi : w i = W then _ else _) = z₀ i; rw [dite_eq_left hiW]
          change ((Ψ_W W 1 (fun j ↦ ψ 1 z₀ j.1)) -
            ∫ u in (0 : ℝ)..1, Ψ_W W u (R_fun W u (ψ_upTo W u (χ_upTo W (ψ 1 z₀))))) ⟨i, hiW⟩ = z₀ i
          rw [h1, hcomp]; simp_rw [hR_eq]; simp
        · change (if h : w i = W then _ else χ_upTo W (ψ 1 z₀) i) = z₀ i
          rw [dite_eq_right hiW]; exact ih i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hiW)
    exact funext fun i ↦ hlt W_max i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  have hχ_right : ∀ z₁, ψ 1 (χ z₁) = z₁ := fun z₁ ↦ by
    have hlt : ∀ W : ℕ, ∀ i, w i < W → ψ_upTo W 1 (χ z₁) i = z₁ i := fun W ↦ by
      induction W with
      | zero => intro i hi; omega
      | succ W ih =>
        intro i hi; by_cases hiW : w i = W
        · have hW_le : W < W_max := hiW ▸ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
          have hχ_eq_block : (fun j : {j : Fin N // w j = W} ↦ χ z₁ j.1) =
              Ψ_W W 1 (fun j ↦ z₁ j.1) -
                ∫ u in (0 : ℝ)..1, Ψ_W W u (R_fun W u (ψ_upTo W u (χ_upTo W z₁))) := by
            ext j; dsimp only [χ]
            rw [hχ_stable (W + 1) W_max (hiW ▸ hW_le) z₁ j.1 (j.2.symm ▸ Nat.lt_succ_self W)]
            change (if h : w j.1 = W then _ else _) = _; rw [dite_eq_left j.2]
          have hInt : (∫ u in (0 : ℝ)..1, Ψ_W W u (R_fun W u (ψ_upTo W u (χ z₁)))) =
              ∫ u in (0 : ℝ)..1, Ψ_W W u (R_fun W u (ψ_upTo W u (χ_upTo W z₁))) :=
            intervalIntegral.integral_congr fun u _ ↦ congrArg (Ψ_W W u) (by
              ext m; refine eval_evalTime_congr_of_lt (hR_vars m.1) u fun k hk ↦ ?_
              refine hψ_congr W u _ _ (fun r hr ↦ ?_) k (m.2.symm ▸ hk)
              dsimp only [χ]; exact hχ_stable W W_max hW_le.le z₁ r hr)
          change (if h : w i = W then _ else _) = z₁ i
          rw [dite_eq_left hiW, hχ_eq_block, hInt, sub_add_cancel,
            ← mul_apply_eq_comp, hΦΨ, one_apply_eq_self]
        · change (if h : w i = W then _ else ψ_upTo W 1 (χ z₁) i) = z₁ i
          rw [dite_eq_right hiW]; exact ih i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hiW)
    exact funext fun i ↦ hlt W_max i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  let ψ_diffeo : (Fin N → ℂ) ≃ₘ⟮𝓘(ℝ, Fin N → ℂ), 𝓘(ℝ, Fin N → ℂ)⟯ (Fin N → ℂ) :=
    { toFun := ψ 1, invFun := χ, left_inv := hχ_left, right_inv := hχ_right
      contMDiff_toFun := (contDiff_pi.mpr fun i ↦ by
        simpa [ψ, hP_max 1 _ i] using
          (AnalyticOnNhd.eval_mvPolynomial (evalTime 1 (P_max i))).contDiff.restrict_scalars ℝ
        ).contMDiff
      contMDiff_invFun := (contDiff_pi.mpr fun i ↦ by
        simpa [χ, hQ_max _ i] using
          (AnalyticOnNhd.eval_mvPolynomial (Q_max i)).contDiff.restrict_scalars ℝ).contMDiff }
  have hψ_zero : ∀ z₀, ψ 0 z₀ = z₀ := fun z₀ ↦ by
    ext i; rw [hψ_coord (w i) 0 z₀ ⟨i, rfl⟩]; dsimp only [Φ_W]
    rw [TauCeti.dysonSeriesLeft_zero, intervalIntegral.integral_same, add_zero]; rfl
  have hψ_deriv : ∀ z₀ s, HasDerivAt (fun t ↦ ψ t z₀)
      (fun m ↦ eval (ψ s z₀) (evalTime s (V_poly m))) s := fun z₀ s ↦ by
    rw [hasDerivAt_pi]; intro m; let W := w m; obtain ⟨P, hP⟩ := hψ_poly W
    have hR_cont : Continuous fun u ↦ Ψ_W W u (R_fun W u (ψ_upTo W u z₀)) :=
      (hΨ_cont W).clm_apply (continuous_pi fun j ↦ by
        have heq : (fun u ↦ eval (ψ_upTo W u z₀) (evalTime u (R_poly j.1))) =
            fun u ↦ eval z₀ (evalTime u (eval₂ C P (R_poly j.1))) := funext fun u ↦ by
          rw [show ψ_upTo W u z₀ = fun k ↦ eval z₀ (evalTime u (P k)) from funext (hP u z₀)]
          exact eval_evalTime_eval₂ P (R_poly j.1) u z₀
        change Continuous fun u ↦ eval (ψ_upTo W u z₀) (evalTime u (R_poly j.1))
        rw [heq]; exact continuous_eval_evalTime _ z₀)
    let I_fun (t : ℝ) : {i : Fin N // w i = W} → ℂ := (fun j : {j : Fin N // w j = W} ↦ z₀ j.1) +
      ∫ u in (0 : ℝ)..t, Ψ_W W u (R_fun W u (ψ_upTo W u z₀))
    have hI_deriv : HasDerivAt I_fun (Ψ_W W s (R_fun W s (ψ_upTo W s z₀))) s :=
      (intervalIntegral.integral_hasDerivAt_right (hR_cont.intervalIntegrable 0 s)
        (hR_cont.stronglyMeasurableAtFilter _ _) hR_cont.continuousAt).const_add _
    let R_scl : (({i : Fin N // w i = W} → ℂ) →L[ℂ] ({i : Fin N // w i = W} → ℂ)) →L[ℝ]
        (({i : Fin N // w i = W} → ℂ) →L[ℝ] ({i : Fin N // w i = W} → ℂ)) :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ
        ({i : Fin N // w i = W} → ℂ) ({i : Fin N // w i = W} → ℂ) ℝ ℝ).toContinuousLinearMap
    have hflow_deriv := (R_scl.hasFDerivAt.comp_hasDerivAt s
      (TauCeti.hasDerivAt_dysonSeriesLeft (hA_cont W) s)).clm_apply hI_deriv
    have hcoord_deriv : HasDerivAt (fun t ↦ ψ t z₀ m)
        ((A_op W s (Φ_W W s (I_fun s)) + Φ_W W s (Ψ_W W s (R_fun W s (ψ_upTo W s z₀)))) ⟨m, rfl⟩)
        s :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) ⟨m, rfl⟩).hasFDerivAt.comp_hasDerivAt s
        hflow_deriv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
          hψ_coord W t z₀ ⟨m, rfl⟩)
    refine hcoord_deriv.congr_deriv ?_
    have hR_eq : R_fun W s (ψ_upTo W s z₀) = R_fun W s (ψ s z₀) := by
      ext j; refine eval_evalTime_congr_of_lt (hR_vars j.1) s fun r hr ↦ ?_
      exact (hψ_stable W W_max (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ m))).le
        s z₀ r (j.2.symm ▸ hr)).symm
    have hΦΨ_eq : Φ_W W s (Ψ_W W s (R_fun W s (ψ_upTo W s z₀))) = R_fun W s (ψ s z₀) := by
      rw [← mul_apply_eq_comp, hΦΨ, one_apply_eq_self, hR_eq]
    rw [Pi.add_apply, hΦΨ_eq, hA_apply]
    have hA_eq : (∑ j : {j : Fin N // w j = W}, A_entry m j.1 s * Φ_W W s (I_fun s) j) =
        ∑ j : Fin N, A_entry m j s * ψ s z₀ j := by
      rw [sum_subtype_eq_sum_dite (fun j ↦ w j = W)
        (fun j hj ↦ A_entry m j s * Φ_W W s (I_fun s) ⟨j, hj⟩)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : w j = W
        · rw [dite_eq_left hj, hψ_coord W s z₀ ⟨j, hj⟩]
        · rw [dite_eq_right hj, hA_zero m j hj, ContinuousMap.zero_apply, zero_mul]
    rw [hA_eq]
    have hV_m := congrArg (fun P ↦ eval (ψ s z₀) (evalTime s P)) (hV_split m)
    simp only [evalTime, map_add, map_sum, map_mul, map_C, map_X, eval_C, eval_X] at hV_m
    exact hV_m.symm
  have hconst_eval : ∀ z₀ : Fin N → ℂ, eval (ψ 1 z₀) g = eval z₀ f := fun z₀ ↦ by
    have heq : (fun t ↦ eval (ψ t z₀) (evalTime t F_C)) =
        fun t ↦ (1 - γ t) * eval (ψ t z₀) f + γ t * eval (ψ t z₀) g := funext fun t ↦ by
      dsimp only [F_C]; rw [map_add, map_mul, map_mul, evalTime_liftC, evalTime_liftC]
      simp only [evalTime, eval_add, eval_mul, map_sub, map_one, map_C, eval_C]
      change (evalC t (1 : C(ℝ, ℂ)) - evalC t γ) * eval (ψ t z₀) f +
        evalC t γ * eval (ψ t z₀) g = _
      rfl
    have hderiv_zero : ∀ s : ℝ, HasDerivAt (fun t ↦ eval (ψ t z₀) (evalTime t F_C)) 0 s :=
      fun s ↦ by
        have hf' :=
          ((f.hasFDerivAt_eval (ψ s z₀)).restrictScalars ℝ).comp_hasDerivAt s (hψ_deriv z₀ s)
        change HasDerivAt (fun t ↦ eval (ψ t z₀) f) _ s at hf'
        have hf_d : HasDerivAt (fun t ↦ eval (ψ t z₀) f)
            (∑ m : Fin N, eval (ψ s z₀) (pderiv m f) * eval (ψ s z₀) (evalTime s (V_poly m))) s :=
          hf'.congr_deriv (by simp [ContinuousLinearMap.proj_apply, smul_eq_mul])
        have hg' :=
          ((g.hasFDerivAt_eval (ψ s z₀)).restrictScalars ℝ).comp_hasDerivAt s (hψ_deriv z₀ s)
        change HasDerivAt (fun t ↦ eval (ψ t z₀) g) _ s at hg'
        have hg_d : HasDerivAt (fun t ↦ eval (ψ t z₀) g)
            (∑ m : Fin N, eval (ψ s z₀) (pderiv m g) * eval (ψ s z₀) (evalTime s (V_poly m))) s :=
          hg'.congr_deriv (by simp [ContinuousLinearMap.proj_apply, smul_eq_mul])
        have htot := (((hγ_deriv s).const_sub 1).mul hf_d).add ((hγ_deriv s).mul hg_d)
        rw [show ((fun t ↦ 1 - γ t) * fun t ↦ eval (ψ t z₀) f) + γ * (fun t ↦ eval (ψ t z₀) g) =
            fun t ↦ eval (ψ t z₀) (evalTime t F_C) from heq.symm] at htot
        refine htot.congr_deriv ?_
        have hFC_s : ∀ m, evalTime s (pderiv m F_C) =
            C (1 - γ s) * pderiv m f + C (γ s) * pderiv m g := fun m ↦ by
          dsimp only [F_C]
          rw [map_add, pderiv_C_mul, pderiv_C_mul, map_add, map_mul, map_mul,
            show pderiv m (liftC f) = liftC (pderiv m f) from pderiv_map,
            show pderiv m (liftC g) = liftC (pderiv m g) from pderiv_map,
            evalTime_liftC, evalTime_liftC]
          dsimp only [evalTime]; rw [map_C, map_C]; rfl
        have hM_eval := congrArg (fun P ↦ eval (ψ s z₀) (evalTime s P)) hMaster
        change eval (ψ s z₀) (evalTime s (∑ m, V_poly m * pderiv m F_C)) =
          eval (ψ s z₀) (evalTime s (C (-γ') * (liftC g - liftC f))) at hM_eval
        rw [map_sum, map_sum, map_mul, map_sub, evalTime_liftC, evalTime_liftC] at hM_eval
        simp only [map_mul, hFC_s, eval_add, eval_C] at hM_eval
        have hC_neg : eval (ψ s z₀) (evalTime s (C (-γ'))) = -(γ' s) := by
          simp only [evalTime, map_C, map_neg, eval_C]; rfl
        rw [map_sub, hC_neg] at hM_eval
        simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ (1 - γ s), mul_left_comm _ (γ s),
          ← Finset.mul_sum, mul_comm (eval (ψ s z₀) (evalTime s (V_poly _)))] at hM_eval
        linear_combination hM_eval
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv_zero s).differentiableAt)
      (fun s ↦ (hderiv_zero s).deriv) 1 0
    have h1 : eval (ψ 1 z₀) (evalTime 1 F_C) = eval (ψ 1 z₀) g := by rw [congrFun heq 1, hγ1]; ring
    have h0 : eval (ψ 0 z₀) (evalTime 0 F_C) = eval z₀ f := by
      rw [congrFun heq 0, hγ0, hψ_zero]; ring
    rw [← h1, ← h0, hconst]
  exact IsRightEquivalent.symm ⟨ψ_diffeo, hconst_eval⟩

/-- **Ahmed's Theorem on right equivalence**: if two weighted-homogeneous polynomials
$f, g \in \mathbb{C}[z_0, \dots, z_{N-1}]$ of common positive degree $d > 0$ with positive integer
weights $w_i > 0$ have equal Jacobian ideals $J_f = J_g$, then $f$ and $g$ are right equivalent. -/
theorem isRightEquivalent_of_jacobianIdeal_eq {N : ℕ} {w : Fin N → ℕ} (hw : ∀ i, 0 < w i)
    {d : ℕ} (hd : 0 < d) {f g : MvPolynomial (Fin N) ℂ}
    (hf : f.IsWeightedHomogeneous w d) (hg : g.IsWeightedHomogeneous w d)
    (hJ : jacobianIdeal f = jacobianIdeal g) : IsRightEquivalent f g := by
  classical
  obtain ⟨M, q, γ, γ', K, hγ0, hγ1, hγ_deriv, hM_zero, hq_zero, hq_hom, hderiv_g, hK_zero, hKL⟩ :=
    exists_homotopy_block_data hw hf hg hJ
  let W_max := Finset.univ.sup w + 1
  let F_C : MvPolynomial (Fin N) C(ℝ, ℂ) := C (1 - γ) * liftC f + C γ * liftC g
  have hU := backSubstU_spec hq_zero hq_hom hderiv_g hK_zero hKL W_max
  let U := backSubstU w q γ K W_max
  have hU_zero : ∀ j m, w m < w j → U j m = 0 := fun j m hm ↦ hU.1 j m (by simp [W_max]) hm
  have hU_hom : ∀ j m, w j ≤ w m → (U j m).IsWeightedHomogeneous w (w m - w j) :=
    fun j m hm ↦ hU.2.1 j m (by simp [W_max]) hm
  have hU_exp : ∀ j, liftC (pderiv j f) = ∑ m, U j m * pderiv m F_C :=
    fun j ↦ hU.2.2 j (by simp [W_max])
  let W_poly (j m : Fin N) : MvPolynomial (Fin N) C(ℝ, ℂ) :=
    (∑ k : Fin N, C (constC (M j k - if j = k then 1 else 0)) * U k m) +
      ∑ l : Fin N, liftC (q j l) * U l m
  have hW_zero : ∀ j m, w m < w j → W_poly j m = 0 := fun j m hm ↦ by
    have h1 : ∑ k, C (constC (M j k - if j = k then 1 else 0)) * U k m = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hkj : w k = w j
        · rw [hU_zero k m (hkj.symm ▸ hm), mul_zero]
        · have hne : j ≠ k := fun h ↦ hkj (congrArg w h).symm; simp [hM_zero j k hkj, hne]
    have h2 : ∑ l, liftC (q j l) * U l m = 0 := Finset.sum_eq_zero fun l _ ↦ by
      by_cases hjl : w j < w l
      · rw [hU_zero l m (lt_trans hm hjl), mul_zero]
      · rw [hq_zero j l hjl, map_zero, zero_mul]
    rw [show W_poly j m = _ + _ from rfl, h1, h2, add_zero]
  have hW_hom : ∀ j m, w j ≤ w m → (W_poly j m).IsWeightedHomogeneous w (w m - w j) :=
    fun j m hm ↦ IsWeightedHomogeneous.add (IsWeightedHomogeneous.sum _ _ _ fun k _ ↦ by
      by_cases hkj : w k = w j
      · have hprod := (isWeightedHomogeneous_C w (constC (M j k - if j = k then 1 else 0))).mul
          (hU_hom k m (hkj.symm ▸ hm))
        rwa [zero_add, hkj] at hprod
      · have hne : j ≠ k := fun h ↦ hkj (congrArg w h).symm
        simp [hM_zero j k hkj, hne, isWeightedHomogeneous_zero])
      (IsWeightedHomogeneous.sum _ _ _ fun l _ ↦ by
        by_cases hjl : w j < w l
        · by_cases hlm : w l ≤ w m
          · have hprod := (liftC_isWeightedHomogeneous (hq_hom j l hjl)).mul (hU_hom l m hlm)
            rwa [add_comm, Nat.sub_add_sub_cancel hlm hjl.le] at hprod
          · rw [hU_zero l m (Nat.lt_of_not_ge hlm), mul_zero]
            exact isWeightedHomogeneous_zero _ w _
        · rw [hq_zero j l hjl, map_zero, zero_mul]; exact isWeightedHomogeneous_zero _ w _)
  have hW_exp : ∀ j, liftC (pderiv j g - pderiv j f) = ∑ m : Fin N, W_poly j m * pderiv m F_C := by
    intro j
    have hdiff : pderiv j g - pderiv j f =
        (∑ k, (M j k - if j = k then 1 else 0) • pderiv k f) + ∑ l, q j l * pderiv l f := by
      rw [hderiv_g j, add_sub_right_comm]; congr 1
      have hsingle : pderiv j f = ∑ k : Fin N, (if j = k then (1 : ℂ) else 0) • pderiv k f := by
        simp [ite_smul]
      conv_lhs => rw [← sub_add_cancel (∑ k : Fin N, M j k • pderiv k f) (pderiv j f)]
      rw [hsingle, ← Finset.sum_sub_distrib]; simp_rw [sub_smul]; abel
    rw [hdiff, map_add, map_sum, map_sum]
    have hterm1 : (∑ k, liftC ((M j k - if j = k then 1 else 0) • pderiv k f)) =
        ∑ m, (∑ k, C (constC (M j k - if j = k then 1 else 0)) * U k m) * pderiv m F_C := by
      have hk : ∀ k, liftC ((M j k - if j = k then 1 else 0) • pderiv k f) =
          C (constC (M j k - if j = k then 1 else 0)) * ∑ m, U k m * pderiv m F_C :=
        fun k ↦ by rw [smul_eq_C_mul, map_mul, liftC, map_C, ← hU_exp k]; rfl
      simp_rw [hk, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm2 : (∑ l, liftC (q j l * pderiv l f)) =
        ∑ m, (∑ l, liftC (q j l) * U l m) * pderiv m F_C := by
      have hl : ∀ l, liftC (q j l * pderiv l f) = liftC (q j l) * ∑ m, U l m * pderiv m F_C :=
        fun l ↦ by rw [map_mul, hU_exp l]
      simp_rw [hl, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hterm1, hterm2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← add_mul]
  let α_C : C(ℝ, ℂ) := constC (-(d : ℂ)⁻¹) * γ'
  let V_poly (m : Fin N) := C α_C * ∑ j : Fin N, C (constC (w j : ℂ)) * X j * W_poly j m
  have hMaster : ∑ m : Fin N, V_poly m * pderiv m F_C = C (-γ') * (liftC g - liftC f) := by
    have hswap : ∑ m, V_poly m * pderiv m F_C =
        C α_C * ∑ j, C (constC (w j : ℂ)) * X j * ∑ m, W_poly j m * pderiv m F_C := by
      simp_rw [V_poly, mul_assoc, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hswap]; simp_rw [← hW_exp]
    have heuler : ∀ p : MvPolynomial (Fin N) ℂ, p.IsWeightedHomogeneous w d →
        ∑ j : Fin N, (C (w j : ℂ) * X j) * pderiv j p = C (d : ℂ) * p :=
      fun p hp ↦ by simpa [nsmul_eq_mul, mul_assoc] using hp.sum_weight_X_mul_pderiv
    have hsum_euler : (∑ j : Fin N, C (constC (w j : ℂ)) * X j * liftC (pderiv j g - pderiv j f)) =
        C (constC (d : ℂ)) * (liftC g - liftC f) := by
      have hlhs : (∑ j : Fin N, C (constC (w j : ℂ)) * X j * liftC (pderiv j g - pderiv j f)) =
          liftC ((∑ j, (C (w j : ℂ) * X j) * pderiv j g) -
            ∑ j, (C (w j : ℂ) * X j) * pderiv j f) := by
        rw [map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [map_sub, map_mul, liftC, map_C, map_X, mul_sub]
      rw [hlhs, heuler g hg, heuler f hf, ← mul_sub, map_mul, map_sub, liftC, map_C]
    rw [hsum_euler, ← mul_assoc, ← map_mul]
    refine congrArg (· * (liftC g - liftC f)) (congrArg C (ContinuousMap.ext fun s ↦ ?_))
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    change (-(d : ℂ)⁻¹ * γ' s) * (d : ℂ) = -(γ' s); field_simp [hd_ne]
  let A_entry (m j : Fin N) :=
    if w j = w m then α_C * constC (w j : ℂ) * (W_poly j m).coeff 0 else 0
  let R_poly (m : Fin N) :=
    C α_C * ∑ j, if w j < w m then C (constC (w j : ℂ)) * X j * W_poly j m else 0
  have hV_split : ∀ m : Fin N, V_poly m = (∑ j : Fin N, C (A_entry m j) * X j) + R_poly m := by
    intro m; dsimp only [V_poly, R_poly]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy (w j) (w m) with hlt | heq | hgt
    · rw [ite_eq_left hlt]; simp [A_entry, hlt.ne]
    · rw [ite_eq_right (not_lt.mpr heq.symm.le), mul_zero, add_zero]
      have hW_cst := isWeightedHomogeneous_zero_eq_C hw (by simpa [heq] using hW_hom j m heq.le)
      conv_lhs => rw [hW_cst]
      simp only [A_entry, ite_eq_left heq, map_mul, α_C]; ring
    · simp [hW_zero j m hgt, A_entry, hgt.ne']
  have hR_vars : ∀ m : Fin N, ∀ e ∈ (R_poly m).support, ∀ r : Fin N, e r ≠ 0 → w r < w m := by
    intro m e he r hr; dsimp only [R_poly] at he; rw [Finset.mul_sum] at he
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (support_sum he)
    by_cases hjm : w j < w m
    · rw [ite_eq_left hjm] at hj
      have hj' : e ∈ (C (α_C * constC (w j : ℂ)) * (X j * W_poly j m)).support := by
        convert hj using 2; rw [map_mul]; ring
      rw [mem_support_iff, coeff_C_mul] at hj'
      exact prod_X_mul_eq_subst_var_lt hw hjm (hW_hom j m hjm.le)
        (mem_support_iff.mpr (right_ne_zero_of_mul hj')) hr
    · rw [ite_eq_right hjm, mul_zero, support_zero] at hj; exact absurd hj (Finset.notMem_empty e)
  exact exists_flow_diffeo_of_poly_system γ γ' hγ0 hγ1 hγ_deriv V_poly R_poly A_entry
    hMaster hV_split (fun m j hj ↦ by simp [A_entry, hj]) hR_vars

/-- Euclidean-space version of Ahmed's theorem: under identical Jacobian ideals for weighted
homogeneous polynomials of common positive degree and positive weights, there exists a smooth
real diffeomorphism of `EuclideanSpace ℂ (Fin N)` sending $f$ to $g$. -/
theorem isRightEquivalent_of_jacobianIdeal_eq_euclideanSpace {N : ℕ} {w : Fin N → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} (hd : 0 < d) {f g : MvPolynomial (Fin N) ℂ}
    (hf : f.IsWeightedHomogeneous w d) (hg : g.IsWeightedHomogeneous w d)
    (hJ : jacobianIdeal f = jacobianIdeal g) :
    ∃ ψ : EuclideanSpace ℂ (Fin N) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℂ (Fin N)),
        𝓘(ℝ, EuclideanSpace ℂ (Fin N))⟯ EuclideanSpace ℂ (Fin N),
      ∀ z, eval (ψ z) f = eval z g :=
  (isRightEquivalent_iff_euclideanSpace f g).mp
    (isRightEquivalent_of_jacobianIdeal_eq hw hd hf hg hJ)

end HomotopyAndFlow

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma mem_jacobianIdeal_of_pderiv_eq_C_mul {N : ℕ} (f q : MvPolynomial (Fin N) ℂ)
    (i : Fin N) (c : ℂ) (hc : c ≠ 0) (hp : pderiv i f = C c * q) : q ∈ jacobianIdeal f := by
  have hmem := RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := ℂ)) f i
  rw [hp] at hmem; have hmul := Ideal.mul_mem_left _ (C c⁻¹) hmem
  rwa [show C c⁻¹ * (C c * q) = q by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]] at hmul

private lemma span_X_sq_X_eq {f : MvPolynomial (Fin 2) ℂ} {c₀ c₁ : ℂ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hp₀ : pderiv (0 : Fin 2) f = C c₀ * X 0 ^ 2) (hp₁ : pderiv (1 : Fin 2) f = C c₁ * X 1) :
    jacobianIdeal f = Ideal.span {X 0 ^ 2, X 1} := by
  refine le_antisymm (RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ ?_) (Ideal.span_le.mpr ?_)
  · fin_cases i
    · change pderiv 0 f ∈ _; rw [hp₀]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · change pderiv 1 f ∈ _; rw [hp₁]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rintro p (rfl | rfl)
    · exact mem_jacobianIdeal_of_pderiv_eq_C_mul f (X 0 ^ 2) 0 c₀ hc₀ hp₀
    · exact mem_jacobianIdeal_of_pderiv_eq_C_mul f (X 1) 1 c₁ hc₁ hp₁

/-- **Positive cusp non-vacuity witness**: $f = X_0^3 + X_1^2$ and $g = 2 X_0^3 + 3 X_1^2$ are
weighted homogeneous of degree $6$ for weights $(2, 3)$, share the Jacobian ideal $(X_0^2, X_1)$,
and are therefore right equivalent. -/
theorem cusp_jacobianIdeal_rightEquivalent_witness :
    let f : MvPolynomial (Fin 2) ℂ := X 0 ^ 3 + X 1 ^ 2
    let g : MvPolynomial (Fin 2) ℂ := 2 * X 0 ^ 3 + 3 * X 1 ^ 2
    jacobianIdeal f = jacobianIdeal g ∧ IsRightEquivalent f g := by
  intro f g
  let w : Fin 2 → ℕ := ![2, 3]
  have hw : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> decide
  have hf : f.IsWeightedHomogeneous w 6 :=
    ((isWeightedHomogeneous_X ℂ w 0).pow 3).add ((isWeightedHomogeneous_X ℂ w 1).pow 2)
  have hg : g.IsWeightedHomogeneous w 6 := IsWeightedHomogeneous.add
    (by rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from rfl]
        exact (isWeightedHomogeneous_C w 2).mul ((isWeightedHomogeneous_X ℂ w 0).pow 3))
    (by rw [show (3 : MvPolynomial (Fin 2) ℂ) = C 3 from rfl]
        exact (isWeightedHomogeneous_C w 3).mul ((isWeightedHomogeneous_X ℂ w 1).pow 2))
  have hp0f : pderiv (0 : Fin 2) f = C (3 : ℂ) * X 0 ^ 2 := by simp [f, pderiv_X]; rfl
  have hp1f : pderiv (1 : Fin 2) f = C (2 : ℂ) * X 1 := by simp [f, pderiv_X]; rfl
  have hp0g : pderiv (0 : Fin 2) g = C (6 : ℂ) * X 0 ^ 2 := by
    rw [show g = C 2 * X 0 ^ 3 + C 3 * X 1 ^ 2 from rfl]
    simp only [map_add, pderiv_C_mul, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero, Nat.cast_ofNat]
    rw [← mul_assoc, show (3 : MvPolynomial (Fin 2) ℂ) = C 3 from rfl, ← map_mul]; norm_num
  have hp1g : pderiv (1 : Fin 2) g = C (6 : ℂ) * X 1 := by
    rw [show g = C 2 * X 0 ^ 3 + C 3 * X 1 ^ 2 from rfl]
    simp only [map_add, pderiv_C_mul, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, zero_add, Nat.cast_ofNat]
    rw [← mul_assoc, show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from rfl, ← map_mul, pow_one]; norm_num
  have hJf := span_X_sq_X_eq (by norm_num) (by norm_num) hp0f hp1f
  have hJg := span_X_sq_X_eq (by norm_num) (by norm_num) hp0g hp1g
  exact ⟨hJf.trans hJg.symm, isRightEquivalent_of_jacobianIdeal_eq hw (by decide) hf hg
    (hJf.trans hJg.symm)⟩

/-- **Sharpness witness at degree $d = 0$**: the constant polynomials $f = 1$ and $g = 2$ are
weighted homogeneous of degree $0$ for positive weights $(2, 3)$ and satisfy
`jacobianIdeal f = jacobianIdeal g = ⊥`, yet are not right equivalent. -/
theorem degree_zero_not_isRightEquivalent_witness :
    let f : MvPolynomial (Fin 2) ℂ := 1
    let g : MvPolynomial (Fin 2) ℂ := 2
    let w : Fin 2 → ℕ := ![2, 3]
    f.IsWeightedHomogeneous w 0 ∧ g.IsWeightedHomogeneous w 0 ∧
      jacobianIdeal f = ⊥ ∧ jacobianIdeal g = ⊥ ∧ ¬ IsRightEquivalent f g := by
  intro f g w
  refine ⟨isWeightedHomogeneous_one ℂ w,
    by rw [show g = C (2 : ℂ) from rfl]; exact isWeightedHomogeneous_C w 2,
    RingTheory.jacobianIdeal_algebraMap _ 1, RingTheory.jacobianIdeal_algebraMap _ 2, ?_⟩
  rintro ⟨ψ, hψ⟩; have h0 := hψ 0
  rw [show g = C (2 : ℂ) from rfl, eval_C] at h0; simp [f] at h0

end Witnesses

end MvPolynomial
