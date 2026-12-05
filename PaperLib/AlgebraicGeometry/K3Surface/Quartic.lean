/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Geometry.Hodge.Dimension

import TauCeti.RingTheory.Smooth.Hypersurface

/-!
# Affine Fermat Quartic K3 Charts and Combinatorial K3 Hodge Diamond Invariants

This module develops, under standard Lean axioms, two foundational ingredients for K3 surfaces:

1. **The homogeneous Fermat quartic polynomial and affine chart Jacobian smoothness**
   (`fermatQuarticHomogPoly`, `fermatQuarticChartPoly`, `fermatQuarticChartRing`,
   `fermatQuarticChartScheme`, `fermatQuarticChartToSpec`):
   over any commutative ring `R`, we define the homogeneous Fermat quartic polynomial
   `F₄ = X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴ ∈ R[X₀, X₁, X₂, X₃]` and the dehomogenized affine chart
   polynomial `f₄ = 1 + Y₀⁴ + Y₁⁴ + Y₂⁴ ∈ R[Y₀, Y₁, Y₂]`, prove degree-`4` homogeneity and exact
   partial derivative formulas `∂F₄/∂Xᵢ = 4 Xᵢ³` and `∂f₄/∂Yⱼ = 4 Yⱼ³`, establish the Euler
   Jacobian identity `f₄ - ∑ⱼ (u Yⱼ) ∂f₄/∂Yⱼ = 1` whenever `4` has an inverse `u` in `R`, and
   deduce via `MvPolynomial.locally_isStandardSmoothOfRelativeDimension_quotient` that the affine
   Fermat quartic chart `fermatQuarticChartScheme R ⟶ Spec R` is smooth of relative dimension `2`
   whenever `IsUnit (4 : R)` (with vanishing partial derivatives when `(2 : R) = 0`). Only the
   affine chart `fermatQuarticChartScheme` is constructed as a scheme here, rather than the global
   projective hypersurface in `ℙ³`.
2. **Combinatorial weight-`2` K3 Hodge type, K3 Hodge diamond, and Noether's formula**
   (`k3HodgeNumbers`, `k3HodgeType`, `k3HodgeDiamond`, `k3BettiNumber`, `k3HolomorphicEulerChar`,
   `k3TopologicalEulerChar`, `k3HirzebruchSignature`):
   we construct the canonical combinatorial weight-`2` `TauCeti.Hodge.HodgeType` with
   `h^{2,0} = h^{0,2} = 1` and `h^{1,1} = 20`, prove support effectivity
   (`isEffective_k3HodgeType_apply`) and total rank `22`, define the combinatorial K3 Hodge diamond
   `h^{p,q}` (rather than sheaf or singular cohomology of a K3 scheme), prove Hodge conjugation
   symmetry `h^{p,q} = h^{q,p}` and Serre duality `h^{p,q} = h^{2-p, 2-q}`, and verify the Betti
   numbers `b₀ = b₄ = 1`, `b₁ = b₃ = 0`, `b₂ = 22`, holomorphic Euler characteristic `χ = 2`,
   topological Euler characteristic `e = 24`, Hirzebruch signature `τ = -16`, and the numerical
   Noether and Thom–Hirzebruch relations `12 χ = e` and `3 τ = -2 e`.

## Main declarations

- `PaperLib.AlgebraicGeometry.fermatQuarticHomogPoly`,
  `PaperLib.AlgebraicGeometry.isHomogeneous_fermatQuarticHomogPoly`,
  `PaperLib.AlgebraicGeometry.pderiv_fermatQuarticHomogPoly`,
  `PaperLib.AlgebraicGeometry.fermatQuarticChartPoly`,
  `PaperLib.AlgebraicGeometry.pderiv_fermatQuarticChartPoly`,
  `PaperLib.AlgebraicGeometry.span_insert_pderiv_fermatQuarticChartPoly_eq_top`,
  `PaperLib.AlgebraicGeometry.fermatQuarticChartScheme`,
  `PaperLib.AlgebraicGeometry.fermatQuarticChartToSpec`,
  `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_fermatQuarticChartToSpec`.
- `PaperLib.AlgebraicGeometry.k3HodgeNumbers`,
  `PaperLib.AlgebraicGeometry.k3HodgeType`,
  `PaperLib.AlgebraicGeometry.isEffective_k3HodgeType_apply`,
  `PaperLib.AlgebraicGeometry.finsum_k3HodgeNumbers`,
  `PaperLib.AlgebraicGeometry.k3HodgeDiamond`,
  `PaperLib.AlgebraicGeometry.k3HodgeDiamond_symm`,
  `PaperLib.AlgebraicGeometry.k3HodgeDiamond_serre_duality`,
  `PaperLib.AlgebraicGeometry.k3BettiNumber`,
  `PaperLib.AlgebraicGeometry.k3HolomorphicEulerChar`,
  `PaperLib.AlgebraicGeometry.k3TopologicalEulerChar`,
  `PaperLib.AlgebraicGeometry.k3HirzebruchSignature`,
  `PaperLib.AlgebraicGeometry.k3_noether_formula`.

## References

- D. Huybrechts, *Lectures on K3 Surfaces*, Cambridge Univ. Press, 2016,
  DOI `10.1017/cbo9781316594193`.
- W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, *Compact Complex Surfaces*, 2nd ed.,
  Springer-Verlag, 2004, DOI `10.1007/978-3-642-57739-0`.
- B. Saint-Donat, *Projective Models of K-3 Surfaces*, Amer. J. Math. **96** (1974), 602–639,
  DOI `10.2307/2373709`.
-/

public section

open CategoryTheory
open _root_.AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry

section FermatQuarticHypersurface

variable (R : Type u) [CommRing R]

/-- The homogeneous Fermat quartic polynomial `X₀⁴ + X₁⁴ + X₂⁴ + X₃⁴ ∈ R[X₀, X₁, X₂, X₃]`. -/
@[expose] noncomputable def fermatQuarticHomogPoly : MvPolynomial (Fin 4) R :=
  ∑ i : Fin 4, (MvPolynomial.X i) ^ 4

/-- Unfolding formula for `fermatQuarticHomogPoly R`. -/
theorem fermatQuarticHomogPoly_def :
    fermatQuarticHomogPoly R = ∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) R) ^ 4 :=
  rfl

/-- Explicit four-term expansion of `fermatQuarticHomogPoly R`. -/
theorem fermatQuarticHomogPoly_eq :
    fermatQuarticHomogPoly R =
      (MvPolynomial.X 0) ^ 4 + (MvPolynomial.X 1) ^ 4 +
        (MvPolynomial.X 2) ^ 4 + (MvPolynomial.X 3) ^ 4 := by
  rw [fermatQuarticHomogPoly_def, Fin.sum_univ_four]

/-- The homogeneous Fermat quartic polynomial is homogeneous of degree `4`. -/
theorem isHomogeneous_fermatQuarticHomogPoly :
    (fermatQuarticHomogPoly R).IsHomogeneous 4 := by
  rw [fermatQuarticHomogPoly_def]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
    (MvPolynomial.isHomogeneous_X R i).pow 4

/-- The `i`-th partial derivative of the homogeneous Fermat quartic polynomial is `4 Xᵢ³`. -/
@[simp, grind =]
theorem pderiv_fermatQuarticHomogPoly (i : Fin 4) :
    MvPolynomial.pderiv i (fermatQuarticHomogPoly R) = 4 * (MvPolynomial.X i) ^ 3 := by
  classical
  rw [fermatQuarticHomogPoly_def, map_sum]
  have hterm (j : Fin 4) :
      MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial (Fin 4) R) ^ 4) =
        if j = i then 4 * (MvPolynomial.X i) ^ 3 else 0 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    split_ifs with hji
    · subst hji
      simp
    · simp [Pi.single_eq_of_ne hji]
  simp_rw [hterm]
  simp

/-- The dehomogenized affine Fermat quartic chart polynomial
`f₄(Y₀, Y₁, Y₂) = 1 + Y₀⁴ + Y₁⁴ + Y₂⁴ ∈ R[Y₀, Y₁, Y₂]`. -/
@[expose] noncomputable def fermatQuarticChartPoly : MvPolynomial (Fin 3) R :=
  1 + ∑ j : Fin 3, (MvPolynomial.X j) ^ 4

/-- Unfolding formula for `fermatQuarticChartPoly R`. -/
theorem fermatQuarticChartPoly_def :
    fermatQuarticChartPoly R =
      1 + ∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) R) ^ 4 :=
  rfl

/-- Explicit expansion `1 + Y₀⁴ + Y₁⁴ + Y₂⁴` of `fermatQuarticChartPoly R`. -/
theorem fermatQuarticChartPoly_eq :
    fermatQuarticChartPoly R =
      1 + ((MvPolynomial.X 0) ^ 4 + (MvPolynomial.X 1) ^ 4 + (MvPolynomial.X 2) ^ 4) := by
  rw [fermatQuarticChartPoly_def, Fin.sum_univ_three]

/-- The `j`-th partial derivative of the affine Fermat quartic chart polynomial is `4 Yⱼ³`. -/
@[simp, grind =]
theorem pderiv_fermatQuarticChartPoly (j : Fin 3) :
    MvPolynomial.pderiv j (fermatQuarticChartPoly R) = 4 * (MvPolynomial.X j) ^ 3 := by
  classical
  rw [fermatQuarticChartPoly_def, map_add, MvPolynomial.pderiv_one, zero_add, map_sum]
  have hterm (k : Fin 3) :
      MvPolynomial.pderiv j ((MvPolynomial.X k : MvPolynomial (Fin 3) R) ^ 4) =
        if k = j then 4 * (MvPolynomial.X j) ^ 3 else 0 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    split_ifs with hkj
    · subst hkj
      simp
    · simp [Pi.single_eq_of_ne hkj]
  simp_rw [hterm]
  simp

/-- Polynomial Euler identity for the affine Fermat quartic chart: multiplying `f₄` by `4` and
subtracting `∑ⱼ Yⱼ (∂f₄/∂Yⱼ)` yields the constant `4`. -/
theorem four_mul_fermatQuarticChartPoly_sub_sum_pderiv :
    4 * fermatQuarticChartPoly R -
        ∑ j : Fin 3, MvPolynomial.X j * MvPolynomial.pderiv j (fermatQuarticChartPoly R) =
      4 := by
  simp_rw [pderiv_fermatQuarticChartPoly]
  rw [fermatQuarticChartPoly_eq, Fin.sum_univ_three]
  ring

/-- Whenever `u * 4 = 1` in `R`, subtracting `∑ⱼ (u • Yⱼ) (∂f₄/∂Yⱼ)` from `f₄` recovers `1`. -/
theorem fermatQuarticChartPoly_euler_sub {u : R} (hu : u * 4 = 1) :
    fermatQuarticChartPoly R -
        ∑ j : Fin 3,
          (MvPolynomial.C u * MvPolynomial.X j) *
            MvPolynomial.pderiv j (fermatQuarticChartPoly R) =
      1 := by
  simp_rw [pderiv_fermatQuarticChartPoly]
  rw [fermatQuarticChartPoly_eq, Fin.sum_univ_three]
  have hu4 : MvPolynomial.C u * (4 : MvPolynomial (Fin 3) R) = 1 := by
    have h4 : (4 : MvPolynomial (Fin 3) R) = MvPolynomial.C 4 := by
      simp [map_ofNat]
    rw [h4, ← map_mul, hu, map_one]
  have hring :
      (1 : MvPolynomial (Fin 3) R) +
          (MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4) -
        (MvPolynomial.C u * MvPolynomial.X 0 * (4 * MvPolynomial.X 0 ^ 3) +
          MvPolynomial.C u * MvPolynomial.X 1 * (4 * MvPolynomial.X 1 ^ 3) +
          MvPolynomial.C u * MvPolynomial.X 2 * (4 * MvPolynomial.X 2 ^ 3)) =
      1 + (1 - MvPolynomial.C u * 4) *
        (MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4) := by ring
  rw [hring, hu4, sub_self, zero_mul, add_zero]

/-- **Jacobian nondegeneracy of the Fermat quartic chart.** Whenever `4` is a unit in `R`
(for example over any field of characteristic `≠ 2`), the affine Fermat quartic polynomial `f₄`
and its three partial derivatives `∂f₄/∂Y₀, ∂f₄/∂Y₁, ∂f₄/∂Y₂` generate the unit ideal in
`R[Y₀, Y₁, Y₂]`. -/
theorem span_insert_pderiv_fermatQuarticChartPoly_eq_top (h4 : IsUnit (4 : R)) :
    Ideal.span
      (insert (fermatQuarticChartPoly R)
        (Set.range fun j : Fin 3 ↦ MvPolynomial.pderiv j (fermatQuarticChartPoly R))) = ⊤ := by
  rcases h4 with ⟨u, hu⟩
  have hu' : (↑u⁻¹ : R) * 4 = 1 := by
    rw [← hu]
    exact u.inv_val
  rw [Ideal.eq_top_iff_one, ← fermatQuarticChartPoly_euler_sub R hu']
  refine Ideal.sub_mem _ ?_ ?_
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ ?_
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

/-- In characteristic `2` (`(2 : R) = 0`), every partial derivative of the affine Fermat quartic
chart polynomial vanishes. -/
theorem pderiv_fermatQuarticChartPoly_eq_zero_of_two_eq_zero (h2 : (2 : R) = 0) (j : Fin 3) :
    MvPolynomial.pderiv j (fermatQuarticChartPoly R) = 0 := by
  rw [pderiv_fermatQuarticChartPoly]
  have h2' : (2 : MvPolynomial (Fin 3) R) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (R := R) (σ := Fin 3)) 2, h2, map_zero]
  have h4 : (4 : MvPolynomial (Fin 3) R) = 0 := by
    calc
      (4 : MvPolynomial (Fin 3) R) = 2 * 2 := by norm_num
      _ = 0 := by rw [h2', mul_zero]
  rw [h4, zero_mul]

/-- The coordinate ring `R[Y₀, Y₁, Y₂] ⧸ (1 + Y₀⁴ + Y₁⁴ + Y₂⁴)` of the affine Fermat quartic
chart over `R`. -/
abbrev fermatQuarticChartRing : Type u :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span {fermatQuarticChartPoly R}

/-- Whenever `4` is invertible in `R`, the affine Fermat quartic coordinate ring is locally
standard smooth of relative dimension `2` over `R`. -/
theorem locally_isStandardSmoothOfRelativeDimension_fermatQuarticChartRing (h4 : IsUnit (4 : R)) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)
      (algebraMap R (fermatQuarticChartRing R)) := by
  simpa using MvPolynomial.locally_isStandardSmoothOfRelativeDimension_quotient
    (fermatQuarticChartPoly R) (span_insert_pderiv_fermatQuarticChartPoly_eq_top R h4)

/-- The affine Fermat quartic chart scheme `Spec (R[Y₀, Y₁, Y₂] ⧸ (1 + Y₀⁴ + Y₁⁴ + Y₂⁴))`. -/
@[expose] noncomputable def fermatQuarticChartScheme : Scheme.{u} :=
  Spec (.of (fermatQuarticChartRing R))

/-- Unfolding formula for `fermatQuarticChartScheme R`. -/
theorem fermatQuarticChartScheme_def :
    fermatQuarticChartScheme R = Spec (.of (fermatQuarticChartRing R)) :=
  rfl

/-- Structure morphism `fermatQuarticChartScheme R ⟶ Spec R` of the affine Fermat quartic chart. -/
@[expose] noncomputable def fermatQuarticChartToSpec :
    fermatQuarticChartScheme R ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (fermatQuarticChartRing R)))

/-- Unfolding formula for `fermatQuarticChartToSpec R`. -/
theorem fermatQuarticChartToSpec_def :
    fermatQuarticChartToSpec R =
      Spec.map (CommRingCat.ofHom (algebraMap R (fermatQuarticChartRing R))) :=
  rfl

/-- **Smoothness of the affine Fermat quartic K3 chart.** Whenever `4` is invertible in `R`, the
affine Fermat quartic chart `fermatQuarticChartScheme R ⟶ Spec R` is smooth of relative dimension
`2` (and in particular smooth). -/
theorem smoothOfRelativeDimension_fermatQuarticChartToSpec (h4 : IsUnit (4 : R)) :
    SmoothOfRelativeDimension 2 (fermatQuarticChartToSpec R) := by
  change SmoothOfRelativeDimension 2
    (Spec.map (CommRingCat.ofHom (algebraMap R (fermatQuarticChartRing R))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
  exact locally_isStandardSmoothOfRelativeDimension_fermatQuarticChartRing R h4

/-- Whenever `4` is invertible in `R`, `fermatQuarticChartToSpec R` is a smooth morphism of
schemes. -/
theorem smooth_fermatQuarticChartToSpec (h4 : IsUnit (4 : R)) :
    Smooth (fermatQuarticChartToSpec R) :=
  (smoothOfRelativeDimension_fermatQuarticChartToSpec R h4).smooth

end FermatQuarticHypersurface

section K3HodgeDiamondAndNoether

/-- The combinatorial weight-`2` K3 Hodge numbers `h^{p, 2-p}`:
`h^{0,2} = 1`, `h^{1,1} = 20`, `h^{2,0} = 1`, and `0` outside `{0, 1, 2}`. -/
@[expose] def k3HodgeNumbers (p : ℤ) : ℕ :=
  if p = 0 then 1 else if p = 1 then 20 else if p = 2 then 1 else 0

/-- Unfolding formula for `k3HodgeNumbers p`. -/
theorem k3HodgeNumbers_def (p : ℤ) :
    k3HodgeNumbers p = if p = 0 then 1 else if p = 1 then 20 else if p = 2 then 1 else 0 :=
  rfl

@[simp, grind =] theorem k3HodgeNumbers_zero : k3HodgeNumbers 0 = 1 := rfl

@[simp, grind =] theorem k3HodgeNumbers_one : k3HodgeNumbers 1 = 20 := rfl

@[simp, grind =] theorem k3HodgeNumbers_two : k3HodgeNumbers 2 = 1 := rfl

/-- The weight-`2` K3 Hodge numbers vanish for `p < 0`. -/
theorem k3HodgeNumbers_eq_zero_of_lt_zero {p : ℤ} (hp : p < 0) : k3HodgeNumbers p = 0 := by
  rw [k3HodgeNumbers_def]
  split_ifs <;> omega

/-- The weight-`2` K3 Hodge numbers vanish for `2 < p`. -/
theorem k3HodgeNumbers_eq_zero_of_gt_two {p : ℤ} (hp : 2 < p) : k3HodgeNumbers p = 0 := by
  rw [k3HodgeNumbers_def]
  split_ifs <;> omega

/-- Support of `k3HodgeNumbers` is contained in `Set.Icc (0 : ℤ) 2`. -/
theorem mem_Icc_of_k3HodgeNumbers_ne_zero {p : ℤ} (hp : k3HodgeNumbers p ≠ 0) :
    p ∈ Set.Icc (0 : ℤ) 2 := by
  rw [k3HodgeNumbers_def] at hp
  split_ifs at hp <;> constructor <;> omega

/-- Hodge symmetry `h^{p, 2-p} = h^{2-p, p}` for the weight-`2` K3 Hodge numbers. -/
theorem k3HodgeNumbers_symm (p : ℤ) : k3HodgeNumbers p = k3HodgeNumbers (2 - p) := by
  rw [k3HodgeNumbers_def, k3HodgeNumbers_def]
  split_ifs <;> omega

/-- The canonical weight-`2` `TauCeti.Hodge.HodgeType` of a K3 surface (`h^{2,0} = h^{0,2} = 1`,
`h^{1,1} = 20`). -/
@[expose] def k3HodgeType : TauCeti.Hodge.HodgeType where
  weight := 2
  h := k3HodgeNumbers
  finite_support := (Set.finite_Icc (0 : ℤ) 2).subset fun _ hp ↦
    mem_Icc_of_k3HodgeNumbers_ne_zero hp
  symm := k3HodgeNumbers_symm

@[simp, grind =] theorem k3HodgeType_weight : k3HodgeType.weight = 2 := rfl

@[simp, grind =] theorem k3HodgeType_h (p : ℤ) : k3HodgeType.h p = k3HodgeNumbers p := rfl

/-- The weight-`2` K3 Hodge type satisfies the effective support condition
`∀ p, k3HodgeType.h p ≠ 0 → p ∈ Set.Icc 0 k3HodgeType.weight`. -/
theorem isEffective_k3HodgeType_apply (p : ℤ) (hp : k3HodgeType.h p ≠ 0) :
    p ∈ Set.Icc 0 k3HodgeType.weight :=
  mem_Icc_of_k3HodgeNumbers_ne_zero hp

/-- The combinatorial weight-`2` K3 Hodge numbers sum to `1 + 20 + 1 = 22`. -/
@[simp, grind =]
theorem finsum_k3HodgeNumbers : (∑ᶠ p : ℤ, k3HodgeNumbers p) = 22 := by
  have hsupp : Function.support k3HodgeNumbers ⊆ (Finset.Icc (0 : ℤ) 2 : Set ℤ) := by
    intro p hp
    simpa using mem_Icc_of_k3HodgeNumbers_ne_zero hp
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  decide

/-- The combinatorial K3 Hodge diamond `h^{p, q}` (`p, q : ℤ`):
`h^{0,0} = h^{2,2} = 1`, `h^{2,0} = h^{0,2} = 1`, `h^{1,1} = 20`, and `0` otherwise. -/
@[expose] def k3HodgeDiamond (p q : ℤ) : ℕ :=
  if p = 0 ∧ q = 0 then 1
  else if p = 2 ∧ q = 0 then 1
  else if p = 1 ∧ q = 1 then 20
  else if p = 0 ∧ q = 2 then 1
  else if p = 2 ∧ q = 2 then 1
  else 0

/-- Unfolding formula for `k3HodgeDiamond p q`. -/
theorem k3HodgeDiamond_def (p q : ℤ) :
    k3HodgeDiamond p q =
      if p = 0 ∧ q = 0 then 1
      else if p = 2 ∧ q = 0 then 1
      else if p = 1 ∧ q = 1 then 20
      else if p = 0 ∧ q = 2 then 1
      else if p = 2 ∧ q = 2 then 1
      else 0 :=
  rfl

@[simp, grind =] theorem k3HodgeDiamond_zero_zero : k3HodgeDiamond 0 0 = 1 := rfl

@[simp, grind =] theorem k3HodgeDiamond_two_zero : k3HodgeDiamond 2 0 = 1 := rfl

@[simp, grind =] theorem k3HodgeDiamond_one_one : k3HodgeDiamond 1 1 = 20 := rfl

@[simp, grind =] theorem k3HodgeDiamond_zero_two : k3HodgeDiamond 0 2 = 1 := rfl

@[simp, grind =] theorem k3HodgeDiamond_two_two : k3HodgeDiamond 2 2 = 1 := rfl

@[simp, grind =] theorem k3HodgeDiamond_one_zero : k3HodgeDiamond 1 0 = 0 := rfl

@[simp, grind =] theorem k3HodgeDiamond_zero_one : k3HodgeDiamond 0 1 = 0 := rfl

/-- On weight `p + q = 2`, the K3 Hodge diamond agrees with `k3HodgeNumbers p`. -/
theorem k3HodgeDiamond_weight_two (p : ℤ) :
    k3HodgeDiamond p (2 - p) = k3HodgeNumbers p := by
  rw [k3HodgeDiamond_def, k3HodgeNumbers_def]
  split_ifs <;> omega

/-- **Hodge conjugation symmetry** `h^{p, q} = h^{q, p}` of the K3 Hodge diamond. -/
theorem k3HodgeDiamond_symm (p q : ℤ) :
    k3HodgeDiamond p q = k3HodgeDiamond q p := by
  rw [k3HodgeDiamond_def, k3HodgeDiamond_def]
  split_ifs <;> omega

/-- **Serre duality** `h^{p, q} = h^{2 - p, 2 - q}` of the K3 Hodge diamond. -/
theorem k3HodgeDiamond_serre_duality (p q : ℤ) :
    k3HodgeDiamond p q = k3HodgeDiamond (2 - p) (2 - q) := by
  rw [k3HodgeDiamond_def, k3HodgeDiamond_def]
  split_ifs <;> omega

/-- Every odd-weight Hodge number `h^{p, q}` (`Odd (p + q)`) of a K3 surface vanishes. -/
theorem k3HodgeDiamond_eq_zero_of_odd {p q : ℤ} (h : Odd (p + q)) :
    k3HodgeDiamond p q = 0 := by
  rcases h with ⟨m, hm⟩
  rw [k3HodgeDiamond_def]
  split_ifs <;> omega

/-- The combinatorial `k`-th Betti number `b_k = ∑_{p=0}^2 h^{p, k-p}` of a K3 surface. -/
@[expose] def k3BettiNumber (k : ℤ) : ℕ :=
  ∑ p ∈ Finset.Icc (0 : ℤ) 2, k3HodgeDiamond p (k - p)

/-- Unfolding formula for `k3BettiNumber k`. -/
theorem k3BettiNumber_def (k : ℤ) :
    k3BettiNumber k = ∑ p ∈ Finset.Icc (0 : ℤ) 2, k3HodgeDiamond p (k - p) :=
  rfl

@[simp, grind =] theorem k3BettiNumber_zero : k3BettiNumber 0 = 1 := by decide

@[simp, grind =] theorem k3BettiNumber_one : k3BettiNumber 1 = 0 := by decide

@[simp, grind =] theorem k3BettiNumber_two : k3BettiNumber 2 = 22 := by decide

@[simp, grind =] theorem k3BettiNumber_three : k3BettiNumber 3 = 0 := by decide

@[simp, grind =] theorem k3BettiNumber_four : k3BettiNumber 4 = 1 := by decide

/-- Poincaré duality `b_k = b_{4 - k}` for the K3 Betti numbers. -/
theorem k3BettiNumber_poincare_duality (k : ℤ) :
    k3BettiNumber k = k3BettiNumber (4 - k) := by
  rw [k3BettiNumber_def, k3BettiNumber_def]
  refine Finset.sum_bij (fun p _ ↦ 2 - p) (fun p hp ↦ ?_) (fun p hp q hq h ↦ by omega)
    (fun q hq ↦ ⟨2 - q, ?_, by omega⟩) (fun p _ ↦ ?_)
  · rw [Finset.mem_Icc] at hp ⊢
    omega
  · rw [Finset.mem_Icc] at hq ⊢
    omega
  · rw [show 4 - k - (2 - p) = 2 - (k - p) by omega]
    exact k3HodgeDiamond_serre_duality p (k - p)

/-- The combinatorial holomorphic Euler characteristic `h^{0,0} - h^{0,1} + h^{0,2}` of a K3
surface. -/
@[expose] def k3HolomorphicEulerChar : ℤ :=
  (k3HodgeDiamond 0 0 : ℤ) - k3HodgeDiamond 0 1 + k3HodgeDiamond 0 2

/-- Unfolding formula for `k3HolomorphicEulerChar`. -/
theorem k3HolomorphicEulerChar_def :
    k3HolomorphicEulerChar =
      (k3HodgeDiamond 0 0 : ℤ) - k3HodgeDiamond 0 1 + k3HodgeDiamond 0 2 :=
  rfl

/-- The combinatorial K3 holomorphic Euler characteristic equals `2`. -/
@[simp, grind =]
theorem k3HolomorphicEulerChar_eq_two : k3HolomorphicEulerChar = 2 := by
  decide

/-- The combinatorial topological Euler characteristic `∑_{k=0}^4 (-1)^k b_k` of a K3 surface. -/
@[expose] def k3TopologicalEulerChar : ℤ :=
  ∑ k ∈ Finset.Icc (0 : ℤ) 4, (-1 : ℤ) ^ k.toNat * (k3BettiNumber k : ℤ)

/-- Unfolding formula for `k3TopologicalEulerChar`. -/
theorem k3TopologicalEulerChar_def :
    k3TopologicalEulerChar =
      ∑ k ∈ Finset.Icc (0 : ℤ) 4, (-1 : ℤ) ^ k.toNat * (k3BettiNumber k : ℤ) :=
  rfl

/-- The combinatorial K3 topological Euler characteristic equals `24`. -/
@[simp, grind =]
theorem k3TopologicalEulerChar_eq_twenty_four : k3TopologicalEulerChar = 24 := by
  decide

/-- The combinatorial Hirzebruch signature `∑_{p,q=0}^2 (-1)^q h^{p,q}` of a K3 surface. -/
@[expose] def k3HirzebruchSignature : ℤ :=
  ∑ p ∈ Finset.Icc (0 : ℤ) 2, ∑ q ∈ Finset.Icc (0 : ℤ) 2,
    (-1 : ℤ) ^ q.toNat * (k3HodgeDiamond p q : ℤ)

/-- Unfolding formula for `k3HirzebruchSignature`. -/
theorem k3HirzebruchSignature_def :
    k3HirzebruchSignature =
      ∑ p ∈ Finset.Icc (0 : ℤ) 2, ∑ q ∈ Finset.Icc (0 : ℤ) 2,
        (-1 : ℤ) ^ q.toNat * (k3HodgeDiamond p q : ℤ) :=
  rfl

/-- The combinatorial K3 Hirzebruch signature equals `-16`. -/
@[simp, grind =]
theorem k3HirzebruchSignature_eq_neg_sixteen : k3HirzebruchSignature = -16 := by
  decide

/-- Numerical Noether relation `12 χ = e` and Thom–Hirzebruch signature relation `3 τ = -2 e`
for the combinatorial K3 invariants. -/
theorem k3_noether_formula :
    12 * k3HolomorphicEulerChar = k3TopologicalEulerChar ∧
      3 * k3HirzebruchSignature = -2 * k3TopologicalEulerChar := by
  decide

end K3HodgeDiamondAndNoether

end PaperLib.AlgebraicGeometry
