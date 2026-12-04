module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import PaperLib.NumberTheory.HermitianLattices.EisensteinHermitianMass

/-!
# Gaussian Hermitian Genera, Multi-Class Mass Exhaustion, and Hyperbolic Sharpness

Building on `PaperLib.NumberTheory.HermitianLattices.EisensteinHermitianMass`, this module
establishes the discrete complex star-ring structure and exact four-unit classification on
`GaussianInt = ℤ[i]`, proves the monomial wreath-product structure `C_4 ≀ S_n` and exact order
`|Aut(I_n)| = 4^n * n!` for unimodular Gaussian Hermitian lattices in all ranks `n ≥ 0` together
with the rank-`3` Bernoulli–Hurwitz special-value factorization `(1/4)*(1/24)*(1/4) = 1/384`,
constructs and classifies the complete two-class genus `{diag(1, 5), ((2, i), (-i, 3))}` of
determinant `5` over `ℤ[i]` (`1/16 + 1/8 = 3/16 = (5 + 1) * (1/32)`), and proves that the
indefinite hyperbolic Hermitian Gram matrix `((0, 1), (1, 0))` has an infinite unitary
automorphism group over `ℤ[i]` (G. Shimura, *Arithmetic and Analytic Theories of Quadratic Forms
and Clifford Groups*, Amer. Math. Soc., 2004, R. Schiemann, *J. Symbolic Comput.* **26** (1998),
487–508, and B. H. Gross, *Invent. Math.* **130** (1997), 287–313, §§5–6).

## Main declarations

* `NumberTheory.HermitianLattices.isUnit_gaussianInt_iff_norm_eq_one`,
  `NumberTheory.HermitianLattices.gaussianUnitsEquivFin4`,
  `NumberTheory.HermitianLattices.card_gaussianInt_units`,
  `NumberTheory.HermitianLattices.finite_gaussianInt_norm_sq_le`,
  `NumberTheory.HermitianLattices.instDiscreteComplexStarRingGaussianInt`:
  unit norm characterization, exact four-unit order `|ℤ[i]ˣ| = 4`, and bounded-norm fiber
  finiteness for `GaussianInt`.
* `NumberTheory.HermitianLattices.stdGaussianLattice`,
  `NumberTheory.HermitianLattices.stdGaussianAutEquiv`,
  `NumberTheory.HermitianLattices.card_integralUnitaryAut_stdGaussianLattice`,
  `NumberTheory.HermitianLattices.concreteGenusMass_stdGaussianLattice`,
  `NumberTheory.HermitianLattices.concreteGenusMass_stdGaussianLattice_three_bernoulli_product`:
  monomial wreath-product bijection `C_4 ≀ S_n`, exact order `4^n * n!` for all `n : ℕ`, exact
  masses `1/4, 1/32, 1/384` in ranks `1, 2, 3`, and the rank-`3` Bernoulli–Hurwitz product.
* `NumberTheory.HermitianLattices.gaussianLatticeDiag15`,
  `NumberTheory.HermitianLattices.gaussianLatticeSkewDet5`,
  `NumberTheory.HermitianLattices.not_isIsometric_gaussianLatticeDiag15_skewDet5`,
  `NumberTheory.HermitianLattices.card_integralUnitaryAut_gaussianLatticeDiag15`,
  `NumberTheory.HermitianLattices.card_integralUnitaryAut_gaussianLatticeSkewDet5`,
  `NumberTheory.HermitianLattices.concreteGenusMass_det5GaussianPair`,
  `NumberTheory.HermitianLattices.concreteGenusMass_det5GaussianPair_eq_eulerFactor`:
  non-isometric rank-`2` determinant-`5` Gaussian Hermitian lattices with automorphism orders `16`
  and `8` and two-class genus mass `3/16 = (5 + 1) * (1/32)`.
* `NumberTheory.HermitianLattices.hyperbolicGaussianGram`,
  `NumberTheory.HermitianLattices.hyperbolicGaussianShear`,
  `NumberTheory.HermitianLattices.infinite_matrixUnitaryAut_hyperbolicGaussianGram`:
  indefinite hyperbolic Hermitian Gram matrix `((0, 1), (1, 0))` over `ℤ[i]` with infinite
  integral unitary automorphism group via unipotent imaginary shears.
-/

@[expose] public section

namespace NumberTheory.HermitianLattices

open Matrix Complex
open scoped ComplexConjugate ComplexOrder EisensteinInt DiscreteComplexStarRing

attribute [local instance] instFiniteIntegralUnitaryAut

/-! ### 1. Gaussian Units, Bounded-Norm Fibers, and Unimodular Wreath-Product Masses -/

/-- A Gaussian integer is a unit if and only if its algebraic norm equals `1`
(`\label{prop:hl-gaussian-units-fibers}`). -/
theorem isUnit_gaussianInt_iff_norm_eq_one (z : GaussianInt) : IsUnit z ↔ z.norm = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hm : (u.val * u.inv).norm = 1 := by rw [u.val_inv, Zsqrtd.norm_one]
    rw [Zsqrtd.norm_mul] at hm
    exact int_eq_one_of_mul_eq_one (GaussianInt.norm_nonneg u.val)
      (GaussianInt.norm_nonneg u.inv) hm
  · intro hz
    refine IsUnit.of_mul_eq_one (star z) ?_
    rw [← Zsqrtd.norm_eq_mul_conj, hz, Int.cast_one]

private lemma mem_four_coords_of_gaussianNorm_eq_one {z : GaussianInt} (hz : z.norm = 1) :
    z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩ ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ := by
  have hnorm : z.re * z.re + z.im * z.im = 1 := by simpa [Zsqrtd.norm] using hz
  have him_le : z.im ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg z.re, sq z.im]
  have him_cases : z.im = 0 ∨ z.im = 1 ∨ z.im = -1 := by
    have hb : -1 ≤ z.im ∧ z.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases him_cases with him0 | him1 | him_neg1
  · rw [him0] at hnorm
    rcases sq_eq_one_iff.mp (show z.re ^ 2 = 1 by nlinarith [sq z.re]) with hre1 | hre_neg1
    · exact Or.inl (Zsqrtd.ext hre1 him0)
    · exact Or.inr (Or.inl (Zsqrtd.ext hre_neg1 him0))
  · rw [him1] at hnorm
    exact Or.inr (Or.inr (Or.inl (Zsqrtd.ext (by nlinarith) him1)))
  · rw [him_neg1] at hnorm
    exact Or.inr (Or.inr (Or.inr (Zsqrtd.ext (by nlinarith) him_neg1)))

/-- Explicit enumeration of the four units `{1, -1, i, -i}` of `GaussianInt`
(`\label{prop:hl-gaussian-units-fibers}`). -/
def gaussianUnitOfFin4 : Fin 4 → GaussianIntˣ
  | 0 => ⟨⟨1, 0⟩, ⟨1, 0⟩, by decide, by decide⟩
  | 1 => ⟨⟨-1, 0⟩, ⟨-1, 0⟩, by decide, by decide⟩
  | 2 => ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩
  | 3 => ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩

/-- Bijection between `GaussianIntˣ` and `Fin 4` (`\label{prop:hl-gaussian-units-fibers}`). -/
def gaussianUnitsEquivFin4 : GaussianIntˣ ≃ Fin 4 where
  toFun u :=
    if u.1 = ⟨1, 0⟩ then 0
    else if u.1 = ⟨-1, 0⟩ then 1
    else if u.1 = ⟨0, 1⟩ then 2
    else 3
  invFun := gaussianUnitOfFin4
  left_inv u := by
    have hn : u.1.norm = 1 := (isUnit_gaussianInt_iff_norm_eq_one u.1).mp u.isUnit
    rcases mem_four_coords_of_gaussianNorm_eq_one hn with h0 | h1 | h2 | h3
    · exact Units.ext (by simp [h0, gaussianUnitOfFin4])
    · exact Units.ext (by simp [h1, gaussianUnitOfFin4])
    · exact Units.ext (by simp [h2, gaussianUnitOfFin4])
    · exact Units.ext (by simp [h3, gaussianUnitOfFin4])
  right_inv k := by
    fin_cases k
    · decide
    · decide
    · decide
    · decide

/-- Order of the unit group of `GaussianInt` is `4`
(`\label{prop:hl-gaussian-units-fibers}`). -/
theorem card_gaussianInt_units : Nat.card GaussianIntˣ = 4 := by
  rw [Nat.card_congr gaussianUnitsEquivFin4, Nat.card_fin]

/-- Finiteness of bounded-norm fibers `{z : GaussianInt | ‖toComplex z‖ ^ 2 ≤ B}`
(`\label{prop:hl-gaussian-units-fibers}`). -/
theorem finite_gaussianInt_norm_sq_le (B : ℝ) :
    Set.Finite {z : GaussianInt | ‖GaussianInt.toComplex z‖ ^ 2 ≤ B} := by
  rcases lt_or_ge B 0 with hB | hB
  · refine Set.Finite.subset Set.finite_empty fun z hz ↦ ?_
    change ‖GaussianInt.toComplex z‖ ^ 2 ≤ B at hz
    linarith [sq_nonneg ‖GaussianInt.toComplex z‖]
  · let K : ℤ := (Nat.ceil B : ℤ)
    have hBK : B ≤ (K : ℝ) := by exact_mod_cast Nat.le_ceil B
    refine finite_of_inj_into_int_box K (fun z ↦ (z.re, z.im))
      (fun z w hzw ↦ Zsqrtd.ext (Prod.mk.inj hzw).1 (Prod.mk.inj hzw).2) fun z hz ↦ ?_
    change ‖GaussianInt.toComplex z‖ ^ 2 ≤ B at hz
    rw [← Complex.normSq_eq_norm_sq] at hz
    have hnormR : (z.norm : ℝ) ≤ (K : ℝ) := by
      rw [GaussianInt.intCast_real_norm]
      exact hz.trans hBK
    have hnormZ : z.norm ≤ K := Int.cast_le.mp hnormR
    have hsum : z.re ^ 2 + z.im ^ 2 ≤ K := by
      have hdef : z.norm = z.re ^ 2 + z.im ^ 2 := by
        simp only [Zsqrtd.norm]
        ring
      linarith
    have hsq1 : z.re ^ 2 ≤ K := by nlinarith [sq_nonneg z.im]
    have hsq2 : z.im ^ 2 ≤ K := by nlinarith [sq_nonneg z.re]
    have hre_b := int_abs_le_sq (a := z.re)
    have him_b := int_abs_le_sq (a := z.im)
    dsimp
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- `DiscreteComplexStarRing` structure on `GaussianInt`
(`\label{prop:hl-gaussian-units-fibers}`). -/
@[instance_reducible]
def instDiscreteComplexStarRingGaussianInt : DiscreteComplexStarRing GaussianInt where
  toComplex := GaussianInt.toComplex
  map_star' z := by simp [RCLike.star_def]
  injective' := GaussianInt.toComplex_injective
  finite_norm_sq_le' := finite_gaussianInt_norm_sq_le

attribute [local instance] instDiscreteComplexStarRingGaussianInt

/-- Standard unimodular Gaussian Hermitian lattice `I_n` over `GaussianInt`
(`\label{thm:hl-gaussian-wreath-aut}`). -/
abbrev stdGaussianLattice (n : ℕ) : IntegralHermitianLattice GaussianInt n :=
  stdHermitianLattice GaussianInt n

/-- Monomial wreath-product bijection `(Fin n → GaussianIntˣ) × Perm (Fin n) ≃ Aut(I_n)` over
`GaussianInt` (`\label{thm:hl-gaussian-wreath-aut}`). -/
noncomputable def stdGaussianAutEquiv (n : ℕ) :
    ((Fin n → GaussianIntˣ) × Equiv.Perm (Fin n)) ≃
      integralUnitaryAut (stdGaussianLattice n) :=
  monomialUnitaryAutEquiv
    (fun z ↦ z.norm.natAbs)
    (fun z ↦ by rw [Int.natAbs_eq_zero, GaussianInt.norm_eq_zero])
    (fun z ↦ by
      constructor
      · intro h
        rw [isUnit_gaussianInt_iff_norm_eq_one]
        have habs : (z.norm.natAbs : ℤ) = z.norm :=
          Int.natAbs_of_nonneg (GaussianInt.norm_nonneg z)
        omega
      · intro h
        rw [(isUnit_gaussianInt_iff_norm_eq_one z).mp h]
        rfl)
    (fun z ↦ by rw [mul_comm, ← Zsqrtd.norm_eq_mul_conj, GaussianInt.natCast_natAbs_norm])
    n

/-- Exact order `|Aut(I_n)| = 4^n * n!` of the integral unitary automorphism group of the
standard unimodular Gaussian lattice for every rank `n : ℕ`
(`\label{thm:hl-gaussian-wreath-aut}`). -/
theorem card_integralUnitaryAut_stdGaussianLattice (n : ℕ) :
    Nat.card (integralUnitaryAut (stdGaussianLattice n)) = 4 ^ n * n.factorial := by
  let _ : Fintype GaussianIntˣ := Fintype.ofEquiv (Fin 4) gaussianUnitsEquivFin4.symm
  have hcard_u : Fintype.card GaussianIntˣ = 4 := by
    rw [← Nat.card_eq_fintype_card, card_gaussianInt_units]
  rw [Nat.card_congr (stdGaussianAutEquiv n).symm, Nat.card_prod]
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hcard_u]
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Single-class genus mass `((4 : ℚ)^n * n!)⁻¹` of `stdGaussianLattice n` for all `n : ℕ`
(`\label{cor:hl-gaussian-bernoulli-masses}`). -/
theorem concreteGenusMass_stdGaussianLattice (n : ℕ) :
    concreteGenusMass {stdGaussianLattice n} = ((4 : ℚ) ^ n * (n.factorial : ℚ))⁻¹ := by
  rw [concreteGenusMass_singleton, card_integralUnitaryAut_stdGaussianLattice]
  push_cast
  rfl

/-- Rank-`1` Gaussian unimodular mass `1 / 4` (`\label{cor:hl-gaussian-bernoulli-masses}`). -/
theorem concreteGenusMass_stdGaussianLattice_one :
    concreteGenusMass {stdGaussianLattice 1} = 1 / 4 := by
  rw [concreteGenusMass_stdGaussianLattice]
  norm_num

/-- Rank-`2` Gaussian unimodular mass `1 / 32` (`\label{cor:hl-gaussian-bernoulli-masses}`). -/
theorem concreteGenusMass_stdGaussianLattice_two :
    concreteGenusMass {stdGaussianLattice 2} = 1 / 32 := by
  rw [concreteGenusMass_stdGaussianLattice]
  norm_num [Nat.factorial]

/-- Rank-`3` Gaussian unimodular mass `1 / 384` (`\label{cor:hl-gaussian-bernoulli-masses}`). -/
theorem concreteGenusMass_stdGaussianLattice_three :
    concreteGenusMass {stdGaussianLattice 3} = 1 / 384 := by
  rw [concreteGenusMass_stdGaussianLattice]
  norm_num [Nat.factorial]

/-- Rank-`3` Gaussian unimodular mass matches the motivic Bernoulli–Hurwitz special-value product
`(|B_{1,χ_{-4}}| / 2) * (|B_2| / 4) * (|B_{3,χ_{-4}}| / 6) = (1/4) * (1/24) * (1/4) = 1/384`
with trivial local factor `1` (`\label{cor:hl-gaussian-bernoulli-masses}`). -/
theorem concreteGenusMass_stdGaussianLattice_three_bernoulli_product :
    concreteGenusMass {stdGaussianLattice 3} = (1 / 4 : ℚ) * (1 / 24) * (1 / 4) := by
  rw [concreteGenusMass_stdGaussianLattice_three]
  norm_num

/-! ### 2. Determinant-5 Two-Class Gaussian Genus and Indefinite Hyperbolic Sharpness -/

private lemma ext_fin2_matrix {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Diagonal rank-`2` Gaussian Hermitian lattice `diag(1, 5)` of determinant `5`
(`\label{def:hl-det5-genus-and-hyperbolic}`). -/
def gaussianLatticeDiag15 : IntegralHermitianLattice GaussianInt 2 where
  gram := Matrix.diagonal ![1, 5]
  posDef_complex := by
    have hdiag : (Matrix.diagonal ![(1 : GaussianInt), 5]).map DiscreteComplexStarRing.toComplex =
        Matrix.diagonal ![(1 : ℂ), 5] := by
      refine ext_fin2_matrix ?_ ?_ ?_ ?_
      · simp [DiscreteComplexStarRing.toComplex]
      · simp [DiscreteComplexStarRing.toComplex]
      · simp [DiscreteComplexStarRing.toComplex]
      · exact map_ofNat GaussianInt.toComplex 5
    rw [hdiag]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · simp
    · simp

/-- Non-diagonal rank-`2` Gaussian Hermitian lattice `((2, i), (-i, 3))` of determinant `5`
(`\label{def:hl-det5-genus-and-hyperbolic}`). -/
def gaussianLatticeSkewDet5 : IntegralHermitianLattice GaussianInt 2 where
  gram := Matrix.of ![![2, ⟨0, 1⟩], ![⟨0, -1⟩, 3]]
  posDef_complex := by
    let P := (Matrix.of ![![(2 : GaussianInt), ⟨0, 1⟩], ![⟨0, -1⟩, 3]]).map
      DiscreteComplexStarRing.toComplex
    have hP00 : P 0 0 = 2 := map_ofNat GaussianInt.toComplex 2
    have hP01 : P 0 1 = Complex.I := by
      change GaussianInt.toComplex ⟨0, 1⟩ = Complex.I
      simp [GaussianInt.toComplex_def']
    have hP10 : P 1 0 = -Complex.I := by
      change GaussianInt.toComplex ⟨0, -1⟩ = -Complex.I
      simp [GaussianInt.toComplex_def']
    have hP11 : P 1 1 = 3 := map_ofNat GaussianInt.toComplex 3
    have hH : P.IsHermitian := by
      refine ext_fin2_matrix ?_ ?_ ?_ ?_
      · simp [conjTranspose_apply, hP00]
      · simp [conjTranspose_apply, hP10, hP01]
      · simp [conjTranspose_apply, hP01, hP10]
      · simp [conjTranspose_apply, hP11]
    refine ⟨hH, fun x hx ↦ ?_⟩
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2
    have hnormC : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := fun z ↦ by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * P i j * xj) =
        ((Complex.normSq (x 0 + Complex.I * x 1) + Complex.normSq (x 0) +
          2 * Complex.normSq (x 1) : ℝ) : ℂ) := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Fin.sum_univ_two]
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
      simp only [Fin.sum_univ_two, hP00, hP01, hP10, hP11]
      push_cast
      rw [hnormC (x 0 + Complex.I * x 1), hnormC (x 0), hnormC (x 1), star_add, star_mul]
      have hI_star : star (Complex.I : ℂ) = -Complex.I := by simp
      rw [hI_star]
      calc
        star (x 0) * 2 * x 0 + star (x 0) * Complex.I * x 1 +
            (star (x 1) * -Complex.I * x 0 + star (x 1) * 3 * x 1)
          = (star (x 0) + star (x 1) * -Complex.I) * (x 0 + Complex.I * x 1) +
              star (x 0) * x 0 + (3 + Complex.I * Complex.I) * (star (x 1) * x 1) := by ring
        _ = (star (x 0) + star (x 1) * -Complex.I) * (x 0 + Complex.I * x 1) +
              star (x 0) * x 0 + 2 * (star (x 1) * x 1) := by
          rw [Complex.I_mul_I]
          ring
    rw [hsum, Complex.lt_def]
    simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
    have hnn0 : 0 ≤ Complex.normSq (x 0 + Complex.I * x 1) := Complex.normSq_nonneg _
    have hnn1 : 0 ≤ Complex.normSq (x 0) := Complex.normSq_nonneg _
    have hnn2 : 0 ≤ Complex.normSq (x 1) := Complex.normSq_nonneg _
    rcases hne with hx0 | hx1
    · linarith [Complex.normSq_pos.mpr hx0]
    · linarith [Complex.normSq_pos.mpr hx1]

/-- Determinant of `gaussianLatticeDiag15` equals `5`
(`\label{thm:hl-det5-nonisometric-two-class}`). -/
@[scoped simp]
theorem det_gaussianLatticeDiag15 : gaussianLatticeDiag15.gram.det = 5 := by
  simp [gaussianLatticeDiag15]

/-- Determinant of `gaussianLatticeSkewDet5` equals `5`
(`\label{thm:hl-det5-nonisometric-two-class}`). -/
@[scoped simp]
theorem det_gaussianLatticeSkewDet5 : gaussianLatticeSkewDet5.gram.det = 5 := by
  rw [gaussianLatticeSkewDet5, Matrix.det_fin_two]
  decide

private lemma skewDet5_quad_eq_norm_sum (z w : GaussianInt) :
    ((Matrix.of ![![(2 : GaussianInt), ⟨0, 1⟩], ![⟨0, -1⟩, 3]] 0 0 * star z +
        Matrix.of ![![(2 : GaussianInt), ⟨0, 1⟩], ![⟨0, -1⟩, 3]] 1 0 * star w) * z +
      (Matrix.of ![![(2 : GaussianInt), ⟨0, 1⟩], ![⟨0, -1⟩, 3]] 0 1 * star z +
        Matrix.of ![![(2 : GaussianInt), ⟨0, 1⟩], ![⟨0, -1⟩, 3]] 1 1 * star w) * w).re =
      (z + ⟨0, 1⟩ * w).norm + z.norm + 2 * w.norm := by
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Zsqrtd.norm,
    Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star,
    Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
  ring

private lemma skewDet5_entry00_re (M : Matrix (Fin 2) (Fin 2) GaussianInt) :
    ((Mᴴ * gaussianLatticeSkewDet5.gram * M) 0 0).re =
      (M 0 0 + ⟨0, 1⟩ * M 1 0).norm + (M 0 0).norm + 2 * (M 1 0).norm := by
  rw [← skewDet5_quad_eq_norm_sum (M 0 0) (M 1 0)]
  congr 1
  simp only [gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Although `gaussianLatticeDiag15` and `gaussianLatticeSkewDet5` both have rank `2` and
determinant `5`, they are non-isometric over `GaussianInt` because `diag(1, 5)` represents `1`
whereas `((2, i), (-i, 3))` has minimum nonzero norm `2`
(`\label{thm:hl-det5-nonisometric-two-class}`). -/
theorem not_isIsometric_gaussianLatticeDiag15_skewDet5 :
    ¬ IsIsometricHermitianLattice gaussianLatticeDiag15 gaussianLatticeSkewDet5 := by
  intro hiso
  rcases hiso.symm with ⟨g, hg⟩
  have hcol_ne : g.1 0 0 ≠ 0 ∨ g.1 1 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdet0 : g.1.det = 0 := by
      rw [Matrix.det_fin_two, hall.1, hall.2, zero_mul, mul_zero, sub_self]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero hdet0
  have h00 : ((g.1ᴴ * gaussianLatticeSkewDet5.gram * g.1) 0 0).re = 1 := by
    have he := congrArg Zsqrtd.re (congrFun (congrFun hg 0) 0)
    simpa [gaussianLatticeDiag15] using he
  rw [skewDet5_entry00_re] at h00
  have hnn_s : 0 ≤ (g.1 0 0 + ⟨0, 1⟩ * g.1 1 0).norm := GaussianInt.norm_nonneg _
  have hnn_z : 0 ≤ (g.1 0 0).norm := GaussianInt.norm_nonneg _
  have hnn_w : 0 ≤ (g.1 1 0).norm := GaussianInt.norm_nonneg _
  by_cases hw : g.1 1 0 = 0
  · have hz : g.1 0 0 ≠ 0 := hcol_ne.resolve_right (not_not.mpr hw)
    have hzp : 1 ≤ (g.1 0 0).norm := GaussianInt.norm_pos.mpr hz
    rw [hw, mul_zero, add_zero, Zsqrtd.norm_zero] at h00
    omega
  · have hwp : 1 ≤ (g.1 1 0).norm := GaussianInt.norm_pos.mpr hw
    omega

/-- Distinctness `gaussianLatticeDiag15 ≠ gaussianLatticeSkewDet5`
(`\label{thm:hl-det5-nonisometric-two-class}`). -/
theorem gaussianLatticeDiag15_ne_skewDet5 :
    gaussianLatticeDiag15 ≠ gaussianLatticeSkewDet5 := by
  intro heq
  exact not_isIsometric_gaussianLatticeDiag15_skewDet5 (heq ▸ .refl _)

private lemma diag15_classify_aut (g : integralUnitaryAut gaussianLatticeDiag15) :
    IsUnit (g.1.1 0 0) ∧ g.1.1 0 1 = 0 ∧ g.1.1 1 0 = 0 ∧ IsUnit (g.1.1 1 1) := by
  have h00_eq : (g.1.1 0 0).norm + 5 * (g.1.1 1 0).norm = 1 := by
    have h00 := congrArg Zsqrtd.re (congrFun (congrFun g.2 0) 0)
    have h10_ne : (1 : Fin 2) ≠ 0 := by decide
    have h01_ne : (0 : Fin 2) ≠ 1 := by decide
    simp only [gaussianLatticeDiag15, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ h01_ne,
      Matrix.diagonal_apply_ne _ h10_ne, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      add_zero, zero_add, mul_one] at h00
    have hre : (star (g.1.1 0 0) * g.1.1 0 0 + star (g.1.1 1 0) * 5 * g.1.1 1 0).re =
        (g.1.1 0 0).norm + 5 * (g.1.1 1 0).norm := by
      simp only [Zsqrtd.norm, Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star,
        Zsqrtd.im_star, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
      ring
    rw [← hre, h00]
    rfl
  have hnn0 := GaussianInt.norm_nonneg (g.1.1 0 0)
  have hnn1 := GaussianInt.norm_nonneg (g.1.1 1 0)
  have ha_u : IsUnit (g.1.1 0 0) :=
    (isUnit_gaussianInt_iff_norm_eq_one _).mpr (by omega)
  have hc_zero : g.1.1 1 0 = 0 := GaussianInt.norm_eq_zero.mp (by omega)
  have hb_zero : g.1.1 0 1 = 0 := by
    have h01 := congrFun (congrFun g.2 0) 1
    have h01_ne : (0 : Fin 2) ≠ 1 := by decide
    simp only [gaussianLatticeDiag15, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ h01_ne, Matrix.cons_val_zero, hc_zero,
      star_zero, mul_zero, zero_mul, add_zero, mul_one] at h01
    exact ha_u.star.mul_right_eq_zero.mp h01
  have hd_u : IsUnit (g.1.1 1 1) := by
    have hdet : g.1.1.det = g.1.1 0 0 * g.1.1 1 1 := by
      rw [Matrix.det_fin_two, hc_zero, mul_zero, sub_zero]
    have hdet_u : IsUnit g.1.1.det := (Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit
    rw [hdet] at hdet_u
    exact isUnit_of_mul_isUnit_right hdet_u
  exact ⟨ha_u, hb_zero, hc_zero, hd_u⟩

private noncomputable def diag15AutEquiv :
    (GaussianIntˣ × GaussianIntˣ) ≃ integralUnitaryAut gaussianLatticeDiag15 where
  toFun p :=
    ⟨⟨Matrix.diagonal ![(p.1 : GaussianInt), (p.2 : GaussianInt)],
        Matrix.diagonal ![star (p.1 : GaussianInt), star (p.2 : GaussianInt)],
        by
          have h1 : (p.1 : GaussianInt) * star (p.1 : GaussianInt) = 1 := by
            rw [← Zsqrtd.norm_eq_mul_conj,
              (isUnit_gaussianInt_iff_norm_eq_one _).mp p.1.isUnit, Int.cast_one]
          have h2 : (p.2 : GaussianInt) * star (p.2 : GaussianInt) = 1 := by
            rw [← Zsqrtd.norm_eq_mul_conj,
              (isUnit_gaussianInt_iff_norm_eq_one _).mp p.2.isUnit, Int.cast_one]
          rw [Matrix.diagonal_mul_diagonal]
          refine ext_fin2_matrix ?_ rfl rfl ?_
          · simp [h1]
          · simp [h2],
        by
          have h1 : star (p.1 : GaussianInt) * (p.1 : GaussianInt) = 1 := by
            rw [mul_comm, ← Zsqrtd.norm_eq_mul_conj,
              (isUnit_gaussianInt_iff_norm_eq_one _).mp p.1.isUnit, Int.cast_one]
          have h2 : star (p.2 : GaussianInt) * (p.2 : GaussianInt) = 1 := by
            rw [mul_comm, ← Zsqrtd.norm_eq_mul_conj,
              (isUnit_gaussianInt_iff_norm_eq_one _).mp p.2.isUnit, Int.cast_one]
          rw [Matrix.diagonal_mul_diagonal]
          refine ext_fin2_matrix ?_ rfl rfl ?_
          · simp [h1]
          · simp [h2]⟩,
      by
        have h1 : star (p.1 : GaussianInt) * (p.1 : GaussianInt) = 1 := by
          rw [mul_comm, ← Zsqrtd.norm_eq_mul_conj,
            (isUnit_gaussianInt_iff_norm_eq_one _).mp p.1.isUnit, Int.cast_one]
        have h2 : star (p.2 : GaussianInt) * (p.2 : GaussianInt) = 1 := by
          rw [mul_comm, ← Zsqrtd.norm_eq_mul_conj,
            (isUnit_gaussianInt_iff_norm_eq_one _).mp p.2.isUnit, Int.cast_one]
        have h10_ne : (1 : Fin 2) ≠ 0 := by decide
        have h01_ne : (0 : Fin 2) ≠ 1 := by decide
        change (Matrix.diagonal ![(p.1 : GaussianInt), (p.2 : GaussianInt)])ᴴ *
          Matrix.diagonal ![1, 5] *
          Matrix.diagonal ![(p.1 : GaussianInt), (p.2 : GaussianInt)] = Matrix.diagonal ![1, 5]
        refine ext_fin2_matrix ?_ ?_ ?_ ?_
        · simp [Matrix.mul_apply, Fin.sum_univ_two, h1]
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
            Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ h01_ne,
            Matrix.diagonal_apply_ne _ h10_ne, Matrix.cons_val_one, star_zero, mul_zero,
            zero_mul, zero_add]
          calc
            star (p.2 : GaussianInt) * 5 * (p.2 : GaussianInt)
              = 5 * (star (p.2 : GaussianInt) * (p.2 : GaussianInt)) := by ring
            _ = 5 := by rw [h2, mul_one]⟩
  invFun g := ((diag15_classify_aut g).1.unit, (diag15_classify_aut g).2.2.2.unit)
  left_inv p := Prod.ext (Units.ext (by simp)) (Units.ext (by simp))
  right_inv g := by
    rcases diag15_classify_aut g with ⟨_, hb0, hc0, _⟩
    refine Subtype.ext (Units.ext (ext_fin2_matrix ?_ ?_ ?_ ?_))
    · simp [IsUnit.unit_spec]
    · simp [hb0]
    · simp [hc0]
    · simp [IsUnit.unit_spec]

/-- Exact order `|Aut(diag(1, 5))| = 16` over `GaussianInt`
(`\label{thm:hl-det5-nonisometric-two-class}`). -/
theorem card_integralUnitaryAut_gaussianLatticeDiag15 :
    Nat.card (integralUnitaryAut gaussianLatticeDiag15) = 16 := by
  rw [Nat.card_congr diag15AutEquiv.symm, Nat.card_prod, card_gaussianInt_units]

private def skewDet5AutMatrix : GaussianIntˣ → Bool → Matrix (Fin 2) (Fin 2) GaussianInt
  | d, false => Matrix.of ![![(d : GaussianInt), 0], ![0, (d : GaussianInt)]]
  | d, true =>
    Matrix.of ![![-(d : GaussianInt), -(⟨0, 1⟩ * (d : GaussianInt))], ![0, (d : GaussianInt)]]

private def skewDet5AutInvMatrix : GaussianIntˣ → Bool → Matrix (Fin 2) (Fin 2) GaussianInt
  | d, false => Matrix.of ![![star (d : GaussianInt), 0], ![0, star (d : GaussianInt)]]
  | d, true =>
    Matrix.of ![![-(star (d : GaussianInt)), -(⟨0, 1⟩ * star (d : GaussianInt))],
      ![0, star (d : GaussianInt)]]

private lemma gaussian_unit_diff_div_two {a d b : GaussianInt} (ha : a.norm = 1) (hd : d.norm = 1)
    (h2b : 2 * b = ⟨0, 1⟩ * (a - d)) :
    (a = d ∧ b = 0) ∨ (a = -d ∧ b = -(⟨0, 1⟩ * d)) := by
  have hre : 2 * b.re = d.im - a.im := by
    have h := congrArg Zsqrtd.re h2b
    simp only [Zsqrtd.re_mul, Zsqrtd.re_sub, Zsqrtd.im_sub,
      Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at h
    omega
  have him : 2 * b.im = a.re - d.re := by
    have h := congrArg Zsqrtd.im h2b
    simp only [Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub,
      Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at h
    omega
  have ha_sq : a.re * a.re + a.im * a.im = 1 := by simpa [Zsqrtd.norm] using ha
  have hd_sq : d.re * d.re + d.im * d.im = 1 := by simpa [Zsqrtd.norm] using hd
  have ha_b : -1 ≤ a.re ∧ a.re ≤ 1 ∧ -1 ≤ a.im ∧ a.im ≤ 1 :=
    ⟨by nlinarith [mul_self_nonneg a.im], by nlinarith [mul_self_nonneg a.im],
      by nlinarith [mul_self_nonneg a.re], by nlinarith [mul_self_nonneg a.re]⟩
  have hd_b : -1 ≤ d.re ∧ d.re ≤ 1 ∧ -1 ≤ d.im ∧ d.im ≤ 1 :=
    ⟨by nlinarith [mul_self_nonneg d.im], by nlinarith [mul_self_nonneg d.im],
      by nlinarith [mul_self_nonneg d.re], by nlinarith [mul_self_nonneg d.re]⟩
  have ha_cases : (a.re = 1 ∧ a.im = 0) ∨ (a.re = -1 ∧ a.im = 0) ∨
      (a.re = 0 ∧ a.im = 1) ∨ (a.re = 0 ∧ a.im = -1) := by
    have h1 : a.re = -1 ∨ a.re = 0 ∨ a.re = 1 := by omega
    have h2 : a.im = -1 ∨ a.im = 0 ∨ a.im = 1 := by omega
    rcases h1 with hr | hr | hr
    · rw [hr] at ha_sq
      exact Or.inr (Or.inl ⟨hr, by nlinarith⟩)
    · rw [hr] at ha_sq
      rcases h2 with hi | hi | hi
      · exact Or.inr (Or.inr (Or.inr ⟨hr, hi⟩))
      · exfalso
        rw [hi] at ha_sq
        omega
      · exact Or.inr (Or.inr (Or.inl ⟨hr, hi⟩))
    · rw [hr] at ha_sq
      exact Or.inl ⟨hr, by nlinarith⟩
  have hd_cases : (d.re = 1 ∧ d.im = 0) ∨ (d.re = -1 ∧ d.im = 0) ∨
      (d.re = 0 ∧ d.im = 1) ∨ (d.re = 0 ∧ d.im = -1) := by
    have h1 : d.re = -1 ∨ d.re = 0 ∨ d.re = 1 := by omega
    have h2 : d.im = -1 ∨ d.im = 0 ∨ d.im = 1 := by omega
    rcases h1 with hr | hr | hr
    · rw [hr] at hd_sq
      exact Or.inr (Or.inl ⟨hr, by nlinarith⟩)
    · rw [hr] at hd_sq
      rcases h2 with hi | hi | hi
      · exact Or.inr (Or.inr (Or.inr ⟨hr, hi⟩))
      · exfalso
        rw [hi] at hd_sq
        omega
      · exact Or.inr (Or.inr (Or.inl ⟨hr, hi⟩))
    · rw [hr] at hd_sq
      exact Or.inl ⟨hr, by nlinarith⟩
  have hparity : (a.re = d.re ∧ a.im = d.im) ∨ (a.re = -d.re ∧ a.im = -d.im) := by
    rcases ha_cases with ⟨har, hai⟩ | ⟨har, hai⟩ | ⟨har, hai⟩ | ⟨har, hai⟩
    · rcases hd_cases with ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩
      · omega
      · omega
      · omega
      · omega
    · rcases hd_cases with ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩
      · omega
      · omega
      · omega
      · omega
    · rcases hd_cases with ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩
      · omega
      · omega
      · omega
      · omega
    · rcases hd_cases with ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩ | ⟨hdr, hdi⟩
      · omega
      · omega
      · omega
      · omega
  rcases hparity with ⟨hrr, hii⟩ | ⟨hrr, hii⟩
  · left
    refine ⟨Zsqrtd.ext hrr hii, Zsqrtd.ext ?_ ?_⟩
    · simp only [Zsqrtd.re_zero]
      omega
    · simp only [Zsqrtd.im_zero]
      omega
  · right
    refine ⟨Zsqrtd.ext hrr hii, Zsqrtd.ext ?_ ?_⟩
    · simp only [Zsqrtd.re_neg, Zsqrtd.re_mul]
      omega
    · simp only [Zsqrtd.im_neg, Zsqrtd.im_mul]
      omega

private lemma skewDet5_classify_aut (g : integralUnitaryAut gaussianLatticeSkewDet5) :
    g.1.1 1 0 = 0 ∧ IsUnit (g.1.1 1 1) ∧
      ((g.1.1 0 0 = g.1.1 1 1 ∧ g.1.1 0 1 = 0) ∨
        (g.1.1 0 0 = -g.1.1 1 1 ∧ g.1.1 0 1 = -(⟨0, 1⟩ * g.1.1 1 1))) := by
  have h00_sum : (g.1.1 0 0 + ⟨0, 1⟩ * g.1.1 1 0).norm + (g.1.1 0 0).norm +
      2 * (g.1.1 1 0).norm = 2 := by
    have h00 := congrArg Zsqrtd.re (congrFun (congrFun g.2 0) 0)
    rw [skewDet5_entry00_re] at h00
    exact h00
  have hc_zero : g.1.1 1 0 = 0 := by
    by_contra hc_ne
    have hcp : 1 ≤ (g.1.1 1 0).norm := GaussianInt.norm_pos.mpr hc_ne
    have hnn_sum : 0 ≤ (g.1.1 0 0 + ⟨0, 1⟩ * g.1.1 1 0).norm := GaussianInt.norm_nonneg _
    have hnn_a : 0 ≤ (g.1.1 0 0).norm := GaussianInt.norm_nonneg _
    have ha0 : g.1.1 0 0 = 0 := GaussianInt.norm_eq_zero.mp (by omega)
    have hic_norm : (g.1.1 0 0 + ⟨0, 1⟩ * g.1.1 1 0).norm = (g.1.1 1 0).norm := by
      rw [ha0, zero_add, Zsqrtd.norm_mul]
      exact one_mul _
    omega
  have ha_norm : (g.1.1 0 0).norm = 1 := by
    rw [hc_zero, mul_zero, add_zero, Zsqrtd.norm_zero, mul_zero, add_zero] at h00_sum
    omega
  have hd_unit : IsUnit (g.1.1 1 1) := by
    have hdet_eq : g.1.1.det = g.1.1 0 0 * g.1.1 1 1 := by
      rw [Matrix.det_fin_two, hc_zero, mul_zero, sub_zero]
    have hdet_u : IsUnit g.1.1.det := (Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit
    rw [hdet_eq] at hdet_u
    exact isUnit_of_mul_isUnit_right hdet_u
  have hd_norm : (g.1.1 1 1).norm = 1 := (isUnit_gaussianInt_iff_norm_eq_one _).mp hd_unit
  have h01 : star (g.1.1 0 0) * (2 * g.1.1 0 1 + ⟨0, 1⟩ * g.1.1 1 1) = ⟨0, 1⟩ := by
    have h := congrFun (congrFun g.2 0) 1
    simp only [gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hc_zero, star_zero, zero_mul,
      add_zero] at h
    calc
      star (g.1.1 0 0) * (2 * g.1.1 0 1 + ⟨0, 1⟩ * g.1.1 1 1)
        = star (g.1.1 0 0) * 2 * g.1.1 0 1 + star (g.1.1 0 0) * ⟨0, 1⟩ * g.1.1 1 1 := by ring
      _ = ⟨0, 1⟩ := h
  have h2b : 2 * g.1.1 0 1 = ⟨0, 1⟩ * (g.1.1 0 0 - g.1.1 1 1) := by
    have ha_mul : g.1.1 0 0 * star (g.1.1 0 0) = 1 := by
      rw [← Zsqrtd.norm_eq_mul_conj, ha_norm, Int.cast_one]
    have hmul_a := congrArg (fun x ↦ g.1.1 0 0 * x) h01
    have hlhs : g.1.1 0 0 * (star (g.1.1 0 0) * (2 * g.1.1 0 1 + ⟨0, 1⟩ * g.1.1 1 1)) =
        2 * g.1.1 0 1 + ⟨0, 1⟩ * g.1.1 1 1 := by
      rw [← mul_assoc, ha_mul, one_mul]
    rw [hlhs] at hmul_a
    calc
      2 * g.1.1 0 1 = (2 * g.1.1 0 1 + ⟨0, 1⟩ * g.1.1 1 1) - ⟨0, 1⟩ * g.1.1 1 1 := by ring
      _ = g.1.1 0 0 * ⟨0, 1⟩ - ⟨0, 1⟩ * g.1.1 1 1 := by rw [hmul_a]
      _ = ⟨0, 1⟩ * (g.1.1 0 0 - g.1.1 1 1) := by ring
  exact ⟨hc_zero, hd_unit, gaussian_unit_diff_div_two ha_norm hd_norm h2b⟩

private lemma skewDet5Aut_mul_inv (d : GaussianIntˣ) (neg : Bool) :
    skewDet5AutMatrix d neg * skewDet5AutInvMatrix d neg = 1 := by
  have hd_mul : (d : GaussianInt) * star (d : GaussianInt) = 1 := by
    rw [← Zsqrtd.norm_eq_mul_conj,
      (isUnit_gaussianInt_iff_norm_eq_one _).mp d.isUnit, Int.cast_one]
  cases neg
  · refine ext_fin2_matrix ?_ ?_ ?_ ?_
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd_mul]
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd_mul]
  · refine ext_fin2_matrix ?_ ?_ ?_ ?_
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd_mul]
    · simp only [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        Fin.zero_ne_one, ↓reduceIte]
      ring
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd_mul]

private lemma skewDet5Aut_inv_mul (d : GaussianIntˣ) (neg : Bool) :
    skewDet5AutInvMatrix d neg * skewDet5AutMatrix d neg = 1 := by
  have hd_mul : star (d : GaussianInt) * (d : GaussianInt) = 1 := by
    rw [mul_comm, ← Zsqrtd.norm_eq_mul_conj,
      (isUnit_gaussianInt_iff_norm_eq_one _).mp d.isUnit, Int.cast_one]
  cases neg
  · refine ext_fin2_matrix ?_ ?_ ?_ ?_
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd_mul]
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd_mul]
  · refine ext_fin2_matrix ?_ ?_ ?_ ?_
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd_mul]
    · simp only [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        Fin.zero_ne_one, ↓reduceIte]
      ring
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [skewDet5AutMatrix, skewDet5AutInvMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd_mul]

private lemma skewDet5Aut_preserves_gram (d : GaussianIntˣ) (neg : Bool) :
    (skewDet5AutMatrix d neg)ᴴ * gaussianLatticeSkewDet5.gram * skewDet5AutMatrix d neg =
      gaussianLatticeSkewDet5.gram := by
  have hd_sq : (d : GaussianInt).re * (d : GaussianInt).re +
      (d : GaussianInt).im * (d : GaussianInt).im = 1 := by
    simpa [Zsqrtd.norm] using (isUnit_gaussianInt_iff_norm_eq_one (d : GaussianInt)).mp d.isUnit
  cases neg
  · refine ext_fin2_matrix ?_ ?_ ?_ ?_
    · refine Zsqrtd.ext ?_ ?_
      · simp only [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        simp
        nlinarith [hd_sq]
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        ring
    · refine Zsqrtd.ext ?_ ?_
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        ring
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        nlinarith [hd_sq]
    · refine Zsqrtd.ext ?_ ?_
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        ring
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        nlinarith [hd_sq]
    · refine Zsqrtd.ext ?_ ?_
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        nlinarith [hd_sq]
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        ring
  · refine ext_fin2_matrix ?_ ?_ ?_ ?_
    · refine Zsqrtd.ext ?_ ?_
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        nlinarith [hd_sq]
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        ring
    · refine Zsqrtd.ext ?_ ?_
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        ring
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        nlinarith [hd_sq]
    · refine Zsqrtd.ext ?_ ?_
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        ring
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        nlinarith [hd_sq]
    · refine Zsqrtd.ext ?_ ?_
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        nlinarith [hd_sq]
      · simp [skewDet5AutMatrix, gaussianLatticeSkewDet5, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply]
        ring

private noncomputable def skewDet5AutEquiv :
    (GaussianIntˣ × Bool) ≃ integralUnitaryAut gaussianLatticeSkewDet5 where
  toFun p :=
    ⟨⟨skewDet5AutMatrix p.1 p.2, skewDet5AutInvMatrix p.1 p.2,
        skewDet5Aut_mul_inv p.1 p.2, skewDet5Aut_inv_mul p.1 p.2⟩,
      skewDet5Aut_preserves_gram p.1 p.2⟩
  invFun g :=
    ((skewDet5_classify_aut g).2.1.unit, decide (g.1.1 0 0 ≠ g.1.1 1 1))
  left_inv p := by
    rcases p with ⟨d, neg⟩
    cases neg
    · exact Prod.ext (Units.ext (by simp [skewDet5AutMatrix])) (by simp [skewDet5AutMatrix])
    · have hne : -(d : GaussianInt) ≠ (d : GaussianInt) := by
        intro h
        have h2d : (2 : GaussianInt) * (d : GaussianInt) = 0 := by
          calc
            (2 : GaussianInt) * (d : GaussianInt) = (d : GaussianInt) + (d : GaussianInt) :=
              two_mul _
            _ = -(d : GaussianInt) + (d : GaussianInt) :=
              congrArg (fun x ↦ x + (d : GaussianInt)) h.symm
            _ = 0 := neg_add_cancel _
        have h2ne : (2 : GaussianInt) ≠ 0 := by decide
        exact d.ne_zero ((mul_eq_zero.mp h2d).resolve_left h2ne)
      exact Prod.ext (Units.ext (by simp [skewDet5AutMatrix])) (by simp [skewDet5AutMatrix, hne])
  right_inv g := by
    let cls := skewDet5_classify_aut g
    have hc0 : g.1.1 1 0 = 0 := cls.1
    have hd_u : IsUnit (g.1.1 1 1) := cls.2.1
    rcases cls.2.2 with ⟨ha_eq, hb0⟩ | ⟨ha_neg, hb_eq⟩
    · have hdec : decide (g.1.1 0 0 ≠ g.1.1 1 1) = false := decide_eq_false (not_not.mpr ha_eq)
      refine Subtype.ext (Units.ext ?_)
      change skewDet5AutMatrix hd_u.unit (decide (g.1.1 0 0 ≠ g.1.1 1 1)) = g.1.1
      rw [hdec]
      refine ext_fin2_matrix ?_ ?_ ?_ ?_
      · simp [skewDet5AutMatrix, ha_eq, IsUnit.unit_spec]
      · simp [skewDet5AutMatrix, hb0]
      · simp [skewDet5AutMatrix, hc0]
      · simp [skewDet5AutMatrix, IsUnit.unit_spec]
    · have hne : g.1.1 0 0 ≠ g.1.1 1 1 := by
        intro h
        have h2d : (2 : GaussianInt) * g.1.1 1 1 = 0 := by
          calc
            (2 : GaussianInt) * g.1.1 1 1 = g.1.1 1 1 + g.1.1 1 1 := two_mul _
            _ = g.1.1 0 0 + g.1.1 1 1 := congrArg (fun x ↦ x + g.1.1 1 1) h.symm
            _ = -g.1.1 1 1 + g.1.1 1 1 := congrArg (fun x ↦ x + g.1.1 1 1) ha_neg
            _ = 0 := neg_add_cancel _
        have h2ne : (2 : GaussianInt) ≠ 0 := by decide
        exact hd_u.ne_zero ((mul_eq_zero.mp h2d).resolve_left h2ne)
      have hdec : decide (g.1.1 0 0 ≠ g.1.1 1 1) = true := decide_eq_true hne
      refine Subtype.ext (Units.ext ?_)
      change skewDet5AutMatrix hd_u.unit (decide (g.1.1 0 0 ≠ g.1.1 1 1)) = g.1.1
      rw [hdec]
      refine ext_fin2_matrix ?_ ?_ ?_ ?_
      · simp [skewDet5AutMatrix, ha_neg, IsUnit.unit_spec]
      · simp [skewDet5AutMatrix, hb_eq, IsUnit.unit_spec]
      · simp [skewDet5AutMatrix, hc0]
      · simp [skewDet5AutMatrix, IsUnit.unit_spec]

/-- Exact order `|Aut(((2, i), (-i, 3)))| = 8` over `GaussianInt`
(`\label{thm:hl-det5-nonisometric-two-class}`). -/
theorem card_integralUnitaryAut_gaussianLatticeSkewDet5 :
    Nat.card (integralUnitaryAut gaussianLatticeSkewDet5) = 8 := by
  rw [Nat.card_congr skewDet5AutEquiv.symm, Nat.card_prod, card_gaussianInt_units]
  simp

/-- Exact Siegel–Minkowski–Braun genus mass `1/16 + 1/8 = 3/16` of the two-class determinant-`5`
Gaussian Hermitian genus `{gaussianLatticeDiag15, gaussianLatticeSkewDet5}`
(`\label{thm:hl-det5-nonisometric-two-class}`). -/
theorem concreteGenusMass_det5GaussianPair [DecidableEq (IntegralHermitianLattice GaussianInt 2)] :
    concreteGenusMass {gaussianLatticeDiag15, gaussianLatticeSkewDet5} = 3 / 16 := by
  rw [concreteGenusMass_pair gaussianLatticeDiag15_ne_skewDet5,
    card_integralUnitaryAut_gaussianLatticeDiag15,
    card_integralUnitaryAut_gaussianLatticeSkewDet5]
  norm_num

/-- At the split rational prime `5 = (2 + i)(2 - i)`, the determinant-`5` two-class Gaussian genus
mass equals `(5 + 1)` times the unimodular rank-`2` mass `1/32` (`6 * (1/32) = 3/16`)
(`\label{thm:hl-det5-nonisometric-two-class}`). -/
theorem concreteGenusMass_det5GaussianPair_eq_eulerFactor
    [DecidableEq (IntegralHermitianLattice GaussianInt 2)] :
    concreteGenusMass {gaussianLatticeDiag15, gaussianLatticeSkewDet5} =
      (5 + 1 : ℚ) * concreteGenusMass {stdGaussianLattice 2} := by
  rw [concreteGenusMass_det5GaussianPair, concreteGenusMass_stdGaussianLattice_two]
  norm_num

/-- Indefinite hyperbolic Hermitian Gram matrix `((0, 1), (1, 0))` of signature `(1, 1)` over
`GaussianInt` (`\label{def:hl-det5-genus-and-hyperbolic}`). -/
def hyperbolicGaussianGram : Matrix (Fin 2) (Fin 2) GaussianInt :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Right-inverse matrix identity for the unipotent imaginary shear `((1, k i), (0, 1))`
(`\label{def:hl-det5-genus-and-hyperbolic}`). -/
theorem hyperbolicGaussianShear_mul_inv (k : ℤ) :
    Matrix.of ![![(1 : GaussianInt), ⟨0, k⟩], ![0, 1]] *
      Matrix.of ![![(1 : GaussianInt), ⟨0, -k⟩], ![0, 1]] = 1 := by
  refine ext_fin2_matrix ?_ ?_ ?_ ?_
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine Zsqrtd.ext ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Left-inverse matrix identity for the unipotent imaginary shear `((1, k i), (0, 1))`
(`\label{def:hl-det5-genus-and-hyperbolic}`). -/
theorem hyperbolicGaussianShear_inv_mul (k : ℤ) :
    Matrix.of ![![(1 : GaussianInt), ⟨0, -k⟩], ![0, 1]] *
      Matrix.of ![![(1 : GaussianInt), ⟨0, k⟩], ![0, 1]] = 1 := by
  refine ext_fin2_matrix ?_ ?_ ?_ ?_
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine Zsqrtd.ext ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Unipotent imaginary shear `((1, k i), (0, 1)) ∈ GL_2(GaussianInt)` preserving
`hyperbolicGaussianGram` for every `k : ℤ` (`\label{def:hl-det5-genus-and-hyperbolic}`). -/
def hyperbolicGaussianShear (k : ℤ) : Matrix.GeneralLinearGroup (Fin 2) GaussianInt :=
  ⟨Matrix.of ![![1, ⟨0, k⟩], ![0, 1]], Matrix.of ![![1, ⟨0, -k⟩], ![0, 1]],
    hyperbolicGaussianShear_mul_inv k, hyperbolicGaussianShear_inv_mul k⟩

/-- Upper-right `(0, 1)` entry of `hyperbolicGaussianShear k` equals `k i`
(`\label{def:hl-det5-genus-and-hyperbolic}`). -/
@[scoped simp]
theorem hyperbolicGaussianShear_val_zero_one (k : ℤ) :
    (hyperbolicGaussianShear k).1 0 1 = ⟨0, k⟩ :=
  rfl

/-- Concrete non-identity rank-`2` integral isometry between `stdGaussianLattice 2` and its
sheared unimodular lattice along `hyperbolicGaussianShear 1`
(`\label{def:hl-det5-genus-and-hyperbolic}`). -/
theorem isIsometric_stdGaussianLattice_two_shear :
    IsIsometricHermitianLattice (stdGaussianLattice 2)
      ((stdGaussianLattice 2).congr (hyperbolicGaussianShear 1)) :=
  isIsometric_congr (stdGaussianLattice 2) (hyperbolicGaussianShear 1)

/-- `hyperbolicGaussianGram` is Hermitian over `GaussianInt`
(`\label{prop:hl-indefinite-hyperbolic-infinite-aut}`). -/
theorem isHermitian_hyperbolicGaussianGram : hyperbolicGaussianGram.IsHermitian :=
  ext_fin2_matrix rfl rfl rfl rfl

/-- Determinant of `hyperbolicGaussianGram` equals `-1`
(`\label{prop:hl-indefinite-hyperbolic-infinite-aut}`). -/
@[scoped simp]
theorem det_hyperbolicGaussianGram : hyperbolicGaussianGram.det = -1 := by
  simp [hyperbolicGaussianGram]

/-- `hyperbolicGaussianGram` is not positive-definite over `ℂ`
(`\label{prop:hl-indefinite-hyperbolic-infinite-aut}`). -/
theorem not_posDef_hyperbolicGaussianGram :
    ¬ Matrix.PosDef (hyperbolicGaussianGram.map GaussianInt.toComplex) := by
  intro hP
  have hne : Finsupp.single (0 : Fin 2) (1 : ℂ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have h00 : 0 < (hyperbolicGaussianGram.map GaussianInt.toComplex) 0 0 := by
    simpa using hP.2 hne
  have hz : (hyperbolicGaussianGram.map GaussianInt.toComplex) 0 0 = 0 := by
    simp [hyperbolicGaussianGram]
  rw [hz] at h00
  exact lt_irrefl 0 h00

/-- Every unipotent imaginary shear `hyperbolicGaussianShear k` (`k : ℤ`) preserves
`hyperbolicGaussianGram` (`\label{prop:hl-indefinite-hyperbolic-infinite-aut}`). -/
theorem hyperbolicGaussianShear_mem_unitaryAut (k : ℤ) :
    hyperbolicGaussianShear k ∈ matrixUnitaryAut hyperbolicGaussianGram := by
  change (hyperbolicGaussianShear k).1ᴴ * hyperbolicGaussianGram * (hyperbolicGaussianShear k).1 =
    hyperbolicGaussianGram
  refine ext_fin2_matrix ?_ ?_ ?_ ?_
  · simp [hyperbolicGaussianShear, hyperbolicGaussianGram, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply]
  · simp [hyperbolicGaussianShear, hyperbolicGaussianGram, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply]
  · simp [hyperbolicGaussianShear, hyperbolicGaussianGram, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply]
  · refine Zsqrtd.ext ?_ ?_
    · simp [hyperbolicGaussianShear, hyperbolicGaussianGram, Matrix.mul_apply, Fin.sum_univ_two,
        conjTranspose_apply]
    · simp [hyperbolicGaussianShear, hyperbolicGaussianGram, Matrix.mul_apply, Fin.sum_univ_two,
        conjTranspose_apply]

/-- The indefinite hyperbolic Hermitian lattice `((0, 1), (1, 0))` over `GaussianInt` has an
infinite integral unitary automorphism group, showing that positive-definiteness is essential for
finiteness of `integralUnitaryAut` (`\label{prop:hl-indefinite-hyperbolic-infinite-aut}`). -/
theorem infinite_matrixUnitaryAut_hyperbolicGaussianGram :
    Infinite (matrixUnitaryAut hyperbolicGaussianGram) := by
  refine Infinite.of_injective
    (fun k : ℤ ↦ ⟨hyperbolicGaussianShear k, hyperbolicGaussianShear_mem_unitaryAut k⟩) ?_
  intro k₁ k₂ h
  have hentry := congrFun (congrFun (congrArg (fun x ↦ x.1.1) h) 0) 1
  have him := congrArg Zsqrtd.im hentry
  simpa using him

end NumberTheory.HermitianLattices
