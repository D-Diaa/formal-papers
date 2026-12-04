module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BiquadraticQuadricRank.FunctionField
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurvePicardCone.TautologicalKhosla
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import TauCeti.FieldTheory.FunctionField.Different.Radical
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Biquadratic Kummer Function-Field Tower, Genus, and Local Invariants

Constructs the biquadratic Kummer tower
$k(t) \subset F_1 = k(t)(\sqrt{P_1/P_0}) \subset F_2 = F_1(\sqrt{P_2/P_0})$, proves that
$g(F_1) = s$ and $g(F_2) = 3s = \mathrm{khoslaGenus}(2, s)$ via two applications of the radical
genus formula, defines the pole divisor $D = (x_1)_\infty$ of degree $2(s + 1)$, and determines
the ramification index, valuations of $x_1$ and $x_2$, and divisor coefficients of $D$ at every
place of $F_2$.

## Main declarations

* `AlgebraicGeometry.BiquadF1`, `AlgebraicGeometry.biquadX1`, `AlgebraicGeometry.biquadX1_sq`
* `AlgebraicGeometry.biquadRad2InF1`, `AlgebraicGeometry.biquadPoly2`,
  `AlgebraicGeometry.biquadPoly2_irreducible`
* `AlgebraicGeometry.BiquadF2`, `AlgebraicGeometry.biquadX1'`, `AlgebraicGeometry.biquadX2`,
  `AlgebraicGeometry.biquadF2_isFunctionField`, `AlgebraicGeometry.biquadF2_genus`
* `AlgebraicGeometry.biquadD`, `AlgebraicGeometry.biquadD_coeff`,
  `AlgebraicGeometry.biquadD_degree`, `AlgebraicGeometry.biquadF2_local_invariants`
-/

public section

open Polynomial
open scoped IntermediateField

universe u

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry

section BiquadTowerDefs

variable (k : Type u) [Field k]

private theorem biquadZeroDiv_coeff_of_not_mem {s : ℕ} {j : Fin 3}
    {P : TauCeti.Place k (RatFunc k)} (hP : P ∉ (biquadZeroDiv k s j).support) :
    (biquadZeroDiv k s j).coeff P = 0 :=
  not_not.mp (TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff.not.mp hP)

/-- First quadratic layer `F₁ = k(t)(√(P₁/P₀))` of the biquadratic Kummer tower. -/
abbrev BiquadF1 (s : ℕ) : Type u := AdjoinRoot (biquadPoly1 k s)

/-- Canonical square-root generator `x₁ = √(P₁/P₀)` in `BiquadF1 k s`. -/
noncomputable def biquadX1 (s : ℕ) : BiquadF1 k s :=
  AdjoinRoot.root (biquadPoly1 k s)

theorem biquadX1_def (s : ℕ) :
    biquadX1 k s = AdjoinRoot.root (biquadPoly1 k s) := by
  rfl

/-- The generator `biquadX1 k s` satisfies `x₁ ^ 2 = biquadRad1 k s`. -/
@[simp]
theorem biquadX1_sq (s : ℕ) :
    biquadX1 k s ^ 2 = algebraMap (RatFunc k) (BiquadF1 k s) (biquadRad1 k s) := by
  have h : eval₂ (AdjoinRoot.of (biquadPoly1 k s)) (biquadX1 k s)
      (X ^ 2 - C (biquadRad1 k s)) = 0 := by
    rw [← biquadPoly1_def]
    exact AdjoinRoot.eval₂_root (biquadPoly1 k s)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.mp h

/-- Image of the second radicand `biquadRad2 k s` in `BiquadF1 k s`. -/
noncomputable def biquadRad2InF1 (s : ℕ) : BiquadF1 k s :=
  algebraMap (RatFunc k) (BiquadF1 k s) (biquadRad2 k s)

theorem biquadRad2InF1_def (s : ℕ) :
    biquadRad2InF1 k s = algebraMap (RatFunc k) (BiquadF1 k s) (biquadRad2 k s) := by
  rfl

/-- The defining binomial `X ^ 2 - C (biquadRad2InF1 k s)` of the second quadratic layer. -/
noncomputable def biquadPoly2 (s : ℕ) : (BiquadF1 k s)[X] :=
  X ^ 2 - C (biquadRad2InF1 k s)

theorem biquadPoly2_def (s : ℕ) :
    biquadPoly2 k s = X ^ 2 - C (biquadRad2InF1 k s) := by
  rfl

/-- Top biquadratic function field `F₂ = F₁(√(P₂/P₀))` of the Kummer tower. -/
abbrev BiquadF2 (s : ℕ) : Type u := AdjoinRoot (biquadPoly2 k s)

/-- Image of the first generator `biquadX1 k s` inside `BiquadF2 k s`. -/
noncomputable def biquadX1' (s : ℕ) : BiquadF2 k s :=
  algebraMap (BiquadF1 k s) (BiquadF2 k s) (biquadX1 k s)

theorem biquadX1'_def (s : ℕ) :
    biquadX1' k s = algebraMap (BiquadF1 k s) (BiquadF2 k s) (biquadX1 k s) := by
  rfl

/-- Canonical second square-root generator `x₂ = √(P₂/P₀)` in `BiquadF2 k s`. -/
noncomputable def biquadX2 (s : ℕ) : BiquadF2 k s :=
  AdjoinRoot.root (biquadPoly2 k s)

theorem biquadX2_def (s : ℕ) :
    biquadX2 k s = AdjoinRoot.root (biquadPoly2 k s) := by
  rfl

/-- The generator `biquadX2 k s` satisfies `x₂ ^ 2 = biquadRad2InF1 k s`. -/
@[simp]
theorem biquadX2_sq (s : ℕ) :
    biquadX2 k s ^ 2 = algebraMap (BiquadF1 k s) (BiquadF2 k s) (biquadRad2InF1 k s) := by
  have h : eval₂ (AdjoinRoot.of (biquadPoly2 k s)) (biquadX2 k s)
      (X ^ 2 - C (biquadRad2InF1 k s)) = 0 := by
    rw [← biquadPoly2_def]
    exact AdjoinRoot.eval₂_root (biquadPoly2 k s)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.mp h

/-- The generator `biquadX1' k s` satisfies `(x₁') ^ 2 = biquadRad1 k s` in `BiquadF2 k s`. -/
@[simp]
theorem biquadX1'_sq (s : ℕ) :
    biquadX1' k s ^ 2 = algebraMap (RatFunc k) (BiquadF2 k s) (biquadRad1 k s) := by
  rw [biquadX1', ← map_pow, biquadX1_sq,
    ← IsScalarTower.algebraMap_apply (RatFunc k) (BiquadF1 k s)]

/-- The generator `biquadX2 k s` satisfies `x₂ ^ 2 = biquadRad2 k s` in `BiquadF2 k s`. -/
theorem biquadX2_sq_rat (s : ℕ) :
    biquadX2 k s ^ 2 = algebraMap (RatFunc k) (BiquadF2 k s) (biquadRad2 k s) := by
  rw [biquadX2_sq, biquadRad2InF1, ← IsScalarTower.algebraMap_apply (RatFunc k) (BiquadF1 k s)]

end BiquadTowerDefs

section BiquadTower

variable (k : Type u) [Field k] [CharZero k]

/-- Irreducibility fact for `biquadPoly1 k s`, giving a field structure on `BiquadF1 k s`. -/
instance biquadPoly1_fact (s : ℕ) : Fact (Irreducible (biquadPoly1 k s)) :=
  ⟨biquadPoly1_irreducible k s⟩

private theorem biquadF1_adjoin_eq_top (s : ℕ) :
    (RatFunc k)⟮biquadX1 k s⟯ = ⊤ :=
  IntermediateField.adjoin_root_eq_top (biquadPoly1 k s)

private theorem biquadF1_finrank (s : ℕ) :
    Module.finrank (RatFunc k) (BiquadF1 k s) = 2 := by
  have hne : biquadPoly1 k s ≠ 0 := (biquadPoly1_irreducible k s).ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim hne, biquadPoly1_def,
    natDegree_X_pow_sub_C]

private instance biquadF1_finiteDimensional (s : ℕ) :
    FiniteDimensional (RatFunc k) (BiquadF1 k s) :=
  Module.finite_of_finrank_pos (by rw [biquadF1_finrank]; norm_num)

private instance biquadF1_isSeparable (s : ℕ) :
    Algebra.IsSeparable (RatFunc k) (BiquadF1 k s) := by
  have h2K : ((2 : ℕ) : RatFunc k) ≠ 0 := by norm_num
  exact TauCeti.isSeparable_of_pow_eq_of_adjoin_eq_top h2K (biquadX1_sq k s)
    (biquadF1_adjoin_eq_top k s)

private theorem biquadF1_isFunctionField (s : ℕ) :
    TauCeti.IsFunctionField k (BiquadF1 k s) :=
  (TauCeti.IsFunctionField.ratFunc k).finite_extension

private theorem biquadF1_ramificationIdx_of_mem {s : ℕ} (Q : TauCeti.Place k (BiquadF1 k s))
    (hQ : Q.restrict k (RatFunc k) ∈ (biquadZeroDiv k s 0).support ∨
      Q.restrict k (RatFunc k) ∈ (biquadZeroDiv k s 1).support) :
    Q.ramificationIdx (RatFunc k) = 2 := by
  have h2k : ((2 : ℕ) : k) ≠ 0 := by norm_num
  rw [TauCeti.Place.ramificationIdx_eq_of_pow_eq_of_prime k (RatFunc k) (P' := Q) Nat.prime_two
    (biquadF1_adjoin_eq_top k s) (biquadX1_sq k s) h2k]
  have hdisj := biquadZeroDiv_disjoint k (s := s) (j₁ := 0) (j₂ := 1) (by decide)
  rw [biquadRad1_ord]
  rcases hQ with h0 | h1
  · have h1 : Q.restrict k (RatFunc k) ∉ (biquadZeroDiv k s 1).support :=
      Finset.disjoint_left.mp hdisj h0
    rw [biquadZeroDiv_coeff_of_mem k h0, biquadZeroDiv_coeff_of_not_mem k h1]
    norm_num
  · have h0 : Q.restrict k (RatFunc k) ∉ (biquadZeroDiv k s 0).support :=
      Finset.disjoint_right.mp hdisj h1
    rw [biquadZeroDiv_coeff_of_mem k h1, biquadZeroDiv_coeff_of_not_mem k h0]
    norm_num

private theorem biquadF1_ramificationIdx_of_not_mem {s : ℕ} (Q : TauCeti.Place k (BiquadF1 k s))
    (h0 : Q.restrict k (RatFunc k) ∉ (biquadZeroDiv k s 0).support)
    (h1 : Q.restrict k (RatFunc k) ∉ (biquadZeroDiv k s 1).support) :
    Q.ramificationIdx (RatFunc k) = 1 := by
  have h2k : ((2 : ℕ) : k) ≠ 0 := by norm_num
  rw [TauCeti.Place.ramificationIdx_eq_of_pow_eq_of_prime k (RatFunc k) (P' := Q) Nat.prime_two
    (biquadF1_adjoin_eq_top k s) (biquadX1_sq k s) h2k]
  rw [biquadRad1_ord, biquadZeroDiv_coeff_of_not_mem k h0, biquadZeroDiv_coeff_of_not_mem k h1]
  norm_num

private theorem biquadF1_genus (s : ℕ) : TauCeti.genus k (BiquadF1 k s) = s := by
  classical
  have h2k : ((2 : ℕ) : k) ≠ 0 := by norm_num
  let S1 := (biquadZeroDiv k s 0).support ∪ (biquadZeroDiv k s 1).support
  have hS1 : ∀ P ∉ S1, ((2 : ℕ) : ℤ) ∣ P.ord (biquadRad1 k s) := by
    intro P hP
    simp only [S1, Finset.mem_union, not_or] at hP
    rw [biquadRad1_ord, biquadZeroDiv_coeff_of_not_mem k hP.1,
      biquadZeroDiv_coeff_of_not_mem k hP.2, sub_self]
    exact dvd_zero _
  let P1 := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (((1 * (s + 1) : ℕ) : k)))
  have hP1 : Int.gcd ((2 : ℕ) : ℤ) (P1.ord (biquadRad1 k s)) = 1 := by
    have h1 : P1.ord (biquadRad1 k s) = 1 := by
      rw [biquadRad1_def]
      exact (biquadRad_ord_root k s 1 (by decide)).1
    rw [h1]; rfl
  have hg1 := TauCeti.two_mul_genus_eq_of_pow_eq_of_gcd_ord_eq_one_ratFunc
    (biquadF1_adjoin_eq_top k s) (biquadX1_sq k s) h2k S1 hS1 P1 hP1
  have hdisj01 := biquadZeroDiv_disjoint k (s := s) (j₁ := 0) (j₂ := 1) (by decide)
  have hsum_deg : ∀ j : Fin 3,
      ∑ P ∈ (biquadZeroDiv k s j).support, (P.degree : ℤ) = ((s + 1 : ℕ) : ℤ) := by
    intro j
    have hd := biquadZeroDiv_degree k s j
    rw [TauCeti.Divisor.degree_apply, Finsupp.sum] at hd
    rw [← hd]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    change (P.degree : ℤ) = (biquadZeroDiv k s j).coeff P * (P.degree : ℤ)
    rw [biquadZeroDiv_coeff_of_mem k hP, one_mul]
  have hterm : ∀ P ∈ S1,
      (((2 : ℕ) : ℤ) - ↑(Int.gcd ((2 : ℕ) : ℤ) (P.ord (biquadRad1 k s)))) *
        (P.degree : ℤ) = (P.degree : ℤ) := by
    intro P hP
    rw [biquadRad1_ord]
    rcases Finset.mem_union.mp hP with h0 | h1
    · have h1' : P ∉ (biquadZeroDiv k s 1).support := Finset.disjoint_left.mp hdisj01 h0
      rw [biquadZeroDiv_coeff_of_mem k h0, biquadZeroDiv_coeff_of_not_mem k h1']
      norm_num
    · have h0' : P ∉ (biquadZeroDiv k s 0).support := Finset.disjoint_right.mp hdisj01 h1
      rw [biquadZeroDiv_coeff_of_mem k h1, biquadZeroDiv_coeff_of_not_mem k h0']
      norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_union hdisj01, hsum_deg 0, hsum_deg 1] at hg1
  omega

private theorem biquadF1_ord_rad2 (s : ℕ) (Q : TauCeti.Place k (BiquadF1 k s)) :
    Q.ord (biquadRad2InF1 k s) =
      (biquadZeroDiv k s 2).coeff (Q.restrict k (RatFunc k)) -
        2 * (biquadZeroDiv k s 0).coeff (Q.restrict k (RatFunc k)) := by
  rw [biquadRad2InF1, TauCeti.Place.ord_algebraMap_restrict k (RatFunc k) Q, biquadRad2_ord]
  have hdisj20 := biquadZeroDiv_disjoint k (s := s) (j₁ := 2) (j₂ := 0) (by decide)
  have hdisj21 := biquadZeroDiv_disjoint k (s := s) (j₁ := 2) (j₂ := 1) (by decide)
  by_cases h2 : Q.restrict k (RatFunc k) ∈ (biquadZeroDiv k s 2).support
  · have h0 : Q.restrict k (RatFunc k) ∉ (biquadZeroDiv k s 0).support :=
      Finset.disjoint_left.mp hdisj20 h2
    have h1 : Q.restrict k (RatFunc k) ∉ (biquadZeroDiv k s 1).support :=
      Finset.disjoint_left.mp hdisj21 h2
    have hram : Q.ramificationIdx (RatFunc k) = 1 :=
      biquadF1_ramificationIdx_of_not_mem k Q h0 h1
    rw [hram, biquadZeroDiv_coeff_of_mem k h2, biquadZeroDiv_coeff_of_not_mem k h0]
    norm_num
  · by_cases h0 : Q.restrict k (RatFunc k) ∈ (biquadZeroDiv k s 0).support
    · have hram : Q.ramificationIdx (RatFunc k) = 2 :=
        biquadF1_ramificationIdx_of_mem k Q (Or.inl h0)
      rw [hram, biquadZeroDiv_coeff_of_not_mem k h2, biquadZeroDiv_coeff_of_mem k h0]
      norm_num
    · rw [biquadZeroDiv_coeff_of_not_mem k h2, biquadZeroDiv_coeff_of_not_mem k h0]
      ring

private theorem biquadF1_exists_place_ord_rad2_eq_one (s : ℕ) :
    ∃ Q : TauCeti.Place k (BiquadF1 k s), Q.ord (biquadRad2InF1 k s) = 1 := by
  let P2 : TauCeti.Place k (RatFunc k) :=
    TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (((2 * (s + 1) : ℕ) : k)))
  have hP2 := biquadRad_ord_root k s 2 (by decide)
  obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
    (k' := k) (F' := BiquadF1 k s) (TauCeti.IsFunctionField.ratFunc k)
    (biquadF1_isFunctionField k s) P2
  have hQ' : Q.restrict k (RatFunc k) = P2 := hQ
  refine ⟨Q, ?_⟩
  rw [biquadF1_ord_rad2, hQ']
  have hmem2 : P2 ∈ (biquadZeroDiv k s 2).support := by
    have hnot0 : P2 ∉ (biquadZeroDiv k s 0).support := hP2.2 0 (by decide)
    have h1 := hP2.1
    rw [biquadRad_ord, biquadZeroDiv_coeff_of_not_mem k hnot0, sub_zero] at h1
    rw [Finsupp.mem_support_iff]
    change (biquadZeroDiv k s 2).coeff P2 ≠ 0
    rw [h1]; norm_num
  rw [biquadZeroDiv_coeff_of_mem k hmem2,
    biquadZeroDiv_coeff_of_not_mem k (hP2.2 0 (by decide))]
  norm_num

/-- The defining binomial `biquadPoly2 k s` is irreducible over `BiquadF1 k s`. -/
theorem biquadPoly2_irreducible (s : ℕ) : Irreducible (biquadPoly2 k s) := by
  obtain ⟨Q, hQ⟩ := biquadF1_exists_place_ord_rad2_eq_one k s
  refine Q.valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one two_ne_zero ?_
  rw [TauCeti.Place.ord_valuation, hQ]
  rfl

/-- Irreducibility fact for `biquadPoly2 k s`, giving a field structure on `BiquadF2 k s`. -/
instance biquadPoly2_fact (s : ℕ) : Fact (Irreducible (biquadPoly2 k s)) :=
  ⟨biquadPoly2_irreducible k s⟩

/-- The generator `biquadX1' k s` is nonzero in `BiquadF2 k s`. -/
@[simp]
theorem biquadX1'_ne_zero (s : ℕ) : biquadX1' k s ≠ 0 := by
  intro h0
  have h := biquadX1'_sq k s
  rw [h0, zero_pow two_ne_zero] at h
  exact biquadRad1_ne_zero k s ((algebraMap (RatFunc k) (BiquadF2 k s)).injective
    (by rw [← h, map_zero]))

/-- The generator `biquadX2 k s` is nonzero in `BiquadF2 k s`. -/
@[simp]
theorem biquadX2_ne_zero (s : ℕ) : biquadX2 k s ≠ 0 := by
  intro h0
  have h := biquadX2_sq_rat k s
  rw [h0, zero_pow two_ne_zero] at h
  exact biquadRad2_ne_zero k s ((algebraMap (RatFunc k) (BiquadF2 k s)).injective
    (by rw [← h, map_zero]))

private theorem biquadF2_adjoin_eq_top (s : ℕ) :
    (BiquadF1 k s)⟮biquadX2 k s⟯ = ⊤ :=
  IntermediateField.adjoin_root_eq_top (biquadPoly2 k s)

private theorem biquadF2_finrank_F1 (s : ℕ) :
    Module.finrank (BiquadF1 k s) (BiquadF2 k s) = 2 := by
  have hne : biquadPoly2 k s ≠ 0 := (biquadPoly2_irreducible k s).ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim hne, biquadPoly2,
    natDegree_X_pow_sub_C]

private instance biquadF2_finiteDimensional_F1 (s : ℕ) :
    FiniteDimensional (BiquadF1 k s) (BiquadF2 k s) :=
  Module.finite_of_finrank_pos (by rw [biquadF2_finrank_F1]; norm_num)

/-- `BiquadF2 k s` is finite-dimensional over `RatFunc k`. -/
instance biquadF2_finiteDimensional_K (s : ℕ) :
    FiniteDimensional (RatFunc k) (BiquadF2 k s) :=
  FiniteDimensional.trans (RatFunc k) (BiquadF1 k s) (BiquadF2 k s)

private theorem biquadF2_finrank_K (s : ℕ) :
    Module.finrank (RatFunc k) (BiquadF2 k s) = 4 := by
  rw [← Module.finrank_mul_finrank (RatFunc k) (BiquadF1 k s) (BiquadF2 k s),
    biquadF1_finrank, biquadF2_finrank_F1]

private instance biquadF2_isSeparable_F1 (s : ℕ) :
    Algebra.IsSeparable (BiquadF1 k s) (BiquadF2 k s) := by
  have h2F1 : ((2 : ℕ) : BiquadF1 k s) ≠ 0 := by
    rw [← map_natCast (algebraMap k (BiquadF1 k s))]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  exact TauCeti.isSeparable_of_pow_eq_of_adjoin_eq_top h2F1 (biquadX2_sq k s)
    (biquadF2_adjoin_eq_top k s)

/-- `BiquadF2 k s` is an algebraic function field over `k`. -/
theorem biquadF2_isFunctionField (s : ℕ) :
    TauCeti.IsFunctionField k (BiquadF2 k s) :=
  (biquadF1_isFunctionField k s).finite_extension

/-- Over an algebraically closed field of characteristic zero, `BiquadF2 k s` has genus `3s`. -/
theorem biquadF2_genus [IsAlgClosed k] (s : ℕ) :
    TauCeti.genus k (BiquadF2 k s) = khoslaGenus 2 s := by
  classical
  have h2k : ((2 : ℕ) : k) ≠ 0 := by norm_num
  let C2 := TauCeti.Divisor.conorm k (BiquadF1 k s) (biquadZeroDiv k s 2)
  let S2 := C2.support
  have hmemS2 : ∀ Q : TauCeti.Place k (BiquadF1 k s),
      Q ∈ S2 ↔ Q.restrict k (RatFunc k) ∈ (biquadZeroDiv k s 2).support := fun Q ↦
    TauCeti.Divisor.mem_support_conorm_iff k (BiquadF1 k s)
  have hS2 : ∀ Q ∉ S2, ((2 : ℕ) : ℤ) ∣ Q.ord (biquadRad2InF1 k s) := by
    intro Q hQ
    rw [biquadF1_ord_rad2, biquadZeroDiv_coeff_of_not_mem k ((hmemS2 Q).not.mp hQ), zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  obtain ⟨Qr, hQr⟩ := biquadF1_exists_place_ord_rad2_eq_one k s
  have hex1 : IsIntegrallyClosedIn k (BiquadF1 k s) :=
    TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
      (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k (BiquadF1 k s)))
  have hg2 := TauCeti.two_mul_genus_sub_two_eq_of_pow_eq_of_gcd_ord_eq_one
    (biquadF1_isFunctionField k s) hex1 (biquadF2_adjoin_eq_top k s) (biquadX2_sq k s) h2k
    S2 hS2 Qr (by rw [hQr]; rfl)
  have hdisj20 := biquadZeroDiv_disjoint k (s := s) (j₁ := 2) (j₂ := 0) (by decide)
  have hdisj21 := biquadZeroDiv_disjoint k (s := s) (j₁ := 2) (j₂ := 1) (by decide)
  have hsumS2 :
      ∑ Q ∈ S2,
        (((2 : ℕ) : ℤ) - ↑(Int.gcd ((2 : ℕ) : ℤ) (Q.ord (biquadRad2InF1 k s)))) *
          (Q.degree : ℤ) = TauCeti.Divisor.degree C2 := by
    rw [TauCeti.Divisor.degree_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    have hQ2 : Q.restrict k (RatFunc k) ∈ (biquadZeroDiv k s 2).support := (hmemS2 Q).mp hQ
    have hQ0 : Q.restrict k (RatFunc k) ∉ (biquadZeroDiv k s 0).support :=
      Finset.disjoint_left.mp hdisj20 hQ2
    have hQ1 : Q.restrict k (RatFunc k) ∉ (biquadZeroDiv k s 1).support :=
      Finset.disjoint_left.mp hdisj21 hQ2
    have hordQ : Q.ord (biquadRad2InF1 k s) = 1 := by
      rw [biquadF1_ord_rad2, biquadZeroDiv_coeff_of_mem k hQ2,
        biquadZeroDiv_coeff_of_not_mem k hQ0]
      norm_num
    have hramQ : Q.ramificationIdx (RatFunc k) = 1 :=
      biquadF1_ramificationIdx_of_not_mem k Q hQ0 hQ1
    change (((2 : ℕ) : ℤ) - ↑(Int.gcd ((2 : ℕ) : ℤ) (Q.ord (biquadRad2InF1 k s)))) *
      (Q.degree : ℤ) = C2.coeff Q * (Q.degree : ℤ)
    rw [TauCeti.Divisor.coeff_conorm, hramQ, biquadZeroDiv_coeff_of_mem k hQ2, hordQ]
    norm_num
  have hdegC2 : TauCeti.Divisor.degree C2 = 2 * ((s + 1 : ℕ) : ℤ) := by
    have h := TauCeti.Divisor.finrank_mul_degree_conorm (k' := k) (F' := BiquadF1 k s)
      (TauCeti.IsFunctionField.ratFunc k) (biquadZeroDiv k s 2)
    rw [Module.finrank_self, Nat.cast_one, one_mul, biquadF1_finrank, biquadZeroDiv_degree] at h
    exact h
  rw [biquadF1_genus, hsumS2, hdegC2] at hg2
  rw [khoslaGenus_def]
  omega

/-- The pole divisor `D = (x₁')_∞` on `BiquadF2 k s`. -/
noncomputable def biquadD (s : ℕ) : TauCeti.Divisor k (BiquadF2 k s) :=
  TauCeti.Divisor.poles (biquadF2_isFunctionField k s)
    (Units.mk0 (biquadX1' k s) (biquadX1'_ne_zero k s))

/-- At any place `P'` of `BiquadF2 k s`, the coefficient of `biquadD k s` is
`max (-P'.ord (biquadX1' k s)) 0`. -/
theorem biquadD_coeff (s : ℕ) (P' : TauCeti.Place k (BiquadF2 k s)) :
    (biquadD k s).coeff P' = -P'.ord (biquadX1' k s) ⊔ 0 := by
  rw [biquadD, TauCeti.Divisor.coeff_poles, Units.val_mk0]

private theorem biquadD_two_nsmul (s : ℕ) :
    2 • biquadD k s = TauCeti.Divisor.conorm k (BiquadF2 k s) (biquadZeroDiv k s 0) := by
  have h1 : 2 • biquadD k s =
      TauCeti.Divisor.poles (biquadF2_isFunctionField k s)
        (Units.mk0 (biquadX1' k s) (biquadX1'_ne_zero k s) ^ 2) :=
    (TauCeti.Divisor.poles_pow (biquadF2_isFunctionField k s) _ 2).symm
  have hunit : (Units.mk0 (biquadX1' k s) (biquadX1'_ne_zero k s) ^ 2 : (BiquadF2 k s)ˣ) =
      Units.map (algebraMap (RatFunc k) (BiquadF2 k s) : RatFunc k →* BiquadF2 k s)
        (Units.mk0 (biquadRad1 k s) (biquadRad1_ne_zero k s)) := by
    ext; exact biquadX1'_sq k s
  rw [h1, hunit, ← TauCeti.Divisor.conorm_poles k (BiquadF2 k s)
    (TauCeti.IsFunctionField.ratFunc k) (biquadF2_isFunctionField k s)]
  congr 1
  refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun P ↦ ?_
  rw [TauCeti.Divisor.coeff_poles, Units.val_mk0, biquadRad1_ord]
  have hdisj01 := biquadZeroDiv_disjoint k (s := s) (j₁ := 0) (j₂ := 1) (by decide)
  by_cases h0 : P ∈ (biquadZeroDiv k s 0).support
  · have h1' : P ∉ (biquadZeroDiv k s 1).support := Finset.disjoint_left.mp hdisj01 h0
    rw [biquadZeroDiv_coeff_of_mem k h0, biquadZeroDiv_coeff_of_not_mem k h1']; norm_num
  · by_cases h1' : P ∈ (biquadZeroDiv k s 1).support
    · rw [biquadZeroDiv_coeff_of_not_mem k h0, biquadZeroDiv_coeff_of_mem k h1']; norm_num
    · rw [biquadZeroDiv_coeff_of_not_mem k h0, biquadZeroDiv_coeff_of_not_mem k h1']; norm_num

/-- The pole divisor `biquadD k s` has degree `khoslaDegree 2 s = 2(s + 1)`. -/
@[simp]
theorem biquadD_degree (s : ℕ) :
    TauCeti.Divisor.degree (biquadD k s) = (khoslaDegree 2 s : ℤ) := by
  have h := congrArg TauCeti.Divisor.degree (biquadD_two_nsmul k s)
  rw [map_nsmul, nsmul_eq_mul] at h
  have hcon := TauCeti.Divisor.finrank_mul_degree_conorm (k' := k) (F' := BiquadF2 k s)
    (TauCeti.IsFunctionField.ratFunc k) (biquadZeroDiv k s 0)
  rw [Module.finrank_self, Nat.cast_one, one_mul, biquadF2_finrank_K, biquadZeroDiv_degree] at hcon
  rw [hcon] at h
  rw [khoslaDegree_def]
  omega

private theorem biquadF2_ramificationIdx_F1 {s : ℕ} (P' : TauCeti.Place k (BiquadF2 k s)) :
    (P'.restrict k (RatFunc k) ∈ (biquadZeroDiv k s 2).support →
      P'.ramificationIdx (BiquadF1 k s) = 2) ∧
    (P'.restrict k (RatFunc k) ∉ (biquadZeroDiv k s 2).support →
      P'.ramificationIdx (BiquadF1 k s) = 1) := by
  have h2k : ((2 : ℕ) : k) ≠ 0 := by norm_num
  have hQP : (P'.restrict k (BiquadF1 k s)).restrict k (RatFunc k) = P'.restrict k (RatFunc k) :=
    TauCeti.Place.restrict_restrict P'
  have hbase := TauCeti.Place.ramificationIdx_eq_of_pow_eq_of_prime k (BiquadF1 k s) (P' := P')
    Nat.prime_two (biquadF2_adjoin_eq_top k s) (biquadX2_sq k s) h2k
  rw [biquadF1_ord_rad2, hQP] at hbase
  have hdisj20 := biquadZeroDiv_disjoint k (s := s) (j₁ := 2) (j₂ := 0) (by decide)
  constructor
  · intro h2
    have h0 : P'.restrict k (RatFunc k) ∉ (biquadZeroDiv k s 0).support :=
      Finset.disjoint_left.mp hdisj20 h2
    rw [biquadZeroDiv_coeff_of_mem k h2, biquadZeroDiv_coeff_of_not_mem k h0] at hbase
    simpa using hbase
  · intro h2
    rw [biquadZeroDiv_coeff_of_not_mem k h2, zero_sub] at hbase
    have hdvd :
        ((2 : ℕ) : ℤ) ∣ -(2 * (biquadZeroDiv k s 0).coeff (P'.restrict k (RatFunc k))) :=
      dvd_neg.mpr (dvd_mul_right _ _)
    simpa [hdvd] using hbase

/-- Local ramification index over `RatFunc k`, valuations of `biquadX1'` and `biquadX2`, and
coefficient of `biquadD` at any place `P'` of `BiquadF2 k s`, split by whether its restriction to
`RatFunc k` lies in the zero support of `P_0`, `P_1`, `P_2`, or none of them. -/
theorem biquadF2_local_invariants {s : ℕ} (P' : TauCeti.Place k (BiquadF2 k s)) :
    let P := P'.restrict k (RatFunc k)
    (P ∈ (biquadZeroDiv k s 0).support →
      P'.ramificationIdx (RatFunc k) = 2 ∧
      P'.ord (biquadX1' k s) = -1 ∧ P'.ord (biquadX2 k s) = -1 ∧
      (biquadD k s).coeff P' = 1) ∧
    (P ∈ (biquadZeroDiv k s 1).support →
      P'.ramificationIdx (RatFunc k) = 2 ∧
      P'.ord (biquadX1' k s) = 1 ∧ P'.ord (biquadX2 k s) = 0 ∧
      (biquadD k s).coeff P' = 0) ∧
    (P ∈ (biquadZeroDiv k s 2).support →
      P'.ramificationIdx (RatFunc k) = 2 ∧
      P'.ord (biquadX1' k s) = 0 ∧ P'.ord (biquadX2 k s) = 1 ∧
      (biquadD k s).coeff P' = 0) ∧
    (P ∉ (biquadZeroDiv k s 0).support → P ∉ (biquadZeroDiv k s 1).support →
      P ∉ (biquadZeroDiv k s 2).support →
      P'.ramificationIdx (RatFunc k) = 1 ∧
      P'.ord (biquadX1' k s) = 0 ∧ P'.ord (biquadX2 k s) = 0 ∧
      (biquadD k s).coeff P' = 0) := by
  let Q := P'.restrict k (BiquadF1 k s)
  have hQP : Q.restrict k (RatFunc k) = P'.restrict k (RatFunc k) :=
    TauCeti.Place.restrict_restrict P'
  have hram_tot :
      P'.ramificationIdx (RatFunc k) =
        P'.ramificationIdx (BiquadF1 k s) * Q.ramificationIdx (RatFunc k) :=
    TauCeti.Place.ramificationIdx_restrict_mul (k₁ := k) (F₀ := RatFunc k)
      (F₁ := BiquadF1 k s) P'
  have hram2 := biquadF2_ramificationIdx_F1 k P'
  have hord1 : (2 : ℤ) * P'.ord (biquadX1' k s) =
      (P'.ramificationIdx (RatFunc k) : ℤ) *
        (P'.restrict k (RatFunc k)).ord (biquadRad1 k s) := by
    have h := P'.ord_pow (biquadX1' k s) 2
    rw [biquadX1'_sq, TauCeti.Place.ord_algebraMap_restrict k (RatFunc k) P'] at h
    exact_mod_cast h.symm
  have hord2 : (2 : ℤ) * P'.ord (biquadX2 k s) =
      (P'.ramificationIdx (RatFunc k) : ℤ) *
        (P'.restrict k (RatFunc k)).ord (biquadRad2 k s) := by
    have h := P'.ord_pow (biquadX2 k s) 2
    rw [biquadX2_sq_rat, TauCeti.Place.ord_algebraMap_restrict k (RatFunc k) P'] at h
    exact_mod_cast h.symm
  have hD_eq : (biquadD k s).coeff P' = -P'.ord (biquadX1' k s) ⊔ 0 := biquadD_coeff k s P'
  have hdisj01 := biquadZeroDiv_disjoint k (s := s) (j₁ := 0) (j₂ := 1) (by decide)
  have hdisj02 := biquadZeroDiv_disjoint k (s := s) (j₁ := 0) (j₂ := 2) (by decide)
  have hdisj12 := biquadZeroDiv_disjoint k (s := s) (j₁ := 1) (j₂ := 2) (by decide)
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_, fun h0 h1 h2 ↦ ?_⟩
  · have h1 := Finset.disjoint_left.mp hdisj01 h0
    have h2 := Finset.disjoint_left.mp hdisj02 h0
    have hram : P'.ramificationIdx (RatFunc k) = 2 := by
      rw [hram_tot, hram2.2 h2,
        biquadF1_ramificationIdx_of_mem k Q (Or.inl (by rw [hQP]; exact h0))]
    rw [hram, biquadRad1_ord, biquadZeroDiv_coeff_of_not_mem k h1,
      biquadZeroDiv_coeff_of_mem k h0] at hord1
    rw [hram, biquadRad2_ord, biquadZeroDiv_coeff_of_not_mem k h2,
      biquadZeroDiv_coeff_of_mem k h0] at hord2
    exact ⟨hram, by omega, by omega, by rw [hD_eq]; omega⟩
  · have h0 := Finset.disjoint_right.mp hdisj01 h1
    have h2 := Finset.disjoint_left.mp hdisj12 h1
    have hram : P'.ramificationIdx (RatFunc k) = 2 := by
      rw [hram_tot, hram2.2 h2,
        biquadF1_ramificationIdx_of_mem k Q (Or.inr (by rw [hQP]; exact h1))]
    rw [hram, biquadRad1_ord, biquadZeroDiv_coeff_of_mem k h1,
      biquadZeroDiv_coeff_of_not_mem k h0] at hord1
    rw [hram, biquadRad2_ord, biquadZeroDiv_coeff_of_not_mem k h2,
      biquadZeroDiv_coeff_of_not_mem k h0] at hord2
    exact ⟨hram, by omega, by omega, by rw [hD_eq]; omega⟩
  · have h0 := Finset.disjoint_right.mp hdisj02 h2
    have h1 := Finset.disjoint_right.mp hdisj12 h2
    have hram : P'.ramificationIdx (RatFunc k) = 2 := by
      rw [hram_tot, hram2.1 h2,
        biquadF1_ramificationIdx_of_not_mem k Q (by rw [hQP]; exact h0) (by rw [hQP]; exact h1)]
    rw [hram, biquadRad1_ord, biquadZeroDiv_coeff_of_not_mem k h1,
      biquadZeroDiv_coeff_of_not_mem k h0] at hord1
    rw [hram, biquadRad2_ord, biquadZeroDiv_coeff_of_mem k h2,
      biquadZeroDiv_coeff_of_not_mem k h0] at hord2
    exact ⟨hram, by omega, by omega, by rw [hD_eq]; omega⟩
  · have hram : P'.ramificationIdx (RatFunc k) = 1 := by
      rw [hram_tot, hram2.2 h2,
        biquadF1_ramificationIdx_of_not_mem k Q (by rw [hQP]; exact h0) (by rw [hQP]; exact h1)]
    rw [hram, biquadRad1_ord, biquadZeroDiv_coeff_of_not_mem k h1,
      biquadZeroDiv_coeff_of_not_mem k h0] at hord1
    rw [hram, biquadRad2_ord, biquadZeroDiv_coeff_of_not_mem k h2,
      biquadZeroDiv_coeff_of_not_mem k h0] at hord2
    exact ⟨hram, by omega, by omega, by rw [hD_eq]; omega⟩

end BiquadTower

end AlgebraicGeometry
