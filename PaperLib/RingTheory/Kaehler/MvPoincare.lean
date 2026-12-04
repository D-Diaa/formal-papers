module

public import PaperLib.RingTheory.Kaehler.DeRham
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Multivariate Polynomial Poincaré Lemma and Variable Koszul Exactness

This module develops the multivariate homogeneous Euler–Poincaré calculus, characteristic-zero
exactness of closed polynomial `1`-forms, and characteristic-free Koszul exactness along the
coordinate variables `(X 0, ..., X n)` in `MvPolynomial`:

1. **Euler homogeneous identity**: bridges `MvPolynomial.sum_X_mul_pderiv_eq_smul` over any
   commutative semiring `R` with `[Fintype σ]` and records the grading shift of `pderiv` on
   `MvPolynomial.homogeneousComponent`.
2. **Multivariate polynomial Poincaré lemma in degree `1`**:
   * Over an arbitrary `[CommRing R]` with `1 ≤ d` and `IsUnit (d : R)`, every tuple `f` of
     degree-`(d - 1)` homogeneous polynomials satisfying `pderiv i (f j) = pderiv j (f i)` is the
     formal gradient of `(↑hu.unit⁻¹ : R) • ∑ i, X i * f i`
     (`MvPolynomial.isHomogeneous_unitInv_smul_sum_X_mul`,
     `MvPolynomial.pderiv_unitInv_smul_sum_X_mul`,
     `MvPolynomial.exists_isHomogeneous_pderiv_eq_of_pderiv_comm`).
   * Over `[CommRing R] [Algebra ℚ R]`, summing homogeneous components yields a polynomial
     potential for any `f : Fin n → MvPolynomial (Fin n) R` with commuting partial derivatives
     (`MvPolynomial.exists_pderiv_eq_of_pderiv_comm`).
   * Via `KaehlerDifferential.mvPolynomialBasis` and `KaehlerDifferential.bivectorPair`, closed
     Kähler `1`-forms on `MvPolynomial (Fin n) R` are exact over `ℚ`-algebras, giving
     `KaehlerDifferential.subsingleton_deRhamCohomology_one_mvPolynomial`.
3. **Explicit Koszul exactness for `(X 0, ..., X n)` over any `CommRing R`**:
   * Degree `1 → 0`: for `1 ≤ n`, `∀ i j, X i * g j = X j * g i` yields `h` with
     `∀ i, g i = X i * h` (`MvPolynomial.exists_eq_X_mul_of_X_mul_eq`), preserving homogeneity
     (`d - 1` to `d - 2` for `2 ≤ d`, and `g = 0` for `d = 1`).
   * Degree `2 → 1`: for all `n : ℕ`, skew-symmetry, vanishing constant term, and the Koszul
     cocycle identity `X i * f j k - X j * f i k + X k * f i j = 0` characterize exactness
     `f i j = X i * g j - X j * g i` (`MvPolynomial.exists_eq_X_mul_sub_X_mul_of_koszul`,
     `MvPolynomial.exists_eq_X_mul_sub_X_mul_iff_koszul`), with graded homogeneous `iff` forms for
     all `1 ≤ d` (`MvPolynomial.exists_isHomogeneous_eq_X_mul_sub_X_mul_iff`,
     `MvPolynomial.exists_isHomogeneous_eq_X_mul_sub_X_mul_iff_lt`).
4. **Positive and sharpness witnesses**: exact `ℚ[X₀, X₁, X₂]` Poincaré and Koszul witnesses, the
   Cartier obstruction `X₀ dX₀` showing `Nontrivial (DeRhamCohomology (ZMod 2) ... 1)`
   (`KaehlerDifferential.nontrivial_deRhamCohomology_one_zmod_two_mvPolynomial`), and constant
   degree-`0` / one-variable Koszul counterexamples showing `1 ≤ d` and `1 ≤ n` are sharp.

## Main declarations

* `MvPolynomial.sum_X_mul_pderiv_eq_smul`: Euler's identity `∑ i, X i * pderiv i g = d • g`.
* `MvPolynomial.isHomogeneous_unitInv_smul_sum_X_mul`,
  `MvPolynomial.pderiv_unitInv_smul_sum_X_mul`,
  `MvPolynomial.exists_isHomogeneous_pderiv_eq_of_pderiv_comm`,
  `MvPolynomial.exists_pderiv_eq_of_pderiv_comm`: homogeneous and inhomogeneous multivariate
  polynomial Poincaré lemmas in degree `1`.
* `KaehlerDifferential.pderiv_liftKaehlerDifferential_eq_repr`,
  `KaehlerDifferential.pderiv_mvPolynomialBasis_repr_comm_of_extDeriv_eq_zero`,
  `KaehlerDifferential.exists_D_eq_of_extDeriv_eq_zero_mvPolynomial`,
  `KaehlerDifferential.deRhamCoboundary_one_mvPolynomial_eq_deRhamCocycle_one`,
  `KaehlerDifferential.subsingleton_deRhamCohomology_one_mvPolynomial`: vanishing of `H¹_dR` for
  multivariate polynomial algebras over `ℚ`-algebras.
* `MvPolynomial.exists_eq_X_mul_of_X_mul_eq`, `MvPolynomial.exists_eq_X_mul_iff_X_mul_eq`,
  `MvPolynomial.exists_isHomogeneous_eq_X_mul_of_X_mul_eq`,
  `MvPolynomial.eq_zero_of_isHomogeneous_zero_of_X_mul_eq`,
  `MvPolynomial.exists_eq_X_mul_sub_X_mul_of_koszul`,
  `MvPolynomial.exists_eq_X_mul_sub_X_mul_iff_koszul`,
  `MvPolynomial.exists_isHomogeneous_eq_X_mul_sub_X_mul_iff`,
  `MvPolynomial.exists_isHomogeneous_eq_X_mul_sub_X_mul_iff_lt`: characteristic-free variable
  Koszul exactness in degrees `1 → 0` and `2 → 1`.
* `MvPolynomial.poincare_witness_fin_three_rat`, `MvPolynomial.koszul_witness_fin_three_rat`,
  `KaehlerDifferential.mvCartierObstructionForm`,
  `KaehlerDifferential.nontrivial_deRhamCohomology_one_zmod_two_mvPolynomial`,
  `MvPolynomial.not_exists_eq_X_mul_sub_X_mul_constant_fin_two`,
  `MvPolynomial.not_exists_eq_X_mul_fin_one`: positive and sharpness witnesses.
-/

public section

noncomputable section

namespace MvPolynomial

/-! ### 1. Euler homogeneous identity and homogeneous-component differentiation -/

section EulerAndComponents

/-- Euler's homogeneous identity: for any commutative semiring `R`, finite index type `σ`, and
polynomial `g : MvPolynomial σ R` homogeneous of degree `d`,
`∑ i : σ, X i * pderiv i g = d • g`. -/
theorem sum_X_mul_pderiv_eq_smul {R σ : Type*} [CommSemiring R] [Fintype σ]
    {d : ℕ} {g : MvPolynomial σ R} (hg : g.IsHomogeneous d) :
    ∑ i : σ, X i * pderiv i g = d • g :=
  hg.sum_X_mul_pderiv

/-- Partial differentiation annihilates the degree-`0` homogeneous component of any polynomial. -/
private lemma pderiv_homogeneousComponent_zero {R σ : Type*} [CommSemiring R] (i : σ)
    (p : MvPolynomial σ R) :
    pderiv i (homogeneousComponent 0 p) = 0 := by
  rw [homogeneousComponent_zero, pderiv_C]

/-- Partial differentiation commutes with shifting positive-degree homogeneous components down by
one: `homogeneousComponent d (pderiv i p) = pderiv i (homogeneousComponent (d + 1) p)`. -/
private lemma homogeneousComponent_pderiv {R σ : Type*} [CommSemiring R] (d : ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    homogeneousComponent d (pderiv i p) = pderiv i (homogeneousComponent (d + 1) p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, map_add, map_add]
  | monomial s a =>
    have hm : (monomial s a : MvPolynomial σ R).IsHomogeneous s.degree :=
      isHomogeneous_monomial a rfl
    rw [pderiv_monomial, homogeneousComponent_of_mem hm]
    by_cases hsi : s i = 0
    · rw [hsi, Nat.cast_zero, mul_zero, monomial_zero, map_zero]
      split_ifs with hdeg
      · rw [pderiv_monomial, hsi, Nat.cast_zero, mul_zero, monomial_zero]
      · rw [map_zero]
    · have hdeg_sub : (s - Finsupp.single i 1).degree + 1 = s.degree := by
        have hadd : (s - Finsupp.single i 1 + Finsupp.single i 1).degree =
            (s - Finsupp.single i 1).degree + (Finsupp.single i 1).degree := by
          simp only [Finsupp.degree_apply]
          exact Finsupp.sum_add_index' (f := s - Finsupp.single i 1) (g := Finsupp.single i 1)
            (h := fun _ k ↦ k) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        rw [Finsupp.sub_add_single_one_cancel hsi, Finsupp.degree_single] at hadd
        exact hadd.symm
      have hm' : (monomial (s - Finsupp.single i 1) (a * (s i : R))).IsHomogeneous
          (s - Finsupp.single i 1).degree :=
        isHomogeneous_monomial _ rfl
      rw [homogeneousComponent_of_mem hm']
      split_ifs with h1 h2 h2
      · rw [pderiv_monomial]
      · omega
      · omega
      · rw [map_zero]

end EulerAndComponents

/-! ### 2. Multivariate polynomial Poincaré lemma in degree `1` -/

section Poincare

section FintypeFormula

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- Explicit Euler–Poincaré radial primitive `(↑hu.unit⁻¹ : R) • ∑ i, X i * f i` is homogeneous of
degree `d` whenever `1 ≤ d` and each `f i` is homogeneous of degree `d - 1`. -/
theorem isHomogeneous_unitInv_smul_sum_X_mul {d : ℕ} (hd : 1 ≤ d) (hu : IsUnit (d : R))
    {f : σ → MvPolynomial σ R} (hf : ∀ i : σ, (f i).IsHomogeneous (d - 1)) :
    ((↑hu.unit⁻¹ : R) • ∑ i : σ, X i * f i).IsHomogeneous d := by
  refine (homogeneousSubmodule σ R d).smul_mem (↑hu.unit⁻¹ : R) ?_
  refine IsHomogeneous.sum Finset.univ (fun i ↦ X i * f i) d fun i _ ↦ ?_
  have hmul := (isHomogeneous_X R i).mul (hf i)
  rwa [Nat.add_sub_of_le hd] at hmul

/-- Over an arbitrary commutative ring `R`, if `1 ≤ d`, `hu : IsUnit (d : R)`, each `f i` is
homogeneous of degree `d - 1`, and `∀ i j, pderiv i (f j) = pderiv j (f i)`, then the explicit
Euler–Poincaré radial polynomial `(↑hu.unit⁻¹ : R) • ∑ j, X j * f j` has `i`-th partial derivative
equal to `f i`. -/
theorem pderiv_unitInv_smul_sum_X_mul {d : ℕ} (hd : 1 ≤ d) (hu : IsUnit (d : R))
    {f : σ → MvPolynomial σ R} (hf : ∀ i : σ, (f i).IsHomogeneous (d - 1))
    (hcomm : ∀ i j : σ, pderiv i (f j) = pderiv j (f i)) (i : σ) :
    pderiv i ((↑hu.unit⁻¹ : R) • ∑ j : σ, X j * f j) = f i := by
  classical
  rw [Derivation.map_smul, map_sum]
  have hsum : ∑ j : σ, pderiv i (X j * f j) =
      (∑ j : σ, pderiv i (X j) * f j) + ∑ j : σ, X j * pderiv i (f j) := by
    simp_rw [pderiv_mul, Finset.sum_add_distrib]
  have hfirst : ∑ j : σ, pderiv i (X j) * f j = f i := by
    refine (Finset.sum_eq_single i (fun j _ hne ↦ ?_) fun hi ↦ ?_).trans ?_
    · rw [pderiv_X_of_ne hne, zero_mul]
    · exact False.elim (hi (Finset.mem_univ i))
    · rw [pderiv_X_self, one_mul]
  have hsecond : ∑ j : σ, X j * pderiv i (f j) = (d - 1) • f i := by
    have hswap : (∑ j : σ, X j * pderiv i (f j)) = ∑ j : σ, X j * pderiv j (f i) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hcomm i j]
    rw [hswap, sum_X_mul_pderiv_eq_smul (hf i)]
  rw [hsum, hfirst, hsecond]
  have hadd : f i + (d - 1) • f i = d • f i := by
    conv_lhs =>
      arg 1
      rw [← one_nsmul (f i)]
    rw [← add_nsmul, Nat.add_sub_of_le hd]
  rw [hadd, ← Nat.cast_smul_eq_nsmul R d (f i), smul_smul, hu.val_inv_mul, one_smul]

end FintypeFormula

/-- Homogeneous multivariate polynomial Poincaré lemma in degree `1`: over any `[CommRing R]`
with `1 ≤ d` and `IsUnit (d : R)`, every tuple `f : Fin n → MvPolynomial (Fin n) R` of degree
`d - 1` homogeneous polynomials with `∀ i j, pderiv i (f j) = pderiv j (f i)` is the formal gradient
of a degree-`d` homogeneous polynomial `g`. -/
theorem exists_isHomogeneous_pderiv_eq_of_pderiv_comm {R : Type*} [CommRing R] {n d : ℕ}
    (hd : 1 ≤ d) (hu : IsUnit (d : R)) {f : Fin n → MvPolynomial (Fin n) R}
    (hf : ∀ i : Fin n, (f i).IsHomogeneous (d - 1))
    (hcomm : ∀ i j : Fin n, pderiv i (f j) = pderiv j (f i)) :
    ∃ g : MvPolynomial (Fin n) R, g.IsHomogeneous d ∧ ∀ i : Fin n, pderiv i g = f i :=
  ⟨(↑hu.unit⁻¹ : R) • ∑ i : Fin n, X i * f i,
    isHomogeneous_unitInv_smul_sum_X_mul hd hu hf,
    pderiv_unitInv_smul_sum_X_mul hd hu hf hcomm⟩

/-- Multivariate polynomial Poincaré lemma in degree `1` over `ℚ`-algebras: for any
`[CommRing R] [Algebra ℚ R]`, `n : ℕ`, and `f : Fin n → MvPolynomial (Fin n) R` satisfying
`∀ i j, pderiv i (f j) = pderiv j (f i)`, there exists `g : MvPolynomial (Fin n) R` with
`∀ i, pderiv i g = f i`. -/
theorem exists_pderiv_eq_of_pderiv_comm {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) R}
    (hcomm : ∀ i j : Fin n, pderiv i (f j) = pderiv j (f i)) :
    ∃ g : MvPolynomial (Fin n) R, ∀ i : Fin n, pderiv i g = f i := by
  let D : ℕ := Finset.univ.sup fun i : Fin n ↦ (f i).totalDegree
  have hunit (k : ℕ) : IsUnit ((k + 1 : ℕ) : R) := by
    have hq : IsUnit ((k + 1 : ℕ) : ℚ) := Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    simpa only [map_natCast] using hq.map (algebraMap ℚ R)
  let gk : ℕ → MvPolynomial (Fin n) R := fun k ↦
    (↑(hunit k).unit⁻¹ : R) • ∑ j : Fin n, X j * homogeneousComponent k (f j)
  refine ⟨∑ k ∈ Finset.range (D + 1), gk k, fun i ↦ ?_⟩
  rw [map_sum]
  have hterm (k : ℕ) : pderiv i (gk k) = homogeneousComponent k (f i) := by
    refine pderiv_unitInv_smul_sum_X_mul (Nat.le_add_left 1 k) (hunit k)
      (fun j ↦ homogeneousComponent_isHomogeneous k (f j)) (fun a b ↦ ?_) i
    cases k with
    | zero =>
      rw [pderiv_homogeneousComponent_zero, pderiv_homogeneousComponent_zero]
    | succ m =>
      rw [← homogeneousComponent_pderiv, hcomm a b, homogeneousComponent_pderiv]
  simp_rw [hterm]
  have hsub : Finset.range ((f i).totalDegree + 1) ⊆ Finset.range (D + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    have hle : (f i).totalDegree ≤ D :=
      Finset.le_sup (f := fun j : Fin n ↦ (f j).totalDegree) (Finset.mem_univ i)
    omega
  rw [← Finset.sum_subset hsub fun k _ hk ↦ ?_]
  · exact sum_homogeneousComponent (f i)
  · rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k (f i) (by omega)

end Poincare

end MvPolynomial

/-! ### 3. Algebraic de Rham cohomology in degree `1` of multivariate polynomial algebras -/

namespace KaehlerDifferential

section DeRhamMvPolynomial

/-- Evaluating the Kähler lift of `MvPolynomial.pderiv i` on a `1`-form `ω` extracts the `i`-th
coordinate of `ω` in `KaehlerDifferential.mvPolynomialBasis R σ`. -/
theorem pderiv_liftKaehlerDifferential_eq_repr {R σ : Type*} [CommRing R]
    (i : σ) (ω : Ω[MvPolynomial σ R⁄R]) :
    (MvPolynomial.pderiv (R := R) (σ := σ) i).liftKaehlerDifferential ω =
      (mvPolynomialBasis R σ).repr ω i := by
  let b := mvPolynomialBasis R σ
  let φ : Ω[MvPolynomial σ R⁄R] →ₗ[MvPolynomial σ R] MvPolynomial σ R :=
    (Finsupp.lapply i).comp b.repr.toLinearMap
  have heq : (MvPolynomial.pderiv (R := R) (σ := σ) i).liftKaehlerDifferential = φ := by
    refine b.ext fun k ↦ ?_
    change (MvPolynomial.pderiv (R := R) (σ := σ) i).liftKaehlerDifferential (b k) =
      (b.repr (b k)) i
    rw [b.repr_self, mvPolynomialBasis_apply, Derivation.liftKaehlerDifferential_comp_D]
    by_cases hki : k = i
    · subst hki
      rw [MvPolynomial.pderiv_X_self, Finsupp.single_eq_same]
    · rw [MvPolynomial.pderiv_X_of_ne hki, Finsupp.single_eq_of_ne (Ne.symm hki)]
  exact DFunLike.congr_fun heq ω

/-- Any two coordinate partial derivations `MvPolynomial.pderiv i` and `MvPolynomial.pderiv j`
commute, so their Lie bracket vanishes. -/
private lemma commutator_pderiv_eq_zero {R σ : Type*} [CommRing R] (i j : σ) :
    ⁅MvPolynomial.pderiv (R := R) (σ := σ) i, MvPolynomial.pderiv (R := R) (σ := σ) j⁆ = 0 := by
  refine Derivation.ext fun p ↦ ?_
  rw [Derivation.commutator_apply, MvPolynomial.pderiv_comm, sub_self, zero_apply]

/-- Over an arbitrary commutative ring `R`, if `ω : Ω[MvPolynomial σ R⁄R]` satisfies
`extDeriv R (MvPolynomial σ R) ω = 0`, then its basis coordinates
`f i = (mvPolynomialBasis R σ).repr ω i` satisfy `pderiv i (f j) = pderiv j (f i)`. -/
theorem pderiv_mvPolynomialBasis_repr_comm_of_extDeriv_eq_zero {R σ : Type*} [CommRing R]
    {ω : Ω[MvPolynomial σ R⁄R]} (hω : extDeriv R (MvPolynomial σ R) ω = 0) (i j : σ) :
    MvPolynomial.pderiv i ((mvPolynomialBasis R σ).repr ω j) =
      MvPolynomial.pderiv j ((mvPolynomialBasis R σ).repr ω i) := by
  have hpair := congrArg
    (bivectorPair (MvPolynomial.pderiv (R := R) (σ := σ) i)
      (MvPolynomial.pderiv (R := R) (σ := σ) j)) hω
  rw [map_zero, bivectorPair_extDeriv, commutator_pderiv_eq_zero] at hpair
  have hzero : (0 : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)).liftKaehlerDifferential ω =
      0 := by
    have h0 : (0 : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)).liftKaehlerDifferential =
        0 := (linearMapEquivDerivation R (MvPolynomial σ R)).symm.map_zero
    rw [h0, LinearMap.zero_apply]
  rw [hzero, sub_zero, pderiv_liftKaehlerDifferential_eq_repr,
    pderiv_liftKaehlerDifferential_eq_repr] at hpair
  exact sub_eq_zero.mp hpair

/-- Over any commutative `ℚ`-algebra `R`, every closed Kähler `1`-form on `MvPolynomial (Fin n) R`
is exact (`D R _ g = ω`). -/
theorem exists_D_eq_of_extDeriv_eq_zero_mvPolynomial {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} {ω : Ω[MvPolynomial (Fin n) R⁄R]}
    (hω : extDeriv R (MvPolynomial (Fin n) R) ω = 0) :
    ∃ g : MvPolynomial (Fin n) R, D R (MvPolynomial (Fin n) R) g = ω := by
  obtain ⟨g, hg⟩ := MvPolynomial.exists_pderiv_eq_of_pderiv_comm
    (pderiv_mvPolynomialBasis_repr_comm_of_extDeriv_eq_zero hω)
  refine ⟨g, (mvPolynomialBasis R (Fin n)).repr.injective ?_⟩
  ext i
  rw [mvPolynomialBasis_repr_apply, hg i]

/-- Over any commutative `ℚ`-algebra `R` and any `n : ℕ`, the degree-`1` de Rham coboundary
submodule of `MvPolynomial (Fin n) R` equals its degree-`1` cocycle submodule. -/
theorem deRhamCoboundary_one_mvPolynomial_eq_deRhamCocycle_one (R : Type*) [CommRing R]
    [Algebra ℚ R] (n : ℕ) :
    deRhamCoboundary R (MvPolynomial (Fin n) R) 1 =
      deRhamCocycle R (MvPolynomial (Fin n) R) 1 := by
  refine le_antisymm (deRhamCoboundary_le_deRhamCocycle R _ 1) fun x hx ↦ ?_
  have hω : ExteriorAlgebra.ι (MvPolynomial (Fin n) R) (ExteriorAlgebra.ιInv x.1) = x.1 :=
    TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one x.2
  set ω : Ω[MvPolynomial (Fin n) R⁄R] := ExteriorAlgebra.ιInv x.1
  have hd : extDeriv R (MvPolynomial (Fin n) R) ω = 0 := by
    rw [mem_deRhamCocycle_iff] at hx
    rwa [← hω, deRhamDiff_ι] at hx
  obtain ⟨g, hg⟩ := exists_D_eq_of_extDeriv_eq_zero_mvPolynomial hd
  refine ⟨⟨algebraMap (MvPolynomial (Fin n) R) _ g, ?_⟩, ?_⟩
  · change algebraMap (MvPolynomial (Fin n) R) _ g ∈ (LinearMap.range _) ^ 0
    rw [pow_zero]
    exact Submodule.algebraMap_mem g
  · ext
    rw [coe_deRhamGradedDiff_apply, deRhamDiff_algebraMap, hg, hω]

/-- Over any commutative `ℚ`-algebra `R` and any `n : ℕ`, the first algebraic de Rham cohomology
module `DeRhamCohomology R (MvPolynomial (Fin n) R) 1` vanishes (`Subsingleton`). -/
theorem subsingleton_deRhamCohomology_one_mvPolynomial {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    Subsingleton (DeRhamCohomology R (MvPolynomial (Fin n) R) 1) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨za, rfl⟩ :=
    deRhamCohomologyMk_surjective (R := R) (S := MvPolynomial (Fin n) R) 1 a
  obtain ⟨zb, rfl⟩ :=
    deRhamCohomologyMk_surjective (R := R) (S := MvPolynomial (Fin n) R) 1 b
  have ha0 : deRhamCohomologyMk R (MvPolynomial (Fin n) R) 1 za = 0 := by
    rw [deRhamCohomologyMk_eq_zero_iff,
      deRhamCoboundary_one_mvPolynomial_eq_deRhamCocycle_one]
    exact za.2
  have hb0 : deRhamCohomologyMk R (MvPolynomial (Fin n) R) 1 zb = 0 := by
    rw [deRhamCohomologyMk_eq_zero_iff,
      deRhamCoboundary_one_mvPolynomial_eq_deRhamCocycle_one]
    exact zb.2
  rw [ha0, hb0]

end DeRhamMvPolynomial

end KaehlerDifferential

/-! ### 4. Explicit Koszul exactness for `(X 0, ..., X n)` over any `CommRing R` -/

namespace MvPolynomial

section KoszulHelpers

private lemma isHomogeneous_divMonomial_single {R σ : Type*} [CommSemiring R] {d : ℕ}
    (hd : 1 ≤ d) (i : σ) {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) :
    (p.divMonomial (Finsupp.single i 1)).IsHomogeneous (d - 1) := by
  classical
  intro s hs
  rw [coeff_divMonomial] at hs
  have hdeg := hp hs
  rw [Finsupp.weight_apply, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp),
    Finsupp.sum_single_index (by simp), Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [Finsupp.weight_apply]
  omega

private lemma divMonomial_single_eq_zero_of_isHomogeneous_zero {R σ : Type*} [CommSemiring R]
    (i : σ) {p : MvPolynomial σ R} (hp : p.IsHomogeneous 0) :
    p.divMonomial (Finsupp.single i 1) = 0 := by
  classical
  ext s
  rw [coeff_divMonomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  refine hp.coeff_eq_zero ?_
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp),
    Finsupp.sum_single_index (by simp), smul_eq_mul, mul_one]
  omega

private lemma X_mul_divMonomial_eq_of_coeff_zero {R σ : Type*} [CommSemiring R]
    {i : σ} {p : MvPolynomial σ R} (h0 : ∀ m : σ →₀ ℕ, m i = 0 → p.coeff m = 0) :
    X i * p.divMonomial (Finsupp.single i 1) = p := by
  classical
  ext m
  rw [coeff_X_mul']
  by_cases hi : i ∈ m.support
  · rw [ite_eq_left hi, coeff_divMonomial, add_comm,
      Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)]
  · rw [ite_eq_right hi]
    exact (h0 m (Finsupp.notMem_support_iff.mp hi)).symm

private noncomputable def dropZeroVar {R : Type*} [CommRing R] (k : ℕ) :
    MvPolynomial (Fin (k + 1)) R →ₐ[R] MvPolynomial (Fin k) R :=
  aeval (Fin.cases (0 : MvPolynomial (Fin k) R) X)

private lemma dropZeroVar_X_zero {R : Type*} [CommRing R] (k : ℕ) :
    dropZeroVar (R := R) k (X 0) = 0 := by
  simp [dropZeroVar]

private lemma dropZeroVar_X_succ {R : Type*} [CommRing R] (k : ℕ) (i : Fin k) :
    dropZeroVar (R := R) k (X i.succ) = X i := by
  simp [dropZeroVar]

private lemma dropZeroVar_rename_succ {R : Type*} [CommRing R] (k : ℕ)
    (q : MvPolynomial (Fin k) R) :
    dropZeroVar (R := R) k (rename Fin.succ q) = q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [dropZeroVar]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, rename_X, map_mul, hp, dropZeroVar_X_succ]

private lemma constantCoeff_dropZeroVar {R : Type*} [CommRing R] (k : ℕ)
    (p : MvPolynomial (Fin (k + 1)) R) :
    constantCoeff (dropZeroVar (R := R) k p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dropZeroVar]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i _ =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [dropZeroVar]
    · simp [dropZeroVar]

private lemma isHomogeneous_dropZeroVar {R : Type*} [CommRing R] (k : ℕ) {d : ℕ}
    {p : MvPolynomial (Fin (k + 1)) R} (hp : p.IsHomogeneous d) :
    (dropZeroVar (R := R) k p).IsHomogeneous d := by
  have hg : ∀ i : Fin (k + 1),
      ((Fin.cases (0 : MvPolynomial (Fin k) R) (fun j ↦ X j) i :
        MvPolynomial (Fin k) R)).IsHomogeneous 1 := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact isHomogeneous_zero _ _ 1
    · exact isHomogeneous_X R j
  simpa only [dropZeroVar, one_mul] using hp.aeval _ hg

private lemma X_zero_mul_divMonomial_eq_of_dropZeroVar_eq_zero {R : Type*} [CommRing R]
    {k : ℕ} {p : MvPolynomial (Fin (k + 1)) R} (hp : dropZeroVar k p = 0) :
    X 0 * p.divMonomial (Finsupp.single 0 1) = p := by
  refine X_mul_divMonomial_eq_of_coeff_zero fun m hm ↦ ?_
  let m' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ m j.succ
  have hmcons : m'.cons 0 = m := by
    refine Finsupp.ext fun a ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · exact hm.symm
    · simp [m']
  have heq : (finSuccEquiv R k p).coeff 0 = dropZeroVar k p := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hcompAlg : (Polynomial.evalRingHom (0 : MvPolynomial (Fin k) R)).comp
        (finSuccEquiv R k).toRingEquiv.toRingHom = (dropZeroVar k).toRingHom := by
      refine ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
      · simp [dropZeroVar, finSuccEquiv_apply]
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp [dropZeroVar, finSuccEquiv_X_zero]
        · simp [dropZeroVar, finSuccEquiv_X_succ]
    exact DFunLike.congr_fun hcompAlg p
  have hc := congr_arg (fun q : MvPolynomial (Fin k) R ↦ q.coeff m') (heq.trans hp)
  rw [finSuccEquiv_coeff_coeff, hmcons, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact hc

private lemma X_zero_mul_divMonomial_eq_of_constantCoeff_fin_one {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 1) R} (hp : constantCoeff p = 0) :
    X 0 * p.divMonomial (Finsupp.single 0 1) = p := by
  refine X_mul_divMonomial_eq_of_coeff_zero fun m hm ↦ ?_
  have hm0 : m = 0 := by
    refine Finsupp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]
    exact hm
  rw [hm0, ← constantCoeff_eq, hp]

end KoszulHelpers

section KoszulDegreeOne

/-- Characteristic-free Koszul exactness in degree `1 → 0` for coordinate variables
`(X 0, ..., X n)`: for `1 ≤ n`, if `g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R` satisfies
`∀ i j, X i * g j = X j * g i`, then there exists `h : MvPolynomial (Fin (n + 1)) R` such that
`∀ i, g i = X i * h`. -/
theorem exists_eq_X_mul_of_X_mul_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R}
    (hg : ∀ i j : Fin (n + 1), X i * g j = X j * g i) :
    ∃ h : MvPolynomial (Fin (n + 1)) R, ∀ i : Fin (n + 1), g i = X i * h := by
  let h : MvPolynomial (Fin (n + 1)) R := (g 0).divMonomial (Finsupp.single 0 1)
  have h01 : (0 : Fin (n + 1)) ≠ 1 := by
    refine Fin.ne_of_val_ne ?_
    have hlt : 1 < n + 1 := by omega
    have h1 : (1 : Fin (n + 1)).val = 1 := Nat.mod_eq_of_lt hlt
    rw [Fin.val_zero, h1]
    exact zero_ne_one
  have hg0 : X 0 * h = g 0 := by
    refine X_mul_divMonomial_eq_of_coeff_zero fun m hm ↦ ?_
    have hcoeff := congr_arg (fun p : MvPolynomial (Fin (n + 1)) R ↦
      p.coeff (Finsupp.single 1 1 + m)) (hg 1 0)
    rw [coeff_X_mul, coeff_X_mul'] at hcoeff
    have hnot : (0 : Fin (n + 1)) ∉ (Finsupp.single (1 : Fin (n + 1)) 1 + m).support := by
      rw [Finsupp.mem_support_iff, not_not, Finsupp.add_apply, Finsupp.single_eq_of_ne h01,
        zero_add, hm]
    rw [ite_eq_right hnot] at hcoeff
    exact hcoeff
  refine ⟨h, fun i ↦ ?_⟩
  refine (isRegular_X (n := (0 : Fin (n + 1)))).left ?_
  change X 0 * g i = X 0 * (X i * h)
  rw [hg 0 i, ← hg0, mul_left_comm]

/-- Equivalence form of degree-`1 → 0` Koszul exactness for `(X 0, ..., X n)` (`1 ≤ n`). -/
theorem exists_eq_X_mul_iff_X_mul_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) :
    (∃ h : MvPolynomial (Fin (n + 1)) R, ∀ i : Fin (n + 1), g i = X i * h) ↔
      ∀ i j : Fin (n + 1), X i * g j = X j * g i := by
  refine ⟨?_, exists_eq_X_mul_of_X_mul_eq hn⟩
  rintro ⟨h, hh⟩ i j
  rw [hh i, hh j]
  ring

/-- Homogeneous Koszul exactness in degree `1 → 0` for `2 ≤ d`: if `1 ≤ n`, each `g i` is
homogeneous of degree `d - 1`, and `∀ i j, X i * g j = X j * g i`, then `g i = X i * h` for a
polynomial `h` homogeneous of degree `d - 2`. -/
theorem exists_isHomogeneous_eq_X_mul_of_X_mul_eq {R : Type*} [CommRing R] {n d : ℕ}
    (hn : 1 ≤ n) (hd : 2 ≤ d) {g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R}
    (hhom : ∀ i : Fin (n + 1), (g i).IsHomogeneous (d - 1))
    (hg : ∀ i j : Fin (n + 1), X i * g j = X j * g i) :
    ∃ h : MvPolynomial (Fin (n + 1)) R,
      h.IsHomogeneous (d - 2) ∧ ∀ i : Fin (n + 1), g i = X i * h := by
  obtain ⟨h, hh⟩ := exists_eq_X_mul_of_X_mul_eq hn hg
  have hh0 : h = (g 0).divMonomial (Finsupp.single 0 1) := by
    rw [hh 0, X_mul_divMonomial]
  have hhom_h : h.IsHomogeneous (d - 2) := by
    rw [hh0]
    have hdeg := isHomogeneous_divMonomial_single (by omega : 1 ≤ d - 1) 0 (hhom 0)
    rwa [show d - 1 - 1 = d - 2 by omega] at hdeg
  exact ⟨h, hhom_h, hh⟩

/-- Boundary `d = 1` case of homogeneous Koszul exactness in degree `1 → 0`: for `1 ≤ n`, any
constant tuple `g` satisfying `∀ i j, X i * g j = X j * g i` vanishes identically (so `h = 0`). -/
theorem eq_zero_of_isHomogeneous_zero_of_X_mul_eq {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) {g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R}
    (hhom : ∀ i : Fin (n + 1), (g i).IsHomogeneous 0)
    (hg : ∀ i j : Fin (n + 1), X i * g j = X j * g i) (i : Fin (n + 1)) :
    g i = 0 := by
  obtain ⟨h, hh⟩ := exists_eq_X_mul_of_X_mul_eq hn hg
  have hh0 : h = (g 0).divMonomial (Finsupp.single 0 1) := by
    rw [hh 0, X_mul_divMonomial]
  rw [hh i, hh0, divMonomial_single_eq_zero_of_isHomogeneous_zero 0 (hhom 0), mul_zero]

end KoszulDegreeOne

section KoszulDegreeTwo

private noncomputable def koszulTwoPotential {R : Type*} [CommRing R] :
    ∀ (n : ℕ), (Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) →
      Fin (n + 1) → MvPolynomial (Fin (n + 1)) R
  | 0, _ => 0
  | m + 1, f =>
      let u : Fin (m + 1) → MvPolynomial (Fin (m + 1)) R :=
        fun j ↦ dropZeroVar (m + 1) (f 0 j.succ)
      let h : MvPolynomial (Fin (m + 1)) R := (u 0).divMonomial (Finsupp.single 0 1)
      let g0 : MvPolynomial (Fin (m + 2)) R := -(rename Fin.succ h)
      Fin.cases g0 fun j ↦ (f 0 j.succ + X j.succ * g0).divMonomial (Finsupp.single 0 1)

private lemma eq_X_mul_sub_X_mul_koszulTwoPotential {R : Type*} [CommRing R] :
    ∀ (n : ℕ) {f : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) R},
      (∀ i, f i i = 0) →
      (∀ i j, f i j = -f j i) →
      (∀ i j, constantCoeff (f i j) = 0) →
      (∀ i j k, X i * f j k - X j * f i k + X k * f i j = 0) →
      ∀ i j, f i j = X i * koszulTwoPotential n f j - X j * koszulTwoPotential n f i
  | 0, f, hdiag, _, _, _ => by
    intro i j
    rw [Fin.eq_zero i, Fin.eq_zero j, hdiag 0, koszulTwoPotential, Pi.zero_apply, mul_zero,
      sub_zero]
  | m + 1, f, hdiag, hskew, hcc, hkos => by
    let u : Fin (m + 1) → MvPolynomial (Fin (m + 1)) R :=
      fun j ↦ dropZeroVar (m + 1) (f 0 j.succ)
    let h : MvPolynomial (Fin (m + 1)) R := (u 0).divMonomial (Finsupp.single 0 1)
    let g0 : MvPolynomial (Fin (m + 2)) R := -(rename Fin.succ h)
    have hu_eq : ∀ j : Fin (m + 1), u j = X j * h := by
      cases m with
      | zero =>
        intro j
        rw [Fin.eq_zero j]
        have hcc0 : constantCoeff (u 0) = 0 := by
          dsimp only [u]
          rw [constantCoeff_dropZeroVar, hcc]
        exact (X_zero_mul_divMonomial_eq_of_constantCoeff_fin_one hcc0).symm
      | succ k =>
        have hcomm : ∀ a b : Fin (k + 2), X a * u b = X b * u a := by
          intro a b
          have hrel := congrArg (dropZeroVar (k + 2)) (hkos 0 a.succ b.succ)
          simp only [map_add, map_sub, map_mul, map_zero, dropZeroVar_X_zero, zero_mul,
            zero_sub, dropZeroVar_X_succ] at hrel
          exact (sub_eq_zero.mp (by rw [← hrel]; ring)).symm
        obtain ⟨h', hh'⟩ := exists_eq_X_mul_of_X_mul_eq (Nat.le_add_left 1 k) hcomm
        have hh_eq : h = h' := by
          dsimp only [h]
          rw [hh' 0, X_mul_divMonomial]
        rw [hh_eq]
        exact hh'
    have hrow0 : ∀ j : Fin (m + 1),
        f 0 j.succ = X 0 * koszulTwoPotential (m + 1) f j.succ -
          X j.succ * koszulTwoPotential (m + 1) f 0 := by
      intro j
      change f 0 j.succ =
        X 0 * (f 0 j.succ + X j.succ * g0).divMonomial (Finsupp.single 0 1) - X j.succ * g0
      have hdrop : dropZeroVar (m + 1) (f 0 j.succ + X j.succ * g0) = 0 := by
        rw [map_add, map_mul, dropZeroVar_X_succ]
        dsimp only [g0]
        rw [map_neg, dropZeroVar_rename_succ]
        change u j + X j * -h = 0
        rw [hu_eq j, mul_neg, add_neg_cancel]
      rw [X_zero_mul_divMonomial_eq_of_dropZeroVar_eq_zero hdrop, add_sub_cancel_right]
    intro i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
    · rw [hdiag 0, sub_self]
    · exact hrow0 b
    · rw [hskew a.succ 0, hrow0 a, neg_sub]
    · refine (isRegular_X (n := (0 : Fin (m + 2)))).left ?_
      change X 0 * f a.succ b.succ =
        X 0 * (X a.succ * koszulTwoPotential (m + 1) f b.succ -
          X b.succ * koszulTwoPotential (m + 1) f a.succ)
      have hrel := hkos 0 a.succ b.succ
      have h0b := hrow0 b
      have h0a := hrow0 a
      have h1 : X 0 * f a.succ b.succ = X a.succ * f 0 b.succ - X b.succ * f 0 a.succ := by
        have hsub : X 0 * f a.succ b.succ - (X a.succ * f 0 b.succ - X b.succ * f 0 a.succ) =
            0 := by
          rw [← hrel]
          ring
        exact sub_eq_zero.mp hsub
      rw [h1, h0b, h0a]
      ring

private lemma isHomogeneous_koszulTwoPotential {R : Type*} [CommRing R] :
    ∀ (n : ℕ) {d : ℕ} (_ : 1 ≤ d)
      {f : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) R},
      (∀ i j, (f i j).IsHomogeneous d) →
      ∀ i, (koszulTwoPotential n f i).IsHomogeneous (d - 1)
  | 0, _, _, _, _, i => by
    rw [koszulTwoPotential, Pi.zero_apply]
    exact isHomogeneous_zero _ _ _
  | m + 1, d, hd, f, hhom, i => by
    let u : Fin (m + 1) → MvPolynomial (Fin (m + 1)) R :=
      fun j ↦ dropZeroVar (m + 1) (f 0 j.succ)
    let h : MvPolynomial (Fin (m + 1)) R := (u 0).divMonomial (Finsupp.single 0 1)
    let g0 : MvPolynomial (Fin (m + 2)) R := -(rename Fin.succ h)
    have hh_hom : h.IsHomogeneous (d - 1) :=
      isHomogeneous_divMonomial_single hd 0
        (isHomogeneous_dropZeroVar (m + 1) (hhom 0 (0 : Fin (m + 1)).succ))
    have hg0_hom : g0.IsHomogeneous (d - 1) := hh_hom.rename_isHomogeneous.neg
    refine Fin.cases hg0_hom (fun j ↦ ?_) i
    change ((f 0 j.succ + X j.succ * g0).divMonomial (Finsupp.single 0 1)).IsHomogeneous (d - 1)
    have hmul : (X j.succ * g0).IsHomogeneous d := by
      have hm := (isHomogeneous_X R j.succ).mul hg0_hom
      rwa [Nat.add_sub_of_le hd] at hm
    exact isHomogeneous_divMonomial_single hd 0 ((hhom 0 j.succ).add hmul)

/-- Characteristic-free Koszul exactness in degree `2 → 1` for `(X 0, ..., X n)` over any
commutative ring `R`: skew-symmetry, vanishing constant coefficients, and the Koszul cocycle
condition `X i * f j k - X j * f i k + X k * f i j = 0` guarantee
`f i j = X i * g j - X j * g i`. -/
theorem exists_eq_X_mul_sub_X_mul_of_koszul {R : Type*} [CommRing R] {n : ℕ}
    {f : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) R}
    (hdiag : ∀ i : Fin (n + 1), f i i = 0)
    (hskew : ∀ i j : Fin (n + 1), f i j = -f j i)
    (hcc : ∀ i j : Fin (n + 1), constantCoeff (f i j) = 0)
    (hkos : ∀ i j k : Fin (n + 1), X i * f j k - X j * f i k + X k * f i j = 0) :
    ∃ g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R,
      ∀ i j : Fin (n + 1), f i j = X i * g j - X j * g i :=
  ⟨koszulTwoPotential n f, eq_X_mul_sub_X_mul_koszulTwoPotential n hdiag hskew hcc hkos⟩

/-- Equivalence characterization of Koszul exactness in degree `2 → 1` for `(X 0, ..., X n)`
over any commutative ring `R`. -/
theorem exists_eq_X_mul_sub_X_mul_iff_koszul {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) :
    (∃ g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R,
        ∀ i j : Fin (n + 1), f i j = X i * g j - X j * g i) ↔
      (∀ i : Fin (n + 1), f i i = 0) ∧
        (∀ i j : Fin (n + 1), f i j = -f j i) ∧
        (∀ i j : Fin (n + 1), constantCoeff (f i j) = 0) ∧
        (∀ i j k : Fin (n + 1), X i * f j k - X j * f i k + X k * f i j = 0) := by
  refine ⟨?_, fun ⟨hdiag, hskew, hcc, hkos⟩ ↦
    exists_eq_X_mul_sub_X_mul_of_koszul hdiag hskew hcc hkos⟩
  rintro ⟨g, hg⟩
  refine ⟨fun i ↦ by rw [hg i i, sub_self], fun i j ↦ by rw [hg i j, hg j i]; ring,
    fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · rw [hg i j, map_sub, map_mul, map_mul, constantCoeff_X, constantCoeff_X, zero_mul, zero_mul,
      sub_zero]
  · rw [hg j k, hg i k, hg i j]
    ring

/-- Homogeneous Koszul exactness equivalence in degree `2 → 1` for `1 ≤ d` over any commutative
ring `R`. -/
theorem exists_isHomogeneous_eq_X_mul_sub_X_mul_iff {R : Type*} [CommRing R] {n d : ℕ}
    (hd : 1 ≤ d) {f : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) R}
    (hhom : ∀ i j : Fin (n + 1), (f i j).IsHomogeneous d) :
    (∃ g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R,
        (∀ i : Fin (n + 1), (g i).IsHomogeneous (d - 1)) ∧
          ∀ i j : Fin (n + 1), f i j = X i * g j - X j * g i) ↔
      (∀ i : Fin (n + 1), f i i = 0) ∧
        (∀ i j : Fin (n + 1), f i j = -f j i) ∧
        (∀ i j k : Fin (n + 1), X i * f j k - X j * f i k + X k * f i j = 0) := by
  refine ⟨?_, fun ⟨hdiag, hskew, hkos⟩ ↦ ?_⟩
  · rintro ⟨g, _, hg⟩
    exact (exists_eq_X_mul_sub_X_mul_iff_koszul f).mp ⟨g, hg⟩ |>
      fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩
  · have hcc : ∀ i j, constantCoeff (f i j) = 0 := fun i j ↦ by
      rw [constantCoeff_eq]
      exact (hhom i j).coeff_eq_zero (by simp; omega)
    exact ⟨koszulTwoPotential n f,
      isHomogeneous_koszulTwoPotential n hd hhom,
      eq_X_mul_sub_X_mul_koszulTwoPotential n hdiag hskew hcc hkos⟩

private lemma koszulExpr_swap_left {R : Type*} [CommRing R] {n : ℕ}
    {F : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) R}
    (hskew : ∀ i j, F i j = -F j i) (a b c : Fin (n + 1)) :
    X a * F b c - X b * F a c + X c * F a b =
      -(X b * F a c - X a * F b c + X c * F b a) := by
  rw [hskew b a]
  ring

private lemma koszulExpr_swap_right {R : Type*} [CommRing R] {n : ℕ}
    {F : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) R}
    (hskew : ∀ i j, F i j = -F j i) (a b c : Fin (n + 1)) :
    X a * F b c - X b * F a c + X c * F a b =
      -(X a * F c b - X c * F a b + X b * F a c) := by
  rw [hskew c b]
  ring

/-- Strictly-ordered (`i < j < k`) homogeneous Koszul exactness equivalence in degree `2 → 1` for
`1 ≤ d` over any commutative ring `R`. -/
theorem exists_isHomogeneous_eq_X_mul_sub_X_mul_iff_lt {R : Type*} [CommRing R] {n d : ℕ}
    (hd : 1 ≤ d)
    {f : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → MvPolynomial (Fin (n + 1)) R}
    (hhom : ∀ p, (f p).IsHomogeneous d) :
    (∃ g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R,
        (∀ i : Fin (n + 1), (g i).IsHomogeneous (d - 1)) ∧
          ∀ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
            f p = X p.1.1 * g p.1.2 - X p.1.2 * g p.1.1) ↔
      ∀ (i j k : Fin (n + 1)) (hij : i < j) (hjk : j < k),
        X i * f ⟨(j, k), hjk⟩ - X j * f ⟨(i, k), hij.trans hjk⟩ + X k * f ⟨(i, j), hij⟩ = 0 := by
  classical
  let F : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) R := fun i j ↦
    if hij : i < j then f ⟨(i, j), hij⟩
    else if hji : j < i then -f ⟨(j, i), hji⟩
    else 0
  have hF_diag : ∀ i, F i i = 0 := fun i ↦ by
    simp [F]
  have hF_skew : ∀ i j, F i j = -F j i := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt_of_gt hij
      simp [F, hij, hnot]
    · simp [F]
    · have hnot : ¬ i < j := not_lt_of_gt hji
      simp [F, hji, hnot]
  have hF_hom : ∀ i j, (F i j).IsHomogeneous d := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [F, hij, hhom]
    · simp [F, isHomogeneous_zero]
    · have hnot : ¬ i < j := not_lt_of_gt hji
      simp [F, hji, hnot, (hhom ⟨(j, i), hji⟩).neg]
  have hF_lt (a b : Fin (n + 1)) (hab : a < b) : F a b = f ⟨(a, b), hab⟩ := by
    simp [F, hab]
  constructor
  · rintro ⟨g, _, hg⟩ i j k hij hjk
    rw [hg ⟨(j, k), hjk⟩, hg ⟨(i, k), hij.trans hjk⟩, hg ⟨(i, j), hij⟩]
    ring
  · intro hlt
    have hkos : ∀ i j k : Fin (n + 1), X i * F j k - X j * F i k + X k * F i j = 0 := by
      have hordered : ∀ a b c : Fin (n + 1), a < b → b < c →
          X a * F b c - X b * F a c + X c * F a b = 0 := by
        intro a b c hab hbc
        rw [hF_lt b c hbc, hF_lt a c (hab.trans hbc), hF_lt a b hab]
        exact hlt a b c hab hbc
      intro i j k
      rcases lt_trichotomy i j with hij | rfl | hji
      · rcases lt_trichotomy j k with hjk | rfl | hkj
        · exact hordered i j k hij hjk
        · rw [hF_diag j, mul_zero, zero_sub, neg_add_eq_zero]
        · rw [koszulExpr_swap_right hF_skew]
          rcases lt_trichotomy i k with hik | rfl | hki
          · rw [hordered i k j hik hkj, neg_zero]
          · rw [hF_diag i]
            ring
          · rw [koszulExpr_swap_left hF_skew, hordered k i j hki hij, neg_zero, neg_zero]
      · rw [hF_diag i]
        ring
      · rw [koszulExpr_swap_left hF_skew]
        rcases lt_trichotomy i k with hik | rfl | hki
        · rw [hordered j i k hji hik, neg_zero]
        · rw [hF_diag i, hF_skew j i]
          ring
        · rw [koszulExpr_swap_right hF_skew]
          rcases lt_trichotomy j k with hjk | rfl | hkj
          · rw [hordered j k i hjk hki, neg_zero, neg_zero]
          · rw [hF_diag j]
            ring
          · rw [koszulExpr_swap_left hF_skew, hordered k j i hkj hji, neg_zero, neg_zero,
              neg_zero]
    obtain ⟨g, hghom, hg⟩ := (exists_isHomogeneous_eq_X_mul_sub_X_mul_iff hd hF_hom).mpr
      ⟨hF_diag, hF_skew, hkos⟩
    refine ⟨g, hghom, fun p ↦ ?_⟩
    rw [← hF_lt p.1.1 p.1.2 p.2, hg p.1.1 p.1.2]

end KoszulDegreeTwo

/-! ### 5. Positive and sharpness witnesses -/

section Witnesses

/-- Positive multivariate Poincaré witness in `ℚ[X₀, X₁, X₂]`: the closed inhomogeneous polynomial
`1`-form `![X 1 * X 2 + 1, X 0 * X 2, X 0 * X 1 + 3 • X 2 ^ 2]` is nonzero, satisfies mixed-partial
commutativity, and admits a polynomial potential `g` with `∀ i, pderiv i g = f i` (and
`DeRhamCohomology ℚ (MvPolynomial (Fin 3) ℚ) 1` is subsingleton). -/
theorem poincare_witness_fin_three_rat :
    let f : Fin 3 → MvPolynomial (Fin 3) ℚ :=
      ![X 1 * X 2 + 1, X 0 * X 2, X 0 * X 1 + (3 : ℚ) • X 2 ^ 2]
    f ≠ 0 ∧ (∀ i j : Fin 3, pderiv i (f j) = pderiv j (f i)) ∧
      (∃ g : MvPolynomial (Fin 3) ℚ, ∀ i : Fin 3, pderiv i g = f i) ∧
      Subsingleton (KaehlerDifferential.DeRhamCohomology ℚ (MvPolynomial (Fin 3) ℚ) 1) := by
  let f : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    ![X 1 * X 2 + 1, X 0 * X 2, X 0 * X 1 + (3 : ℚ) • X 2 ^ 2]
  have hne : f ≠ 0 := by
    intro hf0
    have h1 := congr_arg (fun p : MvPolynomial (Fin 3) ℚ ↦ constantCoeff p) (congr_fun hf0 0)
    simp [f] at h1
  have hcomm : ∀ i j : Fin 3, pderiv i (f j) = pderiv j (f i) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f]
  exact ⟨hne, hcomm, exists_pderiv_eq_of_pderiv_comm hcomm,
    KaehlerDifferential.subsingleton_deRhamCohomology_one_mvPolynomial 3⟩

/-- Positive homogeneous Koszul witness in `ℚ[X₀, X₁, X₂]`: the skew-symmetric matrix
`f i j = X i * X j ^ 2 - X j * X i ^ 2` is homogeneous of degree `3`, satisfies `f 0 1 ≠ 0` and the
Koszul cocycle identity, and therefore admits a degree-`2` homogeneous Koszul primitive `g`. -/
theorem koszul_witness_fin_three_rat :
    let f : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℚ :=
      fun i j ↦ X i * X j ^ 2 - X j * X i ^ 2
    f 0 1 ≠ 0 ∧ (∀ i j : Fin 3, (f i j).IsHomogeneous 3) ∧
      (∃ g : Fin 3 → MvPolynomial (Fin 3) ℚ,
        (∀ i : Fin 3, (g i).IsHomogeneous 2) ∧
          ∀ i j : Fin 3, f i j = X i * g j - X j * g i) := by
  let f : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℚ :=
    fun i j ↦ X i * X j ^ 2 - X j * X i ^ 2
  have h01 : f 0 1 ≠ 0 := by
    intro h0
    let m : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
    have hc := congr_arg (fun p : MvPolynomial (Fin 3) ℚ ↦ p.coeff m) h0
    have hcoeff1 : (X (R := ℚ) (0 : Fin 3) * X 1 ^ 2).coeff m = 1 := by
      dsimp only [m]
      rw [coeff_X_mul, X_pow_eq_monomial, coeff_monomial]
      simp
    have hcoeff2 : (X (R := ℚ) (1 : Fin 3) * X 0 ^ 2).coeff m = 0 := by
      dsimp only [m]
      rw [coeff_X_mul', ite_eq_left (by simp [Finsupp.mem_support_iff]), X_pow_eq_monomial,
        coeff_monomial]
      have hne : Finsupp.single (0 : Fin 3) 2 ≠
          Finsupp.single 0 1 + Finsupp.single 1 2 - Finsupp.single 1 1 := by
        intro hEq
        have hv := congr_arg (fun s : Fin 3 →₀ ℕ ↦ s 0) hEq
        simp at hv
      rw [ite_eq_right hne]
    have hsub : (f 0 1).coeff m = (X (R := ℚ) (0 : Fin 3) * X 1 ^ 2).coeff m -
        (X (R := ℚ) (1 : Fin 3) * X 0 ^ 2).coeff m :=
      map_sub (coeffAddMonoidHom m) _ _
    rw [hsub, hcoeff1, hcoeff2, sub_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact one_ne_zero hc
  have hhom : ∀ i j : Fin 3, (f i j).IsHomogeneous 3 := fun i j ↦
    ((isHomogeneous_X ℚ i).mul (isHomogeneous_X_pow j 2)).sub
      ((isHomogeneous_X ℚ j).mul (isHomogeneous_X_pow i 2))
  have hex : ∃ g : Fin 3 → MvPolynomial (Fin 3) ℚ,
      (∀ i : Fin 3, (g i).IsHomogeneous 2) ∧ ∀ i j : Fin 3, f i j = X i * g j - X j * g i :=
    (exists_isHomogeneous_eq_X_mul_sub_X_mul_iff (n := 2) (d := 3) (by decide) hhom).mpr
      ⟨fun i ↦ by simp [f], fun i j ↦ by dsimp [f]; ring, fun i j k ↦ by dsimp [f]; ring⟩
  exact ⟨h01, hhom, hex⟩

/-- Sharpness witness for `1 ≤ d` and `constantCoeff = 0` in Koszul exactness: over `ℚ[X₀, X₁]`,
the constant skew-symmetric matrix with `f 0 1 = 1` satisfies `f i i = 0`, `f i j = -f j i`,
degree-`0` homogeneity, and `X i * f j k - X j * f i k + X k * f i j = 0`, yet is not of the form
`X i * g j - X j * g i`. -/
theorem not_exists_eq_X_mul_sub_X_mul_constant_fin_two :
    let f : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun i j ↦ if i < j then 1 else if j < i then -1 else 0
    f 0 1 = 1 ∧ (∀ i : Fin 2, f i i = 0) ∧ (∀ i j : Fin 2, f i j = -f j i) ∧
      (∀ i j : Fin 2, (f i j).IsHomogeneous 0) ∧
      (∀ i j k : Fin 2, X i * f j k - X j * f i k + X k * f i j = 0) ∧
      ¬ ∃ g : Fin 2 → MvPolynomial (Fin 2) ℚ,
        ∀ i j : Fin 2, f i j = X i * g j - X j * g i := by
  let f : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ :=
    fun i j ↦ if i < j then 1 else if j < i then -1 else 0
  have h01 : f 0 1 = 1 := by simp [f]
  have hdiag : ∀ i : Fin 2, f i i = 0 := fun i ↦ by simp [f]
  have hskew : ∀ i j : Fin 2, f i j = -f j i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [f]
  have hhom : ∀ i j : Fin 2, (f i j).IsHomogeneous 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [f, isHomogeneous_one, isHomogeneous_zero,
      IsHomogeneous.neg]
  have hkos : ∀ i j k : Fin 2, X i * f j k - X j * f i k + X k * f i j = 0 := fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [f]
  have hno : ¬ ∃ g : Fin 2 → MvPolynomial (Fin 2) ℚ,
      ∀ i j : Fin 2, f i j = X i * g j - X j * g i := by
    rintro ⟨g, hg⟩
    have hcc := congr_arg (fun p : MvPolynomial (Fin 2) ℚ ↦ constantCoeff p) (hg 0 1)
    rw [h01, map_one, map_sub, map_mul, map_mul, constantCoeff_X, constantCoeff_X, zero_mul,
      zero_mul, sub_zero] at hcc
    exact one_ne_zero hcc
  exact ⟨h01, hdiag, hskew, hhom, hkos, hno⟩

/-- Sharpness witness for `1 ≤ n` in degree-`1 → 0` Koszul exactness: in the univariate algebra
`ℚ[X₀]` (`Fin 1`), the constant tuple `g _ = 1` satisfies `∀ i j, X i * g j = X j * g i`, yet is
not of the form `g i = X i * h`. -/
theorem not_exists_eq_X_mul_fin_one :
    let g : Fin 1 → MvPolynomial (Fin 1) ℚ := fun _ ↦ 1
    (∀ i j : Fin 1, X i * g j = X j * g i) ∧
      ¬ ∃ h : MvPolynomial (Fin 1) ℚ, ∀ i : Fin 1, g i = X i * h := by
  let g : Fin 1 → MvPolynomial (Fin 1) ℚ := fun _ ↦ 1
  refine ⟨fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j], ?_⟩
  rintro ⟨h, hh⟩
  have hcc := congr_arg (fun p : MvPolynomial (Fin 1) ℚ ↦ constantCoeff p) (hh 0)
  simp at hcc

end Witnesses

end MvPolynomial

namespace KaehlerDifferential

section MvCartierObstruction

/-- The characteristic-two multivariate Cartier obstruction `1`-form
`ι(X₀ • D (ZMod 2) _ (X₀))` in `⋀[(ZMod 2)[X₀, X₁]]^1 Ω[(ZMod 2)[X₀, X₁]⁄ZMod 2]`. -/
@[expose] noncomputable def mvCartierObstructionForm :
    ↥(⋀[MvPolynomial (Fin 2) (ZMod 2)]^1 Ω[MvPolynomial (Fin 2) (ZMod 2)⁄ZMod 2]) :=
  ⟨ExteriorAlgebra.ι (MvPolynomial (Fin 2) (ZMod 2))
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) •
        D (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) (MvPolynomial.X 0)),
    by simpa only [pow_one] using LinearMap.mem_range_self _ _⟩

/-- Definitional unfolding of `KaehlerDifferential.mvCartierObstructionForm`. -/
theorem mvCartierObstructionForm_def :
    mvCartierObstructionForm =
      ⟨ExteriorAlgebra.ι (MvPolynomial (Fin 2) (ZMod 2))
          ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) •
            D (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) (MvPolynomial.X 0)),
        by simpa only [pow_one] using LinearMap.mem_range_self _ _⟩ := rfl

/-- Underlying exterior algebra element of `mvCartierObstructionForm` is `ι (X₀ • D X₀)`. -/
@[simp, grind =]
theorem coe_mvCartierObstructionForm :
    (mvCartierObstructionForm :
        ExteriorAlgebra (MvPolynomial (Fin 2) (ZMod 2)) Ω[MvPolynomial (Fin 2) (ZMod 2)⁄ZMod 2]) =
      ExteriorAlgebra.ι (MvPolynomial (Fin 2) (ZMod 2))
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) •
          D (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) (MvPolynomial.X 0)) := rfl

/-- `mvCartierObstructionForm` is a `1`-cocycle (`d_dR (X₀ dX₀) = dX₀ ∧ dX₀ = 0`). -/
theorem mvCartierObstructionForm_mem_deRhamCocycle :
    mvCartierObstructionForm ∈ deRhamCocycle (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) 1 := by
  rw [mem_deRhamCocycle_iff, coe_mvCartierObstructionForm, deRhamDiff_ι, extDeriv_smul_D,
    ExteriorAlgebra.ι_sq_zero]

/-- `mvCartierObstructionForm` is not a `1`-coboundary in `(ZMod 2)[X₀, X₁]`, because
`∂_{X₀} f` has vanishing `X₀¹`-coefficient for every `f : (ZMod 2)[X₀, X₁]`. -/
theorem mvCartierObstructionForm_notMem_deRhamCoboundary :
    mvCartierObstructionForm ∉ deRhamCoboundary (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) 1 := by
  rintro ⟨⟨y, hy⟩, hdy⟩
  have hy0 : y ∈ (1 : Submodule (MvPolynomial (Fin 2) (ZMod 2))
      (ExteriorAlgebra (MvPolynomial (Fin 2) (ZMod 2))
        Ω[MvPolynomial (Fin 2) (ZMod 2)⁄ZMod 2])) := by
    change y ∈ (LinearMap.range _) ^ 0 at hy
    rwa [pow_zero] at hy
  obtain ⟨f, rfl⟩ := Submodule.mem_one.mp hy0
  have h1 := congrArg Subtype.val hdy
  rw [coe_deRhamGradedDiff_apply, coe_mvCartierObstructionForm, deRhamDiff_algebraMap,
    ExteriorAlgebra.ι_inj] at h1
  have h2 := congr_arg
    (fun ω ↦ (mvPolynomialBasis (ZMod 2) (Fin 2)).repr ω 0) h1
  rw [mvPolynomialBasis_repr_apply, LinearEquiv.map_smul, Finsupp.smul_apply,
    mvPolynomialBasis_repr_apply, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one] at h2
  have hc := congr_arg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦
    p.coeff (Finsupp.single 0 1)) h2
  rw [MvPolynomial.coeff_pderiv, Finsupp.single_eq_same, MvPolynomial.X,
    MvPolynomial.coeff_monomial] at hc
  simp only [↓reduceIte] at hc
  have htwo : ((1 : ℕ) + 1 : ZMod 2) = 0 := by decide
  rw [htwo, mul_zero] at hc
  exact zero_ne_one hc

/-- Sharpness witness for `[Algebra ℚ R]` in `subsingleton_deRhamCohomology_one_mvPolynomial`:
in characteristic `2`, `DeRhamCohomology (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) 1` is nontrivial,
witnessed by the class of `mvCartierObstructionForm`. -/
theorem nontrivial_deRhamCohomology_one_zmod_two_mvPolynomial :
    Nontrivial (DeRhamCohomology (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) 1) := by
  refine ⟨⟨deRhamCohomologyMk (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) 1
      ⟨mvCartierObstructionForm, mvCartierObstructionForm_mem_deRhamCocycle⟩, 0, ?_⟩⟩
  rw [ne_eq, deRhamCohomologyMk_eq_zero_iff]
  exact mvCartierObstructionForm_notMem_deRhamCoboundary

end MvCartierObstruction

end KaehlerDifferential

end

