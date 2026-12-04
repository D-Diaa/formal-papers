module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Smooth

import PaperLib.AlgebraicGeometry.Modules.DModules.BernsteinSato.BrieskornTwo
import PaperLib.AlgebraicGeometry.Modules.DModules.BernsteinSato.DeformedFourFive
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Roots

/-!
# Specialization at `s = -1`, Coordinate Base Cases, and Two-Variable Bernstein–Sato Roots

This module establishes the coordinate-free specialization identity at `s = -1`, the exact
Bernstein–Sato polynomial of a smooth coordinate, and Yano's two-variable Brieskorn and
semi-quasihomogeneous Bernstein–Sato formulas unconditionally under standard Lean axioms:

1. `PaperLib.DifferentialOperator.eval_neg_one_eq_zero_of_mem_bernsteinSatoIdeal` and
   `PaperLib.DifferentialOperator.bernsteinSatoIdeal_eq_top_iff_isUnit`: specialization at
   `s = -1` on any integral domain `R` over a characteristic-zero field `K`, showing `-1` is a
   root of every `b ∈ bernsteinSatoIdeal K R f` whenever `f ≠ 0` and `¬ IsUnit f`.
2. `PaperLib.DifferentialOperator.bernsteinSatoPolynomial_X` and
   `PaperLib.AlgebraicGeometry.Scheme.bernsteinSatoPolynomial_spec_X`: constructive computation
   `b_X(s) = s + 1` on `K[X]` and `Spec (.of K[X])`.
3. `PaperLib.AlgebraicGeometry.Scheme.exists_smooth_dim_one_bernsteinSato_root_eq_neg_dim` and
   `PaperLib.AlgebraicGeometry.Scheme.bernsteinSatoPolynomial_zero_eval_zero`: smooth
   one-dimensional coordinate root `-1 = -dim X` on `Spec (.of ℚ[X])` and vanishing of
   `b_0(s) = s` at `0`.
4. **Yano's Brieskorn and semi-quasihomogeneous two-variable formulas** (Yano 1978, §§11 & 18;
   Kashiwara 2003, Example 6.19):
   `PaperLib.DifferentialOperator.yano_bernsteinSatoPolynomial_brieskorn_two`,
   `PaperLib.DifferentialOperator.bernsteinSatoPolynomial_cusp`, and
   `PaperLib.DifferentialOperator.yano_bernsteinSatoPolynomial_deformed_four_five` for `x^a + y^b`
   (`gcd(a, b) = 1`) and `x^5 + x^3 y^2 + y^4` in `MvPolynomial (Fin 2) K`.

## Main definitions

- `PaperLib.DifferentialOperator.yanoDeformedExponents`: the 13 negated roots of
  `b_{x^5 + x^3 y^2 + y^4}`.

## Main results

- `PaperLib.DifferentialOperator.mul_evalBaseScalar_neg_one_eq_eval`,
  `PaperLib.DifferentialOperator.eval_neg_one_eq_zero_of_mem_bernsteinSatoIdeal`,
  `PaperLib.DifferentialOperator.bernsteinSatoIdeal_eq_top_iff_isUnit`,
  `PaperLib.DifferentialOperator.bernsteinSatoIdeal_X`,
  `PaperLib.DifferentialOperator.bernsteinSatoPolynomial_X`
- `PaperLib.AlgebraicGeometry.Scheme.bernsteinSatoPolynomial_spec_X`,
  `PaperLib.AlgebraicGeometry.Scheme.exists_smooth_dim_one_bernsteinSato_root_eq_neg_dim`,
  `PaperLib.AlgebraicGeometry.Scheme.bernsteinSatoPolynomial_zero_eval_zero`
- `PaperLib.DifferentialOperator.yano_bernsteinSatoPolynomial_brieskorn_two`,
  `PaperLib.DifferentialOperator.bernsteinSatoPolynomial_cusp`,
  `PaperLib.DifferentialOperator.yanoDeformedExponents_def`,
  `PaperLib.DifferentialOperator.yano_bernsteinSatoPolynomial_deformed_four_five`

## References

- J.-E. Björk, *Rings of Differential Operators*, North-Holland Math. Library **21**,
  North-Holland, Amsterdam, 1979, DOI: 10.1016/s0924-6509(08)x7036-9.
- M. Kashiwara, *$D$-Modules and Microlocal Calculus*, Transl. Math. Monogr. **217**, Amer. Math.
  Soc., Providence, RI, 2003, ISBN 978-0-8218-2766-6, Example 6.19.
- T. Yano, *On the theory of $b$-functions*, Publ. Res. Inst. Math. Sci. **14** (1978), no. 1,
  111–202, DOI: 10.2977/prims/1195189282, Sections 11 & 18.
-/

public section

open scoped Polynomial

universe u

/-! ### 1. Specialization at `s = -1` and smooth coordinate base cases -/

namespace PaperLib.DifferentialOperator

open _root_.DifferentialOperator

section SpecializationNegOne

private def HasPolyZPowAction {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] (u : Lˣ)
    (T : Module.End K L) : Prop :=
  ∀ x : L, ∃ G : L[X], ∀ m : ℤ,
    T (x * ((u ^ m : Lˣ) : L)) = G.eval (algebraMap K L (m : K)) * ((u ^ m : Lˣ) : L)

private lemma hasPolyZPowAction_lsmul {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    (u : Lˣ) (a : L) : HasPolyZPowAction u (Algebra.lsmul K K L a) :=
  fun x ↦ ⟨Polynomial.C (a * x), fun m ↦ by
    rw [Algebra.lsmul_apply, smul_eq_mul, Polynomial.eval_C, mul_assoc]⟩

private lemma derivation_zpow_unit {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    (D : Derivation K L L) (u : Lˣ) (m : ℤ) :
    D ((u ^ m : Lˣ) : L) =
      algebraMap K L (m : K) * (D (u : L) * (↑u⁻¹ : L) * ((u ^ m : Lˣ) : L)) := by
  have hnat : ∀ n : ℕ, D ((u : L) ^ n) =
      algebraMap K L (n : K) * (D (u : L) * (↑u⁻¹ : L) * (u : L) ^ n) := fun n ↦ by
    rcases n with _ | n
    · simp
    · rw [Derivation.leibniz_pow, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul K,
        Algebra.smul_def, smul_eq_mul]
      have hu : (↑u⁻¹ : L) * (u : L) ^ (n + 1) = (u : L) ^ n := by
        rw [pow_succ', ← mul_assoc, Units.inv_mul, one_mul]
      calc algebraMap K L ((n + 1 : ℕ) : K) * ((u : L) ^ n * D (u : L))
          = algebraMap K L ((n + 1 : ℕ) : K) * (D (u : L) * ((↑u⁻¹ : L) * (u : L) ^ (n + 1))) := by
            rw [hu]; ring
        _ = algebraMap K L ((n + 1 : ℕ) : K) * (D (u : L) * (↑u⁻¹ : L) * (u : L) ^ (n + 1)) := by
            ring
  rcases m with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Int.cast_natCast, hnat n]
  · rw [Int.negSucc_eq, ← Nat.cast_one, ← Nat.cast_add, zpow_neg, zpow_natCast]
    let v : Lˣ := u ^ (n + 1)
    have hmul : (v : L) * (↑v⁻¹ : L) = 1 := Units.mul_inv v
    have hd1 : D ((v : L) * (↑v⁻¹ : L)) = 0 := by rw [hmul, D.map_one_eq_zero]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hd1
    have hinv : D (↑v⁻¹ : L) = -(↑v⁻¹ : L) * (↑v⁻¹ : L) * D (v : L) := by
      calc D (↑v⁻¹ : L) = (↑v⁻¹ : L) * ((v : L) * D (↑v⁻¹ : L)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (↑v⁻¹ : L) * (-(↑v⁻¹ : L) * D (v : L)) := by
            congr 1; linear_combination hd1
        _ = -(↑v⁻¹ : L) * (↑v⁻¹ : L) * D (v : L) := by ring
    change D (↑v⁻¹ : L) = _
    rw [hinv]
    have hv : (v : L) = (u : L) ^ (n + 1) := Units.val_pow_eq_pow_val u (n + 1)
    rw [hv, hnat (n + 1), ← hv, Int.cast_neg, Int.cast_natCast, map_neg]
    have hcancel : (↑v⁻¹ : L) * (v : L) = 1 := Units.inv_mul v
    calc -(↑v⁻¹ : L) * (↑v⁻¹ : L) *
          (algebraMap K L ((n + 1 : ℕ) : K) * (D (u : L) * (↑u⁻¹ : L) * (v : L)))
        = -algebraMap K L ((n + 1 : ℕ) : K) *
            (D (u : L) * (↑u⁻¹ : L) * ((↑v⁻¹ : L) * ((↑v⁻¹ : L) * (v : L)))) := by ring
      _ = -algebraMap K L ((n + 1 : ℕ) : K) * (D (u : L) * (↑u⁻¹ : L) * (↑v⁻¹ : L)) := by
            rw [hcancel, mul_one]

private lemma hasPolyZPowAction_derivation {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    (u : Lˣ) (D : Derivation K L L) : HasPolyZPowAction u (D : Module.End K L) :=
  fun x ↦ ⟨Polynomial.C (D x) + Polynomial.C (x * D (u : L) * (↑u⁻¹ : L)) * Polynomial.X,
    fun m ↦ by
      change D (x * ((u ^ m : Lˣ) : L)) = _
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, derivation_zpow_unit D u m,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        Polynomial.eval_X]
      ring⟩

private lemma hasPolyZPowAction_of_mem {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    (u : Lˣ) {T : Module.End K L} (hT : T ∈ derivationMulSubalgebra K L) :
    HasPolyZPowAction u T := by
  rw [derivationMulSubalgebra_def] at hT
  induction hT using Algebra.adjoin_induction with
  | mem Q hQ =>
    rcases hQ with ⟨a, rfl⟩ | ⟨D, rfl⟩
    · exact hasPolyZPowAction_lsmul u a
    · exact hasPolyZPowAction_derivation u D
  | algebraMap c =>
    intro x
    refine ⟨Polynomial.C (c • x), fun m ↦ ?_⟩
    rw [Module.algebraMap_end_apply, Polynomial.eval_C, smul_mul_assoc]
  | add S₁ S₂ _ _ ih₁ ih₂ =>
    intro x
    obtain ⟨G₁, hG₁⟩ := ih₁ x
    obtain ⟨G₂, hG₂⟩ := ih₂ x
    refine ⟨G₁ + G₂, fun m ↦ ?_⟩
    rw [LinearMap.add_apply, hG₁ m, hG₂ m, Polynomial.eval_add, add_mul]
  | mul S₁ S₂ _ _ ih₁ ih₂ =>
    classical
    intro x
    obtain ⟨G₂, hG₂⟩ := ih₂ x
    choose H hH using fun i : ℕ ↦ ih₁ (G₂.coeff i)
    refine ⟨∑ i ∈ G₂.support, Polynomial.X ^ i * H i, fun m ↦ ?_⟩
    change S₁ (S₂ (x * ((u ^ m : Lˣ) : L))) = _
    rw [hG₂ m, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    have hsmul : ∀ i : ℕ,
        G₂.coeff i * algebraMap K L (m : K) ^ i * ((u ^ m : Lˣ) : L) =
          ((m : K) ^ i) • (G₂.coeff i * ((u ^ m : Lˣ) : L)) := fun i ↦ by
      rw [Algebra.smul_def, map_pow]; ring
    simp_rw [hsmul]
    rw [map_sum]
    simp_rw [S₁.map_smul, hH _ m, Algebra.smul_def, map_pow]
    have hev_sum : (∑ i ∈ G₂.support, Polynomial.X ^ i * H i).eval (algebraMap K L (m : K)) =
        ∑ i ∈ G₂.support, (Polynomial.X ^ i * H i).eval (algebraMap K L (m : K)) :=
      map_sum (Polynomial.evalRingHom (algebraMap K L (m : K))) _ _
    rw [hev_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    ring

private lemma poly_eq_of_eval_natCast_eq {L : Type*} [CommRing L] [IsDomain L] [CharZero L]
    {p q : L[X]} (h : ∀ n : ℕ, p.eval (n : L) = q.eval (n : L)) : p = q := by
  classical
  by_contra hpq
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hpq
  let s : Finset L := (Finset.range ((p - q).natDegree + 1)).image (Nat.cast : ℕ → L)
  have hs_sub : s ⊆ (p - q).roots.toFinset := by
    intro z hz
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hd, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h n, sub_self]
  have hcard_s : s.card = (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hle₁ : s.card ≤ (p - q).roots.toFinset.card := Finset.card_le_card hs_sub
  have hle₂ : (p - q).roots.toFinset.card ≤ (p - q).roots.card := Multiset.toFinset_card_le _
  have hle₃ : (p - q).roots.card ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
  omega

/-- **Specialization identity at `s = -1`**: over a characteristic-zero field `K` and an integral
domain `R`, if `P : (derivationMulSubalgebra K R)[X]` witnesses `b ∈ bernsteinSatoIdeal K R f`
for `f ≠ 0`, then `f * (evalBaseScalar P (-1 : K)) 1 = algebraMap K R (b.eval (-1 : K))`. -/
theorem mul_evalBaseScalar_neg_one_eq_eval {K R : Type*} [Field K] [CharZero K] [CommRing R]
    [IsDomain R] [Algebra K R] {f : R} (hf0 : f ≠ 0) {b : K[X]}
    {P : (derivationMulSubalgebra K R)[X]}
    (hP : ∀ m : ℕ, (evalBaseScalar P (m : K) : Module.End K R) (f ^ (m + 1)) =
      b.eval (m : K) • f ^ m) :
    f * (evalBaseScalar P (-1 : K) : Module.End K R) 1 = algebraMap K R (b.eval (-1 : K)) := by
  classical
  let L := Localization.Away f
  let ι : R →+* L := algebraMap R L
  have hinj : Function.Injective ι :=
    IsLocalization.injective L (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf0))
  have _ : IsDomain L := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf0))
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have _ : Algebra.FormallyEtale R L := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f)
  let u : Lˣ := (IsLocalization.Away.algebraMap_isUnit f).unit
  have hu_val : (u : L) = ι f := rfl
  let Q : (derivationMulSubalgebra K L)[X] :=
    P.map (derivationMulSubalgebraEtaleAlgHom K R L).toRingHom
  choose H hH using fun j : ℕ ↦
    hasPolyZPowAction_of_mem u (Q.coeff j).2 (u : L)
  let G : L[X] := ∑ j ∈ Q.support, Polynomial.X ^ j * H j
  have hQ_all : ∀ m : ℤ,
      (evalBaseScalar Q (m : K) : Module.End K L) ((u ^ (m + 1) : Lˣ) : L) =
        G.eval (algebraMap K L (m : K)) * ((u ^ m : Lˣ) : L) := fun m ↦ by
    have hum1 : ((u ^ (m + 1) : Lˣ) : L) = (u : L) * ((u ^ m : Lˣ) : L) := by
      rw [zpow_add_one, Units.val_mul, mul_comm]
    rw [hum1, evalBaseScalar_eq_sum]
    change ((derivationMulSubalgebra K L).val
      (∑ i ∈ Q.support, (m : K) ^ i • Q.coeff i)) ((u : L) * ((u ^ m : Lˣ) : L)) = _
    rw [map_sum, LinearMap.sum_apply]
    have hterm_q : ∀ i : ℕ,
        ((derivationMulSubalgebra K L).val ((m : K) ^ i • Q.coeff i))
          ((u : L) * ((u ^ m : Lˣ) : L)) =
        algebraMap K L (m : K) ^ i *
          ((H i).eval (algebraMap K L (m : K)) * ((u ^ m : Lˣ) : L)) :=
      fun i ↦ by
        rw [map_smul, LinearMap.smul_apply, Subalgebra.coe_val, hH i m, Algebra.smul_def,
          map_pow]
    simp_rw [hterm_q]
    have hev_sum : G.eval (algebraMap K L (m : K)) =
        ∑ j ∈ Q.support, (Polynomial.X ^ j * H j).eval (algebraMap K L (m : K)) :=
      map_sum (Polynomial.evalRingHom (algebraMap K L (m : K))) _ _
    rw [hev_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hG_eq : G = b.map (algebraMap K L) := by
    refine poly_eq_of_eval_natCast_eq fun n ↦ ?_
    have hn_cast : (n : L) = algebraMap K L (n : K) := (map_natCast (algebraMap K L) n).symm
    rw [hn_cast]
    have h1 := hQ_all (n : ℤ)
    have hu_n1 : ((u ^ ((n : ℤ) + 1) : Lˣ) : L) = ι (f ^ (n + 1)) := by
      rw [← Nat.cast_one, ← Nat.cast_add, zpow_natCast, Units.val_pow_eq_pow_val, hu_val, map_pow]
    have hu_n : ((u ^ (n : ℤ) : Lˣ) : L) = ι (f ^ n) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, hu_val, map_pow]
    rw [Int.cast_natCast, hu_n1, ← map_evalBaseScalar (derivationMulSubalgebraEtaleAlgHom K R L)
      P (n : K), derivationMulSubalgebraEtaleAlgHom_algebraMap, hP n, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply K R L, ← hu_n] at h1
    have h2 : G.eval (algebraMap K L (n : K)) = algebraMap K L (b.eval (n : K)) :=
      (Units.mul_left_inj (u ^ (n : ℤ))).mp h1.symm
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    exact h2
  have hm1 := hQ_all (-1 : ℤ)
  have hcast_m1 : ((-1 : ℤ) : K) = -1 := by simp
  have hu0 : ((u ^ ((-1 : ℤ) + 1) : Lˣ) : L) = ι 1 := by simp
  have hum1_val : ((u ^ (-1 : ℤ) : Lˣ) : L) = (↑u⁻¹ : L) := by simp
  rw [hcast_m1, hu0, ← map_evalBaseScalar (derivationMulSubalgebraEtaleAlgHom K R L) P (-1 : K),
    derivationMulSubalgebraEtaleAlgHom_algebraMap, hG_eq, Polynomial.eval_map,
    Polynomial.eval₂_hom, hum1_val] at hm1
  apply hinj
  rw [map_mul, ← hu_val, hm1, ← IsScalarTower.algebraMap_apply K R L]
  calc (u : L) * (algebraMap K L (b.eval (-1 : K)) * (↑u⁻¹ : L))
      = algebraMap K L (b.eval (-1 : K)) * ((u : L) * (↑u⁻¹ : L)) := by ring
    _ = algebraMap K L (b.eval (-1 : K)) := by rw [Units.mul_inv, mul_one]

/-- Every polynomial `b ∈ bernsteinSatoIdeal K R f` of a nonzero non-unit `f` in an integral domain
`R` over a characteristic-zero field `K` vanishes at `-1`. -/
theorem eval_neg_one_eq_zero_of_mem_bernsteinSatoIdeal {K R : Type*} [Field K] [CharZero K]
    [CommRing R] [IsDomain R] [Algebra K R] {f : R} (hf0 : f ≠ 0) (hnu : ¬ IsUnit f) {b : K[X]}
    (hb : b ∈ bernsteinSatoIdeal K R f) :
    b.eval (-1 : K) = 0 := by
  obtain ⟨P, hP⟩ := mem_bernsteinSatoIdeal_iff.mp hb
  have hrel := mul_evalBaseScalar_neg_one_eq_eval hf0 hP
  by_contra hne
  have hunit : IsUnit (algebraMap K R (b.eval (-1 : K))) :=
    (IsUnit.mk0 _ hne).map (algebraMap K R)
  rw [← hrel] at hunit
  exact hnu (isUnit_of_mul_isUnit_left hunit)

/-- **Coordinate-free unit dichotomy**: for a nonzero element `f` of an integral domain `R` over a
characteristic-zero field `K`, `bernsteinSatoIdeal K R f = ⊤ ↔ IsUnit f`. -/
theorem bernsteinSatoIdeal_eq_top_iff_isUnit {K R : Type*} [Field K] [CharZero K] [CommRing R]
    [IsDomain R] [Algebra K R] {f : R} (hf0 : f ≠ 0) :
    bernsteinSatoIdeal K R f = ⊤ ↔ IsUnit f := by
  refine ⟨fun htop ↦ ?_, bernsteinSatoIdeal_eq_top_of_isUnit⟩
  by_contra hnu
  have h1 : (1 : K[X]) ∈ bernsteinSatoIdeal K R f := htop ▸ Submodule.mem_top
  have h0 := eval_neg_one_eq_zero_of_mem_bernsteinSatoIdeal hf0 hnu h1
  rw [Polynomial.eval_one] at h0
  exact one_ne_zero h0

/-- Exact Bernstein–Sato ideal of the coordinate variable `Polynomial.X` in `K[X]`. -/
theorem bernsteinSatoIdeal_X (K : Type*) [Field K] [CharZero K] :
    bernsteinSatoIdeal K K[X] Polynomial.X = Ideal.span {Polynomial.X + 1} := by
  refine le_antisymm (fun b hb ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · have hroot := eval_neg_one_eq_zero_of_mem_bernsteinSatoIdeal Polynomial.X_ne_zero
      Polynomial.not_isUnit_X hb
    rw [Ideal.mem_span_singleton, show Polynomial.X + (1 : K[X]) =
      Polynomial.X - Polynomial.C (-1 : K) by simp, Polynomial.dvd_iff_isRoot]
    exact hroot
  · refine mem_bernsteinSatoIdeal_iff.mpr
      ⟨Polynomial.C ⟨(Polynomial.derivative' : Derivation K K[X] K[X]),
        derivation_mem_derivationMulSubalgebra Polynomial.derivative'⟩, fun m ↦ ?_⟩
    rw [evalBaseScalar_C]
    change Polynomial.derivative (Polynomial.X ^ (m + 1)) =
      (Polynomial.X + 1).eval (m : K) • Polynomial.X ^ m
    rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Nat.cast_add, Nat.cast_one, Algebra.smul_def, Polynomial.algebraMap_eq,
      Polynomial.C_add, Polynomial.C_1, Polynomial.C_eq_natCast]

/-- **Exact Bernstein–Sato polynomial of a smooth coordinate**: over any characteristic-zero field
`K`, `bernsteinSatoPolynomial K K[X] Polynomial.X = Polynomial.X + 1`. -/
theorem bernsteinSatoPolynomial_X (K : Type*) [Field K] [CharZero K] :
    bernsteinSatoPolynomial K K[X] Polynomial.X = Polynomial.X + 1 :=
  (eq_bernsteinSatoPolynomial_of_monic_of_span (Polynomial.monic_X_add_C 1)
    (bernsteinSatoIdeal_X K).symm).symm

end SpecializationNegOne

end PaperLib.DifferentialOperator

namespace PaperLib.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme

/-- **Bernstein–Sato polynomial of the affine coordinate on `𝔸¹_K`**: under standard Lean axioms,
for `x = (ΓSpecIso (.of K[X])).inv Polynomial.X`, `(Spec (.of K[X])).bernsteinSatoPolynomial K x =
Polynomial.X + 1`. -/
theorem bernsteinSatoPolynomial_spec_X (K : Type u) [Field K] [CharZero K] :
    (Spec (.of K[X])).bernsteinSatoPolynomial K
      ((ΓSpecIso (.of K[X])).inv Polynomial.X) = Polynomial.X + 1 := by
  have hspec := bernsteinSatoPolynomial_spec K K[X] Polynomial.X
  exact hspec.trans (PaperLib.DifferentialOperator.bernsteinSatoPolynomial_X K)

/-- **One-dimensional coordinate root at `-dim X`**: on the `1`-dimensional smooth `ℚ`-scheme
`X = Spec (.of ℚ[X])`, the nonzero coordinate `f = (ΓSpecIso (.of ℚ[X])).inv Polynomial.X`
satisfies `(X.bernsteinSatoPolynomial ℚ f).eval (-(X.varietyDim ℚ : ℚ)) = 0`. -/
theorem exists_smooth_dim_one_bernsteinSato_root_eq_neg_dim :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (_ : X.Over (Spec (.of ℚ)))
      (_ : X.IsSmoothVarietyOver ℚ) (f : Γ(X, ⊤)),
      f ≠ 0 ∧ X.varietyDim ℚ = 1 ∧
        (X.bernsteinSatoPolynomial ℚ f).eval (-(X.varietyDim ℚ : ℚ)) = 0 := by
  refine ⟨Spec (.of ℚ[X]), inferInstance, inferInstance, inferInstance,
    (ΓSpecIso (.of ℚ[X])).inv Polynomial.X, ?_, varietyDim_spec_polynomial ℚ, ?_⟩
  · intro h0
    apply Polynomial.X_ne_zero (R := ℚ)
    have hinj := (ΓSpecIso (.of ℚ[X])).symm.commRingCatIsoToRingEquiv.injective
    exact hinj (h0.trans (map_zero _).symm)
  · rw [bernsteinSatoPolynomial_spec_X ℚ, varietyDim_spec_polynomial ℚ]
    norm_num

/-- **Root `0` at `f = 0`**: on `Spec (.of ℚ[X])`, `bernsteinSatoPolynomial` vanishes at `0` when
`f = 0`, showing `f ≠ 0` is necessary for strict negativity of all roots. -/
theorem bernsteinSatoPolynomial_zero_eval_zero :
    ((Spec (.of ℚ[X])).bernsteinSatoPolynomial ℚ 0).eval 0 = 0 := by
  rw [(Spec (.of ℚ[X])).bernsteinSatoPolynomial_zero ℚ, Polynomial.eval_X]

end PaperLib.AlgebraicGeometry.Scheme

/-! ### 2. Yano's two-variable Brieskorn and semi-quasihomogeneous Bernstein–Sato formulas -/

namespace PaperLib.DifferentialOperator

open _root_.DifferentialOperator

/-- **Yano's Bernstein–Sato polynomial formula for two-variable coprime Brieskorn polynomials**
(T. Yano, *On the theory of $b$-functions*, Publ. Res. Inst. Math. Sci. **14** (1978), no. 1,
111–202, DOI: 10.2977/prims/1195189282, Section 11; M. Kashiwara, *D-Modules and Microlocal
Calculus*, Amer. Math. Soc., 2003, Example 6.19): for `f = x^a + y^b ∈ K[x, y]` with `1 ≤ a`,
`1 ≤ b`, and `Nat.Coprime a b` over a characteristic-zero field `K`,
`b_f(s) = (s + 1) ∏_{(i, j) ∈ [1, a - 1] × [1, b - 1]} (s + i / a + j / b)`. -/
theorem yano_bernsteinSatoPolynomial_brieskorn_two
    (K : Type u) [Field K] [CharZero K] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    bernsteinSatoPolynomial K (MvPolynomial (Fin 2) K)
        (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) =
      (Polynomial.X + 1) *
        ∏ p ∈ Finset.Ico 1 a ×ˢ Finset.Ico 1 b,
          (Polynomial.X + Polynomial.C ((p.1 : K) / (a : K) + (p.2 : K) / (b : K))) :=
  bernsteinSatoPolynomial_brieskorn_two K ha hb hcop

/-- Exact Bernstein–Sato polynomial `(s + 5/6)(s + 1)(s + 7/6)` of the cusp `x^2 + y^3`. -/
theorem bernsteinSatoPolynomial_cusp (K : Type u) [Field K] [CharZero K] :
    bernsteinSatoPolynomial K (MvPolynomial (Fin 2) K)
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 3) =
      (Polynomial.X + Polynomial.C (5 / 6 : K)) * (Polynomial.X + 1) *
        (Polynomial.X + Polynomial.C (7 / 6 : K)) := by
  have hy := yano_bernsteinSatoPolynomial_brieskorn_two K (by omega : 1 ≤ 2) (by omega : 1 ≤ 3)
    (by decide : Nat.Coprime 2 3)
  have hset : Finset.Ico 1 2 ×ˢ Finset.Ico 1 3 = {(1, 1), (1, 2)} := by decide
  rw [hy, hset, Finset.prod_pair (by decide)]
  norm_num
  ring

/-- The 13 negated roots of the Bernstein–Sato polynomial of `g = x^5 + x^3 y^2 + y^4` computed in
Yano (1978, Section 18). -/
def yanoDeformedExponents : List ℚ :=
  [9 / 20, 11 / 20, 13 / 20, 7 / 10, 17 / 20, 9 / 10, 19 / 20, 1, 21 / 20, 11 / 10, 23 / 20,
    13 / 10, 27 / 20]

/-- Definitional unfolding of `PaperLib.DifferentialOperator.yanoDeformedExponents`. -/
theorem yanoDeformedExponents_def :
    yanoDeformedExponents =
      [9 / 20, 11 / 20, 13 / 20, 7 / 10, 17 / 20, 9 / 10, 19 / 20, 1, 21 / 20, 11 / 10, 23 / 20,
        13 / 10, 27 / 20] := by
  rfl

/-- **Yano's Bernstein–Sato polynomial of the semi-quasihomogeneous deformation `x^5 + x^3 y^2 +
y^4`** (T. Yano, *On the theory of $b$-functions*, Publ. Res. Inst. Math. Sci. **14** (1978),
no. 1, 111–202, DOI: 10.2977/prims/1195189282, Section 18): over any characteristic-zero field `K`,
the Bernstein–Sato polynomial of `g = x^5 + x^3 y^2 + y^4` in `K[x, y]` factors over
`yanoDeformedExponents` (shifting the exponent `31/20` of `x^5 + y^4` to `11/20`). -/
theorem yano_bernsteinSatoPolynomial_deformed_four_five
    (K : Type u) [Field K] [CharZero K] :
    bernsteinSatoPolynomial K (MvPolynomial (Fin 2) K)
        (MvPolynomial.X 0 ^ 5 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.X 1 ^ 4) =
      (yanoDeformedExponents.map fun β : ℚ ↦ Polynomial.X + Polynomial.C (β : K)).prod :=
  (bernsteinSatoPolynomial_deformed_four_five K).trans (by
    rw [deformedFourFiveExponents_def, yanoDeformedExponents_def])

end PaperLib.DifferentialOperator

end
