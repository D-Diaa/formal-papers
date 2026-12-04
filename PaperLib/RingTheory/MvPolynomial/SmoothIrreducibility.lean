/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.RingTheory.Jacobian.Smoothness

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.SeparableDegree

/-!
# Absolute Irreducibility from Smooth Rational Points

For a multivariate polynomial `f ∈ R[X_σ]` over a commutative semiring `R` in an arbitrary
variable index set `σ`, a point `x : σ → R` is an affine smooth point
(`MvPolynomial.IsAffineSmoothPoint f x`) if and only if its ambient vanishing order satisfies
`f.orderAt x = 1` (`MvPolynomial.isAffineSmoothPoint_iff_orderAt_eq_one`). At the origin `x = 0`,
this simplifies to vanishing constant term together with a nonzero linear monomial coefficient
(`MvPolynomial.isAffineSmoothPoint_zero_iff`).

Over any field `F` (of arbitrary characteristic, not necessarily perfect) and any variable set `σ`,
if a polynomial `f : MvPolynomial σ F` admits an `F`-rational affine smooth point `x : σ → F`, then
irreducibility of `f` in `F[X_σ]` is equivalent to absolute irreducibility
(`MvPolynomial.isAbsolutelyIrreducible_iff_irreducible_of_isAffineSmoothPoint`), and equivalently to
irreducibility over any algebraically closed extension `Ω / F`
(`MvPolynomial.irreducible_map_iff_of_isAffineSmoothPoint`).

## Main results

- `MvPolynomial.isAffineSmoothPoint_iff_orderAt_eq_one`: equivalence
  `IsAffineSmoothPoint f x ↔ f.orderAt x = 1` over any commutative semiring `R` and index set `σ`.
- `MvPolynomial.isAffineSmoothPoint_zero_iff`: specialization at the origin `0 : σ → R` via
  `constantCoeff f = 0` and a nonzero linear coefficient `f.coeff (Finsupp.single i 1) ≠ 0`.
- `MvPolynomial.IsAffineSmoothPoint.ne_zero`, `MvPolynomial.isAffineSmoothPoint_map_iff`:
  nonvanishing and injective coefficient-homomorphism invariance of affine smooth points.
- `MvPolynomial.isAbsolutelyIrreducible_iff_irreducible_of_isAffineSmoothPoint`,
  `MvPolynomial.IsAffineSmoothPoint.isAbsolutelyIrreducible`,
  `MvPolynomial.irreducible_map_iff_of_isAffineSmoothPoint`: equivalence of irreducibility and
  absolute irreducibility (and irreducibility over any algebraically closed extension `Ω / F`) in
  the presence of an `F`-rational affine smooth point over any field `F`.
- `MvPolynomial.isAbsolutelyIrreducible_iff_irreducible_of_eval_zero`,
  `MvPolynomial.isAbsolutelyIrreducible_iff_irreducible_of_constantCoeff_eq_zero`,
  `MvPolynomial.irreducible_map_iff_of_eval_zero`: origin specializations for polynomials with
  vanishing constant term and nonzero linear part.
- `MvPolynomial.isAbsolutelyIrreducible_parabola_rat`,
  `MvPolynomial.exists_irreducible_singular_not_isAbsolutelyIrreducible_rat`,
  `MvPolynomial.exists_irreducible_no_rat_point_not_isAbsolutelyIrreducible_rat`: positive and
  sharpness witnesses over `ℚ`.

## References

- D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, Undergraduate Texts in
  Mathematics, Springer, 2007, `doi:10.1007/978-0-387-35651-8`.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, `doi:10.1007/978-1-4612-5350-1`.
- S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
- S. Gao, *Absolute Irreducibility of Polynomials via Newton Polytopes*, J. Algebra 237 (2001),
  501–520, `doi:10.1006/jabr.2000.8586`.
- E. Kaltofen, *Fast parallel absolute irreducibility testing*, J. Symbolic Comput. 1 (1985),
  57–67, `doi:10.1016/s0747-7171(85)80029-8`.

## Tags

MvPolynomial, absolute irreducibility, smooth point, Frobenius descent, algebraic closure
-/

public section

universe u v w

namespace MvPolynomial

/-! ### 1. Ambient order-one characterization of smooth affine points -/

section SmoothOrderOne

variable {R σ : Type*} [CommSemiring R]

/-- Over any commutative semiring `R` and variable index set `σ`, a point `x : σ → R` is an affine
smooth point of `f : MvPolynomial σ R` if and only if `f.orderAt x = 1`. -/
theorem isAffineSmoothPoint_iff_orderAt_eq_one {f : MvPolynomial σ R} {x : σ → R} :
    IsAffineSmoothPoint f x ↔ f.orderAt x = 1 := by
  refine ⟨IsAffineSmoothPoint.orderAt_eq_one, fun hord ↦ ?_⟩
  have h0 : eval x f = 0 := orderAt_pos_iff.mp (by rw [hord]; exact zero_lt_one)
  have h1 : f.orderAt x = ((1 : ℕ) : ℕ∞) := by simpa using hord
  obtain ⟨⟨d, hd_coeff, hd_deg⟩, _⟩ := orderAt_eq_coe_iff.mp h1
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp hd_deg
  rw [coeff_single_one_taylor] at hd_coeff
  exact ⟨h0, i, hd_coeff⟩

/-- Over any commutative semiring `R` and variable index set `σ`, the origin `0 : σ → R` is an
affine smooth point of `f : MvPolynomial σ R` if and only if `constantCoeff f = 0` and at least one
linear coefficient `f.coeff (Finsupp.single i 1)` is nonzero. -/
theorem isAffineSmoothPoint_zero_iff {f : MvPolynomial σ R} :
    IsAffineSmoothPoint f 0 ↔
      constantCoeff f = 0 ∧ ∃ i : σ, f.coeff (Finsupp.single i 1) ≠ 0 := by
  rw [isAffineSmoothPoint_iff, eval_zero]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
  rw [← eval_zero, ← coeff_single_one_taylor 0 i f, taylor_zero]

/-- Any multivariate polynomial over a commutative semiring admitting an affine smooth point is
nonzero. -/
theorem IsAffineSmoothPoint.ne_zero {f : MvPolynomial σ R} {x : σ → R}
    (hs : IsAffineSmoothPoint f x) : f ≠ 0 := by
  intro h0
  have h := hs.orderAt_eq_one
  rw [h0, orderAt_zero] at h
  exact absurd h (by decide)

/-- Mapping coefficients along an injective semiring homomorphism `φ : R →+* S` preserves and
reflects affine smoothness at the image point `φ ∘ x`. -/
theorem isAffineSmoothPoint_map_iff {S : Type*} [CommSemiring S] {φ : R →+* S}
    (hφ : Function.Injective φ) {f : MvPolynomial σ R} {x : σ → R} :
    IsAffineSmoothPoint (f.map φ) (φ ∘ x) ↔ IsAffineSmoothPoint f x := by
  rw [isAffineSmoothPoint_iff_orderAt_eq_one, isAffineSmoothPoint_iff_orderAt_eq_one,
    Function.comp_def, orderAt_map hφ]

end SmoothOrderOne

/-! ### 2. Automorphism and Frobenius descent helpers -/

section DescentHelpers

private lemma isUnit_iff_totalDegree_eq_zero' {K σ : Type*} [Field K] {p : MvPolynomial σ K}
    (hp : p ≠ 0) : IsUnit p ↔ p.totalDegree = 0 := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hv; exact zero_ne_one hv
    have hmul : p.totalDegree + v.totalDegree = 0 := by
      rw [← totalDegree_mul_of_isDomain hp hv0, hv, totalDegree_one]
    omega
  · intro hdeg
    have hC : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg
    have hc : p.coeff 0 ≠ 0 := fun h0 ↦ hp (by rw [hC, h0, map_zero])
    rw [hC]
    exact (isUnit_iff_ne_zero.mpr hc).map C

private lemma orderAt_multiset_prod {R σ : Type*} [CommSemiring R] [NoZeroDivisors R] [Nontrivial R]
    (L : Multiset (MvPolynomial σ R)) (a : σ → R) :
    L.prod.orderAt a = (L.map fun g ↦ g.orderAt a).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons g s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, orderAt_mul, ih]

private lemma exists_mem_eq_one_of_sum_eq_one {M : Multiset ℕ∞} (hM : M.sum = 1) :
    (1 : ℕ∞) ∈ M := by
  induction M using Multiset.induction_on with
  | empty => simp at hM
  | @cons a s ih =>
    rw [Multiset.sum_cons] at hM
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_add] at hM
      exact Multiset.mem_cons_of_mem (ih hM)
    · rcases eq_or_ne a 1 with rfl | ha1
      · exact Multiset.mem_cons_self _ _
      · exfalso
        have h2 : (2 : ℕ∞) ≤ a := by
          cases a with
          | top => exact le_top
          | coe n =>
            have hn0 : n ≠ 0 := by simpa using ha0
            have hn1 : n ≠ 1 := by simpa using ha1
            exact_mod_cast (by omega : 2 ≤ n)
        have hle : (2 : ℕ∞) ≤ 1 := h2.trans (le_self_add.trans hM.le)
        exact absurd hle (by decide)

private lemma exists_expChar_pow_mem_range_of_forall_algEquiv_eq {F : Type*} [Field F]
    (q : ℕ) [ExpChar F q] (c : AlgebraicClosure F)
    (hfix : ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, τ c = c) :
    ∃ n : ℕ, c ^ q ^ n ∈ (algebraMap F (AlgebraicClosure F)).range := by
  classical
  let Ω := AlgebraicClosure F
  rw [← minpoly.natSepDegree_eq_one_iff_pow_mem q, Polynomial.natSepDegree_eq_of_isAlgClosed Ω]
  have hc_int : IsIntegral F c := Algebra.IsIntegral.isIntegral c
  have hp_irr : Irreducible (minpoly F c) := minpoly.irreducible hc_int
  have hp_monic : (minpoly F c).Monic := minpoly.monic hc_int
  have heq : ((minpoly F c).aroots Ω).toFinset = {c} := by
    ext y
    simp only [Finset.mem_singleton, Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨fun ⟨_, hy⟩ ↦ ?_, ?_⟩
    · have hmin_eq : minpoly F y = minpoly F c :=
        (minpoly.eq_of_irreducible_of_monic hp_irr hy hp_monic).symm
      obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit Ω).mp hmin_eq
      have hτ' : τ c = y := hτ
      rw [← hτ', hfix τ]
    · rintro rfl
      exact ⟨hp_monic.ne_zero, minpoly.aeval F _⟩
  rw [heq, Finset.card_singleton]

private lemma exists_map_eq_pow_expChar_of_forall_map_eq {F σ : Type*} [Field F]
    (q : ℕ) [ExpChar F q] (p : MvPolynomial σ (AlgebraicClosure F))
    (hfix : ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, p.map τ.toRingHom = p) :
    ∃ (n : ℕ) (p₀ : MvPolynomial σ F),
      p₀.map (algebraMap F (AlgebraicClosure F)) = p ^ q ^ n := by
  classical
  let Ω := AlgebraicClosure F
  let ι : F →+* Ω := algebraMap F Ω
  have : ExpChar Ω q := expChar_of_injective_algebraMap ι.injective q
  have : ExpChar (MvPolynomial σ Ω) q := expChar_of_injective_ringHom (C_injective σ Ω) q
  have hcoeff (s : σ →₀ ℕ) : ∃ n : ℕ, (p.coeff s) ^ q ^ n ∈ ι.range :=
    exists_expChar_pow_mem_range_of_forall_algEquiv_eq q (p.coeff s) fun τ ↦ by
      have h := congrArg (fun r : MvPolynomial σ Ω ↦ r.coeff s) (hfix τ)
      rwa [coeff_map] at h
  choose e he using hcoeff
  let N : ℕ := p.support.sup e
  have hcoeffN (s : σ →₀ ℕ) (hs : s ∈ p.support) : (p.coeff s) ^ q ^ N ∈ ι.range := by
    obtain ⟨c, hc⟩ := he s
    refine ⟨c ^ q ^ (N - e s), ?_⟩
    rw [map_pow, hc, ← pow_mul, ← pow_add, Nat.add_sub_of_le (Finset.le_sup hs)]
  have hcoeffN' (s : σ →₀ ℕ) : ∃ c : F, ι c = (p.coeff s) ^ q ^ N := by
    by_cases hs : s ∈ p.support
    · exact hcoeffN s hs
    · refine ⟨0, ?_⟩
      rw [notMem_support_iff.mp hs, map_zero, zero_pow (expChar_pow_pos F q N).ne']
  choose c₀ hc₀ using hcoeffN'
  refine ⟨N, ∑ s ∈ p.support, monomial (q ^ N • s) (c₀ s), ?_⟩
  rw [map_sum]
  have hp_frob : (∑ s ∈ p.support, monomial s (p.coeff s)) ^ q ^ N =
      ∑ s ∈ p.support, (monomial s (p.coeff s)) ^ q ^ N := by
    rw [← iterateFrobenius_def (R := MvPolynomial σ Ω) q N, map_sum]
    simp only [iterateFrobenius_def]
  conv_rhs => rw [p.as_sum, hp_frob]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_monomial, hc₀ s, monomial_pow]

private lemma prime_dvd_of_dvd_pow_of_not_isUnit {α : Type*} [CommRing α] [IsDomain α]
    [UniqueFactorizationMonoid α] {f a : α} {k : ℕ} (hf : Prime f) (hdvd : a ∣ f ^ k)
    (hnu : ¬ IsUnit a) : f ∣ a := by
  have ha0 : a ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd
    exact pow_ne_zero k hf.ne_zero hdvd
  obtain ⟨L, hL_prime, hL_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha0
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    rw [h0, Multiset.prod_zero] at hL_assoc
    exact hnu (associated_one_iff_isUnit.mp hL_assoc.symm)
  obtain ⟨p, hpL⟩ := Multiset.exists_mem_of_ne_zero hL_ne
  have hp_prime : Prime p := hL_prime p hpL
  have hpa : p ∣ a := (Multiset.dvd_prod hpL).trans hL_assoc.dvd
  obtain ⟨u, hu⟩ := hp_prime.dvd_of_dvd_pow (hpa.trans hdvd)
  rcases hf.irreducible.isUnit_or_isUnit hu with hpu | huu
  · exact (hp_prime.not_isUnit hpu).elim
  · have hfp : Associated f p := ⟨huu.unit⁻¹, by rw [hu, mul_assoc]; simp⟩
    exact hfp.dvd.trans hpa

private lemma mul_dvd_of_prime_not_associated {α : Type*} [CommRing α] [IsDomain α]
    {a b c : α} (ha : Prime a) (hb : Prime b) (hnot : ¬ Associated a b)
    (hac : a ∣ c) (hbc : b ∣ c) : a * b ∣ c := by
  obtain ⟨q, hq⟩ := hac
  rcases hb.dvd_or_dvd (hq ▸ hbc) with hba | hbq
  · obtain ⟨u, hu⟩ := hba
    rcases ha.irreducible.isUnit_or_isUnit hu with hbu | huu
    · exact (hb.not_isUnit hbu).elim
    · exact (hnot (Associated.symm ⟨huu.unit, hu.symm⟩)).elim
  · obtain ⟨r, rfl⟩ := hbq
    exact ⟨r, by rw [hq]; ring⟩

private lemma false_of_exists_algEquiv_not_associated {F σ : Type*} [Field F]
    {f : MvPolynomial σ F} {x : σ → F} {g : MvPolynomial σ (AlgebraicClosure F)}
    (hfΩ_ord : (f.map (algebraMap F (AlgebraicClosure F))).orderAt (algebraMap F _ ∘ x) = 1)
    (hg_prime : Prime g) (hg_dvd : g ∣ f.map (algebraMap F (AlgebraicClosure F)))
    (hg_ord : g.orderAt (algebraMap F _ ∘ x) = 1)
    (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hτ : ¬ Associated g (g.map τ.toRingHom)) : False := by
  let Ω := AlgebraicClosure F
  let ι : F →+* Ω := algebraMap F Ω
  let fΩ : MvPolynomial σ Ω := f.map ι
  let g' : MvPolynomial σ Ω := g.map τ.toRingHom
  have hfΩ_fix : fΩ.map τ.toRingHom = fΩ := by
    change (f.map ι).map τ.toRingHom = f.map ι
    rw [map_map]
    exact congrArg (fun φ ↦ f.map φ) τ.toAlgHom.comp_algebraMap
  have hg'_irr : Irreducible g' :=
    (MulEquiv.irreducible_iff (mapEquiv σ τ.toRingEquiv).toMulEquiv).mpr hg_prime.irreducible
  have hg'_prime : Prime g' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg'_irr
  have hg'_dvd : g' ∣ fΩ := by
    obtain ⟨q, hq⟩ := hg_dvd
    refine ⟨q.map τ.toRingHom, ?_⟩
    rw [← map_mul, ← hq, hfΩ_fix]
  have hg'_ord : g'.orderAt (ι ∘ x) = 1 := by
    have hfix_x : (fun i ↦ τ.toRingHom ((ι ∘ x) i)) = ι ∘ x := funext fun i ↦ τ.commutes (x i)
    rw [← hfix_x]
    exact (orderAt_map (f := τ.toRingHom) τ.injective g (ι ∘ x)).trans hg_ord
  obtain ⟨w, hw⟩ := mul_dvd_of_prime_not_associated hg_prime hg'_prime hτ hg_dvd hg'_dvd
  have h2 : (2 : ℕ∞) ≤ 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by decide
      _ = g.orderAt (ι ∘ x) + g'.orderAt (ι ∘ x) := by rw [hg_ord, hg'_ord]
      _ ≤ g.orderAt (ι ∘ x) + g'.orderAt (ι ∘ x) + w.orderAt (ι ∘ x) := le_self_add
      _ = (g * g' * w).orderAt (ι ∘ x) := by rw [orderAt_mul, orderAt_mul]
      _ = fΩ.orderAt (ι ∘ x) := by rw [← hw]
      _ = 1 := hfΩ_ord
  exact absurd h2 (by decide)

private lemma false_of_forall_algEquiv_associated {F σ : Type*} [Field F]
    {f : MvPolynomial σ F} {x : σ → F} {g : MvPolynomial σ (AlgebraicClosure F)}
    (hf : Irreducible f) (hnot : ¬ f.IsAbsolutelyIrreducible)
    (hfΩ_ord : (f.map (algebraMap F (AlgebraicClosure F))).orderAt (algebraMap F _ ∘ x) = 1)
    (hg_prime : Prime g) (hg_dvd : g ∣ f.map (algebraMap F (AlgebraicClosure F)))
    (hg_ord : g.orderAt (algebraMap F _ ∘ x) = 1)
    (hex : ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Associated g (g.map τ.toRingHom)) : False := by
  classical
  let Ω := AlgebraicClosure F
  let ι : F →+* Ω := algebraMap F Ω
  let fΩ : MvPolynomial σ Ω := f.map ι
  have hfΩ_fix (τ : Ω ≃ₐ[F] Ω) : fΩ.map τ.toRingHom = fΩ := by
    change (f.map ι).map τ.toRingHom = f.map ι
    rw [map_map]
    exact congrArg (fun φ ↦ f.map φ) τ.toAlgHom.comp_algebraMap
  -- Step 1: Normalize `g` by the inverse of a nonzero coefficient so every `τ` fixes `g₁`.
  have hg_irr : Irreducible g := hg_prime.irreducible
  obtain ⟨s₀, hs₀⟩ := support_nonempty.mpr hg_irr.ne_zero
  have hs₀_ne : g.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
  let g₁ : MvPolynomial σ Ω := C (g.coeff s₀)⁻¹ * g
  have hunit_c : IsUnit (C (g.coeff s₀)⁻¹ : MvPolynomial σ Ω) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hs₀_ne)).map C
  have hg₁_assoc : Associated g₁ g :=
    ⟨hunit_c.unit⁻¹, by
      have hmul : C (g.coeff s₀)⁻¹ * ((hunit_c.unit⁻¹ : (MvPolynomial σ Ω)ˣ) :
          MvPolynomial σ Ω) = 1 := hunit_c.unit.mul_inv
      calc g₁ * ((hunit_c.unit⁻¹ : (MvPolynomial σ Ω)ˣ) : MvPolynomial σ Ω)
          = (C (g.coeff s₀)⁻¹ * ((hunit_c.unit⁻¹ : (MvPolynomial σ Ω)ˣ) :
              MvPolynomial σ Ω)) * g := by simp only [g₁]; ring
        _ = g := by rw [hmul, one_mul]⟩
  have hg₁_irr : Irreducible g₁ := hg₁_assoc.symm.irreducible hg_irr
  have hg₁_prime : Prime g₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg₁_irr
  have hg₁_s₀ : g₁.coeff s₀ = 1 := by simp [g₁, inv_mul_cancel₀ hs₀_ne]
  have hg₁_ord : g₁.orderAt (ι ∘ x) = 1 := (orderAt_eq_of_associated hg₁_assoc _).trans hg_ord
  have hg₁_fix (τ : Ω ≃ₐ[F] Ω) : g₁.map τ.toRingHom = g₁ := by
    have hass : Associated g₁ (g₁.map τ.toRingHom) := by
      refine hg₁_assoc.trans ((hex τ).trans ?_)
      obtain ⟨u, hu⟩ := hg₁_assoc.symm
      refine ⟨(u.isUnit.map (map τ.toRingHom)).unit, ?_⟩
      change g.map τ.toRingHom * (u : MvPolynomial σ Ω).map τ.toRingHom = g₁.map τ.toRingHom
      rw [← map_mul, hu]
    obtain ⟨u, hu⟩ := hass
    have hu_eq : (u : MvPolynomial σ Ω) = C ((u : MvPolynomial σ Ω).coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp
        ((isUnit_iff_totalDegree_eq_zero' u.isUnit.ne_zero).mp u.isUnit)
    have hc_eq : (u : MvPolynomial σ Ω).coeff 0 = 1 := by
      have h1 := congrArg (fun p : MvPolynomial σ Ω ↦ p.coeff s₀) hu
      rwa [hu_eq, mul_comm, coeff_C_mul, coeff_map, hg₁_s₀, mul_one, map_one] at h1
    rw [← hu, hu_eq, hc_eq, map_one, mul_one]
  -- Step 2: Factor `fΩ = g₁ * r`; the cofactor `r` is non-unit, `Aut_F(Ω)`-fixed, of order `0`.
  obtain ⟨r, hr_raw⟩ := hg₁_assoc.dvd.trans hg_dvd
  have hr : fΩ = g₁ * r := hr_raw
  have hr_ord : r.orderAt (ι ∘ x) = 0 := by
    have h1 : (1 : ℕ∞) = 1 + r.orderAt (ι ∘ x) := by
      calc (1 : ℕ∞) = fΩ.orderAt (ι ∘ x) := hfΩ_ord.symm
        _ = g₁.orderAt (ι ∘ x) + r.orderAt (ι ∘ x) := by rw [hr, orderAt_mul]
        _ = 1 + r.orderAt (ι ∘ x) := by rw [hg₁_ord]
    cases h : r.orderAt (ι ∘ x) with
    | top => rw [h, add_top] at h1; exact absurd h1 (by decide)
    | coe m =>
      rw [h] at h1
      have hm : 1 = 1 + m := by exact_mod_cast h1
      have hm0 : m = 0 := by omega
      simp [hm0]
  have hr_fix (τ : Ω ≃ₐ[F] Ω) : r.map τ.toRingHom = r := by
    apply mul_left_cancel₀ hg₁_irr.ne_zero
    rw [← hg₁_fix τ, ← map_mul, ← hr, hfΩ_fix τ, hr, hg₁_fix τ]
  have hr_nu : ¬ IsUnit r := fun hu ↦ by
    have hass : Associated g₁ fΩ := ⟨hu.unit, hr.symm⟩
    exact hnot (isAbsolutelyIrreducible_iff.mpr (hass.irreducible hg₁_irr))
  -- Step 3: Frobenius descent reduces `g₁^(q^N), r^(q^N)` to `F[X_σ]` and forces `g₁ ∣ r`.
  obtain ⟨q, _⟩ := ExpChar.exists F
  obtain ⟨n₁, g₀, hg₀⟩ := exists_map_eq_pow_expChar_of_forall_map_eq q g₁ hg₁_fix
  obtain ⟨n₂, r₀, hr₀⟩ := exists_map_eq_pow_expChar_of_forall_map_eq q r hr_fix
  let N : ℕ := max n₁ n₂
  let g₀' : MvPolynomial σ F := g₀ ^ q ^ (N - n₁)
  let r₀' : MvPolynomial σ F := r₀ ^ q ^ (N - n₂)
  have hg₀'_map : g₀'.map ι = g₁ ^ q ^ N := by
    rw [show g₀' = g₀ ^ q ^ (N - n₁) from rfl, map_pow,
      show g₀.map ι = g₁ ^ q ^ n₁ from hg₀, ← pow_mul, ← pow_add,
      Nat.add_sub_of_le (le_max_left n₁ n₂ : n₁ ≤ N)]
  have hr₀'_map : r₀'.map ι = r ^ q ^ N := by
    rw [show r₀' = r₀ ^ q ^ (N - n₂) from rfl, map_pow,
      show r₀.map ι = r ^ q ^ n₂ from hr₀, ← pow_mul, ← pow_add,
      Nat.add_sub_of_le (le_max_right n₁ n₂ : n₂ ≤ N)]
  have hfac : f ^ q ^ N = g₀' * r₀' := by
    apply map_injective ι ι.injective
    rw [map_pow, map_mul, hg₀'_map, hr₀'_map, ← mul_pow, ← hr]
  have hr₀'_nu : ¬ IsUnit r₀' := fun hu ↦ by
    have hu' : IsUnit (r ^ q ^ N) := hr₀'_map ▸ hu.map (map ι)
    exact hr_nu ((isUnit_pow_iff (expChar_pow_pos F q N).ne').mp hu')
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  have hf_dvd_r₀' : f ∣ r₀' :=
    prime_dvd_of_dvd_pow_of_not_isUnit hf_prime ⟨g₀', by rw [hfac, mul_comm]⟩ hr₀'_nu
  have hg₁_dvd_rpow : g₁ ∣ r ^ q ^ N := by
    have hfΩ_dvd : fΩ ∣ r ^ q ^ N := by
      obtain ⟨t, ht⟩ := hf_dvd_r₀'
      exact ⟨t.map ι, by rw [← map_mul, ← ht, hr₀'_map]⟩
    exact (hg₁_assoc.dvd.trans hg_dvd).trans hfΩ_dvd
  obtain ⟨t, ht⟩ := hg₁_prime.dvd_of_dvd_pow hg₁_dvd_rpow
  have h10 : (1 : ℕ∞) ≤ 0 := by
    calc (1 : ℕ∞) = g₁.orderAt (ι ∘ x) := hg₁_ord.symm
      _ ≤ g₁.orderAt (ι ∘ x) + t.orderAt (ι ∘ x) := le_self_add
      _ = r.orderAt (ι ∘ x) := by rw [← orderAt_mul, ← ht]
      _ = 0 := hr_ord
  exact absurd h10 (by decide)

end DescentHelpers

/-! ### 3. Main theorem and algebraically closed / origin specializations -/

section SmoothIrreducibility

/-- **Smooth rational point criterion for absolute irreducibility**: over any field `F` and
arbitrary variable index set `σ`, if `f ∈ F[X_σ]` admits an `F`-rational affine smooth point
`x : σ → F`, then `f` is absolutely irreducible if and only if `f` is irreducible in `F[X_σ]`. -/
theorem isAbsolutelyIrreducible_iff_irreducible_of_isAffineSmoothPoint {F σ : Type*} [Field F]
    {f : MvPolynomial σ F} {x : σ → F} (hs : IsAffineSmoothPoint f x) :
    f.IsAbsolutelyIrreducible ↔ Irreducible f := by
  classical
  refine ⟨IsAbsolutelyIrreducible.irreducible, fun hf ↦ ?_⟩
  by_contra hnot
  let Ω := AlgebraicClosure F
  let ι : F →+* Ω := algebraMap F Ω
  let fΩ : MvPolynomial σ Ω := f.map ι
  -- Step 1: Extract a prime factor `g` of `fΩ` in `Ω[X_σ]` with `g.orderAt (ι ∘ x) = 1`.
  have hfΩ_ne : fΩ ≠ 0 := fun h0 ↦
    hf.ne_zero (map_injective ι ι.injective (by simpa [fΩ] using h0))
  have hfΩ_ord : fΩ.orderAt (ι ∘ x) = 1 := by
    rw [Function.comp_def, orderAt_map ι.injective, hs.orderAt_eq_one]
  obtain ⟨L, hL_prime, hL_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors fΩ hfΩ_ne
  have hsum : (L.map fun g ↦ g.orderAt (ι ∘ x)).sum = 1 := by
    rw [← MvPolynomial.orderAt_multiset_prod, orderAt_eq_of_associated hL_assoc, hfΩ_ord]
  obtain ⟨g, hgL, hg_ord⟩ := Multiset.mem_map.mp (exists_mem_eq_one_of_sum_eq_one hsum)
  have hg_prime : Prime g := hL_prime g hgL
  have hg_dvd : g ∣ fΩ := (Multiset.dvd_prod hgL).trans hL_assoc.dvd
  -- Step 2: Split on whether some `τ ∈ Aut_F(Ω)` sends `g` to a non-associate prime factor.
  by_cases hex : ∃ τ : Ω ≃ₐ[F] Ω, ¬ Associated g (g.map τ.toRingHom)
  · obtain ⟨τ, hτ⟩ := hex
    exact false_of_exists_algEquiv_not_associated hfΩ_ord hg_prime hg_dvd hg_ord τ hτ
  · push Not at hex
    exact false_of_forall_algEquiv_associated hf hnot hfΩ_ord hg_prime hg_dvd hg_ord hex

/-- If `f ∈ F[X_σ]` over a field `F` is irreducible and admits an `F`-rational affine smooth point,
then `f` is absolutely irreducible. -/
theorem IsAffineSmoothPoint.isAbsolutelyIrreducible {F σ : Type*} [Field F]
    {f : MvPolynomial σ F} {x : σ → F} (hs : IsAffineSmoothPoint f x) (hf : Irreducible f) :
    f.IsAbsolutelyIrreducible :=
  (isAbsolutelyIrreducible_iff_irreducible_of_isAffineSmoothPoint hs).mpr hf

/-- Over any field `F` and algebraically closed extension `Ω / F`, if `f ∈ F[X_σ]` admits an
`F`-rational affine smooth point `x : σ → F`, then `f.map (algebraMap F Ω)` is irreducible in
`Ω[X_σ]` if and only if `f` is irreducible in `F[X_σ]`. -/
theorem irreducible_map_iff_of_isAffineSmoothPoint {F : Type u} {Ω : Type v} {σ : Type w}
    [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] {f : MvPolynomial σ F} {x : σ → F}
    (hs : IsAffineSmoothPoint f x) :
    Irreducible (f.map (algebraMap F Ω)) ↔ Irreducible f :=
  (isAbsolutelyIrreducible_iff_of_isAlgClosed Ω).symm.trans
    (isAbsolutelyIrreducible_iff_irreducible_of_isAffineSmoothPoint hs)

/-- **Origin smoothness criterion for absolute irreducibility**: over any field `F`, if
`eval 0 f = 0` and some partial derivative `pderiv i f` is nonzero at `0`, then `f` is absolutely
irreducible if and only if `f` is irreducible in `F[X_σ]`. -/
theorem isAbsolutelyIrreducible_iff_irreducible_of_eval_zero {F σ : Type*} [Field F]
    {f : MvPolynomial σ F} (h0 : eval 0 f = 0) (hlin : ∃ i : σ, eval 0 (pderiv i f) ≠ 0) :
    f.IsAbsolutelyIrreducible ↔ Irreducible f :=
  isAbsolutelyIrreducible_iff_irreducible_of_isAffineSmoothPoint ⟨h0, hlin⟩

/-- **Coefficientwise origin smoothness criterion**: over any field `F`, if `constantCoeff f = 0`
and some linear coefficient `f.coeff (Finsupp.single i 1)` is nonzero, then `f` is absolutely
irreducible if and only if `f` is irreducible in `F[X_σ]`. -/
theorem isAbsolutelyIrreducible_iff_irreducible_of_constantCoeff_eq_zero {F σ : Type*} [Field F]
    {f : MvPolynomial σ F} (h0 : constantCoeff f = 0)
    (hlin : ∃ i : σ, f.coeff (Finsupp.single i 1) ≠ 0) :
    f.IsAbsolutelyIrreducible ↔ Irreducible f :=
  isAbsolutelyIrreducible_iff_irreducible_of_isAffineSmoothPoint
    (isAffineSmoothPoint_zero_iff.mpr ⟨h0, hlin⟩)

/-- Over any field `F` and algebraically closed extension `Ω / F`, if `eval 0 f = 0` and some
partial derivative `pderiv i f` is nonzero at `0`, then `f.map (algebraMap F Ω)` is irreducible in
`Ω[X_σ]` if and only if `f` is irreducible in `F[X_σ]`. -/
theorem irreducible_map_iff_of_eval_zero {F : Type u} {Ω : Type v} {σ : Type w}
    [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] {f : MvPolynomial σ F}
    (h0 : eval 0 f = 0) (hlin : ∃ i : σ, eval 0 (pderiv i f) ≠ 0) :
    Irreducible (f.map (algebraMap F Ω)) ↔ Irreducible f :=
  irreducible_map_iff_of_isAffineSmoothPoint ⟨h0, hlin⟩

end SmoothIrreducibility

/-! ### 4. Positive and sharpness witnesses over `ℚ` -/

section ConcreteWitnesses

private lemma fin2_single_zero_ne_one :
    (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
  simpa using congrFun (congrArg DFunLike.coe h) 0

private lemma fin2_zero_ne_single (i : Fin 2) :
    (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 := fun h ↦ by
  simpa using congrFun (congrArg DFunLike.coe h) i

private lemma eq_linear_of_totalDegree_le_one {P : MvPolynomial (Fin 2) ℚ}
    (hP : P.totalDegree ≤ 1) :
    P = C (P.coeff 0) + C (P.coeff (Finsupp.single 0 1)) * X 0 +
      C (P.coeff (Finsupp.single 1 1)) * X 1 := by
  ext s
  have hs0 : s.degree = s 0 + s 1 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have hlt : ∀ d : Fin 2 →₀ ℕ, 2 ≤ d.degree → P.coeff d = 0 := fun d hd ↦
    coeff_eq_zero_of_totalDegree_lt (by rw [Finsupp.degree_apply] at hd; omega)
  by_cases hdeg : 2 ≤ s.degree
  · rw [hlt s hdeg]
    have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hdeg
    have hs_ne10 : s ≠ Finsupp.single 0 1 := fun h ↦ by simp [h] at hdeg
    have hs_ne01 : s ≠ Finsupp.single 1 1 := fun h ↦ by simp [h] at hdeg
    simp [coeff_C, coeff_C_mul, coeff_X, hs_ne0.symm, hs_ne10.symm, hs_ne01.symm]
  · have hcases : s = 0 ∨ s = Finsupp.single 0 1 ∨ s = Finsupp.single 1 1 := by
      rcases (by omega : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1)) with
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
    rcases hcases with rfl | rfl | rfl
    · simp [coeff_C, coeff_C_mul, coeff_X, (fin2_zero_ne_single 0).symm,
        (fin2_zero_ne_single 1).symm]
    · simp [coeff_C, coeff_C_mul, coeff_X, fin2_zero_ne_single 0, fin2_single_zero_ne_one.symm]
    · simp [coeff_C, coeff_C_mul, coeff_X, fin2_zero_ne_single 1, fin2_single_zero_ne_one]

private lemma not_isUnit_of_coeff_single_ne_zero {Ω : Type*} [Field Ω] {p : MvPolynomial (Fin 2) Ω}
    {i : Fin 2} (h : p.coeff (Finsupp.single i 1) ≠ 0) : ¬ IsUnit p := fun hu ↦ by
  have h0 := (isUnit_iff_totalDegree_eq_zero' hu.ne_zero).mp hu
  have hle := le_totalDegree (mem_support_iff.mpr h)
  simp [Finsupp.sum_single_index] at hle
  omega

private lemma exists_sqrt_neg_one_algClosure_rat :
    ∃ i : AlgebraicClosure ℚ, i ^ 2 = -1 := by
  let Ω := AlgebraicClosure ℚ
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial Ω).degree ≠ 0 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial Ω) hdeg
  refine ⟨i, ?_⟩
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hi
  linear_combination hi

private lemma irreducible_bivariate_quad_of_linear_elim {f : MvPolynomial (Fin 2) ℚ}
    (hf_deg : f.totalDegree = 2)
    (helim : ∀ A B : MvPolynomial (Fin 2) ℚ, f = A * B →
      A.totalDegree ≤ 1 → B.totalDegree ≤ 1 → False) :
    Irreducible f := by
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_deg
  refine ⟨fun hu ↦ by have := (isUnit_iff_totalDegree_eq_zero' hf0).mp hu; omega,
    fun A B hAB ↦ ?_⟩
  by_contra! hnu
  have hAB0 : A * B ≠ 0 := hAB ▸ hf0
  have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB0
  have hB0 : B ≠ 0 := right_ne_zero_of_mul hAB0
  have hAd : A.totalDegree ≠ 0 := mt (isUnit_iff_totalDegree_eq_zero' hA0).mpr hnu.1
  have hBd : B.totalDegree ≠ 0 := mt (isUnit_iff_totalDegree_eq_zero' hB0).mpr hnu.2
  have hsum : A.totalDegree + B.totalDegree = 2 := by
    rw [← totalDegree_mul_of_isDomain hA0 hB0, ← hAB, hf_deg]
  exact helim A B hAB (Nat.le_of_lt_succ (by omega)) (Nat.le_of_lt_succ (by omega))

private lemma irreducible_sum_sq_rat_helper {a₁ b₁ a₂ b₂ : ℚ}
    (h1 : a₁ * b₁ = 1) (h2 : a₂ * b₂ = 1) (hcross : a₁ * b₂ + a₂ * b₁ = 0) : False := by
  have hsq : b₂ ^ 2 + b₁ ^ 2 = 0 := by
    calc b₂ ^ 2 + b₁ ^ 2
        = (a₁ * b₁) * b₂ ^ 2 + (a₂ * b₂) * b₁ ^ 2 := by rw [h1, h2]; ring
      _ = (a₁ * b₂ + a₂ * b₁) * (b₁ * b₂) := by ring
      _ = 0 := by rw [hcross, zero_mul]
  have hb1 : b₁ = 0 := by nlinarith
  rw [hb1, mul_zero] at h1
  norm_num at h1

/-- **Positive witness over `ℚ`**: the parabola polynomial `X₀² - X₁ ∈ ℚ[X₀, X₁]` has the smooth
`ℚ`-rational point `![0, 0]` and is irreducible over `ℚ`, hence absolutely irreducible by
`MvPolynomial.isAbsolutelyIrreducible_iff_irreducible_of_isAffineSmoothPoint`. -/
theorem isAbsolutelyIrreducible_parabola_rat :
    (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) ℚ).IsAbsolutelyIrreducible := by
  have hs : IsAffineSmoothPoint (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) ℚ) ![0, 0] := by
    rw [isAffineSmoothPoint_iff]
    refine ⟨by simp, 1, ?_⟩
    simp
  rw [isAbsolutelyIrreducible_iff_irreducible_of_isAffineSmoothPoint hs]
  let Φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    aeval ![X 0, X 0 ^ 2 - X 1]
  have hΦ_inv : Φ.comp Φ = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
    ext i
    fin_cases i <;> simp [Φ]
  let e : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    AlgEquiv.ofAlgHom Φ Φ hΦ_inv hΦ_inv
  have heX1 : e (X 1) = X 0 ^ 2 - X 1 := by simp [e, Φ]
  rw [← heX1]
  refine (MulEquiv.irreducible_iff e.toMulEquiv).mpr ?_
  refine ⟨not_isUnit_of_coeff_single_ne_zero (i := 1) (by simp [coeff_X]), fun A B hAB ↦ ?_⟩
  have hAB0 : A * B ≠ 0 := hAB ▸ X_ne_zero 1
  have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB0
  have hB0 : B ≠ 0 := right_ne_zero_of_mul hAB0
  have hdeg : A.totalDegree + B.totalDegree = 1 := by
    rw [← totalDegree_mul_of_isDomain hA0 hB0, ← hAB, totalDegree_X]
  rcases (by omega : A.totalDegree = 0 ∨ B.totalDegree = 0) with h | h
  · exact .inl ((isUnit_iff_totalDegree_eq_zero' hA0).mpr h)
  · exact .inr ((isUnit_iff_totalDegree_eq_zero' hB0).mpr h)

/-- **Sharpness witness (singular `ℚ`-rational point)**: `f = X₀² + X₁² ∈ ℚ[X₀, X₁]` is irreducible
over `ℚ` and vanishes at `![0, 0]`, yet `![0, 0]` is singular (`¬ IsAffineSmoothPoint f ![0, 0]`)
and `f` fails to be absolutely irreducible. -/
theorem exists_irreducible_singular_not_isAbsolutelyIrreducible_rat :
    ∃ f : MvPolynomial (Fin 2) ℚ,
      Irreducible f ∧ eval ![0, 0] f = 0 ∧ ¬ IsAffineSmoothPoint f ![0, 0] ∧
        ¬ f.IsAbsolutelyIrreducible := by
  let f : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 + X 1 ^ 2
  have hf_deg : f.totalDegree = 2 := by
    refine le_antisymm ((totalDegree_add _ _).trans (max_le
      ((totalDegree_pow _ _).trans (by simp)) ((totalDegree_pow _ _).trans (by simp)))) ?_
    have hcoeff : f.coeff (Finsupp.single 0 2) = 1 := by
      have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 := fun h ↦ by
        simpa using congrFun (congrArg DFunLike.coe h) 0
      simp [f, X_pow_eq_monomial, hne]
    have hle := le_totalDegree (mem_support_iff.mpr (by rw [hcoeff]; norm_num))
    simpa [Finsupp.sum_single_index] using hle
  have hf_irr : Irreducible f := by
    refine irreducible_bivariate_quad_of_linear_elim hf_deg fun A B hAB hA_le hB_le ↦ ?_
    have hA_eq := eq_linear_of_totalDegree_le_one hA_le
    have hB_eq := eq_linear_of_totalDegree_le_one hB_le
    set a₀ := A.coeff 0
    set a₁ := A.coeff (Finsupp.single 0 1)
    set a₂ := A.coeff (Finsupp.single 1 1)
    set b₀ := B.coeff 0
    set b₁ := B.coeff (Finsupp.single 0 1)
    set b₂ := B.coeff (Finsupp.single 1 1)
    have hev (u v : ℚ) : u ^ 2 + v ^ 2 = (a₀ + a₁ * u + a₂ * v) * (b₀ + b₁ * u + b₂ * v) := by
      have h := congrArg (eval ![u, v]) hAB
      rw [hA_eq, hB_eq] at h
      simpa [f] using h
    have h00 := hev 0 0
    have h10 := hev 1 0
    have hm10 := hev (-1) 0
    have h01 := hev 0 1
    have h0m1 := hev 0 (-1)
    have h11 := hev 1 1
    have hac : a₁ * b₁ = 1 := by linarith [h00, h10, hm10]
    have hbd : a₂ * b₂ = 1 := by linarith [h00, h01, h0m1]
    have hcross : a₁ * b₂ + a₂ * b₁ = 0 := by linarith [h00, h10, h01, h11]
    exact irreducible_sum_sq_rat_helper hac hbd hcross
  have hnot_smooth : ¬ IsAffineSmoothPoint f ![0, 0] := by
    rw [isAffineSmoothPoint_iff]
    rintro ⟨_, i, hi⟩
    fin_cases i <;> simp [f] at hi
  have hnot_abs : ¬ f.IsAbsolutelyIrreducible := by
    rw [isAbsolutelyIrreducible_iff]
    obtain ⟨i, hi2⟩ := exists_sqrt_neg_one_algClosure_rat
    let Ω := AlgebraicClosure ℚ
    have hfac : f.map (algebraMap ℚ Ω) = (X 0 + C i * X 1) * (X 0 - C i * X 1) := by
      simp only [f, map_add, map_pow, map_X]
      calc (X 0 : MvPolynomial (Fin 2) Ω) ^ 2 + X 1 ^ 2
          = X 0 ^ 2 - C (i ^ 2) * X 1 ^ 2 := by rw [hi2, map_neg, map_one]; ring
        _ = (X 0 + C i * X 1) * (X 0 - C i * X 1) := by rw [map_pow]; ring
    intro hirr
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · exact not_isUnit_of_coeff_single_ne_zero (i := 0)
        (by simp [coeff_X, coeff_C_mul, fin2_single_zero_ne_one.symm]) hu
    · exact not_isUnit_of_coeff_single_ne_zero (i := 0)
        (by simp [coeff_X, coeff_C_mul, fin2_single_zero_ne_one.symm]) hu
  exact ⟨f, hf_irr, by simp [f], hnot_smooth, hnot_abs⟩

/-- **Sharpness witness (no `ℚ`-rational point)**: `f = (X₁ - X₀)² + 1 ∈ ℚ[X₀, X₁]` is irreducible
over `ℚ` and has no `ℚ`-rational affine zeros, yet fails to be absolutely irreducible over `ℚ`
(splitting into two parallel conjugate lines over `AlgebraicClosure ℚ`). -/
theorem exists_irreducible_no_rat_point_not_isAbsolutelyIrreducible_rat :
    ∃ f : MvPolynomial (Fin 2) ℚ,
      Irreducible f ∧ (∀ x : Fin 2 → ℚ, eval x f ≠ 0) ∧ ¬ f.IsAbsolutelyIrreducible := by
  let g : MvPolynomial (Fin 2) ℚ := X 1 ^ 2 + 1
  let f : MvPolynomial (Fin 2) ℚ := (X 1 - X 0) ^ 2 + 1
  let Ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval ![X 0, X 1 - X 0]
  let Ψinv : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval ![X 0, X 1 + X 0]
  have hΨ1 : Ψinv.comp Ψ = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
    ext i; fin_cases i <;> simp [Ψ, Ψinv]
  have hΨ2 : Ψ.comp Ψinv = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
    ext i; fin_cases i <;> simp [Ψ, Ψinv]
  let e : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ := AlgEquiv.ofAlgHom Ψ Ψinv hΨ2 hΨ1
  have heg : e g = f := by simp [e, Ψ, g, f]
  have hg_deg : g.totalDegree = 2 := by
    refine le_antisymm ((totalDegree_add _ _).trans (max_le
      ((totalDegree_pow _ _).trans (by simp)) (by simp))) ?_
    have hcoeff : g.coeff (Finsupp.single 1 2) = 1 := by
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := fun h ↦ by
        simpa using congrFun (congrArg DFunLike.coe h) 1
      simp [g, X_pow_eq_monomial, coeff_one, hne]
    have hle := le_totalDegree (mem_support_iff.mpr (by rw [hcoeff]; norm_num))
    simpa [Finsupp.sum_single_index] using hle
  have hg_irr : Irreducible g := by
    refine irreducible_bivariate_quad_of_linear_elim hg_deg fun A B hAB hA_le hB_le ↦ ?_
    have hA_eq := eq_linear_of_totalDegree_le_one hA_le
    have hB_eq := eq_linear_of_totalDegree_le_one hB_le
    set a₀ := A.coeff 0
    set a₂ := A.coeff (Finsupp.single 1 1)
    set b₀ := B.coeff 0
    set b₂ := B.coeff (Finsupp.single 1 1)
    have hev (v : ℚ) : v ^ 2 + 1 = (a₀ + a₂ * v) * (b₀ + b₂ * v) := by
      have h := congrArg (eval ![0, v]) hAB
      rw [hA_eq, hB_eq] at h
      simpa [g] using h
    have h0 := hev 0
    have h1 := hev 1
    have hm1 := hev (-1)
    have ha0b0 : a₀ * b₀ = 1 := by linarith [h0]
    have ha2b2 : a₂ * b₂ = 1 := by linarith [h0, h1, hm1]
    have hcross : a₀ * b₂ + a₂ * b₀ = 0 := by linarith [h1, hm1]
    exact irreducible_sum_sq_rat_helper ha0b0 ha2b2 hcross
  have hf_irr : Irreducible f := heg ▸ (MulEquiv.irreducible_iff e.toMulEquiv).mpr hg_irr
  have hf_no_rat : ∀ x : Fin 2 → ℚ, eval x f ≠ 0 := fun x ↦ by
    simp only [f, map_add, map_pow, map_sub, eval_X, map_one]
    nlinarith [sq_nonneg (x 1 - x 0)]
  have hnot_abs : ¬ f.IsAbsolutelyIrreducible := by
    rw [isAbsolutelyIrreducible_iff]
    obtain ⟨i, hi2⟩ := exists_sqrt_neg_one_algClosure_rat
    let Ω := AlgebraicClosure ℚ
    have hfac : f.map (algebraMap ℚ Ω) = (X 1 - X 0 + C i) * (X 1 - X 0 - C i) := by
      simp only [f, map_add, map_pow, map_sub, map_X, map_one]
      calc (X 1 - X 0 : MvPolynomial (Fin 2) Ω) ^ 2 + 1
          = (X 1 - X 0) ^ 2 - C (i ^ 2) := by rw [hi2, map_neg, map_one]; ring
        _ = (X 1 - X 0 + C i) * (X 1 - X 0 - C i) := by rw [map_pow]; ring
    intro hirr
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · exact not_isUnit_of_coeff_single_ne_zero (i := 1)
        (by simp [coeff_X, coeff_C, fin2_single_zero_ne_one, fin2_zero_ne_single 1]) hu
    · exact not_isUnit_of_coeff_single_ne_zero (i := 1)
        (by simp [coeff_X, coeff_C, fin2_single_zero_ne_one, fin2_zero_ne_single 1]) hu
  exact ⟨f, hf_irr, hf_no_rat, hnot_abs⟩

end ConcreteWitnesses

end MvPolynomial
