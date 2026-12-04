/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.Basic

import Mathlib.Algebra.MvPolynomial.Division
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
import TauCeti.RingTheory.Valuation.RootMonic

/-!
# Normality of `Proj`, Invariant Subrings, and Valuation-Filtered Rees Algebras

This module develops normality criteria for invariant subrings, intersections of integrally closed
subrings, homogeneous localizations, projective spectra `Proj 𝒜`, and valuation-filtered
`TauCeti.coeffSubalgebra`s, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Invariant subrings and intersections**: `FixedPoints.subring A G` and arbitrary intersections
   `⨅ i, S i` of integrally closed subrings of an integrally closed domain are integrally closed.
2. **Homogeneous localizations and `Proj 𝒜`**: for an integrally closed graded domain `A` and
   nonzero homogeneous `f`, `HomogeneousLocalization.Away 𝒜 f` is an integrally closed domain,
   and `Proj 𝒜` is a normal scheme (`TauCeti.AlgebraicGeometry.IsNormalScheme (Proj 𝒜)`).
3. **Valuation-filtered `TauCeti.coeffSubalgebra`s and `(p, X)`-adic valuations**: weighted Gauss
   valuations on `R[X]`, valuation filtrations `TauCeti.valuationFiltration`, normality of
   `TauCeti.coeffSubalgebra (valuationFiltration v hv)`, and the canonical `(p, X)`-adic valuation
   `Valuation.primeLinearValuation` whose filtration is `Ideal.span {C p, X} ^ d`.
4. **Concrete witnesses**: normality of `ℙ¹_ℚ` (`Proj (ℚ[X₀, X₁])`), normality of the blowup
   Rees algebra `TauCeti.coeffSubalgebra (fun d ↦ Ideal.span {C X, Y} ^ d)` on `ℚ[X][Y]` and of
   its `Proj`, and the non-normal cuspidal subring `ℚ[X^2, X^3] ⊆ ℚ[X]`.

## Main definitions

* `Polynomial.weightedGaussValuation`: weighted Gauss valuation `f ↦ sup_d v(f_d) * γ^d` on
  `R[X]`.
* `TauCeti.valuationFiltration`: ideal filtration on `R` induced by a family of `ℤᵐ⁰`-valued
  valuations bounded by `1`.
* `Valuation.primeValuation`, `Valuation.primeLinearValuation`: the `p`-adic valuation on an
  integral domain `B` and the `(p, X)`-adic valuation on `B[X]`.
* `Subring.cuspidalRatSubring`: the cuspidal subring `{f : ℚ[X] | f.coeff 1 = 0}` of `ℚ[X]`.

## Main results

* `FixedPoints.isIntegrallyClosed_subring`, `FixedPoints.isIntegrallyClosed_subalgebra`:
  integral closedness of fixed-point subrings and subalgebras under monoid actions.
* `Subring.isIntegrallyClosed_iInf_of_nonempty`, `Subring.isIntegrallyClosed_iInf`: integral
  closedness of intersections of integrally closed subrings.
* `HomogeneousLocalization.isDomain`, `HomogeneousLocalization.Away.isDomain`,
  `HomogeneousLocalization.Away.isIntegrallyClosed`: domain and integral closedness properties of
  homogeneous localizations.
* `AlgebraicGeometry.Proj.isNormalScheme`: normality of `Proj 𝒜` for an integrally closed
  `ℕ`-graded domain `A`.
* `TauCeti.isIntegrallyClosed_coeffSubalgebra_valuation`: normality of the `coeffSubalgebra` of a
  valuation filtration over an integrally closed domain.
* `Valuation.mem_primeLinearValuation_iff_mem_pow`,
  `TauCeti.isIntegrallyClosed_coeffSubalgebra_span_C_X`,
  `AlgebraicGeometry.Proj.isNormalScheme_coeffSubalgebra_span_C_X`: identification of the
  `(p, X)`-adic valuation filtration with `(C p, X)^d` and normality of the corresponding Rees
  algebra and blowup `Proj`.
* `AlgebraicGeometry.Proj.isNormalScheme_mvPolynomial_fin_two_rat`,
  `AlgebraicGeometry.Proj.nonempty_mvPolynomial_fin_two_rat`,
  `TauCeti.isIntegrallyClosed_rat_blowupRees`,
  `AlgebraicGeometry.Proj.isNormalScheme_rat_blowupRees`,
  `Subring.not_isIntegrallyClosed_cuspidalRatSubring`: concrete normality and non-normality
  witnesses.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics, vol. 8,
  Cambridge University Press, 1987, `doi:10.1017/cbo9781139171762`.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics, vol. 150, Springer, 1995, `doi:10.1007/978-1-4612-5350-1`.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics, vol. 52, Springer, 1977,
  `doi:10.1007/978-1-4757-3849-0`.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics,
  vol. 6, Oxford University Press, 2002, `doi:10.1093/oso/9780198502845.001.0001`.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : II. Étude globale
  élémentaire de quelques classes de morphismes*, Publ. Math. IHÉS **8** (1961), 5–222,
  `doi:10.1007/bf02699291`.
-/

public section

open CategoryTheory DirectSum HomogeneousLocalization AlgebraicGeometry
open scoped Polynomial WithZero

universe u

/-! ### Part 1: Invariant Subrings and Intersections of Integrally Closed Domains -/

private theorem exists_mul_eq_of_isIntegral_div {S R : Type*} [CommRing S] [IsDomain S]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (inc : S →+* R)
    (hinc : Function.Injective inc) {a b : S} (hb0 : b ∈ nonZeroDivisors S)
    (hx : IsIntegral S (algebraMap S (FractionRing S) a /
      algebraMap S (FractionRing S) b)) :
    ∃ c : R, c * inc b = inc a := by
  let K := FractionRing R
  have hinj : Function.Injective ((algebraMap R K).comp inc) :=
    (IsFractionRing.injective R K).comp hinc
  let φ : FractionRing S →+* K := IsFractionRing.lift hinj
  have hcomp : φ.comp (algebraMap S (FractionRing S)) = (algebraMap R K).comp inc := by
    ext s
    simp [φ]
  have hxK : IsIntegral R (φ (algebraMap S (FractionRing S) a /
      algebraMap S (FractionRing S) b)) := by
    obtain ⟨p, hpMonic, hpEval⟩ := hx
    refine ⟨p.map inc, hpMonic.map inc, ?_⟩
    rw [Polynomial.eval₂_map, ← hcomp, ← Polynomial.hom_eval₂, hpEval, map_zero]
  obtain ⟨c, hcK⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hxK
  have hbR : inc b ≠ 0 :=
    mt (fun h ↦ hinc (h.trans (map_zero inc).symm)) (nonZeroDivisors.ne_zero hb0)
  have hbK : algebraMap R K (inc b) ≠ 0 :=
    mt ((injective_iff_map_eq_zero _).mp (IsFractionRing.injective R K) _) hbR
  have hdiv : φ (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b) =
      algebraMap R K (inc a) / algebraMap R K (inc b) := by
    simp [φ]
  exact ⟨c, IsFractionRing.injective R K <| by rw [map_mul, hcK, hdiv, div_mul_cancel₀ _ hbK]⟩

private theorem div_eq_algebraMap_of_mul_eq {S : Type*} [CommRing S] [IsDomain S] {a b c : S}
    (hb0 : b ∈ nonZeroDivisors S) (hcb : c * b = a) :
    algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b =
      algebraMap S (FractionRing S) c := by
  have hsb : algebraMap S (FractionRing S) b ≠ 0 :=
    mt ((injective_iff_map_eq_zero _).mp (IsFractionRing.injective S _) _)
      (nonZeroDivisors.ne_zero hb0)
  rw [div_eq_iff hsb, ← map_mul, hcb]

namespace FixedPoints

section

variable {A G : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Monoid G] [MulSemiringAction G A]

/-- The fixed-point subring of an integrally closed domain under a monoid action by ring
endomorphisms is an integrally closed domain. -/
instance isIntegrallyClosed_subring : IsIntegrallyClosed (FixedPoints.subring A G) := by
  let S := FixedPoints.subring A G
  rw [isIntegrallyClosed_iff (FractionRing S)]
  intro x hx
  obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective S x
  obtain ⟨c, hcb⟩ := exists_mul_eq_of_isIntegral_div S.subtype Subtype.val_injective hb0 hx
  have hcb' : c * (b : A) = (a : A) := hcb
  have hbA : (b : A) ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero hb0 (Subtype.ext h)
  have hcS : c ∈ S := fun g ↦ mul_right_cancel₀ hbA <| by
    calc (g • c) * (b : A) = (g • c) * (g • (b : A)) := by rw [b.2 g]
      _ = g • (c * (b : A)) := (smul_mul' g c (b : A)).symm
      _ = g • (a : A) := by rw [hcb']
      _ = (a : A) := a.2 g
      _ = c * (b : A) := hcb'.symm
  exact ⟨⟨c, hcS⟩, (div_eq_algebraMap_of_mul_eq hb0 (Subtype.ext hcb')).symm⟩

/-- The fixed-point subalgebra of an integrally closed domain under a monoid action is an
integrally closed domain. -/
instance isIntegrallyClosed_subalgebra {R : Type*} [CommRing R] [Algebra R A]
    [SMulCommClass G R A] : IsIntegrallyClosed (FixedPoints.subalgebra R A G) :=
  IsIntegrallyClosed.of_equiv (R := FixedPoints.subring A G) <|
    RingEquiv.subringCongr (Subring.ext fun _ ↦ Iff.rfl)

end

end FixedPoints

namespace Subring

/-- A nonempty intersection of integrally closed subrings of an integral domain is an integrally
closed domain. -/
theorem isIntegrallyClosed_iInf_of_nonempty {K : Type*} {ι : Sort*} [Nonempty ι]
    [CommRing K] [IsDomain K] (S : ι → Subring K) (h : ∀ i, IsIntegrallyClosed (S i)) :
    IsIntegrallyClosed (⨅ i, S i : Subring K) := by
  let T := (⨅ i, S i : Subring K)
  rw [isIntegrallyClosed_iff (FractionRing T)]
  intro x hx
  obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective T x
  have hbK : (b : K) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb0 (Subtype.ext h0)
  have hmem (i : ι) : ∃ c : S i, (c : K) * (b : K) = (a : K) := by
    have := h i
    obtain ⟨c, hc⟩ := exists_mul_eq_of_isIntegral_div
      (Subring.inclusion (iInf_le S i)) (Subring.inclusion_injective _) hb0 hx
    exact ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨c₀, hc₀⟩ := hmem i₀
  have hcT : (c₀ : K) ∈ T := by
    rw [Subring.mem_iInf]
    intro i
    obtain ⟨cᵢ, hcᵢ⟩ := hmem i
    exact (mul_right_cancel₀ hbK (hcᵢ.trans hc₀.symm)) ▸ cᵢ.2
  exact ⟨⟨c₀, hcT⟩, (div_eq_algebraMap_of_mul_eq hb0 (Subtype.ext hc₀)).symm⟩

/-- An arbitrary intersection of integrally closed subrings of an integrally closed domain is an
integrally closed domain. -/
theorem isIntegrallyClosed_iInf {K : Type*} {ι : Sort*} [CommRing K] [IsDomain K]
    [IsIntegrallyClosed K] (S : ι → Subring K) (h : ∀ i, IsIntegrallyClosed (S i)) :
    IsIntegrallyClosed (⨅ i, S i : Subring K) := by
  by_cases hι : Nonempty ι
  · exact isIntegrallyClosed_iInf_of_nonempty S h
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact IsIntegrallyClosed.of_equiv (Subring.topEquiv.symm.trans
      (RingEquiv.subringCongr ((iInf_of_isEmpty S).trans sInf_empty).symm))

end Subring

/-! ### Part 2: Homogeneous Localizations and `Proj 𝒜` of Integrally Closed Graded Domains -/

namespace HomogeneousLocalization

/-- A homogeneous localization of a domain at a submonoid of nonzerodivisors is a domain. -/
theorem isDomain {ι A σ : Type*} [CommRing A] [IsDomain A] [SetLike σ A] [AddSubgroupClass σ A]
    [AddCommMonoid ι] [DecidableEq ι] (𝒜 : ι → σ) [GradedRing 𝒜] (x : Submonoid A)
    (hx : x ≤ nonZeroDivisors A) : IsDomain (HomogeneousLocalization 𝒜 x) :=
  have : IsDomain (Localization x) := IsLocalization.isDomain_localization hx
  (val_injective x).isDomain (algebraMap (HomogeneousLocalization 𝒜 x) (Localization x))

/-- The homogeneous localization away from a nonzero element of a domain is a domain. -/
theorem Away.isDomain {ι A σ : Type*} [CommRing A] [IsDomain A] [SetLike σ A]
    [AddSubgroupClass σ A] [AddCommMonoid ι] [DecidableEq ι] (𝒜 : ι → σ) [GradedRing 𝒜]
    {f : A} (hf0 : f ≠ 0) : IsDomain (Away 𝒜 f) :=
  HomogeneousLocalization.isDomain 𝒜 (.powers f)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf0))

/-- The homogeneous localization `Away 𝒜 f` of an integrally closed graded domain at a nonzero
homogeneous element `f` is an integrally closed domain. -/
theorem Away.isIntegrallyClosed {ι A σ : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [SetLike σ A] [AddSubgroupClass σ A] [AddCancelCommMonoid ι] [DecidableEq ι] (𝒜 : ι → σ)
    [GradedRing 𝒜] {d : ι} {f : A} (hf : f ∈ 𝒜 d) (hf0 : f ≠ 0) :
    IsIntegrallyClosed (Away 𝒜 f) := by
  have : IsDomain (Away 𝒜 f) := Away.isDomain 𝒜 hf0
  have : IsDomain (Localization.Away f) := Localization.Away.isDomain hf0
  have : IsIntegrallyClosed (Localization.Away f) :=
    isIntegrallyClosed_of_isLocalization (Localization.Away f) (.powers f)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf0))
  rw [isIntegrallyClosed_iff (FractionRing (Away 𝒜 f))]
  intro x hx
  -- Step 1: Write `x = u / v` in `Frac(Away 𝒜 f)` and lift `u / v` to `z ∈ Localization.Away f`.
  obtain ⟨u, v, hv0, rfl⟩ := IsFractionRing.div_surjective (Away 𝒜 f) x
  obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective 𝒜 hf u
  obtain ⟨n, c, hc, rfl⟩ := Away.mk_surjective 𝒜 hf v
  have hc0 : c ≠ 0 := fun h0 ↦
    nonZeroDivisors.ne_zero hv0 (by subst h0; exact mk_eq_zero_of_num _ rfl)
  obtain ⟨z, hzw⟩ := exists_mul_eq_of_isIntegral_div
    (algebraMap (Away 𝒜 f) (Localization.Away f)) (val_injective (.powers f)) hv0 hx
  obtain ⟨⟨a, p⟩, hzk⟩ := IsLocalization.mk'_surjective (.powers f) z
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff (p : A) f).mp p.2
  have hz : z = Localization.mk a p := by rw [Localization.mk_eq_mk']; exact hzk.symm
  -- Step 2: Clear denominators in `Localization.Away f` to get `a * (c * f ^ m) = b * f ^ (k + n)`.
  change z * (Away.mk 𝒜 hf n c hc).val = (Away.mk 𝒜 hf m b hb).val at hzw
  rw [hz, Away.val_mk, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists] at hzw
  obtain ⟨s, hr⟩ := hzw
  obtain ⟨r, hrs⟩ := (Submonoid.mem_powers_iff (s : A) f).mp s.2
  dsimp only [Submonoid.coe_mul] at hr
  rw [← hrs, ← hk] at hr
  have hmulA : a * (c * f ^ m) = b * f ^ (k + n) := mul_left_cancel₀ (pow_ne_zero r hf0) <| by
    rw [pow_add]; linear_combination hr
  -- Step 3: Deduce `a ∈ 𝒜 (k • d)` by graded cancellation and conclude `x = Away.mk 𝒜 hf k a ha`.
  have hcm_mem : c * f ^ m ∈ 𝒜 ((n + m) • d) :=
    add_nsmul d n m ▸ SetLike.mul_mem_graded hc (SetLike.pow_mem_graded m hf)
  have hcm_reg : IsLeftRegular (c * f ^ m) :=
    (IsRegular.of_ne_zero (mul_ne_zero hc0 (pow_ne_zero m hf0))).left
  have hmul_mem : (c * f ^ m) * a ∈ 𝒜 ((n + m) • d + k • d) := by
    rw [mul_comm, hmulA, ← add_nsmul,
      show (n + m + k) • d = (m + (k + n)) • d by congr 1; omega, add_nsmul]
    exact SetLike.mul_mem_graded hb (SetLike.pow_mem_graded (k + n) hf)
  have ha_mem : a ∈ 𝒜 (k • d) :=
    TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_isLeftRegular 𝒜 hcm_mem hcm_reg hmul_mem
  refine ⟨Away.mk 𝒜 hf k a ha_mem, (div_eq_algebraMap_of_mul_eq hv0 ?_).symm⟩
  apply val_injective
  rw [val_mul, Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by dsimp; rw [← pow_add]; linear_combination hmulA⟩

end HomogeneousLocalization

namespace AlgebraicGeometry.Proj

/-- `Proj 𝒜` of an integrally closed `ℕ`-graded domain is a normal scheme. -/
instance isNormalScheme {σ : Type*} {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    TauCeti.AlgebraicGeometry.IsNormalScheme (Proj 𝒜) := by
  rw [TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover (affineOpenCover 𝒜).openCover]
  intro i
  by_cases hf : (i.2 : A) = 0
  · have : Subsingleton (Away 𝒜 (i.2 : A)) :=
      HomogeneousLocalization.subsingleton 𝒜 ⟨1, by simp [hf]⟩
    refine TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk.mpr fun x ↦ ?_
    exact False.elim (x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (Subsingleton.elim (1 : Away 𝒜 (i.2 : A)) 0 ▸ x.asIdeal.zero_mem) isUnit_one))
  · have : IsDomain (Away 𝒜 (i.2 : A)) := HomogeneousLocalization.Away.isDomain 𝒜 hf
    have : IsIntegrallyClosed (Away 𝒜 (i.2 : A)) :=
      HomogeneousLocalization.Away.isIntegrallyClosed 𝒜 i.2.2 hf
    exact TauCeti.AlgebraicGeometry.isNormalScheme_Spec (.of (Away 𝒜 (i.2 : A)))

end AlgebraicGeometry.Proj

/-! ### Part 3: Weighted Gauss Valuation, Valuation Filtrations, and `(p, X)`-adic Valuations -/

namespace Polynomial

section WeightedGauss

variable {R : Type*} [CommRing R]

/-- The weighted Gauss valuation on `R[X]` induced by a `ℤᵐ⁰`-valued valuation `v` on `R` and a
nonzero weight `γ : ℤᵐ⁰` for `X`: `f ↦ sup_d v(f_d) * γ^d`. -/
@[expose]
noncomputable def weightedGaussValuation (v : Valuation R ℤᵐ⁰) (γ : ℤᵐ⁰) (hγ : γ ≠ 0) :
    Valuation R[X] ℤᵐ⁰ :=
  have h_le_iff (f : R[X]) (c : ℤᵐ⁰) :
      (f.support.sup fun d ↦ v (f.coeff d) * γ ^ d) ≤ c ↔ ∀ d, v (f.coeff d) * γ ^ d ≤ c := by
    rw [Finset.sup_le_iff]
    refine ⟨fun h d ↦ ?_, fun h d _ ↦ h d⟩
    by_cases hd : d ∈ f.support
    · exact h d hd
    · rw [notMem_support_iff.mp hd, map_zero, zero_mul]
      exact zero_le
  have hterm (f : R[X]) (d : ℕ) :
      v (f.coeff d) * γ ^ d ≤ f.support.sup fun k ↦ v (f.coeff k) * γ ^ k :=
    (h_le_iff f _).mp le_rfl d
  { toFun f := f.support.sup fun d ↦ v (f.coeff d) * γ ^ d
    map_one' := le_antisymm ((h_le_iff 1 1).mpr fun d ↦ by
      rcases eq_or_ne d 0 with rfl | hd
      · simp
      · simp [coeff_one, hd]) (by simpa using hterm 1 0)
    map_zero' := by simp
    map_mul' f g := by
      apply le_antisymm
      · -- Step 1: Upper bound via the ultrametric inequality on each coefficient `(f * g).coeff d`.
        refine (h_le_iff (f * g) _).mpr fun d ↦ ?_
        have hγd : 0 < γ ^ d := zero_lt_iff.mpr (pow_ne_zero d hγ)
        rw [coeff_mul, ← le_div_iff₀ hγd]
        refine v.map_sum_le fun x hx ↦ ?_
        rw [le_div_iff₀ hγd, ← Finset.mem_antidiagonal.mp hx, pow_add, Valuation.map_mul,
          mul_mul_mul_comm]
        exact mul_le_mul' (hterm f x.1) (hterm g x.2)
      · -- Step 2: Lower bound at the minimal attaining degrees `a₀` of `f` and `b₀` of `g`.
        classical
        let wf := f.support.sup fun d ↦ v (f.coeff d) * γ ^ d
        let wg := g.support.sup fun d ↦ v (g.coeff d) * γ ^ d
        by_cases h0 : wf * wg = 0
        · exact h0 ▸ zero_le
        obtain ⟨hf0, hg0⟩ := mul_ne_zero_iff.mp h0
        have hsup {p : R[X]} (hp0 : (p.support.sup fun d ↦ v (p.coeff d) * γ ^ d) ≠ 0) :
            p.support.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          exact hp0 (by simp [h])
        obtain ⟨a₁, _, ha₁⟩ :=
          Finset.exists_mem_eq_sup f.support (hsup hf0) fun d ↦ v (f.coeff d) * γ ^ d
        obtain ⟨b₁, _, hb₁⟩ :=
          Finset.exists_mem_eq_sup g.support (hsup hg0) fun d ↦ v (g.coeff d) * γ ^ d
        have hex_f : ∃ a, v (f.coeff a) * γ ^ a = wf := ⟨a₁, ha₁.symm⟩
        have hex_g : ∃ b, v (g.coeff b) * γ ^ b = wg := ⟨b₁, hb₁.symm⟩
        let a₀ := Nat.find hex_f
        let b₀ := Nat.find hex_g
        have ha₀ : v (f.coeff a₀) * γ ^ a₀ = wf := Nat.find_spec hex_f
        have hb₀ : v (g.coeff b₀) * γ ^ b₀ = wg := Nat.find_spec hex_g
        have hmul_lt : ∀ {a b c d : ℤᵐ⁰}, a < b → c ≤ d → 0 < b → 0 < d → a * c < b * d := by
          intro a b c d hab hcd hb hd
          rcases eq_or_lt_of_le (zero_le (a := c)) with hc0 | hc
          · rw [← hc0, mul_zero]; exact mul_pos hb hd
          · exact (mul_lt_mul_of_pos_right hab hc).trans_le
              (mul_le_mul_of_nonneg_left hcd zero_le)
        have hlt_term : ∀ x ∈ (Finset.antidiagonal (a₀ + b₀)).erase (a₀, b₀),
            v (f.coeff x.1 * g.coeff x.2) < v (f.coeff a₀ * g.coeff b₀) := by
          intro x hx
          obtain ⟨hx_ne, hx_mem⟩ := Finset.mem_erase.mp hx
          have hsum : x.1 + x.2 = a₀ + b₀ := Finset.mem_antidiagonal.mp hx_mem
          have hlt_mul : (v (f.coeff x.1) * γ ^ x.1) * (v (g.coeff x.2) * γ ^ x.2) < wf * wg := by
            have hcmp : x.1 < a₀ ∨ x.2 < b₀ := by
              by_contra! hle
              exact hx_ne (Prod.ext (by omega) (by omega))
            rcases hcmp with ha | hb
            · exact hmul_lt (lt_of_le_of_ne (hterm f x.1) (Nat.find_min hex_f ha))
                (hterm g x.2) (zero_lt_iff.mpr hf0) (zero_lt_iff.mpr hg0)
            · rw [mul_comm (v (f.coeff x.1) * γ ^ x.1), mul_comm wf]
              exact hmul_lt (lt_of_le_of_ne (hterm g x.2) (Nat.find_min hex_g hb))
                (hterm f x.1) (zero_lt_iff.mpr hg0) (zero_lt_iff.mpr hf0)
          rw [← ha₀, ← hb₀] at hlt_mul
          by_contra! hle
          have hnot := mul_le_mul_of_nonneg_right hle (zero_le (a := γ ^ (a₀ + b₀)))
          rw [Valuation.map_mul, Valuation.map_mul] at hnot
          have hL : v (f.coeff a₀) * v (g.coeff b₀) * γ ^ (a₀ + b₀) =
              (v (f.coeff a₀) * γ ^ a₀) * (v (g.coeff b₀) * γ ^ b₀) := by
            rw [pow_add, mul_mul_mul_comm]
          have hR : v (f.coeff x.1) * v (g.coeff x.2) * γ ^ (a₀ + b₀) =
              (v (f.coeff x.1) * γ ^ x.1) * (v (g.coeff x.2) * γ ^ x.2) := by
            rw [← hsum, pow_add, mul_mul_mul_comm]
          exact not_le_of_gt hlt_mul (hL ▸ hR ▸ hnot)
        have hsum_val : v (∑ x ∈ (Finset.antidiagonal (a₀ + b₀)).erase (a₀, b₀),
            f.coeff x.1 * g.coeff x.2) < v (f.coeff a₀ * g.coeff b₀) :=
          v.map_sum_lt (fun h0' ↦ h0 (by
            rw [← ha₀, ← hb₀, mul_mul_mul_comm, ← Valuation.map_mul, h0', zero_mul])) hlt_term
        have hcoeff : (f * g).coeff (a₀ + b₀) = f.coeff a₀ * g.coeff b₀ +
            ∑ x ∈ (Finset.antidiagonal (a₀ + b₀)).erase (a₀, b₀), f.coeff x.1 * g.coeff x.2 := by
          rw [coeff_mul]
          exact (Finset.add_sum_erase (Finset.antidiagonal (a₀ + b₀))
            (fun x ↦ f.coeff x.1 * g.coeff x.2)
            (Finset.mem_antidiagonal.mpr (rfl : (a₀, b₀).1 + (a₀, b₀).2 = a₀ + b₀))).symm
        have hveq : v ((f * g).coeff (a₀ + b₀)) = v (f.coeff a₀ * g.coeff b₀) :=
          hcoeff ▸ Valuation.map_add_eq_of_lt_left v hsum_val
        calc wf * wg = (v (f.coeff a₀) * γ ^ a₀) * (v (g.coeff b₀) * γ ^ b₀) := by rw [ha₀, hb₀]
          _ = v ((f * g).coeff (a₀ + b₀)) * γ ^ (a₀ + b₀) := by
            rw [hveq, Valuation.map_mul, pow_add, mul_mul_mul_comm]
          _ ≤ (f * g).support.sup fun d ↦ v ((f * g).coeff d) * γ ^ d := hterm (f * g) (a₀ + b₀)
    map_add_le_max' f g := (h_le_iff (f + g) _).mpr fun d ↦ by
      rw [coeff_add]
      calc v (f.coeff d + g.coeff d) * γ ^ d
          ≤ max (v (f.coeff d)) (v (g.coeff d)) * γ ^ d :=
            mul_le_mul_of_nonneg_right (v.map_add _ _) zero_le
        _ = max (v (f.coeff d) * γ ^ d) (v (g.coeff d) * γ ^ d) := by
            rcases le_total (v (f.coeff d)) (v (g.coeff d)) with h | h <;>
              simp [h, mul_le_mul_of_nonneg_right]
        _ ≤ max (f.support.sup fun k ↦ v (f.coeff k) * γ ^ k)
              (g.support.sup fun k ↦ v (g.coeff k) * γ ^ k) :=
            max_le_max (hterm f d) (hterm g d) }

/-- Definitional unfolding of `Polynomial.weightedGaussValuation`. -/
theorem weightedGaussValuation_def (v : Valuation R ℤᵐ⁰) (γ : ℤᵐ⁰) (hγ : γ ≠ 0) (f : R[X]) :
    weightedGaussValuation v γ hγ f = f.support.sup (fun d ↦ v (f.coeff d) * γ ^ d) :=
  rfl

/-- `weightedGaussValuation v γ hγ f ≤ c` iff `v (f.coeff d) * γ ^ d ≤ c` for every `d`. -/
theorem weightedGaussValuation_le_iff (v : Valuation R ℤᵐ⁰) (γ : ℤᵐ⁰) (hγ : γ ≠ 0) (f : R[X])
    (c : ℤᵐ⁰) :
    weightedGaussValuation v γ hγ f ≤ c ↔ ∀ d, v (f.coeff d) * γ ^ d ≤ c := by
  rw [weightedGaussValuation_def, Finset.sup_le_iff]
  refine ⟨fun h d ↦ ?_, fun h d _ ↦ h d⟩
  by_cases hd : d ∈ f.support
  · exact h d hd
  · rw [notMem_support_iff.mp hd, map_zero, zero_mul]
    exact zero_le

@[simp]
theorem weightedGaussValuation_C (v : Valuation R ℤᵐ⁰) (γ : ℤᵐ⁰) (hγ : γ ≠ 0) (r : R) :
    weightedGaussValuation v γ hγ (C r) = v r :=
  le_antisymm ((weightedGaussValuation_le_iff v γ hγ (C r) (v r)).mpr fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · simp [coeff_C, hd])
    (by simpa using (weightedGaussValuation_le_iff v γ hγ (C r) _).mp le_rfl 0)

@[simp]
theorem weightedGaussValuation_X (v : Valuation R ℤᵐ⁰) (γ : ℤᵐ⁰) (hγ : γ ≠ 0) :
    weightedGaussValuation v γ hγ X = γ :=
  le_antisymm ((weightedGaussValuation_le_iff v γ hγ X γ).mpr fun d ↦ by
    rcases eq_or_ne d 1 with rfl | hd
    · simp
    · simp [coeff_X, hd.symm])
    (by simpa using (weightedGaussValuation_le_iff v γ hγ X _).mp le_rfl 1)

end WeightedGauss

end Polynomial

namespace TauCeti

section ValuationFiltration

variable {R ι : Type*} [CommRing R]

/-- The ideal filtration on `R` induced by a family of `ℤᵐ⁰`-valued valuations bounded by `1`:
`r ∈ valuationFiltration v hv d ↔ ∀ i, v i r ≤ WithZero.exp (-d)`. -/
@[expose]
def valuationFiltration (v : ι → Valuation R ℤᵐ⁰) (hv : ∀ i r, v i r ≤ 1) (d : ℕ) : Ideal R where
  carrier := {r : R | ∀ i, v i r ≤ WithZero.exp (-(d : ℤ))}
  zero_mem' i := by simp
  add_mem' {a b} ha hb i := (v i).map_add_le (ha i) (hb i)
  smul_mem' r {x} hx i := by
    rw [smul_eq_mul, (v i).map_mul]
    calc v i r * v i x ≤ 1 * WithZero.exp (-(d : ℤ)) := mul_le_mul' (hv i r) (hx i)
      _ = WithZero.exp (-(d : ℤ)) := one_mul _

@[simp, grind =]
theorem mem_valuationFiltration_iff (v : ι → Valuation R ℤᵐ⁰) (hv : ∀ i r, v i r ≤ 1) (d : ℕ)
    (r : R) :
    r ∈ valuationFiltration v hv d ↔ ∀ i, v i r ≤ WithZero.exp (-(d : ℤ)) :=
  Iff.rfl

/-- The valuation filtration `valuationFiltration v hv` is antitone in the filtration degree. -/
theorem valuationFiltration_antitone (v : ι → Valuation R ℤᵐ⁰) (hv : ∀ i r, v i r ≤ 1) :
    Antitone (valuationFiltration v hv) := fun _ _ hmn _ hr i ↦
  (hr i).trans (WithZero.exp_le_exp.mpr (by omega))

instance instGradedMonoidValuationFiltration (v : ι → Valuation R ℤᵐ⁰) (hv : ∀ i r, v i r ≤ 1) :
    SetLike.GradedMonoid (valuationFiltration v hv) where
  one_mem i := by simp
  mul_mem {m n a b} ha hb i := by
    rw [(v i).map_mul, Nat.cast_add, neg_add, WithZero.exp_add]
    exact mul_le_mul' (ha i) (hb i)

/-- A polynomial `f : R[X]` belongs to `coeffSubalgebra (valuationFiltration v hv)` iff for every
`i`, its weighted Gauss valuation with weight `exp 1` on `X` is at most `1`. -/
theorem mem_coeffSubalgebra_valuationFiltration_iff (v : ι → Valuation R ℤᵐ⁰)
    (hv : ∀ i r, v i r ≤ 1) (f : R[X]) :
    f ∈ coeffSubalgebra (valuationFiltration v hv) ↔
      ∀ i, Polynomial.weightedGaussValuation (v i) (WithZero.exp 1) WithZero.exp_ne_zero f ≤ 1 := by
  simp only [mem_coeffSubalgebra_iff, mem_valuationFiltration_iff,
    Polynomial.weightedGaussValuation_le_iff]
  refine ⟨fun h i d ↦ ?_, fun h d i ↦ ?_⟩
  · rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
    calc v i (f.coeff d) * WithZero.exp (d : ℤ)
        ≤ WithZero.exp (-(d : ℤ)) * WithZero.exp (d : ℤ) :=
          mul_le_mul_of_nonneg_right (h d i) zero_le
      _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  · have hid := h i d
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_one] at hid
    calc v i (f.coeff d) = (v i (f.coeff d) * WithZero.exp (d : ℤ)) * WithZero.exp (-(d : ℤ)) := by
          rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one]
      _ ≤ 1 * WithZero.exp (-(d : ℤ)) := mul_le_mul_of_nonneg_right hid zero_le
      _ = WithZero.exp (-(d : ℤ)) := one_mul _

/-- A `coeffSubalgebra` inside a polynomial ring over a domain is a domain. -/
instance coeffSubalgebra.instIsDomain {R₀ B : Type*} [CommSemiring R₀] [CommRing B] [IsDomain B]
    [Algebra R₀ B] (M : ℕ → Submodule R₀ B) [SetLike.GradedMonoid M] :
    IsDomain (coeffSubalgebra M) :=
  Subtype.val_injective.isDomain (coeffSubalgebra M).val.toRingHom

/-- The `coeffSubalgebra` of a valuation filtration over an integrally closed domain `R` is an
integrally closed domain. -/
theorem isIntegrallyClosed_coeffSubalgebra_valuation [IsDomain R] [IsIntegrallyClosed R]
    (v : ι → Valuation R ℤᵐ⁰) (hv : ∀ i r, v i r ≤ 1) :
    IsIntegrallyClosed (coeffSubalgebra (valuationFiltration v hv)) := by
  let S := coeffSubalgebra (valuationFiltration v hv)
  suffices IsIntegrallyClosedIn S R[X] from
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn S R[X]
  refine isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {x} hx ↦ ?_⟩
  obtain ⟨p, hpMonic, hpEval⟩ := hx
  suffices hxS : x ∈ S from ⟨⟨x, hxS⟩, rfl⟩
  rw [mem_coeffSubalgebra_valuationFiltration_iff]
  intro i
  let w := Polynomial.weightedGaussValuation (v i) (WithZero.exp 1) WithZero.exp_ne_zero
  have hqMonic : (p.map (algebraMap S R[X])).Monic := hpMonic.map (algebraMap S R[X])
  have hqEval : (p.map (algebraMap S R[X])).eval x = 0 := by
    rwa [Polynomial.eval_map, ← Polynomial.aeval_def]
  have hcoeff : ∀ k < (p.map (algebraMap S R[X])).natDegree,
      w ((p.map (algebraMap S R[X])).coeff k) ≤ 1 := fun k _ ↦ by
    rw [Polynomial.coeff_map]
    exact (mem_coeffSubalgebra_valuationFiltration_iff v hv _).mp (p.coeff k).2 i
  exact w.le_one_of_root_monic hqMonic hcoeff hqEval

end ValuationFiltration

end TauCeti

namespace Valuation

section PrimeLinear

variable {B : Type*} [CommRing B] [IsDomain B]

private noncomputable def primeValFun (p b : B) : ℤᵐ⁰ :=
  @ite _ (FiniteMultiplicity p b) (Classical.propDecidable _)
    (WithZero.exp (-(multiplicity p b : ℤ))) 0

omit [IsDomain B] in
private theorem primeValFun_pos {p b : B} (h : FiniteMultiplicity p b) :
    primeValFun p b = WithZero.exp (-(multiplicity p b : ℤ)) := by
  classical
  simp [primeValFun, h]

omit [IsDomain B] in
private theorem primeValFun_neg {p b : B} (h : ¬ FiniteMultiplicity p b) :
    primeValFun p b = 0 := by
  classical
  simp [primeValFun, h]

omit [IsDomain B] in
private theorem primeValFun_le_exp_neg_iff {p : B} (b : B) (n : ℕ) :
    primeValFun p b ≤ WithZero.exp (-(n : ℤ)) ↔ p ^ n ∣ b := by
  by_cases hfin : FiniteMultiplicity p b
  · rw [primeValFun_pos hfin, WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le]
    exact hfin.pow_dvd_iff_le_multiplicity.symm
  · simp only [primeValFun_neg hfin, zero_le, true_iff]
    exact FiniteMultiplicity.not_iff_forall.mp hfin n

/-- The `p`-adic valuation on an integral domain `B` associated to a prime element `p : B`, taking
values in `ℤᵐ⁰` (with value `0` on elements divisible by arbitrarily high powers of `p`). -/
noncomputable def primeValuation {p : B} (hp : Prime p) : Valuation B ℤᵐ⁰ where
  toFun := primeValFun p
  map_zero' := primeValFun_neg (FiniteMultiplicity.not_iff_forall.mpr fun _ ↦ dvd_zero _)
  map_one' := by
    have hfin : FiniteMultiplicity p (1 : B) := ⟨0, by simpa using hp.not_dvd_one⟩
    have hm : multiplicity p (1 : B) = 0 := multiplicity_eq_zero_of_not_dvd hp.not_dvd_one
    simp [primeValFun_pos hfin, hm]
  map_mul' x y := by
    by_cases hx : FiniteMultiplicity p x <;> by_cases hy : FiniteMultiplicity p y
    · have hxy : FiniteMultiplicity p (x * y) := (FiniteMultiplicity.mul_iff hp).mpr ⟨hx, hy⟩
      simp [primeValFun_pos hx, primeValFun_pos hy, primeValFun_pos hxy,
        multiplicity_mul hp hxy, Nat.cast_add, WithZero.exp_add, mul_comm]
    all_goals
      have hxy : ¬ FiniteMultiplicity p (x * y) := by rw [FiniteMultiplicity.mul_iff hp]; tauto
      simp [primeValFun_neg, *]
  map_add_le_max' x y := by
    by_cases hx : FiniteMultiplicity p x <;> by_cases hy : FiniteMultiplicity p y
    · let m := min (multiplicity p x) (multiplicity p y)
      have hm : primeValFun p (x + y) ≤ WithZero.exp (-(m : ℤ)) :=
        (primeValFun_le_exp_neg_iff (x + y) m).mpr <| dvd_add
          ((pow_dvd_pow p (min_le_left _ _)).trans (pow_multiplicity_dvd p x))
          ((pow_dvd_pow p (min_le_right _ _)).trans (pow_multiplicity_dvd p y))
      refine hm.trans ?_
      rw [primeValFun_pos hx, primeValFun_pos hy]
      rcases le_total (multiplicity p x) (multiplicity p y) with h | h
      · simp [m, min_eq_left h]
      · simp [m, min_eq_right h]
    · have hm := (primeValFun_le_exp_neg_iff (x + y) (multiplicity p x)).mpr
        (dvd_add (pow_multiplicity_dvd p x) (FiniteMultiplicity.not_iff_forall.mp hy _))
      rw [primeValFun_pos hx, primeValFun_neg hy]
      exact hm.trans (le_max_left _ _)
    · have hm := (primeValFun_le_exp_neg_iff (x + y) (multiplicity p y)).mpr
        (dvd_add (FiniteMultiplicity.not_iff_forall.mp hx _) (pow_multiplicity_dvd p y))
      rw [primeValFun_neg hx, primeValFun_pos hy]
      exact hm.trans (le_max_right _ _)
    · have hxy : ¬ FiniteMultiplicity p (x + y) := FiniteMultiplicity.not_iff_forall.mpr fun n ↦
        dvd_add (FiniteMultiplicity.not_iff_forall.mp hx n)
          (FiniteMultiplicity.not_iff_forall.mp hy n)
      simp [primeValFun_neg hx, primeValFun_neg hy, primeValFun_neg hxy]

/-- `primeValuation _hp b ≤ WithZero.exp (-n)` iff `p ^ n ∣ b`. -/
theorem primeValuation_le_exp_neg_iff {p : B} (_hp : Prime p) (b : B) (n : ℕ) :
    primeValuation _hp b ≤ WithZero.exp (-(n : ℤ)) ↔ p ^ n ∣ b :=
  primeValFun_le_exp_neg_iff b n

/-- Every element of `B` has `primeValuation hp b ≤ 1`. -/
theorem primeValuation_le_one {p : B} (hp : Prime p) (b : B) : primeValuation hp b ≤ 1 := by
  simpa using (primeValuation_le_exp_neg_iff hp b 0).mpr (by simp)

/-- The prime element `p` has `primeValuation hp p = WithZero.exp (-1)`. -/
theorem primeValuation_self {p : B} (hp : Prime p) :
    primeValuation hp p = WithZero.exp (-1) := by
  have hfin : FiniteMultiplicity p p := ⟨1, by
    rintro ⟨c, hc⟩
    have hc' : p * 1 = p * (p * c) := by simpa [sq, mul_assoc] using hc
    exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, (mul_left_cancel₀ hp.ne_zero hc').symm⟩)⟩
  change primeValFun p p = _
  rw [primeValFun_pos hfin, multiplicity_self hfin]
  rfl

/-- The canonical `(p, X)`-adic valuation on `B[X]` for a prime `p : B`, sending
`∑ b_k X^k` to `sup_k primeValuation hp b_k * exp (-k)`. -/
@[expose]
noncomputable def primeLinearValuation {p : B} (hp : Prime p) : Valuation B[X] ℤᵐ⁰ :=
  Polynomial.weightedGaussValuation (primeValuation hp) (WithZero.exp (-1)) WithZero.exp_ne_zero

/-- Definitional unfolding of `Valuation.primeLinearValuation`. -/
theorem primeLinearValuation_def {p : B} (hp : Prime p) (f : B[X]) :
    primeLinearValuation hp f =
      f.support.sup fun k ↦ primeValuation hp (f.coeff k) * WithZero.exp (-1) ^ k :=
  rfl

/-- Every polynomial in `B[X]` has `primeLinearValuation hp f ≤ 1`. -/
theorem primeLinearValuation_le_one {p : B} (hp : Prime p) (f : B[X]) :
    primeLinearValuation hp f ≤ 1 := by
  rw [primeLinearValuation, Polynomial.weightedGaussValuation_le_iff]
  intro d
  simpa using mul_le_mul' (primeValuation_le_one hp (f.coeff d))
    (pow_le_one₀ zero_le (by simp : WithZero.exp (-1 : ℤ) ≤ 1))

@[simp]
theorem primeLinearValuation_C {p : B} (hp : Prime p) (b : B) :
    primeLinearValuation hp (Polynomial.C b) = primeValuation hp b :=
  Polynomial.weightedGaussValuation_C _ _ _ _

@[simp]
theorem primeLinearValuation_X {p : B} (hp : Prime p) :
    primeLinearValuation hp Polynomial.X = WithZero.exp (-1) :=
  Polynomial.weightedGaussValuation_X _ _ _

/-- The `(p, X)`-adic valuation of `f : B[X]` is at most `exp (-d)` iff `f ∈ (C p, X)^d`. -/
theorem mem_primeLinearValuation_iff_mem_pow {p : B} (hp : Prime p) (f : B[X]) (d : ℕ) :
    primeLinearValuation hp f ≤ WithZero.exp (-(d : ℤ)) ↔
      f ∈ Ideal.span {Polynomial.C p, Polynomial.X} ^ d := by
  let I : Ideal B[X] := Ideal.span {Polynomial.C p, Polynomial.X}
  -- Step 1: Every element of `I = (C p, X)` has `(p, X)`-adic valuation at most `exp (-1)`.
  have hI : ∀ g ∈ I, primeLinearValuation hp g ≤ WithZero.exp (-1) := by
    intro g hg
    obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hg
    refine (primeLinearValuation hp).map_add_le ?_ ?_
    · rw [Valuation.map_mul, primeLinearValuation_C, primeValuation_self]
      exact mul_le_of_le_one_left zero_le (primeLinearValuation_le_one hp u)
    · rw [Valuation.map_mul, primeLinearValuation_X]
      exact mul_le_of_le_one_left zero_le (primeLinearValuation_le_one hp v)
  constructor
  · -- Step 2: From `primeLinearValuation hp f ≤ exp (-d)`, decompose `f` termwise into `I ^ d`.
    intro hf
    rw [primeLinearValuation, Polynomial.weightedGaussValuation_le_iff] at hf
    rw [f.as_sum_support]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    by_cases hdk : d ≤ k
    · have hX : Polynomial.X ^ d ∈ I ^ d :=
        Ideal.pow_mem_pow (Ideal.subset_span (by simp : Polynomial.X ∈ _)) d
      rw [show Polynomial.X ^ k = Polynomial.X ^ (k - d) * Polynomial.X ^ d by
        rw [← pow_add, Nat.sub_add_cancel hdk], ← mul_assoc]
      exact Ideal.mul_mem_left _ _ hX
    · have hkd : k < d := Nat.lt_of_not_ge hdk
      have hfk := hf k
      rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one] at hfk
      have hle : primeValuation hp (f.coeff k) ≤ WithZero.exp (-((d - k : ℕ) : ℤ)) := by
        calc primeValuation hp (f.coeff k)
            = (primeValuation hp (f.coeff k) * WithZero.exp (-(k : ℤ))) * WithZero.exp (k : ℤ) := by
              rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
          _ ≤ WithZero.exp (-(d : ℤ)) * WithZero.exp (k : ℤ) :=
              mul_le_mul_of_nonneg_right hfk zero_le
          _ = WithZero.exp (-((d - k : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
      obtain ⟨c, hc⟩ := (primeValuation_le_exp_neg_iff hp (f.coeff k) (d - k)).mp hle
      rw [hc, mul_comm (p ^ (d - k)), map_mul, map_pow, mul_assoc]
      refine Ideal.mul_mem_left _ _ ?_
      have hmulI : Polynomial.C p ^ (d - k) * Polynomial.X ^ k ∈ I ^ (d - k) * I ^ k :=
        Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp : Polynomial.C p ∈ _)) (d - k))
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp : Polynomial.X ∈ _)) k)
      rwa [← pow_add, Nat.sub_add_cancel hkd.le] at hmulI
  · -- Step 3: Conversely, deduce `primeLinearValuation hp f ≤ exp (-d)` by induction on `d`.
    intro hf
    induction d generalizing f with
    | zero => simpa using primeLinearValuation_le_one hp f
    | succ d ih =>
      rw [pow_succ'] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun _ _ hx hy ↦
        (primeLinearValuation hp).map_add_le hx hy)
      rw [Valuation.map_mul, Nat.cast_add, Nat.cast_one, neg_add, WithZero.exp_add,
        mul_comm (WithZero.exp (-(d : ℤ)))]
      exact mul_le_mul' (hI a ha) (ih b hb)

end PrimeLinear

end Valuation

namespace TauCeti

/-- The valuation filtration of `Valuation.primeLinearValuation hp` at level `d` is
`Ideal.span {Polynomial.C p, Polynomial.X} ^ d`. -/
theorem valuationFiltration_primeLinearValuation_eq {B : Type*} [CommRing B] [IsDomain B]
    {p : B} (hp : Prime p) (d : ℕ) :
    valuationFiltration (fun _ : Unit ↦ Valuation.primeLinearValuation hp)
      (fun _ ↦ Valuation.primeLinearValuation_le_one hp) d =
      Ideal.span {Polynomial.C p, Polynomial.X} ^ d := by
  ext f; simp [Valuation.mem_primeLinearValuation_iff_mem_pow]

/-- For an integrally closed domain `B` and a prime `p : B`, the Rees algebra
`TauCeti.coeffSubalgebra (fun d ↦ Ideal.span {Polynomial.C p, Polynomial.X} ^ d)` is an
integrally closed domain. -/
theorem isIntegrallyClosed_coeffSubalgebra_span_C_X {B : Type*} [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] {p : B} (hp : Prime p) :
    IsIntegrallyClosed (coeffSubalgebra
      (fun d ↦ (Ideal.span {Polynomial.C p, Polynomial.X} : Ideal B[X]) ^ d)) := by
  have heq :
      coeffSubalgebra (fun d ↦ (Ideal.span {Polynomial.C p, Polynomial.X} : Ideal B[X]) ^ d) =
      coeffSubalgebra (valuationFiltration (fun _ : Unit ↦ Valuation.primeLinearValuation hp)
        (fun _ ↦ Valuation.primeLinearValuation_le_one hp)) := by
    ext f; simp [mem_coeffSubalgebra_iff, valuationFiltration_primeLinearValuation_eq hp]
  exact IsIntegrallyClosed.of_equiv
    (Subalgebra.equivOfEq _ _ heq).symm.toRingEquiv
    (h := isIntegrallyClosed_coeffSubalgebra_valuation
      (fun _ : Unit ↦ Valuation.primeLinearValuation hp)
      (fun _ ↦ Valuation.primeLinearValuation_le_one hp))

end TauCeti

namespace AlgebraicGeometry.Proj

/-- For an integrally closed domain `B` and a prime `p : B`, the projective blowup
`Proj (coeffSubalgebra.grade (fun d ↦ Ideal.span {C p, X} ^ d))` is a normal scheme. -/
theorem isNormalScheme_coeffSubalgebra_span_C_X {B : Type u} [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] {p : B} (hp : Prime p) :
    TauCeti.AlgebraicGeometry.IsNormalScheme (Proj (TauCeti.coeffSubalgebra.grade
      (fun d ↦ (Ideal.span {Polynomial.C p, Polynomial.X} : Ideal B[X]) ^ d))) := by
  have : IsIntegrallyClosed (TauCeti.coeffSubalgebra
      (fun d ↦ (Ideal.span {Polynomial.C p, Polynomial.X} : Ideal B[X]) ^ d)) :=
    TauCeti.isIntegrallyClosed_coeffSubalgebra_span_C_X hp
  infer_instance

end AlgebraicGeometry.Proj

/-! ### Part 4: Concrete Witnesses -/

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The projective line `ℙ¹_ℚ = Proj ℚ[X₀, X₁]` is a normal scheme. -/
theorem isNormalScheme_mvPolynomial_fin_two_rat :
    TauCeti.AlgebraicGeometry.IsNormalScheme
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) :=
  inferInstance

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The projective line `ℙ¹_ℚ = Proj ℚ[X₀, X₁]` is nonempty (contains the point `(X₀)`). -/
theorem nonempty_mvPolynomial_fin_two_rat :
    Nonempty (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) := by
  let I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) :=
    ⟨Ideal.span {MvPolynomial.X 0}, Ideal.homogeneous_span _ _ fun _ hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨1, MvPolynomial.isHomogeneous_X ℚ 0⟩⟩
  have hprime : I.toIdeal.IsPrime := by
    rw [Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)]
    exact MvPolynomial.prime_X
  have hirr : ¬ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) ≤ I := by
    intro hle
    have hX1 : MvPolynomial.X 1 ∈
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (MvPolynomial.isHomogeneous_X ℚ 1)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hle hX1)
    have h0 := congrArg (MvPolynomial.eval ![0, 1]) hq
    simp at h0
  exact ⟨⟨I, hprime, hirr⟩⟩

/-- The `Proj` of the blowup Rees algebra `⊕_d (X, Y)^d T^d` on `ℚ[X][Y]` is a normal scheme. -/
theorem isNormalScheme_rat_blowupRees :
    TauCeti.AlgebraicGeometry.IsNormalScheme (Proj (TauCeti.coeffSubalgebra.grade
      (fun d ↦ (Ideal.span {Polynomial.C (Polynomial.X : ℚ[X]), Polynomial.X} :
        Ideal (ℚ[X])[X]) ^ d))) :=
  isNormalScheme_coeffSubalgebra_span_C_X Polynomial.prime_X

end AlgebraicGeometry.Proj

namespace TauCeti

/-- The blowup Rees algebra `TauCeti.coeffSubalgebra (fun d ↦ Ideal.span {C X, Y} ^ d)` on
`ℚ[X][Y]` is an integrally closed domain. -/
theorem isIntegrallyClosed_rat_blowupRees :
    IsIntegrallyClosed (coeffSubalgebra (fun d ↦
      (Ideal.span {Polynomial.C (Polynomial.X : ℚ[X]), Polynomial.X} : Ideal (ℚ[X])[X]) ^ d)) :=
  isIntegrallyClosed_coeffSubalgebra_span_C_X Polynomial.prime_X

end TauCeti

namespace Subring

/-- The cuspidal subring `{f : ℚ[X] | f.coeff 1 = 0}` of `ℚ[X]` (`ℚ[X^2, X^3]`). -/
@[expose]
def cuspidalRatSubring : Subring ℚ[X] where
  carrier := {f : ℚ[X] | f.coeff 1 = 0}
  mul_mem' {f g} hf hg := by
    change (f * g).coeff 1 = 0
    have hf1 : f.coeff 1 = 0 := hf
    have hg1 : g.coeff 1 = 0 := hg
    simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hf1, hg1]
  one_mem' := by
    change (1 : ℚ[X]).coeff 1 = 0
    simp [Polynomial.coeff_one]
  add_mem' {f g} hf hg := by
    change (f + g).coeff 1 = 0
    have hf1 : f.coeff 1 = 0 := hf
    have hg1 : g.coeff 1 = 0 := hg
    simp [hf1, hg1]
  zero_mem' := by simp
  neg_mem' {f} hf := by
    change (-f).coeff 1 = 0
    have hf1 : f.coeff 1 = 0 := hf
    simp [hf1]

instance : Nontrivial cuspidalRatSubring :=
  ⟨⟨⟨1, cuspidalRatSubring.one_mem⟩, ⟨0, cuspidalRatSubring.zero_mem⟩, by simp⟩⟩

/-- The nontrivial domain `cuspidalRatSubring` is not integrally closed (`X` is integral over it
via `T^2 - X^2 = 0`, yet `X ∉ cuspidalRatSubring`). -/
theorem not_isIntegrallyClosed_cuspidalRatSubring : ¬ IsIntegrallyClosed cuspidalRatSubring := by
  intro hIC
  have hX2 : (Polynomial.X ^ 2 : ℚ[X]) ∈ cuspidalRatSubring := by
    change (Polynomial.X ^ 2 : ℚ[X]).coeff 1 = 0
    simp [Polynomial.coeff_X_pow]
  have hX3 : (Polynomial.X ^ 3 : ℚ[X]) ∈ cuspidalRatSubring := by
    change (Polynomial.X ^ 3 : ℚ[X]).coeff 1 = 0
    simp [Polynomial.coeff_X_pow]
  let x : FractionRing cuspidalRatSubring :=
    algebraMap cuspidalRatSubring (FractionRing cuspidalRatSubring) ⟨Polynomial.X ^ 3, hX3⟩ /
    algebraMap cuspidalRatSubring (FractionRing cuspidalRatSubring) ⟨Polynomial.X ^ 2, hX2⟩
  have hX2_ne : algebraMap cuspidalRatSubring (FractionRing cuspidalRatSubring)
      ⟨Polynomial.X ^ 2, hX2⟩ ≠ 0 :=
    mt ((injective_iff_map_eq_zero _).mp (IsFractionRing.injective _ _) _)
      (fun h0 ↦ by have := congrArg Subtype.val h0; simp at this)
  have hxsq : x ^ 2 = algebraMap cuspidalRatSubring (FractionRing cuspidalRatSubring)
      ⟨Polynomial.X ^ 2, hX2⟩ := by
    dsimp [x]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hX2_ne), ← map_pow, ← map_pow, ← map_mul]
    congr 1
    ext1
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
    ring
  have hxint : IsIntegral cuspidalRatSubring x :=
    ⟨Polynomial.X ^ 2 - Polynomial.C ⟨Polynomial.X ^ 2, hX2⟩,
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hxsq]⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hxint
  have hmul : y * ⟨Polynomial.X ^ 2, hX2⟩ = ⟨Polynomial.X ^ 3, hX3⟩ :=
    IsFractionRing.injective cuspidalRatSubring (FractionRing cuspidalRatSubring) <| by
      rw [map_mul, hy]
      exact div_mul_cancel₀ _ hX2_ne
  have hval : (y : ℚ[X]) * Polynomial.X ^ 2 = Polynomial.X ^ 3 := congrArg Subtype.val hmul
  have hyX : (y : ℚ[X]) = Polynomial.X :=
    mul_right_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) (by rw [hval, pow_succ'])
  have hy1 : (y : ℚ[X]).coeff 1 = 0 := y.2
  rw [hyX, Polynomial.coeff_X_one] at hy1
  exact one_ne_zero hy1

end Subring
