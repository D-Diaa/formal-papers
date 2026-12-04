module

public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.TwistCharacterAction
public import Mathlib.RingTheory.Multiplicity
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.Topology.Algebra.LinearTopology
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

/-!
# Weierstrass Twist Invariance and Twisted Cyclotomic Valuations

Building on the polynomial and formal power-series character-twist automorphisms constructed in
`PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.TwistCharacterAction` (Soulé 1999,
§1.2–1.3, Neukirch–Schmidt–Wingberg 2008, §5.3, §10.3, §11.1, Washington 1997, §7.1, §13.2), this
module establishes the Weierstrass invariance and $p$-adic valuation laws governing Iwasawa descent
under integer Tate twists:

1. **Modulo-`I` identity, distinguishedness, and Weierstrass invariance**: over any commutative
   ring `O` with `(u : O) - 1 ∈ I`, `twistPoly u i` and `monicTwistPoly u i` reduce modulo `I` to
   the identity on `(O ⧸ I)[X]`, preserving `Polynomial.IsDistinguishedAt I` on monic polynomials
   (including `Iwasawa.omegaPoly` and `Iwasawa.nuPoly`). When `O` is $I$-adically complete,
   `twistSeriesEquiv hu i` induces the identity on `(O ⧸ I)⟦X⟧`, transports formal Weierstrass
   factorizations (`isWeierstrassFactorizationAt_twistSeriesEquiv`), and preserves
   `PowerSeries.muInvariant` and `PowerSeries.lambdaInvariant` over complete discrete valuation
   rings.
2. **Exact $p$-adic Lifting-the-Exponent (LTE) valuations of twisted cyclotomic anchors**: for
   `u : ℤ_[p]ˣ` satisfying `(u : ℤ_[p]) - 1 = p ^ s * w` (`w : ℤ_[p]ˣ`) with `1 ≤ s` (`2 ≤ s` when
   `p = 2`), every nonzero twist `i : ℤ` and level `n : ℕ` satisfy
   `(u ^ (i * p ^ n) : ℤ_[p]) - 1 ≠ 0` with exact `PadicInt.valuation` and `multiplicity` equal to
   `s + padicValNat p i.natAbs + n` and quotient cardinality `p ^ (s + padicValNat p i.natAbs + n)`,
   while the twisted relative norm constant term `(twistPoly u i (nuPoly p ℤ_[p] m n)).eval 0`
   has exact valuation `n - m` for `m ≤ n`.
3. **Concrete $p$-adic witnesses and hypothesis sharpness**: explicit evaluations at `p = 3, u = 4`
   (`i = 2`, `i = -3`, and the degree-`2` Eisenstein polynomial `X ^ 2 + 3 * X + 3`), `p = 5, u = 6`
   (`i = 5`), and `p = 2, u = 5` (`s = 2, i = -6`), paired with sharpness counterexamples at
   `p = 2, u = -1` (`s = 1`, violating `2 ≤ s`) and `p = 3, u = -1` (`u - 1 ∉ (3)`, breaking
   distinguishedness).

## Main declarations

* `EtaleCohomology.TowerDescent.map_quotient_twistPoly`,
  `EtaleCohomology.TowerDescent.map_quotient_monicTwistPoly`,
  `EtaleCohomology.TowerDescent.isDistinguishedAt_monicTwistPoly_iff`,
  `EtaleCohomology.TowerDescent.map_quotient_twistSeriesEquiv`,
  `EtaleCohomology.TowerDescent.isWeierstrassFactorizationAt_twistSeriesEquiv`,
  `EtaleCohomology.TowerDescent.muInvariant_twistSeriesEquiv`,
  `EtaleCohomology.TowerDescent.lambdaInvariant_twistSeriesEquiv`: modulo-`I` identity,
  distinguishedness, Weierstrass factorization transport, and $(\mu, \lambda)$-invariance.
* `EtaleCohomology.TowerDescent.valuation_zpow_mul_prime_pow_sub_one`,
  `EtaleCohomology.TowerDescent.valuation_zpow_mul_prime_pow_sub_one_odd`,
  `EtaleCohomology.TowerDescent.valuation_zpow_mul_two_pow_sub_one`,
  `EtaleCohomology.TowerDescent.multiplicity_zpow_mul_prime_pow_sub_one`,
  `EtaleCohomology.TowerDescent.valuation_eval_zero_twistPoly_omegaPoly`,
  `EtaleCohomology.TowerDescent.natCard_quotient_span_eval_zero_twistPoly_omegaPoly`,
  `EtaleCohomology.TowerDescent.valuation_eval_zero_twistPoly_nuPoly`: exact $p$-adic LTE
  valuation, multiplicity, and quotient-cardinality theorems for twisted cyclotomic and relative
  norm anchors.
* `EtaleCohomology.TowerDescent.witness_padicThree_four_twist_two`,
  `EtaleCohomology.TowerDescent.witness_padicThree_four_twist_neg_three`,
  `EtaleCohomology.TowerDescent.witness_padicThree_eisenstein_deg_two`,
  `EtaleCohomology.TowerDescent.witness_padicFive_six_twist_five`,
  `EtaleCohomology.TowerDescent.witness_padicTwo_five_twist_neg_six`,
  `EtaleCohomology.TowerDescent.counterexample_dyadic_neg_one_even_twist`,
  `EtaleCohomology.TowerDescent.counterexample_nonprincipal_not_distinguished`: concrete
  non-vacuity witnesses and sharpness counterexamples.
-/

@[expose] public section

open IsLocalRing
open scoped Polynomial PowerSeries

namespace EtaleCohomology.TowerDescent

/-! ### 1. Modulo-`I` Identity, Distinguishedness, and Weierstrass Invariance -/

section WeierstrassStability

section PolynomialDistinguished

variable {R : Type*} [CommRing R] {I : Ideal R} {u : Rˣ}

/-- When `(u : R) - 1 ∈ I`, `twistPolyParam u i` reduces modulo `I` to `X`. -/
theorem map_quotient_twistPolyParam (hu : (u : R) - 1 ∈ I) (i : ℤ) :
    (twistPolyParam u i).map (Ideal.Quotient.mk I) = Polynomial.X := by
  have hi : Ideal.Quotient.mk I ((u ^ i : Rˣ) : R) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact zpow_sub_one_mem_of_sub_one_mem hu i
  rw [twistPolyParam_def, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hi,
    Polynomial.C_1, one_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
    add_sub_cancel_left]

/-- When `(u : R) - 1 ∈ I`, `twistPoly u i` induces the identity on `(R ⧸ I)[X]`. -/
theorem map_quotient_twistPoly (hu : (u : R) - 1 ∈ I) (i : ℤ) (P : R[X]) :
    (twistPoly u i P).map (Ideal.Quotient.mk I) = P.map (Ideal.Quotient.mk I) := by
  rw [twistPoly_def, Polynomial.map_comp, map_quotient_twistPolyParam hu i, Polynomial.comp_X]

/-- When `(u : R) - 1 ∈ I`, `monicTwistPoly u i` induces the identity on `(R ⧸ I)[X]`. -/
theorem map_quotient_monicTwistPoly (hu : (u : R) - 1 ∈ I) (i : ℤ) (P : R[X]) :
    (monicTwistPoly u i P).map (Ideal.Quotient.mk I) = P.map (Ideal.Quotient.mk I) := by
  have hi : Ideal.Quotient.mk I ((u ^ (-(i * (P.natDegree : ℤ))) : Rˣ) : R) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact zpow_sub_one_mem_of_sub_one_mem hu (-(i * (P.natDegree : ℤ)))
  rw [monicTwistPoly_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, hi, Polynomial.C_1, one_mul,
    map_quotient_twistPoly hu i P]

/-- If `(u : R) - 1 ∈ I` and `P` is distinguished at `I`, then `monicTwistPoly u i P` is
distinguished at `I` of the same degree `P.natDegree`. -/
theorem isDistinguishedAt_monicTwistPoly (hu : (u : R) - 1 ∈ I) (i : ℤ) {P : R[X]}
    (hP : P.IsDistinguishedAt I) :
    (monicTwistPoly u i P).IsDistinguishedAt I := by
  refine ⟨⟨fun {k} hk ↦ ?_⟩, monic_monicTwistPoly u i hP.monic⟩
  rw [natDegree_monicTwistPoly] at hk
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, map_quotient_monicTwistPoly hu i P,
    Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  exact hP.mem hk

/-- For a monic polynomial `P : R[X]` and `(u : R) - 1 ∈ I`, `monicTwistPoly u i P` is
distinguished at `I` if and only if `P` is distinguished at `I`. -/
theorem isDistinguishedAt_monicTwistPoly_iff (hu : (u : R) - 1 ∈ I) (i : ℤ) {P : R[X]}
    (hP : P.Monic) :
    (monicTwistPoly u i P).IsDistinguishedAt I ↔ P.IsDistinguishedAt I := by
  refine ⟨fun h ↦ ⟨⟨fun {k} hk ↦ ?_⟩, hP⟩, isDistinguishedAt_monicTwistPoly hu i⟩
  have hk' : k < (monicTwistPoly u i P).natDegree := by
    rwa [natDegree_monicTwistPoly]
  have hmem := h.mem hk'
  rwa [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map,
    map_quotient_monicTwistPoly hu i P, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
    at hmem

/-- When `(u : R) - 1 ∈ I` and `(p : R) ∈ I` (`p` prime), `monicTwistPoly u i (omegaPoly p R n)` is
distinguished at `I`. -/
theorem isDistinguishedAt_monicTwistPoly_omegaPoly (p : ℕ) [Fact p.Prime] (hu : (u : R) - 1 ∈ I)
    (hp : (p : R) ∈ I) (i : ℤ) (n : ℕ) :
    (monicTwistPoly u i (Iwasawa.omegaPoly p R n)).IsDistinguishedAt I :=
  isDistinguishedAt_monicTwistPoly hu i (Iwasawa.isDistinguishedAt_omegaPoly p hp n)

/-- When `(u : R) - 1 ∈ I` and `(p : R) ∈ I` (`p` prime), `monicTwistPoly u i (nuPoly p R m n)` is
distinguished at `I`. -/
theorem isDistinguishedAt_monicTwistPoly_nuPoly (p : ℕ) [Fact p.Prime] (hu : (u : R) - 1 ∈ I)
    (hp : (p : R) ∈ I) (i : ℤ) (m n : ℕ) :
    (monicTwistPoly u i (Iwasawa.nuPoly p R m n)).IsDistinguishedAt I :=
  isDistinguishedAt_monicTwistPoly hu i (Iwasawa.isDistinguishedAt_nuPoly p hp m n)

end PolynomialDistinguished

section PowerSeriesWeierstrass

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

/-- Over an $I$-adically complete commutative ring `O` with `(u : O) - 1 ∈ I`,
`twistSeriesEquiv hu i` induces the identity on `(O ⧸ I)⟦X⟧`. -/
theorem map_quotient_twistSeriesEquiv {O : Type*} [CommRing O] {I : Ideal O} [IsAdicComplete I O]
    {u : Oˣ} (hu : (u : O) - 1 ∈ I) (i : ℤ) (F : O⟦X⟧) :
    PowerSeries.map (Ideal.Quotient.mk I) (twistSeriesEquiv hu i F) =
      PowerSeries.map (Ideal.Quotient.mk I) F := by
  let : WithIdeal O := ⟨I⟩
  have hAdic : IsAdic I := rfl
  have : T2Space O := ((IsAdic.isAdicComplete_iff hAdic).mp inferInstance).2
  let : TopologicalSpace (O ⧸ I) := ⊥
  have : DiscreteTopology (O ⧸ I) := ⟨rfl⟩
  have hcont_mk : Continuous (Ideal.Quotient.mk I) := by
    rw [continuous_def]
    intro s _
    refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    have hsub : (fun y ↦ x + y) '' (I : Set O) ⊆ (Ideal.Quotient.mk I) ⁻¹' s := by
      rintro _ ⟨y, hy, rfl⟩
      have heq : Ideal.Quotient.mk I (x + y) = Ideal.Quotient.mk I x := by
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hy, add_zero]
      change Ideal.Quotient.mk I (x + y) ∈ s
      rw [heq]
      exact hx
    exact Filter.mem_of_superset ((IsAdic.hasBasis_nhds hAdic x).mem_of_mem (i := 1) trivial)
      (by simpa only [pow_one] using hsub)
  have hcont_map : Continuous (PowerSeries.map (Ideal.Quotient.mk I)) := by
    refine continuous_pi fun d ↦ ?_
    have hd : (fun G : O⟦X⟧ ↦ PowerSeries.map (Ideal.Quotient.mk I) G d) =
        Ideal.Quotient.mk I ∘ fun G : O⟦X⟧ ↦ G d := rfl
    rw [hd]
    exact hcont_mk.comp (continuous_apply d)
  have heq_fn :
      (PowerSeries.map (Ideal.Quotient.mk I)) ∘ (twistSeriesAlgHom hu i) =
        PowerSeries.map (Ideal.Quotient.mk I) := by
    refine (PowerSeries.WithPiTopology.denseRange_toPowerSeries O).equalizer
      (hcont_map.comp (continuous_twistSeriesAlgHom hu i)) hcont_map ?_
    funext P
    change PowerSeries.map (Ideal.Quotient.mk I) (twistSeriesAlgHom hu i (P : O⟦X⟧)) =
      PowerSeries.map (Ideal.Quotient.mk I) (P : O⟦X⟧)
    rw [twistSeriesAlgHom_coe_poly, ← Polynomial.polynomial_map_coe,
      ← Polynomial.polynomial_map_coe, map_quotient_twistPoly hu i P]
  rw [twistSeriesEquiv_apply]
  exact congrFun heq_fn F

/-- Over a complete local ring `(O, 𝔪)` and unit `u : Oˣ` with `(u : O) - 1 ∈ 𝔪`,
`twistSeriesEquiv hu i` preserves reduction modulo `𝔪` into `(ResidueField O)⟦X⟧`. -/
theorem map_residue_twistSeriesEquiv {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {u : Oˣ} (hu : (u : O) - 1 ∈ maximalIdeal O) (i : ℤ)
    (F : O⟦X⟧) :
    PowerSeries.map (IsLocalRing.residue O) (twistSeriesEquiv hu i F) =
      PowerSeries.map (IsLocalRing.residue O) F :=
  map_quotient_twistSeriesEquiv hu i F

/-- Over a complete local ring `(O, 𝔪)` with `(u : O) - 1 ∈ 𝔪`, `twistSeriesEquiv hu i` preserves
the formal Weierstrass degree `(F.map (residue O)).order`. -/
theorem order_map_residue_twistSeriesEquiv {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {u : Oˣ} (hu : (u : O) - 1 ∈ maximalIdeal O) (i : ℤ)
    (F : O⟦X⟧) :
    ((twistSeriesEquiv hu i F).map (IsLocalRing.residue O)).order =
      (F.map (IsLocalRing.residue O)).order := by
  rw [map_residue_twistSeriesEquiv hu i F]

/-- Over an $I$-adically complete ring `O` with `(u : O) - 1 ∈ I`, `twistSeriesEquiv hu i`
transports any Weierstrass factorization `F = P * h` at `I` to the Weierstrass factorization of
`twistSeriesEquiv hu i F` with distinguished polynomial `monicTwistPoly u i P` of the same degree
`P.natDegree`. -/
theorem isWeierstrassFactorizationAt_twistSeriesEquiv {O : Type*} [CommRing O] {I : Ideal O}
    [IsAdicComplete I O] {u : Oˣ} (hu : (u : O) - 1 ∈ I) (i : ℤ) {F h : O⟦X⟧} {P : O[X]}
    (H : F.IsWeierstrassFactorizationAt P h I) :
    (twistSeriesEquiv hu i F).IsWeierstrassFactorizationAt (monicTwistPoly u i P)
      (PowerSeries.C ((u ^ (i * (P.natDegree : ℤ)) : Oˣ) : O) * twistSeriesEquiv hu i h) I := by
  refine ⟨isDistinguishedAt_monicTwistPoly hu i H.isDistinguishedAt, ?_, ?_⟩
  · exact ((u ^ (i * (P.natDegree : ℤ)) : Oˣ).isUnit.map PowerSeries.C).mul
      (H.isUnit.map (twistSeriesEquiv hu i))
  · rw [H.eq_mul, map_mul, twistSeriesEquiv_coe_poly, ← mul_assoc]
    have hpoly :
        ((monicTwistPoly u i P : O[X]) : O⟦X⟧) *
            PowerSeries.C ((u ^ (i * (P.natDegree : ℤ)) : Oˣ) : O) =
          ((twistPoly u i P : O[X]) : O⟦X⟧) := by
      rw [mul_comm, ← Polynomial.coe_C, ← Polynomial.coe_mul, ← Polynomial.smul_eq_C_mul,
        smul_monicTwistPoly]
    rw [hpoly]

/-- Over a complete discrete valuation ring `O` with `(u : O) - 1 ∈ maximalIdeal O`,
`twistSeriesEquiv hu i` preserves the power-series Iwasawa $\mu$-invariant. -/
@[scoped simp]
theorem muInvariant_twistSeriesEquiv {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {u : Oˣ}
    (hu : (u : O) - 1 ∈ maximalIdeal O) (i : ℤ) (F : O⟦X⟧) :
    (twistSeriesEquiv hu i F).muInvariant = F.muInvariant := by
  rcases eq_or_ne F 0 with rfl | hF
  · rw [map_zero]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨m, G, hm, hG0, rfl⟩ := PowerSeries.exists_eq_C_pow_mul hϖ hF
    have hG_res : (twistSeriesEquiv hu i G).map (IsLocalRing.residue O) ≠ 0 := by
      rw [map_residue_twistSeriesEquiv hu i G]
      exact PowerSeries.muInvariant_eq_zero_iff.mp hG0
    have hG_mu : (twistSeriesEquiv hu i G).muInvariant = 0 :=
      PowerSeries.muInvariant_eq_zero_iff.mpr hG_res
    rw [map_mul, twistSeriesEquiv_C, PowerSeries.muInvariant_C_mul, hG_mu, add_zero, hm,
      hϖ.addVal_pow]

/-- Over a complete discrete valuation ring `O` with `(u : O) - 1 ∈ maximalIdeal O`,
`twistSeriesEquiv hu i` preserves the power-series Iwasawa $\lambda$-invariant. -/
@[scoped simp]
theorem lambdaInvariant_twistSeriesEquiv {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {u : Oˣ}
    (hu : (u : O) - 1 ∈ maximalIdeal O) (i : ℤ) (F : O⟦X⟧) :
    (twistSeriesEquiv hu i F).lambdaInvariant = F.lambdaInvariant := by
  rcases eq_or_ne F 0 with rfl | hF
  · rw [map_zero]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨m, G, _, hG0, rfl⟩ := PowerSeries.exists_eq_C_pow_mul hϖ hF
    have hϖm : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ.ne_zero
    have hG_mu : (twistSeriesEquiv hu i G).muInvariant = 0 := by
      rw [muInvariant_twistSeriesEquiv hu i G, hG0]
    have hord :
        (((twistSeriesEquiv hu i G).lambdaInvariant : ℕ) : ℕ∞) = (G.lambdaInvariant : ℕ∞) := by
      rw [← PowerSeries.order_map_residue_eq_lambdaInvariant hG_mu,
        map_residue_twistSeriesEquiv hu i G,
        PowerSeries.order_map_residue_eq_lambdaInvariant hG0]
    rw [map_mul, twistSeriesEquiv_C, PowerSeries.lambdaInvariant_C_mul hϖm,
      PowerSeries.lambdaInvariant_C_mul hϖm]
    exact ENat.natCast_inj.mp hord

/-- Preservation of `PowerSeries.muInvariant` on `ℤ_[p]⟦X⟧` under `padicTwistSeriesEquiv`. -/
@[scoped simp]
theorem muInvariant_padicTwistSeriesEquiv {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) (i : ℤ) (F : ℤ_[p]⟦X⟧) :
    (padicTwistSeriesEquiv hu i F).muInvariant = F.muInvariant := by
  rw [padicTwistSeriesEquiv_def, muInvariant_twistSeriesEquiv]

/-- Preservation of `PowerSeries.lambdaInvariant` on `ℤ_[p]⟦X⟧` under `padicTwistSeriesEquiv`. -/
@[scoped simp]
theorem lambdaInvariant_padicTwistSeriesEquiv {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) (i : ℤ) (F : ℤ_[p]⟦X⟧) :
    (padicTwistSeriesEquiv hu i F).lambdaInvariant = F.lambdaInvariant := by
  rw [padicTwistSeriesEquiv_def, lambdaInvariant_twistSeriesEquiv]

end PowerSeriesWeierstrass

end WeierstrassStability

/-! ### 2. Exact $p$-Adic Lifting the Exponent (LTE) for Twisted Cyclotomic Anchors -/

section PadicLTE

variable {p : ℕ} [hp : Fact p.Prime]

private lemma one_add_pow_sub_one_eq_mul_add_sq_mul {R : Type*} [CommRing R] (y : R) (m : ℕ) :
    ∃ z : R, (1 + y) ^ m - 1 = (m : R) * y + y ^ 2 * z := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(m : R) + z * (1 + y), ?_⟩
    have hstep : (1 + y) ^ (m + 1) - 1 = ((1 + y) ^ m - 1) * (1 + y) + y := by
      rw [pow_succ]
      ring
    rw [hstep, hz, Nat.cast_add, Nat.cast_one]
    ring

private lemma pow_coprime_exact_unitsPrincipal {f m : ℕ} (hf : 0 < f) (hm : ¬ p ∣ m)
    {v : ℤ_[p]ˣ} (hv : v ∈ TauCeti.unitsPrincipal p f)
    (hv' : v ∉ TauCeti.unitsPrincipal p (f + 1)) :
    v ^ m ∈ TauCeti.unitsPrincipal p f ∧ v ^ m ∉ TauCeti.unitsPrincipal p (f + 1) := by
  rw [TauCeti.mem_unitsPrincipal_iff] at hv hv' ⊢
  rw [TauCeti.mem_unitsPrincipal_iff]
  set y : ℤ_[p] := (v : ℤ_[p]) - 1
  have hy : (v : ℤ_[p]) = 1 + y := by
    simp [y]
  obtain ⟨z, hz⟩ := one_add_pow_sub_one_eq_mul_add_sq_mul y m
  have hval_pow : ((v ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (m : ℤ_[p]) * y + y ^ 2 * z := by
    rw [Units.val_pow_eq_pow_val, hy, hz]
  have hy2 : (p : ℤ_[p]) ^ (f + 1) ∣ y ^ 2 * z := by
    obtain ⟨q, hq⟩ := hv
    have h2f : f + 1 ≤ 2 * f := by omega
    have hdvd2f : (p : ℤ_[p]) ^ (2 * f) ∣ y ^ 2 * z := by
      refine ⟨q ^ 2 * z, ?_⟩
      rw [hq]
      ring
    exact (pow_dvd_pow (p : ℤ_[p]) h2f).trans hdvd2f
  refine ⟨?_, ?_⟩
  · rw [hval_pow]
    exact dvd_add (dvd_mul_of_dvd_right hv (m : ℤ_[p]))
      ((pow_dvd_pow (p : ℤ_[p]) (Nat.le_succ f)).trans hy2)
  · intro hmem
    rw [hval_pow] at hmem
    have hmy : (p : ℤ_[p]) ^ (f + 1) ∣ (m : ℤ_[p]) * y := (dvd_add_left hy2).mp hmem
    have hm_unit : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_natCast_iff.mpr hm
    exact hv' ((hm_unit.dvd_mul_left).mp hmy)

private lemma nat_eq_prime_pow_padicValNat_mul {k : ℕ} (hk : k ≠ 0) :
    k = p ^ padicValNat p k * ordCompl[p] k ∧ ¬ p ∣ ordCompl[p] k := by
  have hfact : k.factorization p = padicValNat p k := by
    rw [Nat.factorization_def k hp.out, Nat.padicValNat_def]
  have hprod := Nat.ordProj_mul_ordCompl_eq_self k p
  nth_rw 1 [hfact] at hprod
  exact ⟨hprod.symm, Nat.not_dvd_ordCompl hp.out hk⟩

/-- Equivalence between the unit-factorization `u - 1 = p ^ s * w` (`w : ℤ_[p]ˣ`) and exact
principal-unit level `u ∈ U^(s) \ U^(s + 1)`. -/
theorem exists_unit_sub_one_eq_pow_mul_iff_unitsPrincipal {u : ℤ_[p]ˣ} (s : ℕ) :
    (∃ w : ℤ_[p]ˣ, (u : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ s * (w : ℤ_[p])) ↔
      u ∈ TauCeti.unitsPrincipal p s ∧ u ∉ TauCeti.unitsPrincipal p (s + 1) := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨TauCeti.mem_unitsPrincipal_iff.mpr ⟨(w : ℤ_[p]), hw⟩, fun hmem ↦ ?_⟩
    rw [TauCeti.mem_unitsPrincipal_iff, hw, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero s hp0)] at hmem
    exact PadicInt.not_isUnit_iff_dvd.mpr hmem w.isUnit
  · rintro ⟨hs, hs'⟩
    rw [TauCeti.mem_unitsPrincipal_iff] at hs hs'
    obtain ⟨c, hc⟩ := hs
    have hc_unit : IsUnit c := by
      by_contra hnu
      obtain ⟨d, rfl⟩ := PadicInt.not_isUnit_iff_dvd.mp hnu
      apply hs'
      refine ⟨d, ?_⟩
      rw [hc, pow_succ]
      ring
    exact ⟨hc_unit.unit, by rw [IsUnit.unit_spec, hc]⟩

/-- For a `p`-adic unit `v : ℤ_[p]ˣ` of exact principal-unit level `f`, `(v : ℤ_[p]) - 1` is
nonzero of exact `PadicInt.valuation` equal to `f` and `multiplicity` equal to `f`. -/
theorem ne_zero_and_valuation_of_exact_unitsPrincipal {v : ℤ_[p]ˣ} {f : ℕ}
    (hv : v ∈ TauCeti.unitsPrincipal p f) (hv' : v ∉ TauCeti.unitsPrincipal p (f + 1)) :
    (v : ℤ_[p]) - 1 ≠ 0 ∧ ((v : ℤ_[p]) - 1).valuation = f ∧
      multiplicity (p : ℤ_[p]) ((v : ℤ_[p]) - 1) = f := by
  have hne : (v : ℤ_[p]) - 1 ≠ 0 := by
    intro h0
    apply hv'
    rw [TauCeti.mem_unitsPrincipal_iff, h0]
    exact dvd_zero _
  have hle : f ≤ ((v : ℤ_[p]) - 1).valuation := by
    rw [← PadicInt.mem_span_pow_iff_le_valuation _ hne, Ideal.mem_span_singleton]
    exact TauCeti.mem_unitsPrincipal_iff.mp hv
  have hnot_le : ¬ f + 1 ≤ ((v : ℤ_[p]) - 1).valuation := by
    rw [← PadicInt.mem_span_pow_iff_le_valuation _ hne, Ideal.mem_span_singleton]
    exact TauCeti.mem_unitsPrincipal_iff.not.mp hv'
  have hval : ((v : ℤ_[p]) - 1).valuation = f := by omega
  have hemult : emultiplicity (p : ℤ_[p]) ((v : ℤ_[p]) - 1) = (f : ℕ∞) :=
    emultiplicity_eq_coe.mpr ⟨TauCeti.mem_unitsPrincipal_iff.mp hv,
      TauCeti.mem_unitsPrincipal_iff.not.mp hv'⟩
  exact ⟨hne, hval, multiplicity_eq_of_emultiplicity_eq_some hemult⟩

/-- **Exact principal-unit level under integer Tate twists and $p$-power layers.** If `u : ℤ_[p]ˣ`
has exact level `s ≥ 1` (with `s ≥ 2` when `p = 2`), then for every `i : ℤ` with `i ≠ 0` and
every `n : ℕ`, `u ^ (i * p ^ n)` has exact level `s + padicValNat p i.natAbs + n`. -/
theorem zpow_mul_prime_pow_exact_unitsPrincipal {s : ℕ} (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s)
    {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p s)
    (hu' : u ∉ TauCeti.unitsPrincipal p (s + 1)) {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    u ^ (i * (p ^ n : ℤ)) ∈ TauCeti.unitsPrincipal p (s + padicValNat p i.natAbs + n) ∧
      u ^ (i * (p ^ n : ℤ)) ∉ TauCeti.unitsPrincipal p (s + padicValNat p i.natAbs + n + 1) := by
  have hk_ne : i.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hi
  obtain ⟨hfact, hm_ndvd⟩ := nat_eq_prime_pow_padicValNat_mul (p := p) hk_ne
  set a := padicValNat p i.natAbs
  set m := ordCompl[p] i.natAbs
  have hu1_in : u ^ p ^ (a + n) ∈ TauCeti.unitsPrincipal p (s + (a + n)) :=
    TauCeti.pow_pow_mem_unitsPrincipal hs hu (a + n)
  have hu1_out : u ^ p ^ (a + n) ∉ TauCeti.unitsPrincipal p (s + (a + n) + 1) :=
    TauCeti.pow_pow_notMem_unitsPrincipal hs hs2 hu hu' (a + n)
  have hexact_nat :
      (u ^ p ^ (a + n)) ^ m ∈ TauCeti.unitsPrincipal p (s + a + n) ∧
        (u ^ p ^ (a + n)) ^ m ∉ TauCeti.unitsPrincipal p (s + a + n + 1) := by
    have hassoc : s + (a + n) = s + a + n := by omega
    rw [hassoc] at hu1_in hu1_out
    exact pow_coprime_exact_unitsPrincipal (by omega : 0 < s + a + n) hm_ndvd hu1_in hu1_out
  have hpow_eq : u ^ (i.natAbs * p ^ n) = (u ^ p ^ (a + n)) ^ m := by
    have hexp_nat : i.natAbs * p ^ n = p ^ (a + n) * m := by
      calc i.natAbs * p ^ n = (p ^ a * m) * p ^ n := by rw [← hfact]
        _ = p ^ (a + n) * m := by
            rw [pow_add]
            ring
    rw [hexp_nat, pow_mul]
  rcases Int.natAbs_eq i with hi_pos | hi_neg
  · have hcast : i * (p ^ n : ℤ) = ((i.natAbs * p ^ n : ℕ) : ℤ) := by
      nth_rw 1 [hi_pos]
      push_cast
      rfl
    rw [hcast, zpow_natCast, hpow_eq]
    exact hexact_nat
  · have hcast : i * (p ^ n : ℤ) = -((i.natAbs * p ^ n : ℕ) : ℤ) := by
      nth_rw 1 [hi_neg]
      push_cast
      ring
    rw [hcast, zpow_neg, zpow_natCast, hpow_eq, Subgroup.inv_mem_iff, Subgroup.inv_mem_iff]
    exact hexact_nat

/-- **Unified $p$-adic Lifting-the-Exponent (LTE) theorem for twisted cyclotomic anchors.** Let
`u : ℤ_[p]ˣ` satisfy `(u : ℤ_[p]) - 1 = p ^ s * w` (`w : ℤ_[p]ˣ`) with `1 ≤ s` and `s ≥ 2` when
`p = 2`. For every `i : ℤ` (`i ≠ 0`) and `n : ℕ`, `(u ^ (i * p ^ n) : ℤ_[p]) - 1 ≠ 0` and its
`PadicInt.valuation` equals `s + padicValNat p i.natAbs + n`. -/
theorem valuation_zpow_mul_prime_pow_sub_one {s : ℕ} (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s)
    {u w : ℤ_[p]ˣ} (hu : (u : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ s * (w : ℤ_[p]))
    {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    ((u ^ (i * (p ^ n : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) - 1 ≠ 0 ∧
      (((u ^ (i * (p ^ n : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) - 1).valuation =
        s + padicValNat p i.natAbs + n := by
  obtain ⟨hu_in, hu_out⟩ := (exists_unit_sub_one_eq_pow_mul_iff_unitsPrincipal s).mp ⟨w, hu⟩
  obtain ⟨hin, hout⟩ := zpow_mul_prime_pow_exact_unitsPrincipal hs hs2 hu_in hu_out hi n
  obtain ⟨hne, hval, _⟩ := ne_zero_and_valuation_of_exact_unitsPrincipal hin hout
  exact ⟨hne, hval⟩

/-- **Exact `multiplicity` form of $p$-adic LTE for twisted cyclotomic anchors.** -/
theorem multiplicity_zpow_mul_prime_pow_sub_one {s : ℕ} (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s)
    {u w : ℤ_[p]ˣ} (hu : (u : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ s * (w : ℤ_[p]))
    {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    multiplicity (p : ℤ_[p]) (((u ^ (i * (p ^ n : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) - 1) =
      s + padicValNat p i.natAbs + n := by
  obtain ⟨hu_in, hu_out⟩ := (exists_unit_sub_one_eq_pow_mul_iff_unitsPrincipal s).mp ⟨w, hu⟩
  obtain ⟨hin, hout⟩ := zpow_mul_prime_pow_exact_unitsPrincipal hs hs2 hu_in hu_out hi n
  exact (ne_zero_and_valuation_of_exact_unitsPrincipal hin hout).2.2

/-- **Unit factorization of twisted cyclotomic anchors in `ℤ_[p]`.** Under the hypotheses of
`valuation_zpow_mul_prime_pow_sub_one`, there exists `w' : ℤ_[p]ˣ` with
`u ^ (i * p ^ n) - 1 = p ^ (s + padicValNat p i.natAbs + n) * w'`. -/
theorem exists_unit_zpow_mul_prime_pow_sub_one {s : ℕ} (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s)
    {u w : ℤ_[p]ˣ} (hu : (u : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ s * (w : ℤ_[p]))
    {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    ∃ w' : ℤ_[p]ˣ,
      ((u ^ (i * (p ^ n : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
        (p : ℤ_[p]) ^ (s + padicValNat p i.natAbs + n) * (w' : ℤ_[p]) := by
  obtain ⟨hu_in, hu_out⟩ := (exists_unit_sub_one_eq_pow_mul_iff_unitsPrincipal s).mp ⟨w, hu⟩
  exact (exists_unit_sub_one_eq_pow_mul_iff_unitsPrincipal
    (s + padicValNat p i.natAbs + n)).mpr
    (zpow_mul_prime_pow_exact_unitsPrincipal hs hs2 hu_in hu_out hi n)

/-- **Odd-prime $p$-adic LTE for twisted cyclotomic anchors (`p ≠ 2`, `1 ≤ s`).** -/
theorem valuation_zpow_mul_prime_pow_sub_one_odd (hp2 : p ≠ 2) {s : ℕ} (hs : 1 ≤ s)
    {u w : ℤ_[p]ˣ} (hu : (u : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ s * (w : ℤ_[p]))
    {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    ((u ^ (i * (p ^ n : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) - 1 ≠ 0 ∧
      (((u ^ (i * (p ^ n : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) - 1).valuation =
        s + padicValNat p i.natAbs + n :=
  valuation_zpow_mul_prime_pow_sub_one hs (fun h ↦ absurd h hp2) hu hi n

/-- **Dyadic $2$-adic LTE for twisted cyclotomic anchors (`p = 2`, `2 ≤ s`, i.e., `u ≡ 1 mod 4`).**
-/
theorem valuation_zpow_mul_two_pow_sub_one {s : ℕ} (hs : 2 ≤ s) {u w : ℤ_[2]ˣ}
    (hu : (u : ℤ_[2]) - 1 = (2 : ℤ_[2]) ^ s * (w : ℤ_[2])) {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    ((u ^ (i * (2 ^ n : ℤ)) : ℤ_[2]ˣ) : ℤ_[2]) - 1 ≠ 0 ∧
      (((u ^ (i * (2 ^ n : ℤ)) : ℤ_[2]ˣ) : ℤ_[2]) - 1).valuation =
        s + padicValNat 2 i.natAbs + n :=
  valuation_zpow_mul_prime_pow_sub_one (by omega : 1 ≤ s) (fun _ ↦ hs) hu hi n

/-- **Exact $p$-adic valuation of `(twistPoly u i (omegaPoly p ℤ_[p] n)).eval 0`.** -/
theorem valuation_eval_zero_twistPoly_omegaPoly {s : ℕ} (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s)
    {u w : ℤ_[p]ˣ} (hu : (u : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ s * (w : ℤ_[p]))
    {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    (twistPoly u i (Iwasawa.omegaPoly p ℤ_[p] n)).eval 0 ≠ 0 ∧
      ((twistPoly u i (Iwasawa.omegaPoly p ℤ_[p] n)).eval 0).valuation =
        s + padicValNat p i.natAbs + n := by
  rw [eval_zero_twistPoly_omegaPoly_eq_zpow]
  exact valuation_zpow_mul_prime_pow_sub_one hs hs2 hu hi n

/-- **Exact $p$-adic valuation of the constant coefficient of
`padicTwistSeriesEquiv hu₁ i (omegaSeries p ℤ_[p] n)`.** -/
theorem valuation_constantCoeff_padicTwistSeriesEquiv_omegaSeries {s : ℕ} (hs : 1 ≤ s)
    (hs2 : p = 2 → 2 ≤ s) {u w : ℤ_[p]ˣ}
    (hu : (u : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ s * (w : ℤ_[p]))
    (hu₁ : u ∈ TauCeti.unitsPrincipal p 1) {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    PowerSeries.constantCoeff (padicTwistSeriesEquiv hu₁ i (Iwasawa.omegaSeries p ℤ_[p] n)) ≠ 0 ∧
      (PowerSeries.constantCoeff
        (padicTwistSeriesEquiv hu₁ i (Iwasawa.omegaSeries p ℤ_[p] n))).valuation =
        s + padicValNat p i.natAbs + n := by
  rw [constantCoeff_padicTwistSeriesEquiv_omegaSeries, ← zpow_natCast (u ^ i) (p ^ n), ← zpow_mul,
    Nat.cast_pow]
  exact valuation_zpow_mul_prime_pow_sub_one hs hs2 hu hi n

/-- **Exact cardinality of the twisted cyclotomic anchor quotient**
`ℤ_[p] ⧸ ((twistPoly u i (omegaPoly p ℤ_[p] n)).eval 0)`. -/
theorem natCard_quotient_span_eval_zero_twistPoly_omegaPoly {s : ℕ} (hs : 1 ≤ s)
    (hs2 : p = 2 → 2 ≤ s) {u w : ℤ_[p]ˣ}
    (hu : (u : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ s * (w : ℤ_[p])) {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    Nat.card (ℤ_[p] ⧸ Ideal.span {(twistPoly u i (Iwasawa.omegaPoly p ℤ_[p] n)).eval 0}) =
      p ^ (s + padicValNat p i.natAbs + n) := by
  obtain ⟨hne, hval⟩ := valuation_eval_zero_twistPoly_omegaPoly hs hs2 hu hi n
  rw [PadicInt.natCard_quotient_span hne, hval]

/-- **Exact $p$-adic valuation of the twisted relative norm constant term**
`(twistPoly u i (nuPoly p ℤ_[p] m n)).eval 0`: for `m ≤ n` and `i ≠ 0`, it is nonzero of exact
valuation `n - m`, independent of `s` and `i`. -/
theorem valuation_eval_zero_twistPoly_nuPoly {s : ℕ} (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s)
    {u w : ℤ_[p]ˣ} (hu : (u : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ s * (w : ℤ_[p]))
    {i : ℤ} (hi : i ≠ 0) {m n : ℕ} (hmn : m ≤ n) :
    (twistPoly u i (Iwasawa.nuPoly p ℤ_[p] m n)).eval 0 ≠ 0 ∧
      ((twistPoly u i (Iwasawa.nuPoly p ℤ_[p] m n)).eval 0).valuation = n - m := by
  have htel := eval_zero_twistPoly_nuPoly_mul p u i hmn
  rw [← zpow_natCast (u ^ i) (p ^ m), ← zpow_mul, Nat.cast_pow,
    ← zpow_natCast (u ^ i) (p ^ n), ← zpow_mul, Nat.cast_pow] at htel
  obtain ⟨hne_m, hval_m⟩ := valuation_zpow_mul_prime_pow_sub_one hs hs2 hu hi m
  obtain ⟨hne_n, hval_n⟩ := valuation_zpow_mul_prime_pow_sub_one hs hs2 hu hi n
  have hne_nu : (twistPoly u i (Iwasawa.nuPoly p ℤ_[p] m n)).eval 0 ≠ 0 :=
    left_ne_zero_of_mul (htel.symm ▸ hne_n)
  refine ⟨hne_nu, ?_⟩
  have hadd := congrArg PadicInt.valuation htel
  rw [PadicInt.valuation_mul hne_nu hne_m, hval_m, hval_n] at hadd
  omega

/-- **Exact cardinality of the twisted relative norm quotient**
`ℤ_[p] ⧸ ((twistPoly u i (nuPoly p ℤ_[p] m n)).eval 0)` equals `p ^ (n - m)` for `m ≤ n`. -/
theorem natCard_quotient_span_eval_zero_twistPoly_nuPoly {s : ℕ} (hs : 1 ≤ s)
    (hs2 : p = 2 → 2 ≤ s) {u w : ℤ_[p]ˣ}
    (hu : (u : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ s * (w : ℤ_[p]))
    {i : ℤ} (hi : i ≠ 0) {m n : ℕ} (hmn : m ≤ n) :
    Nat.card (ℤ_[p] ⧸ Ideal.span {(twistPoly u i (Iwasawa.nuPoly p ℤ_[p] m n)).eval 0}) =
      p ^ (n - m) := by
  obtain ⟨hne, hval⟩ := valuation_eval_zero_twistPoly_nuPoly hs hs2 hu hi hmn
  rw [PadicInt.natCard_quotient_span hne, hval]

end PadicLTE

/-! ### 3. Concrete Non-Vacuity Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- **Concrete Witness 1a (`p = 3`, `u = 4`, twist `i = 2`).** Discharges all hypotheses of
`valuation_zpow_mul_prime_pow_sub_one_odd` and `multiplicity_zpow_mul_prime_pow_sub_one`, proving
`4 ^ (2 * 3 ^ n) - 1 ≠ 0` and exact `3`-adic valuation and multiplicity `1 + n` for all `n : ℕ`. -/
theorem witness_padicThree_four_twist_two (n : ℕ) :
    ((unitFourPadicThree ^ ((2 : ℤ) * (3 ^ n : ℤ)) : ℤ_[3]ˣ) : ℤ_[3]) - 1 ≠ 0 ∧
      (((unitFourPadicThree ^ ((2 : ℤ) * (3 ^ n : ℤ)) : ℤ_[3]ˣ) : ℤ_[3]) - 1).valuation =
        1 + n ∧
      multiplicity (3 : ℤ_[3])
          (((unitFourPadicThree ^ ((2 : ℤ) * (3 ^ n : ℤ)) : ℤ_[3]ˣ) : ℤ_[3]) - 1) =
        1 + n ∧
      ((twistPoly unitFourPadicThree 2 (Iwasawa.omegaPoly 3 ℤ_[3] n)).eval 0).valuation =
        1 + n := by
  have hp2 : (3 : ℕ) ≠ 2 := by decide
  have hi : (2 : ℤ) ≠ 0 := by decide
  have hv2 : padicValNat 3 (2 : ℤ).natAbs = 0 := by
    change padicValNat 3 2 = 0
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (by decide)
  obtain ⟨hne, hval⟩ :=
    valuation_zpow_mul_prime_pow_sub_one_odd hp2 le_rfl unitFourPadicThree_sub_one hi n
  have hmult := multiplicity_zpow_mul_prime_pow_sub_one le_rfl (fun h ↦ absurd h hp2)
    unitFourPadicThree_sub_one hi n
  obtain ⟨_, hval_om⟩ := valuation_eval_zero_twistPoly_omegaPoly le_rfl (fun h ↦ absurd h hp2)
    unitFourPadicThree_sub_one hi n
  rw [hv2, add_zero] at hval hmult hval_om
  exact ⟨hne, hval, hmult, hval_om⟩

/-- **Concrete Witness 1b (`p = 3`, `u = 4`, negative twist `i = -3`).** Proves
`4 ^ (-3 * 3 ^ n) - 1 ≠ 0` and exact `3`-adic valuation and multiplicity `2 + n` for all `n : ℕ`.
-/
theorem witness_padicThree_four_twist_neg_three (n : ℕ) :
    ((unitFourPadicThree ^ ((-3 : ℤ) * (3 ^ n : ℤ)) : ℤ_[3]ˣ) : ℤ_[3]) - 1 ≠ 0 ∧
      (((unitFourPadicThree ^ ((-3 : ℤ) * (3 ^ n : ℤ)) : ℤ_[3]ˣ) : ℤ_[3]) - 1).valuation =
        2 + n ∧
      multiplicity (3 : ℤ_[3])
          (((unitFourPadicThree ^ ((-3 : ℤ) * (3 ^ n : ℤ)) : ℤ_[3]ˣ) : ℤ_[3]) - 1) =
        2 + n ∧
      ((twistPoly unitFourPadicThree (-3) (Iwasawa.omegaPoly 3 ℤ_[3] n)).eval 0).valuation =
        2 + n := by
  have hp2 : (3 : ℕ) ≠ 2 := by decide
  have hi : (-3 : ℤ) ≠ 0 := by decide
  have hv3 : padicValNat 3 (-3 : ℤ).natAbs = 1 := by
    change padicValNat 3 3 = 1
    rw [Nat.padicValNat_def]
    exact Nat.multiplicity_self (by decide)
  obtain ⟨hne, hval⟩ :=
    valuation_zpow_mul_prime_pow_sub_one_odd hp2 le_rfl unitFourPadicThree_sub_one hi n
  have hmult := multiplicity_zpow_mul_prime_pow_sub_one le_rfl (fun h ↦ absurd h hp2)
    unitFourPadicThree_sub_one hi n
  obtain ⟨_, hval_om⟩ := valuation_eval_zero_twistPoly_omegaPoly le_rfl (fun h ↦ absurd h hp2)
    unitFourPadicThree_sub_one hi n
  rw [hv3] at hval hmult hval_om
  exact ⟨hne, hval, hmult, hval_om⟩

/-- **Concrete Witness 2a (`p = 3`, `u = 4`, degree-`2` Eisenstein polynomial).** Proves that for
`E = X ^ 2 + 3 * X + 3 : ℤ_[3][X]`, `monicTwistPoly unitFourPadicThree 1 E` is distinguished at
`maximalIdeal ℤ_[3]` of exact degree `2`, and `padicTwistSeriesEquiv` preserves
`lambdaInvariant = 2` and `muInvariant = 0`. -/
theorem witness_padicThree_eisenstein_deg_two :
    (monicTwistPoly unitFourPadicThree 1
        (Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : ℤ_[3][X])).IsDistinguishedAt
        (maximalIdeal ℤ_[3]) ∧
      (monicTwistPoly unitFourPadicThree 1
        (Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : ℤ_[3][X])).natDegree = 2 ∧
      (padicTwistSeriesEquiv unitFourPadicThree_mem_unitsPrincipal 1
        ((Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : ℤ_[3][X]) : ℤ_[3]⟦X⟧)).muInvariant = 0 ∧
      (padicTwistSeriesEquiv unitFourPadicThree_mem_unitsPrincipal 1
        ((Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : ℤ_[3][X]) : ℤ_[3]⟦X⟧)).lambdaInvariant = 2 := by
  have hE_eq :
      (Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : ℤ_[3][X]) = Iwasawa.nuPoly 3 ℤ_[3] 0 1 := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℤ_[3])) Iwasawa.nuPoly_three_zero_one
    rw [Iwasawa.map_nuPoly] at hmap
    simpa using hmap.symm
  have h3_mem : ((3 : ℕ) : ℤ_[3]) ∈ maximalIdeal ℤ_[3] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self ((3 : ℕ) : ℤ_[3])
  have hu_mem : (unitFourPadicThree : ℤ_[3]) - 1 ∈ maximalIdeal ℤ_[3] :=
    sub_one_mem_maximalIdeal_of_mem_unitsPrincipal unitFourPadicThree_mem_unitsPrincipal
  have hdist_E : (Iwasawa.nuPoly 3 ℤ_[3] 0 1).IsDistinguishedAt (maximalIdeal ℤ_[3]) :=
    Iwasawa.isDistinguishedAt_nuPoly 3 h3_mem 0 1
  have hdeg_E : (Iwasawa.nuPoly 3 ℤ_[3] 0 1).natDegree = 2 := by
    rw [Iwasawa.natDegree_nuPoly 3 ℤ_[3] (Nat.zero_le 1)]
    norm_num
  have hW_E : ((Iwasawa.nuPoly 3 ℤ_[3] 0 1 : ℤ_[3][X]) : ℤ_[3]⟦X⟧).IsWeierstrassFactorization
      (Iwasawa.nuPoly 3 ℤ_[3] 0 1) 1 :=
    ⟨hdist_E, isUnit_one, (mul_one _).symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hE_eq]
    exact isDistinguishedAt_monicTwistPoly hu_mem 1 hdist_E
  · rw [natDegree_monicTwistPoly, hE_eq, hdeg_E]
  · rw [muInvariant_padicTwistSeriesEquiv, hE_eq, hW_E.muInvariant_eq_zero]
  · rw [lambdaInvariant_padicTwistSeriesEquiv, hE_eq, ← hW_E.natDegree_eq_lambdaInvariant, hdeg_E]

/-- **Concrete Witness 2b (`p = 5`, `u = 6`, twist `i = 5`).** Constructs `u = 6 ∈ ℤ_[5]ˣ` and
proves `6 ^ (5 * 5 ^ n) - 1 ≠ 0` with exact `5`-adic valuation `2 + n` for every `n : ℕ`. -/
theorem witness_padicFive_six_twist_five (n : ℕ) :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ u : ℤ_[5]ˣ, (u : ℤ_[5]) = 6 ∧
      ((u ^ ((5 : ℤ) * (5 ^ n : ℤ)) : ℤ_[5]ˣ) : ℤ_[5]) - 1 ≠ 0 ∧
      (((u ^ ((5 : ℤ) * (5 ^ n : ℤ)) : ℤ_[5]ˣ) : ℤ_[5]) - 1).valuation = 2 + n ∧
      ((twistPoly u 5 (Iwasawa.omegaPoly 5 ℤ_[5] n)).eval 0).valuation = 2 + n := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let u5 : ℤ_[5]ˣ :=
    (TauCeti.unitsPrincipalMk (p := 5) (f := 1) one_ne_zero (v := 6) ⟨1, by norm_num⟩).1
  have hu5_coe : (u5 : ℤ_[5]) = 6 :=
    TauCeti.coe_unitsPrincipalMk (p := 5) (f := 1) one_ne_zero (v := 6) ⟨1, by norm_num⟩
  have hu5_sub : (u5 : ℤ_[5]) - 1 = (5 : ℤ_[5]) ^ 1 * ((1 : ℤ_[5]ˣ) : ℤ_[5]) := by
    rw [hu5_coe, Units.val_one]
    norm_num
  have hp2 : (5 : ℕ) ≠ 2 := by decide
  have hi : (5 : ℤ) ≠ 0 := by decide
  have hv5 : padicValNat 5 (5 : ℤ).natAbs = 1 := by
    change padicValNat 5 5 = 1
    rw [Nat.padicValNat_def]
    exact Nat.multiplicity_self (by decide)
  obtain ⟨hne, hval⟩ :=
    valuation_zpow_mul_prime_pow_sub_one_odd hp2 le_rfl hu5_sub hi n
  obtain ⟨_, hval_om⟩ := valuation_eval_zero_twistPoly_omegaPoly le_rfl (fun h ↦ absurd h hp2)
    hu5_sub hi n
  rw [hv5] at hval hval_om
  exact ⟨u5, hu5_coe, hne, hval, hval_om⟩

/-- **Concrete Witness 2c (`p = 2`, `u = 5`, `s = 2`, twist `i = -6`).** Proves
`5 ^ (-6 * 2 ^ n) - 1 ≠ 0` and exact `2`-adic valuation `3 + n` for every `n : ℕ`. -/
theorem witness_padicTwo_five_twist_neg_six (n : ℕ) :
    ((unitFivePadicTwo ^ ((-6 : ℤ) * (2 ^ n : ℤ)) : ℤ_[2]ˣ) : ℤ_[2]) - 1 ≠ 0 ∧
      (((unitFivePadicTwo ^ ((-6 : ℤ) * (2 ^ n : ℤ)) : ℤ_[2]ˣ) : ℤ_[2]) - 1).valuation =
        3 + n ∧
      ((twistPoly unitFivePadicTwo (-6) (Iwasawa.omegaPoly 2 ℤ_[2] n)).eval 0).valuation =
        3 + n := by
  have hi : (-6 : ℤ) ≠ 0 := by decide
  have hv6 : padicValNat 2 (-6 : ℤ).natAbs = 1 := by
    change padicValNat 2 (2 * 3) = 1
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (by decide) (by decide),
      Nat.multiplicity_self (by decide), multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  obtain ⟨hne, hval⟩ := valuation_zpow_mul_two_pow_sub_one le_rfl unitFivePadicTwo_sub_one hi n
  obtain ⟨_, hval_om⟩ := valuation_eval_zero_twistPoly_omegaPoly (by decide) (fun _ ↦ le_rfl)
    unitFivePadicTwo_sub_one hi n
  rw [hv6] at hval hval_om
  exact ⟨hne, hval, hval_om⟩

/-- **Sharpness Counterexample (a): Dyadic level `s = 1` failure (`p = 2`, `u = -1`).** In
`ℤ_[2]ˣ`, `-1` has exact principal-unit level `s = 1` (violating `2 ≤ s`), and for twist `i = 2`
the anchor `((-1) ^ (2 * 2 ^ n) : ℤ_[2]) - 1` vanishes for every `n : ℕ`. -/
theorem counterexample_dyadic_neg_one_even_twist (n : ℕ) :
    (-1 : ℤ_[2]ˣ) ∈ TauCeti.unitsPrincipal 2 1 ∧
      (-1 : ℤ_[2]ˣ) ∉ TauCeti.unitsPrincipal 2 2 ∧
      (((-1 : ℤ_[2]ˣ) ^ ((2 : ℤ) * (2 ^ n : ℤ)) : ℤ_[2]ˣ) : ℤ_[2]) - 1 = 0 ∧
      (twistPoly (-1 : ℤ_[2]ˣ) 2 (Iwasawa.omegaPoly 2 ℤ_[2] n)).eval 0 = 0 := by
  have hmem1 : (-1 : ℤ_[2]ˣ) ∈ TauCeti.unitsPrincipal 2 1 :=
    TauCeti.neg_one_mem_unitsPrincipal_two_iff.mpr le_rfl
  have hnot2 : (-1 : ℤ_[2]ˣ) ∉ TauCeti.unitsPrincipal 2 2 :=
    TauCeti.neg_one_mem_unitsPrincipal_two_iff.not.mpr (by decide)
  have hpow : (-1 : ℤ_[2]ˣ) ^ ((2 : ℤ) * (2 ^ n : ℤ)) = 1 := by
    rw [zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
  have hval0 : (((-1 : ℤ_[2]ˣ) ^ ((2 : ℤ) * (2 ^ n : ℤ)) : ℤ_[2]ˣ) : ℤ_[2]) - 1 = 0 := by
    rw [hpow, Units.val_one, sub_self]
  refine ⟨hmem1, hnot2, hval0, ?_⟩
  rw [eval_zero_twistPoly_omegaPoly_eq_zpow]
  simpa [Nat.cast_pow] using hval0

/-- **Sharpness Counterexample (b): Non-principal unit failure of distinguishedness.** At `p = 3`
and `u = -1 ∈ ℤ_[3]ˣ` (`u - 1 = -2 ∉ maximalIdeal ℤ_[3]`), `X` is distinguished at
`maximalIdeal ℤ_[3]`, whereas `monicTwistPoly (-1) 1 X = X + 2` is not distinguished at
`maximalIdeal ℤ_[3]`. -/
theorem counterexample_nonprincipal_not_distinguished :
    ((-1 : ℤ_[3]ˣ) : ℤ_[3]) - 1 ∉ maximalIdeal ℤ_[3] ∧
      (Polynomial.X : ℤ_[3][X]).IsDistinguishedAt (maximalIdeal ℤ_[3]) ∧
      monicTwistPoly (-1 : ℤ_[3]ˣ) 1 (Polynomial.X : ℤ_[3][X]) = Polynomial.X + 2 ∧
      ¬ (monicTwistPoly (-1 : ℤ_[3]ˣ) 1 (Polynomial.X : ℤ_[3][X])).IsDistinguishedAt
          (maximalIdeal ℤ_[3]) := by
  have hnot_mem : ((-1 : ℤ_[3]ˣ) : ℤ_[3]) - 1 ∉ maximalIdeal ℤ_[3] := by
    rw [Units.val_neg, Units.val_one, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    have h2 : (-1 : ℤ_[3]) - 1 = ((-2 : ℤ) : ℤ_[3]) := by norm_num
    rw [h2, ← pow_one ((3 : ℕ) : ℤ_[3]), PadicInt.pow_p_dvd_int_iff]
    norm_num
  have h3_mem : ((3 : ℕ) : ℤ_[3]) ∈ maximalIdeal ℤ_[3] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self ((3 : ℕ) : ℤ_[3])
  have hX_dist : (Polynomial.X : ℤ_[3][X]).IsDistinguishedAt (maximalIdeal ℤ_[3]) := by
    rw [← Iwasawa.omegaPoly_zero 3 ℤ_[3]]
    exact Iwasawa.isDistinguishedAt_omegaPoly 3 h3_mem 0
  have hmonic_eq :
      monicTwistPoly (-1 : ℤ_[3]ˣ) 1 (Polynomial.X : ℤ_[3][X]) = Polynomial.X + 2 := by
    nth_rw 1 [← Iwasawa.omegaPoly_zero 3 ℤ_[3]]
    rw [monicTwistPoly_omegaPoly_zero, zpow_neg_one, inv_neg, inv_one, Units.val_neg,
      Units.val_one, sub_neg_eq_add, Polynomial.C_add, Polynomial.C_1]
    ring
  refine ⟨hnot_mem, hX_dist, hmonic_eq, fun hdist ↦ ?_⟩
  rw [hmonic_eq] at hdist
  have hdeg : (Polynomial.X + 2 : ℤ_[3][X]).natDegree = 1 := by
    simpa [Polynomial.C_ofNat] using Polynomial.natDegree_X_add_C (2 : ℤ_[3])
  have hc0 : (Polynomial.X + 2 : ℤ_[3][X]).coeff 0 ∈ maximalIdeal ℤ_[3] :=
    hdist.mem (by omega : 0 < (Polynomial.X + 2 : ℤ_[3][X]).natDegree)
  have hc0_eq : (Polynomial.X + 2 : ℤ_[3][X]).coeff 0 = ((2 : ℕ) : ℤ_[3]) := by
    simp
  rw [hc0_eq, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    ← pow_one ((3 : ℕ) : ℤ_[3]), PadicInt.pow_p_dvd_natCast_iff] at hc0
  norm_num at hc0

end WitnessesAndSharpness

end EtaleCohomology.TowerDescent

end
