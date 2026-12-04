module

public import PaperLib.NumberTheory.ShimuraVariety.PelStratification.PolarizedDieudonne
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.DividedPowers.RatAlgebra
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Nakayama

/-!
# Messing's Universal Vector Extension and Grothendieck-Messing Crystalline Filtrations

This module develops the algebraic core of W. Messing's crystalline Dieudonne theory for
Barsotti-Tate ($p$-divisible) groups over divided-power (PD) thickenings (Messing 1972,
Chapters IV-V). Starting from divided-power thickenings $S \twoheadrightarrow S_0$ with
PD-nilpotent ideal $(I, \gamma)$, we prove characteristic-$p$ divided-power Frobenius factoring,
construct universal vector extensions $0 \to \omega_{G^\vee} \to \mathrm{Lie}(E(G)) \to
\mathrm{Lie}(G) \to 0$ and their pushout classification, and establish the Grothendieck-Messing
bijection identifying direct-summand admissible Hodge filtrations $\mathrm{Fil}^1 \subset
\mathbb{D}(G_0)(S)$ lifting $\ker(V_0)$ with $I$-valued tangent operators via linear graphs.

## Main declarations

- `NumberTheory.ShimuraVarieties.DividedPowerThickening`,
  `NumberTheory.ShimuraVarieties.IsExactPDThickening`,
  `NumberTheory.ShimuraVarieties.IsPDNilpotent`,
  `NumberTheory.ShimuraVarieties.IsNilpotentPDThickening`,
  `NumberTheory.ShimuraVarieties.pdCharPFrobLift`: divided-power thickenings, PD-nilpotence,
  Jacobson-radical inclusion, and canonical characteristic-$p$ Frobenius lifting.
- `NumberTheory.ShimuraVarieties.UniversalVectorExtension`,
  `NumberTheory.ShimuraVarieties.IsExactUniversalExtension`,
  `NumberTheory.ShimuraVarieties.UniversalVectorExtension.ofGraph`,
  `NumberTheory.ShimuraVarieties.existsUnique_extensionLift_of_section`: Lie-algebra exact
  sequences of universal vector extensions and their universal classification property.
- `NumberTheory.ShimuraVarieties.CrystallineDieudonneLift`,
  `NumberTheory.ShimuraVarieties.IsExactCrystallineLift`,
  `NumberTheory.ShimuraVarieties.IsAdmissibleFiltration`,
  `NumberTheory.ShimuraVarieties.idealTangentSubmodule`,
  `NumberTheory.ShimuraVarieties.grothendieckMessingEquiv`,
  `NumberTheory.ShimuraVarieties.map_graph_le_graph_iff`: crystalline Dieudonne reductions,
  Grothendieck-Messing admissible-filtration equivalence, and homomorphism lifting criteria.
- `NumberTheory.ShimuraVarieties.zmodTwentyFivePDThickening`,
  `NumberTheory.ShimuraVarieties.zmodFortyNinePDThickening`,
  `NumberTheory.ShimuraVarieties.rankTwoProdPDThickening`,
  `NumberTheory.ShimuraVarieties.rankThreeProdPDThickening`,
  `NumberTheory.ShimuraVarieties.rankTwoCoordPDHom`,
  `NumberTheory.ShimuraVarieties.rankThreeCoordPDHom`,
  `NumberTheory.ShimuraVarieties.rankTwoUniversalExtension`,
  `NumberTheory.ShimuraVarieties.rankThreeUniversalExtension`,
  `NumberTheory.ShimuraVarieties.rankTwoCrystallineLift`,
  `NumberTheory.ShimuraVarieties.rankThreeCrystallineLift`: closed general-rank ($g = 2, 3$)
  ground realizations and sharpness counterexamples.

## References

- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups: with Applications to
  Abelian Schemes*, Lecture Notes in Math. 264, Springer, Ch. IV-V and Appendix.
- N. M. Katz (1981), *Serre-Tate local moduli*, in *Algebraic Surfaces (Orsay, 1976-78)*,
  Lecture Notes in Math. 868, Springer, 138-202, Sec. 3-4.
-/

@[expose] public section

namespace NumberTheory.ShimuraVarieties

/-! ### 1. Divided-power thickenings, PD-nilpotence, and Frobenius factoring -/

section DividedPowerThickenings

/-- A divided-power thickening of a commutative ring `S₀` by `S` consists of a reduction ring
homomorphism `proj : S →+* S₀`, an ideal `pdIdeal : Ideal S`, and a divided-power structure
`dpowStruct : DividedPowers pdIdeal`. -/
structure DividedPowerThickening (S S₀ : Type*) [CommRing S] [CommRing S₀] where
  /-- The reduction ring homomorphism `S →+* S₀`. -/
  proj : S →+* S₀
  /-- The divided-power thickening ideal `I ⊆ S`. -/
  pdIdeal : Ideal S
  /-- The divided-power operations `γ_n : S → S` supported on `pdIdeal`. -/
  dpowStruct : DividedPowers pdIdeal
/-- Predicate asserting that `T : DividedPowerThickening S S₀` is an exact thickening, meaning
`T.proj` is surjective with kernel equal to `T.pdIdeal`. -/
def IsExactPDThickening {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) : Prop :=
  Function.Surjective T.proj ∧ T.pdIdeal = RingHom.ker T.proj
/-- Definitional unfolding of `IsExactPDThickening`. -/
theorem isExactPDThickening_def {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) :
    IsExactPDThickening T = (Function.Surjective T.proj ∧ T.pdIdeal = RingHom.ker T.proj) := rfl
/-- Characterization of `IsExactPDThickening` by surjectivity and kernel identification. -/
@[scoped simp]
theorem isExactPDThickening_iff {S S₀ : Type*} [CommRing S] [CommRing S₀]
    {T : DividedPowerThickening S S₀} :
    IsExactPDThickening T ↔ Function.Surjective T.proj ∧ T.pdIdeal = RingHom.ker T.proj :=
  Iff.rfl
/-- Berthelot-Messing PD-nilpotence of index `N ≥ 1` on `(I, hI)`: all divided powers of degree
`n ≥ N` vanish on `I`, and all pairwise divided-power products of total degree `i + j ≥ N`
vanish on `I`. -/
def IsPDNilpotent {S : Type*} [CommRing S] {I : Ideal S}
    (hI : DividedPowers I) (N : ℕ) : Prop :=
  1 ≤ N ∧
    (∀ x ∈ I, ∀ n : ℕ, N ≤ n → hI.dpow n x = 0) ∧
    (∀ x ∈ I, ∀ y ∈ I, ∀ i j : ℕ, N ≤ i + j → hI.dpow i x * hI.dpow j y = 0)
/-- Definitional unfolding of `IsPDNilpotent`. -/
theorem isPDNilpotent_def {S : Type*} [CommRing S] {I : Ideal S}
    (hI : DividedPowers I) (N : ℕ) :
    IsPDNilpotent hI N =
      (1 ≤ N ∧
        (∀ x ∈ I, ∀ n : ℕ, N ≤ n → hI.dpow n x = 0) ∧
        (∀ x ∈ I, ∀ y ∈ I, ∀ i j : ℕ, N ≤ i + j → hI.dpow i x * hI.dpow j y = 0)) := rfl
/-- Simp characterization of `IsPDNilpotent`. -/
@[scoped simp]
theorem isPDNilpotent_iff {S : Type*} [CommRing S] {I : Ideal S}
    {hI : DividedPowers I} {N : ℕ} :
    IsPDNilpotent hI N ↔
      1 ≤ N ∧
        (∀ x ∈ I, ∀ n : ℕ, N ≤ n → hI.dpow n x = 0) ∧
        (∀ x ∈ I, ∀ y ∈ I, ∀ i j : ℕ, N ≤ i + j → hI.dpow i x * hI.dpow j y = 0) :=
  Iff.rfl
/-- Predicate asserting that `T` is an exact PD-nilpotent thickening of index `N` over a base ring
`S₀` killed by `p`. -/
def IsNilpotentPDThickening (p N : ℕ) {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) : Prop :=
  IsExactPDThickening T ∧ IsPDNilpotent T.dpowStruct N ∧ (p : S₀) = 0
/-- Definitional unfolding of `IsNilpotentPDThickening`. -/
theorem isNilpotentPDThickening_def (p N : ℕ) {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) :
    IsNilpotentPDThickening p N T =
      (IsExactPDThickening T ∧ IsPDNilpotent T.dpowStruct N ∧ (p : S₀) = 0) := rfl
/-- Simp characterization of `IsNilpotentPDThickening`. -/
@[scoped simp]
theorem isNilpotentPDThickening_iff {p N : ℕ} {S S₀ : Type*} [CommRing S] [CommRing S₀]
    {T : DividedPowerThickening S S₀} :
    IsNilpotentPDThickening p N T ↔
      IsExactPDThickening T ∧ IsPDNilpotent T.dpowStruct N ∧ (p : S₀) = 0 :=
  Iff.rfl
/-- Every element of a PD-nilpotent ideal of index `N` has vanishing `n`-th ordinary power for all
`n ≥ N`. -/
theorem pow_eq_zero_of_isPDNilpotent {S : Type*} [CommRing S] {I : Ideal S}
    {hI : DividedPowers I} {N : ℕ} (hN : IsPDNilpotent hI N) {x : S} (hx : x ∈ I)
    {n : ℕ} (hn : N ≤ n) : x ^ n = 0 := by
  rw [← hI.factorial_mul_dpow_eq_pow hx, hN.2.1 x hx n hn, mul_zero]
/-- Every PD-nilpotent ideal is contained in the Jacobson radical `Ring.jacobson S`. -/
theorem le_jacobson_of_isPDNilpotent {S : Type*} [CommRing S] {I : Ideal S}
    {hI : DividedPowers I} {N : ℕ} (hN : IsPDNilpotent hI N) :
    I ≤ Ring.jacobson S := by
  intro x hx
  rw [Ring.mem_jacobson_iff]
  intro y
  have hnil : IsNilpotent (x * y) :=
    ⟨N, pow_eq_zero_of_isPDNilpotent hN (I.mul_mem_right y hx) le_rfl⟩
  exact hnil.isUnit_add_one
/-- In a nilpotent PD thickening of a characteristic-`p` base `S₀`, `(p : S)` belongs to
`T.pdIdeal`. -/
theorem natCast_mem_pdIdeal_of_nilpotentPDThickening {p N : ℕ} {S S₀ : Type*}
    [CommRing S] [CommRing S₀] {T : DividedPowerThickening S S₀}
    (hT : IsNilpotentPDThickening p N T) : (p : S) ∈ T.pdIdeal := by
  rw [hT.1.2, RingHom.mem_ker, map_natCast, hT.2.2]
/-- In a nilpotent PD thickening of index `N` over a characteristic-`p` base `S₀`, `(p : S) ^ N`
vanishes in `S`. -/
theorem natCast_pow_eq_zero_of_nilpotentPDThickening {p N : ℕ} {S S₀ : Type*}
    [CommRing S] [CommRing S₀] {T : DividedPowerThickening S S₀}
    (hT : IsNilpotentPDThickening p N T) : (p : S) ^ N = 0 :=
  pow_eq_zero_of_isPDNilpotent hT.2.1 (natCast_mem_pdIdeal_of_nilpotentPDThickening hT) le_rfl
/-- Any ideal `I` with `I ^ n = 0` (`1 ≤ n`) and `(n - 1)!` invertible carries a PD-nilpotent
divided-power structure of index `n`. -/
theorem isPDNilpotent_ofInvertibleFactorial {S : Type*} [CommRing S] {I : Ideal S}
    {n : ℕ} (hn1 : 1 ≤ n) (hn_fac : IsUnit ((n - 1).factorial : S)) (hnI : I ^ n = 0)
    [DecidablePred (fun x ↦ x ∈ I)] :
    IsPDNilpotent (DividedPowers.OfInvertibleFactorial.dividedPowers hn_fac hnI) n := by
  refine ⟨hn1, ?_, ?_⟩
  · intro x hx m hnm
    rw [DividedPowers.OfInvertibleFactorial.dpow_apply, ite_eq_left hx,
      Ideal.pow_eq_zero_of_mem hnI hnm hx, mul_zero]
  · intro x hx y hy i j hij
    rw [DividedPowers.OfInvertibleFactorial.dpow_apply, ite_eq_left hx,
      DividedPowers.OfInvertibleFactorial.dpow_apply, ite_eq_left hy]
    have hxy_mem : x ^ i * y ^ j ∈ I ^ (i + j) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx i) (Ideal.pow_mem_pow hy j)
    have hzero : x ^ i * y ^ j = 0 := by
      have hm : x ^ i * y ^ j ∈ (0 : Ideal S) := hnI ▸ Ideal.pow_le_pow_right hij hxy_mem
      rwa [Ideal.zero_eq_bot, Ideal.mem_bot] at hm
    calc
      Ring.inverse (i.factorial : S) * x ^ i * (Ring.inverse (j.factorial : S) * y ^ j) =
          Ring.inverse (i.factorial : S) * Ring.inverse (j.factorial : S) * (x ^ i * y ^ j) := by
        ring
      _ = 0 := by rw [hzero, mul_zero]
/-- Any square-zero ideal `I ^ 2 = 0` carries a canonical PD-nilpotent structure of index `2`. -/
theorem isPDNilpotent_ofSquareZero {S : Type*} [CommRing S] {I : Ideal S}
    (hI2 : I ^ 2 = 0) [DecidablePred (fun x ↦ x ∈ I)] :
    IsPDNilpotent (DividedPowers.OfSquareZero.dividedPowers hI2) 2 :=
  isPDNilpotent_ofInvertibleFactorial (by decide) (by simp) hI2
/-- In any ring `S` killed by a prime `p`, every element of any divided-power ideal `(I, hI)` has
vanishing `p`-th power `x ^ p = 0` (Messing 1972, Ch. I, §2). -/
theorem pow_prime_eq_zero_of_mem_dpIdeal {S : Type*} [CommRing S] {I : Ideal S}
    (hI : DividedPowers I) {p : ℕ} (hp : Nat.Prime p) (hpS : (p : S) = 0)
    {x : S} (hx : x ∈ I) : x ^ p = 0 := by
  have hfac : (p.factorial : S) = (p : S) * ((p - 1).factorial : S) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred hp.ne_zero]
  rw [← hI.factorial_mul_dpow_eq_pow hx, hfac, hpS, zero_mul, zero_mul]
/-- Characteristic-`p` divided-power Frobenius invariance: if `p` is prime and `(p : S) = 0`, then
`(a + x) ^ p = a ^ p` for every `a : S` and every `x` in a divided-power ideal `(I, hI)`. -/
theorem add_pow_prime_eq_of_mem_dpIdeal {S : Type*} [CommRing S] {I : Ideal S}
    (hI : DividedPowers I) {p : ℕ} (hp : Nat.Prime p) (hpS : (p : S) = 0)
    (a : S) {x : S} (hx : x ∈ I) : (a + x) ^ p = a ^ p := by
  rw [add_pow, Finset.sum_range_succ]
  have htop : a ^ p * x ^ (p - p) * (p.choose p : S) = a ^ p := by simp
  rw [htop]
  have hrest : ∑ m ∈ Finset.range p, a ^ m * x ^ (p - m) * (p.choose m : S) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    by_cases hm0 : m = 0
    · rw [hm0, Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
      exact pow_prime_eq_zero_of_mem_dpIdeal hI hp hpS hx
    · rcases hp.dvd_choose_self hm0 hm with ⟨k, hk⟩
      have hch : (p.choose m : S) = 0 := by rw [hk, Nat.cast_mul, hpS, zero_mul]
      rw [hch, mul_zero]
  rw [hrest, zero_add]
/-- If `T : DividedPowerThickening S S₀` is exact and `(p : S) = 0` for a prime `p`, then
`T.proj a = T.proj b` implies `a ^ p = b ^ p` in `S`. -/
theorem pow_prime_eq_of_proj_eq {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) (hT : IsExactPDThickening T)
    {p : ℕ} (hp : Nat.Prime p) (hpS : (p : S) = 0) {a b : S}
    (hab : T.proj a = T.proj b) : a ^ p = b ^ p := by
  have hdiff : a - b ∈ T.pdIdeal := by
    rw [hT.2, RingHom.mem_ker, map_sub, hab, sub_self]
  have ha : a = b + (a - b) := by ring
  rw [ha]
  exact add_pow_prime_eq_of_mem_dpIdeal T.dpowStruct hp hpS b hdiff
/-- Grothendieck-Messing canonical characteristic-`p` Frobenius lift `S₀ →+* S` across an exact
divided-power thickening `T` with `(p : S) = 0`, sending `T.proj a ↦ a ^ p` (Messing 1972,
Ch. IV, Lemma 1.1). -/
noncomputable def pdCharPFrobLift {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) (hT : IsExactPDThickening T)
    {p : ℕ} (hp : Nat.Prime p) (hpS : (p : S) = 0) : S₀ →+* S where
  toFun y := (Classical.choose (hT.1 y)) ^ p
  map_one' := by
    have h1 : T.proj (Classical.choose (hT.1 1)) = T.proj 1 := by
      rw [Classical.choose_spec (hT.1 1), map_one]
    rw [pow_prime_eq_of_proj_eq T hT hp hpS h1, one_pow]
  map_mul' y₁ y₂ := by
    have hm : T.proj (Classical.choose (hT.1 (y₁ * y₂))) =
        T.proj (Classical.choose (hT.1 y₁) * Classical.choose (hT.1 y₂)) := by
      rw [Classical.choose_spec (hT.1 (y₁ * y₂)), map_mul,
        Classical.choose_spec (hT.1 y₁), Classical.choose_spec (hT.1 y₂)]
    rw [pow_prime_eq_of_proj_eq T hT hp hpS hm, mul_pow]
  map_zero' := by
    have h0 : T.proj (Classical.choose (hT.1 0)) = T.proj 0 := by
      rw [Classical.choose_spec (hT.1 0), map_zero]
    rw [pow_prime_eq_of_proj_eq T hT hp hpS h0, zero_pow hp.ne_zero]
  map_add' y₁ y₂ := by
    have ha : T.proj (Classical.choose (hT.1 (y₁ + y₂))) =
        T.proj (Classical.choose (hT.1 y₁) + Classical.choose (hT.1 y₂)) := by
      rw [Classical.choose_spec (hT.1 (y₁ + y₂)), map_add,
        Classical.choose_spec (hT.1 y₁), Classical.choose_spec (hT.1 y₂)]
    rw [pow_prime_eq_of_proj_eq T hT hp hpS ha, add_pow, Finset.sum_range_succ]
    set u := Classical.choose (hT.1 y₁)
    set v := Classical.choose (hT.1 y₂)
    have htop : u ^ p * v ^ (p - p) * (p.choose p : S) = u ^ p := by simp
    rw [htop]
    rcases Nat.exists_eq_succ_of_ne_zero hp.ne_zero with ⟨k, hk⟩
    have hbot : ∑ i ∈ Finset.range p, u ^ i * v ^ (p - i) * (p.choose i : S) = v ^ p := by
      rw [hk, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hmid : ∑ j ∈ Finset.range k,
          u ^ (j + 1) * v ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1) : S) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hlt : j + 1 < p := by omega
        rcases hp.dvd_choose_self (Nat.succ_ne_zero j) hlt with ⟨q, hq⟩
        have hpk : k + 1 = p := hk.symm
        have hch : ((k + 1).choose (j + 1) : S) = 0 := by
          rw [hpk, hq, Nat.cast_mul, hpS, zero_mul]
        rw [hch, mul_zero]
      rw [hmid, zero_add]
    rw [hbot, add_comm]
/-- Evaluating `pdCharPFrobLift` on a reduction `T.proj a` computes `a ^ p`. -/
@[scoped simp]
theorem pdCharPFrobLift_proj {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) (hT : IsExactPDThickening T)
    {p : ℕ} (hp : Nat.Prime p) (hpS : (p : S) = 0) (a : S) :
    pdCharPFrobLift T hT hp hpS (T.proj a) = a ^ p := by
  change (Classical.choose (hT.1 (T.proj a))) ^ p = a ^ p
  exact pow_prime_eq_of_proj_eq T hT hp hpS (Classical.choose_spec (hT.1 (T.proj a)))
/-- Uniqueness of `pdCharPFrobLift`: any ring homomorphism `g : S₀ →+* S` satisfying
`g (T.proj a) = a ^ p` for all `a : S` equals `pdCharPFrobLift`. -/
theorem pdCharPFrobLift_unique {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) (hT : IsExactPDThickening T)
    {p : ℕ} (hp : Nat.Prime p) (hpS : (p : S) = 0)
    {g : S₀ →+* S} (hg : ∀ a : S, g (T.proj a) = a ^ p) :
    g = pdCharPFrobLift T hT hp hpS := by
  ext y
  rcases hT.1 y with ⟨a, rfl⟩
  rw [hg a, pdCharPFrobLift_proj]
/-- Compatibility predicate for a divided-power morphism `f` and base morphism `f₀` between two
divided-power thickenings `T₁` and `T₂`. -/
def IsPDThickeningHom {S₁ S₀₁ S₂ S₀₂ : Type*}
    [CommRing S₁] [CommRing S₀₁] [CommRing S₂] [CommRing S₀₂]
    (T₁ : DividedPowerThickening S₁ S₀₁) (T₂ : DividedPowerThickening S₂ S₀₂)
    (f : DividedPowers.DPMorphism T₁.dpowStruct T₂.dpowStruct) (f₀ : S₀₁ →+* S₀₂) : Prop :=
  f₀.comp T₁.proj = T₂.proj.comp f.toRingHom
/-- Definitional unfolding of `IsPDThickeningHom`. -/
theorem isPDThickeningHom_def {S₁ S₀₁ S₂ S₀₂ : Type*}
    [CommRing S₁] [CommRing S₀₁] [CommRing S₂] [CommRing S₀₂]
    (T₁ : DividedPowerThickening S₁ S₀₁) (T₂ : DividedPowerThickening S₂ S₀₂)
    (f : DividedPowers.DPMorphism T₁.dpowStruct T₂.dpowStruct) (f₀ : S₀₁ →+* S₀₂) :
    IsPDThickeningHom T₁ T₂ f f₀ = (f₀.comp T₁.proj = T₂.proj.comp f.toRingHom) := rfl
/-- Naturality of `pdCharPFrobLift` with respect to morphisms of exact characteristic-`p`
divided-power thickenings. -/
theorem map_pdCharPFrobLift {S₁ S₀₁ S₂ S₀₂ : Type*}
    [CommRing S₁] [CommRing S₀₁] [CommRing S₂] [CommRing S₀₂]
    (T₁ : DividedPowerThickening S₁ S₀₁) (T₂ : DividedPowerThickening S₂ S₀₂)
    (hT₁ : IsExactPDThickening T₁) (hT₂ : IsExactPDThickening T₂)
    {p : ℕ} (hp : Nat.Prime p) (hpS₁ : (p : S₁) = 0) (hpS₂ : (p : S₂) = 0)
    (f : DividedPowers.DPMorphism T₁.dpowStruct T₂.dpowStruct) (f₀ : S₀₁ →+* S₀₂)
    (hf : IsPDThickeningHom T₁ T₂ f f₀) (y : S₀₁) :
    f (pdCharPFrobLift T₁ hT₁ hp hpS₁ y) = pdCharPFrobLift T₂ hT₂ hp hpS₂ (f₀ y) := by
  rcases hT₁.1 y with ⟨a, rfl⟩
  have hcomm : f₀ (T₁.proj a) = T₂.proj (f a) := RingHom.congr_fun hf a
  rw [pdCharPFrobLift_proj, hcomm, pdCharPFrobLift_proj,
    ← DividedPowers.DPMorphism.coe_toRingHom, map_pow]

end DividedPowerThickenings

/-! ### 2. Universal vector extensions and pushout classification -/

section UniversalVectorExtensions

/-- The Lie-algebra exact-sequence diagram `W_dual → D → L` representing Messing's universal
vector extension `0 → ω_{G^∨} → Lie(E(G)) → Lie(G) → 0` over `S` (Messing 1972, Ch. IV, §1). -/
structure UniversalVectorExtension (S : Type*) [CommRing S]
    (W_dual D L : Type*) [AddCommGroup W_dual] [Module S W_dual]
    [AddCommGroup D] [Module S D] [AddCommGroup L] [Module S L] where
  /-- Inclusion `ι : ω_{G^∨} →ₗ[S] Lie(E(G))` of the invariant differentials of the dual group. -/
  hodgeIncl : W_dual →ₗ[S] D
  /-- Projection `π : Lie(E(G)) →ₗ[S] Lie(G)` onto the tangent Lie algebra of `G`. -/
  lieProj : D →ₗ[S] L
/-- The Hodge filtration `Fil¹(G) = im(hodgeIncl) ⊆ D = Lie(E(G))` associated to a universal
vector extension `E`. -/
def UniversalVectorExtension.hodgeFiltration {S : Type*} [CommRing S]
    {W_dual D L : Type*} [AddCommGroup W_dual] [Module S W_dual]
    [AddCommGroup D] [Module S D] [AddCommGroup L] [Module S L]
    (E : UniversalVectorExtension S W_dual D L) : Submodule S D :=
  LinearMap.range E.hodgeIncl
/-- Definitional unfolding of `UniversalVectorExtension.hodgeFiltration`. -/
theorem UniversalVectorExtension.hodgeFiltration_def {S : Type*} [CommRing S]
    {W_dual D L : Type*} [AddCommGroup W_dual] [Module S W_dual] [AddCommGroup D] [Module S D]
    [AddCommGroup L] [Module S L] (E : UniversalVectorExtension S W_dual D L) :
    E.hodgeFiltration = LinearMap.range E.hodgeIncl := rfl
/-- Simp membership characterization for `UniversalVectorExtension.hodgeFiltration`. -/
@[scoped simp]
theorem UniversalVectorExtension.mem_hodgeFiltration_iff {S : Type*} [CommRing S]
    {W_dual D L : Type*} [AddCommGroup W_dual] [Module S W_dual] [AddCommGroup D] [Module S D]
    [AddCommGroup L] [Module S L] (E : UniversalVectorExtension S W_dual D L) {x : D} :
    x ∈ E.hodgeFiltration ↔ ∃ w : W_dual, E.hodgeIncl w = x := LinearMap.mem_range
/-- Exactness predicate for `UniversalVectorExtension`, asserting short exactness of
`0 → W_dual → D → L → 0`. -/
def IsExactUniversalExtension {S : Type*} [CommRing S] {W_dual D L : Type*}
    [AddCommGroup W_dual] [Module S W_dual] [AddCommGroup D] [Module S D]
    [AddCommGroup L] [Module S L] (E : UniversalVectorExtension S W_dual D L) : Prop :=
  Function.Injective E.hodgeIncl ∧ Function.Surjective E.lieProj ∧
    LinearMap.ker E.lieProj = E.hodgeFiltration
/-- Definitional unfolding of `IsExactUniversalExtension`. -/
theorem isExactUniversalExtension_def {S : Type*} [CommRing S] {W_dual D L : Type*}
    [AddCommGroup W_dual] [Module S W_dual] [AddCommGroup D] [Module S D]
    [AddCommGroup L] [Module S L] (E : UniversalVectorExtension S W_dual D L) :
    IsExactUniversalExtension E =
      (Function.Injective E.hodgeIncl ∧ Function.Surjective E.lieProj ∧
        LinearMap.ker E.lieProj = E.hodgeFiltration) := rfl
/-- Simp characterization of `IsExactUniversalExtension`. -/
@[scoped simp]
theorem isExactUniversalExtension_iff {S : Type*} [CommRing S] {W_dual D L : Type*}
    [AddCommGroup W_dual] [Module S W_dual] [AddCommGroup D] [Module S D]
    [AddCommGroup L] [Module S L] {E : UniversalVectorExtension S W_dual D L} :
    IsExactUniversalExtension E ↔
      Function.Injective E.hodgeIncl ∧ Function.Surjective E.lieProj ∧
        LinearMap.ker E.lieProj = E.hodgeFiltration := Iff.rfl
/-- Graph-deformed universal vector extension on `W_dual × L` associated to an `S`-linear tangent
operator `φ : W_dual →ₗ[S] L`, with `hodgeIncl w = (w, φ w)` and `lieProj (w, l) = l - φ w`. -/
def UniversalVectorExtension.ofGraph {S : Type*} [CommRing S]
    {W_dual L : Type*} [AddCommGroup W_dual] [Module S W_dual]
    [AddCommGroup L] [Module S L] (φ : W_dual →ₗ[S] L) :
    UniversalVectorExtension S W_dual (W_dual × L) L where
  hodgeIncl := LinearMap.id.prod φ
  lieProj := (-φ).coprod LinearMap.id
/-- Evaluation of `(UniversalVectorExtension.ofGraph φ).hodgeIncl`. -/
@[scoped simp]
theorem UniversalVectorExtension.ofGraph_hodgeIncl_apply {S : Type*} [CommRing S]
    {W_dual L : Type*} [AddCommGroup W_dual] [Module S W_dual]
    [AddCommGroup L] [Module S L] (φ : W_dual →ₗ[S] L) (w : W_dual) :
    (UniversalVectorExtension.ofGraph φ).hodgeIncl w = (w, φ w) := rfl
/-- Evaluation of `(UniversalVectorExtension.ofGraph φ).lieProj`. -/
@[scoped simp]
theorem UniversalVectorExtension.ofGraph_lieProj_apply {S : Type*} [CommRing S]
    {W_dual L : Type*} [AddCommGroup W_dual] [Module S W_dual]
    [AddCommGroup L] [Module S L] (φ : W_dual →ₗ[S] L) (z : W_dual × L) :
    (UniversalVectorExtension.ofGraph φ).lieProj z = z.2 - φ z.1 := by
  simp [UniversalVectorExtension.ofGraph, sub_eq_neg_add]
/-- The Hodge filtration of `UniversalVectorExtension.ofGraph φ` equals `LinearMap.graph φ`. -/
theorem UniversalVectorExtension.hodgeFiltration_ofGraph_eq_graph {S : Type*} [CommRing S]
    {W_dual L : Type*} [AddCommGroup W_dual] [Module S W_dual]
    [AddCommGroup L] [Module S L] (φ : W_dual →ₗ[S] L) :
    (UniversalVectorExtension.ofGraph φ).hodgeFiltration = LinearMap.graph φ := by
  rw [UniversalVectorExtension.hodgeFiltration_def, LinearMap.graph_eq_range_prod]
  rfl
/-- Every `UniversalVectorExtension.ofGraph φ` is an exact universal vector extension. -/
theorem UniversalVectorExtension.isExactUniversalExtension_ofGraph {S : Type*} [CommRing S]
    {W_dual L : Type*} [AddCommGroup W_dual] [Module S W_dual]
    [AddCommGroup L] [Module S L] (φ : W_dual →ₗ[S] L) :
    IsExactUniversalExtension (UniversalVectorExtension.ofGraph φ) := by
  refine ⟨fun w₁ w₂ h ↦ congrArg Prod.fst h, fun l ↦ ⟨(0, l), by simp⟩, ?_⟩
  ext ⟨w, l⟩
  simp only [LinearMap.mem_ker, ofGraph_lieProj_apply, mem_hodgeFiltration_iff,
    ofGraph_hodgeIncl_apply, Prod.mk.injEq, exists_eq_left, sub_eq_zero]
  exact eq_comm
/-- For every linear operator `φ : W_dual →ₗ[S] L`, the Hodge filtration `LinearMap.graph φ` is
complementary to the second-factor submodule `LinearMap.range (LinearMap.inr S W_dual L)`. -/
theorem isCompl_graph_range_inr {S : Type*} [CommRing S]
    {W_dual L : Type*} [AddCommGroup W_dual] [Module S W_dual]
    [AddCommGroup L] [Module S L] (φ : W_dual →ₗ[S] L) :
    IsCompl (LinearMap.graph φ) (LinearMap.range (LinearMap.inr S W_dual L)) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro ⟨w, l⟩ ⟨hg, ⟨l', hl'⟩⟩
    have hw0 : w = 0 := (congrArg Prod.fst hl').symm
    have hgle : l = φ w := (LinearMap.mem_graph_iff φ (w, l)).mp hg
    have hl0 : l = 0 := by rw [hgle, hw0, map_zero]
    exact Prod.ext hw0 hl0
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    rintro ⟨w, l⟩
    refine Submodule.mem_sup.mpr ⟨(w, φ w), (LinearMap.mem_graph_iff φ (w, φ w)).mpr rfl,
      (0, l - φ w), ⟨l - φ w, rfl⟩, Prod.ext (add_zero w) (add_sub_cancel (φ w) l)⟩
/-- Universal classification of morphisms out of an exact split universal vector extension
(Messing 1972, Ch. IV, Thm. 1.25): given a section `sec` of `E.lieProj`, every pair `(α, sec')`
consisting of `α : W_dual →ₗ[S] V` and a target section `sec' : L →ₗ[S] D'` determines a unique
`S`-linear morphism `u : D →ₗ[S] D'` intertwining `hodgeIncl`, `lieProj`, and `sec`. -/
theorem existsUnique_extensionLift_of_section {S : Type*} [CommRing S]
    {W_dual D L V D' : Type*}
    [AddCommGroup W_dual] [Module S W_dual] [AddCommGroup D] [Module S D]
    [AddCommGroup L] [Module S L] [AddCommGroup V] [Module S V]
    [AddCommGroup D'] [Module S D']
    {E : UniversalVectorExtension S W_dual D L} (hE : IsExactUniversalExtension E)
    {sec : L →ₗ[S] D} (hsec : E.lieProj.comp sec = LinearMap.id)
    (E' : UniversalVectorExtension S V D' L) (hcomp' : E'.lieProj.comp E'.hodgeIncl = 0)
    {sec' : L →ₗ[S] D'} (hsec' : E'.lieProj.comp sec' = LinearMap.id)
    (α : W_dual →ₗ[S] V) :
    ∃! u : D →ₗ[S] D',
      u.comp E.hodgeIncl = E'.hodgeIncl.comp α ∧
        E'.lieProj.comp u = E.lieProj ∧ u.comp sec = sec' := by
  have hsec_pt : ∀ l : L, E.lieProj (sec l) = l := LinearMap.congr_fun hsec
  have hCompl : IsCompl E.hodgeFiltration (LinearMap.range sec) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hxH, ⟨l, hl⟩⟩
      have hxK : x ∈ LinearMap.ker E.lieProj := hE.2.2.symm ▸ hxH
      rw [LinearMap.mem_ker, ← hl, hsec_pt l] at hxK
      rw [← hl, hxK, map_zero]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      have hmemK : x - sec (E.lieProj x) ∈ LinearMap.ker E.lieProj := by
        rw [LinearMap.mem_ker, map_sub, hsec_pt (E.lieProj x), sub_self]
      exact Submodule.mem_sup.mpr ⟨x - sec (E.lieProj x), hE.2.2 ▸ hmemK,
        sec (E.lieProj x), ⟨E.lieProj x, rfl⟩, sub_add_cancel x (sec (E.lieProj x))⟩
  let equivH : W_dual ≃ₗ[S] E.hodgeFiltration := LinearEquiv.ofInjective E.hodgeIncl hE.1
  let pH : D →ₗ[S] E.hodgeFiltration :=
    E.hodgeFiltration.projectionOnto (LinearMap.range sec) hCompl
  let wMap : D →ₗ[S] W_dual := equivH.symm.toLinearMap.comp pH
  let u₀ : D →ₗ[S] D' := (E'.hodgeIncl.comp α).comp wMap + sec'.comp E.lieProj
  have hw_incl : ∀ w : W_dual, wMap (E.hodgeIncl w) = w := fun w ↦ by
    change equivH.symm (pH (E.hodgeIncl w)) = w
    rw [Submodule.projectionOnto_apply_of_mem_left hCompl ⟨w, rfl⟩]
    exact equivH.symm_apply_apply w
  have hw_sec : ∀ l : L, wMap (sec l) = 0 := fun l ↦ by
    change equivH.symm (pH (sec l)) = 0
    rw [Submodule.projectionOnto_apply_of_mem_right hCompl ⟨l, rfl⟩, map_zero]
  have hproj_incl : ∀ w : W_dual, E.lieProj (E.hodgeIncl w) = 0 := fun w ↦ by
    rw [← LinearMap.mem_ker, hE.2.2]
    exact ⟨w, rfl⟩
  refine ⟨u₀, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext w
    simp [u₀, hw_incl w, hproj_incl w]
  · ext x
    have hc1 : E'.lieProj (E'.hodgeIncl (α (wMap x))) = 0 :=
      LinearMap.congr_fun hcomp' (α (wMap x))
    have hc2 : E'.lieProj (sec' (E.lieProj x)) = E.lieProj x :=
      LinearMap.congr_fun hsec' (E.lieProj x)
    simp [u₀, hc1, hc2]
  · ext l
    simp [u₀, hw_sec l, hsec_pt l]
  · rintro u ⟨huH, _, huS⟩
    ext x
    have hx_sub : x - sec (E.lieProj x) ∈ E.hodgeFiltration := by
      rw [← hE.2.2, LinearMap.mem_ker, map_sub, hsec_pt (E.lieProj x), sub_self]
    rcases hx_sub with ⟨w, hw⟩
    have hx_eq : x = E.hodgeIncl w + sec (E.lieProj x) := by
      calc
        x = x - sec (E.lieProj x) + sec (E.lieProj x) := (sub_add_cancel _ _).symm
        _ = E.hodgeIncl w + sec (E.lieProj x) := by rw [hw]
    have hu_w : u (E.hodgeIncl w) = E'.hodgeIncl (α w) := LinearMap.congr_fun huH w
    have hu_s : u (sec (E.lieProj x)) = sec' (E.lieProj x) :=
      LinearMap.congr_fun huS (E.lieProj x)
    have hu0_w : u₀ (E.hodgeIncl w) = E'.hodgeIncl (α w) := by simp [u₀, hw_incl w, hproj_incl w]
    have hu0_s : u₀ (sec (E.lieProj x)) = sec' (E.lieProj x) := by
      simp [u₀, hw_sec (E.lieProj x), hsec_pt (E.lieProj x)]
    rw [hx_eq, map_add, map_add, hu_w, hu_s, hu0_w, hu0_s]

end UniversalVectorExtensions

/-! ### 3. Crystalline Dieudonne lifts and the Grothendieck-Messing filtration bijection -/

section GrothendieckMessingEquivalence

private lemma prod_mem_ideal_smul_top_iff {S : Type*} [CommRing S] (I : Ideal S)
    {W_S L_S : Type*} [AddCommGroup W_S] [Module S W_S]
    [AddCommGroup L_S] [Module S L_S] {z : W_S × L_S} :
    z ∈ (I • ⊤ : Submodule S (W_S × L_S)) ↔
      z.1 ∈ (I • ⊤ : Submodule S W_S) ∧ z.2 ∈ (I • ⊤ : Submodule S L_S) := by
  refine ⟨fun hz ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
  · refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr _ _
      exact ⟨Submodule.smul_mem_smul hr Submodule.mem_top,
        Submodule.smul_mem_smul hr Submodule.mem_top⟩
    · intro _ _ hx hy
      exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  · have hleft : LinearMap.inl S W_S L_S z.1 ∈ (I • ⊤ : Submodule S (W_S × L_S)) := by
      refine Submodule.smul_induction_on hz1 ?_ ?_
      · intro r hr w _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · intro w₁ w₂ hw₁ hw₂
        rw [map_add]
        exact Submodule.add_mem _ hw₁ hw₂
    have hright : LinearMap.inr S W_S L_S z.2 ∈ (I • ⊤ : Submodule S (W_S × L_S)) := by
      refine Submodule.smul_induction_on hz2 ?_ ?_
      · intro r hr l _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · intro l₁ l₂ hl₁ hl₂
        rw [map_add]
        exact Submodule.add_mem _ hl₁ hl₂
    have hsum : LinearMap.inl S W_S L_S z.1 + LinearMap.inr S W_S L_S z.2 = z := by
      ext
      · simp
      · simp
    rw [← hsum]
    exact Submodule.add_mem _ hleft hright
private lemma map_linear_ideal_smul_le_range {S : Type*} [CommRing S] (I : Ideal S)
    {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (f : M →ₗ[S] N) {x : M} (hx : x ∈ (I • ⊤ : Submodule S M)) :
    f x ∈ I • LinearMap.range f := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr m _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr ⟨m, rfl⟩
  · intro m₁ m₂ hm₁ hm₂
    rw [map_add]
    exact Submodule.add_mem _ hm₁ hm₂
/-- Crystalline Dieudonne reduction triple over a divided-power thickening `T : S →+* S₀`,
packaging a `T.proj`-semilinear crystal reduction `(W_S × L_S) → D₀` together with the
special-fiber Frobenius and Verschiebung operators `(frobZero, verschiebungZero)` on `D₀`. -/
structure CrystallineDieudonneLift {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) (σ₀ : S₀ ≃+* S₀)
    (W_S L_S D₀ : Type*)
    [AddCommGroup W_S] [Module S W_S]
    [AddCommGroup L_S] [Module S L_S]
    [AddCommGroup D₀] [Module S₀ D₀] where
  /-- Semilinear crystalline reduction map `D(G₀)(S) = W_S × L_S →ₛₗ[T.proj] D₀`. -/
  redMap : (W_S × L_S) →ₛₗ[T.proj] D₀
  /-- Special-fiber `σ₀`-semilinear Frobenius operator `F₀ : D₀ → D₀`. -/
  frobZero : D₀ →ₛₗ[σ₀.toRingHom] D₀
  /-- Special-fiber `σ₀.symm`-semilinear Verschiebung operator `V₀ : D₀ → D₀`. -/
  verschiebungZero : D₀ →ₛₗ[σ₀.symm.toRingHom] D₀
/-- Exactness predicate for `CrystallineDieudonneLift`: `T` is an exact thickening, `redMap` is
surjective with kernel `T.pdIdeal • ⊤`, `(frobZero, verschiebungZero)` is an exact mod-`p`
Dieudonne pair (`ker F₀ = im V₀` and `ker V₀ = im F₀`), and `W_S × {0}` reduces onto `ker V₀`. -/
def IsExactCrystallineLift {S S₀ : Type*} [CommRing S] [CommRing S₀]
    {T : DividedPowerThickening S S₀} {σ₀ : S₀ ≃+* S₀} {W_S L_S D₀ : Type*}
    [AddCommGroup W_S] [Module S W_S] [AddCommGroup L_S] [Module S L_S]
    [AddCommGroup D₀] [Module S₀ D₀] (C : CrystallineDieudonneLift T σ₀ W_S L_S D₀) : Prop :=
  IsExactPDThickening T ∧ Function.Surjective C.redMap ∧
    LinearMap.ker C.redMap = (T.pdIdeal • ⊤ : Submodule S (W_S × L_S)) ∧
    (LinearMap.ker C.frobZero : Set D₀) = Set.range C.verschiebungZero ∧
    (LinearMap.ker C.verschiebungZero : Set D₀) = Set.range C.frobZero ∧
    C.redMap '' (LinearMap.range (LinearMap.inl S W_S L_S) : Set (W_S × L_S)) =
      (LinearMap.ker C.verschiebungZero : Set D₀)
/-- Definitional unfolding of `IsExactCrystallineLift`. -/
theorem isExactCrystallineLift_def {S S₀ : Type*} [CommRing S] [CommRing S₀]
    {T : DividedPowerThickening S S₀} {σ₀ : S₀ ≃+* S₀} {W_S L_S D₀ : Type*}
    [AddCommGroup W_S] [Module S W_S] [AddCommGroup L_S] [Module S L_S]
    [AddCommGroup D₀] [Module S₀ D₀] (C : CrystallineDieudonneLift T σ₀ W_S L_S D₀) :
    IsExactCrystallineLift C =
      (IsExactPDThickening T ∧ Function.Surjective C.redMap ∧
        LinearMap.ker C.redMap = (T.pdIdeal • ⊤ : Submodule S (W_S × L_S)) ∧
        (LinearMap.ker C.frobZero : Set D₀) = Set.range C.verschiebungZero ∧
        (LinearMap.ker C.verschiebungZero : Set D₀) = Set.range C.frobZero ∧
        C.redMap '' (LinearMap.range (LinearMap.inl S W_S L_S) : Set (W_S × L_S)) =
          (LinearMap.ker C.verschiebungZero : Set D₀)) := rfl
/-- Grothendieck-Messing admissibility predicate on a Hodge filtration `Fil¹ ⊆ W_S × L_S` over a
divided-power thickening `T`: `Fil¹` is an `S`-module direct summand reducing modulo `T.pdIdeal` to
the special-fiber Verschiebung-kernel summand `W_S × {0}` (Messing 1972, Ch. V, Def. 1.1). -/
def IsAdmissibleFiltration {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) {W_S L_S : Type*} [AddCommGroup W_S] [Module S W_S]
    [AddCommGroup L_S] [Module S L_S] (Fil : Submodule S (W_S × L_S)) : Prop :=
  (∃ Q : Submodule S (W_S × L_S), IsCompl Fil Q) ∧
    Fil ⊔ (T.pdIdeal • ⊤) = LinearMap.range (LinearMap.inl S W_S L_S) ⊔ (T.pdIdeal • ⊤)
/-- Definitional unfolding of `IsAdmissibleFiltration`. -/
theorem isAdmissibleFiltration_def {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) {W_S L_S : Type*} [AddCommGroup W_S] [Module S W_S]
    [AddCommGroup L_S] [Module S L_S] (Fil : Submodule S (W_S × L_S)) :
    IsAdmissibleFiltration T Fil =
      ((∃ Q : Submodule S (W_S × L_S), IsCompl Fil Q) ∧
        Fil ⊔ (T.pdIdeal • ⊤) = LinearMap.range (LinearMap.inl S W_S L_S) ⊔ (T.pdIdeal • ⊤)) := rfl
/-- Simp characterization of `IsAdmissibleFiltration`. -/
@[scoped simp]
theorem isAdmissibleFiltration_iff {S S₀ : Type*} [CommRing S] [CommRing S₀]
    {T : DividedPowerThickening S S₀} {W_S L_S : Type*} [AddCommGroup W_S] [Module S W_S]
    [AddCommGroup L_S] [Module S L_S] {Fil : Submodule S (W_S × L_S)} :
    IsAdmissibleFiltration T Fil ↔
      (∃ Q : Submodule S (W_S × L_S), IsCompl Fil Q) ∧
        Fil ⊔ (T.pdIdeal • ⊤) =
          LinearMap.range (LinearMap.inl S W_S L_S) ⊔ (T.pdIdeal • ⊤) := Iff.rfl
/-- For an exact crystalline Dieudonne lift `C`, a direct-summand submodule `Fil ⊆ W_S × L_S`
maps onto `ker(V₀)` under `C.redMap` if and only if `IsAdmissibleFiltration T Fil`. -/
theorem image_redMap_eq_ker_verschiebung_iff {S S₀ : Type*} [CommRing S] [CommRing S₀]
    {T : DividedPowerThickening S S₀} {σ₀ : S₀ ≃+* S₀}
    {W_S L_S D₀ : Type*}
    [AddCommGroup W_S] [Module S W_S] [AddCommGroup L_S] [Module S L_S]
    [AddCommGroup D₀] [Module S₀ D₀]
    {C : CrystallineDieudonneLift T σ₀ W_S L_S D₀}
    (hC : IsExactCrystallineLift C) (Fil : Submodule S (W_S × L_S)) :
    ((∃ Q : Submodule S (W_S × L_S), IsCompl Fil Q) ∧
      C.redMap '' (Fil : Set (W_S × L_S)) = (LinearMap.ker C.verschiebungZero : Set D₀)) ↔
      IsAdmissibleFiltration T Fil := by
  rw [isAdmissibleFiltration_iff, and_congr_right_iff]
  intro _
  have hker : LinearMap.ker C.redMap = (T.pdIdeal • ⊤ : Submodule S (W_S × L_S)) := hC.2.2.1
  have hsup_eq_comap : ∀ U : Submodule S (W_S × L_S),
      C.redMap '' (U : Set (W_S × L_S)) = (LinearMap.ker C.verschiebungZero : Set D₀) ↔
        U ⊔ (T.pdIdeal • ⊤) = Submodule.comap C.redMap (LinearMap.ker C.verschiebungZero) := by
    intro U
    refine ⟨fun himg ↦ le_antisymm (sup_le ?_ ?_) ?_, fun hcomap ↦ ?_⟩
    · intro x hx
      change C.redMap x ∈ (LinearMap.ker C.verschiebungZero : Set D₀)
      rw [← himg]
      exact ⟨x, hx, rfl⟩
    · intro x hx
      rw [Submodule.mem_comap, LinearMap.mem_ker.mp (hker.symm ▸ hx)]
      exact (LinearMap.ker C.verschiebungZero).zero_mem
    · intro x hx
      have hmem_img : C.redMap x ∈ C.redMap '' (U : Set (W_S × L_S)) := himg.symm ▸ hx
      rcases hmem_img with ⟨u, hu, hux⟩
      have hdiff : x - u ∈ (T.pdIdeal • ⊤ : Submodule S (W_S × L_S)) := by
        rw [← hker, LinearMap.mem_ker, map_sub, hux, sub_self]
      exact Submodule.mem_sup.mpr ⟨u, hu, x - u, hdiff, add_sub_cancel u x⟩
    · ext d
      refine ⟨?_, fun hd ↦ ?_⟩
      · rintro ⟨u, hu, rfl⟩
        change u ∈ Submodule.comap C.redMap C.verschiebungZero.ker
        exact hcomap ▸ Submodule.mem_sup_left hu
      · rcases hC.2.1 d with ⟨x, rfl⟩
        have hx_sup : x ∈ U ⊔ (T.pdIdeal • ⊤) := hcomap.symm ▸ hd
        rcases Submodule.mem_sup.mp hx_sup with ⟨u, hu, k, hk, rfl⟩
        have hk0 : C.redMap k = 0 := LinearMap.mem_ker.mp (hker.symm ▸ hk)
        exact ⟨u, hu, by rw [map_add, hk0, add_zero]⟩
  rw [hsup_eq_comap Fil, (hsup_eq_comap _).mp hC.2.2.2.2.2]
/-- The `S`-submodule `Hom_S(W_S, I • L_S) ⊆ W_S →ₗ[S] L_S` of infinitesimal tangent deformation
operators valued in `I • ⊤`. -/
def idealTangentSubmodule {S : Type*} [CommRing S] (I : Ideal S)
    (W_S L_S : Type*) [AddCommGroup W_S] [Module S W_S]
    [AddCommGroup L_S] [Module S L_S] : Submodule S (W_S →ₗ[S] L_S) :=
  ⨅ w : W_S, Submodule.comap (LinearMap.applyₗ w) (I • ⊤ : Submodule S L_S)
/-- Simp membership characterization for `idealTangentSubmodule`. -/
@[scoped simp]
theorem mem_idealTangentSubmodule_iff {S : Type*} [CommRing S] {I : Ideal S}
    {W_S L_S : Type*} [AddCommGroup W_S] [Module S W_S]
    [AddCommGroup L_S] [Module S L_S] {φ : W_S →ₗ[S] L_S} :
    φ ∈ idealTangentSubmodule I W_S L_S ↔ ∀ w : W_S, φ w ∈ (I • ⊤ : Submodule S L_S) := by
  simp [idealTangentSubmodule]
/-- Every `T.pdIdeal`-valued linear operator `φ : W_S →ₗ[S] L_S` defines an admissible Hodge
filtration `LinearMap.graph φ ⊆ W_S × L_S`. -/
theorem isAdmissibleFiltration_graph {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀)
    {W_S L_S : Type*} [AddCommGroup W_S] [Module S W_S]
    [AddCommGroup L_S] [Module S L_S]
    {φ : W_S →ₗ[S] L_S} (hφ : φ ∈ idealTangentSubmodule T.pdIdeal W_S L_S) :
    IsAdmissibleFiltration T (LinearMap.graph φ) := by
  rw [mem_idealTangentSubmodule_iff] at hφ
  refine ⟨⟨LinearMap.range (LinearMap.inr S W_S L_S), isCompl_graph_range_inr φ⟩,
    le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)⟩
  · rintro ⟨w, l⟩ hg
    have hgle : l = φ w := (LinearMap.mem_graph_iff φ (w, l)).mp hg
    have hl_mem : ((0 : W_S), φ w) ∈ (T.pdIdeal • ⊤ : Submodule S (W_S × L_S)) :=
      (prod_mem_ideal_smul_top_iff T.pdIdeal).mpr ⟨Submodule.zero_mem _, hφ w⟩
    refine Submodule.mem_sup.mpr ⟨(w, 0), ⟨w, rfl⟩, (0, φ w), hl_mem, ?_⟩
    exact Prod.ext (add_zero w) ((zero_add (φ w)).trans hgle.symm)
  · rintro _ ⟨w, rfl⟩
    have hl_neg : ((0 : W_S), -φ w) ∈ (T.pdIdeal • ⊤ : Submodule S (W_S × L_S)) :=
      (prod_mem_ideal_smul_top_iff T.pdIdeal).mpr
        ⟨Submodule.zero_mem _, Submodule.neg_mem _ (hφ w)⟩
    refine Submodule.mem_sup.mpr ⟨(w, φ w), (LinearMap.mem_graph_iff φ (w, φ w)).mpr rfl,
      (0, -φ w), hl_neg, Prod.ext (add_zero w) (add_neg_cancel (φ w))⟩
/-- **Grothendieck-Messing Admissible Filtration Classification Theorem** (Messing 1972, Ch. V,
Thm. 1.6): over any commutative ring `S` and any PD-nilpotent thickening `T`, if `W_S` is finitely
generated projective and `L_S` is finitely generated over `S`, every admissible filtration
`Fil ⊆ W_S × L_S` is the graph `LinearMap.graph φ` of a unique tangent operator
`φ ∈ idealTangentSubmodule T.pdIdeal W_S L_S`. -/
theorem existsUnique_tangent_of_isAdmissibleFiltration {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    {W_S L_S : Type*} [AddCommGroup W_S] [Module S W_S] [Module.Finite S W_S]
    [Module.Projective S W_S] [AddCommGroup L_S] [Module S L_S] [Module.Finite S L_S]
    {Fil : Submodule S (W_S × L_S)} (hFil : IsAdmissibleFiltration T Fil) :
    ∃! φ : W_S →ₗ[S] L_S,
      φ ∈ idealTangentSubmodule T.pdIdeal W_S L_S ∧ Fil = LinearMap.graph φ := by
  have hJac : T.pdIdeal ≤ Ring.jacobson S := le_jacobson_of_isPDNilpotent hN
  let π₁ : Fil →ₗ[S] W_S := (LinearMap.fst S W_S L_S).comp Fil.subtype
  have htop_le : (⊤ : Submodule S W_S) ≤ LinearMap.range π₁ ⊔ T.pdIdeal • ⊤ := by
    intro w _
    have hw_inl : (w, (0 : L_S)) ∈ LinearMap.range (LinearMap.inl S W_S L_S) ⊔ T.pdIdeal • ⊤ :=
      Submodule.mem_sup_left ⟨w, rfl⟩
    rw [← hFil.2] at hw_inl
    rcases Submodule.mem_sup.mp hw_inl with ⟨u, hu, m, hm, hum⟩
    have hm1 : m.1 ∈ (T.pdIdeal • ⊤ : Submodule S W_S) :=
      ((prod_mem_ideal_smul_top_iff T.pdIdeal).mp hm).1
    exact Submodule.mem_sup.mpr ⟨u.1, ⟨⟨u, hu⟩, rfl⟩, m.1, hm1, congrArg Prod.fst hum⟩
  have hsurj_π₁ : Function.Surjective π₁ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    exact Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hJac htop_le
  rcases LinearMap.exists_rightInverse_of_surjective π₁ (LinearMap.range_eq_top.mpr hsurj_π₁)
    with ⟨sec, hsec⟩
  rcases hFil.1 with ⟨Q, hQ⟩
  let projFil : (W_S × L_S) →ₗ[S] Fil := Fil.projectionOnto Q hQ
  let qEnd : Fil →ₗ[S] Fil := LinearMap.id - sec.comp π₁
  let projKer : (W_S × L_S) →ₗ[S] (W_S × L_S) := Fil.subtype.comp (qEnd.comp projFil)
  let K : Submodule S (W_S × L_S) := LinearMap.range projKer
  have hK_fg : K.FG := by
    rw [show K = Submodule.map projKer ⊤ from LinearMap.range_eq_map projKer]
    exact Module.Finite.fg_top.map projKer
  have hK_le : K ≤ T.pdIdeal • K := by
    rintro _ ⟨x, rfl⟩
    set z := projKer x
    have hz_fil : z ∈ Fil := (qEnd (projFil x)).2
    have hz_fst : z.1 = 0 := by
      change π₁ (projFil x) - π₁ (sec (π₁ (projFil x))) = 0
      rw [show π₁ (sec (π₁ (projFil x))) = π₁ (projFil x) from
        LinearMap.congr_fun hsec (π₁ (projFil x)), sub_self]
    have hz_fix : projKer z = z := by
      have hpz : projFil z = ⟨z, hz_fil⟩ := Submodule.projectionOnto_apply_of_mem_left hQ hz_fil
      have hqz : qEnd ⟨z, hz_fil⟩ = ⟨z, hz_fil⟩ := by
        have hπz : π₁ ⟨z, hz_fil⟩ = 0 := hz_fst
        simp [qEnd, hπz]
      change Fil.subtype (qEnd (projFil z)) = z
      rw [hpz, hqz]
      rfl
    have hz_sup : z ∈ LinearMap.range (LinearMap.inl S W_S L_S) ⊔ T.pdIdeal • ⊤ :=
      hFil.2 ▸ Submodule.mem_sup_left hz_fil
    rcases Submodule.mem_sup.mp hz_sup with ⟨_, ⟨w₀, rfl⟩, m, hm, hum⟩
    have hm2 : m.2 ∈ (T.pdIdeal • ⊤ : Submodule S L_S) :=
      ((prod_mem_ideal_smul_top_iff T.pdIdeal).mp hm).2
    have hz2_eq : z.2 = m.2 := by simpa using (congrArg Prod.snd hum).symm
    have hz_memI : z ∈ (T.pdIdeal • ⊤ : Submodule S (W_S × L_S)) :=
      (prod_mem_ideal_smul_top_iff T.pdIdeal).mpr
        ⟨hz_fst ▸ Submodule.zero_mem _, hz2_eq ▸ hm2⟩
    rw [← hz_fix]
    exact map_linear_ideal_smul_le_range T.pdIdeal projKer hz_memI
  have hK_bot : K = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson T.pdIdeal K hK_fg hK_le hJac
  have hinj_π₁ : Function.Injective π₁ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have hy_fix : projKer (y : W_S × L_S) = (y : W_S × L_S) := by
      have hpy : projFil (y : W_S × L_S) = y := Submodule.projectionOnto_apply_left hQ y
      have hqy : qEnd y = y := by
        have hπy : π₁ y = 0 := hy
        simp [qEnd, hπy]
      change Fil.subtype (qEnd (projFil (y : W_S × L_S))) = (y : W_S × L_S)
      rw [hpy, hqy]
      rfl
    have hy_memK : (y : W_S × L_S) ∈ K := ⟨(y : W_S × L_S), hy_fix⟩
    rw [hK_bot, Submodule.mem_bot] at hy_memK
    exact Subtype.ext hy_memK
  rcases Submodule.exists_eq_graph (G := Fil) ⟨hinj_π₁, hsurj_π₁⟩ with ⟨φ, hφ_eq⟩
  have hφ_mem : φ ∈ idealTangentSubmodule T.pdIdeal W_S L_S := by
    rw [mem_idealTangentSubmodule_iff]
    intro w
    have hgw : (w, φ w) ∈ Fil := hφ_eq ▸ (LinearMap.mem_graph_iff φ (w, φ w)).mpr rfl
    have hsup_w : (w, φ w) ∈ LinearMap.range (LinearMap.inl S W_S L_S) ⊔ T.pdIdeal • ⊤ :=
      hFil.2 ▸ Submodule.mem_sup_left hgw
    rcases Submodule.mem_sup.mp hsup_w with ⟨_, ⟨w₀, rfl⟩, m, hm, hum⟩
    have hm2 : m.2 ∈ (T.pdIdeal • ⊤ : Submodule S L_S) :=
      ((prod_mem_ideal_smul_top_iff T.pdIdeal).mp hm).2
    have h2 : φ w = m.2 := by simpa using (congrArg Prod.snd hum).symm
    rwa [h2]
  refine ⟨φ, ⟨hφ_mem, hφ_eq⟩, ?_⟩
  rintro ψ ⟨_, hψ_eq⟩
  ext w
  have hmem_ψ : (w, φ w) ∈ LinearMap.graph ψ :=
    hψ_eq ▸ hφ_eq ▸ (LinearMap.mem_graph_iff φ (w, φ w)).mpr rfl
  exact ((LinearMap.mem_graph_iff ψ (w, φ w)).mp hmem_ψ).symm
/-- Canonical Grothendieck-Messing bijection between `idealTangentSubmodule T.pdIdeal W_S L_S`
and `{Fil : Submodule S (W_S × L_S) // IsAdmissibleFiltration T Fil}` via `φ ↦ LinearMap.graph φ`
(Messing 1972, Ch. V, Thm. 1.6). -/
noncomputable def grothendieckMessingEquiv {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    (W_S L_S : Type*) [AddCommGroup W_S] [Module S W_S] [Module.Finite S W_S]
    [Module.Projective S W_S] [AddCommGroup L_S] [Module S L_S] [Module.Finite S L_S] :
    idealTangentSubmodule T.pdIdeal W_S L_S ≃
      {Fil : Submodule S (W_S × L_S) // IsAdmissibleFiltration T Fil} where
  toFun φ := ⟨LinearMap.graph φ.1, isAdmissibleFiltration_graph T φ.2⟩
  invFun Fil :=
    ⟨Classical.choose (existsUnique_tangent_of_isAdmissibleFiltration T hN Fil.2),
      (Classical.choose_spec (existsUnique_tangent_of_isAdmissibleFiltration T hN Fil.2)).1.1⟩
  left_inv φ := by
    apply Subtype.ext
    have hspec :=
      Classical.choose_spec
        (existsUnique_tangent_of_isAdmissibleFiltration T hN (isAdmissibleFiltration_graph T φ.2))
    exact (hspec.2 φ.1 ⟨φ.2, rfl⟩).symm
  right_inv Fil := by
    apply Subtype.ext
    exact
      (Classical.choose_spec (existsUnique_tangent_of_isAdmissibleFiltration T hN Fil.2)).1.2.symm
/-- Forward action of `grothendieckMessingEquiv` sends `φ` to `LinearMap.graph φ.1`. -/
@[scoped simp]
theorem grothendieckMessingEquiv_apply_coe {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    (W_S L_S : Type*) [AddCommGroup W_S] [Module S W_S] [Module.Finite S W_S]
    [Module.Projective S W_S] [AddCommGroup L_S] [Module S L_S] [Module.Finite S L_S]
    (φ : idealTangentSubmodule T.pdIdeal W_S L_S) :
    ((grothendieckMessingEquiv T hN W_S L_S φ :
        {Fil : Submodule S (W_S × L_S) // IsAdmissibleFiltration T Fil}) :
        Submodule S (W_S × L_S)) =
      LinearMap.graph φ.1 := rfl
/-- Block `2 × 2` linear operator `(w, l) ↦ (A w + B l, C w + D l)` between split crystal modules
`(W₁ × L₁) →ₗ[S] (W₂ × L₂)`. -/
def blockCrystalMap {S : Type*} [CommRing S]
    {W₁ L₁ W₂ L₂ : Type*}
    [AddCommGroup W₁] [Module S W₁] [AddCommGroup L₁] [Module S L₁]
    [AddCommGroup W₂] [Module S W₂] [AddCommGroup L₂] [Module S L₂]
    (A : W₁ →ₗ[S] W₂) (B : L₁ →ₗ[S] W₂)
    (C : W₁ →ₗ[S] L₂) (D : L₁ →ₗ[S] L₂) :
    (W₁ × L₁) →ₗ[S] (W₂ × L₂) :=
  (A.coprod B).prod (C.coprod D)
/-- Evaluation of `blockCrystalMap A B C D` on `(w, l)`. -/
@[scoped simp]
theorem blockCrystalMap_apply {S : Type*} [CommRing S]
    {W₁ L₁ W₂ L₂ : Type*}
    [AddCommGroup W₁] [Module S W₁] [AddCommGroup L₁] [Module S L₁]
    [AddCommGroup W₂] [Module S W₂] [AddCommGroup L₂] [Module S L₂]
    (A : W₁ →ₗ[S] W₂) (B : L₁ →ₗ[S] W₂)
    (C : W₁ →ₗ[S] L₂) (D : L₁ →ₗ[S] L₂) (z : W₁ × L₁) :
    blockCrystalMap A B C D z = (A z.1 + B z.2, C z.1 + D z.2) := rfl
/-- **Grothendieck-Messing Homomorphism Lifting Criterion** (Messing 1972, Ch. V, Thm. 1.6(2)):
a block crystal morphism `blockCrystalMap A B C D` carries `LinearMap.graph φ₁` into
`LinearMap.graph φ₂` if and only if `C + D ∘ φ₁ = φ₂ ∘ (A + B ∘ φ₁)`. -/
theorem map_graph_le_graph_iff {S : Type*} [CommRing S]
    {W₁ L₁ W₂ L₂ : Type*}
    [AddCommGroup W₁] [Module S W₁] [AddCommGroup L₁] [Module S L₁]
    [AddCommGroup W₂] [Module S W₂] [AddCommGroup L₂] [Module S L₂]
    (A : W₁ →ₗ[S] W₂) (B : L₁ →ₗ[S] W₂)
    (C : W₁ →ₗ[S] L₂) (D : L₁ →ₗ[S] L₂)
    (φ₁ : W₁ →ₗ[S] L₁) (φ₂ : W₂ →ₗ[S] L₂) :
    Submodule.map (blockCrystalMap A B C D) (LinearMap.graph φ₁) ≤ LinearMap.graph φ₂ ↔
      ∀ w : W₁, C w + D (φ₁ w) = φ₂ (A w + B (φ₁ w)) := by
  refine ⟨fun h w ↦ ?_, ?_⟩
  · have hmem : blockCrystalMap A B C D (w, φ₁ w) ∈ LinearMap.graph φ₂ :=
      h ⟨(w, φ₁ w), (LinearMap.mem_graph_iff φ₁ (w, φ₁ w)).mpr rfl, rfl⟩
    exact (LinearMap.mem_graph_iff φ₂ _).mp hmem
  · rintro h _ ⟨⟨w, l⟩, hg, rfl⟩
    have hgle : l = φ₁ w := (LinearMap.mem_graph_iff φ₁ (w, l)).mp hg
    refine (LinearMap.mem_graph_iff φ₂ _).mpr ?_
    change C w + D l = φ₂ (A w + B l)
    rw [hgle]
    exact h w
/-- Specialization of `map_graph_le_graph_iff` to block-diagonal crystal morphisms (`B = 0`,
`C = 0`): `blockCrystalMap A 0 0 D` maps `LinearMap.graph φ₁` into `LinearMap.graph φ₂` iff
`D.comp φ₁ = φ₂.comp A`. -/
theorem map_graph_le_graph_of_diagonal_iff {S : Type*} [CommRing S]
    {W₁ L₁ W₂ L₂ : Type*}
    [AddCommGroup W₁] [Module S W₁] [AddCommGroup L₁] [Module S L₁]
    [AddCommGroup W₂] [Module S W₂] [AddCommGroup L₂] [Module S L₂]
    (A : W₁ →ₗ[S] W₂) (D : L₁ →ₗ[S] L₂)
    (φ₁ : W₁ →ₗ[S] L₁) (φ₂ : W₂ →ₗ[S] L₂) :
    Submodule.map (blockCrystalMap A 0 0 D) (LinearMap.graph φ₁) ≤ LinearMap.graph φ₂ ↔
      D.comp φ₁ = φ₂.comp A := by
  rw [map_graph_le_graph_iff, LinearMap.ext_iff]
  simp
/-- Base change of an `I₁`-valued tangent matrix `M : Matrix ι κ S₁` along a morphism of
divided-power thickenings `f : DPMorphism hI₁ hI₂` produces an `I₂`-valued tangent operator on
finite free modules `(κ → S₂) →ₗ[S₂] (ι → S₂)`. -/
theorem toLin'_map_mem_idealTangentSubmodule {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    {I₁ : Ideal S₁} {I₂ : Ideal S₂} {hI₁ : DividedPowers I₁} {hI₂ : DividedPowers I₂}
    (f : DividedPowers.DPMorphism hI₁ hI₂)
    {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι κ S₁} (hM : ∀ i j, M i j ∈ I₁) :
    Matrix.toLin' (M.map f) ∈ idealTangentSubmodule I₂ (κ → S₂) (ι → S₂) := by
  cases nonempty_fintype ι
  classical
  rw [mem_idealTangentSubmodule_iff]
  intro v
  have hcoord : ∀ i : ι, (Matrix.toLin' (M.map f) v) i ∈ I₂ := fun i ↦ by
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine I₂.sum_mem fun j _ ↦ ?_
    exact I₂.mul_mem_right (v j) (f.ideal_comp (Ideal.mem_map_of_mem f.toRingHom (hM i j)))
  have hdecomp : Matrix.toLin' (M.map f) v =
      ∑ i : ι, (Matrix.toLin' (M.map f) v i) • Pi.single i (1 : S₂) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hcoord i) Submodule.mem_top
/-- Canonical free-coordinate `CrystallineDieudonneLift` over a thickening `T : S →+* S₀` on index
type `ι`, representing the special-fiber ordinary Dieudonne module of `(ℚ_p/ℤ_p)^ι × μ_{p^∞}^ι`. -/
def CrystallineDieudonneLift.ofFreeCoord {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) (ι : Type*) :
    CrystallineDieudonneLift T (RingEquiv.refl S₀)
      (ι → S) (ι → S) ((ι → S₀) × (ι → S₀)) where
  redMap :=
    { toFun := fun z ↦ (fun i ↦ T.proj (z.1 i), fun i ↦ T.proj (z.2 i))
      map_add' := fun z₁ z₂ ↦ Prod.ext (funext fun i ↦ map_add T.proj (z₁.1 i) (z₂.1 i))
        (funext fun i ↦ map_add T.proj (z₁.2 i) (z₂.2 i))
      map_smul' := fun r z ↦ Prod.ext (funext fun i ↦ map_mul T.proj r (z.1 i))
        (funext fun i ↦ map_mul T.proj r (z.2 i)) }
  frobZero := (LinearMap.fst S₀ (ι → S₀) (ι → S₀)).prod 0
  verschiebungZero :=
    (0 : ((ι → S₀) × (ι → S₀)) →ₗ[S₀] (ι → S₀)).prod
      (LinearMap.snd S₀ (ι → S₀) (ι → S₀))
/-- Whenever `T` is an exact thickening and `ι` is finite,
`CrystallineDieudonneLift.ofFreeCoord T ι` satisfies `IsExactCrystallineLift`. -/
theorem isExactCrystallineLift_ofFreeCoord {S S₀ : Type*} [CommRing S] [CommRing S₀]
    (T : DividedPowerThickening S S₀) (hT : IsExactPDThickening T)
    (ι : Type*) [Finite ι] :
    IsExactCrystallineLift (CrystallineDieudonneLift.ofFreeCoord T ι) := by
  cases nonempty_fintype ι
  classical
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨w₀, l₀⟩
    exact ⟨(fun i ↦ Classical.choose (hT.1 (w₀ i)), fun i ↦ Classical.choose (hT.1 (l₀ i))),
      Prod.ext (funext fun i ↦ Classical.choose_spec (hT.1 (w₀ i)))
        (funext fun i ↦ Classical.choose_spec (hT.1 (l₀ i)))⟩
  · ext ⟨w, l⟩
    rw [LinearMap.mem_ker, prod_mem_ideal_smul_top_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨hw, hl⟩ ↦ ?_⟩
    · have hw_mem : ∀ i : ι, w i ∈ T.pdIdeal := fun i ↦ by
        rw [hT.2, RingHom.mem_ker]
        exact congrFun (congrArg Prod.fst hz) i
      have hl_mem : ∀ i : ι, l i ∈ T.pdIdeal := fun i ↦ by
        rw [hT.2, RingHom.mem_ker]
        exact congrFun (congrArg Prod.snd hz) i
      have hw_sum : w = ∑ i : ι, w i • Pi.single i (1 : S) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hl_sum : l = ∑ i : ι, l i • Pi.single i (1 : S) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      exact ⟨hw_sum ▸ Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem_smul (hw_mem i) Submodule.mem_top,
        hl_sum ▸ Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem_smul (hl_mem i) Submodule.mem_top⟩
    · have hkill : ∀ v : ι → S, v ∈ (T.pdIdeal • ⊤ : Submodule S (ι → S)) →
          (fun i ↦ T.proj (v i)) = 0 := by
        intro v hv
        refine Submodule.smul_induction_on hv ?_ ?_
        · intro r hr u _
          ext i
          have hr0 : T.proj r = 0 := by rwa [← RingHom.mem_ker, ← hT.2]
          simp [hr0]
        · intro u₁ u₂ hu₁ hu₂
          ext i
          simp [congrFun hu₁ i, congrFun hu₂ i]
      exact Prod.ext (hkill w hw) (hkill l hl)
  · ext ⟨w₀, l₀⟩
    refine ⟨fun h ↦ ⟨(0, l₀), Prod.ext (congrArg Prod.fst h).symm rfl⟩, fun ⟨_, hab⟩ ↦ ?_⟩
    change (w₀, (0 : ι → S₀)) = 0
    rw [show w₀ = 0 from (congrArg Prod.fst hab).symm]
    rfl
  · ext ⟨w₀, l₀⟩
    refine ⟨fun h ↦ ⟨(w₀, 0), Prod.ext rfl (congrArg Prod.snd h).symm⟩, fun ⟨_, hab⟩ ↦ ?_⟩
    change ((0 : ι → S₀), l₀) = 0
    rw [show l₀ = 0 from (congrArg Prod.snd hab).symm]
    rfl
  · ext ⟨w₀, l₀⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, rfl⟩, hred⟩
      have hl0 : l₀ = 0 := by
        ext i
        have h2 := congrFun (congrArg Prod.snd hred) i
        simpa [CrystallineDieudonneLift.ofFreeCoord] using h2.symm
      change ((0 : ι → S₀), l₀) = 0
      rw [hl0]
      rfl
    · intro hker
      have hl0 : l₀ = 0 := congrArg Prod.snd hker
      refine ⟨(fun i ↦ Classical.choose (hT.1 (w₀ i)), 0), ⟨_, rfl⟩, ?_⟩
      ext i
      · exact Classical.choose_spec (hT.1 (w₀ i))
      · simp [CrystallineDieudonneLift.ofFreeCoord, hl0]

end GrothendieckMessingEquivalence

/-! ### 4. General-rank ground realizations (`g = 2, 3`) and sharpness counterexamples -/

section GroundRealizationsAndSharpness

private lemma zmodPrimePow_ker_castHom (p n : ℕ) [NeZero n] (hdvd : p ∣ n) :
    Ideal.span {(p : ZMod n)} = RingHom.ker (ZMod.castHom hdvd (ZMod p)) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      map_natCast, ZMod.natCast_self]
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hx_val : (x.val : ZMod n) = x := ZMod.natCast_zmod_val x
    have hcast : (x.val : ZMod p) = 0 := by
      rw [← map_natCast (ZMod.castHom hdvd (ZMod p)) x.val, hx_val, hx]
    rcases (ZMod.natCast_eq_zero_iff x.val p).mp hcast with ⟨q, hq⟩
    rw [← hx_val, hq, Nat.cast_mul, Ideal.mem_span_singleton]
    exact ⟨(q : ZMod n), rfl⟩
private lemma pi_zmodPrimePow_ker_castHom (ι : Type*) (p n : ℕ) [NeZero n] (hdvd : p ∣ n) :
    Ideal.span {(p : ι → ZMod n)} =
      RingHom.ker (RingHom.pi fun i : ι ↦
        (ZMod.castHom hdvd (ZMod p)).comp (Pi.evalRingHom (fun _ : ι ↦ ZMod n) i)) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_natCast]
    ext i
    exact ZMod.natCast_self p
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hcoord : ∀ i : ι, ∃ q : ZMod n, q * (p : ZMod n) = x i := fun i ↦
      Ideal.mem_span_singleton'.mp ((zmodPrimePow_ker_castHom p n hdvd).symm ▸ congrFun hx i)
    exact Ideal.mem_span_singleton'.mpr ⟨fun i ↦ Classical.choose (hcoord i),
      funext fun i ↦ Classical.choose_spec (hcoord i)⟩
private lemma span_singleton_sq_eq_zero {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0) :
    (Ideal.span {x}) ^ 2 = 0 := by
  rw [Ideal.zero_eq_bot, Ideal.span_singleton_pow, hx, Ideal.span_singleton_eq_bot]
/-- Closed ground `DividedPowerThickening` `ℤ/25ℤ →+* ℤ/5ℤ` with square-zero PD ideal `(5)`. -/
noncomputable def zmodTwentyFivePDThickening :
    DividedPowerThickening (ZMod 25) (ZMod 5) where
  proj := ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)
  pdIdeal := Ideal.span {(5 : ZMod 25)}
  dpowStruct := @DividedPowers.OfSquareZero.dividedPowers (ZMod 25) _ _ (Classical.decPred _)
    ((Ideal.span_singleton_pow _ 2).trans
      ((Ideal.span_singleton_eq_bot.mpr (by decide)).trans Ideal.zero_eq_bot.symm))
/-- Closed ground `DividedPowerThickening` `ℤ/49ℤ →+* ℤ/7ℤ` with square-zero PD ideal `(7)`. -/
noncomputable def zmodFortyNinePDThickening :
    DividedPowerThickening (ZMod 49) (ZMod 7) where
  proj := ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7)
  pdIdeal := Ideal.span {(7 : ZMod 49)}
  dpowStruct := @DividedPowers.OfSquareZero.dividedPowers (ZMod 49) _ _ (Classical.decPred _)
    ((Ideal.span_singleton_pow _ 2).trans
      ((Ideal.span_singleton_eq_bot.mpr (by decide)).trans Ideal.zero_eq_bot.symm))
/-- Closed rank-`2` product `DividedPowerThickening` `(Fin 2 → ℤ/25ℤ) →+* (Fin 2 → ℤ/5ℤ)`. -/
noncomputable def rankTwoProdPDThickening :
    DividedPowerThickening (Fin 2 → ZMod 25) (Fin 2 → ZMod 5) where
  proj := RingHom.pi fun i ↦ (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)).comp (Pi.evalRingHom _ i)
  pdIdeal := Ideal.span {(5 : Fin 2 → ZMod 25)}
  dpowStruct := @DividedPowers.OfSquareZero.dividedPowers (Fin 2 → ZMod 25) _ _
    (Classical.decPred _) ((Ideal.span_singleton_pow _ 2).trans
      ((Ideal.span_singleton_eq_bot.mpr
        (funext fun _ ↦ show (5 : ZMod 25) ^ 2 = 0 by decide)).trans Ideal.zero_eq_bot.symm))
/-- Closed rank-`3` product `DividedPowerThickening` `(Fin 3 → ℤ/49ℤ) →+* (Fin 3 → ℤ/7ℤ)`. -/
noncomputable def rankThreeProdPDThickening :
    DividedPowerThickening (Fin 3 → ZMod 49) (Fin 3 → ZMod 7) where
  proj := RingHom.pi fun i ↦ (ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7)).comp (Pi.evalRingHom _ i)
  pdIdeal := Ideal.span {(7 : Fin 3 → ZMod 49)}
  dpowStruct := @DividedPowers.OfSquareZero.dividedPowers (Fin 3 → ZMod 49) _ _
    (Classical.decPred _) ((Ideal.span_singleton_pow _ 2).trans
      ((Ideal.span_singleton_eq_bot.mpr
        (funext fun _ ↦ show (7 : ZMod 49) ^ 2 = 0 by decide)).trans Ideal.zero_eq_bot.symm))
/-- `zmodTwentyFivePDThickening` is a valid nilpotent PD thickening of characteristic `5` and
index `2`. -/
theorem isNilpotentPDThickening_zmodTwentyFive :
    IsNilpotentPDThickening 5 2 zmodTwentyFivePDThickening := by
  classical
  have hdvd : 5 ∣ 25 := by decide
  exact ⟨⟨ZMod.castHom_surjective hdvd, zmodPrimePow_ker_castHom 5 25 hdvd⟩,
    isPDNilpotent_ofSquareZero (span_singleton_sq_eq_zero (by decide)), ZMod.natCast_self 5⟩
/-- `zmodFortyNinePDThickening` is a valid nilpotent PD thickening of characteristic `7` and
index `2`. -/
theorem isNilpotentPDThickening_zmodFortyNine :
    IsNilpotentPDThickening 7 2 zmodFortyNinePDThickening := by
  classical
  have hdvd : 7 ∣ 49 := by decide
  exact ⟨⟨ZMod.castHom_surjective hdvd, zmodPrimePow_ker_castHom 7 49 hdvd⟩,
    isPDNilpotent_ofSquareZero (span_singleton_sq_eq_zero (by decide)), ZMod.natCast_self 7⟩
/-- Closed `0`-binder rank-`2` ground realization of `IsNilpotentPDThickening`. -/
theorem isNilpotentPDThickening_rankTwoProd :
    IsNilpotentPDThickening 5 2 rankTwoProdPDThickening := by
  classical
  have hdvd : 5 ∣ 25 := by decide
  exact ⟨⟨fun y ↦ ⟨fun i ↦ Classical.choose (ZMod.castHom_surjective hdvd (y i)),
      funext fun i ↦ Classical.choose_spec (ZMod.castHom_surjective hdvd (y i))⟩,
    pi_zmodPrimePow_ker_castHom (Fin 2) 5 25 hdvd⟩,
    isPDNilpotent_ofSquareZero (span_singleton_sq_eq_zero
      (funext fun _ ↦ show (5 : ZMod 25) ^ 2 = 0 by decide)), funext fun _ ↦ ZMod.natCast_self 5⟩
/-- Closed `0`-binder rank-`3` ground realization of `IsNilpotentPDThickening`. -/
theorem isNilpotentPDThickening_rankThreeProd :
    IsNilpotentPDThickening 7 2 rankThreeProdPDThickening := by
  classical
  have hdvd : 7 ∣ 49 := by decide
  exact ⟨⟨fun y ↦ ⟨fun i ↦ Classical.choose (ZMod.castHom_surjective hdvd (y i)),
      funext fun i ↦ Classical.choose_spec (ZMod.castHom_surjective hdvd (y i))⟩,
    pi_zmodPrimePow_ker_castHom (Fin 3) 7 49 hdvd⟩,
    isPDNilpotent_ofSquareZero (span_singleton_sq_eq_zero
      (funext fun _ ↦ show (7 : ZMod 49) ^ 2 = 0 by decide)), funext fun _ ↦ ZMod.natCast_self 7⟩
/-- Closed `0`-binder rank-`2` ground realization of `IsExactPDThickening`. -/
theorem isExactPDThickening_rankTwoProd : IsExactPDThickening rankTwoProdPDThickening :=
  isNilpotentPDThickening_rankTwoProd.1
/-- Closed `0`-binder rank-`3` ground realization of `IsExactPDThickening`. -/
theorem isExactPDThickening_rankThreeProd : IsExactPDThickening rankThreeProdPDThickening :=
  isNilpotentPDThickening_rankThreeProd.1
/-- Closed `0`-binder rank-`2` ground realization of `IsPDNilpotent`. -/
theorem isPDNilpotent_rankTwoProd : IsPDNilpotent rankTwoProdPDThickening.dpowStruct 2 :=
  isNilpotentPDThickening_rankTwoProd.2.1
/-- Closed `0`-binder rank-`3` ground realization of `IsPDNilpotent`. -/
theorem isPDNilpotent_rankThreeProd : IsPDNilpotent rankThreeProdPDThickening.dpowStruct 2 :=
  isNilpotentPDThickening_rankThreeProd.2.1
/-- Closed rank-`2` coordinate `DPMorphism`
`rankTwoProdPDThickening → zmodTwentyFivePDThickening`. -/
noncomputable def rankTwoCoordPDHom :
    DividedPowers.DPMorphism rankTwoProdPDThickening.dpowStruct
      zmodTwentyFivePDThickening.dpowStruct :=
  DividedPowers.DPMorphism.fromGens rankTwoProdPDThickening.dpowStruct
    zmodTwentyFivePDThickening.dpowStruct (f := Pi.evalRingHom _ 0) rfl
    (by
      rw [rankTwoProdPDThickening, Ideal.map_span, Set.image_singleton]
      exact le_rfl)
    (fun {m} x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx,
        show Pi.evalRingHom _ (0 : Fin 2) (5 : Fin 2 → ZMod 25) = (5 : ZMod 25) from rfl]
      rcases m with _ | _ | m
      · rw [rankTwoProdPDThickening.dpowStruct.dpow_zero (Ideal.subset_span rfl),
          zmodTwentyFivePDThickening.dpowStruct.dpow_zero (Ideal.subset_span rfl), map_one]
      · rw [rankTwoProdPDThickening.dpowStruct.dpow_one (Ideal.subset_span rfl),
          zmodTwentyFivePDThickening.dpowStruct.dpow_one (Ideal.subset_span rfl),
          Pi.evalRingHom_apply]
        rfl
      · rw [isPDNilpotent_rankTwoProd.2.1 _ (Ideal.subset_span rfl) (m + 1 + 1)
          (Nat.le_add_left 2 m), isNilpotentPDThickening_zmodTwentyFive.2.1.2.1 _
          (Ideal.subset_span rfl) (m + 1 + 1) (Nat.le_add_left 2 m), map_zero])
/-- Closed rank-`3` coordinate `DPMorphism`
`rankThreeProdPDThickening → zmodFortyNinePDThickening`. -/
noncomputable def rankThreeCoordPDHom :
    DividedPowers.DPMorphism rankThreeProdPDThickening.dpowStruct
      zmodFortyNinePDThickening.dpowStruct :=
  DividedPowers.DPMorphism.fromGens rankThreeProdPDThickening.dpowStruct
    zmodFortyNinePDThickening.dpowStruct (f := Pi.evalRingHom _ 0) rfl
    (by
      rw [rankThreeProdPDThickening, Ideal.map_span, Set.image_singleton]
      exact le_rfl)
    (fun {m} x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx,
        show Pi.evalRingHom _ (0 : Fin 3) (7 : Fin 3 → ZMod 49) = (7 : ZMod 49) from rfl]
      rcases m with _ | _ | m
      · rw [rankThreeProdPDThickening.dpowStruct.dpow_zero (Ideal.subset_span rfl),
          zmodFortyNinePDThickening.dpowStruct.dpow_zero (Ideal.subset_span rfl), map_one]
      · rw [rankThreeProdPDThickening.dpowStruct.dpow_one (Ideal.subset_span rfl),
          zmodFortyNinePDThickening.dpowStruct.dpow_one (Ideal.subset_span rfl),
          Pi.evalRingHom_apply]
        rfl
      · rw [isPDNilpotent_rankThreeProd.2.1 _ (Ideal.subset_span rfl) (m + 1 + 1)
          (Nat.le_add_left 2 m), isNilpotentPDThickening_zmodFortyNine.2.1.2.1 _
          (Ideal.subset_span rfl) (m + 1 + 1) (Nat.le_add_left 2 m), map_zero])
/-- Closed `0`-binder rank-`2` ground realization of `IsPDThickeningHom`. -/
theorem isPDThickeningHom_rankTwoCoord :
    IsPDThickeningHom rankTwoProdPDThickening zmodTwentyFivePDThickening
      rankTwoCoordPDHom (Pi.evalRingHom _ 0) :=
  RingHom.ext fun _ ↦ rfl
/-- Closed `0`-binder rank-`3` ground realization of `IsPDThickeningHom`. -/
theorem isPDThickeningHom_rankThreeCoord :
    IsPDThickeningHom rankThreeProdPDThickening zmodFortyNinePDThickening
      rankThreeCoordPDHom (Pi.evalRingHom _ 0) :=
  RingHom.ext fun _ ↦ rfl
/-- Non-diagonal `2 × 2` tangent deformation matrix over `(5) ⊆ ℤ/25ℤ` for a height-`4` (`g = 2`)
Barsotti-Tate lift. -/
def rankTwoTangentMat : Matrix (Fin 2) (Fin 2) (ZMod 25) :=
  Matrix.of ![![(5 : ZMod 25), 10], ![15, 5]]
/-- Non-diagonal `3 × 3` tangent deformation matrix over `(7) ⊆ ℤ/49ℤ` for a height-`6` (`g = 3`)
Barsotti-Tate lift. -/
def rankThreeTangentMat : Matrix (Fin 3) (Fin 3) (ZMod 49) :=
  Matrix.of ![![(7 : ZMod 49), 14, 0], ![0, 7, 21], ![14, 0, 7]]
/-- Closed general-rank (`g = 2`, height `2g = 4`) ground `UniversalVectorExtension` over
`ZMod 25` deformed by `rankTwoTangentMat`. -/
def rankTwoUniversalExtension :
    UniversalVectorExtension (ZMod 25)
      (Fin 2 → ZMod 25) ((Fin 2 → ZMod 25) × (Fin 2 → ZMod 25)) (Fin 2 → ZMod 25) :=
  UniversalVectorExtension.ofGraph (Matrix.toLin' rankTwoTangentMat)
/-- Closed general-rank (`g = 3`, height `2g = 6`) ground `UniversalVectorExtension` over
`ZMod 49` deformed by `rankThreeTangentMat`. -/
def rankThreeUniversalExtension :
    UniversalVectorExtension (ZMod 49)
      (Fin 3 → ZMod 49) ((Fin 3 → ZMod 49) × (Fin 3 → ZMod 49)) (Fin 3 → ZMod 49) :=
  UniversalVectorExtension.ofGraph (Matrix.toLin' rankThreeTangentMat)
/-- Exactness and Grothendieck-Messing admissibility of `rankTwoUniversalExtension`, together with
non-degeneracy (`hodgeFiltration ≠ W_S × {0}`). -/
theorem isAdmissible_and_nontrivial_rankTwoUniversalExtension :
    IsExactUniversalExtension rankTwoUniversalExtension ∧
      IsAdmissibleFiltration zmodTwentyFivePDThickening
        rankTwoUniversalExtension.hodgeFiltration ∧
      rankTwoUniversalExtension.hodgeFiltration ≠
        LinearMap.range (LinearMap.inl (ZMod 25) (Fin 2 → ZMod 25) (Fin 2 → ZMod 25)) := by
  refine ⟨UniversalVectorExtension.isExactUniversalExtension_ofGraph _, ?_, ?_⟩
  · rw [rankTwoUniversalExtension, UniversalVectorExtension.hodgeFiltration_ofGraph_eq_graph]
    refine isAdmissibleFiltration_graph zmodTwentyFivePDThickening ?_
    let hid := DividedPowers.DPMorphism.id zmodTwentyFivePDThickening.dpowStruct
    have hmat : Matrix.map rankTwoTangentMat hid = rankTwoTangentMat := Matrix.ext fun _ _ ↦ rfl
    rw [← hmat]
    refine toLin'_map_mem_idealTangentSubmodule hid fun i j ↦ ?_
    change rankTwoTangentMat i j ∈ Ideal.span {(5 : ZMod 25)}
    rw [Ideal.mem_span_singleton']
    exact (by decide : ∀ i' j', ∃ b : ZMod 25, b * 5 = rankTwoTangentMat i' j') i j
  · intro heq
    have hmem : rankTwoUniversalExtension.hodgeIncl (Pi.single 0 1) ∈
        LinearMap.range (LinearMap.inl (ZMod 25) (Fin 2 → ZMod 25) (Fin 2 → ZMod 25)) :=
      heq ▸ ⟨Pi.single 0 1, rfl⟩
    rcases hmem with ⟨w, hw⟩
    have h2 := congrArg (fun p : (Fin 2 → ZMod 25) × (Fin 2 → ZMod 25) ↦ p.2 0) hw
    simp only [LinearMap.inl_apply, Pi.zero_apply, rankTwoUniversalExtension,
      UniversalVectorExtension.ofGraph_hodgeIncl_apply] at h2
    have hval : Matrix.toLin' rankTwoTangentMat (Pi.single 0 1) 0 = (5 : ZMod 25) := by
      simp [rankTwoTangentMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [hval] at h2
    exact (by decide : (5 : ZMod 25) ≠ 0) h2.symm
/-- Exactness and Grothendieck-Messing admissibility of `rankThreeUniversalExtension`, together
with non-degeneracy (`hodgeFiltration ≠ W_S × {0}`). -/
theorem isAdmissible_and_nontrivial_rankThreeUniversalExtension :
    IsExactUniversalExtension rankThreeUniversalExtension ∧
      IsAdmissibleFiltration zmodFortyNinePDThickening
        rankThreeUniversalExtension.hodgeFiltration ∧
      rankThreeUniversalExtension.hodgeFiltration ≠
        LinearMap.range (LinearMap.inl (ZMod 49) (Fin 3 → ZMod 49) (Fin 3 → ZMod 49)) := by
  refine ⟨UniversalVectorExtension.isExactUniversalExtension_ofGraph _, ?_, ?_⟩
  · rw [rankThreeUniversalExtension, UniversalVectorExtension.hodgeFiltration_ofGraph_eq_graph]
    refine isAdmissibleFiltration_graph zmodFortyNinePDThickening ?_
    let hid := DividedPowers.DPMorphism.id zmodFortyNinePDThickening.dpowStruct
    have hmat : Matrix.map rankThreeTangentMat hid = rankThreeTangentMat := Matrix.ext fun _ _ ↦ rfl
    rw [← hmat]
    refine toLin'_map_mem_idealTangentSubmodule hid fun i j ↦ ?_
    change rankThreeTangentMat i j ∈ Ideal.span {(7 : ZMod 49)}
    rw [Ideal.mem_span_singleton']
    exact (by decide : ∀ i' j', ∃ b : ZMod 49, b * 7 = rankThreeTangentMat i' j') i j
  · intro heq
    have hmem : rankThreeUniversalExtension.hodgeIncl (Pi.single 0 1) ∈
        LinearMap.range (LinearMap.inl (ZMod 49) (Fin 3 → ZMod 49) (Fin 3 → ZMod 49)) :=
      heq ▸ ⟨Pi.single 0 1, rfl⟩
    rcases hmem with ⟨w, hw⟩
    have h2 := congrArg (fun p : (Fin 3 → ZMod 49) × (Fin 3 → ZMod 49) ↦ p.2 0) hw
    simp only [LinearMap.inl_apply, Pi.zero_apply, rankThreeUniversalExtension,
      UniversalVectorExtension.ofGraph_hodgeIncl_apply] at h2
    have hval : Matrix.toLin' rankThreeTangentMat (Pi.single 0 1) 0 = (7 : ZMod 49) := by
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      decide
    rw [hval] at h2
    exact (by decide : (7 : ZMod 49) ≠ 0) h2.symm
/-- Closed `0`-binder rank-`2` ground realization of `IsExactUniversalExtension`. -/
theorem isExactUniversalExtension_rankTwo : IsExactUniversalExtension rankTwoUniversalExtension :=
  isAdmissible_and_nontrivial_rankTwoUniversalExtension.1
/-- Closed `0`-binder rank-`3` ground realization of `IsExactUniversalExtension`. -/
theorem isExactUniversalExtension_rankThree :
    IsExactUniversalExtension rankThreeUniversalExtension :=
  isAdmissible_and_nontrivial_rankThreeUniversalExtension.1
/-- Closed `0`-binder rank-`2` ground realization of `IsAdmissibleFiltration`. -/
theorem isAdmissibleFiltration_rankTwo :
    IsAdmissibleFiltration zmodTwentyFivePDThickening rankTwoUniversalExtension.hodgeFiltration :=
  isAdmissible_and_nontrivial_rankTwoUniversalExtension.2.1
/-- Closed `0`-binder rank-`3` ground realization of `IsAdmissibleFiltration`. -/
theorem isAdmissibleFiltration_rankThree :
    IsAdmissibleFiltration zmodFortyNinePDThickening rankThreeUniversalExtension.hodgeFiltration :=
  isAdmissible_and_nontrivial_rankThreeUniversalExtension.2.1
/-- Closed general-rank (`g = 2`, height `4`) ground `CrystallineDieudonneLift` over
`zmodTwentyFivePDThickening` (`ℤ/25ℤ →+* ℤ/5ℤ`). -/
noncomputable def rankTwoCrystallineLift :
    CrystallineDieudonneLift zmodTwentyFivePDThickening (RingEquiv.refl (ZMod 5))
      (Fin 2 → ZMod 25) (Fin 2 → ZMod 25) ((Fin 2 → ZMod 5) × (Fin 2 → ZMod 5)) :=
  CrystallineDieudonneLift.ofFreeCoord zmodTwentyFivePDThickening (Fin 2)
/-- Closed general-rank (`g = 3`, height `6`) ground `CrystallineDieudonneLift` over
`zmodFortyNinePDThickening` (`ℤ/49ℤ →+* ℤ/7ℤ`). -/
noncomputable def rankThreeCrystallineLift :
    CrystallineDieudonneLift zmodFortyNinePDThickening (RingEquiv.refl (ZMod 7))
      (Fin 3 → ZMod 49) (Fin 3 → ZMod 49) ((Fin 3 → ZMod 7) × (Fin 3 → ZMod 7)) :=
  CrystallineDieudonneLift.ofFreeCoord zmodFortyNinePDThickening (Fin 3)
/-- `rankTwoCrystallineLift` is an exact height-`4` (`g = 2`) crystalline Dieudonne lift. -/
theorem isExactCrystallineLift_rankTwo :
    IsExactCrystallineLift rankTwoCrystallineLift :=
  isExactCrystallineLift_ofFreeCoord zmodTwentyFivePDThickening
    isNilpotentPDThickening_zmodTwentyFive.1 (Fin 2)
/-- `rankThreeCrystallineLift` is an exact height-`6` (`g = 3`) crystalline Dieudonne lift. -/
theorem isExactCrystallineLift_rankThree :
    IsExactCrystallineLift rankThreeCrystallineLift :=
  isExactCrystallineLift_ofFreeCoord zmodFortyNinePDThickening
    isNilpotentPDThickening_zmodFortyNine.1 (Fin 3)
private def unimodularCounterexampleEquiv :
    ((Fin 2 → ℤ) × (Fin 2 → ℤ)) ≃ₗ[ℤ] ((Fin 2 → ℤ) × (Fin 2 → ℤ)) where
  toFun z := (Fin.cases (6 * z.1 0 + z.2 0) (fun j ↦ z.1 j.succ),
    Fin.cases (5 * z.1 0 + z.2 0) (fun j ↦ z.2 j.succ))
  invFun z := (Fin.cases (z.1 0 - z.2 0) (fun j ↦ z.1 j.succ),
    Fin.cases (-5 * z.1 0 + 6 * z.2 0) (fun j ↦ z.2 j.succ))
  map_add' z₁ z₂ := Prod.ext
    (funext (Fin.cases (by simp [mul_add, add_left_comm, add_assoc]) (fun _ ↦ rfl)))
    (funext (Fin.cases (by simp [mul_add, add_left_comm, add_assoc]) (fun _ ↦ rfl)))
  map_smul' r z := Prod.ext
    (funext (Fin.cases (by simp [mul_add, mul_left_comm]) (fun _ ↦ rfl)))
    (funext (Fin.cases (by simp [mul_add, mul_left_comm]) (fun _ ↦ rfl)))
  left_inv z := Prod.ext
    (funext (Fin.cases (by
      dsimp
      ring) (fun _ ↦ rfl)))
    (funext (Fin.cases (by
      dsimp
      ring) (fun _ ↦ rfl)))
  right_inv z := Prod.ext
    (funext (Fin.cases (by
      dsimp
      ring) (fun _ ↦ rfl)))
    (funext (Fin.cases (by
      dsimp
      ring) (fun _ ↦ rfl)))
/-- **Sharpness of PD-nilpotence in Grothendieck-Messing classification**: over `S = ℤ` with the
non-nilpotent ideal `I = (5)` in rank `g = 2`, there exists a direct-summand submodule
`Fil ⊆ (Fin 2 → ℤ) × (Fin 2 → ℤ)` that reduces modulo `(5)` to `W_S × {0}`, yet is not the graph
`LinearMap.graph φ` of any `ℤ`-linear map `φ`. -/
theorem exists_summand_lift_not_graph_without_nilpotence :
    ∃ Fil : Submodule ℤ ((Fin 2 → ℤ) × (Fin 2 → ℤ)),
      (∃ Q : Submodule ℤ ((Fin 2 → ℤ) × (Fin 2 → ℤ)), IsCompl Fil Q) ∧
        Fil ⊔ (Ideal.span {(5 : ℤ)} • ⊤) =
          LinearMap.range (LinearMap.inl ℤ (Fin 2 → ℤ) (Fin 2 → ℤ)) ⊔
            (Ideal.span {(5 : ℤ)} • ⊤) ∧
        ∀ φ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ), Fil ≠ LinearMap.graph φ := by
  let I : Ideal ℤ := Ideal.span {(5 : ℤ)}
  let inlRange := LinearMap.range (LinearMap.inl ℤ (Fin 2 → ℤ) (Fin 2 → ℤ))
  let inrRange := LinearMap.range (LinearMap.inr ℤ (Fin 2 → ℤ) (Fin 2 → ℤ))
  let Fil := Submodule.map unimodularCounterexampleEquiv.toLinearMap inlRange
  let Q := Submodule.map unimodularCounterexampleEquiv.toLinearMap inrRange
  have hgraph0 : LinearMap.graph (0 : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)) = inlRange :=
    LinearMap.graph_eq_range_prod 0
  have hCompl : IsCompl Fil Q :=
    (Submodule.orderIsoMapComap unimodularCounterexampleEquiv).isCompl_iff.mp
      (hgraph0 ▸ isCompl_graph_range_inr (0 : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)))
  refine ⟨Fil, ⟨Q, hCompl⟩, ?_, ?_⟩
  · have h5_mem : (5 : ℤ) ∈ I := Ideal.subset_span rfl
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      let d : (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
        (Fin.cases (w 0) (fun _ ↦ 0), Fin.cases (w 0) (fun _ ↦ 0))
      refine Submodule.mem_sup.mpr ⟨(w, 0), ⟨w, rfl⟩, (5 : ℤ) • d,
        Submodule.smul_mem_smul h5_mem Submodule.mem_top,
        Prod.ext
          (funext (Fin.cases (by
            dsimp [unimodularCounterexampleEquiv, d]
            ring) (fun _ ↦ by simp [unimodularCounterexampleEquiv, d])))
          (funext (Fin.cases (by
            dsimp [unimodularCounterexampleEquiv, d]
            ring) (fun _ ↦ by simp [unimodularCounterexampleEquiv, d])))⟩
    · rintro _ ⟨w, rfl⟩
      let d : (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
        (Fin.cases (-w 0) (fun _ ↦ 0), Fin.cases (-w 0) (fun _ ↦ 0))
      refine Submodule.mem_sup.mpr
        ⟨unimodularCounterexampleEquiv (w, 0), ⟨(w, 0), ⟨w, rfl⟩, rfl⟩, (5 : ℤ) • d,
          Submodule.smul_mem_smul h5_mem Submodule.mem_top,
          Prod.ext
            (funext (Fin.cases (by
              dsimp [unimodularCounterexampleEquiv, d]
              ring) (fun _ ↦ by simp [unimodularCounterexampleEquiv, d])))
            (funext (Fin.cases (by
              dsimp [unimodularCounterexampleEquiv, d]
              ring) (fun _ ↦ by simp [unimodularCounterexampleEquiv, d])))⟩
  · intro φ hEq
    have hmem : unimodularCounterexampleEquiv (Pi.single 0 1, 0) ∈ LinearMap.graph φ :=
      hEq ▸ ⟨(Pi.single 0 1, 0), ⟨Pi.single 0 1, rfl⟩, rfl⟩
    have hg := (LinearMap.mem_graph_iff φ _).mp hmem
    have hfst : (unimodularCounterexampleEquiv (Pi.single 0 1, 0)).1 =
        (6 : ℤ) • Pi.single (0 : Fin 2) (1 : ℤ) :=
      funext (Fin.cases (by simp [unimodularCounterexampleEquiv])
        (fun j ↦ by simp [unimodularCounterexampleEquiv]))
    have hsnd : (unimodularCounterexampleEquiv (Pi.single 0 1, 0)).2 0 = (5 : ℤ) := by
      simp [unimodularCounterexampleEquiv]
    have h0 := congrFun hg 0
    rw [hsnd, hfst, map_smul, Pi.smul_apply, smul_eq_mul] at h0
    omega
/-- **Sharpness of the direct-summand condition in Grothendieck-Messing admissibility**: over the
nilpotent PD thickening `zmodTwentyFivePDThickening` in rank `g = 2`, there exists a submodule
`Fil ⊆ (Fin 2 → ZMod 25) × (Fin 2 → ZMod 25)` reducing modulo `(5)` to `W_S × {0}` that is neither
admissible nor equal to `LinearMap.graph φ` for any `φ`. -/
theorem exists_mod_lift_not_admissible_without_summand :
    ∃ Fil : Submodule (ZMod 25) ((Fin 2 → ZMod 25) × (Fin 2 → ZMod 25)),
      Fil ⊔ (zmodTwentyFivePDThickening.pdIdeal • ⊤) =
        LinearMap.range
          (LinearMap.inl (ZMod 25) (Fin 2 → ZMod 25) (Fin 2 → ZMod 25)) ⊔
          (zmodTwentyFivePDThickening.pdIdeal • ⊤) ∧
      ¬ IsAdmissibleFiltration zmodTwentyFivePDThickening Fil ∧
      ∀ φ : (Fin 2 → ZMod 25) →ₗ[ZMod 25] (Fin 2 → ZMod 25), Fil ≠ LinearMap.graph φ := by
  let inlRange :=
    LinearMap.range (LinearMap.inl (ZMod 25) (Fin 2 → ZMod 25) (Fin 2 → ZMod 25))
  let v₀ : (Fin 2 → ZMod 25) × (Fin 2 → ZMod 25) := (0, Pi.single 0 (5 : ZMod 25))
  let Fil := inlRange ⊔ Submodule.span (ZMod 25) {v₀}
  have hv₀_smul : v₀ ∈ (zmodTwentyFivePDThickening.pdIdeal • ⊤ :
      Submodule (ZMod 25) ((Fin 2 → ZMod 25) × (Fin 2 → ZMod 25))) := by
    have h5 : (5 : ZMod 25) ∈ zmodTwentyFivePDThickening.pdIdeal := Ideal.subset_span rfl
    have hv_eq : v₀ = (5 : ZMod 25) • ((0 : Fin 2 → ZMod 25), Pi.single 0 (1 : ZMod 25)) := by
      ext i
      · simp [v₀]
      · by_cases hi : i = 0
        · subst hi
          simp [v₀]
        · simp [v₀, hi]
    rw [hv_eq]
    exact Submodule.smul_mem_smul h5 Submodule.mem_top
  have hsup : Fil ⊔ (zmodTwentyFivePDThickening.pdIdeal • ⊤) =
      inlRange ⊔ (zmodTwentyFivePDThickening.pdIdeal • ⊤) := by
    refine le_antisymm ?_ (sup_le (le_sup_of_le_left le_sup_left) le_sup_right)
    refine sup_le (sup_le le_sup_left ?_) le_sup_right
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_sup_right hv₀_smul
  have hnot_graph :
      ∀ φ : (Fin 2 → ZMod 25) →ₗ[ZMod 25] (Fin 2 → ZMod 25), Fil ≠ LinearMap.graph φ := by
    intro φ hEq
    have hmem : v₀ ∈ LinearMap.graph φ :=
      hEq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
    have h0 := congrFun ((LinearMap.mem_graph_iff φ v₀).mp hmem) 0
    simp only [v₀, map_zero, Pi.zero_apply, Pi.single_eq_same] at h0
    exact (by decide : (5 : ZMod 25) ≠ 0) h0
  have hnot_adm : ¬ IsAdmissibleFiltration zmodTwentyFivePDThickening Fil := by
    intro hadm
    rcases existsUnique_tangent_of_isAdmissibleFiltration zmodTwentyFivePDThickening
      isNilpotentPDThickening_zmodTwentyFive.2.1 hadm with ⟨φ, ⟨_, hφ⟩, _⟩
    exact hnot_graph φ hφ
  exact ⟨Fil, hsup, hnot_adm, hnot_graph⟩

end GroundRealizationsAndSharpness

end NumberTheory.ShimuraVarieties
