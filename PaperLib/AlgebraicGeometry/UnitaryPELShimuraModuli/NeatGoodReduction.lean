module

public import PaperLib.AlgebraicGeometry.ShimuraVarieties.AdelicQuotient
public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.SimplePELDatum
public import PaperLib.GroupTheory.Torsion.DivisibleStructure
public import PaperLib.NumberTheory.ModularForms.UnitaryGroup
public import PaperLib.NumberTheory.ShimuraVariety.PelStratification.UnitaryDieudonne
public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Morita.Matrix

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.RootsOfUnity.Congruence

/-!
# Neat Level Structures, Split-Prime Decompositions, and Morita–Dieudonné Reduction

Foundational neatness, split-prime local group decompositions, integral self-dual hyperspecial
lattices, Morita idempotent reductions, and modulo-`p` Dieudonné splittings for unitary PEL Shimura
varieties under standard Lean axioms (two-prime Serre–Minkowski neatness and single-prime lift
`eq_one_of_isOfFinOrder_of_prime_pow_dvd_sub_one`, `pelSplitProdGroupEquiv` and
`pelSplitIntegralGroupEquiv`, `IsSelfDualOrderLattice`, `moritaRowFactorEquiv`,
`moritaPDivisibleTowerFactor`, and `splitPrimeDieudonneDecomp`).

## Main declarations

* `UnitaryPELShimura.eq_one_of_isOfFinOrder_of_sub_one_mem_two_primes`,
  `UnitaryPELShimura.eq_one_of_isOfFinOrder_of_prime_pow_dvd_sub_one`,
  `UnitaryPELShimura.isBorelNeat_twoPrimeCongruence`,
  `UnitaryPELShimura.isMulTorsionFree_adelicCongruence_via`,
  `UnitaryPELShimura.stabilizer_eq_bot_adelicCongruence_via`.
* `UnitaryPELShimura.pelSplitProdGroup`, `UnitaryPELShimura.pelSplitProdMultiplier`,
  `UnitaryPELShimura.pelSplitProdGroupEquiv`, `UnitaryPELShimura.pelSplitIntegralGroupEquiv`,
  `UnitaryPELShimura.swapProdMapRingHom`.
* `UnitaryPELShimura.symplecticDualLattice`, `UnitaryPELShimura.IsSelfDualOrderLattice`,
  `UnitaryPELShimura.isSelfDualOrderLattice_of_isSelfDual_altQForm`.
* `UnitaryPELShimura.moritaRowFactorEquiv`, `UnitaryPELShimura.moritaPDivisibleTowerFactor`,
  `UnitaryPELShimura.splitPrimeDieudonneDecomp`, `UnitaryPELShimura.oortUpperSubmodule`.
-/

public section

open Matrix
open scoped Matrix NumberField

namespace UnitaryPELShimura

/-! ### 1. Local & Adelic Neatness and Two-Prime Serre–Minkowski Lemma -/

section TwoPrimeRootsOfUnity

private lemma dvd_prime_of_pow_prime_eq_one_of_ne_one {A : Type*} [CommRing A] [IsDomain A]
    {r : ℕ} {b : A} (hb : b ^ r = 1) (hb1 : b ≠ 1) : b - 1 ∣ (r : A) := by
  have hmul : (b - 1) * ∑ i ∈ Finset.range r, b ^ i = 0 := by rw [mul_geom_sum, hb, sub_self]
  have hsum0 : ∑ i ∈ Finset.range r, b ^ i = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hb1)
  have hdvd : b - 1 ∣ ∑ i ∈ Finset.range r, (b ^ i - 1) :=
    Finset.dvd_sum fun i _ ↦ sub_one_dvd_pow_sub_one b i
  have heq : ∑ i ∈ Finset.range r, (b ^ i - 1) = -(r : A) := by
    rw [Finset.sum_sub_distrib, hsum0, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, zero_sub]
  rwa [heq, dvd_neg] at hdvd

private lemma prime_eq_of_not_isUnit_of_dvd_prime {A : Type*} [CommRing A]
    {ℓ r : ℕ} (hℓ : ℓ.Prime) (hr : r.Prime) (hu : ¬ IsUnit (ℓ : A))
    (hdvd : (ℓ : A) ∣ (r : A)) : ℓ = r := by
  by_contra hne
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hℓ hr).mpr hne)
  have huvA : (u : A) * (ℓ : A) + (v : A) * (r : A) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → A) huv
  exact hu (isUnit_of_dvd_one (huvA ▸ dvd_add (dvd_mul_left _ _) (hdvd.mul_left _)))

/-- **Two-prime root-of-unity rigidity**: in any integral domain `A`, a root
of unity `a : A` satisfying `ℓ₁ ∣ a - 1` and `ℓ₂ ∣ a - 1` for distinct non-unit primes `ℓ₁ ≠ ℓ₂`
must equal `1`. -/
theorem eq_one_of_isOfFinOrder_of_sub_one_mem_two_primes {A : Type*} [CommRing A] [IsDomain A]
    {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hne : ℓ₁ ≠ ℓ₂)
    (hu₁ : ¬ IsUnit (ℓ₁ : A)) (hu₂ : ¬ IsUnit (ℓ₂ : A))
    {a : A} (ha : IsOfFinOrder a) (hd₁ : (ℓ₁ : A) ∣ a - 1) (hd₂ : (ℓ₂ : A) ∣ a - 1) :
    a = 1 := by
  by_contra hne1
  obtain ⟨r, hr, hra⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne1)
  set d := orderOf a / r; set b := a ^ d
  have hord : orderOf b = r := orderOf_pow_orderOf_div ha.orderOf_pos.ne' hra
  have hbr := dvd_prime_of_pow_prime_eq_one_of_ne_one (hord ▸ pow_orderOf_eq_one b)
    fun h1 ↦ hr.ne_one (by rw [← hord, h1, orderOf_one])
  exact hne ((prime_eq_of_not_isUnit_of_dvd_prime hℓ₁ hr hu₁
      ((hd₁.trans (sub_one_dvd_pow_sub_one a d)).trans hbr)).trans
    (prime_eq_of_not_isUnit_of_dvd_prime hℓ₂ hr hu₂
      ((hd₂.trans (sub_one_dvd_pow_sub_one a d)).trans hbr)).symm)

/-- Power-order formulation of `eq_one_of_isOfFinOrder_of_sub_one_mem_two_primes`. -/
theorem eq_one_of_pow_eq_one_of_sub_one_mem_two_primes {A : Type*} [CommRing A] [IsDomain A]
    {ℓ₁ ℓ₂ m : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hne : ℓ₁ ≠ ℓ₂)
    (hu₁ : ¬ IsUnit (ℓ₁ : A)) (hu₂ : ¬ IsUnit (ℓ₂ : A)) {a : A} (hm : m ≠ 0) (ham : a ^ m = 1)
    (hd₁ : (ℓ₁ : A) ∣ a - 1) (hd₂ : (ℓ₂ : A) ∣ a - 1) : a = 1 :=
  eq_one_of_isOfFinOrder_of_sub_one_mem_two_primes hℓ₁ hℓ₂ hne hu₁ hu₂
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero hm, ham⟩) hd₁ hd₂

/-- **Single-prime power lift**: on any `p`-separated characteristic-zero domain, `p ^ k ∣ a - 1`
with `3 ≤ p ^ k` and `IsOfFinOrder a` forces `a = 1`. -/
theorem eq_one_of_isOfFinOrder_of_prime_pow_dvd_sub_one {A : Type*} [CommRing A] [IsDomain A]
    [CharZero A] {p k : ℕ} (hp : p.Prime)
    (hsep : ∀ x : A, (∀ j, (p : A) ^ j ∣ x) → x = 0) (hk : 3 ≤ p ^ k)
    {a : A} (ha : IsOfFinOrder a) (hdvd : (p : A) ^ k ∣ a - 1) : a = 1 :=
  TauCeti.eq_one_of_isOfFinOrder_of_pow_dvd_sub_one hp
    (fun _ _ hxy ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hxy) hsep hk ha hdvd

/-- Power-order formulation of `eq_one_of_isOfFinOrder_of_prime_pow_dvd_sub_one`. -/
theorem eq_one_of_pow_eq_one_of_prime_pow_dvd_sub_one {A : Type*} [CommRing A] [IsDomain A]
    [CharZero A] {p k m : ℕ} (hp : p.Prime)
    (hsep : ∀ x : A, (∀ j, (p : A) ^ j ∣ x) → x = 0) (hk : 3 ≤ p ^ k)
    {a : A} (hm : m ≠ 0) (ham : a ^ m = 1) (hdvd : (p : A) ^ k ∣ a - 1) : a = 1 :=
  eq_one_of_isOfFinOrder_of_prime_pow_dvd_sub_one hp hsep hk
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero hm, ham⟩) hdvd

end TwoPrimeRootsOfUnity

section BorelNeatAdelic

private lemma six_le_mul_of_primes_ne {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime)
    (hne : ℓ₁ ≠ ℓ₂) : 6 ≤ ℓ₁ * ℓ₂ := by
  have := hℓ₁.two_le; have := hℓ₂.two_le
  by_cases h : ℓ₁ = 2
  · subst h; nlinarith [show 3 ≤ ℓ₂ by omega]
  · nlinarith [show 3 ≤ ℓ₁ by omega]

section NeatI
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Intersection of two distinct prime-level principal congruence subgroups equals level `ℓ₁ * ℓ₂`.
-/
theorem principalCongruenceSubgroupZMod_inf_eq_mul {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime)
    (hne : ℓ₁ ≠ ℓ₂) :
    Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I ℓ₁ ⊓
      Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I ℓ₂ =
        Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I (ℓ₁ * ℓ₂) := by
  rw [← Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_lcm,
    ((Nat.coprime_primes hℓ₁ hℓ₂).mpr hne).lcm_eq_mul]

/-- **Two-prime Borel neatness**: `Γ_I(ℓ₁) ∩ Γ_I(ℓ₂)` (`ℓ₁ ≠ ℓ₂` prime) is Borel neat. -/
theorem isBorelNeat_twoPrimeCongruence {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime)
    (hne : ℓ₁ ≠ ℓ₂) :
    Matrix.GeneralLinearGroup.IsBorelNeat
      (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I ℓ₁ ⊓
        Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I ℓ₂) := by
  rw [principalCongruenceSubgroupZMod_inf_eq_mul hℓ₁ hℓ₂ hne]
  exact Matrix.GeneralLinearGroup.isBorelNeat_principalCongruenceSubgroupZMod
    (le_trans (by decide : 3 ≤ 6) (six_le_mul_of_primes_ne hℓ₁ hℓ₂ hne))

/-- If `K ≤ Δ.comap f` for a Borel neat subgroup `Δ ≤ GL(I, ℤ)`, then `(adelicCongruenceSubgroup
ι K g).map (f.comp ι)` is Borel neat. -/
theorem isBorelNeat_map_adelicCongruence_of_le {Γ Gf : Type*} [Group Γ] [Group Gf]
    (ι : Γ →* Gf) (f : Gf →* Matrix.GeneralLinearGroup I ℤ) (K : Subgroup Gf) (g : Gf)
    {Δ : Subgroup (Matrix.GeneralLinearGroup I ℤ)} (hK : K ≤ Δ.comap f)
    (hΔ : Matrix.GeneralLinearGroup.IsBorelNeat Δ) :
    Matrix.GeneralLinearGroup.IsBorelNeat
      ((TauCeti.adelicCongruenceSubgroup ι K g).map (f.comp ι)) := by
  refine (hΔ.map_conj (f g)).mono ?_; rintro _ ⟨γ, hγ, rfl⟩
  rw [SetLike.mem_coe, TauCeti.mem_adelicCongruenceSubgroup_iff] at hγ
  have hmem : (f g)⁻¹ * (f.comp ι) γ * f g ∈ Δ := by simpa [Subgroup.mem_comap] using hK hγ
  exact Subgroup.mem_map.mpr ⟨_, hmem, by simp [MulAut.conj_apply, mul_assoc]⟩

/-- Any subgroup mapping injectively into a Borel neat subgroup of `GL(I, ℤ)` is torsion-free. -/
theorem isMulTorsionFree_of_map_isBorelNeat {G : Type*} [Group G]
    {f : G →* Matrix.GeneralLinearGroup I ℤ} (hf : Function.Injective f) {Λ : Subgroup G}
    (hΛ : Matrix.GeneralLinearGroup.IsBorelNeat (Λ.map f)) : IsMulTorsionFree Λ := by
  have htf := hΛ.isMulTorsionFree
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun x hx1 hfin ↦ ?_
  let y : Λ.map f := ⟨f x.1, Subgroup.mem_map_of_mem f x.2⟩
  have hy1 : y ≠ 1 := fun hy ↦ hx1 (Subtype.ext (hf (by simpa [y] using congrArg Subtype.val hy)))
  obtain ⟨m, hm0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  refine not_isOfFinOrder_of_isMulTorsionFree hy1
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm0, Subtype.ext ?_⟩)
  have hpow' : x.1 ^ m = 1 := by simpa using congrArg Subtype.val hpow
  change (f x.1) ^ m = 1; rw [← map_pow, hpow', map_one]

/-- **Adelic torsion-freeness via `f ∘ ι`**: if `f ∘ ι` is injective into `GL(I, ℤ)` and
`f(K) ≤ Γ_I(N)` (`3 ≤ N`), then `TauCeti.adelicCongruenceSubgroup ι K g` is torsion-free. -/
theorem isMulTorsionFree_adelicCongruence_via {Γ Gf : Type*} [Group Γ] [Group Gf]
    {ι : Γ →* Gf} {f : Gf →* Matrix.GeneralLinearGroup I ℤ}
    (hcomp : Function.Injective (f.comp ι)) {K : Subgroup Gf} (g : Gf) {N : ℕ} (hN : 3 ≤ N)
    (hK : K ≤ (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I N).comap f) :
    IsMulTorsionFree (TauCeti.adelicCongruenceSubgroup ι K g) :=
  isMulTorsionFree_of_map_isBorelNeat hcomp (isBorelNeat_map_adelicCongruence_of_le ι f K g hK
    (Matrix.GeneralLinearGroup.isBorelNeat_principalCongruenceSubgroupZMod hN))

/-- **Principal-level adelic torsion-freeness** for injective `ι : Γ →* GL(I, ℤ)` and
`K ≤ principalCongruenceSubgroupZMod I N` (`3 ≤ N`). -/
theorem isMulTorsionFree_adelicCongruence_of_principal {Γ : Type*} [Group Γ]
    {ι : Γ →* Matrix.GeneralLinearGroup I ℤ} (hι : Function.Injective ι)
    {K : Subgroup (Matrix.GeneralLinearGroup I ℤ)} (g : Matrix.GeneralLinearGroup I ℤ)
    {N : ℕ} (hN : 3 ≤ N) (hK : K ≤ Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I N) :
    IsMulTorsionFree (TauCeti.adelicCongruenceSubgroup ι K g) :=
  isMulTorsionFree_adelicCongruence_via (f := MonoidHom.id _) hι g hN hK

/-- Two-prime specialization of `isMulTorsionFree_adelicCongruence_of_principal`. -/
theorem isMulTorsionFree_adelicCongruence_of_twoPrime {Γ : Type*} [Group Γ]
    {ι : Γ →* Matrix.GeneralLinearGroup I ℤ} (hι : Function.Injective ι)
    {K : Subgroup (Matrix.GeneralLinearGroup I ℤ)} (g : Matrix.GeneralLinearGroup I ℤ)
    {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hne : ℓ₁ ≠ ℓ₂)
    (hK : K ≤ Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I ℓ₁ ⊓
      Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I ℓ₂) :
    IsMulTorsionFree (TauCeti.adelicCongruenceSubgroup ι K g) :=
  isMulTorsionFree_of_map_isBorelNeat hι
    (isBorelNeat_map_adelicCongruence_of_le ι (MonoidHom.id _) K g (by simpa using hK)
      (isBorelNeat_twoPrimeCongruence hℓ₁ hℓ₂ hne))

/-- **Free action via `TauCeti.adelicCongruenceSubgroup`**: when `f ∘ ι` is injective into
`GL(I, ℤ)` and `f(K) ≤ Γ_I(N)` (`3 ≤ N`), stabilizers at finite-stabilizer points are trivial. -/
theorem stabilizer_eq_bot_adelicCongruence_via {Γ Gf Y : Type*} [Group Γ] [Group Gf]
    [MulAction Γ Y] {ι : Γ →* Gf} {f : Gf →* Matrix.GeneralLinearGroup I ℤ}
    (hcomp : Function.Injective (f.comp ι)) {K : Subgroup Gf} (g : Gf) {N : ℕ} (hN : 3 ≤ N)
    (hK : K ≤ (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I N).comap f)
    (y : Y) [Finite (MulAction.stabilizer Γ y)] :
    MulAction.stabilizer (TauCeti.adelicCongruenceSubgroup ι K g) y = ⊥ :=
  Matrix.GeneralLinearGroup.IsBorelNeat.stabilizer_eq_bot_of_finite_stabilizer hcomp
    (isBorelNeat_map_adelicCongruence_of_le ι f K g hK
      (Matrix.GeneralLinearGroup.isBorelNeat_principalCongruenceSubgroupZMod hN)) y

/-- Free action for `ι : Γ →* GL(I, ℤ)` and `K ≤ principalCongruenceSubgroupZMod I N` (`3 ≤ N`).
-/
theorem stabilizer_eq_bot_adelicCongruence_of_principal {Γ Y : Type*} [Group Γ] [MulAction Γ Y]
    {ι : Γ →* Matrix.GeneralLinearGroup I ℤ} (hι : Function.Injective ι)
    {K : Subgroup (Matrix.GeneralLinearGroup I ℤ)} (g : Matrix.GeneralLinearGroup I ℤ)
    {N : ℕ} (hN : 3 ≤ N) (hK : K ≤ Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I N)
    (y : Y) [Finite (MulAction.stabilizer Γ y)] :
    MulAction.stabilizer (TauCeti.adelicCongruenceSubgroup ι K g) y = ⊥ :=
  stabilizer_eq_bot_adelicCongruence_via (f := MonoidHom.id _) hι g hN hK y

/-- Two-prime free action for `ι : Γ →* GL(I, ℤ)` and `K ≤ Γ_I(ℓ₁) ∩ Γ_I(ℓ₂)`. -/
theorem stabilizer_eq_bot_adelicCongruence_of_twoPrime {Γ Y : Type*} [Group Γ] [MulAction Γ Y]
    {ι : Γ →* Matrix.GeneralLinearGroup I ℤ} (hι : Function.Injective ι)
    {K : Subgroup (Matrix.GeneralLinearGroup I ℤ)} (g : Matrix.GeneralLinearGroup I ℤ)
    {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hne : ℓ₁ ≠ ℓ₂)
    (hK : K ≤ Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I ℓ₁ ⊓
      Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod I ℓ₂)
    (y : Y) [Finite (MulAction.stabilizer Γ y)] :
    MulAction.stabilizer (TauCeti.adelicCongruenceSubgroup ι K g) y = ⊥ :=
  Matrix.GeneralLinearGroup.IsBorelNeat.stabilizer_eq_bot_of_finite_stabilizer hι
    (isBorelNeat_map_adelicCongruence_of_le ι (MonoidHom.id _) K g (by simpa using hK)
      (isBorelNeat_twoPrimeCongruence hℓ₁ hℓ₂ hne)) y
end NeatI

/-- Sharpness witnesses for Part 1: two-prime rigidity on `ℤ`, failure of neatness and adelic
torsion-freeness at `N = 2`, and `jordanNegUnipotent` separating torsion-freeness from neatness. -/
theorem levelTwo_nonNeat_and_jordanNegUnipotent_witness :
    ((∀ a : ℤ, IsOfFinOrder a → (2 : ℤ) ∣ a - 1 → (3 : ℤ) ∣ a - 1 → a = 1) ∧
      (IsOfFinOrder (-1 : ℤ) ∧ (2 : ℤ) ∣ (-1 : ℤ) - 1 ∧ (-1 : ℤ) ≠ 1)) ∧
    ¬ Matrix.GeneralLinearGroup.IsBorelNeat
        (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 2) 2) ∧
    ¬ IsMulTorsionFree (TauCeti.adelicCongruenceSubgroup
        (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) ℤ))
        (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 2) 2) 1) ∧
    (IsMulTorsionFree (Subgroup.zpowers Matrix.GeneralLinearGroup.jordanNegUnipotent) ∧
      ¬ Matrix.GeneralLinearGroup.IsBorelNeat
        (Subgroup.zpowers Matrix.GeneralLinearGroup.jordanNegUnipotent) ∧
      Matrix.GeneralLinearGroup.jordanNegUnipotent ^ 2 ∈
        Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 2) 2 ∧
      Matrix.GeneralLinearGroup.jordanNegUnipotent ∉
        Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 2) 2) := by
  have hnotU : ∀ n : ℕ, 2 ≤ n → ¬ IsUnit (n : ℤ) := fun n hn hu ↦ by
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  have htwo : ∀ a : ℤ, IsOfFinOrder a → (2 : ℤ) ∣ a - 1 → (3 : ℤ) ∣ a - 1 → a = 1 :=
    fun a ha h2 h3 ↦ eq_one_of_isOfFinOrder_of_sub_one_mem_two_primes Nat.prime_two
      Nat.prime_three (by decide) (hnotU 2 (by decide)) (hnotU 3 (by decide)) ha h2 h3
  have hadel : ¬ IsMulTorsionFree (TauCeti.adelicCongruenceSubgroup
      (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) ℤ))
      (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 2) 2) 1) := by
    rw [TauCeti.adelicCongruenceSubgroup_one, Subgroup.comap_id]
    exact Matrix.GeneralLinearGroup.not_isMulTorsionFree_principalCongruenceSubgroupZMod_two
  have hsq : Matrix.GeneralLinearGroup.jordanNegUnipotent ^ 2 ∈
      Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 2) 2 := by
    rw [Matrix.GeneralLinearGroup.mem_principalCongruenceSubgroupZMod_iff_dvd]
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.GeneralLinearGroup.jordanNegUnipotent_def, Matrix.mul_apply]
  have hnmem : Matrix.GeneralLinearGroup.jordanNegUnipotent ∉
      Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 2) 2 := fun hmem ↦ by
    have h01 := (Matrix.GeneralLinearGroup.mem_principalCongruenceSubgroupZMod_iff_dvd.mp hmem) 0 1
    simp [Matrix.GeneralLinearGroup.jordanNegUnipotent_def] at h01
  refine ⟨⟨htwo, ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by norm_num⟩,
      ⟨-1, by norm_num⟩, by decide⟩⟩,
    Matrix.GeneralLinearGroup.not_isBorelNeat_principalCongruenceSubgroupZMod_fin_two_two,
    hadel, Matrix.GeneralLinearGroup.isMulTorsionFree_zpowers_jordanNegUnipotent,
    Matrix.GeneralLinearGroup.not_isBorelNeat_zpowers_jordanNegUnipotent, hsq, hnmem⟩

end BorelNeatAdelic

/-! ### 2. Split-Prime `p = u u^c` Group Decomposition & Integral Self-Dual Datum -/

section SplitPrimeProdGroup

private lemma fst_unitsMap_diag {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (c : Kˣ) :
    (Units.map (UnitarySimilitude.SwapProd.diagRingHom.comp (algebraMap K R)).toMonoidHom c :
      UnitarySimilitude.SwapProd R).fst = algebraMap K R (c : K) := by
  simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe, RingHom.coe_comp,
    Function.comp_apply, UnitarySimilitude.SwapProd.fst_diagRingHom]

private lemma gu_snd_eq_of_mem {ι K : Type*} [CommRing K] {R : ι → Type*}
    [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {n : ℕ} [NeZero n]
    {J₁ : ∀ j : ι, GL (Fin n) (R j)} {g : ∀ j : ι, UnitarySimilitude.GU
      (UnitarySimilitude.SwapProd.skewForm (J₁ j : Matrix (Fin n) (Fin n) (R j)))} {c : Kˣ}
    (h : ∀ j : ι, let : Nonempty (Fin n) := ⟨0⟩
      UnitarySimilitude.similitude (UnitarySimilitude.SwapProd.skewForm
        (J₁ j : Matrix (Fin n) (Fin n) (R j))) (g j) = Units.map
        ((UnitarySimilitude.SwapProd.diagRingHom.comp (algebraMap K (R j))).toMonoidHom) c)
    (j : ι) : let : Nonempty (Fin n) := ⟨0⟩
    (UnitarySimilitude.guSwapProdMulEquiv (J₁ j) (g j)).2 =
      Units.map (algebraMap K (R j)).toMonoidHom c := by
  let : Nonempty (Fin n) := ⟨0⟩
  refine Units.ext ?_; rw [UnitarySimilitude.guSwapProdMulEquiv_apply_snd, h j]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
    UnitarySimilitude.SwapProd.fstRingHom_apply, RingHom.coe_comp, Function.comp_apply,
    UnitarySimilitude.SwapProd.fst_diagRingHom]

/-- Split-prime product similitude group at places `j : ι` over `u`, consisting of tuples in
`∏ j, GU (SwapProd.skewForm (J₁ j))` sharing a common `Kˣ` similitude multiplier. -/
@[expose]
def pelSplitProdGroup {ι : Type*} (K : Type*) [CommRing K] (R : ι → Type*)
    [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {n : ℕ} [NeZero n]
    (J₁ : ∀ j : ι, GL (Fin n) (R j)) :
    Subgroup (∀ j : ι, UnitarySimilitude.GU (UnitarySimilitude.SwapProd.skewForm
      (J₁ j : Matrix (Fin n) (Fin n) (R j)))) where
  carrier := {g | ∃ c : Kˣ, ∀ j : ι, let : Nonempty (Fin n) := ⟨0⟩
    UnitarySimilitude.similitude (UnitarySimilitude.SwapProd.skewForm
      (J₁ j : Matrix (Fin n) (Fin n) (R j))) (g j) = Units.map
      ((UnitarySimilitude.SwapProd.diagRingHom.comp (algebraMap K (R j))).toMonoidHom) c}
  one_mem' := ⟨1, fun j ↦ by let : Nonempty (Fin n) := ⟨0⟩; simp⟩
  mul_mem' := by
    rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩; refine ⟨ca * cb, fun j ↦ ?_⟩
    let : Nonempty (Fin n) := ⟨0⟩; simp only [Pi.mul_apply, map_mul, ha j, hb j]
  inv_mem' := by
    rintro a ⟨ca, ha⟩; refine ⟨ca⁻¹, fun j ↦ ?_⟩
    let : Nonempty (Fin n) := ⟨0⟩; simp only [Pi.inv_apply, map_inv, ha j]

/-- Definitional unfolding of `pelSplitProdGroup`. -/
theorem pelSplitProdGroup_def {ι : Type*} (K : Type*) [CommRing K] (R : ι → Type*)
    [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {n : ℕ} [NeZero n]
    (J₁ : ∀ j : ι, GL (Fin n) (R j)) :
    (pelSplitProdGroup K R J₁ : Set (∀ j : ι, UnitarySimilitude.GU
      (UnitarySimilitude.SwapProd.skewForm (J₁ j : Matrix (Fin n) (Fin n) (R j))))) =
      {g | ∃ c : Kˣ, ∀ j : ι, let : Nonempty (Fin n) := ⟨0⟩
        UnitarySimilitude.similitude (UnitarySimilitude.SwapProd.skewForm
          (J₁ j : Matrix (Fin n) (Fin n) (R j))) (g j) = Units.map
          ((UnitarySimilitude.SwapProd.diagRingHom.comp (algebraMap K (R j))).toMonoidHom) c} := rfl

section SplitMemAPI
variable {ι K : Type*} [CommRing K] {R : ι → Type*} [∀ j, CommRing (R j)]
  [∀ j, Algebra K (R j)] {n : ℕ} [NeZero n] {J₁ : ∀ j : ι, GL (Fin n) (R j)}
/-- Membership characterization for `pelSplitProdGroup`. -/
@[simp, grind =]
theorem mem_pelSplitProdGroup_iff (g : ∀ j : ι, UnitarySimilitude.GU
    (UnitarySimilitude.SwapProd.skewForm (J₁ j : Matrix (Fin n) (Fin n) (R j)))) :
    g ∈ pelSplitProdGroup K R J₁ ↔ ∃ c : Kˣ, ∀ j : ι, let : Nonempty (Fin n) := ⟨0⟩
      UnitarySimilitude.similitude (UnitarySimilitude.SwapProd.skewForm
        (J₁ j : Matrix (Fin n) (Fin n) (R j))) (g j) = Units.map
        ((UnitarySimilitude.SwapProd.diagRingHom.comp (algebraMap K (R j))).toMonoidHom) c :=
          Iff.rfl

/-- Characterization of `pelSplitProdGroup` via `UnitarySimilitude.guSwapProdMulEquiv`. -/
theorem mem_pelSplitProdGroup_iff_guSwapProdMulEquiv (g : ∀ j : ι, UnitarySimilitude.GU
    (UnitarySimilitude.SwapProd.skewForm (J₁ j : Matrix (Fin n) (Fin n) (R j)))) :
    g ∈ pelSplitProdGroup K R J₁ ↔ ∃ c : Kˣ, ∀ j : ι, let : Nonempty (Fin n) := ⟨0⟩
      (UnitarySimilitude.guSwapProdMulEquiv (J₁ j) (g j)).2 =
        Units.map (algebraMap K (R j)).toMonoidHom c := by
  let : Nonempty (Fin n) := ⟨0⟩
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun j ↦ gu_snd_eq_of_mem hc j⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun j ↦ Units.ext ?_⟩⟩
  have hfst : (UnitarySimilitude.similitude _ (g j) :
      UnitarySimilitude.SwapProd (R j)).fst = algebraMap K (R j) (c : K) := by
    simpa [UnitarySimilitude.guSwapProdMulEquiv_apply_snd] using congrArg Units.val (hc j)
  have hstar :=
    UnitarySimilitude.SwapProd.star_eq_self_iff.mp (UnitarySimilitude.star_similitude (g j))
  apply UnitarySimilitude.SwapProd.ext
  · rw [hfst, fst_unitsMap_diag]
  · rw [← hstar, hfst]
    simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      RingHom.coe_comp, Function.comp_apply, UnitarySimilitude.SwapProd.snd_diagRingHom]
end SplitMemAPI

section SplitProdEquivAPI
variable {ι : Type*} [Nonempty ι] (K : Type*) [CommRing K] (R : ι → Type*)
  [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, FaithfulSMul K (R j)]
  {n : ℕ} [NeZero n] (J₁ : ∀ j : ι, GL (Fin n) (R j))
/-- Common `Kˣ`-valued similitude character on `pelSplitProdGroup K R J₁`. -/
@[expose]
noncomputable def pelSplitProdMultiplier : pelSplitProdGroup K R J₁ →* Kˣ where
  toFun g := g.2.choose
  map_one' := by
    inhabit ι; let : Nonempty (Fin n) := ⟨0⟩
    have h1 := gu_snd_eq_of_mem (1 : pelSplitProdGroup K R J₁).2.choose_spec default
    simp only [OneMemClass.coe_one, Pi.one_apply, map_one, Prod.snd_one] at h1
    have hv := congrArg (Units.val : (R default)ˣ → R default) h1
    simp only [Units.val_one, Units.coe_map, MonoidHom.coe_ofClass,
      RingHom.toMonoidHom_eq_coe] at hv
    exact Units.ext (FaithfulSMul.algebraMap_injective K (R default) (by simpa using hv.symm))
  map_mul' a b := by
    inhabit ι; let : Nonempty (Fin n) := ⟨0⟩
    have hmem : ∀ x : pelSplitProdGroup K R J₁,
        (UnitarySimilitude.guSwapProdMulEquiv (J₁ default) (x.1 default)).2 =
          Units.map (algebraMap K (R default)).toMonoidHom x.2.choose :=
      fun x ↦ gu_snd_eq_of_mem x.2.choose_spec default
    have hab := hmem (a * b)
    have hmul : (a * b).1 default = a.1 default * b.1 default := rfl
    rw [hmul, map_mul, Prod.snd_mul, hmem a, hmem b, ← map_mul] at hab
    have hv : algebraMap K (R default) (((a * b).2.choose : Kˣ) : K) =
        algebraMap K (R default) (((a.2.choose * b.2.choose : Kˣ) : K)) := by
      simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe] using
        (congrArg (Units.val : (R default)ˣ → R default) hab).symm
    exact Units.ext (FaithfulSMul.algebraMap_injective K (R default) hv)

/-- Specification of `pelSplitProdMultiplier` on each place `j : ι`. -/
@[simp]
theorem pelSplitProdMultiplier_spec (g : pelSplitProdGroup K R J₁) (j : ι) :
    let : Nonempty (Fin n) := ⟨0⟩
    UnitarySimilitude.similitude (UnitarySimilitude.SwapProd.skewForm
      (J₁ j : Matrix (Fin n) (Fin n) (R j))) (g.1 j) = Units.map
      ((UnitarySimilitude.SwapProd.diagRingHom.comp (algebraMap K (R j))).toMonoidHom)
      (pelSplitProdMultiplier K R J₁ g) := g.2.choose_spec j

/-- **Split-prime PEL group decomposition**: for nonempty `ι` and `0 < n` (`[NeZero n]`),
`pelSplitProdGroup K R J₁ ≃* Kˣ × (∀ j : ι, GL (Fin n) (R j))`. -/
@[expose]
noncomputable def pelSplitProdGroupEquiv :
    pelSplitProdGroup K R J₁ ≃* Kˣ × (∀ j : ι, GL (Fin n) (R j)) where
  toFun g := (pelSplitProdMultiplier K R J₁ g, fun j ↦ let : Nonempty (Fin n) := ⟨0⟩
    (UnitarySimilitude.guSwapProdMulEquiv (J₁ j) (g.1 j)).1)
  invFun p := let : Nonempty (Fin n) := ⟨0⟩
    ⟨fun j ↦ (UnitarySimilitude.guSwapProdMulEquiv (J₁ j)).symm
      (p.2 j, Units.map (algebraMap K (R j)).toMonoidHom p.1),
      (mem_pelSplitProdGroup_iff_guSwapProdMulEquiv _).mpr ⟨p.1, fun j ↦ by simp⟩⟩
  left_inv g := by
    let : Nonempty (Fin n) := ⟨0⟩; apply Subtype.ext; funext j
    have h2 := (gu_snd_eq_of_mem (pelSplitProdMultiplier_spec K R J₁ g) j).symm
    dsimp only; rw [h2]; exact (UnitarySimilitude.guSwapProdMulEquiv (J₁ j)).symm_apply_apply _
  right_inv p := by
    let : Nonempty (Fin n) := ⟨0⟩; apply Prod.ext
    · inhabit ι
      let g : pelSplitProdGroup K R J₁ := ⟨fun j ↦ (UnitarySimilitude.guSwapProdMulEquiv
        (J₁ j)).symm (p.2 j, Units.map (algebraMap K (R j)).toMonoidHom p.1),
        (mem_pelSplitProdGroup_iff_guSwapProdMulEquiv _).mpr ⟨p.1, fun j ↦ by simp⟩⟩
      have h2 := gu_snd_eq_of_mem (pelSplitProdMultiplier_spec K R J₁ g) default
      have hs : (UnitarySimilitude.guSwapProdMulEquiv (J₁ default) (g.1 default)).2 =
          Units.map (algebraMap K (R default)).toMonoidHom p.1 :=
        congrArg Prod.snd ((UnitarySimilitude.guSwapProdMulEquiv (J₁ default)).apply_symm_apply _)
      have hv := congrArg (Units.val : (R default)ˣ → R default) (hs.symm.trans h2)
      simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe] at hv
      exact Units.ext (FaithfulSMul.algebraMap_injective K (R default) hv.symm)
    · funext j; simp
  map_mul' a b := by
    let : Nonempty (Fin n) := ⟨0⟩
    refine Prod.ext (map_mul (pelSplitProdMultiplier K R J₁) a b) (funext fun j ↦ ?_)
    change (UnitarySimilitude.guSwapProdMulEquiv (J₁ j) (a.1 j * b.1 j)).1 = _; rw [map_mul]; rfl

/-- Multiplier coordinate of `pelSplitProdGroupEquiv`. -/
@[simp]
theorem pelSplitProdGroupEquiv_apply_fst (g : pelSplitProdGroup K R J₁) :
    (pelSplitProdGroupEquiv K R J₁ g).1 = pelSplitProdMultiplier K R J₁ g := rfl

/-- `GL (Fin n) (R j)` coordinate of `pelSplitProdGroupEquiv`. -/
@[simp]
theorem pelSplitProdGroupEquiv_apply_snd (g : pelSplitProdGroup K R J₁) (j : ι) :
    (pelSplitProdGroupEquiv K R J₁ g).2 j =
      GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R j)) (g.1 j).1 := by
  let : Nonempty (Fin n) := ⟨0⟩
  exact UnitarySimilitude.guSwapProdMulEquiv_apply_fst (J₁ j) (g.1 j)

/-- Inverse component formula for `pelSplitProdGroupEquiv`. -/
@[simp]
theorem pelSplitProdGroupEquiv_symm_coe (p : Kˣ × (∀ j : ι, GL (Fin n) (R j))) (j : ι) :
    (((pelSplitProdGroupEquiv K R J₁).symm p).1 j).1 =
      UnitarySimilitude.SwapProd.pairGL (p.2 j)
        (UnitarySimilitude.splitCompanionGL (J₁ j) (p.2 j)
          (Units.map (algebraMap K (R j)).toMonoidHom p.1)) := by
  let : Nonempty (Fin n) := ⟨0⟩
  exact UnitarySimilitude.guSwapProdMulEquiv_symm_coe (J₁ j)
    (p.2 j, Units.map (algebraMap K (R j)).toMonoidHom p.1)

/-- Unitary kernel isomorphism: `ker (pelSplitProdMultiplier K R J₁) ≃* ∀ j, GL (Fin n) (R j)`. -/
@[expose]
noncomputable def pelSplitProdUnitKerEquiv :
    (pelSplitProdMultiplier K R J₁).ker ≃* (∀ j : ι, GL (Fin n) (R j)) where
  toFun g j := (pelSplitProdGroupEquiv K R J₁ g.1).2 j
  invFun h := ⟨(pelSplitProdGroupEquiv K R J₁).symm (1, h), by
    rw [MonoidHom.mem_ker, ← pelSplitProdGroupEquiv_apply_fst]
    exact congrArg Prod.fst ((pelSplitProdGroupEquiv K R J₁).apply_symm_apply (1, h))⟩
  left_inv g := Subtype.ext <| by
    have hg1 : (pelSplitProdGroupEquiv K R J₁ g.1).1 = 1 := MonoidHom.mem_ker.mp g.2
    calc (pelSplitProdGroupEquiv K R J₁).symm (1, fun j ↦ (pelSplitProdGroupEquiv K R J₁ g.1).2 j)
        = (pelSplitProdGroupEquiv K R J₁).symm (pelSplitProdGroupEquiv K R J₁ g.1) := by
          congr 1; exact Prod.ext hg1.symm rfl
      _ = g.1 := (pelSplitProdGroupEquiv K R J₁).symm_apply_apply g.1
  right_inv h := funext fun j ↦
    congrArg (fun x : Kˣ × (∀ j : ι, GL (Fin n) (R j)) ↦ x.2 j)
      ((pelSplitProdGroupEquiv K R J₁).apply_symm_apply (1, h))
  map_mul' a b := funext fun j ↦ by
    change (pelSplitProdGroupEquiv K R J₁ (a.1 * b.1)).2 j = _; rw [map_mul]; rfl
end SplitProdEquivAPI

/-- Unit subgroup `U₁` split-prime product isomorphism:
`∏ j, U (SwapProd.skewForm (J₁ j)) ≃* ∏ j, GL (Fin n) (R j)` via `uSwapProdMulEquiv`. -/
@[expose]
def pelSplitUnitDirectEquiv {ι : Type*} (R : ι → Type*) [∀ j, CommRing (R j)]
    {n : ℕ} (J₁ : ∀ j : ι, GL (Fin n) (R j)) :
    (∀ j : ι, UnitarySimilitude.U
      (UnitarySimilitude.SwapProd.skewForm (J₁ j : Matrix (Fin n) (Fin n) (R j)))) ≃*
      (∀ j : ι, GL (Fin n) (R j)) :=
  MulEquiv.piCongrRight fun j ↦ UnitarySimilitude.uSwapProdMulEquiv (J₁ j)

/-- Coordinate evaluation of `pelSplitUnitDirectEquiv`. -/
@[simp]
theorem pelSplitUnitDirectEquiv_apply {ι : Type*} (R : ι → Type*) [∀ j, CommRing (R j)]
    {n : ℕ} (J₁ : ∀ j : ι, GL (Fin n) (R j))
    (g : ∀ j : ι, UnitarySimilitude.U
      (UnitarySimilitude.SwapProd.skewForm (J₁ j : Matrix (Fin n) (Fin n) (R j)))) (j : ι) :
    pelSplitUnitDirectEquiv R J₁ g j =
      GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R j)) (g j).1 :=
  UnitarySimilitude.uSwapProdMulEquiv_apply (J₁ j) (g j)

/-- **Integral hyperspecial split-prime decomposition** over `K = ℤ_[p]` and local rings of
integers `𝓞_w : ι → Type*`: `G(ℤ_p) ≃* ℤ_pˣ × ∏_{w ∣ u} GL_n(𝓞_{F_w})`. -/
@[expose]
noncomputable def pelSplitIntegralGroupEquiv {p : ℕ} [Fact p.Prime] {ι : Type*} [Nonempty ι]
    (𝓞_w : ι → Type*) [∀ j, CommRing (𝓞_w j)] [∀ j, Algebra ℤ_[p] (𝓞_w j)]
    [∀ j, FaithfulSMul ℤ_[p] (𝓞_w j)] {n : ℕ} [NeZero n]
    (J₁ : ∀ j : ι, GL (Fin n) (𝓞_w j)) :
    pelSplitProdGroup ℤ_[p] 𝓞_w J₁ ≃* ℤ_[p]ˣ × (∀ j : ι, GL (Fin n) (𝓞_w j)) :=
  pelSplitProdGroupEquiv ℤ_[p] 𝓞_w J₁

/-- Functorial star-ring homomorphism on `SwapProd` induced by `f : A →+* B`. -/
@[expose]
def swapProdMapRingHom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    UnitarySimilitude.SwapProd A →+* UnitarySimilitude.SwapProd B where
  toFun x := ⟨(f x.fst, f x.snd)⟩
  map_one' := by apply UnitarySimilitude.SwapProd.ext <;> exact map_one f
  map_mul' x y := by apply UnitarySimilitude.SwapProd.ext <;> exact map_mul f _ _
  map_zero' := by apply UnitarySimilitude.SwapProd.ext <;> exact map_zero f
  map_add' x y := by apply UnitarySimilitude.SwapProd.ext <;> exact map_add f _ _

/-- Evaluation of `swapProdMapRingHom`. -/
@[simp]
theorem swapProdMapRingHom_apply {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (x : UnitarySimilitude.SwapProd A) : swapProdMapRingHom f x = ⟨(f x.fst, f x.snd)⟩ := rfl

/-- `swapProdMapRingHom` commutes with the `SwapProd` involution. -/
theorem swapProdMapRingHom_star {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (x : UnitarySimilitude.SwapProd A) :
    swapProdMapRingHom f (star x) = star (swapProdMapRingHom f x) := rfl

/-- Concrete positive witness for `pelSplitIntegralGroupEquiv` at `p = 5`, `n = 2`, `ι = Fin 1`. -/
theorem exists_pelSplitIntegralGroup_five_witness :
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∃ g : pelSplitProdGroup ℤ_[5] (fun _ : Fin 1 ↦ ℤ_[5])
        (fun _ : Fin 1 ↦ (1 : GL (Fin 2) ℤ_[5])),
      (pelSplitProdMultiplier ℤ_[5] (fun _ : Fin 1 ↦ ℤ_[5])
        (fun _ : Fin 1 ↦ (1 : GL (Fin 2) ℤ_[5])) g : ℤ_[5]) = 2 ∧
      (pelSplitIntegralGroupEquiv (p := 5) (fun _ : Fin 1 ↦ ℤ_[5])
        (fun _ : Fin 1 ↦ (1 : GL (Fin 2) ℤ_[5])) g).2 0 ≠ 1 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hu2 : IsUnit (2 : ℤ_[5]) := (PadicInt.isUnit_natCast_iff (p := 5) (n := 2)).mpr (by decide)
  let e : GL (Fin 2) ℤ_[5] := ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  let g := (pelSplitIntegralGroupEquiv (p := 5) (fun _ : Fin 1 ↦ ℤ_[5])
    (fun _ : Fin 1 ↦ (1 : GL (Fin 2) ℤ_[5]))).symm (hu2.unit, fun _ ↦ e)
  have h1 := (pelSplitIntegralGroupEquiv (p := 5) (fun _ : Fin 1 ↦ ℤ_[5])
    (fun _ : Fin 1 ↦ (1 : GL (Fin 2) ℤ_[5]))).apply_symm_apply (hu2.unit, fun _ ↦ e)
  refine ⟨g, ?_, ?_⟩
  · have hc := congrArg (fun x : ℤ_[5]ˣ × (Fin 1 → GL (Fin 2) ℤ_[5]) ↦ (x.1 : ℤ_[5])) h1
    rw [← pelSplitProdGroupEquiv_apply_fst]; exact hc
  · rw [congrArg (fun x ↦ x.2 0) h1]; intro he1
    have h01 := congrArg (fun m : GL (Fin 2) ℤ_[5] ↦ (m : Matrix (Fin 2) (Fin 2) ℤ_[5]) 0 1) he1
    simp [e] at h01

end SplitPrimeProdGroup

section SelfDualOrderLattice

section DualAPI
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
/-- The $\mathbb{Z}$-dual lattice
$L^\vee = \{v \in V \mid \forall x \in L,\ \psi(v, x) \in \mathbb{Z}\}$
of a $\mathbb{Z}$-submodule $L \le V$ with respect to a $\mathbb{Q}$-bilinear form $\psi$. -/
@[expose]
def symplecticDualLattice (ψ : LinearMap.BilinForm ℚ V) (L : Submodule ℤ V) :
    Submodule ℤ V where
  carrier := {v : V | ∀ x ∈ L, ∃ z : ℤ, ψ v x = (z : ℚ)}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' {v₁ v₂} hv₁ hv₂ x hx := by
    obtain ⟨z₁, hz₁⟩ := hv₁ x hx; obtain ⟨z₂, hz₂⟩ := hv₂ x hx
    exact ⟨z₁ + z₂, by simp [map_add, hz₁, hz₂]⟩
  smul_mem' n {v} hv x hx := by
    obtain ⟨z, hz⟩ := hv x hx
    exact ⟨n * z, by rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, hz, Int.cast_mul]⟩

/-- Definitional unfolding of `symplecticDualLattice`. -/
theorem symplecticDualLattice_def (ψ : LinearMap.BilinForm ℚ V) (L : Submodule ℤ V) :
    (symplecticDualLattice ψ L : Set V) = {v : V | ∀ x ∈ L, ∃ z : ℤ, ψ v x = (z : ℚ)} := rfl

/-- Membership characterization for `symplecticDualLattice`. -/
@[simp, grind =]
theorem mem_symplecticDualLattice_iff {ψ : LinearMap.BilinForm ℚ V} {L : Submodule ℤ V} {v : V} :
    v ∈ symplecticDualLattice ψ L ↔ ∀ x ∈ L, ∃ z : ℤ, ψ v x = (z : ℚ) := Iff.rfl

/-- Antitonicity of `symplecticDualLattice`. -/
theorem symplecticDualLattice_antitone (ψ : LinearMap.BilinForm ℚ V) :
    Antitone (symplecticDualLattice ψ) := fun _ _ hle _ hv x hx ↦ hv x (hle hx)
end DualAPI

section SelfDualDef
variable {B : Type*} [Ring B] {V : Type*} [AddCommGroup V] [Module B V] [Module ℚ V]
/-- An $O_B$-stable full $\mathbb{Z}$-lattice $L \le V$ is **self-dual** for $(O_B, \psi)$ if
$L$ spans $V$ over $\mathbb{Q}$, $L$ is finitely generated over $\mathbb{Z}$,
$O_B \cdot L \subseteq L$, $\psi(L, L) \subseteq \mathbb{Z}$, and $L^\vee = L$. -/
@[expose]
def IsSelfDualOrderLattice (O_B : Subring B) (ψ : LinearMap.BilinForm ℚ V)
    (L : Submodule ℤ V) : Prop :=
  Submodule.span ℚ (L : Set V) = ⊤ ∧ Module.Finite ℤ L ∧ (∀ b ∈ O_B, ∀ x ∈ L, b • x ∈ L) ∧
    (∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, ψ x y = (z : ℚ)) ∧ symplecticDualLattice ψ L = L

/-- Definitional unfolding of `IsSelfDualOrderLattice`. -/
theorem isSelfDualOrderLattice_def (O_B : Subring B) (ψ : LinearMap.BilinForm ℚ V)
    (L : Submodule ℤ V) :
    IsSelfDualOrderLattice O_B ψ L =
      (Submodule.span ℚ (L : Set V) = ⊤ ∧ Module.Finite ℤ L ∧ (∀ b ∈ O_B, ∀ x ∈ L, b • x ∈ L) ∧
        (∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, ψ x y = (z : ℚ)) ∧ symplecticDualLattice ψ L = L) := rfl

/-- Equational characterization of `IsSelfDualOrderLattice`. -/
@[simp, grind =]
theorem isSelfDualOrderLattice_iff {O_B : Subring B} {ψ : LinearMap.BilinForm ℚ V}
    {L : Submodule ℤ V} :
    IsSelfDualOrderLattice O_B ψ L ↔
      Submodule.span ℚ (L : Set V) = ⊤ ∧ Module.Finite ℤ L ∧ (∀ b ∈ O_B, ∀ x ∈ L, b • x ∈ L) ∧
        (∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, ψ x y = (z : ℚ)) ∧ symplecticDualLattice ψ L = L := Iff.rfl
end SelfDualDef

/-- Under `IsPelSymplecticForm B ψ`, if `O_B` is `*`-stable and preserves `L`, then `O_B` also
preserves `symplecticDualLattice ψ L`. -/
theorem smul_mem_symplecticDualLattice_of_isPel {B : Type*} [Ring B] [StarRing B]
    {V : Type*} [AddCommGroup V] [Module B V] [Module ℚ V] {O_B : Subring B}
    (hO_star : ∀ b ∈ O_B, star b ∈ O_B) {ψ : LinearMap.BilinForm ℚ V}
    [IsPelSymplecticForm B ψ] {L : Submodule ℤ V} (hL : ∀ b ∈ O_B, ∀ x ∈ L, b • x ∈ L)
    {b : B} (hb : b ∈ O_B) {v : V} (hv : v ∈ symplecticDualLattice ψ L) :
    b • v ∈ symplecticDualLattice ψ L := by
  intro x hx; rw [altForm_smul_left_of_isPel]
  exact hv (star b • x) (hL (star b) (hO_star b hb) x hx)

/-- Bridge from `UnitaryShimura.IsSelfDual` over a quadratic extension `K/ℚ` (`d ≡ 1 (mod 4)`):
any full self-dual `𝓞 K`-lattice yields an `IsSelfDualOrderLattice` for `H.altQForm θ`. -/
theorem isSelfDualOrderLattice_of_isSelfDual_altQForm {K V : Type*} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] {σ : K ≃ₐ[ℚ] K} [AddCommGroup V] [Module K V]
    [Module ℚ V] [IsScalarTower ℚ K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1)
    (H : UnitaryShimura.HermitianSpace K σ V) (hσ : σ ≠ 1) {L : Submodule (𝓞 K) V}
    (hsd : UnitaryShimura.IsSelfDual H L) (hfinZ : Module.Finite ℤ (L.restrictScalars ℤ))
    (hspanQ : Submodule.span ℚ ((L.restrictScalars ℤ : Submodule ℤ V) : Set V) = ⊤) :
    IsSelfDualOrderLattice (Subring.map (algebraMap (𝓞 K) K) ⊤)
      (H.altQForm (θ : K)) (L.restrictScalars ℤ) := by
  have hdual : ∀ x : V,
      (∀ y ∈ L, H.altQForm (θ : K) x y ∈ Set.range (Int.cast : ℤ → ℚ)) ↔ x ∈ L :=
    UnitaryShimura.isSelfDual_altQForm_of_isSelfDual hmin hgen hsf hd4 H hσ hsd
  refine ⟨hspanQ, hfinZ, ?_, ?_, ?_⟩
  · rintro _ ⟨a, -, rfl⟩ x hx; rw [algebraMap_smul K a x]; exact L.smul_mem a hx
  · intro x hx y hy; obtain ⟨z, hz⟩ := (hdual x).mpr hx y hy; exact ⟨z, hz.symm⟩
  · ext v; rw [mem_symplecticDualLattice_iff]
    exact (forall₂_congr fun y _ ↦
      ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩⟩).trans (hdual v)

@[instance_reducible]
private def swapRatModule : Module (UnitarySimilitude.SwapProd ℚ) (ℚ × ℚ) where
  smul b v := (b.fst * v.1, b.snd * v.2)
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

private def swapRatSympForm : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ ↦ x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

/-- Concrete positive and negative witnesses for `IsSelfDualOrderLattice` on
`B = UnitarySimilitude.SwapProd ℚ` acting on `V = ℚ × ℚ` with alternating form
`ψ((x₁, y₁), (x₂, y₂)) = x₁ y₂ - y₁ x₂`: `L = ℤ × ℤ` is self-dual while `2ℤ × 2ℤ` is not. -/
theorem exists_isSelfDualOrderLattice_witness :
    ∃ (instM : Module (UnitarySimilitude.SwapProd ℚ) (ℚ × ℚ)), let _ := instM
      ∃ (O_B : Subring (UnitarySimilitude.SwapProd ℚ))
        (ψ : LinearMap.BilinForm ℚ (ℚ × ℚ)) (L L₂ : Submodule ℤ (ℚ × ℚ)),
        IsPelSymplecticForm (UnitarySimilitude.SwapProd ℚ) ψ ∧
        IsSelfDualOrderLattice (B := UnitarySimilitude.SwapProd ℚ) O_B ψ L ∧
        ¬ IsSelfDualOrderLattice (B := UnitarySimilitude.SwapProd ℚ) O_B ψ L₂ := by
  let _ : Module (UnitarySimilitude.SwapProd ℚ) (ℚ × ℚ) := swapRatModule
  let O_B := (swapProdMapRingHom (Int.castRingHom ℚ)).range
  let ιZ : ℤ × ℤ →ₗ[ℤ] ℚ × ℚ :=
    { toFun := fun p ↦ (p.1, p.2), map_add' := fun _ _ ↦ by ext <;> simp,
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let L := LinearMap.range ιZ; let L₂ := LinearMap.range ((2 : ℤ) • ιZ)
  have hmemL : ∀ v : ℚ × ℚ, v ∈ L ↔ ∃ a b : ℤ, v = ((a : ℚ), (b : ℚ)) :=
    fun _ ↦ ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨(a, b), h.symm⟩⟩
  have hmemL₂ : ∀ v : ℚ × ℚ, v ∈ L₂ ↔ ∃ a b : ℤ, v = (((2 * a : ℤ) : ℚ), ((2 * b : ℤ) : ℚ)) :=
    fun v ↦ ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, b, by rw [← h]; ext <;> simp [ιZ, zsmul_eq_mul]⟩,
      fun ⟨a, b, h⟩ ↦ ⟨(a, b), by rw [h]; ext <;> simp [ιZ, zsmul_eq_mul]⟩⟩
  have hpel : IsPelSymplecticForm (UnitarySimilitude.SwapProd ℚ) swapRatSympForm := by
    refine ⟨fun x ↦ by simp [swapRatSympForm]; ring, ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun b x y ↦ ?_⟩
    · ext <;> [simpa [swapRatSympForm] using hx (0, 1); simpa [swapRatSympForm] using hx (1, 0)]
    · ext <;> [simpa [swapRatSympForm] using hy (0, 1); simpa [swapRatSympForm] using hy (1, 0)]
    · change (b.fst * x.1) * y.2 - (b.snd * x.2) * y.1 =
        x.1 * ((star b).snd * y.2) - x.2 * ((star b).fst * y.1)
      simp only [UnitarySimilitude.SwapProd.fst_star, UnitarySimilitude.SwapProd.snd_star]; ring
  have hspan : Submodule.span ℚ (L : Set (ℚ × ℚ)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    rw [show v = v.1 • ((1 : ℚ), (0 : ℚ)) + v.2 • ((0 : ℚ), (1 : ℚ)) by ext <;> simp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ v.1 (Submodule.subset_span ((hmemL _).mpr ⟨1, 0, by norm_num⟩)))
      (Submodule.smul_mem _ v.2 (Submodule.subset_span ((hmemL _).mpr ⟨0, 1, by norm_num⟩)))
  have hO : ∀ b ∈ O_B, ∀ x ∈ L, b • x ∈ L := by
    rintro _ ⟨⟨⟨a, b⟩⟩, -, rfl⟩ _ ⟨⟨x₁, x₂⟩, rfl⟩; refine ⟨(a * x₁, b * x₂), ?_⟩
    change (((a * x₁ : ℤ) : ℚ), ((b * x₂ : ℤ) : ℚ)) = ((a : ℚ) * (x₁ : ℚ), (b : ℚ) * (x₂ : ℚ))
    ext <;> simp
  have hint : ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, swapRatSympForm x y = (z : ℚ) := by
    rintro _ ⟨⟨x₁, x₂⟩, rfl⟩ _ ⟨⟨y₁, y₂⟩, rfl⟩
    exact ⟨x₁ * y₂ - x₂ * y₁, by simp [swapRatSympForm, ιZ]⟩
  have hdual : symplecticDualLattice swapRatSympForm L = L := by
    ext v; rw [mem_symplecticDualLattice_iff, hmemL]
    refine ⟨fun hv ↦ ?_, fun ⟨a, b, hv⟩ x hx ↦ hint v ((hmemL v).mpr ⟨a, b, hv⟩) x hx⟩
    obtain ⟨a, ha⟩ := hv (0, 1) ((hmemL _).mpr ⟨0, 1, by norm_num⟩)
    obtain ⟨b, hb⟩ := hv (1, 0) ((hmemL _).mpr ⟨1, 0, by norm_num⟩)
    simp only [swapRatSympForm, LinearMap.mk₂_apply, mul_one, mul_zero, sub_zero, zero_sub]
      at ha hb
    exact ⟨a, -b, Prod.ext ha (by rw [Int.cast_neg, ← hb, neg_neg])⟩
  have hnot : ¬ IsSelfDualOrderLattice (B := UnitarySimilitude.SwapProd ℚ)
      O_B swapRatSympForm L₂ := by
    intro hsd
    have hv : ((1 : ℚ), (0 : ℚ)) ∈ symplecticDualLattice swapRatSympForm L₂ := by
      intro x hx; obtain ⟨a, b, rfl⟩ := (hmemL₂ x).mp hx; exact ⟨2 * b, by simp [swapRatSympForm]⟩
    rw [hsd.2.2.2.2, hmemL₂] at hv; obtain ⟨a, _, ha⟩ := hv
    have ha' : (2 : ℤ) * a = 1 := by
      have h0 := congrArg Prod.fst ha; dsimp at h0; exact_mod_cast h0.symm
    omega
  exact ⟨swapRatModule, O_B, swapRatSympForm, L, L₂, hpel,
    ⟨hspan, Module.Finite.range ιZ, hO, hint, hdual⟩, hnot⟩

end SelfDualOrderLattice

/-! ### 3. Morita Idempotent Reduction & Barsotti–Tate / Dieudonné Decomposition -/

section MoritaReduction

/-- **Morita idempotent row-factor decomposition**: any module `M` over `Mₙ(R)` decomposes
`R`-linearly as `n` copies of `MatrixModCat.toModuleCatObj R M (0 : Fin n)` via `e_{0 i}` and
`e_{i 0}`. -/
@[expose]
def moritaRowFactorEquiv {n : ℕ} [NeZero n] (R : Type*) [Ring R] (M : Type*) [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) R) M] [Module R M]
    [IsScalarTower R (Matrix (Fin n) (Fin n) R) M] :
    M ≃ₗ[R] (Fin n → MatrixModCat.toModuleCatObj R M (0 : Fin n)) where
  toFun m i := ⟨Matrix.single (0 : Fin n) i (1 : R) • m,
    (MatrixModCat.mem_toModuleCatObj (R := R) (M := M) (0 : Fin n)).mpr
      ⟨Matrix.single (0 : Fin n) i (1 : R) • m, by
        rw [← mul_smul, Matrix.single_mul_single_same, one_mul]⟩⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext (smul_add _ _ _)
  map_smul' r m := funext fun i ↦ Subtype.ext <| by
    have hcomm : Commute (Matrix.diagonal fun _ : Fin n ↦ r)
        (Matrix.single (0 : Fin n) i (1 : R)) := by ext a b; simp [Matrix.single]
    rw [RingHom.id_apply, Pi.smul_apply, SetLike.val_smul, ← smul_assoc r,
      Matrix.smul_eq_diagonal_mul, hcomm.eq, mul_smul, ← Matrix.smul_one_eq_diagonal,
      smul_assoc, one_smul]
  invFun f := ∑ i : Fin n, Matrix.single i (0 : Fin n) (1 : R) • (f i).1
  left_inv m := by simp only [← mul_smul, Matrix.single_mul_single_same, one_mul,
    ← Finset.sum_smul, Matrix.sum_single_one, one_smul]
  right_inv f := funext fun i ↦ Subtype.ext <| by
    dsimp only; rw [Finset.smul_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [← mul_smul, Matrix.single_mul_single_of_ne _ _ _ _ hji.symm, zero_smul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    obtain ⟨y, hy⟩ := (MatrixModCat.mem_toModuleCatObj (R := R) (M := M) (0 : Fin n)).mp (f i).2
    rw [← hy]; simp only [← mul_smul, Matrix.single_mul_single_same, one_mul]

section MoritaAPI
variable {n : ℕ} [NeZero n] {R : Type*} [Ring R] {M : Type*} [AddCommGroup M]
  [Module (Matrix (Fin n) (Fin n) R) M] [Module R M]
  [IsScalarTower R (Matrix (Fin n) (Fin n) R) M]
/-- Forward coordinate formula for `moritaRowFactorEquiv`. -/
@[simp, grind =]
theorem moritaRowFactorEquiv_apply (m : M) (i : Fin n) :
    (moritaRowFactorEquiv R M m i : M) = Matrix.single (0 : Fin n) i (1 : R) • m := rfl

/-- Inverse sum formula for `moritaRowFactorEquiv`. -/
@[simp, grind =]
theorem moritaRowFactorEquiv_symm_apply
    (f : Fin n → MatrixModCat.toModuleCatObj R M (0 : Fin n)) :
    (moritaRowFactorEquiv R M).symm f =
      ∑ i : Fin n, Matrix.single i (0 : Fin n) (1 : R) • (f i).1 := rfl

/-- `R₀`-linear restriction of `moritaRowFactorEquiv` for `[Algebra R₀ R]`. -/
@[expose]
def moritaRowFactorEquivOver (R₀ : Type*) [CommRing R₀] [Algebra R₀ R] [Module R₀ M]
    [IsScalarTower R₀ R M] :
    M ≃ₗ[R₀] (Fin n → MatrixModCat.toModuleCatObj R M (0 : Fin n)) :=
  (moritaRowFactorEquiv R M).restrictScalars R₀

/-- Coordinatewise `p`-divisible tower lift for every row index `i : Fin n`. -/
theorem moritaPDivisibleTowerCoord {p : ℕ} {u : ℕ → M}
    (hu : AddCommGroup.IsPDivisibleTower p u) (i : Fin n) :
    AddCommGroup.IsPDivisibleTower p (fun k : ℕ ↦ moritaRowFactorEquiv R M (u k) i) := by
  rw [AddCommGroup.isPDivisibleTower_iff]
  refine ⟨Subtype.ext (by simp [hu.zero_eq]), fun k ↦ Subtype.ext ?_⟩
  rw [AddSubmonoidClass.coe_nsmul, moritaRowFactorEquiv_apply, moritaRowFactorEquiv_apply]
  have hns := (DistribSMul.toAddMonoidHom M (Matrix.single (0 : Fin n) i (1 : R))).map_nsmul
    p (u (k + 1))
  change Matrix.single (0 : Fin n) i (1 : R) • (p • u (k + 1)) =
    p • (Matrix.single (0 : Fin n) i (1 : R) • u (k + 1)) at hns
  rw [← hns, hu.smul_succ k]

/-- **Morita `p`-divisible tower lift**: if `u : ℕ → M` is `AddCommGroup.IsPDivisibleTower p`,
then `k ↦ e₀₀ • u k` is a `p`-divisible tower in `MatrixModCat.toModuleCatObj R M (0 : Fin n)`.
-/
theorem moritaPDivisibleTowerFactor {p : ℕ} {u : ℕ → M}
    (hu : AddCommGroup.IsPDivisibleTower p u) :
    AddCommGroup.IsPDivisibleTower p
      (fun k : ℕ ↦ (⟨Matrix.single (0 : Fin n) (0 : Fin n) (1 : R) • u k,
        (MatrixModCat.mem_toModuleCatObj (R := R) (M := M) (0 : Fin n)).mpr ⟨u k, rfl⟩⟩ :
        MatrixModCat.toModuleCatObj R M (0 : Fin n))) :=
  moritaPDivisibleTowerCoord (R := R) (M := M) hu (0 : Fin n)

/-- Equivalence characterizing `p`-divisible towers in `M` by their `n` Morita row factors. -/
theorem isPDivisibleTower_iff_moritaRowFactor {p : ℕ} {u : ℕ → M} :
    AddCommGroup.IsPDivisibleTower p u ↔
      ∀ i : Fin n, AddCommGroup.IsPDivisibleTower p (fun k ↦ moritaRowFactorEquiv R M (u k) i) := by
  refine ⟨fun hu i ↦ moritaPDivisibleTowerCoord (R := R) (M := M) hu i, fun h ↦ ?_⟩
  rw [AddCommGroup.isPDivisibleTower_iff]; refine ⟨?_, fun k ↦ ?_⟩
  · apply (moritaRowFactorEquiv (n := n) R M).injective
    funext i; rw [map_zero]; exact (h i).zero_eq
  · apply (moritaRowFactorEquiv (n := n) R M).injective; funext i
    change moritaRowFactorEquiv R M (p • u (k + 1)) i = moritaRowFactorEquiv R M (u k) i
    rw [map_nsmul]; exact (h i).smul_succ k
end MoritaAPI

section MoritaWitness
open scoped Matrix.Module

/-- Concrete witness for `moritaRowFactorEquiv` and `moritaPDivisibleTowerFactor` on
`Fin 2 → Rat.PruferGroup 5` via `Rat.pruferStdTower`. -/
theorem exists_moritaPDivisibleTower_witness :
    ∃ u : ℕ → (Fin 2 → Rat.PruferGroup 5), AddCommGroup.IsPDivisibleTower 5 u ∧
      AddCommGroup.IsPDivisibleTower 5
        (fun k : ℕ ↦ (⟨Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) • u k,
          (MatrixModCat.mem_toModuleCatObj (R := ℤ) (M := Fin 2 → Rat.PruferGroup 5)
            (0 : Fin 2)).mpr ⟨u k, rfl⟩⟩ :
          MatrixModCat.toModuleCatObj ℤ (Fin 2 → Rat.PruferGroup 5) (0 : Fin 2))) ∧
      (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) • u 1) 0 ≠ 0 := by
  let u : ℕ → (Fin 2 → Rat.PruferGroup 5) := fun k i ↦
    if i = 0 then Rat.pruferStdTower Nat.prime_five k else 0
  have hu : AddCommGroup.IsPDivisibleTower 5 u := by
    rw [AddCommGroup.isPDivisibleTower_iff]
    refine ⟨funext fun i ↦ ?_, fun k ↦ funext fun i ↦ ?_⟩
    · dsimp [u]; split_ifs <;>
        [exact (Rat.isPDivisibleTower_pruferStdTower Nat.prime_five).zero_eq; rfl]
    · simp only [Pi.smul_apply, u]; split_ifs <;>
        [exact (Rat.isPDivisibleTower_pruferStdTower Nat.prime_five).smul_succ k; simp]
  refine ⟨u, hu, moritaPDivisibleTowerFactor hu, ?_⟩
  rw [Matrix.Module.single_smul]; simp only [Pi.single_eq_same, one_smul, u, ↓reduceIte]
  exact Rat.pruferStdTower_one_ne_zero Nat.prime_five

end MoritaWitness

end MoritaReduction

section SplitPrimeDieudonne

open PaperLib
open scoped PaperLib.DieudonneModule

private lemma intertwining_symm {k : Type*} [Field k] {σ : k ≃+* k}
    {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {F_M : M →ₛₗ[σ.toRingHom] M} {V_M : M →ₛₗ[σ.symm.toRingHom] M}
    {F_N : N →ₛₗ[σ.toRingHom] N} {V_N : N →ₛₗ[σ.symm.toRingHom] N}
    (e : M ≃ₗ[k] N) (he : DieudonneModule.IsIntertwiningMap F_M V_M F_N V_N e.toLinearMap) :
    DieudonneModule.IsIntertwiningMap F_N V_N F_M V_M e.symm.toLinearMap :=
  ⟨fun y ↦ e.injective (by simpa using (he.1 (e.symm y)).symm),
   fun y ↦ e.injective (by simpa using (he.2 (e.symm y)).symm)⟩

section SplitDecompAPI
variable {k : Type*} [Field k] {σ : k ≃+* k} {M M₁ M₂ : Type*} [AddCommGroup M] [Module k M]
  [AddCommGroup M₁] [Module k M₁] [FiniteDimensional k M₁] [AddCommGroup M₂] [Module k M₂]
  [FiniteDimensional k M₂] {F : M →ₛₗ[σ.toRingHom] M} {V : M →ₛₗ[σ.symm.toRingHom] M}
  {F₁ : M₁ →ₛₗ[σ.toRingHom] M₁} {V₁ : M₁ →ₛₗ[σ.symm.toRingHom] M₁}
  {F₂ : M₂ →ₛₗ[σ.toRingHom] M₂} {V₂ : M₂ →ₛₗ[σ.symm.toRingHom] M₂}
  {A₁ A₂ : Submodule k M₁} {B₁ B₂ : Submodule k M₂} (e : M ≃ₗ[k] M₁ × M₂)
/-- General product-splitting signature theorem for unitary mod-`p` Dieudonné modules. -/
theorem isUnitaryModPDieudonne_of_prod_equiv {a₁ b₁ a₂ b₂ : ℕ}
    (he : DieudonneModule.IsIntertwiningMap F V
      (DieudonneModule.semilinearProdMap F₁ F₂) (DieudonneModule.semilinearProdMap V₁ V₂)
      e.toLinearMap)
    (h₁ : DieudonneModule.IsUnitaryModPDieudonne a₁ b₁ A₁ A₂ F₁ V₁)
    (h₂ : DieudonneModule.IsUnitaryModPDieudonne a₂ b₂ B₁ B₂ F₂ V₂) :
    DieudonneModule.IsUnitaryModPDieudonne (a₁ + a₂) (b₁ + b₂)
      ((A₁.prod B₁).map e.symm.toLinearMap) ((A₂.prod B₂).map e.symm.toLinearMap) F V :=
  (h₁.prod h₂).map_equiv e.symm (intertwining_symm e he) rfl rfl

/-- **Split-prime mod-`p` Dieudonné decomposition**: for `1 ≤ n`, if `M ≃ₗ[k] M₁ × M₂`
commutes with `(F, V)`, where `M₁` carries signature `(1, n - 1)` and `M₂` carries signature
`(0, n)`, then `M` carries `IsUnitaryModPDieudonne 1 (2 * n - 1)`. -/
theorem splitPrimeDieudonneDecomp {n : ℕ} (hn : 1 ≤ n)
    (he : DieudonneModule.IsIntertwiningMap F V
      (DieudonneModule.semilinearProdMap F₁ F₂) (DieudonneModule.semilinearProdMap V₁ V₂)
      e.toLinearMap)
    (h₁ : DieudonneModule.IsUnitaryModPDieudonne 1 (n - 1) A₁ A₂ F₁ V₁)
    (h₂ : DieudonneModule.IsUnitaryModPDieudonne 0 n B₁ B₂ F₂ V₂) :
    DieudonneModule.IsUnitaryModPDieudonne 1 (2 * n - 1)
      ((A₁.prod B₁).map e.symm.toLinearMap) ((A₂.prod B₂).map e.symm.toLinearMap) F V := by
  have hprod := isUnitaryModPDieudonne_of_prod_equiv e he h₁ h₂
  rwa [add_zero, show (n - 1) + n = 2 * n - 1 by omega] at hprod
end SplitDecompAPI

/-- Complementary upper-coordinate submodule `{v : Fin (d + d) → k | ∀ i < d, v i = 0}` to
`DieudonneModule.oortFiltration k d d ⟨d, _⟩`. -/
@[expose]
def oortUpperSubmodule (k : Type*) [Field k] (d : ℕ) : Submodule k (Fin (d + d) → k) where
  carrier := {v | ∀ i : Fin (d + d), i.val < d → v i = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' _ _ ha i hi := by simp [ha i hi]

/-- Membership characterization for `oortUpperSubmodule`. -/
@[simp, grind =]
theorem mem_oortUpperSubmodule_iff {k : Type*} [Field k] {d : ℕ} {v : Fin (d + d) → k} :
    v ∈ oortUpperSubmodule k d ↔ ∀ i : Fin (d + d), i.val < d → v i = 0 := Iff.rfl

private lemma finrank_oortUpperSubmodule (k : Type*) [Field k] (d : ℕ) :
    Module.finrank k (oortUpperSubmodule k d) = d :=
  (LinearEquiv.finrank_eq
    { toFun := fun (v : oortUpperSubmodule k d) r ↦ v.1 ⟨r.val + d, by omega⟩
      invFun := fun (u : Fin d → k) ↦
        ⟨fun i ↦ if h : d ≤ i.val then u ⟨i.val - d, by omega⟩ else 0,
          fun i hi ↦ dite_eq_right (by omega)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
        dsimp; split_ifs with h <;> [exact congrArg v.1 (Fin.ext (by dsimp; omega));
          exact (v.2 i (by omega)).symm]
      right_inv := fun u ↦ funext fun r ↦ by
        dsimp; rw [dite_eq_left (by omega : d ≤ r.val + d)]
        exact congrArg u (Fin.ext (by dsimp; omega)) }).trans (Module.finrank_fin_fun k)

private lemma isCompl_oort_split (k : Type*) [Field k] (d : ℕ) :
    IsCompl (DieudonneModule.oortFiltration k d d ⟨d, by omega⟩) (oortUpperSubmodule k d) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]; intro v ⟨hv1, hv2⟩; ext i
    by_cases hi : i.val < d <;> [exact hv2 i hi; exact hv1 i (by dsimp; omega)]
  · rw [codisjoint_iff, Submodule.eq_top_iff']; intro v
    refine Submodule.mem_sup.mpr ⟨fun i ↦ if i.val < d then v i else 0,
      fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp at hi; omega),
      fun i ↦ if d ≤ i.val then v i else 0,
      fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ?_⟩
    ext i; by_cases hi : i.val < d <;> simp [hi, show ¬ d ≤ i.val ↔ i.val < d from not_le]

/-- Oort's elementary module `M_{d, d}` with coordinate splitting `(W_d, W_d^c)` realizes
signature `(0, d)` for every `d : ℕ`. -/
theorem isUnitaryModPDieudonne_oort_zero (k : Type*) [Field k] (σ : k ≃+* k) (d : ℕ) :
    DieudonneModule.IsUnitaryModPDieudonne 0 d
      (DieudonneModule.oortFiltration k d d ⟨d, by omega⟩) (oortUpperSubmodule k d)
      (DieudonneModule.oortF σ d d) (DieudonneModule.oortV σ d d) := by
  have hcompl := isCompl_oort_split k d
  refine ⟨DieudonneModule.instIsModPDieudonnePairOort σ d d, ⟨hcompl, ?_, ?_, ?_, ?_⟩,
    by rw [DieudonneModule.finrank_oortFiltration]; simp,
    by rw [finrank_oortUpperSubmodule]; simp, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ i hi; rw [DieudonneModule.oortF_apply]; split_ifs
    · exact σ.map_eq_zero_iff.mpr (hv ⟨i.val + d, by omega⟩ (by dsimp; omega))
  · rintro _ ⟨_, _, rfl⟩ i hi
    rw [DieudonneModule.oortF_apply, dite_eq_right (by dsimp at hi; omega)]
  · rintro _ ⟨v, hv, rfl⟩ i hi; rw [DieudonneModule.oortV_apply]; split_ifs
    · exact σ.symm.map_eq_zero_iff.mpr (hv ⟨i.val + d, by omega⟩ (by dsimp; omega))
  · rintro _ ⟨_, _, rfl⟩ i hi
    rw [DieudonneModule.oortV_apply, dite_eq_right (by dsimp at hi; omega)]
  · rw [DieudonneModule.oortFiltration_ker_frob, inf_idem]
    exact DieudonneModule.finrank_oortFiltration k d d ⟨d, by omega⟩
  · rw [DieudonneModule.oortFiltration_ker_frob, hcompl.symm.disjoint.eq_bot, finrank_bot]

/-- Explicit Oort witness for `splitPrimeDieudonneDecomp` over `(k, σ)` for any `1 ≤ n`. -/
theorem exists_splitPrimeDieudonne_oort_witness (k : Type*) [Field k] (σ : k ≃+* k)
    {n : ℕ} (hn : 1 ≤ n) :
    let M₁ := (Fin (1 + 1) → k) × (Fin ((n - 1) + (n - 1)) → k); let M₂ := Fin (n + n) → k
    ∃ (A₁ A₂ : Submodule k M₁) (B₁ B₂ : Submodule k M₂)
      (F₁ : M₁ →ₛₗ[σ.toRingHom] M₁) (V₁ : M₁ →ₛₗ[σ.symm.toRingHom] M₁)
      (F₂ : M₂ →ₛₗ[σ.toRingHom] M₂) (V₂ : M₂ →ₛₗ[σ.symm.toRingHom] M₂),
      DieudonneModule.IsUnitaryModPDieudonne 1 (n - 1) A₁ A₂ F₁ V₁ ∧
      DieudonneModule.IsUnitaryModPDieudonne 0 n B₁ B₂ F₂ V₂ ∧
      DieudonneModule.IsUnitaryModPDieudonne 1 (2 * n - 1) (A₁.prod B₁) (A₂.prod B₂)
        (DieudonneModule.semilinearProdMap F₁ F₂)
        (DieudonneModule.semilinearProdMap V₁ V₂) := by
  let M₁ := (Fin (1 + 1) → k) × (Fin ((n - 1) + (n - 1)) → k); let M₂ := Fin (n + n) → k
  let F₁ : M₁ →ₛₗ[σ.toRingHom] M₁ := DieudonneModule.semilinearProdMap
    (DieudonneModule.oortF σ 1 1) (DieudonneModule.oortF σ (n - 1) (n - 1))
  let V₁ : M₁ →ₛₗ[σ.symm.toRingHom] M₁ := DieudonneModule.semilinearProdMap
    (DieudonneModule.oortV σ 1 1) (DieudonneModule.oortV σ (n - 1) (n - 1))
  let F₂ : M₂ →ₛₗ[σ.toRingHom] M₂ := DieudonneModule.oortF σ n n
  let V₂ : M₂ →ₛₗ[σ.symm.toRingHom] M₂ := DieudonneModule.oortV σ n n
  let A₁ : Submodule k M₁ := (oortUpperSubmodule k 1).prod
    (DieudonneModule.oortFiltration k (n - 1) (n - 1) ⟨n - 1, by omega⟩)
  let A₂ : Submodule k M₁ := (DieudonneModule.oortFiltration k 1 1 ⟨1, by omega⟩).prod
    (oortUpperSubmodule k (n - 1))
  let B₁ : Submodule k M₂ := DieudonneModule.oortFiltration k n n ⟨n, by omega⟩
  let B₂ : Submodule k M₂ := oortUpperSubmodule k n
  have h1nm1 : DieudonneModule.IsUnitaryModPDieudonne 1 (n - 1) A₁ A₂ F₁ V₁ := by
    have hp := (isUnitaryModPDieudonne_oort_zero k σ 1).swap.prod
      (isUnitaryModPDieudonne_oort_zero k σ (n - 1))
    rwa [add_zero, zero_add] at hp
  have h0n : DieudonneModule.IsUnitaryModPDieudonne 0 n B₁ B₂ F₂ V₂ :=
    isUnitaryModPDieudonne_oort_zero k σ n
  have h13 := splitPrimeDieudonneDecomp (LinearEquiv.refl k (M₁ × M₂)) hn
    (DieudonneModule.IsIntertwiningMap.id
      (DieudonneModule.semilinearProdMap F₁ F₂) (DieudonneModule.semilinearProdMap V₁ V₂))
    h1nm1 h0n
  have h1 : (A₁.prod B₁).map (LinearEquiv.refl k (M₁ × M₂)).symm.toLinearMap = A₁.prod B₁ :=
    Submodule.map_id _
  have h2 : (A₂.prod B₂).map (LinearEquiv.refl k (M₁ × M₂)).symm.toLinearMap = A₂.prod B₂ :=
    Submodule.map_id _
  rw [h1, h2] at h13
  exact ⟨A₁, A₂, B₁, B₂, F₁, V₁, F₂, V₂, h1nm1, h0n, h13⟩

/-- Concrete finite-field witness over `ZMod 5` at `n = 2` (signature `(1, 3)`). -/
theorem exists_splitPrimeDieudonne_n2_mod5_witness :
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let σ := RingEquiv.refl (ZMod 5)
    let M₁ := (Fin 2 → ZMod 5) × (Fin 2 → ZMod 5); let M₂ := Fin 4 → ZMod 5
    ∃ (A₁ A₂ : Submodule (ZMod 5) M₁) (B₁ B₂ : Submodule (ZMod 5) M₂)
      (F₁ : M₁ →ₛₗ[σ.toRingHom] M₁) (V₁ : M₁ →ₛₗ[σ.symm.toRingHom] M₁)
      (F₂ : M₂ →ₛₗ[σ.toRingHom] M₂) (V₂ : M₂ →ₛₗ[σ.symm.toRingHom] M₂),
      DieudonneModule.IsUnitaryModPDieudonne (σ := σ) 1 1 A₁ A₂ F₁ V₁ ∧
      DieudonneModule.IsUnitaryModPDieudonne (σ := σ) 0 2 B₁ B₂ F₂ V₂ ∧
      DieudonneModule.IsUnitaryModPDieudonne (σ := σ) 1 3 (A₁.prod B₁) (A₂.prod B₂)
        (DieudonneModule.semilinearProdMap F₁ F₂)
        (DieudonneModule.semilinearProdMap V₁ V₂) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact exists_splitPrimeDieudonne_oort_witness (ZMod 5) (RingEquiv.refl (ZMod 5)) (n := 2)
    (by decide)

end SplitPrimeDieudonne

end UnitaryPELShimura

end
