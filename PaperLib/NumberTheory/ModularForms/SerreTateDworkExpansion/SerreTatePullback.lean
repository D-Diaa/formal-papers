module

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import PaperLib.GroupTheory.Torsion.DivisibleStructure
public import PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.SerreTateCoordinates
public import PaperLib.RingTheory.FormalGroup.Verschiebung
public import TauCeti.RingTheory.FormalGroup.Deformation.Basic
public import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Ideal

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Artinian Connected-Étale `p`-Divisible Extensions and Universal Serre–Tate Pullback

Building on `PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.SerreTateCoordinates`, this
module
formalizes the Artinian classification of ordinary connected-étale `p`-divisible extensions,
Katz's nilpotence annihilation lemma, the universal pullback theorem over `W(k)⟦t⟧ / (p, t)^m`,
and the bridge to the multiplicative formal group law `FormalGroup.𝔾ₘ`:

1. **The étale `p`-divisible group `ℚ_p / ℤ_p` (`Rat.PruferGroup`)** and the multiplicative
   formal group points `1 + I` (`PaperLib.SerreTate.multFormalSubgroup`,
   `PaperLib.SerreTate.MultFormalPoints`).
2. **Katz's nilpotence annihilation lemma
(`PaperLib.SerreTate.pow_prime_pow_eq_one_of_nilpotent`)**: if
   `I ^ m = ⊥` and `(p : A) ^ e = 0`, then `p ^ (e + m)` annihilates `1 + I`.
3. **Classification and universal pullback (`PaperLib.SerreTate.serreTateParam`,
   `PaperLib.SerreTate.pushoutExtension`,
   `PaperLib.SerreTate.pushoutExtensionEquivOfSerreTateParam`,
   `PaperLib.SerreTate.mapExtension`, `PaperLib.SerreTate.universalTruncatedExtension`,
   `PaperLib.SerreTate.universal_pullback_classification`)**: canonical bijection
   `Ext¹(ℚ_p / ℤ_p, 1 + I) ≃ 1 + I`, functorial pushforward, and pullback realization from
   the universal extension over `(WittVector p k)⟦X⟧ ⧸ (maximalIdeal p k) ^ m`.
4. **Formal group bridge and witnesses (`PaperLib.SerreTate.formalGroupLiftGm`,
   `PaperLib.SerreTate.multiplicativeFormalGroupPointEquiv`)**: equivalence between
   `(FormalGroup.𝔾ₘ).idealPointSubgroup I` and `MultFormalPoints A I`, plus concrete
   non-degenerate witnesses over `ZMod 9` and `WittVector 3 (ZMod 3)`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.SerreTate.multFormalSubgroup`, `PaperLib.SerreTate.MultFormalPoints`: multiplicative
  formal points `1 + I ≤ Aˣ` and its additive wrapper.
* `PaperLib.SerreTate.OrdinaryPDivisibleExtension`, `PaperLib.SerreTate.serreTateParam`,
  `PaperLib.SerreTate.pushoutExtension`: connected–étale extensions over `Rat.PruferGroup p`,
  Serre–Tate parameter `q(E)`, and pushout extension `E_q`.
* `PaperLib.SerreTate.truncatedRing`, `PaperLib.SerreTate.universalTruncatedExtension`: universal
  truncated coordinate ring `W(k)⟦X⟧ / 𝔪^m` and universal extension.

## Main results

* `PaperLib.SerreTate.pow_prime_pow_eq_one_of_nilpotent`: Katz's nilpotence annihilation lemma.
* `PaperLib.SerreTate.isomorphic_iff_serreTateParam_eq`,
  `PaperLib.SerreTate.universal_pullback_classification`: classification and universal pullback.
* `PaperLib.SerreTate.multiplicativeFormalGroupPointEquiv`: bridge to `FormalGroup.𝔾ₘ`.

## References

* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Math. 868, Springer, 1981, pp. 138–202.
* N. M. Katz, *p-adic L-functions for CM fields*, Invent. Math. 49 (1978), 199–297, Ch. III–V.
* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer, 2004, Ch. 8.2–8.3.
* F. Q. Gouvêa, *Arithmetic of p-adic Modular Forms*, Lecture Notes in Math. 1304, Springer, 1988.
-/

public section

noncomputable section

namespace PaperLib.SerreTate

section OrdinaryPDivisible

section MultFormalSec

/-- The multiplicative subgroup `1 + I ⊆ Aˣ` of formal multiplicative points modulo `I`. -/
def multFormalSubgroup (A : Type*) [CommRing A] (I : Ideal A) : Subgroup Aˣ :=
  (Units.map (Ideal.Quotient.mk I).toMonoidHom).ker

/-- Defining formula for `PaperLib.SerreTate.multFormalSubgroup`. -/
theorem multFormalSubgroup_def (A : Type*) [CommRing A] (I : Ideal A) :
    multFormalSubgroup A I = (Units.map (Ideal.Quotient.mk I).toMonoidHom).ker :=
  by rfl

/-- Membership in `PaperLib.SerreTate.multFormalSubgroup A I` means `(u : A) - 1 ∈ I`. -/
@[simp, grind =]
theorem mem_multFormalSubgroup_iff {A : Type*} [CommRing A] {I : Ideal A} (u : Aˣ) :
    u ∈ multFormalSubgroup A I ↔ (u : A) - 1 ∈ I := by
  rw [multFormalSubgroup_def, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, Units.val_one, MonoidHom.coe_ofClass]
  change Ideal.Quotient.mk I (u : A) = 1 ↔ (u : A) - 1 ∈ I
  rw [← map_one (Ideal.Quotient.mk I), ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]

/-- The additive group `Additive (multFormalSubgroup A I)` of formal multiplicative points
`1 + I`. -/
abbrev MultFormalPoints (A : Type*) [CommRing A] (I : Ideal A) : Type _ :=
  Additive (multFormalSubgroup A I)

/-- Construct an element of `PaperLib.SerreTate.multFormalSubgroup A I` from `x ∈ I` when `I` is
nilpotent. -/
def oneAddOfNilpotent {A : Type*} [CommRing A] {I : Ideal A} (hI : ∃ m : ℕ, I ^ m = ⊥)
    {x : A} (hx : x ∈ I) : multFormalSubgroup A I :=
  have hnil : IsNilpotent x := by
    obtain ⟨m, hm⟩ := hI
    exact ⟨m, Ideal.mem_bot.mp (hm ▸ Ideal.pow_mem_pow hx m)⟩
  ⟨hnil.isUnit_one_add.unit, by
    rw [mem_multFormalSubgroup_iff, IsUnit.unit_spec, add_sub_cancel_left]
    exact hx⟩

/-- Value of `PaperLib.SerreTate.oneAddOfNilpotent` in `A`. -/
@[simp, grind =]
theorem coe_oneAddOfNilpotent {A : Type*} [CommRing A] {I : Ideal A} (hI : ∃ m : ℕ, I ^ m = ⊥)
    {x : A} (hx : x ∈ I) : ((oneAddOfNilpotent hI hx : Aˣ) : A) = 1 + x :=
  by rfl

private lemma multiplicity_lt_self {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    multiplicity p j < j := by
  have : Fact p.Prime := ⟨hp⟩
  have hj0 : j ≠ 0 := by omega
  have hdvd : p ^ multiplicity p j ∣ j := (multiplicity_dvd_iff_le hj0).mpr le_rfl
  have hle : p ^ multiplicity p j ≤ j := Nat.le_of_dvd (by omega) hdvd
  have h2pow : multiplicity p j < 2 ^ multiplicity p j := Nat.lt_two_pow_self
  have hp2 : 2 ^ multiplicity p j ≤ p ^ multiplicity p j := Nat.pow_le_pow_left hp.two_le _
  omega

private lemma pow_sub_dvd_choose_prime_pow {p N j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) :
    p ^ (N - j) ∣ (p ^ N).choose j := by
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos ((p ^ N).choose j) with hc0 | hcpos
  · simp [hc0]
  have hpN_pos : 0 < p ^ N := pow_pos hp.pos N
  have hj_sub : j = (j - 1) + 1 := (Nat.sub_add_cancel hj1).symm
  have hpN_sub : p ^ N = (p ^ N - 1) + 1 := (Nat.sub_add_cancel hpN_pos).symm
  have hmul : j * (p ^ N).choose j = p ^ N * (p ^ N - 1).choose (j - 1) := by
    calc j * (p ^ N).choose j
        = ((p ^ N - 1) + 1).choose ((j - 1) + 1) * ((j - 1) + 1) := by
            rw [← hj_sub, ← hpN_sub, mul_comm]
      _ = ((p ^ N - 1) + 1) * (p ^ N - 1).choose (j - 1) :=
            (Nat.add_one_mul_choose_eq (p ^ N - 1) (j - 1)).symm
      _ = p ^ N * (p ^ N - 1).choose (j - 1) := by rw [← hpN_sub]
  have hmul_dvd : p ^ N ∣ j * (p ^ N).choose j := ⟨(p ^ N - 1).choose (j - 1), hmul⟩
  have hle_sum : N ≤ multiplicity p (j * (p ^ N).choose j) :=
    (multiplicity_dvd_iff_le (mul_ne_zero (by omega) hcpos.ne')).mp hmul_dvd
  rw [Nat.multiplicity_mul (by omega) hcpos.ne'] at hle_sum
  have hj_lt : multiplicity p j < j := multiplicity_lt_self hp hj1
  have hle_choose : N - j ≤ multiplicity p ((p ^ N).choose j) := by omega
  exact (multiplicity_dvd_iff_le hcpos.ne').mpr hle_choose

/-- **Katz's nilpotence annihilation lemma**: if `I ^ m = ⊥` and `(p : A) ^ e = 0`, then
`p ^ (e + m)` annihilates `1 + I` multiplicatively: `(1 + x) ^ p ^ (e + m) = 1` for `x ∈ I`. -/
theorem pow_prime_pow_eq_one_of_nilpotent {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0) {x : A} (hx : x ∈ I) :
    (1 + x) ^ p ^ (e + m) = 1 := by
  rw [add_comm 1 x, add_pow]
  have hsplit := Finset.sum_range_succ' (fun j ↦ x ^ j * 1 ^ (p ^ (e + m) - j) *
    ((p ^ (e + m)).choose j : A)) (p ^ (e + m))
  rw [hsplit, pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Finset.sum_eq_zero, zero_add]
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases hjm : m ≤ j + 1
  · have hpow : x ^ (j + 1) = 0 :=
      Ideal.mem_bot.mp (hI ▸ Ideal.pow_le_pow_right hjm (Ideal.pow_mem_pow hx (j + 1)))
    simp [hpow]
  · have hjlt : j + 1 < m := not_le.mp hjm
    have hdvd : p ^ e ∣ (p ^ (e + m)).choose (j + 1) := by
      refine dvd_trans (pow_dvd_pow p (show e ≤ (e + m) - (j + 1) by omega)) ?_
      exact pow_sub_dvd_choose_prime_pow hp.out (by omega)
    obtain ⟨q, hq⟩ := hdvd
    have hcast : ((p ^ (e + m)).choose (j + 1) : A) = 0 := by
      rw [hq, Nat.cast_mul, Nat.cast_pow, hpA, zero_mul]
    simp [hcast]

/-- Every element `u ∈ multFormalSubgroup A I` satisfies `u ^ (p ^ (e + m)) = 1` when `I ^ m = ⊥`
and `(p : A) ^ e = 0`. -/
theorem multFormalSubgroup_pow_prime_pow_eq_one {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    (u : multFormalSubgroup A I) :
    u ^ p ^ (e + m) = 1 := by
  ext
  have hu : (1 : A) + (((u : Aˣ) : A) - 1) = ((u : Aˣ) : A) := by ring
  have hmem : ((u : Aˣ) : A) - 1 ∈ I := (mem_multFormalSubgroup_iff u.1).mp u.2
  have hpow := pow_prime_pow_eq_one_of_nilpotent hI hpA hmem
  rw [hu] at hpow
  simpa only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one,
    Units.val_one] using hpow

/-- Additive form: `p ^ (e + m)` annihilates `MultFormalPoints A I`. -/
theorem pow_prime_nsmul_multFormalPoints_eq_zero {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    (u : MultFormalPoints A I) :
    p ^ (e + m) • u = 0 := by
  change Additive.ofMul (u.toMul ^ p ^ (e + m)) = 0
  rw [multFormalSubgroup_pow_prime_pow_eq_one hI hpA, ofMul_one]

/-- When `(p : A) ∈ I` and `I ^ m = ⊥`, `p ^ (m + m)` annihilates `MultFormalPoints A I`. -/
theorem pow_prime_nsmul_multFormalPoints_eq_zero_of_p_mem {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] {I : Ideal A} {m : ℕ} (hI : I ^ m = ⊥) (hpI : (p : A) ∈ I)
    (u : MultFormalPoints A I) :
    p ^ (m + m) • u = 0 :=
  pow_prime_nsmul_multFormalPoints_eq_zero hI
    (Ideal.mem_bot.mp (hI ▸ Ideal.pow_mem_pow hpI m)) u

end MultFormalSec

section Extensions

/-- A short exact extension `0 → MultFormalPoints A I → E → Rat.PruferGroup p → 0` of a
connected-étale ordinary `p`-divisible group over `(A, I)`. -/
structure OrdinaryPDivisibleExtension (p : ℕ) (A : Type*) [CommRing A] (I : Ideal A) where
  /-- The underlying abelian group of the extension. -/
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  /-- Inclusion of `1 + I = MultFormalPoints A I` into the extension. -/
  incl : MultFormalPoints A I →+ carrier
  /-- Projection onto the étale quotient `ℚ_p / ℤ_p`. -/
  proj : carrier →+ Rat.PruferGroup p
  /-- The inclusion `incl` is injective. -/
  incl_injective : Function.Injective incl
  /-- The projection `proj` is surjective. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness in the middle: `range incl = ker proj`. -/
  range_incl_eq_ker_proj : incl.range = proj.ker

attribute [instance] OrdinaryPDivisibleExtension.addCommGroup

/-- An isomorphism of connected-étale extensions `0 → 1 + I → E → Rat.PruferGroup p → 0`. -/
@[ext]
structure ExtensionEquiv {p : ℕ} {A : Type*} [CommRing A] {I : Ideal A}
    (E₁ E₂ : OrdinaryPDivisibleExtension p A I) where
  /-- Underlying additive group isomorphism. -/
  toAddEquiv : E₁.carrier ≃+ E₂.carrier
  /-- Compatibility with the inclusion of `1 + I`. -/
  comp_incl : toAddEquiv.toAddMonoidHom.comp E₁.incl = E₂.incl
  /-- Compatibility with the projection onto `ℚ_p / ℤ_p`. -/
  proj_comp : E₂.proj.comp toAddEquiv.toAddMonoidHom = E₁.proj

/-- Equivalence of `OrdinaryPDivisibleExtension`s. -/
def ExtensionEquiv.refl {p : ℕ} {A : Type*} [CommRing A] {I : Ideal A}
    (E : OrdinaryPDivisibleExtension p A I) : ExtensionEquiv E E where
  toAddEquiv := AddEquiv.refl E.carrier
  comp_incl := rfl
  proj_comp := rfl

/-- Symmetry of `ExtensionEquiv`. -/
def ExtensionEquiv.symm {p : ℕ} {A : Type*} [CommRing A] {I : Ideal A}
    {E₁ E₂ : OrdinaryPDivisibleExtension p A I} (e : ExtensionEquiv E₁ E₂) :
    ExtensionEquiv E₂ E₁ where
  toAddEquiv := e.toAddEquiv.symm
  comp_incl := by
    ext x
    have h := DFunLike.congr_fun e.comp_incl x
    change e.toAddEquiv (E₁.incl x) = E₂.incl x at h
    change e.toAddEquiv.symm (E₂.incl x) = E₁.incl x
    rw [← h, AddEquiv.symm_apply_apply]
  proj_comp := by
    ext y
    have h := DFunLike.congr_fun e.proj_comp (e.toAddEquiv.symm y)
    change E₂.proj (e.toAddEquiv (e.toAddEquiv.symm y)) = E₁.proj (e.toAddEquiv.symm y) at h
    change E₁.proj (e.toAddEquiv.symm y) = E₂.proj y
    rw [AddEquiv.apply_symm_apply] at h
    exact h.symm

/-- Transitivity of `ExtensionEquiv`. -/
def ExtensionEquiv.trans {p : ℕ} {A : Type*} [CommRing A] {I : Ideal A}
    {E₁ E₂ E₃ : OrdinaryPDivisibleExtension p A I}
    (e₁ : ExtensionEquiv E₁ E₂) (e₂ : ExtensionEquiv E₂ E₃) :
    ExtensionEquiv E₁ E₃ where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  comp_incl := by
    ext x
    have h1 := DFunLike.congr_fun e₁.comp_incl x
    have h2 := DFunLike.congr_fun e₂.comp_incl x
    change e₁.toAddEquiv (E₁.incl x) = E₂.incl x at h1
    change e₂.toAddEquiv (E₂.incl x) = E₃.incl x at h2
    change e₂.toAddEquiv (e₁.toAddEquiv (E₁.incl x)) = E₃.incl x
    rw [h1, h2]
  proj_comp := by
    ext y
    have h1 := DFunLike.congr_fun e₁.proj_comp y
    have h2 := DFunLike.congr_fun e₂.proj_comp (e₁.toAddEquiv y)
    change E₂.proj (e₁.toAddEquiv y) = E₁.proj y at h1
    change E₃.proj (e₂.toAddEquiv (e₁.toAddEquiv y)) = E₂.proj (e₁.toAddEquiv y) at h2
    change E₃.proj (e₂.toAddEquiv (e₁.toAddEquiv y)) = E₁.proj y
    rw [h2, h1]

/-- Two `OrdinaryPDivisibleExtension`s are isomorphic if an `ExtensionEquiv` exists between them. -/
def OrdinaryPDivisibleExtension.Isomorphic {p : ℕ} {A : Type*} [CommRing A] {I : Ideal A}
    (E₁ E₂ : OrdinaryPDivisibleExtension p A I) : Prop :=
  Nonempty (ExtensionEquiv E₁ E₂)

/-- Defining formula for `OrdinaryPDivisibleExtension.Isomorphic`. -/
theorem OrdinaryPDivisibleExtension.isomorphic_def {p : ℕ} {A : Type*} [CommRing A] {I : Ideal A}
    (E₁ E₂ : OrdinaryPDivisibleExtension p A I) :
    E₁.Isomorphic E₂ ↔ Nonempty (ExtensionEquiv E₁ E₂) :=
  by rfl

private theorem proj_eq_zero_iff_mem_range {p : ℕ} {A : Type*} [CommRing A] {I : Ideal A}
    (E : OrdinaryPDivisibleExtension p A I) (x : E.carrier) :
    E.proj x = 0 ↔ x ∈ E.incl.range := by
  rw [E.range_incl_eq_ker_proj, AddMonoidHom.mem_ker]

private theorem pow_prime_nsmul_lift_eq {p : ℕ} {A : Type*} [CommRing A] {I : Ideal A}
    (E : OrdinaryPDivisibleExtension p A I) {N : ℕ}
    (hkill : ∀ u : MultFormalPoints A I, p ^ N • u = 0)
    {x y : E.carrier} (hxy : E.proj x = E.proj y) :
    p ^ N • x = p ^ N • y := by
  have hker : E.proj (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨u, hu⟩ := (proj_eq_zero_iff_mem_range E (x - y)).mp hker
  have h0 : p ^ N • (x - y) = 0 := by
    rw [← hu, ← map_nsmul, hkill u, map_zero]
  rw [smul_sub, sub_eq_zero] at h0
  exact h0

private theorem pow_prime_nsmul_gen_lift_mem_range {p : ℕ} [hp : Fact p.Prime] {A : Type*}
    [CommRing A] {I : Ideal A} (E : OrdinaryPDivisibleExtension p A I) (N : ℕ) {eN : E.carrier}
    (heN : E.proj eN = Rat.pruferStdTower hp.out N) :
    p ^ N • eN ∈ E.incl.range := by
  rw [← proj_eq_zero_iff_mem_range, map_nsmul, heN,
    (Rat.isPDivisibleTower_pruferStdTower hp.out).pow_smul_eq_zero]

private theorem pow_prime_nsmul_gen_lift_compat {p : ℕ} [hp : Fact p.Prime] {A : Type*}
    [CommRing A] {I : Ideal A} (E : OrdinaryPDivisibleExtension p A I) {N M : ℕ}
    (hkillN : ∀ u : MultFormalPoints A I, p ^ N • u = 0) (hNM : N ≤ M)
    {eN eM : E.carrier} (heN : E.proj eN = Rat.pruferStdTower hp.out N)
    (heM : E.proj eM = Rat.pruferStdTower hp.out M) :
    p ^ M • eM = p ^ N • eN := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  have heM' : E.proj (p ^ d • eM) = Rat.pruferStdTower hp.out N := by
    rw [map_nsmul, heM, (Rat.isPDivisibleTower_pruferStdTower hp.out).pow_smul_add]
  have h1 := pow_prime_nsmul_lift_eq E hkillN (heN.trans heM'.symm)
  rw [← mul_smul, ← pow_add] at h1
  exact h1.symm

private theorem exists_serreTateParam {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    (E : OrdinaryPDivisibleExtension p A I) :
    ∃ q : multFormalSubgroup A I,
      ∀ ⦃M : ℕ⦄, e + m ≤ M → ∀ {eM : E.carrier}, E.proj eM = Rat.pruferStdTower hp.out M →
        E.incl (Additive.ofMul q) = p ^ M • eM := by
  let N := e + m
  obtain ⟨eN, heN⟩ := E.proj_surjective (Rat.pruferStdTower hp.out N)
  obtain ⟨q, hq⟩ := pow_prime_nsmul_gen_lift_mem_range E N heN
  refine ⟨q.toMul, fun M hM eM heM ↦ ?_⟩
  change E.incl q = p ^ M • eM
  rw [hq]
  exact (pow_prime_nsmul_gen_lift_compat E
    (pow_prime_nsmul_multFormalPoints_eq_zero hI hpA) hM heN heM).symm

/-- The canonical **Serre–Tate parameter** `q(E) ∈ 1 + I` attached to an ordinary connected-étale
extension `E` over `(A, I)` when `I ^ m = ⊥` and `(p : A) ^ e = 0`. -/
def serreTateParam {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] {I : Ideal A}
    {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    (E : OrdinaryPDivisibleExtension p A I) : multFormalSubgroup A I :=
  (exists_serreTateParam hI hpA E).choose

/-- Characterization of `PaperLib.SerreTate.serreTateParam`: for any `M ≥ e + m` and any lift `eM`
of
`Rat.pruferStdTower hp.out M`, `E.incl (Additive.ofMul (serreTateParam hI hpA E)) = p ^ M • eM`. -/
theorem incl_serreTateParam_eq {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] {I : Ideal A}
    {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    (E : OrdinaryPDivisibleExtension p A I) {M : ℕ} (hM : e + m ≤ M)
    {eM : E.carrier} (heM : E.proj eM = Rat.pruferStdTower hp.out M) :
    E.incl (Additive.ofMul (serreTateParam hI hpA E)) = p ^ M • eM :=
  (exists_serreTateParam hI hpA E).choose_spec hM heM

/-- The Serre–Tate parameter is invariant under extension isomorphisms. -/
theorem serreTateParam_eq_of_equiv {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    {E₁ E₂ : OrdinaryPDivisibleExtension p A I} (φ : ExtensionEquiv E₁ E₂) :
    serreTateParam hI hpA E₁ = serreTateParam hI hpA E₂ := by
  let N := e + m
  obtain ⟨e₁, he₁⟩ := E₁.proj_surjective (Rat.pruferStdTower hp.out N)
  have he₂ : E₂.proj (φ.toAddEquiv e₁) = Rat.pruferStdTower hp.out N := by
    have h := DFunLike.congr_fun φ.proj_comp e₁
    simpa [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, he₁] using h
  have h1 := incl_serreTateParam_eq hI hpA E₁ le_rfl he₁
  have h2 := incl_serreTateParam_eq hI hpA E₂ le_rfl he₂
  have hincl := DFunLike.congr_fun φ.comp_incl (Additive.ofMul (serreTateParam hI hpA E₁))
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hincl
  rw [h1, map_nsmul, ← h2] at hincl
  exact Additive.ofMul.injective (E₂.incl_injective hincl).symm

private def intCastInvPrime (p : ℕ) : ℤ →+ Rat.addSubgroupInvPrime p where
  toFun n := ⟨(n : ℚ), Rat.intCast_mem_addSubgroupInvPrimes {p} n⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private theorem intCastInvPrime_injective (p : ℕ) : Function.Injective (intCastInvPrime p) := by
  intro a b h
  have hq : (a : ℚ) = (b : ℚ) := congrArg Subtype.val h
  exact Int.cast_injective hq

private theorem mem_intSubgroupInInvPrimes_iff_exists {p : ℕ} {x : Rat.addSubgroupInvPrime p} :
    x ∈ Rat.intSubgroupInInvPrimes {p} ↔ ∃ n : ℤ, intCastInvPrime p n = x := by
  rw [Rat.mem_intSubgroupInInvPrimes, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, Subtype.ext ?_⟩
    simpa [intCastInvPrime] using hn
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp [intCastInvPrime]⟩

private def pushoutRelSubgroup (p : ℕ) (A : Type*) [CommRing A] (I : Ideal A)
    (q : multFormalSubgroup A I) :
    AddSubgroup (MultFormalPoints A I × Rat.addSubgroupInvPrime p) :=
  AddMonoidHom.range
    { toFun := fun n : ℤ ↦ (-(n • Additive.ofMul q), intCastInvPrime p n)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        simp only [add_zsmul, neg_add, map_add, Prod.mk_add_mk] }

/-- Explicit pushout of `0 → ℤ → ℤ[1/p] → ℚ_p/ℤ_p → 0` along `n ↦ q ^ n` for `q ∈ 1 + I`. -/
def pushoutExtension (p : ℕ) (A : Type*) [CommRing A] (I : Ideal A)
    (q : multFormalSubgroup A I) : OrdinaryPDivisibleExtension p A I where
  carrier := (MultFormalPoints A I × Rat.addSubgroupInvPrime p) ⧸ pushoutRelSubgroup p A I q
  incl :=
    { toFun := fun u ↦ QuotientAddGroup.mk (u, 0)
      map_zero' := rfl
      map_add' := fun _ _ ↦ by
        rw [← QuotientAddGroup.mk_add]
        exact congrArg QuotientAddGroup.mk (Prod.ext rfl (add_zero _).symm) }
  proj := QuotientAddGroup.lift (pushoutRelSubgroup p A I q)
    { toFun := fun uz ↦ Rat.pruferQuotientMk p uz.2
      map_zero' := map_zero (Rat.pruferQuotientMk p)
      map_add' := fun _ _ ↦ by simp } (by
      rintro _ ⟨n, rfl⟩
      rw [AddMonoidHom.mem_ker]
      change Rat.pruferQuotientMk p (intCastInvPrime p n) = 0
      rw [Rat.pruferQuotientMk_eq_zero_iff]
      exact mem_intSubgroupInInvPrimes_iff_exists.mpr ⟨n, rfl⟩)
  incl_injective := by
    intro u₁ u₂ h
    change QuotientAddGroup.mk (u₁, (0 : Rat.addSubgroupInvPrime p)) =
      QuotientAddGroup.mk (u₂, 0) at h
    rw [QuotientAddGroup.eq] at h
    rcases h with ⟨n, hn⟩
    have hn1 : -(n • Additive.ofMul q) = -u₁ + u₂ := congrArg Prod.fst hn
    have hn2 : intCastInvPrime p n = intCastInvPrime p 0 := by
      simpa using congrArg Prod.snd hn
    have hn0 : n = 0 := intCastInvPrime_injective p hn2
    subst hn0
    simp only [zero_zsmul, neg_zero] at hn1
    exact neg_add_eq_zero.mp hn1.symm
  proj_surjective := by
    intro y
    obtain ⟨z, rfl⟩ := Rat.pruferQuotientMk_surjective p y
    exact ⟨QuotientAddGroup.mk (0, z), rfl⟩
  range_incl_eq_ker_proj := by
    ext x
    obtain ⟨⟨u, z⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (∃ v, QuotientAddGroup.mk (v, 0) = QuotientAddGroup.mk (u, z)) ↔
      Rat.pruferQuotientMk p z = 0
    constructor
    · rintro ⟨v, hv⟩
      rw [QuotientAddGroup.eq] at hv
      rcases hv with ⟨n, hn⟩
      have hn2 : intCastInvPrime p n = z := by simpa using congrArg Prod.snd hn
      rw [Rat.pruferQuotientMk_eq_zero_iff]
      exact mem_intSubgroupInInvPrimes_iff_exists.mpr ⟨n, hn2⟩
    · intro hz
      rw [Rat.pruferQuotientMk_eq_zero_iff, mem_intSubgroupInInvPrimes_iff_exists] at hz
      obtain ⟨n, hn⟩ := hz
      refine ⟨u + n • Additive.ofMul q, ?_⟩
      rw [QuotientAddGroup.eq]
      refine ⟨n, ?_⟩
      refine Prod.ext ?_ ?_
      · change (-(n • Additive.ofMul q) : MultFormalPoints A I) =
          -(u + n • Additive.ofMul q) + u
        abel
      · simp [hn]

/-- The Serre–Tate parameter of `PaperLib.SerreTate.pushoutExtension p A I q` equals `q`. -/
@[simp, grind =]
theorem serreTateParam_pushoutExtension {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    (q : multFormalSubgroup A I) :
    serreTateParam hI hpA (pushoutExtension p A I q) = q := by
  let N := e + m
  let zN : Rat.addSubgroupInvPrime p :=
    ⟨((p : ℚ) ^ N)⁻¹, Rat.inv_natCast_pow_mem_addSubgroupInvPrime hp.out N⟩
  let eN : (MultFormalPoints A I × Rat.addSubgroupInvPrime p) ⧸ pushoutRelSubgroup p A I q :=
    QuotientAddGroup.mk (0, zN)
  have heN : (pushoutExtension p A I q).proj eN = Rat.pruferStdTower hp.out N := by
    rw [Rat.pruferStdTower_def]
    rfl
  have hincl := incl_serreTateParam_eq hI hpA (pushoutExtension p A I q) le_rfl heN
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpow_zN : p ^ N • zN = intCastInvPrime p 1 := by
    ext
    simp [zN, intCastInvPrime, nsmul_eq_mul, mul_inv_cancel₀ (pow_ne_zero N hp_ne)]
  have hpN : p ^ (e + m) • eN = (pushoutExtension p A I q).incl (Additive.ofMul q) := by
    change QuotientAddGroup.mk (p ^ N • (0, zN)) = QuotientAddGroup.mk (Additive.ofMul q, 0)
    rw [Prod.smul_mk, smul_zero, hpow_zN]
    symm
    rw [QuotientAddGroup.eq]
    refine ⟨1, ?_⟩
    refine Prod.ext ?_ ?_
    · change -(1 • Additive.ofMul q) = -(Additive.ofMul q) + 0
      simp
    · simp
  exact Additive.ofMul.injective ((pushoutExtension p A I q).incl_injective (hincl.trans hpN))

section Classification

private noncomputable def dworkTower {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} (E : OrdinaryPDivisibleExtension p A I) (N n : ℕ) : E.carrier :=
  p ^ N • (E.proj_surjective (Rat.pruferStdTower hp.out (n + N))).choose

private theorem dworkTower_proj {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] {I : Ideal A}
    (E : OrdinaryPDivisibleExtension p A I) (N n : ℕ) :
    E.proj (dworkTower E N n) = Rat.pruferStdTower hp.out n := by
  unfold dworkTower
  rw [map_nsmul, (E.proj_surjective (Rat.pruferStdTower hp.out (n + N))).choose_spec,
    (Rat.isPDivisibleTower_pruferStdTower hp.out).pow_smul_add]

private theorem p_nsmul_dworkTower_succ {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} (E : OrdinaryPDivisibleExtension p A I) {N : ℕ}
    (hkill : ∀ u : MultFormalPoints A I, p ^ N • u = 0) (n : ℕ) :
    p • dworkTower E N (n + 1) = dworkTower E N n := by
  unfold dworkTower
  have hproj :
      E.proj (p • (E.proj_surjective (Rat.pruferStdTower hp.out (n + 1 + N))).choose) =
        E.proj (E.proj_surjective (Rat.pruferStdTower hp.out (n + N))).choose := by
    rw [map_nsmul, (E.proj_surjective _).choose_spec, (E.proj_surjective _).choose_spec,
      show n + 1 + N = (n + N) + 1 by omega,
      (Rat.isPDivisibleTower_pruferStdTower hp.out).smul_succ]
  rw [smul_comm]
  exact pow_prime_nsmul_lift_eq E hkill hproj

private theorem pow_p_nsmul_dworkTower_add {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} (E : OrdinaryPDivisibleExtension p A I) {N : ℕ}
    (hkill : ∀ u : MultFormalPoints A I, p ^ N • u = 0) (n d : ℕ) :
    p ^ d • dworkTower E N (n + d) = dworkTower E N n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega, pow_succ, mul_smul,
      p_nsmul_dworkTower_succ E hkill, ih]

private theorem dworkTower_zsmul_eq {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} (E : OrdinaryPDivisibleExtension p A I) {N : ℕ}
    (hkill : ∀ u : MultFormalPoints A I, p ^ N • u = 0) {a b : ℤ} {k l : ℕ}
    (heq : (a : ℚ) / (p : ℚ) ^ k = (b : ℚ) / (p : ℚ) ^ l) :
    a • dworkTower E N k = b • dworkTower E N l := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hq : (a : ℚ) * (p : ℚ) ^ l = (b : ℚ) * (p : ℚ) ^ k := by
    field_simp [hp0] at heq
    exact heq.trans (mul_comm _ _)
  have hint : a * (p : ℤ) ^ l = b * (p : ℤ) ^ k := by
    exact_mod_cast hq
  calc a • dworkTower E N k
      = (a * (p : ℤ) ^ l) • dworkTower E N (k + l) := by
          rw [← pow_p_nsmul_dworkTower_add E hkill k l, ← natCast_zsmul, Nat.cast_pow,
            ← mul_zsmul]
    _ = (b * (p : ℤ) ^ k) • dworkTower E N (l + k) := by
          rw [hint, add_comm k l]
    _ = b • dworkTower E N l := by
          rw [mul_zsmul, ← Nat.cast_pow, natCast_zsmul, pow_p_nsmul_dworkTower_add E hkill l k]

private noncomputable def dworkSectionHom {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} (E : OrdinaryPDivisibleExtension p A I) {N : ℕ}
    (hkill : ∀ u : MultFormalPoints A I, p ^ N • u = 0) :
    Rat.addSubgroupInvPrime p →+ E.carrier where
  toFun x :=
    let hx := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.out).mp x.2
    hx.choose • dworkTower E N hx.choose_spec.choose
  map_zero' := by
    let h0 := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.out).mp
      (0 : Rat.addSubgroupInvPrime p).2
    simpa using dworkTower_zsmul_eq E hkill (a := h0.choose) (b := 0)
      (k := h0.choose_spec.choose) (l := 0) (by rw [← h0.choose_spec.choose_spec]; simp)
  map_add' x y := by
    let hx := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.out).mp x.2
    let hy := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.out).mp y.2
    let hxy := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.out).mp (x + y).2
    let a := hx.choose; let kx := hx.choose_spec.choose
    let b := hy.choose; let ky := hy.choose_spec.choose
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hsum_q : ((x + y : Rat.addSubgroupInvPrime p) : ℚ) =
        ((a * (p : ℤ) ^ ky + b * (p : ℤ) ^ kx : ℤ) : ℚ) / (p : ℚ) ^ (kx + ky) := by
      rw [AddSubgroup.coe_add, hx.choose_spec.choose_spec, hy.choose_spec.choose_spec,
        div_add_div _ _ (pow_ne_zero kx hp0) (pow_ne_zero ky hp0), pow_add]
      push_cast; ring
    have h1 : hxy.choose • dworkTower E N hxy.choose_spec.choose =
        (a * (p : ℤ) ^ ky + b * (p : ℤ) ^ kx) • dworkTower E N (kx + ky) :=
      dworkTower_zsmul_eq E hkill (by rw [← hxy.choose_spec.choose_spec, hsum_q])
    change hxy.choose • dworkTower E N hxy.choose_spec.choose =
      a • dworkTower E N kx + b • dworkTower E N ky
    rw [h1, add_zsmul]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [mul_zsmul, ← Nat.cast_pow, natCast_zsmul, pow_p_nsmul_dworkTower_add E hkill kx ky]
    · rw [mul_zsmul, ← Nat.cast_pow, natCast_zsmul, add_comm kx ky,
        pow_p_nsmul_dworkTower_add E hkill ky kx]

private theorem dworkSectionHom_proj {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} (E : OrdinaryPDivisibleExtension p A I) {N : ℕ}
    (hkill : ∀ u : MultFormalPoints A I, p ^ N • u = 0) (z : Rat.addSubgroupInvPrime p) :
    E.proj (dworkSectionHom E hkill z) = Rat.pruferQuotientMk p z := by
  let hz := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.out).mp z.2
  change E.proj (hz.choose • dworkTower E N hz.choose_spec.choose) = Rat.pruferQuotientMk p z
  rw [map_zsmul, dworkTower_proj, Rat.pruferStdTower_def, ← map_zsmul]
  congr 1
  ext
  rw [AddSubgroupClass.coe_zsmul]
  dsimp only
  rw [zsmul_eq_mul, ← div_eq_mul_inv]
  exact hz.choose_spec.choose_spec.symm

private theorem dworkSectionHom_intCast {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    (E : OrdinaryPDivisibleExtension p A I) (n : ℤ) :
    dworkSectionHom E (pow_prime_nsmul_multFormalPoints_eq_zero hI hpA) (intCastInvPrime p n) =
      n • E.incl (Additive.ofMul (serreTateParam hI hpA E)) := by
  let hz := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.out).mp (intCastInvPrime p n).2
  have h1 : dworkSectionHom E (pow_prime_nsmul_multFormalPoints_eq_zero hI hpA)
      (intCastInvPrime p n) = n • dworkTower E (e + m) 0 := by
    change hz.choose • dworkTower E (e + m) hz.choose_spec.choose = n • dworkTower E (e + m) 0
    refine dworkTower_zsmul_eq E (pow_prime_nsmul_multFormalPoints_eq_zero hI hpA) ?_
    rw [← hz.choose_spec.choose_spec, pow_zero, div_one]
    rfl
  rw [h1]
  congr 1
  unfold dworkTower
  exact (incl_serreTateParam_eq hI hpA E le_rfl (by
    simpa only [zero_add] using
      (E.proj_surjective (Rat.pruferStdTower hp.out (0 + (e + m)))).choose_spec)).symm

/-- Canonical isomorphism between `PaperLib.SerreTate.pushoutExtension p A I (serreTateParam hI hpA
E)`
and `E`. -/
def pushoutExtensionEquivOfSerreTateParam {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    (E : OrdinaryPDivisibleExtension p A I) :
    ExtensionEquiv (pushoutExtension p A I (serreTateParam hI hpA E)) E := by
  let q := serreTateParam hI hpA E
  let hkill := pow_prime_nsmul_multFormalPoints_eq_zero hI hpA
  let σ := dworkSectionHom E hkill
  let rawHom : MultFormalPoints A I × Rat.addSubgroupInvPrime p →+ E.carrier :=
    { toFun := fun uz ↦ E.incl uz.1 + σ uz.2
      map_zero' := by simp
      map_add' := fun a b ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel }
  let liftHom : (pushoutExtension p A I q).carrier →+ E.carrier :=
    QuotientAddGroup.lift (pushoutRelSubgroup p A I q) rawHom (by
      rintro _ ⟨n, rfl⟩
      rw [AddMonoidHom.mem_ker]
      change E.incl (-(n • Additive.ofMul q)) + σ (intCastInvPrime p n) = 0
      rw [map_neg, map_zsmul, dworkSectionHom_intCast hI hpA E n, neg_add_cancel])
  have hcomp_incl : liftHom.comp (pushoutExtension p A I q).incl = E.incl := by
    ext u
    change liftHom (QuotientAddGroup.mk (u, 0)) = E.incl u
    change E.incl u + σ 0 = E.incl u
    simp
  have hproj_comp : E.proj.comp liftHom = (pushoutExtension p A I q).proj := by
    ext x
    obtain ⟨⟨u, z⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    change E.proj (E.incl u + σ z) = Rat.pruferQuotientMk p z
    rw [map_add, (proj_eq_zero_iff_mem_range E (E.incl u)).mpr ⟨u, rfl⟩, zero_add]
    exact dworkSectionHom_proj E hkill z
  have hbij : Function.Bijective liftHom := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hpx : (pushoutExtension p A I q).proj x = 0 := by
        have := congrArg E.proj hx
        rw [map_zero] at this
        simpa [AddMonoidHom.comp_apply] using
          (DFunLike.congr_fun hproj_comp x).symm.trans this
      obtain ⟨u, rfl⟩ := (proj_eq_zero_iff_mem_range _ x).mp hpx
      have hiu := DFunLike.congr_fun hcomp_incl u
      change liftHom ((pushoutExtension p A I q).incl u) = E.incl u at hiu
      rw [hx] at hiu
      have hu0 : u = 0 := E.incl_injective (hiu.symm.trans (map_zero E.incl).symm)
      rw [hu0, map_zero]
    · intro y
      obtain ⟨x₁, hx₁⟩ := (pushoutExtension p A I q).proj_surjective (E.proj y)
      have hker : E.proj (y - liftHom x₁) = 0 := by
        have hp1 := DFunLike.congr_fun hproj_comp x₁
        change E.proj (liftHom x₁) = (pushoutExtension p A I q).proj x₁ at hp1
        rw [map_sub, hp1, hx₁, sub_self]
      obtain ⟨u, hu⟩ := (proj_eq_zero_iff_mem_range E (y - liftHom x₁)).mp hker
      refine ⟨x₁ + (pushoutExtension p A I q).incl u, ?_⟩
      rw [map_add]
      have hiu := DFunLike.congr_fun hcomp_incl u
      change liftHom ((pushoutExtension p A I q).incl u) = E.incl u at hiu
      rw [hiu, hu]
      abel
  exact
    { toAddEquiv := AddEquiv.ofBijective liftHom hbij
      comp_incl := hcomp_incl
      proj_comp := hproj_comp }

/-- Every Artinian extension `E` is isomorphic to
`pushoutExtension p A I (serreTateParam hI hpA E)`. -/
theorem pushoutExtension_isomorphic_of_serreTateParam {p : ℕ} [Fact p.Prime] {A : Type*}
    [CommRing A] {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    (E : OrdinaryPDivisibleExtension p A I) :
    (pushoutExtension p A I (serreTateParam hI hpA E)).Isomorphic E :=
  ⟨pushoutExtensionEquivOfSerreTateParam hI hpA E⟩

/-- Classification of extensions: `pushoutExtension p A I q` is isomorphic to `E` if and only if
`serreTateParam hI hpA E = q`. -/
theorem pushoutExtension_isomorphic_iff {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    (q : multFormalSubgroup A I) (E : OrdinaryPDivisibleExtension p A I) :
    (pushoutExtension p A I q).Isomorphic E ↔ serreTateParam hI hpA E = q := by
  constructor
  · rintro ⟨φ⟩
    rw [← serreTateParam_eq_of_equiv hI hpA φ, serreTateParam_pushoutExtension]
  · rintro rfl
    exact pushoutExtension_isomorphic_of_serreTateParam hI hpA E

/-- Two Artinian extensions over `(A, I)` are isomorphic if and only if they have the same
Serre–Tate parameter in `1 + I`. -/
theorem isomorphic_iff_serreTateParam_eq {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpA : (p : A) ^ e = 0)
    (E₁ E₂ : OrdinaryPDivisibleExtension p A I) :
    E₁.Isomorphic E₂ ↔ serreTateParam hI hpA E₁ = serreTateParam hI hpA E₂ := by
  constructor
  · rintro ⟨φ⟩
    exact serreTateParam_eq_of_equiv hI hpA φ
  · intro h
    have h1 := pushoutExtensionEquivOfSerreTateParam hI hpA E₁
    have h2 := pushoutExtensionEquivOfSerreTateParam hI hpA E₂
    rw [h] at h1
    exact ⟨h1.symm.trans h2⟩

end Classification

section FunctorialityAndUniversal

open PowerSeries

/-- Functoriality of `PaperLib.SerreTate.multFormalSubgroup` along a ring homomorphism `f : A →+* B`
mapping `I` into `J`. -/
def multFormalSubgroupMap {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
    (f : A →+* B) (hf : I.map f ≤ J) : multFormalSubgroup A I →* multFormalSubgroup B J where
  toFun u := ⟨Units.map f.toMonoidHom u.1, by
    rw [mem_multFormalSubgroup_iff, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, ← map_one f, ← map_sub]
    exact hf (Ideal.mem_map_of_mem f ((mem_multFormalSubgroup_iff u.1).mp u.2))⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- Value of `PaperLib.SerreTate.multFormalSubgroupMap` in `B`. -/
@[simp, grind =]
theorem coe_multFormalSubgroupMap {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A}
    {J : Ideal B} (f : A →+* B) (hf : I.map f ≤ J) (u : multFormalSubgroup A I) :
    ((multFormalSubgroupMap f hf u : Bˣ) : B) = f ((u : Aˣ) : A) :=
  by rfl

/-- Additive functoriality `MultFormalPoints A I →+ MultFormalPoints B J`. -/
def multFormalPointsMap {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
    (f : A →+* B) (hf : I.map f ≤ J) : MultFormalPoints A I →+ MultFormalPoints B J :=
  (multFormalSubgroupMap f hf).toAdditive

private def mapExtensionRelSubgroup {p : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I.map f ≤ J)
    (E : OrdinaryPDivisibleExtension p A I) :
    AddSubgroup (MultFormalPoints B J × E.carrier) :=
  AddMonoidHom.range
    { toFun := fun u : MultFormalPoints A I ↦ (-(multFormalPointsMap f hf u), E.incl u)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        simp only [map_add, neg_add, Prod.mk_add_mk] }

/-- Pushforward `f_* E` of an ordinary `p`-divisible extension `E` over `(A, I)` along
`f : (A, I) → (B, J)`. -/
def mapExtension {p : ℕ} {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
    (f : A →+* B) (hf : I.map f ≤ J) (E : OrdinaryPDivisibleExtension p A I) :
    OrdinaryPDivisibleExtension p B J where
  carrier := (MultFormalPoints B J × E.carrier) ⧸ mapExtensionRelSubgroup f hf E
  incl :=
    { toFun := fun v ↦ QuotientAddGroup.mk (v, 0)
      map_zero' := rfl
      map_add' := fun _ _ ↦ by
        rw [← QuotientAddGroup.mk_add]
        exact congrArg QuotientAddGroup.mk (Prod.ext rfl (add_zero _).symm) }
  proj := QuotientAddGroup.lift (mapExtensionRelSubgroup f hf E)
    { toFun := fun ve ↦ E.proj ve.2
      map_zero' := map_zero E.proj
      map_add' := fun a b ↦ by simp } (by
      rintro _ ⟨u, rfl⟩
      rw [AddMonoidHom.mem_ker]
      exact (proj_eq_zero_iff_mem_range E (E.incl u)).mpr ⟨u, rfl⟩)
  incl_injective := by
    intro v₁ v₂ h
    change QuotientAddGroup.mk (v₁, (0 : E.carrier)) = QuotientAddGroup.mk (v₂, 0) at h
    rw [QuotientAddGroup.eq] at h
    rcases h with ⟨u, hu⟩
    have hu1 : -(multFormalPointsMap f hf u) = -v₁ + v₂ := congrArg Prod.fst hu
    have hu2 : E.incl u = E.incl 0 := by simpa using congrArg Prod.snd hu
    have hu0 : u = 0 := E.incl_injective hu2
    subst hu0
    simp only [map_zero, neg_zero] at hu1
    exact (neg_add_eq_zero.mp hu1.symm)
  proj_surjective := by
    intro y
    obtain ⟨x, hx⟩ := E.proj_surjective y
    exact ⟨QuotientAddGroup.mk (0, x), hx⟩
  range_incl_eq_ker_proj := by
    ext z
    obtain ⟨⟨v, x⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
    change (∃ w, QuotientAddGroup.mk (w, 0) = QuotientAddGroup.mk (v, x)) ↔ E.proj x = 0
    constructor
    · rintro ⟨w, hw⟩
      rw [QuotientAddGroup.eq] at hw
      rcases hw with ⟨u, hu⟩
      have hu2 : E.incl u = x := by simpa using congrArg Prod.snd hu
      rw [← hu2]
      exact (proj_eq_zero_iff_mem_range E (E.incl u)).mpr ⟨u, rfl⟩
    · intro hx
      obtain ⟨u, rfl⟩ := (proj_eq_zero_iff_mem_range E x).mp hx
      refine ⟨v + multFormalPointsMap f hf u, ?_⟩
      rw [QuotientAddGroup.eq]
      refine ⟨u, ?_⟩
      refine Prod.ext ?_ ?_
      · change -(multFormalPointsMap f hf u) = -(v + multFormalPointsMap f hf u) + v
        abel
      · simp

/-- Functoriality of the Serre–Tate parameter under pushforward
`PaperLib.SerreTate.mapExtension`. -/
theorem serreTateParam_mapExtension {p : ℕ} [hp : Fact p.Prime] {A B : Type*} [CommRing A]
    [CommRing B] {I : Ideal A} {J : Ideal B} {mA eA mB eB : ℕ} (hI : I ^ mA = ⊥)
    (hpA : (p : A) ^ eA = 0) (hJ : J ^ mB = ⊥) (hpB : (p : B) ^ eB = 0) (f : A →+* B)
    (hf : I.map f ≤ J) (E : OrdinaryPDivisibleExtension p A I) :
    serreTateParam hJ hpB (mapExtension f hf E) =
      multFormalSubgroupMap f hf (serreTateParam hI hpA E) := by
  let M := max (eA + mA) (eB + mB)
  obtain ⟨eM, heM⟩ := E.proj_surjective (Rat.pruferStdTower hp.out M)
  let eM' : (MultFormalPoints B J × E.carrier) ⧸ mapExtensionRelSubgroup f hf E :=
    QuotientAddGroup.mk (0, eM)
  have heM' : (mapExtension f hf E).proj eM' = Rat.pruferStdTower hp.out M := heM
  have hinclB := incl_serreTateParam_eq hJ hpB (mapExtension f hf E) (le_max_right _ _) heM'
  have hinclA := incl_serreTateParam_eq hI hpA E (le_max_left _ _) heM
  have hrel : p ^ M • eM' =
      (mapExtension f hf E).incl
        (multFormalPointsMap f hf (Additive.ofMul (serreTateParam hI hpA E))) := by
    change QuotientAddGroup.mk (p ^ M • (0, eM)) =
      QuotientAddGroup.mk (multFormalPointsMap f hf (Additive.ofMul (serreTateParam hI hpA E)), 0)
    rw [Prod.smul_mk, smul_zero, ← hinclA]
    symm
    rw [QuotientAddGroup.eq]
    refine ⟨Additive.ofMul (serreTateParam hI hpA E), ?_⟩
    refine Prod.ext ?_ ?_
    · change -(multFormalPointsMap f hf _) = -(multFormalPointsMap f hf _) + 0
      simp
    · simp
  exact Additive.ofMul.injective ((mapExtension f hf E).incl_injective (hinclB.trans hrel))

/-- The truncated Serre–Tate coordinate ring `W(k)⟦X⟧ / (p, X)^N`. -/
abbrev truncatedRing (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (N : ℕ) : Type _ :=
  (WittVector p k)⟦X⟧ ⧸ (maximalIdeal p k) ^ N

/-- The nilpotent maximal-like ideal `(p, X) mod (p, X)^N` of `PaperLib.SerreTate.truncatedRing p k
N`. -/
def truncatedIdeal (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (N : ℕ) :
    Ideal (truncatedRing p k N) :=
  (maximalIdeal p k).map (Ideal.Quotient.mk ((maximalIdeal p k) ^ N))

/-- `truncatedIdeal p k N` is nilpotent of index `N`. -/
theorem truncatedIdeal_pow_eq_bot (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (N : ℕ) :
    (truncatedIdeal p k N) ^ N = ⊥ := by
  rw [truncatedIdeal, ← Ideal.map_pow, eq_bot_iff]
  refine Ideal.map_le_iff_le_comap.mpr ?_
  intro F hF
  rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  exact hF

/-- `(p : truncatedRing p k N) ^ N = 0` when `k` has characteristic `p`. -/
theorem p_pow_eq_zero_truncatedRing (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (N : ℕ) : (p : truncatedRing p k N) ^ N = 0 := by
  have hpC : (p : (WittVector p k)⟦X⟧) = PowerSeries.C (p : WittVector p k) := by simp
  have hmem : (p : (WittVector p k)⟦X⟧) ^ N ∈ (maximalIdeal p k) ^ N := by
    rw [hpC]
    exact Ideal.pow_mem_pow (C_p_mem_maximalIdeal p k) N
  rw [← map_natCast (Ideal.Quotient.mk ((maximalIdeal p k) ^ N)) p, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]
  exact hmem

/-- The universal multiplicative coordinate `q_univ = 1 + t mod (p, t)^N` inside
`PaperLib.SerreTate.truncatedRing p k N`. -/
def universalCoord (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (N : ℕ) :
    multFormalSubgroup (truncatedRing p k N) (truncatedIdeal p k N) :=
  oneAddOfNilpotent ⟨N, truncatedIdeal_pow_eq_bot p k N⟩
    (Ideal.mem_map_of_mem _ (X_mem_maximalIdeal p k))

/-- Value of `PaperLib.SerreTate.universalCoord` in `PaperLib.SerreTate.truncatedRing p k N`. -/
@[simp, grind =]
theorem coe_universalCoord (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (N : ℕ) :
    ((universalCoord p k N : (truncatedRing p k N)ˣ) : truncatedRing p k N) =
      Ideal.Quotient.mk ((maximalIdeal p k) ^ N) (serreTateQ (WittVector p k)) := by
  have hx : Ideal.Quotient.mk ((maximalIdeal p k) ^ N) PowerSeries.X ∈ truncatedIdeal p k N :=
    Ideal.mem_map_of_mem _ (X_mem_maximalIdeal p k)
  change ((oneAddOfNilpotent (I := truncatedIdeal p k N) ⟨N, truncatedIdeal_pow_eq_bot p k N⟩ hx :
      (truncatedRing p k N)ˣ) : truncatedRing p k N) =
    Ideal.Quotient.mk ((maximalIdeal p k) ^ N) (serreTateQ (WittVector p k))
  rw [coe_oneAddOfNilpotent, serreTateQ_def, map_add, map_one]

/-- The universal connected-étale `p`-divisible extension over the truncated coordinate ring
`W(k)⟦X⟧ / (p, X)^N`. -/
def universalTruncatedExtension (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (N : ℕ) :
    OrdinaryPDivisibleExtension p (truncatedRing p k N) (truncatedIdeal p k N) :=
  pushoutExtension p (truncatedRing p k N) (truncatedIdeal p k N) (universalCoord p k N)

/-- The Serre–Tate parameter of `PaperLib.SerreTate.universalTruncatedExtension p k N` is
`PaperLib.SerreTate.universalCoord p k N`. -/
@[simp, grind =]
theorem serreTateParam_universalTruncatedExtension (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] (N : ℕ) :
    serreTateParam (truncatedIdeal_pow_eq_bot p k N) (p_pow_eq_zero_truncatedRing p k N)
        (universalTruncatedExtension p k N) =
      universalCoord p k N :=
  serreTateParam_pushoutExtension _ _ _

private def evalAtOneUnitNilp {p : ℕ} [Fact p.Prime] (k : Type*) [CommRing k]
    {A : Type*} [CommRing A] [Algebra (WittVector p k) A] {I : Ideal A} {m : ℕ}
    (hI : I ^ m = ⊥) (q : multFormalSubgroup A I) :
    (WittVector p k)⟦X⟧ →ₐ[WittVector p k] A :=
  have : IsAdicComplete I A := isAdicComplete_of_pow_eq_bot ⟨m, hI⟩
  evalAtOneUnit (p := p) (k := k) ((q : Aˣ) : A) ((mem_multFormalSubgroup_iff q.1).mp q.2)

private theorem map_maximalIdeal_evalAtOneUnitNilp_le {p : ℕ} [Fact p.Prime] (k : Type*)
    [CommRing k] [CharP k p] [PerfectRing k p] {A : Type*} [CommRing A]
    [Algebra (WittVector p k) A] {I : Ideal A} {m : ℕ} (hI : I ^ m = ⊥)
    (hpI : (p : A) ∈ I) (q : multFormalSubgroup A I) :
    (maximalIdeal p k).map (evalAtOneUnitNilp k hI q).toRingHom ≤ I := by
  have : IsAdicComplete I A := isAdicComplete_of_pow_eq_bot ⟨m, hI⟩
  exact map_maximalIdeal_evalAtOneUnit_le hpI ((q : Aˣ) : A)
    ((mem_multFormalSubgroup_iff q.1).mp q.2)

private theorem evalAtOneUnitNilp_serreTateQ {p : ℕ} [Fact p.Prime] (k : Type*) [CommRing k]
    {A : Type*} [CommRing A] [Algebra (WittVector p k) A] {I : Ideal A} {m : ℕ}
    (hI : I ^ m = ⊥) (q : multFormalSubgroup A I) :
    evalAtOneUnitNilp k hI q (serreTateQ (WittVector p k)) = ((q : Aˣ) : A) := by
  have : IsAdicComplete I A := isAdicComplete_of_pow_eq_bot ⟨m, hI⟩
  exact evalAtOneUnit_serreTateQ ((q : Aˣ) : A) ((mem_multFormalSubgroup_iff q.1).mp q.2)

/-- Classifying `WittVector p k`-algebra homomorphism `W(k)⟦X⟧ / (p, X)^m →ₐ A` associated to
`q ∈ 1 + I` whenever `I ^ m = ⊥` and `p ∈ I`. -/
def evalTruncOneUnit {p : ℕ} [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
    {A : Type*} [CommRing A] [Algebra (WittVector p k) A] {I : Ideal A} {m : ℕ}
    (hI : I ^ m = ⊥) (hpI : (p : A) ∈ I) (q : multFormalSubgroup A I) :
    truncatedRing p k m →ₐ[WittVector p k] A :=
  Ideal.Quotient.liftₐ ((maximalIdeal p k) ^ m) (evalAtOneUnitNilp k hI q) (fun F hF ↦ by
    have hmap : ((maximalIdeal p k) ^ m).map (evalAtOneUnitNilp k hI q).toRingHom ≤ I ^ m := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (map_maximalIdeal_evalAtOneUnitNilp_le k hI hpI q) m
    have hmem : evalAtOneUnitNilp k hI q F ∈ I ^ m := hmap (Ideal.mem_map_of_mem _ hF)
    rw [hI, Ideal.mem_bot] at hmem
    exact hmem)

/-- `PaperLib.SerreTate.evalTruncOneUnit` maps `PaperLib.SerreTate.truncatedIdeal p k m` into
`I`. -/
theorem map_truncatedIdeal_evalTruncOneUnit_le {p : ℕ} [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] [PerfectRing k p] {A : Type*} [CommRing A] [Algebra (WittVector p k) A]
    {I : Ideal A} {m : ℕ} (hI : I ^ m = ⊥) (hpI : (p : A) ∈ I) (q : multFormalSubgroup A I) :
    (truncatedIdeal p k m).map (evalTruncOneUnit k hI hpI q : truncatedRing p k m →+* A) ≤ I := by
  rw [truncatedIdeal, Ideal.map_map]
  have hcomp_hom :
      (evalTruncOneUnit k hI hpI q : truncatedRing p k m →+* A).comp
          (Ideal.Quotient.mk ((maximalIdeal p k) ^ m)) =
        (evalAtOneUnitNilp k hI q).toRingHom := by
    ext F
    rfl
  rw [hcomp_hom]
  exact map_maximalIdeal_evalAtOneUnitNilp_le k hI hpI q

/-- `PaperLib.SerreTate.evalTruncOneUnit` sends `PaperLib.SerreTate.universalCoord p k m` to `q`. -/
@[simp, grind =]
theorem evalTruncOneUnit_universalCoord {p : ℕ} [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] [PerfectRing k p] {A : Type*} [CommRing A] [Algebra (WittVector p k) A]
    {I : Ideal A} {m : ℕ} (hI : I ^ m = ⊥) (hpI : (p : A) ∈ I) (q : multFormalSubgroup A I) :
    multFormalSubgroupMap (evalTruncOneUnit k hI hpI q : truncatedRing p k m →+* A)
        (map_truncatedIdeal_evalTruncOneUnit_le k hI hpI q) (universalCoord p k m) =
      q := by
  ext
  rw [coe_multFormalSubgroupMap, coe_universalCoord]
  exact evalAtOneUnitNilp_serreTateQ k hI q

/-- **Universal Serre–Tate Pullback Theorem**: any connected-étale ordinary `p`-divisible
extension `E` over `(A, I)` (with `I ^ m = ⊥`, `p ∈ I`, and `p ^ e = 0`) is isomorphic to the
pushforward of `PaperLib.SerreTate.universalTruncatedExtension p k m` along the unique classifying
homomorphism `W(k)⟦X⟧ / (p, X)^m → A` sending `q_univ = 1 + t` to `q(E)`. -/
theorem universal_pullback_classification {p : ℕ} [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] [PerfectRing k p] {A : Type*} [CommRing A] [Algebra (WittVector p k) A]
    {I : Ideal A} {m e : ℕ} (hI : I ^ m = ⊥) (hpI : (p : A) ∈ I) (hpA : (p : A) ^ e = 0)
    (E : OrdinaryPDivisibleExtension p A I) :
    (mapExtension (evalTruncOneUnit k hI hpI (serreTateParam hI hpA E) : truncatedRing p k m →+* A)
        (map_truncatedIdeal_evalTruncOneUnit_le k hI hpI (serreTateParam hI hpA E))
        (universalTruncatedExtension p k m)).Isomorphic E := by
  rw [isomorphic_iff_serreTateParam_eq hI hpA]
  rw [serreTateParam_mapExtension (truncatedIdeal_pow_eq_bot p k m)
      (p_pow_eq_zero_truncatedRing p k m) hI hpA,
    serreTateParam_universalTruncatedExtension, evalTruncOneUnit_universalCoord]

end FunctorialityAndUniversal

end Extensions

end OrdinaryPDivisible

section FormalGroupBridge

/-- Canonical lift of `FormalGroup.𝔾ₘ` over any ring homomorphism with a section, realizing the
canonical multiplicative lift inside `TauCeti.FormalGroupLift`. -/
def formalGroupLiftGm {A k : Type*} [CommRing A] [CommRing k] (π : A →+* k) (s : k →+* A)
    (hs : π.comp s = RingHom.id k) :
    TauCeti.FormalGroupLift π (FormalGroup.𝔾ₘ : FormalGroup k) :=
  TauCeti.FormalGroupLift.ofSection FormalGroup.𝔾ₘ π s hs

/-- The underlying formal group of `PaperLib.SerreTate.formalGroupLiftGm` is `p`-ordinary for every
`p ≥ 1`. -/
theorem isOrdinary_formalGroupLiftGm {p : ℕ} [NeZero p] {A k : Type*} [CommRing A] [CommRing k]
    (π : A →+* k) (s : k →+* A) (hs : π.comp s = RingHom.id k) :
    (formalGroupLiftGm π s hs).formalGroup.IsOrdinary p := by
  rw [formalGroupLiftGm, TauCeti.FormalGroupLift.formalGroup_ofSection, FormalGroup.map_𝔾ₘ]
  exact FormalGroup.isOrdinary_𝔾ₘ (Nat.pos_of_ne_zero (NeZero.ne p))

/-- Canonical additive isomorphism between the `I`-adic topological nilpotent points of the
multiplicative formal group `(FormalGroup.𝔾ₘ).idealPointSubgroup I` and `MultFormalPoints A I`. -/
def multiplicativeFormalGroupPointEquiv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
    [IsTopologicalRing A] [IsLinearTopology A A] (I : Ideal A) [Fact (IsAdic I)] :
    (FormalGroup.𝔾ₘ (R := R)).idealPointSubgroup I ≃+ MultFormalPoints A I where
  toFun x := Additive.ofMul
    ⟨⟨1 + x.1.val, 1 + (-x).1.val, by
        let _ : UniformSpace R := ⊥
        have hzero : (x + -x).1.val = 0 := by simp
        have hsum : (x + -x).1.val = x.1.val + (-x).1.val + x.1.val * (-x).1.val := by
          rw [AddSubgroup.coe_add, FormalGroup.TopNilpotentPoint.val_add_eq_eval₂,
            FormalGroup.𝔾ₘ_toPowerSeries,
            ← MvPowerSeries.coe_eval₂Hom continuous_of_discreteTopology
              (MvPowerSeries.hasEval_finTwo x.1.hasEval (-x).1.hasEval),
            map_add, map_add, map_mul]
          simp [MvPowerSeries.coe_eval₂Hom]
        linear_combination hsum.symm.trans hzero,
      by
        let _ : UniformSpace R := ⊥
        have hzero : (-x + x).1.val = 0 := by simp
        have hsum : (-x + x).1.val = (-x).1.val + x.1.val + (-x).1.val * x.1.val := by
          rw [AddSubgroup.coe_add, FormalGroup.TopNilpotentPoint.val_add_eq_eval₂,
            FormalGroup.𝔾ₘ_toPowerSeries,
            ← MvPowerSeries.coe_eval₂Hom continuous_of_discreteTopology
              (MvPowerSeries.hasEval_finTwo (-x).1.hasEval x.1.hasEval),
            map_add, map_add, map_mul]
          simp [MvPowerSeries.coe_eval₂Hom]
        linear_combination hsum.symm.trans hzero⟩,
      by
        rw [mem_multFormalSubgroup_iff, Units.val_mk, add_sub_cancel_left]
        exact (FormalGroup.mem_idealPointSubgroup FormalGroup.𝔾ₘ I _).mp x.2⟩
  invFun u :=
    ⟨⟨((u.toMul : Aˣ) : A) - 1,
        (Fact.out : IsAdic I).isTopologicallyNilpotent_of_mem
          ((mem_multFormalSubgroup_iff u.toMul.1).mp u.toMul.2)⟩,
      (FormalGroup.mem_idealPointSubgroup FormalGroup.𝔾ₘ I _).mpr
        ((mem_multFormalSubgroup_iff u.toMul.1).mp u.toMul.2)⟩
  left_inv x := by
    ext
    simp
  right_inv u := by
    apply Additive.toMul.injective
    ext1
    ext1
    simp
  map_add' x y := by
    let _ : UniformSpace R := ⊥
    apply Additive.toMul.injective
    ext1
    ext1
    have hsum : (x + y).1.val = x.1.val + y.1.val + x.1.val * y.1.val := by
      rw [AddSubgroup.coe_add, FormalGroup.TopNilpotentPoint.val_add_eq_eval₂,
        FormalGroup.𝔾ₘ_toPowerSeries,
        ← MvPowerSeries.coe_eval₂Hom continuous_of_discreteTopology
          (MvPowerSeries.hasEval_finTwo x.1.hasEval y.1.hasEval),
        map_add, map_add, map_mul]
      simp [MvPowerSeries.coe_eval₂Hom]
    change 1 + (x + y).1.val = (1 + x.1.val) * (1 + y.1.val)
    linear_combination hsum

/-- Explicit formula for `PaperLib.SerreTate.multiplicativeFormalGroupPointEquiv`. -/
@[simp, grind =]
theorem coe_multiplicativeFormalGroupPointEquiv {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
    [IsTopologicalRing A] [IsLinearTopology A A] (I : Ideal A) [Fact (IsAdic I)]
    (x : (FormalGroup.𝔾ₘ (R := R)).idealPointSubgroup I) :
    (((multiplicativeFormalGroupPointEquiv I x).toMul : Aˣ) : A) = 1 + x.1.val :=
  by rfl

end FormalGroupBridge

section Witnesses

/-- Non-degenerate positive and negative Artinian witnesses over `ZMod 9` at `p = 3`:
`1 + (3) ⊆ (ZMod 9)ˣ` supports both the trivial extension (`q = 1`) and the non-trivial
extension (`q = 4 = 1 + 3`), and these two extensions are not isomorphic. -/
private theorem zmod9_nonisomorphic_extensions_witness :
    let I : Ideal (ZMod 9) := Ideal.span {(3 : ZMod 9)}
    ∃ (q : multFormalSubgroup (ZMod 9) I),
      ((q : (ZMod 9)ˣ) : ZMod 9) = 4 ∧
      ¬ (pushoutExtension 3 (ZMod 9) I 1).Isomorphic (pushoutExtension 3 (ZMod 9) I q) := by
  let I : Ideal (ZMod 9) := Ideal.span {(3 : ZMod 9)}
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, eq_bot_iff]
    refine Ideal.span_le.mpr ?_
    rintro _ rfl
    change (3 : ZMod 9) ^ 2 = 0
    decide
  have hpA : (3 : ZMod 9) ^ 2 = 0 := by decide
  let q : multFormalSubgroup (ZMod 9) I :=
    oneAddOfNilpotent ⟨2, hI⟩ (Ideal.subset_span rfl)
  refine ⟨q, ?_, ?_⟩
  · dsimp only [q]
    rw [coe_oneAddOfNilpotent]
    decide
  · rw [isomorphic_iff_serreTateParam_eq hI hpA,
      serreTateParam_pushoutExtension, serreTateParam_pushoutExtension]
    intro h
    have hval : (1 : ZMod 9) = 1 + 3 := by
      have hq := congrArg (fun u : multFormalSubgroup (ZMod 9) I ↦ ((u : (ZMod 9)ˣ) : ZMod 9)) h
      dsimp only [q] at hq
      simpa only [OneMemClass.coe_one, Units.val_one, coe_oneAddOfNilpotent] using hq
    exact absurd hval (by decide)

/-- Universal pullback witness over `WittVector 3 (ZMod 3)`: evaluating
`PaperLib.SerreTate.universalTruncatedExtension 3 (ZMod 3) 2` along
`PaperLib.SerreTate.evalTruncOneUnit` at `q = 4`
in `ZMod 9` recovers `pushoutExtension 3 (ZMod 9) (Ideal.span {3}) q` up to isomorphism. -/
private theorem wittVector3_universal_pullback_zmod9_witness :
    let π : WittVector 3 (ZMod 3) →+* ZMod 9 :=
      (PadicInt.toZModPow 2).comp (WittVector.equiv 3).toRingHom
    let _ : Algebra (WittVector 3 (ZMod 3)) (ZMod 9) := π.toAlgebra
    let I : Ideal (ZMod 9) := Ideal.span {(3 : ZMod 9)}
    have hI : I ^ 2 = ⊥ := by
      rw [Ideal.span_singleton_pow, eq_bot_iff]
      refine Ideal.span_le.mpr ?_
      rintro _ rfl
      change (3 : ZMod 9) ^ 2 = 0
      decide
    have hpI : (3 : ZMod 9) ∈ I := Ideal.subset_span rfl
    let q : multFormalSubgroup (ZMod 9) I := oneAddOfNilpotent ⟨2, hI⟩ hpI
    (mapExtension (evalTruncOneUnit (p :=
      3) (ZMod 3) hI hpI q : truncatedRing 3 (ZMod 3) 2 →+* ZMod 9)
      (map_truncatedIdeal_evalTruncOneUnit_le (ZMod 3) hI hpI q)
      (universalTruncatedExtension 3 (ZMod 3) 2)).Isomorphic
        (pushoutExtension 3 (ZMod 9) I q) := by
  intro π _ I hI hpI q
  have hpA : (3 : ZMod 9) ^ 2 = 0 := by decide
  rw [isomorphic_iff_serreTateParam_eq hI hpA,
    serreTateParam_mapExtension (truncatedIdeal_pow_eq_bot 3 (ZMod 3) 2)
      (p_pow_eq_zero_truncatedRing 3 (ZMod 3) 2) hI hpA,
    serreTateParam_universalTruncatedExtension, evalTruncOneUnit_universalCoord,
    serreTateParam_pushoutExtension]

end Witnesses

end PaperLib.SerreTate
