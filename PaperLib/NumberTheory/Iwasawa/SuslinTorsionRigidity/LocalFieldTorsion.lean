/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.RootsOfUnity.Henselian
public import TauCeti.RingTheory.RootsOfUnity.LocalRing
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime-to-Characteristic Torsion and Kummer K₁-Rigidity of Local Fields

For a field `K` equipped with a surjective discrete valuation `v : Kˣ →* Multiplicative ℤ` with
valuation ring `R` (so that `Rˣ = ker v` inside `Kˣ`) and an exponent `n ≥ 1`, the multiplicative
group `K₁(K) = Kˣ` fits into a canonical split short exact sequence of `ZMod n`-modules
`0 ⟶ Rˣ / (Rˣ)^n ⟶ Kˣ / (Kˣ)^n ⟶ ℤ / nℤ ⟶ 0`
together with the `n`-torsion isomorphism `μ_n(R) ≃* μ_n(K)`, yielding the exact cardinality
factorization `|Kˣ / (Kˣ)^n| = n · |Rˣ / (Rˣ)^n|`.

When `R` is a Henselian local ring and `n` is invertible in `R` (prime to the residue
characteristic), Hensel's lemma implies that the principal unit group `1 + 𝔪_R` is uniquely
`n`-divisible (`v ↦ v ^ n` is an automorphism of `1 + 𝔪_R`). Consequently, residue reduction
`R ↠ κ_R` induces canonical isomorphisms on both `n`-torsion and mod-`n` multiplicative
`K₁`-groups: `μ_n(R) ≃* μ_n(κ_R)` and `Rˣ / (Rˣ)^n ≃+ κ_Rˣ / (κ_Rˣ)^n`.

Specializing to the `p`-adic integers `ℤ_[p]`, residue field `ZMod p`, and `p`-adic numbers
`ℚ_[p]` for any prime `p ∤ n` (`Nat.Coprime p n`), unique `n`-divisibility of `1 + pℤ_[p]`
combines with finite cyclic group theory on `(ZMod p)ˣ` (of order `p - 1`) to give exact orders
`|μ_n(ℚ_[p])| = |μ_n(ℤ_[p])| = |ℤ_[p]ˣ / (ℤ_[p]ˣ)^n| = gcd(n, p - 1)` and
`|ℚ_[p]ˣ / (ℚ_[p]ˣ)^n| = n · gcd(n, p - 1)`.

Concrete ground evaluations are established for `ℚ_[7]` at `n = 3` (orders `9` and `3`), `ℚ_[7]`
at `n = 5` (orders `5` and `1`), and `ℚ_[5]` at `n = 4` (orders `16` and `4`). Drop-one-hypothesis
sharpness counterexamples prove failure of rigidity at `n = p` (`1 + p ∉ (ℤ_[p]ˣ)^p`), failure of
valuation surjectivity for trivial valuations, and failure of Henselian lifting over the
uncompleted localization `ℤ_(7)` at `n = 3`.

## Main definitions

* `unitPowHom`, `k1ModPow`, `mkK1ModPow`, `k1ModPowMap`, `k1ModPowLinearMap`, `rootsOfUnityMap`:
  functorial mod-`n` multiplicative `K₁`-quotients `Aˣ / (Aˣ)^n` and `n`-torsion maps.
* `valModHom`, `valModLinear`, `uniformizerModSection`, `dvrK1ModPowSplitEquiv`: discrete
  valuation mod-`n` boundary map, uniformizer splitting section, and direct-sum decomposition.
* `localPrincipalUnits`, `principalUnitPowEquiv`, `henselianK1ModPowEquiv`: principal units
  `1 + 𝔪_R`, unique `n`-divisibility equivalence, and Henselian mod-`n` `K₁`-rigidity.
* `padicPrincipalUnitPowEquiv`, `padicRootsOfUnityEquivZMod`, `padicIntK1ModPowEquivZMod`,
  `padicMultValuation`: `p`-adic Teichmüller–Hensel equivalences and multiplicative valuation.

## Main results

* `dvrRootsOfUnity_bijective`, `dvrK1ModPow_shortExact`, `natCard_k1ModPow_field_eq_mul`:
  discrete valuation Kummer–`K₁` split exactness and cardinality factorization.
* `henselian_principalUnits_pow_bijective`, `henselianK1ModPowMap_bijective`: unique
  `n`-divisibility of `1 + 𝔪_R` and residue `K₁`-rigidity for Henselian local rings.
* `natCard_rootsOfUnity_padic_of_coprime`, `natCard_k1ModPow_padicInt_of_coprime`,
  `natCard_k1ModPow_padic_of_coprime`: exact `gcd(n, p - 1)` and `n · gcd(n, p - 1)` formulas
  for `ℤ_[p]` and `ℚ_[p]` when `p ∤ n`.
* `natCard_k1ModPow_padic_seven_three`, `natCard_k1ModPow_padic_seven_five`,
  `natCard_k1ModPow_padic_five_four`: ground evaluations over `ℚ_[7]` and `ℚ_[5]`.
* `one_add_p_notMem_unitPow_padicInt`, `not_bijective_k1ModPowMap_padicInt_self`,
  `not_surjective_valModHom_trivialFieldVal`,
  `not_bijective_rootsOfUnityResidue_localization_seven_three`: sharpness counterexamples.

## References

* O. Gabber, *K-theory of Henselian local rings and Henselian pairs*, Contemp. Math. 126, Amer.
  Math. Soc. (1992), 59–70.
* J.-P. Serre, *Corps Locaux*, 2nd ed., Hermann, Paris (1968), Chapter II, §4.
* A. A. Suslin, *On the K-theory of algebraically closed fields*, Invent. Math. 73 (1983),
  241–245.
* A. A. Suslin, *On the K-theory of local fields*, J. Pure Appl. Algebra 34 (1984), 301–318.
-/

public noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.SuslinTorsionRigidity.LocalFieldTorsion

open IsLocalRing Polynomial

/-! ## Section 1: Multiplicative K₁ Mod-n Quotients and Finite Cyclic Group Orders -/

section MultiplicativeK1ModPow

/-- Multiplicative `n`-th power endomorphism `u ↦ u ^ n` on `K₁(A) = Aˣ` for a commutative ring
`A`. -/
@[expose]
def unitPowHom (A : Type*) [CommRing A] (n : ℕ) : Aˣ →* Aˣ :=
  powMonoidHom n

/-- Evaluating `unitPowHom A n` raises a unit `u ∈ Aˣ` to its `n`-th power. -/
@[simp]
theorem unitPowHom_apply (A : Type*) [CommRing A] (n : ℕ) (u : Aˣ) :
    unitPowHom A n u = u ^ n :=
  rfl

/-- Kernel of `unitPowHom A n` equals the `n`-th roots of unity subgroup `μ_n(A)`. -/
theorem ker_unitPowHom_eq_rootsOfUnity (A : Type*) [CommRing A] (n : ℕ) :
    (unitPowHom A n).ker = rootsOfUnity n A := by
  ext u
  rw [MonoidHom.mem_ker, unitPowHom_apply, mem_rootsOfUnity]

/-- Additive mod-`n` multiplicative `K₁`-quotient `Aˣ / (Aˣ)^n` of a commutative ring `A`. -/
@[expose]
def k1ModPow (A : Type*) [CommRing A] (n : ℕ) : Type _ :=
  Additive (Aˣ ⧸ (unitPowHom A n).range)

instance instAddCommGroupK1ModPow (A : Type*) [CommRing A] (n : ℕ) :
    AddCommGroup (k1ModPow A n) := by
  delta k1ModPow
  infer_instance

/-- Canonical quotient homomorphism sending `u ∈ Additive Aˣ` to its class in `k1ModPow A n`. -/
@[expose]
def mkK1ModPow (A : Type*) [CommRing A] (n : ℕ) : Additive Aˣ →+ k1ModPow A n :=
  (QuotientGroup.mk' (unitPowHom A n).range).toAdditive

/-- Every element of `k1ModPow A n` is represented by a unit of `A`. -/
theorem mkK1ModPow_surjective (A : Type*) [CommRing A] (n : ℕ) :
    Function.Surjective (mkK1ModPow A n) := by
  intro q
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
  exact ⟨Additive.ofMul u, Additive.toMul.injective hu⟩

/-- A unit `u ∈ Aˣ` maps to `0` in `k1ModPow A n` if and only if `u` is an `n`-th power in `Aˣ`. -/
theorem mkK1ModPow_eq_zero_iff (A : Type*) [CommRing A] (n : ℕ) (u : Aˣ) :
    mkK1ModPow A n (Additive.ofMul u) = 0 ↔ ∃ v : Aˣ, v ^ n = u := by
  constructor
  · intro h
    have h1 : (QuotientGroup.mk u : Aˣ ⧸ (unitPowHom A n).range) = 1 :=
      congrArg Additive.toMul h
    exact (QuotientGroup.eq_one_iff u).mp h1
  · rintro ⟨v, hv⟩
    apply Additive.toMul.injective
    exact (QuotientGroup.eq_one_iff u).mpr ⟨v, hv⟩

/-- Two units represent the same class in `k1ModPow A n` if and only if their ratio is an `n`-th
power in `Aˣ`. -/
theorem mkK1ModPow_eq_iff (A : Type*) [CommRing A] (n : ℕ) (u₁ u₂ : Aˣ) :
    mkK1ModPow A n (Additive.ofMul u₁) = mkK1ModPow A n (Additive.ofMul u₂) ↔
      ∃ v : Aˣ, v ^ n = u₁ * u₂⁻¹ := by
  rw [← sub_eq_zero, ← map_sub, ← ofMul_div, div_eq_mul_inv, mkK1ModPow_eq_zero_iff]

/-- Scalar multiplication by `n` annihilates every element of `k1ModPow A n`. -/
@[simp]
theorem nsmul_k1ModPow_eq_zero (A : Type*) [CommRing A] (n : ℕ) (x : k1ModPow A n) :
    n • x = 0 := by
  obtain ⟨u, rfl⟩ := mkK1ModPow_surjective A n x
  rw [← map_nsmul]
  have hpow : n • u = Additive.ofMul ((Additive.toMul u) ^ n) := by
    rw [ofMul_pow, ofMul_toMul]
  rw [hpow, mkK1ModPow_eq_zero_iff]
  exact ⟨Additive.toMul u, rfl⟩

/-- Canonical `ZMod n`-module structure on `k1ModPow A n`. -/
instance instModuleZModK1ModPow (A : Type*) [CommRing A] (n : ℕ) :
    Module (ZMod n) (k1ModPow A n) :=
  AddCommGroup.zmodModule (nsmul_k1ModPow_eq_zero A n)

/-- At exponent `n = 1`, every unit is a first power, so `k1ModPow A 1` is a subsingleton. -/
theorem subsingleton_k1ModPow_one (A : Type*) [CommRing A] :
    Subsingleton (k1ModPow A 1) := by
  have h0 : ∀ x : k1ModPow A 1, x = 0 := by
    intro x
    simpa only [one_smul] using nsmul_k1ModPow_eq_zero A 1 x
  exact ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩

/-- Functorial pushforward `k1ModPow A n →+ k1ModPow B n` along a ring homomorphism
`f : A →+* B`. -/
@[expose]
def k1ModPowMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) :
    k1ModPow A n →+ k1ModPow B n :=
  (QuotientGroup.map (unitPowHom A n).range (unitPowHom B n).range
    (Units.map (f : A →* B))
    (by
      rintro _ ⟨u, rfl⟩
      refine ⟨Units.map (f : A →* B) u, ?_⟩
      exact (map_pow (Units.map (f : A →* B)) u n).symm)).toAdditive

/-- Evaluating `k1ModPowMap f n` on `mkK1ModPow A n (ofMul u)` maps `u` via `Units.map f`. -/
@[simp]
theorem k1ModPowMap_mk {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) (u : Aˣ) :
    k1ModPowMap f n (mkK1ModPow A n (Additive.ofMul u)) =
      mkK1ModPow B n (Additive.ofMul (Units.map (f : A →* B) u)) :=
  rfl

/-- Functorial identity law for `k1ModPowMap`. -/
@[simp]
theorem k1ModPowMap_id (A : Type*) [CommRing A] (n : ℕ) :
    k1ModPowMap (RingHom.id A) n = AddMonoidHom.id (k1ModPow A n) := by
  ext x
  obtain ⟨u, rfl⟩ := mkK1ModPow_surjective A n x
  rw [← ofMul_toMul u, k1ModPowMap_mk]
  rfl

/-- Functorial composition law for `k1ModPowMap`. -/
theorem k1ModPowMap_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (g : B →+* C) (f : A →+* B) (n : ℕ) :
    k1ModPowMap (g.comp f) n = (k1ModPowMap g n).comp (k1ModPowMap f n) := by
  ext x
  obtain ⟨u, rfl⟩ := mkK1ModPow_surjective A n x
  rw [← ofMul_toMul u, k1ModPowMap_mk, AddMonoidHom.comp_apply, k1ModPowMap_mk, k1ModPowMap_mk]
  rfl

/-- `ZMod n`-linear enhancement of `k1ModPowMap f n`. -/
@[expose]
def k1ModPowLinearMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) :
    k1ModPow A n →ₗ[ZMod n] k1ModPow B n :=
  (k1ModPowMap f n).toZModLinearMap n

/-- Canonical additive equivalence `k1ModPow A n ≃+ k1ModPow B n` induced by a ring isomorphism
`e : A ≃+* B`. -/
@[expose]
def k1ModPowAddEquivOfRingEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (n : ℕ) :
    k1ModPow A n ≃+ k1ModPow B n where
  toFun := k1ModPowMap e.toRingHom n
  invFun := k1ModPowMap e.symm.toRingHom n
  left_inv q := by
    have h := congrArg (fun φ : k1ModPow A n →+ k1ModPow A n ↦ φ q)
      (k1ModPowMap_comp e.symm.toRingHom e.toRingHom n)
    simpa only [e.symm_toRingHom_comp_toRingHom, k1ModPowMap_id, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply] using h.symm
  right_inv q := by
    have h := congrArg (fun φ : k1ModPow B n →+ k1ModPow B n ↦ φ q)
      (k1ModPowMap_comp e.toRingHom e.symm.toRingHom n)
    simpa only [e.toRingHom_comp_symm_toRingHom, k1ModPowMap_id, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply] using h.symm
  map_add' := map_add (k1ModPowMap e.toRingHom n)

/-- Functorial homomorphism `μ_n(A) →* μ_n(B)` on `n`-th roots of unity along `f : A →+* B`. -/
@[expose]
def rootsOfUnityMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) :
    rootsOfUnity n A →* rootsOfUnity n B :=
  restrictRootsOfUnity f n

/-- Underlying ring value of `rootsOfUnityMap f n ζ` equals `f ζ`. -/
@[simp]
theorem coe_rootsOfUnityMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ)
    (ζ : rootsOfUnity n A) :
    ((rootsOfUnityMap f n ζ : Bˣ) : B) = f ((ζ : Aˣ) : A) :=
  restrictRootsOfUnity_coe_apply f ζ

/-- Functorial composition law for `rootsOfUnityMap`. -/
theorem rootsOfUnityMap_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (g : B →+* C) (f : A →+* B) (n : ℕ) :
    rootsOfUnityMap (g.comp f) n = (rootsOfUnityMap g n).comp (rootsOfUnityMap f n) := by
  ext ζ
  simp only [MonoidHom.comp_apply, coe_rootsOfUnityMap, RingHom.comp_apply]

/-- Canonical multiplicative isomorphism `μ_n(A) ≃* μ_n(B)` induced by `e : A ≃+* B`. -/
@[expose]
def rootsOfUnityEquivOfRingEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (n : ℕ) :
    rootsOfUnity n A ≃* rootsOfUnity n B where
  toFun := rootsOfUnityMap e.toRingHom n
  invFun := rootsOfUnityMap e.symm.toRingHom n
  left_inv ζ := by
    ext
    simp only [coe_rootsOfUnityMap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply]
  right_inv ζ := by
    ext
    simp only [coe_rootsOfUnityMap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply]
  map_mul' := map_mul (rootsOfUnityMap e.toRingHom n)

/-- In any finite commutative group `G`, the `n`-th power quotient `G ⧸ G^n` and the `n`-torsion
subgroup `G[n]` have equal cardinality. -/
theorem natCard_quotient_pow_eq_ker_of_finite (G : Type*) [CommGroup G] [Finite G] (n : ℕ) :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      Nat.card (powMonoidHom n : G →* G).ker := by
  let φ : G →* G := powMonoidHom n
  have h1 : Nat.card G = Nat.card φ.range * φ.range.index :=
    (Subgroup.card_mul_index φ.range).symm
  have h2 : Nat.card G = Nat.card φ.ker * φ.ker.index :=
    (Subgroup.card_mul_index φ.ker).symm
  have hker_idx : φ.ker.index = Nat.card φ.range := by
    rw [Subgroup.index_ker]
  rw [hker_idx, mul_comm] at h2
  rw [Subgroup.index_eq_card] at h1
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  exact Nat.mul_left_cancel hpos (h1.symm.trans h2)

/-- In `ZMod M` with `M ≠ 0`, the `n`-torsion subgroup `{x : ZMod M | n • x = 0}` has exact
cardinality `Nat.gcd n M`. -/
theorem natCard_nsmul_ker_zmod (M : ℕ) [NeZero M] (n : ℕ) :
    Nat.card (nsmulAddMonoidHom n : ZMod M →+ ZMod M).ker = Nat.gcd n M := by
  let d : ℕ := Nat.gcd n M
  have hMpos : 0 < M := NeZero.pos M
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hMpos
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n M
  have hd_dvd_M : d ∣ M := Nat.gcd_dvd_right n M
  let q : ℕ := M / d
  have hMq : d * q = M := Nat.mul_div_cancel' hd_dvd_M
  have hq_pos : 0 < q := by
    by_contra hq0
    have h0 : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [h0, mul_zero] at hMq
    omega
  let toKer : Fin d → (nsmulAddMonoidHom n : ZMod M →+ ZMod M).ker := fun j ↦
    ⟨((j.1 * q : ℕ) : ZMod M), by
      change n • ((j.1 * q : ℕ) : ZMod M) = 0
      rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      obtain ⟨k, hk⟩ := hd_dvd_n
      refine ⟨k * j.1, ?_⟩
      calc n * (j.1 * q) = (d * k) * (j.1 * q) := by rw [hk]
        _ = (d * q) * (k * j.1) := by ring
        _ = M * (k * j.1) := by rw [hMq]⟩
  have hbij : Function.Bijective toKer := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hval_eq : (((i.1 * q : ℕ) : ZMod M)).val = (((j.1 * q : ℕ) : ZMod M)).val :=
        congrArg (fun x : (nsmulAddMonoidHom n : ZMod M →+ ZMod M).ker ↦ x.1.val) hij
      have hi_lt : i.1 * q < M := by
        calc i.1 * q < d * q := Nat.mul_lt_mul_of_pos_right i.2 hq_pos
          _ = M := hMq
      have hj_lt : j.1 * q < M := by
        calc j.1 * q < d * q := Nat.mul_lt_mul_of_pos_right j.2 hq_pos
          _ = M := hMq
      rw [ZMod.val_natCast_of_lt hi_lt, ZMod.val_natCast_of_lt hj_lt] at hval_eq
      exact Fin.ext (Nat.mul_right_cancel hq_pos hval_eq)
    · rintro ⟨x, hx⟩
      have hx_cast : ((x.val : ℕ) : ZMod M) = x := ZMod.natCast_zmod_val x
      have hdvdM : M ∣ n * x.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, hx_cast]
        change n • x = 0 at hx
        rwa [nsmul_eq_mul] at hx
      have hcop : Nat.Coprime (n / d) q := by
        change Nat.Coprime (n / Nat.gcd n M) (M / Nat.gcd n M)
        exact Nat.coprime_div_gcd_div_gcd hd_pos
      have hnd : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
      have hdvd_mul : d * q ∣ d * ((n / d) * x.val) := by
        have heq : d * ((n / d) * x.val) = n * x.val := by
          calc d * ((n / d) * x.val) = (d * (n / d)) * x.val := by ring
            _ = n * x.val := by rw [hnd]
        rwa [hMq, heq]
      have hq_dvd_mul : q ∣ (n / d) * x.val := (Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd_mul
      have hq_dvd_x : q ∣ x.val := hcop.symm.dvd_of_dvd_mul_left hq_dvd_mul
      obtain ⟨j, hj⟩ := hq_dvd_x
      have hj_lt : j < d := by
        have hlt : x.val < M := ZMod.val_lt x
        rw [hj, mul_comm, ← hMq] at hlt
        exact (Nat.mul_lt_mul_right hq_pos).mp hlt
      refine ⟨⟨j, hj_lt⟩, Subtype.ext ?_⟩
      change ((j * q : ℕ) : ZMod M) = x
      rw [mul_comm, ← hj, hx_cast]
  rw [← Nat.card_congr (Equiv.ofBijective toKer hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- In any finite cyclic commutative group `G`, both `|G[n]|` and `|G ⧸ G^n|` equal
`Nat.gcd n (Nat.card G)`. -/
theorem natCard_powKer_and_quotient_cyclic (G : Type*) [CommGroup G] [Finite G] [IsCyclic G]
    (n : ℕ) :
    Nat.card (powMonoidHom n : G →* G).ker = Nat.gcd n (Nat.card G) ∧
      Nat.card (G ⧸ (powMonoidHom n : G →* G).range) = Nat.gcd n (Nat.card G) := by
  have hMpos : 0 < Nat.card G := Nat.card_pos
  have : NeZero (Nat.card G) := ⟨Nat.ne_of_gt hMpos⟩
  have : IsAddCyclic (Additive G) :=
    ⟨by
      obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := G)
      refine ⟨Additive.ofMul g, fun x ↦ ?_⟩
      obtain ⟨k, hk⟩ := hg (Additive.toMul x)
      refine ⟨(k : ℤ), ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul, zpow_natCast]
      exact hk⟩
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_zsmul_surjective (G := Additive G)
  have hcard_add : Nat.card (Additive G) = Nat.card G := Nat.card_congr Additive.toMul
  let e : ZMod (Nat.card G) ≃+ Additive G := zmodAddEquivOfGenerator hg hcard_add
  let kerEquiv : (nsmulAddMonoidHom n : ZMod (Nat.card G) →+ ZMod (Nat.card G)).ker ≃
      (powMonoidHom n : G →* G).ker :=
    { toFun := fun x ↦ ⟨Additive.toMul (e x.1), by
        change (Additive.toMul (e x.1)) ^ n = 1
        rw [← toMul_nsmul, ← map_nsmul, show n • x.1 = 0 from x.2, map_zero, toMul_zero]⟩
      invFun := fun u ↦ ⟨e.symm (Additive.ofMul u.1), by
        change n • e.symm (Additive.ofMul u.1) = 0
        rw [← map_nsmul, ← ofMul_pow]
        have hu : u.1 ^ n = 1 := u.2
        rw [hu, ofMul_one, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (by simp only [ofMul_toMul, AddEquiv.symm_apply_apply])
      right_inv := fun u ↦ Subtype.ext (by simp only [AddEquiv.apply_symm_apply, toMul_ofMul]) }
  have hker : Nat.card (powMonoidHom n : G →* G).ker = Nat.gcd n (Nat.card G) := by
    rw [← Nat.card_congr kerEquiv]
    exact natCard_nsmul_ker_zmod (Nat.card G) n
  exact ⟨hker, (natCard_quotient_pow_eq_ker_of_finite G n).trans hker⟩

end MultiplicativeK1ModPow

/-! ## Section 2: Discrete Valuation Kummer–K₁ Split Exact Sequence -/

section DiscreteValuationK1Sequence

/-- Multiplicative homomorphism `Kˣ →* Multiplicative (ZMod n)` reducing a discrete valuation
`v : Kˣ →* Multiplicative ℤ` modulo `n`. -/
@[expose]
def valModMulHom {K : Type*} [Field K] (v : Kˣ →* Multiplicative ℤ) (n : ℕ) :
    Kˣ →* Multiplicative (ZMod n) where
  toFun x := Multiplicative.ofAdd ((Multiplicative.toAdd (v x) : ℤ) : ZMod n)
  map_one' := by
    rw [map_one, toAdd_one, Int.cast_zero, ofAdd_zero]
  map_mul' x y := by
    rw [map_mul, toAdd_mul, Int.cast_add, ofAdd_add]

/-- Mod-`n` valuation boundary homomorphism `Kˣ / (Kˣ)^n →+ ZMod n` induced by a multiplicative
integer-valued valuation `v : Kˣ →* Multiplicative ℤ`. -/
@[expose]
def valModHom {K : Type*} [Field K] (v : Kˣ →* Multiplicative ℤ) (n : ℕ) :
    k1ModPow K n →+ ZMod n :=
  let liftMul : Kˣ ⧸ (unitPowHom K n).range →* Multiplicative (ZMod n) :=
    QuotientGroup.lift (unitPowHom K n).range (valModMulHom v n) (by
      rintro _ ⟨u, rfl⟩
      change Multiplicative.ofAdd ((Multiplicative.toAdd (v (u ^ n)) : ℤ) : ZMod n) = 1
      rw [map_pow, toAdd_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
        CharP.cast_eq_zero (ZMod n) n, zero_mul, ofAdd_zero])
  let unwrap : Additive (Multiplicative (ZMod n)) →+ ZMod n :=
    { toFun := fun a ↦ Multiplicative.toAdd (Additive.toMul a)
      map_zero' := rfl
      map_add' := fun a b ↦ by
        rw [toMul_add, toAdd_mul] }
  unwrap.comp liftMul.toAdditive

/-- Evaluating `valModHom v n` on the class of `x ∈ Kˣ` reduces `toAdd (v x) ∈ ℤ` modulo `n`. -/
@[simp]
theorem valModHom_mk {K : Type*} [Field K] (v : Kˣ →* Multiplicative ℤ) (n : ℕ) (x : Kˣ) :
    valModHom v n (mkK1ModPow K n (Additive.ofMul x)) =
      ((Multiplicative.toAdd (v x) : ℤ) : ZMod n) :=
  toAdd_ofAdd _

/-- `ZMod n`-linear enhancement of `valModHom v n`. -/
@[expose]
def valModLinear {K : Type*} [Field K] (v : Kˣ →* Multiplicative ℤ) (n : ℕ) :
    k1ModPow K n →ₗ[ZMod n] ZMod n :=
  (valModHom v n).toZModLinearMap n

/-- **Torsion Rigidity Along Valuation Subrings**: if `ι : R →+* K` is injective and `Rˣ`
identifies with `ker v` inside `Kˣ`, then `μ_n(R) →* μ_n(K)` is bijective for every `n ≠ 0`
(even without surjectivity of `v`). -/
theorem dvrRootsOfUnity_bijective {R K : Type*} [CommRing R] [Field K] (ι : R →+* K)
    (hinj : Function.Injective ι) (v : Kˣ →* Multiplicative ℤ)
    (hker : ∀ x : Kˣ, v x = 1 ↔ x ∈ (Units.map (ι : R →* K)).range)
    (n : ℕ) [NeZero n] :
    Function.Bijective (rootsOfUnityMap ι n) := by
  refine ⟨?_, ?_⟩
  · intro ζ₁ ζ₂ h
    apply Subtype.ext
    apply Units.ext
    apply hinj
    have hval := congrArg (fun z : rootsOfUnity n K ↦ ((z : Kˣ) : K)) h
    simpa only [coe_rootsOfUnityMap] using hval
  · intro ξ
    have hpow : (ξ : Kˣ) ^ n = 1 := (mem_rootsOfUnity n (ξ : Kˣ)).mp ξ.2
    have hv_pow : (v (ξ : Kˣ)) ^ n = 1 := by
      rw [← map_pow, hpow, map_one]
    have hv_zero : Multiplicative.toAdd (v (ξ : Kˣ)) = 0 := by
      have hz : n • Multiplicative.toAdd (v (ξ : Kˣ)) = 0 := by
        rw [← toAdd_pow, hv_pow, toAdd_one]
      rw [nsmul_eq_mul] at hz
      have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      exact (mul_eq_zero.mp hz).resolve_left hn0
    have hv1 : v (ξ : Kˣ) = 1 := Multiplicative.toAdd.injective hv_zero
    obtain ⟨u, hu⟩ := (hker (ξ : Kˣ)).mp hv1
    have hu_pow : u ^ n = 1 := by
      apply Units.ext
      apply hinj
      rw [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one]
      have huK : ι (u : R) = ((ξ : Kˣ) : K) := congrArg Units.val hu
      rw [huK, ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
    refine ⟨⟨u, (mem_rootsOfUnity n u).mpr hu_pow⟩, ?_⟩
    apply Subtype.ext
    exact hu

/-- Canonical multiplicative isomorphism `μ_n(R) ≃* μ_n(K)` for a valuation ring `R` inside `K`. -/
@[expose]
def dvrRootsOfUnityEquiv {R K : Type*} [CommRing R] [Field K] (ι : R →+* K)
    (hinj : Function.Injective ι) (v : Kˣ →* Multiplicative ℤ)
    (hker : ∀ x : Kˣ, v x = 1 ↔ x ∈ (Units.map (ι : R →* K)).range)
    (n : ℕ) [NeZero n] :
    rootsOfUnity n R ≃* rootsOfUnity n K :=
  MulEquiv.ofBijective (rootsOfUnityMap ι n) (dvrRootsOfUnity_bijective ι hinj v hker n)

/-- **Left Exactness of the Discrete Valuation Kummer–`K₁` Sequence**: when `Rˣ = ker v` inside
`Kˣ` and `n ≠ 0`, `Rˣ / (Rˣ)^n →+ Kˣ / (Kˣ)^n` is injective without assuming surjectivity of
`v`. -/
theorem dvrK1ModPowMap_injective {R K : Type*} [CommRing R] [Field K] (ι : R →+* K)
    (hinj : Function.Injective ι) (v : Kˣ →* Multiplicative ℤ)
    (hker : ∀ x : Kˣ, v x = 1 ↔ x ∈ (Units.map (ι : R →* K)).range)
    (n : ℕ) [NeZero n] :
    Function.Injective (k1ModPowMap ι n) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨uAdd, rfl⟩ := mkK1ModPow_surjective R n q
  let u : Rˣ := Additive.toMul uAdd
  have hq' : mkK1ModPow K n (Additive.ofMul (Units.map (ι : R →* K) u)) = 0 := by
    rw [← k1ModPowMap_mk]
    simpa only [u, ofMul_toMul] using hq
  obtain ⟨y, hy⟩ := (mkK1ModPow_eq_zero_iff K n _).mp hq'
  have hvy_pow : (v y) ^ n = 1 := by
    rw [← map_pow, hy]
    exact (hker (Units.map (ι : R →* K) u)).mpr ⟨u, rfl⟩
  have hvy_zero : Multiplicative.toAdd (v y) = 0 := by
    have hz : n • Multiplicative.toAdd (v y) = 0 := by
      rw [← toAdd_pow, hvy_pow, toAdd_one]
    rw [nsmul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne n))
  obtain ⟨w, hw⟩ := (hker y).mp (Multiplicative.toAdd.injective hvy_zero)
  have hwu : w ^ n = u := by
    apply Units.ext
    apply hinj
    have hwK : ι (w : R) = (y : K) := congrArg Units.val hw
    have hyK : (y : K) ^ n = ι (u : R) := congrArg Units.val hy
    rw [Units.val_pow_eq_pow_val, map_pow, hwK, hyK]
  rw [show uAdd = Additive.ofMul u from (ofMul_toMul uAdd).symm, mkK1ModPow_eq_zero_iff]
  exact ⟨w, hwu⟩

/-- Uniformizer splitting section `ZMod n →ₗ[ZMod n] k1ModPow K n` sending `z` to `z • [ϖ]`. -/
@[expose]
def uniformizerModSection {K : Type*} [Field K] (ϖ : Kˣ) (n : ℕ) :
    ZMod n →ₗ[ZMod n] k1ModPow K n :=
  LinearMap.toSpanSingleton (ZMod n) (k1ModPow K n) (mkK1ModPow K n (Additive.ofMul ϖ))

/-- Composing `valModHom v n` with `uniformizerModSection ϖ n` is the identity on `ZMod n`
whenever `v ϖ = Multiplicative.ofAdd 1`. -/
@[simp]
theorem valModHom_uniformizerModSection {K : Type*} [Field K] (v : Kˣ →* Multiplicative ℤ)
    {ϖ : Kˣ} (hϖ : v ϖ = Multiplicative.ofAdd 1) (n : ℕ) (z : ZMod n) :
    valModHom v n (uniformizerModSection ϖ n z) = z := by
  change valModLinear v n (uniformizerModSection ϖ n z) = z
  rw [uniformizerModSection, LinearMap.toSpanSingleton_apply, map_smul]
  change z • valModHom v n (mkK1ModPow K n (Additive.ofMul ϖ)) = z
  rw [valModHom_mk, hϖ, toAdd_ofAdd, Int.cast_one, smul_eq_mul, mul_one]

/-- **Split Short Exactness of the Discrete Valuation Kummer–`K₁` Sequence**: for a uniformizer
`ϖ ∈ Kˣ` with `v ϖ = ofAdd 1` and `n ≠ 0`, the sequence
`0 ⟶ Rˣ / (Rˣ)^n ⟶ Kˣ / (Kˣ)^n ⟶ ZMod n ⟶ 0` is short exact. -/
theorem dvrK1ModPow_shortExact {R K : Type*} [CommRing R] [Field K] (ι : R →+* K)
    (hinj : Function.Injective ι) (v : Kˣ →* Multiplicative ℤ)
    (hker : ∀ x : Kˣ, v x = 1 ↔ x ∈ (Units.map (ι : R →* K)).range)
    {ϖ : Kˣ} (hϖ : v ϖ = Multiplicative.ofAdd 1) (n : ℕ) [NeZero n] :
    Function.Injective (k1ModPowMap ι n) ∧
      Function.Exact (k1ModPowMap ι n) (valModHom v n) ∧
      Function.Surjective (valModHom v n) := by
  refine ⟨dvrK1ModPowMap_injective ι hinj v hker n, ?_, fun z ↦
    ⟨uniformizerModSection ϖ n z, valModHom_uniformizerModSection v hϖ n z⟩⟩
  intro q
  obtain ⟨xAdd, rfl⟩ := mkK1ModPow_surjective K n q
  let x : Kˣ := Additive.toMul xAdd
  rw [show xAdd = Additive.ofMul x from (ofMul_toMul xAdd).symm]
  constructor
  · intro hval0
    rw [valModHom_mk] at hval0
    have hdvd : (n : ℤ) ∣ Multiplicative.toAdd (v x) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hval0
    obtain ⟨m, hm⟩ := hdvd
    let w : Kˣ := ϖ ^ (-m)
    let y : Kˣ := x * w ^ n
    have hvy : v y = 1 := by
      change v (x * (ϖ ^ (-m)) ^ n) = 1
      rw [map_mul, map_pow, map_zpow, hϖ]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_pow, toAdd_zpow, toAdd_ofAdd, toAdd_one, hm]
      simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_neg, Int.cast_id, mul_one]
      ring
    obtain ⟨u, hu⟩ := (hker y).mp hvy
    refine ⟨mkK1ModPow R n (Additive.ofMul u), ?_⟩
    rw [k1ModPowMap_mk, mkK1ModPow_eq_iff]
    refine ⟨w, ?_⟩
    rw [hu]
    change w ^ n = (x * w ^ n) * x⁻¹
    rw [mul_comm x (w ^ n), mul_inv_cancel_right]
  · rintro ⟨qR, hqR⟩
    obtain ⟨uAdd, rfl⟩ := mkK1ModPow_surjective R n qR
    let u : Rˣ := Additive.toMul uAdd
    rw [show uAdd = Additive.ofMul u from (ofMul_toMul uAdd).symm, k1ModPowMap_mk] at hqR
    rw [← hqR, valModHom_mk]
    have hvu : v (Units.map (ι : R →* K) u) = 1 := (hker _).mpr ⟨u, rfl⟩
    rw [hvu, toAdd_one, Int.cast_zero]

/-- Explicit `ZMod n`-linear splitting isomorphism
`Kˣ / (Kˣ)^n ≃ₗ[ZMod n] (Rˣ / (Rˣ)^n) × ZMod n` attached to a uniformizer `ϖ`. -/
@[expose]
def dvrK1ModPowSplitEquiv {R K : Type*} [CommRing R] [Field K] (ι : R →+* K)
    (hinj : Function.Injective ι) (v : Kˣ →* Multiplicative ℤ)
    (hker : ∀ x : Kˣ, v x = 1 ↔ x ∈ (Units.map (ι : R →* K)).range)
    (ϖ : Kˣ) (hϖ : v ϖ = Multiplicative.ofAdd 1) (n : ℕ) [NeZero n] :
    k1ModPow K n ≃ₗ[ZMod n] k1ModPow R n × ZMod n := by
  let ιLin := k1ModPowLinearMap ι n
  let πLin := valModLinear v n
  let σLin := uniformizerModSection ϖ n
  obtain ⟨hinj_ι, hex, _⟩ := dvrK1ModPow_shortExact ι hinj v hker hϖ n
  have hπσ : ∀ z : ZMod n, πLin (σLin z) = z := valModHom_uniformizerModSection v hϖ n
  have hcomb_bij : Function.Bijective (ιLin.coprod σLin) := by
    refine ⟨?_, ?_⟩
    · intro p₁ p₂ hp
      change ιLin p₁.1 + σLin p₁.2 = ιLin p₂.1 + σLin p₂.2 at hp
      have hπ : πLin (ιLin p₁.1 + σLin p₁.2) = πLin (ιLin p₂.1 + σLin p₂.2) :=
        congrArg πLin hp
      have hπ_ι1 : πLin (ιLin p₁.1) = 0 := (hex (ιLin p₁.1)).mpr ⟨p₁.1, rfl⟩
      have hπ_ι2 : πLin (ιLin p₂.1) = 0 := (hex (ιLin p₂.1)).mpr ⟨p₂.1, rfl⟩
      have hz : p₁.2 = p₂.2 := by
        simpa only [map_add, hπ_ι1, hπ_ι2, zero_add, hπσ] using hπ
      rw [hz] at hp
      have hι_eq : ιLin p₁.1 = ιLin p₂.1 := add_right_cancel hp
      exact Prod.ext (hinj_ι hι_eq) hz
    · intro q
      let z : ZMod n := πLin q
      have hker_diff : πLin (q - σLin z) = 0 := by
        rw [map_sub, hπσ z]
        exact sub_self z
      obtain ⟨r, hr⟩ := (hex (q - σLin z)).mp hker_diff
      refine ⟨(r, z), ?_⟩
      change k1ModPowMap ι n r + σLin z = q
      rw [hr, sub_add_cancel]
  exact (LinearEquiv.ofBijective (ιLin.coprod σLin) hcomb_bij).symm

/-- **Discrete Valuation Kummer–`K₁` Cardinality Formula**: for a surjective discrete valuation
`v : Kˣ ↠ ℤ` with valuation ring `R` and `n ≠ 0`,
`|Kˣ / (Kˣ)^n| = n · |Rˣ / (Rˣ)^n|`. -/
theorem natCard_k1ModPow_field_eq_mul {R K : Type*} [CommRing R] [Field K] (ι : R →+* K)
    (hinj : Function.Injective ι) (v : Kˣ →* Multiplicative ℤ)
    (hker : ∀ x : Kˣ, v x = 1 ↔ x ∈ (Units.map (ι : R →* K)).range)
    (hsurj : Function.Surjective v) (n : ℕ) [NeZero n] :
    Nat.card (k1ModPow K n) = n * Nat.card (k1ModPow R n) := by
  obtain ⟨ϖ, hϖ⟩ := hsurj (Multiplicative.ofAdd 1)
  let e := dvrK1ModPowSplitEquiv ι hinj v hker ϖ hϖ n
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, mul_comm]

end DiscreteValuationK1Sequence

/-! ## Section 3: Henselian Principal-Unit n-Divisibility and Residue Rigidity -/

section HenselianUnitRigidity

/-- Subgroup `1 + 𝔪_R` of principal units of a local ring `R`, defined as the kernel of unit
reduction modulo the maximal ideal. -/
@[expose]
def localPrincipalUnits (R : Type*) [CommRing R] [IsLocalRing R] : Subgroup Rˣ :=
  (Units.map (residue R : R →* ResidueField R)).ker

/-- A unit `u ∈ Rˣ` belongs to `localPrincipalUnits R` if and only if `u - 1 ∈ maximalIdeal R`. -/
theorem mem_localPrincipalUnits_iff {R : Type*} [CommRing R] [IsLocalRing R] {u : Rˣ} :
    u ∈ localPrincipalUnits R ↔ (u : R) - 1 ∈ maximalIdeal R := by
  rw [localPrincipalUnits, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map,
    MonoidHom.coe_ofClass, Units.val_one, ← sub_eq_zero, ← map_one (residue R), ← map_sub,
    residue_eq_zero_iff]

/-- Over a Henselian local ring `R`, if `n` is invertible in `R`, then every principal unit in
`1 + 𝔪_R` is an `n`-th power in `1 + 𝔪_R`. -/
theorem henselian_principalUnits_pow_surjective (R : Type*) [CommRing R] [HenselianLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) :
    Function.Surjective (powMonoidHom n : localPrincipalUnits R →* localPrincipalUnits R) := by
  intro u
  have hu_mem : ((u : Rˣ) : R) - 1 ∈ maximalIdeal R := mem_localPrincipalUnits_iff.mp u.2
  obtain ⟨a, ha_pow, ha_mem⟩ :=
    TauCeti.HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem
      (I := maximalIdeal R) (J := maximalIdeal R) (le_refl _) hn hu_mem
  have ha_unit : IsUnit a := by
    apply isUnit_of_map_unit (residue R)
    have hres1 : residue R a = 1 := by
      rw [← sub_eq_zero, ← map_one (residue R), ← map_sub, residue_eq_zero_iff]
      exact ha_mem
    rw [hres1]
    exact isUnit_one
  let v : localPrincipalUnits R := ⟨ha_unit.unit, by
    rw [mem_localPrincipalUnits_iff, IsUnit.unit_spec]
    exact ha_mem⟩
  refine ⟨v, ?_⟩
  apply Subtype.ext
  apply Units.ext
  change a ^ n = ((u : Rˣ) : R)
  exact ha_pow

/-- Over a local ring `R` in which `n` is invertible, `1 + 𝔪_R` has trivial `n`-torsion. -/
theorem localPrincipalUnits_pow_injective (R : Type*) [CommRing R] [IsLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) :
    Function.Injective (powMonoidHom n : localPrincipalUnits R →* localPrincipalUnits R) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · intro v₁ v₂ _
    apply Subtype.ext
    apply Units.ext
    exact Subsingleton.elim _ _
  · have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    have : NeZero n := ⟨hn0⟩
    rw [injective_iff_map_eq_one]
    intro v hv
    have hv_pow : (v : Rˣ) ^ n = 1 := congrArg Subtype.val hv
    let ζ : rootsOfUnity n R := ⟨(v : Rˣ), (mem_rootsOfUnity n (v : Rˣ)).mpr hv_pow⟩
    have hres_ζ : TauCeti.rootsOfUnityResidue n ζ = 1 := by
      apply Subtype.ext
      apply Units.ext
      rw [TauCeti.coe_rootsOfUnityResidue]
      have hv_ker : Units.map (residue R : R →* ResidueField R) (v : Rˣ) = 1 :=
        MonoidHom.mem_ker.mp v.2
      exact congrArg Units.val hv_ker
    have hζ1 : ζ = 1 := TauCeti.rootsOfUnityResidue_injective hn
      (hres_ζ.trans (map_one (TauCeti.rootsOfUnityResidue n)).symm)
    have hv1 : (v : Rˣ) = 1 := congrArg Subtype.val hζ1
    exact Subtype.ext hv1

/-- **Unique `n`-Divisibility of Principal Units (`1 + 𝔪_R`)**: over a Henselian local ring `R`
with `IsUnit (n : R)`, raising to the `n`-th power is a group automorphism of `1 + 𝔪_R`. -/
theorem henselian_principalUnits_pow_bijective (R : Type*) [CommRing R] [HenselianLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) :
    Function.Bijective (powMonoidHom n : localPrincipalUnits R →* localPrincipalUnits R) :=
  ⟨localPrincipalUnits_pow_injective R hn, henselian_principalUnits_pow_surjective R hn⟩

/-- Canonical `n`-th power group automorphism `(1 + 𝔪_R) ≃* (1 + 𝔪_R)` for `IsUnit (n : R)`. -/
@[expose]
def principalUnitPowEquiv (R : Type*) [CommRing R] [HenselianLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) :
    localPrincipalUnits R ≃* localPrincipalUnits R :=
  MulEquiv.ofBijective (powMonoidHom n : localPrincipalUnits R →* localPrincipalUnits R)
    (henselian_principalUnits_pow_bijective R hn)

/-- Henselian root-of-unity rigidity `μ_n(R) ≃* μ_n(κ_R)` when `IsUnit (n : R)`. -/
@[expose]
def henselianRootsOfUnityEquiv (R : Type*) [CommRing R] [HenselianLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) :
    rootsOfUnity n R ≃* rootsOfUnity n (ResidueField R) :=
  TauCeti.rootsOfUnityEquivResidueField hn

/-- **Gabber–Suslin `K₁` Mod-`n` Rigidity for Henselian Local Rings**: for any Henselian local
ring `R` and `n` invertible in `R`, residue reduction induces a bijection
`Rˣ / (Rˣ)^n →+ κ_Rˣ / (κ_Rˣ)^n`. -/
theorem henselianK1ModPowMap_bijective (R : Type*) [CommRing R] [HenselianLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) :
    Function.Bijective (k1ModPowMap (residue R) n) := by
  have hsurj_units : Function.Surjective (Units.map (residue R : R →* ResidueField R)) :=
    surjective_units_map_of_local_ringHom (residue R) residue_surjective inferInstance
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨uAdd, rfl⟩ := mkK1ModPow_surjective R n q
    let u : Rˣ := Additive.toMul uAdd
    rw [show uAdd = Additive.ofMul u from (ofMul_toMul uAdd).symm] at hq ⊢
    rw [k1ModPowMap_mk, mkK1ModPow_eq_zero_iff] at hq
    obtain ⟨wbar, hwbar⟩ := hq
    obtain ⟨w, rfl⟩ := hsurj_units wbar
    let pUnit : Rˣ := u * (w ^ n)⁻¹
    have hp_mem : pUnit ∈ localPrincipalUnits R := by
      rw [localPrincipalUnits, MonoidHom.mem_ker, map_mul, map_inv, map_pow, hwbar,
        mul_inv_cancel]
    obtain ⟨v, hv⟩ := henselian_principalUnits_pow_surjective R hn ⟨pUnit, hp_mem⟩
    have hv_pow : (v : Rˣ) ^ n = u * (w ^ n)⁻¹ := congrArg Subtype.val hv
    rw [mkK1ModPow_eq_zero_iff]
    refine ⟨(v : Rˣ) * w, ?_⟩
    rw [mul_pow, hv_pow, inv_mul_cancel_right]
  · intro qbar
    obtain ⟨ubarAdd, rfl⟩ := mkK1ModPow_surjective (ResidueField R) n qbar
    obtain ⟨u, hu⟩ := hsurj_units (Additive.toMul ubarAdd)
    refine ⟨mkK1ModPow R n (Additive.ofMul u), ?_⟩
    rw [k1ModPowMap_mk, hu, ofMul_toMul]

/-- Canonical `ZMod n`-linear isomorphism `Rˣ / (Rˣ)^n ≃ₗ[ZMod n] κ_Rˣ / (κ_Rˣ)^n` for a
Henselian local ring `R` with `IsUnit (n : R)`. -/
@[expose]
def henselianK1ModPowLinearEquiv (R : Type*) [CommRing R] [HenselianLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) :
    k1ModPow R n ≃ₗ[ZMod n] k1ModPow (ResidueField R) n :=
  LinearEquiv.ofBijective (k1ModPowLinearMap (residue R) n)
    (henselianK1ModPowMap_bijective R hn)

/-- Canonical additive isomorphism `Rˣ / (Rˣ)^n ≃+ κ_Rˣ / (κ_Rˣ)^n` for a Henselian local ring `R`
with `IsUnit (n : R)`. -/
@[expose]
def henselianK1ModPowEquiv (R : Type*) [CommRing R] [HenselianLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) :
    k1ModPow R n ≃+ k1ModPow (ResidueField R) n :=
  (henselianK1ModPowLinearEquiv R hn).toAddEquiv

end HenselianUnitRigidity

/-! ## Section 4: p-Adic Teichmüller–Hensel Rigidity and Exact gcd(n, p - 1) Formulas -/

section PadicLocalRigidity

/-- Unique `n`-divisibility automorphism `(1 + pℤ_[p]) ≃* (1 + pℤ_[p])` when `Nat.Coprime p n`. -/
@[expose]
def padicPrincipalUnitPowEquiv (p : ℕ) [Fact p.Prime] {n : ℕ} (hcop : Nat.Coprime p n) :
    TauCeti.unitsPrincipal p 1 ≃* TauCeti.unitsPrincipal p 1 :=
  let eSub : TauCeti.unitsPrincipal p 1 ≃* localPrincipalUnits ℤ_[p] :=
    MulEquiv.subgroupCongr (TauCeti.unitsPrincipal_one_eq_ker_unitsMap_residue p)
  (eSub.trans (principalUnitPowEquiv ℤ_[p] (PadicInt.isUnit_natCast_of_coprime hcop))).trans
    eSub.symm

/-- Applying `padicPrincipalUnitPowEquiv p hcop` raises a `p`-adic principal unit to its `n`-th
power. -/
@[simp]
theorem coe_padicPrincipalUnitPowEquiv (p : ℕ) [Fact p.Prime] {n : ℕ} (hcop : Nat.Coprime p n)
    (u : TauCeti.unitsPrincipal p 1) :
    ((padicPrincipalUnitPowEquiv p hcop u : TauCeti.unitsPrincipal p 1) : ℤ_[p]ˣ) =
      (u : ℤ_[p]ˣ) ^ n :=
  rfl

/-- Compatibility identity: `PadicInt.residueField ∘ residue ℤ_[p] = PadicInt.toZMod` (every ring
homomorphism `ℤ_[p] →+* ZMod p` sends `x` to `x.appr 1 mod p`). -/
theorem padicInt_residueField_comp_residue (p : ℕ) [Fact p.Prime] :
    PadicInt.residueField.toRingHom.comp (residue ℤ_[p]) = PadicInt.toZMod (p := p) := by
  have heval : ∀ (φ : ℤ_[p] →+* ZMod p) (x : ℤ_[p]), φ x = (x.appr 1 : ZMod p) := by
    intro φ x
    obtain ⟨z, hz⟩ := PadicInt.dvd_sub_appr x 1
    rw [pow_one] at hz
    have hx_eq : x = (p : ℤ_[p]) * z + (x.appr 1 : ℤ_[p]) := sub_eq_iff_eq_add.mp hz
    conv_lhs => rw [hx_eq]
    rw [map_add, map_mul, map_natCast, CharP.cast_eq_zero (ZMod p) p, zero_mul, zero_add,
      map_natCast]
  ext x
  rw [heval, heval]

/-- Canonical Teichmüller–Hensel isomorphism `μ_n(ℤ_[p]) ≃* μ_n(ZMod p)` induced by
`PadicInt.toZMod` when `Nat.Coprime p n`. -/
@[expose]
def padicRootsOfUnityEquivZMod (p : ℕ) [Fact p.Prime] {n : ℕ} (hcop : Nat.Coprime p n) :
    rootsOfUnity n ℤ_[p] ≃* rootsOfUnity n (ZMod p) :=
  (henselianRootsOfUnityEquiv ℤ_[p] (PadicInt.isUnit_natCast_of_coprime hcop)).trans
    (rootsOfUnityEquivOfRingEquiv (PadicInt.residueField (p := p)) n)

/-- Underlying value of `padicRootsOfUnityEquivZMod p hcop ζ` equals `PadicInt.toZMod ζ`. -/
@[simp]
theorem coe_padicRootsOfUnityEquivZMod (p : ℕ) [Fact p.Prime] {n : ℕ} (hcop : Nat.Coprime p n)
    (ζ : rootsOfUnity n ℤ_[p]) :
    ((padicRootsOfUnityEquivZMod p hcop ζ : (ZMod p)ˣ) : ZMod p) =
      PadicInt.toZMod ((ζ : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [padicRootsOfUnityEquivZMod, MulEquiv.trans_apply]
  have h1 : (((rootsOfUnityEquivOfRingEquiv (PadicInt.residueField (p := p)) n)
      (henselianRootsOfUnityEquiv ℤ_[p] (PadicInt.isUnit_natCast_of_coprime hcop) ζ) :
        (ZMod p)ˣ) : ZMod p) =
      PadicInt.residueField.toRingHom
        (((henselianRootsOfUnityEquiv ℤ_[p] (PadicInt.isUnit_natCast_of_coprime hcop) ζ :
          (ResidueField ℤ_[p])ˣ)) : ResidueField ℤ_[p]) :=
    coe_rootsOfUnityMap _ n _
  rw [h1, henselianRootsOfUnityEquiv, TauCeti.coe_rootsOfUnityEquivResidueField,
    ← RingHom.comp_apply, padicInt_residueField_comp_residue]

/-- Canonical mod-`n` `K₁` isomorphism `ℤ_[p]ˣ / (ℤ_[p]ˣ)^n ≃+ (ZMod p)ˣ / ((ZMod p)ˣ)^n`
when `Nat.Coprime p n`. -/
@[expose]
def padicIntK1ModPowEquivZMod (p : ℕ) [Fact p.Prime] {n : ℕ} (hcop : Nat.Coprime p n) :
    k1ModPow ℤ_[p] n ≃+ k1ModPow (ZMod p) n :=
  (henselianK1ModPowEquiv ℤ_[p] (PadicInt.isUnit_natCast_of_coprime hcop)).trans
    (k1ModPowAddEquivOfRingEquiv (PadicInt.residueField (p := p)) n)

/-- `padicIntK1ModPowEquivZMod p hcop` agrees pointwise with `k1ModPowMap PadicInt.toZMod n`. -/
theorem padicIntK1ModPowEquivZMod_eq_map (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hcop : Nat.Coprime p n) (q : k1ModPow ℤ_[p] n) :
    padicIntK1ModPowEquivZMod p hcop q = k1ModPowMap (PadicInt.toZMod (p := p)) n q := by
  have h1 : padicIntK1ModPowEquivZMod p hcop q =
      k1ModPowMap PadicInt.residueField.toRingHom n (k1ModPowMap (residue ℤ_[p]) n q) := rfl
  rw [h1, ← AddMonoidHom.comp_apply, ← k1ModPowMap_comp, padicInt_residueField_comp_residue]

/-- Exact order of `μ_n(ZMod p)` for a prime `p` and any `n : ℕ`:
`|μ_n(𝔽_p)| = Nat.gcd n (p - 1)`. -/
theorem natCard_rootsOfUnity_zmod (p n : ℕ) [Fact p.Prime] :
    Nat.card (rootsOfUnity n (ZMod p)) = Nat.gcd n (p - 1) := by
  rw [← ker_unitPowHom_eq_rootsOfUnity, unitPowHom]
  have hcyc : Nat.card (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).ker =
      Nat.gcd n (Nat.card (ZMod p)ˣ) :=
    (natCard_powKer_and_quotient_cyclic (ZMod p)ˣ n).1
  have hcard_units : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime)]
  rw [hcyc, hcard_units]

/-- Exact order of `(ZMod p)ˣ / ((ZMod p)ˣ)^n` for a prime `p` and any `n : ℕ`:
`|𝔽_pˣ / (𝔽_pˣ)^n| = Nat.gcd n (p - 1)`. -/
theorem natCard_k1ModPow_zmod (p n : ℕ) [Fact p.Prime] :
    Nat.card (k1ModPow (ZMod p) n) = Nat.gcd n (p - 1) := by
  change Nat.card ((ZMod p)ˣ ⧸ (powMonoidHom n : (ZMod p)ˣ →* (ZMod p)ˣ).range) = _
  have hcyc := (natCard_powKer_and_quotient_cyclic (ZMod p)ˣ n).2
  have hcard_units : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime)]
  rw [hcyc, hcard_units]

/-- Multiplicative `p`-adic valuation `ℚ_[p]ˣ →* Multiplicative ℤ` sending `p` to `ofAdd 1`. -/
@[expose]
def padicMultValuation (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ →* Multiplicative ℤ :=
  TauCeti.normalizedValuation ℚ_[p]

/-- Canonical uniformizer unit `(p : ℚ_[p]) ∈ ℚ_[p]ˣ` of normalized valuation `1`. -/
@[expose]
def padicUniformizerUnit (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- `padicMultValuation p` sends `padicUniformizerUnit p` to `Multiplicative.ofAdd 1`. -/
@[simp]
theorem padicMultValuation_uniformizer (p : ℕ) [Fact p.Prime] :
    padicMultValuation p (padicUniformizerUnit p) = Multiplicative.ofAdd 1 := by
  apply Multiplicative.toAdd.injective
  rw [padicMultValuation, Padic.toAdd_normalizedValuation_eq_valuation, padicUniformizerUnit,
    Units.val_mk0, Padic.valuation_p, toAdd_ofAdd]

/-- Kernel characterization for `padicMultValuation p`: a unit `x ∈ ℚ_[p]ˣ` has `p`-adic
valuation `0` if and only if it lies in the image of `ℤ_[p]ˣ` under `PadicInt.Coe.ringHom`. -/
theorem padicMultValuation_eq_one_iff_mem_range (p : ℕ) [Fact p.Prime] (x : ℚ_[p]ˣ) :
    padicMultValuation p x = 1 ↔
      x ∈ (Units.map (PadicInt.Coe.ringHom (p := p) : ℤ_[p] →* ℚ_[p])).range := by
  constructor
  · intro hv1
    have hval0 : (x : ℚ_[p]).valuation = 0 := by
      have h := congrArg Multiplicative.toAdd hv1
      rwa [padicMultValuation, Padic.toAdd_normalizedValuation_eq_valuation, toAdd_one] at h
    have hx_norm : ‖(x : ℚ_[p])‖ = 1 := by
      rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero, hval0, neg_zero, zpow_zero]
    have hxinv_val0 : (((x⁻¹ : ℚ_[p]ˣ) : ℚ_[p])).valuation = 0 := by
      have hinv : padicMultValuation p x⁻¹ = 1 := by
        rw [map_inv, hv1, inv_one]
      have h := congrArg Multiplicative.toAdd hinv
      rwa [padicMultValuation, Padic.toAdd_normalizedValuation_eq_valuation, toAdd_one] at h
    have hxinv_norm : ‖((x⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
      rw [Padic.norm_eq_zpow_neg_valuation (x⁻¹).ne_zero, hxinv_val0, neg_zero, zpow_zero]
    let u : ℤ_[p]ˣ :=
      { val := ⟨(x : ℚ_[p]), le_of_eq hx_norm⟩
        inv := ⟨((x⁻¹ : ℚ_[p]ˣ) : ℚ_[p]), le_of_eq hxinv_norm⟩
        val_inv := Subtype.ext x.mul_inv
        inv_val := Subtype.ext x.inv_mul }
    exact ⟨u, Units.ext rfl⟩
  · rintro ⟨u, rfl⟩
    apply Multiplicative.toAdd.injective
    rw [padicMultValuation, toAdd_one]
    exact Padic.toAdd_normalizedValuation_eq_zero_of_coe_eq (u := u) rfl

/-- Canonical isomorphism `μ_n(ℤ_[p]) ≃* μ_n(ℚ_[p])` for every prime `p` and `n ≠ 0`. -/
@[expose]
def padicRootsOfUnityEquivField (p n : ℕ) [Fact p.Prime] [NeZero n] :
    rootsOfUnity n ℤ_[p] ≃* rootsOfUnity n ℚ_[p] :=
  dvrRootsOfUnityEquiv (PadicInt.Coe.ringHom (p := p)) (fun _ _ h ↦ Subtype.ext h)
    (padicMultValuation p) (padicMultValuation_eq_one_iff_mem_range p) n

/-- Canonical `ZMod n`-linear splitting
`ℚ_[p]ˣ / (ℚ_[p]ˣ)^n ≃ₗ[ZMod n] (ℤ_[p]ˣ / (ℤ_[p]ˣ)^n) × ZMod n` for `n ≠ 0`. -/
@[expose]
def padicK1ModPowSplitEquiv (p n : ℕ) [Fact p.Prime] [NeZero n] :
    k1ModPow ℚ_[p] n ≃ₗ[ZMod n] k1ModPow ℤ_[p] n × ZMod n :=
  dvrK1ModPowSplitEquiv (PadicInt.Coe.ringHom (p := p)) (fun _ _ h ↦ Subtype.ext h)
    (padicMultValuation p) (padicMultValuation_eq_one_iff_mem_range p) (padicUniformizerUnit p)
    (padicMultValuation_uniformizer p) n

/-- Exact order of `μ_n(ℤ_[p])` when `Nat.Coprime p n`:
`|μ_n(ℤ_[p])| = Nat.gcd n (p - 1)`. -/
theorem natCard_rootsOfUnity_padicInt_of_coprime (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hcop : Nat.Coprime p n) :
    Nat.card (rootsOfUnity n ℤ_[p]) = Nat.gcd n (p - 1) := by
  rw [Nat.card_congr (padicRootsOfUnityEquivZMod p hcop).toEquiv, natCard_rootsOfUnity_zmod]

/-- Exact order of `μ_n(ℚ_[p])` when `Nat.Coprime p n` and `n ≠ 0`:
`|μ_n(ℚ_[p])| = Nat.gcd n (p - 1)`. -/
theorem natCard_rootsOfUnity_padic_of_coprime (p : ℕ) [Fact p.Prime] {n : ℕ} [NeZero n]
    (hcop : Nat.Coprime p n) :
    Nat.card (rootsOfUnity n ℚ_[p]) = Nat.gcd n (p - 1) := by
  rw [← Nat.card_congr (padicRootsOfUnityEquivField p n).toEquiv]
  exact natCard_rootsOfUnity_padicInt_of_coprime p hcop

/-- Exact order of `ℤ_[p]ˣ / (ℤ_[p]ˣ)^n` when `Nat.Coprime p n`:
`|ℤ_[p]ˣ / (ℤ_[p]ˣ)^n| = Nat.gcd n (p - 1)`. -/
theorem natCard_k1ModPow_padicInt_of_coprime (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hcop : Nat.Coprime p n) :
    Nat.card (k1ModPow ℤ_[p] n) = Nat.gcd n (p - 1) := by
  rw [Nat.card_congr (padicIntK1ModPowEquivZMod p hcop).toEquiv, natCard_k1ModPow_zmod]

/-- **Main Local-Field `K₁` Mod-`n` Order Theorem (Suslin 1984)**: for any prime `p` and
`n ≠ 0` coprime to `p` (`p ∤ n`),
`|ℚ_[p]ˣ / (ℚ_[p]ˣ)^n| = n · Nat.gcd n (p - 1)`. -/
theorem natCard_k1ModPow_padic_of_coprime (p : ℕ) [Fact p.Prime] {n : ℕ} [NeZero n]
    (hcop : Nat.Coprime p n) :
    Nat.card (k1ModPow ℚ_[p] n) = n * Nat.gcd n (p - 1) := by
  rw [Nat.card_congr (padicK1ModPowSplitEquiv p n).toEquiv, Nat.card_prod,
    natCard_k1ModPow_padicInt_of_coprime p hcop, Nat.card_zmod, mul_comm]

end PadicLocalRigidity

/-! ## Section 5: Concrete Ground Evaluations over ℚ₇ and ℚ₅ -/

section ConcretePadicEvaluations

/-- **Ground Evaluation 1 (`ℚ_[7]` at `n = 3`)**: `gcd(3, 6) = 3`, so
`|ℚ_[7]ˣ / (ℚ_[7]ˣ)^3| = 9`, `|ℤ_[7]ˣ / (ℤ_[7]ˣ)^3| = 3`, and `|μ_3(ℚ_[7])| = 3`. -/
theorem natCard_k1ModPow_padic_seven_three :
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    Nat.card (k1ModPow ℚ_[7] 3) = 9 ∧
      Nat.card (k1ModPow ℤ_[7] 3) = 3 ∧
      Nat.card (rootsOfUnity 3 ℚ_[7]) = 3 := by
  intro _
  have hcop : Nat.Coprime 7 3 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [natCard_k1ModPow_padic_of_coprime 7 hcop]
    norm_num
  · rw [natCard_k1ModPow_padicInt_of_coprime 7 hcop]
    norm_num
  · rw [natCard_rootsOfUnity_padic_of_coprime 7 hcop]
    norm_num

/-- **Ground Evaluation 2 (`ℚ_[7]` at `n = 5`)**: `gcd(5, 6) = 1`, so
`|ℚ_[7]ˣ / (ℚ_[7]ˣ)^5| = 5` and `|μ_5(ℚ_[7])| = 1`. -/
theorem natCard_k1ModPow_padic_seven_five :
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    Nat.card (k1ModPow ℚ_[7] 5) = 5 ∧
      Nat.card (rootsOfUnity 5 ℚ_[7]) = 1 := by
  intro _
  have hcop : Nat.Coprime 7 5 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [natCard_k1ModPow_padic_of_coprime 7 hcop]
    norm_num
  · rw [natCard_rootsOfUnity_padic_of_coprime 7 hcop]
    norm_num

/-- **Ground Evaluation 3 (`ℚ_[5]` at `n = 4`)**: `gcd(4, 4) = 4`, so
`|ℚ_[5]ˣ / (ℚ_[5]ˣ)^4| = 16` and `|μ_4(ℚ_[5])| = 4`. -/
theorem natCard_k1ModPow_padic_five_four :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    Nat.card (k1ModPow ℚ_[5] 4) = 16 ∧
      Nat.card (rootsOfUnity 4 ℚ_[5]) = 4 := by
  intro _
  have hcop : Nat.Coprime 5 4 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [natCard_k1ModPow_padic_of_coprime 5 hcop]
    norm_num
  · rw [natCard_rootsOfUnity_padic_of_coprime 5 hcop]
    norm_num

/-- **Ground Evaluation 4 (`ℚ_[2]` at odd `n`)**: for every odd `n ≥ 1`, `gcd(n, 1) = 1`, so
`|ℚ_[2]ˣ / (ℚ_[2]ˣ)^n| = n` and `|ℤ_[2]ˣ / (ℤ_[2]ˣ)^n| = 1`. -/
theorem natCard_k1ModPow_padic_two_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    Nat.card (k1ModPow ℚ_[2] n) = n ∧
      Nat.card (k1ModPow ℤ_[2] n) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hdvd ↦ Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd))
  refine ⟨?_, ?_⟩
  · rw [natCard_k1ModPow_padic_of_coprime 2 hcop, show 2 - 1 = 1 from rfl, Nat.gcd_one_right,
      mul_one]
  · rw [natCard_k1ModPow_padicInt_of_coprime 2 hcop, show 2 - 1 = 1 from rfl, Nat.gcd_one_right]

end ConcretePadicEvaluations

/-! ## Section 6: Drop-One-Hypothesis Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Canonical principal unit `1 + p ∈ ℤ_[p]ˣ` obstructing `p`-power divisibility at
`n = p`. -/
@[expose]
def padicOneAddPUnit (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ :=
  (PadicInt.isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))).unit

/-- Underlying `p`-adic integer of `padicOneAddPUnit p` is `1 + p`. -/
@[simp]
theorem coe_padicOneAddPUnit (p : ℕ) [Fact p.Prime] :
    ((padicOneAddPUnit p : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) :=
  IsUnit.unit_spec _

/-- **Sharpness 1a (dropping `Nat.Coprime p n` at `n = p`)**: for every prime `p`, the principal
unit `1 + p ∈ ℤ_[p]ˣ` is NOT a `p`-th power in `ℤ_[p]ˣ`. -/
theorem one_add_p_notMem_unitPow_padicInt (p : ℕ) [Fact p.Prime] :
    padicOneAddPUnit p ∉ (unitPowHom ℤ_[p] p).range := by
  rintro ⟨u, hu⟩
  have hu_pow : (u : ℤ_[p]) ^ p = 1 + (p : ℤ_[p]) := by
    have hval := congrArg Units.val hu
    simpa only [unitPowHom_apply, Units.val_pow_eq_pow_val, coe_padicOneAddPUnit] using hval
  have hmod_p : PadicInt.toZMod ((u : ℤ_[p]) - 1) = 0 := by
    have hp1 := congrArg (PadicInt.toZMod (p := p)) hu_pow
    rw [map_pow, ZMod.pow_card, map_add, map_one, map_natCast, CharP.cast_eq_zero (ZMod p) p,
      add_zero] at hp1
    rw [map_sub, hp1, map_one, sub_self]
  obtain ⟨z, hz⟩ := (PadicInt.toZMod_eq_zero_iff_dvd _).mp hmod_p
  have hu_eq : (u : ℤ_[p]) = (p : ℤ_[p]) * z + 1 := eq_add_of_sub_eq hz
  have hmod_p2 : PadicInt.toZModPow 2 ((u : ℤ_[p]) ^ p) = 1 := by
    rw [hu_eq, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, map_add,
      map_one, map_sum]
    have hsum0 : ∑ k ∈ Finset.range p,
        PadicInt.toZModPow 2
          ((((p : ℤ_[p]) * z) ^ (k + 1)) * (p.choose (k + 1) : ℤ_[p])) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [PadicInt.toZModPow_eq_zero_iff_dvd 2]
      rcases eq_or_ne k 0 with rfl | hk_ne
      · simp only [zero_add, pow_one, Nat.choose_one_right]
        refine ⟨z, ?_⟩
        ring
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
        have hk2 : j.succ + 1 = j + 2 := by omega
        rw [hk2]
        refine ⟨(p : ℤ_[p]) ^ j * z ^ (j + 2) * (p.choose (j + 2) : ℤ_[p]), ?_⟩
        rw [mul_pow, pow_add (p : ℤ_[p]) j 2]
        ring
    rw [hsum0, zero_add]
  have hp_mod_p2 : PadicInt.toZModPow 2 (1 + (p : ℤ_[p])) = 1 := by
    rwa [← hu_pow]
  rw [map_add, map_one] at hp_mod_p2
  have hp0 : PadicInt.toZModPow 2 (p : ℤ_[p]) = 0 := add_left_cancel
    (hp_mod_p2.trans (add_zero (1 : ZMod (p ^ 2))).symm)
  have hdvd : p ^ 2 ∣ p := by
    rw [← PadicInt.pow_p_dvd_natCast_iff]
    exact (PadicInt.toZModPow_eq_zero_iff_dvd 2 (p : ℤ_[p])).mp hp0
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp_pos hdvd
  nlinarith

/-- **Sharpness 1b (dropping `Nat.Coprime p n` at `n = p`)**: for every prime `p`,
`ℤ_[p]ˣ / (ℤ_[p]ˣ)^p` is non-trivial whereas `𝔽_pˣ / (𝔽_pˣ)^p` is trivial (`Nat.card = 1`),
so `k1ModPowMap PadicInt.toZMod p` is NOT bijective. -/
theorem not_bijective_k1ModPowMap_padicInt_self (p : ℕ) [Fact p.Prime] :
    Nontrivial (k1ModPow ℤ_[p] p) ∧
      Nat.card (k1ModPow (ZMod p) p) = 1 ∧
      ¬ Function.Bijective (k1ModPowMap (PadicInt.toZMod (p := p)) p) := by
  have hc_zmod : Nat.card (k1ModPow (ZMod p) p) = 1 := by
    rw [natCard_k1ModPow_zmod]
    have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hcop : Nat.Coprime p (p - 1) := by
      have h1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [Nat.coprime_self_add_left]
      exact Nat.coprime_one_left (p - 1)
    exact hcop.gcd_eq_one
  have hnt : Nontrivial (k1ModPow ℤ_[p] p) := by
    refine ⟨⟨mkK1ModPow ℤ_[p] p (Additive.ofMul (padicOneAddPUnit p)), 0, fun h0 ↦ ?_⟩⟩
    obtain ⟨v, hv⟩ := (mkK1ModPow_eq_zero_iff ℤ_[p] p _).mp h0
    exact one_add_p_notMem_unitPow_padicInt p ⟨v, hv⟩
  refine ⟨hnt, hc_zmod, fun hbij ↦ ?_⟩
  have huniq := Nat.card_eq_one_iff_unique.mp hc_zmod
  have hsub_cod : Subsingleton (k1ModPow (ZMod p) p) := huniq.1
  have hsub_dom : Subsingleton (k1ModPow ℤ_[p] p) :=
    Function.Injective.subsingleton hbij.1
  exact false_of_nontrivial_of_subsingleton (k1ModPow ℤ_[p] p)

/-- Trivial discrete valuation `v ≡ 1` on a field `K` (whose valuation ring is `K` itself). -/
@[expose]
def trivialFieldVal (K : Type*) [Field K] : Kˣ →* Multiplicative ℤ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

/-- **Sharpness 2 (dropping surjectivity of `v : Kˣ →* Multiplicative ℤ`)**: for the trivial
valuation `v = 1`, `valModHom (trivialFieldVal K) n` is NOT surjective for `2 ≤ n`, and at
`K = ZMod 7, n = 3` the formula `|Kˣ / (Kˣ)^n| = n · |Rˣ / (Rˣ)^n|` fails (`3 ≠ 9`). -/
theorem not_surjective_valModHom_trivialFieldVal (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    ¬ Function.Surjective (valModHom (trivialFieldVal K) n) ∧
      Nat.card (k1ModPow (ZMod 7) 3) ≠ 3 * Nat.card (k1ModPow (ZMod 7) 3) := by
  refine ⟨fun hsurj ↦ ?_, ?_⟩
  · have : Fact (1 < n) := ⟨by omega⟩
    obtain ⟨q, hq⟩ := hsurj (1 : ZMod n)
    obtain ⟨xAdd, rfl⟩ := mkK1ModPow_surjective K n q
    rw [← ofMul_toMul xAdd, valModHom_mk] at hq
    have hv1 : trivialFieldVal K (Additive.toMul xAdd) = 1 := rfl
    rw [hv1, toAdd_one, Int.cast_zero] at hq
    exact zero_ne_one hq
  · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    rw [natCard_k1ModPow_zmod 7 3]
    norm_num

/-- Prime ideal `(7) ≤ ℤ` as an explicit carrier for the uncompleted localization `ℤ_(7)`. -/
@[expose]
def sevenPrimeIdealInt : Ideal ℤ :=
  Ideal.span {(7 : ℤ)}

instance instIsPrimeSevenPrimeIdealInt : sevenPrimeIdealInt.IsPrime := by
  rw [sevenPrimeIdealInt, Ideal.span_singleton_prime (by norm_num)]
  exact Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 7)

/-- In the uncompleted localization `ℤ_(7)`, `3` is invertible (`7 ∤ 3`). -/
theorem isUnit_three_localization_seven :
    IsUnit (3 : Localization.AtPrime sevenPrimeIdealInt) := by
  have hnot : (3 : ℤ) ∉ sevenPrimeIdealInt := by
    rw [sevenPrimeIdealInt, Ideal.mem_span_singleton]
    omega
  simpa only [map_ofNat] using
    IsLocalization.map_units (Localization.AtPrime sevenPrimeIdealInt)
      (⟨(3 : ℤ), hnot⟩ : sevenPrimeIdealInt.primeCompl)

/-- **Sharpness 3 (dropping Henselian completeness on `ℤ_(7)` at `n = 3`)**: although `3` is a
unit in the discrete valuation ring `ℤ_(7)` and `|μ_3(𝔽_7)| = 3`, one has `|μ_3(ℤ_(7))| = 1`,
so `TauCeti.rootsOfUnityResidue 3` is NOT bijective on `ℤ_(7)`. -/
theorem not_bijective_rootsOfUnityResidue_localization_seven_three :
    Nat.card (rootsOfUnity 3 (Localization.AtPrime sevenPrimeIdealInt)) = 1 ∧
      ¬ Function.Bijective
        (TauCeti.rootsOfUnityResidue (R := Localization.AtPrime sevenPrimeIdealInt) 3) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let R7 := Localization.AtPrime sevenPrimeIdealInt
  let toRat : R7 →+* ℚ := IsLocalization.lift (M := sevenPrimeIdealInt.primeCompl)
    (g := algebraMap ℤ ℚ) (fun y ↦ by
      have hy0 : (y.1 : ℤ) ≠ 0 := by
        intro h0
        apply y.2
        rw [h0]
        exact sevenPrimeIdealInt.zero_mem
      exact IsUnit.mk0 ((y.1 : ℤ) : ℚ) (Int.cast_ne_zero.mpr hy0))
  have htoRat_inj : Function.Injective toRat := by
    rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj sevenPrimeIdealInt.primeCompl x
    have hmap : toRat (x * algebraMap ℤ R7 s) = toRat (algebraMap ℤ R7 a) := congrArg toRat hs
    rw [map_mul, RingHom.mem_ker.mp hx, zero_mul, IsLocalization.lift_eq] at hmap
    have ha0 : (a : ℚ) = 0 := by
      simpa only [eq_intCast] using hmap.symm
    have ha_int : a = 0 := Int.cast_eq_zero.mp ha0
    have hs_unit : IsUnit (algebraMap ℤ R7 s) :=
      IsLocalization.map_units R7 s
    rw [ha_int, map_zero] at hs
    exact hs_unit.mul_left_eq_zero.mp hs
  have hsub_mu : Subsingleton (rootsOfUnity 3 R7) := by
    refine ⟨fun ζ₁ ζ₂ ↦ ?_⟩
    have h1 : ∀ ζ : rootsOfUnity 3 R7, ζ = 1 := by
      intro ζ
      have hpowQ : (toRat ((ζ : R7ˣ) : R7)) ^ 3 = 1 := by
        rw [← map_pow]
        have hζ3 : ((ζ : R7ˣ) : R7) ^ 3 = 1 := (mem_rootsOfUnity' 3 _).mp ζ.2
        rw [hζ3, map_one]
      have hq1 : toRat ((ζ : R7ˣ) : R7) = 1 := by
        nlinarith [sq_nonneg (toRat ((ζ : R7ˣ) : R7) - 1),
          sq_nonneg (toRat ((ζ : R7ˣ) : R7) + (1 / 2 : ℚ))]
      apply Subtype.ext
      apply Units.ext
      exact htoRat_inj (hq1.trans (map_one toRat).symm)
    exact (h1 ζ₁).trans (h1 ζ₂).symm
  have hc1 : Nat.card (rootsOfUnity 3 R7) = 1 := Nat.card_unique
  refine ⟨hc1, fun hbij ↦ ?_⟩
  let toF7 : R7 →+* ZMod 7 := IsLocalization.lift (M := sevenPrimeIdealInt.primeCompl)
    (g := Int.castRingHom (ZMod 7)) (fun y ↦ by
      have hne0 : (y.1 : ZMod 7) ≠ 0 := by
        intro h0
        apply y.2
        change y.1 ∈ Ideal.span {(7 : ℤ)}
        rw [Ideal.mem_span_singleton]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd y.1 7).mp h0
      exact IsUnit.mk0 (y.1 : ZMod 7) hne0)
  have htoF7_surj : Function.Surjective toF7 := fun z ↦
    ⟨algebraMap ℤ R7 z.val, by
      rw [IsLocalization.lift_eq]
      simp only [Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  have hker_max : RingHom.ker toF7 = maximalIdeal R7 :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective toF7 htoF7_surj)
  let resEquiv : ResidueField R7 ≃+* ZMod 7 :=
    (Ideal.quotEquivOfEq hker_max.symm).trans (RingHom.quotientKerEquivOfSurjective htoF7_surj)
  have hc_res : Nat.card (rootsOfUnity 3 (ResidueField R7)) = 3 := by
    rw [Nat.card_congr (rootsOfUnityEquivOfRingEquiv resEquiv 3).toEquiv,
      natCard_rootsOfUnity_zmod 7 3]
    norm_num
  have heq := Nat.card_congr (Equiv.ofBijective _ hbij)
  rw [hc1, hc_res] at heq
  omega

end SharpnessCounterexamples

end PaperLib.NumberTheory.Iwasawa.SuslinTorsionRigidity.LocalFieldTorsion
