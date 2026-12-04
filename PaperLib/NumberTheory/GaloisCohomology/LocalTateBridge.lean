/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Perfect
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.TrivialZMod
public import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem

/-!
# Pontryagin Local Tate Duality and the `p`-adic Euler--Poincaré Bridge

This module bridges local Galois cohomology with `ZMod n` coefficients (`TauCeti.ClassFieldTheory`)
to Pontryagin character modules `CharacterModule H = (H →+ AddCircle (1 : ℚ))` and global
finite-place Euler--Poincaré product formulas required by global arithmetic duality theorems:
* `range_toRatAddCircle`, `zmodHomAddEquivCharacterModule`, `zmodModuleHomAddEquivCharacterModule`:
  for `n ≠ 0` and any abelian group `H` killed by `n`, `(H →+ ZMod n) ≃+ CharacterModule H`.
* `localTateCharPairing`, `localTateCharAddEquiv`, `localTateCharFlipAddEquiv`,
  `localTateCharMixedAddEquiv`, `localTateCharMixedFlipAddEquiv`, and
  `natCard_continuousCohomology_tateDual`: Pontryagin local Tate duality in degrees `i + j = 2`.
* `localEulerPoincareRatio`, `localEulerPoincareRatio_eq`,
  `localEulerPoincareRatio_eq_one_of_coprime`, `prod_local_padic_factors_eq_inv_pow`, and
  `prod_localEulerPoincareRatio_eq_inv_natCard_pow`.
* `padicTrivialRep`, `padicTrivialPontryaginEquiv`, `padicMuNPontryaginEquiv`, and sharpness
  `localEulerPoincareRatio_padicTrivialRep_self_ne_one` contrasted with
  `localEulerPoincareRatio_padicTrivialRep_of_prime_ne`.

## References

* J. S. Milne (2006), *Arithmetic Duality Theorems*, 2nd ed., BookSurge, Ch. I §2 and §4--§5.
* J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der mathematischen Wissenschaften 323, Springer, Ch. VII §2--§3 and Ch. VIII §6--§7.
-/

public section

namespace PaperLib.GaloisCohomology.LocalTateBridge

open CategoryTheory TauCeti TauCeti.ClassFieldTheory

/-! ### 1. Torsion Circle Characters and the Pontryagin Dual Bridge -/

/-- Membership in the range of `ZMod.toRatAddCircle n` for `n ≠ 0` is equivalent to being
annihilated by `n` in the rational circle `AddCircle (1 : ℚ)`. -/
theorem mem_range_toRatAddCircle_iff (n : ℕ) [NeZero n] (z : AddCircle (1 : ℚ)) :
    z ∈ Set.range (ZMod.toRatAddCircle n) ↔ n • z = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [← map_nsmul, ZModModule.char_nsmul_eq_zero n a]
    exact map_zero (ZMod.toRatAddCircle n)
  · intro hz
    exact ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero n hz

/-- For any nonzero `n : ℕ`, the set-theoretic range of `ZMod.toRatAddCircle n` is the `n`-torsion
subset `{z : AddCircle (1 : ℚ) | n • z = 0}`. -/
theorem range_toRatAddCircle (n : ℕ) [NeZero n] :
    Set.range (ZMod.toRatAddCircle n) = {z : AddCircle (1 : ℚ) | n • z = 0} := by
  ext z
  exact mem_range_toRatAddCircle_iff n z

/-- Post-composition with `ZMod.toRatAddCircle n` as an additive homomorphism from `ZMod n`-valued
homomorphisms to the Pontryagin `CharacterModule`. -/
@[expose] def zmodHomToCharacterModule (n : ℕ) {H : Type*} [AddCommGroup H] :
    (H →+ ZMod n) →+ CharacterModule H where
  toFun φ := (ZMod.toRatAddCircle n).comp φ
  map_zero' := by
    ext x
    exact map_zero (ZMod.toRatAddCircle n)
  map_add' φ ψ := by
    ext x
    exact map_add (ZMod.toRatAddCircle n) (φ x) (ψ x)

/-- Forward evaluation of `zmodHomToCharacterModule`. -/
@[simp]
theorem zmodHomToCharacterModule_apply (n : ℕ) {H : Type*} [AddCommGroup H]
    (φ : H →+ ZMod n) (x : H) :
    zmodHomToCharacterModule n φ x = ZMod.toRatAddCircle n (φ x) :=
  rfl

/-- For `n ≠ 0`, post-composition with `ZMod.toRatAddCircle n` is injective on `H →+ ZMod n`. -/
theorem zmodHomToCharacterModule_injective (n : ℕ) [NeZero n] {H : Type*} [AddCommGroup H] :
    Function.Injective (zmodHomToCharacterModule n (H := H)) := by
  intro φ ψ h
  ext x
  apply ZMod.toRatAddCircle_injective n
  exact DFunLike.congr_fun h x

/-- For `n ≠ 0` and any `AddCommGroup H` killed by `n`, post-composition with
`ZMod.toRatAddCircle n` is bijective onto `CharacterModule H`. -/
theorem zmodHomToCharacterModule_bijective (n : ℕ) [NeZero n] {H : Type*} [AddCommGroup H]
    (hnH : ∀ x : H, n • x = 0) :
    Function.Bijective (zmodHomToCharacterModule n (H := H)) := by
  refine ⟨zmodHomToCharacterModule_injective n, ?_⟩
  intro χ
  have hex : ∀ x : H, ∃ a : ZMod n, ZMod.toRatAddCircle n a = χ x := by
    intro x
    apply ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero n
    rw [← map_nsmul, hnH x]
    exact map_zero χ
  let f : H → ZMod n := fun x => Classical.choose (hex x)
  have hf : ∀ x : H, ZMod.toRatAddCircle n (f x) = χ x :=
    fun x => Classical.choose_spec (hex x)
  let φ : H →+ ZMod n :=
    { toFun := f
      map_zero' := by
        apply ZMod.toRatAddCircle_injective n
        rw [hf 0, map_zero, map_zero]
      map_add' := fun x y => by
        apply ZMod.toRatAddCircle_injective n
        rw [hf (x + y), map_add, map_add, hf x, hf y] }
  refine ⟨φ, ?_⟩
  ext x
  exact hf x

/-- For any `AddCommGroup H` annihilated by `n ≠ 0`, post-composing with `ZMod.toRatAddCircle n`
identifies `(H →+ ZMod n)` with the Pontryagin character module `CharacterModule H`. -/
@[expose] noncomputable def zmodHomAddEquivCharacterModule (n : ℕ) [NeZero n] {H : Type*}
    [AddCommGroup H] (hnH : ∀ x : H, n • x = 0) :
    (H →+ ZMod n) ≃+ CharacterModule H :=
  AddEquiv.ofBijective (zmodHomToCharacterModule n)
    (zmodHomToCharacterModule_bijective n hnH)

/-- Forward evaluation of `zmodHomAddEquivCharacterModule`. -/
@[simp]
theorem zmodHomAddEquivCharacterModule_apply (n : ℕ) [NeZero n] {H : Type*}
    [AddCommGroup H] (hnH : ∀ x : H, n • x = 0) (φ : H →+ ZMod n) (x : H) :
    zmodHomAddEquivCharacterModule n hnH φ x = ZMod.toRatAddCircle n (φ x) :=
  rfl

/-- Applying `ZMod.toRatAddCircle n` after the inverse of `zmodHomAddEquivCharacterModule`
recovers the original Pontryagin character. -/
@[simp]
theorem zmodHomAddEquivCharacterModule_symm_toRatAddCircle (n : ℕ) [NeZero n] {H : Type*}
    [AddCommGroup H] (hnH : ∀ x : H, n • x = 0) (χ : CharacterModule H) (x : H) :
    ZMod.toRatAddCircle n ((zmodHomAddEquivCharacterModule n hnH).symm χ x) = χ x := by
  change zmodHomAddEquivCharacterModule n hnH
      ((zmodHomAddEquivCharacterModule n hnH).symm χ) x = χ x
  rw [AddEquiv.apply_symm_apply]

/-- Specialization of `zmodHomAddEquivCharacterModule` to any `ZMod n`-module `H`. -/
@[expose] noncomputable def zmodModuleHomAddEquivCharacterModule (n : ℕ) [NeZero n]
    (H : Type*) [AddCommGroup H] [Module (ZMod n) H] :
    (H →+ ZMod n) ≃+ CharacterModule H :=
  zmodHomAddEquivCharacterModule n (ZModModule.char_nsmul_eq_zero n)

/-- Forward evaluation of `zmodModuleHomAddEquivCharacterModule`. -/
@[simp]
theorem zmodModuleHomAddEquivCharacterModule_apply (n : ℕ) [NeZero n]
    (H : Type*) [AddCommGroup H] [Module (ZMod n) H] (φ : H →+ ZMod n) (x : H) :
    zmodModuleHomAddEquivCharacterModule n H φ x = ZMod.toRatAddCircle n (φ x) :=
  rfl

/-- Every abelian group `H` killed by `n ≠ 0` has the same `Nat.card` as its Pontryagin
`CharacterModule H` (both are `0` if `H` is infinite). -/
theorem natCard_characterModule_of_nsmul_eq_zero (n : ℕ) [NeZero n] {H : Type*}
    [AddCommGroup H] (hnH : ∀ x : H, n • x = 0) :
    Nat.card (CharacterModule H) = Nat.card H := by
  rw [← Nat.card_congr (zmodHomAddEquivCharacterModule n hnH).toEquiv]
  exact TauCeti.natCard_addMonoidHom_zmod hnH

/-- Every `ZMod n`-module (`n ≠ 0`) has the same `Nat.card` as its `CharacterModule`. -/
theorem natCard_characterModule_zmodModule (n : ℕ) [NeZero n]
    (H : Type*) [AddCommGroup H] [Module (ZMod n) H] :
    Nat.card (CharacterModule H) = Nat.card H :=
  natCard_characterModule_of_nsmul_eq_zero n (ZModModule.char_nsmul_eq_zero n)

/-- Pontryagin characters separate points of any abelian group `H` killed by `n ≠ 0`. -/
theorem exists_characterModule_apply_ne_zero (n : ℕ) [NeZero n] {H : Type*}
    [AddCommGroup H] (hnH : ∀ x : H, n • x = 0) {x : H} (hx : x ≠ 0) :
    ∃ χ : CharacterModule H, χ x ≠ 0 := by
  obtain ⟨φ, hφ⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero hnH hx
  refine ⟨zmodHomAddEquivCharacterModule n hnH φ, ?_⟩
  rw [zmodHomAddEquivCharacterModule_apply, ne_eq, ZMod.toRatAddCircle_eq_zero]
  exact hφ

/-- Concrete producer 1 for `zmodModuleHomAddEquivCharacterModule`: the Pontryagin dual of
`ZMod n` itself has cardinality `n`. -/
@[expose] noncomputable def zmodSelfCharacterEquiv (n : ℕ) [NeZero n] :
    (ZMod n →+ ZMod n) ≃+ CharacterModule (ZMod n) :=
  zmodModuleHomAddEquivCharacterModule n (ZMod n)

/-- Concrete producer 2 for `zmodHomAddEquivCharacterModule`: the Pontryagin dual of
`ZMod n × ZMod n` (`n ≠ 0`), together with cardinality formulas for both producers. -/
@[expose] noncomputable def zmodProdCharacterEquiv (n : ℕ) [NeZero n] :
    (ZMod n × ZMod n →+ ZMod n) ≃+ CharacterModule (ZMod n × ZMod n) :=
  zmodHomAddEquivCharacterModule n (ZModModule.char_nsmul_eq_zero n)

/-- Cardinalities of the concrete character modules of `ZMod n` and `ZMod n × ZMod n`. -/
theorem natCard_characterModule_zmod_producers (n : ℕ) [NeZero n] :
    Nat.card (CharacterModule (ZMod n)) = n ∧
      Nat.card (CharacterModule (ZMod n × ZMod n)) = n * n := by
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_congr (zmodSelfCharacterEquiv n).toEquiv]
    rw [TauCeti.natCard_addMonoidHom_zmod (ZModModule.char_nsmul_eq_zero n)]
    exact Nat.card_zmod n
  · rw [← Nat.card_congr (zmodProdCharacterEquiv n).toEquiv]
    rw [TauCeti.natCard_addMonoidHom_zmod (ZModModule.char_nsmul_eq_zero n)]
    rw [Nat.card_prod, Nat.card_zmod]

/-! ### 2. Pontryagin-Valued Local Tate Duality -/

section Pairing

variable {n : ℕ} {F : Type} [Field F]

/-- The Pontryagin-valued local Tate duality pairing
`Hⁱ(G_F, A') →+ Hʲ(G_F, A) →+ AddCircle (1 : ℚ)` in complementary degrees `i + j = 2`,
obtained by composing `tateDualityPairing` with `ZMod.toRatAddCircle n`. -/
@[expose] noncomputable def localTateCharPairing (A : GalRep n F) [DiscreteTopology A.V]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2) :
    continuousCohomology i (tateDual A) →+
      continuousCohomology j A →+ AddCircle (1 : ℚ) where
  toFun x := (ZMod.toRatAddCircle n).comp
    { toFun := fun y => tateDualityPairing A tr i j hij x y
      map_zero' := tateDualityPairing_zero_right A tr i j hij x
      map_add' := tateDualityPairing_add_right A tr i j hij x }
  map_zero' := by
    ext y
    simp [tateDualityPairing_zero_left]
  map_add' x x' := by
    ext y
    simp [tateDualityPairing_add_left]

/-- Evaluation of `localTateCharPairing` applies `ZMod.toRatAddCircle n` to
`tateDualityPairing`. -/
@[simp]
theorem localTateCharPairing_apply (A : GalRep n F) [DiscreteTopology A.V]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2)
    (x : continuousCohomology i (tateDual A))
    (y : continuousCohomology j A) :
    localTateCharPairing A tr i j hij x y =
      ZMod.toRatAddCircle n (tateDualityPairing A tr i j hij x y) :=
  rfl

/-- Contravariant/covariant naturality of `localTateCharPairing` along a morphism `f : A ⟶ B`
of discrete Galois representations: `⟨f* x, y⟩ = ⟨x, f_* y⟩`. -/
theorem localTateCharPairing_tateDualMap {A B : GalRep n F}
    [DiscreteTopology A.V] [DiscreteTopology B.V] (f : A ⟶ B)
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2)
    (x : continuousCohomology i (tateDual B))
    (y : continuousCohomology j A) :
    localTateCharPairing A tr i j hij
        ((ContinuousCohomology.coeffMap (tateDualMap f) i).hom x) y =
      localTateCharPairing B tr i j hij x
        ((ContinuousCohomology.coeffMap f j).hom y) := by
  simp only [localTateCharPairing_apply]
  exact congrArg (ZMod.toRatAddCircle n) (tateDualityPairing_tateDualMap f tr i j hij x y)

/-- Over a nonarchimedean local field `F` with `hn : IsUnit (n : F)`, evaluating
`localTateCharPairing` with the normalized Kummer--Brauer trace `h2MuEquivZMod F hn` computes
Hasse's local Brauer invariant `invMap F` of the evaluation cup product. -/
theorem localTateCharPairing_h2MuEquivZMod_eq_invMap [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V]
    (i j : ℕ) (hij : i + j = 2)
    (x : continuousCohomology i (tateDual A))
    (y : continuousCohomology j A) :
    localTateCharPairing A (h2MuEquivZMod F hn) i j hij x y =
      invMap F (h2MuToBr n F (hij ▸ TopPairing.cup (tateEvaluationPairing A) i j x y)) := by
  rw [localTateCharPairing_apply, tateDualityPairing_def, toRatAddCircle_h2MuEquivZMod]

end Pairing

section LocalDualityIsUnit

variable {n : ℕ} {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Curried `ZMod n`-valued local Tate duality equivalence
`Hⁱ(G_F, A') ≃+ (Hʲ(G_F, A) →+ ZMod n)` when `n` is invertible in `F`. -/
@[expose] noncomputable def localTateZModAddEquiv (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2) :
    continuousCohomology i (tateDual A) ≃+
      (continuousCohomology j A →+ ZMod n) := by
  let Φ : continuousCohomology i (tateDual A) →+ continuousCohomology j A →+ ZMod n :=
    { toFun := fun x =>
        { toFun := fun y => tateDualityPairing A tr i j hij x y
          map_zero' := tateDualityPairing_zero_right A tr i j hij x
          map_add' := tateDualityPairing_add_right A tr i j hij x }
      map_zero' := AddMonoidHom.ext fun y => tateDualityPairing_zero_left A tr i j hij y
      map_add' := fun x x' =>
        AddMonoidHom.ext fun y => tateDualityPairing_add_left A tr i j hij x x' y }
  have hperf := tateDualityPairing_perfect hn A tr i j hij
  refine AddEquiv.ofBijective Φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hperf.1 x
    intro y
    exact DFunLike.congr_fun hx y
  · intro φ
    obtain ⟨x, hx⟩ := hperf.2 φ
    exact ⟨x, AddMonoidHom.ext hx⟩

/-- Flipped `ZMod n`-valued local Tate duality equivalence
`Hʲ(G_F, A) ≃+ (Hⁱ(G_F, A') →+ ZMod n)` when `n` is invertible in `F`. -/
@[expose] noncomputable def localTateZModFlipAddEquiv (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2) :
    continuousCohomology j A ≃+
      (continuousCohomology i (tateDual A) →+ ZMod n) := by
  let Ψ : continuousCohomology j A →+ continuousCohomology i (tateDual A) →+ ZMod n :=
    { toFun := fun y =>
        { toFun := fun x => tateDualityPairing A tr i j hij x y
          map_zero' := tateDualityPairing_zero_left A tr i j hij y
          map_add' := fun x x' => tateDualityPairing_add_left A tr i j hij x x' y }
      map_zero' := AddMonoidHom.ext fun x => tateDualityPairing_zero_right A tr i j hij x
      map_add' := fun y y' =>
        AddMonoidHom.ext fun x => tateDualityPairing_add_right A tr i j hij x y y' }
  have hflip := tateDualityPairing_flip_perfect hn A tr i j hij
  refine AddEquiv.ofBijective Ψ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    apply hflip.1 y
    intro x
    exact DFunLike.congr_fun hy x
  · intro ψ
    obtain ⟨y, hy⟩ := hflip.2 ψ
    exact ⟨y, AddMonoidHom.ext hy⟩

/-- **Pontryagin local Tate duality (left adjoint)**: for `n` invertible in `F` and `i + j = 2`,
`localTateCharPairing` identifies `Hⁱ(G_F, A')` with `CharacterModule (Hʲ(G_F, A))`. -/
@[expose] noncomputable def localTateCharAddEquiv (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2) :
    continuousCohomology i (tateDual A) ≃+
      CharacterModule (continuousCohomology j A) := by
  have : NeZero n := NeZero.of_neZero_natCast F (h := ⟨hn.ne_zero⟩)
  exact (localTateZModAddEquiv hn A tr i j hij).trans
    (zmodModuleHomAddEquivCharacterModule n (continuousCohomology j A))

/-- Forward evaluation of `localTateCharAddEquiv` agrees with `localTateCharPairing`. -/
@[simp]
theorem localTateCharAddEquiv_apply (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2)
    (x : continuousCohomology i (tateDual A))
    (y : continuousCohomology j A) :
    localTateCharAddEquiv hn A tr i j hij x y = localTateCharPairing A tr i j hij x y :=
  rfl

/-- **Pontryagin local Tate duality (right adjoint)**: for `n` invertible in `F` and `i + j = 2`,
flipped `localTateCharPairing` identifies `Hʲ(G_F, A)` with `CharacterModule (Hⁱ(G_F, A'))`. -/
@[expose] noncomputable def localTateCharFlipAddEquiv (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2) :
    continuousCohomology j A ≃+
      CharacterModule (continuousCohomology i (tateDual A)) := by
  have : NeZero n := NeZero.of_neZero_natCast F (h := ⟨hn.ne_zero⟩)
  exact (localTateZModFlipAddEquiv hn A tr i j hij).trans
    (zmodModuleHomAddEquivCharacterModule n (continuousCohomology i (tateDual A)))

/-- Forward evaluation of `localTateCharFlipAddEquiv` agrees with `localTateCharPairing`. -/
@[simp]
theorem localTateCharFlipAddEquiv_apply (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2)
    (y : continuousCohomology j A)
    (x : continuousCohomology i (tateDual A)) :
    localTateCharFlipAddEquiv hn A tr i j hij y x = localTateCharPairing A tr i j hij x y :=
  rfl

/-- Left point-separation for `localTateCharPairing` when `IsUnit (n : F)`. -/
theorem localTateCharPairing_eq_zero_left (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2)
    (x : continuousCohomology i (tateDual A)) :
    (∀ y : continuousCohomology j A, localTateCharPairing A tr i j hij x y = 0) ↔ x = 0 := by
  constructor
  · intro hx
    apply (localTateCharAddEquiv hn A tr i j hij).injective
    ext y
    rw [localTateCharAddEquiv_apply, hx y, map_zero]
    rfl
  · rintro rfl y
    simp

/-- Right point-separation for `localTateCharPairing` when `IsUnit (n : F)`. -/
theorem localTateCharPairing_eq_zero_right (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2)
    (y : continuousCohomology j A) :
    (∀ x : continuousCohomology i (tateDual A),
      localTateCharPairing A tr i j hij x y = 0) ↔ y = 0 := by
  constructor
  · intro hy
    apply (localTateCharFlipAddEquiv hn A tr i j hij).injective
    ext x
    rw [localTateCharFlipAddEquiv_apply, hy x, map_zero]
    rfl
  · rintro rfl x
    simp

/-- **Complementary cohomology cardinalities**: for `IsUnit (n : F)` and any `i + j = 2`
(covering `(0, 2)`, `(1, 1)`, and `(2, 0)`), `#Hⁱ(G_F, A') = #Hʲ(G_F, A)`. -/
theorem natCard_continuousCohomology_tateDual (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (i j : ℕ) (hij : i + j = 2) :
    Nat.card (continuousCohomology i (tateDual A)) =
      Nat.card (continuousCohomology j A) := by
  have : NeZero n := NeZero.of_neZero_natCast F (h := ⟨hn.ne_zero⟩)
  let tr := h2MuEquivZMod F hn
  rw [Nat.card_congr (localTateCharAddEquiv hn A tr i j hij).toEquiv]
  exact natCard_characterModule_zmodModule n (continuousCohomology j A)

/-- Self-dual middle-degree cardinality equality `#H¹(G_F, A') = #H¹(G_F, A)`. -/
theorem natCard_continuousCohomology_one_tateDual (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)] :
    Nat.card (continuousCohomology 1 (tateDual A)) =
      Nat.card (continuousCohomology 1 A) :=
  natCard_continuousCohomology_tateDual hn A 1 1 rfl

end LocalDualityIsUnit

/-! ### 2b. Unconditional Mixed-Characteristic Pontryagin Local Tate Duality -/

/-- Every nonzero integer `n : ℕ` is a unit in a finite `p`-adic extension `F / ℚ_[p]`,
even when `p ∣ n`. -/
theorem isUnit_natCast_of_finitePadicExtension (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]
    (n : ℕ) [NeZero n] :
    IsUnit (n : F) := by
  have := FinitePadicExtension.charZero F p
  exact (Nat.cast_ne_zero.mpr (NeZero.ne n)).isUnit

/-- **Unconditional mixed-characteristic Pontryagin local Tate duality (left adjoint)**: over a
finite compatible extension `F / ℚ_[p]`, `localTateCharPairing` identifies `Hⁱ(G_F, A')` with
`CharacterModule (Hʲ(G_F, A))` for EVERY `n ≠ 0` (no `IsUnit (n : F)` hypothesis required). -/
@[expose] noncomputable def localTateCharMixedAddEquiv (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]
    (n : ℕ) [NeZero n] (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2) :
    continuousCohomology i (tateDual A) ≃+
      CharacterModule (continuousCohomology j A) :=
  localTateCharAddEquiv (isUnit_natCast_of_finitePadicExtension p F n) A tr i j hij

/-- Evaluation of `localTateCharMixedAddEquiv`. -/
@[simp]
theorem localTateCharMixedAddEquiv_apply (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]
    (n : ℕ) [NeZero n] (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2)
    (x : continuousCohomology i (tateDual A))
    (y : continuousCohomology j A) :
    localTateCharMixedAddEquiv p F n A tr i j hij x y =
      localTateCharPairing A tr i j hij x y :=
  rfl

/-- **Unconditional mixed-characteristic Pontryagin local Tate duality (right adjoint)**: over a
finite compatible extension `F / ℚ_[p]`, flipped `localTateCharPairing` identifies `Hʲ(G_F, A)`
with `CharacterModule (Hⁱ(G_F, A'))` for EVERY `n ≠ 0`. -/
@[expose] noncomputable def localTateCharMixedFlipAddEquiv (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]
    (n : ℕ) [NeZero n] (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2) :
    continuousCohomology j A ≃+
      CharacterModule (continuousCohomology i (tateDual A)) :=
  localTateCharFlipAddEquiv (isUnit_natCast_of_finitePadicExtension p F n) A tr i j hij

/-- Evaluation of `localTateCharMixedFlipAddEquiv`. -/
@[simp]
theorem localTateCharMixedFlipAddEquiv_apply (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]
    (n : ℕ) [NeZero n] (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2)
    (y : continuousCohomology j A)
    (x : continuousCohomology i (tateDual A)) :
    localTateCharMixedFlipAddEquiv p F n A tr i j hij y x =
      localTateCharPairing A tr i j hij x y :=
  rfl

/-- Unconditional left point-separation in mixed characteristic `FinitePadicExtension F p`. -/
theorem localTateCharPairing_eq_zero_left_mixed (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]
    (n : ℕ) [NeZero n] (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2)
    (x : continuousCohomology i (tateDual A)) :
    (∀ y : continuousCohomology j A, localTateCharPairing A tr i j hij x y = 0) ↔ x = 0 :=
  localTateCharPairing_eq_zero_left (isUnit_natCast_of_finitePadicExtension p F n) A tr i j hij x

/-- Unconditional right point-separation in mixed characteristic `FinitePadicExtension F p`. -/
theorem localTateCharPairing_eq_zero_right_mixed (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]
    (n : ℕ) [NeZero n] (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (i j : ℕ) (hij : i + j = 2)
    (y : continuousCohomology j A) :
    (∀ x : continuousCohomology i (tateDual A),
      localTateCharPairing A tr i j hij x y = 0) ↔ y = 0 :=
  localTateCharPairing_eq_zero_right (isUnit_natCast_of_finitePadicExtension p F n) A tr i j hij y

/-- Unconditional complementary cohomology cardinality equality `#Hⁱ(G_F, A') = #Hʲ(G_F, A)`
in mixed characteristic `FinitePadicExtension F p` for all `n ≠ 0` and `i + j = 2`. -/
theorem natCard_continuousCohomology_tateDual_mixed (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]
    (n : ℕ) [NeZero n] (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (i j : ℕ) (hij : i + j = 2) :
    Nat.card (continuousCohomology i (tateDual A)) =
      Nat.card (continuousCohomology j A) :=
  natCard_continuousCohomology_tateDual
    (isUnit_natCast_of_finitePadicExtension p F n) A i j hij

/-! ### 3. Local Euler--Poincaré Ratio, Coprime Triviality, & Global Finite-Place Product -/

/-- The rational local Euler--Poincaré ratio
`(#H⁰(G_F, A) · #H²(G_F, A)) / #H¹(G_F, A) ∈ ℚ` of a Galois representation `A`. -/
@[expose] noncomputable def localEulerPoincareRatio {F : Type} [Field F] {n : ℕ}
    (A : GalRep n F) : ℚ :=
  ((Nat.card (continuousCohomology 0 A) *
    Nat.card (continuousCohomology 2 A) : ℕ) : ℚ) /
    (Nat.card (continuousCohomology 1 A) : ℚ)

/-- Compatibility between `localEulerPoincareRatio` and `TauCeti.ClassFieldTheory`'s
positive-unit `localEulerCharacteristic`, together with strict positivity. -/
theorem localEulerPoincareRatio_eq_localEulerCharacteristic
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    (A : GalRep n F) [Finite A.V] [Fact (IsSmoothDiscrete (ZMod n) A)] :
    localEulerPoincareRatio A = ((localEulerCharacteristic hn A).1 : ℚ) ∧
      0 < localEulerPoincareRatio A := by
  have heq : localEulerPoincareRatio A = ((localEulerCharacteristic hn A).1 : ℚ) := by
    simp [localEulerPoincareRatio, Nat.cast_mul]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (localEulerCharacteristic hn A).2

/-- **Tate-dual invariance of `localEulerPoincareRatio`**: over any nonarchimedean local field `F`
with `IsUnit (n : F)`, `localEulerPoincareRatio (tateDual A) = localEulerPoincareRatio A`. -/
theorem localEulerPoincareRatio_tateDual
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : IsUnit (n : F))
    (A : GalRep n F) [DiscreteTopology A.V] [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)] :
    localEulerPoincareRatio (tateDual A) = localEulerPoincareRatio A := by
  simp only [localEulerPoincareRatio]
  rw [natCard_continuousCohomology_tateDual hn A 0 2 rfl]
  rw [natCard_continuousCohomology_tateDual hn A 2 0 rfl]
  rw [natCard_continuousCohomology_one_tateDual hn A]
  rw [mul_comm]

/-- **`p`-adic valuation formula for the local Euler--Poincaré ratio**: over a finite compatible
extension `F / ℚ_[p]` (`FinitePadicExtension F p`), for any `n ≠ 0` and finite smooth discrete
`A : GalRep n F`,
`localEulerPoincareRatio A = ((p ^ (Module.finrank ℚ_[p] F * padicValNat p #A) : ℕ) : ℚ)⁻¹`. -/
theorem localEulerPoincareRatio_eq (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]
    (n : ℕ) [NeZero n] (A : GalRep n F) [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)] :
    localEulerPoincareRatio A =
      ((p ^ (Module.finrank ℚ_[p] F * padicValNat p (Nat.card A.V)) : ℕ) : ℚ)⁻¹ := by
  have hchar := FinitePadicExtension.charZero F p
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h0 : Finite (continuousCohomology 0 A) := finite_H hnF A Fact.out (by omega)
  have h2 : Finite (continuousCohomology 2 A) := finite_H hnF A Fact.out (by omega)
  have h0_pos : 0 < Nat.card (continuousCohomology 0 A) := Nat.card_pos
  have h2_pos : 0 < Nat.card (continuousCohomology 2 A) := Nat.card_pos
  have hnum_ne :
      ((Nat.card (continuousCohomology 0 A) *
        Nat.card (continuousCohomology 2 A) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero h0_pos.ne' h2_pos.ne')
  have hec := eulerCharacteristic_mixed p F n (NeZero.ne n) A inferInstance
  rw [localEulerPoincareRatio, hec]
  rw [Nat.cast_mul (Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A))
    (p ^ (Module.finrank ℚ_[p] F * padicValNat p (Nat.card A.V)))]
  rw [div_mul_eq_div_div, div_self hnum_ne, one_div]

/-- **Prime-to-`p` cardinality balance**: when `Nat.Coprime p (Nat.card A.V)`,
`#H¹(G_F, A) = #H⁰(G_F, A) * #H²(G_F, A)`. -/
theorem natCard_continuousCohomology_one_eq_mul_of_coprime (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]
    (n : ℕ) [NeZero n] (A : GalRep n F) [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (hcop : Nat.Coprime p (Nat.card A.V)) :
    Nat.card (continuousCohomology 1 A) =
      Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) := by
  have hp : p.Prime := Fact.out
  have hndvd : ¬ p ∣ Nat.card A.V := (hp.coprime_iff_not_dvd).mp hcop
  have hval : padicValNat p (Nat.card A.V) = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hndvd
  have hec := eulerCharacteristic_mixed p F n (NeZero.ne n) A inferInstance
  rw [hval, mul_zero, pow_zero, mul_one] at hec
  exact hec

/-- **Prime-to-`p` vanishing exponent**: when `Nat.Coprime p (Nat.card A.V)`,
`localEulerPoincareRatio A = 1`. -/
theorem localEulerPoincareRatio_eq_one_of_coprime (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]
    (n : ℕ) [NeZero n] (A : GalRep n F) [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (hcop : Nat.Coprime p (Nat.card A.V)) :
    localEulerPoincareRatio A = 1 := by
  have hp : p.Prime := Fact.out
  have hndvd : ¬ p ∣ Nat.card A.V := (hp.coprime_iff_not_dvd).mp hcop
  have hval : padicValNat p (Nat.card A.V) = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hndvd
  rw [localEulerPoincareRatio_eq p F n A, hval, mul_zero, pow_zero, Nat.cast_one, inv_one]

/-- Prime-power factorization identity in terms of `padicValNat`: for every `m > 0`,
`∏ p ∈ m.primeFactors, p ^ padicValNat p m = m`. -/
theorem prod_primeFactors_pow_padicValNat {m : ℕ} (hm : 0 < m) :
    ∏ p ∈ m.primeFactors, p ^ padicValNat p m = m := by
  have hcongr :
      ∏ p ∈ m.primeFactors, p ^ padicValNat p m =
        ∏ p ∈ m.factorization.support, p ^ (m.factorization p) := by
    rw [Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.padicValNat_def, ← Nat.factorization_def m hprime]
  rw [hcongr]
  exact Nat.prod_factorization_pow_eq_self hm.ne'

/-- Natural-number form of the global finite-place product: if for each `p ∈ m.primeFactors`
the local degrees `deg p v` over `v ∈ S p` sum to `d`, then
`∏ p ∈ m.primeFactors, ∏ v ∈ S p, p ^ (deg p v * padicValNat p m) = m ^ d`. -/
theorem prod_local_padic_factors_nat_eq_pow {m : ℕ} (hm : 0 < m) (d : ℕ)
    {ι : ℕ → Type*} (S : ∀ p, Finset (ι p)) (deg : ∀ p, ι p → ℕ)
    (hdeg : ∀ p ∈ m.primeFactors, ∑ v ∈ S p, deg p v = d) :
    ∏ p ∈ m.primeFactors, ∏ v ∈ S p, p ^ (deg p v * padicValNat p m) = m ^ d := by
  have hinner :
      ∀ p ∈ m.primeFactors,
        ∏ v ∈ S p, p ^ (deg p v * padicValNat p m) = (p ^ padicValNat p m) ^ d := by
    intro p hp
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, hdeg p hp]
    rw [mul_comm d (padicValNat p m), pow_mul]
  rw [Finset.prod_congr rfl hinner, Finset.prod_pow, prod_primeFactors_pow_padicValNat hm]

/-- **Global finite-place product identity**: for any `m > 0` (`m = Nat.card M`) and global
degree `d : ℕ`, if for each prime `p ∈ m.primeFactors` a finite set of places `S p` has local
degrees summing to `d` (`∑ v ∈ S p, deg p v = d`), then the product over `p ∈ m.primeFactors`
and `v ∈ S p` of `((p ^ (deg p v * padicValNat p m) : ℕ) : ℚ)⁻¹` equals `((m ^ d : ℕ) : ℚ)⁻¹`. -/
theorem prod_local_padic_factors_eq_inv_pow {m : ℕ} (hm : 0 < m) (d : ℕ)
    {ι : ℕ → Type*} (S : ∀ p, Finset (ι p)) (deg : ∀ p, ι p → ℕ)
    (hdeg : ∀ p ∈ m.primeFactors, ∑ v ∈ S p, deg p v = d) :
    (∏ p ∈ m.primeFactors, ∏ v ∈ S p,
      ((p ^ (deg p v * padicValNat p m) : ℕ) : ℚ)⁻¹) =
      ((m ^ d : ℕ) : ℚ)⁻¹ := by
  have hstep1 :
      (∏ p ∈ m.primeFactors, ∏ v ∈ S p,
        ((p ^ (deg p v * padicValNat p m) : ℕ) : ℚ)⁻¹) =
        (∏ p ∈ m.primeFactors, ∏ v ∈ S p,
          ((p ^ (deg p v * padicValNat p m) : ℕ) : ℚ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Finset.prod_inv_distrib]
  have hcast :
      (∏ p ∈ m.primeFactors, ∏ v ∈ S p,
        ((p ^ (deg p v * padicValNat p m) : ℕ) : ℚ)) =
        ((∏ p ∈ m.primeFactors, ∏ v ∈ S p, p ^ (deg p v * padicValNat p m) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_prod]
  rw [hstep1, hcast, prod_local_padic_factors_nat_eq_pow hm d S deg hdeg]

/-- **Cohomological global finite-place product**: given a family of `p`-adic local fields
`F p v` above each `p ∈ m.primeFactors` (`m > 0`) whose local degrees `[F p v : ℚ_[p]]` over
`v ∈ S p` sum to `d`, and finite smooth discrete representations `A p v : GalRep n (F p v)`
(`n ≠ 0`) of common carrier cardinality `m`, the product of `localEulerPoincareRatio (A p v)`
across all `p ∈ m.primeFactors` and `v ∈ S p` equals `((m ^ d : ℕ) : ℚ)⁻¹`. -/
theorem prod_localEulerPoincareRatio_eq_inv_natCard_pow {m : ℕ} (hm : 0 < m)
    (d n : ℕ) [NeZero n] {ι : ℕ → Type*} (S : ∀ p, Finset (ι p))
    (F : ∀ p, ι p → Type)
    [∀ p v, Field (F p v)] [∀ p v, ValuativeRel (F p v)]
    [∀ p v, TopologicalSpace (F p v)] [∀ p v, IsNonarchimedeanLocalField (F p v)]
    [∀ p [Fact p.Prime] (v : ι p), FinitePadicExtension (F p v) p]
    (hdeg : ∀ p [Fact p.Prime], p ∈ m.primeFactors →
      ∑ v ∈ S p, Module.finrank ℚ_[p] (F p v) = d)
    (A : ∀ p v, GalRep n (F p v))
    [∀ p v, Finite (A p v).V]
    [∀ p v, Fact (IsSmoothDiscrete (ZMod n) (A p v))]
    (hcard : ∀ p ∈ m.primeFactors, ∀ v ∈ S p, Nat.card (A p v).V = m) :
    (∏ p ∈ m.primeFactors, ∏ v ∈ S p, localEulerPoincareRatio (A p v)) =
      ((m ^ d : ℕ) : ℚ)⁻¹ := by
  let locDeg : ∀ p, ι p → ℕ := fun p v =>
    if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      Module.finrank ℚ_[p] (F p v)
    else 0
  have hlocDeg : ∀ p ∈ m.primeFactors, ∑ v ∈ S p, locDeg p v = d := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    let _ : Fact p.Prime := ⟨hprime⟩
    have hsum : ∑ v ∈ S p, locDeg p v = ∑ v ∈ S p, Module.finrank ℚ_[p] (F p v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [locDeg, hprime]
    rw [hsum]
    exact hdeg p hp
  have hprod :
      (∏ p ∈ m.primeFactors, ∏ v ∈ S p, localEulerPoincareRatio (A p v)) =
        ∏ p ∈ m.primeFactors, ∏ v ∈ S p,
          ((p ^ (locDeg p v * padicValNat p m) : ℕ) : ℚ)⁻¹ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    let _ : Fact p.Prime := ⟨hprime⟩
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [localEulerPoincareRatio_eq p (F p v) n (A p v), hcard p hp v hv]
    simp [locDeg, hprime]
  rw [hprod]
  exact prod_local_padic_factors_eq_inv_pow hm d S locDeg hlocDeg

/-! ### 4. Concrete Instantiations over `ℚ_[p]` and Sharpness of Coprimality -/

section PadicWitnesses

variable (p : ℕ) [Fact p.Prime]

/-- The degree of `ℚ_[p]` over itself is `1`. -/
theorem finrank_padic_self : Module.finrank ℚ_[p] ℚ_[p] = 1 := by
  have hnt : Nontrivial ℚ_[p] := (inferInstance : Field ℚ_[p]).toNontrivial
  have hsrc : StrongRankCondition ℚ_[p] := @commRing_strongRankCondition ℚ_[p] inferInstance hnt
  exact @Module.finrank_self ℚ_[p] inferInstance hsrc

/-- Concrete Galois representation 1 over `ℚ_[p]`: the trivial `ZMod n` representation
`trivialFp n (Field.absoluteGaloisGroup ℚ_[p])`. -/
noncomputable abbrev padicTrivialRep (n : ℕ) : GalRep n ℚ_[p] :=
  trivialFp n (Field.absoluteGaloisGroup ℚ_[p])

/-- `padicTrivialRep p n` is smooth discrete. -/
theorem isSmoothDiscrete_padicTrivialRep (n : ℕ) :
    IsSmoothDiscrete (ZMod n) (padicTrivialRep p n) :=
  isSmoothDiscrete_trivialFp n (Field.absoluteGaloisGroup ℚ_[p])

/-- The carrier of `padicTrivialRep p n` has cardinality `n`. -/
theorem natCard_padicTrivialRep_V (n : ℕ) :
    Nat.card (padicTrivialRep p n).V = n :=
  natCard_trivialFp_V n (Field.absoluteGaloisGroup ℚ_[p])

/-- The cyclotomic representation `muNRep n ℚ_[p]` has finite carrier for every `n ≠ 0`. -/
theorem finite_padicMuNRep_V (n : ℕ) [NeZero n] :
    Finite (muNRep n ℚ_[p]).V := by
  have hn : IsUnit (n : ℚ_[p]) := isUnit_natCast_of_finitePadicExtension p ℚ_[p] n
  exact Finite.of_equiv (ZMod n)
    ((kummerCoeffEquivMuNRep n ℚ_[p]).symm.trans (kummerCoeffAddEquivZMod hn)).symm.toEquiv

/-- The carrier of `muNRep n ℚ_[p]` has cardinality `n` for every `n ≠ 0`. -/
@[scoped simp]
theorem natCard_padicMuNRep_V (n : ℕ) [NeZero n] :
    Nat.card (muNRep n ℚ_[p]).V = n := by
  have hn : IsUnit (n : ℚ_[p]) := isUnit_natCast_of_finitePadicExtension p ℚ_[p] n
  rw [Nat.card_congr (kummerCoeffEquivMuNRep n ℚ_[p]).symm.toEquiv]
  exact natCard_kummerCoeff hn

/-- Concrete `0`-axiom Pontryagin local Tate duality isomorphism 1 over `ℚ_[p]`:
for `padicTrivialRep p n` (`n ≠ 0`) and complementary degrees `i + j = 2`. -/
@[expose] noncomputable def padicTrivialPontryaginEquiv (n : ℕ) [NeZero n]
    (i j : ℕ) (hij : i + j = 2) :
    continuousCohomology i (tateDual (padicTrivialRep p n)) ≃+
      CharacterModule (continuousCohomology j (padicTrivialRep p n)) := by
  let _ : Fact (IsSmoothDiscrete (ZMod n) (padicTrivialRep p n)) :=
    ⟨isSmoothDiscrete_padicTrivialRep p n⟩
  let tr := h2MuEquivZMod ℚ_[p] (isUnit_natCast_of_finitePadicExtension p ℚ_[p] n)
  exact localTateCharMixedAddEquiv p ℚ_[p] n (padicTrivialRep p n) tr i j hij

/-- Flipped Pontryagin local Tate duality isomorphism on `padicTrivialRep p n` over `ℚ_[p]`. -/
@[expose] noncomputable def padicTrivialFlipPontryaginEquiv (n : ℕ) [NeZero n]
    (i j : ℕ) (hij : i + j = 2) :
    continuousCohomology j (padicTrivialRep p n) ≃+
      CharacterModule (continuousCohomology i (tateDual (padicTrivialRep p n))) := by
  let _ : Fact (IsSmoothDiscrete (ZMod n) (padicTrivialRep p n)) :=
    ⟨isSmoothDiscrete_padicTrivialRep p n⟩
  let tr := h2MuEquivZMod ℚ_[p] (isUnit_natCast_of_finitePadicExtension p ℚ_[p] n)
  exact localTateCharMixedFlipAddEquiv p ℚ_[p] n (padicTrivialRep p n) tr i j hij

/-- Concrete `0`-axiom Pontryagin local Tate duality isomorphism 2 over `ℚ_[p]`:
for the cyclotomic roots-of-unity representation `muNRep n ℚ_[p]` (`n ≠ 0`) and `i + j = 2`. -/
@[expose] noncomputable def padicMuNPontryaginEquiv (n : ℕ) [NeZero n]
    (i j : ℕ) (hij : i + j = 2) :
    continuousCohomology i (tateDual (muNRep n ℚ_[p])) ≃+
      CharacterModule (continuousCohomology j (muNRep n ℚ_[p])) := by
  let _ : Finite (muNRep n ℚ_[p]).V := finite_padicMuNRep_V p n
  let _ : Fact (IsSmoothDiscrete (ZMod n) (muNRep n ℚ_[p])) := ⟨isSmoothDiscrete_muNRep n ℚ_[p]⟩
  let tr := h2MuEquivZMod ℚ_[p] (isUnit_natCast_of_finitePadicExtension p ℚ_[p] n)
  exact localTateCharMixedAddEquiv p ℚ_[p] n (muNRep n ℚ_[p]) tr i j hij

/-- Flipped Pontryagin local Tate duality isomorphism on `muNRep n ℚ_[p]` over `ℚ_[p]`. -/
@[expose] noncomputable def padicMuNFlipPontryaginEquiv (n : ℕ) [NeZero n]
    (i j : ℕ) (hij : i + j = 2) :
    continuousCohomology j (muNRep n ℚ_[p]) ≃+
      CharacterModule (continuousCohomology i (tateDual (muNRep n ℚ_[p]))) := by
  let _ : Finite (muNRep n ℚ_[p]).V := finite_padicMuNRep_V p n
  let _ : Fact (IsSmoothDiscrete (ZMod n) (muNRep n ℚ_[p])) := ⟨isSmoothDiscrete_muNRep n ℚ_[p]⟩
  let tr := h2MuEquivZMod ℚ_[p] (isUnit_natCast_of_finitePadicExtension p ℚ_[p] n)
  exact localTateCharMixedFlipAddEquiv p ℚ_[p] n (muNRep n ℚ_[p]) tr i j hij

/-- Cardinality consequences on both concrete `ℚ_[p]` representations via their Pontryagin
local Tate duality equivalences. -/
theorem natCard_cohomology_padic_duality (n : ℕ) [NeZero n]
    (i j : ℕ) (hij : i + j = 2) :
    Nat.card (continuousCohomology i (tateDual (padicTrivialRep p n))) =
      Nat.card (continuousCohomology j (padicTrivialRep p n)) ∧
    Nat.card (CharacterModule (continuousCohomology i (tateDual (padicTrivialRep p n)))) =
      Nat.card (continuousCohomology j (padicTrivialRep p n)) ∧
    Nat.card (continuousCohomology i (tateDual (muNRep n ℚ_[p]))) =
      Nat.card (continuousCohomology j (muNRep n ℚ_[p])) ∧
    Nat.card (CharacterModule (continuousCohomology i (tateDual (muNRep n ℚ_[p])))) =
      Nat.card (continuousCohomology j (muNRep n ℚ_[p])) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr (padicTrivialPontryaginEquiv p n i j hij).toEquiv]
    exact natCard_characterModule_zmodModule n (continuousCohomology j (padicTrivialRep p n))
  · exact (Nat.card_congr (padicTrivialFlipPontryaginEquiv p n i j hij).toEquiv).symm
  · rw [Nat.card_congr (padicMuNPontryaginEquiv p n i j hij).toEquiv]
    exact natCard_characterModule_zmodModule n (continuousCohomology j (muNRep n ℚ_[p]))
  · exact (Nat.card_congr (padicMuNFlipPontryaginEquiv p n i j hij).toEquiv).symm

/-- **Concrete `p`-torsion evaluation 1**: on `padicTrivialRep p p` (`#V = p`, `v_p(p) = 1`),
`localEulerPoincareRatio (padicTrivialRep p p) = (p : ℚ)⁻¹`. -/
theorem localEulerPoincareRatio_padicTrivialRep_self :
    localEulerPoincareRatio (padicTrivialRep p p) = (p : ℚ)⁻¹ := by
  let _ : Fact (IsSmoothDiscrete (ZMod p) (padicTrivialRep p p)) :=
    ⟨isSmoothDiscrete_padicTrivialRep p p⟩
  rw [localEulerPoincareRatio_eq p ℚ_[p] p (padicTrivialRep p p)]
  rw [finrank_padic_self p, natCard_padicTrivialRep_V p p]
  rw [Nat.padicValNat_def, Nat.multiplicity_self (Fact.out : p.Prime).one_lt, mul_one, pow_one]

/-- **Sharpness of the coprimality hypothesis in `localEulerPoincareRatio_eq_one_of_coprime`**:
at residue characteristic `n = p`, `localEulerPoincareRatio (padicTrivialRep p p) ≠ 1`. -/
theorem localEulerPoincareRatio_padicTrivialRep_self_ne_one :
    localEulerPoincareRatio (padicTrivialRep p p) ≠ 1 := by
  rw [localEulerPoincareRatio_padicTrivialRep_self p, ne_eq, inv_eq_one]
  exact_mod_cast (Fact.out : p.Prime).ne_one

/-- **Concrete `p`-torsion evaluation 2**: on the cyclotomic representation `muNRep p ℚ_[p]`
(`#V = p`, `v_p(p) = 1`), `localEulerPoincareRatio (muNRep p ℚ_[p]) = (p : ℚ)⁻¹` and `≠ 1`. -/
theorem localEulerPoincareRatio_padicMuNRep_self :
    localEulerPoincareRatio (muNRep p ℚ_[p]) = (p : ℚ)⁻¹ ∧
      localEulerPoincareRatio (muNRep p ℚ_[p]) ≠ 1 := by
  let _ : Finite (muNRep p ℚ_[p]).V := finite_padicMuNRep_V p p
  let _ : Fact (IsSmoothDiscrete (ZMod p) (muNRep p ℚ_[p])) := ⟨isSmoothDiscrete_muNRep p ℚ_[p]⟩
  have heq : localEulerPoincareRatio (muNRep p ℚ_[p]) = (p : ℚ)⁻¹ := by
    rw [localEulerPoincareRatio_eq p ℚ_[p] p (muNRep p ℚ_[p])]
    rw [finrank_padic_self p, natCard_padicMuNRep_V p p]
    rw [Nat.padicValNat_def, Nat.multiplicity_self (Fact.out : p.Prime).one_lt, mul_one, pow_one]
  refine ⟨heq, ?_⟩
  rw [heq, ne_eq, inv_eq_one]
  exact_mod_cast (Fact.out : p.Prime).ne_one

/-- **Coprime contrast over `ℚ_[p]`**: for any prime `ℓ ≠ p`, the `ZMod ℓ` representation
`padicTrivialRep p ℓ` has `localEulerPoincareRatio (padicTrivialRep p ℓ) = 1` and
`#H¹ = #H⁰ * #H²`. -/
theorem localEulerPoincareRatio_padicTrivialRep_of_prime_ne
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) :
    localEulerPoincareRatio (padicTrivialRep p ℓ) = 1 ∧
      Nat.card (continuousCohomology 1 (padicTrivialRep p ℓ)) =
        Nat.card (continuousCohomology 0 (padicTrivialRep p ℓ)) *
          Nat.card (continuousCohomology 2 (padicTrivialRep p ℓ)) := by
  let _ : Fact (IsSmoothDiscrete (ZMod ℓ) (padicTrivialRep p ℓ)) :=
    ⟨isSmoothDiscrete_padicTrivialRep p ℓ⟩
  have hp : p.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have hcop_num : Nat.Coprime p ℓ := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    exact hℓp ((hℓ.dvd_iff_eq hp.ne_one).mp hdvd)
  have hcop : Nat.Coprime p (Nat.card (padicTrivialRep p ℓ).V) := by
    rwa [natCard_padicTrivialRep_V p ℓ]
  refine ⟨?_, ?_⟩
  · exact localEulerPoincareRatio_eq_one_of_coprime p ℚ_[p] ℓ (padicTrivialRep p ℓ) hcop
  · exact natCard_continuousCohomology_one_eq_mul_of_coprime p ℚ_[p] ℓ (padicTrivialRep p ℓ) hcop

/-- Coprime cyclotomic contrast over `ℚ_[p]`: for any `n ≠ 0` with `Nat.Coprime p n`,
`localEulerPoincareRatio (muNRep n ℚ_[p]) = 1`. -/
theorem localEulerPoincareRatio_padicMuNRep_of_coprime
    (n : ℕ) [NeZero n] (hcop : Nat.Coprime p n) :
    localEulerPoincareRatio (muNRep n ℚ_[p]) = 1 := by
  let _ : Finite (muNRep n ℚ_[p]).V := finite_padicMuNRep_V p n
  let _ : Fact (IsSmoothDiscrete (ZMod n) (muNRep n ℚ_[p])) := ⟨isSmoothDiscrete_muNRep n ℚ_[p]⟩
  have hcopV : Nat.Coprime p (Nat.card (muNRep n ℚ_[p]).V) := by
    rwa [natCard_padicMuNRep_V p n]
  exact localEulerPoincareRatio_eq_one_of_coprime p ℚ_[p] n (muNRep n ℚ_[p]) hcopV

end PadicWitnesses

/-- Dyadic benchmark specialization (`p = 2`): over `ℚ_[2]`, the trivial `𝔽₂` representation has
`localEulerPoincareRatio = 1 / 2`. -/
theorem localEulerPoincareRatio_padicTrivialRep_two :
    localEulerPoincareRatio (padicTrivialRep 2 2) = 1 / 2 := by
  rw [localEulerPoincareRatio_padicTrivialRep_self 2]
  norm_num

end PaperLib.GaloisCohomology.LocalTateBridge
