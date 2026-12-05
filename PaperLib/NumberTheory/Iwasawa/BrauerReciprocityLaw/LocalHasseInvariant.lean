/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwist
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.RootsOfUnity
public import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology.Basic

public import TauCeti.NumberTheory.LocalField.Padic

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity

/-!
# Local Integral Tate–Hasse Invariant Isomorphism and Cyclotomic Brauer Towers

Building on `TauCeti.NumberTheory.ClassFieldTheory.Brauer.RootsOfUnity`,
`TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology.Basic`, and
`PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwist`, this module constructs
compatible $p$-power root-of-unity towers in characteristic-zero separably closed fields,
establishes the equivariant finite-level cyclotomic-to-Kummer dictionary together with its $p$-power
Brauer transition law and base-change naturality along field extensions, proves the explicit
inhomogeneous continuous-cohomology projective-limit isomorphism
$H^2_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^r)) \simeq_+ \varprojlim_n
H^2_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$ when finite-level $H^1$ is finite, and
proves the local integral Tate–Hasse invariant linear isomorphism
$\mathrm{inv}_F : H^2_{\mathrm{cont}}(G_F, \mathbb{Z}_p(1)) \xrightarrow{\sim}_{\mathbb{Z}_p}
\mathbb{Z}_p$ over every characteristic-zero nonarchimedean local field $F$ (Serre, *Local Fields*,
Ch. XIII–XIV, Neukirch, Schmidt, and Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. VII,
§1–§2, and Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, §2).

## Main declarations

* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.IsCompatibleRootTower`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.exists_isCompatibleRootTower`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.separableClosureRingHom`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.separableClosureAlgHom`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.modPowEquivKummerCoeff`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.modPowH2ToBr`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.modPowH2ToBr_reduce_succ`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.brBaseChange_modPowH2ToBr`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.localModPowHasseEquiv`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.IntegralTateH2`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.integralTateH2EquivInverseLimit`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.localIntegralHasseLinearEquiv`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.integralLocalFundamentalClass`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.integralLocalScaledClass`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.integralLocalHasse_producers_distinct_nonzero`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.integralTernaryFundamentalClassTwo`
* `PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.integralTernaryScaledClassTwo`
-/

public section

noncomputable section

open TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open scoped Topology

namespace PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw

section TateTwistScopedInstances

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ)

/-- Scoped `Fact` instance extracting primality from `q : Nat.Primes`. -/
scoped instance instFactNatPrimesPrime (q : Nat.Primes) : Fact (q : ℕ).Prime :=
  ⟨q.prop⟩

/-- Scoped additive commutative group structure on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instAddCommGroupModPowTateTwist : AddCommGroup (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instAddCommGroup χ r n

/-- Scoped discrete topology on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instTopologicalSpaceModPowTateTwist : TopologicalSpace (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instTopologicalSpace χ r n

scoped instance instDiscreteTopologyModPowTateTwist : DiscreteTopology (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instDiscreteTopology χ r n

scoped instance instIsTopologicalAddGroupModPowTateTwist :
    IsTopologicalAddGroup (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instIsTopologicalAddGroup χ r n

scoped instance instFiniteModPowTateTwist : Finite (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instFinite χ r n

scoped instance instSubsingletonZeroModPowTateTwist : Subsingleton (ModPowTateTwist χ r 0) :=
  ModPowTateTwist.instSubsingletonZero χ r

/-- Scoped `ℤ_[p]`-scalar multiplication on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instSMulPadicIntModPowTateTwist : SMul ℤ_[p] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instSMulPadicInt χ r n

/-- Scoped `ℤ_[p]`-module structure on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instModulePadicIntModPowTateTwist : Module ℤ_[p] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instModulePadicInt χ r n

scoped instance instContinuousSMulPadicIntModPowTateTwist :
    ContinuousSMul ℤ_[p] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instContinuousSMulPadicInt χ r n

/-- Scoped twisted `G`-action on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instSMulGModPowTateTwist : SMul G (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instSMulG χ r n

/-- Scoped distributive `G`-action on `ModPowTateTwist χ r n`. -/
@[instance_reducible]
scoped instance instDistribMulActionGModPowTateTwist : DistribMulAction G (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instDistribMulActionG χ r n

scoped instance instSMulCommClassGPadicIntModPowTateTwist :
    SMulCommClass G ℤ_[p] (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instSMulCommClassGPadicInt χ r n

scoped instance instContinuousSMulGModPowTateTwist : ContinuousSMul G (ModPowTateTwist χ r n) :=
  ModPowTateTwist.instContinuousSMulG χ r n

/-- Scoped additive commutative group structure on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instAddCommGroupPadicTateLine : AddCommGroup (PadicTateLine χ r) :=
  PadicTateLine.instAddCommGroup χ r

/-- Scoped `ℤ_[p]`-scalar multiplication on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instSMulPadicIntPadicTateLine : SMul ℤ_[p] (PadicTateLine χ r) :=
  PadicTateLine.instSMulPadicInt χ r

/-- Scoped `ℤ_[p]`-module structure on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instModulePadicIntPadicTateLine : Module ℤ_[p] (PadicTateLine χ r) :=
  PadicTateLine.instModulePadicInt χ r

/-- Scoped $p$-adic topology on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instTopologicalSpacePadicTateLine : TopologicalSpace (PadicTateLine χ r) :=
  PadicTateLine.instTopologicalSpace χ r

scoped instance instT2SpacePadicTateLine : T2Space (PadicTateLine χ r) :=
  PadicTateLine.instT2Space χ r

scoped instance instCompactSpacePadicTateLine : CompactSpace (PadicTateLine χ r) :=
  PadicTateLine.instCompactSpace χ r

scoped instance instIsTopologicalAddGroupPadicTateLine :
    IsTopologicalAddGroup (PadicTateLine χ r) :=
  PadicTateLine.instIsTopologicalAddGroup χ r

scoped instance instContinuousSMulPadicIntPadicTateLine :
    ContinuousSMul ℤ_[p] (PadicTateLine χ r) :=
  PadicTateLine.instContinuousSMulPadicInt χ r

/-- Scoped twisted `G`-action on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instSMulGPadicTateLine : SMul G (PadicTateLine χ r) :=
  PadicTateLine.instSMulG χ r

/-- Scoped distributive `G`-action on `PadicTateLine χ r`. -/
@[instance_reducible]
scoped instance instDistribMulActionGPadicTateLine : DistribMulAction G (PadicTateLine χ r) :=
  PadicTateLine.instDistribMulActionG χ r

scoped instance instSMulCommClassGPadicIntPadicTateLine :
    SMulCommClass G ℤ_[p] (PadicTateLine χ r) :=
  PadicTateLine.instSMulCommClassGPadicInt χ r

scoped instance instContinuousSMulGPadicTateLine : ContinuousSMul G (PadicTateLine χ r) :=
  PadicTateLine.instContinuousSMulG χ r

end TateTwistScopedInstances

/-! ### 1. Compatible $p$-Power Root-of-Unity Towers and Separable-Closure Pushforward -/

section CompatibleRoots

/-- A compatible tower $(\zeta_n)_{n \ge 0}$ of primitive $p^n$-th roots of unity in a commutative
monoid $E$, satisfying $\zeta_0 = 1$, `IsPrimitiveRoot (ζ n) (p ^ n)`, and $\zeta_{n+1}^p = \zeta_n$
for every $n \in \mathbb{N}$. -/
@[expose] def IsCompatibleRootTower (p : ℕ) {E : Type*} [CommMonoid E] (ζ : ℕ → E) : Prop :=
  ζ 0 = 1 ∧ (∀ n : ℕ, IsPrimitiveRoot (ζ n) (p ^ n)) ∧ ∀ n : ℕ, ζ (n + 1) ^ p = ζ n

theorem isCompatibleRootTower_iff {p : ℕ} {E : Type*} [CommMonoid E] {ζ : ℕ → E} :
    IsCompatibleRootTower p ζ ↔
      ζ 0 = 1 ∧ (∀ n : ℕ, IsPrimitiveRoot (ζ n) (p ^ n)) ∧ ∀ n : ℕ, ζ (n + 1) ^ p = ζ n :=
  Iff.rfl

namespace IsCompatibleRootTower

theorem zero_eq {p : ℕ} {E : Type*} [CommMonoid E] {ζ : ℕ → E} (h : IsCompatibleRootTower p ζ) :
    ζ 0 = 1 :=
  h.1

theorem isPrimitiveRoot {p : ℕ} {E : Type*} [CommMonoid E] {ζ : ℕ → E}
    (h : IsCompatibleRootTower p ζ) (n : ℕ) :
    IsPrimitiveRoot (ζ n) (p ^ n) :=
  h.2.1 n

theorem pow_prime_eq {p : ℕ} {E : Type*} [CommMonoid E] {ζ : ℕ → E}
    (h : IsCompatibleRootTower p ζ) (n : ℕ) :
    ζ (n + 1) ^ p = ζ n :=
  h.2.2 n

/-- Iterated transition identity $\zeta_{n + m}^{p^m} = \zeta_n$. -/
theorem pow_pow_eq {p : ℕ} {E : Type*} [CommMonoid E] {ζ : ℕ → E}
    (h : IsCompatibleRootTower p ζ) (n m : ℕ) :
    ζ (n + m) ^ (p ^ m) = ζ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, pow_succ', pow_mul, h.pow_prime_eq (n + m), ih]

/-- Pushforward of a compatible $p$-power root tower along an injective monoid homomorphism. -/
theorem map {p : ℕ} {E L : Type*} [CommMonoid E] [CommMonoid L] {ζ : ℕ → E}
    (h : IsCompatibleRootTower p ζ) {f : E →* L} (hf : Function.Injective f) :
    IsCompatibleRootTower p (fun n ↦ f (ζ n)) :=
  ⟨by
      dsimp only
      rw [h.zero_eq, map_one],
    fun n ↦ (h.isPrimitiveRoot n).map_of_injective hf,
    fun n ↦ by rw [← map_pow, h.pow_prime_eq]⟩

end IsCompatibleRootTower

private lemma exists_next_primitiveRoot (p : ℕ) [hp : Fact p.Prime] {E : Type*} [Field E]
    [IsSepClosed E] [CharZero E] :
    ∀ (n : ℕ) (z : E), IsPrimitiveRoot z (p ^ n) →
      ∃ w : E, IsPrimitiveRoot w (p ^ (n + 1)) ∧ w ^ p = z
  | 0, z, hz => by
      have hz1 : z = 1 := IsPrimitiveRoot.one_right_iff.mp (by simpa using hz)
      have : NeZero ((p ^ 1 : ℕ) : E) :=
        ⟨Nat.cast_ne_zero.mpr (pow_ne_zero 1 hp.out.ne_zero)⟩
      obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (p ^ 1)
      exact ⟨w, hw, by simpa [hz1] using hw.pow_eq_one⟩
  | m + 1, z, hz => by
      have : NeZero ((p ^ (m + 2) : ℕ) : E) :=
        ⟨Nat.cast_ne_zero.mpr (pow_ne_zero (m + 2) hp.out.ne_zero)⟩
      obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (p ^ (m + 2))
      have hωp : IsPrimitiveRoot (ω ^ p) (p ^ (m + 1)) := by
        rw [IsPrimitiveRoot.iff_def]
        refine ⟨by rw [← pow_mul, ← pow_succ', hω.pow_eq_one], fun d hd ↦ ?_⟩
        rw [← pow_mul] at hd
        have hdvd : p * p ^ (m + 1) ∣ p * d := by
          simpa [pow_succ'] using hω.dvd_of_pow_eq_one (p * d) hd
        exact (Nat.mul_dvd_mul_iff_left hp.out.pos).mp hdvd
      obtain ⟨k, _, hk⟩ := hωp.eq_pow_of_pow_eq_one hz.pow_eq_one
      refine ⟨ω ^ k, ?_, ?_⟩
      · rw [IsPrimitiveRoot.iff_def]
        refine ⟨by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow], fun d hd ↦ ?_⟩
        rw [← pow_mul] at hd
        have hdvd : p ^ (m + 2) ∣ k * d := hω.dvd_of_pow_eq_one (k * d) hd
        have hpk : ¬ p ∣ k := by
          rintro ⟨j, rfl⟩
          have hz_pow : z ^ (p ^ m) = 1 := by
            calc z ^ (p ^ m) = ((ω ^ p) ^ (p * j)) ^ (p ^ m) := by rw [← hk]
              _ = (ω ^ (p ^ (m + 2))) ^ j := by
                  have hexp : p * (p * j * p ^ m) = p ^ (m + 2) * j := by
                    rw [pow_add, pow_two]
                    ring
                  rw [← pow_mul, ← pow_mul, hexp, pow_mul]
              _ = 1 := by rw [hω.pow_eq_one, one_pow]
          have hdvd_m : p ^ (m + 1) ∣ p ^ m := hz.dvd_of_pow_eq_one (p ^ m) hz_pow
          exact Nat.not_le_of_lt (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self m))
            (Nat.le_of_dvd (pow_pos hp.out.pos m) hdvd_m)
        have hcop : (p ^ (m + 2)).Coprime k :=
          (hp.out.coprime_iff_not_dvd.mpr hpk).pow_left (m + 2)
        exact hcop.dvd_of_dvd_mul_left hdvd
      · rw [← pow_mul, mul_comm, pow_mul, hk]

/-- Every characteristic-zero separably closed field admits a compatible tower of primitive
$p^n$-th roots of unity. -/
theorem exists_isCompatibleRootTower (p : ℕ) [Fact p.Prime] (E : Type*) [Field E]
    [IsSepClosed E] [CharZero E] :
    ∃ ζ : ℕ → E, IsCompatibleRootTower p ζ := by
  let build : ∀ n : ℕ, {z : E // IsPrimitiveRoot z (p ^ n)} :=
    Nat.rec ⟨1, by simp⟩ fun n prev ↦
      ⟨Classical.choose (exists_next_primitiveRoot p n prev.1 prev.2),
        (Classical.choose_spec (exists_next_primitiveRoot p n prev.1 prev.2)).1⟩
  refine ⟨fun n ↦ (build n).1, rfl, fun n ↦ (build n).2, fun n ↦ ?_⟩
  exact (Classical.choose_spec (exists_next_primitiveRoot p n (build n).1 (build n).2)).2

/-- Canonical ring embedding `SeparableClosure K →+* SeparableClosure L` restricting the
`IsAlgClosed.lift` embedding `AlgebraicClosure K →ₐ[K] AlgebraicClosure L` used inside
`Field.absoluteGaloisGroup.map f`. -/
@[expose] def separableClosureRingHom {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    SeparableClosure K →+* SeparableClosure L := by
  let instAlg : Algebra K L := f.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let S : IntermediateField K (AlgebraicClosure K) := separableClosure K (AlgebraicClosure K)
  exact
    { toFun := fun x ↦ ⟨ι (x : AlgebraicClosure K), by
        have hsep_sub : IsSeparable K x := Algebra.IsSeparable.isSeparable K x
        have hsepK : IsSeparable K (x : AlgebraicClosure K) :=
          IsSeparable.map S.val S.val.injective hsep_sub
        have hsepKL : IsSeparable K (ι (x : AlgebraicClosure K)) :=
          IsSeparable.map ι ι.injective hsepK
        exact mem_separableClosure_iff.mpr (IsSeparable.tower_top L hsepKL)⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun x y ↦
        Subtype.ext (map_mul ι (x : AlgebraicClosure K) (y : AlgebraicClosure K))
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun x y ↦
        Subtype.ext (map_add ι (x : AlgebraicClosure K) (y : AlgebraicClosure K)) }

theorem separableClosureRingHom_commutes {K L : Type*} [Field K] [Field L] (f : K →+* L) (r : K) :
    separableClosureRingHom f (algebraMap K (SeparableClosure K) r) =
      algebraMap L (SeparableClosure L) (f r) := by
  apply (algebraMap (SeparableClosure L) (AlgebraicClosure L)).injective
  let instAlg : Algebra K L := f.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  change (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
      (algebraMap K (AlgebraicClosure K) r) =
    algebraMap L (AlgebraicClosure L) (algebraMap K L r)
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]

/-- Canonical `K`-algebra embedding `SeparableClosure K →ₐ[K] SeparableClosure L` aligned with
`Field.absoluteGaloisGroup.map (algebraMap K L)`. -/
@[expose] def separableClosureAlgHom (K L : Type*) [Field K] [Field L] [Algebra K L] :
    SeparableClosure K →ₐ[K] SeparableClosure L :=
  { separableClosureRingHom (algebraMap K L) with
    commutes' := fun r ↦ by
      rw [RingHom.toFun_eq_coe, separableClosureRingHom_commutes,
        ← IsScalarTower.algebraMap_apply K L (SeparableClosure L)] }

@[scoped simp]
theorem coe_separableClosureAlgHom_toRingHom (K L : Type*) [Field K] [Field L] [Algebra K L] :
    (separableClosureAlgHom K L : SeparableClosure K →+* SeparableClosure L) =
      separableClosureRingHom (algebraMap K L) := by
  rfl

/-- Exact alignment between `TauCeti.absoluteGaloisGroupMap (separableClosureAlgHom K L)` and
`Field.absoluteGaloisGroup.map (algebraMap K L)` across `absoluteGaloisGroupRestrictEquiv`. -/
theorem absoluteGaloisGroupMap_separableClosureAlgHom (K L : Type*) [Field K] [Field L]
    [Algebra K L] (g : Field.absoluteGaloisGroup L) :
    absoluteGaloisGroupMap (separableClosureAlgHom K L) (absoluteGaloisGroupRestrictEquiv L g) =
      absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map (algebraMap K L) g) := by
  refine (absoluteGaloisGroupMap_eq_iff (separableClosureAlgHom K L)).mpr fun x ↦ ?_
  apply (algebraMap (SeparableClosure L) (AlgebraicClosure L)).injective
  let f := algebraMap K L
  let gAlg : Gal(AlgebraicClosure L/L) := g
  let hAlg : Gal(AlgebraicClosure K/K) := Field.absoluteGaloisGroup.map f g
  have hg_coe : ((absoluteGaloisGroupRestrictEquiv L g (separableClosureRingHom f x) :
      SeparableClosure L) : AlgebraicClosure L) =
      gAlg (separableClosureRingHom f x : AlgebraicClosure L) :=
    coe_absoluteGaloisGroupRestrictEquiv_apply L gAlg (separableClosureRingHom f x)
  have hh_coe : ((absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map f g) x :
      SeparableClosure K) : AlgebraicClosure K) = hAlg (x : AlgebraicClosure K) :=
    coe_absoluteGaloisGroupRestrictEquiv_apply K hAlg x
  change ((absoluteGaloisGroupRestrictEquiv L g (separableClosureRingHom f x) :
      SeparableClosure L) : AlgebraicClosure L) =
    (separableClosureRingHom f
      (absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map f g) x) :
      AlgebraicClosure L)
  rw [hg_coe]
  let instAlgKL : Algebra K L := f.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  change gAlg ((IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
      (x : AlgebraicClosure K)) =
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
      ((absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.map f g) x :
        SeparableClosure K) : AlgebraicClosure K)
  rw [hh_coe]
  let instAlgCl : Algebra (AlgebraicClosure K) (AlgebraicClosure L) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).commutes r).symm
  exact (absoluteGaloisGroup_mapOfAlgebra_commutes K L g (x : AlgebraicClosure K)).symm

end CompatibleRoots

/-! ### 2. Finite-Level Cyclotomic-to-Kummer Dictionary and Brauer Transition Law -/

section FiniteLevelDictionary

/-- Primitive $p^n$-th root of unity in `(SeparableClosure F)ˣ` extracted from
`IsCompatibleRootTower`. -/
@[expose] def compatibleRootUnit {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) (n : ℕ) :
    (SeparableClosure F)ˣ :=
  Units.mk0 (ζ n) ((hζ.isPrimitiveRoot n).ne_zero (pow_ne_zero n hp.out.ne_zero))

@[scoped simp]
theorem coe_compatibleRootUnit {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) (n : ℕ) :
    ((compatibleRootUnit hζ n : (SeparableClosure F)ˣ) : SeparableClosure F) = ζ n := by
  rfl

theorem isPrimitiveRoot_compatibleRootUnit {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) (n : ℕ) :
    IsPrimitiveRoot (compatibleRootUnit hζ n) (p ^ n) :=
  IsPrimitiveRoot.coe_units_iff.mp (hζ.isPrimitiveRoot n)

/-- Additive equivalence $(\mathbb{Z}/p^n\mathbb{Z})(\chi_{\mathrm{cyc}, p}) \simeq_+
\mu_{p^n}(F^{\mathrm{sep}})$ determined by a compatible tower of $p$-power roots of unity. -/
@[expose] def modPowEquivKummerCoeff {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) (n : ℕ) :
    ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n ≃+ KummerCoeff F (p ^ n) :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  (ModPowTateTwist.toZModAddEquiv (continuousLocalCyclotomicCharacter p F) 1 n).trans
    (isPrimitiveRoot_compatibleRootUnit hζ n).zmodEquivRootsOfUnity

@[scoped simp]
theorem coe_toMul_modPowEquivKummerCoeff_natCast {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) (n k : ℕ) :
    (((modPowEquivKummerCoeff hζ n ⟨(k : ZMod (p ^ n))⟩).toMul : (SeparableClosure F)ˣ) :
      SeparableClosure F) = ζ n ^ k := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have h := (isPrimitiveRoot_compatibleRootUnit hζ n).coe_zmodEquivRootsOfUnity_apply_natCast k
  exact congrArg Units.val h

/-- Galois equivariance of `modPowEquivKummerCoeff` along `absoluteGaloisGroupRestrictEquiv F`. -/
theorem modPowEquivKummerCoeff_smul {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F] [CharZero F]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ)
    (n : ℕ) (σ : Field.absoluteGaloisGroup F)
    (x : ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n) :
    modPowEquivKummerCoeff hζ n (σ • x) =
      absoluteGaloisGroupRestrictEquiv F σ • modPowEquivKummerCoeff hζ n x := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have : ∀ i, HasEnoughRootsOfUnity (AlgebraicClosure F) (p ^ i) := fun i ↦ by
    have : NeZero ((p ^ i : ℕ) : AlgebraicClosure F) :=
      ⟨Nat.cast_ne_zero.mpr (pow_ne_zero i hp.out.ne_zero)⟩
    exact IsSepClosed.hasEnoughRootsOfUnity (AlgebraicClosure F) (p ^ i)
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective x.val
  have hx : x = ⟨(k : ZMod (p ^ n))⟩ := ModPowTateTwist.ext hk.symm
  rw [hx]
  let c : ZMod (p ^ n) := PadicInt.toZModPow n (localCyclotomicCharacter p F σ)
  have hsmul_x : σ • (⟨(k : ZMod (p ^ n))⟩ :
      ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n) =
      ⟨((c.val * k : ℕ) : ZMod (p ^ n))⟩ := by
    apply ModPowTateTwist.ext
    rw [ModPowTateTwist.smul_def, ModPowTateTwist.val_padicSMul]
    simp only [charPow_one, continuousLocalCyclotomicCharacter_apply]
    change c * (k : ZMod (p ^ n)) = ((c.val * k : ℕ) : ZMod (p ^ n))
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hsmul_x]
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  simp only [Additive.toMul_smul, rootsOfUnity.coe_smul, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_ofClass, coe_toMul_modPowEquivKummerCoeff_natCast]
  rw [pow_mul, map_pow]
  congr 1
  apply (algebraMap (SeparableClosure F) (AlgebraicClosure F)).injective
  have hpow1 : (algebraMap (SeparableClosure F) (AlgebraicClosure F) (ζ n)) ^ (p ^ n) = 1 := by
    rw [← map_pow, (hζ.isPrimitiveRoot n).pow_eq_one, map_one]
  have hspec := cyclotomicCharacter.spec p σ.toRingEquiv
    (algebraMap (SeparableClosure F) (AlgebraicClosure F) (ζ n)) hpow1
  have hc_eq :
      c = PadicInt.toZModPow n (cyclotomicCharacter (AlgebraicClosure F) p σ.toRingEquiv) := by
    dsimp only [c]
    rw [localCyclotomicCharacter_apply]
  change algebraMap (SeparableClosure F) (AlgebraicClosure F) (ζ n ^ c.val) =
    ((absoluteGaloisGroupRestrictEquiv F σ (ζ n) : SeparableClosure F) : AlgebraicClosure F)
  rw [map_pow, hc_eq, coe_absoluteGaloisGroupRestrictEquiv_apply F σ (ζ n)]
  exact hspec.symm

/-- Explicit degree-two cohomology isomorphism between `ModPowTateTwist` over `G_F` and
`KummerCoeff` over `AbsoluteGaloisGroup F`. -/
@[expose] def modPowH2EquivKummerH2 {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharZero F]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) (n : ℕ) :
    H2 (Field.absoluteGaloisGroup F)
        (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n) ≃+
      H2 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ n)) :=
  explicitMap2Equiv (Field.absoluteGaloisGroup F)
    (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n)
    (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ n))
    (absoluteGaloisGroupRestrictEquiv F).symm
    (modPowEquivKummerCoeff hζ n)
    continuous_of_discreteTopology continuous_of_discreteTopology
    fun g x ↦ by
      simpa using modPowEquivKummerCoeff_smul hζ n ((absoluteGaloisGroupRestrictEquiv F).symm g) x

/-- Degree-two isomorphism from explicit `ModPowTateTwist` cohomology to
`continuousCohomology 2 (muNRep (p ^ n) F)`. -/
@[expose] def modPowH2EquivMuN {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharZero F]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) (n : ℕ) :
    H2 (Field.absoluteGaloisGroup F)
        (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n) ≃+
      continuousCohomology 2 (TauCeti.ClassFieldTheory.muNRep (p ^ n) F) :=
  (modPowH2EquivKummerH2 hζ n).trans (TauCeti.ClassFieldTheory.muNRepH2Equiv (p ^ n) F)

/-- Finite-level Kummer-to-Brauer homomorphism
$H^2_{\mathrm{cont}}(G_F, (\mathbb{Z}/p^n\mathbb{Z})(1)) \to \mathrm{Br}(F)$ induced by a
compatible root tower. -/
@[expose] def modPowH2ToBr {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharZero F]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) (n : ℕ) :
    H2 (Field.absoluteGaloisGroup F)
        (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n) →+
      TauCeti.ClassFieldTheory.Br F :=
  (TauCeti.ClassFieldTheory.h2MuToBr (p ^ n) F).comp (modPowH2EquivMuN hζ n).toAddMonoidHom

theorem modPowH2ToBr_apply {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharZero F]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) (n : ℕ)
    (x : H2 (Field.absoluteGaloisGroup F)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n)) :
    modPowH2ToBr hζ n x =
      TauCeti.ClassFieldTheory.h2MuToBr (p ^ n) F
        (TauCeti.ClassFieldTheory.muNRepH2Equiv (p ^ n) F (modPowH2EquivKummerH2 hζ n x)) := by
  rfl

/-- **Finite-Level Brauer Transition Law**: reducing a level-$(n + 1)$ cyclotomic $H^2$ class
modulo $p^n$ multiplies its Brauer image by $p$. -/
theorem modPowH2ToBr_reduce_succ {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharZero F]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) (n : ℕ)
    (c : H2 (Field.absoluteGaloisGroup F)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 (n + 1))) :
    modPowH2ToBr hζ n
        (explicitMap2 (Field.absoluteGaloisGroup F)
          (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 (n + 1))
          (Field.absoluteGaloisGroup F)
          (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n)
          (ContinuousMonoidHom.id _)
          (modPowReduce (continuousLocalCyclotomicCharacter p F) 1 (Nat.le_succ n)).toAddMonoidHom
          continuous_of_discreteTopology
          (modPowReduce_equivariant (continuousLocalCyclotomicCharacter p F) 1 (Nat.le_succ n))
          c) =
      p • modPowH2ToBr hζ (n + 1) c := by
  rw [modPowH2ToBr_apply, modPowH2ToBr_apply,
    TauCeti.ClassFieldTheory.h2MuToBr_muNRepH2Equiv_eq_explicitCoeff2,
    TauCeti.ClassFieldTheory.h2MuToBr_muNRepH2Equiv_eq_explicitCoeff2]
  refine (congrArg (TauCeti.ClassFieldTheory.unitsRepH2Equiv F) ?_).trans
    ((TauCeti.ClassFieldTheory.unitsRepH2Equiv F).toAddMonoidHom.map_nsmul _ _)
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    dsimp only [modPowH2EquivKummerH2]
    rw [explicitCoeff2_eq_explicitMap2, explicitCoeff2_eq_explicitMap2]
    erw [explicitMap2_mk, explicitMap2Equiv_apply, explicitMap2_mk, explicitMap2_mk,
      explicitMap2Equiv_apply, explicitMap2_mk, explicitMap2_mk, ← QuotientAddGroup.mk_nsmul]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
    erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply,
      AddSubgroup.coe_nsmul, Pi.smul_apply, cocyclesMap2_apply, cocyclesMap2_apply]
    let v := (z : Field.absoluteGaloisGroup F × Field.absoluteGaloisGroup F →
      ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 (n + 1))
      ((absoluteGaloisGroupRestrictEquiv F).symm g₁,
        (absoluteGaloisGroupRestrictEquiv F).symm g₂)
    change kummerCoeffInclHom F (p ^ n)
        (modPowEquivKummerCoeff hζ n
          (modPowReduce (continuousLocalCyclotomicCharacter p F) 1 (Nat.le_succ n) v)) =
      p • kummerCoeffInclHom F (p ^ (n + 1)) (modPowEquivKummerCoeff hζ (n + 1) v)
    obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective v.val
    have hv : v = ⟨(k : ZMod (p ^ (n + 1)))⟩ := ModPowTateTwist.ext hk.symm
    rw [hv]
    apply Additive.toMul.injective
    apply Units.ext
    have hred : modPowReduce (continuousLocalCyclotomicCharacter p F) 1 (Nat.le_succ n)
        ⟨(k : ZMod (p ^ (n + 1)))⟩ = ⟨(k : ZMod (p ^ n))⟩ :=
      ModPowTateTwist.ext (by simp [val_modPowReduce])
    rw [hred]
    simp only [kummerCoeffInclHom_apply, toMul_nsmul, toMul_kummerCoeffIncl,
      Units.val_pow_eq_pow_val, coe_toMul_modPowEquivKummerCoeff_natCast]
    rw [← pow_mul, mul_comm k p, pow_mul, hζ.pow_prime_eq]

/-- **Base-Change Naturality of `modPowH2ToBr`**: pushing `ζ` along `separableClosureAlgHom K L`
makes `brBaseChange K L ∘ modPowH2ToBr` commute on the nose with Galois restriction along
`Field.absoluteGaloisGroup.map (algebraMap K L)` and the identity map on `ModPowTateTwist`
scalars. -/
theorem brBaseChange_modPowH2ToBr {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] [Algebra K L] {ζ : ℕ → SeparableClosure K}
    (hζ : IsCompatibleRootTower p ζ) (n : ℕ)
    (c : H2 (Field.absoluteGaloisGroup K)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter p K) 1 n)) :
    let τ := separableClosureAlgHom K L
    have hτ : Function.Injective (τ : SeparableClosure K →* SeparableClosure L) := τ.injective
    TauCeti.ClassFieldTheory.brBaseChange K L (modPowH2ToBr hζ n c) =
      modPowH2ToBr (hζ.map hτ) n
        (explicitMap2 (Field.absoluteGaloisGroup K)
          (ModPowTateTwist (continuousLocalCyclotomicCharacter p K) 1 n)
          (Field.absoluteGaloisGroup L)
          (ModPowTateTwist (continuousLocalCyclotomicCharacter p L) 1 n)
          (Field.absoluteGaloisGroup.map (algebraMap K L))
          { toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
          continuous_of_discreteTopology
          (fun g x ↦ ModPowTateTwist.ext <| by
            change ((Field.absoluteGaloisGroup.map (algebraMap K L) g) • x).val =
              (g • (⟨x.val⟩ : ModPowTateTwist (continuousLocalCyclotomicCharacter p L) 1 n)).val
            rw [ModPowTateTwist.smul_def, ModPowTateTwist.smul_def,
              ModPowTateTwist.val_padicSMul, ModPowTateTwist.val_padicSMul]
            simp only [charPow_one, continuousLocalCyclotomicCharacter_apply,
              localCyclotomicCharacter_map])
          c) := by
  intro τ hτ
  rw [modPowH2ToBr_apply, modPowH2ToBr_apply,
    TauCeti.ClassFieldTheory.brBaseChange_h2MuToBr_muNRepH2Equiv (p ^ n) τ]
  apply congrArg (TauCeti.ClassFieldTheory.h2MuToBr (p ^ n) L)
  apply congrArg (TauCeti.ClassFieldTheory.muNRepH2Equiv (p ^ n) L)
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    dsimp only [modPowH2EquivKummerH2]
    erw [explicitMap2Equiv_apply, explicitMap2_mk, explicitMap2_mk,
      explicitMap2_mk, explicitMap2Equiv_apply, explicitMap2_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
    erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
    have hg1 : (absoluteGaloisGroupRestrictEquiv K).symm (absoluteGaloisGroupMap τ g₁) =
        Field.absoluteGaloisGroup.map (algebraMap K L)
          ((absoluteGaloisGroupRestrictEquiv L).symm g₁) := by
      apply (absoluteGaloisGroupRestrictEquiv K).injective
      rw [ContinuousMulEquiv.apply_symm_apply]
      simpa [τ] using absoluteGaloisGroupMap_separableClosureAlgHom K L
        ((absoluteGaloisGroupRestrictEquiv L).symm g₁)
    have hg2 : (absoluteGaloisGroupRestrictEquiv K).symm (absoluteGaloisGroupMap τ g₂) =
        Field.absoluteGaloisGroup.map (algebraMap K L)
          ((absoluteGaloisGroupRestrictEquiv L).symm g₂) := by
      apply (absoluteGaloisGroupRestrictEquiv K).injective
      rw [ContinuousMulEquiv.apply_symm_apply]
      simpa [τ] using absoluteGaloisGroupMap_separableClosureAlgHom K L
        ((absoluteGaloisGroupRestrictEquiv L).symm g₂)
    erw [hg1, hg2]
    let v := (z : Field.absoluteGaloisGroup K × Field.absoluteGaloisGroup K →
      ModPowTateTwist (continuousLocalCyclotomicCharacter p K) 1 n)
      (Field.absoluteGaloisGroup.map (algebraMap K L)
        ((absoluteGaloisGroupRestrictEquiv L).symm g₁),
       Field.absoluteGaloisGroup.map (algebraMap K L)
        ((absoluteGaloisGroupRestrictEquiv L).symm g₂))
    change kummerCoeffBaseChange (p ^ n) τ
        (modPowEquivKummerCoeff hζ n v) =
      modPowEquivKummerCoeff (hζ.map hτ) n ⟨v.val⟩
    obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective v.val
    have hv : v = ⟨(k : ZMod (p ^ n))⟩ := ModPowTateTwist.ext hk.symm
    rw [hv]
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp only [toMul_kummerCoeffBaseChange, Units.coe_map,
      MonoidHom.coe_ofClass, coe_toMul_modPowEquivKummerCoeff_natCast, map_pow]

end FiniteLevelDictionary

/-! ### 3. Local Finite-Level Invariant and Integral Inverse-Limit Isomorphism -/

section LocalIntegralHasse

private lemma nsmul_toRatAddCircle_pow_succ (p n : ℕ) [hp : Fact p.Prime]
    (z : ZMod (p ^ (n + 1))) :
    p • ZMod.toRatAddCircle (p ^ (n + 1)) z =
      ZMod.toRatAddCircle (p ^ n)
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) z) := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  rw [ZMod.castHom_apply, ZMod.cast_intCast (pow_dvd_pow p (Nat.le_succ n)),
    ZMod.toRatAddCircle_intCast, ZMod.toRatAddCircle_intCast, ← AddCircle.coe_nsmul]
  congr 1
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  push_cast
  rw [nsmul_eq_mul, pow_succ']
  field_simp [hp0]

section LocalFieldFiniteLevel

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- Local finite-level Hasse invariant isomorphism
$H^2_{\mathrm{cont}}(G_F, (\mathbb{Z}/p^n\mathbb{Z})(1)) \simeq_+ \mathbb{Z}/p^n\mathbb{Z}$ over a
characteristic-zero nonarchimedean local field $F$. -/
@[expose] def localModPowHasseEquiv {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ)
    (n : ℕ) :
    H2 (Field.absoluteGaloisGroup F)
        (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n) ≃+
      ZMod (p ^ n) :=
  (modPowH2EquivMuN hζ n).trans
    (TauCeti.ClassFieldTheory.h2MuEquivZMod F
      ((Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)).isUnit))

@[scoped simp]
theorem toRatAddCircle_localModPowHasseEquiv {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ) (n : ℕ)
    (c : H2 (Field.absoluteGaloisGroup F)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n)) :
    ZMod.toRatAddCircle (p ^ n) (localModPowHasseEquiv hζ n c) =
      TauCeti.ClassFieldTheory.invMap F (modPowH2ToBr hζ n c) := by
  dsimp only [localModPowHasseEquiv, modPowH2ToBr]
  rw [AddEquiv.trans_apply, TauCeti.ClassFieldTheory.toRatAddCircle_h2MuEquivZMod]
  rfl

/-- Compatibility of `localModPowHasseEquiv` with coefficient reduction `modPowReduce`. -/
theorem localModPowHasseEquiv_reduce {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ) {m n : ℕ} (h : m ≤ n)
    (c : H2 (Field.absoluteGaloisGroup F)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n)) :
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (localModPowHasseEquiv hζ n c) =
      localModPowHasseEquiv hζ m
        (explicitMap2 (Field.absoluteGaloisGroup F)
          (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n)
          (Field.absoluteGaloisGroup F)
          (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 m)
          (ContinuousMonoidHom.id _)
          (modPowReduce (continuousLocalCyclotomicCharacter p F) 1 h).toAddMonoidHom
          continuous_of_discreteTopology
          (modPowReduce_equivariant (continuousLocalCyclotomicCharacter p F) 1 h)
          c) := by
  have hstep : ∀ (k : ℕ)
      (x : H2 (Field.absoluteGaloisGroup F)
        (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 (k + 1))),
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
          (localModPowHasseEquiv hζ (k + 1) x) =
        localModPowHasseEquiv hζ k
          (explicitMap2 (Field.absoluteGaloisGroup F)
            (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 (k + 1))
            (Field.absoluteGaloisGroup F)
            (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 k)
            (ContinuousMonoidHom.id _)
            (modPowReduce (continuousLocalCyclotomicCharacter p F) 1 (Nat.le_succ k)).toAddMonoidHom
            continuous_of_discreteTopology
            (modPowReduce_equivariant (continuousLocalCyclotomicCharacter p F) 1 (Nat.le_succ k))
            x) := by
    intro k x
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
    apply ZMod.toRatAddCircle_injective (p ^ k)
    rw [toRatAddCircle_localModPowHasseEquiv, modPowH2ToBr_reduce_succ, map_nsmul,
      ← toRatAddCircle_localModPowHasseEquiv, nsmul_toRatAddCircle_pow_succ]
  induction n, h using Nat.le_induction with
  | base =>
      rw [ZMod.castHom_self, RingHom.id_apply]
      apply congrArg (localModPowHasseEquiv hζ m)
      induction c using QuotientAddGroup.induction_on with
      | H z =>
        erw [explicitMap2_mk]
        refine (congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))).symm
        erw [cocyclesMap2_apply]
        simp [modPowReduce_self]
  | succ k hmk ih =>
      have hcast :
          ZMod.castHom (pow_dvd_pow p (Nat.le_succ_of_le hmk)) (ZMod (p ^ m))
            (localModPowHasseEquiv hζ (k + 1) c) =
          ZMod.castHom (pow_dvd_pow p hmk) (ZMod (p ^ m))
            (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
              (localModPowHasseEquiv hζ (k + 1) c)) := by
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
      rw [hcast, hstep k c, ih]
      apply congrArg (localModPowHasseEquiv hζ m)
      induction c using QuotientAddGroup.induction_on with
      | H z =>
        erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
        refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
        erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
        exact LinearMap.congr_fun
          (modPowReduce_comp_modPowReduce (continuousLocalCyclotomicCharacter p F) 1 hmk
            (Nat.le_succ k)) _

/-- Unconditional finiteness of explicit inhomogeneous $H^1_{\mathrm{cont}}(G_F,
(\mathbb{Z}/p^n\mathbb{Z})(1))$ over every characteristic-zero nonarchimedean local field $F$. -/
theorem finite_local_H1_modPowTateTwist (n : ℕ) :
    Finite (H1 (Field.absoluteGaloisGroup F)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n)) := by
  obtain ⟨ζ, hζ⟩ := exists_isCompatibleRootTower p (SeparableClosure F)
  have hfin_mu : Finite (continuousCohomology 1 (TauCeti.ClassFieldTheory.muNRep (p ^ n) F)) := by
    have : Finite (TauCeti.ClassFieldTheory.muNRep (p ^ n) F).V :=
      Finite.of_equiv _ ((modPowEquivKummerCoeff hζ n).trans
        (TauCeti.ClassFieldTheory.kummerCoeffEquivMuNRep (p ^ n) F)).toEquiv
    exact TauCeti.ClassFieldTheory.finite_continuousCohomology_of_le_one
      (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero))
      (TauCeti.ClassFieldTheory.muNRep (p ^ n) F)
      (TauCeti.ClassFieldTheory.isSmoothDiscrete_muNRep (p ^ n) F) le_rfl
  let e1 : H1 (Field.absoluteGaloisGroup F)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n) ≃+
      H1 (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ n)) :=
    explicitMap1Equiv (Field.absoluteGaloisGroup F)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n)
      (AbsoluteGaloisGroup F) (KummerCoeff F (p ^ n))
      (absoluteGaloisGroupRestrictEquiv F).symm
      (modPowEquivKummerCoeff hζ n)
      continuous_of_discreteTopology continuous_of_discreteTopology
      fun g x ↦ by
        simpa using modPowEquivKummerCoeff_smul hζ n ((absoluteGaloisGroupRestrictEquiv F).symm g) x
  exact @Finite.of_equiv _ _ hfin_mu
    (e1.trans (TauCeti.ClassFieldTheory.muNRepH1Equiv (p ^ n) F)).symm.toEquiv

end LocalFieldFiniteLevel

section WrappedH2Module

universe u

/-- Additive endomorphism of `M` given by scalar multiplication by `c : R`. -/
@[expose] def h2ScaleHom {R : Type*} [Semiring R] {M : Type*} [AddCommGroup M] [Module R M]
    (c : R) : M →+ M where
  toFun x := c • x
  map_zero' := smul_zero c
  map_add' := smul_add c

@[scoped simp]
theorem h2ScaleHom_apply {R : Type*} [Semiring R] {M : Type*} [AddCommGroup M] [Module R M]
    (c : R) (x : M) : h2ScaleHom c x = c • x := by rfl

/-- Continuity of `h2ScaleHom c` on a topological module `M` with continuous constant scaling. -/
theorem continuous_h2ScaleHom {R : Type*} [Semiring R] {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [Module R M] [ContinuousConstSMul R M] (c : R) :
    Continuous (h2ScaleHom (M := M) c) :=
  continuous_const_smul c

/-- Equivariance of `h2ScaleHom c`. -/
theorem h2ScaleHom_smul {R : Type*} [Semiring R] (G : Type u) [Group G]
    {M : Type*} [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (c : R) (g : G) (m : M) :
    h2ScaleHom c (g • m) = g • h2ScaleHom c m :=
  (smul_comm g c m).symm

/-- Transport of a `Module R` structure to an `AddCommGroup` wrapper `W` around `H2 G M`. -/
@[expose, instance_reducible]
def moduleOnWrappedH2 {R : Type*} [Semiring R] {G : Type u} [Group G]
    [TopologicalSpace G] [ContinuousMul G] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [Module R M] [ContinuousConstSMul R M] [DistribMulAction G M]
    [ContinuousSMul G M] [SMulCommClass G R M] {W : Type*} [AddCommGroup W]
    (e : W ≃+ H2 G M) [SMul R W]
    (hsmul : ∀ (c : R) (x : W), e (c • x) =
      explicitMap2 G M G M (ContinuousMonoidHom.id G) (h2ScaleHom c)
        (continuous_h2ScaleHom c) (h2ScaleHom_smul G c) (e x)) :
    Module R W where
  one_smul x := e.injective <| by
    rw [hsmul]
    induction hx : e x using QuotientAddGroup.induction_on with
    | H z =>
      erw [explicitMap2_mk]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
      erw [cocyclesMap2_apply]
      exact one_smul R ((z : G × G → M) (g, h))
  mul_smul a b x := e.injective <| by
    rw [hsmul, hsmul, hsmul]
    induction hx : e x using QuotientAddGroup.induction_on with
    | H z =>
      erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
      erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
      exact mul_smul a b ((z : G × G → M) (g, h))
  smul_zero c := e.injective (by rw [hsmul, map_zero, map_zero])
  smul_add c x y := e.injective (by rw [map_add, hsmul, hsmul, hsmul, map_add, map_add])
  add_smul a b x := e.injective <| by
    rw [map_add, hsmul, hsmul, hsmul]
    induction hx : e x using QuotientAddGroup.induction_on with
    | H z =>
      erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, ← QuotientAddGroup.mk_add]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
      erw [cocyclesMap2_apply, AddSubgroup.coe_add, Pi.add_apply, cocyclesMap2_apply,
        cocyclesMap2_apply]
      exact add_smul a b ((z : G × G → M) (g, h))
  zero_smul x := e.injective <| by
    rw [hsmul, map_zero]
    induction hx : e x using QuotientAddGroup.induction_on with
    | H z =>
      erw [explicitMap2_mk]
      refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
      have hz0 : cocyclesMap2 G M G M (ContinuousMonoidHom.id G) (h2ScaleHom (0 : R))
          (continuous_h2ScaleHom (0 : R)) (h2ScaleHom_smul G (0 : R)) z = 0 := by
        refine Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_)
        erw [cocyclesMap2_apply]
        exact zero_smul R ((z : G × G → M) (g, h))
      rw [hz0]
      exact zero_mem _

end WrappedH2Module

section ExplicitInverseLimit

universe u

variable {p : ℕ} [Fact p.Prime]

/-- $\mathbb{Z}_p$-module wrapping explicit continuous cohomology
`ContCohomology.H2 G (PadicTateLine χ r)`. -/
@[scoped ext]
structure IntegralTateH2 (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : Type u where
  /-- Underlying continuous degree-two cohomology class in `H2 G (PadicTateLine χ r)`. -/
  val : H2 G (PadicTateLine χ r)

section IntegralTateH2

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
/-- Scoped additive commutative group structure on `IntegralTateH2 G χ r`. -/
scoped instance instAddCommGroupIntegralTateH2 : AddCommGroup (IntegralTateH2 G χ r) :=
  Equiv.addCommGroup ⟨IntegralTateH2.val, IntegralTateH2.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[scoped simp] theorem integralTateH2_val_zero : (0 : IntegralTateH2 G χ r).val = 0 := rfl

@[scoped simp] theorem integralTateH2_val_add (x y : IntegralTateH2 G χ r) :
    (x + y).val = x.val + y.val := rfl

@[scoped simp] theorem integralTateH2_val_neg (x : IntegralTateH2 G χ r) :
    (-x).val = -x.val := rfl

@[scoped simp] theorem integralTateH2_val_sub (x y : IntegralTateH2 G χ r) :
    (x - y).val = x.val - y.val := rfl

/-- Scoped `ℤ_[p]`-scalar multiplication on `IntegralTateH2 G χ r`. -/
scoped instance instSMulPadicIntIntegralTateH2 : SMul ℤ_[p] (IntegralTateH2 G χ r) where
  smul c x := ⟨explicitMap2 G (PadicTateLine χ r) G (PadicTateLine χ r) (ContinuousMonoidHom.id G)
    (h2ScaleHom c) (continuous_h2ScaleHom c) (h2ScaleHom_smul G c) x.val⟩

theorem IntegralTateH2.val_smul (c : ℤ_[p]) (x : IntegralTateH2 G χ r) :
    (c • x).val =
      explicitMap2 G (PadicTateLine χ r) G (PadicTateLine χ r) (ContinuousMonoidHom.id G)
        (h2ScaleHom c) (continuous_h2ScaleHom c) (h2ScaleHom_smul G c) x.val :=
  by rfl

theorem IntegralTateH2.val_smul_mk (c : ℤ_[p]) (z : Z2 G (PadicTateLine χ r)) :
    (c • (⟨(z : H2 G (PadicTateLine χ r))⟩ : IntegralTateH2 G χ r)).val =
      (cocyclesMap2 G (PadicTateLine χ r) G (PadicTateLine χ r) (ContinuousMonoidHom.id G)
        (h2ScaleHom c) (continuous_h2ScaleHom c) (h2ScaleHom_smul G c) z :
        H2 G (PadicTateLine χ r)) :=
  explicitMap2_mk G (PadicTateLine χ r) G (PadicTateLine χ r) (ContinuousMonoidHom.id G)
    (h2ScaleHom c) (continuous_h2ScaleHom c) (h2ScaleHom_smul G c) z

/-- Scoped `ℤ_[p]`-module structure on `IntegralTateH2 G χ r`. -/
scoped instance instModulePadicIntIntegralTateH2 : Module ℤ_[p] (IntegralTateH2 G χ r) :=
  moduleOnWrappedH2 ⟨⟨IntegralTateH2.val, IntegralTateH2.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

end IntegralTateH2

/-- Projection from `IntegralTateH2 G χ r` to finite-level `H2 G (ModPowTateTwist χ r n)`. -/
@[expose] def integralTateH2Proj {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    IntegralTateH2 G χ r →+ H2 G (ModPowTateTwist χ r n) where
  toFun x := explicitMap2 G (PadicTateLine χ r) G (ModPowTateTwist χ r n)
    (ContinuousMonoidHom.id G) (padicProjModPow χ r n).toAddMonoidHom
    (continuous_padicProjModPow χ r n) (padicProjModPow_equivariant χ r n) x.val
  map_zero' := map_zero _
  map_add' x y := map_add _ x.val y.val

@[scoped simp]
theorem integralTateH2Proj_apply {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) (x : IntegralTateH2 G χ r) :
    integralTateH2Proj χ r n x =
      explicitMap2 G (PadicTateLine χ r) G (ModPowTateTwist χ r n)
        (ContinuousMonoidHom.id G) (padicProjModPow χ r n).toAddMonoidHom
        (continuous_padicProjModPow χ r n) (padicProjModPow_equivariant χ r n) x.val :=
  rfl

theorem integralTateH2Proj_smul {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) (c : ℤ_[p]) (x : IntegralTateH2 G χ r) :
    integralTateH2Proj χ r n (c • x) =
      (PadicInt.toZModPow n c).val • integralTateH2Proj χ r n x := by
  rcases x with ⟨vx⟩
  induction vx using QuotientAddGroup.induction_on with
  | H z =>
    dsimp only [integralTateH2Proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [IntegralTateH2.val_smul]
    erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, ← QuotientAddGroup.mk_nsmul]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    erw [cocyclesMap2_apply, cocyclesMap2_apply, AddSubgroup.coe_nsmul, Pi.smul_apply,
      cocyclesMap2_apply]
    apply ModPowTateTwist.ext
    let zg := (z : G × G → PadicTateLine χ r) (g, h)
    change (padicProjModPow χ r n (h2ScaleHom c zg)).val =
      (((PadicInt.toZModPow n) c).val • padicProjModPow χ r n zg).val
    rw [val_padicProjModPow, h2ScaleHom_apply, PadicTateLine.val_smul_padic, map_mul,
      ModPowTateTwist.val_nsmul, val_padicProjModPow, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem modPowReduce_integralTateH2Proj {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) {m n : ℕ} (h : m ≤ n)
    (x : IntegralTateH2 G χ r) :
    explicitMap2 G (ModPowTateTwist χ r n) G (ModPowTateTwist χ r m) (ContinuousMonoidHom.id G)
        (modPowReduce χ r h).toAddMonoidHom continuous_of_discreteTopology
        (modPowReduce_equivariant χ r h) (integralTateH2Proj χ r n x) =
      integralTateH2Proj χ r m x := by
  rcases x with ⟨vx⟩
  induction vx using QuotientAddGroup.induction_on with
  | H z =>
    dsimp only [integralTateH2Proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, k⟩ ↦ ?_))
    erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
    exact LinearMap.congr_fun (modPowReduce_comp_padicProjModPow χ r h) _

/-- Projective limit of explicit finite-level `H2 G (ModPowTateTwist χ r n)` along
`modPowReduce`. -/
@[expose] def H2ModPowInverseLimit (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : AddSubgroup (∀ n : ℕ, H2 G (ModPowTateTwist χ r n)) where
  carrier := {f | ∀ ⦃m n : ℕ⦄ (h : m ≤ n),
    explicitMap2 G (ModPowTateTwist χ r n) G (ModPowTateTwist χ r m) (ContinuousMonoidHom.id G)
      (modPowReduce χ r h).toAddMonoidHom continuous_of_discreteTopology
      (modPowReduce_equivariant χ r h) (f n) = f m}
  zero_mem' _ _ _ := map_zero _
  add_mem' {f₁ f₂} hf₁ hf₂ m n h := by rw [Pi.add_apply, Pi.add_apply, map_add, hf₁ h, hf₂ h]
  neg_mem' {f} hf m n h := by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hf h]

theorem finite_Z1_of_finite_M_and_H1 {G M : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
    [ContinuousSMul G M] [Finite M] (hH1 : Finite (H1 G M)) :
    Finite (Z1 G M) := by
  let K := (B1 G M).addSubgroupOf (Z1 G M)
  have hB1 : Finite (B1 G M) := by
    let surjMap : M → B1 G M := fun m ↦
      ⟨d0 G M m, mem_B1_iff.mpr ⟨m, fun g ↦ (d0_apply m g).symm⟩⟩
    have hsurj : Function.Surjective surjMap := by
      rintro ⟨b, hb⟩
      rcases mem_B1_iff.mp hb with ⟨m, hm⟩
      refine ⟨m, Subtype.ext (funext fun g ↦ ?_)⟩
      exact (d0_apply m g).trans (hm g)
    exact Finite.of_surjective surjMap hsurj
  have hK : Finite K := by
    let injMap : K → B1 G M := fun x ↦
      ⟨AddSubgroup.subtype (Z1 G M) x.1, AddSubgroup.mem_addSubgroupOf.mp x.2⟩
    have hinj : Function.Injective injMap := fun x y h ↦
      Subtype.ext ((AddSubgroup.subtype_injective (Z1 G M))
        (congrArg (AddSubgroup.subtype (B1 G M)) h))
    exact @Finite.of_injective _ _ hB1 injMap hinj
  have : Finite (Z1 G M ⧸ K) := hH1
  let sec : Z1 G M ⧸ K → Z1 G M := fun q ↦ Classical.choose (QuotientAddGroup.mk_surjective q)
  have hsec : ∀ q : Z1 G M ⧸ K, (sec q : Z1 G M ⧸ K) = q :=
    fun q ↦ Classical.choose_spec (QuotientAddGroup.mk_surjective q)
  let splitInj : Z1 G M → (Z1 G M ⧸ K) × K := fun z ↦
    ((z : Z1 G M ⧸ K),
      ⟨z - sec (z : Z1 G M ⧸ K), by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hsec, sub_self]⟩)
  have hsplit_inj : Function.Injective splitInj := fun z₁ z₂ h ↦ by
    have hq : (z₁ : Z1 G M ⧸ K) = (z₂ : Z1 G M ⧸ K) := congrArg Prod.fst h
    have hk : z₁ - sec (z₁ : Z1 G M ⧸ K) = z₂ - sec (z₂ : Z1 G M ⧸ K) :=
      congrArg (fun p : (Z1 G M ⧸ K) × K ↦ p.2.1) h
    rw [hq] at hk
    exact sub_left_inj.mp hk
  exact Finite.of_injective splitInj hsplit_inj

private lemma exists_partial_thread {E : ℕ → Type u} [∀ n, Nonempty (E n)]
    (τ : ∀ n : ℕ, E (n + 1) → E n) :
    ∀ (N : ℕ) (xN : E N), ∃ f : ∀ n : ℕ, E n, f N = xN ∧ ∀ n < N, τ n (f (n + 1)) = f n
  | 0, x0 =>
      ⟨fun n ↦ if h : n = 0 then h ▸ x0 else Classical.arbitrary (E n),
        by simp,
        fun _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
  | N + 1, xN1 => by
      obtain ⟨g, hgN, hg⟩ := exists_partial_thread τ N (τ N xN1)
      let f : ∀ n : ℕ, E n := fun n ↦ if h : n = N + 1 then h ▸ xN1 else g n
      refine ⟨f, by simp [f], fun n hn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · have hn1 : n + 1 ≠ N + 1 := by omega
        have hn0 : n ≠ N + 1 := by omega
        simpa only [f, hn1, hn0, ↓reduceDIte] using hg n hlt
      · have hn0 : n ≠ n + 1 := by omega
        simpa only [f, ↓reduceDIte, hn0] using hgN.symm

/-- Every inverse tower of nonempty finite types indexed by `ℕ` has a nonempty inverse limit. -/
theorem nonempty_inverseLimit_of_finite_nonempty (E : ℕ → Type u)
    [∀ n, Finite (E n)] [∀ n, Nonempty (E n)] (τ : ∀ n : ℕ, E (n + 1) → E n) :
    ∃ x : ∀ n : ℕ, E n, ∀ n : ℕ, τ n (x (n + 1)) = x n := by
  let instTop : ∀ n, TopologicalSpace (E n) := fun _ ↦ ⊥
  have : ∀ n, DiscreteTopology (E n) := fun _ ↦ ⟨rfl⟩
  have : ∀ n, CompactSpace (E n) := fun _ ↦ Finite.compactSpace
  have : ∀ n, T2Space (E n) := fun _ ↦ DiscreteTopology.toT2Space
  let S : ℕ → Set (∀ n : ℕ, E n) := fun N ↦ {x | ∀ n < N, τ n (x (n + 1)) = x n}
  have hclosed : ∀ N, IsClosed (S N) := fun N ↦ by
    have hS : S N = ⋂ (n : ℕ) (_ : n < N), {x | τ n (x (n + 1)) = x n} := by
      ext x
      simp [S]
    rw [hS]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply (n + 1)))
        (continuous_apply n)
  have hanti : ∀ N, S (N + 1) ⊆ S N := fun N x hx n hn ↦ hx n (Nat.lt_succ_of_lt hn)
  have hne : ∀ N, (S N).Nonempty := fun N ↦ by
    obtain ⟨f, _, hf⟩ := exists_partial_thread τ N (Classical.arbitrary (E N))
    exact ⟨f, hf⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hanti hne (hclosed 0).isCompact hclosed
  exact ⟨x, fun n ↦ Set.mem_iInter.mp hx (n + 1) n (Nat.lt_succ_self n)⟩

/-- **Explicit Projective-Limit Theorem for `IntegralTateH2`**: whenever finite-level explicit
`H1 G (ModPowTateTwist χ r n)` is finite for all $n$, the canonical projection map identifies
`IntegralTateH2 G χ r` additively with `H2ModPowInverseLimit G χ r`. -/
@[expose] def integralTateH2EquivInverseLimit {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (hfin : ∀ n : ℕ, Finite (H1 G (ModPowTateTwist χ r n))) :
    IntegralTateH2 G χ r ≃+ H2ModPowInverseLimit G χ r := by
  let toLim : IntegralTateH2 G χ r →+ H2ModPowInverseLimit G χ r :=
    { toFun := fun x ↦ ⟨fun n ↦ integralTateH2Proj χ r n x,
        fun m n h ↦ modPowReduce_integralTateH2Proj χ r h x⟩
      map_zero' := Subtype.ext (funext fun n ↦ map_zero (integralTateH2Proj χ r n))
      map_add' := fun x y ↦ Subtype.ext (funext fun n ↦ map_add (integralTateH2Proj χ r n) x y) }
  have hinj : Function.Injective toLim := by
    refine (injective_iff_map_eq_zero toLim).mpr fun x hx ↦ ?_
    rcases x with ⟨vx⟩
    induction vx using QuotientAddGroup.induction_on with
    | H z =>
      ext1
      change QuotientAddGroup.mk z = (0 : H2 G (PadicTateLine χ r))
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      have hproj0 : ∀ n : ℕ, integralTateH2Proj χ r n ⟨QuotientAddGroup.mk z⟩ = 0 :=
        fun n ↦ congrFun (congrArg Subtype.val hx) n
      let E : ℕ → Type u := fun n ↦
        {b : C1 G (ModPowTateTwist χ r n) //
          d1 G (ModPowTateTwist χ r n) b.1 =
            fun q : G × G ↦ padicProjModPow χ r n ((z : G × G → PadicTateLine χ r) q)}
      have hE_ne : ∀ n : ℕ, Nonempty (E n) := fun n ↦ by
        have h0 := hproj0 n
        dsimp only [integralTateH2Proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h0
        erw [explicitMap2_mk] at h0
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, mem_B2_iff] at h0
        rcases h0 with ⟨b, hbC1, hbd1⟩
        refine ⟨⟨⟨b, mem_C1_iff.mpr hbC1⟩, hbd1.trans (funext fun ⟨g, h⟩ ↦ ?_)⟩⟩
        erw [cocyclesMap2_apply]
        rfl
      have hE_fin : ∀ n : ℕ, Finite (E n) := fun n ↦ by
        have hZ1_fin : Finite (Z1 G (ModPowTateTwist χ r n)) :=
          finite_Z1_of_finite_M_and_H1 (hfin n)
        let b₀ : E n := Classical.choice (hE_ne n)
        let diffMap : E n → Z1 G (ModPowTateTwist χ r n) := fun b ↦
          ⟨b.1.1 - b₀.1.1, by
            rw [mem_Z1_iff]
            refine ⟨(mem_C1_iff.mp b.1.2).sub (mem_C1_iff.mp b₀.1.2), ?_⟩
            rw [← d1_apply_eq_zero_iff, map_sub, b.2, b₀.2, sub_self]⟩
        have hdiff_inj : Function.Injective diffMap := fun b₁ b₂ h ↦ by
          apply Subtype.ext
          apply Subtype.ext
          have heq : b₁.1.1 - b₀.1.1 = b₂.1.1 - b₀.1.1 := congrArg Subtype.val h
          exact sub_left_inj.mp heq
        exact @Finite.of_injective _ _ hZ1_fin diffMap hdiff_inj
      let τ : ∀ n : ℕ, E (n + 1) → E n := fun n b ↦
        ⟨⟨fun g ↦ modPowReduce χ r (Nat.le_succ n) (b.1.1 g),
            mem_C1_iff.mpr (continuous_of_discreteTopology.comp (mem_C1_iff.mp b.1.2))⟩, by
          funext ⟨g, h⟩
          have hd1 : d1 G (ModPowTateTwist χ r n)
              (fun g' ↦ modPowReduce χ r (Nat.le_succ n) (b.1.1 g')) (g, h) =
            modPowReduce χ r (Nat.le_succ n)
              (d1 G (ModPowTateTwist χ r (n + 1)) b.1.1 (g, h)) := by
            simp [d1_apply, map_add, map_sub, modPowReduce_equivariant]
          rw [hd1, b.2]
          exact LinearMap.congr_fun (modPowReduce_comp_padicProjModPow χ r (Nat.le_succ n))
            ((z : G × G → PadicTateLine χ r) (g, h))⟩
      obtain ⟨bFam, hbFam⟩ := @nonempty_inverseLimit_of_finite_nonempty E hE_fin hE_ne τ
      have hbFam_le : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (g : G),
          modPowReduce χ r h ((bFam n).1.1 g) = (bFam m).1.1 g := by
        intro m n h g
        induction n, h using Nat.le_induction with
        | base => simp [modPowReduce_self]
        | succ k hmk ih =>
          have hstep : modPowReduce χ r (Nat.le_succ k) ((bFam (k + 1)).1.1 g) = (bFam k).1.1 g :=
            congrFun (congrArg (fun e : E k ↦ e.1.1) (hbFam k)) g
          rw [← ih, ← hstep]
          exact (LinearMap.congr_fun
            (modPowReduce_comp_modPowReduce χ r hmk (Nat.le_succ k))
            ((bFam (k + 1)).1.1 g)).symm
      let bLim : G → PadicTateLine χ r := fun g ↦
        (padicToInverseLimitHomeomorph χ r).symm
          ⟨fun n ↦ (bFam n).1.1 g, fun m n h ↦ hbFam_le h g⟩
      have hbLim_cont : Continuous bLim :=
        (padicToInverseLimitHomeomorph χ r).symm.continuous.comp
          ((continuous_pi fun n ↦ mem_C1_iff.mp (bFam n).1.2).subtype_mk _)
      have hbLim_proj : ∀ (n : ℕ) (g : G), padicProjModPow χ r n (bLim g) = (bFam n).1.1 g := by
        intro n g
        change ((padicToInverseLimitEquiv χ r (bLim g)).1 n) = (bFam n).1.1 g
        exact congrFun (congrArg Subtype.val
          ((padicToInverseLimitEquiv χ r).apply_symm_apply _)) n
      rw [mem_B2_iff]
      refine ⟨bLim, hbLim_cont, funext fun ⟨g, h⟩ ↦ ?_⟩
      apply (padicToInverseLimitEquiv χ r).injective
      apply Subtype.ext
      funext n
      change padicProjModPow χ r n (d1 G (PadicTateLine χ r) bLim (g, h)) =
        padicProjModPow χ r n ((z : G × G → PadicTateLine χ r) (g, h))
      have hd1_proj : padicProjModPow χ r n (d1 G (PadicTateLine χ r) bLim (g, h)) =
          d1 G (ModPowTateTwist χ r n) (bFam n).1.1 (g, h) := by
        simp [d1_apply, map_add, map_sub, padicProjModPow_equivariant, hbLim_proj]
      rw [hd1_proj, (bFam n).2]
  have hsurj : Function.Surjective toLim := by
    rintro ⟨cFam, hcFam⟩
    let zRaw : ∀ n : ℕ, Z2 G (ModPowTateTwist χ r n) :=
      fun n ↦ Classical.choose (QuotientAddGroup.mk_surjective (cFam n))
    have hzRaw : ∀ n : ℕ, (zRaw n : H2 G (ModPowTateTwist χ r n)) = cFam n :=
      fun n ↦ Classical.choose_spec (QuotientAddGroup.mk_surjective (cFam n))
    let sec : ∀ n : ℕ, ModPowTateTwist χ r n → ModPowTateTwist χ r (n + 1) :=
      fun n y ↦ Classical.choose (modPowReduce_surjective χ r (Nat.le_succ n) y)
    have hsec : ∀ (n : ℕ) (y : ModPowTateTwist χ r n),
        modPowReduce χ r (Nat.le_succ n) (sec n y) = y :=
      fun n y ↦ Classical.choose_spec (modPowReduce_surjective χ r (Nat.le_succ n) y)
    have hex_step : ∀ (n : ℕ) (zn : Z2 G (ModPowTateTwist χ r n)),
        (zn : H2 G (ModPowTateTwist χ r n)) = cFam n →
        ∃ zn1 : Z2 G (ModPowTateTwist χ r (n + 1)),
          (zn1 : H2 G (ModPowTateTwist χ r (n + 1))) = cFam (n + 1) ∧
          ∀ q : G × G, modPowReduce χ r (Nat.le_succ n) (zn1.1 q) = zn.1 q := by
      intro n zn hzn
      have hcompat : explicitMap2 G (ModPowTateTwist χ r (n + 1)) G (ModPowTateTwist χ r n)
          (ContinuousMonoidHom.id G) (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom
          continuous_of_discreteTopology (modPowReduce_equivariant χ r (Nat.le_succ n))
          (zRaw (n + 1) : H2 G (ModPowTateTwist χ r (n + 1))) =
          (zn : H2 G (ModPowTateTwist χ r n)) := by
        rw [hzRaw (n + 1), hzn]
        exact hcFam (Nat.le_succ n)
      erw [explicitMap2_mk] at hcompat
      rw [QuotientAddGroup.eq] at hcompat
      have hB2 : (-(cocyclesMap2 G (ModPowTateTwist χ r (n + 1)) G (ModPowTateTwist χ r n)
          (ContinuousMonoidHom.id G) (modPowReduce χ r (Nat.le_succ n)).toAddMonoidHom
          continuous_of_discreteTopology (modPowReduce_equivariant χ r (Nat.le_succ n))
          (zRaw (n + 1))).1 + zn.1) ∈ B2 G (ModPowTateTwist χ r n) :=
        AddSubgroup.mem_addSubgroupOf.mp hcompat
      rcases mem_B2_iff.mp hB2 with ⟨b, hb_cont, hbd1⟩
      let bLift : G → ModPowTateTwist χ r (n + 1) := fun g ↦ sec n (b g)
      have hbLift_cont : Continuous bLift :=
        (continuous_of_discreteTopology (f := sec n)).comp hb_cont
      have hbLift_B2 : d1 G (ModPowTateTwist χ r (n + 1)) bLift ∈
          B2 G (ModPowTateTwist χ r (n + 1)) :=
        mem_B2_iff.mpr ⟨bLift, hbLift_cont, rfl⟩
      let bCocycle : Z2 G (ModPowTateTwist χ r (n + 1)) :=
        ⟨d1 G (ModPowTateTwist χ r (n + 1)) bLift, B2_le_Z2 G _ hbLift_B2⟩
      let zn1 : Z2 G (ModPowTateTwist χ r (n + 1)) := zRaw (n + 1) + bCocycle
      refine ⟨zn1, ?_, fun ⟨g, h⟩ ↦ ?_⟩
      · change ((zRaw (n + 1) + bCocycle : Z2 G _) : H2 G _) = cFam (n + 1)
        rw [QuotientAddGroup.mk_add, hzRaw (n + 1),
          (QuotientAddGroup.eq_zero_iff bCocycle).mpr
            (AddSubgroup.mem_addSubgroupOf.mpr hbLift_B2),
          add_zero]
      · have hd1 : modPowReduce χ r (Nat.le_succ n)
            (d1 G (ModPowTateTwist χ r (n + 1)) bLift (g, h)) =
            d1 G (ModPowTateTwist χ r n) b (g, h) := by
          simp [d1_apply, map_add, map_sub, modPowReduce_equivariant, bLift, hsec]
        change modPowReduce χ r (Nat.le_succ n)
          ((zRaw (n + 1)).1 (g, h) + d1 G _ bLift (g, h)) = zn.1 (g, h)
        rw [map_add, hd1, hbd1]
        erw [Pi.add_apply, Pi.neg_apply, cocyclesMap2_apply]
        change modPowReduce χ r (Nat.le_succ n) ((zRaw (n + 1)).1 (g, h)) +
          (-modPowReduce χ r (Nat.le_succ n) ((zRaw (n + 1)).1 (g, h)) + zn.1 (g, h)) =
          zn.1 (g, h)
        abel
    let buildZ : ∀ n : ℕ,
        {zn : Z2 G (ModPowTateTwist χ r n) // (zn : H2 G (ModPowTateTwist χ r n)) = cFam n} :=
      Nat.rec ⟨zRaw 0, hzRaw 0⟩ fun n prev ↦
        ⟨Classical.choose (hex_step n prev.1 prev.2),
          (Classical.choose_spec (hex_step n prev.1 prev.2)).1⟩
    have hbuild_step : ∀ (n : ℕ) (q : G × G),
        modPowReduce χ r (Nat.le_succ n) ((buildZ (n + 1)).1.1 q) = (buildZ n).1.1 q :=
      fun n q ↦ (Classical.choose_spec (hex_step n (buildZ n).1 (buildZ n).2)).2 q
    have hbuild_le : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (q : G × G),
        modPowReduce χ r h ((buildZ n).1.1 q) = (buildZ m).1.1 q := by
      intro m n h q
      induction n, h using Nat.le_induction with
      | base => simp [modPowReduce_self]
      | succ k hmk ih =>
        rw [← ih, ← hbuild_step k q]
        exact (LinearMap.congr_fun
          (modPowReduce_comp_modPowReduce χ r hmk (Nat.le_succ k))
          ((buildZ (k + 1)).1.1 q)).symm
    let zLimFun : G × G → PadicTateLine χ r := fun q ↦
      (padicToInverseLimitHomeomorph χ r).symm
        ⟨fun n ↦ (buildZ n).1.1 q, fun m n h ↦ hbuild_le h q⟩
    have hzLim_cont : Continuous zLimFun :=
      (padicToInverseLimitHomeomorph χ r).symm.continuous.comp
        ((continuous_pi fun n ↦ (mem_Z2_iff.mp (buildZ n).1.2).1).subtype_mk _)
    have hzLim_proj : ∀ (n : ℕ) (q : G × G),
        padicProjModPow χ r n (zLimFun q) = (buildZ n).1.1 q := by
      intro n q
      change ((padicToInverseLimitEquiv χ r (zLimFun q)).1 n) = (buildZ n).1.1 q
      exact congrFun (congrArg Subtype.val
        ((padicToInverseLimitEquiv χ r).apply_symm_apply _)) n
    have hzLim_Z2 : zLimFun ∈ Z2 G (PadicTateLine χ r) := by
      rw [mem_Z2_iff]
      refine ⟨hzLim_cont, ?_⟩
      rw [← d2_apply_eq_zero_iff]
      funext ⟨g, h, j⟩
      apply (padicToInverseLimitEquiv χ r).injective
      dsimp only [Pi.zero_apply]
      rw [map_zero]
      apply Subtype.ext
      funext n
      change padicProjModPow χ r n (d2 G (PadicTateLine χ r) zLimFun (g, h, j)) = 0
      have hd2_proj : padicProjModPow χ r n (d2 G (PadicTateLine χ r) zLimFun (g, h, j)) =
          d2 G (ModPowTateTwist χ r n) (buildZ n).1.1 (g, h, j) := by
        simp [d2_apply, map_add, map_sub, padicProjModPow_equivariant, hzLim_proj]
      rw [hd2_proj]
      exact congrFun (d2_apply_eq_zero_iff.mpr (mem_Z2_iff.mp (buildZ n).1.2).2) (g, h, j)
    let zLim : Z2 G (PadicTateLine χ r) := ⟨zLimFun, hzLim_Z2⟩
    refine ⟨⟨(zLim : H2 G (PadicTateLine χ r))⟩, Subtype.ext (funext fun n ↦ ?_)⟩
    change integralTateH2Proj χ r n ⟨(zLim : H2 G (PadicTateLine χ r))⟩ = cFam n
    dsimp only [integralTateH2Proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    erw [explicitMap2_mk]
    rw [← (buildZ n).2]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    erw [cocyclesMap2_apply]
    exact hzLim_proj n (g, h)
  exact AddEquiv.ofBijective toLim ⟨hinj, hsurj⟩

end ExplicitInverseLimit

section LocalIntegralEquiv

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- **Local Integral Tate–Hasse Invariant Isomorphism**:
$\mathrm{inv}_F : H^2_{\mathrm{cont}}(G_F, \mathbb{Z}_p(1)) \xrightarrow{\sim}_{\mathbb{Z}_p}
\mathbb{Z}_p$ over any characteristic-zero nonarchimedean local field $F$. -/
@[expose] def localIntegralHasseLinearEquiv {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ) :
    IntegralTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1
      ≃ₗ[ℤ_[p]] ℤ_[p] := by
  let eH2 := integralTateH2EquivInverseLimit (continuousLocalCyclotomicCharacter p F) 1
    (finite_local_H1_modPowTateTwist (p := p) (F := F))
  let limToPadic : H2ModPowInverseLimit (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1 ≃+ PadicInt.inverseLimit p :=
    { toFun := fun f ↦ ⟨fun n ↦ localModPowHasseEquiv hζ n (f.1 n),
        PadicInt.mem_inverseLimit_iff.mpr fun m n h ↦ by
          change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
              (localModPowHasseEquiv hζ n (f.1 n)) =
            localModPowHasseEquiv hζ m (f.1 m)
          rw [localModPowHasseEquiv_reduce hζ h, f.2 h]⟩
      invFun := fun y ↦ ⟨fun n ↦ (localModPowHasseEquiv hζ n).symm (y.1 n),
        fun m n h ↦ by
          apply (localModPowHasseEquiv hζ m).injective
          rw [AddEquiv.apply_symm_apply, ← localModPowHasseEquiv_reduce hζ h,
            AddEquiv.apply_symm_apply]
          simpa [ZMod.castHom_apply] using (PadicInt.mem_inverseLimit_iff.mp y.2) h⟩
      left_inv := fun f ↦ Subtype.ext <|
        funext fun n ↦ (localModPowHasseEquiv hζ n).symm_apply_apply _
      right_inv := fun y ↦ Subtype.ext <|
        funext fun n ↦ (localModPowHasseEquiv hζ n).apply_symm_apply _
      map_add' := fun f₁ f₂ ↦ Subtype.ext <|
        funext fun n ↦ map_add (localModPowHasseEquiv hζ n) _ _ }
  let addEq : IntegralTateH2 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1 ≃+ ℤ_[p] :=
    (eH2.trans limToPadic).trans (PadicInt.inverseLimitRingEquiv p).symm.toAddEquiv
  have hproj : ∀ (n : ℕ) (y : IntegralTateH2 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1),
      PadicInt.toZModPow n (addEq y) =
        localModPowHasseEquiv hζ n
          (integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 n y) := by
    intro n y
    change PadicInt.toZModPow n ((PadicInt.inverseLimitRingEquiv p).symm (limToPadic (eH2 y))) = _
    rw [PadicInt.inverseLimitRingEquiv_symm_apply, ← RingHom.comp_apply,
      PadicInt.toZModPow_fromInverseLimit, PadicInt.inverseLimit.proj_apply]
    rfl
  exact
    { addEq with
      map_smul' := fun c x ↦ by
        apply PadicInt.ext_of_toZModPow.mp
        intro n
        change PadicInt.toZModPow n (addEq (c • x)) = PadicInt.toZModPow n (c * addEq x)
        rw [hproj n (c • x), map_mul, hproj n x, integralTateH2Proj_smul, map_nsmul,
          nsmul_eq_mul, ZMod.natCast_zmod_val] }

@[scoped simp]
theorem toZModPow_localIntegralHasseLinearEquiv {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ) (n : ℕ)
    (x : IntegralTateH2 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1) :
    PadicInt.toZModPow n (localIntegralHasseLinearEquiv hζ x) =
      localModPowHasseEquiv hζ n
        (integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 n x) := by
  change PadicInt.toZModPow n
      ((PadicInt.inverseLimitRingEquiv p).symm
        ⟨fun k ↦ localModPowHasseEquiv hζ k
          (integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 k x),
         PadicInt.mem_inverseLimit_iff.mpr fun m k h ↦ by
           change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
               (localModPowHasseEquiv hζ k _) = _
           rw [localModPowHasseEquiv_reduce hζ h, modPowReduce_integralTateH2Proj]⟩) = _
  rw [PadicInt.inverseLimitRingEquiv_symm_apply, ← RingHom.comp_apply,
    PadicInt.toZModPow_fromInverseLimit, PadicInt.inverseLimit.proj_apply]

end LocalIntegralEquiv

end LocalIntegralHasse

/-! ### 4. Concrete `0`-Axiom Integral Local Hasse Producers over $\mathbb{Q}_q$ -/

section ConcreteIntegralProducers

/-- Chosen compatible $p$-power root-of-unity tower in `SeparableClosure ℚ_[q]`. -/
@[expose] def chosenPadicCompatibleRoots (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    ℕ → SeparableClosure ℚ_[q] :=
  Classical.choose (exists_isCompatibleRootTower p (SeparableClosure ℚ_[q]))

theorem isCompatibleRootTower_chosenPadicCompatibleRoots (p q : ℕ) [Fact p.Prime]
    [Fact q.Prime] :
    IsCompatibleRootTower p (chosenPadicCompatibleRoots p q) :=
  Classical.choose_spec (exists_isCompatibleRootTower p (SeparableClosure ℚ_[q]))

/-- First concrete standard-axiom integral local $H^2(\mathbb{Q}_q, \mathbb{Z}_p(1))$ producer: the
fundamental class of Hasse invariant $1 \in \mathbb{Z}_p$. -/
@[expose] def integralLocalFundamentalClass (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    IntegralTateH2 (Field.absoluteGaloisGroup ℚ_[q])
      (continuousLocalCyclotomicCharacter p ℚ_[q]) 1 :=
  (localIntegralHasseLinearEquiv (isCompatibleRootTower_chosenPadicCompatibleRoots p q)).symm 1

/-- Second concrete standard-axiom integral local $H^2(\mathbb{Q}_q, \mathbb{Z}_p(1))$ producer: the
$p$-scaled local class of Hasse invariant $p \in \mathbb{Z}_p$. -/
@[expose] def integralLocalScaledClass (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    IntegralTateH2 (Field.absoluteGaloisGroup ℚ_[q])
      (continuousLocalCyclotomicCharacter p ℚ_[q]) 1 :=
  (localIntegralHasseLinearEquiv (isCompatibleRootTower_chosenPadicCompatibleRoots p q)).symm
    (p : ℤ_[p])

/-- Non-vanishing and distinctness of `integralLocalFundamentalClass` and
`integralLocalScaledClass` across all rational primes $(p, q)$. -/
theorem integralLocalHasse_producers_distinct_nonzero (p q : ℕ) [hp : Fact p.Prime]
    [Fact q.Prime] :
    integralLocalFundamentalClass p q ≠ 0 ∧
      integralLocalScaledClass p q ≠ 0 ∧
      integralLocalFundamentalClass p q ≠ integralLocalScaledClass p q := by
  let e := localIntegralHasseLinearEquiv (isCompatibleRootTower_chosenPadicCompatibleRoots p q)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (1 : ℤ_[p]) = 0 := by
      simpa [integralLocalFundamentalClass] using congrArg e h
    exact one_ne_zero h1
  · have hp0 : (p : ℤ_[p]) = 0 := by
      simpa [integralLocalScaledClass] using congrArg e h
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) hp0
  · have h1p : (1 : ℤ_[p]) = (p : ℤ_[p]) := by
      simpa [integralLocalFundamentalClass, integralLocalScaledClass] using congrArg e h
    exact hp.out.ne_one (Nat.cast_injective (R := ℤ_[p]) (by simpa using h1p.symm))

/-- Closed `0`-binder compatible $3$-power root tower in `SeparableClosure ℚ_[2]`. -/
@[expose] def ternaryTwoCompatibleRoots : ℕ → SeparableClosure ℚ_[2] :=
  chosenPadicCompatibleRoots 3 2

/-- Verification of `IsCompatibleRootTower` on the closed `0`-binder `ternaryTwoCompatibleRoots`. -/
theorem isCompatibleRootTower_ternaryTwoCompatibleRoots :
    IsCompatibleRootTower 3 ternaryTwoCompatibleRoots :=
  isCompatibleRootTower_chosenPadicCompatibleRoots 3 2

/-- First closed `0`-binder ground `IntegralTateH2` producer over $\mathbb{Q}_2$ at $p = 3$. -/
@[expose] def integralTernaryFundamentalClassTwo :
    IntegralTateH2 (Field.absoluteGaloisGroup ℚ_[2])
      (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 :=
  integralLocalFundamentalClass 3 2

/-- Second closed `0`-binder ground `IntegralTateH2` producer over $\mathbb{Q}_2$ at $p = 3$. -/
@[expose] def integralTernaryScaledClassTwo :
    IntegralTateH2 (Field.absoluteGaloisGroup ℚ_[2])
      (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 :=
  integralLocalScaledClass 3 2

/-- Non-vanishing and distinctness of the closed `0`-binder `IntegralTateH2` ground producers. -/
theorem integralTernaryClassesTwo_distinct_nonzero :
    integralTernaryFundamentalClassTwo ≠ 0 ∧
      integralTernaryScaledClassTwo ≠ 0 ∧
      integralTernaryFundamentalClassTwo ≠ integralTernaryScaledClassTwo :=
  integralLocalHasse_producers_distinct_nonzero 3 2

end ConcreteIntegralProducers

end PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw

end
