/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.GlobalEulerPoincare
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Prescription
import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.FiniteModule
import TauCeti.NumberTheory.LocalField.Frobenius
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Local Tate Duality, Tame Unramified Twists, and Poitou–Tate Cardinality Algebra

Cartier–Kummer duality, local Tate duality, local Euler characteristic formulas, tame unramified
local $H^0$ and $H^2$ orders, genuine global-to-local restriction homomorphisms, Tate–Shafarevich
groups $\Sha^1_S$ and $\Sha^2_S$, and finite-abelian exact-sequence cardinality identities for
continuous mod-$p^n$ Tate twists under standard Lean axioms.

## Main definitions

* `modPowTateTwistOneEquivKummerCoeff`, `internalHomCharModPowTwistEquiv` (in
  `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality`):
  $G_K$-equivariant Cartier–Kummer identification $(\mathbb{Z}/p^n)(1) \simeq \mu_{p^n}$ and
  internal-Hom duality
  $\mathrm{Hom}((\mathbb{Z}/p^n)(i), (\mathbb{Z}/p^n)(1)) \simeq (\mathbb{Z}/p^n)(1 - i)$.
* `RestrictedAction`, `localCohomologyRes0`, `localCohomologyRes1`, `localCohomologyRes2`:
  continuous global-to-local restriction maps
  $H^k(G_{F, S}, M) \to H^k(G_{F_v}, M)$ for $k \in \{0, 1, 2\}$.
* `shaOneS`, `shaTwoS`:
  genuine Tate–Shafarevich subgroups $\Sha^1_S(F, M)$ and $\Sha^2_S(F, M)$.

## Main results

* `natCard_h2_modPowTateTwist_eq_h0_dual`:
  local Tate duality $\#H^2(G_K, (\mathbb{Z}/p^n)(i)) = \#H^0(G_K, (\mathbb{Z}/p^n)(1 - i))$.
* `natCard_h1_modPowTateTwist_of_finitePadicExtension`,
  `natCard_h1_modPowTateTwist_at_p`, `natCard_h1_modPowTateTwist_away_from_p`:
  local Euler characteristic formulas over finite extensions of $\mathbb{Q}_\ell$.
* `natCard_h0_tameUnramifiedTwist`, `natCard_h2_tameUnramifiedTwist`:
  tame unramified local $H^0$ and $H^2$ orders at finite places $v \nmid p$.
* `shaOneS_antitone`, `shaTwoS_antitone`, `natCard_exactFourTerm_alternating`,
  `natCard_exactNineTerm_alternating`, `natCard_shaTwo_primeEnlargement_eq`:
  monotonicity of $\Sha^1_S, \Sha^2_S$ and alternating-cardinality identities for exact sequences.

## References

* J. Tate, *Duality theorems in Galois cohomology over number fields*, Proc. Internat. Congr.
  Math. (Stockholm, 1962), pp. 288–295.
* J. S. Milne, *Arithmetic Duality Theorems*, Perspect. Math. 1, Academic Press, 1986.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Grundlehren Math.
  Wiss. 323, Springer, 2008.
-/

public section
noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality

open IsDedekindDomain NumberField TauCeti
open NumberTheory.Galois NumberTheory.GaloisRep
open scoped NumberField Pointwise

/-! ### 1. Cartier–Kummer duality and local Euler characteristic for `ModPowTateTwist` -/

section CartierKummerAndLocalDuality

private lemma charModPowTwist_val_nsmul {G : Type*} [Monoid G] [TopologicalSpace G]
    {p : ℕ} [Fact p.Prime] {χ : G →ₜ* ℤ_[p]ˣ} {n : ℕ} {i : ℤ}
    (k : ℕ) (x : CharModPowTwist p χ n i) :
    (k • x).val = k • x.val := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, CharModPowTwist.add_val, ih]

private def charModPowTwistZModEquiv {G : Type*} [Monoid G] [TopologicalSpace G]
    {p : ℕ} [Fact p.Prime] {χ : G →ₜ* ℤ_[p]ˣ} {n : ℕ} {i : ℤ} :
    CharModPowTwist p χ n i ≃+ ZMod (p ^ n) where
  toFun := CharModPowTwist.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Any field `K` of characteristic `0` admits a primitive `m`-th root of unity in its
separable closure `SeparableClosure K` whenever `m ≠ 0`. -/
theorem exists_isPrimitiveRoot_separableClosure (K : Type*) [Field K] [CharZero K]
    (m : ℕ) (hm : m ≠ 0) :
    ∃ ζ : (SeparableClosure K)ˣ, IsPrimitiveRoot ζ m := by
  have : NeZero (m : SeparableClosure K) := ⟨Nat.cast_ne_zero.mpr hm⟩
  have hsep : (Polynomial.cyclotomic m (SeparableClosure K)).Separable :=
    Polynomial.separable_cyclotomic m (SeparableClosure K)
  have hdeg : (Polynomial.cyclotomic m (SeparableClosure K)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero m _),
      Polynomial.natDegree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)).ne'
  obtain ⟨ζ, hζ⟩ := IsSepClosed.exists_root (Polynomial.cyclotomic m (SeparableClosure K)) hdeg hsep
  have hprim : IsPrimitiveRoot ζ m := (Polynomial.isRoot_cyclotomic_iff).mp hζ
  exact ⟨(isUnit_iff_ne_zero.mpr (hprim.ne_zero hm)).unit, IsPrimitiveRoot.coe_units_iff.mp hprim⟩

/-- Additive equivalence `ModPowTateTwist K p n 1 ≃+ KummerCoeff K (p ^ n)` obtained by
choosing a primitive `p ^ n`-th root of unity in `SeparableClosure K`. -/
def modPowTateTwistOneEquivKummerCoeff (K : Type*) [Field K] [CharZero K]
    (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ModPowTateTwist K p n 1 ≃+ KummerCoeff K (p ^ n) :=
  let hne : p ^ n ≠ 0 := pow_ne_zero n hp.out.ne_zero
  let _instNeZero : NeZero (p ^ n) := ⟨hne⟩
  let hζ : IsPrimitiveRoot (exists_isPrimitiveRoot_separableClosure K (p ^ n) hne).choose (p ^ n) :=
    (exists_isPrimitiveRoot_separableClosure K (p ^ n) hne).choose_spec
  charModPowTwistZModEquiv.trans hζ.zmodEquivRootsOfUnity

/-- `modPowTateTwistOneEquivKummerCoeff` is `AbsoluteGaloisGroup K`-equivariant. -/
theorem modPowTateTwistOneEquivKummerCoeff_smul (K : Type*) [Field K] [CharZero K]
    (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (g : AbsoluteGaloisGroup K)
    (x : ModPowTateTwist K p n 1) :
    modPowTateTwistOneEquivKummerCoeff K p n (g • x) =
      g • modPowTateTwistOneEquivKummerCoeff K p n x := by
  have hne : p ^ n ≠ 0 := pow_ne_zero n hp.out.ne_zero
  have : NeZero (p ^ n) := ⟨hne⟩
  let hζ : IsPrimitiveRoot (exists_isPrimitiveRoot_separableClosure K (p ^ n) hne).choose (p ^ n) :=
    (exists_isPrimitiveRoot_separableClosure K (p ^ n) hne).choose_spec
  have hcyc : localCyclotomicCharacter p K ((absoluteGaloisGroupRestrictEquiv K).symm g) =
      padicCyclotomicChar p K g := by
    rw [padicCyclotomicChar_def]
    change localCyclotomicCharacter p K ((absoluteGaloisGroupRestrictEquiv K).symm g) =
      continuousLocalCyclotomicCharacter p K ((absoluteGaloisGroupRestrictEquiv K).symm g)
    rw [continuousLocalCyclotomicCharacter_apply]
  have hsmul : g • modPowTateTwistOneEquivKummerCoeff K p n x =
      ((PadicInt.toZModPow n ((padicCyclotomicChar p K g : ℤ_[p]ˣ) : ℤ_[p])).val) •
        modPowTateTwistOneEquivKummerCoeff K p n x := by
    rw [TauCeti.smul_kummerCoeff_eq_nsmul_localCyclotomicCharacter g _, hcyc]
  rw [hsmul]
  apply (hζ.zmodEquivRootsOfUnity).symm.injective
  simp only [modPowTateTwistOneEquivKummerCoeff, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply, map_nsmul]
  change (g • x).val =
    ((PadicInt.toZModPow n ((padicCyclotomicChar p K g : ℤ_[p]ˣ) : ℤ_[p])).val) • x.val
  rw [CharModPowTwist.smul_group_val, zpow_one, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- `AbsoluteGaloisGroup K`-equivariant homomorphism
`ModPowTateTwist K p n 1 →+[AbsoluteGaloisGroup K] KummerCoeff K (p ^ n)`. -/
def modPowTateTwistOneToKummerCoeff (K : Type*) [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ModPowTateTwist K p n 1 →+[AbsoluteGaloisGroup K] KummerCoeff K (p ^ n) where
  toAddMonoidHom := (modPowTateTwistOneEquivKummerCoeff K p n).toAddMonoidHom
  map_smul' g x := modPowTateTwistOneEquivKummerCoeff_smul K p n g x

theorem modPowTateTwistOneToKummerCoeff_bijective (K : Type*) [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Bijective (modPowTateTwistOneToKummerCoeff K p n) :=
  (modPowTateTwistOneEquivKummerCoeff K p n).bijective

/-- Additive equivalence
`InternalHom G (CharModPowTwist p χ n i) (CharModPowTwist p χ n 1) ≃+ CharModPowTwist p χ n (1 - i)`
evaluating a homomorphism at `1 : ZMod (p ^ n)`. -/
def internalHomCharModPowTwistEquiv (G : Type*) [Group G] [TopologicalSpace G]
    {p : ℕ} [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (n : ℕ) (i : ℤ) :
    InternalHom G (CharModPowTwist p χ n i) (CharModPowTwist p χ n 1) ≃+
      CharModPowTwist p χ n (1 - i) where
  toFun φ := ⟨(φ.toAddMonoidHom ⟨1⟩).val⟩
  invFun a := InternalHom.of G
    { toFun := fun x ↦ ⟨x.val * a.val⟩
      map_zero' := by ext; simp
      map_add' := fun x y ↦ by ext; simp [add_mul] }
  left_inv φ := by
    ext x
    have hx : x = x.val.val • (⟨1⟩ : CharModPowTwist p χ n i) := by
      ext
      rw [charModPowTwist_val_nsmul]
      change x.val = x.val.val • (1 : ZMod (p ^ n))
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_rhs => rw [hx, map_nsmul]
    change x.val * (φ.toAddMonoidHom ⟨1⟩).val =
      (x.val.val • (φ.toAddMonoidHom ⟨1⟩ : CharModPowTwist p χ n 1)).val
    rw [charModPowTwist_val_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  right_inv a := by ext; simp
  map_add' φ ψ := by ext; simp

/-- `internalHomCharModPowTwistEquiv` is `G`-equivariant. -/
theorem internalHomCharModPowTwistEquiv_smul (G : Type*) [Group G] [TopologicalSpace G]
    {p : ℕ} [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (n : ℕ) (i : ℤ)
    (g : G) (φ : InternalHom G (CharModPowTwist p χ n i) (CharModPowTwist p χ n 1)) :
    internalHomCharModPowTwistEquiv G χ n i (g • φ) =
      g • internalHomCharModPowTwistEquiv G χ n i φ := by
  ext
  change ((g • φ).toAddMonoidHom ⟨1⟩).val =
    PadicInt.toZModPow n ((χ g ^ (1 - i) : ℤ_[p]ˣ) : ℤ_[p]) * (φ.toAddMonoidHom ⟨1⟩).val
  rw [InternalHom.toAddMonoidHom_smul, homAction_apply, CharModPowTwist.smul_group_val, zpow_one]
  set u := PadicInt.toZModPow n ((χ g⁻¹ ^ i : ℤ_[p]ˣ) : ℤ_[p])
  have hg1 : (g⁻¹ • (⟨1⟩ : CharModPowTwist p χ n i)) =
      u.val • (⟨1⟩ : CharModPowTwist p χ n i) := by
    ext
    change u * 1 = _
    rw [charModPowTwist_val_nsmul]
    change u * 1 = u.val • (1 : ZMod (p ^ n))
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [hg1, map_nsmul, charModPowTwist_val_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val,
    ← mul_assoc, ← map_mul, ← Units.val_mul]
  congr 2
  rw [map_inv, inv_zpow, ← zpow_neg, sub_eq_add_neg, zpow_add, zpow_one]

/-- `G`-equivariant isomorphism
`InternalHom G (CharModPowTwist p χ n i) (CharModPowTwist p χ n 1) →+[G] CharModPowTwist p χ n (1 -
  i)`. -/
def internalHomCharModPowTwistHom (G : Type*) [Group G] [TopologicalSpace G]
    {p : ℕ} [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (n : ℕ) (i : ℤ) :
    InternalHom G (CharModPowTwist p χ n i) (CharModPowTwist p χ n 1) →+[G]
      CharModPowTwist p χ n (1 - i) where
  toAddMonoidHom := (internalHomCharModPowTwistEquiv G χ n i).toAddMonoidHom
  map_smul' g φ := internalHomCharModPowTwistEquiv_smul G χ n i g φ

theorem internalHomCharModPowTwistHom_bijective (G : Type*) [Group G] [TopologicalSpace G]
    {p : ℕ} [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (n : ℕ) (i : ℤ) :
    Function.Bijective (internalHomCharModPowTwistHom G χ n i) :=
  (internalHomCharModPowTwistEquiv G χ n i).bijective

/-- `AbsoluteGaloisGroup K`-equivariant isomorphism
`InternalHom (AbsoluteGaloisGroup K) (ModPowTateTwist K p n i) (KummerCoeff K (p ^ n)) →+[G_K]`
into `ModPowTateTwist K p n (1 - i)`. -/
def internalHomKummerToDualTwist (K : Type*) [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (i : ℤ) :
    InternalHom (AbsoluteGaloisGroup K) (ModPowTateTwist K p n i) (KummerCoeff K (p ^ n)) →+[
        AbsoluteGaloisGroup K]
      ModPowTateTwist K p n (1 - i) :=
  let eInv : KummerCoeff K (p ^ n) →+[AbsoluteGaloisGroup K] ModPowTateTwist K p n 1 :=
    { toAddMonoidHom := (modPowTateTwistOneEquivKummerCoeff K p n).symm.toAddMonoidHom
      map_smul' := fun g y ↦ by
        apply (modPowTateTwistOneEquivKummerCoeff K p n).injective
        change (modPowTateTwistOneEquivKummerCoeff K p n)
            ((modPowTateTwistOneEquivKummerCoeff K p n).symm (g • y)) =
          (modPowTateTwistOneEquivKummerCoeff K p n)
            (g • (modPowTateTwistOneEquivKummerCoeff K p n).symm y)
        rw [AddEquiv.apply_symm_apply, modPowTateTwistOneEquivKummerCoeff_smul,
          AddEquiv.apply_symm_apply] }
  (internalHomCharModPowTwistHom (AbsoluteGaloisGroup K) (padicCyclotomicChar p K) n i).comp
    (InternalHom.postcomp (AbsoluteGaloisGroup K) eInv)

theorem internalHomKummerToDualTwist_bijective (K : Type*) [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (i : ℤ) :
    Function.Bijective (internalHomKummerToDualTwist K p n i) := by
  refine (internalHomCharModPowTwistHom_bijective _ _ _ _).comp ?_
  refine InternalHom.postcomp_bijective ?_
  exact (modPowTateTwistOneEquivKummerCoeff K p n).symm.bijective

/-- **Local Tate duality for `ModPowTateTwist`**: over any `CharZero` nonarchimedean local field
`K`, `#H²(G_K, (ℤ/p^n)(i)) = #H⁰(G_K, (ℤ/p^n)(1 - i))`. -/
theorem natCard_h2_modPowTateTwist_eq_h0_dual (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (i : ℤ) :
    Nat.card (ContCohomology.H2 (AbsoluteGaloisGroup K) (ModPowTateTwist K p n i)) =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K) (ModPowTateTwist K p n (1 - i))) := by
  have hunit : IsUnit ((p ^ n : ℕ) : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero))
  have htor : ∀ x : ModPowTateTwist K p n i, (p ^ n) • x = 0 := fun x ↦ by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    ext
    rw [charModPowTwist_val_nsmul, CharModPowTwist.zero_val, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul]
  rw [ClassFieldTheory.natCard_H2_eq_natCard_H0_internalHom hunit (ModPowTateTwist K p n i) htor]
  let f := internalHomKummerToDualTwist K p n i
  have hbij : Function.Bijective
      (ContCohomology.explicitCoeff0 (AbsoluteGaloisGroup K) _ f) :=
    ContCohomology.explicitCoeff0_bijective (AbsoluteGaloisGroup K) _
      (internalHomKummerToDualTwist_bijective K p n i)
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

/-- **Local Euler characteristic for `ModPowTateTwist`** over a finite extension `K / ℚ_[ℓ]`:
`#H¹(G_K, (ℤ/p^n)(i)) = #H⁰ * #H² * ℓ^([K : ℚ_ℓ] * v_ℓ(p^n))`. -/
theorem natCard_h1_modPowTateTwist_of_finitePadicExtension (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension K ℓ]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (i : ℤ) :
    Nat.card (ContCohomology.H1 (AbsoluteGaloisGroup K) (ModPowTateTwist K p n i)) =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K) (ModPowTateTwist K p n i)) *
        Nat.card (ContCohomology.H2 (AbsoluteGaloisGroup K) (ModPowTateTwist K p n i)) *
        ℓ ^ (Module.finrank ℚ_[ℓ] K * padicValNat ℓ (p ^ n)) := by
  have h := ClassFieldTheory.natCard_H1_eq_mul ℓ K (ModPowTateTwist K p n i)
  rwa [CharModPowTwist.natCard_eq] at h

/-- **Local Euler characteristic at `ℓ = p`**:
`#H¹(G_K, (ℤ/p^n)(i)) = #H⁰(i) * #H⁰(1 - i) * p^([K : ℚ_p] * n)`. -/
theorem natCard_h1_modPowTateTwist_at_p (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (p : ℕ) [hp : Fact p.Prime] [FinitePadicExtension K p] (n : ℕ) (i : ℤ) :
    Nat.card (ContCohomology.H1 (AbsoluteGaloisGroup K) (ModPowTateTwist K p n i)) =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K) (ModPowTateTwist K p n i)) *
        Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K) (ModPowTateTwist K p n (1 - i))) *
        p ^ (Module.finrank ℚ_[p] K * n) := by
  have hval : padicValNat p (p ^ n) = n := by
    change (p.maxPowDvdDiv (p ^ n)).1 = n
    rw [Nat.fst_maxPowDvdDiv, Nat.multiplicity_prime_pow]
  rw [natCard_h1_modPowTateTwist_of_finitePadicExtension K p p n i,
    natCard_h2_modPowTateTwist_eq_h0_dual K p n i, hval]

/-- **Local Euler characteristic away from `p`** (`ℓ ≠ p`):
`#H¹(G_K, (ℤ/p^n)(i)) = #H⁰(i) * #H⁰(1 - i)`. -/
theorem natCard_h1_modPowTateTwist_away_from_p (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ℓ p : ℕ) [hℓ : Fact ℓ.Prime] [hp : Fact p.Prime] [FinitePadicExtension K ℓ]
    (hℓp : ℓ ≠ p) (n : ℕ) (i : ℤ) :
    Nat.card (ContCohomology.H1 (AbsoluteGaloisGroup K) (ModPowTateTwist K p n i)) =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K) (ModPowTateTwist K p n i)) *
        Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K) (ModPowTateTwist K p n (1 - i))) := by
  have hval : padicValNat ℓ (p ^ n) = 0 := by
    change (ℓ.maxPowDvdDiv (p ^ n)).1 = 0
    rw [Nat.fst_maxPowDvdDiv, Nat.multiplicity_pow p n, multiplicity_primes hℓp, mul_zero]
  rw [natCard_h1_modPowTateTwist_of_finitePadicExtension K ℓ p n i,
    natCard_h2_modPowTateTwist_eq_h0_dual K p n i, hval, mul_zero, pow_zero, mul_one]

end CartierKummerAndLocalDuality

/-! ### 2. Tame unramified local `H^0` and `H^2` order at `v ∤ p` -/

section TameUnramifiedLocalCohomology

private lemma prime_coprime_ringChar_residueField {p : ℕ} [hp : Fact p.Prime]
    {F : Type*} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hvp : (p : 𝓞 F) ∉ v.asIdeal) :
    p.Coprime (ringChar (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer)) := by
  have hpndvd : ¬ ringChar (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) ∣ p :=
    mt v.ringChar_residueField_adicCompletion_dvd_iff.mp hvp
  have hq_ne0 : ringChar (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) ≠ 0 := fun h0 ↦ by
    have : CharP (IsLocalRing.ResidueField
        ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) 0 :=
      h0 ▸ ringChar.charP _
    have : CharZero (IsLocalRing.ResidueField
        ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) :=
      CharP.charP_to_charZero _
    exact not_finite (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer)
  have hq_prime : (ringChar (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer)).Prime :=
    (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) _).resolve_right hq_ne0
  refine hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ hpndvd ?_
  have heq : p = ringChar (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) :=
    ((hq_prime.dvd_iff_eq hp.out.ne_one).mp hdvd).symm
  exact heq ▸ dvd_rfl

/-- At a finite place `v ∤ p`, inertia `sepClosureInertiaSubgroup (v.adicCompletion F)` acts
trivially on `ModPowTateTwist (v.adicCompletion F) p n j`. -/
theorem modPowTateTwist_smul_eq_self_of_mem_inertia {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} (hvp : (p : 𝓞 F) ∉ v.asIdeal)
    (n : ℕ) (j : ℤ) {g : AbsoluteGaloisGroup (v.adicCompletion F)}
    (hg : g ∈ sepClosureInertiaSubgroup (v.adicCompletion F))
    (x : ModPowTateTwist (v.adicCompletion F) p n j) :
    g • x = x := by
  have hcyc : padicCyclotomicChar p (v.adicCompletion F) g = 1 := by
    rw [padicCyclotomicChar_def]
    change continuousLocalCyclotomicCharacter p (v.adicCompletion F)
      ((absoluteGaloisGroupRestrictEquiv (v.adicCompletion F)).symm g) = 1
    rw [continuousLocalCyclotomicCharacter_apply]
    exact localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup p
      (prime_coprime_ringChar_residueField hvp)
      ((mem_sepClosureInertiaSubgroup_iff (v.adicCompletion F)).mp hg)
  ext
  rw [CharModPowTwist.smul_group_val, hcyc, one_zpow, Units.val_one, map_one, one_mul]

/-- The subgroup generated by a separable geometric Frobenius lift `Φ` and inertia is dense
in `AbsoluteGaloisGroup K`. -/
theorem topologicalClosure_zpowers_sup_sepClosureInertiaSubgroup
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {Φ : AbsoluteGaloisGroup K} (hΦ : IsSepGeomFrobeniusLift K Φ) :
    (Subgroup.zpowers Φ ⊔ sepClosureInertiaSubgroup K).topologicalClosure = ⊤ := by
  let σ : Field.absoluteGaloisGroup K := (absoluteGaloisGroupRestrictEquiv K).symm Φ⁻¹
  have hσ : IsArithFrobeniusLift K σ := by
    rwa [isSepGeomFrobeniusLift_def, isSepArithFrobeniusLift_def] at hΦ
  have htop : (Subgroup.zpowers σ ⊔ inertiaSubgroup K).topologicalClosure = ⊤ :=
    hσ.topologicalClosure_zpowers_sup_inertiaSubgroup
  let e : Field.absoluteGaloisGroup K ≃ₜ* AbsoluteGaloisGroup K :=
    absoluteGaloisGroupRestrictEquiv K
  have himg_set : (e '' ((Subgroup.zpowers σ ⊔ inertiaSubgroup K).topologicalClosure : Set _)) =
      Set.univ := by
    rw [htop, Subgroup.coe_top]
    exact Set.image_univ.trans (Set.range_eq_univ.mpr e.surjective)
  have himg_cl : e '' ((Subgroup.zpowers σ ⊔ inertiaSubgroup K).topologicalClosure : Set _) =
      ((Subgroup.zpowers Φ ⊔ sepClosureInertiaSubgroup K).topologicalClosure : Set _) := by
    rw [Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe]
    change (e.toHomeomorph '' closure _) = _
    rw [e.toHomeomorph.image_closure]
    congr 1
    change (e.toMonoidHom '' ((Subgroup.zpowers σ ⊔ inertiaSubgroup K : Subgroup _) : Set _)) =
      _
    rw [← Subgroup.coe_map]
    apply SetLike.coe_set_eq.mpr
    rw [Subgroup.map_sup]
    have hzp : (Subgroup.zpowers σ).map e.toMonoidHom = Subgroup.zpowers Φ := by
      ext g
      simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff]
      have heσ : e σ = Φ⁻¹ := e.apply_symm_apply Φ⁻¹
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨-k, by rw [map_zpow]; change Φ ^ (-k) = e σ ^ k; rw [heσ, inv_zpow, zpow_neg]⟩
      · rintro ⟨k, rfl⟩
        refine ⟨σ ^ (-k), ⟨-k, rfl⟩, ?_⟩
        rw [map_zpow]
        change e σ ^ (-k) = Φ ^ k
        rw [heσ, inv_zpow, zpow_neg, inv_inv]
    rw [hzp, ← sepClosureInertiaSubgroup_def]
  rw [← SetLike.coe_set_eq, Subgroup.coe_top, ← himg_cl, himg_set]

/-- At `v ∤ p`, an element of `ModPowTateTwist (v.adicCompletion F) p n j` is globally invariant
under `AbsoluteGaloisGroup (v.adicCompletion F)` iff fixed by a geometric Frobenius lift `Φ`. -/
theorem mem_h0_tameUnramifiedTwist_iff_frob_smul_eq {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} (hvp : (p : 𝓞 F) ∉ v.asIdeal)
    (n : ℕ) (j : ℤ) {Φ : AbsoluteGaloisGroup (v.adicCompletion F)}
    (hΦ : IsSepGeomFrobeniusLift (v.adicCompletion F) Φ)
    (x : ModPowTateTwist (v.adicCompletion F) p n j) :
    x ∈ ContCohomology.H0 (AbsoluteGaloisGroup (v.adicCompletion F))
      (ModPowTateTwist (v.adicCompletion F) p n j) ↔ Φ • x = x := by
  constructor
  · intro hx; exact hx Φ
  · intro hΦx g
    let Sx : Subgroup (AbsoluteGaloisGroup (v.adicCompletion F)) :=
      { carrier := {h | h • x = x}
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) • x = x
          rw [mul_smul, hb, ha]
        one_mem' := one_smul _ x
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ • x = x
          rw [inv_smul_eq_iff]; exact ha.symm }
    have hclosed : IsClosed (Sx : Set (AbsoluteGaloisGroup (v.adicCompletion F))) := by
      have hcont : Continuous (fun h : AbsoluteGaloisGroup (v.adicCompletion F) ↦ h • x) :=
        continuous_id.smul continuous_const
      exact (isClosed_discrete {x}).preimage hcont
    have hz : Subgroup.zpowers Φ ≤ Sx :=
      Subgroup.zpowers_le.mpr hΦx
    have hi : sepClosureInertiaSubgroup (v.adicCompletion F) ≤ Sx := fun h hh ↦
      modPowTateTwist_smul_eq_self_of_mem_inertia hvp n j hh x
    have hsup : Subgroup.zpowers Φ ⊔ sepClosureInertiaSubgroup (v.adicCompletion F) ≤ Sx :=
      sup_le hz hi
    have hcl_le :
        (Subgroup.zpowers Φ ⊔ sepClosureInertiaSubgroup (v.adicCompletion F)).topologicalClosure ≤
          Sx :=
      Subgroup.topologicalClosure_minimal _ hsup hclosed
    rw [topologicalClosure_zpowers_sup_sepClosureInertiaSubgroup (v.adicCompletion F) hΦ] at hcl_le
    exact hcl_le trivial

private lemma natCard_ker_mulLeft_pow {p n k : ℕ} [hp : Fact p.Prime] :
    Nat.card (AddMonoidHom.mulLeft ((p ^ k : ℕ) : ZMod (p ^ n))).ker = p ^ min n k := by
  have hne : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hmem : ∀ a : ZMod (p ^ n),
      a ∈ (AddMonoidHom.mulLeft ((p ^ k : ℕ) : ZMod (p ^ n))).ker ↔ p ^ (n - min n k) ∣ a.val := by
    intro a
    rw [AddMonoidHom.mem_ker]
    change ((p ^ k : ℕ) : ZMod (p ^ n)) * a = 0 ↔ _
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    by_cases hkn : n ≤ k
    · rw [Nat.min_eq_left hkn, Nat.sub_self, pow_zero]
      exact ⟨fun _ ↦ one_dvd _, fun _ ↦ dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hkn) a.val⟩
    · have hlt : k ≤ n := Nat.le_of_not_ge hkn
      rw [Nat.min_eq_right hlt]
      have hsplit : p ^ n = p ^ k * p ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hlt]
      conv_lhs => lhs; rw [hsplit]
      exact Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos k)
  let e : (AddMonoidHom.mulLeft ((p ^ k : ℕ) : ZMod (p ^ n))).ker ≃ Fin (p ^ min n k) :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨a.val / p ^ (n - min n k), by
        have hlt : a.val < p ^ n := ZMod.val_lt a
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos _), ← pow_add,
          Nat.add_sub_cancel' (min_le_left n k)]
        exact hlt⟩
      invFun := fun j ↦ ⟨((p ^ (n - min n k) * j.1 : ℕ) : ZMod (p ^ n)), (hmem _).mpr <| by
        have hmul_lt : p ^ (n - min n k) * j.1 < p ^ n := by
          calc p ^ (n - min n k) * j.1
              < p ^ (n - min n k) * p ^ min n k :=
                Nat.mul_lt_mul_of_pos_left j.2 (pow_pos hp.out.pos _)
            _ = p ^ n := by rw [← pow_add, Nat.sub_add_cancel (min_le_left n k)]
        rw [ZMod.val_natCast_of_lt hmul_lt]
        exact dvd_mul_right _ _⟩
      left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext <| by
        have hdvd := (hmem a).mp ha
        dsimp only
        rw [Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
      right_inv := fun j ↦ Fin.ext <| by
        have hmul_lt : p ^ (n - min n k) * j.1 < p ^ n := by
          calc p ^ (n - min n k) * j.1
              < p ^ (n - min n k) * p ^ min n k :=
                Nat.mul_lt_mul_of_pos_left j.2 (pow_pos hp.out.pos _)
            _ = p ^ n := by rw [← pow_add, Nat.sub_add_cancel (min_le_left n k)]
        dsimp only
        rw [ZMod.val_natCast_of_lt hmul_lt, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma natCard_ker_mulLeft_toZModPow {p n : ℕ} [hp : Fact p.Prime]
    {z : ℤ_[p]} (hz : z ≠ 0) :
    Nat.card (AddMonoidHom.mulLeft (PadicInt.toZModPow n z)).ker =
      p ^ min n (PadicInt.valuation z) := by
  have hspec : z = (PadicInt.unitCoeff hz : ℤ_[p]) * (p : ℤ_[p]) ^ z.valuation :=
    PadicInt.unitCoeff_spec hz
  let u : (ZMod (p ^ n))ˣ :=
    Units.map (PadicInt.toZModPow n).toMonoidHom (PadicInt.unitCoeff hz)
  have hzmod : PadicInt.toZModPow n z =
      (u : ZMod (p ^ n)) * ((p ^ z.valuation : ℕ) : ZMod (p ^ n)) := by
    conv_lhs => rw [hspec]
    rw [map_mul, map_pow, map_natCast, Nat.cast_pow]
    rfl
  have hker : (AddMonoidHom.mulLeft (PadicInt.toZModPow n z)).ker =
      (AddMonoidHom.mulLeft ((p ^ z.valuation : ℕ) : ZMod (p ^ n))).ker := by
    ext a
    simp only [AddMonoidHom.mem_ker]
    change PadicInt.toZModPow n z * a = 0 ↔ ((p ^ z.valuation : ℕ) : ZMod (p ^ n)) * a = 0
    rw [hzmod, mul_assoc]
    exact u.isUnit.mul_right_eq_zero
  rw [hker]
  exact natCard_ker_mulLeft_pow

private lemma padicCyclotomicChar_geomFrob_mul_card {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} (hvp : (p : 𝓞 F) ∉ v.asIdeal)
    {Φ : AbsoluteGaloisGroup (v.adicCompletion F)}
    (hΦ : IsSepGeomFrobeniusLift (v.adicCompletion F) Φ) :
    (padicCyclotomicChar p (v.adicCompletion F) Φ : ℤ_[p]) *
      (Nat.card (IsLocalRing.ResidueField
        ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) : ℤ_[p]) = 1 := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  have hq := padicCyclotomicChar_geomFrobLift_mul_card p hvp τ hΦ
  have hcomp : padicCyclotomicChar p F (absoluteGaloisGroupMap τ Φ) =
      padicCyclotomicChar p (v.adicCompletion F) Φ := by
    rw [padicCyclotomicChar_apply, TauCeti.cyclotomicCharacter_absoluteGaloisGroupMap p τ Φ,
      padicCyclotomicChar_apply]
  rw [hcomp] at hq
  exact PadicInt.coe_inj.mp (by push_cast; exact hq)

private lemma padicCyclotomicChar_geomFrob_inv_eq {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} (hvp : (p : 𝓞 F) ∉ v.asIdeal)
    {Φ : AbsoluteGaloisGroup (v.adicCompletion F)}
    (hΦ : IsSepGeomFrobeniusLift (v.adicCompletion F) Φ) :
    ((padicCyclotomicChar p (v.adicCompletion F) Φ)⁻¹ : ℤ_[p]ˣ) =
      (Nat.card (IsLocalRing.ResidueField
        ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) : ℤ_[p]) := by
  have hmul := padicCyclotomicChar_geomFrob_mul_card hvp hΦ
  have h1 : (((padicCyclotomicChar p (v.adicCompletion F) Φ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
      ((padicCyclotomicChar p (v.adicCompletion F) Φ : ℤ_[p]) *
        (Nat.card (IsLocalRing.ResidueField
          ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) : ℤ_[p])) =
      (((padicCyclotomicChar p (v.adicCompletion F) Φ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * 1 := by
    rw [hmul]
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one] at h1
  exact h1.symm

/-- Canonical unit in `ℤ_[p]ˣ` given by the residue-field cardinality `q_v` at a finite place
`v ∤ p`. -/
def localResidueCardUnit {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)}
    (_hvp : (p : 𝓞 F) ∉ v.asIdeal) : ℤ_[p]ˣ :=
  let Φ := (exists_isSepGeomFrobeniusLift (v.adicCompletion F)).choose
  (padicCyclotomicChar p (v.adicCompletion F) Φ)⁻¹

theorem localResidueCardUnit_val {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)}
    (hvp : (p : 𝓞 F) ∉ v.asIdeal) :
    ((localResidueCardUnit (p := p) hvp : ℤ_[p]ˣ) : ℤ_[p]) =
      (Nat.card (IsLocalRing.ResidueField
        ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) : ℤ_[p]) :=
  padicCyclotomicChar_geomFrob_inv_eq hvp
    (exists_isSepGeomFrobeniusLift (v.adicCompletion F)).choose_spec

theorem localResidueCardUnit_pow_ne_one {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)}
    (hvp : (p : 𝓞 F) ∉ v.asIdeal) {j : ℤ} (hj : j ≠ 0) :
    localResidueCardUnit (p := p) hvp ^ j ≠ 1 := by
  intro heq
  have h2 : 2 ≤ Nat.card (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) :=
    Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have habs : (localResidueCardUnit (p := p) hvp) ^ j.natAbs = 1 := by
    rcases Int.natAbs_eq j with hpos | hneg
    · simpa [zpow_natCast] using
        (show localResidueCardUnit (p := p) hvp ^ (j.natAbs : ℤ) = 1 by rw [← hpos]; exact heq)
    · have hinv : localResidueCardUnit (p := p) hvp ^ (-(j.natAbs : ℤ)) = 1 := by
        rw [← hneg]; exact heq
      rwa [zpow_neg, zpow_natCast, inv_eq_one] at hinv
  have hcoe := congrArg (fun u : ℤ_[p]ˣ ↦ ((u : ℤ_[p]) : ℚ_[p])) habs
  rw [Units.val_pow_eq_pow_val, localResidueCardUnit_val, Units.val_one, PadicInt.coe_one,
    PadicInt.coe_pow] at hcoe
  have hnat_eq : (Nat.card (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer)) ^ j.natAbs = 1 := by
    have hcoe' : ((Nat.card (IsLocalRing.ResidueField
        ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) ^ j.natAbs : ℕ) : ℚ_[p]) =
        ((1 : ℕ) : ℚ_[p]) := by
      push_cast; exact hcoe
    exact Nat.cast_injective hcoe'
  have hj0 : j.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hj
  have hgt : 1 < (Nat.card (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer)) ^ j.natAbs :=
    one_lt_pow₀ (by omega) hj0
  omega

/-- **Tame unramified local `H⁰` order at `j = 0`**: `#H⁰(G_{F_v}, (ℤ/p^n)(0)) = p^n`. -/
theorem natCard_h0_tameUnramifiedTwist_zero {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup (v.adicCompletion F))
      (ModPowTateTwist (v.adicCompletion F) p n 0)) = p ^ n := by
  have htop : ContCohomology.H0 (AbsoluteGaloisGroup (v.adicCompletion F))
      (ModPowTateTwist (v.adicCompletion F) p n 0) = ⊤ := by
    ext x
    simp only [ContCohomology.H0, AddSubgroup.mem_top, iff_true]
    intro g
    ext
    rw [CharModPowTwist.smul_group_val, zpow_zero, Units.val_one, map_one, one_mul]
  rw [htop, Nat.card_congr (AddSubgroup.topEquiv.toEquiv), CharModPowTwist.natCard_eq]

/-- **Tame unramified local `H⁰` order for general nonzero twist `j ≠ 0`** at `v ∤ p`:
`#H⁰(G_{F_v}, (ℤ/p^n)(j)) = p^{min(n, v_p(q_v^{-j} - 1))}`. -/
theorem natCard_h0_tameUnramifiedTwist {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} (hvp : (p : 𝓞 F) ∉ v.asIdeal)
    (n : ℕ) {j : ℤ} (hj : j ≠ 0) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup (v.adicCompletion F))
      (ModPowTateTwist (v.adicCompletion F) p n j)) =
      p ^ min n (PadicInt.valuation
        (((localResidueCardUnit (p := p) hvp ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) - 1)) := by
  set Φ := (exists_isSepGeomFrobeniusLift (v.adicCompletion F)).choose
  have hΦ : IsSepGeomFrobeniusLift (v.adicCompletion F) Φ :=
    (exists_isSepGeomFrobeniusLift (v.adicCompletion F)).choose_spec
  let z : ℤ_[p] := ((localResidueCardUnit (p := p) hvp ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) - 1
  have hz : z ≠ 0 := fun h0 ↦
    localResidueCardUnit_pow_ne_one hvp (neg_ne_zero.mpr hj) (Units.ext (sub_eq_zero.mp h0))
  have hpow_eq : padicCyclotomicChar p (v.adicCompletion F) Φ ^ j =
      localResidueCardUnit (p := p) hvp ^ (-j) := by
    have hinv : padicCyclotomicChar p (v.adicCompletion F) Φ =
        (localResidueCardUnit (p := p) hvp)⁻¹ := by
      change padicCyclotomicChar p (v.adicCompletion F) Φ =
        ((padicCyclotomicChar p (v.adicCompletion F) Φ)⁻¹)⁻¹
      rw [inv_inv]
    rw [hinv, inv_zpow, ← zpow_neg]
  have heq : ∀ x : ModPowTateTwist (v.adicCompletion F) p n j,
      x ∈ ContCohomology.H0 (AbsoluteGaloisGroup (v.adicCompletion F))
        (ModPowTateTwist (v.adicCompletion F) p n j) ↔
        x.val ∈ (AddMonoidHom.mulLeft (PadicInt.toZModPow n z)).ker := by
    intro x
    rw [mem_h0_tameUnramifiedTwist_iff_frob_smul_eq hvp n j hΦ, AddMonoidHom.mem_ker]
    change Φ • x = x ↔ PadicInt.toZModPow n z * x.val = 0
    rw [CharModPowTwist.ext_iff, CharModPowTwist.smul_group_val, hpow_eq]
    have hsub : PadicInt.toZModPow n z =
        PadicInt.toZModPow n ((localResidueCardUnit (p := p) hvp ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
      rw [show z = ((localResidueCardUnit (p := p) hvp ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) - 1 from rfl,
        map_sub, map_one]
    rw [hsub, sub_mul, one_mul, sub_eq_zero]
  let e : ContCohomology.H0 (AbsoluteGaloisGroup (v.adicCompletion F))
        (ModPowTateTwist (v.adicCompletion F) p n j) ≃
      (AddMonoidHom.mulLeft (PadicInt.toZModPow n z)).ker :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val, (heq x).mp hx⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨⟨a⟩, (heq ⟨a⟩).mpr ha⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (CharModPowTwist.ext rfl)
      right_inv := fun ⟨a, _⟩ ↦ rfl }
  rw [Nat.card_congr e]
  exact natCard_ker_mulLeft_toZModPow hz

/-- **Tame unramified local `H⁰` order at negative integer twist `-(m : ℤ)`** (`m ≥ 1`, `v ∤ p`):
`#H⁰(G_{F_v}, (ℤ/p^n)(-m)) = p^{min(n, v_p(q_v^m - 1))}`. -/
theorem natCard_h0_tameUnramifiedTwist_neg_nat {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} (hvp : (p : 𝓞 F) ∉ v.asIdeal)
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup (v.adicCompletion F))
      (ModPowTateTwist (v.adicCompletion F) p n (-(m : ℤ)))) =
      p ^ min n (padicValNat p (Nat.card (IsLocalRing.ResidueField
        ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) ^ m - 1)) := by
  have hm0 : (-(m : ℤ)) ≠ 0 := by omega
  rw [natCard_h0_tameUnramifiedTwist hvp n hm0, neg_neg, zpow_natCast, Units.val_pow_eq_pow_val,
    localResidueCardUnit_val]
  have h1 : 1 ≤ Nat.card (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) ^ m :=
    Nat.one_le_pow m _ Nat.card_pos
  have hcast : ((Nat.card (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) : ℤ_[p]) ^ m - 1) =
      ((Nat.card (IsLocalRing.ResidueField
        ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) ^ m - 1 : ℕ) : ℤ_[p]) := by
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  rw [hcast, PadicInt.valuation_natCast]

/-- **Tame unramified local `H²` order at weight `1`** (`v ∤ p`, actually any finite place):
`#H²(G_{F_v}, (ℤ/p^n)(1)) = p^n`. -/
theorem natCard_h2_tameUnramifiedTwist_one {F : Type} [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Nat.card (ContCohomology.H2 (AbsoluteGaloisGroup (v.adicCompletion F))
      (ModPowTateTwist (v.adicCompletion F) p n 1)) = p ^ n := by
  rw [natCard_h2_modPowTateTwist_eq_h0_dual (v.adicCompletion F) p n 1, sub_self,
    natCard_h0_tameUnramifiedTwist_zero v n]

/-- **Tame unramified local `H²` order at weight `m + 1`** (`m ≥ 1`, `v ∤ p`):
`#H²(G_{F_v}, (ℤ/p^n)(m + 1)) = p^{min(n, v_p(q_v^m - 1))}`. -/
theorem natCard_h2_tameUnramifiedTwist {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} (hvp : (p : 𝓞 F) ∉ v.asIdeal)
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (ContCohomology.H2 (AbsoluteGaloisGroup (v.adicCompletion F))
      (ModPowTateTwist (v.adicCompletion F) p n ((m : ℤ) + 1))) =
      p ^ min n (padicValNat p (Nat.card (IsLocalRing.ResidueField
        ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) ^ m - 1)) := by
  rw [natCard_h2_modPowTateTwist_eq_h0_dual (v.adicCompletion F) p n ((m : ℤ) + 1),
    show (1 : ℤ) - ((m : ℤ) + 1) = -(m : ℤ) by ring]
  exact natCard_h0_tameUnramifiedTwist_neg_nat hvp n hm

/-- **Tame unramified local `H¹` order** over a finite extension `F_v / ℚ_ℓ` (`ℓ ≠ p`, `v ∤ p`,
`m ≥ 1`) at weight `m + 1`. -/
theorem natCard_h1_tameUnramifiedTwist_away_from_p {F : Type} [Field F] [NumberField F]
    {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)}
    (hvp : (p : 𝓞 F) ∉ v.asIdeal) [FinitePadicExtension (v.adicCompletion F) ℓ]
    (hℓp : ℓ ≠ p) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (ContCohomology.H1 (AbsoluteGaloisGroup (v.adicCompletion F))
      (ModPowTateTwist (v.adicCompletion F) p n ((m : ℤ) + 1))) =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup (v.adicCompletion F))
        (ModPowTateTwist (v.adicCompletion F) p n ((m : ℤ) + 1))) *
        p ^ min n (padicValNat p (Nat.card (IsLocalRing.ResidueField
          ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) ^ m - 1)) := by
  rw [natCard_h1_modPowTateTwist_away_from_p (v.adicCompletion F) ℓ p hℓp n ((m : ℤ) + 1),
    show (1 : ℤ) - ((m : ℤ) + 1) = -(m : ℤ) by ring,
    natCard_h0_tameUnramifiedTwist_neg_nat hvp n hm]

end TameUnramifiedLocalCohomology

/-! ### 3. Local restriction maps, `shaOneS`, `shaTwoS`, and exact-sequence cardinality algebra -/

section LocalRestrictionAndSha

/-- Pullback of a continuous `G`-module `M` along a continuous homomorphism `φ : H →ₜ* G`. -/
@[ext]
structure RestrictedAction {G H : Type*} [Monoid G] [Monoid H]
    (φ : H →* G) (M : Type*) where
  /-- Underlying element of `M`. -/
  val : M

namespace RestrictedAction

variable {G H : Type*} [Monoid G] [Monoid H] {φ : H →* G} {M : Type*}

section AddCommGroup
variable [AddCommGroup M]

instance : Zero (RestrictedAction φ M) := ⟨⟨0⟩⟩

instance : Add (RestrictedAction φ M) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

instance : Neg (RestrictedAction φ M) := ⟨fun a ↦ ⟨-a.val⟩⟩

instance : Sub (RestrictedAction φ M) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

instance : SMul ℕ (RestrictedAction φ M) := ⟨fun n a ↦ ⟨n • a.val⟩⟩

instance : SMul ℤ (RestrictedAction φ M) := ⟨fun n a ↦ ⟨n • a.val⟩⟩

instance : AddCommGroup (RestrictedAction φ M) :=
  Function.Injective.addCommGroup val (fun _ _ h ↦ RestrictedAction.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance [Finite M] : Finite (RestrictedAction φ M) :=
  Finite.of_injective val (fun _ _ h ↦ RestrictedAction.ext h)

instance [TopologicalSpace M] : TopologicalSpace (RestrictedAction φ M) :=
  TopologicalSpace.induced val inferInstance

omit [AddCommGroup M] in
theorem isInducing_val [TopologicalSpace M] :
    Topology.IsInducing (val (φ := φ) (M := M)) := ⟨rfl⟩

omit [AddCommGroup M] in
theorem continuous_val [TopologicalSpace M] :
    Continuous (val (φ := φ) (M := M)) := isInducing_val.continuous

instance [TopologicalSpace M] [DiscreteTopology M] :
    DiscreteTopology (RestrictedAction φ M) :=
  ⟨by
    rw [eq_bot_iff]
    intro s _
    have hpre : (val (φ := φ) (M := M)) ⁻¹' (val '' s) = s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ (RestrictedAction.ext hyx.symm) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [← hpre]
    exact (isOpen_discrete _).preimage continuous_val⟩

instance [TopologicalSpace M] [IsTopologicalAddGroup M] :
    IsTopologicalAddGroup (RestrictedAction φ M) where
  continuous_add := isInducing_val.continuous_iff.mpr (continuous_val.fst'.add continuous_val.snd')
  continuous_neg := isInducing_val.continuous_iff.mpr continuous_val.neg

/-- Canonical additive equivalence `M ≃+ RestrictedAction φ M`. -/
@[expose] def addEquiv : M ≃+ RestrictedAction φ M where
  toFun m := ⟨m⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem continuous_addEquiv [TopologicalSpace M] :
    Continuous (addEquiv (φ := φ) (M := M)) :=
  isInducing_val.continuous_iff.mpr continuous_id

theorem continuous_addEquiv_hom [TopologicalSpace M] :
    Continuous (addEquiv (φ := φ) (M := M)).toAddMonoidHom :=
  continuous_addEquiv

end AddCommGroup

section Action
variable [AddCommGroup M] [DistribMulAction G M]

instance : SMul H (RestrictedAction φ M) := ⟨fun h a ↦ ⟨φ h • a.val⟩⟩

theorem smul_val (h : H) (a : RestrictedAction φ M) : (h • a).val = φ h • a.val := rfl

theorem addEquiv_smul (h : H) (m : M) :
    (addEquiv (φ := φ) (M := M)).toAddMonoidHom (φ h • m) =
      h • (addEquiv (φ := φ) (M := M)).toAddMonoidHom m := rfl

instance : DistribMulAction H (RestrictedAction φ M) where
  one_smul a := by ext; change φ 1 • a.val = a.val; rw [map_one, one_smul]
  mul_smul h₁ h₂ a := by
    ext; change φ (h₁ * h₂) • a.val = φ h₁ • (φ h₂ • a.val); rw [map_mul, mul_smul]
  smul_zero h := by ext; change φ h • (0 : M) = 0; rw [smul_zero]
  smul_add h a b := by ext; change φ h • (a.val + b.val) = φ h • a.val + φ h • b.val; rw [smul_add]

instance [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace M]
    (ψ : H →ₜ* G) [ContinuousSMul G M] :
    ContinuousSMul H (RestrictedAction ψ.toMonoidHom M) where
  continuous_smul := isInducing_val.continuous_iff.mpr <|
    (ψ.continuous.comp continuous_fst).smul continuous_val.snd'

end Action
end RestrictedAction

/-- Canonical continuous homomorphism `G_{F_v} →ₜ* G_{F, S}` induced by a local embedding `τ`. -/
def localToUnramifiedHom (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) :
    AbsoluteGaloisGroup (v.adicCompletion F) →ₜ* GaloisGroupUnramifiedOutside F S :=
  (mkUnramifiedOutside F S).comp (absoluteGaloisGroupMap τ)

private lemma t2Space_galoisGroupUnramifiedOutside (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    T2Space (GaloisGroupUnramifiedOutside F S) := by
  have : IsTopologicalGroup (GaloisGroupUnramifiedOutside F S) := inferInstance
  rw [IsTopologicalGroup.t2Space_iff_one_closed, isClosed_coinduced]
  change IsClosed ((QuotientGroup.mk : AbsoluteGaloisGroup F →
      GaloisGroupUnramifiedOutside F S) ⁻¹' {(1 : GaloisGroupUnramifiedOutside F S)})
  have hpre : (QuotientGroup.mk : AbsoluteGaloisGroup F →
      GaloisGroupUnramifiedOutside F S) ⁻¹' {(1 : GaloisGroupUnramifiedOutside F S)} =
      (unramifiedOutsideNormalKernel F S : Set (AbsoluteGaloisGroup F)) := by
    ext g; simp [QuotientGroup.eq_one_iff]
  rw [hpre]
  exact isClosed_unramifiedOutsideNormalKernel F S

/-- Canonical inflation/quotient projection `G_{F, S₂} →ₜ* G_{F, S₁}` for `S₁ ⊆ S₂`. -/
def unramifiedTransferHom (F : Type*) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    GaloisGroupUnramifiedOutside F S₂ →ₜ* GaloisGroupUnramifiedOutside F S₁ :=
  let _instT2 : T2Space (GaloisGroupUnramifiedOutside F S₁) :=
    t2Space_galoisGroupUnramifiedOutside F S₁
  liftUnramifiedOutside (mkUnramifiedOutside F S₁) fun _ hv τ _ hg ↦
    localInertiaSubgroup_le_ker_mkUnramifiedOutside F S₁ (fun hmem ↦ hv (hS hmem)) τ hg

theorem unramifiedTransferHom_comp_local {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂)
    (v : HeightOneSpectrum (𝓞 F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) :
    (unramifiedTransferHom F hS).comp (localToUnramifiedHom F S₂ v τ) =
      localToUnramifiedHom F S₁ v τ := by
  let _instT2 : T2Space (GaloisGroupUnramifiedOutside F S₁) :=
    t2Space_galoisGroupUnramifiedOutside F S₁
  ext g
  change unramifiedTransferHom F hS
    (mkUnramifiedOutside F S₂ (absoluteGaloisGroupMap τ g)) = _
  rw [unramifiedTransferHom, liftUnramifiedOutside_mk]
  rfl

/-- Local restriction in degree `0`:
`H⁰(G_{F, S}, M) →+ H⁰(G_{F_v}, RestrictedAction (localToUnramifiedHom F S v τ) M)`. -/
def localCohomologyRes0 (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (M : Type*) [AddCommGroup M] [DistribMulAction (GaloisGroupUnramifiedOutside F S) M] :
    ContCohomology.H0 (GaloisGroupUnramifiedOutside F S) M →+
      ContCohomology.H0 (AbsoluteGaloisGroup (v.adicCompletion F))
        (RestrictedAction (localToUnramifiedHom F S v τ).toMonoidHom M) :=
  ContCohomology.explicitMap0 (GaloisGroupUnramifiedOutside F S) M
    (localToUnramifiedHom F S v τ).toMonoidHom RestrictedAction.addEquiv.toAddMonoidHom
    RestrictedAction.addEquiv_smul

/-- Local restriction in degree `1`:
`H¹(G_{F, S}, M) →+ H¹(G_{F_v}, RestrictedAction (localToUnramifiedHom F S v τ) M)`. -/
def localCohomologyRes1 (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (GaloisGroupUnramifiedOutside F S) M]
    [ContinuousSMul (GaloisGroupUnramifiedOutside F S) M] :
    ContCohomology.H1 (GaloisGroupUnramifiedOutside F S) M →+
      ContCohomology.H1 (AbsoluteGaloisGroup (v.adicCompletion F))
        (RestrictedAction (localToUnramifiedHom F S v τ).toMonoidHom M) :=
  ContCohomology.explicitMap1 (GaloisGroupUnramifiedOutside F S) M
    (AbsoluteGaloisGroup (v.adicCompletion F))
    (RestrictedAction (localToUnramifiedHom F S v τ).toMonoidHom M)
    (localToUnramifiedHom F S v τ) RestrictedAction.addEquiv.toAddMonoidHom
    RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul

/-- Local restriction in degree `2`:
`H²(G_{F, S}, M) →+ H²(G_{F_v}, RestrictedAction (localToUnramifiedHom F S v τ) M)`. -/
def localCohomologyRes2 (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (GaloisGroupUnramifiedOutside F S) M]
    [ContinuousSMul (GaloisGroupUnramifiedOutside F S) M] :
    ContCohomology.H2 (GaloisGroupUnramifiedOutside F S) M →+
      ContCohomology.H2 (AbsoluteGaloisGroup (v.adicCompletion F))
        (RestrictedAction (localToUnramifiedHom F S v τ).toMonoidHom M) :=
  ContCohomology.explicitMap2 (GaloisGroupUnramifiedOutside F S) M
    (AbsoluteGaloisGroup (v.adicCompletion F))
    (RestrictedAction (localToUnramifiedHom F S v τ).toMonoidHom M)
    (localToUnramifiedHom F S v τ) RestrictedAction.addEquiv.toAddMonoidHom
    RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul

/-- Local restriction of `UnramifiedModPowTateTwist F S p hSp n i` to
`ModPowTateTwist (v.adicCompletion F) p n i` in degrees `0`, `1`, and `2`. -/
def unramifiedTwistToLocalEquiv (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (i : ℤ) :
    UnramifiedModPowTateTwist F S p hSp n i ≃+ ModPowTateTwist (v.adicCompletion F) p n i where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem unramifiedTwistToLocalEquiv_smul (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    (v : HeightOneSpectrum (𝓞 F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (n : ℕ) (i : ℤ) (g : AbsoluteGaloisGroup (v.adicCompletion F))
    (x : UnramifiedModPowTateTwist F S p hSp n i) :
    unramifiedTwistToLocalEquiv F S p hSp v n i (localToUnramifiedHom F S v τ g • x) =
      g • unramifiedTwistToLocalEquiv F S p hSp v n i x := by
  ext
  change PadicInt.toZModPow n ((padicCyclotomicCharUnramified F S p hSp
      (mkUnramifiedOutside F S (absoluteGaloisGroupMap τ g)) ^ i : ℤ_[p]ˣ) : ℤ_[p]) * x.val =
    PadicInt.toZModPow n ((padicCyclotomicChar p (v.adicCompletion F) g ^ i : ℤ_[p]ˣ) : ℤ_[p]) *
      x.val
  rw [padicCyclotomicCharUnramified_mk, padicCyclotomicChar_apply,
    TauCeti.cyclotomicCharacter_absoluteGaloisGroupMap p τ g, ← padicCyclotomicChar_apply]

/-- Degree-`1` local restriction for `UnramifiedModPowTateTwist` into `ModPowTateTwist`. -/
def unramifiedTwistLocalRes1 (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    (v : HeightOneSpectrum (𝓞 F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (n : ℕ) (i : ℤ) :
    ContCohomology.H1 (GaloisGroupUnramifiedOutside F S)
        (UnramifiedModPowTateTwist F S p hSp n i) →+
      ContCohomology.H1 (AbsoluteGaloisGroup (v.adicCompletion F))
        (ModPowTateTwist (v.adicCompletion F) p n i) :=
  ContCohomology.explicitMap1 (GaloisGroupUnramifiedOutside F S) _
    (AbsoluteGaloisGroup (v.adicCompletion F)) _
    (localToUnramifiedHom F S v τ)
    (unramifiedTwistToLocalEquiv F S p hSp v n i).toAddMonoidHom
    continuous_of_discreteTopology
    (unramifiedTwistToLocalEquiv_smul F S p hSp v τ n i)

/-- Degree-`2` local restriction for `UnramifiedModPowTateTwist` into `ModPowTateTwist`. -/
def unramifiedTwistLocalRes2 (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    (v : HeightOneSpectrum (𝓞 F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (n : ℕ) (i : ℤ) :
    ContCohomology.H2 (GaloisGroupUnramifiedOutside F S)
        (UnramifiedModPowTateTwist F S p hSp n i) →+
      ContCohomology.H2 (AbsoluteGaloisGroup (v.adicCompletion F))
        (ModPowTateTwist (v.adicCompletion F) p n i) :=
  ContCohomology.explicitMap2 (GaloisGroupUnramifiedOutside F S) _
    (AbsoluteGaloisGroup (v.adicCompletion F)) _
    (localToUnramifiedHom F S v τ)
    (unramifiedTwistToLocalEquiv F S p hSp v n i).toAddMonoidHom
    continuous_of_discreteTopology
    (unramifiedTwistToLocalEquiv_smul F S p hSp v τ n i)

/-- The **first Tate–Shafarevich group** `Ш¹_S(F, M)` as the intersection over `v ∈ S` (and all
local embeddings `τ`) of the kernels of `localCohomologyRes1`. -/
def shaOneS (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (GaloisGroupUnramifiedOutside F S) M]
    [ContinuousSMul (GaloisGroupUnramifiedOutside F S) M] :
    AddSubgroup (ContCohomology.H1 (GaloisGroupUnramifiedOutside F S) M) :=
  ⨅ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∈ S)
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
      (localCohomologyRes1 F S v τ M).ker

/-- The **second Tate–Shafarevich group** `Ш²_S(F, M)` as the intersection over `v ∈ S` (and all
local embeddings `τ`) of the kernels of `localCohomologyRes2`. -/
def shaTwoS (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (GaloisGroupUnramifiedOutside F S) M]
    [ContinuousSMul (GaloisGroupUnramifiedOutside F S) M] :
    AddSubgroup (ContCohomology.H2 (GaloisGroupUnramifiedOutside F S) M) :=
  ⨅ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∈ S)
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
      (localCohomologyRes2 F S v τ M).ker

theorem mem_shaOneS_iff {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (GaloisGroupUnramifiedOutside F S) M]
    [ContinuousSMul (GaloisGroupUnramifiedOutside F S) M]
    {x : ContCohomology.H1 (GaloisGroupUnramifiedOutside F S) M} :
    x ∈ shaOneS F S M ↔
      ∀ v ∈ S, ∀ (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
        localCohomologyRes1 F S v τ M x = 0 := by
  simp [shaOneS, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

theorem mem_shaTwoS_iff {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (GaloisGroupUnramifiedOutside F S) M]
    [ContinuousSMul (GaloisGroupUnramifiedOutside F S) M]
    {x : ContCohomology.H2 (GaloisGroupUnramifiedOutside F S) M} :
    x ∈ shaTwoS F S M ↔
      ∀ v ∈ S, ∀ (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
        localCohomologyRes2 F S v τ M x = 0 := by
  simp [shaTwoS, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

/-- Enlarging `S₁ ⊆ S₂` shrinks the Tate–Shafarevich subgroup `Ш¹` under inflation
`H¹(G_{F, S₁}, M) →+ H¹(G_{F, S₂}, RestrictedAction (unramifiedTransferHom F hS) M)`. -/
theorem shaOneS_antitone {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂)
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (GaloisGroupUnramifiedOutside F S₁) M]
    [ContinuousSMul (GaloisGroupUnramifiedOutside F S₁) M] :
    (shaOneS F S₂ (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)).comap
        (ContCohomology.explicitMap1 (GaloisGroupUnramifiedOutside F S₁) M
          (GaloisGroupUnramifiedOutside F S₂)
          (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
          (unramifiedTransferHom F hS) RestrictedAction.addEquiv.toAddMonoidHom
          RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul) ≤
      shaOneS F S₁ M := by
  intro x hx
  rw [AddSubgroup.mem_comap, mem_shaOneS_iff] at hx
  rw [mem_shaOneS_iff]
  intro v hv τ
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hx' := hx v (hS hv) τ
  have hmk₁ :
      ContCohomology.explicitMap1 (GaloisGroupUnramifiedOutside F S₁) M
          (GaloisGroupUnramifiedOutside F S₂)
          (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
          (unramifiedTransferHom F hS) RestrictedAction.addEquiv.toAddMonoidHom
          RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul ↑c =
        ↑(ContCohomology.cocyclesMap1 (GaloisGroupUnramifiedOutside F S₁) M
          (GaloisGroupUnramifiedOutside F S₂)
          (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
          (unramifiedTransferHom F hS) RestrictedAction.addEquiv.toAddMonoidHom
          RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul c) :=
    ContCohomology.explicitMap1_mk _ _ _ _ _ _ _ _ c
  have hmk₂ :
      localCohomologyRes1 F S₂ v τ
          (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
          ↑(ContCohomology.cocyclesMap1 (GaloisGroupUnramifiedOutside F S₁) M
            (GaloisGroupUnramifiedOutside F S₂)
            (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
            (unramifiedTransferHom F hS) RestrictedAction.addEquiv.toAddMonoidHom
            RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul c) =
        ↑(ContCohomology.cocyclesMap1 (GaloisGroupUnramifiedOutside F S₂)
          (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
          (AbsoluteGaloisGroup (v.adicCompletion F))
          (RestrictedAction (localToUnramifiedHom F S₂ v τ).toMonoidHom
            (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M))
          (localToUnramifiedHom F S₂ v τ) RestrictedAction.addEquiv.toAddMonoidHom
          RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul
          (ContCohomology.cocyclesMap1 (GaloisGroupUnramifiedOutside F S₁) M
            (GaloisGroupUnramifiedOutside F S₂)
            (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
            (unramifiedTransferHom F hS) RestrictedAction.addEquiv.toAddMonoidHom
            RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul c)) := by
    dsimp only [localCohomologyRes1]
    exact ContCohomology.explicitMap1_mk _ _ _ _ _ _ _ _ _
  rw [hmk₁, hmk₂] at hx'
  rw [ContCohomology.H1pi_eq_zero_iff, ContCohomology.mem_B1_iff,
    ContCohomology.coe_cocyclesMap1] at hx'
  obtain ⟨m₂, hm₂⟩ := hx'
  have hmk₀ :
      localCohomologyRes1 F S₁ v τ M ↑c =
        ↑(ContCohomology.cocyclesMap1 (GaloisGroupUnramifiedOutside F S₁) M
          (AbsoluteGaloisGroup (v.adicCompletion F))
          (RestrictedAction (localToUnramifiedHom F S₁ v τ).toMonoidHom M)
          (localToUnramifiedHom F S₁ v τ) RestrictedAction.addEquiv.toAddMonoidHom
          RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul c) := by
    dsimp only [localCohomologyRes1]
    exact ContCohomology.explicitMap1_mk _ _ _ _ _ _ _ _ c
  rw [hmk₀]
  rw [ContCohomology.H1pi_eq_zero_iff, ContCohomology.mem_B1_iff,
    ContCohomology.coe_cocyclesMap1]
  refine ⟨⟨m₂.val.val⟩, fun g ↦ ?_⟩
  have hg := congrArg (fun a ↦ a.val.val) (hm₂ g)
  rw [ContCohomology.cochainsMap1_apply, ContCohomology.coe_cocyclesMap1,
    ContCohomology.cochainsMap1_apply] at hg
  ext
  rw [ContCohomology.cochainsMap1_apply]
  change (localToUnramifiedHom F S₁ v τ g) • m₂.val.val - m₂.val.val =
    c.1 (localToUnramifiedHom F S₁ v τ g)
  rw [← unramifiedTransferHom_comp_local hS v τ]
  exact hg

/-- Enlarging `S₁ ⊆ S₂` shrinks the Tate–Shafarevich subgroup `Ш²` under inflation
`H²(G_{F, S₁}, M) →+ H²(G_{F, S₂}, RestrictedAction (unramifiedTransferHom F hS) M)`. -/
theorem shaTwoS_antitone {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂)
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (GaloisGroupUnramifiedOutside F S₁) M]
    [ContinuousSMul (GaloisGroupUnramifiedOutside F S₁) M] :
    (shaTwoS F S₂ (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)).comap
        (ContCohomology.explicitMap2 (GaloisGroupUnramifiedOutside F S₁) M
          (GaloisGroupUnramifiedOutside F S₂)
          (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
          (unramifiedTransferHom F hS) RestrictedAction.addEquiv.toAddMonoidHom
          RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul) ≤
      shaTwoS F S₁ M := by
  intro x hx
  rw [AddSubgroup.mem_comap, mem_shaTwoS_iff] at hx
  rw [mem_shaTwoS_iff]
  intro v hv τ
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hx' := hx v (hS hv) τ
  have hmk₁ :
      ContCohomology.explicitMap2 (GaloisGroupUnramifiedOutside F S₁) M
          (GaloisGroupUnramifiedOutside F S₂)
          (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
          (unramifiedTransferHom F hS) RestrictedAction.addEquiv.toAddMonoidHom
          RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul ↑c =
        ↑(ContCohomology.cocyclesMap2 (GaloisGroupUnramifiedOutside F S₁) M
          (GaloisGroupUnramifiedOutside F S₂)
          (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
          (unramifiedTransferHom F hS) RestrictedAction.addEquiv.toAddMonoidHom
          RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul c) :=
    ContCohomology.explicitMap2_mk _ _ _ _ _ _ _ _ c
  have hmk₂ :
      localCohomologyRes2 F S₂ v τ
          (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
          ↑(ContCohomology.cocyclesMap2 (GaloisGroupUnramifiedOutside F S₁) M
            (GaloisGroupUnramifiedOutside F S₂)
            (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
            (unramifiedTransferHom F hS) RestrictedAction.addEquiv.toAddMonoidHom
            RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul c) =
        ↑(ContCohomology.cocyclesMap2 (GaloisGroupUnramifiedOutside F S₂)
          (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
          (AbsoluteGaloisGroup (v.adicCompletion F))
          (RestrictedAction (localToUnramifiedHom F S₂ v τ).toMonoidHom
            (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M))
          (localToUnramifiedHom F S₂ v τ) RestrictedAction.addEquiv.toAddMonoidHom
          RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul
          (ContCohomology.cocyclesMap2 (GaloisGroupUnramifiedOutside F S₁) M
            (GaloisGroupUnramifiedOutside F S₂)
            (RestrictedAction (unramifiedTransferHom F hS).toMonoidHom M)
            (unramifiedTransferHom F hS) RestrictedAction.addEquiv.toAddMonoidHom
            RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul c)) := by
    dsimp only [localCohomologyRes2]
    exact ContCohomology.explicitMap2_mk _ _ _ _ _ _ _ _ _
  rw [hmk₁, hmk₂] at hx'
  rw [ContCohomology.H2pi_eq_zero_iff, ContCohomology.mem_B2_iff,
    ContCohomology.coe_cocyclesMap2] at hx'
  obtain ⟨b₂, hb₂_cont, hb₂⟩ := hx'
  have hmk₀ :
      localCohomologyRes2 F S₁ v τ M ↑c =
        ↑(ContCohomology.cocyclesMap2 (GaloisGroupUnramifiedOutside F S₁) M
          (AbsoluteGaloisGroup (v.adicCompletion F))
          (RestrictedAction (localToUnramifiedHom F S₁ v τ).toMonoidHom M)
          (localToUnramifiedHom F S₁ v τ) RestrictedAction.addEquiv.toAddMonoidHom
          RestrictedAction.continuous_addEquiv_hom RestrictedAction.addEquiv_smul c) := by
    dsimp only [localCohomologyRes2]
    exact ContCohomology.explicitMap2_mk _ _ _ _ _ _ _ _ c
  rw [hmk₀]
  rw [ContCohomology.H2pi_eq_zero_iff, ContCohomology.mem_B2_iff,
    ContCohomology.coe_cocyclesMap2]
  refine ⟨fun g ↦ ⟨(b₂ g).val.val⟩, ?_, ?_⟩
  · rw [RestrictedAction.isInducing_val.continuous_iff]
    change Continuous (fun g ↦ (b₂ g).val.val)
    exact RestrictedAction.continuous_val.comp (RestrictedAction.continuous_val.comp hb₂_cont)
  · funext ⟨g, h⟩
    have hgh := congrArg (fun a ↦ a.val.val) (congrFun hb₂ (g, h))
    rw [ContCohomology.d1_apply, ContCohomology.cochainsMap2_apply,
      ContCohomology.coe_cocyclesMap2, ContCohomology.cochainsMap2_apply] at hgh
    ext
    rw [ContCohomology.d1_apply, ContCohomology.cochainsMap2_apply]
    change (localToUnramifiedHom F S₁ v τ g) • (b₂ h).val.val - (b₂ (g * h)).val.val +
        (b₂ g).val.val =
      c.1 (localToUnramifiedHom F S₁ v τ g, localToUnramifiedHom F S₁ v τ h)
    rw [← unramifiedTransferHom_comp_local hS v τ]
    exact hgh

/-- In a fixed ambient `G_{F, S}`-cohomology group, enlarging the local vanishing set `R ⊆ S`
shrinks `⋂_{v ∈ R} ker(res_v)`. -/
def shaOneSubset (F : Type*) [Field F] [NumberField F]
    (S R : Set (HeightOneSpectrum (𝓞 F)))
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (GaloisGroupUnramifiedOutside F S) M]
    [ContinuousSMul (GaloisGroupUnramifiedOutside F S) M] :
    AddSubgroup (ContCohomology.H1 (GaloisGroupUnramifiedOutside F S) M) :=
  ⨅ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∈ R)
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
      (localCohomologyRes1 F S v τ M).ker

/-- In a fixed ambient `G_{F, S}`-cohomology group, enlarging `R₁ ⊆ R₂` shrinks `shaOneSubset`. -/
theorem shaOneSubset_antitone (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (GaloisGroupUnramifiedOutside F S) M]
    [ContinuousSMul (GaloisGroupUnramifiedOutside F S) M] :
    Antitone (fun R ↦ shaOneSubset F S R M) := fun _ _ hR _ hx ↦ by
  simp only [shaOneSubset, AddSubgroup.mem_iInf] at hx ⊢
  exact fun v hv τ ↦ hx v (hR hv) τ

/-! #### Exact-sequence cardinality algebra for finite abelian groups -/

/-- Short exact sequence cardinality identity: if `0 → A → B → C → 0` is exact, then
`#B = #A * #C`. -/
theorem natCard_shortExact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C)
    (hf : Function.Injective f) (hfg : f.range = g.ker) (hg : Function.Surjective g) :
    Nat.card B = Nat.card A * Nat.card C := by
  have hkr := AddSubgroup.card_ker_mul_card_range g
  have hker_eq : Nat.card g.ker = Nat.card A := by
    rw [← hfg]
    exact Nat.card_congr (Equiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).symm
  have hrg_eq : Nat.card g.range = Nat.card C := by
    have htop : g.range = ⊤ := AddMonoidHom.range_eq_top.mpr hg
    rw [htop]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  rw [← hkr, hker_eq, hrg_eq]

private lemma natCard_eq_mul_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ B) (g : B →+ C) (hfg : f.range = g.ker) :
    Nat.card B = Nat.card f.range * Nat.card g.range := by
  rw [hfg, AddSubgroup.card_ker_mul_card_range g]

/-- **4-term exact sequence alternating-cardinality identity**: if
`0 → A₀ → A₁ → A₂ → A₃ → 0` is exact for finite abelian groups, then
`#A₀ * #A₂ = #A₁ * #A₃`. -/
theorem natCard_exactFourTerm_alternating {A₀ A₁ A₂ A₃ : Type*}
    [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    (f₀ : A₀ →+ A₁) (f₁ : A₁ →+ A₂) (f₂ : A₂ →+ A₃)
    (hf₀ : Function.Injective f₀) (h01 : f₀.range = f₁.ker)
    (h12 : f₁.range = f₂.ker) (hf₂ : Function.Surjective f₂) :
    Nat.card A₀ * Nat.card A₂ = Nat.card A₁ * Nat.card A₃ := by
  have hA0 : Nat.card A₀ = Nat.card f₀.range :=
    Nat.card_congr (Equiv.ofBijective f₀.rangeRestrict
      ⟨fun _ _ h ↦ hf₀ (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)
  have hA1 : Nat.card A₁ = Nat.card f₀.range * Nat.card f₁.range :=
    natCard_eq_mul_of_exact f₀ f₁ h01
  have hA2 : Nat.card A₂ = Nat.card f₁.range * Nat.card f₂.range :=
    natCard_eq_mul_of_exact f₁ f₂ h12
  have hA3 : Nat.card A₃ = Nat.card f₂.range := by
    rw [AddMonoidHom.range_eq_top.mpr hf₂]
    exact (Nat.card_congr AddSubgroup.topEquiv.toEquiv).symm
  rw [hA0, hA1, hA2, hA3]
  ring

/-- **9-term exact sequence alternating-cardinality identity**: if
`0 → A₀ → A₁ → A₂ → A₃ → A₄ → A₅ → A₆ → A₇ → A₈ → 0` is exact for finite abelian groups, then
`#A₀ * #A₂ * #A₄ * #A₆ * #A₈ = #A₁ * #A₃ * #A₅ * #A₇`. -/
theorem natCard_exactNineTerm_alternating
    {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Type*}
    [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup A₄] [AddCommGroup A₅] [AddCommGroup A₆] [AddCommGroup A₇]
    [AddCommGroup A₈]
    (f₀ : A₀ →+ A₁) (f₁ : A₁ →+ A₂) (f₂ : A₂ →+ A₃) (f₃ : A₃ →+ A₄)
    (f₄ : A₄ →+ A₅) (f₅ : A₅ →+ A₆) (f₆ : A₆ →+ A₇) (f₇ : A₇ →+ A₈)
    (hf₀ : Function.Injective f₀)
    (h01 : f₀.range = f₁.ker) (h12 : f₁.range = f₂.ker) (h23 : f₂.range = f₃.ker)
    (h34 : f₃.range = f₄.ker) (h45 : f₄.range = f₅.ker) (h56 : f₅.range = f₆.ker)
    (h67 : f₆.range = f₇.ker) (hf₇ : Function.Surjective f₇) :
    Nat.card A₀ * Nat.card A₂ * Nat.card A₄ * Nat.card A₆ * Nat.card A₈ =
      Nat.card A₁ * Nat.card A₃ * Nat.card A₅ * Nat.card A₇ := by
  have hA0 : Nat.card A₀ = Nat.card f₀.range :=
    Nat.card_congr (Equiv.ofBijective f₀.rangeRestrict
      ⟨fun _ _ h ↦ hf₀ (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)
  have hA1 := natCard_eq_mul_of_exact f₀ f₁ h01
  have hA2 := natCard_eq_mul_of_exact f₁ f₂ h12
  have hA3 := natCard_eq_mul_of_exact f₂ f₃ h23
  have hA4 := natCard_eq_mul_of_exact f₃ f₄ h34
  have hA5 := natCard_eq_mul_of_exact f₄ f₅ h45
  have hA6 := natCard_eq_mul_of_exact f₅ f₆ h56
  have hA7 := natCard_eq_mul_of_exact f₆ f₇ h67
  have hA8 : Nat.card A₈ = Nat.card f₇.range := by
    rw [AddMonoidHom.range_eq_top.mpr hf₇]
    exact (Nat.card_congr AddSubgroup.topEquiv.toEquiv).symm
  rw [hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8]
  ring

/-- **Prime-enlargement factor identity for `Sha²`**: given Poitou–Tate 4-term exact sequences
`0 → Sha²(S) → H²(G_{F, S}) → Loc²(S) → D₀ → 0` and
`0 → Sha²(S') → H²(G_{F, S'}) → Loc²(S) × H²(F_v) → D₀ → 0`
of finite abelian groups, `#Sha²(S') * #H²(G_{F, S}) * #H²(F_v) = #Sha²(S) * #H²(G_{F, S'})`. -/
theorem natCard_shaTwo_primeEnlargement_eq
    {Sha₂ H₂ Loc₂ Locᵥ Sha₂' H₂' D₀ : Type*}
    [AddCommGroup Sha₂] [AddCommGroup H₂] [AddCommGroup Loc₂] [AddCommGroup Locᵥ]
    [AddCommGroup Sha₂'] [AddCommGroup H₂'] [AddCommGroup D₀]
    [Finite Loc₂] [Finite D₀]
    (i : Sha₂ →+ H₂) (r : H₂ →+ Loc₂) (δ : Loc₂ →+ D₀)
    (hi : Function.Injective i) (hir : i.range = r.ker)
    (hrδ : r.range = δ.ker) (hδ : Function.Surjective δ)
    (i' : Sha₂' →+ H₂') (r' : H₂' →+ Loc₂ × Locᵥ) (δ' : Loc₂ × Locᵥ →+ D₀)
    (hi' : Function.Injective i') (hir' : i'.range = r'.ker)
    (hrδ' : r'.range = δ'.ker) (hδ' : Function.Surjective δ') :
    Nat.card Sha₂' * Nat.card H₂ * Nat.card Locᵥ =
      Nat.card Sha₂ * Nat.card H₂' := by
  have h1 := natCard_exactFourTerm_alternating i r δ hi hir hrδ hδ
  have h2 := natCard_exactFourTerm_alternating i' r' δ' hi' hir' hrδ' hδ'
  rw [Nat.card_prod] at h2
  have hpos_loc : 0 < Nat.card Loc₂ := Nat.card_pos
  have hpos_d0 : 0 < Nat.card D₀ := Nat.card_pos
  have hmul : (Nat.card Loc₂ * Nat.card D₀) * (Nat.card Sha₂' * Nat.card H₂ * Nat.card Locᵥ) =
      (Nat.card Loc₂ * Nat.card D₀) * (Nat.card Sha₂ * Nat.card H₂') := by
    calc (Nat.card Loc₂ * Nat.card D₀) * (Nat.card Sha₂' * Nat.card H₂ * Nat.card Locᵥ)
        = (Nat.card Sha₂' * (Nat.card Loc₂ * Nat.card Locᵥ)) * (Nat.card H₂ * Nat.card D₀) := by
          ring
      _ = (Nat.card H₂' * Nat.card D₀) * (Nat.card Sha₂ * Nat.card Loc₂) := by
          rw [h2, ← h1]
      _ = (Nat.card Loc₂ * Nat.card D₀) * (Nat.card Sha₂ * Nat.card H₂') := by
          ring
  exact mul_left_cancel₀ (Nat.mul_pos hpos_loc hpos_d0).ne' hmul

/-- **Prime-enlargement factor identity with global `H²` kernel/cokernel**: combining
`natCard_shaTwo_primeEnlargement_eq` with `0 → K → H²(G_{F, S}) → H²(G_{F, S'}) → C → 0` yields
`#Sha²(S') * #K * #H²(F_v) = #Sha²(S) * #C`. -/
theorem natCard_shaTwo_enlargement_factor
    {Sha₂ H₂ Loc₂ Locᵥ Sha₂' H₂' D₀ K C : Type*}
    [AddCommGroup Sha₂] [AddCommGroup H₂] [AddCommGroup Loc₂] [AddCommGroup Locᵥ]
    [AddCommGroup Sha₂'] [AddCommGroup H₂'] [AddCommGroup D₀]
    [AddCommGroup K] [AddCommGroup C]
    [Finite H₂] [Finite Loc₂]
    [Finite H₂'] [Finite D₀]
    (i : Sha₂ →+ H₂) (r : H₂ →+ Loc₂) (δ : Loc₂ →+ D₀)
    (hi : Function.Injective i) (hir : i.range = r.ker)
    (hrδ : r.range = δ.ker) (hδ : Function.Surjective δ)
    (i' : Sha₂' →+ H₂') (r' : H₂' →+ Loc₂ × Locᵥ) (δ' : Loc₂ × Locᵥ →+ D₀)
    (hi' : Function.Injective i') (hir' : i'.range = r'.ker)
    (hrδ' : r'.range = δ'.ker) (hδ' : Function.Surjective δ')
    (j : K →+ H₂) (inf : H₂ →+ H₂') (q : H₂' →+ C)
    (hj : Function.Injective j) (hjinf : j.range = inf.ker)
    (hinfq : inf.range = q.ker) (hq : Function.Surjective q) :
    Nat.card Sha₂' * Nat.card K * Nat.card Locᵥ =
      Nat.card Sha₂ * Nat.card C := by
  have he := natCard_shaTwo_primeEnlargement_eq i r δ hi hir hrδ hδ i' r' δ' hi' hir' hrδ' hδ'
  have hk := natCard_exactFourTerm_alternating j inf q hj hjinf hinfq hq
  have hpos_h2 : 0 < Nat.card H₂ := Nat.card_pos
  have hpos_h2' : 0 < Nat.card H₂' := Nat.card_pos
  have hmul : (Nat.card H₂ * Nat.card H₂') * (Nat.card Sha₂' * Nat.card K * Nat.card Locᵥ) =
      (Nat.card H₂ * Nat.card H₂') * (Nat.card Sha₂ * Nat.card C) := by
    calc (Nat.card H₂ * Nat.card H₂') * (Nat.card Sha₂' * Nat.card K * Nat.card Locᵥ)
        = (Nat.card Sha₂' * Nat.card H₂ * Nat.card Locᵥ) * (Nat.card K * Nat.card H₂') := by
          ring
      _ = (Nat.card Sha₂ * Nat.card H₂') * (Nat.card H₂ * Nat.card C) := by
          rw [he, hk]
      _ = (Nat.card H₂ * Nat.card H₂') * (Nat.card Sha₂ * Nat.card C) := by
          ring
  exact mul_left_cancel₀ (Nat.mul_pos hpos_h2 hpos_h2').ne' hmul

end LocalRestrictionAndSha

/-! ### 4. Unnamed non-vacuity and sharpness examples -/

section Examples

example (p n : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (hvp : (p : 𝓞 F) ∉ v.asIdeal) :
    Nat.card (ContCohomology.H2 (AbsoluteGaloisGroup (v.adicCompletion F))
      (ModPowTateTwist (v.adicCompletion F) p n 2)) =
      p ^ min n (padicValNat p (Nat.card (IsLocalRing.ResidueField
        ↥(ValuativeRel.valuation (v.adicCompletion F)).integer) - 1)) := by
  have h := natCard_h2_tameUnramifiedTwist (F := F) (p := p) hvp n (m := 1) le_rfl
  simpa [pow_one] using h

example (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite A] [Finite B] [Finite C] (f : A →+ B) (g : B →+ C)
    (hf : Function.Injective f) (hfg : f.range = g.ker) (hg : Function.Surjective g) :
    Nat.card B = Nat.card A * Nat.card C :=
  natCard_shortExact f g hf hfg hg

example :
    Nat.card (ContCohomology.H2 (AbsoluteGaloisGroup ℚ_[3]) (ModPowTateTwist ℚ_[3] 3 1 1)) =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup ℚ_[3]) (ModPowTateTwist ℚ_[3] 3 1 0)) :=
  natCard_h2_modPowTateTwist_eq_h0_dual ℚ_[3] 3 1 1

end Examples

end PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality
