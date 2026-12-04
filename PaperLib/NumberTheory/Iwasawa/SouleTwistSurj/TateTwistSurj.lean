module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Prescription
public import TauCeti.NumberTheory.NumberField.Kummer.SelmerGroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteCyclic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.GroupAction.TypeTags

/-!
# Soulé's Cyclotomic Twisting-Corestriction and Étale Chern Finite-Cokernel Bridge

This module establishes the continuous-cohomology Tate-twist descent, Bockstein level propagation,
exact modulo-$\ell^n$ reduction kernel, finite-cokernel étale Chern divisibility bounds, and
smoothed cyclotomic unit Kummer bridges underlying Soulé's finiteness and Voronoi cardinality bounds
for higher étale Tate-twist cohomology $H^2(G_{F, S}, \mathbb{Z}_\ell(i))$ at weights $i \ge 2$
(C. Soulé, *Invent. Math.* 55 (1979), 251–295; *J. Reine Angew. Math.* 517 (1999), 199–209).

## Main declarations

* **Cyclotomic kernel subgroups and prime-to-$\ell$ twisting-corestriction**:
  `zpowContinuousChar`, `modPowCharHom`, `modPowCharKer`, `isOpen_modPowCharKer`,
  `finiteIndex_and_index_dvd_totient_modPowCharKer`, `isUnit_natCast_padicInt_of_coprime`,
  `coprime_index_modPowCharKer_one`, `modPowCharKer_smul_zModTwist`, `souleLevelTwistEquiv`,
  `souleLevelTwistH1Equiv`, `souleLevelTwistH2Equiv`, `souleTwistCorH1`, `souleTwistCorH2`,
  `injective_res1_and_surjective_souleTwistCorH1_one`,
  `injective_res2_and_surjective_souleTwistCorH2_one`, `finite_and_card_dvd_modOne_of_ker`.
* **Bockstein level induction and Soulé's $(i - 1)!$ étale Chern finite-cokernel bridge**:
  `finite_h2_zModTwist_of_modOne`, `padicLineScaleHom`, `padicLineH2Scale`, `padicLineModProj`,
  `padicLineH2ModProj`, `mem_ker_padicLineH2ModProj_iff`, `rescaledEtaleChern`,
  `finite_and_card_dvd_of_coker_nsmul`, `surjective_rescaledEtaleChern_and_card_dvd`,
  `soule_factorial_etaleChern_bridge`, `sum_log_natCard_le_log_source_of_prime_dvd`.
* **Smoothed cyclotomic units, unramified Kummer classes, and small-prime factorial sharpness**:
  `cyclotomicSmoothedUnit`, `sub_one_mul_cyclotomicSmoothedUnit`, `map_cyclotomicSmoothedUnit_pow`,
  `unit_kummerMap_mem_unramifiedOutside`, `cyclotomicSmoothedUnit_kummerMap_mem_unramifiedOutside`,
  `globalUnitTwistHom`, `globalUnitTwistHom_weight_one`, `smallPrime_factorial_coker_sharpness`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology
open scoped BigOperators NumberField Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj

/-! ### 1. Cyclotomic Kernel Open Subgroups and Coprime Twisting-Corestriction -/

section CyclotomicTwistCorestriction

universe u

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]

/-- The $r$-th integer power $\chi^r : G \toₜ* \mathbb{Z}_\ell^\times$ of a continuous
$\ell$-adic character $\chi$. -/
@[expose]
def zpowContinuousChar (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) : G →ₜ* ℤ_[ℓ]ˣ where
  toFun g := χ g ^ r
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul]
    exact (Commute.all (χ g) (χ h)).mul_zpow r
  continuous_toFun := (continuous_zpow r).comp χ.continuous

/-- Pointwise evaluation of `zpowContinuousChar χ r`. -/
@[simp]
theorem zpowContinuousChar_apply (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (g : G) :
    zpowContinuousChar χ r g = χ g ^ r :=
  rfl

/-- Unit-exponent identity `zpowContinuousChar χ 1 = χ`. -/
@[simp]
theorem zpowContinuousChar_one (χ : G →ₜ* ℤ_[ℓ]ˣ) :
    zpowContinuousChar χ 1 = χ :=
  ContinuousMonoidHom.ext fun g ↦ zpow_one (χ g)

/-- Addition law $\chi^{r + s} = \chi^r \cdot \chi^s$ for `zpowContinuousChar`. -/
theorem zpowContinuousChar_add_apply (χ : G →ₜ* ℤ_[ℓ]ˣ) (r s : ℤ) (g : G) :
    zpowContinuousChar χ (r + s) g = zpowContinuousChar χ r g * zpowContinuousChar χ s g :=
  zpow_add (χ g) r s

/-- Modulo-$\ell^n$ unit character $G \to* (\mathbb{Z}/\ell^n\mathbb{Z})^\times$ induced by a
continuous $\ell$-adic character $\chi : G \toₜ* \mathbb{Z}_\ell^\times$. -/
@[expose]
def modPowCharHom (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) : G →* (ZMod (ℓ ^ n))ˣ :=
  (Units.map (PadicInt.toZModPow n).toMonoidHom).comp χ.toMonoidHom

/-- Underlying `ZMod (ℓ ^ n)` value of `modPowCharHom χ n g`. -/
@[simp]
theorem val_modPowCharHom_apply (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (g : G) :
    ((modPowCharHom χ n g : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) =
      PadicInt.toZModPow n (χ g : ℤ_[ℓ]) :=
  rfl

/-- Kernel subgroup $U_n(\chi) = \ker(G \to (\mathbb{Z}/\ell^n\mathbb{Z})^\times)$ trivializing
modulo-$\ell^n$ cyclotomic twists. -/
@[expose]
def modPowCharKer (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) : Subgroup G :=
  (modPowCharHom χ n).ker

/-- Membership criterion for `modPowCharKer χ n`. -/
@[simp]
theorem mem_modPowCharKer_iff (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (g : G) :
    g ∈ modPowCharKer χ n ↔ PadicInt.toZModPow n (χ g : ℤ_[ℓ]) = 1 := by
  rw [modPowCharKer, MonoidHom.mem_ker, Units.ext_iff, val_modPowCharHom_apply, Units.val_one]

/-- Normality of `modPowCharKer χ n` in `G`. -/
scoped instance instNormalModPowCharKer (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) :
    (modPowCharKer χ n).Normal :=
  MonoidHom.normal_ker (modPowCharHom χ n)

/-- Openness of the cyclotomic kernel subgroup `modPowCharKer χ n` in `G`. -/
theorem isOpen_modPowCharKer (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) :
    IsOpen (modPowCharKer χ n : Set G) := by
  have hcont : Continuous (fun g : G ↦ PadicInt.toZModPow n (χ g : ℤ_[ℓ])) :=
    (PadicInt.continuous_toZModPow n).comp (Units.continuous_val.comp χ.continuous)
  have hpre : (modPowCharKer χ n : Set G) =
      (fun g : G ↦ PadicInt.toZModPow n (χ g : ℤ_[ℓ])) ⁻¹' ({1} : Set (ZMod (ℓ ^ n))) := by
    ext g
    simp [mem_modPowCharKer_iff]
  rw [hpre]
  exact (isOpen_discrete ({1} : Set (ZMod (ℓ ^ n)))).preimage hcont

/-- Finite-index property and Euler-totient divisibility `[G : modPowCharKer χ n] ∣ φ(ℓ^n)`. -/
theorem finiteIndex_and_index_dvd_totient_modPowCharKer (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) :
    (modPowCharKer χ n).FiniteIndex ∧ (modPowCharKer χ n).index ∣ Nat.totient (ℓ ^ n) := by
  have h_nz : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let ι : G ⧸ modPowCharKer χ n →* (ZMod (ℓ ^ n))ˣ :=
    QuotientGroup.kerLift (modPowCharHom χ n)
  have hι : Function.Injective ι := QuotientGroup.kerLift_injective (modPowCharHom χ n)
  have hfin_q : Finite (G ⧸ modPowCharKer χ n) := Finite.of_injective ι hι
  have hdvd : (modPowCharKer χ n).index ∣ Nat.card (ZMod (ℓ ^ n))ˣ := by
    rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofInjective ι hι)]
    exact Subgroup.card_subgroup_dvd_card ι.range
  rw [Nat.card_eq_fintype_card (α := (ZMod (ℓ ^ n))ˣ), ZMod.card_units_eq_totient] at hdvd
  have hne0 : (modPowCharKer χ n).index ≠ 0 := by
    rw [Subgroup.index_eq_card]
    exact (Nat.card_pos (α := G ⧸ modPowCharKer χ n)).ne'
  exact ⟨⟨hne0⟩, hdvd⟩

/-- Scoped `FiniteIndex` instance on `modPowCharKer χ n`. -/
scoped instance instFiniteIndexModPowCharKer (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) :
    (modPowCharKer χ n).FiniteIndex :=
  (finiteIndex_and_index_dvd_totient_modPowCharKer χ n).1

/-- Prime-coprime natural numbers cast to units in `ℤ_[ℓ]`. -/
theorem isUnit_natCast_padicInt_of_coprime {m : ℕ} (hcop : Nat.Coprime m ℓ) :
    IsUnit (m : ℤ_[ℓ]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop.symm)

/-- At level `n = 1`, `[G : modPowCharKer χ 1]` divides `ℓ - 1`, hence is coprime to `ℓ` and
invertible in `ℤ_[ℓ]`. -/
theorem coprime_index_modPowCharKer_one (χ : G →ₜ* ℤ_[ℓ]ˣ) :
    Nat.Coprime (modPowCharKer χ 1).index ℓ ∧
      IsUnit (((modPowCharKer χ 1).index : ℕ) : ℤ_[ℓ]) := by
  have hdvd : (modPowCharKer χ 1).index ∣ ℓ - 1 := by
    have h1 := (finiteIndex_and_index_dvd_totient_modPowCharKer χ 1).2
    rwa [pow_one, Nat.totient_prime hℓ.out] at h1
  have hnot_dvd : ¬ ℓ ∣ (modPowCharKer χ 1).index := by
    intro hld
    have hpos : 0 < ℓ - 1 := Nat.sub_pos_of_lt hℓ.out.one_lt
    have hle : ℓ ≤ ℓ - 1 := Nat.le_of_dvd hpos (hld.trans hdvd)
    omega
  have hcop : Nat.Coprime (modPowCharKer χ 1).index ℓ :=
    (hℓ.out.coprime_iff_not_dvd.mpr hnot_dvd).symm
  exact ⟨hcop, isUnit_natCast_padicInt_of_coprime hcop⟩

/-- Every element of `modPowCharKer χ n` acts trivially on `ZModTwist (zpowContinuousChar χ r) n`
for every integer weight `r : ℤ`. -/
theorem modPowCharKer_smul_zModTwist (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r : ℤ)
    (u : modPowCharKer χ n) (x : ZModTwist (zpowContinuousChar χ r) n) :
    u • x = x := by
  have hu1 : modPowCharHom χ n u.1 = 1 :=
    Units.ext ((mem_modPowCharKer_iff χ n u.1).mp u.2)
  have hur : PadicInt.toZModPow n ((zpowContinuousChar χ r u.1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := by
    have hpow : Units.map (PadicInt.toZModPow n).toMonoidHom (χ u.1 ^ r) = 1 := by
      rw [map_zpow]
      change (modPowCharHom χ n u.1) ^ r = 1
      rw [hu1, one_zpow]
    exact congrArg Units.val hpow
  ext1
  change charScalar (zpowContinuousChar χ r) n u.1 * x.val = x.val
  rw [charScalar_apply, hur, one_mul]

/-- Soulé's finite-level Tate-twist shift isomorphism between weights `r` and `s` at level `ℓ^n`,
which is `modPowCharKer χ n`-equivariant. -/
@[expose]
def souleLevelTwistEquiv (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ) :
    ZModTwist (zpowContinuousChar χ r) n ≃+ ZModTwist (zpowContinuousChar χ s) n where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Underlying `ZMod (ℓ ^ n)` value of `souleLevelTwistEquiv`. -/
@[simp]
theorem val_souleLevelTwistEquiv (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ)
    (x : ZModTwist (zpowContinuousChar χ r) n) :
    (souleLevelTwistEquiv χ n r s x).val = x.val :=
  rfl

/-- Equivariance of `souleLevelTwistEquiv` under `modPowCharKer χ n`. -/
theorem souleLevelTwistEquiv_smul (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ)
    (u : modPowCharKer χ n) (x : ZModTwist (zpowContinuousChar χ r) n) :
    souleLevelTwistEquiv χ n r s (u • x) = u • souleLevelTwistEquiv χ n r s x := by
  rw [modPowCharKer_smul_zModTwist, modPowCharKer_smul_zModTwist]

/-- Degree-`1` cohomology Tate-twist isomorphism over `modPowCharKer χ n`. -/
@[expose]
def souleLevelTwistH1Equiv (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ) :
    H1 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n) ≃+
      H1 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ s) n) :=
  explicitCoeff1Equiv (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n)
    (souleLevelTwistEquiv χ n r s) continuous_of_discreteTopology continuous_of_discreteTopology
    (souleLevelTwistEquiv_smul χ n r s)

/-- Pointwise evaluation of `souleLevelTwistH1Equiv` as `explicitCoeff1`. -/
@[simp]
theorem souleLevelTwistH1Equiv_apply (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ)
    (x : H1 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n)) :
    souleLevelTwistH1Equiv χ n r s x =
      explicitCoeff1 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n)
        { (souleLevelTwistEquiv χ n r s).toAddMonoidHom with
          map_smul' := souleLevelTwistEquiv_smul χ n r s }
        continuous_of_discreteTopology x :=
  explicitCoeff1Equiv_apply _ _ _ _ _ _ x

/-- Degree-`2` cohomology Tate-twist isomorphism over `modPowCharKer χ n`. -/
@[expose]
def souleLevelTwistH2Equiv [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ) :
    H2 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n) ≃+
      H2 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ s) n) :=
  explicitCoeff2Equiv (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n)
    (souleLevelTwistEquiv χ n r s) continuous_of_discreteTopology continuous_of_discreteTopology
    (souleLevelTwistEquiv_smul χ n r s)

/-- Pointwise evaluation of `souleLevelTwistH2Equiv` as `explicitCoeff2`. -/
@[simp]
theorem souleLevelTwistH2Equiv_apply [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ)
    (x : H2 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n)) :
    souleLevelTwistH2Equiv χ n r s x =
      explicitCoeff2 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n)
        { (souleLevelTwistEquiv χ n r s).toAddMonoidHom with
          map_smul' := souleLevelTwistEquiv_smul χ n r s }
        continuous_of_discreteTopology x :=
  explicitCoeff2Equiv_apply _ _ _ _ _ _ x

/-- Soulé's degree-`1` twisting-corestriction homomorphism from weight `r` on `modPowCharKer χ n`
to weight `s` on `G`. -/
@[expose]
def souleTwistCorH1 [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ) :
    H1 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n) →+
      H1 G (ZModTwist (zpowContinuousChar χ s) n) :=
  (explicitCor1 G (ZModTwist (zpowContinuousChar χ s) n) (modPowCharKer χ n)
    (isOpen_modPowCharKer χ n)).comp (souleLevelTwistH1Equiv χ n r s).toAddMonoidHom

/-- Pointwise evaluation of `souleTwistCorH1`. -/
@[simp]
theorem souleTwistCorH1_apply [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ)
    (y : H1 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n)) :
    souleTwistCorH1 χ n r s y =
      explicitCor1 G (ZModTwist (zpowContinuousChar χ s) n) (modPowCharKer χ n)
        (isOpen_modPowCharKer χ n) (souleLevelTwistH1Equiv χ n r s y) :=
  rfl

/-- Soulé's degree-`2` twisting-corestriction homomorphism from weight `r` on `modPowCharKer χ n`
to weight `s` on `G`. -/
@[expose]
def souleTwistCorH2 [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ) :
    H2 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n) →+
      H2 G (ZModTwist (zpowContinuousChar χ s) n) :=
  (explicitCor2 G (ZModTwist (zpowContinuousChar χ s) n) (modPowCharKer χ n)
    (isOpen_modPowCharKer χ n)).comp (souleLevelTwistH2Equiv χ n r s).toAddMonoidHom

/-- Pointwise evaluation of `souleTwistCorH2`. -/
@[simp]
theorem souleTwistCorH2_apply [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ)
    (y : H2 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ r) n)) :
    souleTwistCorH2 χ n r s y =
      explicitCor2 G (ZModTwist (zpowContinuousChar χ s) n) (modPowCharKer χ n)
        (isOpen_modPowCharKer χ n) (souleLevelTwistH2Equiv χ n r s y) :=
  rfl

/-- Restricting a degree-`1` class to `modPowCharKer χ n`, untwisting from `s` to `r`, and applying
`souleTwistCorH1 χ n r s` multiplies by `[G : modPowCharKer χ n]`. -/
theorem souleTwistCorH1_untwist_res [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ)
    (x : H1 G (ZModTwist (zpowContinuousChar χ s) n)) :
    souleTwistCorH1 χ n r s
      ((souleLevelTwistH1Equiv χ n r s).symm
        (explicitRes1 G (ZModTwist (zpowContinuousChar χ s) n) (modPowCharKer χ n) x)) =
      (modPowCharKer χ n).index • x := by
  rw [souleTwistCorH1_apply, AddEquiv.apply_symm_apply, explicitCor1_comp_res1]

/-- Restricting a degree-`2` class to `modPowCharKer χ n`, untwisting from `s` to `r`, and applying
`souleTwistCorH2 χ n r s` multiplies by `[G : modPowCharKer χ n]`. -/
theorem souleTwistCorH2_untwist_res [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (r s : ℤ)
    (x : H2 G (ZModTwist (zpowContinuousChar χ s) n)) :
    souleTwistCorH2 χ n r s
      ((souleLevelTwistH2Equiv χ n r s).symm
        (explicitRes2 G (ZModTwist (zpowContinuousChar χ s) n) (modPowCharKer χ n) x)) =
      (modPowCharKer χ n).index • x := by
  rw [souleTwistCorH2_apply, AddEquiv.apply_symm_apply, explicitCor2_comp_res2]

private theorem pow_nsmul_H1_zModTwist_eq_zero (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (x : H1 G (ZModTwist (zpowContinuousChar χ r) n)) :
    (ℓ ^ n) • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [← QuotientAddGroup.mk_nsmul]
    have hz : (ℓ ^ n) • z = 0 := by
      refine Subtype.ext (funext fun g ↦ ?_)
      change (ℓ ^ n) • z.1 g = 0
      exact ZModTwist.pow_nsmul_eq_zero (zpowContinuousChar χ r) n (z.1 g)
    rw [hz, QuotientAddGroup.mk_zero]

private theorem pow_nsmul_H2_zModTwist_eq_zero [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (n : ℕ) (x : H2 G (ZModTwist (zpowContinuousChar χ r) n)) :
    (ℓ ^ n) • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [← QuotientAddGroup.mk_nsmul]
    have hz : (ℓ ^ n) • z = 0 := by
      refine Subtype.ext (funext fun q ↦ ?_)
      change (ℓ ^ n) • z.1 q = 0
      exact ZModTwist.pow_nsmul_eq_zero (zpowContinuousChar χ r) n (z.1 q)
    rw [hz, QuotientAddGroup.mk_zero]

private theorem exists_zsmul_nsmul_eq_of_coprime {A : Type*} [AddCommGroup A] {d m : ℕ}
    (hcop : Nat.Coprime d m) {x : A} (hm : m • x = 0) :
    d • (Nat.gcdA d m • x) = x := by
  have hgcd : (1 : ℤ) = (d : ℤ) * Nat.gcdA d m + (m : ℤ) * Nat.gcdB d m := by
    have h := Nat.gcd_eq_gcd_ab d m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hrel : (d : ℤ) * Nat.gcdA d m = 1 - Nat.gcdB d m * (m : ℤ) := by
    linarith [hgcd]
  rw [← natCast_zsmul, ← mul_zsmul, hrel, sub_zsmul, one_zsmul, mul_zsmul, natCast_zsmul, hm,
    zsmul_zero]
  simp

private theorem eq_zero_of_coprime_nsmul {A : Type*} [AddCommGroup A] {d m : ℕ}
    (hcop : Nat.Coprime d m) {x : A} (hd : d • x = 0) (hm : m • x = 0) :
    x = 0 := by
  have hbez := exists_zsmul_nsmul_eq_of_coprime hcop hm
  rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hd, zsmul_zero] at hbez
  exact hbez.symm

/-- At level `n = 1`, `explicitRes1` onto `modPowCharKer χ 1` is injective and Soulé's
twisting-corestriction `souleTwistCorH1 χ 1 r s` is surjective for all integer weights `r, s`. -/
theorem injective_res1_and_surjective_souleTwistCorH1_one [IsTopologicalGroup G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (r s : ℤ) :
    Function.Injective
      (explicitRes1 G (ZModTwist (zpowContinuousChar χ s) 1) (modPowCharKer χ 1)) ∧
      Function.Surjective (souleTwistCorH1 χ 1 r s) := by
  have hcop : Nat.Coprime (modPowCharKer χ 1).index ℓ :=
    (coprime_index_modPowCharKer_one χ).1
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    have hsub : explicitRes1 G (ZModTwist (zpowContinuousChar χ s) 1) (modPowCharKer χ 1)
        (x₁ - x₂) = 0 := by
      rw [map_sub, hx, sub_self]
    have hidx : (modPowCharKer χ 1).index • (x₁ - x₂) = 0 := by
      rw [← souleTwistCorH1_untwist_res χ 1 r s (x₁ - x₂), hsub, map_zero, map_zero]
    have hkill : ℓ • (x₁ - x₂) = 0 := by
      simpa using pow_nsmul_H1_zModTwist_eq_zero χ s 1 (x₁ - x₂)
    exact sub_eq_zero.mp (eq_zero_of_coprime_nsmul hcop hidx hkill)
  · intro x
    have hkill : ℓ • x = 0 := by
      simpa using pow_nsmul_H1_zModTwist_eq_zero χ s 1 x
    let x' := Nat.gcdA (modPowCharKer χ 1).index ℓ • x
    refine ⟨(souleLevelTwistH1Equiv χ 1 r s).symm
      (explicitRes1 G (ZModTwist (zpowContinuousChar χ s) 1) (modPowCharKer χ 1) x'), ?_⟩
    rw [souleTwistCorH1_untwist_res]
    exact exists_zsmul_nsmul_eq_of_coprime hcop hkill

/-- At level `n = 1`, `explicitRes2` onto `modPowCharKer χ 1` is injective and Soulé's
twisting-corestriction `souleTwistCorH2 χ 1 r s` is surjective for all integer weights `r, s`. -/
theorem injective_res2_and_surjective_souleTwistCorH2_one [IsTopologicalGroup G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (r s : ℤ) :
    Function.Injective
      (explicitRes2 G (ZModTwist (zpowContinuousChar χ s) 1) (modPowCharKer χ 1)) ∧
      Function.Surjective (souleTwistCorH2 χ 1 r s) := by
  have hcop : Nat.Coprime (modPowCharKer χ 1).index ℓ :=
    (coprime_index_modPowCharKer_one χ).1
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    have hsub : explicitRes2 G (ZModTwist (zpowContinuousChar χ s) 1) (modPowCharKer χ 1)
        (x₁ - x₂) = 0 := by
      rw [map_sub, hx, sub_self]
    have hidx : (modPowCharKer χ 1).index • (x₁ - x₂) = 0 := by
      rw [← souleTwistCorH2_untwist_res χ 1 r s (x₁ - x₂), hsub, map_zero, map_zero]
    have hkill : ℓ • (x₁ - x₂) = 0 := by
      simpa using pow_nsmul_H2_zModTwist_eq_zero χ s 1 (x₁ - x₂)
    exact sub_eq_zero.mp (eq_zero_of_coprime_nsmul hcop hidx hkill)
  · intro x
    have hkill : ℓ • x = 0 := by
      simpa using pow_nsmul_H2_zModTwist_eq_zero χ s 1 x
    let x' := Nat.gcdA (modPowCharKer χ 1).index ℓ • x
    refine ⟨(souleLevelTwistH2Equiv χ 1 r s).symm
      (explicitRes2 G (ZModTwist (zpowContinuousChar χ s) 1) (modPowCharKer χ 1) x'), ?_⟩
    rw [souleTwistCorH2_untwist_res]
    exact exists_zsmul_nsmul_eq_of_coprime hcop hkill

/-- Weight-transfer finiteness and cardinality divisibility at level `n = 1`: finiteness of
`H2 (modPowCharKer χ 1) (ZModTwist (zpowContinuousChar χ r) 1)` at any reference weight `r`
implies finiteness and `Nat.card` divisibility of `H2 G (ZModTwist (zpowContinuousChar χ s) 1)`
at every target weight `s : ℤ`. -/
theorem finite_and_card_dvd_modOne_of_ker [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r s : ℤ)
    [Finite (H2 (modPowCharKer χ 1) (ZModTwist (zpowContinuousChar χ r) 1))] :
    Finite (H2 G (ZModTwist (zpowContinuousChar χ s) 1)) ∧
      Nat.card (H2 G (ZModTwist (zpowContinuousChar χ s) 1)) ∣
        Nat.card (H2 (modPowCharKer χ 1) (ZModTwist (zpowContinuousChar χ r) 1)) := by
  let φ : H2 G (ZModTwist (zpowContinuousChar χ s) 1) →+
      H2 (modPowCharKer χ 1) (ZModTwist (zpowContinuousChar χ r) 1) :=
    (souleLevelTwistH2Equiv χ 1 r s).symm.toAddMonoidHom.comp
      (explicitRes2 G (ZModTwist (zpowContinuousChar χ s) 1) (modPowCharKer χ 1))
  have hφ : Function.Injective φ :=
    (souleLevelTwistH2Equiv χ 1 r s).symm.injective.comp
      (injective_res2_and_surjective_souleTwistCorH2_one χ r s).1
  have hfin : Finite (H2 G (ZModTwist (zpowContinuousChar χ s) 1)) :=
    Finite.of_injective φ hφ
  have hdvd : Nat.card (H2 G (ZModTwist (zpowContinuousChar χ s) 1)) ∣
      Nat.card (H2 (modPowCharKer χ 1) (ZModTwist (zpowContinuousChar χ r) 1)) := by
    rw [Nat.card_congr (Equiv.ofInjective φ hφ)]
    exact AddSubgroup.card_addSubgroup_dvd_card φ.range
  exact ⟨hfin, hdvd⟩

end CyclotomicTwistCorestriction

/-! ### 2. Bockstein Level Induction, Exact Mod-$\ell^n$ Kernel, and Soulé's Étale Chern Bridge -/

section EtaleChernFiniteCokernel

universe u v

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]

private theorem exact_explicitCoeff2_discrete [IsTopologicalGroup G] {A B C : Type*}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    [ContinuousSMul G C]
    (ι : A →+[G] B) (π : B →+[G] C) (hι : Function.Injective ι)
    (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    Function.Exact
      (explicitCoeff2 G A ι continuous_of_discreteTopology)
      (explicitCoeff2 G B π continuous_of_discreteTopology) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H w =>
    constructor
    · intro hy
      rw [explicitCoeff2_mk, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨βC, hβC_cont, hβC⟩ := mem_B2_iff.mp hy
      let sec : C → B := Function.surjInv hπ
      let βB : G → B := sec ∘ βC
      have hβB_cont : Continuous βB := continuous_of_discreteTopology.comp hβC_cont
      have hd1_mem : d1 G B βB ∈ Z2 G B := by
        refine mem_Z2_iff.mpr ⟨?_, d2_apply_eq_zero_iff.mp (d2_comp_d1_apply βB)⟩
        exact mem_C2_iff.mp (B2_le_C2 G B (mem_B2_iff.mpr ⟨βB, hβB_cont, rfl⟩))
      let w' : Z2 G B := w - ⟨d1 G B βB, hd1_mem⟩
      have hw'_eq : (w' : H2 G B) = (w : H2 G B) := by
        change ((w - ⟨d1 G B βB, hd1_mem⟩ : Z2 G B) : H2 G B) = (w : H2 G B)
        rw [QuotientAddGroup.mk_sub, sub_eq_self, QuotientAddGroup.eq_zero_iff]
        exact mem_B2_iff.mpr ⟨βB, hβB_cont, rfl⟩
      have hw'_ker : ∀ q : G × G, π (w'.1 q) = 0 := fun q ↦ by
        have hs : ∀ k : G, π (βB k) = βC k := fun k ↦ Function.surjInv_eq hπ (βC k)
        have hd1_π : π (d1 G B βB q) = d1 G C βC q := by
          rcases q with ⟨g, h⟩
          rw [d1_apply, d1_apply, map_add, map_sub, map_smul π g (βB h), hs h, hs (g * h), hs g]
        have hw_π : π (w.1 q) = d1 G C βC q := by
          have hc1 := cocyclesMap2_apply G B G C (ContinuousMonoidHom.id G) π
            continuous_of_discreteTopology (fun k b ↦ π.map_smul k b) w q.1 q.2
          have hc2 := congrArg (fun f ↦ f q) hβC
          exact hc1.symm.trans hc2.symm
        change π (w.1 q - d1 G B βB q) = 0
        rw [map_sub, hw_π, hd1_π, sub_self]
      let uFn : G × G → A := fun q ↦ Classical.choose ((hex (w'.1 q)).mp (hw'_ker q))
      have hu_spec : ∀ q : G × G, ι (uFn q) = w'.1 q :=
        fun q ↦ Classical.choose_spec ((hex (w'.1 q)).mp (hw'_ker q))
      have hu_cont : Continuous uFn := by
        rw [continuous_def]
        intro U _
        have hpre : uFn ⁻¹' U = w'.1 ⁻¹' (ι '' U) := by
          ext q
          simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun hq ↦ ⟨uFn q, hq, hu_spec q⟩,
            fun ⟨a, ha, ha_eq⟩ ↦ hι (ha_eq.trans (hu_spec q).symm) ▸ ha⟩
        rw [hpre]
        exact (isOpen_discrete (ι '' U)).preimage (mem_Z2_iff.mp w'.2).1
      have hu_Z2 : uFn ∈ Z2 G A := by
        rw [mem_Z2_iff]
        refine ⟨hu_cont, fun g h k ↦ hι ?_⟩
        rw [map_add, map_add, map_smul ι, hu_spec, hu_spec, hu_spec, hu_spec]
        exact (mem_Z2_iff.mp w'.2).2 g h k
      refine ⟨(⟨uFn, hu_Z2⟩ : Z2 G A), ?_⟩
      rw [explicitCoeff2_mk, ← hw'_eq]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun q ↦ ?_))
      exact (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ q.1 q.2).trans (hu_spec q)
    · rintro ⟨y, hy⟩
      rw [← hy, ← AddMonoidHom.comp_apply, ← explicitCoeff2_comp]
      induction y using QuotientAddGroup.induction_on with
      | H a =>
        refine (explicitCoeff2_mk G A (π.comp ι) _ a).trans ?_
        rw [QuotientAddGroup.eq_zero_iff]
        refine mem_B2_iff.mpr ⟨0, continuous_const, funext fun q ↦ ?_⟩
        rcases q with ⟨g, h⟩
        have hc := cocyclesMap2_apply G A G C (ContinuousMonoidHom.id G) (π.comp ι)
          (continuous_of_discreteTopology.comp continuous_of_discreteTopology)
          (fun k m ↦ (π.comp ι).map_smul k m) a g h
        rw [d1_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, smul_zero, sub_self, zero_add]
        exact (hc.trans (by
          change π (ι (a.1 (g, h))) = 0
          exact (hex (ι (a.1 (g, h)))).mpr ⟨a.1 (g, h), rfl⟩)).symm

private theorem finite_of_ker_and_target {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) [Finite f.ker] [Finite Y] : Finite X := by
  have hfin_rng : Finite f.range := Subtype.finite
  let sec : f.range → X := fun r ↦ Classical.choose r.2
  have hsec : ∀ r : f.range, f (sec r) = r.1 := fun r ↦ Classical.choose_spec r.2
  let e : X ≃ f.ker × f.range :=
    { toFun := fun x ↦
        (⟨x - sec (f.rangeRestrict x), by
            rw [AddMonoidHom.mem_ker, map_sub, hsec]
            exact sub_self (f x)⟩,
          f.rangeRestrict x)
      invFun := fun qr ↦ qr.1.1 + sec qr.2
      left_inv := fun x ↦ sub_add_cancel x _
      right_inv := fun ⟨⟨k, hk⟩, r⟩ ↦ by
        have hfk : f k = 0 := hk
        have hr : f.rangeRestrict (k + sec r) = r := by
          ext1
          change f (k + sec r) = r.1
          rw [map_add, hfk, zero_add, hsec]
        refine Prod.ext (Subtype.ext ?_) hr
        dsimp only
        rw [hr, add_sub_cancel_right] }
  exact Finite.of_equiv (f.ker × f.range) e.symm

private theorem ker_rangeRestrict_eq {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) : f.rangeRestrict.ker = f.ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, Subtype.ext_iff, AddMonoidHom.coe_rangeRestrict]
  rfl

/-- **Bockstein Level Induction on `ZModTwist`**: finiteness of degree-`2` modulo-`ℓ` cohomology
`H2 G (ZModTwist (zpowContinuousChar χ r) 1)` propagates to
`H2 G (ZModTwist (zpowContinuousChar χ r) n)` for every `n : ℕ`. -/
theorem finite_h2_zModTwist_of_modOne [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    [Finite (H2 G (ZModTwist (zpowContinuousChar χ r) 1))] (n : ℕ) :
    Finite (H2 G (ZModTwist (zpowContinuousChar χ r) n)) := by
  induction n with
  | zero =>
    exact Finite.of_subsingleton
  | succ k ih =>
    have hsum : 1 + k = k + 1 := Nat.add_comm 1 k
    let ι : ZModTwist (zpowContinuousChar χ r) 1 →+[G]
        ZModTwist (zpowContinuousChar χ r) (k + 1) :=
      ZModTwist.mulPow (zpowContinuousChar χ r) hsum
    let π : ZModTwist (zpowContinuousChar χ r) (k + 1) →+[G]
        ZModTwist (zpowContinuousChar χ r) k :=
      ZModTwist.reduce (zpowContinuousChar χ r) (Nat.le_succ k)
    have hι : Function.Injective ι :=
      ZModTwist.mulPow_injective (zpowContinuousChar χ r) hsum
    have hπ : Function.Surjective π :=
      ZModTwist.reduce_surjective (zpowContinuousChar χ r) (Nat.le_succ k)
    have hex : Function.Exact ι π := by
      have hexS := (ZModTwist.shortExact (zpowContinuousChar χ r) hsum).exact
      have hι_eq : ⇑(ZModTwist.shortExact (zpowContinuousChar χ r) hsum).incl = ⇑ι :=
        funext (ZModTwist.shortExact_incl_apply (zpowContinuousChar χ r) hsum)
      have hπ_eq : ⇑(ZModTwist.shortExact (zpowContinuousChar χ r) hsum).proj = ⇑π :=
        funext (ZModTwist.shortExact_proj_apply (zpowContinuousChar χ r) hsum)
      rwa [hι_eq, hπ_eq] at hexS
    let ι₂ := explicitCoeff2 G (ZModTwist (zpowContinuousChar χ r) 1) ι
      continuous_of_discreteTopology
    let π₂ := explicitCoeff2 G (ZModTwist (zpowContinuousChar χ r) (k + 1)) π
      continuous_of_discreteTopology
    have hex₂ : Function.Exact ι₂ π₂ := exact_explicitCoeff2_discrete ι π hι hex hπ
    have hker_eq : π₂.ker = ι₂.range := AddMonoidHom.exact_iff.mp hex₂
    have hfin_rng : Finite ι₂.range := Finite.of_surjective _ ι₂.rangeRestrict_surjective
    have hfin_ker : Finite π₂.ker := by
      rwa [hker_eq]
    exact @finite_of_ker_and_target _ _ _ _ π₂ hfin_ker ih

/-- Equivariant `ℤ_[ℓ]`-scaling endomorphism on any topological `ℤ_[ℓ](χ^r)`-line `P`. -/
@[expose]
def padicLineScaleHom {P : Type v} [AddCommGroup P] [DistribMulAction G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ])
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    (a : ℤ_[ℓ]) : P →+[G] P where
  toFun x := valEquiv.symm (a * valEquiv x)
  map_zero' := by simp
  map_add' x y := by
    rw [map_add, mul_add, map_add]
  map_smul' g x := by
    simp only [MonoidHom.id_apply]
    apply valEquiv.injective
    rw [AddEquiv.apply_symm_apply, hsmul, hsmul, AddEquiv.apply_symm_apply, mul_left_comm]

/-- Evaluation of `valEquiv` on `padicLineScaleHom`. -/
@[simp]
theorem valEquiv_padicLineScaleHom {P : Type v} [AddCommGroup P] [DistribMulAction G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ])
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    (a : ℤ_[ℓ]) (x : P) :
    valEquiv (padicLineScaleHom valEquiv hsmul a x) = a * valEquiv x :=
  valEquiv.apply_symm_apply _

/-- Continuity of `padicLineScaleHom` under an inducing `ℤ_[ℓ]`-trivialization. -/
theorem continuous_padicLineScaleHom {P : Type v} [AddCommGroup P] [TopologicalSpace P]
    [DistribMulAction G P] {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ])
    (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    (a : ℤ_[ℓ]) :
    Continuous (padicLineScaleHom valEquiv hsmul a) := by
  rw [hind.continuous_iff]
  have heq : (valEquiv ∘ padicLineScaleHom valEquiv hsmul a) = fun x : P ↦ a * valEquiv x := by
    funext x
    exact valEquiv_padicLineScaleHom valEquiv hsmul a x
  rw [heq]
  exact continuous_const.mul hind.continuous

/-- Induced `ℤ_[ℓ]`-scaling endomorphism on `H2 G P` for a topological `ℤ_[ℓ](χ^r)`-line `P`. -/
@[expose]
def padicLineH2Scale [IsTopologicalGroup G] {P : Type v} [AddCommGroup P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ]) (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    (a : ℤ_[ℓ]) : H2 G P →+ H2 G P :=
  explicitCoeff2 G P (padicLineScaleHom valEquiv hsmul a)
    (continuous_padicLineScaleHom valEquiv hind hsmul a)

/-- Multiplicativity and unit identity of `padicLineH2Scale`. -/
theorem padicLineH2Scale_one_and_mul [IsTopologicalGroup G] {P : Type v} [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ]) (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x) :
    (∀ c : H2 G P, padicLineH2Scale valEquiv hind hsmul 1 c = c) ∧
      (∀ (a b : ℤ_[ℓ]) (c : H2 G P),
        padicLineH2Scale valEquiv hind hsmul a (padicLineH2Scale valEquiv hind hsmul b c) =
          padicLineH2Scale valEquiv hind hsmul (a * b) c) := by
  refine ⟨fun c ↦ ?_, fun a b c ↦ ?_⟩
  · have hid : padicLineScaleHom valEquiv hsmul 1 = DistribMulActionHom.id G := by
      ext x
      apply valEquiv.injective
      rw [valEquiv_padicLineScaleHom, one_mul, DistribMulActionHom.id_apply]
    have h_eq : padicLineH2Scale valEquiv hind hsmul 1 =
        explicitCoeff2 G P (DistribMulActionHom.id G) continuous_id := by
      rw [padicLineH2Scale]
      congr 1
    rw [h_eq, explicitCoeff2_id, AddMonoidHom.id_apply]
  · have hmul : (padicLineScaleHom valEquiv hsmul a).comp (padicLineScaleHom valEquiv hsmul b) =
        padicLineScaleHom valEquiv hsmul (a * b) := by
      ext x
      apply valEquiv.injective
      rw [DistribMulActionHom.comp_apply, valEquiv_padicLineScaleHom, valEquiv_padicLineScaleHom,
        valEquiv_padicLineScaleHom, mul_assoc]
    rw [padicLineH2Scale, padicLineH2Scale, ← AddMonoidHom.comp_apply, ← explicitCoeff2_comp]
    have h_eq : explicitCoeff2 G P
        ((padicLineScaleHom valEquiv hsmul a).comp (padicLineScaleHom valEquiv hsmul b))
        ((continuous_padicLineScaleHom valEquiv hind hsmul a).comp
          (continuous_padicLineScaleHom valEquiv hind hsmul b)) =
        padicLineH2Scale valEquiv hind hsmul (a * b) := by
      rw [padicLineH2Scale]
      congr 1
    rw [h_eq]

/-- Natural-number scalar compatibility `padicLineH2Scale ... (k : ℤ_[ℓ]) c = k • c`. -/
@[simp]
theorem padicLineH2Scale_natCast [IsTopologicalGroup G] {P : Type v} [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ]) (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    (k : ℕ) (c : H2 G P) :
    padicLineH2Scale valEquiv hind hsmul (k : ℤ_[ℓ]) c = k • c := by
  refine explicitCoeff2_eq_nsmul G P (padicLineScaleHom valEquiv hsmul (k : ℤ_[ℓ]))
    (continuous_padicLineScaleHom valEquiv hind hsmul (k : ℤ_[ℓ])) (fun m ↦ ?_) c
  apply valEquiv.injective
  rw [valEquiv_padicLineScaleHom, map_nsmul, nsmul_eq_mul]

/-- Equivariant modulo-`ℓ^n` projection from a `ℤ_[ℓ](χ^r)`-line `P` to
`ZModTwist (zpowContinuousChar χ r) n`. -/
@[expose]
def padicLineModProj {P : Type v} [AddCommGroup P] [DistribMulAction G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ])
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    (n : ℕ) : P →+[G] ZModTwist (zpowContinuousChar χ r) n where
  toFun x := ⟨PadicInt.toZModPow n (valEquiv x)⟩
  map_zero' := by
    ext1
    simp
  map_add' x y := by
    ext1
    change PadicInt.toZModPow n (valEquiv (x + y)) =
      PadicInt.toZModPow n (valEquiv x) + PadicInt.toZModPow n (valEquiv y)
    rw [map_add, map_add]
  map_smul' g x := by
    simp only [MonoidHom.id_apply]
    ext1
    change PadicInt.toZModPow n (valEquiv (g • x)) =
      charScalar (zpowContinuousChar χ r) n g * PadicInt.toZModPow n (valEquiv x)
    rw [hsmul, map_mul, charScalar_apply, zpowContinuousChar_apply]

/-- Underlying `ZMod (ℓ ^ n)` value of `padicLineModProj`. -/
@[simp]
theorem val_padicLineModProj {P : Type v} [AddCommGroup P] [DistribMulAction G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ])
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    (n : ℕ) (x : P) :
    (padicLineModProj valEquiv hsmul n x).val = PadicInt.toZModPow n (valEquiv x) :=
  rfl

/-- Continuity of `padicLineModProj` under an inducing `ℤ_[ℓ]`-trivialization. -/
theorem continuous_padicLineModProj {P : Type v} [AddCommGroup P] [TopologicalSpace P]
    [DistribMulAction G P] {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ])
    (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    (n : ℕ) :
    Continuous (padicLineModProj valEquiv hsmul n) :=
  (continuous_of_discreteTopology (f := ZModTwist.mk)).comp
    ((PadicInt.continuous_toZModPow n).comp hind.continuous)

/-- Degree-`2` modulo-`ℓ^n` cohomology reduction map
`H2 G P →+ H2 G (ZModTwist (zpowContinuousChar χ r) n)`. -/
@[expose]
def padicLineH2ModProj [IsTopologicalGroup G] {P : Type v} [AddCommGroup P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ]) (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    (n : ℕ) : H2 G P →+ H2 G (ZModTwist (zpowContinuousChar χ r) n) :=
  explicitCoeff2 G P (padicLineModProj valEquiv hsmul n)
    (continuous_padicLineModProj valEquiv hind hsmul n)

/-- Cocycle-class evaluation of `padicLineH2ModProj`. -/
@[simp]
theorem padicLineH2ModProj_mk [IsTopologicalGroup G] {P : Type v} [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ]) (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    (n : ℕ) (z : Z2 G P) :
    padicLineH2ModProj valEquiv hind hsmul n (z : H2 G P) =
      explicitCoeff2 G P (padicLineModProj valEquiv hsmul n)
        (continuous_padicLineModProj valEquiv hind hsmul n) (z : H2 G P) :=
  rfl

private theorem toZModPow_pow_ell_zero (n : ℕ) :
    PadicInt.toZModPow n ((ℓ : ℤ_[ℓ]) ^ n) = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact Ideal.mem_span_singleton_self ((ℓ : ℤ_[ℓ]) ^ n)

/-- **Exact Mod-`ℓ^n` Reduction Kernel on `H2 G P`**: a class in `H2 G P` maps to `0` in
`H2 G (ZModTwist (zpowContinuousChar χ r) n)` if and only if it is an `ℓ^n`-multiple in `H2 G P`. -/
theorem mem_ker_padicLineH2ModProj_iff [IsTopologicalGroup G] {P : Type v} [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ]) (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    (n : ℕ) (c : H2 G P) :
    c ∈ (padicLineH2ModProj valEquiv hind hsmul n).ker ↔
      ∃ d : H2 G P, (ℓ ^ n) • d = c := by
  have h_nz : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  constructor
  · intro hc
    induction c using QuotientAddGroup.induction_on with
    | H z =>
      rw [AddMonoidHom.mem_ker, padicLineH2ModProj_mk, explicitCoeff2_mk, H2pi_eq_zero_iff,
        mem_B2_iff] at hc
      obtain ⟨fbar, hfbar_cont, hfbar_d1⟩ := hc
      let liftMod : ZModTwist (zpowContinuousChar χ r) n → P :=
        fun y ↦ valEquiv.symm (y.val.val : ℤ_[ℓ])
      let f : G → P := liftMod ∘ fbar
      have hf_cont : Continuous f := continuous_of_discreteTopology.comp hfbar_cont
      have hf_proj : ∀ g : G, padicLineModProj valEquiv hsmul n (f g) = fbar g := fun g ↦ by
        ext1
        dsimp only [f, liftMod, Function.comp_apply]
        rw [val_padicLineModProj, AddEquiv.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]
      let rem : G × G → P := z.1 - d1 G P f
      have hrem_cont : Continuous rem :=
        (mem_Z2_iff.mp z.2).1.sub
          (mem_C2_iff.mp (B2_le_C2 G P (mem_B2_iff.mpr ⟨f, hf_cont, rfl⟩)))
      have hrem_div : ∀ q : G × G, ∃ y : ℤ_[ℓ], (ℓ : ℤ_[ℓ]) ^ n * y = valEquiv (rem q) := by
        intro q
        have hmod0 : PadicInt.toZModPow n (valEquiv (rem q)) = 0 := by
          rcases q with ⟨g, h⟩
          have h1 := congrArg (fun u ↦ (u (g, h)).val) hfbar_d1
          have hc := congrArg ZModTwist.val
            (cocyclesMap2_apply G P G (ZModTwist (zpowContinuousChar χ r) n)
              (ContinuousMonoidHom.id G) (padicLineModProj valEquiv hsmul n)
              (continuous_padicLineModProj valEquiv hind hsmul n)
              (fun k m ↦ (padicLineModProj valEquiv hsmul n).map_smul k m) z g h)
          have h1' : (d1 G (ZModTwist (zpowContinuousChar χ r) n) fbar (g, h)).val =
              (padicLineModProj valEquiv hsmul n (z.1 (g, h))).val := h1.trans hc
          have hd1_p : padicLineModProj valEquiv hsmul n (d1 G P f (g, h)) =
              d1 G (ZModTwist (zpowContinuousChar χ r) n) fbar (g, h) := by
            rw [d1_apply, d1_apply, map_add, map_sub, map_smul, hf_proj, hf_proj, hf_proj]
          change (padicLineModProj valEquiv hsmul n (z.1 (g, h) - d1 G P f (g, h))).val = 0
          rw [map_sub, ZModTwist.val_sub, ← h1', hd1_p, sub_self]
        have hspan : valEquiv (rem q) ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n} := by
          rwa [← PadicInt.ker_toZModPow n, RingHom.mem_ker]
        obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hspan
        exact ⟨y, hy.symm⟩
      let wVal : G × G → ℤ_[ℓ] := fun q ↦ Classical.choose (hrem_div q)
      have hwVal : ∀ q : G × G, (ℓ : ℤ_[ℓ]) ^ n * wVal q = valEquiv (rem q) :=
        fun q ↦ Classical.choose_spec (hrem_div q)
      have hpn0 : (ℓ : ℤ_[ℓ]) ^ n ≠ 0 :=
        pow_ne_zero n (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
      have hmul_emb : Topology.IsClosedEmbedding (fun y : ℤ_[ℓ] ↦ (ℓ : ℤ_[ℓ]) ^ n * y) :=
        (continuous_const.mul continuous_id).isClosedEmbedding fun _ _ h ↦ mul_left_cancel₀ hpn0 h
      have hwVal_cont : Continuous wVal := by
        rw [hmul_emb.isInducing.continuous_iff]
        have heq : ((fun y : ℤ_[ℓ] ↦ (ℓ : ℤ_[ℓ]) ^ n * y) ∘ wVal) = valEquiv ∘ rem :=
          funext hwVal
        rw [heq]
        exact hind.continuous.comp hrem_cont
      let wFn : G × G → P := fun q ↦ valEquiv.symm (wVal q)
      have hwFn_cont : Continuous wFn := by
        rw [hind.continuous_iff]
        have heq : valEquiv ∘ wFn = wVal := funext fun q ↦ valEquiv.apply_symm_apply (wVal q)
        rwa [heq]
      have hwFn_nsmul : (ℓ ^ n) • wFn = rem := funext fun q ↦ by
        apply valEquiv.injective
        rw [Pi.smul_apply, map_nsmul, nsmul_eq_mul, Nat.cast_pow, AddEquiv.apply_symm_apply, hwVal]
      have hd2_zero : d2 G P wFn = 0 := by
        funext t
        apply valEquiv.injective
        apply mul_left_cancel₀ hpn0
        rw [Pi.zero_apply, map_zero, mul_zero]
        have hrem_d2 : d2 G P rem = 0 := by
          change d2 G P (z.1 - d1 G P f) = 0
          rw [map_sub, d2_apply_eq_zero_iff.mpr (mem_Z2_iff.mp z.2).2,
            d2_comp_d1_apply f, sub_zero]
        have hns : (ℓ ^ n) • (d2 G P wFn t) = 0 := by
          have h1 := congrArg (fun u ↦ u t) (map_nsmul (d2 G P) (ℓ ^ n) wFn)
          rw [hwFn_nsmul, hrem_d2, Pi.zero_apply] at h1
          exact h1.symm
        calc (ℓ : ℤ_[ℓ]) ^ n * valEquiv (d2 G P wFn t)
            = valEquiv ((ℓ ^ n) • (d2 G P wFn t)) := by
                rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow]
          _ = 0 := by rw [hns, map_zero]
      let w : Z2 G P := ⟨wFn, mem_Z2_iff.mpr ⟨hwFn_cont, d2_apply_eq_zero_iff.mp hd2_zero⟩⟩
      refine ⟨(w : H2 G P), ?_⟩
      symm
      rw [← QuotientAddGroup.mk_nsmul, H2pi_eq_iff, mem_B2_iff]
      refine ⟨f, hf_cont, funext fun q ↦ ?_⟩
      have hq := congrArg (fun u ↦ u q) hwFn_nsmul
      change d1 G P f q = z.1 q - (ℓ ^ n) • wFn q
      exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hq.symm).symm
  · rintro ⟨d, rfl⟩
    rw [AddMonoidHom.mem_ker, map_nsmul]
    exact pow_nsmul_H2_zModTwist_eq_zero χ r n (padicLineH2ModProj valEquiv hind hsmul n d)

private theorem coprime_nsmul_injective [IsTopologicalGroup G] {P : Type v} [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ]) (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    {q : ℕ} (hcop : Nat.Coprime q ℓ) :
    Function.Injective (fun c : H2 G P ↦ q • c) := by
  obtain ⟨u, hu⟩ := isUnit_natCast_padicInt_of_coprime hcop
  have h1m := padicLineH2Scale_one_and_mul valEquiv hind hsmul
  intro c₁ c₂ heq
  have hsc : padicLineH2Scale valEquiv hind hsmul (u : ℤ_[ℓ]) c₁ =
      padicLineH2Scale valEquiv hind hsmul (u : ℤ_[ℓ]) c₂ := by
    rwa [hu, padicLineH2Scale_natCast, padicLineH2Scale_natCast]
  have hinv := congrArg (padicLineH2Scale valEquiv hind hsmul ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) hsc
  rw [h1m.2, h1m.2, ← Units.val_mul, inv_mul_cancel, Units.val_one, h1m.1, h1m.1] at hinv
  exact hinv

private theorem coprime_div_multiplicity {K : ℕ} (hK : 0 < K) :
    ℓ ^ multiplicity ℓ K * K.divMaxPow ℓ = K ∧
      Nat.Coprime (K.divMaxPow ℓ) ℓ :=
  ⟨Nat.pow_multiplicity_mul_divMaxPow ℓ K,
    (hℓ.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hℓ.out.one_lt hK.ne')).symm⟩

private theorem natCard_nsmul_eq_zero_of_finite {A : Type*} [AddCommGroup A] (x : A) :
    Nat.card A • x = 0 := by
  have hpow : (Multiplicative.ofAdd x) ^ Nat.card (Multiplicative A) = 1 := pow_card_eq_one'
  rw [Nat.card_congr Multiplicative.toAdd, ← ofAdd_nsmul] at hpow
  exact Multiplicative.ofAdd.injective hpow

private theorem exists_card_eq_pow_of_pow_nsmul_zero {M : Type*} [AddCommGroup M] [Finite M]
    {w : ℕ} (hw : ∀ y : M, (ℓ ^ w) • y = 0) :
    ∃ k : ℕ, Nat.card M = ℓ ^ k := by
  let _ : Fintype M := Fintype.ofFinite M
  have hpos : Nat.card M ≠ 0 := (Nat.card_pos (α := M)).ne'
  refine ⟨(Nat.card M).primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd hpos fun {q} hq hdvd ↦ ?_⟩
  have hft : q ∣ Fintype.card M := by rwa [← Nat.card_eq_fintype_card]
  have _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q hft
  have hdvd_pow : q ∣ ℓ ^ w := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hw x)
  exact (Nat.prime_dvd_prime_iff_eq hq hℓ.out).mp (hq.dvd_of_dvd_pow hdvd_pow)

omit hℓ in
private theorem card_torsion_pow_dvd {M : Type*} [AddCommGroup M] [Finite M] :
    ∀ v : ℕ,
      Nat.card (nsmulAddMonoidHom (ℓ ^ v) : M →+ M).ker ∣
        Nat.card (nsmulAddMonoidHom ℓ : M →+ M).ker ^ v
  | 0 => by
    have _ : Subsingleton (nsmulAddMonoidHom (ℓ ^ 0) : M →+ M).ker :=
      ⟨fun a b ↦ Subtype.ext (by
        have ha : (1 : ℕ) • a.1 = 0 := a.2
        have hb : (1 : ℕ) • b.1 = 0 := b.2
        rw [one_nsmul] at ha hb
        exact ha.trans hb.symm)⟩
    have _ : Unique (nsmulAddMonoidHom (ℓ ^ 0) : M →+ M).ker := uniqueOfSubsingleton 0
    rw [Nat.card_unique, pow_zero]
  | k + 1 => by
    let Kv1 := (nsmulAddMonoidHom (ℓ ^ (k + 1)) : M →+ M).ker
    let Kv := (nsmulAddMonoidHom (ℓ ^ k) : M →+ M).ker
    let K1 := (nsmulAddMonoidHom ℓ : M →+ M).ker
    let μ : Kv1 →+ Kv :=
      { toFun := fun x ↦ ⟨ℓ • x.1, by
          change (ℓ ^ k) • (ℓ • x.1) = 0
          rw [← mul_nsmul', ← pow_succ]
          exact x.2⟩
        map_zero' := Subtype.ext (smul_zero ℓ)
        map_add' := fun a b ↦ Subtype.ext (nsmul_add a.1 b.1 ℓ) }
    have hfac := AddSubgroup.card_ker_mul_card_of_surjective (f := μ.rangeRestrict)
      μ.rangeRestrict_surjective
    rw [ker_rangeRestrict_eq] at hfac
    let eKer : μ.ker ≃ K1 :=
      { toFun := fun x ↦ ⟨x.1.1, Subtype.ext_iff.mp x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, by
          have hy2 : ℓ • y.1 = 0 := y.2
          change (ℓ ^ (k + 1)) • y.1 = 0
          rw [pow_succ, mul_nsmul', hy2, smul_zero]⟩,
          Subtype.ext y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hdvd_rng : Nat.card μ.range ∣ Nat.card Kv :=
      AddSubgroup.card_addSubgroup_dvd_card μ.range
    rw [← hfac, Nat.card_congr eKer, pow_succ']
    exact mul_dvd_mul_left (Nat.card K1) (hdvd_rng.trans (card_torsion_pow_dvd k))

/-- **Normalized Integral Étale Chern Homomorphism**: when `Nat.Coprime m ℓ`, rescales an additive
homomorphism `ch : A →+ H2 G P` by `(m : ℤ_[ℓ])⁻¹`. -/
@[expose]
def rescaledEtaleChern [IsTopologicalGroup G] {P : Type v} [AddCommGroup P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ]) (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    {A : Type*} [AddCommGroup A] (ch : A →+ H2 G P) {m : ℕ} (hcop : Nat.Coprime m ℓ) :
    A →+ H2 G P :=
  (padicLineH2Scale valEquiv hind hsmul
    (((isUnit_natCast_padicInt_of_coprime hcop).unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])).comp ch

/-- Multiplying `rescaledEtaleChern` by `m` recovers the unscaled homomorphism `ch`. -/
@[simp]
theorem nsmul_rescaledEtaleChern_apply [IsTopologicalGroup G] {P : Type v} [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ]) (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    {A : Type*} [AddCommGroup A] (ch : A →+ H2 G P) {m : ℕ} (hcop : Nat.Coprime m ℓ) (a : A) :
    m • rescaledEtaleChern valEquiv hind hsmul ch hcop a = ch a := by
  have h1m := padicLineH2Scale_one_and_mul valEquiv hind hsmul
  let u := (isUnit_natCast_padicInt_of_coprime hcop).unit
  have hu : (u : ℤ_[ℓ]) = (m : ℤ_[ℓ]) := IsUnit.unit_spec _
  change m • padicLineH2Scale valEquiv hind hsmul ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) (ch a) = ch a
  rw [← padicLineH2Scale_natCast valEquiv hind hsmul m, ← hu, h1m.2, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, h1m.1]

/-- **Soulé's Étale Chern Finite-Cokernel Finiteness and Prime-Power Divisibility Theorem**:
if modulo-`ℓ` cohomology `H2 G (ZModTwist (zpowContinuousChar χ r) 1)` is finite and a finite
abelian group `A` maps via `ch : A →+ H2 G P` with cokernel annihilated by `m ≥ 1`, then `H2 G P`
is a finite `ℓ`-group whose cardinality divides
`Nat.card (H2 G (ZModTwist (zpowContinuousChar χ r) 1)) ^ multiplicity ℓ m *
  ℓ ^ multiplicity ℓ (Nat.card A)`. -/
theorem finite_and_card_dvd_of_coker_nsmul [IsTopologicalGroup G] {P : Type v} [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ]) (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    [Finite (H2 G (ZModTwist (zpowContinuousChar χ r) 1))]
    {A : Type*} [AddCommGroup A] [Finite A] (ch : A →+ H2 G P)
    {m : ℕ} (hm : 1 ≤ m) (hcoker : ∀ y : H2 G P, m • y ∈ ch.range) :
    Finite (H2 G P) ∧
      Nat.card (H2 G P) ∣
        Nat.card (H2 G (ZModTwist (zpowContinuousChar χ r) 1)) ^ multiplicity ℓ m *
          ℓ ^ multiplicity ℓ (Nat.card A) := by
  have hfin_I : Finite ch.range := Finite.of_surjective _ ch.rangeRestrict_surjective
  let nI : ℕ := Nat.card ch.range
  have hnI_pos : 0 < nI := Nat.card_pos
  let K : ℕ := nI * m
  have hK_pos : 0 < K := Nat.mul_pos hnI_pos (by omega)
  obtain ⟨hK_fac, hK_cop⟩ := coprime_div_multiplicity (ℓ := ℓ) hK_pos
  let w : ℕ := multiplicity ℓ K
  have hw_kill : ∀ y : H2 G P, (ℓ ^ w) • y = 0 := fun y ↦ by
    apply coprime_nsmul_injective valEquiv hind hsmul hK_cop
    dsimp only
    rw [smul_zero, ← mul_nsmul', mul_comm, hK_fac]
    change (nI * m) • y = 0
    rw [mul_nsmul']
    have hmem : m • y ∈ ch.range := hcoker y
    exact congrArg Subtype.val (natCard_nsmul_eq_zero_of_finite (⟨m • y, hmem⟩ : ch.range))
  let projW := padicLineH2ModProj valEquiv hind hsmul w
  have hprojW_inj : Function.Injective projW := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro c hc
    obtain ⟨d, rfl⟩ := (mem_ker_padicLineH2ModProj_iff valEquiv hind hsmul w c).mp hc
    exact hw_kill d
  have hfin_modW : Finite (H2 G (ZModTwist (zpowContinuousChar χ r) w)) :=
    finite_h2_zModTwist_of_modOne χ r w
  have hfin_M : Finite (H2 G P) := Finite.of_injective projW hprojW_inj
  refine ⟨hfin_M, ?_⟩
  let M := H2 G P
  let μ1 : M →+ M := nsmulAddMonoidHom ℓ
  let proj1 := padicLineH2ModProj valEquiv hind hsmul 1
  have hker_proj1 : proj1.ker = μ1.range := by
    ext c
    rw [mem_ker_padicLineH2ModProj_iff, pow_one, AddMonoidHom.mem_range]
    rfl
  have hcard_μ1 := AddSubgroup.card_ker_mul_card_of_surjective (f := μ1.rangeRestrict)
    μ1.rangeRestrict_surjective
  rw [ker_rangeRestrict_eq] at hcard_μ1
  have hcard_proj1 := AddSubgroup.card_ker_mul_card_of_surjective (f := proj1.rangeRestrict)
    proj1.rangeRestrict_surjective
  rw [ker_rangeRestrict_eq, hker_proj1] at hcard_proj1
  have hK1_eq : Nat.card μ1.ker = Nat.card proj1.range := by
    have heq : Nat.card μ1.range * Nat.card μ1.ker = Nat.card μ1.range * Nat.card proj1.range := by
      rw [mul_comm (Nat.card μ1.range) (Nat.card μ1.ker), hcard_μ1, ← hcard_proj1]
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos heq
  have hK1_dvd : Nat.card μ1.ker ∣ Nat.card (H2 G (ZModTwist (zpowContinuousChar χ r) 1)) := by
    rw [hK1_eq]
    exact AddSubgroup.card_addSubgroup_dvd_card proj1.range
  let v : ℕ := multiplicity ℓ m
  obtain ⟨hm_fac, hq_cop⟩ := coprime_div_multiplicity (ℓ := ℓ) (show 0 < m by omega)
  let qm := m.divMaxPow ℓ
  let μv : M →+ M := nsmulAddMonoidHom (ℓ ^ v)
  have hμv_le_I : μv.range ≤ ch.range := by
    rintro _ ⟨y, rfl⟩
    change (ℓ ^ v) • y ∈ ch.range
    have hkill_vy : (ℓ ^ w) • ((ℓ ^ v) • y) = 0 := hw_kill ((ℓ ^ v) • y)
    have hbez := exists_zsmul_nsmul_eq_of_coprime (hq_cop.pow_right w) hkill_vy
    have hcomm : qm • (Nat.gcdA qm (ℓ ^ w) • ((ℓ ^ v) • y)) =
        Nat.gcdA qm (ℓ ^ w) • (m • y) := by
      rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, ← mul_nsmul',
        mul_comm qm (ℓ ^ v), hm_fac]
    rw [← hbez, hcomm]
    exact zsmul_mem (hcoker y) _
  have hcard_μv := AddSubgroup.card_ker_mul_card_of_surjective (f := μv.rangeRestrict)
    μv.rangeRestrict_surjective
  rw [ker_rangeRestrict_eq] at hcard_μv
  have hKv_dvd : Nat.card μv.ker ∣ Nat.card (H2 G (ZModTwist (zpowContinuousChar χ r) 1)) ^ v :=
    (card_torsion_pow_dvd v).trans (pow_dvd_pow_of_dvd hK1_dvd v)
  obtain ⟨kM, hkM⟩ := exists_card_eq_pow_of_pow_nsmul_zero hw_kill
  have hI_dvd_M : Nat.card ch.range ∣ ℓ ^ kM :=
    hkM ▸ AddSubgroup.card_addSubgroup_dvd_card ch.range
  obtain ⟨kI, _, hkI⟩ := (Nat.dvd_prime_pow hℓ.out).mp hI_dvd_M
  have hI_dvd_A : Nat.card ch.range ∣ Nat.card A := by
    have hch := AddSubgroup.card_ker_mul_card_of_surjective (f := ch.rangeRestrict)
      ch.rangeRestrict_surjective
    exact ⟨Nat.card ch.rangeRestrict.ker, by rw [← hch, mul_comm]⟩
  have hkI_le : kI ≤ multiplicity ℓ (Nat.card A) := by
    have hpow_dvd : ℓ ^ kI ∣ Nat.card A := hkI ▸ hI_dvd_A
    exact (Nat.pow_dvd_iff_le_multiplicity hℓ.out.ne_one (Nat.card_pos (α := A)).ne').mp hpow_dvd
  have hI_dvd_powA : Nat.card ch.range ∣ ℓ ^ multiplicity ℓ (Nat.card A) := by
    rw [hkI]
    exact pow_dvd_pow ℓ hkI_le
  have hrng_dvd_I : Nat.card μv.range ∣ Nat.card ch.range := by
    let inc : μv.range →+ ch.range := AddSubgroup.inclusion hμv_le_I
    have hinc : Function.Injective inc := AddSubgroup.inclusion_injective hμv_le_I
    rw [Nat.card_congr (Equiv.ofInjective inc hinc)]
    exact AddSubgroup.card_addSubgroup_dvd_card inc.range
  rw [← hcard_μv]
  exact mul_dvd_mul hKv_dvd (hrng_dvd_I.trans hI_dvd_powA)

/-- **Integral Surjectivity and Exact Primary Divisibility for Prime-to-`ℓ` Cokernel Exponent**:
when `Nat.Coprime m ℓ` (in particular for all primes `ℓ ≥ i` when `m = (i - 1)!`),
`rescaledEtaleChern` is surjective onto `H2 G P` and `Nat.card (H2 G P)` divides
`ℓ ^ multiplicity ℓ (Nat.card A)`. -/
theorem surjective_rescaledEtaleChern_and_card_dvd [IsTopologicalGroup G] {P : Type v}
    [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P]
    [ContinuousSMul G P] {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} (valEquiv : P ≃+ ℤ_[ℓ])
    (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    [Finite (H2 G (ZModTwist (zpowContinuousChar χ r) 1))]
    {A : Type*} [AddCommGroup A] [Finite A] (ch : A →+ H2 G P)
    {m : ℕ} (hcop : Nat.Coprime m ℓ) (hcoker : ∀ y : H2 G P, m • y ∈ ch.range) :
    Function.Surjective (rescaledEtaleChern valEquiv hind hsmul ch hcop) ∧
      Nat.card (H2 G P) ∣ ℓ ^ multiplicity ℓ (Nat.card A) := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, Nat.coprime_zero_left] at hcop
    exact hℓ.out.ne_one hcop
  refine ⟨fun y ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hcoker y
    refine ⟨a, coprime_nsmul_injective valEquiv hind hsmul hcop ?_⟩
    dsimp only
    rw [nsmul_rescaledEtaleChern_apply, ha]
  · have hdvd := (finite_and_card_dvd_of_coker_nsmul valEquiv hind hsmul ch hm_pos hcoker).2
    have hv0 : multiplicity ℓ m = 0 :=
      multiplicity_eq_zero_of_not_dvd (hℓ.out.coprime_iff_not_dvd.mp hcop.symm)
    rwa [hv0, pow_zero, one_mul] at hdvd

/-- **Soulé's `(i - 1)!` Étale Chern Character Bridge for Weight `i ≥ 2`**:
specializes `finite_and_card_dvd_of_coker_nsmul` and `surjective_rescaledEtaleChern_and_card_dvd`
to Soulé's factorial scalar `m = (i - 1)!`, proving integral surjectivity and `ℓ`-primary source
divisibility for all primes `ℓ ≥ i`. -/
theorem soule_factorial_etaleChern_bridge [IsTopologicalGroup G] {P : Type v}
    [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P]
    [ContinuousSMul G P] {χ : G →ₜ* ℤ_[ℓ]ˣ} {i : ℕ} (hi : 2 ≤ i)
    (valEquiv : P ≃+ ℤ_[ℓ]) (hind : Topology.IsInducing valEquiv)
    (hsmul : ∀ (g : G) (x : P),
      valEquiv (g • x) = ((χ g ^ (i : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * valEquiv x)
    [Finite (H2 G (ZModTwist (zpowContinuousChar χ (i : ℤ)) 1))]
    {A : Type*} [AddCommGroup A] [Finite A] (ch : A →+ H2 G P)
    (hcoker : ∀ y : H2 G P, (i - 1).factorial • y ∈ ch.range) :
    Finite (H2 G P) ∧
      Nat.card (H2 G P) ∣
        Nat.card (H2 G (ZModTwist (zpowContinuousChar χ (i : ℤ)) 1)) ^
            multiplicity ℓ (i - 1).factorial *
          ℓ ^ multiplicity ℓ (Nat.card A) ∧
      (i ≤ ℓ →
        Nat.card (H2 G P) ∣ ℓ ^ multiplicity ℓ (Nat.card A)) := by
  have hm_pos : 1 ≤ (i - 1).factorial := Nat.factorial_pos (i - 1)
  obtain ⟨hfin, hdvd⟩ :=
    finite_and_card_dvd_of_coker_nsmul valEquiv hind hsmul ch hm_pos hcoker
  refine ⟨hfin, hdvd, fun hℓi ↦ ?_⟩
  have hnot_dvd : ¬ ℓ ∣ (i - 1).factorial := by
    rw [hℓ.out.dvd_factorial]
    omega
  have hcop : Nat.Coprime (i - 1).factorial ℓ :=
    (hℓ.out.coprime_iff_not_dvd.mpr hnot_dvd).symm
  exact (surjective_rescaledEtaleChern_and_card_dvd valEquiv hind hsmul ch hcop hcoker).2

/-- **Multi-Prime Primary Factorization Log-Sum Inequality**: if a family of groups `M` indexed by
primes satisfies `Nat.card (M r) ∣ r.1 ^ multiplicity r.1 (Nat.card A)` for every `r` in a finite
set `L : Finset Nat.Primes` and a finite abelian group `A`, then
`∑ r ∈ L, Real.log (Nat.card (M r)) ≤ Real.log (Nat.card A)`. -/
theorem sum_log_natCard_le_log_source_of_prime_dvd {A : Type*} [AddCommGroup A] [Finite A]
    (L : Finset Nat.Primes) (M : Nat.Primes → Type*)
    (hdvd : ∀ r ∈ L, Nat.card (M r) ∣ r.1 ^ multiplicity r.1 (Nat.card A)) :
    (∑ r ∈ L, Real.log (Nat.card (M r) : ℝ)) ≤ Real.log (Nat.card A : ℝ) := by
  have hA_pos : 0 < Nat.card A := Nat.card_pos
  have hprod_pow_dvd : (∏ r ∈ L, r.1 ^ multiplicity r.1 (Nat.card A)) ∣ Nat.card A := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun r₁ _ r₂ _ hne ↦ ?_)
      (fun r _ ↦ Int.natCast_dvd_natCast.mpr (pow_multiplicity_dvd _ _))
    have hne_val : r₁.1 ≠ r₂.1 := fun heq ↦ hne (Subtype.ext heq)
    have hcop_nat : Nat.Coprime (r₁.1 ^ multiplicity r₁.1 (Nat.card A))
        (r₂.1 ^ multiplicity r₂.1 (Nat.card A)) :=
      ((Nat.coprime_primes r₁.2 r₂.2).mpr hne_val).pow _ _
    simpa only [Nat.cast_pow] using hcop_nat.isCoprime
  have hprod_M_dvd : (∏ r ∈ L, Nat.card (M r)) ∣ Nat.card A :=
    (Finset.prod_dvd_prod_of_dvd _ _ hdvd).trans hprod_pow_dvd
  have hMr_pos : ∀ r ∈ L, (Nat.card (M r) : ℝ) ≠ 0 := fun r hr ↦ by
    have h1 : 0 < r.1 ^ multiplicity r.1 (Nat.card A) := pow_pos r.2.pos _
    have h2 : 0 < Nat.card (M r) := Nat.pos_of_dvd_of_pos (hdvd r hr) h1
    exact Nat.cast_ne_zero.mpr h2.ne'
  have hprod_pos : 0 < (∏ r ∈ L, Nat.card (M r)) :=
    Finset.prod_pos fun r hr ↦
      Nat.pos_of_dvd_of_pos (hdvd r hr) (pow_pos r.2.pos _)
  rw [← Real.log_prod hMr_pos, ← Nat.cast_prod]
  exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd hA_pos hprod_M_dvd))

end EtaleChernFiniteCokernel

/-! ### 3. Smoothed Cyclotomic Units, Unramified Kummer Classes, and Small-Prime Sharpness -/

section CyclotomicUnitsAndSharpness

universe u

/-- **Soulé's Smoothed Cyclotomic Unit**: for a primitive `m`-th root of unity `ζ ∈ 𝓞 E` (`2 ≤ m`)
and a smoothing parameter `c` coprime to `m`, the geometric sum `∑ k < c, ζ^k = (ζ^c - 1) / (ζ - 1)`
defines an explicit global unit in `(𝓞 E)ˣ`. -/
@[expose]
def cyclotomicSmoothedUnit {E : Type*} [Field E] {m : ℕ} (hm : 2 ≤ m)
    {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ m) {c : ℕ} (hcop : Nat.Coprime c m) : (𝓞 E)ˣ :=
  (hζ.geom_sum_isUnit hm hcop).unit

/-- Field-coercion formula for `cyclotomicSmoothedUnit`. -/
@[simp]
theorem coe_cyclotomicSmoothedUnit {E : Type*} [Field E] {m : ℕ} (hm : 2 ≤ m)
    {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ m) {c : ℕ} (hcop : Nat.Coprime c m) :
    ((cyclotomicSmoothedUnit hm hζ hcop : 𝓞 E) : E) = ∑ k ∈ Finset.range c, (ζ : E) ^ k := by
  have hspec : (cyclotomicSmoothedUnit hm hζ hcop : 𝓞 E) = ∑ k ∈ Finset.range c, ζ ^ k :=
    (hζ.geom_sum_isUnit hm hcop).unit_spec
  rw [hspec]
  push_cast
  rfl

/-- Telescoping cyclotomic distribution identity `(ζ - 1) * u_{m, c}(ζ) = ζ^c - 1` in `E`. -/
theorem sub_one_mul_cyclotomicSmoothedUnit {E : Type*} [Field E] {m : ℕ}
    (hm : 2 ≤ m) {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ m) {c : ℕ} (hcop : Nat.Coprime c m) :
    ((ζ : E) - 1) * ((cyclotomicSmoothedUnit hm hζ hcop : 𝓞 E) : E) = (ζ : E) ^ c - 1 := by
  rw [coe_cyclotomicSmoothedUnit, mul_geom_sum]

/-- Galois equivariance of `cyclotomicSmoothedUnit` under any field automorphism `σ : E ≃+* E`
acting on `ζ` by `σ(ζ) = ζ^a`. -/
theorem map_cyclotomicSmoothedUnit_pow {E : Type*} [Field E] {m : ℕ} (hm : 2 ≤ m)
    {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ m) {c : ℕ} (hcop : Nat.Coprime c m) (σ : E ≃+* E)
    {a : ℕ} (hσ : σ (ζ : E) = (ζ : E) ^ a) :
    ((ζ : E) ^ a - 1) * σ ((cyclotomicSmoothedUnit hm hζ hcop : 𝓞 E) : E) =
      ((ζ : E) ^ c) ^ a - 1 := by
  have h := congrArg σ (sub_one_mul_cyclotomicSmoothedUnit hm hζ hcop)
  rw [map_mul, map_sub, map_sub, map_one, map_pow, hσ, ← pow_mul, mul_comm a c, pow_mul] at h
  exact h

/-- Every global unit `u : (𝓞 K)ˣ` maps under `kummerMap K (ℓ ^ n)` into the `S`-unramified Kummer
cohomology subgroup `unramifiedOutsideKummerCohomology τ S (ℓ ^ n)` whenever `S` contains all
primes of `𝓞 K` dividing `ℓ`. -/
theorem unit_kummerMap_mem_unramifiedOutside {K : Type*} [Field K] [NumberField K] {ℓ : ℕ}
    [hℓ : Fact ℓ.Prime]
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → (ℓ : 𝓞 K) ∉ v.asIdeal)
    (n : ℕ) (u : (𝓞 K)ˣ) :
    (kummerMap K (ℓ ^ n)
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero)))
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)).toAdd ∈
        unramifiedOutsideKummerCohomology τ S (ℓ ^ n) := by
  have hln_unit : IsUnit ((ℓ ^ n : ℕ) : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero))
  have hS_pow : ∀ v ∉ S, ((ℓ ^ n : ℕ) : 𝓞 K) ∉ v.asIdeal := fun v hv hmem ↦ by
    rw [Nat.cast_pow] at hmem
    exact hS v hv (v.isPrime.mem_of_pow_mem n hmem)
  let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  rw [kummerMap_mem_unramifiedOutsideKummerCohomology_iff (τ := τ) hln_unit hS_pow uK]
  exact selmerGroup.monotone (Set.empty_subset S)
    (selmerGroup.fromUnit (R := 𝓞 K) (K := K) (n := ℓ ^ n) u).2

/-- Specialization of `unit_kummerMap_mem_unramifiedOutside` to `cyclotomicSmoothedUnit`: every
smoothed cyclotomic unit maps into the finite `S`-unramified Kummer subgroup
`unramifiedOutsideKummerCohomology τ S (ℓ ^ n)`. -/
theorem cyclotomicSmoothedUnit_kummerMap_mem_unramifiedOutside {K : Type*} [Field K]
    [NumberField K] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → (ℓ : 𝓞 K) ∉ v.asIdeal)
    {m : ℕ} (hm : 2 ≤ m) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ m) {c : ℕ} (hcop : Nat.Coprime c m)
    (n : ℕ) :
    (kummerMap K (ℓ ^ n)
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero)))
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom (cyclotomicSmoothedUnit hm hζ hcop))).toAdd ∈
        unramifiedOutsideKummerCohomology τ S (ℓ ^ n) :=
  unit_kummerMap_mem_unramifiedOutside τ hS n (cyclotomicSmoothedUnit hm hζ hcop)

/-- **Soulé's Twisted Global-Unit Kummer Homomorphism**: transports global integral units
`Additive (𝓞 K)ˣ` along `kummerMap K (ℓ ^ n)` and `zModTwistEquivKummerCoeff ℓ K hζ`, restricts to
the cyclotomic kernel `modPowCharKer (continuousLocalCyclotomicCharacter ℓ K) n`, and applies
`souleTwistCorH1` to produce classes in
degree-`1` continuous Galois cohomology of `K` with `ZModTwist` coefficients at weight `i`. -/
@[expose]
def globalUnitTwistHom {K : Type*} [Field K] [NumberField K] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ)
    {ζ : (SeparableClosure K)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (i : ℤ) :
    Additive (𝓞 K)ˣ →+
      H1 (Field.absoluteGaloisGroup K)
        (ZModTwist (zpowContinuousChar (continuousLocalCyclotomicCharacter ℓ K) i) n) := by
  have _ : NeZero (ℓ : K) := ⟨Nat.cast_ne_zero.mpr hℓ.out.ne_zero⟩
  have hln_unit : IsUnit ((ℓ ^ n : ℕ) : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero))
  let χ := continuousLocalCyclotomicCharacter ℓ K
  let kHom : Additive (𝓞 K)ˣ →+ H1 (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ n)) :=
    ((kummerMap K (ℓ ^ n) hln_unit).comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).toAdditive
  let e1 : H1 (Field.absoluteGaloisGroup K) (ZModTwist χ n) ≃+
      H1 (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ n)) :=
    explicitMap1Equiv (Field.absoluteGaloisGroup K) (ZModTwist χ n) (AbsoluteGaloisGroup K)
      (KummerCoeff K (ℓ ^ n)) (absoluteGaloisGroupRestrictEquiv K).symm
      (zModTwistEquivKummerCoeff ℓ K hζ) continuous_of_discreteTopology
      continuous_of_discreteTopology (zModTwistEquivKummerCoeff_smul hζ)
  let eq1 : ZModTwist χ n ≃+ ZModTwist (zpowContinuousChar χ 1) n :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have heq1_smul : ∀ (g : Field.absoluteGaloisGroup K) (x : ZModTwist χ n),
      eq1 (g • x) = g • eq1 x := fun g x ↦ by
    ext1
    change charScalar χ n g * x.val = charScalar (zpowContinuousChar χ 1) n g * x.val
    rw [zpowContinuousChar_one]
  let w1Equiv : H1 (Field.absoluteGaloisGroup K) (ZModTwist χ n) ≃+
      H1 (Field.absoluteGaloisGroup K) (ZModTwist (zpowContinuousChar χ 1) n) :=
    explicitCoeff1Equiv (Field.absoluteGaloisGroup K) (ZModTwist χ n) eq1
      continuous_of_discreteTopology continuous_of_discreteTopology heq1_smul
  exact (souleTwistCorH1 χ n 1 i).comp
    ((explicitRes1 (Field.absoluteGaloisGroup K) (ZModTwist (zpowContinuousChar χ 1) n)
      (modPowCharKer χ n)).comp (w1Equiv.toAddMonoidHom.comp (e1.symm.toAddMonoidHom.comp kHom)))

/-- Triviality of `globalUnitTwistHom` on `0 : Additive (𝓞 K)ˣ` (the multiplicative unit `1`). -/
@[simp]
theorem globalUnitTwistHom_zero {K : Type*} [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (n : ℕ) {ζ : (SeparableClosure K)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (i : ℤ) :
    globalUnitTwistHom ℓ n hζ i 0 = 0 :=
  map_zero _

/-- Weight-`1` index formula for `globalUnitTwistHom`: at `i = 1`, `globalUnitTwistHom ℓ n hζ 1`
multiplies the untwisted Kummer class in
degree-`1` continuous Galois cohomology of `K` with weight-`1` `ZModTwist` coefficients
by `[G_K : modPowCharKer χ n]`. -/
theorem globalUnitTwistHom_weight_one {K : Type*} [Field K] [NumberField K] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] (n : ℕ) {ζ : (SeparableClosure K)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ n))
    (u : Additive (𝓞 K)ˣ) :
    have _ : NeZero (ℓ : K) := ⟨Nat.cast_ne_zero.mpr hℓ.out.ne_zero⟩
    globalUnitTwistHom ℓ n hζ 1 u =
      (modPowCharKer (continuousLocalCyclotomicCharacter ℓ K) n).index •
        explicitCoeff1 (Field.absoluteGaloisGroup K)
          (ZModTwist (continuousLocalCyclotomicCharacter ℓ K) n)
          { toFun := fun x ↦ ⟨x.val⟩
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun g x ↦ by
              ext1
              change charScalar _ n g * x.val =
                charScalar (zpowContinuousChar _ 1) n g * x.val
              rw [zpowContinuousChar_one] }
          continuous_of_discreteTopology
          ((explicitMap1Equiv (Field.absoluteGaloisGroup K)
            (ZModTwist (continuousLocalCyclotomicCharacter ℓ K) n) (AbsoluteGaloisGroup K)
            (KummerCoeff K (ℓ ^ n)) (absoluteGaloisGroupRestrictEquiv K).symm
            (zModTwistEquivKummerCoeff ℓ K hζ) continuous_of_discreteTopology
            continuous_of_discreteTopology (zModTwistEquivKummerCoeff_smul hζ)).symm
              ((kummerMap K (ℓ ^ n)
                (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero)))
                (Units.map (algebraMap (𝓞 K) K).toMonoidHom u.toMul)).toAdd)) := by
  intro _
  let χ := continuousLocalCyclotomicCharacter ℓ K
  dsimp only [globalUnitTwistHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [souleTwistCorH1_apply]
  have hid : ∀ y : H1 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ 1) n),
      souleLevelTwistH1Equiv χ n 1 1 y = y := fun y ↦ by
    rw [souleLevelTwistH1Equiv_apply]
    have hhom : ({ (souleLevelTwistEquiv χ n 1 1).toAddMonoidHom with
        map_smul' := souleLevelTwistEquiv_smul χ n 1 1 } :
        ZModTwist (zpowContinuousChar χ 1) n →+[modPowCharKer χ n]
          ZModTwist (zpowContinuousChar χ 1) n) =
        DistribMulActionHom.id (modPowCharKer χ n) := by
      ext x
      rfl
    have heq : explicitCoeff1 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ 1) n)
        { (souleLevelTwistEquiv χ n 1 1).toAddMonoidHom with
          map_smul' := souleLevelTwistEquiv_smul χ n 1 1 }
        continuous_of_discreteTopology =
        explicitCoeff1 (modPowCharKer χ n) (ZModTwist (zpowContinuousChar χ 1) n)
          (DistribMulActionHom.id (modPowCharKer χ n)) continuous_id := by
      congr 1
    rw [heq, explicitCoeff1_id, AddMonoidHom.id_apply]
  rw [hid, explicitCor1_comp_res1, explicitCoeff1Equiv_apply]
  rfl

/-- **Non-Vacuity and Small-Prime Factorial Sharpness (`ℓ = 3, i = 4`)**:
at the odd prime `ℓ = 3` and weight `i = 4` (`2 ≤ i`, `ℓ < i`, `(4 - 1)! = 6`,
`multiplicity 3 (4 - 1)! = 1`), there exist a finite cyclic topological group `G` of order `3`
and a topological `ℤ_[3]`-line `P` with trivial character `χ = 1` such that `H2 G P` is finite of
cardinality `3` and `(4 - 1)! • y ∈ (0 : Unit →+ H2 G P).range` for all `y : H2 G P`, while
`¬ (Nat.card (H2 G P) ∣ 3 ^ multiplicity 3 (Nat.card Unit))`, demonstrating that the factor
`Nat.card (H2 G (ZModTwist (zpowContinuousChar χ i) 1)) ^ multiplicity ℓ (i - 1)!` in
`soule_factorial_etaleChern_bridge` cannot be omitted when `ℓ < i`. -/
theorem smallPrime_factorial_coker_sharpness :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (P : Type) (_ : AddCommGroup P) (_ : TopologicalSpace P) (_ : IsTopologicalAddGroup P)
      (_ : DistribMulAction G P) (_ : ContinuousSMul G P)
      (χ : G →ₜ* ℤ_[3]ˣ) (valEquiv : P ≃+ ℤ_[3]) (hind : Topology.IsInducing valEquiv)
      (_ : ∀ (g : G) (x : P), valEquiv (g • x) = ((χ g ^ (4 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) * valEquiv x)
      (_ : Finite (H2 G (ZModTwist (zpowContinuousChar χ (4 : ℤ)) 1))),
      (∀ y : H2 G P, (4 - 1).factorial • y ∈ (0 : Unit →+ H2 G P).range) ∧
        Nat.card (H2 G P) = 3 ∧
        ¬ (Nat.card (H2 G P) ∣ 3 ^ multiplicity 3 (Nat.card Unit)) := by
  intro h3
  let G := Multiplicative (ZMod 3)
  let Mmul := Multiplicative ℤ_[3]
  let _ : MulDistribMulAction G Mmul := trivialMulDistribMulAction G Mmul
  let _ : ContinuousSMul G Mmul := ⟨continuous_snd⟩
  let P := Additive Mmul
  let χ : G →ₜ* ℤ_[3]ˣ :=
    { toFun := fun _ ↦ 1
      map_one' := rfl
      map_mul' := fun _ _ ↦ (one_mul 1).symm
      continuous_toFun := continuous_const }
  let valEquiv : P ≃+ ℤ_[3] :=
    { toFun := fun x ↦ Multiplicative.toAdd x.toMul
      invFun := fun y ↦ Additive.ofMul (Multiplicative.ofAdd y)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let valHomeo : P ≃ₜ ℤ_[3] :=
    { toEquiv := valEquiv.toEquiv
      continuous_toFun := continuous_toAdd.comp continuous_toMul
      continuous_invFun := continuous_ofMul.comp continuous_ofAdd }
  have hind : Topology.IsInducing valEquiv := valHomeo.isInducing
  have hsmul : ∀ (g : G) (x : P),
      valEquiv (g • x) = ((χ g ^ (4 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) * valEquiv x := fun g x ↦ by
    change valEquiv x = ((1 ^ (4 : ℤ) : ℤ_[3]ˣ) : ℤ_[3]) * valEquiv x
    simp
  let g₀ : G := Multiplicative.ofAdd (1 : ZMod 3)
  have hg₀ : ∀ x : G, x ∈ Subgroup.zpowers g₀ := fun x ↦ by
    refine ⟨(Multiplicative.toAdd x).val, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, zsmul_eq_mul]
    change ((Multiplicative.toAdd x).val : ZMod 3) * 1 = Multiplicative.toAdd x
    rw [mul_one, ZMod.natCast_zmod_val]
  have hfin_mod1 : Finite (H2 G (ZModTwist (zpowContinuousChar χ (4 : ℤ)) 1)) := by
    let eMod := explicitH2CyclicEquiv G (ZModTwist (zpowContinuousChar χ (4 : ℤ)) 1) g₀ hg₀
    exact Finite.of_equiv _ eMod.symm.toEquiv
  let eP := explicitH2CyclicEquiv G P g₀ hg₀
  let Nsub := (groupNorm G P).range.addSubgroupOf (H0 G P)
  let qHom : (H0 G P ⧸ Nsub) →+ ZMod (3 ^ 1) :=
    QuotientAddGroup.lift Nsub
      ((PadicInt.toZModPow 1).toAddMonoidHom.comp
        (valEquiv.toAddMonoidHom.comp (H0 G P).subtype))
      (fun x hx ↦ by
        obtain ⟨m, hm⟩ := hx
        have hm' : groupNorm G P m = x.1 := hm
        have hnorm : valEquiv (groupNorm G P m) = 3 * valEquiv m := by
          rw [groupNorm_apply]
          have hsum : ∑ g : G, g • m = ∑ _ : G, m := rfl
          rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative,
            ZMod.card 3, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
        have hx_val : valEquiv x.1 = 3 * valEquiv m := by
          rw [← hm', hnorm]
        change PadicInt.toZModPow 1 (valEquiv x.1) = 0
        rw [hx_val, map_mul]
        have h3z : PadicInt.toZModPow 1 (3 : ℤ_[3]) = 0 := by
          simpa using toZModPow_pow_ell_zero (ℓ := 3) 1
        rw [h3z, zero_mul])
  have hq_surj : Function.Surjective qHom := fun z ↦ by
    let x0 : H0 G P := ⟨valEquiv.symm (z.val : ℤ_[3]), fun _ ↦ rfl⟩
    refine ⟨QuotientAddGroup.mk x0, ?_⟩
    change PadicInt.toZModPow 1 (valEquiv (valEquiv.symm (z.val : ℤ_[3]))) = z
    rw [AddEquiv.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]
  have hq_inj : Function.Injective qHom := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      rw [AddMonoidHom.mem_ker] at hq
      have hker : valEquiv x.1 ∈ Ideal.span {((3 : ℕ) : ℤ_[3]) ^ 1} := by
        rw [← PadicInt.ker_toZModPow 1, RingHom.mem_ker]
        exact hq
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hker
      rw [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff]
      refine ⟨valEquiv.symm y, ?_⟩
      change groupNorm G P (valEquiv.symm y) = x.1
      apply valEquiv.injective
      rw [groupNorm_apply]
      have hsum : ∑ g : G, g • valEquiv.symm y = ∑ _ : G, valEquiv.symm y := rfl
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card 3,
        map_nsmul, AddEquiv.apply_symm_apply, nsmul_eq_mul]
      rw [pow_one] at hy
      exact hy.symm
  let totEquiv : H2 G P ≃+ ZMod (3 ^ 1) :=
    eP.trans (AddEquiv.ofBijective qHom ⟨hq_inj, hq_surj⟩)
  have hcard_H2 : Nat.card (H2 G P) = 3 := by
    rw [Nat.card_congr totEquiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card, pow_one]
  refine ⟨G, inferInstance, inferInstance, inferInstance, P, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, χ, valEquiv, hind, hsmul, hfin_mod1,
    ?_, hcard_H2, ?_⟩
  · intro y
    refine ⟨(), ?_⟩
    rw [map_zero]
    symm
    apply totEquiv.injective
    rw [map_zero, map_nsmul]
    have hfac : (4 - 1).factorial = 2 * 3 := by decide
    have h3zero : (3 : ZMod (3 ^ 1)) = 0 := by decide
    have h3y : 3 • totEquiv y = 0 := by
      rw [nsmul_eq_mul, Nat.cast_ofNat, h3zero, zero_mul]
    rw [hfac, mul_nsmul', h3y, smul_zero]
  · rw [hcard_H2, Nat.card_unique, multiplicity_one_right, pow_zero]
    decide

end CyclotomicUnitsAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleTwistSurj.TateTwistSurj
