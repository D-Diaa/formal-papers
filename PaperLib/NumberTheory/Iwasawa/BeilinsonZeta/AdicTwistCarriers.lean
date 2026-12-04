/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units

/-!
# $\mathfrak{p}$-Adic Completion Embeddings and Contragredient Modular Twist Carriers

This module provides the foundational $\mathfrak{p}$-adic completion maps and contragredient
cyclotomic-twisted Galois module carriers over a number field $K$ at a height-one prime
$\mathfrak{p} \mid p$ of $\mathcal{O}_K$:

- `PaperLib.Iwasawa.padicIntToAdicCompletionIntegers` and `PaperLib.Iwasawa.padicToAdicCompletion`:
  canonical ring and field embeddings $\mathbb{Z}_p \hookrightarrow \mathcal{O}_{K, \mathfrak{p}}$
  and $\mathbb{Q}_p \hookrightarrow K_{\mathfrak{p}}$ whenever $p \in \mathfrak{p}$.
- `PaperLib.Iwasawa.exists_heightOneSpectrum_above_prime`: every rational prime $p$ lies in a
  height-one prime ideal $\mathfrak{p}$ of $\mathcal{O}_L$ for any number field $L$.
- `PaperLib.Iwasawa.ModularContragredientTwist`: the topological $\mathbb{Q}_p$-vector space
  carrier $V_{\rho, \mathfrak{p}}(j) = \rho^* \otimes \chi^j$ on $K_{\mathfrak{p}}^2$ equipped
  with its continuous contragredient cyclotomic-twisted action $\chi(g)^j (\rho(g)^{-1})^\top$.

## References

* J. Neukirch, *Algebraic Number Theory* (1999), Grundlehren der mathematischen Wissenschaften
  **322**, Springer, Ch. II.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque **295**
  (2004), 117–290, §8.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped Matrix MatrixGroups NumberField Topology

namespace PaperLib.Iwasawa

private lemma natCast_mem_maximalIdeal_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    (p : 𝔭.adicCompletionIntegers K) ∈ IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) := by
  have hunder := 𝔭.under_maximalIdeal_adicCompletionIntegers (K := K)
  rwa [← hunder, Ideal.mem_under, map_natCast] at hp𝔭

/-- Canonical ring homomorphism $\mathbb{Z}_p \to+* \mathcal{O}_{K, \mathfrak{p}}$ into the adic
completion valuation ring of a number field $K$ at a height-one prime $\mathfrak{p}$ dividing
$p$. -/
def padicIntToAdicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    ℤ_[p] →+* 𝔭.adicCompletionIntegers K := by
  let m := IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K)
  let hdiv : ∀ n : ℕ, ringChar (𝔭.adicCompletionIntegers K ⧸ m ^ n) ∣ p ^ n := fun n ↦
    (CharP.cast_eq_zero_iff (𝔭.adicCompletionIntegers K ⧸ m ^ n) _ (p ^ n)).mp (by
      rw [Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk (m ^ n)), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (natCast_mem_maximalIdeal_adicCompletionIntegers 𝔭 hp𝔭) n)
  exact IsAdicComplete.liftRingHom m
    (fun n ↦ (ZMod.castHom (hdiv n) _).comp (PadicInt.toZModPow n)) fun {j n} hle ↦ by
      have hsub : (Ideal.Quotient.factorPow m hle).comp (ZMod.castHom (hdiv n) _) =
        (ZMod.castHom (hdiv j) _).comp (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ j))) :=
        Subsingleton.elim _ _
      rw [← RingHom.comp_assoc, hsub, RingHom.comp_assoc,
        PadicInt.zmod_cast_comp_toZModPow j n hle]

private lemma continuous_padicIntToAdicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    Continuous (padicIntToAdicCompletionIntegers p 𝔭 hp𝔭) := by
  refine continuous_of_continuousAt_zero (padicIntToAdicCompletionIntegers p 𝔭 hp𝔭) ?_
  rw [ContinuousAt, map_zero]
  have hbasis := (𝔭.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).hasBasis_nhds_zero
  refine hbasis.tendsto_right_iff.mpr fun n _ ↦ ?_
  filter_upwards [((isOpen_discrete {0}).preimage (PadicInt.continuous_toZModPow n)).mem_nhds
    (map_zero _)] with z hz
  rcases (PadicInt.toZModPow_eq_zero_iff_dvd n z).mp hz with ⟨w, rfl⟩
  rw [map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (natCast_mem_maximalIdeal_adicCompletionIntegers 𝔭 hp𝔭) n)

private lemma injective_padicIntToAdicCompletion {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    Function.Injective ((Subring.subtype (𝔭.adicCompletionIntegers K).toSubring).comp
      (padicIntToAdicCompletionIntegers p 𝔭 hp𝔭)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  by_contra hz0
  rw [PadicInt.unitCoeff_spec hz0, map_mul, map_pow, map_natCast] at hz
  exact pow_ne_zero z.valuation (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    (((PadicInt.unitCoeff hz0).isUnit.map _).mul_right_eq_zero.mp hz)

/-- Canonical field embedding $\mathbb{Q}_p \to+* K_{\mathfrak{p}}$ into `𝔭.adicCompletion K`
whenever `(p : 𝓞 K) ∈ 𝔭.asIdeal`. -/
def padicToAdicCompletion {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    ℚ_[p] →+* 𝔭.adicCompletion K :=
  IsFractionRing.lift (injective_padicIntToAdicCompletion p 𝔭 hp𝔭)

/-- `padicToAdicCompletion` extends `padicIntToAdicCompletionIntegers` on `ℤ_[p]`. -/
@[simp] theorem padicToAdicCompletion_coe {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (z : ℤ_[p]) : padicToAdicCompletion p 𝔭 hp𝔭 (z : ℚ_[p]) =
      (padicIntToAdicCompletionIntegers p 𝔭 hp𝔭 z : 𝔭.adicCompletion K) :=
  IsFractionRing.lift_algebraMap (injective_padicIntToAdicCompletion p 𝔭 hp𝔭) z

/-- Every rational prime $p$ lies in some height-one prime ideal $\mathfrak{p}$ of the ring of
integers $\mathcal{O}_L$ of any number field $L$. -/
theorem exists_heightOneSpectrum_above_prime {L : Type*} [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ 𝔭.asIdeal := by
  have hp_not_unit : ¬ IsUnit (p : 𝓞 L) := fun ⟨u, hu_eq⟩ ↦ by
    let v : 𝓞 L := ↑u⁻¹
    have h1 : (p : L) * algebraMap (𝓞 L) L v = 1 := by
      have hmul := congrArg (algebraMap (𝓞 L) L) (Units.mul_inv u)
      rwa [map_mul, hu_eq, map_natCast, map_one] at hmul
    have hv_eq : (v : L) = IsScalarTower.toAlgHom ℤ ℚ L (p : ℚ)⁻¹ := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : L) ≠ 0)
      change (p : L) * algebraMap (𝓞 L) L v = (p : L) * algebraMap ℚ L (p : ℚ)⁻¹
      rw [h1, ← map_natCast (algebraMap ℚ L) p, ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), map_one]
    have hrat_int : IsIntegral ℤ ((p : ℚ)⁻¹) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ L) (algebraMap ℚ L).injective).mp
        (hv_eq ▸ v.isIntegral_coe)
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat_int
    have hmp : algebraMap ℤ ℚ ((p : ℤ) * m) = algebraMap ℤ ℚ 1 := by
      rw [map_mul, hm, map_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), map_one]
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one ⟨m, (Int.cast_injective hmp).symm⟩
  obtain ⟨𝔪, h𝔪_max, hp_mem⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 L)})
    (Ideal.span_singleton_ne_top hp_not_unit)
  exact ⟨⟨𝔪, h𝔪_max.isPrime, fun hbot ↦ Nat.cast_ne_zero.mpr hp.ne_zero
    (Ideal.mem_bot.mp (hbot ▸ hp_mem (Ideal.mem_span_singleton_self _)))⟩,
    hp_mem (Ideal.mem_span_singleton_self _)⟩

/-- Contragredient cyclotomic twist $V_{\rho, \mathfrak{p}}(j) := \rho^* \otimes \chi^j$ on
$K_\mathfrak{p}^2$. -/
@[ext]
structure ModularContragredientTwist (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : G →* GL (Fin 2) (𝔭.adicCompletion K))
    (hρ_cont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
    (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) : Type _ where
  /-- Underlying vector in `Fin 2 → 𝔭.adicCompletion K`. -/
  val : Fin 2 → 𝔭.adicCompletion K

namespace ModularContragredientTwist

variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
  {G : Type*} [Group G] [TopologicalSpace G]
  (ρ : G →* GL (Fin 2) (𝔭.adicCompletion K))
  (hρ_cont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
  (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ)

/-- Additive commutative group structure on `ModularContragredientTwist`. -/
instance instAddCommGroup : AddCommGroup (ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The underlying coordinate vector of `0` in `ModularContragredientTwist` is `0`. -/
@[simp] theorem val_zero : (0 : ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j).val = 0 := rfl

/-- The underlying coordinate vector of `x + y` in `ModularContragredientTwist` is `x.val + y.val`.
-/
@[simp] theorem val_add (x y : ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) :
    (x + y).val = x.val + y.val := rfl

/-- `ℚ_[p]`-vector space structure on `ModularContragredientTwist` via `padicToAdicCompletion`. -/
instance instModulePadic : Module ℚ_[p] (ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) :=
  let _ : Algebra ℚ_[p] (𝔭.adicCompletion K) := (padicToAdicCompletion p 𝔭 hp𝔭).toAlgebra
  AddEquiv.module ℚ_[p] ⟨⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Coordinate formula for `ℚ_[p]`-scalar multiplication on `ModularContragredientTwist`. -/
@[simp] theorem val_smul_padic (c : ℚ_[p])
    (x : ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) :
    (c • x).val = fun i ↦ padicToAdicCompletion p 𝔭 hp𝔭 c * x.val i := rfl

/-- `𝔭`-adic topology on `ModularContragredientTwist` induced from `Fin 2 → K_𝔭`. -/
instance instTopologicalSpace :
    TopologicalSpace (ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) :=
  TopologicalSpace.induced val inferInstance

/-- The coordinate map `ModularContragredientTwist.val` is topologically inducing. -/
theorem isInducing_val : Topology.IsInducing
    (val : ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j → (Fin 2 → 𝔭.adicCompletion K)) := ⟨rfl⟩

/-- Topological additive group structure on `ModularContragredientTwist`. -/
instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) :=
  Topology.IsInducing.isTopologicalAddGroup
    (⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ : _ →+ (Fin 2 → 𝔭.adicCompletion K))
    (isInducing_val p 𝔭 hp𝔭 ρ hρ_cont χ j)

/-- Contragredient cyclotomic-twisted `G`-action $\chi(g)^j (\rho(g)^{-1})^\top$ on
$K_\mathfrak{p}^2$. -/
instance instSMul : SMul G (ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) where
  smul g x := ⟨padicToAdicCompletion p 𝔭 hp𝔭 (((χ g ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) •
    (((ρ g)⁻¹ : GL (Fin 2) (𝔭.adicCompletion K)).1.transpose *ᵥ x.val)⟩

/-- Coordinate formula for the contragredient cyclotomic-twisted `G`-action on
`ModularContragredientTwist`. -/
@[simp] theorem val_smul (g : G) (x : ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) :
    (g • x).val = padicToAdicCompletion p 𝔭 hp𝔭 (((χ g ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) •
      (((ρ g)⁻¹ : GL (Fin 2) (𝔭.adicCompletion K)).1.transpose *ᵥ x.val) := rfl

/-- Distributive multiplicative action of `G` on `ModularContragredientTwist`. -/
instance instDistribMulAction :
    DistribMulAction G (ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) where
  one_smul _ := ModularContragredientTwist.ext (by simp)
  mul_smul g h _ := ModularContragredientTwist.ext <| by
    simp only [val_smul, map_mul, (Commute.all (χ g) (χ h)).mul_zpow j, Units.val_mul,
      PadicInt.coe_mul, mul_inv_rev, Matrix.transpose_mul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, smul_smul]
  smul_zero _ := ModularContragredientTwist.ext (by simp)
  smul_add _ x y := ModularContragredientTwist.ext <| by
    rw [val_smul, val_add, Matrix.mulVec_add, smul_add, val_add, val_smul, val_smul]

/-- `ℚ_[p]`-linearity of the contragredient twisted `G`-action. -/
instance instSMulCommClass :
    SMulCommClass G ℚ_[p] (ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) where
  smul_comm g c x := ModularContragredientTwist.ext <| by
    have hmv : (((ρ g)⁻¹).1.transpose *ᵥ (c • x).val) =
        padicToAdicCompletion p 𝔭 hp𝔭 c • (((ρ g)⁻¹).1.transpose *ᵥ x.val) :=
      Matrix.mulVec_smul _ (padicToAdicCompletion p 𝔭 hp𝔭 c) x.val
    funext i
    change padicToAdicCompletion p 𝔭 hp𝔭 _ * ((((ρ g)⁻¹).1.transpose *ᵥ (c • x).val) i) =
      padicToAdicCompletion p 𝔭 hp𝔭 c *
        (padicToAdicCompletion p 𝔭 hp𝔭 _ * ((((ρ g)⁻¹).1.transpose *ᵥ x.val) i))
    rw [hmv, Pi.smul_apply, smul_eq_mul]
    ring

private lemma continuous_inv_entry
    (hcont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
    (r s : Fin 2) :
    Continuous (fun g : G ↦
      (((ρ g)⁻¹ : GL (Fin 2) (𝔭.adicCompletion K)) :
        Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K)) r s) := by
  have entry_cont : ∀ i k : Fin 2, Continuous (fun g : G ↦ (ρ g).1 i k) :=
    fun i k ↦ (continuous_apply k).comp ((continuous_apply i).comp hcont)
  have hdet_ne : ∀ g : G, (ρ g).1.det ≠ 0 := fun g ↦ Units.ne_zero (ρ g).det
  have hinv_eq : ∀ g : G, (((ρ g)⁻¹ : GL (Fin 2) (𝔭.adicCompletion K)).1) =
      ((ρ g).1.det)⁻¹ • (ρ g).1.adjugate := fun g ↦ by
    have hmul : (ρ g).1 * (((ρ g).1.det)⁻¹ • (ρ g).1.adjugate) = 1 := by
      rw [Algebra.mul_smul_comm, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hdet_ne g),
        one_smul]
    have hgl : ((ρ g)⁻¹).1 * (ρ g).1 = 1 := congrArg Units.val (inv_mul_cancel (ρ g))
    simpa [← Matrix.mul_assoc, hgl] using congrArg (((ρ g)⁻¹).1 * ·) hmul.symm
  have hdet_cont : Continuous (fun g : G ↦ (ρ g).1.det) := by
    simp only [Matrix.det_fin_two]
    exact ((entry_cont 0 0).mul (entry_cont 1 1)).sub ((entry_cont 0 1).mul (entry_cont 1 0))
  have hadj_cont : Continuous (fun g : G ↦ (ρ g).1.adjugate r s) := by
    simp only [Matrix.adjugate_fin_two]
    fin_cases r
    · fin_cases s
      · exact entry_cont 1 1
      · exact (entry_cont 0 1).neg
    · fin_cases s
      · exact (entry_cont 1 0).neg
      · exact entry_cont 0 0
  have hcoord : (fun g : G ↦ (((ρ g)⁻¹).1 r s)) =
      fun g ↦ ((ρ g).1.det)⁻¹ * (ρ g).1.adjugate r s :=
    funext fun g ↦ by rw [hinv_eq g, Matrix.smul_apply, smul_eq_mul]
  rw [hcoord]
  exact (Continuous.inv₀ hdet_cont hdet_ne).mul hadj_cont

/-- Continuity of the contragredient twisted `G`-action on `ModularContragredientTwist`. -/
instance instContinuousSMul :
    ContinuousSMul G (ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) where
  continuous_smul := by
    refine continuous_induced_rng.mpr ?_
    have hchar : Continuous (fun gx : G × ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j ↦
        padicToAdicCompletion p 𝔭 hp𝔭 (((χ gx.1 ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) := by
      have heq : (fun gx : G × ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j ↦
          padicToAdicCompletion p 𝔭 hp𝔭 (((χ gx.1 ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) =
        fun gx ↦ (padicIntToAdicCompletionIntegers p 𝔭 hp𝔭
          ((χ gx.1 ^ j : ℤ_[p]ˣ) : ℤ_[p]) : 𝔭.adicCompletion K) :=
        funext fun gx ↦ padicToAdicCompletion_coe p 𝔭 hp𝔭 _
      rw [heq]
      exact (continuous_subtype_val.comp (continuous_padicIntToAdicCompletionIntegers p 𝔭 hp𝔭)).comp
        ((Units.continuous_val.comp ((continuous_zpow j).comp χ.continuous)).comp continuous_fst)
    have hmvec : Continuous (fun gx : G × ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j ↦
        (((ρ gx.1)⁻¹ : GL (Fin 2) (𝔭.adicCompletion K)).1.transpose *ᵥ gx.2.val)) := by
      rw [continuous_pi_iff]
      intro r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
      exact (((continuous_inv_entry 𝔭 ρ hρ_cont 0 r).comp continuous_fst).mul
          ((continuous_apply 0).comp (continuous_induced_dom.comp continuous_snd))).add
        (((continuous_inv_entry 𝔭 ρ hρ_cont 1 r).comp continuous_fst).mul
          ((continuous_apply 1).comp (continuous_induced_dom.comp continuous_snd)))
    exact hchar.smul hmvec

end ModularContragredientTwist

end PaperLib.Iwasawa
