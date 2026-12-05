/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.AdicTwistCarriers
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.HorizontalNormSystem
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.KolyvaginDerivative
public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Inflation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $\mathcal{O}_{K_f, \mathfrak{p}}$ Integral Twists and Kolyvagin Derivative Towers

This module constructs the $\mathfrak{p}$-adic integral and rational cyclotomic-twisted Galois
cohomology carriers and Kolyvagin derivative descent API over $\mathcal{O}_{K, \mathfrak{p}}$ and
$K_{\mathfrak{p}}$ following K. Kato (*Astérisque* **295** (2004), §§8, 13) and K. Rubin
(*Euler Systems*, Annals of Mathematics Studies **147** (2000), Ch. II & IV), from self-contained
elementary p-adic and Galois-cohomological constructions.

## Main declarations

* `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.padicCyclotomicIntScalar`,
  `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.padicCyclotomicAdicScalar`,
  `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.contragredientGL2`.
* `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.IntegralDirectTwist`,
  `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.AdicTateTwist`,
  `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.IntegralDirectContH1`,
  `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.ModularTwistContH1`.
* `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.integralGL2ToAdic`,
  `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.integralToDirectContH1`,
  `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.adicIntegralKolyvagin_galois_invariant_mod_pow`,
  `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.adicIntegers_finiteLevel_selmer_annihilated`.
* `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.linearIndependent_ratCyclotomicModularTwistH1`,
  `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.linearIndependent_ratCyclotomicIntegralDirectH1`,
  `PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.adicKolyvagin_non_invariant_of_isUnit_eval_one`.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque **295**
  (2004), 117–290, §§8, 13.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies **147**, Princeton University Press
  (2000), Ch. II & IV.
-/

public section

noncomputable section

open IsDedekindDomain IsLocalRing Iwasawa NumberField Polynomial Submodule TauCeti
open scoped Matrix MatrixGroups NumberField Pointwise Polynomial Topology

namespace PaperLib.NumberTheory.Iwasawa.BeilinsonZeta

/-! ### 2. Adic DVR Invariants and Modular Twist Cohomology Modules -/

section AdicTwistsAndCohomology

/-- Finiteness of the residue field of `𝔭.adicCompletionIntegers K` for any number field `K`. -/
theorem finite_residueField_adicIntegers (K : Type*) [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (𝔭.adicCompletionIntegers K)) := by
  have hfin : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  exact inferInstance

/-- Existence of an irreducible uniformizer `ϖ` generating the maximal ideal of
`𝔭.adicCompletionIntegers K`. -/
theorem exists_uniformizer_adicIntegers (K : Type*) [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ∃ ϖ : 𝔭.adicCompletionIntegers K,
      Irreducible ϖ ∧
        IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) = Ideal.span {ϖ} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (𝔭.adicCompletionIntegers K)
  exact ⟨ϖ, hϖ, hϖ.maximalIdeal_eq⟩

/-- Canonical `𝔭.adicCompletionIntegers K`-algebra equivalence identifying
`FractionRing (𝔭.adicCompletionIntegers K)` with `𝔭.adicCompletion K`. -/
@[expose] def adicIntegersFractionEquiv (K : Type*) [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    FractionRing (𝔭.adicCompletionIntegers K) ≃ₐ[𝔭.adicCompletionIntegers K]
      𝔭.adicCompletion K :=
  IsLocalization.algEquiv (nonZeroDivisors (𝔭.adicCompletionIntegers K))
    (FractionRing (𝔭.adicCompletionIntegers K)) (𝔭.adicCompletion K)

/-- Every ring homomorphism `φ : ℤ_[p] →+* 𝔭.adicCompletionIntegers K` at `𝔭 ∣ p` is continuous. -/
theorem continuous_padicIntHom_adicIntegers {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (φ : ℤ_[p] →+* 𝔭.adicCompletionIntegers K) :
    Continuous φ := by
  have hp_max : (p : 𝔭.adicCompletionIntegers K) ∈
      IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) := by
    have hunder := 𝔭.under_maximalIdeal_adicCompletionIntegers (K := K)
    rwa [← hunder, Ideal.mem_under, map_natCast] at hp𝔭
  refine continuous_of_continuousAt_zero φ ?_
  rw [ContinuousAt, map_zero]
  have hbasis := (𝔭.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).hasBasis_nhds_zero
  refine hbasis.tendsto_right_iff.mpr fun n _ ↦ ?_
  filter_upwards [((isOpen_discrete {0}).preimage (PadicInt.continuous_toZModPow n)).mem_nhds
    (map_zero _)] with z hz
  rcases (PadicInt.toZModPow_eq_zero_iff_dvd n z).mp hz with ⟨w, rfl⟩
  rw [map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp_max n)

section CyclotomicScalars

variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
  {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ)

/-- Integral cyclotomic scalar $\iota_{\mathcal{O}}(\chi(g)^n)$ in
`𝔭.adicCompletionIntegers K`. -/
@[expose] def padicCyclotomicIntScalar (n : ℤ) (g : G) : 𝔭.adicCompletionIntegers K :=
  PaperLib.Iwasawa.padicIntToAdicCompletionIntegers p 𝔭 hp𝔭 ((χ g ^ n : ℤ_[p]ˣ) : ℤ_[p])

/-- Rational cyclotomic scalar $\iota_{\mathfrak{p}}(\chi(g)^n) \in K_{\mathfrak{p}}$. -/
@[expose] def padicCyclotomicAdicScalar (n : ℤ) (g : G) : 𝔭.adicCompletion K :=
  PaperLib.Iwasawa.padicToAdicCompletion p 𝔭 hp𝔭 (((χ g ^ n : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])

/-- Definitional unfolding of `padicCyclotomicAdicScalar`. -/
theorem padicCyclotomicAdicScalar_def (n : ℤ) (g : G) :
    padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ n g =
      PaperLib.Iwasawa.padicToAdicCompletion p 𝔭 hp𝔭 (((χ g ^ n : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) :=
  rfl

/-- Coercing `padicCyclotomicIntScalar` to `𝔭.adicCompletion K` gives
`padicCyclotomicAdicScalar`. -/
theorem coe_padicCyclotomicIntScalar (n : ℤ) (g : G) :
    (padicCyclotomicIntScalar p 𝔭 hp𝔭 χ n g : 𝔭.adicCompletion K) =
      padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ n g :=
  (PaperLib.Iwasawa.padicToAdicCompletion_coe p 𝔭 hp𝔭 _).symm

/-- `padicCyclotomicIntScalar` evaluates to `1` at `1 : G`. -/
@[scoped simp]
theorem padicCyclotomicIntScalar_one (n : ℤ) : padicCyclotomicIntScalar p 𝔭 hp𝔭 χ n 1 = 1 := by
  simp [padicCyclotomicIntScalar]

/-- Multiplicativity of `padicCyclotomicIntScalar` in `G`. -/
theorem padicCyclotomicIntScalar_mul (n : ℤ) (g h : G) :
    padicCyclotomicIntScalar p 𝔭 hp𝔭 χ n (g * h) =
      padicCyclotomicIntScalar p 𝔭 hp𝔭 χ n g * padicCyclotomicIntScalar p 𝔭 hp𝔭 χ n h := by
  simp only [padicCyclotomicIntScalar, map_mul, (Commute.all (χ g) (χ h)).mul_zpow n, Units.val_mul]

/-- Continuity of `padicCyclotomicIntScalar` as a map `G → 𝔭.adicCompletionIntegers K`. -/
theorem continuous_padicCyclotomicIntScalar (n : ℤ) :
    Continuous (padicCyclotomicIntScalar p 𝔭 hp𝔭 χ n) :=
  (continuous_padicIntHom_adicIntegers p 𝔭 hp𝔭 _).comp
    (Units.continuous_val.comp ((continuous_zpow n).comp χ.continuous))

/-- `padicCyclotomicAdicScalar` evaluates to `1` at `1 : G`. -/
@[scoped simp]
theorem padicCyclotomicAdicScalar_one (n : ℤ) : padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ n 1 = 1 := by
  simp [padicCyclotomicAdicScalar]

/-- Multiplicativity of `padicCyclotomicAdicScalar` in `G`. -/
theorem padicCyclotomicAdicScalar_mul (n : ℤ) (g h : G) :
    padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ n (g * h) =
      padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ n g * padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ n h := by
  simp only [padicCyclotomicAdicScalar, map_mul, (Commute.all (χ g) (χ h)).mul_zpow n,
    Units.val_mul, PadicInt.coe_mul]

/-- Additivity of `padicCyclotomicAdicScalar` in the twist exponent. -/
theorem padicCyclotomicAdicScalar_zpow_add (m j : ℤ) (g : G) :
    padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ (m + j) g =
      padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ m g * padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ j g := by
  simp only [padicCyclotomicAdicScalar, zpow_add, Units.val_mul, PadicInt.coe_mul, map_mul]

/-- Continuity of `padicCyclotomicAdicScalar` as a map `G → 𝔭.adicCompletion K`. -/
theorem continuous_padicCyclotomicAdicScalar (n : ℤ) :
    Continuous (padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ n) := by
  have heq : padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ n =
      fun g : G ↦ (padicCyclotomicIntScalar p 𝔭 hp𝔭 χ n g : 𝔭.adicCompletion K) :=
    funext fun g ↦ (coe_padicCyclotomicIntScalar p 𝔭 hp𝔭 χ n g).symm
  rw [heq]
  exact continuous_subtype_val.comp (continuous_padicCyclotomicIntScalar p 𝔭 hp𝔭 χ n)

end CyclotomicScalars

/-- Contragredient group automorphism $A \mapsto (A^{-1})^\top$ on $\mathrm{GL}_2(R)$. -/
@[expose] def contragredientGL2 (R : Type*) [CommRing R] : GL (Fin 2) R →* GL (Fin 2) R where
  toFun A :=
    { val := (A⁻¹ : GL (Fin 2) R).1.transpose
      inv := A.1.transpose
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  map_one' := Units.ext Matrix.transpose_one
  map_mul' A B := Units.ext <| by
    simp only [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- The inverse transpose of `contragredientGL2 R A` recovers the matrix `A`. -/
theorem contragredientGL2_inv_transpose {R : Type*} [CommRing R] (A : GL (Fin 2) R) :
    ((contragredientGL2 R A)⁻¹ : GL (Fin 2) R).1.transpose = A.1 := by
  simp [contragredientGL2]

/-- Continuity of `(contragredientGL2 _).comp ρ` over `𝔭.adicCompletion K`. -/
theorem continuous_contragredientGL2_comp {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : G →* GL (Fin 2) (𝔭.adicCompletion K))
    (hρ_cont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K)))) :
    Continuous (fun g ↦
      ((contragredientGL2 (𝔭.adicCompletion K)).comp ρ g :
        Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))) := by
  refine continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
  have hentry : ∀ i k : Fin 2, Continuous (fun g : G ↦ (ρ g).1 i k) :=
    fun i k ↦ (continuous_apply k).comp ((continuous_apply i).comp hρ_cont)
  have hdet_ne : ∀ g : G, (ρ g).1.det ≠ 0 := fun g ↦ Units.ne_zero (ρ g).det
  have hinv_eq : ∀ g : G, ((ρ g)⁻¹ : GL (Fin 2) (𝔭.adicCompletion K)).1 =
      ((ρ g).1.det)⁻¹ • (ρ g).1.adjugate := fun g ↦ by
    have hmul : (ρ g).1 * (((ρ g).1.det)⁻¹ • (ρ g).1.adjugate) = 1 := by
      rw [Algebra.mul_smul_comm, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hdet_ne g),
        one_smul]
    have hgl : ((ρ g)⁻¹).1 * (ρ g).1 = 1 := congrArg Units.val (inv_mul_cancel (ρ g))
    simpa [← Matrix.mul_assoc, hgl] using congrArg (((ρ g)⁻¹).1 * ·) hmul.symm
  have hdet_cont : Continuous (fun g : G ↦ (ρ g).1.det) := by
    simp only [Matrix.det_fin_two]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hadj_cont : Continuous (fun g : G ↦ (ρ g).1.adjugate s r) := by
    simp only [Matrix.adjugate_fin_two]
    fin_cases s
    · fin_cases r
      · exact hentry 1 1
      · exact (hentry 0 1).neg
    · fin_cases r
      · exact (hentry 1 0).neg
      · exact hentry 0 0
  have hcoord : (fun g : G ↦ ((contragredientGL2 (𝔭.adicCompletion K)).comp ρ g).1 r s) =
      fun g : G ↦ ((ρ g).1.det)⁻¹ * (ρ g).1.adjugate s r :=
    funext fun g ↦ by
      dsimp [contragredientGL2]
      rw [hinv_eq g, Matrix.smul_apply, smul_eq_mul]
  rw [hcoord]
  exact (Continuous.inv₀ hdet_cont hdet_ne).mul hadj_cont

/-- Rational direct cyclotomic twist $V_{f, \mathfrak{p}}^*(m) := \rho \otimes \chi^m$ on
$K_{\mathfrak{p}}^2$, realized directly as `PaperLib.Iwasawa.ModularContragredientTwist`. -/
abbrev DirectAdicTwist (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : G →* GL (Fin 2) (𝔭.adicCompletion K))
    (hρ_cont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
    (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ) : Type _ :=
  PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭
    ((contragredientGL2 (𝔭.adicCompletion K)).comp ρ)
    (continuous_contragredientGL2_comp 𝔭 ρ hρ_cont) χ m

/-- Action formula on `directAdicTwist` induced by `contragredientGL2`. -/
theorem directAdicTwist_val_smul (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : G →* GL (Fin 2) (𝔭.adicCompletion K))
    (hρ_cont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
    (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ) (g : G)
    (x : DirectAdicTwist p 𝔭 hp𝔭 ρ hρ_cont χ m) :
    (g • x).val = padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ m g • ((ρ g).1 *ᵥ x.val) := by
  rw [PaperLib.Iwasawa.ModularContragredientTwist.val_smul, MonoidHom.comp_apply,
    contragredientGL2_inv_transpose]
  rfl

/-- Integral modular Galois lattice $T_{f, \mathfrak{p}}^*(m) := \rho_{\mathcal{O}} \otimes \chi^m$
on $(\mathcal{O}_{K, \mathfrak{p}})^2$. -/
structure IntegralDirectTwist (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {G : Type*} [Group G] [TopologicalSpace G]
    (ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K))
    (hρO_cont : Continuous (fun g ↦
      (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))))
    (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ) : Type _ where
  /-- Underlying integral lattice vector in `Fin 2 → 𝔭.adicCompletionIntegers K`. -/
  val : Fin 2 → 𝔭.adicCompletionIntegers K

/-- Extensionality for `IntegralDirectTwist` by underlying coordinate vector. -/
@[scoped ext] theorem IntegralDirectTwist.ext {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] {𝔭 : HeightOneSpectrum (𝓞 K)} {hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal}
    {G : Type*} [Group G] [TopologicalSpace G]
    {ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K)}
    {hρO_cont : Continuous (fun g ↦
      (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K)))}
    {χ : G →ₜ* ℤ_[p]ˣ} {m : ℤ}
    {x y : IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m} (h : x.val = y.val) : x = y :=
  congrArg IntegralDirectTwist.mk h

section IntegralDirectTwistAPI
variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
  {G : Type*} [Group G] [TopologicalSpace G]
  (ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K))
  (hρO_cont : Continuous (fun g ↦
    (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))))
  (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ)

/-- Additive commutative group structure on `IntegralDirectTwist`. -/
scoped instance instAddCommGroupIntegralDirectTwist :
    AddCommGroup (IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) :=
  Equiv.addCommGroup ⟨IntegralDirectTwist.val, IntegralDirectTwist.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Underlying vector of `0 : IntegralDirectTwist` is `0`. -/
@[scoped simp] theorem IntegralDirectTwist.val_zero :
    (0 : IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m).val = 0 := rfl

/-- Underlying vector of `x + y` in `IntegralDirectTwist`. -/
@[scoped simp] theorem IntegralDirectTwist.val_add
    (x y : IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) : (x + y).val = x.val + y.val := rfl

/-- Underlying vector of `-x` in `IntegralDirectTwist`. -/
@[scoped simp] theorem IntegralDirectTwist.val_neg
    (x : IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) : (-x).val = -x.val := rfl

/-- Underlying vector of `x - y` in `IntegralDirectTwist`. -/
@[scoped simp] theorem IntegralDirectTwist.val_sub
    (x y : IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) : (x - y).val = x.val - y.val := rfl

/-- `𝔭.adicCompletionIntegers K`-module structure on `IntegralDirectTwist`. -/
scoped instance instModuleIntIntegralDirectTwist :
    Module (𝔭.adicCompletionIntegers K) (IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) :=
  AddEquiv.module (𝔭.adicCompletionIntegers K)
    ⟨⟨IntegralDirectTwist.val, IntegralDirectTwist.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Underlying vector of integral scalar multiplication on `IntegralDirectTwist`. -/
@[scoped simp] theorem IntegralDirectTwist.val_smul_int (c : 𝔭.adicCompletionIntegers K)
    (x : IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) : (c • x).val = c • x.val := rfl

/-- Induced product topology on `IntegralDirectTwist`. -/
scoped instance instTopologicalSpaceIntegralDirectTwist :
    TopologicalSpace (IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) :=
  TopologicalSpace.induced IntegralDirectTwist.val inferInstance

/-- The coordinate map `IntegralDirectTwist.val` is topologically inducing. -/
theorem IntegralDirectTwist.isInducing_val : Topology.IsInducing
    (IntegralDirectTwist.val : IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m →
      (Fin 2 → 𝔭.adicCompletionIntegers K)) := ⟨rfl⟩

/-- Topological additive group structure on `IntegralDirectTwist`. -/
scoped instance instIsTopologicalAddGroupIntegralDirectTwist :
    IsTopologicalAddGroup (IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) :=
  Topology.IsInducing.isTopologicalAddGroup
    (⟨⟨IntegralDirectTwist.val, rfl⟩, fun _ _ ↦ rfl⟩ : _ →+ (Fin 2 → 𝔭.adicCompletionIntegers K))
    (IntegralDirectTwist.isInducing_val p 𝔭 hp𝔭 ρO hρO_cont χ m)

/-- Continuous integral scalar multiplication on `IntegralDirectTwist`. -/
scoped instance instContinuousConstSMulIntIntegralDirectTwist :
    ContinuousConstSMul (𝔭.adicCompletionIntegers K)
      (IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) where
  continuous_const_smul c :=
    continuous_induced_rng.mpr ((continuous_const_smul c).comp continuous_induced_dom)

/-- Twisted Galois scalar action on `IntegralDirectTwist`. -/
scoped instance instSMulIntegralDirectTwist :
    SMul G (IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) where
  smul g x := ⟨padicCyclotomicIntScalar p 𝔭 hp𝔭 χ m g •
    ((ρO g : GL (Fin 2) (𝔭.adicCompletionIntegers K)).1 *ᵥ x.val)⟩

/-- Underlying vector of the twisted `G`-action on `IntegralDirectTwist`. -/
@[scoped simp] theorem IntegralDirectTwist.val_smul (g : G)
    (x : IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) :
    (g • x).val = padicCyclotomicIntScalar p 𝔭 hp𝔭 χ m g •
      ((ρO g : GL (Fin 2) (𝔭.adicCompletionIntegers K)).1 *ᵥ x.val) := rfl

/-- Distributive multiplicative `G`-action on `IntegralDirectTwist`. -/
scoped instance instDistribMulActionIntegralDirectTwist :
    DistribMulAction G (IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) where
  one_smul x := IntegralDirectTwist.ext <| by
    rw [IntegralDirectTwist.val_smul, padicCyclotomicIntScalar_one, one_smul, map_one,
      Units.val_one, Matrix.one_mulVec]
  mul_smul g h _ := IntegralDirectTwist.ext <| by
    simp only [IntegralDirectTwist.val_smul, padicCyclotomicIntScalar_mul, map_mul,
      Units.val_mul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul]
  smul_zero g := IntegralDirectTwist.ext <| by
    rw [IntegralDirectTwist.val_smul, IntegralDirectTwist.val_zero, Matrix.mulVec_zero, smul_zero]
  smul_add _ x y := IntegralDirectTwist.ext <| by
    rw [IntegralDirectTwist.val_smul, IntegralDirectTwist.val_add, Matrix.mulVec_add, smul_add,
      IntegralDirectTwist.val_add, IntegralDirectTwist.val_smul, IntegralDirectTwist.val_smul]

/-- Integral linearity of the `G`-action on `IntegralDirectTwist`. -/
scoped instance instSMulCommClassIntIntegralDirectTwist :
    SMulCommClass G (𝔭.adicCompletionIntegers K)
      (IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) where
  smul_comm g c x := IntegralDirectTwist.ext <| by
    rw [IntegralDirectTwist.val_smul, IntegralDirectTwist.val_smul_int, Matrix.mulVec_smul,
      IntegralDirectTwist.val_smul_int, IntegralDirectTwist.val_smul, smul_comm]

/-- Continuity of the twisted `G`-action on `IntegralDirectTwist`. -/
scoped instance instContinuousSMulIntegralDirectTwist :
    ContinuousSMul G (IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) where
  continuous_smul := by
    refine continuous_induced_rng.mpr ?_
    have hchar := (continuous_padicCyclotomicIntScalar p 𝔭 hp𝔭 χ m).comp
      (continuous_fst (Y := IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m))
    have hentry : ∀ r s : Fin 2, Continuous (fun g : G ↦ (ρO g).1 r s) :=
      fun r s ↦ (continuous_apply s).comp ((continuous_apply r).comp hρO_cont)
    have hmvec : Continuous (fun gx : G × IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m ↦
        (ρO gx.1).1 *ᵥ gx.2.val) := by
      rw [continuous_pi_iff]
      intro r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (((hentry r 0).comp continuous_fst).mul
          ((continuous_apply 0).comp (continuous_induced_dom.comp continuous_snd))).add
        (((hentry r 1).comp continuous_fst).mul
          ((continuous_apply 1).comp (continuous_induced_dom.comp continuous_snd)))
    exact hchar.smul hmvec

/-- Standard basis vector `e_i` in `IntegralDirectTwist`. -/
@[expose] def IntegralDirectTwist.basisProducer (i : Fin 2) :
    IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m := ⟨Pi.single i 1⟩

/-- Each standard basis producer in `IntegralDirectTwist` is nonzero. -/
theorem IntegralDirectTwist.basisProducer_ne_zero (i : Fin 2) :
    IntegralDirectTwist.basisProducer p 𝔭 hp𝔭 ρO hρO_cont χ m i ≠ 0 := by
  intro h0
  have hi := congrFun (congrArg IntegralDirectTwist.val h0) i
  simp [IntegralDirectTwist.basisProducer] at hi
end IntegralDirectTwistAPI
open scoped IntegralDirectTwist

/-- Continuous Galois Tate-twist scalar space $K_{\mathfrak{p}}(n)$ with action
$g \cdot s = \chi(g)^n s$. -/
structure AdicTateTwist (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (n : ℤ) : Type _ where
  /-- Underlying `𝔭`-adic scalar in `𝔭.adicCompletion K`. -/
  val : 𝔭.adicCompletion K

/-- Extensionality for `AdicTateTwist` by underlying coordinate. -/
@[scoped ext] theorem AdicTateTwist.ext {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] {𝔭 : HeightOneSpectrum (𝓞 K)} {hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal}
    {G : Type*} [Group G] [TopologicalSpace G] {χ : G →ₜ* ℤ_[p]ˣ} {n : ℤ}
    {x y : AdicTateTwist p 𝔭 hp𝔭 χ n} (h : x.val = y.val) : x = y :=
  congrArg AdicTateTwist.mk h

section AdicTateTwistAPI
variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
  {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (n : ℤ)
/-- Additive commutative group structure on `AdicTateTwist`. -/
scoped instance instAddCommGroupAdicTateTwist : AddCommGroup (AdicTateTwist p 𝔭 hp𝔭 χ n) :=
  Equiv.addCommGroup ⟨AdicTateTwist.val, AdicTateTwist.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Underlying scalar of `0 : AdicTateTwist` is `0`. -/
@[scoped simp] theorem AdicTateTwist.val_zero : (0 : AdicTateTwist p 𝔭 hp𝔭 χ n).val = 0 := rfl

@[scoped simp] theorem AdicTateTwist.val_add (x y : AdicTateTwist p 𝔭 hp𝔭 χ n) :
    (x + y).val = x.val + y.val := rfl

/-- Underlying scalar of `-x` in `AdicTateTwist`. -/
@[scoped simp] theorem AdicTateTwist.val_neg (x : AdicTateTwist p 𝔭 hp𝔭 χ n) :
    (-x).val = -x.val := rfl

/-- Underlying scalar of `x - y` in `AdicTateTwist`. -/
@[scoped simp] theorem AdicTateTwist.val_sub (x y : AdicTateTwist p 𝔭 hp𝔭 χ n) :
    (x - y).val = x.val - y.val := rfl

/-- `𝔭.adicCompletion K`-vector space structure on `AdicTateTwist`. -/
scoped instance instModuleAdicAdicTateTwist :
    Module (𝔭.adicCompletion K) (AdicTateTwist p 𝔭 hp𝔭 χ n) :=
  AddEquiv.module (𝔭.adicCompletion K)
    ⟨⟨AdicTateTwist.val, AdicTateTwist.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Underlying scalar of `K_𝔭`-scalar multiplication on `AdicTateTwist`. -/
@[scoped simp] theorem AdicTateTwist.val_smul_adic (c : 𝔭.adicCompletion K)
    (x : AdicTateTwist p 𝔭 hp𝔭 χ n) : (c • x).val = c * x.val := rfl

/-- Induced adic topology on `AdicTateTwist`. -/
scoped instance instTopologicalSpaceAdicTateTwist :
    TopologicalSpace (AdicTateTwist p 𝔭 hp𝔭 χ n) :=
  TopologicalSpace.induced AdicTateTwist.val inferInstance

/-- The coordinate map `AdicTateTwist.val` is topologically inducing. -/
theorem AdicTateTwist.isInducing_val :
    Topology.IsInducing (AdicTateTwist.val : AdicTateTwist p 𝔭 hp𝔭 χ n → 𝔭.adicCompletion K) :=
  ⟨rfl⟩

/-- Topological additive group structure on `AdicTateTwist`. -/
scoped instance instIsTopologicalAddGroupAdicTateTwist :
    IsTopologicalAddGroup (AdicTateTwist p 𝔭 hp𝔭 χ n) :=
  Topology.IsInducing.isTopologicalAddGroup
    (⟨⟨AdicTateTwist.val, rfl⟩, fun _ _ ↦ rfl⟩ : AdicTateTwist p 𝔭 hp𝔭 χ n →+ 𝔭.adicCompletion K)
    (AdicTateTwist.isInducing_val p 𝔭 hp𝔭 χ n)

/-- Continuous `K_𝔭`-scalar multiplication on `AdicTateTwist`. -/
scoped instance instContinuousConstSMulAdicAdicTateTwist :
    ContinuousConstSMul (𝔭.adicCompletion K) (AdicTateTwist p 𝔭 hp𝔭 χ n) where
  continuous_const_smul _ :=
    continuous_induced_rng.mpr (continuous_const.mul continuous_induced_dom)

/-- Cyclotomic `G`-action on `AdicTateTwist`. -/
scoped instance instSMulAdicTateTwist : SMul G (AdicTateTwist p 𝔭 hp𝔭 χ n) where
  smul g x := ⟨padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ n g * x.val⟩

/-- Underlying scalar of the cyclotomic `G`-action on `AdicTateTwist`. -/
@[scoped simp] theorem AdicTateTwist.val_smul (g : G) (x : AdicTateTwist p 𝔭 hp𝔭 χ n) :
    (g • x).val = padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ n g * x.val := rfl

/-- Distributive multiplicative `G`-action on `AdicTateTwist`. -/
scoped instance instDistribMulActionAdicTateTwist :
    DistribMulAction G (AdicTateTwist p 𝔭 hp𝔭 χ n) where
  one_smul x := AdicTateTwist.ext <| by
    rw [AdicTateTwist.val_smul, padicCyclotomicAdicScalar_one, one_mul]
  mul_smul g h x := AdicTateTwist.ext <| by
    rw [AdicTateTwist.val_smul, padicCyclotomicAdicScalar_mul, mul_assoc, AdicTateTwist.val_smul,
      AdicTateTwist.val_smul]
  smul_zero g := AdicTateTwist.ext <| by
    rw [AdicTateTwist.val_smul, AdicTateTwist.val_zero, mul_zero]
  smul_add g x y := AdicTateTwist.ext <| by
    rw [AdicTateTwist.val_smul, AdicTateTwist.val_add, mul_add, AdicTateTwist.val_add,
      AdicTateTwist.val_smul, AdicTateTwist.val_smul]

/-- `K_𝔭`-linearity of the `G`-action on `AdicTateTwist`. -/
scoped instance instSMulCommClassAdicAdicTateTwist :
    SMulCommClass G (𝔭.adicCompletion K) (AdicTateTwist p 𝔭 hp𝔭 χ n) where
  smul_comm g c x := AdicTateTwist.ext <| by
    simp only [AdicTateTwist.val_smul, AdicTateTwist.val_smul_adic]
    ring

/-- Continuity of the cyclotomic `G`-action on `AdicTateTwist`. -/
scoped instance instContinuousSMulAdicTateTwist :
    ContinuousSMul G (AdicTateTwist p 𝔭 hp𝔭 χ n) where
  continuous_smul :=
    continuous_induced_rng.mpr <|
      ((continuous_padicCyclotomicAdicScalar p 𝔭 hp𝔭 χ n).comp continuous_fst).mul
        (continuous_induced_dom.comp continuous_snd)

/-- Unit generator `1 ∈ K_𝔭(n)` in `AdicTateTwist`. -/
@[expose] def AdicTateTwist.unitProducer : AdicTateTwist p 𝔭 hp𝔭 χ n := ⟨1⟩

theorem AdicTateTwist.unitProducer_ne_zero : AdicTateTwist.unitProducer p 𝔭 hp𝔭 χ n ≠ 0 :=
  fun h0 ↦ one_ne_zero (congrArg AdicTateTwist.val h0)
end AdicTateTwistAPI
open scoped AdicTateTwist

section ScaleEndomorphisms
variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) {G : Type*} [Group G]
  [TopologicalSpace G]

section IntegralScale
variable (ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K))
  (hρO_cont : Continuous (fun g ↦ (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))))
  (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ) (c : 𝔭.adicCompletionIntegers K)

/-- Continuous `G`-equivariant `𝒪_{K, 𝔭}`-scalar endomorphism on `IntegralDirectTwist`. -/
@[expose] def integralDirectScale :
    IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m →+ IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m :=
  ⟨⟨fun x ↦ c • x, smul_zero c⟩, smul_add c⟩

/-- Continuity of integral scaling on `IntegralDirectTwist`. -/
theorem continuous_integralDirectScale :
    Continuous (integralDirectScale p 𝔭 hp𝔭 ρO hρO_cont χ m c) := continuous_const_smul c

/-- `G`-equivariance of `integralDirectScale`. -/
theorem integralDirectScale_smul (g : G) (x : IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) :
    integralDirectScale p 𝔭 hp𝔭 ρO hρO_cont χ m c (g • x) =
      g • integralDirectScale p 𝔭 hp𝔭 ρO hρO_cont χ m c x := (smul_comm g c x).symm
end IntegralScale

section ModularScale
variable (ρ : G →* GL (Fin 2) (𝔭.adicCompletion K))
  (hρ_cont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
  (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) (c : 𝔭.adicCompletion K)

/-- Continuous `G`-equivariant `K_𝔭`-scalar endomorphism on
`PaperLib.Iwasawa.ModularContragredientTwist`. -/
@[expose] def modularTwistScale :
    PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j →+
      PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j where
  toFun x := ⟨c • x.val⟩
  map_zero' := PaperLib.Iwasawa.ModularContragredientTwist.ext (smul_zero c)
  map_add' x y := PaperLib.Iwasawa.ModularContragredientTwist.ext (smul_add c x.val y.val)

/-- Underlying vector of `modularTwistScale`. -/
@[scoped simp]
theorem val_modularTwistScale
    (x : PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) :
    (modularTwistScale p 𝔭 hp𝔭 ρ hρ_cont χ j c x).val = c • x.val := rfl

/-- Continuity of `modularTwistScale`. -/
theorem continuous_modularTwistScale : Continuous (modularTwistScale p 𝔭 hp𝔭 ρ hρ_cont χ j c) :=
  (PaperLib.Iwasawa.ModularContragredientTwist.isInducing_val
      p 𝔭 hp𝔭 ρ hρ_cont χ j).continuous_iff.mpr <|
    (continuous_const : Continuous
      (fun _ : PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j ↦ c)).smul
      (PaperLib.Iwasawa.ModularContragredientTwist.isInducing_val p 𝔭 hp𝔭 ρ hρ_cont χ j).continuous

/-- `G`-equivariance of `modularTwistScale`. -/
theorem modularTwistScale_smul (g : G)
    (x : PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j) :
    modularTwistScale p 𝔭 hp𝔭 ρ hρ_cont χ j c (g • x) =
      g • modularTwistScale p 𝔭 hp𝔭 ρ hρ_cont χ j c x := by
  ext1
  change c • (g • x).val =
    PaperLib.Iwasawa.padicToAdicCompletion p 𝔭 hp𝔭 (((χ g ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) •
      ((((ρ g)⁻¹ : GL (Fin 2) (𝔭.adicCompletion K)).1.transpose) *ᵥ (c • x.val))
  rw [PaperLib.Iwasawa.ModularContragredientTwist.val_smul, Matrix.mulVec_smul, smul_comm]
end ModularScale
end ScaleEndomorphisms

/-- Integral continuous first cohomology module `H¹_cont(G, T^*_{f, 𝔭}(m))` over the DVR
`𝔭.adicCompletionIntegers K`. -/
structure IntegralDirectContH1 (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (G : Type*) [Group G] [TopologicalSpace G]
    (ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K))
    (hρO_cont : Continuous (fun g ↦
      (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))))
    (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ) : Type _ where
  /-- Underlying continuous cohomology class in `ContCohomology.H1`. -/
  val : ContCohomology.H1 G (IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m)

/-- Extensionality for `IntegralDirectContH1` by underlying `H1` class. -/
@[scoped ext] theorem IntegralDirectContH1.ext {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] {𝔭 : HeightOneSpectrum (𝓞 K)} {hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal}
    {G : Type*} [Group G] [TopologicalSpace G]
    {ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K)}
    {hρO_cont : Continuous (fun g ↦
      (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K)))}
    {χ : G →ₜ* ℤ_[p]ˣ} {m : ℤ}
    {x y : IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m} (h : x.val = y.val) : x = y :=
  congrArg IntegralDirectContH1.mk h

section IntegralDirectContH1API
variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
  (G : Type*) [Group G] [TopologicalSpace G]
  (ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K))
  (hρO_cont : Continuous (fun g ↦
    (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))))
  (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ)

/-- Additive commutative group structure on `IntegralDirectContH1`. -/
scoped instance instAddCommGroupIntegralDirectContH1 :
    AddCommGroup (IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m) :=
  Equiv.addCommGroup
    ⟨IntegralDirectContH1.val, IntegralDirectContH1.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Underlying cohomology class of `0 : IntegralDirectContH1`. -/
@[scoped simp] theorem IntegralDirectContH1.val_zero :
    (0 : IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m).val = 0 := rfl

/-- Underlying cohomology class of `x + y` in `IntegralDirectContH1`. -/
@[scoped simp] theorem IntegralDirectContH1.val_add
    (x y : IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m) : (x + y).val = x.val + y.val := rfl

/-- Underlying cohomology class of `-x` in `IntegralDirectContH1`. -/
@[scoped simp] theorem IntegralDirectContH1.val_neg
    (x : IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m) : (-x).val = -x.val := rfl

/-- Underlying cohomology class of `x - y` in `IntegralDirectContH1`. -/
@[scoped simp] theorem IntegralDirectContH1.val_sub
    (x y : IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m) : (x - y).val = x.val - y.val := rfl

/-- Scalar action of `𝔭.adicCompletionIntegers K` on `IntegralDirectContH1`. -/
scoped instance instSMulIntIntegralDirectContH1 :
    SMul (𝔭.adicCompletionIntegers K) (IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m) where
  smul c x :=
    ⟨ContCohomology.explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
      (integralDirectScale p 𝔭 hp𝔭 ρO hρO_cont χ m c)
      (continuous_integralDirectScale p 𝔭 hp𝔭 ρO hρO_cont χ m c)
      (integralDirectScale_smul p 𝔭 hp𝔭 ρO hρO_cont χ m c) x.val⟩

/-- Action of integral scalars on `H1.mk` classes in `IntegralDirectContH1`. -/
@[scoped simp] theorem IntegralDirectContH1.val_smul_mk (c : 𝔭.adicCompletionIntegers K)
    (z : ContCohomology.Z1 G (IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m)) :
    (c • (⟨(z : ContCohomology.H1 G _)⟩ :
      IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m)).val =
      (ContCohomology.cocyclesMap1 G _ G _ (ContinuousMonoidHom.id G)
        (integralDirectScale p 𝔭 hp𝔭 ρO hρO_cont χ m c)
        (continuous_integralDirectScale p 𝔭 hp𝔭 ρO hρO_cont χ m c)
        (integralDirectScale_smul p 𝔭 hp𝔭 ρO hρO_cont χ m c) z :
        ContCohomology.H1 G _) :=
  ContCohomology.explicitMap1_mk _ _ _ _ _ _ _ _ z

/-- `𝔭.adicCompletionIntegers K`-module structure on `IntegralDirectContH1`. -/
scoped instance instModuleIntIntegralDirectContH1 :
    Module (𝔭.adicCompletionIntegers K) (IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m) where
  one_smul := fun ⟨v⟩ ↦ QuotientAddGroup.induction_on v fun z ↦ IntegralDirectContH1.ext <| by
    rw [IntegralDirectContH1.val_smul_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    simp only [ContCohomology.cocyclesMap1_apply,
      integralDirectScale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul]
    rfl
  mul_smul a b := fun ⟨v⟩ ↦ QuotientAddGroup.induction_on v fun z ↦ IntegralDirectContH1.ext <| by
    have hb := IntegralDirectContH1.ext
      (IntegralDirectContH1.val_smul_mk p 𝔭 hp𝔭 G ρO hρO_cont χ m b z)
    change ((a * b) • (⟨QuotientAddGroup.mk z⟩ :
        IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m)).val =
      (a • (b • (⟨QuotientAddGroup.mk z⟩ :
        IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m))).val
    rw [hb]
    erw [IntegralDirectContH1.val_smul_mk, IntegralDirectContH1.val_smul_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    simp only [ContCohomology.cocyclesMap1_apply,
      integralDirectScale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_smul]
    rfl
  smul_zero _ := IntegralDirectContH1.ext (map_zero _)
  smul_add _ x y := IntegralDirectContH1.ext (map_add _ x.val y.val)
  add_smul a b := fun ⟨v⟩ ↦ QuotientAddGroup.induction_on v fun z ↦ IntegralDirectContH1.ext <| by
    rw [IntegralDirectContH1.val_smul_mk, IntegralDirectContH1.val_add,
      IntegralDirectContH1.val_smul_mk, IntegralDirectContH1.val_smul_mk, ← QuotientAddGroup.mk_add]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    simp only [ContCohomology.cocyclesMap1_apply,
      integralDirectScale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.coe_add,
      Pi.add_apply, add_smul]
  zero_smul := fun ⟨v⟩ ↦ QuotientAddGroup.induction_on v fun z ↦ IntegralDirectContH1.ext <| by
    rw [IntegralDirectContH1.val_smul_mk, IntegralDirectContH1.val_zero]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    simp only [ContCohomology.cocyclesMap1_apply,
      integralDirectScale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_smul,
      AddSubgroup.coe_zero, Pi.zero_apply]
end IntegralDirectContH1API
open scoped IntegralDirectContH1

/-- `K_𝔭`-vector space and `𝒪_{K, 𝔭}`-module wrapping
`ContCohomology.H1 G (PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j)`. -/
structure ModularTwistContH1 (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (G : Type*) [Group G] [TopologicalSpace G]
    (ρ : G →* GL (Fin 2) (𝔭.adicCompletion K))
    (hρ_cont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
    (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) : Type _ where
  /-- Underlying continuous first cohomology class on
  `PaperLib.Iwasawa.ModularContragredientTwist`. -/
  val : ContCohomology.H1 G (PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j)

/-- Extensionality for `ModularTwistContH1` by underlying `H1` class. -/
@[scoped ext] theorem ModularTwistContH1.ext {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] {𝔭 : HeightOneSpectrum (𝓞 K)} {hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal}
    {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : G →* GL (Fin 2) (𝔭.adicCompletion K)}
    {hρ_cont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K)))}
    {χ : G →ₜ* ℤ_[p]ˣ} {j : ℤ}
    {x y : ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j} (h : x.val = y.val) : x = y :=
  congrArg ModularTwistContH1.mk h

section ModularTwistContH1API
variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
  (G : Type*) [Group G] [TopologicalSpace G]
  (ρ : G →* GL (Fin 2) (𝔭.adicCompletion K))
  (hρ_cont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
  (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ)
/-- Additive commutative group structure on `ModularTwistContH1`. -/
scoped instance instAddCommGroupModularTwistContH1 :
    AddCommGroup (ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j) :=
  Equiv.addCommGroup ⟨ModularTwistContH1.val, ModularTwistContH1.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Underlying cohomology class of `0 : ModularTwistContH1`. -/
@[scoped simp] theorem ModularTwistContH1.val_zero :
    (0 : ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j).val = 0 := rfl

/-- Underlying cohomology class of `x + y` in `ModularTwistContH1`. -/
@[scoped simp] theorem ModularTwistContH1.val_add
    (x y : ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j) : (x + y).val = x.val + y.val := rfl

/-- Underlying cohomology class of `-x` in `ModularTwistContH1`. -/
@[scoped simp] theorem ModularTwistContH1.val_neg
    (x : ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j) : (-x).val = -x.val := rfl

/-- Underlying cohomology class of `x - y` in `ModularTwistContH1`. -/
@[scoped simp] theorem ModularTwistContH1.val_sub
    (x y : ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j) : (x - y).val = x.val - y.val := rfl

/-- Scalar action of `𝔭.adicCompletion K` on `ModularTwistContH1`. -/
scoped instance instSMulAdicModularTwistContH1 :
    SMul (𝔭.adicCompletion K) (ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j) where
  smul c x :=
    ⟨ContCohomology.explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
      (modularTwistScale p 𝔭 hp𝔭 ρ hρ_cont χ j c)
      (continuous_modularTwistScale p 𝔭 hp𝔭 ρ hρ_cont χ j c)
      (modularTwistScale_smul p 𝔭 hp𝔭 ρ hρ_cont χ j c) x.val⟩

/-- Action of `K_𝔭`-scalars on `H1.mk` classes in `ModularTwistContH1`. -/
@[scoped simp] theorem ModularTwistContH1.val_smul_mk (c : 𝔭.adicCompletion K)
    (z : ContCohomology.Z1 G (PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont χ j)) :
    (c • (⟨(z : ContCohomology.H1 G _)⟩ : ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j)).val =
      (ContCohomology.cocyclesMap1 G _ G _ (ContinuousMonoidHom.id G)
        (modularTwistScale p 𝔭 hp𝔭 ρ hρ_cont χ j c)
        (continuous_modularTwistScale p 𝔭 hp𝔭 ρ hρ_cont χ j c)
        (modularTwistScale_smul p 𝔭 hp𝔭 ρ hρ_cont χ j c) z :
        ContCohomology.H1 G _) :=
  ContCohomology.explicitMap1_mk _ _ _ _ _ _ _ _ z

/-- `𝔭.adicCompletion K`-vector space structure on `ModularTwistContH1`. -/
scoped instance instModuleAdicModularTwistContH1 :
    Module (𝔭.adicCompletion K) (ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j) where
  one_smul := fun ⟨v⟩ ↦ QuotientAddGroup.induction_on v fun z ↦ ModularTwistContH1.ext <| by
    rw [ModularTwistContH1.val_smul_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    ext1
    simp only [ContCohomology.cocyclesMap1_apply,
      modularTwistScale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul]
    rfl
  mul_smul a b := fun ⟨v⟩ ↦ QuotientAddGroup.induction_on v fun z ↦ ModularTwistContH1.ext <| by
    have hb := ModularTwistContH1.ext
      (ModularTwistContH1.val_smul_mk p 𝔭 hp𝔭 G ρ hρ_cont χ j b z)
    change ((a * b) • (⟨QuotientAddGroup.mk z⟩ :
        ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j)).val =
      (a • (b • (⟨QuotientAddGroup.mk z⟩ :
        ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j))).val
    rw [hb]
    erw [ModularTwistContH1.val_smul_mk, ModularTwistContH1.val_smul_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    ext1
    simp only [ContCohomology.cocyclesMap1_apply,
      modularTwistScale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_smul]
    rfl
  smul_zero _ := ModularTwistContH1.ext (map_zero _)
  smul_add _ x y := ModularTwistContH1.ext (map_add _ x.val y.val)
  add_smul a b := fun ⟨v⟩ ↦ QuotientAddGroup.induction_on v fun z ↦ ModularTwistContH1.ext <| by
    rw [ModularTwistContH1.val_smul_mk, ModularTwistContH1.val_add,
      ModularTwistContH1.val_smul_mk, ModularTwistContH1.val_smul_mk, ← QuotientAddGroup.mk_add]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    ext1
    simp only [ContCohomology.cocyclesMap1_apply,
      modularTwistScale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.coe_add,
      Pi.add_apply, PaperLib.Iwasawa.ModularContragredientTwist.val_add, add_smul]
  zero_smul := fun ⟨v⟩ ↦ QuotientAddGroup.induction_on v fun z ↦ ModularTwistContH1.ext <| by
    rw [ModularTwistContH1.val_smul_mk, ModularTwistContH1.val_zero]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    ext1
    simp only [ContCohomology.cocyclesMap1_apply,
      modularTwistScale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_smul,
      AddSubgroup.coe_zero, Pi.zero_apply, PaperLib.Iwasawa.ModularContragredientTwist.val_zero]

/-- Induced `𝔭.adicCompletionIntegers K`-module structure on `ModularTwistContH1`. -/
scoped instance instModuleIntModularTwistContH1 :
    Module (𝔭.adicCompletionIntegers K) (ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j) :=
  Module.compHom (ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j)
    (algebraMap (𝔭.adicCompletionIntegers K) (𝔭.adicCompletion K))

/-- Scalar tower compatibility between `𝔭.adicCompletionIntegers K` and `𝔭.adicCompletion K` on
`ModularTwistContH1`. -/
scoped instance instIsScalarTowerIntModularTwistContH1 :
    IsScalarTower (𝔭.adicCompletionIntegers K) (𝔭.adicCompletion K)
      (ModularTwistContH1 p 𝔭 hp𝔭 G ρ hρ_cont χ j) where
  smul_assoc r c x := by
    rw [Algebra.smul_def]
    exact mul_smul (algebraMap (𝔭.adicCompletionIntegers K) (𝔭.adicCompletion K) r) c x
end ModularTwistContH1API
open scoped ModularTwistContH1

/-- Direct cyclotomic `H¹` space $H^1_{\mathrm{cont}}(G, V_{f, \mathfrak{p}}^*(m))$, realized as
`ModularTwistContH1` applied to `(contragredientGL2 _).comp ρ`. -/
abbrev DirectAdicContH1 (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (G : Type*) [Group G] [TopologicalSpace G]
    (ρ : G →* GL (Fin 2) (𝔭.adicCompletion K))
    (hρ_cont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
    (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ) : Type _ :=
  ModularTwistContH1 p 𝔭 hp𝔭 G
    ((contragredientGL2 (𝔭.adicCompletion K)).comp ρ)
    (continuous_contragredientGL2_comp 𝔭 ρ hρ_cont) χ m

/-- Base-change homomorphism `GL (Fin 2) (𝔭.adicCompletionIntegers K) →*
GL (Fin 2) (𝔭.adicCompletion K)` extending an integral `G`-lattice representation to `K_𝔭`. -/
@[expose]
def integralGL2ToAdic (K : Type*) [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    GL (Fin 2) (𝔭.adicCompletionIntegers K) →* GL (Fin 2) (𝔭.adicCompletion K) :=
  Units.map ((RingHom.mapMatrix
    (algebraMap (𝔭.adicCompletionIntegers K) (𝔭.adicCompletion K)) :
      Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K) →+*
        Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K)).toMonoidHom)

/-- Continuity of matrix entries after pushing `ρO` along `integralGL2ToAdic`. -/
theorem continuous_integralGL2ToAdic_comp {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) {G : Type*} [Group G] [TopologicalSpace G]
    (ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K))
    (hρO_cont : Continuous (fun g ↦
      (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K)))) :
    Continuous (fun g ↦
      ((integralGL2ToAdic K 𝔭).comp ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))) :=
  continuous_pi fun r ↦ continuous_pi fun s ↦
    continuous_subtype_val.comp ((continuous_apply s).comp ((continuous_apply r).comp hρO_cont))

section IntegralToDirect

variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)

/-- Continuous `G`-equivariant inclusion of `IntegralDirectTwist` into `DirectAdicTwist`. -/
@[expose] def integralToDirectTwistHom {G : Type*} [Group G] [TopologicalSpace G]
    (ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K))
    (hρO_cont : Continuous (fun g ↦ (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))))
    (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ) :
    IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m →+
      DirectAdicTwist p 𝔭 hp𝔭 ((integralGL2ToAdic K 𝔭).comp ρO)
        (continuous_integralGL2ToAdic_comp 𝔭 ρO hρO_cont) χ m where
  toFun x := ⟨fun i ↦ (x.val i : 𝔭.adicCompletion K)⟩
  map_zero' := PaperLib.Iwasawa.ModularContragredientTwist.ext (funext fun _ ↦ rfl)
  map_add' _ _ := PaperLib.Iwasawa.ModularContragredientTwist.ext (funext fun _ ↦ rfl)

/-- Continuity of the canonical map `integralToDirectTwistHom`. -/
theorem continuous_integralToDirectTwistHom {G : Type*} [Group G] [TopologicalSpace G]
    (ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K))
    (hρO_cont : Continuous (fun g ↦ (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))))
    (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ) :
    Continuous (integralToDirectTwistHom p 𝔭 hp𝔭 ρO hρO_cont χ m) :=
  (PaperLib.Iwasawa.ModularContragredientTwist.isInducing_val p 𝔭 hp𝔭 _ _ χ m).continuous_iff.mpr <|
    continuous_pi fun i ↦ continuous_subtype_val.comp
      ((continuous_apply i).comp
        (IntegralDirectTwist.isInducing_val p 𝔭 hp𝔭 ρO hρO_cont χ m).continuous)

/-- `G`-equivariance of `integralToDirectTwistHom`. -/
theorem integralToDirectTwistHom_smul {G : Type*} [Group G] [TopologicalSpace G]
    (ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K))
    (hρO_cont : Continuous (fun g ↦ (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))))
    (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ) (g : G) (x : IntegralDirectTwist p 𝔭 hp𝔭 ρO hρO_cont χ m) :
    integralToDirectTwistHom p 𝔭 hp𝔭 ρO hρO_cont χ m (g • x) =
      g • integralToDirectTwistHom p 𝔭 hp𝔭 ρO hρO_cont χ m x := by
  ext1
  rw [directAdicTwist_val_smul]
  funext i
  simp only [integralToDirectTwistHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    IntegralDirectTwist.val_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul, ← coe_padicCyclotomicIntScalar]
  push_cast
  rfl

/-- Canonical `𝔭.adicCompletionIntegers K`-linear lattice-to-rational cohomology homomorphism
`H¹_cont(G, T^*_{f, 𝔭}(m)) →ₗ[𝒪_{K, 𝔭}] H¹_cont(G, V^*_{f, 𝔭}(m))`. -/
@[expose] def integralToDirectContH1 (G : Type*) [Group G] [TopologicalSpace G]
    (ρO : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K))
    (hρO_cont : Continuous (fun g ↦ (ρO g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))))
    (χ : G →ₜ* ℤ_[p]ˣ) (m : ℤ) :
    IntegralDirectContH1 p 𝔭 hp𝔭 G ρO hρO_cont χ m →ₗ[𝔭.adicCompletionIntegers K]
      DirectAdicContH1 p 𝔭 hp𝔭 G ((integralGL2ToAdic K 𝔭).comp ρO)
        (continuous_integralGL2ToAdic_comp 𝔭 ρO hρO_cont) χ m where
  toFun x := ⟨ContCohomology.explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
    (integralToDirectTwistHom p 𝔭 hp𝔭 ρO hρO_cont χ m)
    (continuous_integralToDirectTwistHom p 𝔭 hp𝔭 ρO hρO_cont χ m)
    (fun h v ↦ integralToDirectTwistHom_smul p 𝔭 hp𝔭 ρO hρO_cont χ m h v) x.val⟩
  map_add' x y := ModularTwistContH1.ext (map_add _ x.val y.val)
  map_smul' c := fun ⟨vx⟩ ↦ QuotientAddGroup.induction_on vx fun z ↦ ModularTwistContH1.ext <| by
    simp only [RingHom.id_apply]
    erw [IntegralDirectContH1.val_smul_mk, ContCohomology.explicitMap1_mk,
      ContCohomology.explicitMap1_mk, ModularTwistContH1.val_smul_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
    ext1
    simp only [ContCohomology.cocyclesMap1_apply,
      integralDirectScale, modularTwistScale, integralToDirectTwistHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    rfl

end IntegralToDirect

end AdicTwistsAndCohomology

/-! ### 3. Kolyvagin Derivative Classes and Rubin Annihilation over
$\mathcal{O}_{K_f, \mathfrak{p}}$ -/

section AdicKolyvaginDerivatives

/-- General quadratic Hecke Euler polynomial $P_\ell(X) = 1 - a_\ell X + b_\ell X^2 \in R[X]$. -/
@[expose] def integralHeckeEulerPoly (R : Type*) [CommRing R] (a_ℓ b_ℓ : R) : R[X] :=
  1 - Polynomial.C a_ℓ * Polynomial.X + Polynomial.C b_ℓ * Polynomial.X ^ 2

/-- Evaluation of `integralHeckeEulerPoly` at `1` equals `1 - a_ℓ + b_ℓ`. -/
@[scoped simp]
theorem eval_one_integralHeckeEulerPoly (R : Type*) [CommRing R] (a_ℓ b_ℓ : R) :
    (integralHeckeEulerPoly R a_ℓ b_ℓ).eval 1 = 1 - a_ℓ + b_ℓ := by
  simp [integralHeckeEulerPoly]

/-- Kolyvagin prime congruence: `a_ℓ - (1 + b_ℓ) ∈ (ϖ ^ M)` implies `P_ℓ(1) ∈ (ϖ ^ M)`. -/
theorem integralHeckeEulerPoly_eval_one_mem_span {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) {ϖ a_ℓ b_ℓ : 𝔭.adicCompletionIntegers K} {M : ℕ}
    (hcongr : a_ℓ - (1 + b_ℓ) ∈ Ideal.span {ϖ ^ M}) :
    (integralHeckeEulerPoly (𝔭.adicCompletionIntegers K) a_ℓ b_ℓ).eval 1 ∈ Ideal.span {ϖ ^ M} := by
  have heq : 1 - a_ℓ + b_ℓ = -(a_ℓ - (1 + b_ℓ)) := by ring
  rw [eval_one_integralHeckeEulerPoly, heq]
  exact neg_mem hcongr

/-- Compatibility of `integralHeckeEulerPoly` with `KatoSelmer.eulerFactorElem`. -/
theorem aeval_geomFrobElem_integralHeckeEulerPoly {R : Type*} [CommRing R]
    (a b : ℕ → R) (m ℓ : ℕ) (hcop : Nat.Coprime ℓ m) :
    Polynomial.aeval (KatoSelmer.geomFrobElem R m ℓ hcop)
        (integralHeckeEulerPoly R (a ℓ) (b ℓ)) =
      KatoSelmer.eulerFactorElem a b m ℓ hcop := by
  change _ = 1 - a ℓ • KatoSelmer.geomFrobElem R m ℓ hcop +
    b ℓ • KatoSelmer.geomFrobElem R m ℓ hcop ^ 2
  simp [integralHeckeEulerPoly, Algebra.smul_def]

/-- Squarefree Kolyvagin derivative class $\kappa_s := D_s \cdot c_s \in H$ over
`𝔭.adicCompletionIntegers K`. -/
@[expose] def adicIntegralKolyvaginClass {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) {Γ H : Type*} [CommMonoid Γ] [AddCommGroup H]
    [Module (MonoidAlgebra (𝔭.adicCompletionIntegers K) Γ) H]
    (γ : ℕ → Γ) (d : ℕ → ℕ) (c : Finset ℕ → H) (s : Finset ℕ) : H :=
  KatoSelmer.finsetKolyvaginDeriv (𝔭.adicCompletionIntegers K) γ d s • c s

/-- For the empty set of primes, `adicIntegralKolyvaginClass` returns the base class `x`. -/
@[scoped simp]
theorem adicIntegralKolyvaginClass_empty {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) {Γ H : Type*} [CommMonoid Γ] [AddCommGroup H]
    [Module (MonoidAlgebra (𝔭.adicCompletionIntegers K) Γ) H]
    (γ : ℕ → Γ) (d : ℕ → ℕ) (c : Finset ℕ → H) :
    adicIntegralKolyvaginClass 𝔭 γ d c ∅ = c ∅ := by
  simp [adicIntegralKolyvaginClass]

/-- **Multi-Prime Galois Invariance of Kolyvagin Derivative Classes Modulo $\varpi^M$ over
$\mathcal{O}_{K, \mathfrak{p}}$**. -/
theorem adicIntegralKolyvagin_galois_invariant_mod_pow {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (ϖ : 𝔭.adicCompletionIntegers K) (M : ℕ)
    {Γ H : Type*} [CommMonoid Γ] [AddCommGroup H]
    [Module (𝔭.adicCompletionIntegers K) H]
    [Module (MonoidAlgebra (𝔭.adicCompletionIntegers K) Γ) H]
    [IsScalarTower (𝔭.adicCompletionIntegers K) (MonoidAlgebra (𝔭.adicCompletionIntegers K) Γ) H]
    (γ : ℕ → Γ) (d : ℕ → ℕ) (a b : ℕ → 𝔭.adicCompletionIntegers K)
    (frobInv : Finset ℕ → ℕ → Γ) (c : Finset ℕ → H)
    (hγ : ∀ q, γ q ^ d q = 1)
    (hd : ∀ q, (d q : 𝔭.adicCompletionIntegers K) ∈ Ideal.span {ϖ ^ M})
    (hcongr : ∀ q, a q - (1 + b q) ∈ Ideal.span {ϖ ^ M})
    (hfrob : ∀ (t : Finset ℕ) (q : ℕ), q ∉ t → frobInv t q ∈ Submonoid.closure (γ '' (t : Set ℕ)))
    (hES : ∀ (t : Finset ℕ) (q : ℕ), q ∉ t →
      KatoSelmer.cyclicNormElem (𝔭.adicCompletionIntegers K) (γ q) (d q) • c (insert q t) =
        (Polynomial.aeval
          (MonoidAlgebra.single (frobInv t q) (1 : 𝔭.adicCompletionIntegers K))
          (integralHeckeEulerPoly (𝔭.adicCompletionIntegers K) (a q) (b q))) • c t)
    (s : Finset ℕ) {g : Γ} (hg : g ∈ Submonoid.closure (γ '' (s : Set ℕ))) :
    (MonoidAlgebra.single g (1 : 𝔭.adicCompletionIntegers K) - 1) •
        adicIntegralKolyvaginClass 𝔭 γ d c s ∈
      ((ϖ ^ M) • (⊤ : Submodule (𝔭.adicCompletionIntegers K) H)) :=
  KatoSelmer.kolyvaginDeriv_finset_inductive_invariance (ϖ ^ M) γ d
    (fun q ↦ integralHeckeEulerPoly (𝔭.adicCompletionIntegers K) (a q) (b q))
    frobInv c hγ hd (fun q ↦ integralHeckeEulerPoly_eval_one_mem_span 𝔭 (hcongr q))
    hfrob hES s hg

/-- **Finite-Level Rubin–Kolyvagin DVR Selmer Annihilation over
$\mathcal{O}_{K_f, \mathfrak{p}}$**. -/
theorem adicIntegers_finiteLevel_selmer_annihilated {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) {PrimeIdx : Type*} [DecidableEq PrimeIdx]
    {S_dual : Type*} [AddCommGroup S_dual] [Module (𝔭.adicCompletionIntegers K) S_dual]
    {H_global : Finset PrimeIdx → Type*}
    [∀ 𝔯, AddCommGroup (H_global 𝔯)] [∀ 𝔯, Module (𝔭.adicCompletionIntegers K) (H_global 𝔯)]
    (P : KatoSelmer.KolyvaginSelmerPairing (𝔭.adicCompletionIntegers K)
      PrimeIdx S_dual H_global) :
    (∀ s : S_dual, (P.reciprocity.ϖ ^ P.baseIndex) • s = 0) ∧
      (P.baseIndex = 0 → Subsingleton S_dual) :=
  ⟨fun s ↦ KatoSelmer.rubinFiniteLevelSelmer_annihilated P s,
    fun h0 ↦ KatoSelmer.rubinFiniteLevelSelmer_subsingleton_of_zero_index P h0⟩

end AdicKolyvaginDerivatives

/-! ### 4. Concrete $G_{\mathbb{Q}}$ Producers, Linear Independence, and Kolyvagin Sharpness -/

section GaloisProducersAndSharpness

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)

/-- Trivial `2`-dimensional integral $G_{\mathbb{Q}}$-representation over
`𝔭.adicCompletionIntegers K`. -/
@[expose] def trivRatIntegralGL2 :
    Field.absoluteGaloisGroup ℚ →* GL (Fin 2) (𝔭.adicCompletionIntegers K) :=
  1

/-- Continuity of the trivial integral `GL₂` representation `trivRatIntegralGL2`. -/
theorem continuous_trivRatIntegralGL2 :
    Continuous (fun σ ↦
      (trivRatIntegralGL2 K 𝔭 σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))) :=
  continuous_const

/-- Trivial `2`-dimensional rational $G_{\mathbb{Q}}$-representation over `𝔭.adicCompletion K`. -/
@[expose] def trivRatAdicGL2 : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) (𝔭.adicCompletion K) :=
  (integralGL2ToAdic K 𝔭).comp (trivRatIntegralGL2 K 𝔭)

/-- Continuity of the trivial adic `GL₂` representation `trivRatAdicGL2`. -/
theorem continuous_trivRatAdicGL2 :
    Continuous (fun σ ↦
      (trivRatAdicGL2 K 𝔭 σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))) :=
  continuous_integralGL2ToAdic_comp 𝔭 (trivRatIntegralGL2 K 𝔭) (continuous_trivRatIntegralGL2 K 𝔭)

/-- The trivial untwisted `G_ℚ`-action fixes every element of `IntegralDirectTwist`. -/
theorem trivIntegralDirectSmul_eq_self (g : Field.absoluteGaloisGroup ℚ)
    (v : IntegralDirectTwist p 𝔭 hp𝔭 (trivRatIntegralGL2 K 𝔭)
      (continuous_trivRatIntegralGL2 K 𝔭) 1 0) :
    g • v = v := by
  apply IntegralDirectTwist.ext
  rw [IntegralDirectTwist.val_smul]
  change padicCyclotomicIntScalar p 𝔭 hp𝔭 1 0 g •
    ((1 : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K)) *ᵥ v.val) = v.val
  simp [padicCyclotomicIntScalar]

/-- The trivial untwisted `G_ℚ`-action fixes every element of `ModularContragredientTwist`. -/
theorem trivModularTwistSmul_eq_self
    {ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) (𝔭.adicCompletion K)}
    {hρ_cont : Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K)))}
    (hρ1 : ∀ σ, ρ σ = 1) (g : Field.absoluteGaloisGroup ℚ)
    (v : PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont 1 0) :
    g • v = v := by
  apply PaperLib.Iwasawa.ModularContragredientTwist.ext
  rw [PaperLib.Iwasawa.ModularContragredientTwist.val_smul, hρ1 g]
  simp

/-- Continuous integral $1$-cocycle on `Field.absoluteGaloisGroup ℚ` along `i : Fin 2`. -/
@[expose] def ratCyclotomicIntegralDirectCocycle (i : Fin 2) :
    ContCohomology.Z1 (Field.absoluteGaloisGroup ℚ)
      (IntegralDirectTwist p 𝔭 hp𝔭 (trivRatIntegralGL2 K 𝔭)
        (continuous_trivRatIntegralGL2 K 𝔭) 1 0) := by
  let cFun : Field.absoluteGaloisGroup ℚ → IntegralDirectTwist p 𝔭 hp𝔭
      (trivRatIntegralGL2 K 𝔭) (continuous_trivRatIntegralGL2 K 𝔭) 1 0 := fun σ ↦
    ⟨Pi.single i (PaperLib.Iwasawa.padicIntToAdicCompletionIntegers p 𝔭 hp𝔭
      (Multiplicative.toAdd (ratCyclotomicZpChar p σ)))⟩
  refine ⟨cFun, ContCohomology.mem_Z1_iff.mpr
    ⟨continuous_induced_rng.mpr (continuous_pi fun r ↦ ?_), fun σ τ ↦ ?_⟩⟩
  · by_cases hri : r = i
    · subst hri
      have hcoord : (fun σ : Field.absoluteGaloisGroup ℚ ↦ (IntegralDirectTwist.val ∘ cFun) σ r) =
          fun σ ↦ PaperLib.Iwasawa.padicIntToAdicCompletionIntegers p 𝔭 hp𝔭
            (Multiplicative.toAdd (ratCyclotomicZpChar p σ)) :=
        funext fun _ ↦ Pi.single_eq_same r _
      exact hcoord ▸ (continuous_padicIntHom_adicIntegers p 𝔭 hp𝔭 _).comp
        (continuous_toAdd.comp (ratCyclotomicZpChar p).continuous)
    · have hcoord : (fun σ : Field.absoluteGaloisGroup ℚ ↦ (IntegralDirectTwist.val ∘ cFun) σ r) =
          fun _ ↦ 0 := funext fun _ ↦ Pi.single_eq_of_ne hri _
      exact hcoord ▸ continuous_const
  · rw [trivIntegralDirectSmul_eq_self p K 𝔭 hp𝔭 σ (cFun τ)]
    apply IntegralDirectTwist.ext
    funext r
    simp only [cFun, IntegralDirectTwist.val_add, Pi.add_apply, map_mul, toAdd_mul]
    by_cases hri : r = i
    · subst hri
      simpa only [Pi.single_eq_same, map_add] using add_comm _ _
    · simp [Pi.single_eq_of_ne hri]

/-- Rational cyclotomic integral cohomology producer in `IntegralDirectContH1` along `i : Fin 2`. -/
@[expose] def ratCyclotomicIntegralDirectH1 (i : Fin 2) :
    IntegralDirectContH1 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup ℚ)
      (trivRatIntegralGL2 K 𝔭) (continuous_trivRatIntegralGL2 K 𝔭) 1 0 :=
  ⟨(ratCyclotomicIntegralDirectCocycle p K 𝔭 hp𝔭 i : ContCohomology.H1 _ _)⟩

/-- Continuous contragredient $1$-cocycle on `Field.absoluteGaloisGroup ℚ` along `i : Fin 2`. -/
@[expose] def ratCyclotomicModularTwistCocycle
    (ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) (𝔭.adicCompletion K))
    (hρ_cont : Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
    (hρ1 : ∀ σ, ρ σ = 1) (i : Fin 2) :
    ContCohomology.Z1 (Field.absoluteGaloisGroup ℚ)
      (PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont 1 0) := by
  let cFun : Field.absoluteGaloisGroup ℚ →
      PaperLib.Iwasawa.ModularContragredientTwist p 𝔭 hp𝔭 ρ hρ_cont 1 0 := fun σ ↦
    ⟨Pi.single i ((PaperLib.Iwasawa.padicIntToAdicCompletionIntegers p 𝔭 hp𝔭
      (Multiplicative.toAdd (ratCyclotomicZpChar p σ)) :
        𝔭.adicCompletionIntegers K) : 𝔭.adicCompletion K)⟩
  refine ⟨cFun, ContCohomology.mem_Z1_iff.mpr
    ⟨continuous_induced_rng.mpr (continuous_pi fun r ↦ ?_), fun σ τ ↦ ?_⟩⟩
  · by_cases hri : r = i
    · subst hri
      have hcoord : (fun σ ↦ (PaperLib.Iwasawa.ModularContragredientTwist.val ∘ cFun) σ r) = fun σ ↦
          ((PaperLib.Iwasawa.padicIntToAdicCompletionIntegers p 𝔭 hp𝔭
            (Multiplicative.toAdd (ratCyclotomicZpChar p σ)) :
              𝔭.adicCompletionIntegers K) : 𝔭.adicCompletion K) :=
        funext fun _ ↦ Pi.single_eq_same r _
      exact hcoord ▸ continuous_subtype_val.comp
        ((continuous_padicIntHom_adicIntegers p 𝔭 hp𝔭 _).comp
          (continuous_toAdd.comp (ratCyclotomicZpChar p).continuous))
    · have hcoord :
          (fun σ ↦ (PaperLib.Iwasawa.ModularContragredientTwist.val ∘ cFun) σ r) = fun _ ↦ 0 :=
        funext fun _ ↦ Pi.single_eq_of_ne hri _
      exact hcoord ▸ continuous_const
  · rw [trivModularTwistSmul_eq_self p K 𝔭 hp𝔭 hρ1 σ (cFun τ)]
    apply PaperLib.Iwasawa.ModularContragredientTwist.ext
    funext r
    simp only [cFun, PaperLib.Iwasawa.ModularContragredientTwist.val_add, Pi.add_apply,
      map_mul, toAdd_mul]
    by_cases hri : r = i
    · subst hri
      simpa only [Pi.single_eq_same, map_add, AddMemClass.coe_add] using add_comm _ _
    · simp [Pi.single_eq_of_ne hri]

/-- Rational cyclotomic cohomology producer in `ModularTwistContH1` along `i : Fin 2`. -/
@[expose] def ratCyclotomicModularTwistH1
    (ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) (𝔭.adicCompletion K))
    (hρ_cont : Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
    (hρ1 : ∀ σ, ρ σ = 1) (i : Fin 2) :
    ModularTwistContH1 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup ℚ) ρ hρ_cont 1 0 :=
  ⟨(ratCyclotomicModularTwistCocycle p K 𝔭 hp𝔭 ρ hρ_cont hρ1 i : ContCohomology.H1 _ _)⟩

/-- **Unconditional $K_{\mathfrak{p}}$-Linear Independence of `ratCyclotomicModularTwistH1`**. -/
theorem linearIndependent_ratCyclotomicModularTwistH1
    (ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) (𝔭.adicCompletion K))
    (hρ_cont : Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))))
    (hρ1 : ∀ σ, ρ σ = 1) :
    LinearIndependent (𝔭.adicCompletion K)
      ![ratCyclotomicModularTwistH1 p K 𝔭 hp𝔭 ρ hρ_cont hρ1 0,
        ratCyclotomicModularTwistH1 p K 𝔭 hp𝔭 ρ hρ_cont hρ1 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  obtain ⟨σ₁, hσ₁⟩ := surjective_ratCyclotomicZpChar p (Multiplicative.ofAdd (1 : ℤ_[p]))
  have hval0 : ModularTwistContH1.val
      (g 0 • ratCyclotomicModularTwistH1 p K 𝔭 hp𝔭 ρ hρ_cont hρ1 0 +
        g 1 • ratCyclotomicModularTwistH1 p K 𝔭 hp𝔭 ρ hρ_cont hρ1 1) = 0 := by
    rw [hg, ModularTwistContH1.val_zero]
  rw [ModularTwistContH1.val_add] at hval0
  dsimp only [ratCyclotomicModularTwistH1] at hval0
  rw [ModularTwistContH1.val_smul_mk, ModularTwistContH1.val_smul_mk, ← QuotientAddGroup.mk_add,
    ContCohomology.H1pi_eq_zero_iff,
    ContCohomology.B1_eq_bot_of_smul_eq_self (trivModularTwistSmul_eq_self p K 𝔭 hp𝔭 hρ1),
    AddSubgroup.mem_bot] at hval0
  have hfun := congrFun hval0 σ₁
  simp only [AddSubgroup.coe_add, Pi.add_apply, Pi.zero_apply,
    ContCohomology.cocyclesMap1_apply, modularTwistScale, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk] at hfun
  have h1val : ((PaperLib.Iwasawa.padicIntToAdicCompletionIntegers p 𝔭 hp𝔭
      (Multiplicative.toAdd (ratCyclotomicZpChar p σ₁)) :
        𝔭.adicCompletionIntegers K) : 𝔭.adicCompletion K) = 1 := by
    rw [hσ₁, toAdd_ofAdd, map_one, OneMemClass.coe_one]
  intro r
  have heval_r := congrArg (fun x ↦ x.val r) hfun
  dsimp only [ratCyclotomicModularTwistCocycle] at heval_r
  erw [h1val] at heval_r
  simp only [PaperLib.Iwasawa.ModularContragredientTwist.val_add,
    PaperLib.Iwasawa.ModularContragredientTwist.val_zero, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply,
    smul_eq_mul] at heval_r
  fin_cases r
  · simpa using heval_r
  · simpa using heval_r

/-- **Unconditional $\mathcal{O}_{K, \mathfrak{p}}$-Linear Independence of
`ratCyclotomicIntegralDirectH1`**. -/
theorem linearIndependent_ratCyclotomicIntegralDirectH1 :
    LinearIndependent (𝔭.adicCompletionIntegers K)
      ![ratCyclotomicIntegralDirectH1 p K 𝔭 hp𝔭 0,
        ratCyclotomicIntegralDirectH1 p K 𝔭 hp𝔭 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  obtain ⟨σ₁, hσ₁⟩ := surjective_ratCyclotomicZpChar p (Multiplicative.ofAdd (1 : ℤ_[p]))
  have hval0 : IntegralDirectContH1.val
      (g 0 • ratCyclotomicIntegralDirectH1 p K 𝔭 hp𝔭 0 +
        g 1 • ratCyclotomicIntegralDirectH1 p K 𝔭 hp𝔭 1) = 0 := by
    rw [hg, IntegralDirectContH1.val_zero]
  rw [IntegralDirectContH1.val_add] at hval0
  dsimp only [ratCyclotomicIntegralDirectH1] at hval0
  rw [IntegralDirectContH1.val_smul_mk, IntegralDirectContH1.val_smul_mk, ← QuotientAddGroup.mk_add,
    ContCohomology.H1pi_eq_zero_iff,
    ContCohomology.B1_eq_bot_of_smul_eq_self (trivIntegralDirectSmul_eq_self p K 𝔭 hp𝔭),
    AddSubgroup.mem_bot] at hval0
  have hfun := congrFun hval0 σ₁
  simp only [AddSubgroup.coe_add, Pi.add_apply, Pi.zero_apply,
    ContCohomology.cocyclesMap1_apply, integralDirectScale, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk] at hfun
  have h1val : PaperLib.Iwasawa.padicIntToAdicCompletionIntegers p 𝔭 hp𝔭
      (Multiplicative.toAdd (ratCyclotomicZpChar p σ₁)) = 1 := by
    rw [hσ₁, toAdd_ofAdd, map_one]
  intro r
  have heval_r := congrArg (fun x ↦ x.val r) hfun
  dsimp only [ratCyclotomicIntegralDirectCocycle] at heval_r
  erw [h1val] at heval_r
  simp only [IntegralDirectTwist.val_add, IntegralDirectTwist.val_smul_int,
    IntegralDirectTwist.val_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at heval_r
  fin_cases r
  · simpa using heval_r
  · simpa using heval_r

/-- **Sharpness of the Kolyvagin Prime Congruence (`P_ℓ(1) ∈ (ϖ^M)`)**: when `P_ℓ(1)` is a unit in
`𝔭.adicCompletionIntegers K`, `([γ_ℓ] - 1) • (D_{𝔯 ℓ} • c_{𝔯 ℓ})` is strictly non-zero modulo
`ϖ ^ M` whenever `[D_𝔯 • c_𝔯] ≠ 0`. -/
theorem adicKolyvagin_non_invariant_of_isUnit_eval_one
    {ϖ : 𝔭.adicCompletionIntegers K} {M : ℕ}
    {Γ H : Type*} [CommMonoid Γ] [AddCommGroup H]
    [Module (𝔭.adicCompletionIntegers K) H]
    [Module (MonoidAlgebra (𝔭.adicCompletionIntegers K) Γ) H]
    [IsScalarTower (𝔭.adicCompletionIntegers K) (MonoidAlgebra (𝔭.adicCompletionIntegers K) Γ) H]
    (𝔯 : List (Γ × ℕ)) {γ_ℓ frobInv : Γ} {d_ℓ : ℕ}
    (hγ : γ_ℓ ^ d_ℓ = 1)
    (hd : (d_ℓ : 𝔭.adicCompletionIntegers K) ∈ Ideal.span {ϖ ^ M})
    {a_ℓ b_ℓ : 𝔭.adicCompletionIntegers K}
    (hunit : IsUnit ((integralHeckeEulerPoly (𝔭.adicCompletionIntegers K) a_ℓ b_ℓ).eval 1))
    {c_𝔯 c_𝔯ℓ : H}
    (hES : KatoSelmer.cyclicNormElem (𝔭.adicCompletionIntegers K) γ_ℓ d_ℓ • c_𝔯ℓ =
      (Polynomial.aeval (MonoidAlgebra.single frobInv (1 : 𝔭.adicCompletionIntegers K))
        (integralHeckeEulerPoly (𝔭.adicCompletionIntegers K) a_ℓ b_ℓ)) • c_𝔯)
    (hFrob : (MonoidAlgebra.single frobInv (1 : 𝔭.adicCompletionIntegers K) - 1) •
      (KatoSelmer.multiPrimeKolyvaginDeriv (𝔭.adicCompletionIntegers K) 𝔯 • c_𝔯) ∈
        ((ϖ ^ M) • (⊤ : Submodule (𝔭.adicCompletionIntegers K) H)))
    (hne : Submodule.Quotient.mk
      (p := ((ϖ ^ M) • (⊤ : Submodule (𝔭.adicCompletionIntegers K) H)))
      (KatoSelmer.multiPrimeKolyvaginDeriv (𝔭.adicCompletionIntegers K) 𝔯 • c_𝔯) ≠ 0) :
    Submodule.Quotient.mk
      (p := ((ϖ ^ M) • (⊤ : Submodule (𝔭.adicCompletionIntegers K) H)))
      ((MonoidAlgebra.single γ_ℓ (1 : 𝔭.adicCompletionIntegers K) - 1) •
        (KatoSelmer.multiPrimeKolyvaginDeriv (𝔭.adicCompletionIntegers K)
          (𝔯 ++ [(γ_ℓ, d_ℓ)]) • c_𝔯ℓ)) ≠ 0 := by
  rw [KatoSelmer.kolyvaginDeriv_quotient_eq_neg_eval_one (ϖ ^ M) 𝔯 hγ hd _ hES hFrob]
  intro h0
  rcases hunit with ⟨u, hu⟩
  rw [← hu] at h0
  have hsmul := congrArg ((-u⁻¹.val) • ·) h0
  rw [smul_smul, neg_mul_neg, Units.inv_mul, one_smul, smul_zero] at hsmul
  exact hne hsmul

end GaloisProducersAndSharpness

/-- Canonical height-one prime ideal of `𝓞 ℚ` lying over `3`. -/
@[expose] def ratPrimeAtThree : HeightOneSpectrum (𝓞 ℚ) :=
  (PaperLib.Iwasawa.exists_heightOneSpectrum_above_prime (L := ℚ) Nat.prime_three).choose

/-- The rational prime `3` belongs to the ideal of `ratPrimeAtThree`. -/
theorem mem_ratPrimeAtThree : (3 : 𝓞 ℚ) ∈ ratPrimeAtThree.asIdeal :=
  (PaperLib.Iwasawa.exists_heightOneSpectrum_above_prime (L := ℚ) Nat.prime_three).choose_spec

/-- First closed `0`-binder ground producer for `IntegralDirectTwist` (`e_0` at `p = 3`). -/
@[expose] def ratIntegralDirectTwistFirst :
    @IntegralDirectTwist 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree
      (Field.absoluteGaloisGroup ℚ) _ _ (trivRatIntegralGL2 ℚ ratPrimeAtThree)
      (continuous_trivRatIntegralGL2 ℚ ratPrimeAtThree) 1 1 := ⟨![1, 0]⟩

/-- Second closed `0`-binder ground producer for `IntegralDirectTwist` (`e_1` at `p = 3`). -/
@[expose] def ratIntegralDirectTwistSecond :
    @IntegralDirectTwist 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree
      (Field.absoluteGaloisGroup ℚ) _ _ (trivRatIntegralGL2 ℚ ratPrimeAtThree)
      (continuous_trivRatIntegralGL2 ℚ ratPrimeAtThree) 1 1 := ⟨![0, 1]⟩

/-- First closed `0`-binder ground producer for `AdicTateTwist` (`1` over `ℚ` at `p = 3`). -/
@[expose] def ratAdicTateTwistUnit :
    @AdicTateTwist 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree
      (Field.absoluteGaloisGroup ℚ) _ _ 1 1 := ⟨1⟩

/-- Second closed `0`-binder ground producer for `AdicTateTwist` (`3` over `ℚ` at `p = 3`). -/
@[expose] def ratAdicTateTwistPrime :
    @AdicTateTwist 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree
      (Field.absoluteGaloisGroup ℚ) _ _ 1 1 := ⟨3⟩

/-- First closed `0`-binder ground producer for `IntegralDirectContH1` (`c_{𝒪, 0}` at `p = 3`). -/
@[expose] def ratIntegralDirectContH1First :
    @IntegralDirectContH1 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree
      (Field.absoluteGaloisGroup ℚ) _ _ (trivRatIntegralGL2 ℚ ratPrimeAtThree)
      (continuous_trivRatIntegralGL2 ℚ ratPrimeAtThree) 1 0 :=
  @ratCyclotomicIntegralDirectH1 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree 0

/-- Second closed `0`-binder ground producer for `IntegralDirectContH1` (`c_{𝒪, 1}` at `p = 3`). -/
@[expose] def ratIntegralDirectContH1Second :
    @IntegralDirectContH1 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree
      (Field.absoluteGaloisGroup ℚ) _ _ (trivRatIntegralGL2 ℚ ratPrimeAtThree)
      (continuous_trivRatIntegralGL2 ℚ ratPrimeAtThree) 1 0 :=
  @ratCyclotomicIntegralDirectH1 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree 1

/-- First closed `0`-binder ground producer for `ModularTwistContH1` (`c_{ℚ, 0}` at `p = 3`). -/
@[expose] def ratModularTwistContH1First :
    @ModularTwistContH1 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree
      (Field.absoluteGaloisGroup ℚ) _ _ (trivRatAdicGL2 ℚ ratPrimeAtThree)
      (continuous_trivRatAdicGL2 ℚ ratPrimeAtThree) 1 0 :=
  @ratCyclotomicModularTwistH1 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree
    (trivRatAdicGL2 ℚ ratPrimeAtThree) (continuous_trivRatAdicGL2 ℚ ratPrimeAtThree)
    (fun _ ↦ by simp [trivRatAdicGL2, trivRatIntegralGL2]) 0

/-- Second closed `0`-binder ground producer for `ModularTwistContH1` (`c_{ℚ, 1}` at `p = 3`). -/
@[expose] def ratModularTwistContH1Second :
    @ModularTwistContH1 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree
      (Field.absoluteGaloisGroup ℚ) _ _ (trivRatAdicGL2 ℚ ratPrimeAtThree)
      (continuous_trivRatAdicGL2 ℚ ratPrimeAtThree) 1 0 :=
  @ratCyclotomicModularTwistH1 3 ⟨Nat.prime_three⟩ ℚ _ _ ratPrimeAtThree mem_ratPrimeAtThree
    (trivRatAdicGL2 ℚ ratPrimeAtThree) (continuous_trivRatAdicGL2 ℚ ratPrimeAtThree)
    (fun _ ↦ by simp [trivRatAdicGL2, trivRatIntegralGL2]) 1
end PaperLib.NumberTheory.Iwasawa.BeilinsonZeta
end
