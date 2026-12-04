module

public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.BrauerTorsionKernel
public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.CoprimeGaloisDescent
public import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.BaseChangeMilnor


import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.Tactic.Abel
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Kummer
import TauCeti.NumberTheory.LocalField.Unramified.ZHat
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RepresentationTheory.Homological.ContCohomology.DeltaNaturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import TauCeti.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
import TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Extension

/-!
# Principal-$S$-Class Kummer–Brauer $H^2$ Injection and Cyclotomic Higher-Twist Vanishing

Building on `BaseChangeMilnor`, `BrauerTorsionKernel`, and `CoprimeGaloisDescent`, this module
establishes:
1. **Principal-$S$-class Kummer–Brauer degree-two injection**: valuation criterion for $(\ell^n)$-th
   roots over finite Galois layers in $F_S$, unit realization of prescribed valuations outside $S$
   when $\mathrm{Cl}_S(F) = 1$, injectivity of `h2ModPowOneToUnramifiedKummer` into
   `unramifiedOutsideH2Kummer F S (ℓ ^ n)` (`h2ModPowOneToUnramifiedKummer_eq_zero_iff`), the
   Hasse–Brauer–Noether bound `Nat.card ≤ (ℓ ^ n) ^ (S.card - 1)` for odd $\ell \neq 2$,
   Bombieri–Gubler finite-$S$ enlargement finiteness, and single-place weight-$1$ vanishing.
2. **Unconditional all-weight higher-twist $H^2$ vanishing**: `Subsingleton` and `Finite` of
   `H2 (sRamifiedGaloisGroup E (primesAboveSet E ℓ)) (PadicTateTwist χ i)` across all
   $i \in \mathbb{Z}$ for odd $\ell \neq 2$ and cyclotomic PID fields $E / \mathbb{Q}$
   (`CyclotomicField 3 ℚ`, `CyclotomicField 5 ℚ`), descending via coprime restriction to
   $\mathbb{Q}$ across all $i \in \mathbb{Z}$ at $\ell = 3$ and $\ell = 5$.

## Main declarations

* `pow_mem_unramifiedOutsideMaximalField_of_finiteGalois`,
  `exists_unit_valuationOfNeZero_eq_of_subsingleton_sClassGroup`, `h2ModPowOneToUnramifiedKummer`,
  `h2ModPowOneToUnramifiedKummer_injective`, `h2ModPowOneToUnramifiedKummer_eq_zero_iff`,
  `exists_finset_superset_finite_h2_modPowOne`,
  `finite_and_card_le_h2_modPowOne_of_subsingleton_sClassGroup`,
  `subsingleton_h2_padicTateTwist_one_of_card_le_one`,
  `subsingleton_h2_padicTateTwist_of_cyclotomic_pid`,
  `subsingleton_and_finite_h2_padicTateTwist_cyclotomic_three`,
  `subsingleton_and_finite_h2_padicTateTwist_cyclotomic_five`,
  `subsingleton_and_finite_h2_padicTateTwist_rat_three`,
  `subsingleton_and_finite_h2_padicTateTwist_rat_five`.

## Source correspondence

Companion TeX outline: `KummerBrauerDescent.tex` (`\label{sec:es_kummer_brauer_descent}`).

## References

* J. Tate, *Invent. Math.* **36** (1976), 257–274. C. Soulé, *Invent. Math.* **55** (1979),
  251–295. L. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., 1997, Ch. 11. J. Neukirch,
  A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., 2008, Ch. VIII, §3 & Ch. X, §3.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity
open scoped NumberField Topology nonZeroDivisors Pointwise

namespace PaperLib.NumberTheory.Iwasawa.EtaleSelmer

/-- Scoped `Fact (Nat.Prime 5)` instance for concrete $5$-adic arithmetic evaluations. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

universe u

/-! ### 1. Principal-$S$-Class Kummer–Brauer Degree-Two Injection -/

section PrincipalSClassBrauerInjection

/-- **Valuation Criterion for $(\ell^n)$-th Roots over Finite Unramified Subextensions**:
if `K / F` is finite Galois and unramified outside `S` (`primesAboveSet F ℓ ⊆ S`), and `b : Kˣ`
has valuation divisible by `ℓ ^ n` at every prime `w` of `𝓞 K` with `w.under (𝓞 F) ∉ S`, then
every `(ℓ^n)`-th root `β ∈ AlgebraicClosure F` of `b` lies in `maximalUnramifiedField F S`.
-/
theorem pow_mem_unramifiedOutsideMaximalField_of_finiteGalois
    {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S)
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] [NumberField K]
    [IsGalois F K]
    (hurK : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal)
    (n : ℕ) {b : Kˣ}
    (hb : ∀ w : HeightOneSpectrum (𝓞 K),
      w.under (𝓞 F) ∉ S → ((ℓ ^ n : ℕ) : ℤ) ∣ (w.valuationOfNeZero b).toAdd)
    {β : AlgebraicClosure F} (hβ : β ^ (ℓ ^ n) = ((b : K) : AlgebraicClosure F)) :
    β ∈ maximalUnramifiedField F S := by
  have hInst1 : Algebra.IsIntegral (𝓞 F) (𝓞 K) := Algebra.IsIntegral.tower_top ℤ
  have hK_le : K ≤ maximalUnramifiedField F S := by
    rw [unramifiedOutsideMaximalField_eq_sSup]
    exact le_sSup ⟨inferInstance, inferInstance, hurK⟩
  let ι : K →ₐ[F] maximalUnramifiedField F S := IntermediateField.inclusion hK_le
  let eAlg := baseChangeAlgClosureEquiv ι
  let eMax := baseChangeMaximalFieldEquiv ι
  let S_K := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K) S
  have hSKℓ : primesAboveSet K ℓ ⊆ S_K := by
    rw [← primesAbove_primesAboveSet (F := F) K ℓ]
    exact HeightOneSpectrum.primesAbove_mono (𝓞 F) (𝓞 K) hSℓ
  have hb_K : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S_K →
      ((ℓ ^ n : ℕ) : ℤ) ∣ (w.valuationOfNeZero b).toAdd := fun w hw ↦
    hb w (mt (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 K) S w).mpr hw)
  let β_K : AlgebraicClosure K := eAlg.symm β
  have hβ_K_pow : β_K ^ (ℓ ^ n) = algebraMap K (AlgebraicClosure K) (b : K) := by
    apply eAlg.injective
    rw [map_pow, eAlg.apply_symm_apply, hβ, baseChangeAlgClosureEquiv_algebraMap]
    rfl
  have hβ_mem_K : β_K ∈ maximalUnramifiedField K S_K :=
    selmer_root_mem_unramifiedOutsideMaximalField hSKℓ n hb_K hβ_K_pow
  have hcoe := baseChangeMaximalFieldEquiv_coe ι ⟨β_K, hβ_mem_K⟩
  dsimp [β_K] at hcoe
  rw [eAlg.apply_symm_apply] at hcoe
  rw [← hcoe]
  exact (eMax ⟨β_K, hβ_mem_K⟩).2

private lemma withZero_log_coe_eq_toAdd (m : Multiplicative ℤ) :
    WithZero.log (m : WithZero (Multiplicative ℤ)) = m.toAdd := by
  rw [← ofAdd_toAdd m]
  exact WithZero.log_exp m.toAdd

/-- **Principal-$S$-Class Unit Realization of Prescribed Valuations Outside $S$**:
when `Subsingleton (ClassGroup (S.integer F))`, any finitely supported integer exponent family `e`
supported on a finite set `T` disjoint from `S` is realized outside `S` as
`(v.valuationOfNeZero a).toAdd` for some global unit `a : Fˣ`. -/
theorem exists_unit_valuationOfNeZero_eq_of_subsingleton_sClassGroup
    {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} [Subsingleton (ClassGroup (S.integer F))]
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (e : HeightOneSpectrum (𝓞 F) → ℤ) (heT : ∀ v, v ∉ T → e v = 0) :
    ∃ a : Fˣ, ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      (v.valuationOfNeZero a).toAdd = e v := by
  classical
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := ∏ w ∈ T, w.unitOfPrime F ^ (-e w)
  have hker_mem : ClassGroup.mk F I ∈ (ClassGroup.extendedHom (𝓞 F) (S.integer F)).ker :=
    MonoidHom.mem_ker.mpr (Subsingleton.elim _ 1)
  rw [ker_integer_extendedHom F S] at hker_mem
  have himg : HeightOneSpectrum.classGroupMk '' S =
      (ClassGroup.mk F) '' ((fun w : HeightOneSpectrum (𝓞 F) ↦ w.unitOfPrime F) '' S) := by
    rw [Set.image_image]
    congr 1
    funext w
    rw [w.classGroupMk_eq_mk F]
    exact congrArg _ (Units.ext (w.coe_unitOfPrime F)).symm
  rw [himg, ← MonoidHom.map_closure] at hker_mem
  obtain ⟨J, hJ_mem, hJ_eq⟩ := hker_mem
  have hmk1 : ClassGroup.mk F (I * J⁻¹) = 1 := by
    rw [map_mul, map_inv, hJ_eq, mul_inv_cancel]
  obtain ⟨a, ha_sub⟩ := @Submodule.IsPrincipal.principal _ _ _ _ _ _
    (ClassGroup.mk_eq_one_iff.mp hmk1)
  have ha : ((I * J⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ a := by
    apply Subtype.coe_injective
    simp only [FractionalIdeal.val_eq_coe, ha_sub, FractionalIdeal.coeToSubmodule_spanSingleton]
  have ha_ne : a ≠ 0 := fun ha0 ↦ Units.ne_zero (I * J⁻¹) (by
    rw [ha, ha0, map_zero])
  let au : Fˣ := Units.mk0 a ha_ne
  have hau : (toPrincipalIdeal (𝓞 F) F au : FractionalIdeal (𝓞 F)⁰ F) =
      ((I * J⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [coe_toPrincipalIdeal, Units.val_mk0, ha]
  have hcount_J : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
    intro v hvS
    have hJ_cl : J ∈ Subgroup.closure ((fun w : HeightOneSpectrum (𝓞 F) ↦ w.unitOfPrime F) '' S) :=
      hJ_mem
    refine Subgroup.closure_induction
      (p := fun (K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) _ ↦
        FractionalIdeal.count F v (K : FractionalIdeal (𝓞 F)⁰ F) = 0)
      (fun K hK ↦ ?_) ?_ (fun K₁ K₂ _ _ h₁ h₂ ↦ ?_) (fun K _ hK ↦ ?_) hJ_cl
    · obtain ⟨w, hwS, rfl⟩ := hK
      have hvw : v ≠ w := fun hEq ↦ hvS (hEq ▸ hwS)
      rw [w.coe_unitOfPrime F, FractionalIdeal.count_coeIdeal F v w.ne_bot]
      have hcnt : (Associates.mk v.asIdeal).count (Associates.mk w.asIdeal).factors = 0 :=
        Associates.count_eq_zero_of_ne v.associates_irreducible w.associates_irreducible
          (by
            rw [ne_eq, Associates.mk_eq_mk_iff_associated, associated_iff_eq]
            exact mt HeightOneSpectrum.ext hvw)
      exact Nat.cast_eq_zero.mpr hcnt
    · rw [Units.val_one, FractionalIdeal.count_one]
    · rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero K₁) (Units.ne_zero K₂),
        h₁, h₂, add_zero]
    · rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hK, neg_zero]
  have hcount_prod : ∀ (U : Finset (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F)),
      FractionalIdeal.count F v
        (((∏ w ∈ U, w.unitOfPrime F ^ (-e w) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F)) =
      if v ∈ U then -e v else 0 := by
    intro U v
    induction U using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Units.val_one, FractionalIdeal.count_one]
      simp
    | insert w₀ U' hw₀ ih =>
      rw [Finset.prod_insert hw₀, Units.val_mul,
        FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _), ih,
        Units.val_zpow_eq_zpow_val, FractionalIdeal.count_zpow, w₀.coe_unitOfPrime F,
        FractionalIdeal.count_coeIdeal F v w₀.ne_bot]
      by_cases hvw : v = w₀
      · subst hvw
        rw [Associates.count_self v.associates_irreducible, Nat.cast_one, mul_one]
        simp [hw₀]
      · have hcnt : (Associates.mk v.asIdeal).count (Associates.mk w₀.asIdeal).factors = 0 :=
          Associates.count_eq_zero_of_ne v.associates_irreducible w₀.associates_irreducible
            (by
              rw [ne_eq, Associates.mk_eq_mk_iff_associated, associated_iff_eq]
              exact mt HeightOneSpectrum.ext hvw)
        rw [hcnt, Nat.cast_zero, mul_zero, zero_add]
        simp [hvw]
  refine ⟨au, fun v hvS ↦ ?_⟩
  have hcnt_a :
      FractionalIdeal.count F v (toPrincipalIdeal (𝓞 F) F au : FractionalIdeal (𝓞 F)⁰ F) =
        -e v := by
    rw [hau, Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero I) (Units.ne_zero J⁻¹),
      Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hcount_J v hvS, neg_zero, add_zero,
      hcount_prod T v]
    by_cases hvT : v ∈ T
    · simp [hvT]
    · simp [hvT, heT v hvT]
  rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation F v au,
    ← v.valuationOfNeZero_eq au, withZero_log_coe_eq_toAdd, neg_inj] at hcnt_a
  exact hcnt_a

private theorem explicitMap2_explicitMap2_of_comp_eq
    {G₁ M₁ G₂ M₂ G₃ M₃ G₂' M₂' : Type*}
    [Monoid G₁] [TopologicalSpace G₁] [ContinuousMul G₁]
    [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
      [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁]
    [Monoid G₂] [TopologicalSpace G₂] [ContinuousMul G₂]
    [AddCommGroup M₂] [TopologicalSpace M₂] [IsTopologicalAddGroup M₂]
      [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    [Monoid G₃] [TopologicalSpace G₃] [ContinuousMul G₃]
    [AddCommGroup M₃] [TopologicalSpace M₃] [IsTopologicalAddGroup M₃]
      [DistribMulAction G₃ M₃] [ContinuousSMul G₃ M₃]
    [Monoid G₂'] [TopologicalSpace G₂'] [ContinuousMul G₂']
    [AddCommGroup M₂'] [TopologicalSpace M₂'] [IsTopologicalAddGroup M₂']
      [DistribMulAction G₂' M₂'] [ContinuousSMul G₂' M₂']
    (φ₁ : G₂ →ₜ* G₁) (f₁ : M₁ →+ M₂) (hf₁ : Continuous f₁) (heq₁ : ∀ g m, f₁ (φ₁ g • m) = g • f₁ m)
    (φ₂ : G₃ →ₜ* G₂) (f₂ : M₂ →+ M₃) (hf₂ : Continuous f₂) (heq₂ : ∀ g m, f₂ (φ₂ g • m) = g • f₂ m)
    (ψ₁ : G₂' →ₜ* G₁) (g₁ : M₁ →+ M₂') (hg₁ : Continuous g₁)
    (hgeq₁ : ∀ g m, g₁ (ψ₁ g • m) = g • g₁ m)
    (ψ₂ : G₃ →ₜ* G₂') (g₂ : M₂' →+ M₃) (hg₂ : Continuous g₂)
    (hgeq₂ : ∀ g m, g₂ (ψ₂ g • m) = g • g₂ m)
    (hφ : φ₁.comp φ₂ = ψ₁.comp ψ₂) (hf : f₂.comp f₁ = g₂.comp g₁) (x : H2 G₁ M₁) :
    explicitMap2 G₂ M₂ G₃ M₃ φ₂ f₂ hf₂ heq₂ (explicitMap2 G₁ M₁ G₂ M₂ φ₁ f₁ hf₁ heq₁ x) =
      explicitMap2 G₂' M₂' G₃ M₃ ψ₂ g₂ hg₂ hgeq₂
        (explicitMap2 G₁ M₁ G₂' M₂' ψ₁ g₁ hg₁ hgeq₁ x) :=
  DFunLike.congr_fun
    ((explicitMap2_comp G₁ M₁ G₂ M₂ φ₁ f₁ hf₁ heq₁ G₃ M₃ φ₂ f₂ hf₂ heq₂).symm.trans
      ((explicitMap2_congr_of_eq G₁ M₁ G₃ M₃ (φ₁.comp φ₂) (ψ₁.comp ψ₂)
        (f₂.comp f₁) (g₂.comp g₁) hφ hf).trans
        (explicitMap2_comp G₁ M₁ G₂' M₂' ψ₁ g₁ hg₁ hgeq₁ G₃ M₃ ψ₂ g₂ hg₂ hgeq₂))) x

private lemma explicitMap2_explicitCoeff2_eq
    {G₁ M₁ N₁ G₂ M₂ N₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [ContinuousMul G₁]
    [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
      [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁]
    [AddCommGroup N₁] [TopologicalSpace N₁] [IsTopologicalAddGroup N₁]
      [DistribMulAction G₁ N₁] [ContinuousSMul G₁ N₁]
    [Group G₂] [TopologicalSpace G₂] [ContinuousMul G₂]
    [AddCommGroup M₂] [TopologicalSpace M₂] [IsTopologicalAddGroup M₂]
      [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    [AddCommGroup N₂] [TopologicalSpace N₂] [IsTopologicalAddGroup N₂]
      [DistribMulAction G₂ N₂] [ContinuousSMul G₂ N₂]
    (i₁ : M₁ →+[G₁] N₁) (hi₁ : Continuous i₁) (i₂ : M₂ →+[G₂] N₂) (hi₂ : Continuous i₂)
    (φ : G₂ →ₜ* G₁) (fM : M₁ →+ M₂) (hfM : Continuous fM) (heqM : ∀ g x, fM (φ g • x) = g • fM x)
    (fN : N₁ →+ N₂) (hfN : Continuous fN) (heqN : ∀ g x, fN (φ g • x) = g • fN x)
    (hcomm : ∀ x : M₁, fN (i₁ x) = i₂ (fM x)) (y : H2 G₁ M₁) :
    explicitMap2 G₁ N₁ G₂ N₂ φ fN hfN heqN (explicitCoeff2 G₁ M₁ i₁ hi₁ y) =
      explicitCoeff2 G₂ M₂ i₂ hi₂ (explicitMap2 G₁ M₁ G₂ M₂ φ fM hfM heqM y) := by
  rw [explicitCoeff2_eq_explicitMap2, explicitCoeff2_eq_explicitMap2]
  exact explicitMap2_explicitMap2_of_comp_eq
    (ContinuousMonoidHom.id G₁) i₁.toAddMonoidHom hi₁ (fun g x ↦ i₁.map_smul g x)
    φ fN hfN heqN φ fM hfM heqM
    (ContinuousMonoidHom.id G₂) i₂.toAddMonoidHom hi₂ (fun g x ↦ i₂.map_smul g x)
    rfl (AddMonoidHom.ext hcomm) y

private lemma explicitMap2_explicitInfl2_eq
    {G₁ M₁ G₂ M₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [ContinuousMul G₁]
    [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
      [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁]
    [Group G₂] [TopologicalSpace G₂] [ContinuousMul G₂]
    [AddCommGroup M₂] [TopologicalSpace M₂] [IsTopologicalAddGroup M₂]
      [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    (N₁ : Subgroup G₁) [N₁.Normal] [ContinuousSMul (G₁ ⧸ N₁) (FixedPoints.addSubgroup N₁ M₁)]
    (N₂ : Subgroup G₂) [N₂.Normal] [ContinuousSMul (G₂ ⧸ N₂) (FixedPoints.addSubgroup N₂ M₂)]
    (φ : G₂ →ₜ* G₁) (f : M₁ →+ M₂) (hf : Continuous f) (heq : ∀ g x, f (φ g • x) = g • f x)
    (ψ : (G₂ ⧸ N₂) →ₜ* (G₁ ⧸ N₁))
    (f₀ : FixedPoints.addSubgroup N₁ M₁ →+ FixedPoints.addSubgroup N₂ M₂)
    (hf₀ : Continuous f₀) (heq₀ : ∀ q x, f₀ (ψ q • x) = q • f₀ x)
    (hφ : ∀ g : G₂, Subgroup.quotientMkContinuousMonoidHom N₁ (φ g) =
      ψ (Subgroup.quotientMkContinuousMonoidHom N₂ g))
    (hf_sub : ∀ x : FixedPoints.addSubgroup N₁ M₁, f x.1 = (f₀ x).1)
    (z : H2 (G₁ ⧸ N₁) (FixedPoints.addSubgroup N₁ M₁)) :
    explicitMap2 G₁ M₁ G₂ M₂ φ f hf heq (explicitInfl2 G₁ M₁ N₁ z) =
      explicitInfl2 G₂ M₂ N₂
        (explicitMap2 (G₁ ⧸ N₁) (FixedPoints.addSubgroup N₁ M₁)
          (G₂ ⧸ N₂) (FixedPoints.addSubgroup N₂ M₂) ψ f₀ hf₀ heq₀ z) := by
  rw [explicitInfl2_eq_explicitMap2, explicitInfl2_eq_explicitMap2]
  exact explicitMap2_explicitMap2_of_comp_eq
    (Subgroup.quotientMkContinuousMonoidHom N₁) (FixedPoints.addSubgroup N₁ M₁).subtype
    (continuous_fixedPoints_addSubgroup_subtype G₁ M₁ N₁) N₁.fixedPoints_subtype_quotientMk_smul
    φ f hf heq ψ f₀ hf₀ heq₀
    (Subgroup.quotientMkContinuousMonoidHom N₂) (FixedPoints.addSubgroup N₂ M₂).subtype
    (continuous_fixedPoints_addSubgroup_subtype G₂ M₂ N₂) N₂.fixedPoints_subtype_quotientMk_smul
    (ContinuousMonoidHom.ext hφ) (AddMonoidHom.ext hf_sub) z

private lemma subsingleton_H2_of_equiv_zHat
    {Q M : Type*} [Group Q] [TopologicalSpace Q] [ContinuousMul Q]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [Finite M]
    [DistribMulAction Q M] [ContinuousSMul Q M] (e : Q ≃ₜ* zHat) :
    Subsingleton (H2 Q M) := by
  let instLocal1 : DistribMulAction zHat M := DistribMulAction.compHom M e.symm.toMonoidHom
  have hInst1 : ContinuousSMul zHat M :=
    { continuous_smul := by
        let actQ : Q × M → M := fun p ↦ p.1 • p.2
        have hcontQ : Continuous actQ := continuous_smul
        exact hcontQ.comp (e.symm.continuous.prodMap continuous_id) }
  have hInst2 : CompactSpace M := Finite.compactSpace
  let eH2 := explicitMap2Equiv zHat M Q M e (AddEquiv.refl M)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun q x ↦ by
      change e.symm (e q) • x = q • x
      rw [e.symm_apply_apply])
  have hInst3 : Subsingleton (H2 zHat M) := inferInstance
  exact eH2.symm.injective.subsingleton

/-- Degree-two inflation from the `S`-ramified separable Galois quotient lands in
`unramifiedOutsideH2Kummer F S (ℓ ^ n)` whenever `primesAboveSet F ℓ ⊆ S`. -/
theorem explicitInfl2_mem_unramifiedOutsideH2Kummer
    {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F)))) (n : ℕ)
    (z : H2 (TauCeti.AbsoluteGaloisGroup F ⧸
        separableUnramifiedFixingSubgroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (FixedPoints.addSubgroup
        (separableUnramifiedFixingSubgroup F (S : Set (HeightOneSpectrum (𝓞 F))))
        (KummerCoeff F (ℓ ^ n)))) :
    explicitInfl2 (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F (ℓ ^ n))
      (separableUnramifiedFixingSubgroup F (S : Set (HeightOneSpectrum (𝓞 F)))) z ∈
        unramifiedOutsideH2Kummer F S (ℓ ^ n) := by
  let Sset : Set (HeightOneSpectrum (𝓞 F)) := (S : Set (HeightOneSpectrum (𝓞 F)))
  let N_S := separableUnramifiedFixingSubgroup F Sset
  let m := ℓ ^ n
  rw [mem_unramifiedOutsideH2Kummer_iff, mem_unramifiedOutsideBrauer_iff_brBaseChange_eq_zero]
  intro v hvS
  let Kv := v.adicCompletion F
  let τ : SeparableClosure F →ₐ[F] SeparableClosure Kv := IsSepClosed.lift
  have hv_not_ℓ : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hmem ↦
    hvS (Finset.mem_coe.mp (hSℓ (mem_primesAboveSet_iff.mpr hmem)))
  have hv_not_pow : ((m : ℕ) : 𝓞 F) ∉ v.asIdeal := by
    dsimp [m]
    rw [Nat.cast_pow]
    exact fun hp ↦ hv_not_ℓ (v.isPrime.mem_of_pow_mem n hp)
  have hp_ndvd : ¬ ringChar 𝓀[Kv] ∣ m :=
    mt v.ringChar_residueField_adicCompletion_dvd_iff.mp hv_not_pow
  let y := explicitInfl2 (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F m) N_S z
  rw [sBrauerKummerToBr_eq_h2MuToBr, h2MuToBr_muNRepH2Equiv_eq_explicitCoeff2,
    brBaseChange_apply F Kv τ, AddEquiv.symm_apply_apply]
  let y_v := explicitMap2 (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F m)
    (TauCeti.AbsoluteGaloisGroup Kv) (KummerCoeff Kv m)
    (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange m τ)
    continuous_of_discreteTopology (kummerCoeffBaseChange_smul m τ) y
  have hcomm_br :
      explicitMap2 (TauCeti.AbsoluteGaloisGroup F) (UnitsCoeff F)
        (TauCeti.AbsoluteGaloisGroup Kv) (UnitsCoeff Kv)
        (absoluteGaloisGroupMap τ) (unitsCoeffBaseChange τ)
        continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
        (explicitCoeff2 (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F m)
          (kummerCoeffInclHom F m) continuous_of_discreteTopology y) =
      explicitCoeff2 (TauCeti.AbsoluteGaloisGroup Kv) (KummerCoeff Kv m)
        (kummerCoeffInclHom Kv m) continuous_of_discreteTopology y_v := by
    refine explicitMap2_explicitCoeff2_eq
      (kummerCoeffInclHom F m) continuous_of_discreteTopology
      (kummerCoeffInclHom Kv m) continuous_of_discreteTopology
      (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange m τ)
      continuous_of_discreteTopology (kummerCoeffBaseChange_smul m τ)
      (unitsCoeffBaseChange τ) continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
      (fun x ↦ ?_) y
    rw [kummerCoeffInclHom_apply, kummerCoeffInclHom_apply]
    apply Additive.toMul.injective
    apply Units.ext
    rw [toMul_unitsCoeffBaseChange, toMul_kummerCoeffIncl, toMul_kummerCoeffIncl,
      toMul_kummerCoeffBaseChange]
  rw [hcomm_br]
  suffices hy_v : y_v = 0 by
    rw [hy_v, (explicitCoeff2 _ _ _ _).map_zero, (unitsRepH2Equiv Kv).map_zero]
  let I_v : Subgroup (TauCeti.AbsoluteGaloisGroup Kv) :=
    (TauCeti.inertiaSubgroup Kv).map (absoluteGaloisGroupRestrictEquiv Kv).toMonoidHom
  have hInst1 : I_v.Normal := Subgroup.Normal.map inferInstance _
    (absoluteGaloisGroupRestrictEquiv Kv).surjective
  have hIv_triv : ∀ (γ : TauCeti.AbsoluteGaloisGroup Kv), γ ∈ I_v →
      ∀ x : KummerCoeff Kv m, γ • x = x := by
    rintro _ ⟨σ, hσ, rfl⟩ x
    have hm_cop : m.Coprime (ringChar 𝓀[Kv]) :=
      ((CharP.prime_ringChar 𝓀[Kv]).coprime_iff_not_dvd.mpr hp_ndvd).symm
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    have hx_pow : (((x.toMul : (SeparableClosure Kv)ˣ) : SeparableClosure Kv) :
        AlgebraicClosure Kv) ^ m = 1 := by
      have hp := congrArg (fun u : (SeparableClosure Kv)ˣ ↦
        ((u : SeparableClosure Kv) : AlgebraicClosure Kv))
        ((mem_rootsOfUnity m _).mp x.toMul.2)
      simpa using hp
    have hfix := apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ hm_cop hx_pow
    simp only [Additive.toMul_smul, rootsOfUnity.coe_smul, AlgEquiv.smul_units_def,
      Units.coe_map, MonoidHom.coe_ofClass, MulEquiv.coe_toMonoidHom]
    exact Subtype.ext ((coe_absoluteGaloisGroupRestrictEquiv_apply Kv σ _).trans hfix)
  let φ_v : TauCeti.AbsoluteGaloisGroup Kv →ₜ* (TauCeti.AbsoluteGaloisGroup F ⧸ N_S) :=
    (Subgroup.quotientMkContinuousMonoidHom N_S).comp (absoluteGaloisGroupMap τ)
  have hIv_ker : I_v ≤ φ_v.toMonoidHom.ker := by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [MonoidHom.mem_ker]
    change (Subgroup.quotientMkContinuousMonoidHom N_S)
      (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv Kv σ)) = 1
    rw [Subgroup.quotientMkContinuousMonoidHom_apply]
    exact (QuotientGroup.eq_one_iff _).mpr
      (absoluteGaloisGroupMap_inertia_mem_separableUnramifiedFixingSubgroup
        (Finset.mem_coe.not.mpr hvS) τ hσ)
  let ψ_v : (TauCeti.AbsoluteGaloisGroup Kv ⧸ I_v) →ₜ* (TauCeti.AbsoluteGaloisGroup F ⧸ N_S) :=
    { toMonoidHom := QuotientGroup.lift I_v φ_v.toMonoidHom hIv_ker
      continuous_toFun :=
        QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp φ_v.continuous }
  let f_v : FixedPoints.addSubgroup N_S (KummerCoeff F m) →+
      FixedPoints.addSubgroup I_v (KummerCoeff Kv m) :=
    { toFun := fun x ↦ ⟨kummerCoeffBaseChange m τ x.1, fun ⟨γ, hγ⟩ ↦ hIv_triv γ hγ _⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add _ x₁.1 x₂.1) }
  have hψf_smul : ∀ (q : TauCeti.AbsoluteGaloisGroup Kv ⧸ I_v)
      (x : FixedPoints.addSubgroup N_S (KummerCoeff F m)),
      f_v (ψ_v q • x) = q • f_v x := by
    intro q x
    induction q using QuotientGroup.induction_on with | H g => ?_
    apply Subtype.ext
    rw [coe_quotient_smul_fixedPoints_addSubgroup]
    change kummerCoeffBaseChange m τ
        ((((Subgroup.quotientMkContinuousMonoidHom N_S) (absoluteGaloisGroupMap τ g) • x :
          FixedPoints.addSubgroup N_S _) : KummerCoeff F m)) =
      g • kummerCoeffBaseChange m τ x.1
    rw [Subgroup.quotientMkContinuousMonoidHom_apply, coe_quotient_smul_fixedPoints_addSubgroup]
    exact kummerCoeffBaseChange_smul m τ g x.1
  let w_v : H2 (TauCeti.AbsoluteGaloisGroup Kv ⧸ I_v)
      (FixedPoints.addSubgroup I_v (KummerCoeff Kv m)) :=
    explicitMap2 (TauCeti.AbsoluteGaloisGroup F ⧸ N_S)
      (FixedPoints.addSubgroup N_S (KummerCoeff F m))
      (TauCeti.AbsoluteGaloisGroup Kv ⧸ I_v)
      (FixedPoints.addSubgroup I_v (KummerCoeff Kv m))
      ψ_v f_v continuous_of_discreteTopology hψf_smul z
  have hyv_eq :
      y_v = explicitInfl2 (TauCeti.AbsoluteGaloisGroup Kv) (KummerCoeff Kv m) I_v w_v :=
    explicitMap2_explicitInfl2_eq N_S I_v
      (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange m τ)
      continuous_of_discreteTopology (kummerCoeffBaseChange_smul m τ)
      ψ_v f_v continuous_of_discreteTopology hψf_smul
      (fun g ↦ by
        rw [Subgroup.quotientMkContinuousMonoidHom_apply I_v g]
        rfl)
      (fun _ ↦ rfl) z
  let eZHat : (TauCeti.AbsoluteGaloisGroup Kv ⧸ I_v) ≃ₜ* zHat :=
    (((absoluteGaloisGroupRestrictEquiv Kv).symm.quotientCongr I_v
      (TauCeti.inertiaSubgroup Kv)
      (by
        ext σ
        simp [I_v])).trans (quotientInertiaSubgroupEquiv Kv)).trans
      (maximalUnramifiedGaloisGroupEquivZHat Kv (AlgebraicClosure Kv))
  have hInst2 : NeZero m := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  have hInst3 : Finite (KummerCoeff Kv m) := by
    have hcard : Nat.card (KummerCoeff Kv m) ≠ 0 := by
      rw [natCard_kummerCoeff (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (NeZero.ne m)))]
      exact NeZero.ne m
    exact Nat.finite_of_card_ne_zero hcard
  have hInst4 : Finite (FixedPoints.addSubgroup I_v (KummerCoeff Kv m)) := Subtype.finite
  have hsub := subsingleton_H2_of_equiv_zHat
    (M := FixedPoints.addSubgroup I_v (KummerCoeff Kv m)) eZHat
  rw [hyv_eq, hsub.elim w_v 0, map_zero]

/-- **Canonical Kummer–Brauer Degree-Two Homomorphism**:
for every number field `F`, prime `ℓ`, level `n : ℕ`, finite set `S` containing
`primesAboveSet F ℓ`, and primitive `(ℓ^n)`-th root of unity `ζ ∈ (SeparableClosure F)ˣ`,
transport along `separableUnramifiedQuotientEquiv` and `modPowOneEquivFixedKummerCoeff` followed by
`explicitInfl2` lands inside `unramifiedOutsideH2Kummer F S (ℓ ^ n)`. -/
@[expose]
def h2ModPowOneToUnramifiedKummer {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    (n : ℕ) {ζ : (SeparableClosure F)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) :
    H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n) →+
    unramifiedOutsideH2Kummer F S (ℓ ^ n) :=
  ((explicitInfl2 (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F (ℓ ^ n))
    (separableUnramifiedFixingSubgroup F (S : Set (HeightOneSpectrum (𝓞 F))))).codRestrict
    (unramifiedOutsideH2Kummer F S (ℓ ^ n))
    (explicitInfl2_mem_unramifiedOutsideH2Kummer S hSℓ n)).comp
    (explicitMap2Equiv _ _ _ _
      (separableUnramifiedQuotientEquiv F (S : Set (HeightOneSpectrum (𝓞 F))))
      (modPowOneEquivFixedKummerCoeff hSℓ n hζ)
      continuous_of_discreteTopology continuous_of_discreteTopology
      (modPowOneEquivFixedKummerCoeff_smul hSℓ n hζ)).toAddMonoidHom

private lemma comap_ringEquiv_ne_bot {R : Type*} [Semiring R] (e : R ≃+* R)
    {I : Ideal R} (hI : I ≠ ⊥) : I.comap e.toRingHom ≠ ⊥ := fun hbot ↦
  hI (Ideal.ext fun z ↦ ⟨fun hz ↦ by
    have hm : e.symm z ∈ I.comap e.toRingHom :=
      (congrArg (· ∈ I) (e.apply_symm_apply z)).mpr hz
    rw [hbot, Ideal.mem_bot] at hm
    exact Ideal.mem_bot.mpr ((e.apply_symm_apply z).symm.trans (by rw [hm, map_zero])),
    fun hz ↦ (Ideal.mem_bot.mp hz).symm ▸ I.zero_mem⟩)

private def galoisComapPrime {F K : Type*} [Field F] [Field K] [Algebra F K]
    (σ : Gal(K/F)) (P : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K) :=
  { asIdeal := P.asIdeal.comap (RingOfIntegers.mapAlgEquiv σ).toRingEquiv.symm.toRingHom
    isPrime := Ideal.IsPrime.comap (RingOfIntegers.mapAlgEquiv σ).toRingEquiv.symm.toRingHom
    ne_bot := comap_ringEquiv_ne_bot (RingOfIntegers.mapAlgEquiv σ).toRingEquiv.symm P.ne_bot }

private lemma valuation_galois_smul_eq {F K : Type*} [Field F]
    [Field K] [NumberField K] [Algebra F K]
    (σ : Gal(K/F)) (P : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    (galoisComapPrime σ P).valuationOfNeZero (Units.map σ.toAlgHom.toMonoidHom u) =
      P.valuationOfNeZero u := by
  let eOK : 𝓞 K ≃+* 𝓞 K := (RingOfIntegers.mapAlgEquiv σ).toRingEquiv
  let Q : HeightOneSpectrum (𝓞 K) := galoisComapPrime σ P
  let φ : K →+* K := σ.toAlgHom.toRingHom
  let ψ : K →+* K := σ.symm.toAlgHom.toRingHom
  have hcomp : (algebraMap (𝓞 K) K).comp eOK.toRingHom =
      φ.comp (algebraMap (𝓞 K) K) := RingHom.ext fun _ ↦ rfl
  have hP_ne : Q.asIdeal.comap eOK.toRingHom ≠ ⊥ := comap_ringEquiv_ne_bot eOK Q.ne_bot
  have hP_eq : P = HeightOneSpectrum.comapOfNeBot eOK.toRingHom Q hP_ne := by
    ext z
    rw [HeightOneSpectrum.comapOfNeBot_asIdeal, Ideal.mem_comap]
    change z ∈ P.asIdeal ↔ eOK.symm (eOK z) ∈ P.asIdeal
    rw [eOK.symm_apply_apply]
  obtain ⟨k, hk⟩ := HeightOneSpectrum.exists_valuationOfNeZero_map_eq
    φ eOK.toRingHom hcomp Q hP_ne
  have hQ_ne : P.asIdeal.comap eOK.symm.toRingHom ≠ ⊥ := comap_ringEquiv_ne_bot eOK.symm P.ne_bot
  obtain ⟨k₂, hk₂⟩ := HeightOneSpectrum.exists_valuationOfNeZero_map_eq
    ψ eOK.symm.toRingHom (RingHom.ext fun _ ↦ rfl) P hQ_ne
  have hQ_eq : HeightOneSpectrum.comapOfNeBot eOK.symm.toRingHom P hQ_ne = Q := by
    ext z
    rw [HeightOneSpectrum.comapOfNeBot_asIdeal]
    rfl
  rw [hQ_eq] at hk₂
  have h1 := hk u
  rw [← hP_eq] at h1
  have h2 := hk₂ (Units.map (φ : K →* K) u)
  have hsymm_u : Units.map (ψ : K →* K) (Units.map (φ : K →* K) u) = u :=
    Units.ext (σ.symm_apply_apply (u : K))
  have h2' : P.valuationOfNeZero u =
      Q.valuationOfNeZero (Units.map (φ : K →* K) u) ^ k₂ := by
    rw [hsymm_u] at h2
    exact h2
  have h1_add : (Q.valuationOfNeZero (Units.map (φ : K →* K) u)).toAdd =
      k * (P.valuationOfNeZero u).toAdd := by
    rw [h1, toAdd_pow, nsmul_eq_mul]
  have h2_add : (P.valuationOfNeZero u).toAdd =
      k₂ * (Q.valuationOfNeZero (Units.map (φ : K →* K) u)).toAdd := by
    rw [h2', toAdd_pow, nsmul_eq_mul]
  rcases eq_or_ne (P.valuationOfNeZero u).toAdd 0 with hp0 | hp_ne
  · have hq0 : (Q.valuationOfNeZero (Units.map (φ : K →* K) u)).toAdd = 0 := by
      rw [h1_add, hp0, mul_zero]
    exact Multiplicative.toAdd.injective (hq0.trans hp0.symm)
  · have hprod : ((k * k₂ : ℕ) : ℤ) * (P.valuationOfNeZero u).toAdd =
        1 * (P.valuationOfNeZero u).toAdd := by
      calc ((k * k₂ : ℕ) : ℤ) * (P.valuationOfNeZero u).toAdd
          = (k₂ : ℤ) * ((k : ℤ) * (P.valuationOfNeZero u).toAdd) := by
              push_cast
              ring
        _ = (k₂ : ℤ) * (Q.valuationOfNeZero (Units.map (φ : K →* K) u)).toAdd := by
              rw [← h1_add]
        _ = 1 * (P.valuationOfNeZero u).toAdd := by
              rw [← h2_add, one_mul]
    have hkk1 : k * k₂ = 1 := by
      have hZ := mul_right_cancel₀ hp_ne hprod
      exact_mod_cast hZ
    have hk1 : k = 1 := Nat.eq_one_of_mul_eq_one_right hkk1
    rw [hk1, pow_one] at h1
    exact h1

private theorem exists_unit_and_unramified_root_of_conj_pow
    {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    [Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F))]
    (n : ℕ) (b β : (SeparableClosure F)ˣ) (hβ_pow : β ^ (ℓ ^ n) = b)
    (hb_mem_MF : ((b : SeparableClosure F) : AlgebraicClosure F) ∈
      maximalUnramifiedField F (S : Set (HeightOneSpectrum (𝓞 F))))
    (hδ_mem_MF : ∀ g : TauCeti.AbsoluteGaloisGroup F,
      ∃ δ : (SeparableClosure F)ˣ,
        δ ^ (ℓ ^ n) = g • b * b⁻¹ ∧
        ((δ : SeparableClosure F) : AlgebraicClosure F) ∈
          maximalUnramifiedField F (S : Set (HeightOneSpectrum (𝓞 F)))) :
    ∃ (a : Fˣ) (γ : (SeparableClosure F)ˣ),
      γ ^ (ℓ ^ n) = b * (Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a)⁻¹ ∧
      ((γ : SeparableClosure F) : AlgebraicClosure F) ∈
        maximalUnramifiedField F (S : Set (HeightOneSpectrum (𝓞 F))) := by
  let Sset : Set (HeightOneSpectrum (𝓞 F)) := (S : Set (HeightOneSpectrum (𝓞 F)))
  let m := ℓ ^ n
  have hm_ne : m ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
  have hmU : IsUnit (m : F) := IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hm_ne)
  obtain ⟨K, hK_fin, hK_gal, hK_ur, hb_in_K⟩ :=
    exists_finiteGalois_unramified_of_mem_maximalField hb_mem_MF
  let instLocal1 := hK_fin
  let instLocal2 := hK_gal
  let instLocal3 : NumberField K := NumberField.of_module_finite F K
  have hInst1 : Algebra.IsIntegral (𝓞 F) (𝓞 K) := Algebra.IsIntegral.tower_top ℤ
  have hInst2 : IsScalarTower (𝓞 F) (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hInst3 : FaithfulSMul (𝓞 F) (𝓞 K) := FaithfulSMul.of_field_isFractionRing (𝓞 F) (𝓞 K) F K
  have hb_alg_ne : ((b : SeparableClosure F) : AlgebraicClosure F) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (SeparableClosure F) (AlgebraicClosure F))
      (FaithfulSMul.algebraMap_injective (SeparableClosure F) (AlgebraicClosure F))).mpr b.ne_zero
  let b_K : Kˣ := Units.mk0 ⟨((b : SeparableClosure F) : AlgebraicClosure F), hb_in_K⟩
    (fun h0 ↦ hb_alg_ne (congrArg Subtype.val h0))
  have hK_le : K ≤ maximalUnramifiedField F Sset := by
    rw [unramifiedOutsideMaximalField_eq_sSup]
    exact le_sSup ⟨inferInstance, inferInstance, hK_ur⟩
  let ιK : K →ₐ[F] maximalUnramifiedField F Sset := IntermediateField.inclusion hK_le
  let eAlgK := baseChangeAlgClosureEquiv ιK
  let eMaxK := baseChangeMaximalFieldEquiv ιK
  let S_K := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K) Sset
  have hdvd_conj : ∀ (τ : Gal(K/F)) (Q : HeightOneSpectrum (𝓞 K)),
      Q.under (𝓞 F) ∉ Sset →
        (m : ℤ) ∣ (Q.valuationOfNeZero (Units.map τ.toAlgHom.toMonoidHom b_K * b_K⁻¹)).toAdd := by
    intro τ Q hQ_not_S
    obtain ⟨σ_alg, hσ_alg⟩ :=
      AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := K) (E := AlgebraicClosure F) τ
    let g : TauCeti.AbsoluteGaloisGroup F := absoluteGaloisGroupRestrictEquiv F σ_alg
    obtain ⟨δ, hδ_pow, hδ_MF⟩ := hδ_mem_MF g
    let u_K : Kˣ := Units.map τ.toAlgHom.toMonoidHom b_K * b_K⁻¹
    let δ_K : AlgebraicClosure K := eAlgK.symm ((δ : SeparableClosure F) : AlgebraicClosure F)
    let zMax := eMaxK.symm ⟨((δ : SeparableClosure F) : AlgebraicClosure F), hδ_MF⟩
    have hz_eq : zMax.1 = δ_K :=
      eAlgK.injective
        ((baseChangeMaximalFieldEquiv_coe ιK zMax).symm.trans
          ((congrArg Subtype.val (eMaxK.apply_symm_apply _)).trans
            (eAlgK.apply_symm_apply _).symm))
    have hδ_K_mem : δ_K ∈ maximalUnramifiedField K S_K := hz_eq ▸ zMax.2
    have hδ_K_pow : δ_K ^ m = algebraMap K (AlgebraicClosure K) (u_K : K) := by
      apply eAlgK.injective
      rw [map_pow, eAlgK.apply_symm_apply, baseChangeAlgClosureEquiv_algebraMap]
      have hpow_alg : (((δ : SeparableClosure F) : AlgebraicClosure F)) ^ m =
          (((g • b * b⁻¹ : (SeparableClosure F)ˣ) : SeparableClosure F) : AlgebraicClosure F) := by
        rw [← SubmonoidClass.coe_pow, ← Units.val_pow_eq_pow_val]
        exact congrArg (fun v : (SeparableClosure F)ˣ ↦
          ((v : SeparableClosure F) : AlgebraicClosure F)) hδ_pow
      rw [hpow_alg]
      have hgb_alg : (((g • b : (SeparableClosure F)ˣ) : SeparableClosure F) :
          AlgebraicClosure F) = ((τ (b_K : K) : K) : AlgebraicClosure F) := by
        have hc := coe_absoluteGaloisGroupRestrictEquiv_apply F σ_alg (b : SeparableClosure F)
        have hcomm := AlgEquiv.restrictNormal_commutes σ_alg K (b_K : K)
        have hrestr : AlgEquiv.restrictNormal σ_alg K = τ := hσ_alg
        rw [hrestr] at hcomm
        exact hc.trans hcomm.symm
      have hmul_alg : (((g • b * b⁻¹ : (SeparableClosure F)ˣ) : SeparableClosure F) :
          AlgebraicClosure F) =
          ((τ (b_K : K) : K) : AlgebraicClosure F) *
            (((b⁻¹ : (SeparableClosure F)ˣ) : SeparableClosure F) : AlgebraicClosure F) := by
        rw [Units.val_mul, MulMemClass.coe_mul, hgb_alg]
      rw [hmul_alg]
      have hinv_alg : (((b⁻¹ : (SeparableClosure F)ˣ) : SeparableClosure F) :
          AlgebraicClosure F) = (((b_K⁻¹ : Kˣ) : K) : AlgebraicClosure F) := by
        apply mul_left_cancel₀ hb_alg_ne
        have h1 : ((b : SeparableClosure F) : AlgebraicClosure F) *
            (((b⁻¹ : (SeparableClosure F)ˣ) : SeparableClosure F) : AlgebraicClosure F) = 1 := by
          rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
        have h2 : ((b : SeparableClosure F) : AlgebraicClosure F) *
            (((b_K⁻¹ : Kˣ) : K) : AlgebraicClosure F) = 1 := by
          change ((b_K : K) : AlgebraicClosure F) * (((b_K⁻¹ : Kˣ) : K) : AlgebraicClosure F) = 1
          rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
        exact h1.trans h2.symm
      rw [hinv_alg]
      rfl
    have hQ_not_SK : Q ∉ S_K :=
      mt (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 K) Sset Q).mp hQ_not_S
    exact dvd_valuation_of_pow_mem_unramifiedOutsideMaximalField m hδ_K_mem hδ_K_pow hQ_not_SK
  classical
  let P_choice : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 K) :=
    fun v ↦ Classical.choose (HeightOneSpectrum.under_surjective (𝓞 F) (B := 𝓞 K) v)
  have hP_under : ∀ v : HeightOneSpectrum (𝓞 F), (P_choice v).under (𝓞 F) = v :=
    fun v ↦ Classical.choose_spec (HeightOneSpectrum.under_surjective (𝓞 F) (B := 𝓞 K) v)
  let b_frac : FractionalIdeal (𝓞 K)⁰ K := toPrincipalIdeal (𝓞 K) K b_K
  have hfin_supp : {P : HeightOneSpectrum (𝓞 K) | FractionalIdeal.count K P b_frac ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors b_frac)
  let T_K : Finset (HeightOneSpectrum (𝓞 K)) := hfin_supp.toFinset
  let T_F : Finset (HeightOneSpectrum (𝓞 F)) := (T_K.image fun P ↦ P.under (𝓞 F)) \ S
  let e_val : HeightOneSpectrum (𝓞 F) → ℤ :=
    fun v ↦ if v ∈ S then 0 else ((P_choice v).valuationOfNeZero b_K).toAdd
  have he_supp : ∀ v, v ∉ T_F → e_val v = 0 := by
    intro v hv_not_TF
    by_cases hvS : v ∈ S
    · simp [e_val, hvS]
    · simp only [e_val, hvS, ↓reduceIte]
      by_contra hne
      apply hv_not_TF
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_image.mpr ⟨P_choice v, ?_, hP_under v⟩, hvS⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K (P_choice v) b_K,
        ← (P_choice v).valuationOfNeZero_eq b_K, withZero_log_coe_eq_toAdd, neg_ne_zero]
      exact hne
  obtain ⟨a, ha_val⟩ :=
    exists_unit_valuationOfNeZero_eq_of_subsingleton_sClassGroup
      (S := (S : Set (HeightOneSpectrum (𝓞 F)))) T_F e_val he_supp
  let a_K : Kˣ := Units.map (algebraMap F K).toMonoidHom a
  let b'_K : Kˣ := b_K * a_K⁻¹
  have hb'_dvd : ∀ Q : HeightOneSpectrum (𝓞 K),
      Q.under (𝓞 F) ∉ Sset → ((ℓ ^ n : ℕ) : ℤ) ∣ (Q.valuationOfNeZero b'_K).toAdd := by
    intro Q hQ_not_S
    let v := Q.under (𝓞 F)
    let P := P_choice v
    have hP_lies : P.asIdeal.LiesOver v.asIdeal :=
      HeightOneSpectrum.under_eq_iff_liesOver.mp (hP_under v)
    have hQ_lies : Q.asIdeal.LiesOver v.asIdeal :=
      HeightOneSpectrum.under_eq_iff_liesOver.mp rfl
    have hInst4 : P.asIdeal.LiesOver v.asIdeal := hP_lies
    have hInst5 : Q.asIdeal.LiesOver v.asIdeal := hQ_lies
    obtain ⟨τ, hτ_smul⟩ :=
      Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal P.asIdeal Q.asIdeal Gal(K/F)
    let eOK : 𝓞 K ≃+* 𝓞 K := (RingOfIntegers.mapAlgEquiv τ).toRingEquiv
    have heq_id : P.asIdeal.comap eOK.symm.toRingHom = Q.asIdeal := by
      ext z
      rw [← hτ_smul, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have hz : eOK.symm.toRingHom z = τ⁻¹ • z := by
        apply RingOfIntegers.ext
        change τ.symm (z : K) = algebraMap (𝓞 K) K (τ⁻¹ • z)
        rw [NumberField.algebraMap_smul_eq_apply (R := F)]
        rfl
      rw [hz]
    have hQ_comap : Q = galoisComapPrime τ P := HeightOneSpectrum.ext heq_id.symm
    let τb_K : Kˣ := Units.map τ.toAlgHom.toMonoidHom b_K
    have hval_τ : (Q.valuationOfNeZero τb_K).toAdd =
        (P.valuationOfNeZero b_K).toAdd := by
      have hv_eq := valuation_galois_smul_eq τ P b_K
      rw [← hQ_comap] at hv_eq
      exact congrArg Multiplicative.toAdd hv_eq
    have hram1 : Q.asIdeal.ramificationIdx (𝓞 F) = 1 :=
      (hK_ur v hQ_not_S).ramificationIdx_eq_one hQ_lies
    have hval_a : (Q.valuationOfNeZero a_K).toAdd = (v.valuationOfNeZero a).toAdd := by
      have hv_lies : Q.valuationOfNeZero a_K =
          (v.valuationOfNeZero a) ^ Q.asIdeal.ramificationIdx (𝓞 F) := by
        rw [HeightOneSpectrum.valuationOfNeZero_eq_iff, WithZero.coe_pow,
          HeightOneSpectrum.valuationOfNeZero_eq]
        exact (HeightOneSpectrum.valuation_liesOver K v Q (a : F)).symm
      rw [hv_lies, hram1, pow_one]
    have hva_eq_P : (v.valuationOfNeZero a).toAdd = (P.valuationOfNeZero b_K).toAdd := by
      rw [ha_val v hQ_not_S]
      have hv_not_S : v ∉ S := Finset.mem_coe.not.mp hQ_not_S
      simp [e_val, hv_not_S, P]
    have hdiff_eq :
        (Q.valuationOfNeZero b'_K).toAdd = -(Q.valuationOfNeZero (τb_K * b_K⁻¹)).toAdd := by
      dsimp [b'_K]
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv, map_mul, map_inv, toAdd_mul, toAdd_inv,
        hval_a, hva_eq_P, ← hval_τ]
      ring
    rw [hdiff_eq, dvd_neg]
    exact hdvd_conj τ Q hQ_not_S
  let a_sep : (SeparableClosure F)ˣ := Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a
  obtain ⟨α_add, hα_proj⟩ := unitsCoeffPow_surjective F m hmU (Additive.ofMul a_sep)
  let α : (SeparableClosure F)ˣ := α_add.toMul
  have hα_pow : α ^ m = a_sep := by
    rw [← toMul_unitsCoeffPow F m α_add, hα_proj, toMul_ofMul]
  let γ : (SeparableClosure F)ˣ := β * α⁻¹
  have hγ_pow : γ ^ m = b * a_sep⁻¹ := by
    dsimp [γ]
    rw [mul_pow, inv_pow, hβ_pow, hα_pow]
  have hγ_alg_pow : (((γ : SeparableClosure F) : AlgebraicClosure F)) ^ (ℓ ^ n) =
      ((b'_K : K) : AlgebraicClosure F) := by
    have hp := congrArg (fun v : (SeparableClosure F)ˣ ↦
      ((v : SeparableClosure F) : AlgebraicClosure F)) hγ_pow
    rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, Units.val_mul,
      MulMemClass.coe_mul] at hp
    refine hp.trans ?_
    change ((b : SeparableClosure F) : AlgebraicClosure F) *
        (((a_sep⁻¹ : (SeparableClosure F)ˣ) : SeparableClosure F) : AlgebraicClosure F) =
      ((b_K : K) : AlgebraicClosure F) * (((a_K⁻¹ : Kˣ) : K) : AlgebraicClosure F)
    congr 1
  exact ⟨a, γ, hγ_pow,
    pow_mem_unramifiedOutsideMaximalField_of_finiteGalois hSℓ K hK_ur n hb'_dvd hγ_alg_pow⟩

private lemma mem_maximalField_of_forall_separableFixing
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {s : SeparableClosure F}
    (hs : ∀ g ∈ separableUnramifiedFixingSubgroup F S, g s = s) :
    (s : AlgebraicClosure F) ∈ maximalUnramifiedField F S := by
  have hfix : (s : AlgebraicClosure F) ∈
      IntermediateField.fixedField (maximalUnramifiedField F S).fixingSubgroup := by
    intro ⟨σ, hσ⟩
    let σF : Field.absoluteGaloisGroup F := σ
    let g : TauCeti.AbsoluteGaloisGroup F := absoluteGaloisGroupRestrictEquiv F σF
    have hg : g ∈ separableUnramifiedFixingSubgroup F S := by
      rw [mem_separableUnramifiedFixingSubgroup_iff]
      have hsymm : (absoluteGaloisGroupRestrictEquiv F).symm g = σF :=
        (absoluteGaloisGroupRestrictEquiv F).symm_apply_apply σF
      rw [hsymm]
      exact hσ
    exact (coe_absoluteGaloisGroupRestrictEquiv_apply F σF s).symm.trans
      (congrArg Subtype.val (hs g hg))
  rwa [InfiniteGalois.fixedField_fixingSubgroup (maximalUnramifiedField F S)] at hfix

private lemma smul_units_eq_of_mem_maximalField
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {u : (SeparableClosure F)ˣ}
    (hu : ((u : SeparableClosure F) : AlgebraicClosure F) ∈ maximalUnramifiedField F S)
    {g : TauCeti.AbsoluteGaloisGroup F} (hg : g ∈ separableUnramifiedFixingSubgroup F S) :
    g • u = u := by
  refine Units.ext (Subtype.ext ?_)
  have hg_alg := mem_separableUnramifiedFixingSubgroup_iff.mp hg ⟨_, hu⟩
  have hcoe := absoluteGaloisGroupRestrictEquiv_symm_apply_coe F g (u : SeparableClosure F)
  exact hcoe.symm.trans hg_alg

private theorem explicitInfl2_injective_of_discreteShortExact
    {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction G B] [ContinuousSMul G B]
    (KS : DiscreteShortExact G A B B)
    (N : Subgroup G) [N.Normal] (hN_closed : IsClosed (N : Set G)) [Subsingleton (H1 N B)]
    (hN_triv_A : ∀ (u : N) (x : A), u • x = x)
    (hexists_base : ∀ (b β : B), KS.proj β = b → (∀ u : N, u • b = b) →
      (∀ g : G, ∃ δ : B, KS.proj δ = g • b - b ∧ ∀ u : N, u • δ = δ) →
      ∃ (a₀ : H0 G B) (γ : B), KS.proj γ = b - a₀.1 ∧ ∀ u : N, u • γ = γ) :
    Function.Injective (explicitInfl2 G A N) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ← fiveTerm_exact_H2Q G A N hN_closed,
    AddMonoidHom.range_eq_bot_iff, ← AddMonoidHom.ker_eq_top_iff,
    ← fiveTerm_exact_H1N G A N hN_closed, AddMonoidHom.range_eq_top]
  intro y
  obtain ⟨b₀, hb₀⟩ := (KS.restrict N).explicitDelta0_surjective_of_subsingleton y.1
  obtain ⟨β, hβ_proj⟩ := KS.proj_surjective b₀.1
  have ha_ex : ∀ u : N, ∃ a : A, KS.incl a = u.1 • β - β := fun u ↦
    KS.exists_incl_eq (by
      rw [map_sub, KS.proj_equivariant, hβ_proj, ← Subgroup.smul_def, b₀.2 u, sub_self])
  let a_coc : N → A := fun u ↦ (ha_ex u).choose
  have ha_incl_G : ∀ u : N, KS.incl (a_coc u) = u.1 • β - β := fun u ↦ (ha_ex u).choose_spec
  have ha_incl : ∀ u : N, (KS.restrict N).incl (a_coc u) = u • β - β := fun u ↦ by
    rw [DiscreteShortExact.restrict_incl]
    exact ha_incl_G u
  have ha_Z1 : a_coc ∈ Z1 N A :=
    mem_Z1_of_injective_comp_eq_d0 (KS.restrict N).incl_injective
      (KS.restrict N).incl_equivariant ha_incl
  let c_Z1 : Z1 N A := ⟨a_coc, ha_Z1⟩
  have hβ_proj_N : (KS.restrict N).proj β = b₀.1 := by
    rw [DiscreteShortExact.restrict_proj]
    exact hβ_proj
  have hy_eq : (y : H1 N A) = (c_Z1 : H1 N A) := by
    rw [← hb₀, (KS.restrict N).explicitDelta0_apply b₀ hβ_proj_N ha_incl]
    rfl
  have hδ_fix_all : ∀ g : G, ∃ δ : B, KS.proj δ = g • b₀.1 - b₀.1 ∧ ∀ u : N, u • δ = δ := by
    intro g
    have hc_inv : (c_Z1 : H1 N A) ∈ H1ConjInvariants G A N := hy_eq ▸ y.2
    obtain ⟨μ_g, hμ_g⟩ := exists_smul_conj_sub_eq_d0_of_mem_H1ConjInvariants hc_inv g
    refine ⟨g • β - β, by rw [map_sub, KS.proj_equivariant, hβ_proj], fun u ↦ ?_⟩
    have hu0 : d0 N A μ_g u = 0 := by rw [d0_apply, hN_triv_A u μ_g, sub_self]
    have hconj_incl := congrArg KS.incl ((hμ_g u).trans hu0)
    rw [map_zero, map_sub, KS.incl_equivariant] at hconj_incl
    change g • KS.incl (a_coc (N.inverseConjugationHom g u)) - KS.incl (a_coc u) = 0 at hconj_incl
    rw [ha_incl_G (N.inverseConjugationHom g u), ha_incl_G u,
      Subgroup.inverseConjugationHom_apply, smul_sub, smul_smul, ← mul_assoc,
      mul_inv_cancel_left, mul_smul] at hconj_incl
    rw [Subgroup.smul_def, smul_sub]
    exact sub_eq_zero.mp ((sub_sub_sub_comm _ _ _ _).trans hconj_incl)
  obtain ⟨a₀, γ, hγ_proj, hγ_fix⟩ := hexists_base b₀.1 β hβ_proj (fun u ↦ b₀.2 u) hδ_fix_all
  let γ₀ : H0 N B := ⟨γ, hγ_fix⟩
  have hb₀_decomp : b₀ =
      explicitCoeff0 N B (KS.restrict N).projDistribMulActionHom γ₀ +
        explicitRes0 G B N a₀ := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add, coe_explicitCoeff0, coe_explicitRes0,
      DiscreteShortExact.projDistribMulActionHom_apply, DiscreteShortExact.restrict_proj,
      hγ_proj, sub_add_cancel]
  have hdelta_γ₀ : (KS.restrict N).explicitDelta0
      (explicitCoeff0 N B (KS.restrict N).projDistribMulActionHom γ₀) = 0 := by
    rw [(KS.restrict N).explicitDelta0_apply
      (explicitCoeff0 N B (KS.restrict N).projDistribMulActionHom γ₀)
      (by rw [coe_explicitCoeff0, DiscreteShortExact.projDistribMulActionHom_apply]) (a := 0)]
    · exact map_zero (H1pi N A)
    · intro u
      rw [Pi.zero_apply, map_zero, γ₀.2 u, sub_self]
  refine ⟨KS.explicitDelta0 a₀, Subtype.ext ?_⟩
  rw [coe_explicitResConj1, KS.explicitDelta0_res N a₀, ← hb₀, hb₀_decomp, map_add, hdelta_γ₀,
    zero_add]

/-- **Injectivity of `h2ModPowOneToUnramifiedKummer` under Trivial $S$-Class Group**:
whenever `Subsingleton (ClassGroup ((S : Set _).integer F))`, the Kummer–Brauer degree-two
homomorphism `h2ModPowOneToUnramifiedKummer S hSℓ n hζ` is injective. -/
theorem h2ModPowOneToUnramifiedKummer_injective {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    [Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F))]
    (n : ℕ) {ζ : (SeparableClosure F)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) :
    Function.Injective (h2ModPowOneToUnramifiedKummer S hSℓ n hζ) := by
  let Sset : Set (HeightOneSpectrum (𝓞 F)) := (S : Set (HeightOneSpectrum (𝓞 F)))
  let N_S := separableUnramifiedFixingSubgroup F Sset
  let m := ℓ ^ n
  have hm_ne : m ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
  have hmU : IsUnit (m : F) := IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hm_ne)
  have hNS_closed : IsClosed (N_S : Set (TauCeti.AbsoluteGaloisGroup F)) :=
    isClosed_separableUnramifiedFixingSubgroup F Sset
  have hInst1 : Subsingleton (H1 N_S (UnitsCoeff F)) :=
    subsingleton_H1_unitsCoeff_of_isClosed F N_S hNS_closed
  have hNS_triv_mu : ∀ (u : N_S) (x : KummerCoeff F m), u • x = x := by
    intro u x
    have hζ_mem_MF : (((ζ : (SeparableClosure F)ˣ) : SeparableClosure F) :
        AlgebraicClosure F) ∈ maximalUnramifiedField F Sset := by
      refine selmer_root_mem_unramifiedOutsideMaximalField hSℓ n (a := 1) (fun _ _ ↦ by simp) ?_
      have hp := congrArg (fun v : (SeparableClosure F)ˣ ↦
        ((v : SeparableClosure F) : AlgebraicClosure F)) hζ.pow_eq_one
      simpa using hp
    have hu_ζ : u.1 • ζ = ζ := smul_units_eq_of_mem_maximalField hζ_mem_MF u.2
    obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_mem_rootsOfUnity x.toMul.2
    apply Additive.toMul.injective
    apply Subtype.ext
    change u.1 • (x.toMul : (SeparableClosure F)ˣ) = x.toMul
    rw [← hk, smul_pow' u.1 ζ k, hu_ζ]
  have hinj_infl : Function.Injective
      (explicitInfl2 (TauCeti.AbsoluteGaloisGroup F) (KummerCoeff F m) N_S) := by
    refine explicitInfl2_injective_of_discreteShortExact (kummerShortExact F m hmU) N_S
      hNS_closed hNS_triv_mu fun b_add β_add hβ_proj hb_fix hδ_fix ↦ ?_
    let b : (SeparableClosure F)ˣ := b_add.toMul
    let β : (SeparableClosure F)ˣ := β_add.toMul
    have hβ_pow : β ^ m = b := by
      rw [← toMul_unitsCoeffPow F m β_add, ← kummerShortExact_proj F m hmU, hβ_proj]
    have hb_MF : ((b : SeparableClosure F) : AlgebraicClosure F) ∈
        maximalUnramifiedField F Sset :=
      mem_maximalField_of_forall_separableFixing fun g hg ↦
        congrArg Units.val (Additive.toMul.injective (hb_fix ⟨g, hg⟩))
    have hδ_MF : ∀ g : TauCeti.AbsoluteGaloisGroup F,
        ∃ δ : (SeparableClosure F)ˣ, δ ^ m = g • b * b⁻¹ ∧
          ((δ : SeparableClosure F) : AlgebraicClosure F) ∈
            maximalUnramifiedField F Sset := fun g ↦ by
      obtain ⟨δ_add, hδ_p, hδ_f⟩ := hδ_fix g
      refine ⟨δ_add.toMul, ?_, mem_maximalField_of_forall_separableFixing fun g' hg' ↦
        congrArg Units.val (Additive.toMul.injective (hδ_f ⟨g', hg'⟩))⟩
      rw [← toMul_unitsCoeffPow F m δ_add, ← kummerShortExact_proj F m hmU, hδ_p, toMul_sub,
        Additive.toMul_smul, div_eq_mul_inv]
    obtain ⟨a, γ, hγ_p, hγ_MF⟩ :=
      exists_unit_and_unramified_root_of_conj_pow S hSℓ n b β hβ_pow hb_MF hδ_MF
    let a_sep : (SeparableClosure F)ˣ :=
      Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a
    refine ⟨⟨Additive.ofMul a_sep,
        fun g ↦ Additive.toMul.injective (smul_units_map_algebraMap g a)⟩,
      Additive.ofMul γ, Additive.toMul.injective ?_,
      fun u ↦ Additive.toMul.injective (smul_units_eq_of_mem_maximalField hγ_MF u.2)⟩
    rw [kummerShortExact_proj, toMul_unitsCoeffPow, toMul_sub, toMul_ofMul, toMul_ofMul,
      hγ_p, div_eq_mul_inv]
  intro x₁ x₂ h
  exact (explicitMap2Equiv _ _ _ _
    (separableUnramifiedQuotientEquiv F (S : Set (HeightOneSpectrum (𝓞 F))))
    (modPowOneEquivFixedKummerCoeff hSℓ n hζ)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (modPowOneEquivFixedKummerCoeff_smul hSℓ n hζ)).injective
    (hinj_infl (congrArg Subtype.val h))

/-- Under `Subsingleton (ClassGroup ((S : Set _).integer F))`, `h2ModPowOneToUnramifiedKummer`
maps a degree-two class to `0` if and only if the class is `0`. -/
@[scoped simp]
theorem h2ModPowOneToUnramifiedKummer_eq_zero_iff {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    [Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F))]
    (n : ℕ) {ζ : (SeparableClosure F)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ n))
    (x : H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n)) :
    h2ModPowOneToUnramifiedKummer S hSℓ n hζ x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ (h2ModPowOneToUnramifiedKummer_injective S hSℓ n hζ)

/-- **Principal-$S$-Class Finiteness and Hasse–Brauer–Noether Cardinality Bound on Weight-1 $H^2$**:
when `Subsingleton (ClassGroup ((S : Set _).integer F))`, continuous cohomology
`H2 (sRamifiedGaloisGroup F S) (ModPowTateTwist χ 1 n)` is finite, and for odd `ℓ ≠ 2`
its cardinality is at most `(ℓ ^ n) ^ (S.card - 1)`. -/
theorem finite_and_card_le_h2_modPowOne_of_subsingleton_sClassGroup
    {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    [Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F))] (n : ℕ) :
    Finite (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n)) ∧
    (ℓ ≠ 2 →
      Nat.card (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
        (ModPowTateTwist
          (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n)) ≤
        (ℓ ^ n) ^ (S.card - 1)) := by
  have hm_ne : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
  have hInst1 : NeZero (ℓ ^ n) := ⟨hm_ne⟩
  have hInst2 : IsUnit ((ℓ ^ n : ℕ) : SeparableClosure F) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hm_ne)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure F) (ℓ ^ n)
  obtain ⟨ζu, hζu⟩ := hζ.isUnit hm_ne
  have hζu_prim : IsPrimitiveRoot ζu (ℓ ^ n) :=
    IsPrimitiveRoot.coe_units_iff.mp (hζu ▸ hζ)
  have hinj := h2ModPowOneToUnramifiedKummer_injective S hSℓ n hζu_prim
  have hInst3 : Finite (unramifiedOutsideH2Kummer F S (ℓ ^ n)) :=
    finite_unramifiedOutsideH2Kummer F S hm_ne
  have hfin : Finite (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n)) :=
    Finite.of_injective _ hinj
  refine ⟨hfin, fun hodd ↦ ?_⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv⟩ := (nonempty_and_finite_primesAboveSet F ℓ).1
    exact ⟨v, Finset.mem_coe.mp (hSℓ hv)⟩
  have hm_odd : Odd (ℓ ^ n) := (hℓ.out.odd_of_ne_two hodd).pow
  have hcard_kum : Nat.card (unramifiedOutsideH2Kummer F S (ℓ ^ n)) = (ℓ ^ n) ^ (S.card - 1) :=
    natCard_unramifiedOutsideH2Kummer_of_nonempty_of_odd F hS_ne hm_odd
  rw [← hcard_kum]
  exact Nat.card_le_card_of_injective _ hinj

/-- **Bombieri–Gubler Finite-$S$ Enlargement Finiteness for Weight-1 Mod-`ℓ^n` $H^2$**:
every finite set `S₀` containing `primesAboveSet F ℓ` is contained in a finite set `S ⊇ S₀` on
which `ClassGroup ((S : Set _).integer F)` is trivial and
`H2 (sRamifiedGaloisGroup F S) (ModPowTateTwist χ 1 n)` is finite for all `n : ℕ`. -/
theorem exists_finset_superset_finite_h2_modPowOne
    {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (F : Type) [Field F] [NumberField F]
    (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (hS₀ : primesAboveSet F ℓ ⊆ (S₀ : Set (HeightOneSpectrum (𝓞 F)))) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), S₀ ⊆ S ∧
      primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F))) ∧
      ∀ (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F)))) (n : ℕ),
        Finite (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
          (ModPowTateTwist
            (sRamifiedCyclotomicChar ℓ F
              (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 n)) := by
  obtain ⟨S, hsub, hpir⟩ :=
    IsDedekindDomain.exists_finset_superset_isPrincipalIdealRing_integer F S₀
  have hInst1 : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) :=
    TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp hpir
  exact ⟨S, hsub, hS₀.trans (Finset.coe_subset.mpr hsub), fun hSℓ n ↦
    (finite_and_card_le_h2_modPowOne_of_subsingleton_sClassGroup S hSℓ n).1⟩

private theorem subsingleton_h2_modPowOne_levelOne_of_card_le_one
    {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hodd : ℓ ≠ 2) {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hcard : S.card ≤ 1)
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    [Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F))] :
    Subsingleton (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 1)) := by
  obtain ⟨hfin, hle⟩ := finite_and_card_le_h2_modPowOne_of_subsingleton_sClassGroup S hSℓ 1
  have hInst1 := hfin
  have hle1 : Nat.card (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1 1)) ≤
      1 := by
    have h0 : S.card - 1 = 0 := Nat.sub_eq_zero_of_le hcard
    simpa [h0] using hle hodd
  exact Finite.card_le_one_iff_subsingleton.mp hle1

/-- **Single-Place Weight-1 $\ell$-adic Étale $H^2$ Vanishing**:
for an odd prime `ℓ ≠ 2`, if `S.card ≤ 1` and `Subsingleton (ClassGroup ((S : Set _).integer F))`,
then `H2 (sRamifiedGaloisGroup F S) (PadicTateTwist χ 1)` is a `Subsingleton` (and hence
`Finite`). -/
theorem subsingleton_h2_padicTateTwist_one_of_card_le_one
    {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hodd : ℓ ≠ 2) {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hcard : S.card ≤ 1)
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    [Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 F))).integer F))] :
    Subsingleton (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (PadicTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) 1)) :=
  (subsingleton_h2_padicTateTwist_of_subsingleton_modPow_one ℓ S hSℓ 1
    (subsingleton_h2_modPowOne_levelOne_of_card_le_one hodd S hcard hSℓ)).2.1

end PrincipalSClassBrauerInjection

/-! ### 2. Unconditional All-Weight Cyclotomic and Rational Higher-Twist $H^2$ Vanishing -/

section CyclotomicHigherTwistVanishing

private theorem subsingleton_h2_modPow_of_set_eq {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {E : Type u} [Field E] [NumberField E]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))} (hEq : S₁ = S₂)
    (hS₁ : primesAboveSet E ℓ ⊆ S₁) (hS₂ : primesAboveSet E ℓ ⊆ S₂) (i : ℤ) (n : ℕ)
    [hsub : Subsingleton (H2 (sRamifiedGaloisGroup E S₁)
      (ModPowTateTwist (sRamifiedCyclotomicChar ℓ E S₁ hS₁) i n))] :
    Subsingleton (H2 (sRamifiedGaloisGroup E S₂)
      (ModPowTateTwist (sRamifiedCyclotomicChar ℓ E S₂ hS₂) i n)) := by
  subst hEq
  exact hsub

private theorem subsingleton_h2_padic_of_set_eq {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {E : Type u} [Field E] [NumberField E]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 E))} (hEq : S₁ = S₂)
    (hS₁ : primesAboveSet E ℓ ⊆ S₁) (hS₂ : primesAboveSet E ℓ ⊆ S₂) (i : ℤ)
    [hsub : Subsingleton (H2 (sRamifiedGaloisGroup E S₁)
      (PadicTateTwist (sRamifiedCyclotomicChar ℓ E S₁ hS₁) i))] :
    Subsingleton (H2 (sRamifiedGaloisGroup E S₂)
      (PadicTateTwist (sRamifiedCyclotomicChar ℓ E S₂ hS₂) i)) := by
  subst hEq
  exact hsub

private lemma card_primesAboveFinset_le_one_of_cyclotomic_rat
    {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] (E : Type) [Field E] [NumberField E]
    [hcyc : IsCyclotomicExtension {ℓ} ℚ E] :
    (primesAboveFinset E ℓ).card ≤ 1 := by
  have hlies : ∀ w ∈ primesAboveFinset E ℓ, w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := by
    intro w hw
    have hm : w ∈ (primesAboveFinset E ℓ : Set (HeightOneSpectrum (𝓞 E))) := Finset.mem_coe.mpr hw
    rw [coe_primesAboveFinset E ℓ] at hm
    rw [Ideal.liesOver_iff]
    refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime ℓ)
      (w.isPrime.under ℤ).ne_top ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact mem_primesAboveSet_iff.mp hm
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  have hInst1 := hlies w₁ hw₁
  have hInst2 := hlies w₂ hw₂
  have hcyc1 : IsCyclotomicExtension {ℓ ^ (0 + 1)} ℚ E := by simpa using hcyc
  exact HeightOneSpectrum.ext
    ((IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver ℓ 0 E hcyc1.zeta_spec
      w₁.asIdeal).trans
      (IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver ℓ 0 E hcyc1.zeta_spec
        w₂.asIdeal).symm)

private def h2ModPowLevelOneUntwistEquiv {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    {E : Type u} [Field E] [NumberField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S)
    {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ) (i : ℤ) :
    H2 (sRamifiedGaloisGroup E S)
      (ModPowTateTwist (sRamifiedCyclotomicChar ℓ E S hSℓ) i 1) ≃+
    H2 (sRamifiedGaloisGroup E S)
      (ModPowTateTwist (sRamifiedCyclotomicChar ℓ E S hSℓ) 1 1) := by
  let G_E := sRamifiedGaloisGroup E S
  let χ_E := sRamifiedCyclotomicChar ℓ E S hSℓ
  have hχ_triv : ∀ g : G_E, PadicInt.toZModPow 1 (χ_E g : ℤ_[ℓ]) = 1 := by
    intro g
    obtain ⟨σ, hσ⟩ := surjective_sRamifiedMk E S g
    let σEg : Gal(AlgebraicClosure E/E) := σ
    let ζAlg : AlgebraicClosure E := algebraMap E (AlgebraicClosure E) ζ
    have hζAlg : IsPrimitiveRoot ζAlg (ℓ ^ 1) := by
      rw [pow_one]
      exact hζ.map_of_injective (algebraMap E (AlgebraicClosure E)).injective
    have hfix : σEg ζAlg = ζAlg := σEg.commutes ζ
    have hspec := cyclotomicCharacter.spec ℓ σEg.toRingEquiv ζAlg hζAlg.pow_eq_one
    rw [← localCyclotomicCharacter_apply] at hspec
    change σEg ζAlg = _ at hspec
    rw [hfix] at hspec
    have hpow1 : ζAlg ^ (PadicInt.toZModPow 1 (χ_E g : ℤ_[ℓ])).val = ζAlg ^ 1 := by
      have hc : χ_E g = localCyclotomicCharacter ℓ E σ := by
        rw [← hσ, sRamifiedCyclotomicChar_mk]
      rw [hc, ← hspec, pow_one]
    have h1_lt : 1 < ℓ ^ 1 := by
      rw [pow_one]
      exact hℓ.out.one_lt
    have hInst1 : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hℓ.out.ne_zero⟩
    have hval1 : (PadicInt.toZModPow 1 (χ_E g : ℤ_[ℓ])).val = (1 : ZMod (ℓ ^ 1)).val := by
      rw [ZMod.val_one'' h1_lt.ne']
      exact hζAlg.pow_inj (ZMod.val_lt _) h1_lt hpow1
    exact ZMod.val_injective (ℓ ^ 1) hval1
  let eCoeff : ModPowTateTwist χ_E i 1 ≃+ ModPowTateTwist χ_E 1 1 :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ ModPowTateTwist.ext rfl
      right_inv := fun _ ↦ ModPowTateTwist.ext rfl
      map_add' := fun _ _ ↦ rfl }
  refine explicitMap2Equiv G_E (ModPowTateTwist χ_E i 1) G_E (ModPowTateTwist χ_E 1 1)
    (ContinuousMulEquiv.refl G_E) eCoeff
    continuous_of_discreteTopology continuous_of_discreteTopology fun g x ↦ ?_
  apply ModPowTateTwist.ext
  have h1 : (g • eCoeff x).val = x.val := by
    change (g • (⟨x.val⟩ : ModPowTateTwist χ_E 1 1)).val = x.val
    rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_one, hχ_triv g, one_mul]
  have hi : (eCoeff (g • x)).val = x.val := by
    change (g • x).val = x.val
    rw [ModPowTateTwist.val_smul, charScalar_apply]
    have hpow_mod : PadicInt.toZModPow 1 ((charPow χ_E i g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := by
      rw [charPow_apply]
      rcases Int.eq_nat_or_neg i with ⟨k, rfl | rfl⟩
      · rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, hχ_triv g, one_pow]
      · rw [zpow_neg, zpow_natCast]
        have hmul : PadicInt.toZModPow 1 ((χ_E g ^ k : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
            PadicInt.toZModPow 1 (((χ_E g ^ k)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [Units.val_pow_eq_pow_val, map_pow, hχ_triv g, one_pow, one_mul] at hmul
        exact hmul
    rw [hpow_mod, one_mul]
  exact hi.trans h1.symm

private theorem subsingleton_h2_modPowLevelOne_of_cyclotomic_pid
    {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] (hodd : ℓ ≠ 2)
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {ℓ} ℚ E]
    [IsPrincipalIdealRing (𝓞 E)] (i : ℤ) :
    Subsingleton (H2 (sRamifiedGaloisGroup E (primesAboveSet E ℓ))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ E (primesAboveSet E ℓ) Set.Subset.rfl) i 1)) := by
  let S_E := primesAboveFinset E ℓ
  have hcoe : (S_E : Set (HeightOneSpectrum (𝓞 E))) = primesAboveSet E ℓ :=
    coe_primesAboveFinset E ℓ
  have hSℓ : primesAboveSet E ℓ ⊆ (S_E : Set (HeightOneSpectrum (𝓞 E))) :=
    hcoe.symm ▸ Set.Subset.rfl
  have hcard : S_E.card ≤ 1 := card_primesAboveFinset_le_one_of_cyclotomic_rat E
  have hInst1 : Subsingleton (ClassGroup (𝓞 E)) :=
    TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp inferInstance
  have hInst2 : Subsingleton (ClassGroup ((S_E : Set (HeightOneSpectrum (𝓞 E))).integer E)) :=
    (IsDedekindDomain.integer_extendedHom_surjective E _).subsingleton
  have hInst3 : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have hInst4 := subsingleton_h2_modPowOne_levelOne_of_card_le_one hodd S_E hcard hSℓ
  have hζE : IsPrimitiveRoot (IsCyclotomicExtension.zeta ℓ ℚ E) ℓ :=
    IsCyclotomicExtension.zeta_spec ℓ ℚ E
  have hInst5 : Subsingleton
      (H2 (sRamifiedGaloisGroup E (S_E : Set (HeightOneSpectrum (𝓞 E))))
        (ModPowTateTwist
          (sRamifiedCyclotomicChar ℓ E (S_E : Set (HeightOneSpectrum (𝓞 E))) hSℓ) i 1)) :=
    (h2ModPowLevelOneUntwistEquiv hSℓ hζE i).injective.subsingleton
  exact subsingleton_h2_modPow_of_set_eq hcoe hSℓ Set.Subset.rfl i 1

private lemma instIsCyclotomicExtension_cyclotomicField_rat
    (n : ℕ) [NeZero n] [NeZero ((n : ℕ) : ℚ)] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := by
  let A₁ : Algebra ℚ (CyclotomicField n ℚ) := CyclotomicField.algebra n ℚ
  let A₂ : Algebra ℚ (CyclotomicField n ℚ) := inferInstance
  have halg : A₁ = A₂ :=
    Algebra.algebra_ext A₁ A₂ fun q ↦ RingHom.congr_fun (Subsingleton.elim _ _) q
  exact Eq.mp (congrArg
    (fun inst : Algebra ℚ (CyclotomicField n ℚ) ↦
      @IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ inst) halg)
    (CyclotomicField.isCyclotomicExtension n ℚ)

/-- **Unconditional All-Weight $\ell$-adic Étale $H^2$ Vanishing over Cyclotomic PID Fields**:
for any odd prime `ℓ ≠ 2`, any cyclotomic number field `E / ℚ` with `IsCyclotomicExtension {ℓ} ℚ E`
and `IsPrincipalIdealRing (𝓞 E)`, and **every** integer weight `i : ℤ`,
`H2 (sRamifiedGaloisGroup E (primesAboveSet E ℓ)) (PadicTateTwist χ i)` is a `Subsingleton`
(and therefore `Finite`). -/
theorem subsingleton_h2_padicTateTwist_of_cyclotomic_pid
    {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hodd : ℓ ≠ 2)
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {ℓ} ℚ E]
    [IsPrincipalIdealRing (𝓞 E)] (i : ℤ) :
    Subsingleton (H2 (sRamifiedGaloisGroup E (primesAboveSet E ℓ))
      (PadicTateTwist
        (sRamifiedCyclotomicChar ℓ E (primesAboveSet E ℓ) Set.Subset.rfl) i)) := by
  let S_E := primesAboveFinset E ℓ
  have hcoe : (S_E : Set (HeightOneSpectrum (𝓞 E))) = primesAboveSet E ℓ :=
    coe_primesAboveFinset E ℓ
  have hSℓ : primesAboveSet E ℓ ⊆ (S_E : Set (HeightOneSpectrum (𝓞 E))) :=
    hcoe.symm ▸ Set.Subset.rfl
  have hInst1 := subsingleton_h2_modPowLevelOne_of_cyclotomic_pid (ℓ := ℓ) hodd E i
  have hInst2 := subsingleton_h2_modPow_of_set_eq hcoe.symm Set.Subset.rfl hSℓ i 1
  have hInst3 :=
    (subsingleton_h2_padicTateTwist_of_subsingleton_modPow_one ℓ S_E hSℓ i inferInstance).2.1
  exact subsingleton_h2_padic_of_set_eq hcoe hSℓ Set.Subset.rfl i

/-- **Unconditional All-Weight 3-adic Étale $H^2$ Vanishing and Finiteness over
$\mathbb{Q}(\zeta_3)$**. -/
theorem subsingleton_and_finite_h2_padicTateTwist_cyclotomic_three (i : ℤ) :
    Subsingleton (H2 (sRamifiedGaloisGroup (CyclotomicField 3 ℚ)
        (primesAboveSet (CyclotomicField 3 ℚ) 3))
      (PadicTateTwist (sRamifiedCyclotomicChar 3 (CyclotomicField 3 ℚ)
        (primesAboveSet (CyclotomicField 3 ℚ) 3) Set.Subset.rfl) i)) ∧
    Finite (H2 (sRamifiedGaloisGroup (CyclotomicField 3 ℚ)
        (primesAboveSet (CyclotomicField 3 ℚ) 3))
      (PadicTateTwist (sRamifiedCyclotomicChar 3 (CyclotomicField 3 ℚ)
        (primesAboveSet (CyclotomicField 3 ℚ) 3) Set.Subset.rfl) i)) := by
  have hInst1 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hInst2 : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  have hInst3 := instIsCyclotomicExtension_cyclotomicField_rat 3
  have hInst4 := IsCyclotomicExtension.Rat.three_pid (CyclotomicField 3 ℚ)
  have hsub := subsingleton_h2_padicTateTwist_of_cyclotomic_pid (ℓ := 3) (by decide)
    (CyclotomicField 3 ℚ) i
  exact ⟨hsub, @Finite.of_subsingleton _ hsub⟩

/-- **Unconditional All-Weight 5-adic Étale $H^2$ Vanishing and Finiteness over
$\mathbb{Q}(\zeta_5)$**. -/
theorem subsingleton_and_finite_h2_padicTateTwist_cyclotomic_five (i : ℤ) :
    Subsingleton (H2 (sRamifiedGaloisGroup (CyclotomicField 5 ℚ)
        (primesAboveSet (CyclotomicField 5 ℚ) 5))
      (PadicTateTwist (sRamifiedCyclotomicChar 5 (CyclotomicField 5 ℚ)
        (primesAboveSet (CyclotomicField 5 ℚ) 5) Set.Subset.rfl) i)) ∧
    Finite (H2 (sRamifiedGaloisGroup (CyclotomicField 5 ℚ)
        (primesAboveSet (CyclotomicField 5 ℚ) 5))
      (PadicTateTwist (sRamifiedCyclotomicChar 5 (CyclotomicField 5 ℚ)
        (primesAboveSet (CyclotomicField 5 ℚ) 5) Set.Subset.rfl) i)) := by
  have hInst1 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hInst2 : NeZero ((5 : ℕ) : ℚ) := ⟨by norm_num⟩
  have hInst3 := instIsCyclotomicExtension_cyclotomicField_rat 5
  have hInst4 := IsCyclotomicExtension.Rat.five_pid (CyclotomicField 5 ℚ)
  have hsub := subsingleton_h2_padicTateTwist_of_cyclotomic_pid (ℓ := 5) (by decide)
    (CyclotomicField 5 ℚ) i
  exact ⟨hsub, @Finite.of_subsingleton _ hsub⟩

private theorem fixingSubgroup_fieldRange_index_eq_finrank
    {F A E : Type*} [Field F] [Field A] [Algebra F A] [IsGalois F A]
    [Field E] [Algebra F E] [FiniteDimensional F E] (ι : E →ₐ[F] A) :
    IsOpen (ι.fieldRange.fixingSubgroup : Set (A ≃ₐ[F] A)) ∧
      ι.fieldRange.fixingSubgroup.FiniteIndex ∧
      ι.fieldRange.fixingSubgroup.index = Module.finrank F E := by
  let U : Subgroup (A ≃ₐ[F] A) := ι.fieldRange.fixingSubgroup
  have hInst1 : FiniteDimensional F ι.fieldRange :=
    Module.Finite.equiv ι.equivFieldRange.toLinearEquiv
  have hopen : IsOpen (U : Set (A ≃ₐ[F] A)) := ι.fieldRange.fixingSubgroup_isOpen
  have hInst2 : DiscreteTopology ((A ≃ₐ[F] A) ⧸ U) := QuotientGroup.discreteTopology hopen
  have hcomp : IsCompact (Set.univ : Set ((A ≃ₐ[F] A) ⧸ U)) :=
    Set.range_eq_univ.mpr (QuotientGroup.mk_surjective (s := U)) ▸
      isCompact_range QuotientGroup.continuous_mk
  exact ⟨hopen, Subgroup.finiteIndex_iff_finite_quotient.mpr
    (Set.finite_univ_iff.mp hcomp.finite_of_discrete),
    ι.fieldRange.finrank_eq_fixingSubgroup_index.symm.trans
      ι.equivFieldRange.symm.toLinearEquiv.finrank_eq⟩

/-- **Cyclotomic-PID Descent to $\mathbb{Q}$ Across All Integer Twists**:
for any odd prime `ℓ ≠ 2` whose cyclotomic field `ℚ(ζ_ℓ)` has principal ring of integers,
`H2 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ ℓ)) (PadicTateTwist χ i)` is a `Subsingleton`
(and hence `Finite`) for **every** integer weight `i : ℤ`. -/
theorem subsingleton_h2_padicTateTwist_rat_of_cyclotomic_pid
    {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] (hodd : ℓ ≠ 2)
    (hpid : ∀ (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {ℓ} ℚ E],
      IsPrincipalIdealRing (𝓞 E))
    (i : ℤ) :
    Subsingleton (H2 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ ℓ))
      (PadicTateTwist
        (sRamifiedCyclotomicChar ℓ ℚ (primesAboveSet ℚ ℓ) Set.Subset.rfl) i)) := by
  let S_Q := primesAboveFinset ℚ ℓ
  have hcoeQ : (S_Q : Set (HeightOneSpectrum (𝓞 ℚ))) = primesAboveSet ℚ ℓ :=
    coe_primesAboveFinset ℚ ℓ
  have hSQℓ : primesAboveSet ℚ ℓ ⊆ (S_Q : Set (HeightOneSpectrum (𝓞 ℚ))) :=
    hcoeQ.symm ▸ Set.Subset.rfl
  let Sset : Set (HeightOneSpectrum (𝓞 ℚ)) := (S_Q : Set (HeightOneSpectrum (𝓞 ℚ)))
  let M_Q := maximalUnramifiedField ℚ Sset
  let G_Q := sRamifiedGaloisGroup ℚ Sset
  let χ_Q := sRamifiedCyclotomicChar ℓ ℚ Sset hSQℓ
  have hInst1 : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) ℓ
  have hζ_mem : ζ ∈ M_Q :=
    selmer_root_mem_unramifiedOutsideMaximalField hSQℓ 1 (a := 1) (fun _ _ ↦ by simp)
      (by simpa [pow_one] using hζ.pow_eq_one)
  let E : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {ζ}
  have hInst2 : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral hℓ.out.pos).tower_top)
  have hInst3 : IsCyclotomicExtension {ℓ} ℚ E :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hInst4 : IsGalois ℚ E := IsCyclotomicExtension.isGalois {ℓ} ℚ E
  let instLocal1 : NumberField E := NumberField.of_module_finite ℚ E
  have hInst5 : Algebra.IsIntegral (𝓞 ℚ) (𝓞 E) := Algebra.IsIntegral.tower_top ℤ
  have hInst6 : IsPrincipalIdealRing (𝓞 E) := hpid E
  have hE_le : E ≤ M_Q := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hζ_mem)
  let ι : E →ₐ[ℚ] M_Q := IntermediateField.inclusion hE_le
  let U : Subgroup G_Q := ι.fieldRange.fixingSubgroup
  obtain ⟨hU_open, hU_finIdx, hU_idx⟩ := fixingSubgroup_fieldRange_index_eq_finrank ι
  let instLocal2 : U.FiniteIndex := hU_finIdx
  have hcop : Nat.Coprime U.index (ℓ ^ 1) := by
    rw [hU_idx]
    exact cyclotomic_finrank_coprime_pow ℚ E hℓ.out 1
  have hann : ∀ y : ModPowTateTwist χ_Q i 1, (ℓ ^ 1) • y = 0 := fun y ↦ by
    apply ModPowTateTwist.ext
    change (ℓ ^ 1) • y.val = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hinj_res : Function.Injective (explicitRes2 G_Q (ModPowTateTwist χ_Q i 1) U) :=
    explicitRes2_injective_of_coprime U hU_open hann hcop
  have hSE_eq : HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 E) Sset = primesAboveSet E ℓ := by
    change HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 E) (S_Q : Set _) = _
    rw [hcoeQ]
    exact primesAbove_primesAboveSet E ℓ
  have hSEℓ : primesAboveSet E ℓ ⊆ HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 E) Sset :=
    hSE_eq.symm ▸ Set.Subset.rfl
  let eGroup := unramifiedOutsideBaseChangeEquiv ι
  let χ_E := sRamifiedCyclotomicChar ℓ E
    (HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 E) Sset) hSEℓ
  let eCoeff : ModPowTateTwist χ_E i 1 ≃+ ModPowTateTwist χ_Q i 1 :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ ModPowTateTwist.ext rfl
      right_inv := fun _ ↦ ModPowTateTwist.ext rfl
      map_add' := fun _ _ ↦ rfl }
  have hequiv_smul : ∀ (u : U) (x : ModPowTateTwist χ_E i 1),
      eCoeff (eGroup u • x) = u • eCoeff x := by
    intro u x
    apply ModPowTateTwist.ext
    change (eGroup u • x).val = (u.1 • (⟨x.val⟩ : ModPowTateTwist χ_Q i 1)).val
    rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply, charScalar_apply,
      charPow_apply, charPow_apply, unramifiedOutsideBaseChangeEquiv_cyclotomicChar hSQℓ ι hSEℓ u]
  let eH2U := explicitMap2Equiv
    (sRamifiedGaloisGroup E (HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 E) Sset))
    (ModPowTateTwist χ_E i 1) U (ModPowTateTwist χ_Q i 1)
    eGroup eCoeff continuous_of_discreteTopology continuous_of_discreteTopology hequiv_smul
  have hInst7 := subsingleton_h2_modPowLevelOne_of_cyclotomic_pid (ℓ := ℓ) hodd E i
  have hInst8 : Subsingleton
      (H2 (sRamifiedGaloisGroup E (HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 E) Sset))
        (ModPowTateTwist χ_E i 1)) :=
    subsingleton_h2_modPow_of_set_eq hSE_eq.symm Set.Subset.rfl hSEℓ i 1
  have hInst9 : Subsingleton (H2 U (ModPowTateTwist χ_Q i 1)) := eH2U.symm.injective.subsingleton
  have hInst10 : Subsingleton (H2 G_Q (ModPowTateTwist χ_Q i 1)) := hinj_res.subsingleton
  have hInst11 :=
    (subsingleton_h2_padicTateTwist_of_subsingleton_modPow_one ℓ S_Q hSQℓ i inferInstance).2.1
  exact subsingleton_h2_padic_of_set_eq hcoeQ hSQℓ Set.Subset.rfl i

/-- **Unconditional All-Weight 3-adic Étale $H^2$ Vanishing and Finiteness over $\mathbb{Q}$**:
for **every** integer weight `i : ℤ` (in particular for all Soulé weights `i ≥ 2`),
`H2 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3)) (PadicTateTwist χ i)` is unconditionally
a `Subsingleton` and `Finite` (`0` megatheorems). -/
theorem subsingleton_and_finite_h2_padicTateTwist_rat_three (i : ℤ) :
    Subsingleton (H2 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3))
      (PadicTateTwist
        (sRamifiedCyclotomicChar 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl) i)) ∧
    Finite (H2 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3))
      (PadicTateTwist
        (sRamifiedCyclotomicChar 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl) i)) := by
  have hInst1 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsub := subsingleton_h2_padicTateTwist_rat_of_cyclotomic_pid (ℓ := 3) (by decide)
    (fun E _ _ _ ↦ IsCyclotomicExtension.Rat.three_pid E) i
  exact ⟨hsub, @Finite.of_subsingleton _ hsub⟩

/-- **Unconditional All-Weight 5-adic Étale $H^2$ Vanishing and Finiteness over $\mathbb{Q}$**:
for **every** integer weight `i : ℤ` (in particular for all Soulé weights `i ≥ 2`),
`H2 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 5)) (PadicTateTwist χ i)` is unconditionally
a `Subsingleton` and `Finite` (`0` megatheorems). -/
theorem subsingleton_and_finite_h2_padicTateTwist_rat_five (i : ℤ) :
    Subsingleton (H2 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 5))
      (PadicTateTwist
        (sRamifiedCyclotomicChar 5 ℚ (primesAboveSet ℚ 5) Set.Subset.rfl) i)) ∧
    Finite (H2 (sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 5))
      (PadicTateTwist
        (sRamifiedCyclotomicChar 5 ℚ (primesAboveSet ℚ 5) Set.Subset.rfl) i)) := by
  have hInst1 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hsub := subsingleton_h2_padicTateTwist_rat_of_cyclotomic_pid (ℓ := 5) (by decide)
    (fun E _ _ _ ↦ IsCyclotomicExtension.Rat.five_pid E) i
  exact ⟨hsub, @Finite.of_subsingleton _ hsub⟩

end CyclotomicHigherTwistVanishing

end PaperLib.NumberTheory.Iwasawa.EtaleSelmer

end
