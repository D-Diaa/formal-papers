/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.UnramifiedInflation
public import PaperLib.NumberTheory.Iwasawa.PoitouTatePairing
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula

import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic

/-!
# Global Albert–Brauer–Hasse–Noether Reciprocity and Restricted Cup-Product Duality

Building on `LocalHasseInvariant`, `UnramifiedInflation`, and global Brauer reciprocity in
`TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula`, this module proves the metric
characterization of `TauCeti.inertiaSubgroup ℚ_[q]`, unramified `(1, 1)` cup-inflation
factorization, aligned global-to-local restriction maps over number fields and `ℚ`, archimedean
Brauer vanishing for all primes `p` (including `p = 2`), the unconditional sum-zero law
`∑' v, inv_v (res_v c) = 0` on global `ℤ_[p](1)`, `ℚ_[p](1)`, and `K_𝔭(1)` cohomology,
finite-support reciprocity (`SatisfiesBrauerSumZero`) on $G_{F, S}$ cohomology, and global
Poitou–Tate cup reciprocity (`NumberTheory.SatisfiesGlobalReciprocity`) (Milne, *Class Field
Theory*, Ch. VII–VIII, Neukirch–Schmidt–Wingberg, 2nd ed., Ch. VIII, §1, Kato, *Astérisque* 295).

## Main declarations

* `mem_inertiaSubgroup_padic_iff_norm_sub_lt_one`, `eq_inertiaSubgroup_of_mem_iff_norm_sub_lt_one`,
  `explicitInfl2_eq_zero_of_mem_iff_norm_sub_lt_one`,
  `explicitCup11_mem_range_explicitInfl2_of_unramified`: metric `p`-adic inertia & cup-inflation.
* `fieldToExtIntegralH2`, `fieldToExtPadicH2`, `fieldToExtAdicH2`,
  `infiniteInvAt_modPowH2ToBr_integralProj_eq_zero`,
  `invMap_brBaseChange_rat_padic_eq_finiteInvAt`: Galois restriction, archimedean vanishing & `ℚ`.
* `hasSum_globalCompletionIntegralInv_zero`,
  `summable_and_tsum_globalCompletionPadicInv_eq_zero`,
  `summable_and_tsum_globalCompletionAdicInv_eq_zero`,
  `summable_and_tsum_ratPadicInv_eq_zero`, `summable_and_tsum_ratAdicInv_eq_zero`:
  global `p`-adic and `𝔭`-adic Brauer sum-zero laws.
* `restrictedRamificationGroup`, `restrictedCyclotomicCharacter`, `SatisfiesBrauerSumZero`,
  `satisfiesBrauerSumZero_restrictedPadicH2`, `satisfiesBrauerSumZero_restrictedAdicH2`,
  `satisfiesBrauerSumZero_ratRestrictedPadicH2`, `satisfiesBrauerSumZero_ratRestrictedAdicH2`,
  `satisfiesGlobalReciprocity_unramifiedOutside_cup`: restricted $G_{F, S}$ and cup reciprocity.
-/

public section
noncomputable section

open Filter IntermediateField IsDedekindDomain MulAction NumberField PaperLib.Iwasawa
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist TauCeti TauCeti.ContCohomology ValuativeRel
open scoped NumberField Topology

namespace PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw

/-! ### 1. Metric Characterization of `p`-Adic Inertia and Unramified Cup-Inflation -/

section MetricInertiaAndCupInflation

private lemma padicAlgCl_norm_finset_sum_lt_one (q : ℕ) [Fact q.Prime] {α : Type*}
    (s : Finset α) (f : α → AlgebraicClosure ℚ_[q]) (hf : ∀ a ∈ s, ‖f a‖ < 1) :
    ‖∑ a ∈ s, f a‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (PadicAlgCl.isNonarchimedean q _ _).trans_lt <|
      max_lt (hf a (Finset.mem_insert_self a t))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma padicAlgCl_norm_one_sub_pow_lt_one (q : ℕ) [Fact q.Prime]
    {ζ : AlgebraicClosure ℚ_[q]} (hζ_le : ‖ζ‖ ≤ 1) (hζ_sub : ‖ζ - 1‖ < 1) :
    ∀ k : ℕ, ‖1 - ζ ^ k‖ < 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : 1 - ζ ^ (k + 1) = (1 - ζ) + ζ * (1 - ζ ^ k) := by
      rw [pow_succ']
      ring
    rw [hid]
    refine (PadicAlgCl.isNonarchimedean q _ _).trans_lt (max_lt ?_ ?_)
    · rwa [norm_sub_rev]
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hζ_le).trans_lt ih

private lemma intermediateField_norm_eq_algebraicExtensionNormedField (q : ℕ) [Fact q.Prime]
    (L : IntermediateField ℚ_[q] (AlgebraicClosure ℚ_[q])) (y : L) :
    ‖(y : AlgebraicClosure ℚ_[q])‖ =
      @Norm.norm L (algebraicExtensionNormedField ℚ_[q] L).toNorm y := by
  let av : AbsoluteValue L ℝ :=
    { toFun := fun z ↦ ‖(z : AlgebraicClosure ℚ_[q])‖
      map_mul' := fun z₁ z₂ ↦ norm_mul (z₁ : AlgebraicClosure ℚ_[q]) (z₂ : AlgebraicClosure ℚ_[q])
      nonneg' := fun z ↦ norm_nonneg (z : AlgebraicClosure ℚ_[q])
      eq_zero' := fun z ↦ norm_eq_zero.trans ZeroMemClass.coe_eq_zero
      add_le' := fun z₁ z₂ ↦
        norm_add_le (z₁ : AlgebraicClosure ℚ_[q]) (z₂ : AlgebraicClosure ℚ_[q]) }
  refine algebraicExtensionNormedField_norm_unique (K := ℚ_[q]) (f := av) (fun a ↦ ?_) y
  change ‖(algebraMap ℚ_[q] L a : AlgebraicClosure ℚ_[q])‖ =
    (normalizedAbsoluteValue ℚ_[q] a : ℝ)
  have hcoe : (algebraMap ℚ_[q] L a : AlgebraicClosure ℚ_[q]) = (a : AlgebraicClosure ℚ_[q]) := rfl
  rw [hcoe, PadicAlgCl.norm_extends q a]
  have hnn : ((normalizedAbsoluteValue ℚ_[q] a : NNReal) : ℝ) = (‖a‖₊ : ℝ) :=
    congrArg NNReal.toReal (Padic.normalizedAbsoluteValue_eq_nnnorm q a)
  rw [coe_nnNorm] at hnn
  exact_mod_cast hnn.symm

/-- **Metric Characterization of `TauCeti.inertiaSubgroup ℚ_[q]`**: an automorphism in
`Field.absoluteGaloisGroup ℚ_[q]` lies in `inertiaSubgroup ℚ_[q]` if and only if it acts trivially
modulo the open unit ball on the closed unit ball of `AlgebraicClosure ℚ_[q]`. -/
theorem mem_inertiaSubgroup_padic_iff_norm_sub_lt_one (q : ℕ) [hq : Fact q.Prime]
    (σ : Field.absoluteGaloisGroup ℚ_[q]) :
    σ ∈ inertiaSubgroup ℚ_[q] ↔
      ∀ x : AlgebraicClosure ℚ_[q], ‖x‖ ≤ 1 → ‖σ.toRingEquiv x - x‖ < 1 := by
  constructor
  · intro hσ x hx
    have : FiniteDimensional ℚ_[q] ℚ_[q]⟮x⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    let L : IntermediateField ℚ_[q] (AlgebraicClosure ℚ_[q]) :=
      normalClosure ℚ_[q] ℚ_[q]⟮x⟯ (AlgebraicClosure ℚ_[q])
    have : FiniteDimensional ℚ_[q] L :=
      normalClosure.is_finiteDimensional ℚ_[q] ℚ_[q]⟮x⟯ (AlgebraicClosure ℚ_[q])
    have : Normal ℚ_[q] L := normalClosure.normal ℚ_[q] ℚ_[q]⟮x⟯ (AlgebraicClosure ℚ_[q])
    let instVal : ValuativeRel L := algebraicExtensionValuativeRel ℚ_[q] L
    let instTop : TopologicalSpace L := algebraicExtensionNormedFieldTopology ℚ_[q] L
    have : IsNonarchimedeanLocalField L := finiteExtension_isNonarchimedeanLocalField ℚ_[q] L
    have : ValuativeExtension ℚ_[q] L := algebraicExtension_valuativeExtension ℚ_[q] L
    have hxL : x ∈ L :=
      IntermediateField.le_normalClosure (ℚ_[q]⟮x⟯)
        (IntermediateField.mem_adjoin_simple_self ℚ_[q] x)
    let y : L := ⟨x, hxL⟩
    have hnorm1 : @Norm.norm L (algebraicExtensionNormedField ℚ_[q] L).toNorm 1 = 1 := by
      let instNorm := algebraicExtensionNormedField ℚ_[q] L
      exact norm_one
    have hy_norm : @Norm.norm L (algebraicExtensionNormedField ℚ_[q] L).toNorm y ≤ 1 := by
      rwa [← intermediateField_norm_eq_algebraicExtensionNormedField q L y]
    have hy_int : y ∈ 𝒪[L] := by
      rw [Valuation.mem_integer_iff, ← map_one (valuation L), ← (valuation L).vle_iff_le,
        algebraicExtensionValuativeRel_vle_iff, hnorm1]
      exact hy_norm
    let σ' : Gal(AlgebraicClosure ℚ_[q]/ℚ_[q]) := σ
    have hram := restrictNormal_mem_lowerRamificationGroup_zero L (K := ℚ_[q]) (σ := σ') hσ
    rw [LocalFieldsRamification.mem_lowerRamificationGroup_iff] at hram
    set τ := AlgEquiv.restrictNormal σ' L with hτ_def
    have hmem_max : τ • (⟨y, hy_int⟩ : 𝒪[L]) - ⟨y, hy_int⟩ ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
      simpa using hram ⟨y, hy_int⟩
    have hval_lt : valuation L (((τ • (⟨y, hy_int⟩ : 𝒪[L]) - ⟨y, hy_int⟩ : 𝒪[L]) : L)) < 1 :=
      Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hmem_max
    have hnorm_L_lt : @Norm.norm L (algebraicExtensionNormedField ℚ_[q] L).toNorm
        (((τ • (⟨y, hy_int⟩ : 𝒪[L]) - ⟨y, hy_int⟩ : 𝒪[L]) : L)) < 1 := by
      by_contra hge
      have hle := not_lt.mp hge
      have hvle : (1 : L) ≤ᵥ (((τ • (⟨y, hy_int⟩ : 𝒪[L]) - ⟨y, hy_int⟩ : 𝒪[L]) : L)) := by
        rw [algebraicExtensionValuativeRel_vle_iff, hnorm1]
        exact hle
      exact hval_lt.not_ge (by simpa using (valuation L).vle_iff_le.mp hvle)
    have hcoe_eq :
        ((((τ • (⟨y, hy_int⟩ : 𝒪[L]) - ⟨y, hy_int⟩ : 𝒪[L]) : L) : AlgebraicClosure ℚ_[q])) =
          σ.toRingEquiv x - x := by
      rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, AlgEquiv.coe_smul_integerRing,
        hτ_def, AlgEquiv.restrictNormal_apply]
      rfl
    rwa [← intermediateField_norm_eq_algebraicExtensionNormedField q L, hcoe_eq] at hnorm_L_lt
  · intro h
    rw [mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self, Padic.natCard_residueField q]
    intro x f hf hxf
    change σ.toRingEquiv x = x
    rcases eq_or_ne x 0 with rfl | hx0
    · exact map_zero _
    · let M : ℕ := q ^ f - 1
      have hqf_gt : 1 < q ^ f := one_lt_pow₀ hq.out.one_lt hf
      have hM0 : M ≠ 0 := Nat.sub_ne_zero_of_lt hqf_gt
      have hM_add : M + 1 = q ^ f := Nat.sub_add_cancel hqf_gt.le
      have hxM : x ^ M = 1 :=
        mul_left_cancel₀ hx0 (by rw [← pow_succ', hM_add, hxf, mul_one])
      have hx_norm : ‖x‖ = 1 := by
        have hp1 : ‖x‖ ^ M = 1 := by rw [← norm_pow, hxM, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) hM0).mp hp1
      let y : AlgebraicClosure ℚ_[q] := σ.toRingEquiv x
      have hyM : y ^ M = 1 := by
        dsimp only [y]
        rw [← map_pow, hxM, map_one]
      by_contra hyx
      let ζ : AlgebraicClosure ℚ_[q] := y * x⁻¹
      have hζM : ζ ^ M = 1 := by rw [mul_pow, hyM, inv_pow, hxM, inv_one, mul_one]
      have hζ_norm : ‖ζ‖ = 1 := by
        have hp1 : ‖ζ‖ ^ M = 1 := by rw [← norm_pow, hζM, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hM0).mp hp1
      have hζ1 : ζ ≠ 1 := fun h1 ↦ hyx <| by
        have hmul := congrArg (· * x) h1
        simpa [ζ, y, inv_mul_cancel_right₀ hx0] using hmul
      have hζ_sub : ‖ζ - 1‖ < 1 := by
        have hsub : ζ - 1 = (y - x) * x⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hx0]
        rw [hsub, norm_mul, norm_inv, hx_norm, inv_one, mul_one]
        exact h x hx_norm.le
      have hsum0 : ∑ i ∈ Finset.range M, ζ ^ i = 0 := by
        have hgm := geom_sum_mul ζ M
        rw [hζM, sub_self] at hgm
        exact (mul_eq_zero.mp hgm).resolve_right (sub_ne_zero.mpr hζ1)
      have hM_eq : (M : AlgebraicClosure ℚ_[q]) = ∑ i ∈ Finset.range M, (1 - ζ ^ i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one, hsum0, sub_zero]
      have hM_lt : ‖(M : AlgebraicClosure ℚ_[q])‖ < 1 := by
        rw [hM_eq]
        exact padicAlgCl_norm_finset_sum_lt_one q (Finset.range M) _ fun i _ ↦
          padicAlgCl_norm_one_sub_pow_lt_one q hζ_norm.le hζ_sub i
      have hM_padic_lt : ‖((M : ℤ) : ℤ_[q])‖ < 1 := by
        change ‖(((M : ℤ) : ℤ_[q]) : ℚ_[q])‖ < 1
        rw [PadicInt.coe_intCast, Int.cast_natCast, ← PadicAlgCl.norm_extends q (M : ℚ_[q])]
        have hcast : ((M : ℚ_[q]) : AlgebraicClosure ℚ_[q]) = (M : AlgebraicClosure ℚ_[q]) :=
          map_natCast (algebraMap ℚ_[q] (AlgebraicClosure ℚ_[q])) M
        rwa [hcast]
      have hdvd : q ∣ M :=
        Int.ofNat_dvd.mp ((PadicInt.norm_int_lt_one_iff_dvd (M : ℤ)).mp hM_padic_lt)
      have hdvd1 : q ∣ 1 := by
        have h1 : 1 = q ^ f - M := by omega
        rw [h1]
        exact Nat.dvd_sub (dvd_pow_self q hf) hdvd
      exact hq.out.not_dvd_one hdvd1

/-- Any subgroup of `Field.absoluteGaloisGroup ℚ_[q]` cut out by `‖σ x - x‖ < 1` on `‖x‖ ≤ 1`
coincides with `TauCeti.inertiaSubgroup ℚ_[q]`. -/
theorem eq_inertiaSubgroup_of_mem_iff_norm_sub_lt_one {q : ℕ} [Fact q.Prime]
    (I : Subgroup (Field.absoluteGaloisGroup ℚ_[q]))
    (hI : ∀ σ : Field.absoluteGaloisGroup ℚ_[q],
      σ ∈ I ↔ ∀ x : AlgebraicClosure ℚ_[q], ‖x‖ ≤ 1 → ‖σ.toRingEquiv x - x‖ < 1) :
    I = inertiaSubgroup ℚ_[q] := by
  ext σ
  exact (hI σ).trans (mem_inertiaSubgroup_padic_iff_norm_sub_lt_one q σ).symm

private lemma coprime_ringChar_padic_of_ne {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hqp : q ≠ p) : p.Coprime (ringChar 𝓀[ℚ_[q]]) := by
  have hchar : ringChar 𝓀[ℚ_[q]] = q := by
    have hprime : (ringChar 𝓀[ℚ_[q]]).Prime := CharP.prime_ringChar 𝓀[ℚ_[q]]
    have hcard : Nat.card 𝓀[ℚ_[q]] = q := Padic.natCard_residueField q
    let instFin : Fintype 𝓀[ℚ_[q]] := Fintype.ofFinite 𝓀[ℚ_[q]]
    obtain ⟨n, _, hpow⟩ := FiniteField.card 𝓀[ℚ_[q]] (ringChar 𝓀[ℚ_[q]])
    rw [← Nat.card_eq_fintype_card, hcard] at hpow
    have hdvd : ringChar 𝓀[ℚ_[q]] ∣ q := by
      have hdvd_pow : ringChar 𝓀[ℚ_[q]] ∣ ringChar 𝓀[ℚ_[q]] ^ (n : ℕ) := dvd_pow_self _ n.ne_zero
      rwa [← hpow] at hdvd_pow
    exact (Nat.prime_dvd_prime_iff_eq hprime hq.out).mp hdvd
  rw [hchar]
  exact hp.out.coprime_iff_not_dvd.mpr fun h ↦
    hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h).symm

/-- Degree-two inflation from `G_{ℚ_q} ⧸ I` into `AdicTateTwist` vanishes identically at every
rational prime `q ≠ p` and nonzero twist `r ≠ 0` for any normal subgroup `I` cut out by the metric
inertia congruence `‖σ x - x‖ < 1` on `‖x‖ ≤ 1`. -/
theorem explicitInfl2_eq_zero_of_mem_iff_norm_sub_lt_one (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K))
    (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) (hqp : q ≠ p) {r : ℤ} (hr : r ≠ 0)
    (I : Subgroup (Field.absoluteGaloisGroup ℚ_[q])) [I.Normal]
    (hI : ∀ σ : Field.absoluteGaloisGroup ℚ_[q],
      σ ∈ I ↔ ∀ x : AlgebraicClosure ℚ_[q], ‖x‖ ≤ 1 → ‖σ.toRingEquiv x - x‖ < 1)
    (u : H2 (Field.absoluteGaloisGroup ℚ_[q] ⧸ I)
      (FixedPoints.addSubgroup I
        (AdicTateTwist p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p ℚ_[q]) r))) :
    explicitInfl2 (Field.absoluteGaloisGroup ℚ_[q])
      (AdicTateTwist p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p ℚ_[q]) r) I u = 0 := by
  have heq := eq_inertiaSubgroup_of_mem_iff_norm_sub_lt_one I hI
  subst heq
  exact explicitInfl2_inertiaSubgroup_adicTateTwist_eq_zero p 𝔭 hp𝔭
    (coprime_ringChar_padic_of_ne hqp) hr u

/-- **Unramified `(1, 1)` Cup-Inflation Factorization**: for any normal subgroup `N` of a
topological group `G` and jointly continuous `G`-equivariant pairing `μ : M →+ A →+ P`, the `(1, 1)`
cup product of two `N`-unramified classes in `ker(explicitRes1)` lies in `range(explicitInfl2)`. -/
theorem explicitCup11_mem_range_explicitInfl2_of_unramified
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
      [DistribMulAction G M] [ContinuousSMul G M]
    (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
      [DistribMulAction G A] [ContinuousSMul G A]
    (P : Type*) [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
      [DistribMulAction G P] [ContinuousSMul G P]
    (N : Subgroup G) [N.Normal]
    (μ : M →+ A →+ P) (hμ : Continuous fun x : M × A ↦ μ x.1 x.2)
    (hequiv : ∀ (g : G) (m : M) (a : A), μ (g • m) (g • a) = g • μ m a)
    {a : H1 G M} (ha : a ∈ (explicitRes1 G M N).ker)
    {b : H1 G A} (hb : b ∈ (explicitRes1 G A N).ker) :
    explicitCup11 G M A P μ hμ hequiv a b ∈ (explicitInfl2 G P N).range := by
  rw [← explicitInfRes_exact G M N] at ha
  rw [← explicitInfRes_exact G A N] at hb
  rcases ha with ⟨a₀, rfl⟩
  rcases hb with ⟨b₀, rfl⟩
  refine ⟨explicitCup11 (G ⧸ N)
      (FixedPoints.addSubgroup N M) (FixedPoints.addSubgroup N A) (FixedPoints.addSubgroup N P)
      (Subgroup.fixedPointsPairing N μ (fun n ↦ hequiv (n : G)))
      (Subgroup.continuous_fixedPointsPairing N μ (fun n ↦ hequiv (n : G)) hμ)
      (Subgroup.fixedPointsPairing_quotient_smul N μ hequiv) a₀ b₀, ?_⟩
  exact explicitInfl2_explicitCup11 G M A P N μ hμ hequiv a₀ b₀

end MetricInertiaAndCupInflation

/-! ### 2. Aligned Compatible Root Towers, Galois Restriction, Archimedean Vanishing, and `ℚ` -/

section LocalizationAndArchimedean

/-- Chosen compatible tower of primitive $p^n$-th roots of unity in `SeparableClosure F` for any
characteristic-zero field `F`. -/
@[expose]
def chosenGlobalCompatibleRoots (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharZero F] :
    ℕ → SeparableClosure F :=
  Classical.choose (exists_isCompatibleRootTower p (SeparableClosure F))

theorem isCompatibleRootTower_chosenGlobalCompatibleRoots (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [CharZero F] :
    IsCompatibleRootTower p (chosenGlobalCompatibleRoots p F) :=
  Classical.choose_spec (exists_isCompatibleRootTower p (SeparableClosure F))

/-- Local compatible $p^n$-th root tower in `SeparableClosure (v.adicCompletion F)` aligned with
`chosenGlobalCompatibleRoots p F` via `separableClosureAlgHom F (v.adicCompletion F)`. -/
@[expose]
def alignedCompletionCompatibleRoots (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : ℕ → SeparableClosure (v.adicCompletion F) :=
  fun n ↦ separableClosureAlgHom F (v.adicCompletion F) (chosenGlobalCompatibleRoots p F n)

theorem isCompatibleRootTower_alignedCompletionRoots (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    IsCompatibleRootTower p (alignedCompletionCompatibleRoots p F v) :=
  (isCompatibleRootTower_chosenGlobalCompatibleRoots p F).map
    (separableClosureAlgHom F (v.adicCompletion F)).injective

/-- Local compatible $p^n$-th root tower in `SeparableClosure ℚ_[(q : ℕ)]` aligned with
`chosenGlobalCompatibleRoots p ℚ` via `separableClosureAlgHom ℚ ℚ_[(q : ℕ)]`. -/
@[expose] def alignedRatPadicCompatibleRoots (p : ℕ) [Fact p.Prime] (q : Nat.Primes) :
    ℕ → SeparableClosure ℚ_[(q : ℕ)] :=
  fun n ↦ separableClosureAlgHom ℚ ℚ_[(q : ℕ)] (chosenGlobalCompatibleRoots p ℚ n)

theorem isCompatibleRootTower_alignedRatPadicRoots (p : ℕ) [Fact p.Prime]
    (q : Nat.Primes) :
    IsCompatibleRootTower p (alignedRatPadicCompatibleRoots p q) :=
  (isCompatibleRootTower_chosenGlobalCompatibleRoots p ℚ).map
    (separableClosureAlgHom ℚ ℚ_[(q : ℕ)]).injective

/-- `ℤ_[p]`-linear Galois restriction map on `IntegralTateH2` along any field extension `L / F`. -/
@[expose]
def fieldToExtIntegralH2 (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [Field L] [Algebra F L]
    (r : ℤ) :
    IntegralTateH2 (Field.absoluteGaloisGroup F)
        (continuousLocalCyclotomicCharacter p F) r →ₗ[ℤ_[p]]
      IntegralTateH2 (Field.absoluteGaloisGroup L)
        (continuousLocalCyclotomicCharacter p L) r where
  toFun x :=
    ⟨explicitMap2 (Field.absoluteGaloisGroup F)
      (PadicTateLine (continuousLocalCyclotomicCharacter p F) r)
      (Field.absoluteGaloisGroup L) (PadicTateLine (continuousLocalCyclotomicCharacter p L) r)
      (Field.absoluteGaloisGroup.map (algebraMap F L)) ⟨⟨fun y ↦ ⟨y.val⟩, rfl⟩, fun _ _ ↦ rfl⟩
      ((PadicTateLine.toPadicIntHomeomorph _ r).symm.continuous.comp
        (PadicTateLine.toPadicIntHomeomorph _ r).continuous)
      (fun g y ↦ PadicTateLine.ext <| by
        change ((Field.absoluteGaloisGroup.map (algebraMap F L) g) • y).val =
          (g • (⟨y.val⟩ : PadicTateLine (continuousLocalCyclotomicCharacter p L) r)).val
        rw [PadicTateLine.val_smul, PadicTateLine.val_smul]
        simp only [charPow_apply, continuousLocalCyclotomicCharacter_apply,
          localCyclotomicCharacter_map]) x.val⟩
  map_add' x y := IntegralTateH2.ext (map_add _ x.val y.val)
  map_smul' c x := by
    rcases x with ⟨vx⟩
    induction vx using QuotientAddGroup.induction_on with
    | H z =>
      ext1
      simp only [RingHom.id_apply]
      rw [IntegralTateH2.val_smul, IntegralTateH2.val_smul]
      erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
      erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
      rfl

/-- `ℚ_[p]`-linear contravariant pullback on `PadicTateH2` along `ψ : H →ₜ* G`. -/
@[expose] def pullbackPadicH2 {p : ℕ} [Fact p.Prime] {G H : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [Group H] [TopologicalSpace H] [ContinuousMul H]
    {χG : G →ₜ* ℤ_[p]ˣ} {χH : H →ₜ* ℤ_[p]ˣ} (ψ : H →ₜ* G) (hχ : ∀ h : H, χG (ψ h) = χH h)
    (r : ℤ) : PadicTateH2 G χG r →ₗ[ℚ_[p]] PadicTateH2 H χH r where
  toFun x :=
    ⟨explicitMap2 G (PadicTateVector χG r) H (PadicTateVector χH r) ψ
      ⟨⟨fun y ↦ ⟨y.val⟩, rfl⟩, fun _ _ ↦ rfl⟩
      (continuous_induced_rng.mpr continuous_induced_dom :
        Continuous (⟨⟨fun y ↦ ⟨y.val⟩, rfl⟩, fun _ _ ↦ rfl⟩ :
          PadicTateVector χG r →+ PadicTateVector χH r))
      (fun h y ↦ PadicTateVector.ext <| by
        change (((χG (ψ h) ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * y.val =
          (((χH h ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * y.val
        rw [hχ h]) x.val⟩
  map_add' x y := PadicTateH2.ext (map_add _ x.val y.val)
  map_smul' c x := by
    rcases x with ⟨vx⟩
    induction vx using QuotientAddGroup.induction_on with
    | H z =>
      ext1
      simp only [RingHom.id_apply]
      erw [PadicTateH2.val_smul, PadicTateH2.val_smul,
        explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
      erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
      rfl

/-- `𝔭.adicCompletion K`-linear contravariant pullback on `AdicTateCohomologyH2` along `ψ`. -/
@[expose] def pullbackAdicH2 (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {G H : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Group H] [TopologicalSpace H] [ContinuousMul H]
    {χG : G →ₜ* ℤ_[p]ˣ} {χH : H →ₜ* ℤ_[p]ˣ} (ψ : H →ₜ* G) (hχ : ∀ h : H, χG (ψ h) = χH h)
    (r : ℤ) :
    AdicTateCohomologyH2 p 𝔭 hp𝔭 G χG r →ₗ[𝔭.adicCompletion K]
      AdicTateCohomologyH2 p 𝔭 hp𝔭 H χH r where
  toFun x :=
    ⟨explicitMap2 G (AdicTateTwist p 𝔭 hp𝔭 χG r) H (AdicTateTwist p 𝔭 hp𝔭 χH r) ψ
      ⟨⟨fun y ↦ ⟨y.val⟩, rfl⟩, fun _ _ ↦ rfl⟩
      (continuous_induced_rng.mpr continuous_induced_dom :
        Continuous (⟨⟨fun y ↦ ⟨y.val⟩, rfl⟩, fun _ _ ↦ rfl⟩ :
          AdicTateTwist p 𝔭 hp𝔭 χG r →+ AdicTateTwist p 𝔭 hp𝔭 χH r))
      (fun h y ↦ AdicTateTwist.ext <| by
        change padicToAdicCompletion p 𝔭 hp𝔭
            (((χG (ψ h) ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * y.val =
          padicToAdicCompletion p 𝔭 hp𝔭
            (((χH h ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * y.val
        rw [hχ h]) x.val⟩
  map_add' x y := AdicTateCohomologyH2.ext (map_add _ x.val y.val)
  map_smul' c x := by
    rcases x with ⟨vx⟩
    induction vx using QuotientAddGroup.induction_on with
    | H z =>
      ext1
      simp only [RingHom.id_apply]
      erw [AdicTateCohomologyH2.val_smul, AdicTateCohomologyH2.val_smul,
        explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
      erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
      rfl

private lemma adicFunctionalMapH2_pullbackAdicH2 (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {G H : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Group H] [TopologicalSpace H] [ContinuousMul H]
    {χG : G →ₜ* ℤ_[p]ˣ} {χH : H →ₜ* ℤ_[p]ˣ} (ψ : H →ₜ* G) (hχ : ∀ h : H, χG (ψ h) = χH h)
    (r : ℤ) (φ : 𝔭.adicCompletion K →+ ℚ_[p]) (hφ_cont : Continuous φ)
    (hφ_padic : ∀ (c : ℚ_[p]) (x : 𝔭.adicCompletion K),
      φ (padicToAdicCompletion p 𝔭 hp𝔭 c * x) = c * φ x)
    (w : AdicTateCohomologyH2 p 𝔭 hp𝔭 G χG r) :
    adicFunctionalMapH2 p 𝔭 hp𝔭 χH r φ hφ_cont hφ_padic (pullbackAdicH2 p 𝔭 hp𝔭 ψ hχ r w) =
      pullbackPadicH2 ψ hχ r (adicFunctionalMapH2 p 𝔭 hp𝔭 χG r φ hφ_cont hφ_padic w) := by
  rcases w with ⟨vw⟩
  induction vw using QuotientAddGroup.induction_on with
  | H z =>
    ext1
    rw [val_adicFunctionalMapH2_apply]
    dsimp only [pullbackAdicH2, pullbackPadicH2, LinearMap.coe_mk, AddHom.coe_mk]
    rw [val_adicFunctionalMapH2_apply]
    erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
    erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
    rfl

/-- `ℚ_[p]`-linear Galois restriction map on `PadicTateH2` along any field extension `L / F`. -/
@[expose]
def fieldToExtPadicH2 (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [Field L] [Algebra F L]
    (r : ℤ) :
    PadicTateH2 (Field.absoluteGaloisGroup F)
        (continuousLocalCyclotomicCharacter p F) r →ₗ[ℚ_[p]]
      PadicTateH2 (Field.absoluteGaloisGroup L)
        (continuousLocalCyclotomicCharacter p L) r :=
  pullbackPadicH2 (Field.absoluteGaloisGroup.map (algebraMap F L))
    (fun g ↦ by rw [continuousLocalCyclotomicCharacter_apply,
      continuousLocalCyclotomicCharacter_apply, localCyclotomicCharacter_map]) r

/-- `𝔭.adicCompletion K`-linear Galois restriction map on `AdicTateCohomologyH2` along `L / F`. -/
@[expose] def fieldToExtAdicH2 (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (F L : Type) [Field F] [Field L] [Algebra F L] (r : ℤ) :
    AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F)
        (continuousLocalCyclotomicCharacter p F) r →ₗ[𝔭.adicCompletion K]
      AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup L)
        (continuousLocalCyclotomicCharacter p L) r :=
  pullbackAdicH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup.map (algebraMap F L))
    (fun g ↦ by rw [continuousLocalCyclotomicCharacter_apply,
      continuousLocalCyclotomicCharacter_apply, localCyclotomicCharacter_map]) r

theorem fieldToExtPadicH2_integralToPadicTateH2 (p : ℕ) [Fact p.Prime] (F L : Type) [Field F]
    [Field L] [Algebra F L] (r : ℤ)
    (x : IntegralTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) r) :
    fieldToExtPadicH2 p F L r (integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) r x) =
      integralToPadicTateH2 (continuousLocalCyclotomicCharacter p L) r
        (fieldToExtIntegralH2 p F L r x) := by
  rcases x with ⟨vx⟩
  induction vx using QuotientAddGroup.induction_on with
  | H z =>
    ext1
    rw [val_integralToPadicTateH2_apply]
    dsimp only [fieldToExtPadicH2, pullbackPadicH2, fieldToExtIntegralH2,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [val_integralToPadicTateH2_apply]
    erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
    erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
    rfl

theorem adicFunctionalMapH2_fieldToExtAdicH2 (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (F L : Type) [Field F] [Field L] [Algebra F L] (r : ℤ)
    (φ : 𝔭.adicCompletion K →+ ℚ_[p]) (hφ_cont : Continuous φ)
    (hφ_padic : ∀ (c : ℚ_[p]) (x : 𝔭.adicCompletion K),
      φ (padicToAdicCompletion p 𝔭 hp𝔭 c * x) = c * φ x)
    (w : AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) r) :
    adicFunctionalMapH2 p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p L) r φ hφ_cont hφ_padic
        (fieldToExtAdicH2 p 𝔭 hp𝔭 F L r w) =
      fieldToExtPadicH2 p F L r
        (adicFunctionalMapH2 p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) r
          φ hφ_cont hφ_padic w) :=
  adicFunctionalMapH2_pullbackAdicH2 p 𝔭 hp𝔭 _ _ r φ hφ_cont hφ_padic w

theorem brBaseChange_modPowH2ToBr_integralTateH2Proj (p : ℕ) [Fact p.Prime] (F L : Type)
    [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
    {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) (n : ℕ)
    (x : IntegralTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1) :
    TauCeti.ClassFieldTheory.brBaseChange F L
        (modPowH2ToBr hζ n (integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 n x)) =
      modPowH2ToBr (hζ.map (separableClosureAlgHom F L).injective) n
        (integralTateH2Proj (continuousLocalCyclotomicCharacter p L) 1 n
          (fieldToExtIntegralH2 p F L 1 x)) := by
  rw [brBaseChange_modPowH2ToBr hζ n]
  apply congrArg (modPowH2ToBr (hζ.map (separableClosureAlgHom F L).injective) n)
  rcases x with ⟨vx⟩
  induction vx using QuotientAddGroup.induction_on with
  | H z =>
    rw [integralTateH2Proj_apply, integralTateH2Proj_apply]
    dsimp only [fieldToExtIntegralH2, LinearMap.coe_mk, AddHom.coe_mk]
    erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
    erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
    rfl

/-- **Archimedean Vanishing for Integral Cyclotomic Brauer Towers (All Primes `p`)**: for every
number field `F`, every prime `p` (including `p = 2`), every infinite place `w : InfinitePlace F`,
every level `n : ℕ`, and every integral class `x : IntegralTateH2 G_F χ_F 1`, the archimedean local
Brauer invariant of the level-`n` Kummer–Brauer projection vanishes. -/
theorem infiniteInvAt_modPowH2ToBr_integralProj_eq_zero (p : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [NumberField F] {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ) (w : InfinitePlace F) (n : ℕ)
    (x : IntegralTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1) :
    TauCeti.ClassFieldTheory.infiniteInvAt F w
      (modPowH2ToBr hζ n (integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 n x)) =
      0 := by
  have htrans : modPowH2ToBr hζ n
        (integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 n x) =
      p • modPowH2ToBr hζ (n + 1)
        (integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 (n + 1) x) := by
    rw [← modPowH2ToBr_reduce_succ hζ n, modPowReduce_integralTateH2Proj]
  have htwo_tor : ∀ b : TauCeti.ClassFieldTheory.Br F,
      2 • TauCeti.ClassFieldTheory.infiniteInvAt F w b = 0 := fun b ↦ by
    have hmem : (2 : ℤ) • TauCeti.ClassFieldTheory.infiniteInvAt F w b = 0 := by
      simpa using TauCeti.ClassFieldTheory.infiniteInvAt_mem_torsionBy_two F w b
    exact_mod_cast hmem
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [htrans, map_nsmul, htwo_tor]
  · let a := TauCeti.ClassFieldTheory.infiniteInvAt F w
      (modPowH2ToBr hζ n (integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 n x))
    have hpn_tor : (p ^ n) • a = 0 := by
      dsimp only [a]
      rw [← map_nsmul, ← map_nsmul]
      have hmod0 : (p ^ n) • integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 n x =
          0 := by
        induction c : integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 n x
            using QuotientAddGroup.induction_on with
        | H z =>
          rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
          have hz0 : (p ^ n) • z = 0 := by
            refine Subtype.ext (funext fun q ↦ ModPowTateTwist.ext ?_)
            change (p ^ n) • ((z : Field.absoluteGaloisGroup F × Field.absoluteGaloisGroup F →
              ModPowTateTwist (continuousLocalCyclotomicCharacter p F) 1 n) q).val = 0
            rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
          rw [hz0]
          exact zero_mem _
      rw [hmod0, map_zero, map_zero]
    have hcop : Nat.Coprime (p ^ n) 2 :=
      ((hp.out.odd_of_ne_two hp2).coprime_two_right).pow_left n
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have hu0 : ((p ^ n : ℕ) : ℤ) • a = 0 := by exact_mod_cast hpn_tor
    have hv0 : ((2 : ℕ) : ℤ) • a = 0 := by exact_mod_cast htwo_tor _
    calc a = (1 : ℤ) • a := (one_zsmul a).symm
      _ = (u * ((p ^ n : ℕ) : ℤ) + v * ((2 : ℕ) : ℤ)) • a := by rw [huv]
      _ = u • (((p ^ n : ℕ) : ℤ) • a) + v • (((2 : ℕ) : ℤ) • a) := by
          rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hu0, hv0, smul_zero, smul_zero, add_zero]

/-- **Exact `ℚ` ↔ `HeightOneSpectrum (𝓞 ℚ)` Local Brauer Invariant Comparison**: at every rational
prime `q : Nat.Primes`, the local invariant on `ℚ_[(q : ℕ)]` of a base-changed rational Brauer class
agrees with `finiteInvAt ℚ` at `(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q`. -/
theorem invMap_brBaseChange_rat_padic_eq_finiteInvAt (q : Nat.Primes)
    (b : TauCeti.ClassFieldTheory.Br ℚ) :
    TauCeti.ClassFieldTheory.invMap ℚ_[(q : ℕ)]
        (TauCeti.ClassFieldTheory.brBaseChange ℚ ℚ_[(q : ℕ)] b) =
      TauCeti.ClassFieldTheory.finiteInvAt ℚ
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) b := by
  obtain ⟨v, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective q
  rw [Equiv.symm_apply_apply]
  set p' : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let instAlgQ : Algebra ℚ (v.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  let ePadic := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  let e : v.adicCompletion ℚ ≃+* ℚ_[(p' : ℕ)] := ePadic.toRingEquiv
  let instAlgV : Algebra (v.adicCompletion ℚ) ℚ_[(p' : ℕ)] := e.toRingHom.toAlgebra
  have : IsScalarTower ℚ (v.adicCompletion ℚ) ℚ_[(p' : ℕ)] :=
    .of_algebraMap_eq fun r ↦ (ePadic.commutes r).symm
  have hbij := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
  have hint_iff : ∀ z : v.adicCompletion ℚ, e z ∈ 𝒪[ℚ_[(p' : ℕ)]] ↔ z ∈ 𝒪[v.adicCompletion ℚ] := by
    intro z
    rw [Padic.integerRing_eq_subring (p' : ℕ), v.integer_eq_adicCompletionIntegers,
      ValuationSubring.mem_toSubring]
    change ePadic z ∈ (PadicInt.subring (p' : ℕ) : Set ℚ_[(p' : ℕ)]) ↔
      z ∈ (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))
    refine ⟨fun hz ↦ ?_, fun hz ↦ hbij.mapsTo hz⟩
    obtain ⟨w, hw, hfw⟩ := hbij.surjOn hz
    exact ePadic.injective hfw ▸ hw
  have : ValuativeExtension (v.adicCompletion ℚ) ℚ_[(p' : ℕ)] := by
    refine ⟨fun {x y} ↦ ?_⟩
    change e x ≤ᵥ e y ↔ x ≤ᵥ y
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [map_zero, vle_zero_iff, vle_zero_iff, map_eq_zero_iff e e.injective]
    · have hey0 : e y ≠ 0 := (map_ne_zero_iff e e.injective).mpr hy0
      have hvy : valuation (v.adicCompletion ℚ) y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy0
      have hvey : valuation ℚ_[(p' : ℕ)] (e y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hey0
      have hint := hint_iff (x / y)
      rw [map_div₀ e x y, Valuation.mem_integer_iff, Valuation.mem_integer_iff,
        map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.mpr hvey),
        div_le_one₀ (zero_lt_iff.mpr hvy), ← (valuation ℚ_[(p' : ℕ)]).vle_iff_le,
        ← (valuation (v.adicCompletion ℚ)).vle_iff_le] at hint
      exact hint
  let σ : ℚ_[(p' : ℕ)] →ₐ[v.adicCompletion ℚ] SeparableClosure (v.adicCompletion ℚ) :=
    { (algebraMap (v.adicCompletion ℚ) (SeparableClosure (v.adicCompletion ℚ))).comp
        e.symm.toRingHom with
      commutes' := fun x ↦ by
        change algebraMap (v.adicCompletion ℚ) _ (e.symm (e x)) = _
        rw [e.symm_apply_apply] }
  let linEq : v.adicCompletion ℚ ≃ₗ[v.adicCompletion ℚ] ℚ_[(p' : ℕ)] :=
    { e with map_smul' := fun c x ↦ map_mul e c x }
  have hfinrank : Module.finrank (v.adicCompletion ℚ) ℚ_[(p' : ℕ)] = 1 := by
    rw [← linEq.finrank_eq, Module.finrank_self]
  rw [TauCeti.ClassFieldTheory.finiteInvAt_apply,
    ← TauCeti.ClassFieldTheory.brBaseChange_brBaseChange ℚ (v.adicCompletion ℚ) ℚ_[(p' : ℕ)] b,
    TauCeti.ClassFieldTheory.brBaseChange_eq_brRes (v.adicCompletion ℚ) ℚ_[(p' : ℕ)] σ,
    TauCeti.ClassFieldTheory.invMap_brRes (v.adicCompletion ℚ) ℚ_[(p' : ℕ)] σ,
    hfinrank, one_smul]

end LocalizationAndArchimedean

/-! ### 3. Global Albert–Brauer–Hasse–Noether `p`-Adic and `𝔭`-Adic Sum-Zero Law -/

section GlobalSumZero

private lemma finsum_eq_zero_of_hasSum_zero {α A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    [T2Space A] {f : α → A} (hf : HasSum f 0) (hfin : f.HasFiniteSupport) :
    (∑ᶠ a : α, f a) = 0 := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter] at hf
  rw [finsum_eq_sum f hfin]
  have hev : (fun s : Finset α ↦ ∑ b ∈ s, f b) =ᶠ[atTop] fun _ ↦ ∑ a ∈ hfin.toFinset, f a :=
    (eventually_ge_atTop hfin.toFinset).mono fun s hs ↦
      (Finset.sum_subset hs fun b _ hb0 ↦
        Function.notMem_support.mp fun hb ↦ hb0 (hfin.mem_toFinset.mpr hb)).symm
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hf

/-- Place-wise integral local Tate–Hasse invariant of a global class in
`IntegralTateH2 G_F χ_F 1` at `v : HeightOneSpectrum (𝓞 F)`. -/
@[expose]
def globalCompletionIntegralInv (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    (x : IntegralTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1)
    (v : HeightOneSpectrum (𝓞 F)) : ℤ_[p] :=
  localIntegralHasseLinearEquiv (isCompatibleRootTower_alignedCompletionRoots p F v)
    (fieldToExtIntegralH2 p F (v.adicCompletion F) 1 x)

/-- Place-wise rational `p`-adic local Tate–Hasse invariant of a global class in
`PadicTateH2 G_F χ_F 1` at `v : HeightOneSpectrum (𝓞 F)`. -/
@[expose] def globalCompletionPadicInv (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    (w : PadicTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1)
    (v : HeightOneSpectrum (𝓞 F)) : ℚ_[p] :=
  localPadicHasseLinearEquiv (isCompatibleRootTower_alignedCompletionRoots p F v)
    (fieldToExtPadicH2 p F (v.adicCompletion F) 1 w)

/-- Place-wise `𝔭`-adic local Tate–Hasse invariant of a global class in
`AdicTateCohomologyH2 p 𝔭 hp𝔭 G_F χ_F 1` at `v : HeightOneSpectrum (𝓞 F)`. -/
@[expose] def globalCompletionAdicInv (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (F : Type) [Field F] [NumberField F]
    (u : AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1)
    (v : HeightOneSpectrum (𝓞 F)) : 𝔭.adicCompletion K :=
  localAdicHasseLinearEquiv p 𝔭 hp𝔭
    (isCompatibleRootTower_alignedCompletionRoots p F v)
    (fieldToExtAdicH2 p 𝔭 hp𝔭 F (v.adicCompletion F) 1 u)

private lemma toRatAddCircle_toZModPow_globalCompletionIntegralInv (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [NumberField F] (n : ℕ)
    (x : IntegralTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1)
    (v : HeightOneSpectrum (𝓞 F)) :
    ZMod.toRatAddCircle (p ^ n) (PadicInt.toZModPow n (globalCompletionIntegralInv p F x v)) =
      TauCeti.ClassFieldTheory.finiteInvAt F v
        (modPowH2ToBr (isCompatibleRootTower_chosenGlobalCompatibleRoots p F) n
          (integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 n x)) := by
  dsimp only [globalCompletionIntegralInv]
  rw [toZModPow_localIntegralHasseLinearEquiv, toRatAddCircle_localModPowHasseEquiv,
    TauCeti.ClassFieldTheory.finiteInvAt_apply,
    brBaseChange_modPowH2ToBr_integralTateH2Proj p F (v.adicCompletion F)
      (isCompatibleRootTower_chosenGlobalCompatibleRoots p F) n x]
  rfl

/-- **Global Integral Albert–Brauer–Hasse–Noether `HasSum` Zero Law**: for every number field `F`
and every integral class `x : IntegralTateH2 G_F χ_F 1`, the family `globalCompletionIntegralInv`
has unconditional topological sum `0` in `ℤ_[p]`. -/
theorem hasSum_globalCompletionIntegralInv_zero (p : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [NumberField F]
    (x : IntegralTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1) :
    HasSum (globalCompletionIntegralInv p F x) 0 := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp_inv_lt
  let b_n := modPowH2ToBr (isCompatibleRootTower_chosenGlobalCompatibleRoots p F) n
    (integralTateH2Proj (continuousLocalCyclotomicCharacter p F) 1 n x)
  refine ⟨TauCeti.ClassFieldTheory.brauerSupport F b_n, fun s hs ↦ ?_⟩
  have hmod0 : PadicInt.toZModPow n (∑ v ∈ s, globalCompletionIntegralInv p F x v) = 0 := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    apply ZMod.toRatAddCircle_injective (p ^ n)
    rw [map_zero, map_sum, map_sum]
    have hterm : ∀ v : HeightOneSpectrum (𝓞 F),
        ZMod.toRatAddCircle (p ^ n) (PadicInt.toZModPow n (globalCompletionIntegralInv p F x v)) =
          TauCeti.ClassFieldTheory.finiteInvAt F v b_n :=
      toRatAddCircle_toZModPow_globalCompletionIntegralInv p F n x
    simp only [hterm]
    have htot := TauCeti.ClassFieldTheory.sumLocalInv_brLocalization F b_n hs
    rw [TauCeti.ClassFieldTheory.sumLocalInv_brLocalization_eq_zero F b_n] at htot
    have hinf : ∑ w : InfinitePlace F, TauCeti.ClassFieldTheory.infiniteInvAt F w b_n = 0 :=
      Finset.sum_eq_zero fun w _ ↦ infiniteInvAt_modPowH2ToBr_integralProj_eq_zero p F _ w n x
    rw [hinf, add_zero] at htot
    exact htot.symm
  obtain ⟨u, hu⟩ := (PadicInt.toZModPow_eq_zero_iff_dvd n _).mp hmod0
  rw [dist_zero_right, hu, norm_mul, norm_pow, PadicInt.norm_p]
  exact (mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr (by positivity)) n)
    (PadicInt.norm_le_one u)).trans_lt hn

/-- **Global Rational `p`-Adic `HasSum` Zero Law** over any number field `F`. -/
theorem hasSum_globalCompletionPadicInv_zero (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [NumberField F]
    (w : PadicTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1) :
    HasSum (globalCompletionPadicInv p F w) 0 := by
  obtain ⟨k, x, hx⟩ :=
    exists_pow_smul_eq_integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 w
  have hint : HasSum (fun v : HeightOneSpectrum (𝓞 F) ↦
      (globalCompletionIntegralInv p F x v : ℚ_[p])) 0 := by
    have hmap := (hasSum_globalCompletionIntegralInv_zero p F x).map
      PadicInt.Coe.ringHom.toAddMonoidHom continuous_subtype_val
    rw [map_zero] at hmap
    exact hmap.congr_fun fun _ ↦ rfl
  have hscaled := hint.const_smul (((p : ℚ_[p]) ^ k)⁻¹)
  rw [smul_zero] at hscaled
  refine hscaled.congr_fun fun v ↦ ?_
  dsimp only [globalCompletionPadicInv, globalCompletionIntegralInv, smul_eq_mul]
  have hloc : ((p : ℚ_[p]) ^ k) • fieldToExtPadicH2 p F (v.adicCompletion F) 1 w =
      integralToPadicTateH2 (continuousLocalCyclotomicCharacter p (v.adicCompletion F)) 1
        (fieldToExtIntegralH2 p F (v.adicCompletion F) 1 x) := by
    rw [← map_smul (fieldToExtPadicH2 p F (v.adicCompletion F) 1), hx,
      fieldToExtPadicH2_integralToPadicTateH2]
  exact localPadicHasseLinearMap_eq_of_pow_smul
    (isCompatibleRootTower_alignedCompletionRoots p F v) hloc

/-- Summability and unconditional topological sum-zero law for `globalCompletionPadicInv`. -/
theorem summable_and_tsum_globalCompletionPadicInv_eq_zero (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [NumberField F]
    (w : PadicTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1) :
    Summable (globalCompletionPadicInv p F w) ∧
      ∑' v : HeightOneSpectrum (𝓞 F), globalCompletionPadicInv p F w v = 0 :=
  ⟨(hasSum_globalCompletionPadicInv_zero p F w).summable,
    (hasSum_globalCompletionPadicInv_zero p F w).tsum_eq⟩

/-- **Global `𝔭`-Adic `HasSum` Zero Law** over any number field `F`. -/
theorem hasSum_globalCompletionAdicInv_zero (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (F : Type) [Field F] [NumberField F]
    (u : AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1) :
    HasSum (globalCompletionAdicInv p 𝔭 hp𝔭 F u) 0 := by
  let instAlg : Algebra ℚ_[p] (𝔭.adicCompletion K) := adicCompletionPadicAlgebra p 𝔭 hp𝔭
  have : ContinuousSMul ℚ_[p] (𝔭.adicCompletion K) :=
    ⟨((continuous_padicToAdicCompletion p 𝔭 hp𝔭).comp continuous_fst).mul continuous_snd⟩
  have : FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) :=
    finiteDimensional_adicCompletion_over_padic p 𝔭 hp𝔭
  let ι := Module.Basis.ofVectorSpaceIndex ℚ_[p] (𝔭.adicCompletion K)
  let instFin : Fintype ι := Fintype.ofFinite ι
  let b := Module.Basis.ofVectorSpace ℚ_[p] (𝔭.adicCompletion K)
  have hcoord : ∀ i : ι, HasSum (fun v : HeightOneSpectrum (𝓞 F) ↦
      (b.coord i (globalCompletionAdicInv p 𝔭 hp𝔭 F u v)) • b i) 0 := fun i ↦ by
    have hcont : Continuous (b.coord i).toAddMonoidHom :=
      (b.coord i).continuous_of_finiteDimensional
    have hpadic : ∀ (c : ℚ_[p]) (x : 𝔭.adicCompletion K),
        (b.coord i).toAddMonoidHom (padicToAdicCompletion p 𝔭 hp𝔭 c * x) =
          c * (b.coord i).toAddMonoidHom x := fun c x ↦ (b.coord i).map_smul c x
    let w_i := adicFunctionalMapH2 p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) 1
      (b.coord i).toAddMonoidHom hcont hpadic u
    have hsum_i := hasSum_globalCompletionPadicInv_zero p F w_i
    let emb : ℚ_[p] →+ 𝔭.adicCompletion K :=
      ⟨⟨fun c ↦ c • b i, zero_smul _ _⟩, fun c₁ c₂ ↦ add_smul c₁ c₂ (b i)⟩
    have hmap := hsum_i.map emb (continuous_id.smul continuous_const)
    rw [map_zero] at hmap
    refine hmap.congr_fun fun v ↦ ?_
    dsimp only [emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, globalCompletionAdicInv,
      globalCompletionPadicInv, w_i]
    congr 1
    exact (apply_localAdicHasseLinearEquiv p 𝔭 hp𝔭
      (isCompatibleRootTower_alignedCompletionRoots p F v)
      (b.coord i).toAddMonoidHom hcont hpadic
      (fieldToExtAdicH2 p 𝔭 hp𝔭 F (v.adicCompletion F) 1 u)).trans
      (congrArg (localPadicHasseLinearEquiv _)
        (adicFunctionalMapH2_fieldToExtAdicH2 p 𝔭 hp𝔭 F (v.adicCompletion F) 1
          (b.coord i).toAddMonoidHom hcont hpadic u))
  have hsum_tot := hasSum_sum (f := fun (i : ι) (v : HeightOneSpectrum (𝓞 F)) ↦
    (b.coord i (globalCompletionAdicInv p 𝔭 hp𝔭 F u v)) • b i)
    (s := Finset.univ) (fun i _ ↦ hcoord i)
  rw [Finset.sum_const_zero] at hsum_tot
  refine hsum_tot.congr_fun fun v ↦ ?_
  have hrepr : ∑ i : ι, (b.coord i (globalCompletionAdicInv p 𝔭 hp𝔭 F u v)) • b i =
      ∑ i : ι, (b.repr (globalCompletionAdicInv p 𝔭 hp𝔭 F u v) i) • b i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [b.coord_apply]
  rw [hrepr, b.sum_repr]

/-- Summability and unconditional topological sum-zero law for `globalCompletionAdicInv`. -/
theorem summable_and_tsum_globalCompletionAdicInv_eq_zero (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (F : Type) [Field F] [NumberField F] (u : AdicTateCohomologyH2 p 𝔭 hp𝔭
      (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1) :
    Summable (globalCompletionAdicInv p 𝔭 hp𝔭 F u) ∧
      ∑' v : HeightOneSpectrum (𝓞 F), globalCompletionAdicInv p 𝔭 hp𝔭 F u v = 0 :=
  ⟨(hasSum_globalCompletionAdicInv_zero p 𝔭 hp𝔭 F u).summable,
    (hasSum_globalCompletionAdicInv_zero p 𝔭 hp𝔭 F u).tsum_eq⟩

/-- Place-wise integral local Tate–Hasse invariant over `ℚ` at `q : Nat.Primes`. -/
@[expose] def ratPadicIntegralInv (p : ℕ) [Fact p.Prime]
    (x : IntegralTateH2 (Field.absoluteGaloisGroup ℚ) (continuousLocalCyclotomicCharacter p ℚ) 1)
    (q : Nat.Primes) : ℤ_[p] :=
  localIntegralHasseLinearEquiv (isCompatibleRootTower_alignedRatPadicRoots p q)
    (fieldToExtIntegralH2 p ℚ ℚ_[(q : ℕ)] 1 x)

/-- Place-wise rational `p`-adic local Tate–Hasse invariant over `ℚ` at `q : Nat.Primes`. -/
@[expose] def ratPadicInv (p : ℕ) [Fact p.Prime]
    (w : PadicTateH2 (Field.absoluteGaloisGroup ℚ) (continuousLocalCyclotomicCharacter p ℚ) 1)
    (q : Nat.Primes) : ℚ_[p] :=
  localPadicHasseLinearEquiv (isCompatibleRootTower_alignedRatPadicRoots p q)
    (fieldToExtPadicH2 p ℚ ℚ_[(q : ℕ)] 1 w)

/-- Place-wise `𝔭`-adic local Tate–Hasse invariant over `ℚ` at `q : Nat.Primes`. -/
@[expose] def ratAdicInv (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (u : AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup ℚ)
      (continuousLocalCyclotomicCharacter p ℚ) 1) (q : Nat.Primes) : 𝔭.adicCompletion K :=
  localAdicHasseLinearEquiv p 𝔭 hp𝔭 (isCompatibleRootTower_alignedRatPadicRoots p q)
    (fieldToExtAdicH2 p 𝔭 hp𝔭 ℚ ℚ_[(q : ℕ)] 1 u)

theorem ratPadicIntegralInv_eq_globalCompletionIntegralInv (p : ℕ) [hp : Fact p.Prime]
    (x : IntegralTateH2 (Field.absoluteGaloisGroup ℚ) (continuousLocalCyclotomicCharacter p ℚ) 1)
    (q : Nat.Primes) :
    ratPadicIntegralInv p x q =
      globalCompletionIntegralInv p ℚ x
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  apply ZMod.toRatAddCircle_injective (p ^ n)
  rw [toRatAddCircle_toZModPow_globalCompletionIntegralInv]
  dsimp only [ratPadicIntegralInv, alignedRatPadicCompatibleRoots]
  erw [toZModPow_localIntegralHasseLinearEquiv, toRatAddCircle_localModPowHasseEquiv,
    ← brBaseChange_modPowH2ToBr_integralTateH2Proj p ℚ ℚ_[(q : ℕ)]
      (isCompatibleRootTower_chosenGlobalCompatibleRoots p ℚ) n x]
  exact invMap_brBaseChange_rat_padic_eq_finiteInvAt q _

theorem ratPadicInv_eq_globalCompletionPadicInv (p : ℕ) [hp : Fact p.Prime]
    (w : PadicTateH2 (Field.absoluteGaloisGroup ℚ) (continuousLocalCyclotomicCharacter p ℚ) 1)
    (q : Nat.Primes) :
    ratPadicInv p w q =
      globalCompletionPadicInv p ℚ w ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) := by
  obtain ⟨k, x, hx⟩ :=
    exists_pow_smul_eq_integralToPadicTateH2 (continuousLocalCyclotomicCharacter p ℚ) 1 w
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q
  let instAlg : Algebra ℚ (v.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  have hloc_q : ((p : ℚ_[p]) ^ k) • fieldToExtPadicH2 p ℚ ℚ_[(q : ℕ)] 1 w =
      integralToPadicTateH2 (continuousLocalCyclotomicCharacter p ℚ_[(q : ℕ)]) 1
        (fieldToExtIntegralH2 p ℚ ℚ_[(q : ℕ)] 1 x) := by
    rw [← map_smul (fieldToExtPadicH2 p ℚ ℚ_[(q : ℕ)] 1), hx,
      fieldToExtPadicH2_integralToPadicTateH2]
  have hloc_v : ((p : ℚ_[p]) ^ k) • fieldToExtPadicH2 p ℚ (v.adicCompletion ℚ) 1 w =
      integralToPadicTateH2 (continuousLocalCyclotomicCharacter p (v.adicCompletion ℚ)) 1
        (fieldToExtIntegralH2 p ℚ (v.adicCompletion ℚ) 1 x) := by
    rw [← map_smul (fieldToExtPadicH2 p ℚ (v.adicCompletion ℚ) 1), hx,
      fieldToExtPadicH2_integralToPadicTateH2]
  let eq_q := localPadicHasseLinearEquiv (isCompatibleRootTower_alignedRatPadicRoots p q)
  have heq_q : ((p : ℚ_[p]) ^ k) * ratPadicInv p w q = (ratPadicIntegralInv p x q : ℚ_[p]) :=
    (eq_q.map_smul ((p : ℚ_[p]) ^ k) _).symm.trans <|
      (congrArg eq_q hloc_q).trans (localPadicHasseLinearEquiv_integralToPadicTateH2 _ _)
  let eq_v := localPadicHasseLinearEquiv
    (isCompatibleRootTower_alignedCompletionRoots p ℚ v)
  have heq_v : ((p : ℚ_[p]) ^ k) * globalCompletionPadicInv p ℚ w v =
      (globalCompletionIntegralInv p ℚ x v : ℚ_[p]) :=
    (eq_v.map_smul ((p : ℚ_[p]) ^ k) _).symm.trans <|
      (congrArg eq_v hloc_v).trans (localPadicHasseLinearEquiv_integralToPadicTateH2 _ _)
  exact mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)) (heq_q.trans
    ((congrArg Subtype.val (ratPadicIntegralInv_eq_globalCompletionIntegralInv p x q)).trans
      heq_v.symm))

theorem ratAdicInv_eq_globalCompletionAdicInv (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (u : AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup ℚ)
      (continuousLocalCyclotomicCharacter p ℚ) 1) (q : Nat.Primes) :
    ratAdicInv p 𝔭 hp𝔭 u q =
      globalCompletionAdicInv p 𝔭 hp𝔭 ℚ u
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) := by
  refine ext_adicCompletion_over_padic p 𝔭 hp𝔭 fun φ hcont hpadic ↦ ?_
  dsimp only [ratAdicInv, globalCompletionAdicInv]
  rw [apply_localAdicHasseLinearEquiv p 𝔭 hp𝔭 _ _ hcont hpadic,
    apply_localAdicHasseLinearEquiv p 𝔭 hp𝔭 _ _ hcont hpadic,
    adicFunctionalMapH2_fieldToExtAdicH2, adicFunctionalMapH2_fieldToExtAdicH2]
  exact ratPadicInv_eq_globalCompletionPadicInv p _ q

theorem hasSum_ratPadicInv_zero (p : ℕ) [Fact p.Prime]
    (w : PadicTateH2 (Field.absoluteGaloisGroup ℚ) (continuousLocalCyclotomicCharacter p ℚ) 1) :
    HasSum (ratPadicInv p w) 0 := by
  have heq : ratPadicInv p w =
      globalCompletionPadicInv p ℚ w ∘ (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm :=
    funext (ratPadicInv_eq_globalCompletionPadicInv p w)
  rw [heq]
  exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.hasSum_iff.mpr
    (hasSum_globalCompletionPadicInv_zero p ℚ w)

/-- Summability and unconditional sum-zero law over `Nat.Primes` for `ratPadicInv`. -/
theorem summable_and_tsum_ratPadicInv_eq_zero (p : ℕ) [Fact p.Prime]
    (w : PadicTateH2 (Field.absoluteGaloisGroup ℚ) (continuousLocalCyclotomicCharacter p ℚ) 1) :
    Summable (ratPadicInv p w) ∧ ∑' q : Nat.Primes, ratPadicInv p w q = 0 :=
  ⟨(hasSum_ratPadicInv_zero p w).summable, (hasSum_ratPadicInv_zero p w).tsum_eq⟩

theorem hasSum_ratAdicInv_zero (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (u : AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup ℚ)
      (continuousLocalCyclotomicCharacter p ℚ) 1) :
    HasSum (ratAdicInv p 𝔭 hp𝔭 u) 0 := by
  have heq : ratAdicInv p 𝔭 hp𝔭 u =
      globalCompletionAdicInv p 𝔭 hp𝔭 ℚ u ∘
        (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm :=
    funext (ratAdicInv_eq_globalCompletionAdicInv p 𝔭 hp𝔭 u)
  rw [heq]
  exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.hasSum_iff.mpr
    (hasSum_globalCompletionAdicInv_zero p 𝔭 hp𝔭 ℚ u)

/-- Summability and unconditional sum-zero law over `Nat.Primes` for `ratAdicInv`. -/
theorem summable_and_tsum_ratAdicInv_eq_zero (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (u : AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup ℚ)
      (continuousLocalCyclotomicCharacter p ℚ) 1) :
    Summable (ratAdicInv p 𝔭 hp𝔭 u) ∧ ∑' q : Nat.Primes, ratAdicInv p 𝔭 hp𝔭 u q = 0 :=
  ⟨(hasSum_ratAdicInv_zero p 𝔭 hp𝔭 u).summable, (hasSum_ratAdicInv_zero p 𝔭 hp𝔭 u).tsum_eq⟩

end GlobalSumZero

/-! ### 4. Restricted $G_{F, S}$ Brauer Reciprocity (`SatisfiesBrauerSumZero`) and Cup Duality -/

section RestrictedBrauerAndCupDuality

private lemma coprime_ringChar_adicCompletion_of_notMem (p : ℕ)
    (F : Type) [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hpv : (p : 𝓞 F) ∉ v.asIdeal) :
    p.Coprime (ringChar 𝓀[v.adicCompletion F]) :=
  ((CharP.prime_ringChar 𝓀[v.adicCompletion F]).coprime_iff_not_dvd.mpr fun hdvd ↦
    hpv ((v.ringChar_residueField_adicCompletion_dvd_iff (K := F)).mp hdvd)).symm

private lemma finite_setOf_natCast_mem_asIdeal (p : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [NumberField F] :
    {v : HeightOneSpectrum (𝓞 F) | (p : 𝓞 F) ∈ v.asIdeal}.Finite := by
  have hp0 : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hne : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := fun h ↦
    hp0 (Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self (p : 𝓞 F)))
  refine (Ideal.finite_factors hne).subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hv

/-- Normal closure in `Field.absoluteGaloisGroup F` of the images of `inertiaSubgroup F_v` over all
finite places `v ∉ S` not dividing `p`. -/
@[expose] def outsideInertiaNormalClosure (p : ℕ) (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Subgroup (Field.absoluteGaloisGroup F) :=
  Subgroup.normalClosure
    (⋃ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S ∧ (p : 𝓞 F) ∉ v.asIdeal},
      ((inertiaSubgroup (v.1.adicCompletion F)).map
        (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F))).toMonoidHom :
          Set (Field.absoluteGaloisGroup F)))

scoped instance instNormalOutsideInertiaNormalClosure (p : ℕ) (F : Type) [Field F]
    [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (outsideInertiaNormalClosure p F S).Normal :=
  Subgroup.normalClosure_normal

/-- Canonical restricted-ramification Galois quotient $G_{F, S} = G_F / N_{F, S, p}$ unramified
outside $S$ and the places above $p$. -/
abbrev restrictedRamificationGroup (p : ℕ) (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Type :=
  Field.absoluteGaloisGroup F ⧸ outsideInertiaNormalClosure p F S

theorem outsideInertiaNormalClosure_le_ker_cyclotomic (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    outsideInertiaNormalClosure p F S ≤
      (continuousLocalCyclotomicCharacter p F).toMonoidHom.ker := by
  refine Subgroup.normalClosure_le_normal (Set.iUnion_subset fun ⟨v, _, hpv⟩ ↦ ?_)
  rintro _ ⟨σ, hσ, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  change continuousLocalCyclotomicCharacter p F
    (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ) = 1
  rw [continuousLocalCyclotomicCharacter_apply, localCyclotomicCharacter_map,
    localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup p
      (coprime_ringChar_adicCompletion_of_notMem p F hpv) hσ]

/-- Continuous $p$-adic cyclotomic character descended to `restrictedRamificationGroup p F S`. -/
@[expose]
def restrictedCyclotomicCharacter (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : restrictedRamificationGroup p F S →ₜ* ℤ_[p]ˣ where
  toMonoidHom := QuotientGroup.lift (outsideInertiaNormalClosure p F S)
    (continuousLocalCyclotomicCharacter p F).toMonoidHom
    (outsideInertiaNormalClosure_le_ker_cyclotomic p F S)
  continuous_toFun := by
    rw [(QuotientGroup.isOpenQuotientMap_mk
      (N := outsideInertiaNormalClosure p F S)).isQuotientMap.continuous_iff]
    exact (continuousLocalCyclotomicCharacter p F).continuous

@[scoped simp]
theorem restrictedCyclotomicCharacter_mk (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (g : Field.absoluteGaloisGroup F) :
    restrictedCyclotomicCharacter p F S (QuotientGroup.mk g) =
      continuousLocalCyclotomicCharacter p F g := by
  rfl

/-- Inflation `ℚ_[p]`-linear map from `PadicTateH2 (restrictedRamificationGroup p F S)` to global
`PadicTateH2 G_F`. -/
@[expose] def restrictedToGlobalPadicH2 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    PadicTateH2 (restrictedRamificationGroup p F S)
        (restrictedCyclotomicCharacter p F S) 1 →ₗ[ℚ_[p]]
      PadicTateH2 (Field.absoluteGaloisGroup F)
        (continuousLocalCyclotomicCharacter p F) 1 :=
  pullbackPadicH2 (Subgroup.quotientMkContinuousMonoidHom (outsideInertiaNormalClosure p F S))
    (fun g ↦ by rw [Subgroup.quotientMkContinuousMonoidHom_apply, restrictedCyclotomicCharacter_mk])
    1

/-- Inflation `K_𝔭`-linear map from `AdicTateCohomologyH2` over `restrictedRamificationGroup p F S`
to global `AdicTateCohomologyH2` over `G_F`. -/
@[expose] def restrictedToGlobalAdicH2 (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    AdicTateCohomologyH2 p 𝔭 hp𝔭 (restrictedRamificationGroup p F S)
        (restrictedCyclotomicCharacter p F S) 1 →ₗ[𝔭.adicCompletion K]
      AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F)
        (continuousLocalCyclotomicCharacter p F) 1 :=
  pullbackAdicH2 p 𝔭 hp𝔭
    (Subgroup.quotientMkContinuousMonoidHom (outsideInertiaNormalClosure p F S))
    (fun g ↦ by rw [Subgroup.quotientMkContinuousMonoidHom_apply, restrictedCyclotomicCharacter_mk])
    1

private lemma inertia_le_ker_restricted_map (p : ℕ) (F : Type) [Field F]
    [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) {v : HeightOneSpectrum (𝓞 F)}
    (hvS : v ∉ S) (hpv : (p : 𝓞 F) ∉ v.asIdeal) :
    inertiaSubgroup (v.adicCompletion F) ≤
      ((Subgroup.quotientMkContinuousMonoidHom (outsideInertiaNormalClosure p F S)).comp
        (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)))).toMonoidHom.ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  change (outsideInertiaNormalClosure p F S).quotientMkContinuousMonoidHom
    (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ) = 1
  rw [Subgroup.quotientMkContinuousMonoidHom_apply, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨⟨v, hvS, hpv⟩, ⟨σ, hσ, rfl⟩⟩)

private lemma fieldToExtPadicH2_restricted_eq_zero_outside (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (c : PadicTateH2 (restrictedRamificationGroup p F S) (restrictedCyclotomicCharacter p F S) 1)
    {v : HeightOneSpectrum (𝓞 F)} (hvS : v ∉ S) (hpv : (p : 𝓞 F) ∉ v.asIdeal) :
    fieldToExtPadicH2 p F (v.adicCompletion F) 1 (restrictedToGlobalPadicH2 p F S c) = 0 := by
  have hpF := coprime_ringChar_adicCompletion_of_notMem p F hpv
  let Gv := Field.absoluteGaloisGroup (v.adicCompletion F)
  let Iv := inertiaSubgroup (v.adicCompletion F)
  let Mv := PadicTateVector (continuousLocalCyclotomicCharacter p (v.adicCompletion F)) 1
  let ψ := (Subgroup.quotientMkContinuousMonoidHom (outsideInertiaNormalClosure p F S)).comp
    (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)))
  let ψBar : Gv ⧸ Iv →ₜ* restrictedRamificationGroup p F S :=
    { toMonoidHom := QuotientGroup.lift Iv ψ.toMonoidHom
        (inertia_le_ker_restricted_map p F S hvS hpv)
      continuous_toFun := by
        rw [(QuotientGroup.isOpenQuotientMap_mk (N := Iv)).isQuotientMap.continuous_iff]
        exact ψ.continuous }
  have htriv : ∀ (σ : Iv) (m : Mv), σ • m = m := fun σ m ↦ PadicTateVector.ext <| by
    rw [Subgroup.smul_def, padicTateVector_val_smul, zpow_one,
      continuousLocalCyclotomicCharacter_apply,
      localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup p hpF σ.2]
    simp
  let coeffBar : PadicTateVector (restrictedCyclotomicCharacter p F S) 1 →+
      FixedPoints.addSubgroup Iv Mv :=
    { toFun := fun x ↦ ⟨⟨x.val⟩, (FixedPoints.mem_addSubgroup Iv Mv _).mpr fun σ ↦ htriv σ _⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcoeff_cont : Continuous coeffBar :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
      (PadicTateVector.toPadicHomeomorph _ 1).symm.continuous.comp
        (PadicTateVector.toPadicHomeomorph _ 1).continuous
  have hψ : ∀ g : Gv, ψBar (QuotientGroup.mk g) =
      QuotientGroup.mk (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) g) :=
    fun g ↦ Subgroup.quotientMkContinuousMonoidHom_apply _ _
  have hcoeff_smul : ∀ (q : Gv ⧸ Iv)
      (x : PadicTateVector (restrictedCyclotomicCharacter p F S) 1),
      coeffBar (ψBar q • x) = q • coeffBar x := fun q x ↦
    QuotientGroup.induction_on q fun g ↦ Subtype.ext <| by
      rw [coe_quotient_smul_fixedPoints_addSubgroup, coe_smul_fixedPoints_addSubgroup]
      refine PadicTateVector.ext ?_
      dsimp only [coeffBar, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      erw [padicTateVector_val_smul, padicTateVector_val_smul]
      rw [hψ g, restrictedCyclotomicCharacter_mk, continuousLocalCyclotomicCharacter_apply,
        continuousLocalCyclotomicCharacter_apply, localCyclotomicCharacter_map]
  rcases c with ⟨vc⟩
  induction vc using QuotientAddGroup.induction_on with
  | H z =>
    let uBar : H2 (Gv ⧸ Iv) (FixedPoints.addSubgroup Iv Mv) :=
      explicitMap2 (restrictedRamificationGroup p F S)
        (PadicTateVector (restrictedCyclotomicCharacter p F S) 1)
        (Gv ⧸ Iv) (FixedPoints.addSubgroup Iv Mv)
        ψBar coeffBar hcoeff_cont hcoeff_smul (z : H2 _ _)
    have heq_infl : (fieldToExtPadicH2 p F (v.adicCompletion F) 1
        (restrictedToGlobalPadicH2 p F S ⟨(z : H2 _ _)⟩)).val =
        explicitInfl2 Gv Mv Iv uBar := by
      dsimp only [fieldToExtPadicH2, restrictedToGlobalPadicH2, pullbackPadicH2, uBar,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [explicitInfl2_eq_explicitMap2]
      erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
      erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
      apply PadicTateVector.ext
      simp only [Subgroup.quotientMkContinuousMonoidHom_apply, hψ]
      rfl
    ext1
    rw [heq_infl]
    exact explicitInfl2_inertia_padicTateVector_eq_zero p hpF one_ne_zero uBar

private lemma globalCompletionAdicInv_restricted_eq_zero_outside (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K))
    (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (c : AdicTateCohomologyH2 p 𝔭 hp𝔭
      (restrictedRamificationGroup p F S) (restrictedCyclotomicCharacter p F S) 1)
    {v : HeightOneSpectrum (𝓞 F)} (hvS : v ∉ S) (hpv : (p : 𝓞 F) ∉ v.asIdeal) :
    globalCompletionAdicInv p 𝔭 hp𝔭 F (restrictedToGlobalAdicH2 p 𝔭 hp𝔭 F S c) v = 0 := by
  refine ext_adicCompletion_over_padic p 𝔭 hp𝔭 fun φ hcont hpadic ↦ ?_
  rw [map_zero]
  dsimp only [globalCompletionAdicInv]
  rw [apply_localAdicHasseLinearEquiv p 𝔭 hp𝔭 _ _ hcont hpadic,
    adicFunctionalMapH2_fieldToExtAdicH2, restrictedToGlobalAdicH2,
    adicFunctionalMapH2_pullbackAdicH2, ← restrictedToGlobalPadicH2,
    fieldToExtPadicH2_restricted_eq_zero_outside p F S _ hvS hpv, map_zero]

/-- **Albert–Brauer–Hasse–Noether Finite-Support Sum-Zero Predicate (`SatisfiesBrauerSumZero`)**:
for a place-indexed family of local linear invariant maps `inv_v : Hloc v →ₗ[R] R` and
global-to-local restriction maps `res_v : Hglob →ₗ[R] Hloc v`, every global class `c : Hglob` has
finitely supported local invariants summing to `0`. -/
@[expose]
def SatisfiesBrauerSumZero {R V Hglob : Type*} [Semiring R] [AddCommMonoid Hglob] [Module R Hglob]
    {Hloc : V → Type*} [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
    (inv : ∀ v : V, Hloc v →ₗ[R] R) (res : ∀ v : V, Hglob →ₗ[R] Hloc v) : Prop :=
  ∀ c : Hglob,
    (fun v : V ↦ inv v (res v c)).HasFiniteSupport ∧ (∑ᶠ v : V, inv v (res v c)) = 0

/-- **Global Class Field Theory Albert–Brauer–Hasse–Noether Reciprocity on
$H^2_{\mathrm{cont}}(G_{F, S}, \mathbb{Q}_p(1))$**: the canonical local rational Tate–Hasse
invariant isomorphisms satisfy `SatisfiesBrauerSumZero` along global-to-local restriction from
`PadicTateH2 (restrictedRamificationGroup p F S) _ 1`. -/
theorem satisfiesBrauerSumZero_restrictedPadicH2 (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SatisfiesBrauerSumZero
      (fun v : HeightOneSpectrum (𝓞 F) ↦
        (localPadicHasseLinearEquiv
          (isCompatibleRootTower_alignedCompletionRoots p F v)).toLinearMap)
      (fun v : HeightOneSpectrum (𝓞 F) ↦
        (fieldToExtPadicH2 p F (v.adicCompletion F) 1).comp
          (restrictedToGlobalPadicH2 p F S)) := by
  intro c
  have hfin :
      (globalCompletionPadicInv p F (restrictedToGlobalPadicH2 p F S c)).HasFiniteSupport := by
    refine (S.finite_toSet.union (finite_setOf_natCast_mem_asIdeal p F)).subset fun v hv ↦ ?_
    rw [Function.mem_support] at hv
    by_contra hnot
    rw [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or] at hnot
    refine hv ?_
    dsimp only [globalCompletionPadicInv]
    rw [fieldToExtPadicH2_restricted_eq_zero_outside p F S c hnot.1 hnot.2, map_zero]
  exact ⟨hfin, finsum_eq_zero_of_hasSum_zero
    (hasSum_globalCompletionPadicInv_zero p F (restrictedToGlobalPadicH2 p F S c)) hfin⟩

/-- **Global Class Field Theory Albert–Brauer–Hasse–Noether Reciprocity on
$H^2_{\mathrm{cont}}(G_{F, S}, K_{\mathfrak{p}}(1))$**: the canonical local `𝔭`-adic Tate–Hasse
invariant isomorphisms satisfy `SatisfiesBrauerSumZero` along global-to-local restriction from
`AdicTateCohomologyH2 p 𝔭 hp𝔭 (restrictedRamificationGroup p F S) _ 1`. -/
theorem satisfiesBrauerSumZero_restrictedAdicH2 (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SatisfiesBrauerSumZero
      (fun v : HeightOneSpectrum (𝓞 F) ↦
        (localAdicHasseLinearEquiv p 𝔭 hp𝔭
          (isCompatibleRootTower_alignedCompletionRoots p F v)).toLinearMap)
      (fun v : HeightOneSpectrum (𝓞 F) ↦
        (fieldToExtAdicH2 p 𝔭 hp𝔭 F (v.adicCompletion F) 1).comp
          (restrictedToGlobalAdicH2 p 𝔭 hp𝔭 F S)) := by
  intro c
  have hfin : (globalCompletionAdicInv p 𝔭 hp𝔭 F
      (restrictedToGlobalAdicH2 p 𝔭 hp𝔭 F S c)).HasFiniteSupport := by
    refine (S.finite_toSet.union (finite_setOf_natCast_mem_asIdeal p F)).subset fun v hv ↦ ?_
    rw [Function.mem_support] at hv
    by_contra hnot
    rw [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or] at hnot
    exact hv (globalCompletionAdicInv_restricted_eq_zero_outside p 𝔭 hp𝔭 F S c hnot.1 hnot.2)
  exact ⟨hfin, finsum_eq_zero_of_hasSum_zero
    (hasSum_globalCompletionAdicInv_zero p 𝔭 hp𝔭 F (restrictedToGlobalAdicH2 p 𝔭 hp𝔭 F S c)) hfin⟩

/-- Rational `Nat.Primes`-indexed `SatisfiesBrauerSumZero` on `H²(G_{ℚ, S}, ℚ_p(1))`. -/
theorem satisfiesBrauerSumZero_ratRestrictedPadicH2 (p : ℕ) [Fact p.Prime]
    (S : Finset Nat.Primes) :
    SatisfiesBrauerSumZero
      (fun q : Nat.Primes ↦
        (localPadicHasseLinearEquiv
          (isCompatibleRootTower_alignedRatPadicRoots p q)).toLinearMap)
      (fun q : Nat.Primes ↦
        (fieldToExtPadicH2 p ℚ ℚ_[(q : ℕ)] 1).comp (restrictedToGlobalPadicH2 p ℚ
          (S.map (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.toEmbedding))) := by
  let e := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
  let S' := S.map e.toEmbedding
  intro c
  obtain ⟨hfin_v, _⟩ := satisfiesBrauerSumZero_restrictedPadicH2 p ℚ S' c
  have hfn : ratPadicInv p (restrictedToGlobalPadicH2 p ℚ S' c) =
      globalCompletionPadicInv p ℚ (restrictedToGlobalPadicH2 p ℚ S' c) ∘ e :=
    funext (ratPadicInv_eq_globalCompletionPadicInv p _)
  have hfin_q : (ratPadicInv p (restrictedToGlobalPadicH2 p ℚ S' c)).HasFiniteSupport := by
    rw [hfn]
    exact hfin_v.preimage e.injective.injOn
  exact ⟨hfin_q, finsum_eq_zero_of_hasSum_zero
    (hasSum_ratPadicInv_zero p (restrictedToGlobalPadicH2 p ℚ S' c)) hfin_q⟩

/-- Rational `Nat.Primes`-indexed `SatisfiesBrauerSumZero` on `H²(G_{ℚ, S}, K_𝔭(1))`. -/
theorem satisfiesBrauerSumZero_ratRestrictedAdicH2 (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (S : Finset Nat.Primes) :
    SatisfiesBrauerSumZero
      (fun q : Nat.Primes ↦
        (localAdicHasseLinearEquiv p 𝔭 hp𝔭
          (isCompatibleRootTower_alignedRatPadicRoots p q)).toLinearMap)
      (fun q : Nat.Primes ↦
        (fieldToExtAdicH2 p 𝔭 hp𝔭 ℚ ℚ_[(q : ℕ)] 1).comp (restrictedToGlobalAdicH2 p 𝔭 hp𝔭 ℚ
          (S.map (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.toEmbedding))) := by
  let e := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
  let S' := S.map e.toEmbedding
  intro c
  obtain ⟨hfin_v, _⟩ := satisfiesBrauerSumZero_restrictedAdicH2 p 𝔭 hp𝔭 ℚ S' c
  have hfn : ratAdicInv p 𝔭 hp𝔭 (restrictedToGlobalAdicH2 p 𝔭 hp𝔭 ℚ S' c) =
      globalCompletionAdicInv p 𝔭 hp𝔭 ℚ (restrictedToGlobalAdicH2 p 𝔭 hp𝔭 ℚ S' c) ∘ e :=
    funext (ratAdicInv_eq_globalCompletionAdicInv p 𝔭 hp𝔭 _)
  have hfin_q : (ratAdicInv p 𝔭 hp𝔭
      (restrictedToGlobalAdicH2 p 𝔭 hp𝔭 ℚ S' c)).HasFiniteSupport := by
    rw [hfn]
    exact hfin_v.preimage e.injective.injOn
  exact ⟨hfin_q, finsum_eq_zero_of_hasSum_zero
    (hasSum_ratAdicInv_zero p 𝔭 hp𝔭 (restrictedToGlobalAdicH2 p 𝔭 hp𝔭 ℚ S' c)) hfin_q⟩

/-- **Global Poitou–Tate Cup-Product Reciprocity (`NumberTheory.SatisfiesGlobalReciprocity`)**:
if outside `S : Finset Nat.Primes` the local cup products lie in the image of unramified degree-two
inflation from `G_{ℚ_q} ⧸ I q` for metric inertia subgroups `I q`, then `localAdicHasseLinearEquiv`
composed with `cupLoc` satisfies `NumberTheory.SatisfiesGlobalReciprocity`. -/
theorem satisfiesGlobalReciprocity_unramifiedOutside_cup (p : ℕ) [hp : Fact p.Prime] {K : Type*}
    [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (𝔭.adicCompletion K) M₁] [AddCommGroup M₂]
    [Module (𝔭.adicCompletion K) M₂] {L₁ L₂ : Nat.Primes → Type*} [∀ q, AddCommGroup (L₁ q)]
    [∀ q, Module (𝔭.adicCompletion K) (L₁ q)] [∀ q, AddCommGroup (L₂ q)]
    [∀ q, Module (𝔭.adicCompletion K) (L₂ q)]
    (loc₁ : ∀ q : Nat.Primes, M₁ →ₗ[𝔭.adicCompletion K] L₁ q)
    (loc₂ : ∀ q : Nat.Primes, M₂ →ₗ[𝔭.adicCompletion K] L₂ q)
    (cupGlob : M₁ →ₗ[𝔭.adicCompletion K] M₂ →ₗ[𝔭.adicCompletion K]
      AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup ℚ)
        (continuousLocalCyclotomicCharacter p ℚ) 1)
    (cupLoc : ∀ q : Nat.Primes,
      L₁ q →ₗ[𝔭.adicCompletion K] L₂ q →ₗ[𝔭.adicCompletion K]
        AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup ℚ_[(q : ℕ)])
          (continuousLocalCyclotomicCharacter p ℚ_[(q : ℕ)]) 1)
    (hnat : ∀ (q : Nat.Primes) (x : M₁) (y : M₂),
      fieldToExtAdicH2 p 𝔭 hp𝔭 ℚ ℚ_[(q : ℕ)] 1 (cupGlob x y) = cupLoc q (loc₁ q x) (loc₂ q y))
    (I : ∀ q : Nat.Primes, Subgroup (Field.absoluteGaloisGroup ℚ_[(q : ℕ)]))
    [hIN : ∀ q : Nat.Primes, (I q).Normal]
    (hI : ∀ q : Nat.Primes, ∀ σ : Field.absoluteGaloisGroup ℚ_[(q : ℕ)],
      σ ∈ I q ↔ ∀ x : AlgebraicClosure ℚ_[(q : ℕ)], ‖x‖ ≤ 1 → ‖σ.toRingEquiv x - x‖ < 1)
    (S : Finset Nat.Primes)
    (hur : ∀ (q : Nat.Primes), q ∉ S → (q : ℕ) ≠ p → ∀ (x : M₁) (y : M₂),
      (cupLoc q (loc₁ q x) (loc₂ q y)).val ∈
        (explicitInfl2 (Field.absoluteGaloisGroup ℚ_[(q : ℕ)])
          (AdicTateTwist p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p ℚ_[(q : ℕ)]) 1)
          (I q)).range) :
    NumberTheory.SatisfiesGlobalReciprocity
      (fun q : Nat.Primes ↦
        LinearMap.compr₂ (cupLoc q)
          (localAdicHasseLinearEquiv p 𝔭 hp𝔭
            (isCompatibleRootTower_alignedRatPadicRoots p q)).toLinearMap)
      loc₁ loc₂ := by
  intro x y
  have hfn : (fun q : Nat.Primes ↦
      (LinearMap.compr₂ (cupLoc q)
         (localAdicHasseLinearEquiv p 𝔭 hp𝔭
           (isCompatibleRootTower_alignedRatPadicRoots p q)).toLinearMap)
        (loc₁ q x) (loc₂ q y)) =
      ratAdicInv p 𝔭 hp𝔭 (cupGlob x y) := by
    funext q
    change localAdicHasseLinearEquiv p 𝔭 hp𝔭 _ (cupLoc q (loc₁ q x) (loc₂ q y)) =
      localAdicHasseLinearEquiv p 𝔭 hp𝔭 _ (fieldToExtAdicH2 p 𝔭 hp𝔭 ℚ ℚ_[(q : ℕ)] 1 (cupGlob x y))
    rw [hnat q x y]
  rw [hfn]
  let pPrime : Nat.Primes := ⟨p, hp.out⟩
  have hfin : (ratAdicInv p 𝔭 hp𝔭 (cupGlob x y)).HasFiniteSupport := by
    refine (insert pPrime S).finite_toSet.subset fun q hq ↦ ?_
    rw [Function.mem_support] at hq
    by_contra hnot
    rw [Finset.mem_coe, Finset.mem_insert, not_or] at hnot
    have hqp : (q : ℕ) ≠ p := fun heq ↦ hnot.1 (Subtype.ext heq)
    rcases hur q hnot.2 hqp x y with ⟨u₀, hu₀⟩
    have hzero_val : (cupLoc q (loc₁ q x) (loc₂ q y)).val = 0 := by
      rw [← hu₀]
      exact explicitInfl2_eq_zero_of_mem_iff_norm_sub_lt_one p (q : ℕ) 𝔭 hp𝔭 hqp
        one_ne_zero (I q) (hI q) u₀
    have hcup0 : cupLoc q (loc₁ q x) (loc₂ q y) = 0 := AdicTateCohomologyH2.ext hzero_val
    refine hq ?_
    dsimp only [ratAdicInv]
    rw [hnat q x y, hcup0, map_zero]
  exact ⟨hfin, finsum_eq_zero_of_hasSum_zero (hasSum_ratAdicInv_zero p 𝔭 hp𝔭 (cupGlob x y)) hfin⟩

/-- First concrete standard-axiom local linear Hasse invariant producer on `ℚ_[q]`. -/
@[expose] def localCanonicalPadicInvMap (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    PadicTateH2 (Field.absoluteGaloisGroup ℚ_[q])
      (continuousLocalCyclotomicCharacter p ℚ_[q]) 1 →ₗ[ℚ_[p]] ℚ_[p] :=
  (localPadicHasseLinearEquiv (isCompatibleRootTower_chosenPadicCompatibleRoots p q)).toLinearMap

/-- Second concrete standard-axiom local linear Hasse invariant producer on `ℚ_[q]` (`p`-scaled). -/
@[expose] def localScaledPadicInvMap (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    PadicTateH2 (Field.absoluteGaloisGroup ℚ_[q])
      (continuousLocalCyclotomicCharacter p ℚ_[q]) 1 →ₗ[ℚ_[p]] ℚ_[p] :=
  (p : ℚ_[p]) • localCanonicalPadicInvMap p q

/-- Non-vanishing and distinctness of `localCanonicalPadicInvMap` and `localScaledPadicInvMap`. -/
theorem localCanonicalAndScaledPadicInvMap_distinct_nonzero (p q : ℕ) [hp : Fact p.Prime]
    [Fact q.Prime] :
    localCanonicalPadicInvMap p q ≠ 0 ∧ localScaledPadicInvMap p q ≠ 0 ∧
      localCanonicalPadicInvMap p q ≠ localScaledPadicInvMap p q := by
  let c := (localPadicHasseLinearEquiv (isCompatibleRootTower_chosenPadicCompatibleRoots p q)).symm
    1
  have hc1 : localCanonicalPadicInvMap p q c = 1 := LinearEquiv.apply_symm_apply _ 1
  have hp_ne0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨fun h ↦ (one_ne_zero : (1 : ℚ_[p]) ≠ 0) (hc1.symm.trans
      (by simpa using LinearMap.congr_fun h c)),
    fun h ↦ hp_ne0 (by simpa [localScaledPadicInvMap, hc1] using LinearMap.congr_fun h c),
    fun h ↦ ?_⟩
  have hev := LinearMap.congr_fun h c
  simp only [localScaledPadicInvMap, LinearMap.smul_apply, hc1, smul_eq_mul, mul_one] at hev
  exact hp.out.ne_one (Nat.cast_injective (R := ℚ_[p]) (by simpa using hev.symm))

/-- Concrete `0`-binder finite set `{2, 5}` of bad rational primes. -/
@[expose] def ratBadPrimePair : Finset Nat.Primes :=
  {⟨2, Nat.prime_two⟩, ⟨5, Nat.prime_five⟩}

/-- Closed `0`-binder verification of `SatisfiesBrauerSumZero` at $p = 3$ and $S = \{2, 5\}$. -/
theorem satisfiesBrauerSumZero_ratTernaryBadPrimePair :
    SatisfiesBrauerSumZero
      (fun q : Nat.Primes ↦
        (localPadicHasseLinearEquiv
          (isCompatibleRootTower_alignedRatPadicRoots 3 q)).toLinearMap)
      (fun q : Nat.Primes ↦
        (fieldToExtPadicH2 3 ℚ ℚ_[(q : ℕ)] 1).comp (restrictedToGlobalPadicH2 3 ℚ
          (ratBadPrimePair.map
            (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.toEmbedding))) :=
  satisfiesBrauerSumZero_ratRestrictedPadicH2 3 ratBadPrimePair

/-- First closed `0`-binder local linear Hasse invariant map over $\mathbb{Q}_2$ at $p = 3$. -/
@[expose] def localCanonicalTernaryInvMapTwo :
    PadicTateH2 (Field.absoluteGaloisGroup ℚ_[2])
      (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 →ₗ[ℚ_[3]] ℚ_[3] :=
  localCanonicalPadicInvMap 3 2

/-- Second closed `0`-binder local linear Hasse invariant map over $\mathbb{Q}_2$ at $p = 3$. -/
@[expose] def localScaledTernaryInvMapTwo :
    PadicTateH2 (Field.absoluteGaloisGroup ℚ_[2])
      (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 →ₗ[ℚ_[3]] ℚ_[3] :=
  localScaledPadicInvMap 3 2

/-- Non-vanishing and distinctness of the closed `0`-binder local invariant maps. -/
theorem localTernaryInvMapsTwo_distinct_nonzero :
    localCanonicalTernaryInvMapTwo ≠ 0 ∧ localScaledTernaryInvMapTwo ≠ 0 ∧
      localCanonicalTernaryInvMapTwo ≠ localScaledTernaryInvMapTwo :=
  localCanonicalAndScaledPadicInvMap_distinct_nonzero 3 2

end RestrictedBrauerAndCupDuality

end PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw

end
