/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.AbelianTwistBound.AbelianShaFiniteness
public import PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.GlobalBrauerReciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
public import TauCeti.NumberTheory.ClassFieldTheory.MuNRep
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.OutsideBrauer
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Unramified
import TauCeti.NumberTheory.ClassFieldTheory.Local.CyclicClass
import TauCeti.NumberTheory.ClassFieldTheory.Local.Symbol
import TauCeti.NumberTheory.LocalField.Teichmuller
import TauCeti.NumberTheory.LocalField.Unramified.Existence

/-!
# Local Metric Lift Places, Unramified Brauer Vanishing, and Kummer-Cup Valuation Divisibility

This module establishes the local $p$-adic metric and Brauer-group ingredients underpinning the
mod-$\ell^n$ global Brauer reciprocity law over $\mathbb{Q}$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Local-global metric places and inertia/Frobenius compatibility** (`padicLiftEmb`,
   `localToGalΩ`, `padicLiftPlace`, `localToGalΩ_mem_decompGroup`, `localToGalΩ_mem_inertiaGroup`,
   `localToGalΩ_isFrob`): constructs a place of $\Omega$ above each prime $q$ via the metric
   extension of the $q$-adic norm on $\overline{\mathbb{Q}_q}$ and shows that the local-to-global
   map sends inertia to inertia and arithmetic Frobenius lifts to Frobenius elements.
2. **Unramified Brauer vanishing** (`modPowH2ToBr_explicitInfl2_eq_zero`): every inflation class
   in $H^2(G_{\mathbb{Q}_p} / I_p, (\mathbb{Z}/\ell^n)(1)^{I_p})$ maps to $0$ in
   $\mathrm{Br}(\mathbb{Q}_p)$ for $p \ne \ell$.
3. **Local Kummer-cup valuation divisibility** (`local_unramified_cup_inv_zero_implies_val_dvd`):
   for $q \equiv 1 \pmod{\ell^n}$ ($n \ge 1$), vanishing of the local Brauer invariant of the cup
   product of a Kummer class $\delta(a)$ with the canonical unramified character forces
   $\ell^n \mid v_q(a)$.

## Main results

* `PaperLib.NumberTheory.Iwasawa.AbelianTwistBound.modPowH2ToBr_explicitInfl2_eq_zero`
* `PaperLib.NumberTheory.Iwasawa.AbelianTwistBound.local_unramified_cup_inv_zero_implies_val_dvd`

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics **67**, Springer (1979), Ch. XIII–XIV.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer
  (2008), Ch. VII–VIII, doi:10.1007/978-3-540-37889-1.
-/

public section

noncomputable section

open Finset Function Ideal IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
  NumberField PaperLib PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
  TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology ValuativeRel
open scoped BigOperators NumberField Pointwise Topology
  PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw

namespace PaperLib.NumberTheory.Iwasawa.AbelianTwistBound

attribute [local instance]
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSubsingletonZero
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instModulePadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG

/-! ### 1. Local-Global Metric Places and Unramified Brauer Vanishing -/

section LocalGlobalMetric

/-- View an element of `Field.absoluteGaloisGroup K` as an automorphism in
`Gal(AlgebraicClosure K/K)`. -/
@[expose] def toGalAutLoc {K : Type*} [Field K] (g : Field.absoluteGaloisGroup K) :
    Gal(AlgebraicClosure K/K) := g

private def padicAlgClAbsVal (q : ℕ) [Fact q.Prime]
    (L : IntermediateField ℚ_[q] (AlgebraicClosure ℚ_[q]))
    (g : Gal(AlgebraicClosure ℚ_[q]/ℚ_[q])) : AbsoluteValue L ℝ where
  toFun z := ‖g (z : AlgebraicClosure ℚ_[q])‖
  map_mul' _ _ := by rw [Subalgebra.coe_mul, map_mul, norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' _ := by rw [norm_eq_zero, map_eq_zero_iff g g.injective, ZeroMemClass.coe_eq_zero]
  add_le' _ _ := by rw [Subalgebra.coe_add, map_add]; exact norm_add_le _ _

private lemma padicAlgClAbsVal_eq_norm (q : ℕ) [Fact q.Prime]
    (L : IntermediateField ℚ_[q] (AlgebraicClosure ℚ_[q]))
    (g : Gal(AlgebraicClosure ℚ_[q]/ℚ_[q])) (z : L) :
    ‖g (z : AlgebraicClosure ℚ_[q])‖ =
      @Norm.norm L (algebraicExtensionNormedField ℚ_[q] L).toNorm z :=
  algebraicExtensionNormedField_norm_unique (K := ℚ_[q]) (f := padicAlgClAbsVal q L g) (fun a ↦ by
    change ‖g (algebraMap ℚ_[q] (AlgebraicClosure ℚ_[q]) a)‖ = _
    rw [AlgEquiv.commutes, PadicAlgCl.norm_extends q a]
    have hnn := congrArg NNReal.toReal (Padic.normalizedAbsoluteValue_eq_nnnorm q a)
    rw [coe_nnNorm] at hnn; exact_mod_cast hnn.symm) z

private lemma padicAlgCl_norm_gal_eq (q : ℕ) [Fact q.Prime]
    (g : Gal(AlgebraicClosure ℚ_[q]/ℚ_[q])) (x : AlgebraicClosure ℚ_[q]) : ‖g x‖ = ‖x‖ := by
  have : FiniteDimensional ℚ_[q] ℚ_[q]⟮x⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let L := normalClosure ℚ_[q] ℚ_[q]⟮x⟯ (AlgebraicClosure ℚ_[q])
  have : FiniteDimensional ℚ_[q] L := normalClosure.is_finiteDimensional _ _ _
  let xL : L := ⟨x, IntermediateField.le_normalClosure _ (mem_adjoin_simple_self ℚ_[q] x)⟩
  exact (padicAlgClAbsVal_eq_norm q L g xL).trans (padicAlgClAbsVal_eq_norm q L 1 xL).symm

private def padicAlgClValSubring (q : ℕ) [Fact q.Prime] :
    ValuationSubring (AlgebraicClosure ℚ_[q]) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a * b‖ ≤ 1; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg b)).trans (by simpa using hb)
  one_mem' := by change ‖(1 : AlgebraicClosure ℚ_[q])‖ ≤ 1; simp
  add_mem' {a b} ha hb := (PadicAlgCl.isNonarchimedean q a b).trans (max_le ha hb)
  zero_mem' := by change ‖(0 : AlgebraicClosure ℚ_[q])‖ ≤ 1; simp
  neg_mem' {a} ha := by change ‖-a‖ ≤ 1; rwa [norm_neg]
  mem_or_inv_mem' a := (le_or_gt ‖a‖ 1).imp_right fun h ↦ by
    change ‖a⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le

private lemma padicAlgClValSubring_val_lt_one_iff (q : ℕ) [Fact q.Prime]
    (x : AlgebraicClosure ℚ_[q]) : (padicAlgClValSubring q).valuation x < 1 ↔ ‖x‖ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rw [← not_le, ← inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0)),
      ← map_inv₀, ValuationSubring.valuation_le_one_iff,
      show x⁻¹ ∈ padicAlgClValSubring q ↔ ‖x⁻¹‖ ≤ 1 from Iff.rfl, norm_inv, not_le,
      one_lt_inv₀ (norm_pos_iff.mpr hx0)]


private lemma padic_frob_norm_sub_pow_lt_one (q : ℕ) [Fact q.Prime]
    {σ : Field.absoluteGaloisGroup ℚ_[q]} (hσ : IsArithFrobeniusLift ℚ_[q] σ)
    {y : AlgebraicClosure ℚ_[q]} (hy : ‖y‖ ≤ 1) : ‖(toGalAutLoc σ) y - y ^ q‖ < 1 := by
  have : FiniteDimensional ℚ_[q] ℚ_[q]⟮y⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  let L := normalClosure ℚ_[q] ℚ_[q]⟮y⟯ (AlgebraicClosure ℚ_[q])
  have : FiniteDimensional ℚ_[q] L := normalClosure.is_finiteDimensional _ _ _
  have : Normal ℚ_[q] L := normalClosure.normal _ _ _
  let _ := algebraicExtensionValuativeRel ℚ_[q] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[q] L
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[q] L
  have := algebraicExtension_valuativeExtension ℚ_[q] L
  have hnorm1 : @Norm.norm L (algebraicExtensionNormedField ℚ_[q] L).toNorm 1 = 1 := by
    let _ := algebraicExtensionNormedField ℚ_[q] L; exact norm_one
  have hyL : y ∈ L := IntermediateField.le_normalClosure _ (mem_adjoin_simple_self _ y)
  have hy_int : (⟨y, hyL⟩ : L) ∈ 𝒪[L] := by
    rw [Valuation.mem_integer_iff, ← map_one (valuation L), ← (valuation L).vle_iff_le,
      algebraicExtensionValuativeRel_vle_iff, hnorm1, ← padicAlgClAbsVal_eq_norm q L 1]
    exact hy
  let yO : 𝒪[L] := ⟨⟨y, hyL⟩, hy_int⟩
  have hres := hσ.restrictNormal_smul_residueField_eq_pow (σ := toGalAutLoc σ) L
    (IsLocalRing.residue 𝒪[L] yO)
  rw [Padic.natCard_residueField q, ← IsLocalRing.ResidueField.residue_smul, ← map_pow] at hres
  let dO : 𝒪[L] := AlgEquiv.restrictNormal (toGalAutLoc σ) L • yO - yO ^ q
  have hval_lt : valuation L (dO : L) < 1 :=
    Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
      ((IsLocalRing.residue_eq_zero_iff dO).mp (by dsimp only [dO]; rw [map_sub, hres, sub_self]))
  have hcoe : ((dO : L) : AlgebraicClosure ℚ_[q]) = (toGalAutLoc σ) y - y ^ q := by
    dsimp only [dO]
    rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, AlgEquiv.coe_smul_integerRing,
      AlgEquiv.restrictNormal_apply, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
  have hdn : ‖((dO : L) : AlgebraicClosure ℚ_[q])‖ =
      @Norm.norm L (algebraicExtensionNormedField ℚ_[q] L).toNorm (dO : L) :=
    padicAlgClAbsVal_eq_norm q L 1 (dO : L)
  rw [← hcoe, hdn]
  by_contra hge
  have hvle : (1 : L) ≤ᵥ (dO : L) :=
    (algebraicExtensionValuativeRel_vle_iff (1 : L) (dO : L)).mpr (hnorm1.symm ▸ not_lt.mp hge)
  exact hval_lt.not_ge (by simpa only [map_one] using (ValuativeRel.valuation L).vle_iff_le.mp hvle)


/-- Inflation-restriction vanishing for discrete $1$-cocycles vanishing on a normal subgroup of
invertible index. -/
theorem h1_eq_zero_of_vanish_normal_coprime {G M O : Type*} [Group G] [TopologicalSpace G]
    [CommRing O] [AddCommGroup M] [Module O M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G O M]
    (H : Subgroup G) [H.Normal] [Finite (G ⧸ H)]
    (hd_unit : IsUnit (Nat.card (G ⧸ H) : O))
    (c : ContCohomology.Z1 G M) (hcH : ∀ h ∈ H, c.1 h = 0) :
    (c : ContCohomology.Z1 G M ⧸ (ContCohomology.B1 G M).addSubgroupOf (ContCohomology.Z1 G M)) =
      0 := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hcoc : groupCohomology.IsCocycle₁ c.1 := (mem_Z1_iff.mp c.2).2
  have hc_coset : ∀ g h : G, g⁻¹ * h ∈ H → c.1 h = c.1 g := fun g h hgh ↦ by
    rw [show h = g * (g⁻¹ * h) by simp, hcoc, hcH _ hgh, smul_zero, zero_add]
  let f : G ⧸ H → M := fun q ↦ c.1 (Quotient.out q)
  have hf_mk : ∀ g : G, f (QuotientGroup.mk g) = c.1 g := fun g ↦
    hc_coset g _ (QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk g)).symm)
  obtain ⟨u, hu⟩ := hd_unit
  let m₀ : M := -((u⁻¹ : Oˣ) • ∑ t : G ⧸ H, f t)
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  refine mem_B1_iff.mpr ⟨m₀, fun g ↦ ?_⟩
  have hshift : ∑ t : G ⧸ H, g • f t = ∑ t : G ⧸ H, f t - (Fintype.card (G ⧸ H)) • c.1 g := by
    have h1 : ∑ t : G ⧸ H, (c.1 g + g • f t) = ∑ t : G ⧸ H, f (QuotientGroup.mk g * t) :=
      Finset.sum_congr rfl fun t _ ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
        rw [← QuotientGroup.mk_mul, hf_mk, hf_mk, hcoc, add_comm]
    have hsum_eq : ∑ t : G ⧸ H, f (QuotientGroup.mk g * t) = ∑ t : G ⧸ H, f t :=
      Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk g)) _ f (fun _ ↦ rfl)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hsum_eq] at h1
    exact eq_sub_of_add_eq' h1
  have hsmul_d : (Fintype.card (G ⧸ H) : O) • ((u⁻¹ : Oˣ) • c.1 g) = c.1 g := by
    rw [← Nat.card_eq_fintype_card, ← hu, Units.smul_def, smul_smul, Units.mul_inv, one_smul]
  calc g • m₀ - m₀
      = -((u⁻¹ : Oˣ) • (∑ t : G ⧸ H, g • f t - ∑ t : G ⧸ H, f t)) := by
        simp only [m₀, smul_neg, neg_sub_neg, ← smul_sub, ← smul_sum, smul_comm g (u⁻¹ : Oˣ)]
        rw [← neg_sub, smul_neg]
    _ = (u⁻¹ : Oˣ) • ((Fintype.card (G ⧸ H)) • c.1 g) := by
        rw [hshift, sub_sub_cancel_left, smul_neg, neg_neg]
    _ = c.1 g := by
        rw [← Nat.cast_smul_eq_nsmul O, smul_comm (u⁻¹ : Oˣ) (Fintype.card (G ⧸ H) : O), hsmul_d]

private lemma exists_unramified_factor_of_Z2 {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (p : Nat.Primes) (hpℓ : (p : ℕ) ≠ ℓ) (n : ℕ)
    (c : ContCohomology.Z2 (Field.absoluteGaloisGroup ℚ_[(p : ℕ)] ⧸ inertiaSubgroup ℚ_[(p : ℕ)])
      (FixedPoints.addSubgroup (inertiaSubgroup ℚ_[(p : ℕ)])
        (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n))) :
    let K := ℚ_[(p : ℕ)]; let G := Field.absoluteGaloisGroup K; let I := inertiaSubgroup K
    ∃ (U_c : OpenNormalSubgroup (G ⧸ I))
      (c_desc : ContCohomology.Z2 ((G ⧸ I) ⧸ U_c.toSubgroup)
        (FixedPoints.addSubgroup U_c.toSubgroup
          (FixedPoints.addSubgroup I
            (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ K) 1 n))))
      (f : ℕ) (_ : f ≠ 0),
      let L : IntermediateField K (SeparableClosure K) :=
        unramifiedExtension K (SeparableClosure K) f
      (∀ g h, (c_desc.1 (QuotientGroup.mk g, QuotientGroup.mk h)).1 = c.1 (g, h)) ∧
      (∀ z : SeparableClosure K, z ^ (ℓ ^ n) = 1 → z ∈ L) ∧
      (∀ g : AbsoluteGaloisGroup K, L.val.restrictNormalHom g = 1 →
        (QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv K).symm g) : G ⧸ I) ∈
          U_c.toSubgroup) := by
  classical
  intro K G I
  let eQ := quotientInertiaSubgroupEquiv K
  have _ : TotallyDisconnectedSpace (G ⧸ I) :=
    ⟨fun s _ hs x hx y hy ↦ eQ.injective <|
      TotallyDisconnectedSpace.isTotallyDisconnected_univ (eQ '' s) (Set.subset_univ _)
        (hs.image eQ eQ.continuous.continuousOn) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩⟩
  obtain ⟨U_c, c_desc, hc_desc⟩ := exists_openNormalSubgroup_descendZ2 c
  let V : Subgroup G := U_c.toSubgroup.comap (QuotientGroup.mk' I)
  have hV_nhds : (V : Set G) ∈ 𝓝 (1 : G) :=
    (U_c.isOpen.preimage continuous_quot_mk).mem_nhds
      (by change QuotientGroup.mk (1 : G) ∈ U_c.toSubgroup
          rw [QuotientGroup.mk_one]; exact U_c.toSubgroup.one_mem)
  obtain ⟨F₀, hF₀_fin, hF₀_sub⟩ :=
    (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) (V : Set G)).mp hV_nhds
  have : FiniteDimensional K F₀ := hF₀_fin
  let E_fin := normalClosure K F₀ (AlgebraicClosure K)
  have _ : FiniteDimensional K E_fin := normalClosure.is_finiteDimensional K F₀ _
  have _ : Normal K E_fin := normalClosure.normal K F₀ _
  let J : Subgroup Gal(E_fin/K) := I.map (AlgEquiv.restrictNormalHom E_fin)
  let K₀_alg := (IntermediateField.fixedField J).map E_fin.val
  have _ : FiniteDimensional K K₀_alg :=
    ((IntermediateField.fixedField J).equivMap E_fin.val).toLinearEquiv.finiteDimensional
  let _ := algebraicExtensionValuativeRel K K₀_alg
  let _ := algebraicExtensionNormedFieldTopology K K₀_alg
  have := finiteExtension_isNonarchimedeanLocalField K K₀_alg
  have := algebraicExtension_valuativeExtension K K₀_alg
  have : IsUnramified K K₀_alg := (inertiaSubgroup_le_fixingSubgroup_iff K₀_alg).mp fun τ hτ ↦ by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    have hxJ := hx ⟨AlgEquiv.restrictNormalHom E_fin τ, ⟨τ, hτ, rfl⟩⟩
    change (toGalAutLoc τ) (algebraMap E_fin (AlgebraicClosure K) x) = _
    rw [← AlgEquiv.restrictNormal_commutes (toGalAutLoc τ) E_fin x]
    exact congrArg (algebraMap E_fin (AlgebraicClosure K)) hxJ
  let f₀ : ℕ := Module.finrank K K₀_alg; let f : ℕ := f₀ * (ℓ ^ n).totient
  have htot_pos : 0 < (ℓ ^ n).totient := Nat.totient_pos.mpr (pow_pos hℓ.out.pos n)
  have hf_ne : f ≠ 0 := mul_ne_zero Module.finrank_pos.ne' htot_pos.ne'
  refine ⟨U_c, c_desc, f, hf_ne, hc_desc, fun z hz ↦ ?_, fun g hg ↦ ?_⟩
  · have hq : (Nat.card 𝓀[K]).Coprime (ℓ ^ n) := by
      rw [Padic.natCard_residueField (p : ℕ)]
      exact ((Nat.coprime_primes p.prop hℓ.out).mpr hpℓ).pow_right n
    refine unramifiedExtension_le_of_dvd hf_ne (dvd_mul_left _ f₀) ?_
    rw [unramifiedExtension_def]
    refine IntermediateField.subset_adjoin _ _ ?_
    rw [Polynomial.mem_rootSet, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
    refine ⟨fun h0 ↦ ?_, pow_pow_totient_eq_self hq hz⟩
    have h1 := congrArg (fun poly : Polynomial K ↦ poly.coeff 1) h0
    have hgt : 1 < Nat.card 𝓀[K] ^ (ℓ ^ n).totient :=
      Nat.one_lt_pow htot_pos.ne' Finite.one_lt_card
    simp [Polynomial.coeff_X_pow, hgt.ne] at h1
  · let L : IntermediateField K (SeparableClosure K) :=
      unramifiedExtension K (SeparableClosure K) f
    let hg_alg := (absoluteGaloisGroupRestrictEquiv K).symm g
    have hmem_J : AlgEquiv.restrictNormalHom E_fin hg_alg ∈ J := by
      rw [← IntermediateField.fixingSubgroup_fixedField J]
      rintro ⟨x, hx⟩
      apply E_fin.val.injective
      change algebraMap E_fin (AlgebraicClosure K) ((toGalAutLoc hg_alg).restrictNormal E_fin x) =
        (x : AlgebraicClosure K)
      rw [AlgEquiv.restrictNormal_commutes]
      have hx_le : (x : AlgebraicClosure K) ∈ unramifiedExtension K (AlgebraicClosure K) f := by
        have hx1 : (x : AlgebraicClosure K) ∈ K₀_alg := ⟨x, hx, rfl⟩
        rw [K₀_alg.eq_unramifiedExtension_finrank] at hx1
        exact unramifiedExtension_le_of_dvd hf_ne (dvd_mul_right f₀ _) hx1
      let xS := (Iwasawa.sepEquivAlgClosure K).symm (x : AlgebraicClosure K)
      have hxS_L : xS ∈ L := map_unramifiedExtension_le f
        (Iwasawa.sepEquivAlgClosure K).symm.toAlgHom ⟨_, hx_le, rfl⟩
      have hg_xS : g xS = xS := by
        have := AlgHom.restrictNormalHom_commutes L.val g ⟨xS, hxS_L⟩
        rw [hg, AlgEquiv.one_apply] at this; exact this.symm
      have hxS_coe : (xS : AlgebraicClosure K) = (x : AlgebraicClosure K) :=
        (Iwasawa.sepEquivAlgClosure K).apply_symm_apply _
      rw [← hxS_coe]
      exact (absoluteGaloisGroupRestrictEquiv_symm_apply_coe K g xS).trans (congrArg _ hg_xS)
    obtain ⟨τ, hτ, hτ_eq⟩ := hmem_J
    let τG : G := τ
    have hfix_F₀ : τG⁻¹ * hg_alg ∈ F₀.fixingSubgroup := fun y ↦ by
      have hyE : (y : AlgebraicClosure K) ∈ E_fin := IntermediateField.le_normalClosure F₀ y.2
      have h1 : AlgEquiv.restrictNormalHom E_fin (τ⁻¹ * toGalAutLoc hg_alg) = 1 := by
        rw [map_mul, map_inv]
        change (AlgEquiv.restrictNormalHom E_fin τ)⁻¹ * AlgEquiv.restrictNormalHom E_fin hg_alg = 1
        rw [hτ_eq, inv_mul_cancel]
      have h2 := congrArg (fun φ : Gal(E_fin/K) ↦
        algebraMap E_fin (AlgebraicClosure K) (φ ⟨y.1, hyE⟩)) h1
      rw [AlgEquiv.one_apply] at h2
      change (algebraMap E_fin (AlgebraicClosure K))
          (((τ⁻¹ * toGalAutLoc hg_alg).restrictNormal E_fin) ⟨y.1, hyE⟩) = y.1 at h2
      rw [AlgEquiv.restrictNormal_commutes] at h2
      exact h2
    have hmemV : (QuotientGroup.mk (τG⁻¹ * hg_alg) : G ⧸ I) ∈ U_c.toSubgroup := hF₀_sub hfix_F₀
    have hmk_eq : (QuotientGroup.mk hg_alg : G ⧸ I) = QuotientGroup.mk (τG⁻¹ * hg_alg) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        (QuotientGroup.eq_one_iff τG).mpr hτ, inv_one, one_mul]
    rwa [hmk_eq]

private lemma mk_unitsZ2_eq_zero_of_unramified_factor {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (p : Nat.Primes) {ζ : ℕ → SeparableClosure ℚ_[(p : ℕ)]} (hζ : IsCompatibleRootTower ℓ ζ)
    (n : ℕ)
    (c : ContCohomology.Z2 (Field.absoluteGaloisGroup ℚ_[(p : ℕ)] ⧸ inertiaSubgroup ℚ_[(p : ℕ)])
      (FixedPoints.addSubgroup (inertiaSubgroup ℚ_[(p : ℕ)])
        (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n)))
    (U_c : OpenNormalSubgroup
      (Field.absoluteGaloisGroup ℚ_[(p : ℕ)] ⧸ inertiaSubgroup ℚ_[(p : ℕ)]))
    (c_desc : ContCohomology.Z2
      ((Field.absoluteGaloisGroup ℚ_[(p : ℕ)] ⧸ inertiaSubgroup ℚ_[(p : ℕ)]) ⧸ U_c.toSubgroup)
      (FixedPoints.addSubgroup U_c.toSubgroup
        (FixedPoints.addSubgroup (inertiaSubgroup ℚ_[(p : ℕ)])
          (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n))))
    (f : ℕ) (hf_ne : f ≠ 0)
    (hc_desc : ∀ g h, (c_desc.1 (QuotientGroup.mk g, QuotientGroup.mk h)).1 = c.1 (g, h))
    (hroot_mem : ∀ z : SeparableClosure ℚ_[(p : ℕ)], z ^ (ℓ ^ n) = 1 →
      z ∈ unramifiedExtension ℚ_[(p : ℕ)] (SeparableClosure ℚ_[(p : ℕ)]) f)
    (hL_ker : ∀ g : AbsoluteGaloisGroup ℚ_[(p : ℕ)],
      (unramifiedExtension ℚ_[(p : ℕ)] (SeparableClosure ℚ_[(p : ℕ)]) f).val.restrictNormalHom g =
          1 →
        (QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv ℚ_[(p : ℕ)]).symm g) :
          Field.absoluteGaloisGroup ℚ_[(p : ℕ)] ⧸ inertiaSubgroup ℚ_[(p : ℕ)]) ∈ U_c.toSubgroup)
    (zU : ContCohomology.Z2 (AbsoluteGaloisGroup ℚ_[(p : ℕ)]) (UnitsCoeff ℚ_[(p : ℕ)]))
    (hzU_val : ∀ g₁ g₂ : AbsoluteGaloisGroup ℚ_[(p : ℕ)],
      (zU.1 (g₁, g₂) : UnitsCoeff ℚ_[(p : ℕ)]) =
        kummerCoeffInclHom ℚ_[(p : ℕ)] (ℓ ^ n) (modPowEquivKummerCoeff hζ n
          (c.1 (QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv ℚ_[(p : ℕ)]).symm g₁),
            QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv ℚ_[(p : ℕ)]).symm g₂))).1)) :
    (QuotientAddGroup.mk zU :
      ContCohomology.H2 (AbsoluteGaloisGroup ℚ_[(p : ℕ)]) (UnitsCoeff ℚ_[(p : ℕ)])) = 0 := by
  classical
  let K := ℚ_[(p : ℕ)]; let G := Field.absoluteGaloisGroup K; let I := inertiaSubgroup K
  let L : IntermediateField K (SeparableClosure K) := unramifiedExtension K (SeparableClosure K) f
  have _ : Fact (f ≠ 0) := ⟨hf_ne⟩
  let _ := algebraicExtensionValuativeRel K L; let _ := algebraicExtensionNormedFieldTopology K L
  have := finiteExtension_isNonarchimedeanLocalField K L
  have := algebraicExtension_valuativeExtension K L
  have : IsUnramified K L := isUnramified_unramifiedExtension
  have hzU_const : ∀ g₁ g₂ g₁' g₂' : AbsoluteGaloisGroup K,
      L.val.restrictNormalHom g₁ = L.val.restrictNormalHom g₁' →
      L.val.restrictNormalHom g₂ = L.val.restrictNormalHom g₂' →
      zU.1 (g₁, g₂) = zU.1 (g₁', g₂') := fun g₁ g₂ g₁' g₂' h1 h2 ↦ by
    have hq : ∀ a a' : AbsoluteGaloisGroup K,
        L.val.restrictNormalHom a = L.val.restrictNormalHom a' →
        (QuotientGroup.mk (QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv K).symm a) :
          G ⧸ I) : (G ⧸ I) ⧸ U_c.toSubgroup) =
          QuotientGroup.mk (QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv K).symm a')) :=
      fun a a' ha ↦ by
        rw [QuotientGroup.eq, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← map_inv, ← map_mul]
        exact hL_ker (a⁻¹ * a') (by rw [map_mul, map_inv, ha, inv_mul_cancel])
    rw [hzU_val, hzU_val, ← hc_desc, ← hc_desc, hq g₁ g₁' h1, hq g₂ g₂' h2]
  have hsurj : Function.Surjective L.val.restrictNormalHom :=
    AlgHom.restrictNormalHom_surjective L.val
  let liftG : Gal(L/K) → AbsoluteGaloisGroup K := Function.surjInv hsurj
  have hpow_zU : ∀ q : Gal(L/K) × Gal(L/K),
      ((((zU.1 (liftG q.1, liftG q.2)).toMul : (SeparableClosure K)ˣ) :
        SeparableClosure K)) ^ (ℓ ^ n) = 1 := fun ⟨σ₁, σ₂⟩ ↦ by
    rw [hzU_val]
    have hmem := (modPowEquivKummerCoeff hζ n
      (c.1 (QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv K).symm (liftG σ₁)),
        QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv K).symm (liftG σ₂)))).1).toMul.2
    rw [mem_rootsOfUnity] at hmem
    have hinc := (congrArg (fun v : UnitsCoeff K ↦ (v.toMul : SeparableClosure K))
      (kummerCoeffInclHom_apply K (ℓ ^ n) (modPowEquivKummerCoeff hζ n
        (c.1 (QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv K).symm (liftG σ₁)),
          QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv K).symm (liftG σ₂)))).1))).trans
      (congrArg Units.val (toMul_kummerCoeffIncl K (ℓ ^ n) (modPowEquivKummerCoeff hζ n
        (c.1 (QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv K).symm (liftG σ₁)),
          QuotientGroup.mk ((absoluteGaloisGroupRestrictEquiv K).symm (liftG σ₂)))).1)))
    exact (congrArg (· ^ (ℓ ^ n)) hinc).trans
      (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hmem)
  let uL : Gal(L/K) × Gal(L/K) → Lˣ := fun q ↦
    Units.mk0 ⟨_, hroot_mem _ (hpow_zU q)⟩ fun h0 ↦
      (zU.1 (liftG q.1, liftG q.2)).toMul.ne_zero (congrArg Subtype.val h0)
  have huL_unit : ∀ q : Gal(L/K) × Gal(L/K), uL q ∈ unitFiltration L 0 := fun q ↦ by
    rw [mem_unitFiltration_zero]
    have hpow1 : (uL q : L) ^ (ℓ ^ n) = 1 :=
      L.val.injective (by rw [map_pow, map_one]; exact hpow_zU q)
    exact (pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero n hℓ.out.ne_zero)).mp
      (by rw [← map_pow, hpow1, map_one])
  exact mk_eq_zero_of_forall_mem_unitFiltration_zero K L L.val zU uL huL_unit fun g₁ g₂ ↦ by
    rw [hzU_const g₁ g₂ (liftG (L.val.restrictNormalHom g₁)) (liftG (L.val.restrictNormalHom g₂))
      (Function.surjInv_eq hsurj _).symm (Function.surjInv_eq hsurj _).symm,
      embeddedUnitsEquivInvariants_apply]
    apply Additive.toMul.injective
    rw [toMul_coe_embeddedUnitsInvariants]; exact Units.ext rfl

/-- Unramified inflation classes in $H^2(G_{\mathbb{Q}_p} / I_p, (\mathbb{Z}/\ell^n)(1)^{I_p})$
map to $0$ in $\mathrm{Br}(\mathbb{Q}_p)$ for every prime $p \ne \ell$. -/
theorem modPowH2ToBr_explicitInfl2_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (p : Nat.Primes) (hpℓ : (p : ℕ) ≠ ℓ) {ζ : ℕ → SeparableClosure ℚ_[(p : ℕ)]}
    (hζ : IsCompatibleRootTower ℓ ζ) (n : ℕ)
    (u : ContCohomology.H2 (Field.absoluteGaloisGroup ℚ_[(p : ℕ)] ⧸ inertiaSubgroup ℚ_[(p : ℕ)])
      (FixedPoints.addSubgroup (inertiaSubgroup ℚ_[(p : ℕ)])
        (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n))) :
    modPowH2ToBr hζ n (explicitInfl2 (Field.absoluteGaloisGroup ℚ_[(p : ℕ)])
      (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n)
      (inertiaSubgroup ℚ_[(p : ℕ)]) u) = 0 := by
  classical
  let K := ℚ_[(p : ℕ)]; let G := Field.absoluteGaloisGroup K
  induction u using QuotientAddGroup.induction_on with
  | _ c =>
    obtain ⟨U_c, c_desc, f, hf_ne, hc_desc, hroot_mem, hL_ker⟩ :=
      exists_unramified_factor_of_Z2 p hpℓ n c
    have hzero_u : unitsRepH2Equiv K 0 = 0 := by
      have h00 : (0 : ContCohomology.H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) + 0 = 0 :=
        AddMonoid.add_zero _
      have h := (unitsRepH2Equiv K).map_add 0 0; rw [h00] at h; exact left_eq_add.mp h
    obtain ⟨z_infl, hz_infl, hz_infl_val⟩ : ∃ z_infl : ContCohomology.Z2
        (Field.absoluteGaloisGroup ℚ_[(p : ℕ)])
        (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n),
        explicitInfl2 (Field.absoluteGaloisGroup ℚ_[(p : ℕ)])
          (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n)
          (inertiaSubgroup ℚ_[(p : ℕ)]) (QuotientAddGroup.mk c) = QuotientAddGroup.mk z_infl ∧
        ∀ g₁ g₂ : G, z_infl.1 (g₁, g₂) = (c.1 (QuotientGroup.mk g₁, QuotientGroup.mk g₂)).1 := by
      rw [explicitInfl2_eq_explicitMap2, explicitMap2_mk]
      refine ⟨_, rfl, fun g₁ g₂ ↦ ?_⟩
      simp only [cocyclesMap2_apply, Subgroup.quotientMkContinuousMonoidHom_apply]; rfl
    rw [hz_infl, modPowH2ToBr_apply, h2MuToBr_muNRepH2Equiv_eq_explicitCoeff2]
    change unitsRepH2Equiv K _ = (0 : Br K); rw [← hzero_u]
    apply congrArg (unitsRepH2Equiv K)
    rw [explicitCoeff2_eq_explicitMap2]
    have heq_m : ∀ (g : AbsoluteGaloisGroup ℚ_[(p : ℕ)])
        (m : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n),
        (modPowEquivKummerCoeff hζ n).toAddMonoidHom
          ((↑(absoluteGaloisGroupRestrictEquiv ℚ_[(p : ℕ)]).symm :
            AbsoluteGaloisGroup ℚ_[(p : ℕ)] →ₜ* Field.absoluteGaloisGroup ℚ_[(p : ℕ)]) g • m) =
          g • (modPowEquivKummerCoeff hζ n).toAddMonoidHom m := fun g m ↦
      (modPowEquivKummerCoeff_smul hζ n _ m).trans <| by
        rw [AddEquiv.coe_toAddMonoidHom]
        change (absoluteGaloisGroupRestrictEquiv ℚ_[(p : ℕ)])
            ((absoluteGaloisGroupRestrictEquiv ℚ_[(p : ℕ)]).symm g) •
            (modPowEquivKummerCoeff hζ n) m = g • (modPowEquivKummerCoeff hζ n) m
        rw [ContinuousMulEquiv.apply_symm_apply]
    rw [show modPowH2EquivKummerH2 hζ n (QuotientAddGroup.mk z_infl) =
        explicitMap2 (Field.absoluteGaloisGroup ℚ_[(p : ℕ)])
          (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n)
          (AbsoluteGaloisGroup ℚ_[(p : ℕ)]) (KummerCoeff ℚ_[(p : ℕ)] (ℓ ^ n))
          ↑(absoluteGaloisGroupRestrictEquiv ℚ_[(p : ℕ)]).symm
          (modPowEquivKummerCoeff hζ n).toAddMonoidHom continuous_of_discreteTopology heq_m
          (QuotientAddGroup.mk z_infl) from explicitMap2Equiv_apply ..]
    have hm1 := explicitMap2_mk (Field.absoluteGaloisGroup ℚ_[(p : ℕ)])
      (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n)
      (AbsoluteGaloisGroup ℚ_[(p : ℕ)]) (KummerCoeff ℚ_[(p : ℕ)] (ℓ ^ n))
      ↑(absoluteGaloisGroupRestrictEquiv ℚ_[(p : ℕ)]).symm
      (modPowEquivKummerCoeff hζ n).toAddMonoidHom continuous_of_discreteTopology heq_m z_infl
    have hm2 := explicitMap2_mk (AbsoluteGaloisGroup ℚ_[(p : ℕ)])
      (KummerCoeff ℚ_[(p : ℕ)] (ℓ ^ n)) (AbsoluteGaloisGroup ℚ_[(p : ℕ)]) (UnitsCoeff ℚ_[(p : ℕ)])
      (ContinuousMonoidHom.id _) (kummerCoeffInclHom ℚ_[(p : ℕ)] (ℓ ^ n))
      continuous_of_discreteTopology
      (fun g m ↦ map_smul (kummerCoeffInclHom ℚ_[(p : ℕ)] (ℓ ^ n)) g m)
      (cocyclesMap2 (Field.absoluteGaloisGroup ℚ_[(p : ℕ)])
        (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n)
        (AbsoluteGaloisGroup ℚ_[(p : ℕ)]) (KummerCoeff ℚ_[(p : ℕ)] (ℓ ^ n))
        ↑(absoluteGaloisGroupRestrictEquiv ℚ_[(p : ℕ)]).symm
        (modPowEquivKummerCoeff hζ n).toAddMonoidHom continuous_of_discreteTopology heq_m z_infl)
    refine (congrArg (explicitMap2 (AbsoluteGaloisGroup ℚ_[(p : ℕ)])
      (KummerCoeff ℚ_[(p : ℕ)] (ℓ ^ n)) (AbsoluteGaloisGroup ℚ_[(p : ℕ)]) (UnitsCoeff ℚ_[(p : ℕ)])
      (ContinuousMonoidHom.id _) (kummerCoeffInclHom ℚ_[(p : ℕ)] (ℓ ^ n))
      continuous_of_discreteTopology
      (fun g m ↦ map_smul (kummerCoeffInclHom ℚ_[(p : ℕ)] (ℓ ^ n)) g m)) hm1).trans (hm2.trans ?_)
    exact mk_unitsZ2_eq_zero_of_unramified_factor p hζ n c U_c c_desc f hf_ne hc_desc hroot_mem
      hL_ker _ fun g₁ g₂ ↦ by
        have h1 : ((cocyclesMap2 (AbsoluteGaloisGroup ℚ_[(p : ℕ)])
            (KummerCoeff ℚ_[(p : ℕ)] (ℓ ^ n)) (AbsoluteGaloisGroup ℚ_[(p : ℕ)])
            (UnitsCoeff ℚ_[(p : ℕ)]) (ContinuousMonoidHom.id _)
            (kummerCoeffInclHom ℚ_[(p : ℕ)] (ℓ ^ n)) continuous_of_discreteTopology
            (fun g m ↦ map_smul (kummerCoeffInclHom ℚ_[(p : ℕ)] (ℓ ^ n)) g m)
            (cocyclesMap2 (Field.absoluteGaloisGroup ℚ_[(p : ℕ)])
              (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[(p : ℕ)]) 1 n)
              (AbsoluteGaloisGroup ℚ_[(p : ℕ)]) (KummerCoeff ℚ_[(p : ℕ)] (ℓ ^ n))
              ↑(absoluteGaloisGroupRestrictEquiv ℚ_[(p : ℕ)]).symm
              (modPowEquivKummerCoeff hζ n).toAddMonoidHom continuous_of_discreteTopology heq_m
              z_infl)).1 (g₁, g₂) : UnitsCoeff K) =
            kummerCoeffInclHom K (ℓ ^ n) (modPowEquivKummerCoeff hζ n
              (z_infl.1 ((absoluteGaloisGroupRestrictEquiv K).symm g₁,
                (absoluteGaloisGroupRestrictEquiv K).symm g₂))) := by
          erw [cocyclesMap2_apply, cocyclesMap2_apply]; rfl
        rw [h1, hz_infl_val]

end LocalGlobalMetric

/-! ### 2. Local Unramified Characters and Kummer-Cup Valuation Divisibility -/

section LocalKummerValuation

private def unramGalEquiv (q : ℕ) [Fact q.Prime] {m : ℕ} (hm : m ≠ 0) :
    Multiplicative (ZMod m) ≃*
      Gal(unramifiedExtension ℚ_[q] (AlgebraicClosure ℚ_[q]) m/ℚ_[q]) :=
  let L := unramifiedExtension ℚ_[q] (AlgebraicClosure ℚ_[q]) m
  let _ := algebraicExtensionValuativeRel ℚ_[q] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[q] L
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[q] L
  have := algebraicExtension_valuativeExtension ℚ_[q] L
  have : IsUnramified ℚ_[q] L := isUnramified_unramifiedExtension
  zmodMulEquivOfGenerator (g := frobeniusAlgEquiv (K := ℚ_[q]) (L := L))
    (fun σ ↦ by rw [zpowers_frobeniusAlgEquiv]; exact Subgroup.mem_top σ)
    (by rw [IsGalois.card_aut_eq_finrank, finrank_unramifiedExtension hm])

/-- Canonical unramified quotient homomorphism
$G_{\mathbb{Q}_q} \to \mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z})$ sending Frobenius to $1$. -/
def unramZModHom (q : ℕ) [Fact q.Prime] {m : ℕ} (hm : m ≠ 0) :
    Field.absoluteGaloisGroup ℚ_[q] →* Multiplicative (ZMod m) :=
  (unramGalEquiv q hm).symm.toMonoidHom.comp
    (AlgEquiv.restrictNormalHom (unramifiedExtension ℚ_[q] (AlgebraicClosure ℚ_[q]) m))

/-- Continuity of the additive coordinate of `unramZModHom q hm`. -/
theorem unramZModHom_continuous (q : ℕ) [Fact q.Prime] {m : ℕ} (hm : m ≠ 0) :
    Continuous (fun g ↦ (unramZModHom q hm g).toAdd) :=
  (continuous_of_discreteTopology (f := fun σ ↦ ((unramGalEquiv q hm).symm σ).toAdd)).comp
    (InfiniteGalois.restrictNormalHom_continuous _)

/-- `unramZModHom q hm` vanishes identically on `inertiaSubgroup ℚ_[q]`. -/
@[simp] theorem unramZModHom_inertia (q : ℕ) [Fact q.Prime] {m : ℕ} (hm : m ≠ 0)
    {τ : Field.absoluteGaloisGroup ℚ_[q]} (hτ : τ ∈ inertiaSubgroup ℚ_[q]) :
    (unramZModHom q hm τ).toAdd = 0 := by
  let L := unramifiedExtension ℚ_[q] (AlgebraicClosure ℚ_[q]) m
  have h1 : AlgEquiv.restrictNormalHom L τ = 1 := by
    ext ⟨x, hx⟩
    change algebraMap L (AlgebraicClosure ℚ_[q]) ((toGalAutLoc τ).restrictNormal L ⟨x, hx⟩) = x
    rw [AlgEquiv.restrictNormal_commutes]
    exact (mem_inertiaSubgroup_iff.mp hτ) x
      (unramifiedExtension_le_maximalUnramifiedExtension ℚ_[q] (AlgebraicClosure ℚ_[q]) m hx)
  change ((unramGalEquiv q hm).symm (AlgEquiv.restrictNormalHom L τ)).toAdd = 0
  rw [h1, map_one]; rfl

/-- `unramZModHom q hm` evaluates to $1 \in \mathbb{Z}/m\mathbb{Z}$ on every arithmetic Frobenius
lift in $G_{\mathbb{Q}_q}$. -/
theorem unramZModHom_frob (q : ℕ) [Fact q.Prime] {m : ℕ} (hm : m ≠ 0)
    {φ : Field.absoluteGaloisGroup ℚ_[q]} (hφ : IsArithFrobeniusLift ℚ_[q] φ) :
    (unramZModHom q hm φ).toAdd = 1 := by
  let L := unramifiedExtension ℚ_[q] (AlgebraicClosure ℚ_[q]) m
  let _ := algebraicExtensionValuativeRel ℚ_[q] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[q] L
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[q] L
  have := algebraicExtension_valuativeExtension ℚ_[q] L
  have : IsUnramified ℚ_[q] L := isUnramified_unramifiedExtension
  have h1 : AlgEquiv.restrictNormalHom L φ = frobeniusAlgEquiv (K := ℚ_[q]) (L := L) :=
    hφ.restrictNormalHom_unramifiedExtension_eq_frobeniusAlgEquiv
  change ((unramGalEquiv q hm).symm (AlgEquiv.restrictNormalHom L φ)).toAdd = 1
  rw [h1]; unfold unramGalEquiv
  rw [zmodMulEquivOfGenerator_symm_apply_generator]; rfl

/-- Two continuous homomorphisms out of $G_{\mathbb{Q}_q}$ into a discrete group agree if they
agree on inertia and on an arithmetic Frobenius lift. -/
theorem eq_of_frob_inertia {q : ℕ} [Fact q.Prime] {M : Type*} [Group M] [TopologicalSpace M]
    [DiscreteTopology M] {f g : Field.absoluteGaloisGroup ℚ_[q] →* M}
    (hf : Continuous f) (hg : Continuous g) {φ : Field.absoluteGaloisGroup ℚ_[q]}
    (hφ : IsArithFrobeniusLift ℚ_[q] φ) (heq_φ : f φ = g φ)
    (heq_I : ∀ τ ∈ inertiaSubgroup ℚ_[q], f τ = g τ) : f = g := by
  have htop : MonoidHom.eqLocus f g = ⊤ := eq_top_iff.mpr <|
    hφ.topologicalClosure_zpowers_sup_inertiaSubgroup ▸
      Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.zpowers_le.mpr heq_φ) heq_I)
        (isClosed_eq hf hg)
  ext u; have hm : u ∈ MonoidHom.eqLocus f g := htop.symm ▸ Subgroup.mem_top u; exact hm

private lemma local_cyc_trivial_of_pow_dvd_sub_one {ℓ n q : ℕ} [hℓ : Fact ℓ.Prime]
    [hq : Fact q.Prime] (hn : 1 ≤ n) (hq_div : ℓ ^ n ∣ q - 1)
    (g : Field.absoluteGaloisGroup ℚ_[q])
    (m : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 1 n) :
    g • m = m := by
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_natCard_residueField_sub_one (K := ℚ_[q])
  rw [Padic.natCard_residueField q] at hζ₀
  obtain ⟨d, hd⟩ := hq_div
  have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hd; have := hq.out.one_lt; omega
  have hζ₁ : IsPrimitiveRoot (ζ₀ ^ d) (ℓ ^ n) := by
    have := hζ₀.pow_of_dvd hd_ne ⟨ℓ ^ n, by rw [hd, mul_comm]⟩
    simpa [hd, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd_ne)] using this
  have hspec := cyclotomicCharacter.spec ℓ (toGalAutLoc g).toRingEquiv
    (algebraMap ℚ_[q] (AlgebraicClosure ℚ_[q]) (ζ₀ ^ d))
    (by rw [← map_pow, hζ₁.pow_eq_one, map_one])
  change (toGalAutLoc g) (algebraMap ℚ_[q] (AlgebraicClosure ℚ_[q]) (ζ₀ ^ d)) = _ at hspec
  rw [AlgEquiv.commutes] at hspec
  have h1 : (PadicInt.toZModPow n (localCyclotomicCharacter ℓ ℚ_[q] g : ℤ_[ℓ])).val = 1 :=
    (hζ₁.map_of_injective (algebraMap ℚ_[q] (AlgebraicClosure ℚ_[q])).injective).pow_inj
      (ZMod.val_lt _) (one_lt_pow₀ hℓ.out.one_lt (by omega : n ≠ 0))
      (by rw [pow_one, localCyclotomicCharacter_apply]; exact hspec.symm)
  apply ModPowTateTwist.ext
  rw [ModPowTateTwist.smul_def, ModPowTateTwist.val_padicSMul]
  simp only [charPow_one, continuousLocalCyclotomicCharacter_apply]
  have hc1 : PadicInt.toZModPow n (localCyclotomicCharacter ℓ ℚ_[q] g : ℤ_[ℓ]) = 1 := by
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow n _), h1, Nat.cast_one]
  change PadicInt.toZModPow n (localCyclotomicCharacter ℓ ℚ_[q] g : ℤ_[ℓ]) * m.val = m.val
  rw [hc1, one_mul]

/-- The Galois action on the weight-$0$ mod-$\ell^n$ Tate twist is trivial. -/
@[simp] theorem modPowTateTwist_zero_smul {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (g : G) (u : ModPowTateTwist χ 0 n) : g • u = u := by
  apply ModPowTateTwist.ext
  rw [ModPowTateTwist.smul_def, ModPowTateTwist.val_padicSMul, charPow_zero]
  change PadicInt.toZModPow n (1 : ℤ_[ℓ]) * u.val = u.val
  rw [map_one, one_mul]

/-- Multiplication pairing $(\mathbb{Z}/\ell^n)(0) \times (\mathbb{Z}/\ell^n)(0) \to
(\mathbb{Z}/\ell^n)(1)$. -/
@[expose] def trivModPowMul {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) :
    ModPowTateTwist χ 0 n →+ ModPowTateTwist χ 0 n →+ ModPowTateTwist χ 1 n where
  toFun a :=
    { toFun := fun b ↦ ⟨a.val * b.val⟩
      map_zero' := ModPowTateTwist.ext (mul_zero _)
      map_add' := fun _ _ ↦ ModPowTateTwist.ext (mul_add _ _ _) }
  map_zero' := AddMonoidHom.ext fun _ ↦ ModPowTateTwist.ext (zero_mul _)
  map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ ModPowTateTwist.ext (add_mul _ _ _)

/-- Package a continuous homomorphism into $\mathrm{Multiplicative}(\mathbb{Z}/\ell^n)$ as a
continuous $1$-cocycle with trivial weight-$0$ coefficients. -/
@[expose] def homToTrivZ1 {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (f : G →* Multiplicative (ZMod (ℓ ^ n)))
    (hf : Continuous (fun g ↦ (f g).toAdd)) :
    ContCohomology.Z1 G (ModPowTateTwist χ 0 n) :=
  ⟨fun g ↦ ⟨(f g).toAdd⟩, mem_Z1_iff.mpr ⟨continuous_of_discreteTopology.comp hf,
    fun g₁ g₂ ↦ by
      rw [modPowTateTwist_zero_smul]; apply ModPowTateTwist.ext
      change (f (g₁ * g₂)).toAdd = (f g₂).toAdd + (f g₁).toAdd
      rw [map_mul, toAdd_mul, add_comm]⟩⟩

/-- Package a continuous homomorphism into $\mathrm{Multiplicative}(\mathbb{Z}/\ell^n)$ as a
class in $H^1(G, (\mathbb{Z}/\ell^n)(0))$. -/
@[expose] def homToTrivH1 {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (f : G →* Multiplicative (ZMod (ℓ ^ n)))
    (hf : Continuous (fun g ↦ (f g).toAdd)) :
    ContCohomology.H1 G (ModPowTateTwist χ 0 n) :=
  (homToTrivZ1 χ f hf : ContCohomology.H1 G (ModPowTateTwist χ 0 n))

/-- Defining equation of `homToTrivH1`. -/
@[simp] theorem homToTrivH1_eq {ℓ n : ℕ} [Fact ℓ.Prime] {G : Type} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (f : G →* Multiplicative (ZMod (ℓ ^ n)))
    (hf : Continuous (fun g ↦ (f g).toAdd)) :
    homToTrivH1 χ f hf = (homToTrivZ1 χ f hf : ContCohomology.H1 G (ModPowTateTwist χ 0 n)) :=
  rfl

/-- Galois equivariance of `trivModPowMul` over $\mathbb{Q}_q$ whenever $\ell^n \mid q - 1$. -/
theorem trivModPowMul_equiv {ℓ n q : ℕ} [Fact ℓ.Prime] [Fact q.Prime]
    (hn : 1 ≤ n) (hq_div : ℓ ^ n ∣ q - 1)
    (g : Field.absoluteGaloisGroup ℚ_[q])
    (u v : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 0 n) :
    trivModPowMul (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) (g • u) (g • v) =
      g • trivModPowMul (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) u v := by
  rw [local_cyc_trivial_of_pow_dvd_sub_one hn hq_div g, modPowTateTwist_zero_smul,
    modPowTateTwist_zero_smul]

private def homToKummerZ1 {ℓ n q : ℕ} [Fact ℓ.Prime] [Fact q.Prime]
    {ζ : ℕ → SeparableClosure ℚ_[q]} (hζ : IsCompatibleRootTower ℓ ζ)
    (hsmul : ∀ (g : AbsoluteGaloisGroup ℚ_[q])
      (c : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 1 n),
      g • modPowEquivKummerCoeff hζ n c = modPowEquivKummerCoeff hζ n c)
    (f : Field.absoluteGaloisGroup ℚ_[q] →* Multiplicative (ZMod (ℓ ^ n)))
    (hf : Continuous (fun g ↦ (f g).toAdd)) :
    ContCohomology.Z1 (AbsoluteGaloisGroup ℚ_[q]) (KummerCoeff ℚ_[q] (ℓ ^ n)) :=
  ⟨fun g ↦ modPowEquivKummerCoeff hζ n
      ⟨(f ((absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm g)).toAdd⟩,
    mem_Z1_iff.mpr ⟨continuous_of_discreteTopology.comp (continuous_of_discreteTopology.comp
      (hf.comp (absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm.continuous)),
      fun g₁ g₂ ↦ by
        change modPowEquivKummerCoeff hζ n
            ⟨(f ((absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm (g₁ * g₂))).toAdd⟩ =
          g₁ • modPowEquivKummerCoeff hζ n
              ⟨(f ((absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm g₂)).toAdd⟩ +
            modPowEquivKummerCoeff hζ n
              ⟨(f ((absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm g₁)).toAdd⟩
        rw [map_mul, map_mul, hsmul, ← map_add]; congr 1; apply ModPowTateTwist.ext
        change (f _ * f _).toAdd = (f _).toAdd + (f _).toAdd; rw [toAdd_mul, add_comm]⟩⟩

private lemma modPowEquivKummerCoeff_mul_eq {ℓ n q : ℕ} [Fact ℓ.Prime] [Fact q.Prime]
    [NeZero (ℓ ^ n)] {ζ : ℕ → SeparableClosure ℚ_[q]} (hζ : IsCompatibleRootTower ℓ ζ)
    {ζ₁ : ℚ_[q]} (hζ₁ : IsPrimitiveRoot ζ₁ (ℓ ^ n))
    (hζ₁_map : algebraMap ℚ_[q] (SeparableClosure ℚ_[q]) ζ₁ = ζ n) (a₁ a₂ : ZMod (ℓ ^ n)) :
    modPowEquivKummerCoeff hζ n ⟨a₁ * a₂⟩ =
      kummerCoeffPairing (kummerCupPairing ζ₁ hζ₁)
        (modPowEquivKummerCoeff hζ n ⟨a₁⟩) (modPowEquivKummerCoeff hζ n ⟨a₂⟩) := by
  have hxpow : (((modPowEquivKummerCoeff hζ n ⟨a₁⟩).toMul : (SeparableClosure ℚ_[q])ˣ) :
      SeparableClosure ℚ_[q]) = algebraMap ℚ_[q] (SeparableClosure ℚ_[q]) ζ₁ ^ (a₁.val : ℤ) := by
    rw [hζ₁_map, zpow_natCast, ← coe_toMul_modPowEquivKummerCoeff_natCast hζ n a₁.val,
      ZMod.natCast_zmod_val]
  rw [kummerCoeffPairing_kummerCupPairing_of_eq_pow ζ₁ hζ₁ hxpow, natCast_zsmul]
  refine Eq.trans ?_
    (AddMonoidHom.map_nsmul (modPowEquivKummerCoeff hζ n).toAddMonoidHom a₁.val ⟨a₂⟩)
  exact congrArg (modPowEquivKummerCoeff hζ n) (ModPowTateTwist.ext <| by
    change a₁ * a₂ = a₁.val • a₂; rw [nsmul_eq_mul, ZMod.natCast_zmod_val])

private lemma explicitMap2_trivModPowMul_cup_eq {ℓ n q : ℕ} [hℓ : Fact ℓ.Prime]
    [hq : Fact q.Prime] [NeZero (ℓ ^ n)] (hn : 1 ≤ n) (hq_div : ℓ ^ n ∣ q - 1)
    {ζ : ℕ → SeparableClosure ℚ_[q]} (hζ : IsCompatibleRootTower ℓ ζ)
    {ζ₁ : ℚ_[q]} (hζ₁ : IsPrimitiveRoot ζ₁ (ℓ ^ n))
    (hζ₁_map : algebraMap ℚ_[q] (SeparableClosure ℚ_[q]) ζ₁ = ζ n)
    (hsmul_K : ∀ (g : AbsoluteGaloisGroup ℚ_[q])
      (c : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 1 n),
      g • modPowEquivKummerCoeff hζ n c = modPowEquivKummerCoeff hζ n c)
    (fκ fx : Field.absoluteGaloisGroup ℚ_[q] →* Multiplicative (ZMod (ℓ ^ n)))
    (hfκ_cont : Continuous (fun g ↦ (fκ g).toAdd)) (hfx_cont : Continuous (fun g ↦ (fx g).toAdd)) :
    modPowH2EquivKummerH2 hζ n (explicitCup11 (Field.absoluteGaloisGroup ℚ_[q]) _ _ _
      (trivModPowMul (continuousLocalCyclotomicCharacter ℓ ℚ_[q])) continuous_of_discreteTopology
      (trivModPowMul_equiv hn hq_div)
      (homToTrivH1 _ fκ hfκ_cont) (homToTrivH1 _ fx hfx_cont)) =
      explicitCup11 (AbsoluteGaloisGroup ℚ_[q]) _ _ _ (kummerCoeffPairing (kummerCupPairing ζ₁ hζ₁))
        continuous_of_discreteTopology
        (fun g x y ↦ by
          obtain ⟨cx, rfl⟩ := (modPowEquivKummerCoeff hζ n).surjective x
          obtain ⟨cy, rfl⟩ := (modPowEquivKummerCoeff hζ n).surjective y
          rw [hsmul_K g cx, hsmul_K g cy]
          obtain ⟨cz, hcz⟩ := (modPowEquivKummerCoeff hζ n).surjective
            (kummerCoeffPairing (kummerCupPairing ζ₁ hζ₁)
              (modPowEquivKummerCoeff hζ n cx) (modPowEquivKummerCoeff hζ n cy))
          rw [← hcz, hsmul_K g cz])
        (H1pi _ _ (homToKummerZ1 hζ hsmul_K fκ hfκ_cont))
        (H1pi _ _ (homToKummerZ1 hζ hsmul_K fx hfx_cont)) := by
  have heq_m : ∀ (g : AbsoluteGaloisGroup ℚ_[q])
      (m : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 1 n),
      (modPowEquivKummerCoeff hζ n).toAddMonoidHom
        ((↑(absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm :
          AbsoluteGaloisGroup ℚ_[q] →ₜ* Field.absoluteGaloisGroup ℚ_[q]) g • m) =
        g • (modPowEquivKummerCoeff hζ n).toAddMonoidHom m := fun g m ↦
    (modPowEquivKummerCoeff_smul hζ n _ m).trans <| by
      rw [AddEquiv.coe_toAddMonoidHom]
      change (absoluteGaloisGroupRestrictEquiv ℚ_[q])
          ((absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm g) •
          (modPowEquivKummerCoeff hζ n) m = g • (modPowEquivKummerCoeff hζ n) m
      rw [ContinuousMulEquiv.apply_symm_apply]
  dsimp only [homToTrivH1]
  rw [show modPowH2EquivKummerH2 hζ n _ =
      explicitMap2 (Field.absoluteGaloisGroup ℚ_[q])
        (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 1 n)
        (AbsoluteGaloisGroup ℚ_[q]) (KummerCoeff ℚ_[q] (ℓ ^ n))
        ↑(absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm
        (modPowEquivKummerCoeff hζ n).toAddMonoidHom continuous_of_discreteTopology heq_m _
      from explicitMap2Equiv_apply ..]
  let f₀ : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 0 n →+
      KummerCoeff ℚ_[q] (ℓ ^ n) :=
    { toFun := fun a ↦ modPowEquivKummerCoeff hζ n ⟨a.val⟩
      map_zero' := AddMonoidHom.map_zero (modPowEquivKummerCoeff hζ n).toAddMonoidHom
      map_add' := fun a b ↦ (modPowEquivKummerCoeff hζ n).map_add ⟨a.val⟩ ⟨b.val⟩ }
  have hf₀_eq : ∀ (g : AbsoluteGaloisGroup ℚ_[q])
      (a : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 0 n),
      f₀ ((↑(absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm :
        AbsoluteGaloisGroup ℚ_[q] →ₜ* Field.absoluteGaloisGroup ℚ_[q]) g • a) = g • f₀ a :=
    fun g a ↦ by
      change modPowEquivKummerCoeff hζ n ⟨(_ • a).val⟩ = g • modPowEquivKummerCoeff hζ n ⟨a.val⟩
      rw [modPowTateTwist_zero_smul, hsmul_K]
  have hcup := explicitMap2_explicitCup11 (Field.absoluteGaloisGroup ℚ_[q]) _ _ _
    (trivModPowMul (continuousLocalCyclotomicCharacter ℓ ℚ_[q])) continuous_of_discreteTopology
    (trivModPowMul_equiv hn hq_div) (AbsoluteGaloisGroup ℚ_[q]) _ _ _
    (kummerCoeffPairing (kummerCupPairing ζ₁ hζ₁)) continuous_of_discreteTopology
    (fun g x y ↦ by
      obtain ⟨cx, rfl⟩ := (modPowEquivKummerCoeff hζ n).surjective x
      obtain ⟨cy, rfl⟩ := (modPowEquivKummerCoeff hζ n).surjective y
      rw [hsmul_K g cx, hsmul_K g cy]
      obtain ⟨cz, hcz⟩ := (modPowEquivKummerCoeff hζ n).surjective
        (kummerCoeffPairing (kummerCupPairing ζ₁ hζ₁)
          (modPowEquivKummerCoeff hζ n cx) (modPowEquivKummerCoeff hζ n cy))
      rw [← hcz, hsmul_K g cz])
    ↑(absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm f₀ f₀
    (modPowEquivKummerCoeff hζ n).toAddMonoidHom
    continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
    hf₀_eq hf₀_eq heq_m
    (fun a b ↦ modPowEquivKummerCoeff_mul_eq hζ hζ₁ hζ₁_map a.val b.val)
    (H1pi _ _ (homToTrivZ1 _ fκ hfκ_cont)) (H1pi _ _ (homToTrivZ1 _ fx hfx_cont))
  have hm_eq : ∀ (f : Field.absoluteGaloisGroup ℚ_[q] →* Multiplicative (ZMod (ℓ ^ n)))
      (hf : Continuous (fun g ↦ (f g).toAdd)),
      explicitMap1 (Field.absoluteGaloisGroup ℚ_[q]) _ (AbsoluteGaloisGroup ℚ_[q]) _
        ↑(absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm f₀ continuous_of_discreteTopology hf₀_eq
        (H1pi _ _ (homToTrivZ1 _ f hf)) = H1pi _ _ (homToKummerZ1 hζ hsmul_K f hf) := fun f hf ↦ by
    refine (explicitMap1_mk _ _ _ _ _ _ _ _ _).trans ?_
    exact congrArg QuotientAddGroup.mk
      (Subtype.ext (funext fun g ↦ by rw [cocyclesMap1_apply]; rfl))
  exact hcup.trans (congrArg₂ (fun a b ↦ explicitCup11 (AbsoluteGaloisGroup ℚ_[q]) _ _ _
    (kummerCoeffPairing (kummerCupPairing ζ₁ hζ₁)) continuous_of_discreteTopology _ a b)
    (hm_eq fκ hfκ_cont) (hm_eq fx hfx_cont))

private lemma modPowH2ToBr_cup_eq_kummerBrauerClass {ℓ n q : ℕ} [hℓ : Fact ℓ.Prime]
    [hq : Fact q.Prime] [NeZero (ℓ ^ n)] (hn : 1 ≤ n) (hq_div : ℓ ^ n ∣ q - 1)
    {ζ : ℕ → SeparableClosure ℚ_[q]} (hζ : IsCompatibleRootTower ℓ ζ)
    {ζ₁ : ℚ_[q]} (hζ₁ : IsPrimitiveRoot ζ₁ (ℓ ^ n))
    (hζ₁_map : algebraMap ℚ_[q] (SeparableClosure ℚ_[q]) ζ₁ = ζ n)
    (hsmul_K : ∀ (g : AbsoluteGaloisGroup ℚ_[q])
      (c : ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 1 n),
      g • modPowEquivKummerCoeff hζ n c = modPowEquivKummerCoeff hζ n c)
    (fκ fx : Field.absoluteGaloisGroup ℚ_[q] →* Multiplicative (ZMod (ℓ ^ n)))
    (hfκ_cont : Continuous (fun g ↦ (fκ g).toAdd)) (hfx_cont : Continuous (fun g ↦ (fx g).toAdd))
    {a b : ℚ_[q]ˣ}
    (ha : kummerClass ℚ_[q] hζ₁.neZero'.out.isUnit a =
      muNRepH1Equiv (ℓ ^ n) ℚ_[q]
        (H1pi _ _ (homToKummerZ1 hζ hsmul_K fκ hfκ_cont)))
    (hb : kummerClass ℚ_[q] hζ₁.neZero'.out.isUnit b =
      muNRepH1Equiv (ℓ ^ n) ℚ_[q]
        (H1pi _ _ (homToKummerZ1 hζ hsmul_K fx hfx_cont))) :
    modPowH2ToBr hζ n (explicitCup11 (Field.absoluteGaloisGroup ℚ_[q]) _ _ _
      (trivModPowMul (continuousLocalCyclotomicCharacter ℓ ℚ_[q])) continuous_of_discreteTopology
      (trivModPowMul_equiv hn hq_div)
      (homToTrivH1 _ fκ hfκ_cont) (homToTrivH1 _ fx hfx_cont)) =
      kummerBrauerClass ζ₁ hζ₁ a b := by
  rw [kummerBrauerClass_def, ha, hb, cup_muNRepH1Equiv, modPowH2ToBr_apply]
  apply congrArg (h2MuToBr (ℓ ^ n) ℚ_[q]); apply congrArg (muNRepH2Equiv (ℓ ^ n) ℚ_[q])
  exact explicitMap2_trivModPowMul_cup_eq hn hq_div hζ hζ₁ hζ₁_map hsmul_K fκ fx hfκ_cont hfx_cont

private lemma unramified_kummer_frob_root {ℓ n q : ℕ} [hℓ : Fact ℓ.Prime] [hq : Fact q.Prime]
    {ζ : ℕ → SeparableClosure ℚ_[q]} (hζ : IsCompatibleRootTower ℓ ζ)
    {ζ₁ : ℚ_[q]} (hζ₁_map : algebraMap ℚ_[q] (SeparableClosure ℚ_[q]) ζ₁ = ζ n)
    {φq : Field.absoluteGaloisGroup ℚ_[q]} (hφq : IsArithFrobeniusLift ℚ_[q] φq)
    {b : ℚ_[q]ˣ} {β : (SeparableClosure ℚ_[q])ˣ}
    (hβ : β ^ (ℓ ^ n) = Units.map (algebraMap ℚ_[q] _).toMonoidHom b)
    (hβ_coc : ∀ g : AbsoluteGaloisGroup ℚ_[q], kummerCocycle hβ g = modPowEquivKummerCoeff hζ n
      ⟨(unramZModHom q (pow_ne_zero n hℓ.out.ne_zero)
        ((absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm g)).toAdd⟩) :
    let L := unramifiedExtension ℚ_[q] (SeparableClosure ℚ_[q]) (ℓ ^ n)
    let _ := algebraicExtensionValuativeRel ℚ_[q] L
    let _ := algebraicExtensionNormedFieldTopology ℚ_[q] L
    have := finiteExtension_isNonarchimedeanLocalField ℚ_[q] L
    have := algebraicExtension_valuativeExtension ℚ_[q] L
    have : IsUnramified ℚ_[q] L := isUnramified_unramifiedExtension
    ∃ hβ_mem : (β : SeparableClosure ℚ_[q]) ∈ L,
      (⟨(β : SeparableClosure ℚ_[q]), hβ_mem⟩ : L) ^ (ℓ ^ n) = algebraMap ℚ_[q] L b ∧
      frobeniusAlgEquiv (K := ℚ_[q]) (L := L) ⟨(β : SeparableClosure ℚ_[q]), hβ_mem⟩ =
        algebraMap ℚ_[q] L ζ₁ * ⟨(β : SeparableClosure ℚ_[q]), hβ_mem⟩ := by
  let K := ℚ_[q]; have hln_ne : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
  intro L _ _ _ _ _
  let L_alg := unramifiedExtension K (AlgebraicClosure K) (ℓ ^ n)
  let _ := algebraicExtensionValuativeRel K L_alg
  let _ := algebraicExtensionNormedFieldTopology K L_alg
  have := finiteExtension_isNonarchimedeanLocalField K L_alg
  have := algebraicExtension_valuativeExtension K L_alg; have : IsUnramified K L_alg :=
    isUnramified_unramifiedExtension
  have hβ_mem_L : (β : SeparableClosure K) ∈ L := by
    have hmem_fix : (β : SeparableClosure K) ∈
        IntermediateField.fixedField L.val.fieldRange.fixingSubgroup := by
      rintro ⟨g, hg⟩
      have hres1 : L.val.restrictNormalHom g = 1 :=
        L.val.restrictNormalHom_eq_iff.mpr fun x ↦ hg ⟨L.val x, ⟨x, rfl⟩⟩
      have hfix_Lalg :
          AlgEquiv.restrictNormalHom L_alg ((absoluteGaloisGroupRestrictEquiv K).symm g) = 1 := by
        ext ⟨x, hx⟩
        change algebraMap L_alg (AlgebraicClosure K)
          ((toGalAutLoc ((absoluteGaloisGroupRestrictEquiv K).symm g)).restrictNormal L_alg
            ⟨x, hx⟩) = x
        rw [AlgEquiv.restrictNormal_commutes]
        let xS := (Iwasawa.sepEquivAlgClosure K).symm x
        have hxS_L : xS ∈ L := map_unramifiedExtension_le (ℓ ^ n)
          (Iwasawa.sepEquivAlgClosure K).symm.toAlgHom ⟨x, hx, rfl⟩
        have hg_xS : g xS = xS := by
          have := AlgHom.restrictNormalHom_commutes L.val g ⟨xS, hxS_L⟩
          rw [hres1, AlgEquiv.one_apply] at this; exact this.symm
        have hxS_coe : (xS : AlgebraicClosure K) = x :=
          (Iwasawa.sepEquivAlgClosure K).apply_symm_apply x
        change (toGalAutLoc ((absoluteGaloisGroupRestrictEquiv K).symm g)) x = x
        rw [← hxS_coe]
        exact (absoluteGaloisGroupRestrictEquiv_symm_apply_coe K g xS).trans (congrArg _ hg_xS)
      have hcoc0 : kummerCocycle hβ g = 0 := by
        rw [hβ_coc g]
        change modPowEquivKummerCoeff hζ n
          ⟨((unramGalEquiv q hln_ne).symm (AlgEquiv.restrictNormalHom L_alg _)).toAdd⟩ = 0
        rw [hfix_Lalg, map_one]; exact map_zero _
      have hunit := congrArg (fun u : KummerCoeff K (ℓ ^ n) ↦
        ((u.toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) hcoc0
      rw [toMul_kummerCocycle] at hunit
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, AlgEquiv.smul_units_def, Units.coe_map,
        toMul_zero, OneMemClass.coe_one, Units.val_one] at hunit
      exact (mul_inv_eq_one₀ β.ne_zero).mp hunit
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem_fix
    obtain ⟨y, hy⟩ := hmem_fix; exact hy ▸ y.2
  refine ⟨hβ_mem_L, Subtype.ext ?_, ?_⟩
  · change (β : SeparableClosure K) ^ (ℓ ^ n) = algebraMap K (SeparableClosure K) (b : K)
    have h := congrArg Units.val hβ
    rw [Units.val_pow_eq_pow_val, Units.coe_map] at h; exact h
  · let φS := absoluteGaloisGroupRestrictEquiv K φq
    let eL : L ≃ₐ[K] L_alg :=
      { toFun := fun z ↦ ⟨(Iwasawa.sepEquivAlgClosure K) z.1, map_unramifiedExtension_le (ℓ ^ n)
          (Iwasawa.sepEquivAlgClosure K).toAlgHom ⟨z.1, z.2, rfl⟩⟩
        invFun := fun z ↦ ⟨(Iwasawa.sepEquivAlgClosure K).symm z.1,
          map_unramifiedExtension_le (ℓ ^ n) (Iwasawa.sepEquivAlgClosure K).symm.toAlgHom
            ⟨z.1, z.2, rfl⟩⟩
        left_inv := fun z ↦ Subtype.ext ((Iwasawa.sepEquivAlgClosure K).symm_apply_apply z.1)
        right_inv := fun z ↦ Subtype.ext ((Iwasawa.sepEquivAlgClosure K).apply_symm_apply z.1)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        commutes' := fun r ↦ Subtype.ext ((Iwasawa.sepEquivAlgClosure K).commutes r) }
    have hres_φ : L.val.restrictNormalHom φS = frobeniusAlgEquiv (K := K) (L := L) := by
      have heL_frob : eL.toAlgHom.comp (frobeniusAlgEquiv (K := K) (L := L)).toAlgHom =
          (frobeniusAlgEquiv (K := K) (L := L_alg)).toAlgHom.comp eL.toAlgHom := by
        refine algHom_ext_of_eq_adjoin K (unramifiedExtension_def K (SeparableClosure K) (ℓ ^ n))
          fun w hw ↦ ?_
        have hw_mem : w ∈ L := rootSet_subset_unramifiedExtension K _ (ℓ ^ n) hw
        rw [Polynomial.mem_rootSet, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at hw
        have hwL : (⟨w, hw_mem⟩ : L) ^ Nat.card 𝓀[K] ^ (ℓ ^ n) = ⟨w, hw_mem⟩ := Subtype.ext hw.2
        have hweL : eL ⟨w, hw_mem⟩ ^ Nat.card 𝓀[K] ^ (ℓ ^ n) = eL ⟨w, hw_mem⟩ := by
          rw [← map_pow, hwL]
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
        rw [frobeniusAlgEquiv_apply_of_pow_natCard_pow_eq_self hln_ne hwL,
          frobeniusAlgEquiv_apply_of_pow_natCard_pow_eq_self hln_ne hweL, map_pow]
      ext x
      change (Iwasawa.sepEquivAlgClosure K) (L.val ((L.val.restrictNormalHom φS) x)) =
        (Iwasawa.sepEquivAlgClosure K) (L.val (frobeniusAlgEquiv (K := K) (L := L) x))
      rw [AlgHom.restrictNormalHom_commutes]
      change ((φS x.1 : SeparableClosure K) : AlgebraicClosure K) = _
      dsimp only [φS]
      rw [coe_absoluteGaloisGroupRestrictEquiv_apply K φq x.1]
      have h1 := hφq.restrictNormalHom_unramifiedExtension_eq_frobeniusAlgEquiv (f := ℓ ^ n)
      have h2 : (toGalAutLoc φq) ((eL x : L_alg) : AlgebraicClosure K) =
          ((frobeniusAlgEquiv (K := K) (L := L_alg) (eL x) : L_alg) : AlgebraicClosure K) := by
        rw [← h1]
        change (toGalAutLoc φq) (algebraMap L_alg (AlgebraicClosure K) (eL x)) =
          algebraMap L_alg (AlgebraicClosure K) ((toGalAutLoc φq).restrictNormal L_alg (eL x))
        exact (AlgEquiv.restrictNormal_commutes (toGalAutLoc φq) L_alg (eL x)).symm
      exact h2.trans (congrArg Subtype.val (AlgHom.congr_fun heL_frob x).symm)
    apply Subtype.ext
    change L.val (frobeniusAlgEquiv (K := K) (L := L) ⟨(β : SeparableClosure K), hβ_mem_L⟩) =
      algebraMap K (SeparableClosure K) ζ₁ * (β : SeparableClosure K)
    rw [← hres_φ, AlgHom.restrictNormalHom_commutes]
    have hunit := congrArg (fun u : KummerCoeff K (ℓ ^ n) ↦
      ((u.toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) (hβ_coc φS)
    rw [toMul_kummerCocycle, ContinuousMulEquiv.symm_apply_apply,
      unramZModHom_frob q hln_ne hφq] at hunit
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, AlgEquiv.smul_units_def, Units.coe_map]
      at hunit
    have hrhs : (((modPowEquivKummerCoeff hζ n ⟨(1 : ZMod (ℓ ^ n))⟩).toMul :
        (SeparableClosure K)ˣ) : SeparableClosure K) = ζ n := by
      simpa only [Nat.cast_one, pow_one] using coe_toMul_modPowEquivKummerCoeff_natCast hζ n 1
    rw [hrhs, ← hζ₁_map] at hunit
    exact (mul_inv_eq_iff_eq_mul₀ β.ne_zero).mp hunit

/-- **Local Kummer-Cup Valuation Divisibility**: if $\ell^n \mid q - 1$ ($n \ge 1$) and the
Brauer invariant of the cup product of a Kummer class $\delta(a)$ with the canonical unramified
character $\alpha_0$ vanishes in $\mathrm{Br}(\mathbb{Q}_q)$, then $\ell^n \mid v_q(a)$. -/
theorem local_unramified_cup_inv_zero_implies_val_dvd {ℓ n q : ℕ} [hℓ : Fact ℓ.Prime]
    [hq : Fact q.Prime] (hn : 1 ≤ n) (hq_div : ℓ ^ n ∣ q - 1)
    {ζ : ℕ → SeparableClosure ℚ_[q]} (hζ : IsCompatibleRootTower ℓ ζ)
    (fκ fx : Field.absoluteGaloisGroup ℚ_[q] →* Multiplicative (ZMod (ℓ ^ n)))
    (hfκ_cont : Continuous (fun g ↦ (fκ g).toAdd)) (hfx_cont : Continuous (fun g ↦ (fx g).toAdd))
    (hfx_unr : ∀ τ ∈ inertiaSubgroup ℚ_[q], (fx τ).toAdd = 0)
    {φq : Field.absoluteGaloisGroup ℚ_[q]} (hφq : IsArithFrobeniusLift ℚ_[q] φq)
    (hfx_φ : (fx φq).toAdd = 1)
    (a : ℚ_[q]ˣ) (r : (SeparableClosure ℚ_[q])ˣ)
    (hr_pow : r ^ (ℓ ^ n) = Units.map (algebraMap ℚ_[q] _).toMonoidHom a)
    (hr_coc : ∀ g : AbsoluteGaloisGroup ℚ_[q],
      kummerCocycle hr_pow g = modPowEquivKummerCoeff hζ n
        ⟨(fκ ((absoluteGaloisGroupRestrictEquiv ℚ_[q]).symm g)).toAdd⟩)
    (hinv0 : invMap ℚ_[q] (modPowH2ToBr hζ n (explicitCup11
      (Field.absoluteGaloisGroup ℚ_[q])
      (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 0 n)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 0 n)
      (ModPowTateTwist (continuousLocalCyclotomicCharacter ℓ ℚ_[q]) 1 n)
      (trivModPowMul _) continuous_of_discreteTopology (trivModPowMul_equiv hn hq_div)
      (homToTrivH1 _ fκ hfκ_cont) (homToTrivH1 _ fx hfx_cont))) = 0) :
    ((ℓ ^ n : ℕ) : ℤ) ∣ (normalizedValuation ℚ_[q] a).toAdd := by
  let K := ℚ_[q]; let χK := continuousLocalCyclotomicCharacter ℓ K
  have hln_ne : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
  have _ : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  have htriv1 := local_cyc_trivial_of_pow_dvd_sub_one (q := q) hn hq_div
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_natCard_residueField_sub_one (K := K)
  rw [Padic.natCard_residueField q] at hζ₀
  have ⟨d, hd⟩ := hq_div
  have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hd; have := hq.out.one_lt; omega
  have hζ₀d : IsPrimitiveRoot (ζ₀ ^ d) (ℓ ^ n) := by
    have := hζ₀.pow_of_dvd hd_ne ⟨ℓ ^ n, by rw [hd, mul_comm]⟩
    simpa [hd, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd_ne)] using this
  obtain ⟨k, _, hk⟩ :=
    (hζ₀d.map_of_injective (algebraMap K (SeparableClosure K)).injective).eq_pow_of_pow_eq_one
      (hζ.isPrimitiveRoot n).pow_eq_one
  let ζ₁ : K := (ζ₀ ^ d) ^ k
  have hζ₁_map : algebraMap K (SeparableClosure K) ζ₁ = ζ n := by rw [map_pow]; exact hk
  have hζ₁ : IsPrimitiveRoot ζ₁ (ℓ ^ n) :=
    (hζ₁_map ▸ hζ.isPrimitiveRoot n).of_map_of_injective
      (algebraMap K (SeparableClosure K)).injective
  have hn_unit : IsUnit ((ℓ ^ n : ℕ) : K) := hζ₁.neZero'.out.isUnit
  have hsmul_K : ∀ (g : AbsoluteGaloisGroup K) (c : ModPowTateTwist χK 1 n),
      g • modPowEquivKummerCoeff hζ n c = modPowEquivKummerCoeff hζ n c := fun g c ↦ by
    have := modPowEquivKummerCoeff_smul hζ n ((absoluteGaloisGroupRestrictEquiv K).symm g) c
    rw [htriv1, ContinuousMulEquiv.apply_symm_apply] at this; exact this.symm
  have ha : kummerClass K hn_unit a =
      muNRepH1Equiv (ℓ ^ n) K (H1pi _ _ (homToKummerZ1 hζ hsmul_K fκ hfκ_cont)) := by
    rw [kummerClass_eq_muNRepH1Equiv_kummerCocycleClass K hn_unit hr_pow, kummerCocycleClass_def]
    exact congrArg (muNRepH1Equiv (ℓ ^ n) K) (congrArg (H1pi _ _) (Subtype.ext (funext hr_coc)))
  obtain ⟨b, hb⟩ := kummerClass_surjective K hn_unit
    (muNRepH1Equiv (ℓ ^ n) K (H1pi _ _ (homToKummerZ1 hζ hsmul_K fx hfx_cont)))
  have hbr_eq := modPowH2ToBr_cup_eq_kummerBrauerClass hn hq_div hζ hζ₁ hζ₁_map hsmul_K
    fκ fx hfκ_cont hfx_cont ha hb
  obtain ⟨β, hβ⟩ := exists_pow_eq_units_map hn_unit b
  have hβ_coc : ∀ g : AbsoluteGaloisGroup K, kummerCocycle hβ g = modPowEquivKummerCoeff hζ n
      ⟨(fx ((absoluteGaloisGroupRestrictEquiv K).symm g)).toAdd⟩ := by
    have hclass : H1pi (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ n))
        ⟨kummerCocycle hβ, kummerCocycle_mem_Z1 hβ⟩ =
        H1pi (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ n))
          (homToKummerZ1 hζ hsmul_K fx hfx_cont) :=
      (muNRepH1Equiv (ℓ ^ n) K).injective <| by
        rw [← kummerCocycleClass_def,
          ← kummerClass_eq_muNRepH1Equiv_kummerCocycleClass K hn_unit hβ, hb]
    obtain ⟨m₀, hm₀⟩ := mem_B1_iff.mp (H1pi_eq_iff.mp hclass)
    intro g; have hsub := hm₀ g
    obtain ⟨c, rfl⟩ := (modPowEquivKummerCoeff hζ n).surjective m₀
    rw [hsmul_K, sub_self] at hsub; exact sub_eq_zero.mp hsub.symm
  let _ : TopologicalSpace (Multiplicative (ZMod (ℓ ^ n))) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod (ℓ ^ n))) := ⟨rfl⟩
  have hfx_eq_α₀ : fx = unramZModHom q hln_ne :=
    eq_of_frob_inertia ((continuous_of_discreteTopology (f := Multiplicative.ofAdd)).comp hfx_cont)
      ((continuous_of_discreteTopology (f := Multiplicative.ofAdd)).comp
        (unramZModHom_continuous q hln_ne)) hφq
      (Multiplicative.toAdd.injective (hfx_φ.trans (unramZModHom_frob q hln_ne hφq).symm))
      (fun τ hτ ↦ Multiplicative.toAdd.injective
        ((hfx_unr τ hτ).trans (unramZModHom_inertia q hln_ne hτ).symm))
  obtain ⟨hβ_mem_L, hs_pow, hfro_s⟩ :=
    unramified_kummer_frob_root hζ hζ₁_map hφq hβ (hfx_eq_α₀ ▸ hβ_coc)
  let L : IntermediateField K (SeparableClosure K) :=
    unramifiedExtension K (SeparableClosure K) (ℓ ^ n)
  let _ := algebraicExtensionValuativeRel K L; let _ := algebraicExtensionNormedFieldTopology K L
  have := finiteExtension_isNonarchimedeanLocalField K L
  have := algebraicExtension_valuativeExtension K L; have : IsUnramified K L :=
    isUnramified_unramifiedExtension
  have hfinL : Module.finrank K L = ℓ ^ n := finrank_unramifiedExtension hln_ne
  have hcyc_br := kummerBrauerClass_eq_neg_relBrInfl_cyclicClass hζ₁ a b hs_pow
    (fun σ ↦ by rw [zpowers_frobeniusAlgEquiv]; exact Subgroup.mem_top σ)
    (by rw [hfinL]) (by rw [hfinL, Nat.div_self (pow_pos hℓ.out.pos n), pow_one]; exact hfro_s)
    L.val
  have hinv_kummer : invMap K (kummerBrauerClass ζ₁ hζ₁ a b) = 0 := hbr_eq ▸ hinv0
  rw [hcyc_br, map_neg, neg_eq_zero, invMap_relBrInfl_unramified, ← unramifiedClass_eq_cyclicClass,
    unramifiedInv_unramifiedClass, hfinL] at hinv_kummer
  obtain ⟨t, ht⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp hinv_kummer
  rw [zsmul_eq_mul, mul_one, eq_div_iff (Nat.cast_ne_zero.mpr hln_ne)] at ht
  refine ⟨t, Int.cast_injective (α := ℚ) ?_⟩
  rw [Int.cast_mul, Int.cast_natCast]; linarith


end LocalKummerValuation

end PaperLib.NumberTheory.Iwasawa.AbelianTwistBound
