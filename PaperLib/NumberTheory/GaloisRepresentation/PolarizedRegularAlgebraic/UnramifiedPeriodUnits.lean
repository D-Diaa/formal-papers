/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.CrystallineAdmissible.UnramifiedGaloisDescent
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PeriodLifts
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.WittPeriodMatrix
import TauCeti.NumberTheory.LocalField.IntegerRing.Padic
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Potential Admissibility Descent, Unramified Period Units, and Local Reciprocity

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module builds on
`PeriodLifts` and `WittPeriodMatrix` to prove:

1. **Potential period-admissibility descent and Hilbert 90 period-unit descent**:
   `isPeriodAdmissible_iff_of_normal_faithful_quotient` and
   `exists_period_unit_of_normal_quotient`.
2. **Open-kernel and continuous unramified character period-unit trivialization**:
   `exists_open_ker_char_period_units` and `exists_unramified_char_period_units` in both
   $\mathbb{C}_\ell^\times$ and $B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})^\times$.
3. **Local Artin reciprocity and norm-to-cyclotomic inertia decomposition**:
   `cyclotomicCharacterPow_artinMap_unit`, `prod_embeddings_inv_eq_cyclotomic_artinMap_unit`, and
   `unramified_twist_of_artinMap_norm_pow`.

## Source correspondence

Corresponds to `UnramifiedPeriodUnits.tex` (`\label{sec:pra-upu-overview}`).
-/

public noncomputable section

open Ideal IsLocalRing Matrix Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid ValuativeRel
open scoped BigOperators PaperLib.FontaineTheory.DeRhamValuation
open scoped PaperLib.FontaineTheory.UnramifiedGaloisDescent MatrixGroups TensorProduct Topology

namespace PaperLib
namespace GaloisRepresentation

/-! ### 3. Potential Admissibility Descent and Unramified / Finite-Order Period Units -/

section DescentAndUnramifiedPeriodUnits

/-- **Fontaine Potential Period-Admissibility Descent**: for any period field $B / F$, any
finite-dimensional $F$-representation $\rho$ of $H$, and any normal subgroup $N \triangleleft H$ of
finite index such that $H / N$ acts faithfully on $B^N$, $\rho$ is $B$-admissible if and only if
$\rho|_N$ is $B$-admissible. -/
theorem isPeriodAdmissible_iff_of_normal_faithful_quotient
    {H F B V : Type*} [Group H] [Field F] [Field B] [Algebra F B]
    [MulSemiringAction H B] [SMulCommClass H F B]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (N : Subgroup H) [N.Normal] [Finite (H ⧸ N)]
    [FaithfulSMul (H ⧸ N) (PadicHodge.periodFixedField N F B)]
    (ρ : Representation F H V) :
    PadicHodge.IsPeriodAdmissible B ρ ↔
      PadicHodge.IsPeriodAdmissible B (ρ.comp N.subtype) := by
  rw [PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap B ρ,
    PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap B (ρ.comp N.subtype)]
  refine ⟨fun ⟨_, hsurjH⟩ ↦ ⟨PadicHodge.injective_fontaineComparisonMap B (ρ.comp N.subtype), ?_⟩,
    fun ⟨_, hsurjN⟩ ↦ ⟨PadicHodge.injective_fontaineComparisonMap B ρ, ?_⟩⟩
  · intro z
    obtain ⟨t, rfl⟩ := hsurjH z
    rw [← LinearMap.mem_range]
    refine TensorProduct.inductionOn t
      (fun b d ↦ ⟨b ⊗ₜ[PadicHodge.periodFixedField N F B] ⟨d.1, fun n ↦ d.2 n.1⟩, rfl⟩)
      (fun _ _ hx hy ↦ by
        rw [map_add]
        exact Submodule.add_mem _ hx hy)
  · classical
    cases nonempty_fintype (H ⧸ N)
    let L := PadicHodge.periodFixedField N F B
    obtain ⟨c, hc1, hc0⟩ :=
      FontaineTheory.UnramifiedGaloisDescent.exists_dedekind_trace_weights (G := H ⧸ N) L
    have hd_mem : ∀ d : PadicHodge.fontaineDieudonne B (ρ.comp N.subtype),
        d.1 ∈ LinearMap.range (PadicHodge.fontaineComparisonMap B ρ) := by
      intro d
      let actQ : (H ⧸ N) → B ⊗[F] V → B ⊗[F] V := fun q w ↦
        if hw : ∀ n : N, PadicHodge.periodDiagLin B ρ n.1 w = w then
          Quotient.liftOn' q (fun h : H ↦ PadicHodge.periodDiagLin B ρ h w) fun h₁ h₂ hrel ↦ by
            have hn : h₁⁻¹ * h₂ ∈ N := QuotientGroup.leftRel_apply.mp hrel
            have hmul : h₂ = h₁ * (h₁⁻¹ * h₂) := by group
            conv_rhs => rw [hmul]
            rw [FontaineTheory.UnramifiedGaloisDescent.periodDiagLin_mul, LinearMap.comp_apply,
              hw ⟨h₁⁻¹ * h₂, hn⟩]
        else 0
      have hactQ_mk : ∀ (h : H) {w : B ⊗[F] V},
          (∀ n : N, PadicHodge.periodDiagLin B ρ n.1 w = w) →
          actQ (QuotientGroup.mk h) w = PadicHodge.periodDiagLin B ρ h w := fun h {w} hw ↦ by
        dsimp only [actQ]; split_ifs; rfl
      have hyd_inv : ∀ (y : L) (n : N),
          PadicHodge.periodDiagLin B ρ n.1 ((y : B) • d.1) = (y : B) • d.1 := fun y n ↦ by
        rw [PadicHodge.periodDiagLin_smul]
        change (n • (y : B)) • PadicHodge.periodDiagLin B ρ n.1 d.1 = (y : B) • d.1
        rw [y.2 n]
        exact congrArg ((y : B) • ·) (d.2 n)
      let trY : L → PadicHodge.fontaineDieudonne B ρ := fun y ↦
        ⟨∑ q : H ⧸ N, actQ q ((y : B) • d.1), fun h ↦ by
          rw [map_sum]
          have hstep : ∀ q : H ⧸ N,
              PadicHodge.periodDiagLin B ρ h (actQ q ((y : B) • d.1)) =
                actQ (QuotientGroup.mk h * q) ((y : B) • d.1) := fun q ↦
            QuotientGroup.induction_on q fun h' ↦ by
              rw [hactQ_mk h' (hyd_inv y), ← QuotientGroup.mk_mul, hactQ_mk (h * h') (hyd_inv y),
                FontaineTheory.UnramifiedGaloisDescent.periodDiagLin_mul, LinearMap.comp_apply]
          simp_rw [hstep]
          exact Fintype.sum_bijective (fun q : H ⧸ N ↦ QuotientGroup.mk h * q)
            (Group.mulLeft_bijective (QuotientGroup.mk h)) _ _ fun _ ↦ rfl⟩
      refine ⟨∑ y ∈ c.support,
        (c y : B) ⊗ₜ[PadicHodge.periodFixedField H F B] trY y, ?_⟩
      simp only [map_sum, PadicHodge.fontaineComparisonMap_tmul, trY]
      have hexp : ∀ y ∈ c.support,
          (c y : B) • ∑ q : H ⧸ N, actQ q ((y : B) • d.1) =
            ∑ q : H ⧸ N, (((c y * (q • y) : L) : B)) • actQ q d.1 := fun y _ ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ QuotientGroup.induction_on q fun h ↦ ?_
        rw [hactQ_mk h (hyd_inv y), hactQ_mk h d.2, PadicHodge.periodDiagLin_smul, smul_smul]
        rfl
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      rw [Finset.sum_eq_single (1 : H ⧸ N)]
      · have hsum1 : (∑ x ∈ c.support, ((c x * ((1 : H ⧸ N) • x) : L) : B)) = 1 := by
          simp_rw [one_smul]
          exact_mod_cast congrArg Subtype.val hc1
        rw [hsum1, one_smul]
        change actQ (QuotientGroup.mk 1) d.1 = d.1
        rw [hactQ_mk 1 d.2, FontaineTheory.UnramifiedGaloisDescent.periodDiagLin_one,
          LinearMap.id_apply]
      · intro q _ hq_ne
        have hsum0 : (∑ x ∈ c.support, ((c x * (q • x) : L) : B)) = 0 := by
          exact_mod_cast congrArg Subtype.val (hc0 q hq_ne)
        rw [hsum0, zero_smul]
      · exact fun hm ↦ absurd (Finset.mem_univ (1 : H ⧸ N)) hm
    intro z
    obtain ⟨t, rfl⟩ := hsurjN z
    rw [← LinearMap.mem_range]
    refine TensorProduct.inductionOn t
      (fun b d ↦ by
        rw [PadicHodge.fontaineComparisonMap_tmul]
        exact Submodule.smul_mem _ b (hd_mem d))
      (fun _ _ hx hy ↦ by
        rw [map_add]
        exact Submodule.add_mem _ hx hy)

/-- **Hilbert 90 / Speiser Rank-One Period-Unit Descent**: if a character $\chi : H \to F^\times$
is trivialized on a finite-index normal subgroup $N \triangleleft H$ by a period unit $v_N \in
B^\times$ ($n \cdot v_N = \iota_B(\chi(n)^{-1}) v_N$) and $H / N$ acts faithfully on $B^N$, then
$\chi$ is trivialized on all of $H$ by a period unit $v_H \in B^\times$. -/
theorem exists_period_unit_of_normal_quotient
    {H F B : Type*} [Group H] [Field F] [Field B] [Algebra F B]
    [MulSemiringAction H B] [SMulCommClass H F B]
    (N : Subgroup H) [N.Normal] [Finite (H ⧸ N)]
    [FaithfulSMul (H ⧸ N) (PadicHodge.periodFixedField N F B)]
    (χ : H →* Fˣ) (v_N : Bˣ)
    (hv_N : ∀ n : N, n.1 • (v_N : B) = algebraMap F B ((χ n.1)⁻¹ : F) * (v_N : B)) :
    ∃ v_H : Bˣ, ∀ h : H, h • (v_H : B) = algebraMap F B ((χ h)⁻¹ : F) * (v_H : B) := by
  let ρ_χ : Representation F H F := Representation.ofLinearCharacter χ
  have hadm_N : PadicHodge.IsPeriodAdmissible B (ρ_χ.comp N.subtype) := by
    rw [PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap]
    refine ⟨PadicHodge.injective_fontaineComparisonMap B (ρ_χ.comp N.subtype), ?_⟩
    let d₀ : PadicHodge.fontaineDieudonne B (ρ_χ.comp N.subtype) :=
      ⟨(v_N : B) ⊗ₜ[F] (1 : F), fun n ↦ by
        rw [PadicHodge.periodDiagLin_tmul]
        change (n.1 • (v_N : B)) ⊗ₜ[F] (Representation.ofLinearCharacter χ n.1 1) =
          (v_N : B) ⊗ₜ[F] (1 : F)
        rw [Representation.ofLinearCharacter_apply, mul_one, hv_N n]
        have hcancel : (χ n.1 : F) • (algebraMap F B ((χ n.1 : F)⁻¹) * (v_N : B)) = (v_N : B) := by
          rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (χ n.1).ne_zero, map_one,
            one_mul]
        calc (algebraMap F B ((χ n.1 : F)⁻¹) * (v_N : B)) ⊗ₜ[F] (χ n.1 : F)
            = (algebraMap F B ((χ n.1 : F)⁻¹) * (v_N : B)) ⊗ₜ[F] ((χ n.1 : F) • (1 : F)) := by
              simp
          _ = ((χ n.1 : F) • (algebraMap F B ((χ n.1 : F)⁻¹) * (v_N : B))) ⊗ₜ[F] (1 : F) :=
              TensorProduct.tmul_smul _ _ _
          _ = (v_N : B) ⊗ₜ[F] (1 : F) := by rw [hcancel]⟩
    intro z
    rw [← LinearMap.mem_range]
    refine TensorProduct.inductionOn z (fun b y ↦ ?_)
      (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
    refine ⟨(b * algebraMap F B y * ((v_N⁻¹ : Bˣ) : B)) ⊗ₜ[PadicHodge.periodFixedField N F B]
      d₀, ?_⟩
    rw [PadicHodge.fontaineComparisonMap_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_assoc (b * algebraMap F B y), Units.inv_mul, mul_one, mul_comm b (algebraMap F B y),
      ← Algebra.smul_def, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  have hadm_H : PadicHodge.IsPeriodAdmissible B ρ_χ :=
    (isPeriodAdmissible_iff_of_normal_faithful_quotient N ρ_χ).mpr hadm_N
  obtain ⟨_, hsurjH⟩ :=
    (PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap B ρ_χ).mp hadm_H
  obtain ⟨t, ht⟩ := hsurjH ((1 : B) ⊗ₜ[F] (1 : F))
  let e : B ⊗[F] F ≃ₗ[B] B := TensorProduct.AlgebraTensorModule.rid F B B
  have he_tmul : ∀ (b : B) (y : F), e (b ⊗ₜ[F] y) = algebraMap F B y * b := fun b y ↦ by
    change y • b = algebraMap F B y * b
    rw [Algebra.smul_def]
  have he_inv : ∀ b : B, e.symm b = b ⊗ₜ[F] (1 : F) := fun b ↦
    e.injective (by rw [e.apply_symm_apply, he_tmul, map_one, one_mul])
  have hex_ne : ∃ d : PadicHodge.fontaineDieudonne B ρ_χ, d.1 ≠ 0 := by
    by_contra! h0
    have ht0 : PadicHodge.fontaineComparisonMap B ρ_χ t = 0 := by
      refine TensorProduct.inductionOn t ?_ (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      intro b d
      rw [PadicHodge.fontaineComparisonMap_tmul, h0 d, smul_zero]
    have hc := congrArg e (ht.symm.trans ht0)
    rw [he_tmul, map_one, one_mul, map_zero] at hc
    exact one_ne_zero hc
  obtain ⟨d, hd_ne⟩ := hex_ne
  let u_val : B := e d.1
  have hu_ne : u_val ≠ 0 := fun h0 ↦ hd_ne (e.injective (h0.trans (map_zero e).symm))
  refine ⟨Units.mk0 u_val hu_ne, fun h ↦ ?_⟩
  have hd_eq : d.1 = u_val ⊗ₜ[F] (1 : F) := by
    rw [← he_inv u_val]
    exact (e.symm_apply_apply d.1).symm
  have hinv := d.2 h
  rw [hd_eq, PadicHodge.periodDiagLin_tmul] at hinv
  have he_inv_h := congrArg e hinv
  rw [Representation.ofLinearCharacter_apply, mul_one, he_tmul, he_tmul, map_one,
    one_mul] at he_inv_h
  change h • u_val = algebraMap F B ((χ h)⁻¹ : F) * u_val
  calc h • u_val
      = 1 * (h • u_val) := (one_mul _).symm
    _ = (algebraMap F B ((χ h)⁻¹ : F) * algebraMap F B (χ h : F)) * (h • u_val) := by
        rw [← map_mul, inv_mul_cancel₀ (χ h).ne_zero, map_one]
    _ = algebraMap F B ((χ h)⁻¹ : F) * (algebraMap F B (χ h : F) * (h • u_val)) := mul_assoc _ _ _
    _ = algebraMap F B ((χ h)⁻¹ : F) * u_val := by rw [he_inv_h]

private def absFixingSubgroup (ℓ : ℕ) [Fact ℓ.Prime]
    (F : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) : Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]) where
  carrier := (F.fixingSubgroup : Set Gal(PadicAlgCl ℓ/ℚ_[ℓ]))
  mul_mem' := F.fixingSubgroup.mul_mem'
  one_mem' := F.fixingSubgroup.one_mem'
  inv_mem' := F.fixingSubgroup.inv_mem'

private lemma faithfulSMul_periodFixedField_of_padicAlgCl_embed
    (ℓ : ℕ) [Fact ℓ.Prime] {F B : Type*} [Field F] [Field B] [Algebra F B]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) B]
    (H : Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ])) [SMulCommClass H F B]
    (M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [IsGalois ℚ_[ℓ] M]
    (ι : PadicAlgCl ℓ →+* B)
    (hι_gal : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ),
      g • ι x = ι (AlgEquiv.toRingEquiv g x)) :
    let N : Subgroup H := (absFixingSubgroup ℓ M).comap H.subtype
    let _ : N.Normal := ⟨fun n hn g ↦ M.fixingSubgroup_normal.conj_mem n.1 hn g.1⟩
    FaithfulSMul (H ⧸ N) (PadicHodge.periodFixedField N F B) := by
  intro N _
  refine ⟨fun {q₁ q₂} hq ↦ ?_⟩
  obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  rw [QuotientGroup.eq]
  refine (IntermediateField.mem_fixingSubgroup_iff M
    ((h₁⁻¹ * h₂).1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)).mpr fun m hm ↦ ?_
  have hm_fixed : ι m ∈ PadicHodge.periodFixedField N F B := by
    rw [PadicHodge.mem_periodFixedField_iff]
    intro n
    change n.1.1 • ι m = ι m
    rw [hι_gal]
    exact congrArg ι ((IntermediateField.mem_fixingSubgroup_iff M n.1.1).mp n.2 m hm)
  have hact := congrArg Subtype.val (hq ⟨ι m, hm_fixed⟩)
  change h₁.1 • ι m = h₂.1 • ι m at hact
  rw [hι_gal, hι_gal] at hact
  have hinj := ι.injective hact
  have h1 := congrArg (AlgEquiv.toRingEquiv h₁.1⁻¹) hinj
  have hlhs : AlgEquiv.toRingEquiv h₁.1⁻¹ (AlgEquiv.toRingEquiv h₁.1 m) = m :=
    (AlgEquiv.symm_apply_apply h₁.1 m)
  have hrhs : AlgEquiv.toRingEquiv h₁.1⁻¹ (AlgEquiv.toRingEquiv h₂.1 m) =
      AlgEquiv.toRingEquiv (h₁⁻¹ * h₂).1 m := rfl
  rw [hlhs, hrhs] at h1
  exact h1.symm

private abbrev HasCharPeriodUnitsAux (ℓ : ℕ) [Fact ℓ.Prime]
    (K L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (η : K.fixingSubgroup →* Lˣ) : Prop :=
  let PB := powerBoundedSubring ℂ_[ℓ]
  let _ : Field (BDeRham PB ℓ) := IsFractionRing.toField (BDeRhamPlus PB ℓ)
  ∃ (c_η : ℂ_[ℓ]ˣ) (v_η : (BDeRham PB ℓ)ˣ),
    (∀ g : (L ⊔ K).fixingSubgroup,
      padicComplexGalEquiv ℓ g.1 (c_η : ℂ_[ℓ]) =
        algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
          (((η ⟨g.1, IntermediateField.fixingSubgroup_antitone le_sup_right g.2⟩)⁻¹ : Lˣ) : L) *
          (c_η : ℂ_[ℓ])) ∧
    (∀ g : (L ⊔ K).fixingSubgroup,
      bDeRhamGalEquiv ℓ g.1 (v_η : BDeRham PB ℓ) =
        padicAlgClToBDeRham ℓ
          (((η ⟨g.1, IntermediateField.fixingSubgroup_antitone le_sup_right g.2⟩)⁻¹ : Lˣ) : L) *
          (v_η : BDeRham PB ℓ))

private lemma exists_period_units_from_galois_open_subgroup (ℓ : ℕ) [Fact ℓ.Prime]
    (K L M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] K] [FiniteDimensional ℚ_[ℓ] L]
    [FiniteDimensional ℚ_[ℓ] M] [IsGalois ℚ_[ℓ] M]
    (hLM : L ⊔ K ≤ M)
    (η : K.fixingSubgroup →* Lˣ)
    (v_M : (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ)
    (hv_M : ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ], (hgM : g ∈ M.fixingSubgroup) →
      bDeRhamPlusGalEquiv ℓ g (v_M : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) =
        padicAlgClToBDeRhamPlus ℓ
          (((η ⟨g, IntermediateField.fixingSubgroup_antitone
            (le_sup_right.trans hLM) hgM⟩)⁻¹ : Lˣ) : L) *
          (v_M : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)) :
    HasCharPeriodUnitsAux ℓ K L η := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  let _ : Field (BDeRham PB ℓ) := IsFractionRing.toField (BDeRhamPlus PB ℓ)
  let M₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := L ⊔ K
  have _ : FiniteDimensional ℚ_[ℓ] M₀ := IntermediateField.finiteDimensional_sup L K
  let H : Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]) := absFixingSubgroup ℓ M₀
  let ηH : H →* Lˣ :=
    { toFun := fun g ↦ η ⟨g.1, IntermediateField.fixingSubgroup_antitone le_sup_right g.2⟩
      map_one' := map_one η
      map_mul' := fun g₁ g₂ ↦
        map_mul η ⟨g₁.1, IntermediateField.fixingSubgroup_antitone le_sup_right g₁.2⟩
          ⟨g₂.1, IntermediateField.fixingSubgroup_antitone le_sup_right g₂.2⟩ }
  let M_abs : Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]) := absFixingSubgroup ℓ M
  have _ : M_abs.Normal := ⟨fun n hn g ↦ M.fixingSubgroup_normal.conj_mem n hn g⟩
  let N : Subgroup H := M_abs.comap H.subtype
  have _ : N.Normal := ⟨fun n hn h ↦ M.fixingSubgroup_normal.conj_mem n.1 hn h.1⟩
  have _ : Finite (H ⧸ N) := by
    have _ : Finite (Field.absoluteGaloisGroup ℚ_[ℓ] ⧸ M_abs) :=
      Subgroup.quotient_finite_of_isOpen M_abs M.fixingSubgroup_isOpen
    exact Finite.of_injective
      (QuotientGroup.lift N ((QuotientGroup.mk' M_abs).comp H.subtype)
        fun n hn ↦ (QuotientGroup.eq_one_iff n.1).mpr hn)
      fun q₁ q₂ hq ↦ by
        obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        change QuotientGroup.mk (s := M_abs) h₁.1 = QuotientGroup.mk (s := M_abs) h₂.1 at hq
        exact QuotientGroup.eq.mpr (QuotientGroup.eq (s := M_abs).mp hq)
  let θ := IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
  let c_M : ℂ_[ℓ]ˣ := Units.map θ.toMonoidHom v_M
  have hsmulLC : SMulCommClass H L ℂ_[ℓ] :=
    { smul_comm := fun h y z ↦ by
        rw [Algebra.smul_def, Algebra.smul_def,
          IsScalarTower.algebraMap_apply L (PadicAlgCl ℓ) ℂ_[ℓ]]
        change padicComplexGalEquiv ℓ h.1 (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] y.1 * z) =
          algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] y.1 * padicComplexGalEquiv ℓ h.1 z
        rw [map_mul, ← PadicComplex.coe_eq ℓ, padicComplexGalEquiv_coe]
        have hy : AlgEquiv.toRingEquiv h.1 y.1 = y.1 :=
          (IntermediateField.mem_fixingSubgroup_iff M₀ h.1).mp h.2 y.1 ((le_sup_left : L ≤ M₀) y.2)
        rw [hy, PadicComplex.coe_eq ℓ] }
  have hfaithC : FaithfulSMul (H ⧸ N) (PadicHodge.periodFixedField N L ℂ_[ℓ]) :=
    faithfulSMul_periodFixedField_of_padicAlgCl_embed ℓ H M
      (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) fun g x ↦ by
        change padicComplexGalEquiv ℓ g (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) = _
        rw [← PadicComplex.coe_eq ℓ, padicComplexGalEquiv_coe, PadicComplex.coe_eq ℓ]
  obtain ⟨c_η, hc_η⟩ : ∃ c_η : ℂ_[ℓ]ˣ, ∀ g : H,
      padicComplexGalEquiv ℓ g.1 (c_η : ℂ_[ℓ]) =
        algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (((ηH g)⁻¹ : Lˣ) : L) * (c_η : ℂ_[ℓ]) := by
    obtain ⟨c, hc⟩ := exists_period_unit_of_normal_quotient N ηH c_M fun n ↦ by
      rw [IsScalarTower.algebraMap_apply L (PadicAlgCl ℓ) ℂ_[ℓ]]
      change padicComplexGalEquiv ℓ n.1.1 (θ (v_M : BDeRhamPlus PB ℓ)) = _
      rw [← fontaineThetaDeRhamField_bDeRhamPlusGalEquiv, hv_M n.1.1 n.2, map_mul,
        fontaineThetaDeRhamField_padicAlgClToBDeRhamPlus, IntermediateField.algebraMap_apply]
      congr 2
      exact congrArg Subtype.val (Units.val_inv_eq_inv_val (ηH n.1))
    exact ⟨c, fun g ↦ by
      have hg := hc g
      rw [IsScalarTower.algebraMap_apply L (PadicAlgCl ℓ) ℂ_[ℓ],
        IntermediateField.algebraMap_apply] at hg
      change padicComplexGalEquiv ℓ g.1 (c : ℂ_[ℓ]) = _
      exact hg.trans (by
        congr 2; exact congrArg Subtype.val (Units.val_inv_eq_inv_val (ηH g)).symm)⟩
  let u_M : (BDeRham PB ℓ)ˣ :=
    Units.map (algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ)).toMonoidHom v_M
  let algLB : Algebra L (BDeRham PB ℓ) :=
    ((padicAlgClToBDeRham ℓ).toRingHom.comp L.val.toRingHom).toAlgebra
  have hsmulLB : @SMulCommClass H L (BDeRham PB ℓ) _ algLB.toSMul :=
    { smul_comm := fun h y z ↦ by
        let _ : Algebra L (BDeRham PB ℓ) := algLB
        rw [Algebra.smul_def, Algebra.smul_def]
        change bDeRhamGalEquiv ℓ h.1 (padicAlgClToBDeRham ℓ y.1 * z) =
          padicAlgClToBDeRham ℓ y.1 * bDeRhamGalEquiv ℓ h.1 z
        rw [map_mul, bDeRhamGalEquiv_padicAlgClToBDeRham]
        have hy : AlgEquiv.toRingEquiv h.1 y.1 = y.1 :=
          (IntermediateField.mem_fixingSubgroup_iff M₀ h.1).mp h.2 y.1 ((le_sup_left : L ≤ M₀) y.2)
        rw [hy] }
  obtain ⟨v_η, hv_η⟩ : ∃ v_η : (BDeRham PB ℓ)ˣ, ∀ g : H,
      bDeRhamGalEquiv ℓ g.1 (v_η : BDeRham PB ℓ) =
        padicAlgClToBDeRham ℓ (((ηH g)⁻¹ : Lˣ) : L) * (v_η : BDeRham PB ℓ) := by
    let _ : Algebra L (BDeRham PB ℓ) := algLB
    have _ : SMulCommClass H L (BDeRham PB ℓ) := hsmulLB
    have _ : FaithfulSMul (H ⧸ N) (PadicHodge.periodFixedField N L (BDeRham PB ℓ)) :=
      faithfulSMul_periodFixedField_of_padicAlgCl_embed ℓ H M
        (padicAlgClToBDeRham ℓ).toRingHom (bDeRhamGalEquiv_padicAlgClToBDeRham ℓ)
    obtain ⟨v, hv⟩ := exists_period_unit_of_normal_quotient N ηH u_M fun n ↦ by
      change bDeRhamGalEquiv ℓ n.1.1 (algebraMap _ _ (v_M : BDeRhamPlus PB ℓ)) = _
      rw [bDeRhamGalEquiv_algebraMap, hv_M n.1.1 n.2, map_mul]
      change padicAlgClToBDeRham ℓ _ * _ =
        padicAlgClToBDeRham ℓ (((ηH n.1 : L)⁻¹ : L) : PadicAlgCl ℓ) * _
      congr 2
      exact congrArg Subtype.val (Units.val_inv_eq_inv_val (ηH n.1))
    exact ⟨v, fun g ↦ by
      have hg := hv g
      change bDeRhamGalEquiv ℓ g.1 (v : BDeRham PB ℓ) =
        padicAlgClToBDeRham ℓ (((ηH g : L)⁻¹ : L) : PadicAlgCl ℓ) * (v : BDeRham PB ℓ) at hg
      exact hg.trans (by
        congr 2
        exact congrArg Subtype.val (Units.val_inv_eq_inv_val (ηH g)).symm)⟩
  exact ⟨c_η, v_η, fun g ↦ hc_η ⟨g.1, g.2⟩, fun g ↦ hv_η ⟨g.1, g.2⟩⟩

/-- **Open-Kernel / Finite-Order Character Period-Unit Trivialization**: for any finite extensions
$K, L / \mathbb{Q}_\ell$ inside $\overline{\mathbb{Q}}_\ell$ and any character
$\eta : G_K \to L^\times$ whose kernel is open in $G_K$, there exist units $c_\eta \in
\mathbb{C}_\ell^\times$ and $v_\eta \in B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})^\times$ such
that $g(c_\eta) = \eta(g)^{-1} c_\eta$ and $g \cdot v_\eta = \iota_{B_{\mathrm{dR}}}(\eta(g)^{-1})
v_\eta$ for all $g \in G_{L \cdot K}$. -/
theorem exists_open_ker_char_period_units (ℓ : ℕ) [Fact ℓ.Prime]
    (K L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] K] [FiniteDimensional ℚ_[ℓ] L]
    (η : K.fixingSubgroup →* Lˣ)
    (hopen : IsOpen (η.ker : Set K.fixingSubgroup)) :
    let PB := powerBoundedSubring ℂ_[ℓ]
    let _ : Field (BDeRham PB ℓ) := IsFractionRing.toField (BDeRhamPlus PB ℓ)
    ∃ (c_η : ℂ_[ℓ]ˣ) (v_η : (BDeRham PB ℓ)ˣ),
      (∀ g : (L ⊔ K).fixingSubgroup,
        padicComplexGalEquiv ℓ g.1 (c_η : ℂ_[ℓ]) =
          algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
            (((η ⟨g.1, IntermediateField.fixingSubgroup_antitone le_sup_right g.2⟩)⁻¹ : Lˣ) : L) *
            (c_η : ℂ_[ℓ])) ∧
      (∀ g : (L ⊔ K).fixingSubgroup,
        bDeRhamGalEquiv ℓ g.1 (v_η : BDeRham PB ℓ) =
          padicAlgClToBDeRham ℓ
            (((η ⟨g.1, IntermediateField.fixingSubgroup_antitone le_sup_right g.2⟩)⁻¹ : Lˣ) : L) *
            (v_η : BDeRham PB ℓ)) := by
  let M₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := L ⊔ K
  have _ : FiniteDimensional ℚ_[ℓ] M₀ := IntermediateField.finiteDimensional_sup L K
  let incHK : M₀.fixingSubgroup →* K.fixingSubgroup :=
    Subgroup.inclusion (IntermediateField.fixingSubgroup_antitone le_sup_right)
  have hker_open : IsOpen ((η.comp incHK).ker : Set M₀.fixingSubgroup) :=
    hopen.preimage (continuous_inclusion (IntermediateField.fixingSubgroup_antitone le_sup_right))
  obtain ⟨M, _, _, hM₀M, hM_ker⟩ :=
    exists_galois_intermediateField_le_open_subgroup ℓ M₀ (η.comp incHK).ker hker_open
  exact exists_period_units_from_galois_open_subgroup ℓ K L M hM₀M η 1 fun g hgM ↦ by
    have hg0 : g ∈ M₀.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hM₀M hgM
    have h1 : η ⟨g, IntermediateField.fixingSubgroup_antitone (le_sup_right.trans hM₀M) hgM⟩ = 1 :=
      hM_ker ⟨g, hg0⟩ hgM
    rw [h1]
    simp

private lemma continuous_to_algebraicExtension_field (ℓ : ℕ) [Fact ℓ.Prime]
    (K L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (η : K.fixingSubgroup →* Lˣ)
    (hcont : Continuous (fun g : K.fixingSubgroup ↦ ((η g : L) : PadicAlgCl ℓ))) :
    let _ : TopologicalSpace L := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    Continuous (fun g : K.fixingSubgroup ↦ (η g : L)) := by
  dsimp only
  let nfL : NormedField L := algebraicExtensionNormedField ℚ_[ℓ] L
  let fL : AbsoluteValue L ℝ :=
    { toFun := fun u : L ↦ ‖(u : PadicAlgCl ℓ)‖
      map_mul' := fun u v ↦ by rw [IntermediateField.coe_mul, norm_mul]
      nonneg' := fun _ ↦ norm_nonneg _
      eq_zero' := fun {_} ↦ by rw [norm_eq_zero, ZeroMemClass.coe_eq_zero]
      add_le' := fun u v ↦ by rw [IntermediateField.coe_add]; exact norm_add_le _ _ }
  have hnorm_eq : ∀ u : L, @norm L nfL.toNorm u = ‖(u : PadicAlgCl ℓ)‖ := fun u ↦
    (algebraicExtensionNormedField_norm_unique ℚ_[ℓ] (f := fL) (fun c ↦ by
      change ‖algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c‖ = (normalizedAbsoluteValue ℚ_[ℓ] c : ℝ)
      rw [PadicAlgCl.norm_extends, ← coe_nnNorm]
      exact congrArg ((↑) : NNReal → ℝ)
        (_root_.Padic.normalizedAbsoluteValue_eq_nnnorm ℓ c).symm) u).symm
  let _ : TopologicalSpace L := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  rw [@continuous_iff_continuousAt _ L _ (algebraicExtensionNormedFieldTopology ℚ_[ℓ] L)]
  intro g₀
  refine (@Metric.tendsto_nhds L K.fixingSubgroup nfL.toPseudoMetricSpace
    (𝓝 g₀) (fun g : K.fixingSubgroup ↦ (η g : L)) (η g₀ : L)).mpr fun ε hε ↦ ?_
  have hc0 := hcont.continuousAt (x := g₀)
  rw [ContinuousAt, Metric.tendsto_nhds] at hc0
  refine Filter.Eventually.mono (hc0 ε hε) fun g hg ↦ ?_
  rw [nfL.dist_eq, hnorm_eq, IntermediateField.coe_add, IntermediateField.coe_neg,
    neg_add_eq_sub, ← dist_eq_norm, dist_comm]
  exact hg

private lemma exists_matrix_rep_of_padicLocalField (ℓ : ℕ) [Fact ℓ.Prime]
    (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F ℓ]
    (ιF : F →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (η : K.fixingSubgroup →* Fˣ)
    (hcont_η : Continuous (fun g : K.fixingSubgroup ↦ (η g : F)))
    (hmem_OF : ∀ g : K.fixingSubgroup, (η g : F) ∈ 𝒪[F]) :
    ∃ (d : ℕ) (_ : 0 < d) (bF : Fin d → F) (A_K : K.fixingSubgroup →* GL (Fin d) ℤ_[ℓ]),
      (∀ i : Fin d, ιF (bF i) ≠ 0) ∧
      (∀ (g : K.fixingSubgroup) (k : Fin d),
        ιF (η g : F) * ιF (bF k) =
          ∑ i : Fin d, algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
            (((A_K g : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i k : ℤ_[ℓ]) : ℚ_[ℓ]) * ιF (bF i)) ∧
      Continuous (fun g : K.fixingSubgroup ↦ (A_K g : Matrix (Fin d) (Fin d) ℤ_[ℓ])) ∧
      (∀ g : K.fixingSubgroup, η g = 1 → A_K g = 1) := by
  let η_O : K.fixingSubgroup →* 𝒪[F]ˣ :=
    { toFun := fun g ↦
        ⟨⟨(η g : F), hmem_OF g⟩, ⟨(((η g)⁻¹ : Fˣ) : F), by
          simpa only [map_inv] using hmem_OF g⁻¹⟩,
          Subtype.ext (Units.mul_inv (η g)), Subtype.ext (Units.inv_mul (η g))⟩
      map_one' := Units.ext (Subtype.ext (by simp))
      map_mul' := fun g₁ g₂ ↦ Units.ext (Subtype.ext (by simp)) }
  let d : ℕ := Module.finrank ℚ_[ℓ] F
  let _ : Module ℤ_[ℓ] (⊤ : Ideal 𝒪[F]) := integerIdealPadicIntModule F ℓ (⊤ : Ideal 𝒪[F])
  let eTop : (⊤ : Ideal 𝒪[F]) ≃L[ℤ_[ℓ]] (Fin d → ℤ_[ℓ]) :=
    Classical.choice (nonempty_integerIdealEquivPiPadicInt F ℓ (⊤ : Ideal 𝒪[F]) top_ne_bot)
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    have hsub : Subsingleton (Fin d → ℤ_[ℓ]) :=
      ⟨fun f g ↦ funext fun i ↦ absurd (lt_of_lt_of_eq i.2 hd0) (Nat.not_lt_zero _)⟩
    have h10 : (⟨(1 : 𝒪[F]), Submodule.mem_top⟩ : (⊤ : Ideal 𝒪[F])) = 0 :=
      eTop.injective (Subsingleton.elim _ _)
    exact one_ne_zero (congrArg (fun t : (⊤ : Ideal 𝒪[F]) ↦ (t.1 : F)) h10)
  let bZ_vec : Fin d → 𝒪[F] := fun i ↦ (eTop.symm (Pi.single i 1)).1
  have hbZ_sum : ∀ x : 𝒪[F], (x : F) =
      ∑ i : Fin d, algebraMap ℚ_[ℓ] F ((eTop ⟨x, Submodule.mem_top⟩ i : ℤ_[ℓ]) : ℚ_[ℓ]) *
        (bZ_vec i : F) := fun x ↦ by
    have h1 : (⟨x, Submodule.mem_top⟩ : (⊤ : Ideal 𝒪[F])) =
        ∑ i : Fin d, (eTop ⟨x, Submodule.mem_top⟩ i) • eTop.symm (Pi.single i 1) := by
      apply eTop.injective
      change eTop.toLinearEquiv _ = eTop.toLinearEquiv _
      rw [map_sum]
      ext j
      simp only [Finset.sum_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.apply_symm_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h2 : (x : F) =
        ∑ i : Fin d, (((eTop ⟨x, Submodule.mem_top⟩ i) • eTop.symm (Pi.single i 1)).1 : F) := by
      have hc := congrArg (fun t : (⊤ : Ideal 𝒪[F]) ↦ (t.1 : F)) h1
      change (x : F) = 𝒪[F].subtype ((∑ i : Fin d, _ : (⊤ : Ideal 𝒪[F])).1) at hc
      rw [Submodule.coe_sum, map_sum] at hc
      exact hc
    refine h2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact coe_padicInt_smul_integerIdeal (⊤ : Ideal 𝒪[F]) (eTop ⟨x, Submodule.mem_top⟩ i)
      (eTop.symm (Pi.single i 1))
  let linOfUnit : 𝒪[F]ˣ →* ((Fin d → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] (Fin d → ℤ_[ℓ])) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ eTop ⟨(u : 𝒪[F]) * (eTop.symm v).1, Submodule.mem_top⟩
          invFun := fun v ↦ eTop ⟨((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * (eTop.symm v).1, Submodule.mem_top⟩
          left_inv := fun v ↦ by
            dsimp only
            have hm : (⟨((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * ((u : 𝒪[F]) * (eTop.symm v).1),
                Submodule.mem_top⟩ : (⊤ : Ideal 𝒪[F])) = eTop.symm v :=
              Subtype.ext (by rw [← mul_assoc, Units.inv_mul, one_mul])
            rw [ContinuousLinearEquiv.symm_apply_apply, hm, ContinuousLinearEquiv.apply_symm_apply]
          right_inv := fun v ↦ by
            dsimp only
            have hm : (⟨(u : 𝒪[F]) * (((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * (eTop.symm v).1),
                Submodule.mem_top⟩ : (⊤ : Ideal 𝒪[F])) = eTop.symm v :=
              Subtype.ext (by rw [← mul_assoc, Units.mul_inv, one_mul])
            rw [ContinuousLinearEquiv.symm_apply_apply, hm, ContinuousLinearEquiv.apply_symm_apply]
          map_add' := fun v₁ v₂ ↦ by
            rw [ContinuousLinearEquiv.map_add]
            have hadd : (⟨(u : 𝒪[F]) * ((eTop.symm v₁).1 + (eTop.symm v₂).1),
                Submodule.mem_top⟩ : (⊤ : Ideal 𝒪[F])) =
                ⟨(u : 𝒪[F]) * (eTop.symm v₁).1, Submodule.mem_top⟩ +
                ⟨(u : 𝒪[F]) * (eTop.symm v₂).1, Submodule.mem_top⟩ :=
              Subtype.ext (mul_add _ _ _)
            exact (congrArg eTop hadd).trans (eTop.map_add _ _)
          map_smul' := fun c v ↦ by
            rw [ContinuousLinearEquiv.map_smul, RingHom.id_apply]
            have hsmul : (⟨(u : 𝒪[F]) * (c • eTop.symm v).1,
                Submodule.mem_top⟩ : (⊤ : Ideal 𝒪[F])) =
                c • ⟨(u : 𝒪[F]) * (eTop.symm v).1, Submodule.mem_top⟩ := by
              apply Subtype.ext; apply Subtype.ext
              change ((u : 𝒪[F]) : F) * (((c • eTop.symm v : (⊤ : Ideal 𝒪[F])) : 𝒪[F]) : F) =
                (((c • (⟨(u : 𝒪[F]) * (eTop.symm v).1, Submodule.mem_top⟩ :
                  (⊤ : Ideal 𝒪[F])) : (⊤ : Ideal 𝒪[F])) : 𝒪[F]) : F)
              rw [coe_padicInt_smul_integerIdeal, coe_padicInt_smul_integerIdeal, Subring.coe_mul]
              ring
            exact (congrArg eTop hsmul).trans (map_smul eTop c _) }
      map_one' := LinearEquiv.ext fun v ↦ by simp
      map_mul' := fun u₁ u₂ ↦ LinearEquiv.ext fun v ↦ by
        change eTop ⟨(u₁ * u₂ : 𝒪[F]) * (eTop.symm v).1, Submodule.mem_top⟩ =
          eTop ⟨(u₁ : 𝒪[F]) * (eTop.symm (eTop ⟨(u₂ : 𝒪[F]) * (eTop.symm v).1,
            Submodule.mem_top⟩)).1, Submodule.mem_top⟩
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact congrArg eTop (Subtype.ext (mul_assoc _ _ _)) }
  let equivGL :=
    LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ_[ℓ] (Fin d → ℤ_[ℓ]) |>.symm.trans
      (Matrix.GeneralLinearGroup.toLin.symm)
  let A_K : K.fixingSubgroup →* GL (Fin d) ℤ_[ℓ] := equivGL.toMonoidHom.comp (linOfUnit.comp η_O)
  have hcol : ∀ (g : K.fixingSubgroup) (i k : Fin d),
      (A_K g : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i k =
        eTop ⟨(η_O g : 𝒪[F]) * bZ_vec k, Submodule.mem_top⟩ i := fun g i k ↦ by
    have hm := congrFun (Matrix.toLin'_apply (A_K g : Matrix (Fin d) (Fin d) ℤ_[ℓ])
      (Pi.single k 1)) i
    have hlin : Matrix.toLin' (A_K g : Matrix (Fin d) (Fin d) ℤ_[ℓ]) =
        (linOfUnit (η_O g)).toLinearMap := by
      have h1 : Matrix.GeneralLinearGroup.toLin (A_K g) =
          (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ_[ℓ] (Fin d → ℤ_[ℓ])).symm
            (linOfUnit (η_O g)) :=
        Matrix.GeneralLinearGroup.toLin.apply_symm_apply _
      exact congrArg Units.val h1
    rw [hlin] at hm
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, linOfUnit, bZ_vec] using hm.symm
  have hAK_apply : ∀ (g : K.fixingSubgroup) (k : Fin d),
      ιF (η g : F) * ιF (bZ_vec k : F) =
        ∑ i : Fin d, algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
          (((A_K g : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i k : ℤ_[ℓ]) : ℚ_[ℓ]) * ιF (bZ_vec i : F) :=
    fun g k ↦ by
      have hexp := congrArg ιF (hbZ_sum ((η_O g : 𝒪[F]) * bZ_vec k))
      rw [Subring.coe_mul, map_mul, map_sum] at hexp
      refine hexp.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [map_mul, ιF.commutes, ← hcol g i k]
  have hAK_cont : Continuous (fun g : K.fixingSubgroup ↦
      (A_K g : Matrix (Fin d) (Fin d) ℤ_[ℓ])) := by
    change Continuous (fun (g : K.fixingSubgroup) (i k : Fin d) ↦
      (A_K g : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i k)
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro k
    have hfun : (fun g : K.fixingSubgroup ↦ (A_K g : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i k) =
        fun g ↦ eTop ⟨(η_O g : 𝒪[F]) * bZ_vec k, Submodule.mem_top⟩ i := funext fun g ↦ hcol g i k
    rw [hfun]
    have hmul_cont : Continuous (fun g : K.fixingSubgroup ↦
        (⟨(η_O g : 𝒪[F]) * bZ_vec k, Submodule.mem_top⟩ : (⊤ : Ideal 𝒪[F]))) :=
      ((hcont_η.mul continuous_const).subtype_mk _).subtype_mk _
    exact (continuous_apply i).comp (eTop.continuous_toFun.comp hmul_cont)
  refine ⟨d, hd_pos, fun i ↦ (bZ_vec i : F), A_K, fun i h0 ↦ ?_, hAK_apply, hAK_cont,
    fun g hg1 ↦ ?_⟩
  · have htop0 : eTop.symm (Pi.single i 1) = 0 := Subtype.ext (Subtype.ext (ιF.injective
      (h0.trans (map_zero ιF).symm)))
    have hp0 := congrFun (eTop.symm.injective (htop0.trans (map_zero _).symm)) i
    simp at hp0
  · dsimp only [A_K, MonoidHom.comp_apply]
    have hηO1 : η_O g = 1 := Units.ext (Subtype.ext (by simp [η_O, hg1]))
    rw [hηO1, map_one, map_one]

private lemma exists_continuous_char_padicInt_matrix_rep (ℓ : ℕ) [Fact ℓ.Prime]
    (K L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] L]
    (η : K.fixingSubgroup →* Lˣ)
    (hcont : Continuous (fun g : K.fixingSubgroup ↦ ((η g : L) : PadicAlgCl ℓ))) :
    ∃ (d : ℕ) (_ : 0 < d) (bL : Fin d → L) (A_K : K.fixingSubgroup →* GL (Fin d) ℤ_[ℓ]),
      (∀ i : Fin d, ((bL i : L) : PadicAlgCl ℓ) ≠ 0) ∧
      (∀ (g : K.fixingSubgroup) (k : Fin d),
        ((η g : L) : PadicAlgCl ℓ) * ((bL k : L) : PadicAlgCl ℓ) =
          ∑ i : Fin d,
            algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
              (((A_K g : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i k : ℤ_[ℓ]) : ℚ_[ℓ]) *
              ((bL i : L) : PadicAlgCl ℓ)) ∧
      Continuous (fun g : K.fixingSubgroup ↦ (A_K g : Matrix (Fin d) (Fin d) ℤ_[ℓ])) ∧
      (∀ g : K.fixingSubgroup, η g = 1 → A_K g = 1) := by
  have _ : CompactSpace K.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset isCompact_univ
      (InfiniteGalois.fixingSubgroup_isClosed K) (Set.subset_univ _))
  have hnorm_le_one : ∀ g : K.fixingSubgroup, ‖((η g : L) : PadicAlgCl ℓ)‖ ≤ 1 := fun g ↦ by
    by_contra! hgt
    obtain ⟨B, hB⟩ := (isCompact_range (continuous_norm.comp hcont)).bddAbove
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max B 1) hgt
    have hmem : ‖((η (g ^ k) : L) : PadicAlgCl ℓ)‖ ∈
        Set.range (fun h : K.fixingSubgroup ↦ ‖((η h : L) : PadicAlgCl ℓ)‖) := ⟨g ^ k, rfl⟩
    have hpow_eq : ‖((η (g ^ k) : L) : PadicAlgCl ℓ)‖ = ‖((η g : L) : PadicAlgCl ℓ)‖ ^ k := by
      rw [map_pow, Units.val_pow_eq_pow_val, IntermediateField.coe_pow, norm_pow]
    linarith [hB hmem, le_max_left B 1]
  have hmem_OL :
      let _ : ValuativeRel L := algebraicExtensionValuativeRel ℚ_[ℓ] L
      ∀ g : K.fixingSubgroup, (η g : L) ∈ 𝒪[L] := by
    dsimp only
    let _ : ValuativeRel L := algebraicExtensionValuativeRel ℚ_[ℓ] L
    let _ : TopologicalSpace L := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    have _ : IsNonarchimedeanLocalField L := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
    have _ : ValuativeExtension ℚ_[ℓ] L := algebraicExtension_valuativeExtension ℚ_[ℓ] L
    let nfL : NormedField L := algebraicExtensionNormedField ℚ_[ℓ] L
    let fL : AbsoluteValue L ℝ :=
      { toFun := fun u : L ↦ ‖(u : PadicAlgCl ℓ)‖
        map_mul' := fun u v ↦ by rw [IntermediateField.coe_mul, norm_mul]
        nonneg' := fun _ ↦ norm_nonneg _
        eq_zero' := fun {_} ↦ by rw [norm_eq_zero, ZeroMemClass.coe_eq_zero]
        add_le' := fun u v ↦ by rw [IntermediateField.coe_add]; exact norm_add_le _ _ }
    have hnorm_eq : ∀ u : L, @norm L nfL.toNorm u = ‖(u : PadicAlgCl ℓ)‖ := fun u ↦
      (algebraicExtensionNormedField_norm_unique ℚ_[ℓ] (f := fL) (fun c ↦ by
        change ‖algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c‖ = (normalizedAbsoluteValue ℚ_[ℓ] c : ℝ)
        rw [PadicAlgCl.norm_extends, ← coe_nnNorm]
        exact congrArg ((↑) : NNReal → ℝ)
          (_root_.Padic.normalizedAbsoluteValue_eq_nnnorm ℓ c).symm) u).symm
    intro g
    rw [Valuation.mem_integer_iff, ← map_one (valuation L), ← (valuation L).vle_iff_le,
      algebraicExtensionValuativeRel_vle_iff, hnorm_eq, hnorm_eq, IntermediateField.coe_one,
      norm_one]
    exact hnorm_le_one g
  let _ : ValuativeRel L := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ : TopologicalSpace L := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ : IsNonarchimedeanLocalField L := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  have _ : ValuativeExtension ℚ_[ℓ] L := algebraicExtension_valuativeExtension ℚ_[ℓ] L
  exact @exists_matrix_rep_of_padicLocalField ℓ _ K L _
    (algebraicExtensionValuativeRel ℚ_[ℓ] L)
    (algebraicExtensionNormedFieldTopology ℚ_[ℓ] L)
    (finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L)
    { algebra := L.algebra', toValuativeExtension := algebraicExtension_valuativeExtension ℚ_[ℓ] L }
    L.val η (continuous_to_algebraicExtension_field ℓ K L η hcont) hmem_OL

/-- **Continuous Unramified Character Period-Unit Trivialization**: for any finite extensions
$K, L / \mathbb{Q}_\ell$ inside $\overline{\mathbb{Q}}_\ell$ and any continuous character
$\eta : G_K \to L^\times$ that is unramified ($\eta|_{I_K} = 1$), there exist units $c_\eta \in
\mathbb{C}_\ell^\times$ and $v_\eta \in B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})^\times$ such
that $g(c_\eta) = \eta(g)^{-1} c_\eta$ and $g \cdot v_\eta = \iota_{B_{\mathrm{dR}}}(\eta(g)^{-1})
v_\eta$ for all $g \in G_{L \cdot K}$. -/
theorem exists_unramified_char_period_units (ℓ : ℕ) [hp : Fact ℓ.Prime]
    (K L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] K] [FiniteDimensional ℚ_[ℓ] L]
    (η : K.fixingSubgroup →* Lˣ)
    (hcont : Continuous (fun g : K.fixingSubgroup ↦ ((η g : L) : PadicAlgCl ℓ)))
    (hunr : ∀ g : K.fixingSubgroup, g.1 ∈ inertiaSubgroup ℚ_[ℓ] → η g = 1) :
    let PB := powerBoundedSubring ℂ_[ℓ]
    let _ : Field (BDeRham PB ℓ) := IsFractionRing.toField (BDeRhamPlus PB ℓ)
    ∃ (c_η : ℂ_[ℓ]ˣ) (v_η : (BDeRham PB ℓ)ˣ),
      (∀ g : (L ⊔ K).fixingSubgroup,
        padicComplexGalEquiv ℓ g.1 (c_η : ℂ_[ℓ]) =
          algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
            (((η ⟨g.1, IntermediateField.fixingSubgroup_antitone le_sup_right g.2⟩)⁻¹ : Lˣ) : L) *
            (c_η : ℂ_[ℓ])) ∧
      (∀ g : (L ⊔ K).fixingSubgroup,
        bDeRhamGalEquiv ℓ g.1 (v_η : BDeRham PB ℓ) =
          padicAlgClToBDeRham ℓ
            (((η ⟨g.1, IntermediateField.fixingSubgroup_antitone le_sup_right g.2⟩)⁻¹ : Lˣ) : L) *
            (v_η : BDeRham PB ℓ)) := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  obtain ⟨d, hd_pos, bL, A_K, hbL_ne, hAK_apply, hAK_cont, hAK_one⟩ :=
    exists_continuous_char_padicInt_matrix_rep ℓ K L η hcont
  let M₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := L ⊔ K
  have _ : FiniteDimensional ℚ_[ℓ] M₀ := IntermediateField.finiteDimensional_sup L K
  let incM₀K : M₀.fixingSubgroup →* K.fixingSubgroup :=
    Subgroup.inclusion (IntermediateField.fixingSubgroup_antitone le_sup_right)
  let mod1Hom : M₀.fixingSubgroup →* GL (Fin d) (ZMod ℓ) :=
    ((Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := ℓ))).comp A_K).comp incM₀K
  have hcont_zmod1 : Continuous (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [ContinuousAt, @nhds_discrete (ZMod ℓ), Filter.tendsto_pure]
    have hpos : (0 : ℝ) < (ℓ : ℝ) ^ (-(1 : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hpos) fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hmem : z - z₀ ∈ Ideal.span {(ℓ : ℤ_[ℓ])} := by
      simpa only [pow_one] using (PadicInt.norm_le_pow_iff_mem_span_pow (z - z₀) 1).mp hz.le
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub] at hmem
    exact sub_eq_zero.mp hmem
  have hmod1_open : IsOpen (mod1Hom.ker : Set M₀.fixingSubgroup) := by
    have heq_set : (mod1Hom.ker : Set M₀.fixingSubgroup) =
        (fun g : M₀.fixingSubgroup ↦ (mod1Hom g : Matrix (Fin d) (Fin d) (ZMod ℓ))) ⁻¹'
          {(1 : Matrix (Fin d) (Fin d) (ZMod ℓ))} := by
      ext g
      rw [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        Units.ext_iff]
      rfl
    rw [heq_set]
    refine (isOpen_discrete _).preimage ?_
    change Continuous (fun (g : M₀.fixingSubgroup) (i k : Fin d) ↦
      (mod1Hom g : Matrix (Fin d) (Fin d) (ZMod ℓ)) i k)
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro k
    exact hcont_zmod1.comp ((continuous_apply k).comp ((continuous_apply i).comp
      (hAK_cont.comp (continuous_inclusion
        (IntermediateField.fixingSubgroup_antitone le_sup_right)))))
  obtain ⟨M, _, _, hM₀M, hM_mod1⟩ :=
    exists_galois_intermediateField_le_open_subgroup ℓ M₀ mod1Hom.ker hmod1_open
  let U_ur := maximalUnramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ)
  let H_M : Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]) :=
    { carrier := (M.fixingSubgroup : Set Gal(PadicAlgCl ℓ/ℚ_[ℓ]))
      mul_mem' := M.fixingSubgroup.mul_mem'
      one_mem' := M.fixingSubgroup.one_mem'
      inv_mem' := M.fixingSubgroup.inv_mem' }
  have hHM_open : IsOpen (H_M : Set (Field.absoluteGaloisGroup ℚ_[ℓ])) := M.fixingSubgroup_isOpen
  have _ : Finite (Field.absoluteGaloisGroup ℚ_[ℓ] ⧸ H_M) :=
    Subgroup.quotient_finite_of_isOpen H_M hHM_open
  have _ : H_M.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  let N_Q : Subgroup Gal(U_ur/ℚ_[ℓ]) := H_M.map (restrictMaximalUnramifiedHom ℚ_[ℓ])
  have _ : N_Q.FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero
      (H_M.index_map_dvd (restrictMaximalUnramifiedHom_surjective ℚ_[ℓ]))⟩
  have _ : T2Space Gal(U_ur/ℚ_[ℓ]) := krullTopology_t2
  have hNQ_open : IsOpen (N_Q : Set Gal(U_ur/ℚ_[ℓ])) :=
    N_Q.isOpen_of_isClosed_of_finiteIndex
      (by
        rw [Subgroup.coe_map]
        exact ((H_M.isClosed_of_isOpen hHM_open).isCompact.image
          (continuous_restrictMaximalUnramifiedHom ℚ_[ℓ])).isClosed)
  have _ : N_Q.Normal :=
    ⟨fun γ hγ q ↦ by
      obtain ⟨x, rfl⟩ := restrictMaximalUnramifiedHom_surjective ℚ_[ℓ] q
      obtain ⟨m, hm, rfl⟩ := hγ
      exact ⟨x * m * x⁻¹, M.fixingSubgroup_normal.conj_mem m hm x, by
        rw [map_mul, map_mul, map_inv]⟩⟩
  have _ : Finite (Gal(U_ur/ℚ_[ℓ]) ⧸ N_Q) := Subgroup.quotient_finite_of_isOpen N_Q hNQ_open
  let φ_ur := maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ)
  let s : ℕ := orderOf (QuotientGroup.mk φ_ur : Gal(U_ur/ℚ_[ℓ]) ⧸ N_Q)
  have hs_pos : 1 ≤ s :=
    Nat.one_le_iff_ne_zero.mpr
      (orderOf_pos_iff.mpr (isOfFinOrder_of_finite
        (QuotientGroup.mk φ_ur : Gal(U_ur/ℚ_[ℓ]) ⧸ N_Q))).ne'
  have hφ_pow_mem : φ_ur ^ s ∈ N_Q := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_orderOf_eq_one]
  obtain ⟨σ_M_val, hσM_mem, hσM_ur⟩ := hφ_pow_mem
  let σ_M : M.fixingSubgroup := ⟨σ_M_val, hσM_mem⟩
  have hsurj_ur : ∀ g : M.fixingSubgroup,
      restrictMaximalUnramifiedHom ℚ_[ℓ] g.1 ∈
        (Subgroup.zpowers (φ_ur ^ s)).topologicalClosure := by
    intro g
    change restrictMaximalUnramifiedHom ℚ_[ℓ] g.1 ∈
      closure (Subgroup.zpowers (φ_ur ^ s) : Set Gal(U_ur/ℚ_[ℓ]))
    rw [mem_closure_iff]
    intro V hV hgV
    have hg_mem : restrictMaximalUnramifiedHom ℚ_[ℓ] g.1 ∈ V ∩ (N_Q : Set Gal(U_ur/ℚ_[ℓ])) :=
      ⟨hgV, ⟨g.1, g.2, rfl⟩⟩
    have hcl_all : restrictMaximalUnramifiedHom ℚ_[ℓ] g.1 ∈
        closure (Subgroup.zpowers φ_ur : Set Gal(U_ur/ℚ_[ℓ])) := by
      have htop : (Subgroup.zpowers φ_ur).topologicalClosure = ⊤ :=
        topologicalClosure_zpowers_maximalUnramifiedFrobenius
      change restrictMaximalUnramifiedHom ℚ_[ℓ] g.1 ∈ (Subgroup.zpowers φ_ur).topologicalClosure
      rw [htop]
      trivial
    obtain ⟨γ, ⟨hγV, hγN⟩, m, hγ_m⟩ :=
      mem_closure_iff.mp hcl_all (V ∩ (N_Q : Set Gal(U_ur/ℚ_[ℓ]))) (hV.inter hNQ_open) hg_mem
    have hq1 : (QuotientGroup.mk φ_ur : Gal(U_ur/ℚ_[ℓ]) ⧸ N_Q) ^ m = 1 := by
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff]
      dsimp only at hγ_m
      rw [hγ_m]
      exact hγN
    obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hq1
    refine ⟨γ, hγV, k, ?_⟩
    change (φ_ur ^ s) ^ k = γ
    rw [← zpow_natCast, ← _root_.zpow_mul, ← hk]
    exact hγ_m
  let incMK : M.fixingSubgroup →* K.fixingSubgroup :=
    Subgroup.inclusion (IntermediateField.fixingSubgroup_antitone (le_sup_right.trans hM₀M))
  let A_M : M.fixingSubgroup →* GL (Fin d) ℤ_[ℓ] := A_K.comp incMK
  have hAM_cont : Continuous (fun g : M.fixingSubgroup ↦
      (A_M g : Matrix (Fin d) (Fin d) ℤ_[ℓ])) :=
    hAK_cont.comp (continuous_inclusion
      (IntermediateField.fixingSubgroup_antitone (le_sup_right.trans hM₀M)))
  have hAM_inert : ∀ g : M.fixingSubgroup, g.1 ∈ inertiaSubgroup ℚ_[ℓ] → A_M g = 1 :=
    fun g hg ↦ by
      exact hAK_one (incMK g) (hunr (incMK g) hg)
  have hAM_mod : Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := ℓ)) (A_M σ_M) = 1 :=
    hM_mod1 ⟨σ_M.1, IntermediateField.fixingSubgroup_antitone hM₀M σ_M.2⟩ σ_M.2
  obtain ⟨X, Y, hXY, hX_gal⟩ :=
    exists_witt_frob_matrix_trivialization ℓ hs_pos M σ_M hσM_ur hsurj_ur A_M hAM_cont
      hAM_inert hAM_mod
  let v_col : Fin d → BDeRhamPlus PB ℓ := fun r ↦
    ∑ i : Fin d, X i r * padicAlgClToBDeRhamPlus ℓ (bL i : PadicAlgCl ℓ)
  have hv_col_gal : ∀ (r : Fin d) (g : Field.absoluteGaloisGroup ℚ_[ℓ])
      (hgM : g ∈ M.fixingSubgroup),
      bDeRhamPlusGalEquiv ℓ g (v_col r) =
        padicAlgClToBDeRhamPlus ℓ
          (((η ⟨g, IntermediateField.fixingSubgroup_antitone (le_sup_right.trans hM₀M) hgM⟩)⁻¹ :
            Lˣ) : L) * v_col r := fun r g hgM ↦ by
    dsimp only [v_col]
    rw [map_sum]
    have hstep_sum : (∑ i : Fin d, bDeRhamPlusGalEquiv ℓ g
          (X i r * padicAlgClToBDeRhamPlus ℓ (bL i : PadicAlgCl ℓ))) =
        ∑ i : Fin d, (∑ k : Fin d,
          padicToBDeRhamPlus ℓ
            (((A_M (⟨g, hgM⟩ : M.fixingSubgroup)⁻¹ : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i k : ℤ_[ℓ]) :
              ℚ_[ℓ]) * X k r) *
          padicAlgClToBDeRhamPlus ℓ (bL i : PadicAlgCl ℓ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, hX_gal ⟨g, hgM⟩ i r, bDeRhamPlusGalEquiv_padicAlgClToBDeRhamPlus]
      have hbi : AlgEquiv.toRingEquiv g (bL i : PadicAlgCl ℓ) =
          (bL i : PadicAlgCl ℓ) :=
        (IntermediateField.mem_fixingSubgroup_iff M g).mp hgM _
          (hM₀M ((le_sup_left : L ≤ M₀) (bL i).2))
      rw [hbi]
    rw [hstep_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin d,
        (∑ i : Fin d,
          padicToBDeRhamPlus ℓ
            (((A_M (⟨g, hgM⟩ : M.fixingSubgroup)⁻¹ : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i k : ℤ_[ℓ]) :
              ℚ_[ℓ]) * X k r *
          padicAlgClToBDeRhamPlus ℓ (bL i : PadicAlgCl ℓ)) =
        X k r * padicAlgClToBDeRhamPlus ℓ
          ((((η ⟨g, IntermediateField.fixingSubgroup_antitone (le_sup_right.trans hM₀M) hgM⟩)⁻¹ :
            Lˣ) : L) * bL k : PadicAlgCl ℓ) := fun k ↦ by
      have hg_inv_eq : incMK (⟨g, hgM⟩ : M.fixingSubgroup)⁻¹ =
          (⟨g, IntermediateField.fixingSubgroup_antitone (le_sup_right.trans hM₀M) hgM⟩ :
            K.fixingSubgroup)⁻¹ := rfl
      have hak := congrArg (padicAlgClToBDeRhamPlus ℓ)
        (hAK_apply (incMK (⟨g, hgM⟩ : M.fixingSubgroup)⁻¹) k)
      have hak_lhs : padicAlgClToBDeRhamPlus ℓ
            ((η (incMK (⟨g, hgM⟩ : M.fixingSubgroup)⁻¹) : L) * (bL k : PadicAlgCl ℓ)) =
          padicAlgClToBDeRhamPlus ℓ
            ((((η ⟨g, IntermediateField.fixingSubgroup_antitone (le_sup_right.trans hM₀M) hgM⟩)⁻¹ :
              Lˣ) : L) * (bL k : PadicAlgCl ℓ)) := by
        rw [hg_inv_eq, map_inv]
      rw [hak_lhs, map_sum] at hak
      have hcomm_sum : (∑ i : Fin d,
            padicToBDeRhamPlus ℓ
              (((A_M (⟨g, hgM⟩ : M.fixingSubgroup)⁻¹ : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i k : ℤ_[ℓ]) :
                ℚ_[ℓ]) * X k r *
            padicAlgClToBDeRhamPlus ℓ (bL i : PadicAlgCl ℓ)) =
          X k r * ∑ i : Fin d,
            padicAlgClToBDeRhamPlus ℓ
              (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
                (((A_K (incMK (⟨g, hgM⟩ : M.fixingSubgroup)⁻¹) : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i k :
                  ℤ_[ℓ]) : ℚ_[ℓ]) * (bL i : PadicAlgCl ℓ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hAM_eq : A_M (⟨g, hgM⟩ : M.fixingSubgroup)⁻¹ =
            A_K (incMK (⟨g, hgM⟩ : M.fixingSubgroup)⁻¹) := rfl
        rw [map_mul, (padicAlgClToBDeRhamPlus ℓ).commutes, hAM_eq]
        change padicToBDeRhamPlus ℓ _ * X k r * padicAlgClToBDeRhamPlus ℓ _ =
          X k r * (padicToBDeRhamPlus ℓ _ * padicAlgClToBDeRhamPlus ℓ _)
        ring
      rw [hcomm_sum, ← hak]
    rw [Finset.sum_congr rfl fun k _ ↦ hinner k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul]
    ring
  let i₀ : Fin d := ⟨0, hd_pos⟩
  have hbZ0_ne : (bL i₀ : PadicAlgCl ℓ) ≠ 0 := hbL_ne i₀
  have hex_unit : ∃ r : Fin d, IsUnit (v_col r) := by
    let θ := IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
    by_contra! hall
    have hθ0 : ∀ r : Fin d, θ (v_col r) = 0 := fun r ↦ by
      have hm : v_col r ∈ IsLocalRing.maximalIdeal (BDeRhamPlus PB ℓ) :=
        (IsLocalRing.mem_maximalIdeal _).mpr (hall r)
      rwa [← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ]),
        RingHom.mem_ker] at hm
    have hsum_id : ∑ r : Fin d, v_col r * Y r i₀ =
        padicAlgClToBDeRhamPlus ℓ (bL i₀ : PadicAlgCl ℓ) := by
      dsimp only [v_col]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hswap : (∑ x : Fin d, ∑ r : Fin d,
            X x r * padicAlgClToBDeRhamPlus ℓ (bL x : PadicAlgCl ℓ) * Y r i₀) =
          ∑ x : Fin d, (∑ r : Fin d, X x r * Y r i₀) *
            padicAlgClToBDeRhamPlus ℓ (bL x : PadicAlgCl ℓ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hswap]
      have hxy_entry : ∀ x : Fin d, (∑ r : Fin d, X x r * Y r i₀) =
          (1 : Matrix (Fin d) (Fin d) (BDeRhamPlus PB ℓ)) x i₀ := fun x ↦ by
        simpa only [Matrix.mul_apply] using congrFun (congrFun hXY x) i₀
      simp_rw [hxy_entry]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro x _ hx
        simp [hx]
      · exact fun hm ↦ absurd (Finset.mem_univ i₀) hm
    have hθ_rhs := congrArg θ hsum_id
    rw [map_sum, fontaineThetaDeRhamField_padicAlgClToBDeRhamPlus] at hθ_rhs
    have h0_lhs : (∑ r : Fin d, θ (v_col r * Y r i₀)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [map_mul, hθ0 r, zero_mul]
    rw [h0_lhs] at hθ_rhs
    exact hbZ0_ne ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).injective
      (hθ_rhs.symm.trans (map_zero _).symm))
  obtain ⟨r₀, hr₀⟩ := hex_unit
  exact exists_period_units_from_galois_open_subgroup ℓ K L M hM₀M η hr₀.unit fun g hgM ↦ by
    change bDeRhamPlusGalEquiv ℓ g (v_col r₀) = _
    exact hv_col_gal r₀ g hgM

end DescentAndUnramifiedPeriodUnits

/-! ### 4. Local Artin Reciprocity and Norm-to-Cyclotomic Inertia Decomposition -/

section LocalArtinReciprocity

/-- **Cyclotomic Evaluation on Local Integral Units**: for any finite local extension
$F / \mathbb{Q}_\ell$,
any valuation-one unit $u \in \mathcal{O}_F^\times$, any integer
weight $m \in \mathbb{Z}$, and any $\sigma \in G_F$ representing $\mathrm{Art}_F(u)$, one has
$\chi_{\mathrm{cyc}}(\sigma)^m = N_{F/\mathbb{Q}_\ell}(u)^{-m}$ in $\mathbb{Q}_\ell^\times$. -/
theorem cyclotomicCharacterPow_artinMap_unit (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra ℚ_[ℓ] F] [FiniteDimensional ℚ_[ℓ] F] [ValuativeExtension ℚ_[ℓ] F]
    (u : Fˣ) (hu : ValuativeRel.valuation F (u : F) = 1)
    (m : ℤ) (σ : Field.absoluteGaloisGroup F)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization F) = TauCeti.ClassFieldTheory.artinMap F u) :
    TauCeti.cyclotomicCharacterPow ℓ F ℚ_[ℓ] m σ = (Algebra.normUnits ℚ_[ℓ] u) ^ (-m) := by
  have h1 := TauCeti.ClassFieldTheory.localCyclotomicCharacter_artinMap_unit (p := ℓ) F u hu σ hσ
  have hpow := congrArg (· ^ m) h1
  rw [TauCeti.cyclotomicCharacterPow_apply]
  change (Units.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom
    (TauCeti.localCyclotomicCharacter ℓ F σ)) ^ m = _ at hpow
  rw [← map_zpow] at hpow
  have hnorm_eq : Units.map (Algebra.norm ℚ_[ℓ] : F →* ℚ_[ℓ]) u = Algebra.normUnits ℚ_[ℓ] u :=
    Units.ext (Algebra.coe_normUnits ℚ_[ℓ] u).symm
  rw [hnorm_eq, _root_.inv_zpow'] at hpow
  exact hpow

/-- **Product-of-Embeddings Formula for Local Cyclotomic Inertia Action**: for any finite extension
$F / \mathbb{Q}_\ell$, any integral unit $u \in \mathcal{O}_F^\times$, any $m \in \mathbb{Z}$, and
any $\sigma \in G_F$ representing $\mathrm{Art}_F(u)$, the product
$\prod_{\iota : F \to_{\mathrm{alg}}
\overline{\mathbb{Q}}_\ell} \iota(u)^{-m}$ coincides with $\chi_{\mathrm{cyc}}(\sigma)^m$. -/
theorem prod_embeddings_inv_eq_cyclotomic_artinMap_unit (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra ℚ_[ℓ] F] [FiniteDimensional ℚ_[ℓ] F] [ValuativeExtension ℚ_[ℓ] F]
    (u : Fˣ) (hu : ValuativeRel.valuation F (u : F) = 1)
    (m : ℤ) (σ : Field.absoluteGaloisGroup F)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization F) = TauCeti.ClassFieldTheory.artinMap F u) :
    (∏ ι : (F →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ), (ι (u : F)) ^ (-m)) =
      algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
        (TauCeti.cyclotomicCharacterPow ℓ F ℚ_[ℓ] m σ : ℚ_[ℓ]) := by
  have _ : Algebra.IsIntegral ℚ_[ℓ] F := Algebra.IsIntegral.of_finite ℚ_[ℓ] F
  have _ : Algebra.IsSeparable ℚ_[ℓ] F := Algebra.IsSeparable.of_integral ℚ_[ℓ] F
  rw [cyclotomicCharacterPow_artinMap_unit ℓ F u hu m σ hσ, Units.val_zpow_eq_zpow_val,
    Algebra.coe_normUnits, map_zpow₀, Algebra.norm_eq_prod_embeddings ℚ_[ℓ] (PadicAlgCl ℓ) (u : F),
    Finset.prod_zpow]

/-- **Local Reciprocity Unramified-by-Cyclotomic Decomposition**: if an abelian character
$\chi_{\mathrm{ab}} : G_F^{\mathrm{ab}} \to A^\times$ over a $\mathbb{Q}_\ell$-algebra $A$ evaluates
on $\mathrm{Art}_F(u)$ for every $u \in \mathcal{O}_F^\times$ (`u ∈ unitFiltration F 0`)
as $\iota_A(N_{F/\mathbb{Q}_\ell}(u)^{-m})$, then $\eta(\sigma) := \chi_{\mathrm{ab}}(\bar{\sigma})
\cdot \chi_{\mathrm{cyc}}(\sigma)^{-m}$ vanishes on all of $I_F$ (`inertiaSubgroup F`). -/
theorem unramified_twist_of_artinMap_norm_pow (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra ℚ_[ℓ] F] [FiniteDimensional ℚ_[ℓ] F] [ValuativeExtension ℚ_[ℓ] F]
    {A : Type*} [CommRing A] [Algebra ℚ_[ℓ] A] [Algebra ℤ_[ℓ] A] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] A]
    (χ_ab : Field.absoluteGaloisGroupAbelianization F →* Aˣ) (m : ℤ)
    (hunit : ∀ u ∈ TauCeti.unitFiltration F 0,
      (χ_ab (TauCeti.ClassFieldTheory.artinMap F u) : A) =
        algebraMap ℚ_[ℓ] A (((Algebra.normUnits ℚ_[ℓ] u) ^ (-m) : ℚ_[ℓ]ˣ) : ℚ_[ℓ])) :
    ∀ σ ∈ TauCeti.inertiaSubgroup F,
      χ_ab (σ : Field.absoluteGaloisGroupAbelianization F) *
        TauCeti.cyclotomicCharacterPow ℓ F A (-m) σ = 1 := by
  intro σ hσ_in
  have hmem_map : (σ : Field.absoluteGaloisGroupAbelianization F) ∈
      (TauCeti.unitFiltration F 0).map (TauCeti.ClassFieldTheory.artinMap F) := by
    rw [TauCeti.ClassFieldTheory.map_artinMap_unitFiltration_zero]
    exact ⟨σ, hσ_in, rfl⟩
  obtain ⟨u, hu0, hu_art⟩ := hmem_map
  have hu_val : ValuativeRel.valuation F (u : F) = 1 :=
    (TauCeti.mem_unitFiltration_zero u).mp hu0
  have hcyc_q := cyclotomicCharacterPow_artinMap_unit ℓ F u hu_val (-m) σ hu_art.symm
  rw [neg_neg] at hcyc_q
  apply Units.ext
  rw [Units.val_mul, Units.val_one, ← hu_art, hunit u hu0]
  have hcyc_A : (TauCeti.cyclotomicCharacterPow ℓ F A (-m) σ : A) =
      algebraMap ℚ_[ℓ] A (TauCeti.cyclotomicCharacterPow ℓ F ℚ_[ℓ] (-m) σ : ℚ_[ℓ]) := by
    rw [TauCeti.cyclotomicCharacterPow_apply, TauCeti.cyclotomicCharacterPow_apply,
      Units.coe_map, Units.coe_map]
    exact IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] A _
  rw [hcyc_A, hcyc_q, ← map_mul, ← Units.val_mul, _root_.zpow_neg, inv_mul_cancel, Units.val_one,
    map_one]

end LocalArtinReciprocity


end GaloisRepresentation
end PaperLib
