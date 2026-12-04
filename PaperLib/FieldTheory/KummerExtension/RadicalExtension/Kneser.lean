module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.FieldTheory.KummerExtension.RadicalExtension.CyclicCriterion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Relrank
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Kummer.Degree

/-!
# Kneser's Theorem on Degrees of Radical Extensions

This module formalizes **Kneser's theorem (1975)** on the degree of radical field extensions
`K(G) / K`, where `Kbar / K` is a field extension and `G ≤ Kbarˣ` is a subgroup of units of
finite exponent modulo `Kˣ` (or finite relative index `[G Kˣ : Kˣ]`) coprime to the
exponential characteristic `ringExpChar K`. General upper bounds and the cyclic-quotient
irreducibility criterion live in
`PaperLib.FieldTheory.KummerExtension.RadicalExtension.CyclicCriterion`.

## Main declarations

* `PaperLib.IntermediateField.finrank_adjoin_radical_eq_of_kneser_of_natCast_ne_zero`:
  characteristic-free formulation of Kneser's theorem assuming `(n : K) ≠ 0` (covering both
  `char K = 0` for all `n > 0` and `char K = p` for `p ∤ n`).
* `PaperLib.IntermediateField.finrank_adjoin_radical_eq_of_kneser`: **Kneser's theorem**, proving
  `[K(G) : K] = [G Kˣ : Kˣ]` when `Gⁿ ≤ Kˣ` for some `n > 0` coprime to `ringExpChar K` and
  Kneser's odd-prime and fourth-root conditions hold.
* `PaperLib.IntermediateField.finrank_adjoin_radical_eq_of_kneser_of_isFiniteRelIndex`: direct
  relative-index formulation assuming `[G Kˣ : Kˣ] < ∞` and `(ringExpChar K).Coprime [G Kˣ : Kˣ]`.

## Source correspondence

* M. Kneser, *Lineare Abhängigkeit von Wurzeln*, Acta Arithmetica 26 (1975), 307–308.
-/

public section

open Polynomial Module
open scoped IntermediateField

namespace PaperLib

namespace IntermediateField

section KneserMain

private lemma hasEnoughRootsOfUnity_of_isPrimitiveRoot {F : Type*} [Field F] {p : ℕ}
    (hp : p.Prime) {ζ : Fˣ} (hζ : IsPrimitiveRoot (ζ : F) p) : HasEnoughRootsOfUnity F p := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hζ' : IsPrimitiveRoot ζ p :=
    IsPrimitiveRoot.of_map_of_injective (f := Units.coeHom F) hζ Units.val_injective
  refine HasEnoughRootsOfUnity.of_card_le ?_
  let : Fintype (rootsOfUnity p F) := Fintype.ofFinite _
  let f : Fin p → rootsOfUnity p F := fun i ↦
    ⟨ζ ^ (i : ℕ), (mem_rootsOfUnity p _).2 (by rw [← pow_mul, mul_comm, pow_mul, hζ'.pow_eq_one,
      one_pow])⟩
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (hζ'.pow_inj i.2 j.2 (Subtype.ext_iff.1 hij))
  rw [Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective f hinj

private lemma finrank_adjoin_radical_of_hasEnoughRootsOfUnity
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (G : Subgroup Ωˣ) {p : ℕ} (hp : p.Prime)
    [HasEnoughRootsOfUnity F p]
    (hpow : ∀ g ∈ G, g ^ p ∈ (Units.map (algebraMap F Ω : F →* Ω)).range)
    [(Units.map (algebraMap F Ω : F →* Ω)).range.IsFiniteRelIndex
      (G ⊔ (Units.map (algebraMap F Ω : F →* Ω)).range)] :
    Module.finrank F (IntermediateField.adjoin F (Units.val '' (G : Set Ωˣ))) =
      (Units.map (algebraMap F Ω : F →* Ω)).range.relIndex
        (G ⊔ (Units.map (algebraMap F Ω : F →* Ω)).range) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let φ : Fˣ →* Ωˣ := Units.map (algebraMap F Ω : F →* Ω)
  have hφ_inj : Function.Injective φ := Units.map_injective (algebraMap F Ω).injective
  let eφ : Fˣ ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have heφ_apply : ∀ y : φ.range, φ (eφ.symm y) = y.1 :=
    fun y ↦ congrArg Subtype.val (eφ.apply_symm_apply y)
  have heφ_val : ∀ x : Fˣ, (eφ x : Ωˣ) = φ x := fun _ ↦ rfl
  let Δ : Subgroup Fˣ := (G.map (powMonoidHom p)).comap φ
  have hroots : ∀ a ∈ Δ, ∃ x : Ω, x ^ p = algebraMap F Ω (a : F) := by
    rintro a ⟨g, hg, hgp⟩
    exact ⟨(g : Ω), by simpa [φ] using congrArg (fun u : Ωˣ ↦ (u : Ω)) hgp⟩
  have hkummer_eq : TauCeti.kummerField Ω p Δ =
      IntermediateField.adjoin F (Units.val '' (G : Set Ωˣ)) := by
    rw [TauCeti.kummerField_def]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨a, ⟨g, hg, hgp⟩, hx⟩
      have hxp : x ^ p = (g : Ω) ^ p :=
        hx.trans (congrArg (fun u : Ωˣ ↦ (u : Ω)) hgp).symm
      obtain ⟨c, hc⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := F) hxp
      rw [hc]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin F _ ⟨g, hg, rfl⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨a, ha⟩ := hpow g hg
      exact IntermediateField.subset_adjoin F _
        ⟨a, ⟨g, hg, ha.symm⟩, by simpa [φ] using (congrArg (fun u : Ωˣ ↦ (u : Ω)) ha).symm⟩
  let P_F : Subgroup Fˣ := (powMonoidHom p : Fˣ →* Fˣ).range
  let ψ : G →* Δ ⧸ P_F.subgroupOf Δ :=
    { toFun := fun g ↦ QuotientGroup.mk ⟨eφ.symm ⟨(g : Ωˣ) ^ p, hpow g g.2⟩, by
        change φ (eφ.symm ⟨(g : Ωˣ) ^ p, hpow g g.2⟩) ∈ G.map (powMonoidHom p)
        rw [heφ_apply]
        exact ⟨g, g.2, rfl⟩⟩
      map_one' := by
        refine QuotientGroup.eq.2 ?_
        have h1 : eφ.symm ⟨((1 : G) : Ωˣ) ^ p, hpow 1 G.one_mem⟩ = 1 :=
          eφ.injective (Subtype.ext (by rw [heφ_val, heφ_apply]; simp))
        change (eφ.symm ⟨((1 : G) : Ωˣ) ^ p, _⟩)⁻¹ * 1 ∈ P_F
        rw [h1, inv_one, mul_one]
        exact P_F.one_mem
      map_mul' := fun g₁ g₂ ↦ by
        refine QuotientGroup.eq.2 ?_
        have hmul : eφ.symm ⟨((g₁ * g₂ : G) : Ωˣ) ^ p, hpow _ (G.mul_mem g₁.2 g₂.2)⟩ =
            eφ.symm ⟨(g₁ : Ωˣ) ^ p, hpow g₁ g₁.2⟩ * eφ.symm ⟨(g₂ : Ωˣ) ^ p, hpow g₂ g₂.2⟩ := by
          apply eφ.injective
          apply Subtype.ext
          change φ (eφ.symm _) = φ (eφ.symm _ * eφ.symm _)
          rw [map_mul, heφ_apply, heφ_apply, heφ_apply]
          simp [mul_pow]
        change (eφ.symm ⟨((g₁ * g₂ : G) : Ωˣ) ^ p, _⟩)⁻¹ *
          (eφ.symm ⟨(g₁ : Ωˣ) ^ p, _⟩ * eφ.symm ⟨(g₂ : Ωˣ) ^ p, _⟩) ∈ P_F
        rw [hmul, inv_mul_cancel]
        exact P_F.one_mem }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨a, g, hg, hgp⟩
    refine ⟨⟨g, hg⟩, QuotientGroup.eq.2 ?_⟩
    have ha_eq : eφ.symm ⟨(g : Ωˣ) ^ p, hpow g hg⟩ = a :=
      eφ.injective (Subtype.ext (by rw [heφ_val, heφ_apply]; exact hgp))
    change (eφ.symm ⟨(g : Ωˣ) ^ p, _⟩)⁻¹ * a ∈ P_F
    rw [ha_eq, inv_mul_cancel]
    exact P_F.one_mem
  have hker : ψ.ker = (G ⊓ φ.range).subgroupOf G := by
    ext g
    rw [MonoidHom.mem_ker]
    change (QuotientGroup.mk ⟨eφ.symm ⟨(g : Ωˣ) ^ p, hpow g g.2⟩, _⟩ :
      Δ ⧸ P_F.subgroupOf Δ) = 1 ↔ g ∈ (G ⊓ φ.range).subgroupOf G
    rw [QuotientGroup.eq_one_iff]
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, g.2, true_and]
    constructor
    · rintro ⟨c, hc⟩
      have hcp : (φ c) ^ p = (g : Ωˣ) ^ p := by
        have h1 := congrArg (fun x : Fˣ ↦ φ x) hc
        rw [powMonoidHom_apply, map_pow, heφ_apply] at h1
        exact h1
      have hgp_val : ((g : Ωˣ) : Ω) ^ p = (algebraMap F Ω (c : F)) ^ p := by
        simpa [φ] using (congrArg (fun u : Ωˣ ↦ (u : Ω)) hcp).symm
      obtain ⟨z, hz⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := F) hgp_val
      refine ⟨z * c, Units.ext ?_⟩
      simpa [φ, map_mul] using hz.symm
    · rintro ⟨c, hc⟩
      refine ⟨c, eφ.injective (Subtype.ext ?_)⟩
      change φ (c ^ p) = φ (eφ.symm ⟨(g : Ωˣ) ^ p, hpow g g.2⟩)
      rw [map_pow, heφ_apply, hc]
  have hidx_eq : P_F.relIndex Δ = φ.range.relIndex (G ⊔ φ.range) := by
    rw [relIndex_sup_eq_relIndex_inf]
    exact card_eq_relIndex_of_surjective G (G ⊓ φ.range) ψ hsurj hker
  have hfin_Δ : P_F.IsFiniteRelIndex Δ := by
    have hpos : 0 < P_F.relIndex Δ := by rw [hidx_eq]; exact Subgroup.relIndex_pos
    exact ⟨hpos.ne'⟩
  rw [← hkummer_eq, TauCeti.finrank_kummerField hroots, hidx_eq]

private lemma finrank_adjoin_isPrimitiveRoot_lt {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {p : ℕ} (hp : p.Prime) {ζ : Ω} (hζ : IsPrimitiveRoot ζ p) :
    Module.finrank F F⟮ζ⟯ < p := by
  let Q : F[X] := ∑ i ∈ Finset.range p, X ^ i
  have hdegQ : Q.natDegree ≤ p - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range p) (fun i ↦ (X : F[X]) ^ i) ?_
    intro i hi
    rw [Finset.mem_range] at hi
    exact (natDegree_X_pow_le i).trans (by omega)
  have hcoeffQ : Q.coeff (p - 1) = 1 := by
    rw [← Polynomial.lcoeff_apply, show Q = ∑ i ∈ Finset.range p, (X : F[X]) ^ i from rfl,
      map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    rw [Finset.sum_ite_eq]
    simp [hp.pos]
  have hmonQ : Q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one (p - 1) hdegQ hcoeffQ
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.one_lt)
  have hrootQ : Polynomial.aeval ζ Q = 0 := by
    apply mul_right_cancel₀ hζ1
    rw [zero_mul]
    simp only [Q, map_sum, map_pow, aeval_X]
    rw [geom_sum_mul ζ p, hζ.pow_eq_one, sub_self]
  have hint : IsIntegral F ζ := ⟨Q, hmonQ, hrootQ⟩
  rw [IntermediateField.adjoin.finrank hint]
  calc (minpoly F ζ).natDegree
      ≤ Q.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd F ζ hrootQ) hmonQ.ne_zero
    _ ≤ p - 1 := hdegQ
    _ < p := Nat.sub_lt hp.pos Nat.one_pos

private lemma finrank_adjoin_radical_of_forall_pow_mem
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (F : IntermediateField K Kbar) (G : Subgroup Kbarˣ) {p : ℕ} (hp : p.Prime) (hpK : (p : K) ≠ 0)
    (hpow : ∀ g ∈ G, g ^ p ∈ (Units.map (algebraMap F Kbar : F →* Kbar)).range)
    [(Units.map (algebraMap F Kbar : F →* Kbar)).range.IsFiniteRelIndex
      (G ⊔ (Units.map (algebraMap F Kbar : F →* Kbar)).range)]
    (hdeg : ∀ g ∈ G, Module.finrank F F⟮(g : Kbar)⟯ = 1 ∨ Module.finrank F F⟮(g : Kbar)⟯ = p) :
    F.relfinrank (F ⊔ IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))) =
      (Units.map (algebraMap F Kbar : F →* Kbar)).range.relIndex
        (G ⊔ (Units.map (algebraMap F Kbar : F →* Kbar)).range) := by
  let Funits := (Units.map (algebraMap F Kbar : F →* Kbar)).range
  rw [relfinrank_sup_adjoin_eq_finrank]
  by_cases hζ_ex : ∃ ζ : Fˣ, IsPrimitiveRoot (ζ : F) p
  · obtain ⟨ζ, hζ⟩ := hζ_ex
    let : HasEnoughRootsOfUnity F p := hasEnoughRootsOfUnity_of_isPrimitiveRoot hp hζ
    exact finrank_adjoin_radical_of_hasEnoughRootsOfUnity G hp hpow
  · let Ω := AlgebraicClosure Kbar
    have hpF : (p : F) ≠ 0 := by
      rw [← map_natCast (algebraMap K F) p]
      exact (_root_.map_ne_zero (algebraMap K F)).2 hpK
    have hpΩ : (p : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap F Ω) p]
      exact (_root_.map_ne_zero (algebraMap F Ω)).2 hpF
    let : NeZero (p : Ω) := ⟨hpΩ⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω p
    let Eζ : IntermediateField F Ω := F⟮ζ⟯
    let φΩ : Kbarˣ →* Ωˣ := Units.map (algebraMap Kbar Ω : Kbar →* Ω)
    have hφΩ_inj : Function.Injective φΩ := Units.map_injective (algebraMap Kbar Ω).injective
    let GΩ : Subgroup Ωˣ := G.map φΩ
    let FunitsΩ : Subgroup Ωˣ := (Units.map (algebraMap F Ω : F →* Ω)).range
    let Eζunits : Subgroup Ωˣ := (Units.map (algebraMap Eζ Ω : Eζ →* Ω)).range
    have hFunitsΩ_eq : FunitsΩ = Funits.map φΩ := by
      ext u
      simp only [FunitsΩ, Funits, φΩ, Subgroup.mem_map, MonoidHom.mem_range, Units.ext_iff,
        Units.coe_map, MonoidHom.coe_ofClass]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨Units.map (algebraMap F Kbar : F →* Kbar) c, ⟨c, rfl⟩, ?_⟩
        simpa only [Units.coe_map, MonoidHom.coe_ofClass,
          ← IsScalarTower.algebraMap_apply F Kbar Ω] using hc
      · rintro ⟨w, ⟨c, hwc⟩, hc⟩
        exact ⟨c, by rw [IsScalarTower.algebraMap_apply F Kbar Ω, hwc, hc]⟩
    have hidx_Ω : FunitsΩ.relIndex (GΩ ⊔ FunitsΩ) = Funits.relIndex (G ⊔ Funits) := by
      rw [hFunitsΩ_eq, ← Subgroup.map_sup]
      let e : (G ⊔ Funits : Subgroup Kbarˣ) ≃* ((G ⊔ Funits).map φΩ : Subgroup Ωˣ) :=
        (G ⊔ Funits).equivMapOfInjective φΩ hφΩ_inj
      have hsub : ((Funits.subgroupOf (G ⊔ Funits)).map e.toMonoidHom) =
          (Funits.map φΩ).subgroupOf ((G ⊔ Funits).map φΩ) := by
        ext ⟨y, hy⟩
        simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
          Subtype.ext_iff, Subgroup.coe_equivMapOfInjective_apply, e]
        constructor
        · rintro ⟨x, hx, hxy⟩
          exact ⟨x, hx, hxy⟩
        · rintro ⟨u, hu, huy⟩
          exact ⟨⟨u, Subgroup.mem_sup_right hu⟩, hu, huy⟩
      have q_eq := QuotientGroup.congr (Funits.subgroupOf (G ⊔ Funits))
        ((Funits.map φΩ).subgroupOf ((G ⊔ Funits).map φΩ)) e hsub
      exact (Nat.card_congr q_eq.toEquiv).symm
    have hfin_FΩ : FunitsΩ.IsFiniteRelIndex (GΩ ⊔ FunitsΩ) := by
      have hpos : 0 < FunitsΩ.relIndex (GΩ ⊔ FunitsΩ) := by
        rw [hidx_Ω]; exact Subgroup.relIndex_pos
      exact ⟨hpos.ne'⟩
    have hFEζ_units : FunitsΩ ≤ Eζunits := by
      intro u hu
      rw [mem_unitsRange_iff] at hu ⊢
      obtain ⟨c, hc⟩ := hu
      exact ⟨algebraMap F Eζ c, hc⟩
    have hfin_EζΩ : Eζunits.IsFiniteRelIndex (GΩ ⊔ Eζunits) :=
      isFiniteRelIndex_sup_of_le_right GΩ FunitsΩ Eζunits hFEζ_units
    have hpow_Eζ : ∀ g' ∈ GΩ, g' ^ p ∈ Eζunits := by
      rintro _ ⟨g, hg, rfl⟩
      rw [← map_pow]
      exact hFEζ_units (hFunitsΩ_eq ▸ ⟨g ^ p, hpow g hg, rfl⟩)
    let ζE : Eζˣ := Units.mk0 ⟨ζ, IntermediateField.mem_adjoin_simple_self F _⟩
      (fun h ↦ hζ.ne_zero hp.ne_zero (Subtype.ext_iff.1 h))
    have hζE : IsPrimitiveRoot (ζE : Eζ) p :=
      IsPrimitiveRoot.of_map_of_injective (by simpa [ζE] using hζ) Eζ.val.injective
    let : HasEnoughRootsOfUnity Eζ p := hasEnoughRootsOfUnity_of_isPrimitiveRoot hp hζE
    have hEζ_deg : Module.finrank Eζ (IntermediateField.adjoin Eζ (Units.val '' (GΩ : Set Ωˣ))) =
        Eζunits.relIndex (GΩ ⊔ Eζunits) :=
      finrank_adjoin_radical_of_hasEnoughRootsOfUnity GΩ hp hpow_Eζ
    have hEζ_lt : Module.finrank F Eζ < p := finrank_adjoin_isPrimitiveRoot_lt hp hζ
    have hint_ζF : IsIntegral F ζ :=
      ⟨X ^ p - 1, monic_X_pow_sub_C 1 hp.ne_zero, by
        rw [← Polynomial.aeval_def, map_sub, map_pow, map_one, aeval_X, hζ.pow_eq_one, sub_self]⟩
    have hfin_Eζ : FiniteDimensional F Eζ := IntermediateField.adjoin.finiteDimensional hint_ζF
    have hinf_eq : GΩ ⊓ Eζunits = GΩ ⊓ FunitsΩ := by
      apply le_antisymm
      · rintro _ ⟨⟨g, hg, rfl⟩, hgE⟩
        refine ⟨⟨g, hg, rfl⟩, ?_⟩
        change φΩ g ∈ Eζunits at hgE
        change φΩ g ∈ FunitsΩ
        rw [mem_unitsRange_iff] at hgE ⊢
        obtain ⟨⟨x, hx⟩, hgx⟩ := hgE
        have hgx' : x = algebraMap Kbar Ω (g : Kbar) := by simpa [φΩ] using hgx
        have hmem_Eζ : algebraMap Kbar Ω (g : Kbar) ∈ Eζ := hgx' ▸ hx
        have hle_Eζ : F⟮algebraMap Kbar Ω (g : Kbar)⟯ ≤ Eζ :=
          IntermediateField.adjoin_simple_le_iff.2 hmem_Eζ
        have hdvd_Eζ :
            Module.finrank F F⟮algebraMap Kbar Ω (g : Kbar)⟯ ≤ Module.finrank F Eζ :=
          Nat.le_of_dvd Module.finrank_pos
            (dvd_of_mul_right_eq _ (IntermediateField.finrank_bot_mul_relfinrank hle_Eζ))
        have heq_deg : Module.finrank F F⟮algebraMap Kbar Ω (g : Kbar)⟯ =
            Module.finrank F F⟮(g : Kbar)⟯ := by
          have hmap : (F⟮(g : Kbar)⟯).map (IsScalarTower.toAlgHom F Kbar Ω) =
              F⟮algebraMap Kbar Ω (g : Kbar)⟯ := by
            have h := IntermediateField.adjoin_map (F := F) {(g : Kbar)}
              (IsScalarTower.toAlgHom F Kbar Ω)
            simpa [Set.image_singleton] using h
          let e_g : F⟮(g : Kbar)⟯ ≃ₐ[F] F⟮algebraMap Kbar Ω (g : Kbar)⟯ :=
            ((F⟮(g : Kbar)⟯).equivMap (IsScalarTower.toAlgHom F Kbar Ω)).trans
              (IntermediateField.equivOfEq hmap)
          exact e_g.toLinearEquiv.finrank_eq.symm
        have hdeg1 : Module.finrank F F⟮algebraMap Kbar Ω (g : Kbar)⟯ = 1 := by
          rcases hdeg g hg with h1' | hp'
          · exact heq_deg.trans h1'
          · exfalso; omega
        have hmem_F : algebraMap Kbar Ω (g : Kbar) ∈ (⊥ : IntermediateField F Ω) := by
          rw [← IntermediateField.adjoin_simple_eq_bot_iff]
          exact IntermediateField.finrank_eq_one_iff.1 hdeg1
        obtain ⟨c, hc⟩ := hmem_F
        exact ⟨c, by simpa [φΩ] using hc⟩
      · exact inf_le_inf_left GΩ hFEζ_units
    have hEζ_idx : Eζunits.relIndex (GΩ ⊔ Eζunits) = Funits.relIndex (G ⊔ Funits) := by
      rw [relIndex_sup_eq_relIndex_inf, hinf_eq, ← relIndex_sup_eq_relIndex_inf, hidx_Ω]
    let M : IntermediateField F Ω := IntermediateField.adjoin F (Units.val '' (GΩ : Set Ωˣ))
    have eM : IntermediateField.adjoin F (Units.val '' (G : Set Kbarˣ)) ≃ₐ[F] M := by
      have himg : (IsScalarTower.toAlgHom F Kbar Ω) '' (Units.val '' (G : Set Kbarˣ)) =
          Units.val '' (GΩ : Set Ωˣ) := by
        ext y
        simp only [Set.mem_image, IsScalarTower.coe_toAlgHom']
        constructor
        · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
          exact ⟨φΩ g, ⟨g, hg, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
          exact ⟨(g : Kbar), ⟨g, hg, rfl⟩, rfl⟩
      have hmap : (IntermediateField.adjoin F (Units.val '' (G : Set Kbarˣ))).map
          (IsScalarTower.toAlgHom F Kbar Ω) = M := by
        rw [IntermediateField.adjoin_map, himg]
      exact ((IntermediateField.adjoin F (Units.val '' (G : Set Kbarˣ))).equivMap
        (IsScalarTower.toAlgHom F Kbar Ω)).trans (IntermediateField.equivOfEq hmap)
    have hfd_FG : FiniteDimensional F (IntermediateField.adjoin F (Units.val '' (G : Set Kbarˣ))) :=
      finiteDimensional_adjoin_radical (K := F) G
    have hfd_M : FiniteDimensional F M := Module.Finite.equiv eM.toLinearEquiv
    have hM_le : Module.finrank F M ≤ Funits.relIndex (G ⊔ Funits) := by
      rw [← eM.toLinearEquiv.finrank_eq]
      exact finrank_adjoin_radical_le (K := F) G
    have hEζ_sup : Eζ.relfinrank (Eζ ⊔ M) = Funits.relIndex (G ⊔ Funits) := by
      rw [← hEζ_idx, ← hEζ_deg, ← relfinrank_sup_adjoin_eq_finrank]
    have hM_sup : M.relfinrank (Eζ ⊔ M) ≤ Module.finrank F Eζ := by
      have hrel_M : M.relfinrank (Eζ ⊔ M) = Module.finrank M M⟮ζ⟯ := by
        rw [sup_comm]
        exact relfinrank_sup_adjoin_eq_finrank M {ζ}
      have hint_M : IsIntegral M ζ := IsIntegral.tower_top hint_ζF
      rw [hrel_M, IntermediateField.adjoin.finrank hint_M, IntermediateField.adjoin.finrank hint_ζF]
      have hdvd : minpoly M ζ ∣ (minpoly F ζ).map (algebraMap F M) := by
        apply minpoly.dvd
        rw [aeval_map_algebraMap, minpoly.aeval]
      have hne : ((minpoly F ζ).map (algebraMap F M)) ≠ 0 :=
        ((minpoly.monic hint_ζF).map (algebraMap F M)).ne_zero
      calc (minpoly M ζ).natDegree
          ≤ ((minpoly F ζ).map (algebraMap F M)).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd hne
        _ = (minpoly F ζ).natDegree := Polynomial.natDegree_map _
    have hprod : Module.finrank F M * M.relfinrank (Eζ ⊔ M) =
        Eζ.relfinrank (Eζ ⊔ M) * Module.finrank F Eζ := by
      rw [IntermediateField.finrank_bot_mul_relfinrank (le_sup_right : M ≤ Eζ ⊔ M),
        mul_comm, ← IntermediateField.finrank_bot_mul_relfinrank (le_sup_left : Eζ ≤ Eζ ⊔ M)]
    have hpos_Eζ : 0 < Module.finrank F Eζ := Module.finrank_pos
    have hM_eq_Eζ : Module.finrank F M = Eζ.relfinrank (Eζ ⊔ M) := by
      by_contra hne
      have hlt : Module.finrank F M < Eζ.relfinrank (Eζ ⊔ M) :=
        lt_of_le_of_ne (hEζ_sup ▸ hM_le) hne
      have hmul : Module.finrank F M * M.relfinrank (Eζ ⊔ M) <
          Eζ.relfinrank (Eζ ⊔ M) * Module.finrank F Eζ :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hM_sup) (Nat.mul_lt_mul_of_pos_right hlt hpos_Eζ)
      omega
    rw [eM.toLinearEquiv.finrank_eq, hM_eq_Eζ, hEζ_sup]

private lemma finrank_pow_le_of_cyclic_witness
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (F : IntermediateField K Kbar) {p r₀ : ℕ} (hp : p.Prime) (hr₀ : 1 ≤ r₀)
    (H₁ : Subgroup Kbarˣ) [FiniteDimensional K F]
    {x g : Kbarˣ} {b : Kˣ}
    (hb : Units.map (algebraMap K Kbar : K →* Kbar) b = x ^ (p ^ r₀))
    (hF_eq : F = IntermediateField.adjoin K (Units.val '' (H₁ : Set Kbarˣ)) ⊔
      IntermediateField.adjoin K {((x ^ p : Kbarˣ) : Kbar)})
    (hx_mem : (x : Kbar) ∈ (IntermediateField.adjoin K
      (Units.val '' (H₁ : Set Kbarˣ)))⟮(g : Kbar)⟯)
    (hint_g : IsIntegral F (g : Kbar))
    (hirr : Irreducible ((X : (IntermediateField.adjoin K
      (Units.val '' (H₁ : Set Kbarˣ)))[X]) ^ (p ^ r₀) - C (algebraMap K _ (b : K)))) :
    p ^ r₀ ≤ p ^ (r₀ - 1) * Module.finrank F F⟮(g : Kbar)⟯ := by
  let E₁ := IntermediateField.adjoin K (Units.val '' (H₁ : Set Kbarˣ))
  have hE₁F : E₁ ≤ F := hF_eq ▸ le_sup_left
  have hpos_E₁F : 0 < E₁.relfinrank F := by
    have hmul := IntermediateField.finrank_bot_mul_relfinrank hE₁F
    exact Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hmul
      exact Module.finrank_pos.ne' hmul.symm
  have hroot_x : Polynomial.aeval (x : Kbar)
      ((X : E₁[X]) ^ (p ^ r₀) - C (algebraMap K E₁ (b : K))) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    have hb' : algebraMap E₁ Kbar (algebraMap K E₁ (b : K)) = (x : Kbar) ^ (p ^ r₀) := by
      have h1' := congrArg (fun u : Kbarˣ ↦ (u : Kbar)) hb
      simpa only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val,
        ← IsScalarTower.algebraMap_apply K E₁ Kbar] using h1'
    rw [hb', sub_self]
  have hint_x : IsIntegral E₁ (x : Kbar) :=
    ⟨_, monic_X_pow_sub_C _ (pow_ne_zero r₀ hp.ne_zero), hroot_x⟩
  have hmin_x : minpoly E₁ (x : Kbar) =
      (X : E₁[X]) ^ (p ^ r₀) - C (algebraMap K E₁ (b : K)) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot_x
      (monic_X_pow_sub_C _ (pow_ne_zero r₀ hp.ne_zero))).symm
  have hdeg_x : Module.finrank E₁ E₁⟮(x : Kbar)⟯ = p ^ r₀ := by
    rw [IntermediateField.adjoin.finrank hint_x, hmin_x, natDegree_X_pow_sub_C]
  have hdeg_F : E₁.relfinrank F ≤ p ^ (r₀ - 1) := by
    rw [hF_eq, relfinrank_sup_adjoin_eq_finrank]
    have hroot_xp : Polynomial.aeval ((x ^ p : Kbarˣ) : Kbar)
        ((X : E₁[X]) ^ (p ^ (r₀ - 1)) - C (algebraMap K E₁ (b : K))) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C]
      have hb' : algebraMap E₁ Kbar (algebraMap K E₁ (b : K)) =
          ((x ^ p : Kbarˣ) : Kbar) ^ (p ^ (r₀ - 1)) := by
        have h1' := congrArg (fun u : Kbarˣ ↦ (u : Kbar)) hb
        simpa only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val, ← pow_mul,
          ← pow_succ', Nat.sub_add_cancel hr₀, ← IsScalarTower.algebraMap_apply K E₁ Kbar] using h1'
      rw [hb', sub_self]
    have hmon_xp : ((X : E₁[X]) ^ (p ^ (r₀ - 1)) - C (algebraMap K E₁ (b : K))).Monic :=
      monic_X_pow_sub_C _ (pow_ne_zero (r₀ - 1) hp.ne_zero)
    have hint_xp : IsIntegral E₁ ((x ^ p : Kbarˣ) : Kbar) := ⟨_, hmon_xp, hroot_xp⟩
    rw [IntermediateField.adjoin.finrank hint_xp]
    calc (minpoly E₁ ((x ^ p : Kbarˣ) : Kbar)).natDegree
        ≤ ((X : E₁[X]) ^ (p ^ (r₀ - 1)) - C (algebraMap K E₁ (b : K))).natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd E₁ _ hroot_xp) hmon_xp.ne_zero
      _ = p ^ (r₀ - 1) := natDegree_X_pow_sub_C _
  let Lx : IntermediateField K Kbar := E₁ ⊔ K⟮(x : Kbar)⟯
  let Lg : IntermediateField K Kbar := F ⊔ K⟮(g : Kbar)⟯
  have hLx_le_Lg : Lx ≤ Lg := by
    refine sup_le (hE₁F.trans le_sup_left) (IntermediateField.adjoin_simple_le_iff.2 ?_)
    have hx_sup : (x : Kbar) ∈ E₁ ⊔ K⟮(g : Kbar)⟯ := by
      rw [← IntermediateField.restrictScalars_adjoin_eq_sup]
      exact hx_mem
    exact sup_le_sup_right hE₁F _ hx_sup
  have hfd_Fg : FiniteDimensional F F⟮(g : Kbar)⟯ :=
    IntermediateField.adjoin.finiteDimensional hint_g
  have hrel_Lx : E₁.relfinrank Lx = p ^ r₀ := by
    rw [relfinrank_sup_adjoin_eq_finrank, hdeg_x]
  have hrel_Lg : F.relfinrank Lg = Module.finrank F F⟮(g : Kbar)⟯ :=
    relfinrank_sup_adjoin_eq_finrank F {(g : Kbar)}
  have htower1 : E₁.relfinrank Lx * Lx.relfinrank Lg = E₁.relfinrank Lg :=
    IntermediateField.relfinrank_mul_relfinrank le_sup_left hLx_le_Lg
  have htower2 : E₁.relfinrank F * F.relfinrank Lg = E₁.relfinrank Lg :=
    IntermediateField.relfinrank_mul_relfinrank hE₁F le_sup_left
  have hpos_E₁Lg : 0 < E₁.relfinrank Lg := by
    rw [← htower2, hrel_Lg]
    exact Nat.mul_pos hpos_E₁F Module.finrank_pos
  have hpos_LxLg : 0 < Lx.relfinrank Lg :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at htower1; omega
  calc p ^ r₀ = E₁.relfinrank Lx := hrel_Lx.symm
    _ ≤ E₁.relfinrank Lx * Lx.relfinrank Lg := Nat.le_mul_of_pos_right _ hpos_LxLg
    _ = E₁.relfinrank Lg := htower1
    _ = E₁.relfinrank F * F.relfinrank Lg := htower2.symm
    _ = E₁.relfinrank F * Module.finrank F F⟮(g : Kbar)⟯ := by rw [hrel_Lg]
    _ ≤ p ^ (r₀ - 1) * Module.finrank F F⟮(g : Kbar)⟯ := Nat.mul_le_mul_right _ hdeg_F

private lemma finrank_adjoin_radical_eq_of_kneser_finite
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (n : ℕ) : ∀ (r : ℕ) (G : Subgroup Kbarˣ),
      0 < n → (n : K) ≠ 0 →
      (∀ g ∈ G, g ^ n ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range) →
      (Units.map (algebraMap K Kbar : K →* Kbar)).range.relIndex
        (G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range) = r →
      0 < r →
      (∀ q : ℕ, q.Prime → Odd q → ∀ ζ : Kbarˣ,
        IsPrimitiveRoot (ζ : Kbar) q →
        ζ ∈ G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range →
        ζ ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range) →
      (∀ ζ : Kbarˣ, IsPrimitiveRoot (ζ : Kbar) 4 →
        (1 + (ζ : Kbar) ∈ Units.val '' ((G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range :
            Subgroup Kbarˣ) : Set Kbarˣ) ∨
         1 - (ζ : Kbar) ∈ Units.val '' ((G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range :
            Subgroup Kbarˣ) : Set Kbarˣ)) →
        ζ ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range) →
      Module.finrank K (IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))) = r := by
  induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    intro r G hn hnK hpow hr hrpos h1 h2
    induction r using Nat.strong_induction_on generalizing G with
    | ind r ih_r =>
      let Kunits := (Units.map (algebraMap K Kbar : K →* Kbar)).range
      have hfinG : Kunits.IsFiniteRelIndex (G ⊔ Kunits) := ⟨hr ▸ hrpos.ne'⟩
      by_cases hn1 : n = 1
      · subst hn1
        have hG : G ≤ Kunits := fun g hg ↦ by
          have h := hpow g hg
          rwa [pow_one] at h
        have hr1 : r = 1 := by rw [← hr, sup_of_le_right hG, Subgroup.relIndex_self]
        have hadj : IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ)) = ⊥ := by
          rw [IntermediateField.adjoin_eq_bot_iff]
          rintro _ ⟨g, hg, rfl⟩
          obtain ⟨c, hc⟩ := hG hg
          exact ⟨c, congrArg Units.val hc⟩
        rw [hadj, IntermediateField.finrank_bot, hr1]
      · have hn_gt : 1 < n := by omega
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn_gt.ne'
        set m' := n / p
        have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
        have hm'_lt : m' < n := Nat.div_lt_self hn hp.one_lt
        have hm'K : (m' : K) ≠ 0 := by
          intro h0
          rw [← Nat.mul_div_cancel' hpn, Nat.cast_mul, h0, mul_zero] at hnK
          exact hnK rfl
        have hpK : (p : K) ≠ 0 := by
          intro h0
          rw [← Nat.mul_div_cancel' hpn, Nat.cast_mul, h0, zero_mul] at hnK
          exact hnK rfl
        let Gp : Subgroup Kbarˣ := G.map (powMonoidHom p)
        have hGpG : Gp ≤ G := by rintro _ ⟨g, hg, rfl⟩; exact G.pow_mem hg p
        have hGp_pow : ∀ y ∈ Gp, y ^ m' ∈ Kunits := by
          rintro _ ⟨g, hg, rfl⟩
          rw [powMonoidHom_apply, ← pow_mul, Nat.mul_div_cancel' hpn]
          exact hpow g hg
        have hGp_fin : Kunits.IsFiniteRelIndex (Gp ⊔ Kunits) :=
          isFiniteRelIndex_of_le_left (sup_le_sup_right hGpG Kunits)
        have hGp_1 : ∀ q : ℕ, q.Prime → Odd q → ∀ ζ : Kbarˣ,
            IsPrimitiveRoot (ζ : Kbar) q → ζ ∈ Gp ⊔ Kunits → ζ ∈ Kunits :=
          fun q hq hodd ζ hζ hm ↦ h1 q hq hodd ζ hζ (sup_le_sup_right hGpG Kunits hm)
        have hGp_2 : ∀ ζ : Kbarˣ, IsPrimitiveRoot (ζ : Kbar) 4 →
            (1 + (ζ : Kbar) ∈ Units.val '' ((Gp ⊔ Kunits : Subgroup Kbarˣ) : Set Kbarˣ) ∨
             1 - (ζ : Kbar) ∈ Units.val '' ((Gp ⊔ Kunits : Subgroup Kbarˣ) : Set Kbarˣ)) →
            ζ ∈ Kunits :=
          fun ζ hζ hm ↦ h2 ζ hζ (hm.imp
            (fun h ↦ Set.image_mono (sup_le_sup_right hGpG Kunits) h)
            (fun h ↦ Set.image_mono (sup_le_sup_right hGpG Kunits) h))
        let F : IntermediateField K Kbar :=
          IntermediateField.adjoin K (Units.val '' (Gp : Set Kbarˣ))
        have hIH_Gp : Module.finrank K F = Kunits.relIndex (Gp ⊔ Kunits) :=
          ih_n m' hm'_lt (Kunits.relIndex (Gp ⊔ Kunits)) Gp hm'_pos hm'K hGp_pow rfl
            Subgroup.relIndex_pos hGp_1 hGp_2
        let Funits := (Units.map (algebraMap F Kbar : F →* Kbar)).range
        have hKF_units : Kunits ≤ Funits := by
          intro u hu
          rw [mem_unitsRange_iff] at hu ⊢
          obtain ⟨c, hc⟩ := hu
          exact ⟨algebraMap K F c, hc⟩
        have hF_fin : Funits.IsFiniteRelIndex (G ⊔ Funits) :=
          isFiniteRelIndex_sup_of_le_right G Kunits Funits hKF_units
        have hG_pow_F : ∀ g ∈ G, g ^ p ∈ Funits := fun g hg ↦
          mem_unitsRange_iff.2 ⟨⟨((g ^ p : Kbarˣ) : Kbar),
            IntermediateField.subset_adjoin K _ ⟨g ^ p, ⟨g, hg, rfl⟩, rfl⟩⟩, rfl⟩
        have hfd_F : FiniteDimensional K F := finiteDimensional_adjoin_radical Gp
        have h_cyclic_bound : ∀ (g : Kbarˣ) (hg : g ∈ G) (hg_not : g ∉ Gp ⊔ Kunits)
            (hidx_eq : Kunits.relIndex ((Gp ⊔ Subgroup.zpowers g) ⊔ Kunits) = r),
            ∃ r₀ : ℕ, 1 ≤ r₀ ∧ p ^ r₀ ≤ p ^ (r₀ - 1) * Module.finrank F F⟮(g : Kbar)⟯ := by
          intro g hg hg_not hidx_eq
          let G₁ : Subgroup Kbarˣ := Gp ⊔ Subgroup.zpowers g
          have hG₁G : G₁ ≤ G := sup_le hGpG (Subgroup.zpowers_le.2 hg)
          have hg₁ : g ∈ G₁ := Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
          have hG₁_sup_eq : G₁ ⊔ Kunits = G ⊔ Kunits :=
            eq_of_le_of_relIndex_eq le_sup_right (sup_le_sup_right hG₁G Kunits) (hr ▸ hidx_eq)
          have hG₁p_sup_eq : G₁.map (powMonoidHom p) ⊔ Kunits = Gp ⊔ Kunits := by
            apply le_antisymm (sup_le_sup_right (Subgroup.map_mono hG₁G) Kunits)
            refine sup_le ?_ le_sup_right
            rintro _ ⟨a, ha, rfl⟩
            have ha_mem : a ∈ G₁ ⊔ Kunits := hG₁_sup_eq ▸ Subgroup.mem_sup_left ha
            rw [Subgroup.mem_sup] at ha_mem
            obtain ⟨z, hz, u, hu, rfl⟩ := ha_mem
            rw [powMonoidHom_apply, mul_pow]
            exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨z, hz, rfl⟩)
              (Subgroup.mem_sup_right (Kunits.pow_mem hu p))
          have hF_eq_G₁p : F = IntermediateField.adjoin K
              (Units.val '' ((G₁.map (powMonoidHom p) : Subgroup Kbarˣ) : Set Kbarˣ)) := by
            apply le_antisymm
            · rw [IntermediateField.adjoin_le_iff]
              rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
              have ha_mem : a ∈ G₁ ⊔ Kunits := hG₁_sup_eq ▸ Subgroup.mem_sup_left ha
              rw [Subgroup.mem_sup] at ha_mem
              obtain ⟨z, hz, u, hu, rfl⟩ := ha_mem
              rw [powMonoidHom_apply, mul_pow, Units.val_mul]
              exact mul_mem (IntermediateField.subset_adjoin K _ ⟨z ^ p, ⟨z, hz, rfl⟩, rfl⟩)
                (by obtain ⟨c, hc⟩ := Kunits.pow_mem hu p
                    have hc' : ((u ^ p : Kbarˣ) : Kbar) = algebraMap K Kbar (c : K) := by
                      simpa using (congrArg (fun v : Kbarˣ ↦ (v : Kbar)) hc).symm
                    rw [hc']; exact IntermediateField.algebraMap_mem _ _)
            · exact IntermediateField.adjoin_le_iff.2 (fun _ hx ↦
                IntermediateField.subset_adjoin K _ (Set.image_mono (Subgroup.map_mono hG₁G) hx))
          have hG₁_p_idx : ((G₁.map (powMonoidHom p)) ⊔ Kunits).relIndex (G₁ ⊔ Kunits) = p := by
            rw [hG₁p_sup_eq]
            have hG₁_eq_sup : (Gp ⊔ Kunits) ⊔ Subgroup.zpowers g = G₁ ⊔ Kunits := by
              dsimp [G₁]
              rw [sup_assoc, sup_comm Kunits (Subgroup.zpowers g), ← sup_assoc]
            rw [← hG₁_eq_sup]
            exact relIndex_prime_of_adjoin_zpowers (Gp ⊔ Kunits) hp hg_not
              (Subgroup.mem_sup_left ⟨g, hg, rfl⟩)
          have hH₁_pos : 0 < ordCompl[p] n :=
            Nat.div_pos (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)) (pow_pos hp.pos _)
          have hH₁_lt : ordCompl[p] n < n := by
            have hpk_gt : 1 < p ^ (n.factorization p) :=
              one_lt_pow₀ hp.one_lt (hp.factorization_pos_of_dvd hn.ne' hpn).ne'
            have hmul := Nat.ordProj_mul_ordCompl_eq_self n p
            have hlt := lt_mul_of_one_lt_left hH₁_pos hpk_gt
            rwa [hmul] at hlt
          have hH₁_K : ((ordCompl[p] n : ℕ) : K) ≠ 0 := by
            intro h0
            have hmul : (p ^ n.factorization p : ℕ) * ordCompl[p] n = n :=
              Nat.ordProj_mul_ordCompl_eq_self n p
            rw [← hmul, Nat.cast_mul, h0, mul_zero] at hnK
            exact hnK rfl
          let H₁ := G₁.map (powMonoidHom (ordProj[p] n))
          have hH₁G₁ : H₁ ≤ G₁ := by rintro _ ⟨a, ha, rfl⟩; exact G₁.pow_mem ha _
          have hH₁_pow : ∀ y ∈ H₁, y ^ (ordCompl[p] n) ∈ Kunits := by
            rintro _ ⟨a, ha, rfl⟩
            rw [powMonoidHom_apply, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self]
            exact hpow a (hG₁G ha)
          have hH₁_fin : Kunits.IsFiniteRelIndex (H₁ ⊔ Kunits) :=
            isFiniteRelIndex_of_le_left (sup_le_sup_right (hH₁G₁.trans hG₁G) Kunits)
          have hIH_H₁ :
              Module.finrank K (IntermediateField.adjoin K (Units.val '' (H₁ : Set Kbarˣ))) =
                Kunits.relIndex (H₁ ⊔ Kunits) :=
            ih_n (ordCompl[p] n) hH₁_lt (Kunits.relIndex (H₁ ⊔ Kunits)) H₁ hH₁_pos hH₁_K
              hH₁_pow rfl Subgroup.relIndex_pos
              (fun q hq hodd ζ hζ hm ↦ h1 q hq hodd ζ hζ
                (sup_le_sup_right (hH₁G₁.trans hG₁G) Kunits hm))
              (fun ζ hζ hm ↦ h2 ζ hζ (hm.imp
                (fun h ↦ Set.image_mono (sup_le_sup_right (hH₁G₁.trans hG₁G) Kunits) h)
                (fun h ↦ Set.image_mono (sup_le_sup_right (hH₁G₁.trans hG₁G) Kunits) h)))
          have hG₁_fin : Kunits.IsFiniteRelIndex (G₁ ⊔ Kunits) :=
            isFiniteRelIndex_of_le_left (sup_le_sup_right hG₁G Kunits)
          obtain ⟨x, r₀, b, hr₀_pos, hb, _, hF_eq', hx_mem, hirr⟩ :=
            irreducible_pow_sub_C_of_relIndex_eq_prime G₁ hnK hp hpn
              (fun z hz ↦ hpow z (hG₁G hz)) hG₁_p_idx hIH_H₁
              (fun q hq hodd ζ hζ hm ↦ h1 q hq hodd ζ hζ (sup_le_sup_right hG₁G Kunits hm))
              (fun ζ hζ hm ↦ h2 ζ hζ (hm.imp
                (fun h ↦ Set.image_mono (sup_le_sup_right hG₁G Kunits) h)
                (fun h ↦ Set.image_mono (sup_le_sup_right hG₁G Kunits) h)))
          have hg_not' : g ∉ G₁.map (powMonoidHom p) ⊔ Kunits := by rw [hG₁p_sup_eq]; exact hg_not
          have hint_g : IsIntegral F (g : Kbar) := by
            obtain ⟨a, ha⟩ := hG_pow_F g hg
            refine ⟨X ^ p - C (a : F), monic_X_pow_sub_C (a : F) hp.ne_zero, ?_⟩
            rw [← Polynomial.aeval_def, map_sub, map_pow, aeval_X, aeval_C]
            have ha' : algebraMap F Kbar (a : F) = (g : Kbar) ^ p := by
              simpa using congrArg (fun u : Kbarˣ ↦ (u : Kbar)) ha
            rw [ha', sub_self]
          refine ⟨r₀, hr₀_pos, finrank_pow_le_of_cyclic_witness F hp hr₀_pos H₁ hb
            (hF_eq_G₁p ▸ hF_eq') (hx_mem g hg₁ hg_not') hint_g hirr⟩
        have hdeg_g : ∀ g ∈ G, Module.finrank F F⟮(g : Kbar)⟯ = 1 ∨
            Module.finrank F F⟮(g : Kbar)⟯ = p := by
          intro g hg
          by_cases hg_mem : g ∈ Gp ⊔ Kunits
          · left
            have hgF : (g : Kbar) ∈ F := by
              rw [Subgroup.mem_sup] at hg_mem
              obtain ⟨y, hy, u, hu, rfl⟩ := hg_mem
              rw [Units.val_mul]
              exact mul_mem (IntermediateField.subset_adjoin K _ ⟨y, hy, rfl⟩)
                (by obtain ⟨c, hc⟩ := hu
                    have hc' : (u : Kbar) = algebraMap K Kbar (c : K) := by
                      simpa using (congrArg (fun v : Kbarˣ ↦ (v : Kbar)) hc).symm
                    rw [hc']; exact IntermediateField.algebraMap_mem F _)
            have hbot : F⟮(g : Kbar)⟯ = ⊥ :=
              IntermediateField.adjoin_simple_eq_bot_iff.2 ⟨⟨(g : Kbar), hgF⟩, rfl⟩
            rw [hbot]
            exact IntermediateField.finrank_bot
          · let G₁ : Subgroup Kbarˣ := Gp ⊔ Subgroup.zpowers g
            have hG₁G : G₁ ≤ G := sup_le hGpG (Subgroup.zpowers_le.2 hg)
            have hle_sup : (G₁ ⊔ Kunits : Subgroup Kbarˣ) ≤ G ⊔ Kunits :=
              sup_le_sup_right hG₁G Kunits
            have hfin_G₁ : Kunits.IsFiniteRelIndex (G₁ ⊔ Kunits) :=
              isFiniteRelIndex_of_le_left hle_sup
            have hidx_le : Kunits.relIndex (G₁ ⊔ Kunits) ≤ r :=
              hr ▸ relIndex_le_of_le_left hle_sup
            by_cases hidx_lt : Kunits.relIndex (G₁ ⊔ Kunits) < r
            · right
              have hIH_G₁ : Module.finrank K
                  (IntermediateField.adjoin K (Units.val '' (G₁ : Set Kbarˣ))) =
                  Kunits.relIndex (G₁ ⊔ Kunits) :=
                ih_r (Kunits.relIndex (G₁ ⊔ Kunits)) hidx_lt G₁
                  (fun z hz ↦ hpow z (hG₁G hz)) rfl Subgroup.relIndex_pos
                  (fun q hq hodd ζ hζ hm ↦ h1 q hq hodd ζ hζ (hle_sup hm))
                  (fun ζ hζ hm ↦ h2 ζ hζ (hm.imp (fun h ↦ Set.image_mono hle_sup h)
                    (fun h ↦ Set.image_mono hle_sup h)))
              have hKG₁_eq : IntermediateField.adjoin K (Units.val '' (G₁ : Set Kbarˣ)) =
                  F ⊔ K⟮(g : Kbar)⟯ := by
                apply le_antisymm
                · rw [IntermediateField.adjoin_le_iff]
                  rintro _ ⟨z, hz, rfl⟩
                  change z ∈ Gp ⊔ Subgroup.zpowers g at hz
                  rw [Subgroup.mem_sup] at hz
                  obtain ⟨y, hy, w, hw, rfl⟩ := hz
                  obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
                  rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
                  exact mul_mem
                    ((le_sup_left : F ≤ F ⊔ K⟮(g : Kbar)⟯)
                      (IntermediateField.subset_adjoin K _ ⟨y, hy, rfl⟩))
                    (zpow_mem
                      ((le_sup_right : K⟮(g : Kbar)⟯ ≤ F ⊔ K⟮(g : Kbar)⟯)
                        (IntermediateField.mem_adjoin_simple_self K _)) t)
                · exact sup_le (IntermediateField.adjoin_le_iff.2 (fun _ hx ↦
                      IntermediateField.subset_adjoin K _
                        (Set.image_mono (le_sup_left : Gp ≤ G₁) hx)))
                    (IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin K _
                      ⟨g, Subgroup.mem_sup_right (Subgroup.mem_zpowers g), rfl⟩))
              have hG₁_sup_eq : (Gp ⊔ Kunits) ⊔ Subgroup.zpowers g = G₁ ⊔ Kunits := by
                dsimp [G₁]
                rw [sup_assoc, sup_comm Kunits (Subgroup.zpowers g), ← sup_assoc]
              have hidx_mul :
                  Kunits.relIndex (Gp ⊔ Kunits) * p = Kunits.relIndex (G₁ ⊔ Kunits) := by
                have hGp_le_G₁ : (Gp ⊔ Kunits : Subgroup Kbarˣ) ≤ G₁ ⊔ Kunits :=
                  sup_le_sup_right le_sup_left Kunits
                have h1' := Subgroup.relIndex_mul_relIndex Kunits (Gp ⊔ Kunits) (G₁ ⊔ Kunits)
                  le_sup_right hGp_le_G₁
                have hidx_p : (Gp ⊔ Kunits).relIndex (G₁ ⊔ Kunits) = p := by
                  rw [← hG₁_sup_eq]
                  exact relIndex_prime_of_adjoin_zpowers (Gp ⊔ Kunits) hp hg_mem
                    (Subgroup.mem_sup_left ⟨g, hg, rfl⟩)
                rw [hidx_p] at h1'
                exact h1'
              have htower : Module.finrank K F * F.relfinrank (F ⊔ K⟮(g : Kbar)⟯) =
                  Module.finrank K ↥(F ⊔ K⟮(g : Kbar)⟯) :=
                IntermediateField.finrank_bot_mul_relfinrank (le_sup_left : F ≤ F ⊔ K⟮(g : Kbar)⟯)
              rw [relfinrank_sup_adjoin_eq_finrank F {(g : Kbar)}, ← hKG₁_eq, hIH_G₁, hIH_Gp,
                ← hidx_mul] at htower
              exact mul_left_cancel₀ (Subgroup.relIndex_pos (H := Kunits) (K := Gp ⊔ Kunits)).ne'
                htower
            · obtain ⟨a, ha⟩ := hG_pow_F g hg
              have hint_g : IsIntegral F (g : Kbar) :=
                ⟨X ^ p - C (a : F), monic_X_pow_sub_C (a : F) hp.ne_zero, by
                  rw [← Polynomial.aeval_def, map_sub, map_pow, aeval_X, aeval_C]
                  have ha' : algebraMap F Kbar (a : F) = (g : Kbar) ^ p := by
                    simpa using congrArg (fun u : Kbarˣ ↦ (u : Kbar)) ha
                  rw [ha', sub_self]⟩
              have hfd_g : FiniteDimensional F F⟮(g : Kbar)⟯ :=
                IntermediateField.adjoin.finiteDimensional hint_g
              have hpos_g : 1 ≤ Module.finrank F F⟮(g : Kbar)⟯ := Module.finrank_pos
              have hle_p : Module.finrank F F⟮(g : Kbar)⟯ ≤ p := by
                rw [IntermediateField.adjoin.finrank hint_g]
                have hmon_g : ((X : F[X]) ^ p - C (a : F)).Monic :=
                  monic_X_pow_sub_C (a : F) hp.ne_zero
                have hroot_g : Polynomial.aeval (g : Kbar) ((X : F[X]) ^ p - C (a : F)) = 0 := by
                  rw [map_sub, map_pow, aeval_X, aeval_C]
                  have ha' : algebraMap F Kbar (a : F) = (g : Kbar) ^ p := by
                    simpa using congrArg (fun u : Kbarˣ ↦ (u : Kbar)) ha
                  rw [ha', sub_self]
                calc (minpoly F (g : Kbar)).natDegree
                    ≤ ((X : F[X]) ^ p - C (a : F)).natDegree :=
                      Polynomial.natDegree_le_of_dvd (minpoly.dvd F (g : Kbar) hroot_g)
                        hmon_g.ne_zero
                  _ = p := natDegree_X_pow_sub_C (R := F) (n := p) (a : F)
              by_contra hnot
              have hle_p1 : Module.finrank F F⟮(g : Kbar)⟯ ≤ p - 1 := by omega
              have hidx_eq : Kunits.relIndex (G₁ ⊔ Kunits) = r :=
                le_antisymm hidx_le (by omega)
              obtain ⟨r₀, hr₀_pos, hpow_le⟩ := h_cyclic_bound g hg hg_mem hidx_eq
              have hpow_strict : p ^ (r₀ - 1) * (p - 1) < p ^ r₀ := by
                calc p ^ (r₀ - 1) * (p - 1)
                    < p ^ (r₀ - 1) * p :=
                      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hp.pos Nat.one_pos) (pow_pos hp.pos _)
                  _ = p ^ r₀ := by rw [← pow_succ, Nat.sub_add_cancel hr₀_pos]
              have hmul_le :
                  p ^ (r₀ - 1) * Module.finrank F F⟮(g : Kbar)⟯ ≤ p ^ (r₀ - 1) * (p - 1) :=
                Nat.mul_le_mul_left _ hle_p1
              omega
        have h_subgoal_a :
            F.relfinrank (F ⊔ IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))) =
              Funits.relIndex (G ⊔ Funits) :=
          finrank_adjoin_radical_of_forall_pow_mem F G hp hpK hG_pow_F hdeg_g
        have h_subgoal_b : G ⊓ Funits ≤ Gp ⊔ Kunits := by
          rintro g ⟨hg, hgF⟩
          by_contra hg_not
          let G₁ : Subgroup Kbarˣ := Gp ⊔ Subgroup.zpowers g
          have hG₁G : G₁ ≤ G := sup_le hGpG (Subgroup.zpowers_le.2 hg)
          have hle_sup : (G₁ ⊔ Kunits : Subgroup Kbarˣ) ≤ G ⊔ Kunits :=
            sup_le_sup_right hG₁G Kunits
          have hfin_G₁ : Kunits.IsFiniteRelIndex (G₁ ⊔ Kunits) :=
            isFiniteRelIndex_of_le_left hle_sup
          have hidx_le : Kunits.relIndex (G₁ ⊔ Kunits) ≤ r :=
            hr ▸ relIndex_le_of_le_left hle_sup
          have hg_in_F : (g : Kbar) ∈ F := by
            change g ∈ Funits at hgF
            rw [mem_unitsRange_iff] at hgF
            obtain ⟨⟨z, hz⟩, hgz⟩ := hgF
            exact hgz ▸ hz
          by_cases hidx_lt : Kunits.relIndex (G₁ ⊔ Kunits) < r
          · have hIH_G₁ : Module.finrank K
                (IntermediateField.adjoin K (Units.val '' (G₁ : Set Kbarˣ))) =
                Kunits.relIndex (G₁ ⊔ Kunits) :=
              ih_r (Kunits.relIndex (G₁ ⊔ Kunits)) hidx_lt G₁
                (fun z hz ↦ hpow z (hG₁G hz)) rfl Subgroup.relIndex_pos
                (fun q hq hodd ζ hζ hm ↦ h1 q hq hodd ζ hζ (hle_sup hm))
                (fun ζ hζ hm ↦ h2 ζ hζ (hm.imp (fun h ↦ Set.image_mono hle_sup h)
                  (fun h ↦ Set.image_mono hle_sup h)))
            have hKG₁_eq_F : IntermediateField.adjoin K (Units.val '' (G₁ : Set Kbarˣ)) = F := by
              apply le_antisymm
              · rw [IntermediateField.adjoin_le_iff]
                rintro _ ⟨z, hz, rfl⟩
                change z ∈ Gp ⊔ Subgroup.zpowers g at hz
                rw [Subgroup.mem_sup] at hz
                obtain ⟨y, hy, w, hw, rfl⟩ := hz
                obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
                rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
                exact mul_mem (IntermediateField.subset_adjoin K _ ⟨y, hy, rfl⟩)
                  (zpow_mem hg_in_F t)
              · exact IntermediateField.adjoin_le_iff.2 (fun _ hx ↦
                  IntermediateField.subset_adjoin K _
                    (Set.image_mono (le_sup_left : Gp ≤ G₁) hx))
            have hG₁_sup_eq : (Gp ⊔ Kunits) ⊔ Subgroup.zpowers g = G₁ ⊔ Kunits := by
              dsimp [G₁]
              rw [sup_assoc, sup_comm Kunits (Subgroup.zpowers g), ← sup_assoc]
            have hidx_mul : Kunits.relIndex (Gp ⊔ Kunits) * p = Kunits.relIndex (G₁ ⊔ Kunits) := by
              have hGp_le_G₁ : (Gp ⊔ Kunits : Subgroup Kbarˣ) ≤ G₁ ⊔ Kunits :=
                sup_le_sup_right le_sup_left Kunits
              have h1' := Subgroup.relIndex_mul_relIndex Kunits (Gp ⊔ Kunits) (G₁ ⊔ Kunits)
                le_sup_right hGp_le_G₁
              have hidx_p : (Gp ⊔ Kunits).relIndex (G₁ ⊔ Kunits) = p := by
                rw [← hG₁_sup_eq]
                exact relIndex_prime_of_adjoin_zpowers (Gp ⊔ Kunits) hp hg_not
                  (Subgroup.mem_sup_left ⟨g, hg, rfl⟩)
              rw [hidx_p] at h1'
              exact h1'
            rw [hKG₁_eq_F, hIH_Gp] at hIH_G₁
            have hpos_Gp : 0 < Kunits.relIndex (Gp ⊔ Kunits) := Subgroup.relIndex_pos
            have hp1 : 1 < p := hp.one_lt
            nlinarith
          · have hidx_eq : Kunits.relIndex (G₁ ⊔ Kunits) = r :=
              le_antisymm hidx_le (by omega)
            obtain ⟨r₀, hr₀_pos, hpow_le⟩ := h_cyclic_bound g hg hg_not hidx_eq
            have hdeg1 : Module.finrank F F⟮(g : Kbar)⟯ = 1 := by
              have hbot : F⟮(g : Kbar)⟯ = ⊥ :=
                IntermediateField.adjoin_simple_eq_bot_iff.2 ⟨⟨(g : Kbar), hg_in_F⟩, rfl⟩
              rw [hbot]
              exact IntermediateField.finrank_bot
            rw [hdeg1, mul_one] at hpow_le
            have hpow_lt : p ^ (r₀ - 1) < p ^ r₀ :=
              Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hr₀_pos Nat.one_pos)
            omega
        have hinf_eq : G ⊓ Funits = G ⊓ (Gp ⊔ Kunits) := by
          apply le_antisymm (le_inf inf_le_left h_subgoal_b)
          refine le_inf inf_le_left ?_
          rintro z ⟨hzG, hz⟩
          change z ∈ Gp ⊔ Kunits at hz
          rw [Subgroup.mem_sup] at hz
          obtain ⟨y, hy, u, hu, rfl⟩ := hz
          refine Funits.mul_mem ?_ (hKF_units hu)
          rw [mem_unitsRange_iff]
          exact ⟨⟨(y : Kbar), IntermediateField.subset_adjoin K _ ⟨y, hy, rfl⟩⟩, rfl⟩
        have hidx_F : Funits.relIndex (G ⊔ Funits) = (Gp ⊔ Kunits).relIndex (G ⊔ Kunits) := by
          have hsup_eq : G ⊔ (Gp ⊔ Kunits) = G ⊔ Kunits := by
            rw [← sup_assoc, sup_of_le_left hGpG]
          rw [relIndex_sup_eq_relIndex_inf, hinf_eq, ← relIndex_sup_eq_relIndex_inf, hsup_eq]
        have hFG_eq : F ⊔ IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ)) =
            IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ)) :=
          sup_of_le_right (IntermediateField.adjoin_le_iff.2 (fun _ hx ↦
            IntermediateField.subset_adjoin K _ (Set.image_mono hGpG hx)))
        have hKF_le : F ≤ IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ)) :=
          IntermediateField.adjoin_le_iff.2 (fun _ hx ↦
            IntermediateField.subset_adjoin K _ (Set.image_mono hGpG hx))
        have htower_field := IntermediateField.finrank_bot_mul_relfinrank hKF_le
        have htower_grp := Subgroup.relIndex_mul_relIndex Kunits (Gp ⊔ Kunits) (G ⊔ Kunits)
          le_sup_right (sup_le_sup_right hGpG Kunits)
        rw [hFG_eq] at h_subgoal_a
        rw [h_subgoal_a, hidx_F, hIH_Gp] at htower_field
        rw [hr] at htower_grp
        exact htower_field.symm.trans htower_grp

/-- **Kneser's theorem (characteristic-free version)**: let `Kbar / K` be a field extension,
`G ≤ Kbarˣ` be a subgroup, and `n : ℕ` satisfy `(n : K) ≠ 0` and `g ^ n ∈ Kˣ` for all `g ∈ G`.
Suppose:
1. For every odd prime `p` and `ζ : Kbarˣ` with `IsPrimitiveRoot (ζ : Kbar) p`, if `ζ ∈ G Kˣ`
   then `ζ ∈ Kˣ`.
2. For every `ζ : Kbarˣ` with `IsPrimitiveRoot (ζ : Kbar) 4`, if `1 + ζ ∈ G Kˣ` or `1 - ζ ∈ G Kˣ`
   then `ζ ∈ Kˣ`.

Then `[K(G) : K] = [G Kˣ : Kˣ]`. -/
theorem finrank_adjoin_radical_eq_of_kneser_of_natCast_ne_zero
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) {n : ℕ} (hnK : (n : K) ≠ 0)
    (hpow : ∀ g ∈ G, g ^ n ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (h1 : ∀ p : ℕ, p.Prime → Odd p → ∀ ζ : Kbarˣ,
      IsPrimitiveRoot (ζ : Kbar) p →
      ζ ∈ G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range →
      ζ ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (h2 : ∀ ζ : Kbarˣ, IsPrimitiveRoot (ζ : Kbar) 4 →
      (1 + (ζ : Kbar) ∈ Units.val '' ((G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range :
          Subgroup Kbarˣ) : Set Kbarˣ) ∨
       1 - (ζ : Kbar) ∈ Units.val '' ((G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range :
          Subgroup Kbarˣ) : Set Kbarˣ)) →
      ζ ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range) :
    Module.finrank K (IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))) =
      (Units.map (algebraMap K Kbar : K →* Kbar)).range.relIndex
        (G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range) := by
  classical
  let Kunits := (Units.map (algebraMap K Kbar : K →* Kbar)).range
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hnK (by rw [h0, Nat.cast_zero])
  by_cases hfin : Kunits.IsFiniteRelIndex (G ⊔ Kunits)
  · exact finrank_adjoin_radical_eq_of_kneser_finite n (Kunits.relIndex (G ⊔ Kunits)) G hn_pos
      hnK hpow rfl Subgroup.relIndex_pos h1 h2
  · have hidx0 : Kunits.relIndex (G ⊔ Kunits) = 0 := by
      by_contra hne
      exact hfin ⟨hne⟩
    rw [hidx0]
    by_contra hfd_ne
    have hfd : FiniteDimensional K (IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))) :=
      Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfd_ne)
    set d := Module.finrank K (IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ)))
    let Q := (G ⊔ Kunits : Subgroup Kbarˣ) ⧸ Kunits.subgroupOf (G ⊔ Kunits)
    have hinfQ : Infinite Q := by
      by_contra hnot
      rw [not_infinite_iff_finite] at hnot
      exact hfin ⟨Nat.card_pos.ne'⟩
    let f : ℕ ↪ Q := Infinite.natEmbedding Q
    let fFin : Fin (d + 1) → Q := fun i ↦ f i
    have hfFin : Function.Injective fFin := fun i j hij ↦ Fin.ext (f.injective hij)
    have hrep : ∀ i : Fin (d + 1), ∃ g : Kbarˣ, ∃ hg : g ∈ G,
        (QuotientGroup.mk ⟨g, le_sup_left (b := Kunits) hg⟩ : Q) = fFin i :=
      fun i ↦ exists_rep_quotient_sup G Kunits (fFin i)
    choose g_seq hg_seq hf_seq using hrep
    let G₀ : Subgroup Kbarˣ := Subgroup.closure (Set.range g_seq)
    have hG₀G : G₀ ≤ G := (Subgroup.closure_le G).2 (by rintro _ ⟨i, rfl⟩; exact hg_seq i)
    let Q₀ := (G₀ ⊔ Kunits : Subgroup Kbarˣ) ⧸ Kunits.subgroupOf (G₀ ⊔ Kunits)
    let φ₀ : (Fin (d + 1) → Fin n) → Q₀ := fun c ↦
      ∏ i : Fin (d + 1), (QuotientGroup.mk ⟨g_seq i,
        le_sup_left (b := Kunits) (Subgroup.subset_closure ⟨i, rfl⟩)⟩ : Q₀) ^ (c i : ℕ)
    have hsurj₀ : Function.Surjective φ₀ := by
      intro q
      obtain ⟨z, hz, rfl⟩ := exists_rep_quotient_sup G₀ Kunits q
      induction hz using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        refine ⟨fun j ↦ if j = i then ⟨1 % n, Nat.mod_lt 1 hn_pos⟩ else ⟨0, hn_pos⟩, ?_⟩
        dsimp [φ₀]
        rw [Finset.prod_eq_single i]
        · simp only [↓reduceIte]
          rcases eq_or_ne n 1 with rfl | hn1
          · simp only [Nat.mod_self, pow_zero]
            refine QuotientGroup.eq.2 ?_
            change (1 : Kbarˣ)⁻¹ * g_seq i ∈ Kunits
            rw [inv_one, one_mul]
            have h := hpow (g_seq i) (hg_seq i)
            rwa [pow_one] at h
          · simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      | one => exact ⟨fun _ ↦ ⟨0, hn_pos⟩, by simp [φ₀]; rfl⟩
      | mul x y _ _ ihx ihy =>
        obtain ⟨cx, hcx⟩ := ihx
        obtain ⟨cy, hcy⟩ := ihy
        refine ⟨fun i ↦ ⟨(cx i + cy i : ℕ) % n, Nat.mod_lt _ hn_pos⟩, ?_⟩
        dsimp [φ₀]
        have hq_mul : (QuotientGroup.mk ⟨x * y, le_sup_left (b := Kunits) (G₀.mul_mem ‹_› ‹_›)⟩ :
            Q₀) =
            QuotientGroup.mk ⟨x, le_sup_left (b := Kunits) ‹_›⟩ *
              QuotientGroup.mk ⟨y, le_sup_left (b := Kunits) ‹_›⟩ := rfl
        rw [hq_mul, ← hcx, ← hcy, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← pow_add]
        set qᵢ : Q₀ := QuotientGroup.mk
          ⟨g_seq i, le_sup_left (b := Kunits) (Subgroup.subset_closure ⟨i, rfl⟩)⟩
        have hqᵢn : qᵢ ^ n = 1 := by
          change (QuotientGroup.mk ⟨g_seq i ^ n,
            le_sup_left (b := Kunits) (G₀.pow_mem (Subgroup.subset_closure ⟨i, rfl⟩) n)⟩ : Q₀) = 1
          exact (QuotientGroup.eq_one_iff _).2 (hpow (g_seq i) (hg_seq i))
        conv_rhs =>
          rw [← Nat.div_add_mod ((cx i : ℕ) + (cy i : ℕ)) n, pow_add, pow_mul, hqᵢn,
            one_pow, one_mul]
      | inv x hx ihx =>
        obtain ⟨cx, hcx⟩ := ihx
        refine ⟨fun i ↦ ⟨(n - (cx i : ℕ)) % n, Nat.mod_lt _ hn_pos⟩, ?_⟩
        have hq_inv : (QuotientGroup.mk ⟨x⁻¹, le_sup_left (b := Kunits) (G₀.inv_mem hx)⟩ : Q₀) =
            (QuotientGroup.mk ⟨x, le_sup_left (b := Kunits) hx⟩)⁻¹ := rfl
        rw [hq_inv, ← hcx]
        refine eq_inv_of_mul_eq_one_left ?_
        dsimp [φ₀]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        set qᵢ : Q₀ := QuotientGroup.mk
          ⟨g_seq i, le_sup_left (b := Kunits) (Subgroup.subset_closure ⟨i, rfl⟩)⟩
        have hqᵢn : qᵢ ^ n = 1 := by
          change (QuotientGroup.mk ⟨g_seq i ^ n,
            le_sup_left (b := Kunits) (G₀.pow_mem (Subgroup.subset_closure ⟨i, rfl⟩) n)⟩ : Q₀) = 1
          exact (QuotientGroup.eq_one_iff _).2 (hpow (g_seq i) (hg_seq i))
        rcases Nat.eq_zero_or_pos (cx i : ℕ) with hc0 | hcpos
        · simp [hc0]
        · have hlt : n - (cx i : ℕ) < n := Nat.sub_lt hn_pos hcpos
          rw [Nat.mod_eq_of_lt hlt, ← pow_add, Nat.sub_add_cancel (cx i).2.le, hqᵢn]
    have hfin₀ : Finite Q₀ := Finite.of_surjective φ₀ hsurj₀
    have hfin_G₀ : Kunits.IsFiniteRelIndex (G₀ ⊔ Kunits) := ⟨Nat.card_pos.ne'⟩
    have hle_sup : (G₀ ⊔ Kunits : Subgroup Kbarˣ) ≤ G ⊔ Kunits := sup_le_sup_right hG₀G Kunits
    let ι : Q₀ →* Q := QuotientGroup.map _ _ (Subgroup.inclusion hle_sup) (fun _ hx ↦ hx)
    let f₀ : Fin (d + 1) → Q₀ := fun i ↦ QuotientGroup.mk
      ⟨g_seq i, le_sup_left (b := Kunits) (Subgroup.subset_closure ⟨i, rfl⟩)⟩
    have hinj_f₀ : Function.Injective f₀ := by
      intro i j hij
      apply hfFin
      rw [← hf_seq i, ← hf_seq j]
      exact congrArg ι hij
    have hcard_le : d + 1 ≤ Kunits.relIndex (G₀ ⊔ Kunits) := by
      let : Fintype Q₀ := Fintype.ofFinite Q₀
      have h1' : d + 1 ≤ Fintype.card Q₀ := by
        simpa using Fintype.card_le_of_injective f₀ hinj_f₀
      rwa [← Nat.card_eq_fintype_card] at h1'
    have hdeg_G₀ : Module.finrank K (IntermediateField.adjoin K (Units.val '' (G₀ : Set Kbarˣ))) =
        Kunits.relIndex (G₀ ⊔ Kunits) :=
      finrank_adjoin_radical_eq_of_kneser_finite n (Kunits.relIndex (G₀ ⊔ Kunits)) G₀ hn_pos hnK
        (fun z hz ↦ hpow z (hG₀G hz)) rfl Subgroup.relIndex_pos
        (fun q hq hodd ζ hζ hm ↦ h1 q hq hodd ζ hζ (hle_sup hm))
        (fun ζ hζ hm ↦ h2 ζ hζ (hm.imp (fun h ↦ Set.image_mono hle_sup h)
          (fun h ↦ Set.image_mono hle_sup h)))
    have hdeg_le : Module.finrank K (IntermediateField.adjoin K (Units.val '' (G₀ : Set Kbarˣ))) ≤
        d :=
      Nat.le_of_dvd Module.finrank_pos (dvd_of_mul_right_eq _
        (IntermediateField.finrank_bot_mul_relfinrank (IntermediateField.adjoin_le_iff.2
          (fun _ hx ↦ IntermediateField.subset_adjoin K _ (Set.image_mono hG₀G hx)))))
    omega

/-- **Kneser's theorem (1975)**: let `Kbar / K` be a field extension, `G ≤ Kbarˣ` be a subgroup,
and `n : ℕ` satisfy `0 < n`, `(ringExpChar K).Coprime n`, and `g ^ n ∈ Kˣ` for all `g ∈ G`.
Suppose:
1. For every odd prime `p` and `ζ : Kbarˣ` with `IsPrimitiveRoot (ζ : Kbar) p`, if `ζ ∈ G Kˣ`
   then `ζ ∈ Kˣ`.
2. For every `ζ : Kbarˣ` with `IsPrimitiveRoot (ζ : Kbar) 4`, if `1 + ζ ∈ G Kˣ` or `1 - ζ ∈ G Kˣ`
   then `ζ ∈ Kˣ`.

Then `[K(G) : K] = [G Kˣ : Kˣ]`. -/
theorem finrank_adjoin_radical_eq_of_kneser
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) {n : ℕ} (hn : 0 < n) (hcop : (ringExpChar K).Coprime n)
    (hpow : ∀ g ∈ G, g ^ n ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (h1 : ∀ p : ℕ, p.Prime → Odd p → ∀ ζ : Kbarˣ,
      IsPrimitiveRoot (ζ : Kbar) p →
      ζ ∈ G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range →
      ζ ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (h2 : ∀ ζ : Kbarˣ, IsPrimitiveRoot (ζ : Kbar) 4 →
      (1 + (ζ : Kbar) ∈ Units.val '' ((G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range :
          Subgroup Kbarˣ) : Set Kbarˣ) ∨
       1 - (ζ : Kbar) ∈ Units.val '' ((G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range :
          Subgroup Kbarˣ) : Set Kbarˣ)) →
      ζ ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range) :
    Module.finrank K (IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))) =
      (Units.map (algebraMap K Kbar : K →* Kbar)).range.relIndex
        (G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range) := by
  have hnK : (n : K) ≠ 0 := by
    intro h0
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0c
    · have hre : ringExpChar K = ringChar K := by rw [ringExpChar, max_eq_left hp.one_lt.le]
      rw [hre] at hcop
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (ringChar.dvd h0))
    · have hdvd : ringChar K ∣ n := ringChar.dvd h0
      rw [h0c, zero_dvd_iff] at hdvd
      omega
  exact finrank_adjoin_radical_eq_of_kneser_of_natCast_ne_zero G hnK hpow h1 h2

/-- **Kneser's theorem (relative-index variant)**: let `Kbar / K` be a field extension and
`G ≤ Kbarˣ` be a subgroup such that `[G Kˣ : Kˣ]` is finite and coprime to `ringExpChar K`.
Under Kneser's odd-prime and fourth-root conditions, `[K(G) : K] = [G Kˣ : Kˣ]`. -/
theorem finrank_adjoin_radical_eq_of_kneser_of_isFiniteRelIndex
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ)
    [(Units.map (algebraMap K Kbar : K →* Kbar)).range.IsFiniteRelIndex
      (G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range)]
    (hcop : (ringExpChar K).Coprime
      ((Units.map (algebraMap K Kbar : K →* Kbar)).range.relIndex
        (G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range)))
    (h1 : ∀ p : ℕ, p.Prime → Odd p → ∀ ζ : Kbarˣ,
      IsPrimitiveRoot (ζ : Kbar) p →
      ζ ∈ G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range →
      ζ ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range)
    (h2 : ∀ ζ : Kbarˣ, IsPrimitiveRoot (ζ : Kbar) 4 →
      (1 + (ζ : Kbar) ∈ Units.val '' ((G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range :
          Subgroup Kbarˣ) : Set Kbarˣ) ∨
       1 - (ζ : Kbar) ∈ Units.val '' ((G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range :
          Subgroup Kbarˣ) : Set Kbarˣ)) →
      ζ ∈ (Units.map (algebraMap K Kbar : K →* Kbar)).range) :
    Module.finrank K (IntermediateField.adjoin K (Units.val '' (G : Set Kbarˣ))) =
      (Units.map (algebraMap K Kbar : K →* Kbar)).range.relIndex
        (G ⊔ (Units.map (algebraMap K Kbar : K →* Kbar)).range) := by
  let Kunits := (Units.map (algebraMap K Kbar : K →* Kbar)).range
  set n := Kunits.relIndex (G ⊔ Kunits)
  have hn : 0 < n := Subgroup.relIndex_pos
  have hpow : ∀ g ∈ G, g ^ n ∈ Kunits := by
    intro g hg
    let Q := (G ⊔ Kunits : Subgroup Kbarˣ) ⧸ Kunits.subgroupOf (G ⊔ Kunits)
    have hfinQ : Finite Q := Nat.finite_of_card_ne_zero Subgroup.IsFiniteRelIndex.relIndex_ne_zero
    let : Fintype Q := Fintype.ofFinite Q
    let q : Q := QuotientGroup.mk ⟨g, le_sup_left (b := Kunits) hg⟩
    have hqn : q ^ n = 1 := by
      have hcard : Fintype.card Q = n := by rw [← Nat.card_eq_fintype_card]; rfl
      rw [← hcard]
      exact pow_card_eq_one
    change (QuotientGroup.mk ⟨g ^ n, le_sup_left (b := Kunits) (G.pow_mem hg n)⟩ : Q) = 1 at hqn
    exact (QuotientGroup.eq_one_iff
      (⟨g ^ n, Subgroup.mem_sup_left (G.pow_mem hg n)⟩ : ↥(G ⊔ Kunits))).1 hqn
  exact finrank_adjoin_radical_eq_of_kneser G hn hcop hpow h1 h2

end KneserMain

section Examples

private example :
    let g : ℝˣ := Units.mk0 (Real.sqrt 2) (by positivity)
    Module.finrank ℚ (IntermediateField.adjoin ℚ (Units.val '' (Subgroup.zpowers g : Set ℝˣ))) =
      2 := by
  intro g
  let Qunits := (Units.map (algebraMap ℚ ℝ : ℚ →* ℝ)).range
  let G : Subgroup ℝˣ := Subgroup.zpowers g
  have hg2 : g ^ 2 ∈ Qunits := by
    rw [mem_unitsRange_iff]
    exact ⟨2, by simp [g]⟩
  have hpow : ∀ x ∈ G, x ^ 2 ∈ Qunits := by
    rintro x ⟨k, rfl⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact Qunits.zpow_mem hg2 k
  have h1 : ∀ p : ℕ, p.Prime → Odd p → ∀ ζ : ℝˣ,
      IsPrimitiveRoot (ζ : ℝ) p → ζ ∈ G ⊔ Qunits → ζ ∈ Qunits := by
    intro p _ hodd ζ hζ _
    have hp1 : (ζ : ℝ) ^ p = (1 : ℝ) ^ p := by rw [hζ.pow_eq_one, one_pow]
    have hζ1 : (ζ : ℝ) = 1 := hodd.pow_injective hp1
    convert Qunits.one_mem
    exact Units.ext hζ1
  have h2 : ∀ ζ : ℝˣ, IsPrimitiveRoot (ζ : ℝ) 4 →
      (1 + (ζ : ℝ) ∈ Units.val '' ((G ⊔ Qunits : Subgroup ℝˣ) : Set ℝˣ) ∨
       1 - (ζ : ℝ) ∈ Units.val '' ((G ⊔ Qunits : Subgroup ℝˣ) : Set ℝˣ)) →
      ζ ∈ Qunits := by
    intro ζ hζ _
    exfalso
    have h4 : (ζ : ℝ) ^ 4 = 1 := hζ.pow_eq_one
    have hfac : ((ζ : ℝ) ^ 2 - 1) * ((ζ : ℝ) ^ 2 + 1) = 0 := by linear_combination h4
    have hpos : (ζ : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    have hsq : (ζ : ℝ) ^ 2 = 1 := by
      have hsub := (mul_eq_zero.1 hfac).resolve_right hpos
      linear_combination hsub
    exact hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide) hsq
  have hg_not : g ∉ Qunits := by
    rw [mem_unitsRange_iff]
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, hq⟩
  have hidx : Qunits.relIndex (G ⊔ Qunits) = 2 := by
    rw [sup_comm]
    exact relIndex_prime_of_adjoin_zpowers Qunits Nat.prime_two hg_not hg2
  rw [← hidx]
  exact finrank_adjoin_radical_eq_of_kneser G two_pos (by simp) hpow h1 h2

end Examples

end IntermediateField

end PaperLib
