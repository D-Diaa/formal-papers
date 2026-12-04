module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.ColemanNormOperator

import TauCeti.NumberTheory.LocalField.Norm.Basic

/-!
# Division Tower Norm and Trace Identities

This file proves the additive trace counterparts of the Lubin-Tate division tower norm identities
and combines them with the Coleman norm and trace operators to establish compatibility between
norm/trace in the Lubin-Tate division tower and evaluation of Coleman norm/trace series at division
field generators. All results use only standard Lean axioms.

## Main definitions

No new public definitions are introduced; this module establishes trace formulas and Coleman
compatibility identities for `PaperLib.LubinTate.colemanNorm`, `PaperLib.LubinTate.colemanTrace`,
and `PaperLib.LubinTate.evalAtHom`.

## Main results

* `PaperLib.LubinTate.trace_evalAt_one_eq_sum_torsion`: additive trace formula from
  `divisionField K T 1` to `K` as a sum over `(𝒪[K₀] ⧸ Ideal.span {π})ˣ`.
* `PaperLib.LubinTate.trace_evalAt_succ_eq_sum_torsion`: additive trace formula from
  `divisionField K T (n + 2)` to `divisionField K T (n + 1)` as a sum over
  `𝒪[K₀] ⧸ Ideal.span {π}`.
* `PaperLib.LubinTate.norm_evalAtHom_divisionFieldGen_one` and
  `PaperLib.LubinTate.trace_evalAtHom_divisionFieldGen_one`: compatibility of `colemanNorm` and
  `colemanTrace` at `T = 0` with the norm and trace from `divisionField K T 1` to `K`.
* `PaperLib.LubinTate.norm_evalAtHom_divisionFieldGen_succ` and
  `PaperLib.LubinTate.trace_evalAtHom_divisionFieldGen_succ`: compatibility of `colemanNorm` and
  `colemanTrace` at `v_{n+1}` with the norm and trace from `divisionField K T (n + 2)` to
  `divisionField K T (n + 1)`.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Filter Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped BigOperators IntermediateField PowerSeries.WithPiTopology Topology

namespace PaperLib.LubinTate

private lemma evalAtHom_zero_eq_algebraMap_constantCoeff
    {R L : Type*} [CommRing R] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra R 𝒪[L]] [Algebra R L]
    [IsScalarTower R 𝒪[L] L] (g : PowerSeries R) :
    evalAtHom (R := R) (L := L) (Ideal.zero_mem 𝓂[L]) g =
      algebraMap R 𝒪[L] g.constantCoeff := by
  apply Subtype.ext
  have hs := hasSum_evalAtHom (R := R) (L := L) (Ideal.zero_mem 𝓂[L]) g
  have hsingle :
      HasSum (fun n : ℕ ↦ PowerSeries.coeff n g • ((0 : 𝒪[L]) : L) ^ n)
        (algebraMap R L g.constantCoeff) := by
    have hfun :
        (fun n : ℕ ↦ PowerSeries.coeff n g • ((0 : 𝒪[L]) : L) ^ n) =
          Pi.single 0 (algebraMap R L g.constantCoeff) := by
      ext n
      rcases n with _ | n
      · simp [Algebra.smul_def]
      · simp
    rw [hfun]
    exact hasSum_single 0 fun n hn ↦ Pi.single_eq_of_ne hn _
  rw [hs.unique hsingle]
  exact IsScalarTower.algebraMap_apply R 𝒪[L] L g.constantCoeff

private lemma constantCoeff_subst_eq_self_of_zero {A : Type*} [CommRing A]
    {h : PowerSeries A} (hh : h.constantCoeff = 0) (s : PowerSeries A) :
    (s.subst h).constantCoeff = s.constantCoeff := by
  have hs : s = PowerSeries.C s.constantCoeff + PowerSeries.X * shiftQuot s :=
    eq_add_of_sub_eq' (PowerSeries.sub_const_eq_X_mul_shift s)
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hh
  have hsub_eq : s.subst h =
      PowerSeries.C s.constantCoeff + h * ((shiftQuot s).subst h) := by
    conv_lhs => rw [hs]
    rw [← PowerSeries.coe_substAlgHom hsub, map_add, map_mul,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_C, PowerSeries.subst_X hsub]
    rfl
  have hc0 : PowerSeries.constantCoeff (s.subst h) =
      PowerSeries.constantCoeff (PowerSeries.C s.constantCoeff + h * ((shiftQuot s).subst h)) :=
    congrArg PowerSeries.constantCoeff hsub_eq
  rw [map_add, map_mul, hh, zero_mul, add_zero, PowerSeries.constantCoeff_C] at hc0
  exact hc0

private lemma algebraMap_integerRing_injective
    {K L : Type*} [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] :
    Function.Injective (algebraMap 𝒪[K] 𝒪[L]) := by
  intro x y hxy
  apply Subtype.ext
  apply (algebraMap K L).injective
  have h := congrArg (fun z : 𝒪[L] ↦ (z : L)) hxy
  simpa using h

private lemma isScalarTower_K0_divisionField_Omega_local
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} {f : FrobeniusSeries p r π}
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] (K : Type*) [Field K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] (T : LubinTateTower f Ω) (n : ℕ) :
    IsScalarTower K₀ (divisionField K T n) Ω :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K₀ K (divisionField K T n),
      IsScalarTower.algebraMap_apply K₀ K Ω,
      ← IsScalarTower.algebraMap_apply K (divisionField K T n) Ω]

private lemma pos_of_natCard_eq_pow_local {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime]
    (hcard : Nat.card 𝓀[K₀] = p ^ r) : 0 < r := by
  have _ : Finite 𝓀[K₀] := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact (pow_pos (Fact.out : p.Prime).pos r).ne')
  let _ : Fintype 𝓀[K₀] := Fintype.ofFinite _
  have h1 : 1 < p ^ r := by rw [← hcard, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at h1

/-- Additive trace formula at level 1 of the Lubin-Tate division tower. -/
theorem trace_evalAt_one_eq_sum_torsion
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω)
    [ValuativeRel ↥(divisionField K T 1)]
    [TopologicalSpace ↥(divisionField K T 1)]
    [IsNonarchimedeanLocalField ↥(divisionField K T 1)]
    [ValuativeExtension K ↥(divisionField K T 1)]
    [ValuativeExtension K₀ ↥(divisionField K T 1)]
    [Fintype (𝒪[K₀] ⧸ Ideal.span {π})ˣ]
    (g : PowerSeries 𝒪[K]) :
    algebraMap 𝒪[K] 𝒪[↥(divisionField K T 1)]
      (Algebra.trace 𝒪[K] 𝒪[↥(divisionField K T 1)]
        (evalAtHom (divisionFieldGen_mem_maximalIdeal K T 1) g)) =
      ∑ u : (𝒪[K₀] ⧸ Ideal.span {π})ˣ,
        evalAtHom (torsionPoint_mem_maximalIdeal f K T 1
          (Quotient.out (u : 𝒪[K₀] ⧸ Ideal.span {π}))) g := by
  let L₁ := divisionField K T 1
  have _ : Module.Finite K L₁ := finite_divisionField K T 1
  have _ : IsGalois K L₁ := isGalois_divisionField hπ hchar hcard f K T 1
  rw [TauCeti.algebraMap_trace_integerRing_eq_sum_automorphisms]
  let qeq : (𝒪[K₀] ⧸ Ideal.span {π ^ 1})ˣ ≃ (𝒪[K₀] ⧸ Ideal.span {π})ˣ :=
    (Units.mapEquiv (Ideal.quotEquivOfEq (by rw [pow_one])).toMulEquiv).toEquiv
  let e := (lubinTateChar hπ hchar hcard f K T 1).toEquiv.trans qeq
  refine Finset.sum_bij (fun σ _ ↦ e σ) (fun σ _ ↦ Finset.mem_univ _)
    (fun σ₁ _ σ₂ _ h ↦ e.injective h)
    (fun u _ ↦ ⟨e.symm u, Finset.mem_univ _, e.apply_symm_apply u⟩)
    fun σ _ ↦ ?_
  have _ : IsScalarTower 𝒪[K] K L₁ :=
    IsScalarTower.of_algebraMap_eq fun a ↦ IsScalarTower.algebraMap_apply 𝒪[K] K L₁ a
  rw [evalAtHom_smul_algEquiv σ (divisionFieldGen_mem_maximalIdeal K T 1)]
  refine evalAtHom_congr _ (torsionPoint_mem_maximalIdeal f K T 1 _) ?_ g
  apply Subtype.ext
  rw [AlgEquiv.coe_smul_integerRing, lubinTateChar_smul_divisionFieldGen hπ hchar hcard f K T 1 σ]
  exact congrArg (fun z : 𝒪[L₁] ↦ (z : L₁)) (by
    rw [torsionPoint_eq_iff hπ f K T 1, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    have hsp : Ideal.span {π ^ 1} = Ideal.span {π} := by rw [pow_one]
    have he : (e σ : 𝒪[K₀] ⧸ Ideal.span {π}) =
        Ideal.quotEquivOfEq hsp
          (lubinTateChar hπ hchar hcard f K T 1 σ : 𝒪[K₀] ⧸ Ideal.span {π ^ 1}) := rfl
    have hq : Ideal.quotEquivOfEq hsp
        (Ideal.Quotient.mk (Ideal.span {π ^ 1})
          (Quotient.out (lubinTateChar hπ hchar hcard f K T 1 σ : 𝒪[K₀] ⧸ Ideal.span {π ^ 1}))) =
        Ideal.quotEquivOfEq hsp
          (Ideal.Quotient.mk (Ideal.span {π ^ 1})
            (Quotient.out (e σ : 𝒪[K₀] ⧸ Ideal.span {π}))) := by
      rw [Ideal.Quotient.mk_out, Ideal.quotEquivOfEq_mk, Ideal.Quotient.mk_out, he]
    exact (Ideal.quotEquivOfEq hsp).injective hq)

private lemma galoisResidueSucc_exists
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))]
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [TopologicalSpace ↥(divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    [Algebra ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower K ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2)) Ω]
    [ValuativeExtension ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    (τ : divisionField K T (n + 2) ≃ₐ[divisionField K T (n + 1)] divisionField K T (n + 2)) :
    ∃ b : 𝒪[K₀] ⧸ Ideal.span {π},
      ((lubinTateChar hπ hchar hcard f K T (n + 2) (τ.restrictScalars K) :
        𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out) - (1 + π ^ (n + 1) * b.out) ∈
        Ideal.span {π ^ (n + 2)} := by
  classical
  let L₁ := divisionField K T (n + 1)
  let L₂ := divisionField K T (n + 2)
  have _ : Module.Finite K L₁ := finite_divisionField K T (n + 1)
  have _ : Module.Finite K L₂ := finite_divisionField K T (n + 2)
  have _ : IsScalarTower K₀ L₁ Ω := isScalarTower_K0_divisionField_Omega_local K T (n + 1)
  have _ : IsScalarTower K₀ L₂ Ω := isScalarTower_K0_divisionField_Omega_local K T (n + 2)
  have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L₁
  have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L₂
  have _ : Algebra.IsAlgebraic L₁ Ω := Algebra.IsAlgebraic.tower_top (K := K₀) L₁
  have _ : Algebra.IsAlgebraic L₂ Ω := Algebra.IsAlgebraic.tower_top (K := K₀) L₂
  have hgen1 : ((algebraMap 𝒪[L₁] 𝒪[L₂] (divisionFieldGen K T (n + 1)) : 𝒪[L₂]) : L₂) =
      ((torsionPoint f K T (n + 2) π : 𝒪[L₂]) : L₂) := by
    apply FaithfulSMul.algebraMap_injective L₂ Ω
    have hcoe := coe_torsionPoint_succ_pi_mul f K T (n + 1) 1
    rw [mul_one, torsionPoint_one] at hcoe
    change algebraMap L₂ Ω
        (algebraMap 𝒪[L₂] L₂ (algebraMap 𝒪[L₁] 𝒪[L₂] (divisionFieldGen K T (n + 1)))) =
      ((torsionPoint f K T (n + 2) π : 𝒪[L₂]) : Ω)
    rw [← IsScalarTower.algebraMap_apply 𝒪[L₁] 𝒪[L₂] L₂,
      IsScalarTower.algebraMap_apply 𝒪[L₁] L₁ L₂, ← IsScalarTower.algebraMap_apply L₁ L₂ Ω]
    exact hcoe.symm
  have hgen1_int : algebraMap 𝒪[L₁] 𝒪[L₂] (divisionFieldGen K T (n + 1)) =
      torsionPoint f K T (n + 2) π := Subtype.ext hgen1
  let σ : L₂ ≃ₐ[K] L₂ := τ.restrictScalars K
  have hfix : (σ (torsionPoint f K T (n + 2) π : L₂) : L₂) =
      (torsionPoint f K T (n + 2) π : L₂) := by
    have hc' : (σ ((algebraMap 𝒪[L₁] 𝒪[L₂] (divisionFieldGen K T (n + 1)) : 𝒪[L₂]) : L₂)) =
        ((algebraMap 𝒪[L₁] 𝒪[L₂] (divisionFieldGen K T (n + 1)) : 𝒪[L₂]) : L₂) := by
      change τ (algebraMap L₁ L₂ (divisionFieldGen K T (n + 1) : L₁)) =
        algebraMap L₁ L₂ (divisionFieldGen K T (n + 1) : L₁)
      exact τ.commutes _
    simpa [hgen1_int] using hc'
  rw [lubinTateChar_smul_torsionPoint hπ hchar hcard f K T (n + 2) σ π] at hfix
  have hfix' : torsionPoint f K T (n + 2)
      (π * (lubinTateChar hπ hchar hcard f K T (n + 2) σ :
        𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out) =
      torsionPoint f K T (n + 2) π := Subtype.ext hfix
  rw [torsionPoint_eq_iff hπ f K T (n + 2)] at hfix'
  rw [show π * (lubinTateChar hπ hchar hcard f K T (n + 2) σ :
        𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out - π =
      π * ((lubinTateChar hπ hchar hcard f K T (n + 2) σ :
        𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out - 1) by ring] at hfix'
  have hfix'' : π * π ^ (n + 1) ∣ π * ((lubinTateChar hπ hchar hcard f K T (n + 2) σ :
        𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out - 1) := by
    simpa [pow_succ'] using hfix'
  obtain ⟨d, hd⟩ := hfix''
  have hd' : (lubinTateChar hπ hchar hcard f K T (n + 2) σ :
      𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out - 1 = π ^ (n + 1) * d :=
    mul_left_cancel₀ hπ.ne_zero (by linear_combination hd)
  let b := Ideal.Quotient.mk (Ideal.span {π}) d
  refine ⟨b, Ideal.mem_span_singleton.2 ?_⟩
  have hb : b.out - d ∈ Ideal.span {π} := Ideal.Quotient.eq.1 (by rw [Ideal.Quotient.mk_out])
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton.1 hb
  refine ⟨-e, ?_⟩
  linear_combination hd' - π ^ (n + 1) * he

private noncomputable def galoisResidueSuccFun
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))]
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [TopologicalSpace ↥(divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    [Algebra ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower K ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2)) Ω]
    [ValuativeExtension ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    (τ : divisionField K T (n + 2) ≃ₐ[divisionField K T (n + 1)] divisionField K T (n + 2)) :
    𝒪[K₀] ⧸ Ideal.span {π} :=
  (galoisResidueSucc_exists hπ hchar hcard f K T n τ).choose

private noncomputable def galoisEquivResidueSucc
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))]
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [TopologicalSpace ↥(divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    [Algebra ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower K ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2)) Ω]
    [ValuativeExtension ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))] :
    (divisionField K T (n + 2) ≃ₐ[divisionField K T (n + 1)] divisionField K T (n + 2)) ≃
      (𝒪[K₀] ⧸ Ideal.span {π}) := by
  classical
  let L₁ := divisionField K T (n + 1)
  let L₂ := divisionField K T (n + 2)
  have hr : 0 < r := pos_of_natCard_eq_pow_local hcard
  have _ : Module.Finite K L₁ := finite_divisionField K T (n + 1)
  have _ : Module.Finite K L₂ := finite_divisionField K T (n + 2)
  have _ : Module.Finite L₁ L₂ := Module.Finite.of_restrictScalars_finite K L₁ L₂
  have _ : IsGalois K L₂ := isGalois_divisionField hπ hchar hcard f K T (n + 2)
  have _ : IsGalois L₁ L₂ := IsGalois.tower_top_of_isGalois K L₁ L₂
  let φ := galoisResidueSuccFun hπ hchar hcard f K T n
  have hφ_inj : Function.Injective φ := by
    intro τ₁ τ₂ heq
    have h1 := (galoisResidueSucc_exists hπ hchar hcard f K T n τ₁).choose_spec
    have h2 := (galoisResidueSucc_exists hπ hchar hcard f K T n τ₂).choose_spec
    change ((lubinTateChar hπ hchar hcard f K T (n + 2) (τ₁.restrictScalars K) :
        𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out) - (1 + π ^ (n + 1) * (φ τ₁).out) ∈
        Ideal.span {π ^ (n + 2)} at h1
    change ((lubinTateChar hπ hchar hcard f K T (n + 2) (τ₂.restrictScalars K) :
        𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out) - (1 + π ^ (n + 1) * (φ τ₂).out) ∈
        Ideal.span {π ^ (n + 2)} at h2
    rw [heq] at h1
    have hdiff : ((lubinTateChar hπ hchar hcard f K T (n + 2) (τ₁.restrictScalars K) :
          𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out) -
        ((lubinTateChar hπ hchar hcard f K T (n + 2) (τ₂.restrictScalars K) :
          𝒪[K₀] ⧸ Ideal.span {π ^ (n + 2)}).out) ∈ Ideal.span {π ^ (n + 2)} := by
      convert (Ideal.span {π ^ (n + 2)}).sub_mem h1 h2 using 1
      ring
    rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] at hdiff
    have heq' : τ₁.restrictScalars K = τ₂.restrictScalars K :=
      (lubinTateChar hπ hchar hcard f K T (n + 2)).injective (Units.ext hdiff)
    exact AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun heq' x
  have _ : Finite (𝒪[K₀] ⧸ Ideal.span {π}) := by
    simpa using finite_quotient_span_pow hπ hcard 1
  let _ : Fintype (𝒪[K₀] ⧸ Ideal.span {π}) := Fintype.ofFinite _
  have hcard_gal : Fintype.card (L₂ ≃ₐ[L₁] L₂) = Fintype.card (𝒪[K₀] ⧸ Ideal.span {π}) := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank L₁ L₂]
    have hmul := Module.finrank_mul_finrank K L₁ L₂
    rw [finrank_divisionField_succ hπ hr hchar hcard f K T n,
      finrank_divisionField_succ hπ hr hchar hcard f K T (n + 1), pow_succ'] at hmul
    have hne : (p ^ r) ^ n * (p ^ r - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
        (Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hr.ne')).ne'
    have hfin : Module.finrank L₁ L₂ = p ^ r := mul_left_cancel₀ hne (by linear_combination hmul)
    have hnat : Nat.card (𝒪[K₀] ⧸ Ideal.span {π}) = p ^ r := by
      simpa using natCard_quotient_span_pow hπ hcard 1
    rw [hfin, hnat]
  exact Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, hcard_gal⟩)

private lemma galoisEquivResidueSucc_spec
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))]
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [TopologicalSpace ↥(divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    [Algebra ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower K ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2)) Ω]
    [ValuativeExtension ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    (τ : divisionField K T (n + 2) ≃ₐ[divisionField K T (n + 1)] divisionField K T (n + 2)) :
    (τ (divisionFieldGen K T (n + 2) : divisionField K T (n + 2)) :
        divisionField K T (n + 2)) =
      (torsionPoint f K T (n + 2)
        (1 + π ^ (n + 1) * (galoisEquivResidueSucc hπ hchar hcard f K T n τ).out) :
        divisionField K T (n + 2)) := by
  let L₂ := divisionField K T (n + 2)
  have _ : IsScalarTower K₀ L₂ Ω := isScalarTower_K0_divisionField_Omega_local K T (n + 2)
  have hspec := (galoisResidueSucc_exists hπ hchar hcard f K T n τ).choose_spec
  have he : galoisEquivResidueSucc hπ hchar hcard f K T n τ =
      galoisResidueSuccFun hπ hchar hcard f K T n τ := rfl
  rw [he]
  change (τ.restrictScalars K (divisionFieldGen K T (n + 2) : L₂) : L₂) =
    (torsionPoint f K T (n + 2)
      (1 + π ^ (n + 1) * (galoisResidueSuccFun hπ hchar hcard f K T n τ).out) : L₂)
  rw [lubinTateChar_smul_divisionFieldGen hπ hchar hcard f K T (n + 2) (τ.restrictScalars K)]
  exact congrArg (fun z : 𝒪[L₂] ↦ (z : L₂))
    ((torsionPoint_eq_iff hπ f K T (n + 2) _ _).2 (Ideal.mem_span_singleton.1 hspec))

/-- Additive trace formula at step `n + 1` to `n + 2` of the Lubin-Tate division tower. -/
theorem trace_evalAt_succ_eq_sum_torsion
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))]
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [TopologicalSpace ↥(divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    [Algebra ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower K ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2)) Ω]
    [ValuativeExtension ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [Fintype (𝒪[K₀] ⧸ Ideal.span {π})]
    (g : PowerSeries 𝒪[K]) :
    algebraMap 𝒪[↥(divisionField K T (n + 1))] 𝒪[↥(divisionField K T (n + 2))]
      (Algebra.trace 𝒪[↥(divisionField K T (n + 1))] 𝒪[↥(divisionField K T (n + 2))]
        (evalAtHom (divisionFieldGen_mem_maximalIdeal K T (n + 2)) g)) =
      ∑ b : 𝒪[K₀] ⧸ Ideal.span {π},
        evalAtHom (torsionPoint_mem_maximalIdeal f K T (n + 2)
          (1 + π ^ (n + 1) * Quotient.out b)) g := by
  let L₁ := divisionField K T (n + 1)
  let L₂ := divisionField K T (n + 2)
  have _ : Module.Finite K L₁ := finite_divisionField K T (n + 1)
  have _ : Module.Finite K L₂ := finite_divisionField K T (n + 2)
  have _ : Module.Finite L₁ L₂ := Module.Finite.of_restrictScalars_finite K L₁ L₂
  have _ : IsGalois K L₂ := isGalois_divisionField hπ hchar hcard f K T (n + 2)
  have _ : IsGalois L₁ L₂ := IsGalois.tower_top_of_isGalois K L₁ L₂
  have _ : IsScalarTower 𝒪[K] L₁ L₂ :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K] K L₁, IsScalarTower.algebraMap_apply 𝒪[K] K L₂,
        ← IsScalarTower.algebraMap_apply K L₁ L₂]
  let e := galoisEquivResidueSucc hπ hchar hcard f K T n
  rw [TauCeti.algebraMap_trace_integerRing_eq_sum_automorphisms]
  refine Finset.sum_bij (fun τ _ ↦ e τ) (fun _ _ ↦ Finset.mem_univ _)
    (fun τ₁ _ τ₂ _ h ↦ e.injective h)
    (fun b _ ↦ ⟨e.symm b, Finset.mem_univ _, e.apply_symm_apply b⟩) fun τ _ ↦ ?_
  rw [evalAtHom_smul_algEquiv τ (divisionFieldGen_mem_maximalIdeal K T (n + 2)) g]
  refine evalAtHom_congr _ (torsionPoint_mem_maximalIdeal f K T (n + 2) _) ?_ g
  apply Subtype.ext
  rw [AlgEquiv.coe_smul_integerRing]
  exact galoisEquivResidueSucc_spec hπ hchar hcard f K T n τ

private lemma evalAtHom_torsionPoint_out_zero
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω)
    [ValuativeRel ↥(divisionField K T 1)]
    [TopologicalSpace ↥(divisionField K T 1)]
    [IsNonarchimedeanLocalField ↥(divisionField K T 1)]
    [ValuativeExtension K ↥(divisionField K T 1)]
    [ValuativeExtension K₀ ↥(divisionField K T 1)]
    (g : PowerSeries 𝒪[K]) :
    evalAtHom (torsionPoint_mem_maximalIdeal f K T 1
        (Quotient.out (0 : 𝒪[K₀] ⧸ Ideal.span {π}))) g =
      algebraMap 𝒪[K] 𝒪[↥(divisionField K T 1)] g.constantCoeff := by
  have htp0 : torsionPoint f K T 1 (Quotient.out (0 : 𝒪[K₀] ⧸ Ideal.span {π})) = 0 := by
    rw [← torsionPoint_zero f K T 1, torsionPoint_eq_iff hπ f K T 1, sub_zero, pow_one,
      ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.mk_out]
  rw [evalAtHom_congr _ (Ideal.zero_mem 𝓂[↥(divisionField K T 1)]) htp0,
    evalAtHom_zero_eq_algebraMap_constantCoeff]

private lemma isUnit_of_ne_zero_quotient_span
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {π : 𝒪[K₀]} (hπ : Irreducible π)
    {a : 𝒪[K₀] ⧸ Ideal.span {π}} (ha : a ≠ 0) : IsUnit a := by
  have hna : a.out ∉ Ideal.span {π} := by
    intro hmem
    apply ha
    rw [← Ideal.Quotient.mk_out a, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  have hna' : a.out ∉ 𝓂[K₀] := by rwa [hπ.maximalIdeal_eq]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hna'
  simpa only [Ideal.Quotient.mk_out] using hna'.map (Ideal.Quotient.mk (Ideal.span {π}))

private lemma constantCoeff_map_subst_f {K₀ : Type*} [Field K₀] [ValuativeRel K₀]
    {p r : ℕ} {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π) {K L₁ : Type*} [Field K] [ValuativeRel K]
    [Algebra K₀ K] [ValuativeExtension K₀ K]
    [Field L₁] [ValuativeRel L₁]
    [Algebra K L₁] [ValuativeExtension K L₁] (s : PowerSeries 𝒪[K]) :
    PowerSeries.constantCoeff
        (PowerSeries.map (algebraMap 𝒪[K] 𝒪[L₁])
          (s.subst (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])))) =
      algebraMap 𝒪[K] 𝒪[L₁] s.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]
  exact congrArg (algebraMap 𝒪[K] 𝒪[L₁])
    (constantCoeff_subst_eq_self_of_zero (map_algebraMap_f_constantCoeff (L := K) f) s)

/-- Compatibility of the Coleman norm constant term with the norm from level 1. -/
theorem norm_evalAtHom_divisionFieldGen_one
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω)
    [ValuativeRel ↥(divisionField K T 1)]
    [TopologicalSpace ↥(divisionField K T 1)]
    [IsNonarchimedeanLocalField ↥(divisionField K T 1)]
    [ValuativeExtension K ↥(divisionField K T 1)]
    [ValuativeExtension K₀ ↥(divisionField K T 1)]
    (g : PowerSeries 𝒪[K]) :
    g.constantCoeff *
      Algebra.norm 𝒪[K] (evalAtHom (divisionFieldGen_mem_maximalIdeal K T 1) g) =
      (colemanNorm hπ hchar hcard f K g).constantCoeff := by
  classical
  let L₁ := divisionField K T 1
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
  have _ : Finite (𝒪[K₀] ⧸ Ideal.span {π}) := by
    simpa using finite_quotient_span_pow hπ hcard 1
  let _ : Fintype (𝒪[K₀] ⧸ Ideal.span {π}) := Fintype.ofFinite _
  let _ : Fintype (𝒪[K₀] ⧸ Ideal.span {π})ˣ := Fintype.ofFinite _
  have _ : (Ideal.span {π}).IsMaximal := by rw [← hπ.maximalIdeal_eq]; infer_instance
  let _ := Ideal.Quotient.field (Ideal.span {π})
  apply algebraMap_integerRing_injective (K := K) (L := L₁)
  rw [map_mul, norm_evalAt_one_eq_prod_torsion hπ hchar hcard f K T g]
  have hcol := congrArg PowerSeries.constantCoeff
    (colemanNorm_subst_f_eq_prod_translateSeries hπ hchar hcard f K T g)
  have hLHS_col := constantCoeff_map_subst_f f (L₁ := L₁) (colemanNorm hπ hchar hcard f K g)
  have hRHS_col : PowerSeries.constantCoeff
      (∏ a : 𝒪[K₀] ⧸ Ideal.span {π},
        substMemMaximalIdeal (R := 𝒪[K]) (L := L₁)
          (mem_maximalIdeal_translateSeries f.formalGroup
            (torsionPoint_mem_maximalIdeal f K T 1 a.out)) g) =
      ∏ a : 𝒪[K₀] ⧸ Ideal.span {π},
        evalAtHom (torsionPoint_mem_maximalIdeal f K T 1 a.out) g := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [constantCoeff_substMemMaximalIdeal]
    exact evalAtHom_congr _ (torsionPoint_mem_maximalIdeal f K T 1 a.out)
      (constantCoeff_translateSeries f.formalGroup (torsionPoint_mem_maximalIdeal f K T 1 a.out)) g
  change PowerSeries.constantCoeff (PowerSeries.map (algebraMap 𝒪[K] 𝒪[L₁]) _) = _ at hcol
  rw [hLHS_col, hRHS_col] at hcol
  rw [hcol, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : 𝒪[K₀] ⧸ Ideal.span {π})),
    evalAtHom_torsionPoint_out_zero hπ f K T g]
  congr 1
  refine Finset.prod_bij (fun u _ ↦ (u : 𝒪[K₀] ⧸ Ideal.span {π}))
    (fun u _ ↦ Finset.mem_erase.2 ⟨u.ne_zero, Finset.mem_univ _⟩)
    (fun u₁ _ u₂ _ h ↦ Units.ext h)
    (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
  exact ⟨(isUnit_of_ne_zero_quotient_span hπ (Finset.mem_erase.1 ha).1).unit,
    Finset.mem_univ _, rfl⟩

/-- Compatibility of the Coleman trace constant term with the trace from level 1. -/
theorem trace_evalAtHom_divisionFieldGen_one
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω)
    [ValuativeRel ↥(divisionField K T 1)]
    [TopologicalSpace ↥(divisionField K T 1)]
    [IsNonarchimedeanLocalField ↥(divisionField K T 1)]
    [ValuativeExtension K ↥(divisionField K T 1)]
    [ValuativeExtension K₀ ↥(divisionField K T 1)]
    (g : PowerSeries 𝒪[K]) :
    g.constantCoeff +
      Algebra.trace 𝒪[K] 𝒪[↥(divisionField K T 1)]
        (evalAtHom (divisionFieldGen_mem_maximalIdeal K T 1) g) =
      (colemanTrace hπ hchar hcard f K g).constantCoeff := by
  classical
  let L₁ := divisionField K T 1
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
  have _ : Finite (𝒪[K₀] ⧸ Ideal.span {π}) := by
    simpa using finite_quotient_span_pow hπ hcard 1
  let _ : Fintype (𝒪[K₀] ⧸ Ideal.span {π}) := Fintype.ofFinite _
  let _ : Fintype (𝒪[K₀] ⧸ Ideal.span {π})ˣ := Fintype.ofFinite _
  have _ : (Ideal.span {π}).IsMaximal := by rw [← hπ.maximalIdeal_eq]; infer_instance
  let _ := Ideal.Quotient.field (Ideal.span {π})
  apply algebraMap_integerRing_injective (K := K) (L := L₁)
  rw [map_add, trace_evalAt_one_eq_sum_torsion hπ hchar hcard f K T g]
  have hcol := congrArg PowerSeries.constantCoeff
    (colemanTrace_subst_f_eq_sum_translateSeries hπ hchar hcard f K T g)
  have hLHS_col := constantCoeff_map_subst_f f (L₁ := L₁) (colemanTrace hπ hchar hcard f K g)
  have hRHS_col : PowerSeries.constantCoeff
      (∑ a : 𝒪[K₀] ⧸ Ideal.span {π},
        substMemMaximalIdeal (R := 𝒪[K]) (L := L₁)
          (mem_maximalIdeal_translateSeries f.formalGroup
            (torsionPoint_mem_maximalIdeal f K T 1 a.out)) g) =
      ∑ a : 𝒪[K₀] ⧸ Ideal.span {π},
        evalAtHom (torsionPoint_mem_maximalIdeal f K T 1 a.out) g := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [constantCoeff_substMemMaximalIdeal]
    exact evalAtHom_congr _ (torsionPoint_mem_maximalIdeal f K T 1 a.out)
      (constantCoeff_translateSeries f.formalGroup (torsionPoint_mem_maximalIdeal f K T 1 a.out)) g
  change PowerSeries.constantCoeff (PowerSeries.map (algebraMap 𝒪[K] 𝒪[L₁]) _) = _ at hcol
  rw [hLHS_col, hRHS_col] at hcol
  rw [hcol, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : 𝒪[K₀] ⧸ Ideal.span {π})),
    evalAtHom_torsionPoint_out_zero hπ f K T g]
  congr 1
  refine Finset.sum_bij (fun u _ ↦ (u : 𝒪[K₀] ⧸ Ideal.span {π}))
    (fun u _ ↦ Finset.mem_erase.2 ⟨u.ne_zero, Finset.mem_univ _⟩)
    (fun u₁ _ u₂ _ h ↦ Units.ext h)
    (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
  exact ⟨(isUnit_of_ne_zero_quotient_span hπ (Finset.mem_erase.1 ha).1).unit,
    Finset.mem_univ _, rfl⟩

private lemma isScalarTower_divisionField_int_tower
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    {f : FrobeniusSeries p r π} {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K]
    [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K]
    (T : LubinTateTower f Ω) (m n : ℕ)
    [ValuativeRel ↥(divisionField K T m)]
    [ValuativeExtension K ↥(divisionField K T m)]
    [ValuativeExtension K₀ ↥(divisionField K T m)]
    [ValuativeRel ↥(divisionField K T n)]
    [ValuativeExtension K ↥(divisionField K T n)]
    [ValuativeExtension K₀ ↥(divisionField K T n)]
    [Algebra ↥(divisionField K T m) ↥(divisionField K T n)]
    [IsScalarTower K ↥(divisionField K T m) ↥(divisionField K T n)]
    [ValuativeExtension ↥(divisionField K T m) ↥(divisionField K T n)] :
    IsScalarTower 𝒪[K] 𝒪[↥(divisionField K T m)] 𝒪[↥(divisionField K T n)] ∧
      IsScalarTower 𝒪[K] ↥(divisionField K T m) ↥(divisionField K T n) ∧
      IsScalarTower 𝒪[↥(divisionField K T m)] 𝒪[↥(divisionField K T n)]
        ↥(divisionField K T n) := by
  let Lm := divisionField K T m
  let Ln := divisionField K T n
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T m
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T n
  refine ⟨?_, ?_, ?_⟩
  · refine IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext ?_
    change algebraMap K Ln (x : K) = algebraMap Lm Ln (algebraMap K Lm (x : K))
    exact IsScalarTower.algebraMap_apply K Lm Ln (x : K)
  · refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    rw [IsScalarTower.algebraMap_apply 𝒪[K] K Ln, IsScalarTower.algebraMap_apply 𝒪[K] K Lm,
      IsScalarTower.algebraMap_apply K Lm Ln]
  · refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    exact IsScalarTower.algebraMap_apply 𝒪[Lm] Lm Ln x

private lemma evalAtHom_divisionFieldGen_succ_subst_f
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))]
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [TopologicalSpace ↥(divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    [Algebra ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower K ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2)) Ω]
    [ValuativeExtension ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    (s : PowerSeries 𝒪[K]) :
    evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 2))
        (divisionFieldGen_mem_maximalIdeal K T (n + 2))
        (s.subst (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))) =
      algebraMap 𝒪[↥(divisionField K T (n + 1))] 𝒪[↥(divisionField K T (n + 2))]
        (evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
          (divisionFieldGen_mem_maximalIdeal K T (n + 1)) s) := by
  let Ln1 := divisionField K T (n + 1)
  let Ln2 := divisionField K T (n + 2)
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T (n + 2)
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T (n + 1)
  have ⟨_, _, _⟩ := isScalarTower_divisionField_int_tower K T (n + 1) (n + 2)
  have _ : Module.Finite K Ln2 := finite_divisionField K T (n + 2)
  have _ : Algebra.IsAlgebraic Ln1 Ln2 := Algebra.IsAlgebraic.tower_top (K := K) Ln1
  have _ : IsScalarTower K₀ Ln2 Ω := isScalarTower_K0_divisionField_Omega_local K T (n + 2)
  have _ : Algebra.IsAlgebraic Ln2 Ω := Algebra.IsAlgebraic.tower_top (K := K₀) Ln2
  have _ : IsScalarTower 𝒪[K₀] 𝒪[K] Ln2 :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[Ln2] Ln2,
        IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[K] 𝒪[Ln2],
        ← IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[Ln2] Ln2]
  have hf_eq : evalAtHom (R := 𝒪[K]) (L := Ln2) (divisionFieldGen_mem_maximalIdeal K T (n + 2))
        (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])) =
      algebraMap 𝒪[Ln1] 𝒪[Ln2] (divisionFieldGen K T (n + 1)) := by
    rw [evalAtHom_map (R := 𝒪[K₀]) (S := 𝒪[K]) (L := Ln2)]
    apply Subtype.ext
    apply FaithfulSMul.algebraMap_injective Ln2 Ω
    change ((evalAtHom (R := 𝒪[K₀]) (L := Ln2) (divisionFieldGen_mem_maximalIdeal K T (n + 2))
        f.toPowerSeries : 𝒪[Ln2]) : Ω) =
      algebraMap Ln2 Ω (algebraMap Ln1 Ln2 (divisionFieldGen K T (n + 1) : Ln1))
    rw [evalAtHom_f_divisionFieldGen_succ K T (n + 1), ← IsScalarTower.algebraMap_apply Ln1 Ln2 Ω]
    exact (coe_coe_divisionFieldGen K T (n + 1)).symm
  have hmem : algebraMap 𝒪[Ln1] 𝒪[Ln2] (divisionFieldGen K T (n + 1)) ∈ 𝓂[Ln2] :=
    hf_eq ▸ evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero _
      (map_algebraMap_f_constantCoeff (L := K) f)
  rw [evalAtHom_subst _ (map_algebraMap_f_constantCoeff (L := K) f),
    evalAtHom_congr _ hmem hf_eq s,
    ← algebraMap_evalAtHom (divisionFieldGen_mem_maximalIdeal K T (n + 1)) hmem s]

private lemma withDivisionField1_le_succ2
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]}
    (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    {P : Prop}
    (h : ∀ [ValuativeRel ↥(divisionField K T 1)] [TopologicalSpace ↥(divisionField K T 1)]
      [IsNonarchimedeanLocalField ↥(divisionField K T 1)]
      [ValuativeExtension K ↥(divisionField K T 1)]
      [ValuativeExtension K₀ ↥(divisionField K T 1)]
      [Algebra ↥(divisionField K T 1) ↥(divisionField K T (n + 2))]
      [IsScalarTower K ↥(divisionField K T 1) ↥(divisionField K T (n + 2))]
      [IsScalarTower ↥(divisionField K T 1) ↥(divisionField K T (n + 2)) Ω]
      [ValuativeExtension ↥(divisionField K T 1) ↥(divisionField K T (n + 2))]
      [IsScalarTower 𝒪[K] 𝒪[↥(divisionField K T 1)] 𝒪[↥(divisionField K T (n + 2))]]
      [IsScalarTower 𝒪[K] ↥(divisionField K T 1) ↥(divisionField K T (n + 2))]
      [IsScalarTower 𝒪[↥(divisionField K T 1)] 𝒪[↥(divisionField K T (n + 2))]
        ↥(divisionField K T (n + 2))], P) : P := by
  let L₁ := divisionField K T 1
  let Ln2 := divisionField K T (n + 2)
  have _ : Module.Finite K L₁ := finite_divisionField K T 1
  have _ : Module.Finite K Ln2 := finite_divisionField K T (n + 2)
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω L₁
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω L₁
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω L₁
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω L₁
  have _ : ValuativeExtension K₀ L₁ := ValuativeExtension.trans K₀ K L₁
  let _ : Algebra L₁ Ln2 := (divisionFieldIncl K T (by omega : 1 ≤ n + 2)).toRingHom.toAlgebra
  have _ : IsScalarTower K L₁ Ln2 := isScalarTower_divisionField K T (by omega : 1 ≤ n + 2)
  have _ : IsScalarTower L₁ Ln2 Ω := isScalarTower_divisionField_Omega K T (by omega : 1 ≤ n + 2)
  have _ : ValuativeExtension L₁ Ln2 := by
    have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) L₁
    have _ := IntermediateField.valuativeExtension (K := K) (Ω := Ω) Ln2
    refine ⟨fun {a b} ↦ ?_⟩
    rw [← ValuativeExtension.vle_iff_vle (A := Ln2) (B := Ω),
      ← ValuativeExtension.vle_iff_vle (A := L₁) (B := Ω)]
    rfl
  have ⟨_, _, _⟩ := isScalarTower_divisionField_int_tower K T 1 (n + 2)
  exact h

private lemma evalAtHom_map_translateSeries_torsionPoint_one
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T 1)]
    [TopologicalSpace ↥(divisionField K T 1)]
    [IsNonarchimedeanLocalField ↥(divisionField K T 1)]
    [ValuativeExtension K ↥(divisionField K T 1)]
    [ValuativeExtension K₀ ↥(divisionField K T 1)]
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [TopologicalSpace ↥(divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    [Algebra ↥(divisionField K T 1) ↥(divisionField K T (n + 2))]
    [IsScalarTower K ↥(divisionField K T 1) ↥(divisionField K T (n + 2))]
    [IsScalarTower ↥(divisionField K T 1) ↥(divisionField K T (n + 2)) Ω]
    [ValuativeExtension ↥(divisionField K T 1) ↥(divisionField K T (n + 2))]
    [IsScalarTower 𝒪[K] ↥(divisionField K T 1) ↥(divisionField K T (n + 2))]
    (b : 𝒪[K₀] ⧸ Ideal.span {π}) (g : PowerSeries 𝒪[K]) :
    have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
    have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T (n + 2)
    evalAtHom (R := 𝒪[↥(divisionField K T (n + 2))]) (L := divisionField K T (n + 2))
        (divisionFieldGen_mem_maximalIdeal K T (n + 2))
        ((substMemMaximalIdeal (R := 𝒪[K]) (L := divisionField K T 1)
          (mem_maximalIdeal_translateSeries f.formalGroup
            (torsionPoint_mem_maximalIdeal f K T 1 b.out)) g).map
          (algebraMap 𝒪[↥(divisionField K T 1)] 𝒪[↥(divisionField K T (n + 2))])) =
      evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 2))
        (torsionPoint_mem_maximalIdeal f K T (n + 2) (1 + π ^ (n + 1) * b.out)) g := by
  dsimp only
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T (n + 2)
  let L₁ := divisionField K T 1
  let Ln2 := divisionField K T (n + 2)
  have _ : Module.Finite K Ln2 := finite_divisionField K T (n + 2)
  have _ : Algebra.IsAlgebraic L₁ Ln2 := Algebra.IsAlgebraic.tower_top (K := K) L₁
  have _ : IsScalarTower 𝒪[K₀] L₁ Ln2 :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ Ln2, IsScalarTower.algebraMap_apply K₀ K Ln2,
        IsScalarTower.algebraMap_apply K L₁ Ln2, ← IsScalarTower.algebraMap_apply K₀ K L₁,
        ← IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ L₁]
  have htp_eq : algebraMap 𝒪[L₁] 𝒪[Ln2] (torsionPoint f K T 1 b.out) =
      torsionPoint f K T (n + 2) (π ^ (n + 1) * b.out) := by
    apply Subtype.ext
    apply FaithfulSMul.algebraMap_injective Ln2 Ω
    have hcoe : ((algebraMap 𝒪[L₁] 𝒪[Ln2] (torsionPoint f K T 1 b.out) : 𝒪[Ln2]) : Ω) =
        ((torsionPoint f K T 1 b.out : 𝒪[L₁]) : Ω) := by
      change algebraMap Ln2 Ω
          ((algebraMap 𝒪[L₁] 𝒪[Ln2] (torsionPoint f K T 1 b.out) : 𝒪[Ln2]) : Ln2) = _
      rw [show ((algebraMap 𝒪[L₁] 𝒪[Ln2] (torsionPoint f K T 1 b.out) : 𝒪[Ln2]) : Ln2) =
          algebraMap L₁ Ln2 (torsionPoint f K T 1 b.out : L₁) from rfl,
        ← IsScalarTower.algebraMap_apply L₁ Ln2 Ω]
      rfl
    exact hcoe.trans (coe_coe_torsionPoint_add_one_pi_pow f K T (n + 1) b.out).symm
  have htp_mem : algebraMap 𝒪[L₁] 𝒪[Ln2] (torsionPoint f K T 1 b.out) ∈ 𝓂[Ln2] :=
    htp_eq ▸ torsionPoint_mem_maximalIdeal f K T (n + 2) (π ^ (n + 1) * b.out)
  have htr_mem : algebraMap 𝒪[L₁] 𝒪[Ln2]
      (translateSeries f.formalGroup (torsionPoint_mem_maximalIdeal f K T 1 b.out)).constantCoeff ∈
      𝓂[Ln2] := by
    rw [constantCoeff_translateSeries]
    exact htp_mem
  have htr_eq : (translateSeries f.formalGroup
        (torsionPoint_mem_maximalIdeal f K T 1 b.out)).map (algebraMap 𝒪[L₁] 𝒪[Ln2]) =
      translateSeries f.formalGroup
        (torsionPoint_mem_maximalIdeal f K T (n + 2) (π ^ (n + 1) * b.out)) := by
    rw [map_translateSeries f.formalGroup (torsionPoint_mem_maximalIdeal f K T 1 b.out) htp_mem]
    exact translateSeries_congr f.formalGroup htp_mem _ htp_eq
  rw [map_substMemMaximalIdeal _ htr_mem g,
    substMemMaximalIdeal_congr _
      (mem_maximalIdeal_translateSeries f.formalGroup
        (torsionPoint_mem_maximalIdeal f K T (n + 2) (π ^ (n + 1) * b.out)))
      htr_eq g,
    evalAtHom_substMemMaximalIdeal_translateSeries_divisionFieldGen_succ f K T (n + 1) b.out g]

private lemma map_subst_f_divisionField1_succ
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} {π : 𝒪[K₀]} (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] (K : Type*) [Field K] [ValuativeRel K]
    [Algebra K₀ K] [Algebra K Ω]
    [ValuativeExtension K₀ K]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T 1)]
    [ValuativeExtension K ↥(divisionField K T 1)]
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [Algebra ↥(divisionField K T 1) ↥(divisionField K T (n + 2))]
    [ValuativeExtension ↥(divisionField K T 1) ↥(divisionField K T (n + 2))]
    [IsScalarTower 𝒪[K] 𝒪[↥(divisionField K T 1)] 𝒪[↥(divisionField K T (n + 2))]]
    (s : PowerSeries 𝒪[K]) :
    PowerSeries.map (algebraMap 𝒪[K] 𝒪[↥(divisionField K T (n + 2))])
        (s.subst (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))) =
      PowerSeries.map (algebraMap 𝒪[↥(divisionField K T 1)] 𝒪[↥(divisionField K T (n + 2))])
        ((s.subst (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))).map
          (algebraMap 𝒪[K] 𝒪[↥(divisionField K T 1)])) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  change (algebraMap 𝒪[K] 𝒪[↥(divisionField K T (n + 2))]) _ =
    (algebraMap 𝒪[↥(divisionField K T 1)] 𝒪[↥(divisionField K T (n + 2))])
      (PowerSeries.coeff k
        (PowerSeries.map (algebraMap 𝒪[K] 𝒪[↥(divisionField K T 1)])
          (s.subst (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K])))))
  rw [PowerSeries.coeff_map]
  exact IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[↥(divisionField K T 1)]
    𝒪[↥(divisionField K T (n + 2))] _

private lemma colemanNorm_evalAtHom_succ_eq_prod
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [TopologicalSpace ↥(divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    [Fintype (𝒪[K₀] ⧸ Ideal.span {π})] (g : PowerSeries 𝒪[K]) :
    evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 2))
        (divisionFieldGen_mem_maximalIdeal K T (n + 2))
        ((colemanNorm hπ hchar hcard f K g).subst
          (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))) =
      ∏ b : 𝒪[K₀] ⧸ Ideal.span {π},
        evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 2))
          (torsionPoint_mem_maximalIdeal f K T (n + 2) (1 + π ^ (n + 1) * b.out)) g := by
  refine withDivisionField1_le_succ2 f K T n
    fun [ValuativeRel _] [TopologicalSpace _] [IsNonarchimedeanLocalField _]
      [ValuativeExtension K _] [ValuativeExtension K₀ _] [Algebra _ _] [IsScalarTower K _ _]
      [IsScalarTower _ _ Ω] [ValuativeExtension _ _] [IsScalarTower 𝒪[K] _ _]
      [IsScalarTower 𝒪[K] _ _] [IsScalarTower _ _ _] ↦ ?_
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T (n + 2)
  have hcol_map : PowerSeries.map (algebraMap 𝒪[K] 𝒪[↥(divisionField K T (n + 2))])
        ((colemanNorm hπ hchar hcard f K g).subst
          (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))) =
      ∏ a : 𝒪[K₀] ⧸ Ideal.span {π},
        PowerSeries.map (algebraMap 𝒪[↥(divisionField K T 1)] 𝒪[↥(divisionField K T (n + 2))])
          (substMemMaximalIdeal (R := 𝒪[K]) (L := divisionField K T 1)
            (mem_maximalIdeal_translateSeries f.formalGroup
              (torsionPoint_mem_maximalIdeal f K T 1 a.out)) g) := by
    rw [map_subst_f_divisionField1_succ f K T n,
      colemanNorm_subst_f_eq_prod_translateSeries hπ hchar hcard f K T g, map_prod]
  have hev := congrArg (evalAtHom (R := 𝒪[↥(divisionField K T (n + 2))])
    (L := divisionField K T (n + 2)) (divisionFieldGen_mem_maximalIdeal K T (n + 2))) hcol_map
  rw [evalAtHom_map (R := 𝒪[K]) (S := 𝒪[↥(divisionField K T (n + 2))])
    (L := divisionField K T (n + 2)), map_prod] at hev
  rw [hev]
  exact Finset.prod_congr rfl fun b _ ↦
    evalAtHom_map_translateSeries_torsionPoint_one f K T n b g

private lemma colemanTrace_evalAtHom_succ_eq_sum
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [TopologicalSpace ↥(divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    [Fintype (𝒪[K₀] ⧸ Ideal.span {π})] (g : PowerSeries 𝒪[K]) :
    evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 2))
        (divisionFieldGen_mem_maximalIdeal K T (n + 2))
        ((colemanTrace hπ hchar hcard f K g).subst
          (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))) =
      ∑ b : 𝒪[K₀] ⧸ Ideal.span {π},
        evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 2))
          (torsionPoint_mem_maximalIdeal f K T (n + 2) (1 + π ^ (n + 1) * b.out)) g := by
  refine withDivisionField1_le_succ2 f K T n
    fun [ValuativeRel _] [TopologicalSpace _] [IsNonarchimedeanLocalField _]
      [ValuativeExtension K _] [ValuativeExtension K₀ _] [Algebra _ _] [IsScalarTower K _ _]
      [IsScalarTower _ _ Ω] [ValuativeExtension _ _] [IsScalarTower 𝒪[K] _ _]
      [IsScalarTower 𝒪[K] _ _] [IsScalarTower _ _ _] ↦ ?_
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T 1
  have ⟨_, _, _⟩ := isScalarTower_K_divisionField_int K T (n + 2)
  have hcol_map : PowerSeries.map (algebraMap 𝒪[K] 𝒪[↥(divisionField K T (n + 2))])
        ((colemanTrace hπ hchar hcard f K g).subst
          (f.toPowerSeries.map (algebraMap 𝒪[K₀] 𝒪[K]))) =
      ∑ a : 𝒪[K₀] ⧸ Ideal.span {π},
        PowerSeries.map (algebraMap 𝒪[↥(divisionField K T 1)] 𝒪[↥(divisionField K T (n + 2))])
          (substMemMaximalIdeal (R := 𝒪[K]) (L := divisionField K T 1)
            (mem_maximalIdeal_translateSeries f.formalGroup
              (torsionPoint_mem_maximalIdeal f K T 1 a.out)) g) := by
    rw [map_subst_f_divisionField1_succ f K T n,
      colemanTrace_subst_f_eq_sum_translateSeries hπ hchar hcard f K T g, map_sum]
  have hev := congrArg (evalAtHom (R := 𝒪[↥(divisionField K T (n + 2))])
    (L := divisionField K T (n + 2)) (divisionFieldGen_mem_maximalIdeal K T (n + 2))) hcol_map
  rw [evalAtHom_map (R := 𝒪[K]) (S := 𝒪[↥(divisionField K T (n + 2))])
    (L := divisionField K T (n + 2)), map_sum] at hev
  rw [hev]
  exact Finset.sum_congr rfl fun b _ ↦
    evalAtHom_map_translateSeries_torsionPoint_one f K T n b g

/-- Compatibility of `colemanNorm` with the step `n + 1` to `n + 2` norm in the division tower:
`N_{K_{n+2}/K_{n+1}}(g(v_{n+2})) = (N_f g)(v_{n+1})`. -/
theorem norm_evalAtHom_divisionFieldGen_succ
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))]
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [TopologicalSpace ↥(divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    [Algebra ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower K ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2)) Ω]
    [ValuativeExtension ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    (g : PowerSeries 𝒪[K]) :
    Algebra.norm 𝒪[↥(divisionField K T (n + 1))]
        (evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 2))
          (divisionFieldGen_mem_maximalIdeal K T (n + 2)) g) =
      evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1))
        (colemanNorm hπ hchar hcard f K g) := by
  classical
  let Ln1 := divisionField K T (n + 1)
  let Ln2 := divisionField K T (n + 2)
  have _ : Finite (𝒪[K₀] ⧸ Ideal.span {π}) := by
    simpa using finite_quotient_span_pow hπ hcard 1
  let _ : Fintype (𝒪[K₀] ⧸ Ideal.span {π}) := Fintype.ofFinite _
  apply algebraMap_integerRing_injective (K := Ln1) (L := Ln2)
  rw [norm_evalAt_succ_eq_prod_torsion hπ hchar hcard f K T n g,
    ← evalAtHom_divisionFieldGen_succ_subst_f f K T n (colemanNorm hπ hchar hcard f K g),
    colemanNorm_evalAtHom_succ_eq_prod hπ hchar hcard f K T n g]

/-- Compatibility of `colemanTrace` with the step `n + 1` to `n + 2` trace in the division tower:
`Tr_{K_{n+2}/K_{n+1}}(g(v_{n+2})) = (Tr_f g)(v_{n+1})`. -/
theorem trace_evalAtHom_divisionFieldGen_succ
    {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π] (f : FrobeniusSeries p r π)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω]
    [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic K₀ Ω]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (n : ℕ)
    [ValuativeRel ↥(divisionField K T (n + 1))]
    [TopologicalSpace ↥(divisionField K T (n + 1))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 1))]
    [ValuativeExtension K ↥(divisionField K T (n + 1))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 1))]
    [ValuativeRel ↥(divisionField K T (n + 2))]
    [TopologicalSpace ↥(divisionField K T (n + 2))]
    [IsNonarchimedeanLocalField ↥(divisionField K T (n + 2))]
    [ValuativeExtension K ↥(divisionField K T (n + 2))]
    [ValuativeExtension K₀ ↥(divisionField K T (n + 2))]
    [Algebra ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower K ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    [IsScalarTower ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2)) Ω]
    [ValuativeExtension ↥(divisionField K T (n + 1)) ↥(divisionField K T (n + 2))]
    (g : PowerSeries 𝒪[K]) :
    Algebra.trace 𝒪[↥(divisionField K T (n + 1))] 𝒪[↥(divisionField K T (n + 2))]
        (evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 2))
          (divisionFieldGen_mem_maximalIdeal K T (n + 2)) g) =
      evalAtHom (R := 𝒪[K]) (L := divisionField K T (n + 1))
        (divisionFieldGen_mem_maximalIdeal K T (n + 1))
        (colemanTrace hπ hchar hcard f K g) := by
  classical
  let Ln1 := divisionField K T (n + 1)
  let Ln2 := divisionField K T (n + 2)
  have _ : Finite (𝒪[K₀] ⧸ Ideal.span {π}) := by
    simpa using finite_quotient_span_pow hπ hcard 1
  let _ : Fintype (𝒪[K₀] ⧸ Ideal.span {π}) := Fintype.ofFinite _
  apply algebraMap_integerRing_injective (K := Ln1) (L := Ln2)
  rw [trace_evalAt_succ_eq_sum_torsion hπ hchar hcard f K T n g,
    ← evalAtHom_divisionFieldGen_succ_subst_f f K T n (colemanTrace hπ hchar hcard f K g),
    colemanTrace_evalAtHom_succ_eq_sum hπ hchar hcard f K T n g]

end PaperLib.LubinTate
