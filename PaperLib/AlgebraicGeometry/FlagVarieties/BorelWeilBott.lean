module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Basic

import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement

/-!
# Shifted Weyl Action, Demazure Reflection, and Bott's Regularity Theorem

This module develops the integral shifted (dot) Weyl action on the weight lattice of a finite root
datum over `ℤ` without dividing by `2`, proves Demazure's rank-one reflection skew-symmetry and
longest-word alternation, and establishes Bott's Weyl-orbit regularity and Demazure
Euler-characteristic dichotomy theorem together with concrete rank-one `sl₂` (`A₁`) witnesses on
the singular wall and regular negative chamber.

## Main declarations

* `RootPairing.integralDotAction`, `RootPairing.integralDotActionPerm`,
  `RootPairing.two_smul_integralDotAction_add_twoWeylVector`, `RootPairing.integralDotAction_one`,
  `RootPairing.integralDotAction_mul`, `RootPairing.integralDotAction_ofIdx`,
  `RootPairing.coroot'_integralDotAction_ofIdx`.
* `RootPairing.demazureOperator_single_integralDotAction_ofIdx`,
  `RootPairing.prod_map_demazureOperator_single_integralDotAction`.
* `RootPairing.integralDotAction_notMem_dominantChamber_of_singular`,
  `RootPairing.prod_map_demazureOperator_single_eq_zero_of_singular`,
  `RootPairing.bott_singular_vanishing`,
  `RootPairing.existsUnique_integralDotAction_mem_dominantChamber_of_regular`,
  `RootPairing.length_eq_ncard_neg_coroot'_of_integralDotAction_mem_dominantChamber`,
  `RootPairing.prod_map_demazureOperator_single_eq_of_integralDotAction_mem_dominantChamber`,
  `RootPairing.bott_regular_orbit_and_euler_characteristic`.
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra

section IntegralDotAction

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  (P : RootPairing ι ℤ M N) [Finite ι] (b : P.Base)

/-- The **integral shifted (dot) Weyl action** on the weight lattice `M` of a finite root datum
over `ℤ`: `w ⬝ λ = w • λ - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i`. -/
def integralDotAction (w : P.weylGroup) (lam : M) : M :=
  w • lam - ∑ i ∈ TauCeti.inversionsFinset P b w⁻¹, P.root i

/-- Unfolds `RootPairing.integralDotAction`. -/
theorem integralDotAction_def (w : P.weylGroup) (lam : M) :
    P.integralDotAction b w lam = w • lam - ∑ i ∈ TauCeti.inversionsFinset P b w⁻¹, P.root i := by
  rw [integralDotAction]

/-- Doubling `RootPairing.integralDotAction` and adding `2ρ` (`TauCeti.twoWeylVector`) intertwines
the integral dot action with the linear Weyl action on `2 • lam + 2ρ`. -/
theorem two_smul_integralDotAction_add_twoWeylVector (w : P.weylGroup) (lam : M) :
    (2 : ℤ) • P.integralDotAction b w lam + TauCeti.twoWeylVector P b =
      w • ((2 : ℤ) • lam + TauCeti.twoWeylVector P b) := by
  have h2rho := sub_eq_iff_eq_add.mp (TauCeti.smul_twoWeylVector_sub_twoWeylVector P b w)
  rw [integralDotAction_def, smul_add, h2rho, smul_comm w (2 : ℤ) lam]
  generalize w • lam = a
  generalize ∑ i ∈ TauCeti.inversionsFinset P b w⁻¹, P.root i = s
  module

/-- The identity element of the Weyl group acts trivially under `RootPairing.integralDotAction`. -/
@[simp, grind =]
theorem integralDotAction_one (lam : M) : P.integralDotAction b 1 lam = lam := by
  rw [integralDotAction_def, one_smul, inv_one, TauCeti.inversionsFinset_one, Finset.sum_empty,
    sub_zero]

/-- Group action law `(v * w) ⬝ λ = v ⬝ (w ⬝ λ)` for `RootPairing.integralDotAction`. -/
@[simp, grind =]
theorem integralDotAction_mul (v w : P.weylGroup) (lam : M) :
    P.integralDotAction b (v * w) lam =
      P.integralDotAction b v (P.integralDotAction b w lam) := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  refine smul_right_injective M (two_ne_zero : (2 : ℤ) ≠ 0) ?_
  refine add_right_cancel (b := TauCeti.twoWeylVector P b) ?_
  rw [P.two_smul_integralDotAction_add_twoWeylVector b (v * w) lam, mul_smul,
    ← P.two_smul_integralDotAction_add_twoWeylVector b w lam,
    P.two_smul_integralDotAction_add_twoWeylVector b v]

/-- Left inverse law `w⁻¹ ⬝ (w ⬝ λ) = λ` for `RootPairing.integralDotAction`. -/
@[simp, grind =]
theorem integralDotAction_inv_integralDotAction (w : P.weylGroup) (lam : M) :
    P.integralDotAction b w⁻¹ (P.integralDotAction b w lam) = lam := by
  rw [← integralDotAction_mul, inv_mul_cancel, integralDotAction_one]

/-- Right inverse law `w ⬝ (w⁻¹ ⬝ λ) = λ` for `RootPairing.integralDotAction`. -/
@[simp, grind =]
theorem integralDotAction_integralDotAction_inv (w : P.weylGroup) (lam : M) :
    P.integralDotAction b w (P.integralDotAction b w⁻¹ lam) = lam := by
  rw [← integralDotAction_mul, mul_inv_cancel, integralDotAction_one]

/-- `RootPairing.integralDotAction` packaged as a group homomorphism into `Equiv.Perm M`. -/
def integralDotActionPerm : P.weylGroup →* _root_.Equiv.Perm M where
  toFun w :=
    { toFun := P.integralDotAction b w
      invFun := P.integralDotAction b w⁻¹
      left_inv := P.integralDotAction_inv_integralDotAction b w
      right_inv := P.integralDotAction_integralDotAction_inv b w }
  map_one' := _root_.Equiv.ext (P.integralDotAction_one b)
  map_mul' v w := _root_.Equiv.ext (P.integralDotAction_mul b v w)

/-- Evaluates `RootPairing.integralDotActionPerm` at `w` and `lam`. -/
@[simp, grind =]
theorem integralDotActionPerm_apply (w : P.weylGroup) (lam : M) :
    P.integralDotActionPerm b w lam = P.integralDotAction b w lam := (rfl)

/-- Evaluates the inverse permutation `(P.integralDotActionPerm b w).symm` as `w⁻¹ ⬝ lam`. -/
@[simp, grind =]
theorem integralDotActionPerm_symm_apply (w : P.weylGroup) (lam : M) :
    (P.integralDotActionPerm b w).symm lam = P.integralDotAction b w⁻¹ lam := (rfl)

/-- Multiplication by `TauCeti.weylDenominator P b` is left-regular on `ℤ[M]`. -/
theorem isLeftRegular_weylDenominator : IsLeftRegular (TauCeti.weylDenominator P b) := by
  rw [TauCeti.weylDenominator_def]
  exact IsLeftRegular.prod fun i _ ↦ P.isLeftRegular_one_sub_single_neg_root i

end IntegralDotAction

section DemazureAndBott

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  (P : RootPairing ι ℤ M N) [Finite ι] (b : P.Base) [P.IsReduced]

/-- Simple-reflection formula `s_i ⬝ λ = λ - (⟨λ, α_i^∨⟩ + 1) • α_i` for `i ∈ b.support`. -/
theorem integralDotAction_ofIdx {i : ι} (hi : i ∈ b.support) (lam : M) :
    P.integralDotAction b (weylGroup.ofIdx P i) lam =
      lam - (P.coroot' i lam + 1) • P.root i := by
  rw [integralDotAction_def, weylGroup.ofIdx_inv_eq, TauCeti.inversionsFinset_ofIdx P b hi,
    Finset.sum_singleton, weylGroup.ofIdx_smul, Equiv.reflection_smul, P.reflection_apply,
    add_smul, one_smul]
  abel

/-- Pairing `s_i ⬝ λ` against the simple coroot `α_i^∨` yields `-⟨λ, α_i^∨⟩ - 2`. -/
theorem coroot'_integralDotAction_ofIdx {i : ι} (hi : i ∈ b.support) (lam : M) :
    P.coroot' i (P.integralDotAction b (weylGroup.ofIdx P i) lam) = -P.coroot' i lam - 2 := by
  rw [P.integralDotAction_ofIdx b hi, map_sub, map_zsmul, root_coroot'_eq_pairing, pairing_same,
    smul_eq_mul]
  ring

/-- A simple reflection fixes `λ` under `integralDotAction` iff `⟨λ, α_i^∨⟩ = -1`. -/
theorem integralDotAction_ofIdx_eq_self_iff {i : ι} (hi : i ∈ b.support) (lam : M) :
    P.integralDotAction b (weylGroup.ofIdx P i) lam = lam ↔ P.coroot' i lam = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (P.coroot' i) h
    rw [P.coroot'_integralDotAction_ofIdx b hi] at hc
    omega
  · rw [P.integralDotAction_ofIdx b hi, h, neg_add_cancel, zero_smul, sub_zero]

/-- **Demazure's rank-one reflection identity**: for `i ∈ b.support`,
`D_i(e^{s_i ⬝ λ}) = -D_i(e^λ)`. -/
theorem demazureOperator_single_integralDotAction_ofIdx {i : ι} (hi : i ∈ b.support) (lam : M) :
    P.demazureOperator i (single (P.integralDotAction b (weylGroup.ofIdx P i) lam) 1) =
      -P.demazureOperator i (single lam 1) := by
  have hdot : P.integralDotAction b (weylGroup.ofIdx P i) lam = P.reflection i lam - P.root i := by
    rw [P.integralDotAction_ofIdx b hi, P.reflection_apply, add_smul, one_smul]
    abel
  have hrefl : P.reflection i (P.reflection i lam - P.root i) = lam + P.root i := by
    rw [P.reflection_apply, map_sub, P.coroot'_reflection_self, root_coroot'_eq_pairing,
      pairing_same, P.reflection_apply]
    module
  refine (P.demazureOperator_eq_iff i).mpr ?_
  rw [mul_neg, P.one_sub_single_neg_root_mul_demazureOperator i (single lam 1), hdot]
  simp only [mapDomainRingEquiv_single, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
    hrefl, single_mul_single, mul_one]
  have h1 : -P.root i + P.reflection i lam = P.reflection i lam - P.root i := by abel
  have h2 : -P.root i + (lam + P.root i) = lam := by abel
  rw [h1, h2]
  abel

/-- **Longest-word Demazure alternation under the integral dot action**: for any reduced word `ω`
of a longest Weyl element `w_0`, `D_{w_0}(e^{w ⬝ λ}) = sgn(w) • D_{w_0}(e^λ)`. -/
theorem prod_map_demazureOperator_single_integralDotAction {ω : List b.support}
    (hω : (TauCeti.weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (TauCeti.weylCoxeterSystem P b).IsLeftDescent
      ((TauCeti.weylCoxeterSystem P b).wordProd ω) i)
    (w : P.weylGroup) (lam : M) :
    (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single (P.integralDotAction b w lam) 1) =
      (TauCeti.weylSign P b w : ℤ) •
        (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single lam 1) := by
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  refine P.isLeftRegular_weylDenominator b ?_
  dsimp only
  rw [mul_smul_comm, weylDenominator_mul_prod_map_demazureOperator_single P b hω hdesc,
    weylDenominator_mul_prod_map_demazureOperator_single P b hω hdesc, Finset.smul_sum]
  simp_rw [← integralDotAction_def P b]
  refine Fintype.sum_equiv (_root_.Equiv.mulRight w) _ _ fun u ↦ ?_
  rw [_root_.Equiv.coe_mulRight, integralDotAction_mul, smul_smul, map_mul, Units.val_mul,
    mul_left_comm, Int.units_coe_mul_self, mul_one]

private lemma two_smul_add_twoWeylVector_mem_openDominantChamber {mu : M}
    (hmu : mu ∈ P.dominantChamber b) :
    (2 : ℤ) • mu + TauCeti.twoWeylVector P b ∈ P.openDominantChamber b := by
  rw [P.mem_openDominantChamber]
  intro i hi
  have h0 := (P.mem_dominantChamber b mu).mp hmu i hi
  rw [map_add, map_zsmul, TauCeti.coroot'_twoWeylVector P b hi, smul_eq_mul]
  omega

private lemma eq_zero_of_two_smul_eq_zero {f : AddMonoidAlgebra ℤ M} (hf : (2 : ℤ) • f = 0) :
    f = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  have hm := congrArg (fun g : AddMonoidAlgebra ℤ M ↦ g.coeff m) hf
  have hm0 : (0 : AddMonoidAlgebra ℤ M).coeff m = 0 := rfl
  rw [coeff_smul_apply, smul_eq_mul, hm0] at hm
  omega

/-- **Bott's singular wall orbit exclusion**: if `⟨2 • λ + 2ρ, α^∨⟩ = 0` for some root `α`, then
no `w ∈ W` satisfies `w ⬝ λ ∈ P.dominantChamber b`. -/
theorem integralDotAction_notMem_dominantChamber_of_singular {lam : M}
    (hsing : ∃ α : ι, P.coroot' α ((2 : ℤ) • lam + TauCeti.twoWeylVector P b) = 0)
    (w : P.weylGroup) :
    P.integralDotAction b w lam ∉ P.dominantChamber b := by
  have := P.flip_isReduced
  intro hdom
  obtain ⟨α, hα⟩ := hsing
  have hopen := two_smul_add_twoWeylVector_mem_openDominantChamber P b hdom
  rw [P.two_smul_integralDotAction_add_twoWeylVector b w lam] at hopen
  have hreg :=
    (P.isRegularWeight_smul w _).mp (P.isRegularWeight_of_mem_openDominantChamber b hopen)
  exact (P.isRegularWeight_iff _).mp hreg α hα

/-- **Bott's singular wall Demazure Euler-characteristic vanishing**: for any reduced word `ω` of
a longest Weyl element `w_0`, if `⟨2 • λ + 2ρ, α^∨⟩ = 0` for some root `α`, then
`D_{w_0}(e^λ) = 0`. -/
theorem prod_map_demazureOperator_single_eq_zero_of_singular {ω : List b.support}
    (hω : (TauCeti.weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (TauCeti.weylCoxeterSystem P b).IsLeftDescent
      ((TauCeti.weylCoxeterSystem P b).wordProd ω) i)
    {lam : M} (hsing : ∃ α : ι, P.coroot' α ((2 : ℤ) • lam + TauCeti.twoWeylVector P b) = 0) :
    (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single lam 1) = 0 := by
  have := P.finite_weylGroup_of_base b
  have := P.flip_isReduced
  obtain ⟨u, hu⟩ :=
    P.exists_mem_dominantChamber_of_finite_weylGroup b
      ((2 : ℤ) • lam + TauCeti.twoWeylVector P b)
  set mu := P.integralDotAction b u lam
  have hmu_dom : (2 : ℤ) • mu + TauCeti.twoWeylVector P b ∈ P.dominantChamber b := by
    rwa [P.two_smul_integralDotAction_add_twoWeylVector b u lam]
  have hnot_open : (2 : ℤ) • mu + TauCeti.twoWeylVector P b ∉ P.openDominantChamber b := by
    intro hopen
    obtain ⟨α, hα⟩ := hsing
    rw [P.two_smul_integralDotAction_add_twoWeylVector b u lam] at hopen
    have hreg :=
      (P.isRegularWeight_smul u _).mp (P.isRegularWeight_of_mem_openDominantChamber b hopen)
    exact (P.isRegularWeight_iff _).mp hreg α hα
  rw [P.mem_openDominantChamber] at hnot_open
  push Not at hnot_open
  obtain ⟨i, hi, hle⟩ := hnot_open
  have hzero : P.coroot' i ((2 : ℤ) • mu + TauCeti.twoWeylVector P b) = 0 :=
    le_antisymm hle ((P.mem_dominantChamber b _).mp hmu_dom i hi)
  rw [map_add, map_zsmul, TauCeti.coroot'_twoWeylVector P b hi, smul_eq_mul] at hzero
  have hfix : P.integralDotAction b (weylGroup.ofIdx P i) mu = mu :=
    (P.integralDotAction_ofIdx_eq_self_iff b hi mu).mpr (by omega)
  have hskew := P.prod_map_demazureOperator_single_integralDotAction b hω hdesc
    (weylGroup.ofIdx P i) mu
  rw [hfix, TauCeti.weylSign_ofIdx] at hskew
  simp only [Units.val_neg, Units.val_one, neg_one_smul] at hskew
  have hmu_zero : (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single mu 1) = 0 :=
    eq_zero_of_two_smul_eq_zero (by rw [two_smul]; linear_combination hskew)
  have hu_alt := P.prod_map_demazureOperator_single_integralDotAction b hω hdesc u lam
  rw [hmu_zero] at hu_alt
  have hcancel := congrArg ((TauCeti.weylSign P b u : ℤ) • ·) hu_alt.symm
  rwa [smul_zero, smul_smul, Int.units_coe_mul_self, one_smul] at hcancel

/-- **Bott's singular wall dichotomy (combined form)**: if `⟨2 • λ + 2ρ, α^∨⟩ = 0` for some root
`α`, then the dot orbit of `λ` misses `P.dominantChamber b` and `D_{w_0}(e^λ) = 0`. -/
theorem bott_singular_vanishing {ω : List b.support}
    (hω : (TauCeti.weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (TauCeti.weylCoxeterSystem P b).IsLeftDescent
      ((TauCeti.weylCoxeterSystem P b).wordProd ω) i)
    {lam : M} (hsing : ∃ α : ι, P.coroot' α ((2 : ℤ) • lam + TauCeti.twoWeylVector P b) = 0) :
    (∀ w : P.weylGroup, P.integralDotAction b w lam ∉ P.dominantChamber b) ∧
      (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single lam 1) = 0 :=
  ⟨P.integralDotAction_notMem_dominantChamber_of_singular b hsing,
    P.prod_map_demazureOperator_single_eq_zero_of_singular b hω hdesc hsing⟩

/-- **Bott's regular unique dominant dot orbit**: if `⟨2 • λ + 2ρ, α^∨⟩ ≠ 0` for every root `α`,
then there exists a unique `w ∈ W` such that `w ⬝ λ ∈ P.dominantChamber b`. -/
theorem existsUnique_integralDotAction_mem_dominantChamber_of_regular {lam : M}
    (hreg : ∀ α : ι, P.coroot' α ((2 : ℤ) • lam + TauCeti.twoWeylVector P b) ≠ 0) :
    ∃! w : P.weylGroup, P.integralDotAction b w lam ∈ P.dominantChamber b := by
  have := P.finite_weylGroup_of_base b
  have := P.flip_isReduced
  obtain ⟨w, hw⟩ :=
    P.exists_mem_dominantChamber_of_finite_weylGroup b
      ((2 : ℤ) • lam + TauCeti.twoWeylVector P b)
  have hreg_w : P.IsRegularWeight (w • ((2 : ℤ) • lam + TauCeti.twoWeylVector P b)) :=
    (P.isRegularWeight_smul w _).mpr ((P.isRegularWeight_iff _).mpr hreg)
  have hopen_w := P.mem_openDominantChamber_of_isRegularWeight b hw hreg_w
  have hw_dom : P.integralDotAction b w lam ∈ P.dominantChamber b := by
    rw [P.mem_dominantChamber]
    intro i hi
    have hpos := (P.mem_openDominantChamber b _).mp hopen_w i hi
    rw [← P.two_smul_integralDotAction_add_twoWeylVector b w lam, map_add, map_zsmul,
      TauCeti.coroot'_twoWeylVector P b hi, smul_eq_mul] at hpos
    omega
  refine ⟨w, hw_dom, fun w' hw' ↦ ?_⟩
  have hopen_w' := two_smul_add_twoWeylVector_mem_openDominantChamber P b hw'
  rw [P.two_smul_integralDotAction_add_twoWeylVector b w' lam] at hopen_w'
  have hact : (w' * w⁻¹) • (w • ((2 : ℤ) • lam + TauCeti.twoWeylVector P b)) ∈
      P.dominantChamber b := by
    rw [mul_smul, inv_smul_smul]
    exact P.openDominantChamber_subset_dominantChamber b hopen_w'
  exact mul_inv_eq_one.mp (TauCeti.eq_one_of_smul_mem_dominantChamber P b (w' * w⁻¹) hopen_w hact)

/-- When `w ⬝ λ ∈ P.dominantChamber b`, the inversion set of `w` consists precisely of the positive
roots `β ∈ posRoots P b` with `⟨2 • λ + 2ρ, β^∨⟩ < 0`. -/
theorem inversions_eq_posRoots_sep_coroot'_neg {w : P.weylGroup} {lam : M}
    (hw : P.integralDotAction b w lam ∈ P.dominantChamber b) :
    TauCeti.inversions P b w =
      {β ∈ TauCeti.posRoots P b |
        P.coroot' β ((2 : ℤ) • lam + TauCeti.twoWeylVector P b) < 0} := by
  have := P.flip_isReduced
  have hopen := two_smul_add_twoWeylVector_mem_openDominantChamber P b hw
  rw [P.two_smul_integralDotAction_add_twoWeylVector b w lam] at hopen
  ext β
  simp only [TauCeti.mem_inversions, TauCeti.mem_posRoots]
  refine ⟨fun ⟨hpos, hneg⟩ ↦ ⟨hpos, ?_⟩, fun ⟨hpos, hlt⟩ ↦ ⟨hpos, fun hpos_w ↦ ?_⟩⟩
  · have hlt := P.coroot'_neg_of_mem_negRoots b hopen ((TauCeti.mem_negRoots P b _).mpr hneg)
    rwa [coroot'_weylGroupToPerm_smul] at hlt
  · have hgt := P.coroot'_pos_of_mem_posRoots b hopen ((TauCeti.mem_posRoots P b _).mpr hpos_w)
    rw [coroot'_weylGroupToPerm_smul] at hgt
    exact hlt.not_gt hgt

/-- **Bott's Coxeter length formula**: if `w ⬝ λ ∈ P.dominantChamber b`, then the Coxeter length of
`w` equals the number of positive roots `β` with `⟨2 • λ + 2ρ, β^∨⟩ < 0`. -/
theorem length_eq_ncard_neg_coroot'_of_integralDotAction_mem_dominantChamber {w : P.weylGroup}
    {lam : M} (hw : P.integralDotAction b w lam ∈ P.dominantChamber b) :
    (TauCeti.weylCoxeterSystem P b).length w =
      {β ∈ TauCeti.posRoots P b |
        P.coroot' β ((2 : ℤ) • lam + TauCeti.twoWeylVector P b) < 0}.ncard := by
  rw [TauCeti.length_weylCoxeterSystem_eq, P.inversions_eq_posRoots_sep_coroot'_neg b hw]

/-- **Bott's Demazure Euler-characteristic sign identity**: for any reduced word `ω` of a longest
Weyl element `w_0` and any `w ∈ W`, `D_{w_0}(e^λ) = (-1)^{ℓ(w)} • D_{w_0}(e^{w ⬝ λ})`. -/
theorem prod_map_demazureOperator_single_eq_of_integralDotAction_mem_dominantChamber
    {ω : List b.support} (hω : (TauCeti.weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (TauCeti.weylCoxeterSystem P b).IsLeftDescent
      ((TauCeti.weylCoxeterSystem P b).wordProd ω) i)
    (w : P.weylGroup) (lam : M) :
    (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single lam 1) =
      ((-1 : ℤ) ^ (TauCeti.weylCoxeterSystem P b).length w) •
        (ω.map fun m : b.support ↦ P.demazureOperator m).prod
          (single (P.integralDotAction b w lam) 1) := by
  have halt := P.prod_map_demazureOperator_single_integralDotAction b hω hdesc w lam
  have hsign : (TauCeti.weylSign P b w : ℤ) =
      (-1 : ℤ) ^ (TauCeti.weylCoxeterSystem P b).length w := by
    rw [TauCeti.weylSign_apply, TauCeti.length_weylCoxeterSystem_eq, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
  have hmul := congrArg ((TauCeti.weylSign P b w : ℤ) • ·) halt
  rw [smul_smul, Int.units_coe_mul_self, one_smul, hsign] at hmul
  exact hmul.symm

/-- **Bott's regular orbit and Demazure Euler-characteristic theorem (combined form)**: when
`⟨2 • λ + 2ρ, α^∨⟩ ≠ 0` for all `α`, there exists a unique `w ∈ W` with
`w ⬝ λ ∈ P.dominantChamber b`, and every such `w` satisfies the Bott inversion-count length formula
and `D_{w_0}(e^λ) = (-1)^{ℓ(w)} • D_{w_0}(e^{w ⬝ λ})`. -/
theorem bott_regular_orbit_and_euler_characteristic {ω : List b.support}
    (hω : (TauCeti.weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (TauCeti.weylCoxeterSystem P b).IsLeftDescent
      ((TauCeti.weylCoxeterSystem P b).wordProd ω) i)
    {lam : M} (hreg : ∀ α : ι, P.coroot' α ((2 : ℤ) • lam + TauCeti.twoWeylVector P b) ≠ 0) :
    (∃! w : P.weylGroup, P.integralDotAction b w lam ∈ P.dominantChamber b) ∧
      ∀ w : P.weylGroup, P.integralDotAction b w lam ∈ P.dominantChamber b →
        (TauCeti.weylCoxeterSystem P b).length w =
            {β ∈ TauCeti.posRoots P b |
              P.coroot' β ((2 : ℤ) • lam + TauCeti.twoWeylVector P b) < 0}.ncard ∧
          (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single lam 1) =
            ((-1 : ℤ) ^ (TauCeti.weylCoxeterSystem P b).length w) •
              (ω.map fun m : b.support ↦ P.demazureOperator m).prod
                (single (P.integralDotAction b w lam) 1) :=
  ⟨P.existsUnique_integralDotAction_mem_dominantChamber_of_regular b hreg, fun w hw ↦
    ⟨P.length_eq_ncard_neg_coroot'_of_integralDotAction_mem_dominantChamber b hw,
      P.prod_map_demazureOperator_single_eq_of_integralDotAction_mem_dominantChamber b hω hdesc
        w lam⟩⟩

end DemazureAndBott

section RankOneWitnesses

private abbrev typeAOneDatum := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1

private abbrev typeAOneBase := TauCeti.DynkinType.typeASimplyConnectedBase 1

private abbrev typeAOneSimple : typeAOneBase.support :=
  ⟨TauCeti.DynkinType.typeASimpleIndex 1 0,
    TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mpr (by simp)⟩

private lemma typeAOne_coroot'_simple (x : Fin 1 → ℤ) :
    typeAOneDatum.coroot' typeAOneSimple.1 x = x 0 := by
  change typeAOneDatum.toLinearMap x (typeAOneDatum.coroot typeAOneSimple.1) = x 0
  rw [TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
    TauCeti.DynkinType.coroot_typeASimpleIndex, dotProduct_single, mul_one]

private lemma typeAOne_posRoots_eq_singleton :
    TauCeti.posRoots typeAOneDatum typeAOneBase = {typeAOneSimple.1} := by
  have hsub : ({typeAOneSimple.1} : Set (Fin (1 * (1 + 1)))) ⊆
      TauCeti.posRoots typeAOneDatum typeAOneBase :=
    Set.singleton_subset_iff.mpr
      (TauCeti.support_subset_posRoots typeAOneDatum typeAOneBase typeAOneSimple.2)
  have hcard : (TauCeti.posRoots typeAOneDatum typeAOneBase).ncard ≤
      ({typeAOneSimple.1} : Set (Fin (1 * (1 + 1)))).ncard := by
    rw [TauCeti.DynkinType.ncard_posRoots_typeASimplyConnectedRootDatum, Set.ncard_singleton]
    decide
  exact (Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)).symm

private lemma typeAOne_twoWeylVector_apply :
    TauCeti.twoWeylVector typeAOneDatum typeAOneBase = fun _ ↦ 2 := by
  have hfin : TauCeti.posRootsFinset typeAOneDatum typeAOneBase = {typeAOneSimple.1} := by
    ext j
    rw [TauCeti.mem_posRootsFinset, typeAOne_posRoots_eq_singleton, Set.mem_singleton_iff,
      Finset.mem_singleton]
  rw [TauCeti.twoWeylVector_def, hfin, Finset.sum_singleton,
    TauCeti.DynkinType.root_typeASimpleIndex]
  funext k; fin_cases k; simp [CartanMatrix.A]

private lemma typeAOne_word_isReduced_and_leftDescent :
    (TauCeti.weylCoxeterSystem typeAOneDatum typeAOneBase).IsReduced [typeAOneSimple] ∧
      ∀ j : typeAOneBase.support,
        (TauCeti.weylCoxeterSystem typeAOneDatum typeAOneBase).IsLeftDescent
          ((TauCeti.weylCoxeterSystem typeAOneDatum typeAOneBase).wordProd [typeAOneSimple]) j := by
  have hred :
      (TauCeti.weylCoxeterSystem typeAOneDatum typeAOneBase).IsReduced [typeAOneSimple] := by
    rw [TauCeti.isReduced_weylCoxeterSystem_iff, TauCeti.wordProd_cons, TauCeti.wordProd_nil,
      mul_one, TauCeti.ncard_inversions_ofIdx typeAOneDatum typeAOneBase typeAOneSimple.2,
      List.length_singleton]
  refine ⟨hred, fun j ↦ ?_⟩
  have hj : j = typeAOneSimple := by
    ext
    have hj_lt := TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mp j.2
    have hi_val : (typeAOneSimple.1 : ℕ) = 0 := by simp
    omega
  rw [hj, CoxeterSystem.IsLeftDescent, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil,
    mul_one, TauCeti.weylCoxeterSystem_simple, weylGroup.ofIdx_mul_self, CoxeterSystem.length_one,
    TauCeti.length_weylCoxeterSystem_eq,
    TauCeti.ncard_inversions_ofIdx typeAOneDatum typeAOneBase typeAOneSimple.2]
  exact zero_lt_one

/-- **Concrete rank-one (`sl₂`, type `A₁`) singular-wall witness**: on the nontrivial weight
lattice `Fin 1 → ℤ` of `typeASimplyConnectedRootDatum 1`, the weight `λ = -1` lies on the singular
wall `⟨2 • λ + 2ρ, α_0^∨⟩ = 0`, has no dominant dot translate, and satisfies
`D_{w_0}(e^{-1}) = 0`. -/
theorem typeAOne_bott_singular_witness :
    let P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
    let b₁ := TauCeti.DynkinType.typeASimplyConnectedBase 1
    let i₀ : b₁.support := ⟨TauCeti.DynkinType.typeASimpleIndex 1 0,
      TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mpr (by simp)⟩
    let lam : Fin 1 → ℤ := fun _ ↦ -1
    Nontrivial (Fin 1 → ℤ) ∧
      P₁.coroot' i₀.1 ((2 : ℤ) • lam + TauCeti.twoWeylVector P₁ b₁) = 0 ∧
      (∀ w : P₁.weylGroup, P₁.integralDotAction b₁ w lam ∉ P₁.dominantChamber b₁) ∧
      ([i₀].map fun m : b₁.support ↦ P₁.demazureOperator m).prod (single lam 1) = 0 := by
  have hsing : typeAOneDatum.coroot' typeAOneSimple.1
      ((2 : ℤ) • (fun _ : Fin 1 ↦ (-1 : ℤ)) +
        TauCeti.twoWeylVector typeAOneDatum typeAOneBase) = 0 := by
    rw [typeAOne_coroot'_simple, typeAOne_twoWeylVector_apply]; simp
  obtain ⟨hred, hdesc⟩ := typeAOne_word_isReduced_and_leftDescent
  exact ⟨inferInstance, hsing,
    typeAOneDatum.bott_singular_vanishing typeAOneBase hred hdesc ⟨typeAOneSimple.1, hsing⟩⟩

/-- **Concrete rank-one (`sl₂`, type `A₁`) regular negative-weight witness**: on `Fin 1 → ℤ`, the
regular negative weight `λ = -2` has unique dominant dot translate `s_0 ⬝ (-2) = 0` with Coxeter
length `ℓ(s_0) = 1` and Demazure Euler characteristic `D_{w_0}(e^{-2}) = -e^0`. -/
theorem typeAOne_bott_regular_witness :
    let P₁ := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
    let b₁ := TauCeti.DynkinType.typeASimplyConnectedBase 1
    let i₀ : b₁.support := ⟨TauCeti.DynkinType.typeASimpleIndex 1 0,
      TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mpr (by simp)⟩
    let s₀ : P₁.weylGroup := weylGroup.ofIdx P₁ i₀.1
    let lam : Fin 1 → ℤ := fun _ ↦ -2
    Nontrivial (Fin 1 → ℤ) ∧
      (∀ α, P₁.coroot' α ((2 : ℤ) • lam + TauCeti.twoWeylVector P₁ b₁) ≠ 0) ∧
      P₁.integralDotAction b₁ s₀ lam = 0 ∧
      P₁.integralDotAction b₁ s₀ lam ∈ P₁.dominantChamber b₁ ∧
      (TauCeti.weylCoxeterSystem P₁ b₁).length s₀ = 1 ∧
      ([i₀].map fun m : b₁.support ↦ P₁.demazureOperator m).prod (single lam 1) =
        -single (0 : Fin 1 → ℤ) 1 := by
  set s₀ : typeAOneDatum.weylGroup := weylGroup.ofIdx typeAOneDatum typeAOneSimple.1
  set lam : Fin 1 → ℤ := fun _ ↦ -2
  have hval : typeAOneDatum.coroot' typeAOneSimple.1
      ((2 : ℤ) • lam + TauCeti.twoWeylVector typeAOneDatum typeAOneBase) = -2 := by
    rw [typeAOne_coroot'_simple, typeAOne_twoWeylVector_apply]; simp [lam]
  have hreg : ∀ α, typeAOneDatum.coroot' α
      ((2 : ℤ) • lam + TauCeti.twoWeylVector typeAOneDatum typeAOneBase) ≠ 0 := by
    intro α
    rcases TauCeti.mem_posRoots_or_mem_negRoots typeAOneDatum typeAOneBase α with hpos | hneg
    · rw [typeAOne_posRoots_eq_singleton, Set.mem_singleton_iff] at hpos
      rw [hpos, hval]; decide
    · have hpos' :=
        (TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots typeAOneDatum typeAOneBase α).mpr
          hneg
      rw [typeAOne_posRoots_eq_singleton, Set.mem_singleton_iff] at hpos'
      have hc := congr($(typeAOneDatum.coroot'_reflectionPerm_self α)
        ((2 : ℤ) • lam + TauCeti.twoWeylVector typeAOneDatum typeAOneBase))
      rw [LinearMap.neg_apply, hpos', hval] at hc
      omega
  have hdot : typeAOneDatum.integralDotAction typeAOneBase s₀ lam = 0 := by
    rw [typeAOneDatum.integralDotAction_ofIdx typeAOneBase typeAOneSimple.2,
      typeAOne_coroot'_simple, TauCeti.DynkinType.root_typeASimpleIndex]
    funext k; fin_cases k; simp [lam, CartanMatrix.A]
  have hdom : typeAOneDatum.integralDotAction typeAOneBase s₀ lam ∈
      typeAOneDatum.dominantChamber typeAOneBase := by
    rw [hdot]; exact typeAOneDatum.zero_mem_dominantChamber typeAOneBase
  have hlen : (TauCeti.weylCoxeterSystem typeAOneDatum typeAOneBase).length s₀ = 1 := by
    rw [TauCeti.length_weylCoxeterSystem_eq,
      TauCeti.ncard_inversions_ofIdx typeAOneDatum typeAOneBase typeAOneSimple.2]
  obtain ⟨hred, hdesc⟩ := typeAOne_word_isReduced_and_leftDescent
  have hdem :=
    typeAOneDatum.prod_map_demazureOperator_single_eq_of_integralDotAction_mem_dominantChamber
      typeAOneBase hred hdesc s₀ lam
  rw [hlen, hdot, pow_one, ← one_def, List.map_singleton, List.prod_singleton,
    typeAOneDatum.demazureOperator_one, neg_one_smul, one_def] at hdem
  exact ⟨inferInstance, hreg, hdot, hdom, hlen, hdem⟩

end RankOneWitnesses

end RootPairing

end
