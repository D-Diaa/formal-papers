module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_2.LocallyProfinite
public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_2.NonArchimedeanFields
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.Topology.Algebra.RestrictedProduct.Away.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Restricted Products Away from `S`, Countable Exhaustion, and Profinite Unit Action

This module develops the away-from-$S$ nonarchimedean adelic structures for Schwartz--Bruhat
spaces and their profinite unit-group representations over a number field $F$:

1. For any finite set $S$ of finite places of $F$, the restricted additive product
   $\mathbb{A}_{F, f}^S = \prod'_{v \notin S} (F_v, \mathcal{O}_{F_v})$ (`adelesAway F S`) is
   Hausdorff, locally compact, and totally disconnected, while the profinite unit group
   $\widehat{\mathcal{O}}_{F, \Sigma_F \setminus S}^\times =
   \prod_{v \notin S} \mathcal{O}_v^\times$
   (`profiniteUnitsAway F S`) is compact, Hausdorff, and totally disconnected.
2. The set `HeightOneSpectrum (𝓞 F)` of finite places of $F$ is countable
   (`countable_heightOneSpectrum_ringOfIntegers`). The valuation-box additive subgroups
   `adelesAwayBox F S m` give compact-open exhaustion and support/invariance bounds on
   `TauCeti.localSchwartz (adelesAway F S)` (`exists_adelesAwayBox_support_and_invariance`),
   yielding a countable ascending chain of finite-dimensional step subspaces exhausting
   $C_c^\infty(\mathbb{A}_{F, f}^S)$ (`exists_countable_exhaustion_localSchwartz_adelesAway`).
3. Coordinatewise multiplication `profiniteUnitsAwayMul F S` is jointly continuous on
   `profiniteUnitsAway F S × adelesAway F S`, preserves every valuation box, and induces a smooth
   linear representation `profiniteUnitsAwayRep F S` on `TauCeti.localSchwartz (adelesAway F S)`
   whose stabilizers are open subgroups (`isOpen_stabilizer_profiniteUnitsAwayRep`).

## Main declarations

* `AdelicTheta.adelesAway`, `AdelicTheta.profiniteUnitsAway`, `AdelicTheta.adelesAwayBox`,
  `AdelicTheta.adelesAwayBox_def`, `AdelicTheta.mem_adelesAwayBox_iff`,
  `AdelicTheta.adelesAwayBox_antitone`, `AdelicTheta.isOpen_adelesAwayBox`,
  `AdelicTheta.isCompact_adelesAwayBox`: restricted additive product away from $S$, profinite unit
  group, and valuation-box subgroups.
* `AdelicTheta.instT2SpaceAdelesAway`, `AdelicTheta.instIsTopologicalAddGroupAdelesAway`,
  `AdelicTheta.instLocallyCompactSpaceAdelesAway`,
  `AdelicTheta.instTotallyDisconnectedSpaceAdelesAway`,
  `AdelicTheta.instCompactSpaceProfiniteUnitsAway`, `AdelicTheta.instT2SpaceProfiniteUnitsAway`,
  `AdelicTheta.instIsTopologicalGroupProfiniteUnitsAway`,
  `AdelicTheta.instTotallyDisconnectedSpaceProfiniteUnitsAway`: topological instances.
* `AdelicTheta.countable_heightOneSpectrum_ringOfIntegers`,
  `AdelicTheta.exists_compact_open_addSubgroup_mem_adelesAway`,
  `AdelicTheta.exists_adelesAwayBox_support_and_invariance`,
  `AdelicTheta.exists_countable_exhaustion_localSchwartz_adelesAway`: countability of finite
  places, compact-open box exhaustion, and countable step exhaustion of
  $C_c^\infty(\mathbb{A}_{F, f}^S)$.
* `AdelicTheta.profiniteUnitsAwayMul`, `AdelicTheta.continuous_profiniteUnitsAwayMul`,
  `AdelicTheta.profiniteUnitsAwayHomeomorph`, `AdelicTheta.profiniteUnitsAwayMul_mem_box_iff`,
  `AdelicTheta.profiniteUnitsAwayRep`,
  `AdelicTheta.exists_unitFiltration_box_stabilizes_profiniteUnitsAwayRep`,
  `AdelicTheta.isOpen_stabilizer_profiniteUnitsAwayRep`: smooth profinite unit action on
  $C_c^\infty(\mathbb{A}_{F, f}^S)$ with open stabilizers.
-/

@[expose] public section

open Filter Set Topology ValuativeRel
open scoped NumberField Pointwise RestrictedProduct WithZero

namespace AdelicTheta

section RestrictedProductAway

variable (F : Type*) [Field F] [NumberField F]
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

/-- The restricted additive product $\mathbb{A}_{F, f}^S = \prod'_{v \notin S} F_v$ of the
nonarchimedean completions of a number field $F$ away from a finite set $S$ of finite places,
with respect to the local integer rings $\mathcal{O}_v$. -/
abbrev adelesAway : Type _ :=
  TauCeti.RestrictedProductAddGroupAway
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (fun v ↦ (v.adicCompletionIntegers F).toAddSubgroup)

/-- The profinite compact unit group $\prod_{v \notin S} \mathcal{O}_v^\times$ away from $S$. -/
abbrev profiniteUnitsAway : Type _ :=
  ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
    (v.1.adicCompletionIntegers F)ˣ

/-- `adelesAway F S` is Hausdorff. -/
instance instT2SpaceAdelesAway : T2Space (adelesAway F S) :=
  RestrictedProduct.instT2Space

/-- `adelesAway F S` is a topological additive group. -/
instance instIsTopologicalAddGroupAdelesAway : IsTopologicalAddGroup (adelesAway F S) :=
  let _ : Fact (∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
      IsOpen (((v.1.adicCompletionIntegers F).toAddSubgroup :
        AddSubgroup (v.1.adicCompletion F)) : Set (v.1.adicCompletion F))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  inferInstance

/-- `adelesAway F S` is locally compact. -/
instance instLocallyCompactSpaceAdelesAway : LocallyCompactSpace (adelesAway F S) :=
  let _ : Fact (∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
      IsOpen (((v.1.adicCompletionIntegers F).toAddSubgroup :
        AddSubgroup (v.1.adicCompletion F)) : Set (v.1.adicCompletion F))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  let _ (v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S}) :
      CompactSpace (v.1.adicCompletionIntegers F).toAddSubgroup :=
    inferInstanceAs (CompactSpace (v.1.adicCompletionIntegers F))
  inferInstance

/-- `adelesAway F S` is totally disconnected. -/
instance instTotallyDisconnectedSpaceAdelesAway : TotallyDisconnectedSpace (adelesAway F S) := by
  have (v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S}) :
      TotallyDisconnectedSpace (v.1.adicCompletion F) := inferInstance
  exact ⟨isTotallyDisconnected_of_image
    RestrictedProduct.continuous_coe.continuousOn DFunLike.coe_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- `profiniteUnitsAway F S` is compact. -/
instance instCompactSpaceProfiniteUnitsAway : CompactSpace (profiniteUnitsAway F S) :=
  Pi.compactSpace

/-- `profiniteUnitsAway F S` is Hausdorff. -/
instance instT2SpaceProfiniteUnitsAway : T2Space (profiniteUnitsAway F S) :=
  Pi.t2Space

/-- `profiniteUnitsAway F S` is a topological group. -/
instance instIsTopologicalGroupProfiniteUnitsAway :
    IsTopologicalGroup (profiniteUnitsAway F S) :=
  Pi.isTopologicalGroup

/-- `profiniteUnitsAway F S` is totally disconnected. -/
instance instTotallyDisconnectedSpaceProfiniteUnitsAway :
    TotallyDisconnectedSpace (profiniteUnitsAway F S) := by
  have (v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S}) :
      TotallyDisconnectedSpace (v.1.adicCompletionIntegers F)ˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  exact Pi.totallyDisconnectedSpace

/-- Every finite place of the ring of integers $\mathcal{O}_F$ of a number field $F$ determines
countably many ideals; in fact `HeightOneSpectrum (𝓞 F)` is countable. -/
theorem countable_heightOneSpectrum_ringOfIntegers :
    Countable (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := by
  classical
  let b := Module.finBasis ℚ F
  have hF : Countable F := Countable.of_equiv _ b.equivFun.toEquiv.symm
  have hO : Countable (𝓞 F) :=
    Function.Injective.countable (NumberField.RingOfIntegers.coe_injective (K := F))
  have hFin : Countable (Finset (𝓞 F)) := inferInstance
  have hsurj : Function.Surjective (fun s : Finset (𝓞 F) ↦ Ideal.span (s : Set (𝓞 F))) := by
    intro I
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
    exact ⟨s, hs⟩
  have hI : Countable (Ideal (𝓞 F)) := hsurj.countable
  exact Function.Injective.countable
    (fun v₁ v₂ (h : v₁.asIdeal = v₂.asIdeal) ↦ IsDedekindDomain.HeightOneSpectrum.ext h)

/-- Valuation-box additive subgroup of `adelesAway F S` cut out by `B_{F_v}(m v)` at each
$v \notin S$. -/
noncomputable def adelesAwayBox
    (m : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ) :
    AddSubgroup (adelesAway F S) :=
  TauCeti.integralAddSubgroupOf
    (fun v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
      (v.1.adicCompletionIntegers F).toAddSubgroup)
    (fun v ↦ TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) (m v))

/-- Definitional formula for `adelesAwayBox`. -/
theorem adelesAwayBox_def
    (m : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ) :
    adelesAwayBox F S m =
      TauCeti.integralAddSubgroupOf
        (fun v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
          (v.1.adicCompletionIntegers F).toAddSubgroup)
        (fun v ↦ TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) (m v)) :=
  rfl

variable {F S}

/-- Membership in `adelesAwayBox F S m` means coordinatewise membership in the valuation balls
$B_{F_v}(m(v))$. -/
@[simp, grind =]
theorem mem_adelesAwayBox_iff
    {m : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ} {x : adelesAway F S} :
    x ∈ adelesAwayBox F S m ↔
      ∀ v, x v ∈ TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) (m v) :=
  TauCeti.mem_integralAddSubgroupOf _ _ x

/-- `adelesAwayBox F S` is antitone in the exponent function `m`. -/
theorem adelesAwayBox_antitone : Antitone (adelesAwayBox F S) := fun _ _ hmn _ hx ↦
  mem_adelesAwayBox_iff.mpr fun v ↦
    valuationBallAddSubgroup_antitone (hmn v) (mem_adelesAwayBox_iff.mp hx v)

private lemma valuationBallAddSubgroup_zero_eq_adicCompletionIntegers
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    TauCeti.valuationBallAddSubgroup (v.adicCompletion F) 0 =
      (v.adicCompletionIntegers F).toAddSubgroup := by
  ext x
  rw [TauCeti.mem_valuationBallAddSubgroup_iff, TauCeti.valuationBall_zero, SetLike.mem_coe,
    IsDedekindDomain.HeightOneSpectrum.integer_eq_adicCompletionIntegers]
  rfl

/-- A valuation-box subgroup `adelesAwayBox F S m` is open whenever `m v ≤ 0` cofinitely. -/
theorem isOpen_adelesAwayBox
    {m : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ}
    (hm : ∀ᶠ v in Filter.cofinite, m v ≤ 0) :
    IsOpen (adelesAwayBox F S m : Set (adelesAway F S)) := by
  refine TauCeti.isOpen_integralAddSubgroupOf_of_eventually_le _ _
    (fun v ↦ isOpen_valuationBallAddSubgroup (m v)) ?_
  filter_upwards [hm] with v hv
  rw [← valuationBallAddSubgroup_zero_eq_adicCompletionIntegers]
  exact valuationBallAddSubgroup_antitone hv

/-- A valuation-box subgroup `adelesAwayBox F S m` is compact whenever `0 ≤ m v` cofinitely. -/
theorem isCompact_adelesAwayBox
    {m : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ}
    (hm : ∀ᶠ v in Filter.cofinite, 0 ≤ m v) :
    IsCompact (adelesAwayBox F S m : Set (adelesAway F S)) := by
  refine TauCeti.isCompact_integralAddSubgroupOf_of_eventually_le _ _
    (fun v ↦ isCompact_valuationBallAddSubgroup (m v)) ?_
  filter_upwards [hm] with v hv
  rw [← valuationBallAddSubgroup_zero_eq_adicCompletionIntegers]
  exact valuationBallAddSubgroup_antitone hv

/-- Every element $x \in \mathbb{A}_{F, f}^S$ belongs to a compact open additive subgroup of
valuation-box form `adelesAwayBox F S m`. -/
theorem exists_compact_open_addSubgroup_mem_adelesAway (x : adelesAway F S) :
    ∃ (m : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ),
      (∀ v, m v ≤ 0) ∧ (∀ᶠ v in Filter.cofinite, m v = 0) ∧
      x ∈ adelesAwayBox F S m ∧
      IsOpen (adelesAwayBox F S m : Set (adelesAway F S)) ∧
      IsCompact (adelesAwayBox F S m : Set (adelesAway F S)) := by
  classical
  have hfin : {v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} |
      x v ∉ v.1.adicCompletionIntegers F}.Finite :=
    x.2
  have hexp : ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
      ∃ r : ℤ, r ≤ 0 ∧ x v ∈ TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) r := by
    intro v
    obtain ⟨r, hr⟩ := exists_mem_valuationBallAddSubgroup (x v)
    exact ⟨min 0 r, min_le_left _ _, valuationBallAddSubgroup_antitone (min_le_right 0 r) hr⟩
  choose r hr0 hrx using hexp
  let m : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ :=
    fun v ↦ if v ∈ hfin.toFinset then r v else 0
  have hm0 : ∀ v, m v ≤ 0 := fun v ↦ by
    dsimp only [m]
    split_ifs
    · exact hr0 v
    · exact le_rfl
  have hm_cof : ∀ᶠ v in Filter.cofinite, m v = 0 := by
    filter_upwards [hfin.toFinset.finite_toSet.compl_mem_cofinite] with v hv
    have hv' : v ∉ hfin.toFinset := by simpa using hv
    simp only [m, hv', ↓reduceIte]
  refine ⟨m, hm0, hm_cof, ?_,
    isOpen_adelesAwayBox (hm_cof.mono fun _ hv ↦ hv.le),
    isCompact_adelesAwayBox (hm_cof.mono fun _ hv ↦ hv.ge)⟩
  rw [mem_adelesAwayBox_iff]
  intro v
  by_cases hv : v ∈ hfin.toFinset
  · simp only [m, hv, ↓reduceIte]
    exact hrx v
  · simp only [m, hv, ↓reduceIte, valuationBallAddSubgroup_zero_eq_adicCompletionIntegers]
    have hx_int : x v ∈ v.1.adicCompletionIntegers F := by
      by_contra hnot
      exact hv (hfin.mem_toFinset.mpr hnot)
    exact hx_int

variable (F S) in
/-- Coordinatewise multiplicative action of `profiniteUnitsAway F S` on `adelesAway F S`. -/
noncomputable def profiniteUnitsAwayMul (u : profiniteUnitsAway F S) (x : adelesAway F S) :
    adelesAway F S :=
  ⟨fun v ↦ ((u v : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) * x v, by
    filter_upwards [x.2] with v hv
    exact mul_mem (s := v.1.adicCompletionIntegers F) (u v).1.2 hv⟩

/-- Definitional coordinate formula for `profiniteUnitsAwayMul`. -/
theorem profiniteUnitsAwayMul_def (u : profiniteUnitsAway F S) (x : adelesAway F S)
    (v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    profiniteUnitsAwayMul F S u x v =
      ((u v : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) * x v :=
  rfl

/-- Evaluation of `profiniteUnitsAwayMul` at a coordinate `v`. -/
@[simp]
theorem profiniteUnitsAwayMul_apply (u : profiniteUnitsAway F S) (x : adelesAway F S)
    (v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    profiniteUnitsAwayMul F S u x v =
      ((u v : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) * x v :=
  rfl

/-- Identity law for `profiniteUnitsAwayMul`. -/
@[simp]
theorem profiniteUnitsAwayMul_one (x : adelesAway F S) :
    profiniteUnitsAwayMul F S 1 x = x := by
  ext v
  simp

/-- Associativity of `profiniteUnitsAwayMul`. -/
@[simp]
theorem profiniteUnitsAwayMul_mul (u w : profiniteUnitsAway F S) (x : adelesAway F S) :
    profiniteUnitsAwayMul F S (u * w) x =
      profiniteUnitsAwayMul F S u (profiniteUnitsAwayMul F S w x) := by
  ext v
  simp [mul_assoc]

/-- Additivity of `profiniteUnitsAwayMul` in the adelic argument. -/
@[simp]
theorem profiniteUnitsAwayMul_add (u : profiniteUnitsAway F S) (x y : adelesAway F S) :
    profiniteUnitsAwayMul F S u (x + y) =
      profiniteUnitsAwayMul F S u x + profiniteUnitsAwayMul F S u y := by
  ext v
  simp [mul_add]

/-- Joint continuity of the coordinatewise action `profiniteUnitsAwayMul` on
`profiniteUnitsAway F S × adelesAway F S`. -/
theorem continuous_profiniteUnitsAwayMul :
    Continuous (fun p : profiniteUnitsAway F S × adelesAway F S ↦
      profiniteUnitsAwayMul F S p.1 p.2) := by
  have hopen : ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
      IsOpen (((v.1.adicCompletionIntegers F).toAddSubgroup :
        AddSubgroup (v.1.adicCompletion F)) : Set (v.1.adicCompletion F)) :=
    fun _ ↦ Valued.isOpen_valuationSubring _
  rw [RestrictedProduct.continuous_dom_prod_left hopen]
  intro T hT
  let g : profiniteUnitsAway F S ×
      (Πʳ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
        [v.1.adicCompletion F,
          ((v.1.adicCompletionIntegers F).toAddSubgroup :
            Set (v.1.adicCompletion F))]_[𝓟 T]) →
      (Πʳ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
        [v.1.adicCompletion F,
          ((v.1.adicCompletionIntegers F).toAddSubgroup :
            Set (v.1.adicCompletion F))]_[𝓟 T]) :=
    fun p ↦ ⟨fun v ↦ ((p.1 v : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) * p.2 v,
      eventually_principal.mpr fun v hv ↦
        mul_mem (s := v.1.adicCompletionIntegers F) (p.1 v).1.2
          (eventually_principal.mp p.2.2 v hv)⟩
  have hg_cont : Continuous g := by
    rw [RestrictedProduct.continuous_rng_of_principal_iff_forall]
    intro v
    have h1 : Continuous (fun p : profiniteUnitsAway F S ×
        (Πʳ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
          [v.1.adicCompletion F,
            ((v.1.adicCompletionIntegers F).toAddSubgroup :
              Set (v.1.adicCompletion F))]_[𝓟 T]) ↦
        ((p.1 v : v.1.adicCompletionIntegers F) : v.1.adicCompletion F)) :=
      continuous_subtype_val.comp
        (Units.continuous_val.comp ((continuous_apply v).comp continuous_fst))
    have h2 : Continuous (fun p : profiniteUnitsAway F S ×
        (Πʳ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
          [v.1.adicCompletion F,
            ((v.1.adicCompletionIntegers F).toAddSubgroup :
              Set (v.1.adicCompletion F))]_[𝓟 T]) ↦
        p.2 v) :=
      (RestrictedProduct.continuous_eval v).comp continuous_snd
    exact h1.mul h2
  exact ((RestrictedProduct.continuous_inclusion hT).comp hg_cont).congr fun p ↦ by
    ext v
    rfl

private noncomputable def adicCompletionUnitToLocalUnit
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletionIntegers F)ˣ) : (v.adicCompletion F)ˣ :=
  Units.map (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).toMonoidHom u

private lemma coe_adicCompletionUnitToLocalUnit
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletionIntegers F)ˣ) :
    (adicCompletionUnitToLocalUnit v u : v.adicCompletion F) =
      ((u : v.adicCompletionIntegers F) : v.adicCompletion F) :=
  rfl

private lemma adicCompletionUnitToLocalUnit_mem_unitFiltration_zero
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletionIntegers F)ˣ) :
    adicCompletionUnitToLocalUnit v u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0 := by
  rw [v.mem_unitFiltration_zero_adicCompletion_iff, coe_adicCompletionUnitToLocalUnit]
  have hu_le : Valued.v (((u : v.adicCompletionIntegers F) : v.adicCompletion F)) ≤ 1 :=
    (u : v.adicCompletionIntegers F).2
  have hinv_le : Valued.v ((((u⁻¹ : (v.adicCompletionIntegers F)ˣ) :
      v.adicCompletionIntegers F) : v.adicCompletion F)) ≤ 1 :=
    ((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F).2
  have hprod : Valued.v (((u : v.adicCompletionIntegers F) : v.adicCompletion F)) *
      Valued.v ((((u⁻¹ : (v.adicCompletionIntegers F)ˣ) :
        v.adicCompletionIntegers F) : v.adicCompletion F)) = 1 := by
    rw [← map_mul]
    have h1 : (((u : v.adicCompletionIntegers F) : v.adicCompletion F)) *
        ((((u⁻¹ : (v.adicCompletionIntegers F)ˣ) :
          v.adicCompletionIntegers F) : v.adicCompletion F)) = 1 := by
      exact_mod_cast u.mul_inv
    rw [h1, map_one]
  refine le_antisymm hu_le ?_
  calc (1 : ℤᵐ⁰) = Valued.v (((u : v.adicCompletionIntegers F) : v.adicCompletion F)) *
        Valued.v ((((u⁻¹ : (v.adicCompletionIntegers F)ˣ) :
          v.adicCompletionIntegers F) : v.adicCompletion F)) := hprod.symm
    _ ≤ Valued.v (((u : v.adicCompletionIntegers F) : v.adicCompletion F)) * 1 := by gcongr
    _ = Valued.v (((u : v.adicCompletionIntegers F) : v.adicCompletion F)) := mul_one _

/-- Every element of `profiniteUnitsAway F S` preserves every valuation-box additive subgroup
of `adelesAway F S` under `profiniteUnitsAwayMul`. -/
theorem profiniteUnitsAwayMul_mem_box_iff (u : profiniteUnitsAway F S)
    (m : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ)
    (x : adelesAway F S) :
    profiniteUnitsAwayMul F S u x ∈ adelesAwayBox F S m ↔ x ∈ adelesAwayBox F S m := by
  simp only [mem_adelesAwayBox_iff, profiniteUnitsAwayMul_apply]
  refine forall_congr' fun v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hback := mul_mem_valuationBallAddSubgroup_of_unitFiltration_zero
      (adicCompletionUnitToLocalUnit_mem_unitFiltration_zero v.1 (u v)⁻¹) h
    have hinv : ((adicCompletionUnitToLocalUnit v.1 (u v)⁻¹ : (v.1.adicCompletion F)ˣ) :
        v.1.adicCompletion F) *
        (((u v : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) * x v) = x v := by
      rw [coe_adicCompletionUnitToLocalUnit, ← mul_assoc]
      have h1 : ((((u v)⁻¹ : (v.1.adicCompletionIntegers F)ˣ) :
          v.1.adicCompletionIntegers F) : v.1.adicCompletion F) *
          ((u v : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) = 1 := by
        exact_mod_cast (u v).inv_mul
      rw [h1, one_mul]
    rwa [hinv] at hback
  · exact mul_mem_valuationBallAddSubgroup_of_unitFiltration_zero
      (adicCompletionUnitToLocalUnit_mem_unitFiltration_zero v.1 (u v)) h

/-- For fixed `u : profiniteUnitsAway F S`, coordinatewise multiplication
`x ↦ profiniteUnitsAwayMul F S u x` is continuous on `adelesAway F S`. -/
theorem continuous_profiniteUnitsAwayMul_left (u : profiniteUnitsAway F S) :
    Continuous (profiniteUnitsAwayMul F S u) :=
  continuous_profiniteUnitsAwayMul.comp (continuous_const.prodMk continuous_id)

/-- Homeomorphism of `adelesAway F S` induced by coordinatewise multiplication by a unit
`u : profiniteUnitsAway F S`. -/
noncomputable def profiniteUnitsAwayHomeomorph (u : profiniteUnitsAway F S) :
    adelesAway F S ≃ₜ adelesAway F S where
  toFun := profiniteUnitsAwayMul F S u
  invFun := profiniteUnitsAwayMul F S u⁻¹
  left_inv x := by rw [← profiniteUnitsAwayMul_mul, inv_mul_cancel, profiniteUnitsAwayMul_one]
  right_inv x := by rw [← profiniteUnitsAwayMul_mul, mul_inv_cancel, profiniteUnitsAwayMul_one]
  continuous_toFun := continuous_profiniteUnitsAwayMul_left u
  continuous_invFun := continuous_profiniteUnitsAwayMul_left u⁻¹

@[simp]
theorem profiniteUnitsAwayHomeomorph_apply (u : profiniteUnitsAway F S) (x : adelesAway F S) :
    profiniteUnitsAwayHomeomorph u x = profiniteUnitsAwayMul F S u x :=
  rfl

@[simp]
theorem profiniteUnitsAwayHomeomorph_symm_apply (u : profiniteUnitsAway F S) (x : adelesAway F S) :
    (profiniteUnitsAwayHomeomorph u).symm x = profiniteUnitsAwayMul F S u⁻¹ x :=
  rfl

variable (F S) in
/-- Left-translation linear representation of `profiniteUnitsAway F S` on
`TauCeti.localSchwartz (adelesAway F S)`, sending $u$ and $f$ to $x \mapsto f(u^{-1} x)$. -/
noncomputable def profiniteUnitsAwayRep :
    profiniteUnitsAway F S →*
      (TauCeti.localSchwartz (adelesAway F S) →ₗ[ℂ]
        TauCeti.localSchwartz (adelesAway F S)) where
  toFun u :=
    { toFun := fun f ↦
        ⟨fun x ↦ (f : adelesAway F S → ℂ) (profiniteUnitsAwayMul F S u⁻¹ x),
          TauCeti.localSchwartz_comp_homeomorph f.2 (profiniteUnitsAwayHomeomorph u⁻¹)⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  map_one' := LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by simp)
  map_mul' u w := LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, mul_inv_rev,
      profiniteUnitsAwayMul_mul])

/-- Pointwise evaluation of `profiniteUnitsAwayRep F S`. -/
@[simp]
theorem profiniteUnitsAwayRep_apply (u : profiniteUnitsAway F S)
    (f : TauCeti.localSchwartz (adelesAway F S)) (x : adelesAway F S) :
    ((profiniteUnitsAwayRep F S u f : TauCeti.localSchwartz (adelesAway F S)) :
        adelesAway F S → ℂ) x =
      (f : adelesAway F S → ℂ) (profiniteUnitsAwayMul F S u⁻¹ x) :=
  rfl

private lemma exists_adelesAwayBox_subset_of_mem_nhds_zero
    {W : Set (adelesAway F S)} (hW : W ∈ 𝓝 (0 : adelesAway F S)) :
    ∃ (r : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ),
      (∀ v, 0 ≤ r v) ∧ (∀ᶠ v in Filter.cofinite, r v = 0) ∧
      (adelesAwayBox F S r : Set (adelesAway F S)) ⊆ W := by
  classical
  have hopen : ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
      IsOpen (((v.1.adicCompletionIntegers F).toAddSubgroup :
        AddSubgroup (v.1.adicCompletion F)) : Set (v.1.adicCompletion F)) :=
    fun _ ↦ Valued.isOpen_valuationSubring _
  let ιMap := RestrictedProduct.structureMap
    (fun v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ v.1.adicCompletion F)
    (fun v ↦ ((v.1.adicCompletionIntegers F).toAddSubgroup : Set (v.1.adicCompletion F)))
    Filter.cofinite
  have hcont : Continuous ιMap :=
    (RestrictedProduct.isOpenEmbedding_structureMap hopen).continuous
  have h0 : ιMap 0 = (0 : adelesAway F S) := rfl
  have hW' : ιMap ⁻¹' W ∈ 𝓝 (0 : ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
      (v.1.adicCompletionIntegers F).toAddSubgroup) :=
    hcont.continuousAt (by simpa [h0] using hW)
  rw [nhds_pi, Filter.mem_pi'] at hW'
  rcases hW' with ⟨T, U, hU, hTU⟩
  have hn : ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
      ∃ n : ℤ, 0 ≤ n ∧ ∀ y : (v.1.adicCompletionIntegers F).toAddSubgroup,
        (y : v.1.adicCompletion F) ∈ TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) n →
          y ∈ U v := by
    intro v
    have hUv : U v ∈ 𝓝 (0 : (v.1.adicCompletionIntegers F).toAddSubgroup) := hU v
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hUv
    rcases hUv with ⟨V, hV, hVU⟩
    obtain ⟨n, -, hnV⟩ := hasBasis_nhds_zero_valuationBallAddSubgroup.mem_iff.mp hV
    exact ⟨max 0 n, le_max_left _ _, fun y hy ↦
      hVU (hnV (valuationBallAddSubgroup_antitone (le_max_right 0 n) hy))⟩
  choose n hn0 hnU using hn
  let r : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ :=
    fun v ↦ if v ∈ T then n v else 0
  have hr0 : ∀ v, 0 ≤ r v := fun v ↦ by
    dsimp only [r]
    split_ifs
    · exact hn0 v
    · exact le_rfl
  have hr_cof : ∀ᶠ v in Filter.cofinite, r v = 0 := by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with v hv
    have hv' : v ∉ T := by simpa using hv
    simp only [r, hv', ↓reduceIte]
  refine ⟨r, hr0, hr_cof, fun k hk ↦ ?_⟩
  rw [SetLike.mem_coe, mem_adelesAwayBox_iff] at hk
  have hk_int : ∀ v, k v ∈ (v.1.adicCompletionIntegers F).toAddSubgroup := fun v ↦ by
    rw [← valuationBallAddSubgroup_zero_eq_adicCompletionIntegers]
    exact valuationBallAddSubgroup_antitone (hr0 v) (hk v)
  let y : ∀ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S},
      (v.1.adicCompletionIntegers F).toAddSubgroup := fun v ↦ ⟨k v, hk_int v⟩
  have hy_mem : y ∈ (T : Set _).pi U := fun v hvT ↦ by
    have hvT' : v ∈ T := Finset.mem_coe.mp hvT
    have hk_v : k v ∈ TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) (n v) := by
      have hk_r := hk v
      simp only [r, hvT', ↓reduceIte] at hk_r
      exact hk_r
    exact hnU v (y v) hk_v
  have hy_eq : ιMap y = k := by
    ext v
    rfl
  exact hy_eq ▸ hTU hy_mem

/-- Every Schwartz--Bruhat function $f \in C_c^\infty(\mathbb{A}_{F, f}^S)$ is supported in some
valuation-box subgroup `adelesAwayBox F S m` ($m \le 0$ and $m = 0$ cofinitely) and invariant
under translation by some smaller valuation-box subgroup `adelesAwayBox F S n` ($n \ge 0$ and
$n = 0$ cofinitely). -/
theorem exists_adelesAwayBox_support_and_invariance {f : adelesAway F S → ℂ}
    (hf : f ∈ TauCeti.localSchwartz (adelesAway F S)) :
    ∃ (m n : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ),
      (∀ v, m v ≤ 0) ∧ (∀ᶠ v in Filter.cofinite, m v = 0) ∧
      (∀ v, 0 ≤ n v) ∧ (∀ᶠ v in Filter.cofinite, n v = 0) ∧
      (∀ x : adelesAway F S, x ∉ adelesAwayBox F S m → f x = 0) ∧
      (∀ x : adelesAway F S, ∀ k ∈ adelesAwayBox F S n, f (x + k) = f x) := by
  classical
  rw [TauCeti.mem_localSchwartz_iff] at hf
  rcases hf with ⟨hflc, hfcs⟩
  choose mx hmx0 hmx_cof hmx_mem hmx_open _ using
    fun x : adelesAway F S ↦ exists_compact_open_addSubgroup_mem_adelesAway x
  have hcover : tsupport f ⊆ ⋃ x : adelesAway F S, (adelesAwayBox F S (mx x) : Set _) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hmx_mem x⟩
  obtain ⟨s, hs⟩ := hfcs.isCompact.elim_finite_subcover
    (fun x ↦ (adelesAwayBox F S (mx x) : Set (adelesAway F S))) hmx_open hcover
  let m : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ :=
    fun v ↦ if h : s.Nonempty then (s.image fun x ↦ mx x v).min' (h.image _) else 0
  have hm0 : ∀ v, m v ≤ 0 := fun v ↦ by
    by_cases h : s.Nonempty
    · have hne := h
      obtain ⟨x₀, hx₀⟩ := h
      simp only [m, hne, ↓reduceDIte]
      exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx₀)).trans (hmx0 x₀ v)
    · simp only [m, h, ↓reduceDIte, le_rfl]
  have hm_cof : ∀ᶠ v in Filter.cofinite, m v = 0 := by
    have hcof : ∀ᶠ v in Filter.cofinite, ∀ x ∈ s, mx x v = 0 :=
      (Filter.eventually_all_finset s).mpr fun x _ ↦ hmx_cof x
    filter_upwards [hcof] with v hv
    by_cases h : s.Nonempty
    · have hne := h
      simp only [m, hne, ↓reduceDIte]
      apply le_antisymm
      · obtain ⟨x₀, hx₀⟩ := h
        exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx₀)).trans_eq (hv x₀ hx₀)
      · exact (Finset.le_min'_iff _ _).mpr fun _ hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact (hv x hx).ge
    · simp only [m, h, ↓reduceDIte]
  let Hm : AddSubgroup (adelesAway F S) := adelesAwayBox F S m
  have hm_supp : ∀ x : adelesAway F S, x ∉ Hm → f x = 0 := by
    intro x hx
    refine image_eq_zero_of_notMem_tsupport fun hxt ↦ hx ?_
    obtain ⟨x₀, hx₀s, hx₀mem⟩ := Set.mem_iUnion₂.mp (hs hxt)
    rw [SetLike.mem_coe, mem_adelesAwayBox_iff] at hx₀mem
    rw [mem_adelesAwayBox_iff]
    intro v
    have hsne : s.Nonempty := ⟨x₀, hx₀s⟩
    have hm_le : m v ≤ mx x₀ v := by
      simp only [m, hsne, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx₀s)
    exact valuationBallAddSubgroup_antitone hm_le (hx₀mem v)
  have hHm_compact : IsCompact (Hm : Set (adelesAway F S)) :=
    isCompact_adelesAwayBox (hm_cof.mono fun _ hv ↦ hv.ge)
  have hloc : ∀ x : adelesAway F S, x ∈ Hm →
      ∃ r : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ,
        (∀ v, 0 ≤ r v) ∧ (∀ᶠ v in Filter.cofinite, r v = 0) ∧
        ∀ k ∈ adelesAwayBox F S r, f (x + k) = f x := by
    intro x _
    have hev : {y : adelesAway F S | f y = f x} ∈ 𝓝 (x + 0) := by
      rw [add_zero]
      exact hflc.eventually_eq x
    have hnhds : (fun k : adelesAway F S ↦ x + k) ⁻¹' {y : adelesAway F S | f y = f x} ∈
        𝓝 (0 : adelesAway F S) :=
      (continuous_const_add x).continuousAt.preimage_mem_nhds hev
    obtain ⟨r, hr0, hr_cof, hr_sub⟩ := exists_adelesAwayBox_subset_of_mem_nhds_zero hnhds
    exact ⟨r, hr0, hr_cof, fun k hk ↦ hr_sub hk⟩
  choose r hr0 hr_cof hr_eq using hloc
  let V : adelesAway F S → Set (adelesAway F S) := fun x ↦
    if hx : x ∈ Hm then x +ᵥ (adelesAwayBox F S (r x hx) : Set (adelesAway F S)) else ∅
  have hV_open : ∀ x : adelesAway F S, IsOpen (V x) := fun x ↦ by
    by_cases hx : x ∈ Hm
    · simp only [V, hx, ↓reduceDIte]
      exact (isOpen_adelesAwayBox ((hr_cof x hx).mono fun _ hv ↦ hv.le)).vadd x
    · simp only [V, hx, ↓reduceDIte, isOpen_empty]
  have hV_cover : (Hm : Set (adelesAway F S)) ⊆ ⋃ x : adelesAway F S, V x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    have hVx : V x = x +ᵥ (adelesAwayBox F S (r x hx) : Set (adelesAway F S)) :=
      dite_eq_left (SetLike.mem_coe.mp hx)
    rw [hVx]
    exact ⟨0, zero_mem _, add_zero x⟩
  obtain ⟨t, ht⟩ := hHm_compact.elim_finite_subcover V hV_open hV_cover
  let n : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℤ := fun v ↦
    (insert (0 : ℤ) (t.attach.image fun x ↦ if hx : x.1 ∈ Hm then r x.1 hx v else 0)).max'
      (Finset.insert_nonempty _ _)
  have hn0 : ∀ v, 0 ≤ n v := fun v ↦
    Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hn_cof : ∀ᶠ v in Filter.cofinite, n v = 0 := by
    have hcof : ∀ᶠ v in Filter.cofinite,
        ∀ x ∈ t.attach, (if hx : x.1 ∈ Hm then r x.1 hx v else 0) = 0 := by
      refine (Filter.eventually_all_finset t.attach).mpr fun x _ ↦ ?_
      by_cases hx : x.1 ∈ Hm
      · filter_upwards [hr_cof x.1 hx] with v hv
        simp only [hx, ↓reduceDIte, hv]
      · exact .of_forall fun v ↦ by simp only [hx, ↓reduceDIte]
    filter_upwards [hcof] with v hv
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (hn0 v)
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact le_rfl
    · rcases Finset.mem_image.mp hy' with ⟨x, hx, rfl⟩
      exact (hv x hx).le
  refine ⟨m, n, hm0, hm_cof, hn0, hn_cof, hm_supp, fun x k hk ↦ ?_⟩
  by_cases hxm : x ∈ Hm
  · obtain ⟨x₀, hx₀t, hx₀V⟩ := Set.mem_iUnion₂.mp (ht hxm)
    have hx₀m : x₀ ∈ Hm := by
      by_contra hnot
      simp only [V, hnot, ↓reduceDIte, Set.mem_empty_iff_false] at hx₀V
    simp only [V, hx₀m, ↓reduceDIte, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add] at hx₀V
    rcases hx₀V with ⟨u, hu, rfl⟩
    have hk' : k ∈ adelesAwayBox F S (r x₀ hx₀m) := by
      rw [mem_adelesAwayBox_iff] at hk ⊢
      intro v
      have hle : r x₀ hx₀m v ≤ n v := by
        refine Finset.le_max' _ _ (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_image.mpr ⟨⟨x₀, hx₀t⟩, Finset.mem_attach _ _, ?_⟩
        simp only [hx₀m, ↓reduceDIte]
      exact valuationBallAddSubgroup_antitone hle (hk v)
    have hfx : f (x₀ + u) = f x₀ := hr_eq x₀ hx₀m u hu
    have hfxk : f (x₀ + (u + k)) = f x₀ := hr_eq x₀ hx₀m (u + k) (add_mem hu hk')
    rw [add_assoc, hfxk, hfx]
  · have hkm : k ∈ Hm := adelesAwayBox_antitone (fun v ↦ (hm0 v).trans (hn0 v)) hk
    have hxkm : x + k ∉ Hm := fun hmem ↦ hxm (by simpa using sub_mem hmem hkm)
    rw [hm_supp _ hxkm, hm_supp _ hxm]

variable (F S) in
/-- **Countable finite-dimensional exhaustion of $C_c^\infty(\mathbb{A}_{F, f}^S)$**: because
the set of finite places of a number field $F$ is countable, there exists a countable ascending
sequence of finite-dimensional step submodules `V : ℕ → Submodule ℂ (TauCeti.localSchwartz
(adelesAway F S))` (arising from compact open valuation boxes) with `⨆ k, V k = ⊤`. -/
theorem exists_countable_exhaustion_localSchwartz_adelesAway :
    ∃ (K₁ K₂ : ℕ → AddSubgroup (adelesAway F S))
      (hK₁ : ∀ k, IsOpen (K₁ k : Set (adelesAway F S)))
      (hK₂ : ∀ k, IsCompact (K₂ k : Set (adelesAway F S))),
      Antitone K₁ ∧ Monotone K₂ ∧ (∀ k, K₁ k ≤ K₂ k) ∧
      ⨆ k : ℕ, localSchwartzStepSubmodule (hK₁ k) (hK₂ k) = ⊤ := by
  classical
  have _ : Countable (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
    countable_heightOneSpectrum_ringOfIntegers F
  let ι := {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S}
  have hι : Countable ι := inferInstance
  let T : ℕ → Finset ι :=
    if h : Nonempty ι then
      let e := (exists_surjective_nat ι).choose
      fun k ↦ (Finset.range k).image e
    else fun _ ↦ ∅
  have hT_mono : Monotone T := by
    intro a b hab
    dsimp only [T]
    split_ifs with h
    · exact Finset.image_subset_image (Finset.range_mono hab)
    · exact Subset.rfl
  have hT_cov : ∀ v : ι, ∃ k : ℕ, v ∈ T k := by
    intro v
    have hne : Nonempty ι := ⟨v⟩
    obtain ⟨n, hn⟩ := (exists_surjective_nat ι).choose_spec v
    refine ⟨n + 1, ?_⟩
    dsimp only [T]
    simp only [hne, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩
  let m : ℕ → ι → ℤ := fun k v ↦ if v ∈ T k then -(k : ℤ) else 0
  let n : ℕ → ι → ℤ := fun k v ↦ if v ∈ T k then (k : ℤ) else 0
  have hm_cof (k : ℕ) : ∀ᶠ v in Filter.cofinite, m k v = 0 := by
    filter_upwards [(T k).finite_toSet.compl_mem_cofinite] with v hv
    have hv' : v ∉ T k := by simpa using hv
    simp only [m, hv', ↓reduceIte]
  have hn_cof (k : ℕ) : ∀ᶠ v in Filter.cofinite, n k v = 0 := by
    filter_upwards [(T k).finite_toSet.compl_mem_cofinite] with v hv
    have hv' : v ∉ T k := by simpa using hv
    simp only [n, hv', ↓reduceIte]
  refine ⟨fun k ↦ adelesAwayBox F S (n k), fun k ↦ adelesAwayBox F S (m k),
    fun k ↦ isOpen_adelesAwayBox ((hn_cof k).mono fun _ h ↦ h.le),
    fun k ↦ isCompact_adelesAwayBox ((hm_cof k).mono fun _ h ↦ h.ge), ?_, ?_, ?_, ?_⟩
  · intro a b hab
    refine adelesAwayBox_antitone fun v ↦ ?_
    dsimp only [n]
    by_cases hva : v ∈ T a
    · have hvb : v ∈ T b := hT_mono hab hva
      simp only [hva, hvb, ↓reduceIte]
      exact Int.ofNat_le.mpr hab
    · simp only [hva, ↓reduceIte]
      split_ifs
      · exact Int.natCast_nonneg b
      · exact le_rfl
  · intro a b hab
    refine adelesAwayBox_antitone fun v ↦ ?_
    dsimp only [m]
    by_cases hva : v ∈ T a
    · have hvb : v ∈ T b := hT_mono hab hva
      simp only [hva, hvb, ↓reduceIte]
      exact neg_le_neg (Int.ofNat_le.mpr hab)
    · simp only [hva, ↓reduceIte]
      split_ifs
      · exact neg_nonpos.mpr (Int.natCast_nonneg b)
      · exact le_rfl
  · intro k
    refine adelesAwayBox_antitone fun v ↦ ?_
    dsimp only [m, n]
    split_ifs <;> omega
  · rw [eq_top_iff]
    intro f _
    obtain ⟨mf, nf, hmf0, hmf_cof, hnf0, hnf_cof, hsupp, hinv⟩ :=
      exists_adelesAwayBox_support_and_invariance f.2
    have hfinA : {v : ι | mf v ≠ 0 ∨ nf v ≠ 0}.Finite := by
      have h1 : {v | mf v ≠ 0}.Finite := hmf_cof
      have h2 : {v | nf v ≠ 0}.Finite := hnf_cof
      exact h1.union h2
    let A : Finset ι := hfinA.toFinset
    choose idx hidx using hT_cov
    let k₁ : ℕ := A.sup idx
    let k₂ : ℕ := A.sup fun v ↦ (-mf v).toNat
    let k₃ : ℕ := A.sup fun v ↦ (nf v).toNat
    let k : ℕ := max k₁ (max k₂ k₃)
    refine Submodule.mem_iSup_of_mem k ?_
    rw [mem_localSchwartzStepSubmodule_iff, mem_localSchwartzStep_iff]
    have hA_sub : ∀ v ∈ A, v ∈ T k := fun v hvA ↦
      hT_mono ((Finset.le_sup (f := idx) hvA).trans (le_max_left _ _)) (hidx v)
    have hle_m : adelesAwayBox F S mf ≤ adelesAwayBox F S (m k) := by
      refine adelesAwayBox_antitone fun v ↦ ?_
      by_cases hvA : v ∈ A
      · simp only [m, hA_sub v hvA, ↓reduceIte]
        have hkm : (-mf v).toNat ≤ k :=
          (Finset.le_sup (f := fun w ↦ (-mf w).toNat) hvA).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        have hmfv := hmf0 v
        omega
      · have hmv0 : mf v = 0 := by
          by_contra hne
          exact hvA (hfinA.mem_toFinset.mpr (Or.inl hne))
        rw [hmv0]
        dsimp only [m]
        split_ifs <;> omega
    have hle_n : adelesAwayBox F S (n k) ≤ adelesAwayBox F S nf := by
      refine adelesAwayBox_antitone fun v ↦ ?_
      by_cases hvA : v ∈ A
      · simp only [n, hA_sub v hvA, ↓reduceIte]
        have hkn : (nf v).toNat ≤ k :=
          (Finset.le_sup (f := fun w ↦ (nf w).toNat) hvA).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        have hnfv := hnf0 v
        omega
      · have hnv0 : nf v = 0 := by
          by_contra hne
          exact hvA (hfinA.mem_toFinset.mpr (Or.inr hne))
        rw [hnv0]
        dsimp only [n]
        split_ifs <;> omega
    exact ⟨fun x hx ↦ hsupp x fun hxm ↦ hx (hle_m hxm),
      fun x u hu ↦ hinv x u (hle_n hu)⟩

/-- For every $f \in C_c^\infty(\mathbb{A}_{F, f}^S)$, there is a finite set $T$ of places
$v \notin S$ and depths $k_v \in \mathbb{N}$ ($v \in T$) such that every $u \in
\prod_{v \notin S} \mathcal{O}_v^\times$ with $u_v \in U(F_v, k_v)$ for $v \in T$ fixes $f$
under `profiniteUnitsAwayRep F S`. -/
theorem exists_unitFiltration_box_stabilizes_profiniteUnitsAwayRep
    (f : TauCeti.localSchwartz (adelesAway F S)) :
    ∃ (T : Finset {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S})
      (k : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℕ),
      ∀ u : profiniteUnitsAway F S,
        (∀ v ∈ T, Units.map (algebraMap (v.1.adicCompletionIntegers F)
          (v.1.adicCompletion F)).toMonoidHom (u v) ∈
            TauCeti.unitFiltration (v.1.adicCompletion F) (k v)) →
        profiniteUnitsAwayRep F S u f = f := by
  classical
  obtain ⟨m, n, hm0, hm_cof, hn0, hn_cof, hsupp, hinv⟩ :=
    exists_adelesAwayBox_support_and_invariance f.2
  have hfin_mn : {v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} |
      m v ≠ 0 ∨ n v ≠ 0}.Finite := by
    have h1 : {v | m v ≠ 0}.Finite := hm_cof
    have h2 : {v | n v ≠ 0}.Finite := hn_cof
    exact h1.union h2
  let T : Finset {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} := hfin_mn.toFinset
  let k : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S} → ℕ :=
    fun v ↦ (n v - m v).toNat
  refine ⟨T, k, fun u hu ↦ Subtype.ext (funext fun x ↦ ?_)⟩
  rw [profiniteUnitsAwayRep_apply]
  by_cases hxm : x ∈ adelesAwayBox F S m
  · have hdiff : profiniteUnitsAwayMul F S u⁻¹ x - x ∈ adelesAwayBox F S n := by
      rw [mem_adelesAwayBox_iff]
      intro v
      have hxm_v : x v ∈ TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) (m v) :=
        mem_adelesAwayBox_iff.mp hxm v
      have hsub_eq : (profiniteUnitsAwayMul F S u⁻¹ x - x) v =
          ((((u⁻¹ v : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) - 1) * x v) := by
        change ((u⁻¹ v : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) * x v - x v = _
        ring
      rw [hsub_eq]
      by_cases hvT : v ∈ T
      · have huv : adicCompletionUnitToLocalUnit v.1 (u v) ∈
            TauCeti.unitFiltration (v.1.adicCompletion F) (k v) := hu v hvT
        have huinv_v : adicCompletionUnitToLocalUnit v.1 (u⁻¹ v) ∈
            TauCeti.unitFiltration (v.1.adicCompletion F) (k v) := by
          have heq : adicCompletionUnitToLocalUnit v.1 (u⁻¹ v) =
              (adicCompletionUnitToLocalUnit v.1 (u v))⁻¹ := by
            change Units.map _ (u v)⁻¹ = (Units.map _ (u v))⁻¹
            exact map_inv _ (u v)
          rw [heq]
          exact (TauCeti.unitFiltration (v.1.adicCompletion F) (k v)).inv_mem huv
        have hsub_ball : ((u⁻¹ v : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) - 1 ∈
            TauCeti.valuationBall (v.1.adicCompletion F) (k v) := by
          simpa [coe_adicCompletionUnitToLocalUnit] using
            sub_one_mem_valuationBall_of_mem_unitFiltration huinv_v
        have hle : n v ≤ (k v : ℤ) + m v := by
          have hnm : 0 ≤ n v - m v := sub_nonneg.mpr ((hm0 v).trans (hn0 v))
          have hkv : (k v : ℤ) = n v - m v := Int.toNat_of_nonneg hnm
          omega
        rw [TauCeti.mem_valuationBallAddSubgroup_iff]
        exact (TauCeti.mul_mem_valuationBall hsub_ball hxm_v).imp id
          ((WithZero.exp_le_exp.mpr hle).trans)
      · have hmv0 : m v = 0 := by
          by_contra hne
          exact hvT (hfin_mn.mem_toFinset.mpr (Or.inl hne))
        have hnv0 : n v = 0 := by
          by_contra hne
          exact hvT (hfin_mn.mem_toFinset.mpr (Or.inr hne))
        rw [hnv0, valuationBallAddSubgroup_zero_eq_adicCompletionIntegers]
        rw [hmv0, valuationBallAddSubgroup_zero_eq_adicCompletionIntegers] at hxm_v
        have hsub : ((u⁻¹ v : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) - 1 ∈
            v.1.adicCompletionIntegers F :=
          sub_mem (u⁻¹ v).1.2 (one_mem (v.1.adicCompletionIntegers F))
        exact mul_mem (s := v.1.adicCompletionIntegers F) hsub hxm_v
    have heq : profiniteUnitsAwayMul F S u⁻¹ x =
        x + (profiniteUnitsAwayMul F S u⁻¹ x - x) := by
      abel
    rw [heq]
    exact hinv x _ hdiff
  · have huxm : profiniteUnitsAwayMul F S u⁻¹ x ∉ adelesAwayBox F S m := fun hmem ↦
      hxm ((profiniteUnitsAwayMul_mem_box_iff u⁻¹ m x).mp hmem)
    rw [hsupp _ huxm, hsupp _ hxm]

/-- The stabilizer `{u : profiniteUnitsAway F S | profiniteUnitsAwayRep F S u f = f}` of any
$f \in C_c^\infty(\mathbb{A}_{F, f}^S)$ is an open subgroup of `profiniteUnitsAway F S`. -/
theorem isOpen_stabilizer_profiniteUnitsAwayRep
    (f : TauCeti.localSchwartz (adelesAway F S)) :
    IsOpen {u : profiniteUnitsAway F S | profiniteUnitsAwayRep F S u f = f} := by
  let H : Subgroup (profiniteUnitsAway F S) :=
    { carrier := {u : profiniteUnitsAway F S | profiniteUnitsAwayRep F S u f = f}
      one_mem' := by simp
      mul_mem' := fun {u v} hu hv ↦ by
        change profiniteUnitsAwayRep F S (u * v) f = f
        rw [map_mul, mul_apply_eq_comp, hv, hu]
      inv_mem' := fun {u} hu ↦ by
        change profiniteUnitsAwayRep F S u⁻¹ f = f
        calc profiniteUnitsAwayRep F S u⁻¹ f
          _ = profiniteUnitsAwayRep F S u⁻¹ (profiniteUnitsAwayRep F S u f) := by rw [hu]
          _ = profiniteUnitsAwayRep F S (u⁻¹ * u) f := by rw [← mul_apply_eq_comp, ← map_mul]
          _ = f := by simp }
  obtain ⟨T, k, hT⟩ := exists_unitFiltration_box_stabilizes_profiniteUnitsAwayRep f
  let U : Set (profiniteUnitsAway F S) := (T : Set _).pi fun v ↦
    {w : (v.1.adicCompletionIntegers F)ˣ |
      Units.map (algebraMap (v.1.adicCompletionIntegers F) (v.1.adicCompletion F)).toMonoidHom w ∈
        TauCeti.unitFiltration (v.1.adicCompletion F) (k v)}
  have hU_open : IsOpen U := by
    refine isOpen_set_pi T.finite_toSet fun v _ ↦ ?_
    have hcont_map : Continuous (Units.map
        (algebraMap (v.1.adicCompletionIntegers F) (v.1.adicCompletion F)).toMonoidHom) :=
      Units.continuous_iff.mpr
        ⟨continuous_subtype_val.comp Units.continuous_val,
          continuous_subtype_val.comp Units.continuous_coe_inv⟩
    exact (TauCeti.isOpen_unitFiltration (k v)).preimage hcont_map
  have hU_one : (1 : profiniteUnitsAway F S) ∈ U := fun v _ ↦ by
    change Units.map _ (1 : (v.1.adicCompletionIntegers F)ˣ) ∈
      TauCeti.unitFiltration (v.1.adicCompletion F) (k v)
    rw [map_one]
    exact one_mem _
  have hU_sub : U ⊆ H := fun u hu ↦ hT u fun v hv ↦ hu v hv
  exact H.isOpen_of_mem_nhds (mem_of_superset (hU_open.mem_nhds hU_one) hU_sub)

end RestrictedProductAway

end AdelicTheta
