module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceBlowupTower
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.WeakTransformColength

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.NoetherianSpace
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk

/-!
# Zariski Principalization of Ideal Sheaves on Regular Surfaces

This module proves Zariski's 1938 principalization theorem for ideal sheaves on regular Noetherian
surfaces: for any regular Noetherian scheme `Y` of Krull dimension at most `2` and any ideal sheaf
`I` with dense support complement, there exists a finite sequence of closed-point blowups
`h : Z ⟶ Y` (`IsPointBlowupTower n h`) such that `I.comap h` is an effective Cartier divisor, and
`h` is an isomorphism over every open `U ⊆ Y` on which `I|_U` is already effective Cartier.

## Main declarations

* `AlgebraicGeometry.nonCartierLocus`: the locus of points where `I.stalkIdeal y` is not principal.
* `AlgebraicGeometry.totalColength`: the global colength invariant
  `∑ᶠ y : Y, idealColength (hdim_y y) (I.stalkIdeal y) : ℕ`.
* `AlgebraicGeometry.totalColength_pointBlowup_lt`: blowing up any point `y ∈ nonCartierLocus I`
  strictly decreases `totalColength`.
* `AlgebraicGeometry.exists_pointBlowupTower_principalization`: Zariski's principalization theorem
  on regular Noetherian surfaces by closed-point blowups.
-/

public section

universe u

open CategoryTheory Limits IsLocalRing TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.Localization reesAlgebra

namespace AlgebraicGeometry

noncomputable section

/-! ### 1. Stalk characterization and finiteness of the non-Cartier locus -/

/-- On a locally Noetherian scheme, an ideal sheaf with dense support complement has nonzero
stalk ideals at every point. -/
theorem stalkIdeal_ne_bot_of_dense_support_compl {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {I : Y.IdealSheafData} (hI : Dense (I.support.compl : Set Y)) (y : Y) :
    I.stalkIdeal y ≠ ⊥ := by
  classical
  intro hbot
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  let Ua : Y.affineOpens := ⟨U, hU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hyU⟩
  have hloc := Ua.2.isLocalization_stalk ⟨y, hyU⟩
  have _ : IsNoetherianRing Γ(Y, Ua) := IsLocallyNoetherian.component_noetherian Ua
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (I.ideal Ua)
  have hkill : ∀ f ∈ S, ∃ r ∈ (Ua.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl, r * f = 0 := by
    intro f hf
    have hfI : f ∈ I.ideal Ua := hS ▸ Ideal.subset_span hf
    have hg0 : (Y.presheaf.germ Ua y hyU) f = 0 := by
      have hmem : (Y.presheaf.germ Ua y hyU) f ∈ I.stalkIdeal y := by
        rw [I.stalkIdeal_eq_map_germ Ua y hyU]; exact Ideal.mem_map_of_mem _ hfI
      rwa [hbot, Ideal.mem_bot] at hmem
    obtain ⟨r, hr⟩ := (IsLocalization.map_eq_zero_iff
      (Ua.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl (Y.presheaf.stalk y) f).mp hg0
    exact ⟨r.1, r.2, hr⟩
  choose r hrP hrf using fun f : S ↦ hkill f.1 f.2
  let R : Γ(Y, Ua) := ∏ f : S, r f
  have hRP : R ∈ (Ua.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl :=
    Submonoid.prod_mem _ fun f _ ↦ hrP f
  have hyR : y ∈ Y.basicOpen R :=
    (Y.mem_basicOpen R y hyU).mpr
      ((IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk y) _ R).mpr hRP)
  have hI_basic : I.ideal (Y.affineBasicOpen R) = ⊥ := by
    rw [← I.map_ideal_basicOpen]
    have hbot_map : (I.ideal Ua).map (Y.presheaf.map (homOfLE (Y.basicOpen_le R)).op).hom = ⊥ := by
      rw [← hS, Ideal.submodule_span_eq, Ideal.map_span, Ideal.span_eq_bot]
      rintro _ ⟨f, hf, rfl⟩
      let _ := Ua.2.isLocalization_basicOpen R
      have hRf0 : R * f = 0 := by
        have hR_split : R = r ⟨f, hf⟩ * ∏ g ∈ Finset.univ.erase ⟨f, hf⟩, r g :=
          (Finset.mul_prod_erase Finset.univ r (Finset.mem_univ _)).symm
        rw [hR_split, mul_right_comm, hrf ⟨f, hf⟩, zero_mul]
      exact (IsLocalization.map_eq_zero_iff (Submonoid.powers R) _ f).mpr
        ⟨⟨R, 1, pow_one R⟩, hRf0⟩
    exact hbot_map
  obtain ⟨w, hwR, hwC⟩ :=
    hI.inter_open_nonempty (Y.basicOpen R : Set Y) (Y.basicOpen R).isOpen ⟨y, hyR⟩
  have hw_top : I.stalkIdeal w = ⊤ := by
    have hnot : w ∉ I.support := hwC
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := Y.affineBasicOpen R) hwR] at hnot
    have hne : I.stalkIdeal w ≠ ⊤ → False := fun hne ↦ by
      rw [I.stalkIdeal_eq_map_germ (Y.affineBasicOpen R) w hwR, hI_basic, Ideal.map_bot] at hne
      apply hnot
      rw [hI_basic, Scheme.mem_zeroLocus_iff]
      intro s hs
      rw [Ideal.mem_bot.mp hs]
      simp
    exact not_not.mp hne
  have hw_bot : I.stalkIdeal w = ⊥ := by
    rw [I.stalkIdeal_eq_map_germ (Y.affineBasicOpen R) w hwR, hI_basic, Ideal.map_bot]
  exact bot_ne_top (hw_bot.symm.trans hw_top)

/-- The non-Cartier locus of an ideal sheaf `I` on `Y`: points whose stalk ideal is not
principal. -/
def nonCartierLocus {Y : Scheme.{u}} (I : Y.IdealSheafData) : Set Y :=
  {y : Y | ¬ (I.stalkIdeal y).IsPrincipal}

/-- Membership characterization for `nonCartierLocus`. -/
@[simp]
theorem mem_nonCartierLocus_iff {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y) :
    y ∈ nonCartierLocus I ↔ ¬ (I.stalkIdeal y).IsPrincipal := Iff.rfl

/-- On a regular scheme `Y`, an ideal sheaf `I` with dense support complement is effective
Cartier iff `nonCartierLocus I = ∅`. -/
theorem isEffectiveCartier_iff_nonCartierLocus_eq_empty {Y : Scheme.{u}} [IsRegular Y]
    {I : Y.IdealSheafData} (hI : Dense (I.support.compl : Set Y)) :
    I.IsEffectiveCartier ↔ nonCartierLocus I = ∅ := by
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff_forall_exists_map_germ_eq_span_singleton]
  constructor
  · intro hcart
    ext y
    simp only [nonCartierLocus, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
    obtain ⟨a, -, ha⟩ := hcart ⟨U, hU⟩ y hyU
    rw [I.stalkIdeal_eq_map_germ ⟨U, hU⟩ y hyU, ha]
    exact ⟨⟨a, rfl⟩⟩
  · intro hempty U y hyU
    have _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
    have hprinc : (I.stalkIdeal y).IsPrincipal := by
      by_contra hnot
      have : y ∈ nonCartierLocus I := hnot
      rw [hempty] at this; exact this
    obtain ⟨a, ha⟩ := hprinc.principal
    have ha0 : a ≠ 0 := by
      intro h0
      apply stalkIdeal_ne_bot_of_dense_support_compl hI y
      rw [ha, h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero]
    refine ⟨a, (isRegular_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero ha0)).isSMulRegular, ?_⟩
    rw [← I.stalkIdeal_eq_map_germ U y hyU, ha, Ideal.submodule_span_eq]

/-- Every stalk of a scheme `Y` of Krull dimension `≤ 2` has `ringKrullDim ≤ 2`. -/
theorem ringKrullDim_stalk_le_two {Y : Scheme.{u}} (hdim : topologicalKrullDim Y ≤ 2) (y : Y) :
    ringKrullDim (Y.presheaf.stalk y) ≤ 2 := by
  rw [ringKrullDim_stalk_eq_coheight]
  calc (Order.coheight y : WithBot ℕ∞)
      ≤ ⨆ x : Y, (Order.coheight x : WithBot ℕ∞) :=
        le_iSup (fun x : Y ↦ (Order.coheight x : WithBot ℕ∞)) y
    _ = topologicalKrullDim Y := (TauCeti.topologicalKrullDim_eq_iSup_coheight Y).symm
    _ ≤ 2 := hdim

/-- On a regular surface, every point in `nonCartierLocus I` has coheight `2` (and hence is a
closed point). -/
theorem coheight_eq_two_of_mem_nonCartierLocus {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {I : Y.IdealSheafData} {y : Y}
    (hy : y ∈ nonCartierLocus I) :
    Order.coheight y = 2 := by
  have _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hle : ringKrullDim (Y.presheaf.stalk y) ≤ 2 := ringKrullDim_stalk_le_two hdim y
  apply WithBot.coe_injective
  rw [← ringKrullDim_stalk_eq_coheight]
  rcases hle.lt_or_eq with hlt | heq
  · exfalso
    have _ := TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one
      (Order.le_of_lt_succ hlt)
    exact hy (IsPrincipalIdealRing.principal (I.stalkIdeal y))
  · exact heq

/-- On a regular scheme, `nonCartierLocus I` is closed whenever `I.support.compl` is dense. -/
theorem isClosed_nonCartierLocus {Y : Scheme.{u}} [IsRegular Y]
    {I : Y.IdealSheafData} (hI : Dense (I.support.compl : Set Y)) :
    IsClosed (nonCartierLocus I) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  have _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hprinc : (I.stalkIdeal y).IsPrincipal := not_not.mp hy
  obtain ⟨a, ha⟩ := hprinc.principal
  have ha0 : a ≠ 0 := by
    intro h0
    exact stalkIdeal_ne_bot_of_dense_support_compl hI y
      (by rw [ha, h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero])
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  let Ua : Y.affineOpens := ⟨U, hU⟩
  have hmap : (I.ideal Ua).map (Y.presheaf.germ Ua.1 y hyU).hom = Ideal.span {a} := by
    rw [← I.stalkIdeal_eq_map_germ Ua y hyU, ha, Ideal.submodule_span_eq]
  obtain ⟨V, hyV, b, -, hVb⟩ :=
    Scheme.IdealSheafData.exists_eq_span_singleton_of_map_germ_eq_span_singleton Ua hyU
      (isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero ha0)).isSMulRegular
      hmap
  refine ⟨V.1, fun z hzV hzNC ↦ hzNC ?_, V.1.isOpen, hyV⟩
  rw [I.stalkIdeal_eq_map_germ V z hzV, hVb, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨(Y.presheaf.germ V z hzV) b, rfl⟩⟩

/-- In a Noetherian scheme, any closed set whose points are all closed points is finite. -/
private lemma finite_of_isClosed_of_forall_isClosed_singleton {Y : Scheme.{u}} [IsNoetherian Y]
    {Z : Set Y} (hZc : IsClosed Z) (hpt : ∀ y ∈ Z, IsClosed ({y} : Set Y)) :
    Z.Finite := by
  have _ : NoetherianSpace Z := inferInstance
  have hcomp_fin : (irreducibleComponents Z).Finite :=
    NoetherianSpace.finite_irreducibleComponents
  have hsub : ∀ C ∈ irreducibleComponents Z, ∃ y : Z, C = {y} := by
    intro C hC
    have hC_irred : IsIrreducible C := hC.1
    have hC_closed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
    have hC_in_Y : IsIrreducible (Subtype.val '' C) := hC_irred.image Subtype.val
      continuous_subtype_val.continuousOn
    have hC_closed_Y : IsClosed (Subtype.val '' C) :=
      hZc.isClosedEmbedding_subtypeVal.isClosedMap C hC_closed
    obtain ⟨η, hη⟩ := QuasiSober.sober hC_in_Y hC_closed_Y
    have hη_cl : Subtype.val '' C = closure ({η} : Set Y) := hη.symm
    have hη_mem : η ∈ Subtype.val '' C := hη_cl.symm ▸ subset_closure (Set.mem_singleton η)
    obtain ⟨y, hyC, rfl⟩ := hη_mem
    have hcl_eq : closure ({y.1} : Set Y) = {y.1} := (hpt y.1 y.2).closure_eq
    have hC_eq : Subtype.val '' C = {y.1} := hη_cl.trans hcl_eq
    refine ⟨y, ?_⟩
    ext w
    constructor
    · intro hw
      have hw1 : w.1 ∈ Subtype.val '' C := ⟨w, hw, rfl⟩
      rw [hC_eq, Set.mem_singleton_iff] at hw1
      exact Subtype.ext hw1
    · rintro rfl; exact hyC
  have hZ_fin : (Set.univ : Set Z).Finite := by
    rw [← sUnion_irreducibleComponents]
    refine hcomp_fin.sUnion fun C hC ↦ ?_
    obtain ⟨y, rfl⟩ := hsub C hC
    exact Set.finite_singleton y
  have himg := hZ_fin.image (Subtype.val : Z → Y)
  simpa using himg

/-- On a regular Noetherian surface, `nonCartierLocus I` is finite. -/
theorem finite_nonCartierLocus {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2) {I : Y.IdealSheafData}
    (hI : Dense (I.support.compl : Set Y)) :
    (nonCartierLocus I).Finite :=
  finite_of_isClosed_of_forall_isClosed_singleton (isClosed_nonCartierLocus hI)
    fun _ hy ↦ isClosed_singleton_of_coheight_eq_two hdim
      (coheight_eq_two_of_mem_nonCartierLocus hdim hy)

/-- On an open `U` where `I|_U` is effective Cartier, `U` is disjoint from `nonCartierLocus I`. -/
theorem notMem_nonCartierLocus_of_isEffectiveCartier_comap {Y : Scheme.{u}} [IsRegular Y]
    {I : Y.IdealSheafData} {U : Y.Opens} (hU : (I.comap U.ι).IsEffectiveCartier)
    {y : Y} (hyU : y ∈ U) :
    y ∉ nonCartierLocus I := by
  intro hNC
  let u : U.toScheme := ⟨y, hyU⟩
  have hiso : IsIso (U.ι.stalkMap u) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := U.ι)).mp inferInstance).2 u
  let e : Y.presheaf.stalk y ≃+* U.toScheme.presheaf.stalk u :=
    (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
  obtain ⟨V, hV, huV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top u)
  obtain ⟨a, -, ha⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff_forall_exists_map_germ_eq_span_singleton
      (I.comap U.ι)).mp hU ⟨V, hV⟩ u huV
  have hst : (I.stalkIdeal y).map e.toRingHom = Ideal.span {a} := by
    have h1 : (I.comap U.ι).stalkIdeal u = (I.stalkIdeal y).map e.toRingHom :=
      Scheme.IdealSheafData.stalkIdeal_comap I U.ι u
    rw [← h1, (I.comap U.ι).stalkIdeal_eq_map_germ ⟨V, hV⟩ u huV, ha]
  apply hNC
  refine ⟨⟨e.symm a, ?_⟩⟩
  have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := by
    ext z; exact e.symm_apply_apply z
  calc I.stalkIdeal y = (I.stalkIdeal y).map (RingHom.id _) := (Ideal.map_id _).symm
    _ = ((I.stalkIdeal y).map e.toRingHom).map e.symm.toRingHom := by
        rw [Ideal.map_map, hcomp]
    _ = (Ideal.span {a}).map e.symm.toRingHom := by rw [hst]
    _ = Ideal.span {e.symm a} := by rw [Ideal.map_span, Set.image_singleton]; rfl

/-! ### 2. Global colength invariant -/

/-- The stalk colength at a single point `y : Y` on a regular surface `Y`. -/
def stalkColength {Y : Scheme.{u}} [IsRegular Y] (hdim : topologicalKrullDim Y ≤ 2)
    (I : Y.IdealSheafData) (y : Y) : ℕ :=
  let _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  idealColength (ringKrullDim_stalk_le_two hdim y) (I.stalkIdeal y)

/-- The stalk colength of the unit ideal sheaf `⊤` is `0`. -/
@[simp]
theorem stalkColength_top {Y : Scheme.{u}} [IsRegular Y] (hdim : topologicalKrullDim Y ≤ 2)
    (y : Y) : stalkColength hdim (⊤ : Y.IdealSheafData) y = 0 := by
  let _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  dsimp only [stalkColength]
  rw [Scheme.IdealSheafData.stalkIdeal_top, idealColength_eq_zero_iff_isPrincipal _ top_ne_bot]
  exact ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩

/-- `stalkColength hdim I y = 0` iff `y ∉ nonCartierLocus I` (when `I.support.compl` is dense). -/
theorem stalkColength_eq_zero_iff {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {I : Y.IdealSheafData}
    (hI : Dense (I.support.compl : Set Y)) (y : Y) :
    stalkColength hdim I y = 0 ↔ y ∉ nonCartierLocus I := by
  let _ : IsRegularLocalRing (Y.presheaf.stalk y) := ‹IsRegular Y›.isRegularLocalRing_stalk y
  dsimp only [stalkColength, nonCartierLocus]
  rw [idealColength_eq_zero_iff_isPrincipal _ (stalkIdeal_ne_bot_of_dense_support_compl hI y),
    Set.mem_ofPred_eq, not_not]

/-- The support of `stalkColength hdim I` is `nonCartierLocus I`. -/
theorem support_stalkColength {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {I : Y.IdealSheafData}
    (hI : Dense (I.support.compl : Set Y)) :
    Function.support (stalkColength hdim I) = nonCartierLocus I := by
  ext y
  rw [Function.mem_support, ne_eq, stalkColength_eq_zero_iff hdim hI y, not_not]

/-- The global colength invariant of an ideal sheaf `I` on a regular Noetherian surface `Y`. -/
def totalColength {Y : Scheme.{u}} [IsRegular Y] (hdim : topologicalKrullDim Y ≤ 2)
    (I : Y.IdealSheafData) : ℕ :=
  ∑ᶠ y : Y, stalkColength hdim I y

/-- The global colength of the unit ideal sheaf `⊤` is `0`. -/
@[simp]
theorem totalColength_top {Y : Scheme.{u}} [IsRegular Y] (hdim : topologicalKrullDim Y ≤ 2) :
    totalColength hdim (⊤ : Y.IdealSheafData) = 0 := by
  simp [totalColength]

/-- `totalColength hdim I = 0` iff `I` is an effective Cartier divisor. -/
theorem totalColength_eq_zero_iff {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2) {I : Y.IdealSheafData}
    (hI : Dense (I.support.compl : Set Y)) :
    totalColength hdim I = 0 ↔ I.IsEffectiveCartier := by
  have hfin : (Function.support (stalkColength hdim I)).Finite := by
    rw [support_stalkColength hdim hI]; exact finite_nonCartierLocus hdim hI
  rw [totalColength, finsum_eq_sum _ hfin, Finset.sum_eq_zero_iff,
    isEffectiveCartier_iff_nonCartierLocus_eq_empty hI]
  constructor
  · intro h0
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    have hmem : y ∈ hfin.toFinset := hfin.mem_toFinset.mpr
      (by rw [support_stalkColength hdim hI]; exact hy)
    exact (stalkColength_eq_zero_iff hdim hI y).mp (h0 y hmem) hy
  · intro hempty y hy
    rw [hfin.mem_toFinset, support_stalkColength hdim hI, hempty] at hy
    exact False.elim hy

/-! ### 3. Chart transport and strict colength drop under closed-point blowup -/

/-- Pullback along a point blowup preserves density of `I.support.compl`. -/
theorem dense_support_compl_pointBlowup {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {I : Y.IdealSheafData}
    (hI : Dense (I.support.compl : Set Y)) {y : Y} (hy : Order.coheight y = 2) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy
    let J := pointIdeal Y y hyc
    Dense (((I.comap J.blowupToBase).support.compl : Set J.blowup)) := by
  intro hyc J
  let π := J.blowupToBase
  have hmod : IsModification π := isModification_pointBlowupToBase hdim hy
  obtain ⟨U, -, hU_dense, hU_iso⟩ := hmod.exists_isIso_morphismRestrict
  rw [dense_iff_inter_open]
  intro W hW_open hW_ne
  obtain ⟨w₀, hw₀W, hw₀U⟩ := hU_dense.inter_open_nonempty W hW_open hW_ne
  let V : Set (π ⁻¹ᵁ U) := Subtype.val ⁻¹' W
  have hV_open : IsOpen V := hW_open.preimage continuous_subtype_val
  have hV_ne : V.Nonempty := ⟨⟨w₀, hw₀U⟩, hw₀W⟩
  let hHomeo := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (π ∣_ U)))
  have himg_open_U : IsOpen (hHomeo '' V) := hHomeo.isOpenMap V hV_open
  have himg_open_Y : IsOpen (Subtype.val '' (hHomeo '' V)) :=
    U.isOpen.isOpenMap_subtype_val _ himg_open_U
  have himg_ne : (Subtype.val '' (hHomeo '' V)).Nonempty := (hV_ne.image hHomeo).image Subtype.val
  obtain ⟨u, ⟨⟨u', hu', rfl⟩, huC⟩⟩ := hI.inter_open_nonempty _ himg_open_Y himg_ne
  obtain ⟨⟨w, hwU⟩, hwV, hwu⟩ := hu'
  have hπw : π w = u' := by
    have h1 : (π ∣_ U ≫ U.ι) ⟨w, hwU⟩ = U.ι u' := congrArg U.ι hwu
    rw [morphismRestrict_ι] at h1
    exact h1
  refine ⟨w, hwV, ?_⟩
  change w ∉ ((I.comap π).support : Set J.blowup)
  rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Set.mem_preimage, hπw]
  exact huC

/-- On `Spec R`, `(ofIdealTop K).ideal ⊤ = K`. -/
private lemma ofIdealTop_ideal_top {R : CommRingCat.{u}} (K : Ideal Γ(Spec R, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop K).ideal ⟨⊤, isAffineOpen_top _⟩ = K := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  have hid : (Spec R).presheaf.map (homOfLE (le_top : ⊤ ≤ ⊤)).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [hid]
  exact Ideal.map_id K

/-- Pulling back `ofIdealTop L` along `Spec.map φ` yields `ofIdealTop (L.map φ)`. -/
private lemma comap_ofIdealTop_SpecMap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : Ideal R) :
    (Scheme.IdealSheafData.ofIdealTop
      (L.map (Scheme.ΓSpecIso (.of R)).inv.hom)).comap (Spec.map (CommRingCat.ofHom φ)) =
    Scheme.IdealSheafData.ofIdealTop
      ((L.map φ).map (Scheme.ΓSpecIso (.of S)).inv.hom) := by
  let J := Scheme.IdealSheafData.ofIdealTop (L.map (Scheme.ΓSpecIso (.of R)).inv.hom)
  let f := Spec.map (CommRingCat.ofHom φ)
  refine idealSheafData_eq_of_ideal_top ?_
  rw [Scheme.IdealSheafData.ideal_comap_of_le J f ⟨⊤, isAffineOpen_top _⟩
    ⟨⊤, isAffineOpen_top _⟩ le_top, ofIdealTop_ideal_top, ofIdealTop_ideal_top]
  have happ : f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app (U := ⊤)
  rw [happ, Ideal.map_map, Ideal.map_map]
  refine congrArg (Ideal.map · L) ?_
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom =
    (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv).hom
  exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm

/-- Stalk ideal of `I.comap π` along a stalk-isomorphism chart `φ : Spec B ⟶ Z` lying over
`Spec.map (algebraMap A B) ≫ Y.fromSpecStalk y`. -/
private lemma exists_stalk_equiv_of_chart {Y Z : Scheme.{u}} {y : Y}
    {B : Type u} [CommRing B] [Algebra (Y.presheaf.stalk y) B]
    (π : Z ⟶ Y) (φ : Spec (.of B) ⟶ Z)
    (hcomp : φ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) B)) ≫
      Y.fromSpecStalk y)
    (hiso_stalk : ∀ p : Spec (.of B), IsIso (φ.stalkMap p))
    (I : Y.IdealSheafData) (p : Spec (.of B)) [p.asIdeal.IsPrime] :
    ∃ e : Localization.AtPrime p.asIdeal ≃+* Z.presheaf.stalk (φ p),
      (((I.stalkIdeal y).map (algebraMap (Y.presheaf.stalk y) B)).map
          (algebraMap B (Localization.AtPrime p.asIdeal))).map e.toRingHom =
        (I.comap π).stalkIdeal (φ p) := by
  let A := Y.presheaf.stalk y
  let fB : Spec (.of B) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hcomap_eq : (I.comap π).comap φ =
      Scheme.IdealSheafData.ofIdealTop
        (((I.stalkIdeal y).map (algebraMap A B)).map (Scheme.ΓSpecIso (.of B)).inv.hom) := by
    rw [← Scheme.IdealSheafData.comap_comp, hcomp, Scheme.IdealSheafData.comap_comp,
      comap_fromSpecStalk_eq_ofIdealTop I y]
    exact comap_ofIdealTop_SpecMap (algebraMap A B) (I.stalkIdeal y)
  let e₁ : Localization.AtPrime p.asIdeal ≃+* (Spec (.of B)).presheaf.stalk p :=
    (Spec.stalkIso (.of B) p).symm.commRingCatIsoToRingEquiv
  let K : Ideal B := (I.stalkIdeal y).map (algebraMap A B)
  have he₁ : (K.map (algebraMap B (Localization.AtPrime p.asIdeal))).map e₁.toRingHom =
      ((I.comap π).comap φ).stalkIdeal p := by
    rw [hcomap_eq, Scheme.IdealSheafData.stalkIdeal_eq_map_germ _ ⟨⊤, isAffineOpen_top _⟩ p
      (Opens.mem_top _), ofIdealTop_ideal_top]
    change (K.map (algebraMap B (Localization.AtPrime p.asIdeal))).map e₁.toRingHom =
      (K.map (Scheme.ΓSpecIso (.of B)).inv.hom).map
        ((Spec (.of B)).presheaf.germ ⊤ p (Opens.mem_top _)).hom
    conv_lhs => rw [Ideal.map_map]
    conv_rhs => rw [Ideal.map_map]
    refine congrArg (fun g : B →+* (Spec (.of B)).presheaf.stalk p ↦ K.map g) ?_
    exact congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv (R := .of B) p)
  have _ : IsIso (φ.stalkMap p) := hiso_stalk p
  let eφ : Z.presheaf.stalk (φ p) ≃+* (Spec (.of B)).presheaf.stalk p :=
    (asIso (φ.stalkMap p)).commRingCatIsoToRingEquiv
  have hinv : (((I.comap π).comap φ).stalkIdeal p).map eφ.symm.toRingHom =
      (I.comap π).stalkIdeal (φ p) := by
    rw [Scheme.IdealSheafData.stalkIdeal_comap, Ideal.map_map]
    have hcomp_id : eφ.symm.toRingHom.comp (φ.stalkMap p).hom = RingHom.id _ := by
      ext z; exact eφ.symm_apply_apply z
    rw [hcomp_id, Ideal.map_id]
  refine ⟨e₁.trans eφ.symm, ?_⟩
  have htr : (e₁.trans eφ.symm).toRingHom = eφ.symm.toRingHom.comp e₁.toRingHom := rfl
  rw [htr, ← Ideal.map_map, he₁, hinv]

/-- Purely algebraic local bound: if `I_y = (g) * I'` in `A`,
`I'.map (algebraMap A B) = (a^m) * Ib`, and `e : B_P ≃+* R` transports `I_y · B_P` to `I_R`, then:
1. `(idealColength hdimR I_R : ℕ∞) ≤ localQuotientLength Ib P`;
2. if `¬ (Ib ≤ P)`, then `idealColength hdimR I_R = 0`. -/
private lemma idealColength_le_localQuotientLength_of_chart
    {A B R : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsRegularRing B] [IsDomain B] [CommRing R] [IsRegularLocalRing R]
    (hdimB : ringKrullDim B ≤ 2) (hdimR : ringKrullDim R ≤ 2)
    (hinj : Function.Injective (algebraMap A B))
    {I_y I' : Ideal A} {g a : A} {m : ℕ} {Ib P : Ideal B} [P.IsPrime]
    (hg0 : g ≠ 0) (ha0 : a ≠ 0) (hI'0 : I' ≠ ⊥)
    (hfac : I_y = Ideal.span {g} * I')
    (hmap : I'.map (algebraMap A B) = Ideal.span {algebraMap A B a ^ m} * Ib)
    (e : Localization.AtPrime P ≃+* R) {I_R : Ideal R}
    (hIR : ((I_y.map (algebraMap A B)).map (algebraMap B (Localization.AtPrime P))).map
      e.toRingHom = I_R) :
    (idealColength hdimR I_R : ℕ∞) ≤ localQuotientLength Ib P ∧
      (¬ Ib ≤ P → idealColength hdimR I_R = 0) := by
  let Bp := Localization.AtPrime P
  let loc : B →+* Bp := algebraMap B Bp
  have _ : IsRegularLocalRing Bp := isRegularRing_iff.mp ‹IsRegularRing B› P
  have hdimP : ringKrullDim Bp ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P Bp]
    exact (ringKrullDim_le_iff_height_le 2).mp hdimB ‹P.IsPrime›
  have hloc_inj : Function.Injective loc :=
    IsLocalization.injective Bp (Ideal.primeCompl_le_nonZeroDivisors P)
  have huB : algebraMap A B g * algebraMap A B a ^ m ≠ 0 := by
    refine mul_ne_zero (fun h ↦ hg0 (hinj (h.trans (map_zero _).symm))) ?_
    exact pow_ne_zero m (fun h ↦ ha0 (hinj (h.trans (map_zero _).symm)))
  have huP : loc (algebraMap A B g * algebraMap A B a ^ m) ≠ 0 :=
    fun h ↦ huB (hloc_inj (h.trans (map_zero _).symm))
  have hIb0 : Ib ≠ ⊥ := by
    intro hbot
    obtain ⟨w, hwI', hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI'0
    have hmem : algebraMap A B w ∈ I'.map (algebraMap A B) := Ideal.mem_map_of_mem _ hwI'
    rw [hmap, hbot, Ideal.mul_bot, Ideal.mem_bot] at hmem
    exact hw0 (hinj (hmem.trans (map_zero _).symm))
  have hIloc0 : Ib.map loc ≠ ⊥ := by
    intro hbot
    obtain ⟨w, hwIb, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIb0
    have hmem : loc w ∈ Ib.map loc := Ideal.mem_map_of_mem loc hwIb
    rw [hbot, Ideal.mem_bot] at hmem
    exact hw0 (hloc_inj (hmem.trans (map_zero _).symm))
  have hIy_loc : (I_y.map (algebraMap A B)).map loc =
      Ideal.span {loc (algebraMap A B g * algebraMap A B a ^ m)} * Ib.map loc := by
    rw [hfac, Ideal.map_mul, Ideal.map_span, Set.image_singleton, hmap, ← mul_assoc,
      Ideal.span_singleton_mul_span_singleton, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
  have hIy_loc0 : (I_y.map (algebraMap A B)).map loc ≠ ⊥ := by
    rw [hIy_loc]
    intro hbot
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIloc0
    have hmem : loc (algebraMap A B g * algebraMap A B a ^ m) * w ∈
        Ideal.span {loc (algebraMap A B g * algebraMap A B a ^ m)} * Ib.map loc :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hw
    rw [hbot, Ideal.mem_bot] at hmem
    exact (mul_ne_zero huP hw0) hmem
  have hcol_eq : idealColength hdimR I_R = idealColength hdimP (Ib.map loc) := by
    rw [← hIR, idealColength_map_ringEquiv hdimP hdimR e hIy_loc0, hIy_loc,
      idealColength_mul_span_singleton hdimP hIloc0 huP]
  refine ⟨?_, ?_⟩
  · rw [hcol_eq, localQuotientLength_eq]
    exact idealColength_le_length_quotient hdimP hIloc0
  · intro hnot
    obtain ⟨b, hbIb, hbP⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    have htop : Ib.map loc = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem loc hbIb)
        (IsLocalization.map_units Bp (⟨b, hbP⟩ : P.primeCompl))
    rw [hcol_eq, htop, idealColength_eq_zero_iff_isPrincipal hdimP top_ne_bot]
    exact ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩

/-- Transport `Proj.toSpecCoeff` along an equality of ideals. -/
private lemma eqToIso_proj_toSpecCoeff {R : CommRingCat.{u}} {I₁ I₂ : Ideal R} (h : I₁ = I₂) :
    (eqToIso (congrArg (fun K ↦ Proj (grade K)) h)).hom ≫ Proj.toSpecCoeff (grade I₂) =
      Proj.toSpecCoeff (grade I₁) := by
  subst h
  exact Category.id_comp _

/-- Covering of the closed fiber of `Proj (grade 𝔪) ⟶ Spec A` by the `x`-chart and the single
infinity point `infinityIdeal hxy` on the `y`-chart. -/
private lemma proj_maximalIdeal_fiber_cover {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdimA : ringKrullDim A = 2) {x y₀ : A} (hxy : Ideal.span {x, y₀} = maximalIdeal A)
    (w : Proj (grade (maximalIdeal A)))
    (hw_over : Proj.toSpecCoeff (grade (maximalIdeal A)) w =
      ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩) :
    let hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    let hym : y₀ ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    let ι₁ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away x) hxm
    let ι₂ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away y₀) hym
    let p_inf : PrimeSpectrum ((maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)) :=
      ⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩
    (∃ p, ι₁ p = w) ∨ ι₂ p_inf = w := by
  intro hxm hym ι₁ ι₂ p_inf
  by_cases hwx : w ∈ ι₁.opensRange
  · exact Or.inl hwx
  · right
    let s_fin : Fin 2 → A := ![x, y₀]
    have hs_fin : Ideal.span (Set.range s_fin) = maximalIdeal A := by
      rw [show Set.range s_fin = {x, y₀} by ext a; simp [s_fin, or_comm]]; exact hxy
    have hcov :=
      TauCeti.AlgebraicGeometry.iSup_opensRange_affineBlowupι (I := maximalIdeal A) hs_fin
    have hw_cov : w ∈ ⨆ i : Fin 2,
        (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away (s_fin i))
          (hs_fin ▸ Ideal.subset_span (Set.mem_range_self i))).opensRange := by
      rw [hcov]; trivial
    rw [Opens.mem_iSup] at hw_cov
    obtain ⟨i, hi⟩ := hw_cov
    have hwy : w ∈ ι₂.opensRange := by
      fin_cases i
      · exact False.elim (hwx hi)
      · exact hi
    obtain ⟨q, hq⟩ := hwy
    let By := (maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)
    have hq_eq : q = p_inf := by
      refine PrimeSpectrum.ext ?_
      have hle : infinityIdeal hxy ≤ q.asIdeal := by
        rw [infinityIdeal_eq_span hxy, Ideal.span_le]
        rintro b (hb | hb)
        · rw [SetLike.mem_coe, hb]
          have hcomp2 : ι₂ ≫ Proj.toSpecCoeff (grade (maximalIdeal A)) =
              Spec.map (CommRingCat.ofHom (algebraMap A By)) := by
            rw [TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra,
              TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero]
          have hq_over : Spec.map (CommRingCat.ofHom (algebraMap A By)) q =
              ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ := by
            have h1 : Proj.toSpecCoeff (grade (maximalIdeal A)) (ι₂ q) =
                Spec.map (CommRingCat.ofHom (algebraMap A By)) q := by
              rw [← hcomp2]; rfl
            rw [← h1, hq, hw_over]
          have hcomap : q.asIdeal.comap (algebraMap A By) = maximalIdeal A :=
            congrArg PrimeSpectrum.asIdeal hq_over
          have : y₀ ∈ q.asIdeal.comap (algebraMap A By) := hcomap.symm ▸ hym
          exact this
        · rw [SetLike.mem_coe, hb]
          by_contra hnot
          apply hwx
          rw [TauCeti.AlgebraicGeometry.opensRange_affineBlowupι (S := Localization.Away x) hxm,
            ← hq]
          change q ∈ ι₂ ⁻¹ᵁ Proj.basicOpen (grade (maximalIdeal A))
            (reesAlgebra.monomialDegreeOne hxm)
          rw [TauCeti.AlgebraicGeometry.affineBlowupι_preimage_basicOpen]
          exact hnot
      exact ((isMaximal_infinityIdeal hdimA hxy).eq_of_le q.isPrime.ne_top hle).symm
    rw [← hq_eq, hq]

/-- Local affine blowup chart package over a closed point `y` of coheight `2` with regular
system of parameters `(x, y₀)` in `𝒪_{Y, y}`: provides `φ₁ : Spec Bx ⟶ Bl_y(Y)` and
`φ₂ : Spec By ⟶ Bl_y(Y)` commuting with `Y.fromSpecStalk y`, having isomorphic stalks, with `φ₁`
injective, `φ₂ p_inf ∉ range φ₁`, and every fiber point over `y` lying in `range φ₁ ∪ {φ₂ p_inf}`.
-/
private lemma pointBlowup_charts_of_regular_param {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {y : Y} (hy_co : Order.coheight y = 2)
    (hdimA : ringKrullDim (Y.presheaf.stalk y) = 2)
    {x y₀ : Y.presheaf.stalk y}
    (hxy : Ideal.span {x, y₀} = maximalIdeal (Y.presheaf.stalk y)) :
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
    let J := pointIdeal Y y hyc
    let A := Y.presheaf.stalk y
    let _ : IsRegularLocalRing A := ‹IsRegular Y›.isRegularLocalRing_stalk y
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let By := (maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)
    let p_inf : PrimeSpectrum By :=
      ⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩
    ∃ (φ₁ : Spec (.of Bx) ⟶ J.blowup) (φ₂ : Spec (.of By) ⟶ J.blowup),
      (φ₁ ≫ J.blowupToBase =
        Spec.map (CommRingCat.ofHom (algebraMap A Bx)) ≫ Y.fromSpecStalk y) ∧
      (φ₂ ≫ J.blowupToBase =
        Spec.map (CommRingCat.ofHom (algebraMap A By)) ≫ Y.fromSpecStalk y) ∧
      (∀ p : Spec (.of Bx), IsIso (φ₁.stalkMap p)) ∧
      (∀ p : Spec (.of By), IsIso (φ₂.stalkMap p)) ∧
      Function.Injective φ₁ ∧
      (∀ p : PrimeSpectrum Bx, φ₁ p ≠ φ₂ p_inf) ∧
      (∀ z : J.blowup, J.blowupToBase z = y → (∃ p : PrimeSpectrum Bx, φ₁ p = z) ∨ φ₂ p_inf = z)
    := by
  intro hyc J A _ Bx By p_inf
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hym : y₀ ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let ι₁ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away x) hxm
  let ι₂ := TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away y₀) hym
  let eJ : Proj (grade (maximalIdeal A)) ≅ Proj (grade (J.stalkIdeal y)) :=
    eqToIso (congrArg (fun K ↦ Proj (grade K)) (stalkIdeal_pointIdeal_self Y y hyc).symm)
  let ψ := blowupStalkChart J y
  let φ₁ : Spec (.of Bx) ⟶ J.blowup := ι₁ ≫ eJ.hom ≫ ψ
  let φ₂ : Spec (.of By) ⟶ J.blowup := ι₂ ≫ eJ.hom ≫ ψ
  have heJ_proj : eJ.hom ≫ Proj.toSpecCoeff (grade (J.stalkIdeal y)) =
      Proj.toSpecCoeff (grade (maximalIdeal A)) :=
    eqToIso_proj_toSpecCoeff (stalkIdeal_pointIdeal_self Y y hyc).symm
  refine ⟨φ₁, φ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [φ₁, ψ]
    rw [Category.assoc, Category.assoc, blowupStalkChart_comp_blowupToBase,
      ← Category.assoc eJ.hom, heJ_proj, ← Category.assoc ι₁,
      TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra,
      TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero]
  · dsimp only [φ₂, ψ]
    rw [Category.assoc, Category.assoc, blowupStalkChart_comp_blowupToBase,
      ← Category.assoc eJ.hom, heJ_proj, ← Category.assoc ι₂,
      TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra,
      TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero]
  · intro p
    dsimp only [φ₁]
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp]
    have h1 : IsIso (ψ.stalkMap (eJ.hom (ι₁ p))) := isIso_stalkMap_blowupStalkChart J y _
    have h2 : IsIso (eJ.hom.stalkMap (ι₁ p)) := inferInstance
    have h3 : IsIso (ι₁.stalkMap p) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := ι₁)).mp inferInstance).2 p
    exact isIso_comp_of (isIso_comp_of h1 h2) h3
  · intro p
    dsimp only [φ₂]
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp]
    have h1 : IsIso (ψ.stalkMap (eJ.hom (ι₂ p))) := isIso_stalkMap_blowupStalkChart J y _
    have h2 : IsIso (eJ.hom.stalkMap (ι₂ p)) := inferInstance
    have h3 : IsIso (ι₂.stalkMap p) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := ι₂)).mp inferInstance).2 p
    exact isIso_comp_of (isIso_comp_of h1 h2) h3
  · have h1 : Function.Injective ψ := blowupStalkChart_injective J y
    have h2 : Function.Injective eJ.hom :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso eJ)).injective
    exact h1.comp (h2.comp ι₁.isOpenEmbedding.injective)
  · intro p heq
    have hψ_inj : Function.Injective ψ := blowupStalkChart_injective J y
    have heJ_inj : Function.Injective eJ.hom :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso eJ)).injective
    have hι_eq : ι₁ p = ι₂ p_inf := heJ_inj (hψ_inj heq)
    have hmem : ι₂ p_inf ∈ Proj.basicOpen (grade (maximalIdeal A))
        (reesAlgebra.monomialDegreeOne hxm) := by
      rw [← hι_eq, ← TauCeti.AlgebraicGeometry.opensRange_affineBlowupι
        (S := Localization.Away x) hxm]
      exact ⟨p, rfl⟩
    have hp_mem : p_inf ∈ ι₂ ⁻¹ᵁ Proj.basicOpen (grade (maximalIdeal A))
        (reesAlgebra.monomialDegreeOne hxm) := hmem
    rw [TauCeti.AlgebraicGeometry.affineBlowupι_preimage_basicOpen] at hp_mem
    have hs_mem : (⟨divBy x y₀, Ideal.divBy_mem_affineBlowup hxm⟩ : By) ∈ infinityIdeal hxy := by
      rw [infinityIdeal_eq_span hxy]; exact Ideal.subset_span (by simp)
    exact hp_mem hs_mem
  · intro z hz
    obtain ⟨w₀, hw₀z, hw₀_over⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq J y hz
    let w : Proj (grade (maximalIdeal A)) := eJ.inv w₀
    have heJw : eJ.hom w = w₀ :=
      congrArg (fun f : Proj (grade (J.stalkIdeal y)) ⟶ Proj (grade (J.stalkIdeal y)) ↦ f w₀)
        eJ.inv_hom_id
    have hw_over : Proj.toSpecCoeff (grade (maximalIdeal A)) w =
        ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ := by
      rw [← heJ_proj]; change Proj.toSpecCoeff (grade (J.stalkIdeal y)) (eJ.hom w) = _
      rw [heJw, hw₀_over]
    rcases proj_maximalIdeal_fiber_cover hdimA hxy w hw_over with ⟨p, hp⟩ | hpinf
    · exact Or.inl ⟨p, by change ψ (eJ.hom (ι₁ p)) = z; rw [hp, heJw, hw₀z]⟩
    · exact Or.inr (by change ψ (eJ.hom (ι₂ p_inf)) = z; rw [hpinf, heJw, hw₀z])

/-- Fiber colength drop: over a blown-up point `y ∈ nonCartierLocus I`, for any finite set `S` of
points in the fiber `π ⁻¹' {y}`, the sum of `stalkColength` over `S` is strictly less than
`stalkColength hdim I y`. -/
private lemma pointBlowup_fiber_colength_lt {Y : Scheme.{u}} [IsRegular Y]
    (hdim : topologicalKrullDim Y ≤ 2) {I : Y.IdealSheafData}
    (hI : Dense (I.support.compl : Set Y)) {y : Y} (hy : y ∈ nonCartierLocus I)
    (hy_co : Order.coheight y = 2)
    (hreg : IsRegular (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup)
    (hdim_bl : topologicalKrullDim
      (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup ≤ 2)
    (S : Finset (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowup)
    (hS : ∀ z ∈ S, (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase
      z = y) :
    ∑ z ∈ S, stalkColength hdim_bl
      (I.comap (pointIdeal Y y (isClosed_singleton_of_coheight_eq_two hdim hy_co)).blowupToBase)
      z < stalkColength hdim I y := by
  classical
  let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
  let J := pointIdeal Y y hyc
  let π := J.blowupToBase
  let A := Y.presheaf.stalk y
  have _ : IsRegularLocalRing A := ‹IsRegular Y›.isRegularLocalRing_stalk y
  have hdimA : ringKrullDim A = 2 := by rw [ringKrullDim_stalk_eq_coheight, hy_co]; rfl
  have hdimA_le : ringKrullDim A ≤ 2 := le_of_eq hdimA
  let I_y := I.stalkIdeal y
  have hIy0 : I_y ≠ ⊥ := stalkIdeal_ne_bot_of_dense_support_compl hI y
  let I' := ht2Part hdimA_le I_y
  obtain ⟨⟨g, hg0, hfac⟩, -⟩ := ht2Part_spec hdimA_le hIy0
  have hI'_ne_top : I' ≠ ⊤ := fun htop ↦
    hy ((ht2Part_eq_top_iff_isPrincipal hdimA_le hIy0).mp htop)
  have hI'_rad : I'.radical = maximalIdeal A :=
    ht2Part_radical_eq_maximalIdeal hdimA_le hIy0 hI'_ne_top
  have hI'0 : I' ≠ ⊥ := ne_bot_of_radical_eq_maximalIdeal hdimA hI'_rad
  obtain ⟨x, y₀, hxy⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdimA
  have hyx : Ideal.span {y₀, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxy
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdimA ▸ by decide)
  have hx0 : x ≠ 0 := TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hxy
  have hy0 : y₀ ≠ 0 := TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hyx
  have hfin_ord : I'.localOrder ≠ ⊤ := mt (Ideal.localOrder_eq_top_iff_eq_bot I').mp hI'0
  have hI'le : I' ≤ maximalIdeal A ^ I'.localOrder.toNat :=
    (Ideal.natCast_le_localOrder_iff I' I'.localOrder.toNat).mp (ENat.natCast_toNat hfin_ord).le
  let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
  let By := (maximalIdeal A).affineBlowup y₀ (Localization.Away y₀)
  have _ : IsRegularRing Bx := isRegularRing_affineBlowup_maximalIdeal hdimA hxy
  have _ : IsRegularRing By := isRegularRing_affineBlowup_maximalIdeal hdimA hyx
  have hdimBx : ringKrullDim Bx ≤ 2 := ringKrullDim_affineBlowup_maximalIdeal_le_two hdimA hxy
  have hdimBy : ringKrullDim By ≤ 2 := ringKrullDim_affineBlowup_maximalIdeal_le_two hdimA hyx
  have hpowx : Submonoid.powers x ≤ nonZeroDivisors A := by
    rintro _ ⟨n, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hx0) n
  have hpowy : Submonoid.powers y₀ ≤ nonZeroDivisors A := by
    rintro _ ⟨n, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hy0) n
  have _ : IsDomain (Localization.Away x) := IsLocalization.isDomain_localization hpowx
  have _ : IsDomain (Localization.Away y₀) := IsLocalization.isDomain_localization hpowy
  have _ : IsDomain Bx := Subalgebra.isDomain Bx
  have _ : IsDomain By := Subalgebra.isDomain By
  have hinj_x : Function.Injective (algebraMap A Bx) := fun a b h ↦
    IsLocalization.injective (Localization.Away x) hpowx (congrArg Subtype.val h)
  have hinj_y : Function.Injective (algebraMap A By) := fun a b h ↦
    IsLocalization.injective (Localization.Away y₀) hpowy (congrArg Subtype.val h)
  have _ : (infinityIdeal hxy).IsPrime := (isMaximal_infinityIdeal hdimA hxy).isPrime
  obtain ⟨hfin_x, hdrop⟩ := blowup_weakTransform_colength_lt hdimA hxy hI'_rad
  obtain ⟨φ₁, φ₂, hcomp₁, hcomp₂, hiso₁, hiso₂, hφ₁_inj, hinf_not_x, hcover⟩ :=
    pointBlowup_charts_of_regular_param hdim hy_co hdimA hxy
  let φ₁_fn : PrimeSpectrum Bx → J.blowup := fun p ↦ φ₁ p
  let p_inf : PrimeSpectrum By := ⟨infinityIdeal hxy, (isMaximal_infinityIdeal hdimA hxy).isPrime⟩
  have hx_bound : ∀ p : PrimeSpectrum Bx,
      (stalkColength hdim_bl (I.comap π) (φ₁_fn p) : ℕ∞) ≤
        localQuotientLength (weakTransform x I' I'.localOrder.toNat) p.asIdeal ∧
      (¬ weakTransform x I' I'.localOrder.toNat ≤ p.asIdeal →
        stalkColength hdim_bl (I.comap π) (φ₁_fn p) = 0) := by
    intro p
    have _ : IsRegularLocalRing (J.blowup.presheaf.stalk (φ₁ p)) :=
      hreg.isRegularLocalRing_stalk (φ₁ p)
    obtain ⟨e, he⟩ := exists_stalk_equiv_of_chart π φ₁ hcomp₁ hiso₁ I p
    exact idealColength_le_localQuotientLength_of_chart hdimBx
      (ringKrullDim_stalk_le_two hdim_bl (φ₁ p)) hinj_x hg0 hx0 hI'0 hfac
      (map_eq_span_pow_mul_weakTransform hxy hI'le) e he
  have hinf_bound :
      (stalkColength hdim_bl (I.comap π) (φ₂ p_inf) : ℕ∞) ≤
        localQuotientLength (weakTransform y₀ I' I'.localOrder.toNat) (infinityIdeal hxy) := by
    have _ : IsRegularLocalRing (J.blowup.presheaf.stalk (φ₂ p_inf)) :=
      hreg.isRegularLocalRing_stalk (φ₂ p_inf)
    obtain ⟨e, he⟩ := exists_stalk_equiv_of_chart π φ₂ hcomp₂ hiso₂ I p_inf
    exact (idealColength_le_localQuotientLength_of_chart hdimBy
      (ringKrullDim_stalk_le_two hdim_bl (φ₂ p_inf)) hinj_y hg0 hy0 hI'0 hfac
      (map_eq_span_pow_mul_weakTransform hyx hI'le) e he).1
  let S_nz := S.filter (fun z ↦ stalkColength hdim_bl (I.comap π) z ≠ 0)
  have hsum_eq : ∑ z ∈ S, stalkColength hdim_bl (I.comap π) z =
      ∑ z ∈ S_nz, stalkColength hdim_bl (I.comap π) z := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun z ↦ stalkColength hdim_bl (I.comap π) z ≠ 0)]
    have h0 : ∑ z ∈ S.filter (fun z ↦ ¬ stalkColength hdim_bl (I.comap π) z ≠ 0),
        stalkColength hdim_bl (I.comap π) z = 0 :=
      Finset.sum_eq_zero fun z hz ↦ not_not.mp (Finset.mem_filter.mp hz).2
    rw [h0, add_zero]
  have hsub : S_nz ⊆ insert (φ₂ p_inf) (hfin_x.toFinset.image φ₁_fn) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rcases hcover z (hS z hz.1) with ⟨p, rfl⟩ | rfl
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hfin_x.mem_toFinset.mpr ?_, rfl⟩)
      by_contra hnot
      exact hz.2 ((hx_bound p).2 hnot)
    · exact Finset.mem_insert_self _ _
  have hnot_mem : φ₂ p_inf ∉ hfin_x.toFinset.image φ₁_fn := by
    rw [Finset.mem_image]; rintro ⟨p, -, hp⟩; exact hinf_not_x p hp
  have hstep1 : ((∑ z ∈ S_nz, stalkColength hdim_bl (I.comap π) z : ℕ) : ℕ∞) ≤
      (∑ P ∈ hfin_x.toFinset, (stalkColength hdim_bl (I.comap π) (φ₁_fn P) : ℕ∞)) +
        (stalkColength hdim_bl (I.comap π) (φ₂ p_inf) : ℕ∞) := by
    rw [Nat.cast_sum]
    calc ∑ z ∈ S_nz, (stalkColength hdim_bl (I.comap π) z : ℕ∞)
        ≤ ∑ z ∈ insert (φ₂ p_inf) (hfin_x.toFinset.image φ₁_fn),
            (stalkColength hdim_bl (I.comap π) z : ℕ∞) :=
          Finset.sum_le_sum_of_subset hsub
      _ = (stalkColength hdim_bl (I.comap π) (φ₂ p_inf) : ℕ∞) +
            ∑ z ∈ hfin_x.toFinset.image φ₁_fn, (stalkColength hdim_bl (I.comap π) z : ℕ∞) :=
          Finset.sum_insert hnot_mem
      _ = (∑ P ∈ hfin_x.toFinset, (stalkColength hdim_bl (I.comap π) (φ₁_fn P) : ℕ∞)) +
            (stalkColength hdim_bl (I.comap π) (φ₂ p_inf) : ℕ∞) := by
          rw [add_comm, Finset.sum_image (g := φ₁_fn) (fun p₁ _ p₂ _ h ↦ hφ₁_inj h)]
  have hstep2 :=
    add_le_add (Finset.sum_le_sum fun P (_ : P ∈ hfin_x.toFinset) ↦ (hx_bound P).1) hinf_bound
  have hstep3 : Module.length A (A ⧸ I') = ((stalkColength hdim I y : ℕ) : ℕ∞) := by
    dsimp only [stalkColength]
    exact (idealColength_cast_eq (ringKrullDim_stalk_le_two hdim y) hIy0).symm
  rw [hsum_eq]
  exact Nat.cast_lt.mp (hstep3 ▸ lt_of_le_of_lt (hstep1.trans hstep2) hdrop)

/-- **Strict colength drop under a single closed-point blowup**: blowing up any point
`y ∈ nonCartierLocus I` on a regular Noetherian surface `Y` strictly decreases `totalColength`. -/
theorem totalColength_pointBlowup_lt {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2) {I : Y.IdealSheafData}
    (hI : Dense (I.support.compl : Set Y)) {y : Y} (hy : y ∈ nonCartierLocus I) :
    have hy_co : Order.coheight y = 2 := coheight_eq_two_of_mem_nonCartierLocus hdim hy
    let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
    let J := pointIdeal Y y hyc
    have _ : IsRegular J.blowup := (isRegular_and_dim_pointBlowup hdim hy_co).1
    have hdim_bl : topologicalKrullDim J.blowup ≤ 2 := (isRegular_and_dim_pointBlowup hdim hy_co).2
    totalColength hdim_bl (I.comap J.blowupToBase) < totalColength hdim I := by
  classical
  intro hy_co hyc J hreg hdim_bl
  let π := J.blowupToBase
  have _ : IsLocallyNoetherian J.blowup := LocallyOfFiniteType.isLocallyNoetherian π
  have _ : CompactSpace J.blowup := QuasiCompact.compactSpace_of_compactSpace π
  have _ : IsNoetherian J.blowup := {}
  have hI1_dense : Dense ((I.comap π).support.compl : Set J.blowup) :=
    dense_support_compl_pointBlowup hdim hI hy_co
  have hfinY : (Function.support (stalkColength hdim I)).Finite := by
    rw [support_stalkColength hdim hI]; exact finite_nonCartierLocus hdim hI
  have hfinZ : (Function.support (stalkColength hdim_bl (I.comap π))).Finite := by
    rw [support_stalkColength hdim_bl hI1_dense]; exact finite_nonCartierLocus hdim_bl hI1_dense
  let SY := hfinY.toFinset
  let SZ := hfinZ.toFinset
  rw [totalColength, totalColength, finsum_eq_sum _ hfinZ, finsum_eq_sum _ hfinY]
  rw [← Finset.sum_filter_add_sum_filter_not SZ (fun z ↦ π z = y)]
  have hySY : y ∈ SY := hfinY.mem_toFinset.mpr
    (by rw [support_stalkColength hdim hI]; exact hy)
  rw [← Finset.add_sum_erase SY _ hySY]
  let Ucompl : Y.Opens := ⟨{y}ᶜ, hyc.isOpen_compl⟩
  have hdisj : Disjoint (Ucompl : Set Y) (J.support : Set Y) := by
    rw [support_pointIdeal Y y hyc]; exact disjoint_compl_left
  have hiso_U : IsIso (π ∣_ Ucompl) :=
    J.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hstalk_away : ∀ z : J.blowup, π z ≠ y →
      stalkColength hdim_bl (I.comap π) z = stalkColength hdim I (π z) := by
    intro z hz
    have hz_in : z ∈ π ⁻¹ᵁ Ucompl := hz
    have hiso_z : IsIso (π.stalkMap z) :=
      isIso_stalkMap_of_isIso_morphismRestrict π hz_in
    have _ : IsRegularLocalRing (Y.presheaf.stalk (π z)) :=
      ‹IsRegular Y›.isRegularLocalRing_stalk (π z)
    have _ : IsRegularLocalRing (J.blowup.presheaf.stalk z) := hreg.isRegularLocalRing_stalk z
    let e : Y.presheaf.stalk (π z) ≃+* J.blowup.presheaf.stalk z :=
      (@asIso _ _ _ _ _ hiso_z).commRingCatIsoToRingEquiv
    dsimp only [stalkColength]
    rw [Scheme.IdealSheafData.stalkIdeal_comap]
    exact idealColength_map_ringEquiv (ringKrullDim_stalk_le_two hdim (π z))
      (ringKrullDim_stalk_le_two hdim_bl z) e (stalkIdeal_ne_bot_of_dense_support_compl hI (π z))
  have haway_eq : ∑ z ∈ SZ.filter (fun z ↦ ¬ π z = y), stalkColength hdim_bl (I.comap π) z =
      ∑ w ∈ SY.erase y, stalkColength hdim I w := by
    let hHomeo := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (π ∣_ Ucompl)))
    refine Finset.sum_nbij π ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine Finset.mem_erase.mpr ⟨hz.2, hfinY.mem_toFinset.mpr ?_⟩
      have hne0 : stalkColength hdim_bl (I.comap π) z ≠ 0 := hfinZ.mem_toFinset.mp hz.1
      rwa [Function.mem_support, ← hstalk_away z hz.2]
    · intro z₁ hz₁ z₂ hz₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      have h1 : hHomeo ⟨z₁, hz₁.2⟩ = hHomeo ⟨z₂, hz₂.2⟩ := by
        apply Ucompl.ι.isOpenEmbedding.injective
        change (π ∣_ Ucompl ≫ Ucompl.ι) ⟨z₁, hz₁.2⟩ = (π ∣_ Ucompl ≫ Ucompl.ι) ⟨z₂, hz₂.2⟩
        rw [morphismRestrict_ι]
        exact hEq
      exact congrArg Subtype.val (hHomeo.injective h1)
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_erase] at hw
      let z_sub := hHomeo.symm ⟨w, hw.1⟩
      have hπz : π z_sub.1 = w := by
        have h1 : (π ∣_ Ucompl ≫ Ucompl.ι) z_sub = Ucompl.ι ⟨w, hw.1⟩ :=
          congrArg Ucompl.ι (hHomeo.apply_symm_apply ⟨w, hw.1⟩)
        rw [morphismRestrict_ι] at h1
        exact h1
      have hz_ne : π z_sub.1 ≠ y := hπz.symm ▸ hw.1
      refine ⟨z_sub.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hfinZ.mem_toFinset.mpr ?_, hz_ne⟩), hπz⟩
      have hne0 : stalkColength hdim I w ≠ 0 := hfinY.mem_toFinset.mp hw.2
      rwa [Function.mem_support, hstalk_away z_sub.1 hz_ne, hπz]
    · intro z hz
      exact hstalk_away z (Finset.mem_filter.mp hz).2
  rw [haway_eq]
  exact Nat.add_lt_add_right
    (pointBlowup_fiber_colength_lt hdim hI hy hy_co hreg hdim_bl _
      fun z hz ↦ (Finset.mem_filter.mp hz).2) _

/-! ### 4. Zariski principalization by closed-point blowups -/

/-- **Zariski's Principalization Theorem on Regular Surfaces**:
For any regular Noetherian scheme `Y` of Krull dimension at most `2` and any ideal sheaf
`I : Y.IdealSheafData` with dense support complement, there exists a finite sequence of
closed-point blowups `h : Z ⟶ Y` (`IsPointBlowupTower n h`) such that `I.comap h` is an
effective Cartier divisor, and `h` is an isomorphism over every open `U ⊆ Y` where `I|_U` is
already effective Cartier. -/
theorem exists_pointBlowupTower_principalization
    {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2)
    (I : Y.IdealSheafData) (hI : Dense (I.support.compl : Set Y)) :
    ∃ (n : ℕ) (Z : Scheme.{u}) (h : Z ⟶ Y),
      IsPointBlowupTower n h ∧ (I.comap h).IsEffectiveCartier ∧
      (∀ U : Y.Opens, (I.comap U.ι).IsEffectiveCartier → IsIso (h ∣_ U)) := by
  suffices aux : ∀ (k : ℕ) {Y : Scheme.{u}} [IsRegular Y] [IsNoetherian Y]
      (hdim : topologicalKrullDim Y ≤ 2)
      (I : Y.IdealSheafData) (_ : Dense (I.support.compl : Set Y)),
      totalColength hdim I ≤ k →
      ∃ (n : ℕ) (Z : Scheme.{u}) (h : Z ⟶ Y),
        IsPointBlowupTower n h ∧ (I.comap h).IsEffectiveCartier ∧
        (∀ U : Y.Opens, (I.comap U.ι).IsEffectiveCartier → IsIso (h ∣_ U)) by
    exact aux (totalColength hdim I) hdim I hI le_rfl
  intro k
  induction k with
  | zero =>
    intro Y _ _ hdim I hI hk
    have h0 : totalColength hdim I = 0 := Nat.le_zero.mp hk
    have hcart : I.IsEffectiveCartier := (totalColength_eq_zero_iff hdim hI).mp h0
    refine ⟨0, Y, 𝟙 Y, IsPointBlowupTower.id Y, by simpa using hcart, fun U _ ↦ ?_⟩
    rw [morphismRestrict_id]
    exact IsIso.id _
  | succ k ih =>
    intro Y _ _ hdim I hI hk
    by_cases h0 : totalColength hdim I = 0
    · exact ih hdim I hI (h0 ▸ Nat.zero_le k)
    · have hnonempty : (nonCartierLocus I).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hempty
        exact h0 ((totalColength_eq_zero_iff hdim hI).mpr
          ((isEffectiveCartier_iff_nonCartierLocus_eq_empty hI).mpr hempty))
      obtain ⟨y, hy⟩ := hnonempty
      have hy_co : Order.coheight y = 2 := coheight_eq_two_of_mem_nonCartierLocus hdim hy
      let hyc := isClosed_singleton_of_coheight_eq_two hdim hy_co
      let J := pointIdeal Y y hyc
      let π := J.blowupToBase
      have ⟨hreg_bl, hdim_bl⟩ := isRegular_and_dim_pointBlowup hdim hy_co
      have _ : IsLocallyNoetherian J.blowup := LocallyOfFiniteType.isLocallyNoetherian π
      have _ : CompactSpace J.blowup := QuasiCompact.compactSpace_of_compactSpace π
      have _ : IsNoetherian J.blowup := {}
      have hI1_dense : Dense ((I.comap π).support.compl : Set J.blowup) :=
        dense_support_compl_pointBlowup hdim hI hy_co
      have hdrop : totalColength hdim_bl (I.comap π) < totalColength hdim I :=
        totalColength_pointBlowup_lt hdim hI hy
      obtain ⟨n, Z, g, hg_tower, hg_cart, hg_iso⟩ :=
        ih hdim_bl (I.comap π) hI1_dense (Nat.le_of_lt_succ (lt_of_lt_of_le hdrop hk))
      refine ⟨n + 1, Z, g ≫ π, IsPointBlowupTower.succ hdim y hy_co g hg_tower, ?_,
        fun U hU ↦ ?_⟩
      · rwa [Scheme.IdealSheafData.comap_comp]
      · have hyU : y ∉ (U : Set Y) :=
          fun hmem ↦ notMem_nonCartierLocus_of_isEffectiveCartier_comap hU hmem hy
        have hdisj : Disjoint (U : Set Y) (J.support : Set Y) := by
          rw [support_pointIdeal Y y hyc, Set.disjoint_singleton_right]
          exact hyU
        have hπU : IsIso (π ∣_ U) := J.isIso_blowupToBase_restrict_of_disjoint_support hdisj
        have hIU : ((I.comap π).comap (π ⁻¹ᵁ U).ι).IsEffectiveCartier := by
          rw [← Scheme.IdealSheafData.comap_comp, ← morphismRestrict_ι,
            Scheme.IdealSheafData.comap_comp]
          exact hU.comap (π ∣_ U)
        have hgU : IsIso (g ∣_ (π ⁻¹ᵁ U)) := hg_iso (π ⁻¹ᵁ U) hIU
        rw [morphismRestrict_comp]
        exact IsIso.comp_isIso' hgU hπU

end

end AlgebraicGeometry
