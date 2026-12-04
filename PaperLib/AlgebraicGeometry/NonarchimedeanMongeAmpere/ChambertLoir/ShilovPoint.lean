module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination

import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Integrality of Proper Flat Models and Shilov Points

This module establishes two foundational results for proper flat models over `Spec K°`:

1. `isIntegral_of_isProperFlatModelOver`: any proper flat model `(𝒳, j)` of an integral
   `K`-scheme `X` is automatically integral (`IsIntegral 𝒳`).
2. `exists_shilovPoint_of_trdeg_eq`: for any special-fiber point `ξ : 𝒳` of maximal
   transcendence degree `trdeg_{κ(K°)} κ(ξ) = X.varietyDim K`, there exists a Berkovich
   point `p : X.BerkovichAnalytification K` lying over `genericPoint X` whose reduction center
   on `𝒳` is `ξ`.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Cardinal Topology

namespace AlgebraicGeometry

section ModelIntegrality

private lemma range_specValuationSubringMap_eq (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {π : NormedField.valuationSubring K}
    (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    Set.range (NormedField.specValuationSubringMap K) =
      (PrimeSpectrum.basicOpen π : Set (PrimeSpectrum (NormedField.valuationSubring K))) := by
  let R := NormedField.valuationSubring K
  let _ : IsLocalization.Away π K := isLocalization_away_valuationSubring hπ0 hπ1
  rw [NormedField.specValuationSubringMap_def]
  ext q
  simp only [Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩ hmem
    have hy0 : y.asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top y.asIdeal).resolve_right y.isPrime.ne_top
    have hcom : ((Spec.map (CommRingCat.ofHom R.subtype)) y).asIdeal = ⊥ := by
      change Ideal.comap R.subtype y.asIdeal = ⊥
      rw [hy0]
      ext r
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    change π ∈ ((Spec.map (CommRingCat.ofHom R.subtype)) y).asIdeal at hmem
    rw [hcom, Ideal.mem_bot] at hmem
    exact hπ0 (congrArg Subtype.val hmem)
  · intro hmem
    change π ∉ q.asIdeal at hmem
    have hq_bot : q.asIdeal = ⊥ := by
      refine eq_bot_iff.mpr fun a ha ↦ ?_
      by_contra ha0
      have haK : (a : K) ≠ 0 := fun h0 ↦ ha0 (Subtype.ext h0)
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers π) (a : K)⁻¹
      obtain ⟨n, hn⟩ := s.2
      have hs_eq : (s : R) = π ^ n := hn.symm
      have hrs' : (a : K)⁻¹ * ((π : K) ^ n) = (r : K) := by
        simpa [hs_eq] using hrs
      have hmul : a * r = π ^ n := by
        apply Subtype.ext
        calc (a : K) * (r : K)
            = (a : K) * ((a : K)⁻¹ * ((π : K) ^ n)) := by rw [hrs']
          _ = (π : K) ^ n := by rw [← mul_assoc, mul_inv_cancel₀ haK, one_mul]
      have hpow : π ^ n ∈ q.asIdeal := hmul ▸ q.asIdeal.mul_mem_right r ha
      exact hmem (q.isPrime.mem_of_pow_mem n hpow)
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    rw [hq_bot]
    change Ideal.comap R.subtype ⊥ = ⊥
    ext r
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

private lemma opensRange_of_isPullback_specValuationSubring {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
    let π𝒳 : Γ(𝒳, ⊤) := (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).app ⊤
      ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv π)
    j.opensRange = 𝒳.basicOpen π𝒳 := by
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let R := NormedField.valuationSubring K
  let f : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let π𝒳 : Γ(𝒳, ⊤) := f.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv π)
  apply Opens.ext
  have hj_range : (j.opensRange : Set 𝒳) = Set.range j :=
    Scheme.Hom.coe_opensRange j
  have hpb_range : Set.range j = f ⁻¹' Set.range (NormedField.specValuationSubringMap K) := by
    let iso : X ≅ pullback f (NormedField.specValuationSubringMap K) :=
      h𝒳.isPullback.isoPullback
    have hj_eq : j = iso.hom ≫ pullback.fst f (NormedField.specValuationSubringMap K) :=
      (IsPullback.isoPullback_hom_fst h𝒳.isPullback).symm
    rw [hj_eq]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change pullback.fst f (NormedField.specValuationSubringMap K) (iso.hom y) ∈
        f ⁻¹' Set.range (NormedField.specValuationSubringMap K)
      rw [Set.mem_preimage]
      exact ⟨pullback.snd f (NormedField.specValuationSubringMap K) (iso.hom y),
        (congrArg (fun g : pullback f (NormedField.specValuationSubringMap K) ⟶ Spec (.of R) ↦
          g (iso.hom y)) pullback.condition).symm⟩
    · intro hx
      have hx' : x ∈ Set.range (pullback.fst f (NormedField.specValuationSubringMap K)) := by
        rw [Scheme.Pullback.range_fst]
        exact hx
      obtain ⟨z, rfl⟩ := hx'
      exact ⟨iso.inv z, by simp⟩
  have hbo : (𝒳.basicOpen π𝒳 : Set 𝒳) =
      f ⁻¹' (PrimeSpectrum.basicOpen π : Set (PrimeSpectrum R)) := by
    have hpre := congrArg (SetLike.coe : 𝒳.Opens → Set 𝒳)
      (Scheme.Hom.preimage_basicOpen f ((Scheme.ΓSpecIso (.of R)).inv π))
    change ⇑f ⁻¹' ((Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv π) : Set _) = _ at hpre
    have hbo' : (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv π) =
        PrimeSpectrum.basicOpen (R := CommRingCat.of R) π :=
      basicOpen_eq_of_affine (R := CommRingCat.of R) π
    rw [hbo'] at hpre
    exact hpre.symm
  rw [hj_range, hpb_range, range_specValuationSubringMap_eq K hπ0 hπ1, hbo]

private lemma torsion_free_of_isAffineOpen {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (U : 𝒳.Opens) (hU : IsAffineOpen U)
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) :
    let π𝒳 : Γ(𝒳, ⊤) := (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).app ⊤
      ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv π)
    let πU : Γ(𝒳, U) := 𝒳.presheaf.map (homOfLE le_top).op π𝒳
    ∀ a : Γ(𝒳, U), πU * a = 0 → a = 0 := by
  let R := NormedField.valuationSubring K
  let f : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let π𝒳 : Γ(𝒳, ⊤) := f.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv π)
  let πU : Γ(𝒳, U) := 𝒳.presheaf.map (homOfLE le_top).op π𝒳
  have hi : U ≤ f ⁻¹ᵁ ⊤ := by simp
  let φ : CommRingCat.of R ⟶ Γ(𝒳, U) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U hi
  have hflat : Flat (hU.fromSpec ≫ f) := by
    have _ : Flat f := h𝒳.flat_model
    have _ : Flat hU.fromSpec := inferInstance
    exact MorphismProperty.comp_mem @Flat hU.fromSpec f inferInstance ‹_›
  have hSpec_flat : Flat (Spec.map φ) := by
    have h1 : Spec.map (f.appLE ⊤ U hi) ≫ (isAffineOpen_top (Spec (.of R))).fromSpec =
        hU.fromSpec ≫ f :=
      IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (.of R))) hU hi
    have h2 : Spec.map (f.appLE ⊤ U hi) =
        (hU.fromSpec ≫ f) ≫ (Spec (.of R)).isoSpec.hom := by
      rw [← h1, IsAffineOpen.fromSpec_top, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hflat_app : Flat (Spec.map (f.appLE ⊤ U hi)) := by
      rw [h2]
      exact MorphismProperty.comp_mem @Flat (hU.fromSpec ≫ f) _ hflat inferInstance
    rw [show Spec.map φ = Spec.map (f.appLE ⊤ U hi) ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv by
      simp [φ, Spec.map_comp]]
    exact MorphismProperty.comp_mem @Flat _ _ hflat_app inferInstance
  rw [HasRingHomProperty.Spec_iff (P := @Flat.{u})] at hSpec_flat
  let _ : Algebra R Γ(𝒳, U) := φ.hom.toAlgebra
  have htf : Submodule.torsion R Γ(𝒳, U) = ⊥ :=
    (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mp hSpec_flat
  have hπ_eq : φ.hom π = πU := by
    change f.appLE ⊤ U hi ((Scheme.ΓSpecIso (.of R)).inv π) =
      𝒳.presheaf.map (homOfLE le_top).op (f.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv π))
    simp only [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
    rfl
  dsimp only
  intro a ha
  have hmem : a ∈ Submodule.torsion R Γ(𝒳, U) :=
    ⟨⟨π, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hπ0 (congrArg Subtype.val h0)⟩,
      by change φ.hom π * a = 0; rw [hπ_eq]; exact ha⟩
  rw [htf] at hmem
  exact hmem

private lemma basicOpen_eq_nonempty {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (U : 𝒳.Opens) (hU : IsAffineOpen U)
    [Nonempty U] :
    Nonempty (j ⁻¹ᵁ U) := by
  obtain ⟨π, hπ0, hπ1⟩ := exists_pseudoUniformizer_gp K
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let π𝒳 : Γ(𝒳, ⊤) := (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).app ⊤
    ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv π)
  let πU : Γ(𝒳, U) := 𝒳.presheaf.map (homOfLE le_top).op π𝒳
  have hπ_nzd : ∀ a : Γ(𝒳, U), πU * a = 0 → a = 0 :=
    torsion_free_of_isAffineOpen h𝒳 U hU hπ0
  have _ := hU.isLocalization_basicOpen πU
  have hinj : Function.Injective (algebraMap Γ(𝒳, U) Γ(𝒳, 𝒳.basicOpen πU)) :=
    IsLocalization.injective (M := Submonoid.powers πU) Γ(𝒳, 𝒳.basicOpen πU)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff.mpr
        ⟨hπ_nzd, fun a ha ↦ hπ_nzd a (by rw [mul_comm]; exact ha)⟩))
  have hnt : Nontrivial Γ(𝒳, 𝒳.basicOpen πU) := hinj.nontrivial
  have hne_bo : Nonempty (𝒳.basicOpen πU) := by
    by_contra hbot
    rw [not_nonempty_iff] at hbot
    have hemp : (𝒳.basicOpen πU : Set 𝒳) = ∅ := Set.isEmpty_coe_sort.mp hbot
    have hbot' : 𝒳.basicOpen πU = ⊥ := Opens.ext hemp
    have _ : Subsingleton Γ(𝒳, 𝒳.basicOpen πU) :=
      CommRingCat.subsingleton_of_isTerminal (𝒳.sheaf.isTerminalOfEqEmpty hbot')
    exact false_of_nontrivial_of_subsingleton Γ(𝒳, 𝒳.basicOpen πU)
  obtain ⟨⟨y, hy⟩⟩ := hne_bo
  have hy_inter : y ∈ U ⊓ 𝒳.basicOpen π𝒳 := by
    rwa [← Scheme.basicOpen_res 𝒳 π𝒳 (homOfLE le_top).op]
  have hy_range : y ∈ j.opensRange := by
    rw [opensRange_of_isPullback_specValuationSubring h𝒳 hπ0 hπ1]
    exact hy_inter.2
  obtain ⟨x, hx⟩ := hy_range
  exact ⟨⟨x, by change j x ∈ U; rw [hx]; exact hy_inter.1⟩⟩

private lemma isDomain_of_isAffineOpen {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (U : 𝒳.Opens) (hU : IsAffineOpen U)
    [Nonempty U] :
    IsDomain Γ(𝒳, U) := by
  obtain ⟨π, hπ0, hπ1⟩ := exists_pseudoUniformizer_gp K
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let π𝒳 : Γ(𝒳, ⊤) := (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).app ⊤
    ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv π)
  let πU : Γ(𝒳, U) := 𝒳.presheaf.map (homOfLE le_top).op π𝒳
  have hπ_nzd : ∀ a : Γ(𝒳, U), πU * a = 0 → a = 0 :=
    torsion_free_of_isAffineOpen h𝒳 U hU hπ0
  have _ := hU.isLocalization_basicOpen πU
  have hinj : Function.Injective (algebraMap Γ(𝒳, U) Γ(𝒳, 𝒳.basicOpen πU)) :=
    IsLocalization.injective (M := Submonoid.powers πU) Γ(𝒳, 𝒳.basicOpen πU)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff.mpr
        ⟨hπ_nzd, fun a ha ↦ hπ_nzd a (by rw [mul_comm]; exact ha)⟩))
  have _ : Nonempty (j ⁻¹ᵁ U) := basicOpen_eq_nonempty h𝒳 U hU
  have _ : IsDomain Γ(X, j ⁻¹ᵁ U) := inferInstance
  have hbo_eq : 𝒳.basicOpen πU = j ''ᵁ (j ⁻¹ᵁ U) := by
    rw [Scheme.basicOpen_res, ← opensRange_of_isPullback_specValuationSubring h𝒳 hπ0 hπ1]
    apply Opens.ext
    ext z
    change (z ∈ U ∧ z ∈ j.opensRange) ↔ z ∈ j '' (j ⁻¹' (U : Set 𝒳))
    constructor
    · rintro ⟨hzU, x, rfl⟩
      exact ⟨x, hzU, rfl⟩
    · rintro ⟨x, hxU, rfl⟩
      exact ⟨hxU, x, rfl⟩
  have hiso : Γ(𝒳, 𝒳.basicOpen πU) ≃+* Γ(X, j ⁻¹ᵁ U) := by
    let e1 : Γ(𝒳, 𝒳.basicOpen πU) ≅ Γ(𝒳, j ''ᵁ (j ⁻¹ᵁ U)) :=
      𝒳.presheaf.mapIso (eqToIso hbo_eq.symm).op
    let e2 : Γ(𝒳, j ''ᵁ (j ⁻¹ᵁ U)) ≅ Γ(X, j ⁻¹ᵁ (j ''ᵁ (j ⁻¹ᵁ U))) :=
      asIso (j.app (j ''ᵁ (j ⁻¹ᵁ U)))
    let e3 : Γ(X, j ⁻¹ᵁ (j ''ᵁ (j ⁻¹ᵁ U))) ≅ Γ(X, j ⁻¹ᵁ U) :=
      X.presheaf.mapIso (eqToIso (j.preimage_image_eq (j ⁻¹ᵁ U)).symm).op
    exact (e1 ≪≫ e2 ≪≫ e3).commRingCatIsoToRingEquiv
  have _ : IsDomain Γ(𝒳, 𝒳.basicOpen πU) := hiso.toMulEquiv.isDomain _
  exact hinj.isDomain _

/-- Any proper flat model `(𝒳, j)` of an integral `K`-scheme `X` is itself integral. -/
theorem isIntegral_of_isProperFlatModelOver (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) : IsIntegral 𝒳 := by
  have _ : Nonempty 𝒳 := ⟨j (genericPoint X)⟩
  have hpre_ne : ∀ W : 𝒳.Opens, Nonempty W → Nonempty (j ⁻¹ᵁ W) := fun W ⟨⟨x, hxW⟩⟩ ↦ by
    obtain ⟨_, ⟨U, hUaff, rfl⟩, hxU, hUW⟩ :=
      𝒳.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
    have _ : Nonempty U := ⟨⟨x, hxU⟩⟩
    obtain ⟨⟨y, hyU⟩⟩ := basicOpen_eq_nonempty h𝒳 U hUaff
    exact ⟨⟨y, hUW hyU⟩⟩
  have hirr : IrreducibleSpace 𝒳 := by
    refine @IrreducibleSpace.mk _ _ ⟨fun s t hs ht hne_s hne_t ↦ ?_⟩ inferInstance
    let S : 𝒳.Opens := ⟨s, hs⟩
    let T : 𝒳.Opens := ⟨t, ht⟩
    have _ : Nonempty S := ⟨⟨hne_s.some, (hne_s.some_mem).2⟩⟩
    have _ : Nonempty T := ⟨⟨hne_t.some, (hne_t.some_mem).2⟩⟩
    have hS' : (j ⁻¹ᵁ S : Set X).Nonempty := by
      obtain ⟨⟨y, hy⟩⟩ := hpre_ne S inferInstance
      exact ⟨y, hy⟩
    have hT' : (j ⁻¹ᵁ T : Set X).Nonempty := by
      obtain ⟨⟨y, hy⟩⟩ := hpre_ne T inferInstance
      exact ⟨y, hy⟩
    obtain ⟨y, -, hyS, hyT⟩ :=
      (IrreducibleSpace.isIrreducible_univ X).isPreirreducible (j ⁻¹ᵁ S : Set X) (j ⁻¹ᵁ T : Set X)
        (j ⁻¹ᵁ S).isOpen (j ⁻¹ᵁ T).isOpen (by simpa using hS') (by simpa using hT')
    exact ⟨j y, trivial, hyS, hyT⟩
  have _ : ∀ x : 𝒳, _root_.IsReduced (𝒳.presheaf.stalk x) := fun x ↦ by
    obtain ⟨_, ⟨U, hUaff, rfl⟩, hxU, -⟩ :=
      𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have _ : Nonempty U := ⟨⟨x, hxU⟩⟩
    have _ : IsDomain Γ(𝒳, U) := isDomain_of_isAffineOpen h𝒳 U hUaff
    let η : U := ⟨x, hxU⟩
    let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf η
    have _ := hUaff.isLocalization_stalk η
    have _ : IsDomain (𝒳.presheaf.stalk x) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (𝒳.presheaf.stalk x)
        (R := Γ(𝒳, U)) (M := (hUaff.primeIdealOf η).asIdeal.primeCompl)
        fun r hr ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
          hr (h0 ▸ (hUaff.primeIdealOf η).asIdeal.zero_mem)
    infer_instance
  have hred : IsReduced 𝒳 := isReduced_of_isReduced_stalk 𝒳
  exact isIntegral_of_irreducibleSpace_of_isReduced 𝒳

end ModelIntegrality

section ShilovPointConstruction

private lemma exists_pow_eq_scalar_mul_unit_of_finite {K L : Type u} [NormedField K] [Field L]
    [Algebra K L] (F₀ : IntermediateField K L) [FiniteDimensional F₀ L]
    (V : ValuationSubring L)
    (hF₀ : ∀ b : F₀, b ≠ 0 → ∃ (c : K) (_ : c ≠ 0) (u : Vˣ), (b : L) = algebraMap K L c * (u : L))
    {x : L} (hx : x ≠ 0) :
    ∃ (k : ℕ) (_ : 0 < k) (c : K) (_ : c ≠ 0) (u : Vˣ),
      x ^ k = algebraMap K L c * (u : L) := by
  let p := minpoly F₀ x
  have hx_int : _root_.IsIntegral F₀ x := Algebra.IsIntegral.isIntegral x
  have hp_monic : p.Monic := minpoly.monic hx_int
  have hp_eval : Polynomial.aeval x p = 0 := minpoly.aeval F₀ x
  let n := p.natDegree
  have hn_pos : 0 < n := minpoly.natDegree_pos hx_int
  let s : Finset ℕ := Finset.range (n + 1)
  let f : ℕ → L := fun i ↦ algebraMap F₀ L (p.coeff i) * x ^ i
  have hsum_zero : ∑ i ∈ s, f i = 0 := by
    change ∑ i ∈ Finset.range (p.natDegree + 1), algebraMap F₀ L (p.coeff i) * x ^ i = 0
    rw [Polynomial.aeval_eq_sum_range] at hp_eval
    simpa [Algebra.smul_def] using hp_eval
  have hn_mem : n ∈ s := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hfn_ne : V.valuation (f n) ≠ 0 := by
    have hcoeff : p.coeff n = 1 := hp_monic.leadingCoeff
    simp only [f, hcoeff, map_one, one_mul, ne_eq, Valuation.zero_iff]
    exact pow_ne_zero n hx
  have hval_sum : V.valuation (∑ i ∈ s, f i) = 0 := by rw [hsum_zero, map_zero]
  obtain ⟨i, hi, j, hj, hij, hfi0, hfj0, hveq⟩ :=
    V.valuation.exists_map_eq_of_map_sum_eq_zero hn_mem hfn_ne hval_sum
  have hfi_nz : f i ≠ 0 := fun h0 ↦ hfi0 (by rw [h0, map_zero])
  have hfj_nz : f j ≠ 0 := fun h0 ↦ hfj0 (by rw [h0, map_zero])
  have hpi0 : p.coeff i ≠ 0 := fun h0 ↦ hfi_nz (by simp [f, h0])
  have hpj0 : p.coeff j ≠ 0 := fun h0 ↦ hfj_nz (by simp [f, h0])
  wlog hij_lt : i < j generalizing i j
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm
    exact this j hj i hi hij.symm hfj0 hfi0 hveq.symm hfj_nz hfi_nz hpj0 hpi0 hji
  let k := j - i
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hij_lt
  have hpow_j : x ^ j = x ^ i * x ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' hij_lt.le]
  have hx_i_ne : x ^ i ≠ 0 := pow_ne_zero i hx
  have hval_eq : V.valuation (x ^ k) = V.valuation (algebraMap F₀ L (p.coeff i / p.coeff j)) := by
    have h1 : V.valuation (algebraMap F₀ L (p.coeff i)) * V.valuation (x ^ i) =
        V.valuation (algebraMap F₀ L (p.coeff j)) *
          (V.valuation (x ^ i) * V.valuation (x ^ k)) := by
      simpa [f, map_mul, hpow_j] using hveq
    have hxi_val : V.valuation (x ^ i) ≠ 0 := (Valuation.ne_zero_iff _).mpr hx_i_ne
    have hxj_val : V.valuation (algebraMap F₀ L (p.coeff j)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (algebraMap F₀ L).injective).mpr hpj0)
    have h2 : V.valuation (algebraMap F₀ L (p.coeff i)) =
        V.valuation (algebraMap F₀ L (p.coeff j)) * V.valuation (x ^ k) := by
      have h1' : V.valuation (algebraMap F₀ L (p.coeff i)) * V.valuation (x ^ i) =
          (V.valuation (algebraMap F₀ L (p.coeff j)) * V.valuation (x ^ k)) *
            V.valuation (x ^ i) := by
        calc V.valuation (algebraMap F₀ L (p.coeff i)) * V.valuation (x ^ i)
            = V.valuation (algebraMap F₀ L (p.coeff j)) *
                (V.valuation (x ^ i) * V.valuation (x ^ k)) := h1
          _ = (V.valuation (algebraMap F₀ L (p.coeff j)) * V.valuation (x ^ k)) *
                V.valuation (x ^ i) := by
              rw [mul_comm (V.valuation (x ^ i)) (V.valuation (x ^ k)), mul_assoc]
      exact mul_right_cancel₀ hxi_val h1'
    rw [map_div₀, map_div₀]
    exact (eq_div_iff hxj_val).mpr (by rw [mul_comm, ← h2])
  obtain ⟨u₁, hu₁⟩ := (V.valuation_eq_iff _ _).mp hval_eq
  obtain ⟨c, hc, u₂, hu₂⟩ := hF₀ (p.coeff i / p.coeff j) (div_ne_zero hpi0 hpj0)
  refine ⟨k, hk_pos, c, hc, u₁ * u₂, ?_⟩
  have hu₂' : algebraMap F₀ L (p.coeff i / p.coeff j) = algebraMap K L c * (u₂ : L) := hu₂
  calc x ^ k
      = (u₁ : L) * algebraMap F₀ L (p.coeff i / p.coeff j) := hu₁.symm
    _ = (u₁ : L) * (algebraMap K L c * (u₂ : L)) := by rw [hu₂']
    _ = algebraMap K L c * ((u₁ * u₂ : Vˣ) : L) := by
        change (u₁ : L) * (algebraMap K L c * (u₂ : L)) =
          algebraMap K L c * ((u₁ : L) * (u₂ : L))
        ring

private noncomputable def seminormOfValuationSubring {K L : Type u} [NormedField K] [Field L]
    [Algebra K L] (F₀ : IntermediateField K L) [FiniteDimensional F₀ L]
    (V : ValuationSubring L)
    (hVK : ∀ c : K, algebraMap K L c ∈ V ↔ ‖c‖ ≤ 1)
    (hF₀ : ∀ b : F₀, b ≠ 0 → ∃ (c : K) (_ : c ≠ 0) (u : Vˣ), (b : L) = algebraMap K L c * (u : L)) :
    {v : MulRingSeminorm L //
      v.IsUltrametric ∧ (∀ c : K, v (algebraMap K L c) = ‖c‖) ∧ (∀ x : L, v x ≤ 1 ↔ x ∈ V)} := by
  classical
  let raw : L → ℝ := fun x ↦
    if hx : x = 0 then 0
    else
      let w := exists_pow_eq_scalar_mul_unit_of_finite F₀ V hF₀ hx
      ‖w.choose_spec.choose_spec.choose‖ ^ ((1 : ℝ) / (w.choose : ℝ))
  have hwell : ∀ {x : L} (hx : x ≠ 0) {k : ℕ} (hk : 0 < k) {c : K} (hc : c ≠ 0) (u : Vˣ),
      x ^ k = algebraMap K L c * (u : L) →
      raw x = ‖c‖ ^ ((1 : ℝ) / (k : ℝ)) := by
    intro x hx k hk c hc u heq
    dsimp [raw]
    split_ifs with h0
    · exact absurd h0 hx
    set w := exists_pow_eq_scalar_mul_unit_of_finite F₀ V hF₀ hx
    set k₀ := w.choose
    have hk₀ : 0 < k₀ := w.choose_spec.choose
    set c₀ := w.choose_spec.choose_spec.choose
    have hc₀ : c₀ ≠ 0 := w.choose_spec.choose_spec.choose_spec.choose
    set u₀ := w.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have heq₀ : x ^ k₀ = algebraMap K L c₀ * (u₀ : L) :=
      w.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hpow : (algebraMap K L c₀ * (u₀ : L)) ^ k = (algebraMap K L c * (u : L)) ^ k₀ := by
      rw [← heq₀, ← heq, ← pow_mul, ← pow_mul, mul_comm k₀ k]
    have hunit_eq : algebraMap K L (c₀ ^ k / c ^ k₀) = ((u ^ k₀ / u₀ ^ k : Vˣ) : L) := by
      have hc_ne : (algebraMap K L c) ^ k₀ ≠ 0 :=
        pow_ne_zero k₀ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc)
      have hu0_ne : ((u₀ ^ k : Vˣ) : L) ≠ 0 := fun h ↦
        Units.ne_zero (u₀ ^ k) (Subtype.ext h)
      have hdiv_V : ((u ^ k₀ / u₀ ^ k : Vˣ) : L) = ((u ^ k₀ : Vˣ) : L) / ((u₀ ^ k : Vˣ) : L) :=
        eq_div_iff hu0_ne |>.mpr (by
          change ((((u ^ k₀ / u₀ ^ k) * u₀ ^ k : Vˣ) : V) : L) = ((u ^ k₀ : Vˣ) : L)
          rw [div_mul_cancel])
      rw [hdiv_V, map_div₀, map_pow, map_pow, div_eq_div_iff hc_ne hu0_ne]
      have hpow' : (algebraMap K L c₀) ^ k * ((u₀ ^ k : Vˣ) : L) =
          (algebraMap K L c) ^ k₀ * ((u ^ k₀ : Vˣ) : L) := by
        simpa [mul_pow] using hpow
      calc (algebraMap K L c₀) ^ k * ((u₀ ^ k : Vˣ) : L)
          = (algebraMap K L c) ^ k₀ * ((u ^ k₀ : Vˣ) : L) := hpow'
        _ = ((u ^ k₀ : Vˣ) : L) * (algebraMap K L c) ^ k₀ := mul_comm _ _
    have hnorm_le : ‖c₀ ^ k / c ^ k₀‖ ≤ 1 := by
      rw [← hVK, hunit_eq]
      exact (u ^ k₀ / u₀ ^ k : Vˣ).1.2
    have hnorm_ge : 1 ≤ ‖c₀ ^ k / c ^ k₀‖ := by
      have hinv : algebraMap K L (c ^ k₀ / c₀ ^ k) = ((u₀ ^ k / u ^ k₀ : Vˣ) : L) := by
        rw [← inv_div (c₀ ^ k) (c ^ k₀), map_inv₀, hunit_eq]
        exact inv_eq_of_mul_eq_one_left (by
          change ((((u₀ ^ k / u ^ k₀) * (u ^ k₀ / u₀ ^ k) : Vˣ) : V) : L) = 1
          have hmul : (u₀ ^ k / u ^ k₀ : Vˣ) * (u ^ k₀ / u₀ ^ k : Vˣ) = 1 :=
            calc (u₀ ^ k / u ^ k₀ : Vˣ) * (u ^ k₀ / u₀ ^ k : Vˣ)
                = ((u₀ ^ k / u ^ k₀) * u ^ k₀) / u₀ ^ k := (mul_div_assoc _ _ _).symm
              _ = u₀ ^ k / u₀ ^ k := by rw [div_mul_cancel]
              _ = 1 := by rw [div_eq_mul_inv, mul_inv_cancel]
          rw [hmul, Units.val_one, OneMemClass.coe_one])
      have hle_inv : ‖(c₀ ^ k / c ^ k₀)⁻¹‖ ≤ 1 := by
        rw [inv_div, ← hVK, hinv]
        exact (u₀ ^ k / u ^ k₀ : Vˣ).1.2
      rw [norm_inv] at hle_inv
      have hpos : 0 < ‖c₀ ^ k / c ^ k₀‖ :=
        norm_pos_iff.mpr (div_ne_zero (pow_ne_zero k hc₀) (pow_ne_zero k₀ hc))
      exact (inv_le_one_iff₀.mp hle_inv).resolve_left (not_le.mpr hpos)
    have hnorm_eq1 : ‖c₀‖ ^ k = ‖c‖ ^ k₀ := by
      have hdiv1 : ‖c₀ ^ k / c ^ k₀‖ = 1 := le_antisymm hnorm_le hnorm_ge
      rw [norm_div, norm_pow, norm_pow,
        div_eq_one_iff_eq (pow_ne_zero k₀ (norm_ne_zero_iff.mpr hc))] at hdiv1
      exact hdiv1
    have hk₀R : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    calc ‖c₀‖ ^ ((1 : ℝ) / (k₀ : ℝ))
        = (‖c₀‖ ^ (k : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) * (k₀ : ℝ))) := by
            rw [← Real.rpow_mul (norm_nonneg c₀), mul_one_div, div_mul_cancel_left₀ hkR.ne',
              one_div]
      _ = (‖c‖ ^ (k₀ : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) * (k₀ : ℝ))) := by
            rw [Real.rpow_natCast, Real.rpow_natCast, hnorm_eq1]
      _ = ‖c‖ ^ ((1 : ℝ) / (k : ℝ)) := by
            rw [← Real.rpow_mul (norm_nonneg c), mul_one_div, mul_comm (k : ℝ) (k₀ : ℝ),
              div_mul_cancel_left₀ hk₀R.ne', one_div]
  have hraw_nonneg : ∀ x : L, 0 ≤ raw x := fun x ↦ by
    dsimp [raw]
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (norm_nonneg _) _
  have hraw_zero : raw 0 = 0 := by simp [raw]
  have hraw_one : raw 1 = 1 := by
    rw [hwell one_ne_zero Nat.one_pos (c := 1) one_ne_zero 1 (by simp)]
    simp
  have hraw_mul : ∀ x y : L, raw (x * y) = raw x * raw y := fun x y ↦ by
    by_cases hx : x = 0
    · simp [hx, hraw_zero]
    by_cases hy : y = 0
    · simp [hy, hraw_zero]
    obtain ⟨k₁, hk₁, c₁, hc₁, u₁, heq₁⟩ := exists_pow_eq_scalar_mul_unit_of_finite F₀ V hF₀ hx
    obtain ⟨k₂, hk₂, c₂, hc₂, u₂, heq₂⟩ := exists_pow_eq_scalar_mul_unit_of_finite F₀ V hF₀ hy
    have hxy_eq : (x * y) ^ (k₁ * k₂) =
        algebraMap K L (c₁ ^ k₂ * c₂ ^ k₁) * ((u₁ ^ k₂ * u₂ ^ k₁ : Vˣ) : L) := by
      calc (x * y) ^ (k₁ * k₂)
          = (x ^ k₁) ^ k₂ * (y ^ k₂) ^ k₁ := by
              rw [mul_pow, pow_mul x k₁ k₂, mul_comm k₁ k₂, pow_mul y k₂ k₁]
        _ = (algebraMap K L c₁ * (u₁ : L)) ^ k₂ * (algebraMap K L c₂ * (u₂ : L)) ^ k₁ := by
            rw [heq₁, heq₂]
        _ = algebraMap K L (c₁ ^ k₂ * c₂ ^ k₁) * ((u₁ ^ k₂ * u₂ ^ k₁ : Vˣ) : L) := by
            simp only [mul_pow, map_mul, map_pow]
            change (algebraMap K L c₁) ^ k₂ * ((u₁ ^ k₂ : Vˣ) : L) *
              ((algebraMap K L c₂) ^ k₁ * ((u₂ ^ k₁ : Vˣ) : L)) =
              (algebraMap K L c₁) ^ k₂ * (algebraMap K L c₂) ^ k₁ *
                (((u₁ ^ k₂ : Vˣ) : L) * ((u₂ ^ k₁ : Vˣ) : L))
            ring
    rw [hwell (mul_ne_zero hx hy) (Nat.mul_pos hk₁ hk₂) (mul_ne_zero (pow_ne_zero k₂ hc₁)
      (pow_ne_zero k₁ hc₂)) (u₁ ^ k₂ * u₂ ^ k₁) hxy_eq]
    rw [hwell hx hk₁ hc₁ u₁ heq₁, hwell hy hk₂ hc₂ u₂ heq₂]
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_pow, norm_pow,
      ← Real.rpow_natCast ‖c₁‖ k₂, ← Real.rpow_natCast ‖c₂‖ k₁,
      ← Real.rpow_mul (norm_nonneg c₁), ← Real.rpow_mul (norm_nonneg c₂)]
    have hk₁R : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
    have hk₂R : (0 : ℝ) < k₂ := Nat.cast_pos.mpr hk₂
    congr 1
    · congr 1
      push_cast
      field_simp [hk₁R.ne', hk₂R.ne']
    · congr 1
      push_cast
      field_simp [hk₁R.ne', hk₂R.ne']
  have hraw_ext : ∀ c : K, raw (algebraMap K L c) = ‖c‖ := fun c ↦ by
    by_cases hc : c = 0
    · simp [hc, hraw_zero]
    · rw [hwell ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc) Nat.one_pos hc 1 (by simp)]
      simp
  have hraw_le_one : ∀ x : L, raw x ≤ 1 ↔ x ∈ V := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx, hraw_zero, V.zero_mem]
    obtain ⟨k, hk, c, hc, u, heq⟩ := exists_pow_eq_scalar_mul_unit_of_finite F₀ V hF₀ hx
    rw [hwell hx hk hc u heq]
    have hkR : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr hk)
    have hrpow : ‖c‖ ^ ((1 : ℝ) / (k : ℝ)) ≤ 1 ↔ ‖c‖ ≤ 1 := by
      constructor
      · intro h
        by_contra hgt
        have h1 : 1 < ‖c‖ := lt_of_not_ge hgt
        exact not_lt.mpr h (Real.one_lt_rpow h1 hkR)
      · intro h
        exact Real.rpow_le_one (norm_nonneg c) h hkR.le
    rw [hrpow, ← hVK]
    have hx_pow_iff : algebraMap K L c ∈ V ↔ x ^ k ∈ V := by
      rw [heq]
      constructor
      · intro hcV
        exact mul_mem hcV u.1.2
      · intro hmulV
        have hinv_u : ((u⁻¹ : Vˣ) : L) ∈ V := u⁻¹.1.2
        have h1 := mul_mem hmulV hinv_u
        have hu1 : (u : L) * ((u⁻¹ : Vˣ) : L) = 1 := by
          change ((u * u⁻¹ : Vˣ) : L) = 1
          rw [mul_inv_cancel]; rfl
        rw [mul_assoc, hu1, mul_one] at h1
        exact h1
    rw [hx_pow_iff, ← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_pow]
    exact ⟨fun hpow ↦ by
      by_contra hgt
      have h1 : 1 < V.valuation x := lt_of_not_ge hgt
      exact not_lt.mpr hpow (one_lt_pow₀ h1 hk.ne'),
      fun hx1 ↦ pow_le_one' hx1 k⟩
  have hraw_neg : ∀ x : L, raw (-x) = raw x := fun x ↦ by
    have hm1 : raw (-1 : L) = 1 := by
      have hsq : raw (-1 : L) * raw (-1 : L) = 1 := by
        rw [← hraw_mul, neg_mul_neg, one_mul, hraw_one]
      have hnn : 0 ≤ raw (-1 : L) := hraw_nonneg _
      nlinarith
    calc raw (-x) = raw (-1 * x) := by rw [neg_one_mul]
      _ = raw (-1) * raw x := hraw_mul _ _
      _ = raw x := by rw [hm1, one_mul]
  have hraw_ultra : ∀ x y : L, raw (x + y) ≤ max (raw x) (raw y) := fun x y ↦ by
    by_cases hx : x = 0
    · simp [hx, hraw_zero, hraw_nonneg]
    by_cases hy : y = 0
    · simp [hy, hraw_zero, hraw_nonneg]
    rcases V.mem_or_inv_mem (x / y) with hxy | hyx
    · have h1xy : 1 + x / y ∈ V := add_mem (one_mem V) hxy
      have hr1 : raw (1 + x / y) ≤ 1 := (hraw_le_one _).mpr h1xy
      have hadd : x + y = y * (1 + x / y) := by field_simp [hy]; ring
      rw [hadd, hraw_mul]
      calc raw y * raw (1 + x / y) ≤ raw y * 1 := mul_le_mul_of_nonneg_left hr1 (hraw_nonneg y)
        _ = raw y := mul_one _
        _ ≤ max (raw x) (raw y) := le_max_right _ _
    · have hyx' : y / x ∈ V := by simpa [inv_div] using hyx
      have h1yx : 1 + y / x ∈ V := add_mem (one_mem V) hyx'
      have hr1 : raw (1 + y / x) ≤ 1 := (hraw_le_one _).mpr h1yx
      have hadd : x + y = x * (1 + y / x) := by field_simp [hx]
      rw [hadd, hraw_mul]
      calc raw x * raw (1 + y / x) ≤ raw x * 1 := mul_le_mul_of_nonneg_left hr1 (hraw_nonneg x)
        _ = raw x := mul_one _
        _ ≤ max (raw x) (raw y) := le_max_left _ _
  let v : MulRingSeminorm L :=
    { toFun := raw
      map_zero' := hraw_zero
      add_le' := fun x y ↦ (hraw_ultra x y).trans (max_le_add_of_nonneg (hraw_nonneg x)
        (hraw_nonneg y))
      neg' := hraw_neg
      map_one' := hraw_one
      map_mul' := hraw_mul }
  exact ⟨v, fun x y ↦ hraw_ultra x y, hraw_ext, hraw_le_one⟩

private lemma isLocalHom_baseRingToStalk_of_closedPoint {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of R))] {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R) :
    IsLocalHom (algebraMap R (𝒳.presheaf.stalk ξ)) := by
  let zξ : Spec (𝒳.presheaf.stalk ξ) := IsLocalRing.closedPoint (𝒳.presheaf.stalk ξ)
  have hcomp := congrArg (fun f : Spec (𝒳.presheaf.stalk ξ) ⟶ Spec (.of R) ↦ f zξ)
    (Scheme.fromSpecStalk_comp_over R 𝒳 ξ)
  have hL : (𝒳.fromSpecStalk ξ ≫ (𝒳 ↘ Spec (.of R))) zξ = IsLocalRing.closedPoint R := by
    change (𝒳 ↘ Spec (.of R)) (𝒳.fromSpecStalk ξ zξ) = _
    rw [Scheme.fromSpecStalk_closedPoint, hξ]
  have hR : Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk ξ))) zξ =
      IsLocalRing.closedPoint R := hcomp.symm.trans hL
  have hcomap : (IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ξ)).comap
      (algebraMap R (𝒳.presheaf.stalk ξ)) = IsLocalRing.maximalIdeal R :=
    congrArg PrimeSpectrum.asIdeal hR
  refine ⟨fun c hc ↦ ?_⟩
  by_contra hnu
  have hmem : c ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal c).mpr hnu
  rw [← hcomap, Ideal.mem_comap] at hmem
  exact (IsLocalRing.mem_maximalIdeal _).mp hmem hc

private lemma baseRingToFunctionField_model_compat {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (c : NormedField.valuationSubring K) :
    let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
    j.functionFieldMap (algebraMap (NormedField.valuationSubring K) 𝒳.functionField c) =
      algebraMap K X.functionField (c : K) := by
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have hspec :
      Spec.map (CommRingCat.ofHom
          (algebraMap (NormedField.valuationSubring K) 𝒳.functionField) ≫ j.functionFieldMap) =
        Spec.map (CommRingCat.ofHom ((algebraMap K X.functionField).comp
          (NormedField.valuationSubring K).subtype)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_genericPoint_comp_over,
      Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc, h𝒳.isPullback.w,
      ← Category.assoc, Scheme.fromSpecStalk_genericPoint_comp_over,
      NormedField.specValuationSubringMap_def, ← Spec.map_comp]
    rfl
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) c

private lemma residueFieldFromBase_eq_algebraMap {K : Type u} [Field K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] (x : X) (c : K) :
    X.residueFieldFromBase K x c = algebraMap K (X.residueField x) c := by
  rw [Scheme.residueFieldBaseAlgebra_eq_compHom K X x, Algebra.compHom_algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Scheme.residueFieldFromBase_eq_Γevaluation]
  rfl

/-- Given any proper flat model `(𝒳, j)` of a proper integral `K`-variety `X`, a top-dimensional
special-fiber point `ξ` (closed point fiber with residue transcendence degree `X.varietyDim K`),
and a valuation subring `V` of `X.functionField` dominating `𝒳.presheaf.stalk ξ`, produces the
corresponding Berkovich Shilov point `p` with `p.point = genericPoint X`,
`(X.residue (genericPoint X)).hom z ∈ p.valuationSubring ↔ z ∈ V`, and `reductionCenter h𝒳 p = ξ`.
-/
theorem exists_shilovPoint_of_valuationSubring {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htr : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) = (X.varietyDim K : Cardinal))
    (V : ValuationSubring X.functionField)
    (hV_mem : ∀ q : 𝒳.presheaf.stalk ξ,
      (let _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
       let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
       j.functionFieldMap.hom (algebraMap (𝒳.presheaf.stalk ξ) 𝒳.functionField q)) ∈ V)
    (hV_local :
      let _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
      let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
      let iB : 𝒳.presheaf.stalk ξ →+* X.functionField :=
        j.functionFieldMap.hom.comp (algebraMap (𝒳.presheaf.stalk ξ) 𝒳.functionField)
      IsLocalHom (iB.codRestrict V.toSubring hV_mem)) :
    ∃ (p : X.BerkovichAnalytification K) (hp : p.point = genericPoint X),
      (∀ z : X.functionField,
        (hp ▸ (X.residue (genericPoint X)).hom z) ∈ p.valuationSubring ↔ z ∈ V) ∧
      reductionCenter h𝒳 p = ξ := by
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let L := X.functionField
  let iB : 𝒳.presheaf.stalk ξ →+* L :=
    j.functionFieldMap.hom.comp (algebraMap (𝒳.presheaf.stalk ξ) 𝒳.functionField)
  have hiB : Function.Injective iB :=
    j.functionFieldMap.hom.injective.comp
      (IsFractionRing.injective (𝒳.presheaf.stalk ξ) 𝒳.functionField)
  have hL : ∀ c : R, iB (algebraMap R (𝒳.presheaf.stalk ξ) c) =
      algebraMap K L (c : K) := fun c ↦ by
    change j.functionFieldMap (algebraMap (𝒳.presheaf.stalk ξ) 𝒳.functionField
      (algebraMap R (𝒳.presheaf.stalk ξ) c)) = _
    rw [← IsScalarTower.algebraMap_apply R (𝒳.presheaf.stalk ξ) 𝒳.functionField c]
    exact baseRingToFunctionField_model_compat h𝒳 c
  have hR_local : IsLocalHom (algebraMap R (𝒳.presheaf.stalk ξ)) :=
    isLocalHom_baseRingToStalk_of_closedPoint 𝒳 hξ
  have hRV_mem : ∀ c : R, algebraMap K L (c : K) ∈ V := fun c ↦
    hL c ▸ hV_mem (algebraMap R (𝒳.presheaf.stalk ξ) c)
  have hVK : ∀ c : K, algebraMap K L c ∈ V ↔ ‖c‖ ≤ 1 := fun c ↦ by
    refine ⟨fun hcV ↦ ?_, fun hc1 ↦ hRV_mem ⟨c, hc1⟩⟩
    by_contra hgt
    have hlt : ‖c⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ (lt_of_not_ge hgt)
    let c_inv : R := ⟨c⁻¹, hlt.le⟩
    have hc_inv_nonunit : ¬ IsUnit c_inv := by
      rw [← mem_nonunits_iff, NormedField.mem_nonunits_valuationSubring_iff]
      exact hlt
    have hc_inv_stalk : ¬ IsUnit (algebraMap R (𝒳.presheaf.stalk ξ) c_inv) :=
      fun hu ↦ hc_inv_nonunit (IsUnit.of_map _ _ hu)
    let fRV : R →+* V :=
      (iB.codRestrict V.toSubring hV_mem).comp (algebraMap R (𝒳.presheaf.stalk ξ))
    have hfRV_eq : ∀ r : R, (fRV r : L) = algebraMap K L (r : K) := fun r ↦ hL r
    have hinv_nonunit_V : ¬ IsUnit (fRV c_inv) :=
      fun hu ↦ hc_inv_stalk (isUnit_of_map_unit (iB.codRestrict V.toSubring hV_mem) _ hu)
    have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hgt
    have hunit_inv_V : IsUnit (fRV c_inv) := isUnit_iff_exists_inv.mpr
      ⟨⟨algebraMap K L c, hcV⟩, Subtype.ext (by
        rw [Subring.coe_mul, hfRV_eq, ← map_mul, inv_mul_cancel₀ hc0, map_one, Subring.coe_one])⟩
    exact hinv_nonunit_V hunit_inv_V
  let _ : Algebra κ (𝒳.residueField ξ) := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
  let d := X.varietyDim K
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (𝒳.residueField ξ)
  have hcard_s : #s = (d : Cardinal) := hs.cardinalMk_eq_trdeg.trans htr
  have hfin_s : Finite s :=
    Cardinal.lt_aleph0_iff_finite.mp (hcard_s.trans_lt (Cardinal.natCast_lt_aleph0))
  let _ : Fintype s := Fintype.ofFinite s
  have hfc : Fintype.card s = d := by
    rw [← Nat.cast_inj (R := Cardinal), ← Cardinal.mk_fintype, hcard_s]
  let e_s : Fin d ≃ s := (Fintype.equivFinOfCardEq hfc).symm
  let y : Fin d → 𝒳.residueField ξ := fun i ↦ (e_s i).1
  have hy_ind : AlgebraicIndependent κ y := hs.1.comp e_s e_s.injective
  choose t_stalk ht_stalk using fun i : Fin d ↦ Ideal.Quotient.mk_surjective (y i)
  have hF : ∀ c : R, (𝒳.residue ξ).hom (algebraMap R (𝒳.presheaf.stalk ξ) c) =
      algebraMap κ (𝒳.residueField ξ) (IsLocalRing.residue R c) := fun c ↦ by
    change (𝒳.residue ξ).hom (algebraMap R (𝒳.presheaf.stalk ξ) c) =
      specialFiberResidueFieldHom K 𝒳 hξ (IsLocalRing.residue R c)
    rw [specialFiberResidueFieldHom_residue]; rfl
  let t : Fin d → L := iB ∘ t_stalk
  have ht_ind : AlgebraicIndependent K t :=
    algebraicIndependent_lift_of_valuationSubring R iB hiB
      (algebraMap R (𝒳.presheaf.stalk ξ)) hL (𝒳.residue ξ).hom hF
      (by convert hy_ind using 1; ext i; exact ht_stalk i)
  have ht_tb : IsTranscendenceBasis K t :=
    ht_ind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by
      rw [← Scheme.cast_varietyDim_eq_trdeg_functionField K (X := X)]
      simp [d])
  let F₀ : IntermediateField K L := IntermediateField.adjoin K (Set.range t)
  have _ : Algebra.IsIntegral F₀ L := ht_tb.isAlgebraic_field.isIntegral
  have hfin_F₀ : FiniteDimensional F₀ L := by
    obtain ⟨U, _, _, _, _, _, hU_over⟩ :=
      TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing (k := K) (X := X)
    have hftA : Algebra.FiniteType K Γ(X, U) := by
      have hSpec : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U)))) := by
        rw [← hU_over]; infer_instance
      exact RingHom.finiteType_algebraMap.mp
        ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hSpec)
    obtain ⟨S_gen, hS_gen⟩ := hftA.out
    let genSet : Set L := algebraMap Γ(X, U) L '' (S_gen : Set Γ(X, U))
    have hgen_fin : genSet.Finite := S_gen.finite_toSet.image _
    let _ : Finite genSet := hgen_fin.to_subtype
    have hadj_top : IntermediateField.adjoin F₀ genSet = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨⟨a, s₀⟩, hsz⟩ := IsLocalization.surj (nonZeroDivisors Γ(X, U)) z
      have hs0 : (s₀ : Γ(X, U)) ≠ 0 := nonZeroDivisors.ne_zero s₀.2
      have hsub : ∀ r : Γ(X, U), algebraMap Γ(X, U) L r ∈ IntermediateField.adjoin F₀ genSet := by
        intro r
        have hr : r ∈ Algebra.adjoin K (S_gen : Set Γ(X, U)) := by rw [hS_gen]; trivial
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
        · intro x hx; exact IntermediateField.subset_adjoin F₀ genSet ⟨x, hx, rfl⟩
        · intro c
          rw [← IsScalarTower.algebraMap_apply K Γ(X, U) L c]
          exact IntermediateField.algebraMap_mem _ (algebraMap K F₀ c)
        · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
        · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy
      have hz_eq : z = algebraMap Γ(X, U) L a * (algebraMap Γ(X, U) L s₀)⁻¹ := by
        have hs_ne : algebraMap Γ(X, U) L s₀ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Γ(X, U) L)).mpr hs0
        rw [← hsz, mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
      rw [hz_eq]
      exact mul_mem (hsub a) (inv_mem (hsub s₀))
    have hfd := IntermediateField.finiteDimensional_adjoin (K := F₀) (S := genSet)
      (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
    rw [hadj_top] at hfd
    exact Module.Finite.equiv (IntermediateField.topEquiv.toLinearEquiv)
  have hpoly_factor : ∀ P : MvPolynomial (Fin d) K, P ≠ 0 →
      ∃ (c : K) (_ : c ≠ 0) (u : Vˣ), MvPolynomial.aeval t P = algebraMap K L c * (u : L) := by
    intro P hP0
    have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
    obtain ⟨m₀, hm₀, hmax⟩ := exists_div_mem_valuationSubring_of_finset R hsupp
      (fun m ↦ P.coeff m) (fun m hm ↦ MvPolynomial.mem_support_iff.mp hm)
    let c₀ : K := P.coeff m₀
    have hc₀ : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
    let coeffQ : (Fin d →₀ ℕ) → R := fun m ↦
      if hm : m ∈ P.support then ⟨P.coeff m / c₀, hmax m hm⟩ else 0
    let Q : MvPolynomial (Fin d) R := ∑ m ∈ P.support, MvPolynomial.monomial m (coeffQ m)
    have hQcoeff : ∀ m, Q.coeff m = coeffQ m := fun m ↦ by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      by_cases hm : m ∈ P.support
      · simp only [hm, ite_true]
      · simp only [hm, ite_false, coeffQ, dite_false]
    have hQmap : MvPolynomial.map R.subtype Q = MvPolynomial.C c₀⁻¹ * P := by
      ext m
      rw [MvPolynomial.coeff_map, hQcoeff, MvPolynomial.coeff_C_mul]
      by_cases hm : m ∈ P.support
      · simp only [coeffQ, hm, dite_true, ValuationSubring.coe_subtype, div_eq_inv_mul]
      · have h0 : P.coeff m = 0 := Classical.not_not.mp (mt MvPolynomial.mem_support_iff.mpr hm)
        simp only [coeffQ, hm, dite_false, map_zero, h0, mul_zero]
    let q_stalk : 𝒳.presheaf.stalk ξ :=
      MvPolynomial.eval₂ (algebraMap R (𝒳.presheaf.stalk ξ)) t_stalk Q
    have hq_unit : IsUnit q_stalk := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have hres0 : (𝒳.residue ξ).hom q_stalk = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
      have hevalF : MvPolynomial.aeval y (MvPolynomial.map (IsLocalRing.residue R) Q) = 0 := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        have hcomp : (algebraMap κ (𝒳.residueField ξ)).comp (IsLocalRing.residue R) =
            (𝒳.residue ξ).hom.comp (algebraMap R (𝒳.presheaf.stalk ξ)) := by
          ext c; exact (hF c).symm
        rw [hcomp]
        have hy_eq : y = fun i ↦ (𝒳.residue ξ).hom (t_stalk i) :=
          funext fun i ↦ (ht_stalk i).symm
        rw [hy_eq, ← MvPolynomial.hom_eval₂]
        exact hres0
      have hQres0 : MvPolynomial.map (IsLocalRing.residue R) Q = 0 :=
        (algebraicIndependent_iff.mp hy_ind) _ hevalF
      have hcm := congrArg (fun f : MvPolynomial (Fin d) κ ↦ f.coeff m₀) hQres0
      rw [MvPolynomial.coeff_map, hQcoeff] at hcm
      have hQm₀ : coeffQ m₀ = 1 := by
        apply Subtype.ext
        simp only [coeffQ, hm₀, dite_true, Subring.coe_one, c₀, div_self hc₀]
      rw [hQm₀, map_one] at hcm
      exact one_ne_zero hcm
    let u_q : V := ⟨iB q_stalk, hV_mem q_stalk⟩
    have hu_unit : IsUnit u_q := hq_unit.map (iB.codRestrict V.toSubring hV_mem)
    refine ⟨c₀, hc₀, hu_unit.unit, ?_⟩
    have h1 : iB q_stalk = MvPolynomial.aeval t (MvPolynomial.map R.subtype Q) := by
      rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      have hcomp : iB.comp (algebraMap R (𝒳.presheaf.stalk ξ)) =
          (algebraMap K L).comp R.subtype := by
        ext c; exact hL c
      rw [hcomp]; rfl
    calc MvPolynomial.aeval t P
        = algebraMap K L c₀ * MvPolynomial.aeval t (MvPolynomial.map R.subtype Q) := by
            rw [hQmap, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ hc₀, map_one, one_mul]
      _ = algebraMap K L c₀ * ((hu_unit.unit : Vˣ) : L) := by rw [← h1]; rfl
  have hF₀_factor : ∀ b : F₀, b ≠ 0 →
      ∃ (c : K) (_ : c ≠ 0) (u : Vˣ), (b : L) = algebraMap K L c * (u : L) := by
    intro b hb0
    let ratSub : IntermediateField K L :=
      { carrier := {z | ∃ P Q : MvPolynomial (Fin d) K,
            MvPolynomial.aeval t Q ≠ 0 ∧ z = MvPolynomial.aeval t P / MvPolynomial.aeval t Q}
        mul_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
          refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
          rw [map_mul, map_mul, div_mul_div_comm]
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
          refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hQ₁ hQ₂]; ring
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        inv_mem' := by
          rintro _ ⟨P, Q, hQ, rfl⟩
          by_cases hP : MvPolynomial.aeval t P = 0
          · exact ⟨0, 1, by simp, by simp [hP]⟩
          · exact ⟨Q, P, hP, by rw [inv_div]⟩
        algebraMap_mem' := fun a ↦ ⟨MvPolynomial.C a, 1, by simp, by simp⟩ }
    have hF₀_le : F₀ ≤ ratSub := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
    obtain ⟨P, Q, hQ_aeval, hbz⟩ := hF₀_le b.2
    have hP0 : P ≠ 0 := fun h0 ↦ hb0 (Subtype.ext (by simp [hbz, h0]))
    have hQ0 : Q ≠ 0 := fun h0 ↦ hQ_aeval (by simp [h0])
    obtain ⟨c₁, hc₁, u₁, hP_fac⟩ := hpoly_factor P hP0
    obtain ⟨c₂, hc₂, u₂, hQ_fac⟩ := hpoly_factor Q hQ0
    refine ⟨c₁ / c₂, div_ne_zero hc₁ hc₂, u₁ / u₂, ?_⟩
    rw [hbz, hP_fac, hQ_fac, map_div₀]
    have hc₂L : algebraMap K L c₂ ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc₂
    have hu₂L : (u₂ : L) ≠ 0 := fun h ↦ Units.ne_zero u₂ (Subtype.ext h)
    have hdiv_u : (u₁ : L) / (u₂ : L) = ((u₁ / u₂ : Vˣ) : L) := by
      have hu2_inv : ((u₂⁻¹ : Vˣ) : L) = (u₂ : L)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by change ((u₂⁻¹ * u₂ : Vˣ) : L) = 1; simp)
      rw [div_eq_mul_inv, ← hu2_inv]
      rfl
    calc (algebraMap K L c₁ * (u₁ : L)) / (algebraMap K L c₂ * (u₂ : L))
        = (algebraMap K L c₁ / algebraMap K L c₂) * ((u₁ : L) / (u₂ : L)) :=
          (div_mul_div_comm _ _ _ _).symm
      _ = (algebraMap K L c₁ / algebraMap K L c₂) * ((u₁ / u₂ : Vˣ) : L) := by
          rw [hdiv_u]
  obtain ⟨v, hv_ultra, hv_ext, hv_V⟩ := seminormOfValuationSubring F₀ V hVK hF₀_factor
  let e_res : L ≃+* X.residueField (genericPoint X) :=
    RingEquiv.ofBijective (X.residue (genericPoint X)).hom
      ⟨RingHom.injective _, Ideal.Quotient.mk_surjective⟩
  let sn : MulRingSeminorm (X.residueField (genericPoint X)) :=
    v.comp e_res.symm.toRingHom
  have hsn_u : sn.IsUltrametric := hv_ultra.comp _
  have hsn_ext : ∀ c : K, sn (X.residueFieldFromBase K (genericPoint X) c) = ‖c‖ := fun c ↦ by
    have hresK : (X.residue (genericPoint X)).hom (algebraMap K L c) =
        X.residueFieldFromBase K (genericPoint X) c := by
      have h1 : (X.residue (genericPoint X)).hom (algebraMap K X.functionField c) =
          algebraMap K (X.residueField (genericPoint X)) c := by
        change (X.residue (genericPoint X)) (algebraMap K X.functionField c) = _
        rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
          Scheme.baseRingToFunctionField_apply,
          Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
          RingHom.comp_apply, Scheme.residue_baseRingToStalk]
        rfl
      rw [residueFieldFromBase_eq_algebraMap]
      exact h1
    dsimp only [sn]
    rw [← hresK]
    change v (e_res.symm (e_res (algebraMap K L c))) = ‖c‖
    rw [e_res.symm_apply_apply]
    exact hv_ext c
  let p : X.BerkovichAnalytification K :=
    ⟨genericPoint X, sn, hsn_u, hsn_ext⟩
  refine ⟨p, rfl, fun z ↦ ?_, ?_⟩
  · change sn (e_res z) ≤ 1 ↔ z ∈ V
    change v (e_res.symm (e_res z)) ≤ 1 ↔ z ∈ V
    rw [e_res.symm_apply_apply, hv_V]
  have hstalk_mem : ∀ q : 𝒳.presheaf.stalk ξ,
      algebraMap (X.residueField (genericPoint X)) (X.residueField p.point)
        (e_res (iB q)) ∈ p.valuationSubring := fun q ↦ by
    change sn (e_res (iB q)) ≤ 1
    change v (e_res.symm (e_res (iB q))) ≤ 1
    rw [e_res.symm_apply_apply, hv_V]
    exact hV_mem q
  let stalkToVal : 𝒳.presheaf.stalk ξ →+* p.valuationSubring :=
    (e_res.toRingHom.comp iB).codRestrict p.valuationSubring.toSubring fun q ↦ by
      change sn (e_res (iB q)) ≤ 1
      change v (e_res.symm (e_res (iB q))) ≤ 1
      rw [e_res.symm_apply_apply, hv_V]
      exact hV_mem q
  have hstalk_local : IsLocalHom stalkToVal := by
    refine ⟨fun q hq ↦ ?_⟩
    have hq1 : sn (e_res (iB q)) = 1 :=
      p.seminorm_eq_one_of_isUnit_valuationSubring (a := stalkToVal q) hq
    have hqv : v (iB q) = 1 := by
      simpa [sn, e_res] using hq1
    have h0 : iB q ≠ 0 := fun h ↦ by rw [h, map_zero] at hqv; exact zero_ne_one hqv
    have hinv_mem : (iB q)⁻¹ ∈ V := by
      rw [← hv_V, map_inv₀, hqv, inv_one]
    have hunit_V : IsUnit ((iB.codRestrict V.toSubring hV_mem) q) :=
      isUnit_iff_exists_inv.mpr ⟨⟨(iB q)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
    exact isUnit_of_map_unit (iB.codRestrict V.toSubring hV_mem) q hunit_V
  let ℓ' : Spec (.of p.valuationSubring) ⟶ 𝒳 :=
    Spec.map (CommRingCat.ofHom stalkToVal) ≫ 𝒳.fromSpecStalk ξ
  have hfacL : Spec.map (CommRingCat.ofHom (algebraMap p.valuationSubring
      (X.residueField p.point))) ≫ ℓ' = X.fromSpecResidueField p.point ≫ j := by
    have hcomp_ring :
        (CommRingCat.ofHom stalkToVal ≫
          CommRingCat.ofHom (algebraMap p.valuationSubring (X.residueField p.point))) =
        (CommRingCat.ofHom (algebraMap (𝒳.presheaf.stalk ξ) 𝒳.functionField) ≫
          j.functionFieldMap ≫ X.residue (genericPoint X)) := by
      ext x
      rfl
    calc Spec.map (CommRingCat.ofHom (algebraMap p.valuationSubring (X.residueField p.point))) ≫ ℓ'
        = Spec.map (CommRingCat.ofHom stalkToVal ≫
            CommRingCat.ofHom (algebraMap p.valuationSubring (X.residueField p.point))) ≫
            𝒳.fromSpecStalk ξ := by
          simp only [ℓ', Spec.map_comp, Category.assoc]
      _ = Spec.map (X.residue (genericPoint X)) ≫ Spec.map j.functionFieldMap ≫
            (Spec.map (𝒳.presheaf.stalkSpecializes ((genericPoint_spec 𝒳).specializes trivial)) ≫
              𝒳.fromSpecStalk ξ) := by
          rw [hcomp_ring, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
          rfl
      _ = Spec.map (X.residue (genericPoint X)) ≫ Spec.map j.functionFieldMap ≫
            𝒳.fromSpecStalk (genericPoint 𝒳) := by
          rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
      _ = Spec.map (X.residue (genericPoint X)) ≫
            (X.fromSpecStalk (genericPoint X) ≫ j) := by
          rw [Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk]
      _ = (Spec.map (X.residue (genericPoint X)) ≫ X.fromSpecStalk (genericPoint X)) ≫ j := by
          rw [Category.assoc]
      _ = X.fromSpecResidueField p.point ≫ j := rfl
  have hfacR : ℓ' ≫ (𝒳 ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom p.baseToValuationSubring) := by
    calc ℓ' ≫ (𝒳 ↘ Spec (.of R))
        = Spec.map (CommRingCat.ofHom stalkToVal) ≫
            (𝒳.fromSpecStalk ξ ≫ (𝒳 ↘ Spec (.of R))) := by
          simp only [ℓ', Category.assoc]
      _ = Spec.map (CommRingCat.ofHom stalkToVal) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk ξ))) := by
          rw [Scheme.fromSpecStalk_comp_over]
      _ = Spec.map (CommRingCat.ofHom (stalkToVal.comp (algebraMap R (𝒳.presheaf.stalk ξ)))) := by
          rw [← Spec.map_comp]; rfl
      _ = Spec.map (CommRingCat.ofHom p.baseToValuationSubring) := by
          congr 2
          ext c
          change e_res (iB (algebraMap R (𝒳.presheaf.stalk ξ) c)) =
            X.residueFieldFromBase K p.point (c : K)
          rw [hL c]
          have hresK : (X.residue (genericPoint X)).hom (algebraMap K X.functionField (c : K)) =
              algebraMap K (X.residueField (genericPoint X)) (c : K) := by
            change (X.residue (genericPoint X)) (algebraMap K X.functionField (c : K)) = _
            rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
              Scheme.baseRingToFunctionField_apply,
              Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
              RingHom.comp_apply, Scheme.residue_baseRingToStalk]
            rfl
          change (X.residue (genericPoint X)).hom (algebraMap K X.functionField (c : K)) = _
          rw [hresK, residueFieldFromBase_eq_algebraMap]
  let sq : ValuativeCommSq (𝒳 ↘ Spec (.of R)) :=
    { R := p.valuationSubring
      K := X.residueField p.point
      i₁ := X.fromSpecResidueField p.point ≫ j
      i₂ := Spec.map (CommRingCat.ofHom p.baseToValuationSubring)
      commSq := ⟨by
        rw [← reductionLift_fac_left h𝒳 p, Category.assoc, reductionLift_fac_right h𝒳 p]⟩ }
  have hvc : ValuativeCriterion (𝒳 ↘ Spec (.of R)) :=
    (IsProper.eq_valuativeCriterion ▸ h𝒳.isProper_model).1.1.1
  let huniq := Classical.choice (hvc sq)
  let l₁ : sq.commSq.LiftStruct :=
    ⟨reductionLift h𝒳 p, reductionLift_fac_left h𝒳 p, reductionLift_fac_right h𝒳 p⟩
  let l₂ : sq.commSq.LiftStruct := ⟨ℓ', hfacL, hfacR⟩
  have hlift_eq : reductionLift h𝒳 p = ℓ' :=
    congrArg CommSq.LiftStruct.l ((huniq.uniq l₁).trans (huniq.uniq l₂).symm)
  rw [reductionCenter_def, hlift_eq]
  change (𝒳.fromSpecStalk ξ) (PrimeSpectrum.comap stalkToVal
    (IsLocalRing.closedPoint p.valuationSubring)) = ξ
  rw [IsLocalRing.comap_closedPoint stalkToVal, Scheme.fromSpecStalk_closedPoint]

/-- **Shilov point existence**: for any proper flat model `(𝒳, j)` of a proper integral
`K`-variety `X`, and any special-fiber point `ξ : 𝒳` whose residue field has transcendence
degree `X.varietyDim K` over `κ(K°)`, there exists a Berkovich point `p ∈ X^{\mathrm{an}}` lying
over `genericPoint X` whose reduction center on `𝒳` is `ξ`. -/
theorem exists_shilovPoint_of_trdeg_eq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htr : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) = (X.varietyDim K : Cardinal)) :
    ∃ p : X.BerkovichAnalytification K,
      p.point = genericPoint X ∧ reductionCenter h𝒳 p = ξ := by
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let iB : 𝒳.presheaf.stalk ξ →+* X.functionField :=
    j.functionFieldMap.hom.comp (algebraMap (𝒳.presheaf.stalk ξ) 𝒳.functionField)
  obtain ⟨V, hV_mem, hV_local⟩ := IsLocalRing.exists_factor_valuationRing iB
  obtain ⟨p, hp_gen, -, hp_rc⟩ :=
    exists_shilovPoint_of_valuationSubring h𝒳 hξ htr V hV_mem hV_local
  exact ⟨p, hp_gen, hp_rc⟩

end ShilovPointConstruction

end AlgebraicGeometry
