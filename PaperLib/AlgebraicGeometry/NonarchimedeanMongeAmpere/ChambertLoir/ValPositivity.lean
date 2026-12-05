module

public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SpecialSnapper
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValSnapper

import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ProjOkaCoherence
import PaperLib.AlgebraicGeometry.Picard.Ample
import Mathlib.Topology.Irreducible
import Mathlib.Topology.NoetherianSpace
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Support, Hyperplane Cutting, and Krull-Dimension Vanishing for `valSnapperSheaf`

Over a nonarchimedean ultrametric field `K` with valuation ring `R = K°` and a projective flat
`Spec R`-scheme `𝒳` whose special fiber `𝒳_s` has `topologicalKrullDim 𝒳_s ≤ d`:
1. The stalk support `supportSet 𝒬` is closed and lies in `𝒳_s` when `𝒬` is `R`-torsion.
2. Using finite-field-safe prime avoidance and hyperplane cutting on `ℙ^{N+1}_R`, for any finite
   set `S_pt : Finset 𝒳` and invertible sheaf `L` we construct a section `s` of `H^E ⊗ L`
   avoiding `S_pt`, whose multiplication morphism `multSectionMor` cuts down the Krull dimension
   of `specialFiberSupport` in `𝒳_s`.
3. Induction on `n` yields `valSnapperSheaf_eq_zero_of_dim_lt`, tensor invariance, and
   multilinearity of `valSnapperSheaf`. -/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry IsLocalRing
open PaperLib.AlgebraicGeometry
open scoped BigOperators TensorProduct ZeroObject

namespace AlgebraicGeometry.ValPositivity

section Support

/-- The stalk support of an `𝒪_Y`-module `𝒬`. -/
@[expose]
def supportSet {Y : Scheme.{u}} (𝒬 : Y.Modules) : Set Y :=
  {x : Y | Nontrivial (𝒬.presheaf.stalk x)}

lemma mem_supportSet_iff {Y : Scheme.{u}} (𝒬 : Y.Modules) (x : Y) :
    x ∈ supportSet 𝒬 ↔ Nontrivial (𝒬.presheaf.stalk x) := Iff.rfl

private lemma subsingleton_stalk_eq_zero {Y : Scheme.{u}} {𝒬 : Y.Modules}
    (h : IsZero 𝒬) (x : Y) : Subsingleton (𝒬.presheaf.stalk x) := by
  have hFp : IsZero 𝒬.presheaf := (Scheme.Modules.toPresheaf Y).map_isZero h
  exact AddCommGrpCat.subsingleton_of_isZero
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map_isZero hFp)

private lemma isZero_of_forall_subsingleton_stalk_vp {Y : Scheme.{u}} (𝒬 : Y.Modules)
    (h : ∀ x : Y, Subsingleton (𝒬.presheaf.stalk x)) : IsZero 𝒬 := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext U s
  change s = 0
  let Fsh : TopCat.Sheaf AddCommGrpCat Y := ⟨𝒬.presheaf, 𝒬.isSheaf⟩
  refine TopCat.Presheaf.section_ext Fsh U s 0 fun x _ ↦ ?_
  have _ := h x
  exact Subsingleton.elim _ _

/-- The stalk support of a finite-type quasi-coherent sheaf on a scheme is closed. -/
theorem isClosed_supportSet {Y : Scheme.{u}} (𝒬 : Y.Modules)
    [𝒬.IsQuasicoherent] [𝒬.IsFiniteType] :
    IsClosed (supportSet 𝒬) := by
  classical
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  have hsubx : Subsingleton (𝒬.presheaf.stalk x) := not_nontrivial_iff_subsingleton.mp (by
    simpa [supportSet] using hx)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let η : U := ⟨x, hxU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf η
  let _ := 𝒬.moduleSectionStalk η
  have _ := 𝒬.isScalarTower_sectionStalk η
  have hfin : Module.Finite Γ(Y, U) Γ(𝒬, U) := 𝒬.finite_sections_of_isAffineOpen U hU
  have _ := hU.isLocalization_stalk η
  have hloc := 𝒬.isLocalizedModule_germₗ η hU
  obtain ⟨S, hS⟩ := hfin.fg_top
  have hkill : ∀ s : S,
      ∃ c ∈ (hU.primeIdealOf η).asIdeal.primeCompl, c • s.1 = (0 : Γ(𝒬, U)) := by
    intro s
    have hs0 : 𝒬.germₗ η s.1 = 0 := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ :=
      hloc.exists_of_eq (x₁ := s.1) (x₂ := 0) (by simpa [map_zero] using hs0)
    exact ⟨c.1, c.2, by simpa [Submonoid.smul_def] using hc⟩
  choose c hc_mem hc_zero using hkill
  let f : Γ(Y, U) := ∏ s : S, c s
  have hf_mem : f ∈ (hU.primeIdealOf η).asIdeal.primeCompl :=
    Submonoid.prod_mem _ fun s _ ↦ hc_mem s
  have hx_basic : x ∈ Y.basicOpen f := by
    have hx_pre : hU.primeIdealOf η ∈ PrimeSpectrum.basicOpen f :=
      (PrimeSpectrum.mem_basicOpen f _).mpr hf_mem
    rw [← hU.fromSpec_preimage_basicOpen f] at hx_pre
    change hU.fromSpec (hU.primeIdealOf η) ∈ Y.basicOpen f at hx_pre
    rwa [hU.fromSpec_primeIdealOf] at hx_pre
  have hf_kill_S : ∀ s ∈ S, f • s = (0 : Γ(𝒬, U)) := fun s hs ↦ by
    let s' : S := ⟨s, hs⟩
    have hmul : f = (∏ t ∈ Finset.univ.erase s', c t) * c s' :=
      (Finset.mul_prod_erase Finset.univ c (Finset.mem_univ s')).symm.trans (mul_comm _ _)
    rw [hmul, mul_smul, hc_zero s', smul_zero]
  have hf_kill : ∀ m : Γ(𝒬, U), f • m = 0 := fun m ↦ by
    have hm : m ∈ Submodule.span Γ(Y, U) (S : Set Γ(𝒬, U)) := by
      rw [hS]
      exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem s hs => exact hf_kill_S s hs
    | zero => exact smul_zero f
    | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_comm, ha, smul_zero]
  refine ⟨Y.basicOpen f, fun y hy ↦ ?_, (Y.basicOpen f).isOpen, hx_basic⟩
  have hyU : y ∈ U := Y.basicOpen_le f hy
  let ηy : U := ⟨y, hyU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ηy
  let _ := 𝒬.moduleSectionStalk ηy
  have _ := 𝒬.isScalarTower_sectionStalk ηy
  have _ := hU.isLocalization_stalk ηy
  have hlocy := 𝒬.isLocalizedModule_germₗ ηy hU
  have hf_not : f ∈ (hU.primeIdealOf ηy).asIdeal.primeCompl := by
    have hy' : hU.fromSpec (hU.primeIdealOf ηy) ∈ Y.basicOpen f := by
      rw [hU.fromSpec_primeIdealOf]
      exact hy
    change hU.primeIdealOf ηy ∈ hU.fromSpec ⁻¹ᵁ Y.basicOpen f at hy'
    rw [hU.fromSpec_preimage_basicOpen f] at hy'
    exact (PrimeSpectrum.mem_basicOpen f _).mp hy'
  have hsuby : Subsingleton (𝒬.presheaf.stalk y) := by
    refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ z : 𝒬.presheaf.stalk y, z = 0 from (h0 a).trans (h0 b).symm
    intro z
    obtain ⟨⟨m, t⟩, hmt⟩ := hlocy.surj z
    have hm0 : 𝒬.germₗ ηy (f • m) = 0 := by rw [hf_kill m, map_zero]
    rw [map_smul] at hm0
    have hgm0 : 𝒬.germₗ ηy m = 0 :=
      ((Module.End.isUnit_iff _).mp (hlocy.map_units ⟨f, hf_not⟩)).1 (by
        simpa [Submonoid.smul_def] using hm0)
    rw [hgm0] at hmt
    exact ((Module.End.isUnit_iff _).mp (hlocy.map_units t)).1 (by
      simpa [Submonoid.smul_def] using hmt)
  rw [Set.mem_compl_iff, mem_supportSet_iff, not_nontrivial_iff_subsingleton]
  exact hsuby

/-- Closed support `supportCloseds 𝒬 : Closeds Y` of a coherent (or finite-type quasicoherent)
module sheaf `𝒬`. -/
@[expose]
noncomputable def supportCloseds {Y : Scheme.{u}} (𝒬 : Y.Modules)
    [𝒬.IsQuasicoherent] [𝒬.IsFiniteType] : Closeds Y :=
  ⟨supportSet 𝒬, isClosed_supportSet 𝒬⟩

@[simp]
lemma coe_supportCloseds {Y : Scheme.{u}} (𝒬 : Y.Modules)
    [𝒬.IsQuasicoherent] [𝒬.IsFiniteType] :
    (supportCloseds 𝒬 : Set Y) = supportSet 𝒬 := rfl

lemma isZero_iff_supportCloseds_eq_bot {Y : Scheme.{u}} (𝒬 : Y.Modules)
    [𝒬.IsQuasicoherent] [𝒬.IsFiniteType] :
    IsZero 𝒬 ↔ supportCloseds 𝒬 = ⊥ := by
  constructor
  · intro h
    apply SetLike.ext
    intro x
    change x ∈ supportSet 𝒬 ↔ x ∈ (⊥ : Closeds Y)
    refine ⟨fun hx ↦ ?_, fun hx ↦ False.elim hx⟩
    have _ := subsingleton_stalk_eq_zero h x
    exact False.elim (not_nontrivial_iff_subsingleton.mpr inferInstance hx)
  · intro h
    refine isZero_of_forall_subsingleton_stalk_vp 𝒬 fun x ↦ ?_
    refine not_nontrivial_iff_subsingleton.mp fun hx ↦ ?_
    have hx' : x ∈ (supportCloseds 𝒬 : Set Y) := hx
    rw [h] at hx'
    exact hx'

private noncomputable def stalkMapLinear {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (f : M ⟶ N) : M.presheaf.stalk x →ₗ[Y.presheaf.stalk x] N.presheaf.stalk x where
  toFun := (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((Scheme.Modules.toPresheaf Y).map f)
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨U, hxU, r₀, rfl⟩ := Y.presheaf.exists_germ_eq r
    obtain ⟨V, hxV, m₀, rfl⟩ := M.presheaf.exists_germ_eq m
    let W : Y.Opens := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    let iU : W ⟶ U := homOfLE inf_le_left
    let iV : W ⟶ V := homOfLE inf_le_right
    rw [← Y.presheaf.germ_res_apply iU x hxW r₀, ← M.presheaf.germ_res_apply iV x hxW m₀,
      ← M.germ_smul x W hxW]
    simp only [RingHom.id_apply]
    have hnat (s : Γ(M, W)) :
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((Scheme.Modules.toPresheaf Y).map f)
          (M.presheaf.germ W x hxW s) =
        N.presheaf.germ W x hxW (f.app W s) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW
        ((Scheme.Modules.toPresheaf Y).map f) s
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((Scheme.Modules.toPresheaf Y).map f) _ = _
    rw [hnat, hnat, Scheme.Modules.Hom.app_smul f, N.germ_smul x W hxW]

private lemma stalkMapLinear_germ {Y : Scheme.{u}} (x : Y) {M N : Y.Modules} (f : M ⟶ N)
    (U : Y.Opens) (hxU : x ∈ U) (s : Γ(M, U)) :
    stalkMapLinear x f (M.presheaf.germ U x hxU s) = N.presheaf.germ U x hxU (f.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU ((Scheme.Modules.toPresheaf Y).map f) s

private lemma stalkMapLinear_comp {Y : Scheme.{u}} (x : Y) {M N P : Y.Modules}
    (f : M ⟶ N) (g : N ⟶ P) :
    (stalkMapLinear x g).comp (stalkMapLinear x f) = stalkMapLinear x (f ≫ g) := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  change stalkMapLinear x g (stalkMapLinear x f _) = _
  rw [stalkMapLinear_germ, stalkMapLinear_germ, stalkMapLinear_germ]
  rfl

private lemma shortExact_sections_of_isQuasicoherent {Y : Scheme.{u}}
    {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] (U : Y.Opens) (hU : IsAffineOpen U) :
    let fU : Γ(S.X₁, U) →ₗ[Γ(Y, U)] Γ(S.X₂, U) :=
      ((Scheme.Modules.sectionsFunctor U).map S.f).hom
    let gU : Γ(S.X₂, U) →ₗ[Γ(Y, U)] Γ(S.X₃, U) :=
      ((Scheme.Modules.sectionsFunctor U).map S.g).hom
    Function.Injective fU ∧ Function.Surjective gU ∧ Function.Exact fU gU := by
  let E := Scheme.Modules.sectionsFunctor U
  have _ : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.forget Y.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op U)))
  have _ : E.Additive := E.additive_of_preserves_binary_products
  have hleft :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp inferInstance S hS
  have _ : Epi S.g := hS.epi_g
  have hsurj : Function.Surjective (E.map S.g).hom :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen S.g U hU
  exact ⟨(ModuleCat.mono_iff_injective (E.map S.f)).mp hleft.2, hsurj,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map E)).mp hleft.1⟩

private lemma stalk_shortExact_linear {Y : Scheme.{u}}
    {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] (x : Y) :
    Function.Injective (stalkMapLinear x S.f) ∧
      Function.Surjective (stalkMapLinear x S.g) ∧
      Function.Exact (stalkMapLinear x S.f) (stalkMapLinear x S.g) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨hinjU, hsurjU, hexU⟩ := shortExact_sections_of_isQuasicoherent hS U hU
  let η : U := ⟨x, hxU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf η
  let _ := S.X₁.moduleSectionStalk η
  let _ := S.X₂.moduleSectionStalk η
  let _ := S.X₃.moduleSectionStalk η
  have _ := S.X₁.isScalarTower_sectionStalk η
  have _ := S.X₂.isScalarTower_sectionStalk η
  have _ := S.X₃.isScalarTower_sectionStalk η
  have _ := hU.isLocalization_stalk η
  have hloc₁ := S.X₁.isLocalizedModule_germₗ η hU
  have hloc₂ := S.X₂.isLocalizedModule_germₗ η hU
  have hloc₃ := S.X₃.isLocalizedModule_germₗ η hU
  let f := stalkMapLinear x S.f
  let g := stalkMapLinear x S.g
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨⟨m, s⟩, hms⟩ := hloc₁.surj a
    have hm_zero : S.X₂.germₗ η (S.f.app U m) = 0 := by
      have h1 : f (S.X₁.germₗ η m) = S.X₂.germₗ η (S.f.app U m) := by
        rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
        exact stalkMapLinear_germ x S.f U hxU m
      rw [← h1, ← hms]
      change f (algebraMap Γ(Y, U) (Y.presheaf.stalk x) s.1 • a) = 0
      rw [map_smul, ha, smul_zero]
    obtain ⟨c, hc⟩ := hloc₂.exists_of_eq (x₁ := S.f.app U m) (x₂ := 0) (by
      simpa [map_zero] using hm_zero)
    have hcm : c.1 • m = 0 := hinjU (by
      change S.f.app U (c.1 • m) = S.f.app U 0
      rw [Scheme.Modules.Hom.app_smul, map_zero]
      simpa [Submonoid.smul_def] using hc)
    have hmg : S.X₁.germₗ η m = 0 := by
      have h0 : S.X₁.germₗ η (c.1 • m) = 0 := by rw [hcm, map_zero]
      rw [map_smul] at h0
      exact ((Module.End.isUnit_iff _).mp (hloc₁.map_units c)).1 (by
        simpa [Submonoid.smul_def] using h0)
    rw [hmg] at hms
    exact ((Module.End.isUnit_iff _).mp (hloc₁.map_units s)).1 (by
      simpa [Submonoid.smul_def] using hms)
  have hg_surj : Function.Surjective g := by
    intro b
    obtain ⟨⟨m₃, s⟩, hms⟩ := hloc₃.surj b
    obtain ⟨m₂, hm₂⟩ := hsurjU m₃
    let u : (Y.presheaf.stalk x)ˣ := (IsLocalization.map_units (Y.presheaf.stalk x) s).unit
    refine ⟨(u⁻¹ : (Y.presheaf.stalk x)ˣ) • S.X₂.germₗ η m₂, ?_⟩
    rw [Units.smul_def, map_smul]
    have hgm : g (S.X₂.germₗ η m₂) = S.X₃.germₗ η m₃ := by
      rw [← hm₂, Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
      exact stalkMapLinear_germ x S.g U hxU m₂
    have hms' : (u : Y.presheaf.stalk x) • b = S.X₃.germₗ η m₃ := hms
    rw [hgm, ← hms', smul_smul, Units.inv_mul, one_smul]
  have hker : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    ext y
    constructor
    · intro hy
      obtain ⟨⟨m₂, s⟩, hms⟩ := hloc₂.surj y
      have hgm : S.X₃.germₗ η (S.g.app U m₂) = 0 := by
        have h1 : g (S.X₂.germₗ η m₂) = S.X₃.germₗ η (S.g.app U m₂) := by
          rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
          exact stalkMapLinear_germ x S.g U hxU m₂
        rw [← h1, ← hms]
        change g (algebraMap Γ(Y, U) (Y.presheaf.stalk x) s.1 • y) = 0
        rw [map_smul, hy, smul_zero]
      obtain ⟨c, hc⟩ := hloc₃.exists_of_eq (x₁ := S.g.app U m₂) (x₂ := 0) (by
        simpa [map_zero] using hgm)
      have hcg : ((Scheme.Modules.sectionsFunctor U).map S.g).hom (c.1 • m₂) = 0 := by
        change S.g.app U (c.1 • m₂) = 0
        rw [Scheme.Modules.Hom.app_smul]
        simpa [Submonoid.smul_def] using hc
      obtain ⟨m₁, hm₁⟩ := (hexU (c.1 • m₂)).mp hcg
      let u : (Y.presheaf.stalk x)ˣ :=
        (IsLocalization.map_units (Y.presheaf.stalk x) (c * s)).unit
      refine ⟨(u⁻¹ : (Y.presheaf.stalk x)ˣ) • S.X₁.germₗ η m₁, ?_⟩
      rw [Units.smul_def, map_smul]
      have hfm : f (S.X₁.germₗ η m₁) = S.X₂.germₗ η (c.1 • m₂) := by
        rw [← hm₁, Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
        exact stalkMapLinear_germ x S.f U hxU m₁
      have hms' :
          (algebraMap Γ(Y, U) (Y.presheaf.stalk x) s.1) • y = S.X₂.germₗ η m₂ := hms
      rw [hfm, map_smul]
      change (↑u⁻¹ : Y.presheaf.stalk x) •
          ((algebraMap Γ(Y, U) (Y.presheaf.stalk x) c.1) • S.X₂.germₗ η m₂) = y
      have hu : algebraMap Γ(Y, U) (Y.presheaf.stalk x) c.1 *
          algebraMap Γ(Y, U) (Y.presheaf.stalk x) s.1 = (u : Y.presheaf.stalk x) := by
        rw [← map_mul]; rfl
      rw [← hms', smul_smul, smul_smul, mul_assoc, hu, Units.inv_mul, one_smul]
    · rintro ⟨z, rfl⟩
      change (g.comp f) z = 0
      rw [stalkMapLinear_comp, S.zero]
      obtain ⟨V, hxV, m₁, rfl⟩ := S.X₁.presheaf.exists_germ_eq z
      rw [stalkMapLinear_germ]
      simp [map_zero]
  exact ⟨hf_inj, hg_surj, hker⟩

lemma supportSet_subset_of_mono {Y : Scheme.{u}} {𝒜 ℬ : Y.Modules}
    [𝒜.IsCoherent] [ℬ.IsCoherent] (f : 𝒜 ⟶ ℬ) [Mono f] :
    supportSet 𝒜 ⊆ supportSet ℬ := by
  intro x hx
  let S : ShortComplex Y.Modules := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel f))
      inferInstance inferInstance
  have _ : (cokernel f).IsCoherent := inferInstance
  obtain ⟨hinj, -, -⟩ := stalk_shortExact_linear hS x
  rw [mem_supportSet_iff, ← not_subsingleton_iff_nontrivial] at hx ⊢
  intro hsub
  exact hx ⟨fun a b ↦ hinj (Subsingleton.elim _ _)⟩

lemma supportSet_subset_of_epi {Y : Scheme.{u}} {𝒜 ℬ : Y.Modules}
    [𝒜.IsCoherent] [ℬ.IsCoherent] (g : 𝒜 ⟶ ℬ) [Epi g] :
    supportSet ℬ ⊆ supportSet 𝒜 := by
  intro x hx
  let S : ShortComplex Y.Modules := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel g))
      inferInstance inferInstance
  have _ : (kernel g).IsCoherent := inferInstance
  obtain ⟨-, hsurj, -⟩ := stalk_shortExact_linear hS x
  rw [mem_supportSet_iff, ← not_subsingleton_iff_nontrivial] at hx ⊢
  intro hsub
  refine hx ⟨fun a b ↦ ?_⟩
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  rw [Subsingleton.elim a' b']

private lemma stalkMapLinear_id {Y : Scheme.{u}} (x : Y) (M : Y.Modules) :
    stalkMapLinear x (𝟙 M) = LinearMap.id := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  exact stalkMapLinear_germ x (𝟙 M) U hxU s

private noncomputable def stalkLinearEquivOfIso {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (e : M ≅ N) : M.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] N.presheaf.stalk x :=
  LinearEquiv.ofLinearMap (stalkMapLinear x e.hom) (stalkMapLinear x e.inv)
    (by rw [stalkMapLinear_comp, e.inv_hom_id, stalkMapLinear_id])
    (by rw [stalkMapLinear_comp, e.hom_inv_id, stalkMapLinear_id])

lemma stalk_invertible_linearEquiv {Y : Scheme.{u}} (L : InvertibleSheaf Y) (x : Y) :
    Nonempty (L.obj.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x]
      (𝟙_ Y.Modules).presheaf.stalk x) := by
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  let η : U := ⟨x, hxU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf η
  let _ := L.obj.moduleSectionStalk η
  have _ := L.obj.isScalarTower_sectionStalk η
  let _ := (𝟙_ Y.Modules).moduleSectionStalk η
  have _ := (𝟙_ Y.Modules).isScalarTower_sectionStalk η
  have _ := hU.isLocalization_stalk η
  have _ := L.obj.isLocalizedModule_germₗ η hU
  have _ := (𝟙_ Y.Modules).isLocalizedModule_germₗ η hU
  let eU : Γ(L.obj, U) ≃ₗ[Γ(Y, U)] Γ(𝟙_ Y.Modules, U) :=
    Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hUV)
  let eSt : L.obj.presheaf.stalk (η : Y) ≃ₗ[Y.presheaf.stalk (η : Y)]
      (𝟙_ Y.Modules).presheaf.stalk (η : Y) :=
    IsLocalizedModule.mapEquiv (hU.primeIdealOf η).asIdeal.primeCompl
      (L.obj.germₗ η) ((𝟙_ Y.Modules).germₗ η) (Y.presheaf.stalk (η : Y)) eU
  exact ⟨eSt⟩

private noncomputable def tensorStalkLinearEquiv {Y : Scheme.{u}} (M N : Y.Modules) (x : Y) :
    (M ⊗ N).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x]
      M.presheaf.stalk x ⊗[Y.presheaf.stalk x] N.presheaf.stalk x :=
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let e₁ := stalkLinearEquivOfIso x iso
  let e₂ := SheafOfModules.tensorStalkEquiv Y.sheaf M N x
  { toFun := fun z ↦ e₂ (e₁ z)
    invFun := fun z ↦ e₁.symm (e₂.symm z)
    map_add' := fun a b ↦
      (congrArg e₂ (e₁.map_add a b)).trans (e₂.map_add (e₁ a) (e₁ b))
    map_smul' := fun r a ↦ (congrArg e₂ (e₁.map_smul r a)).trans (e₂.map_smul r (e₁ a))
    left_inv := fun z ↦
      (congrArg e₁.symm (e₂.symm_apply_apply (e₁ z))).trans (e₁.symm_apply_apply z)
    right_inv := fun z ↦
      (congrArg e₂ (e₁.apply_symm_apply (e₂.symm z))).trans (e₂.apply_symm_apply z) }

private lemma stalkMapLinear_eq_stalkMapCommRing {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (f : M ⟶ N) :
    (stalkMapLinear x f : M.presheaf.stalk x → N.presheaf.stalk x) =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val := by
  funext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [stalkMapLinear_germ]
  erw [PresheafOfModules.stalkMapCommRing_germ]
  rfl

private lemma tensorStalkLinearEquiv_naturality_aux {Y : Scheme.{u}}
    {M M' N N' : SheafOfModules (SheafOfModules.ringCatSheaf Y.sheaf)}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y)
    (m : ↑(TopCat.Presheaf.stalk (M ⊗ N).val.presheaf x)) :
    (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
        (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
          (M'.tensorUnderlyingIso N' ≪≫
            (SheafOfModules.tensorProductIso Y.sheaf M' N').symm).hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val m)) =
      TensorProduct.map
        (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[
            ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
          ↑(TopCat.Presheaf.stalk M'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val)
        (show ↑(TopCat.Presheaf.stalk N.val.presheaf x) →ₗ[
            ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
          ↑(TopCat.Presheaf.stalk N'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val)
        ((SheafOfModules.tensorStalkEquiv Y.sheaf M N x)
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
            (M.tensorUnderlyingIso N ≪≫
              (SheafOfModules.tensorProductIso Y.sheaf M N).symm).hom.val
            m)) := by
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (M ⊗ N).val.presheaf m
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  let φ : SheafOfModules.tensorProduct Y.sheaf M N ⟶
      SheafOfModules.tensorProduct Y.sheaf M' N' :=
    (SheafOfModules.tensorProductIso Y.sheaf M N).hom ≫
      (PresheafOfModules.sheafification (𝟙 (SheafOfModules.ringCatSheaf Y.sheaf).obj)).map
        (f.val ⊗ₘ g.val) ≫
      (SheafOfModules.tensorProductIso Y.sheaf M' N').inv
  have hnat_u := SheafOfModules.tensorUnderlyingIso_naturality f g
  have hcomp : (f ⊗ₘ g) ≫ iso'.hom = iso.hom ≫ φ := by
    dsimp only [iso, iso', φ, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, hnat_u]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hsec :
      iso'.hom.val.app (Opposite.op U) ((f ⊗ₘ g).val.app (Opposite.op U) s) =
        φ.val.app (Opposite.op U) (iso.hom.val.app (Opposite.op U) s) :=
    congrArg (fun k ↦ k.val.app (Opposite.op U) s) hcomp
  have hg1 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x (f ⊗ₘ g).val U hxU s
  have hg2 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso'.hom.val U hxU
    ((f ⊗ₘ g).val.app (Opposite.op U) s)
  have hg3 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso.hom.val U hxU s
  have hg4 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x φ.val U hxU
    (iso.hom.val.app (Opposite.op U) s)
  have h1 :
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val
            (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s)) =
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
            (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s)) := by
    refine (congrArg
      (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val) hg1).trans ?_
    refine hg2.trans ?_
    refine (congrArg
      (TopCat.Presheaf.germ (SheafOfModules.tensorProduct Y.sheaf M' N').val.presheaf U x hxU)
      hsec).trans ?_
    refine hg4.symm.trans ?_
    exact congrArg (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val) hg3.symm
  refine (congrArg (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x) h1).trans ?_
  exact LinearMap.congr_fun (SheafOfModules.tensorStalkEquiv_naturality Y.sheaf M N x f g)
    (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
      (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s))

private lemma tensorStalkLinearEquiv_naturality {Y : Scheme.{u}} {M M' N N' : Y.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y) :
    (tensorStalkLinearEquiv M' N' x).toLinearMap.comp (stalkMapLinear x (f ⊗ₘ g)) =
      (TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)).comp
        (tensorStalkLinearEquiv M N x).toLinearMap := by
  ext m
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  change (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
      (stalkMapLinear x iso'.hom (stalkMapLinear x (f ⊗ₘ g) m)) =
    TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)
      ((SheafOfModules.tensorStalkEquiv Y.sheaf M N x) (stalkMapLinear x iso.hom m))
  have hnat := tensorStalkLinearEquiv_naturality_aux f g x m
  have hf :
      (show (M.presheaf.stalk x) →ₗ[Y.presheaf.stalk x] M'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val) =
      stalkMapLinear x f := by
    ext z; exact (congrFun (stalkMapLinear_eq_stalkMapCommRing x f) z).symm
  have hg :
      (show (N.presheaf.stalk x) →ₗ[Y.presheaf.stalk x] N'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val) =
      stalkMapLinear x g := by
    ext z; exact (congrFun (stalkMapLinear_eq_stalkMapCommRing x g) z).symm
  have h1 : stalkMapLinear x (f ⊗ₘ g) m =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val m :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing x (f ⊗ₘ g)) m
  have h2 : ∀ z, stalkMapLinear x iso'.hom z =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val z :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing x iso'.hom)
  have h3 : stalkMapLinear x iso.hom m =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val m :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing x iso.hom) m
  erw [h1, h2, h3, ← hf, ← hg]
  exact hnat

lemma supportSet_tensor_invertible {Y : Scheme.{u}} (L : InvertibleSheaf Y) (𝒬 : Y.Modules) :
    supportSet (L.obj ⊗ 𝒬) = supportSet 𝒬 := by
  ext x
  simp only [mem_supportSet_iff]
  obtain ⟨eL⟩ := stalk_invertible_linearEquiv L x
  let e : (L.obj ⊗ 𝒬).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] 𝒬.presheaf.stalk x :=
    (tensorStalkLinearEquiv L.obj 𝒬 x).trans
      ((TensorProduct.congr eL (LinearEquiv.refl _ _)).trans
        ((tensorStalkLinearEquiv (𝟙_ Y.Modules) 𝒬 x).symm.trans
          (stalkLinearEquivOfIso x (λ_ 𝒬))))
  exact e.toEquiv.nontrivial_congr

/-- For an `R`-torsion sheaf `𝒬` on `𝒳 / Spec K°`, `supportSet 𝒬` lies over the closed
point of `Spec K°`. -/
theorem supportSet_subset_specialFiber (K : Type u) [NormedField K] [IsUltrametricDist K]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {𝒬 : 𝒳.Modules}
    (ht : AlgebraicGeometry.ValEuler.IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬) :
    ∀ x ∈ supportSet 𝒬,
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) x =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) := by
  let R := NormedField.valuationSubring K
  let p𝒳 := 𝒳 ↘ Spec (.of R)
  obtain ⟨r, hr0, hr⟩ := ht
  intro x hx
  by_contra hne
  have _ : (p𝒳 x).asIdeal.IsPrime := (p𝒳 x).isPrime
  have hle : (p𝒳 x).asIdeal ≤ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (p𝒳 x).isPrime.ne_top
  have hlt : (p𝒳 x).asIdeal < IsLocalRing.maximalIdeal R :=
    lt_of_le_of_ne hle fun heq ↦ hne (PrimeSpectrum.ext heq)
  obtain ⟨b, hb_max, hb_not⟩ := IsConcreteLE.exists_of_lt hlt
  have hb0 : (b : K) ≠ 0 := by
    intro hb0
    apply hb_not
    have hbR : b = 0 := Subtype.ext hb0
    rw [hbR]
    exact (p𝒳 x).asIdeal.zero_mem
  have hbnorm : ‖(b : K)‖ < 1 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hb_max
    by_contra hge
    push Not at hge
    have hbinv_mem : ((b : K)⁻¹) ∈ R := by
      change ‖(b : K)⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hge
    apply hb_max
    exact ⟨⟨b, ⟨(b : K)⁻¹, hbinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hb0),
      Subtype.ext (inv_mul_cancel₀ hb0)⟩, rfl⟩
  have hrnorm : 0 < ‖(r : K)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hr0)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hrnorm hbnorm
  have hc_mem : ((b : K) ^ n / (r : K)) ∈ R := by
    change ‖(b : K) ^ n / (r : K)‖ ≤ 1
    rw [norm_div, norm_pow]
    exact (div_le_one hrnorm).mpr hn.le
  let c : R := ⟨(b : K) ^ n / (r : K), hc_mem⟩
  have hbn_eq : b ^ n = r * c := Subtype.ext (by
    change (b : K) ^ n = (r : K) * ((b : K) ^ n / (r : K))
    rw [mul_div_cancel₀ _ (Subtype.coe_ne_coe.mpr hr0)])
  have hr_not : r ∉ (p𝒳 x).asIdeal := fun hrm ↦
    hb_not ((p𝒳 x).isPrime.mem_of_pow_mem n (by rw [hbn_eq]; exact Ideal.mul_mem_right c _ hrm))
  have hunit_spec :
      IsUnit ((Spec (.of R)).presheaf.germ ⊤ (p𝒳 x) trivial
        ((Scheme.ΓSpecIso (.of R)).inv r)) := by
    have hu : IsUnit (algebraMap R (Localization.AtPrime (p𝒳 x).asIdeal) r) :=
      IsLocalization.map_units (Localization.AtPrime (p𝒳 x).asIdeal)
        ⟨r, show r ∈ (p𝒳 x).asIdeal.primeCompl from hr_not⟩
    have h1 := ConcreteCategory.congr_hom
      (Spec.algebraMap_stalkIso_inv (R := .of R) (x := p𝒳 x)) r
    change (Spec.stalkIso (.of R) (p𝒳 x)).inv.hom (algebraMap R _ r) =
      ((Spec (.of R)).presheaf.germ ⊤ (p𝒳 x) trivial) ((Scheme.ΓSpecIso (.of R)).inv r) at h1
    rw [← h1]
    exact hu.map (Spec.stalkIso (.of R) (p𝒳 x)).inv.hom
  have hgerm_r :
      𝒳.presheaf.germ ⊤ x trivial (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) =
        (p𝒳.stalkMap x).hom ((Spec (.of R)).presheaf.germ ⊤ (p𝒳 x) trivial
          ((Scheme.ΓSpecIso (.of R)).inv r)) := by
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    have hgm := ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap p𝒳 ⊤ x trivial)
      ((Scheme.ΓSpecIso (.of R)).inv r)
    exact hgm.symm
  have hunit_x :
      IsUnit (𝒳.presheaf.germ ⊤ x trivial
        (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)) := by
    rw [hgerm_r]
    exact hunit_spec.map (p𝒳.stalkMap x).hom
  have hsub : Subsingleton (𝒬.presheaf.stalk x) := by
    refine ⟨fun m₁ m₂ ↦ ?_⟩
    suffices h0 : ∀ m : 𝒬.presheaf.stalk x, m = 0 from (h0 m₁).trans (h0 m₂).symm
    intro m
    obtain ⟨U, hxU, s, rfl⟩ := 𝒬.presheaf.exists_germ_eq m
    have hsm0 :
        (𝒬.globalSectionsSmul
          (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)).app U s = 0 := by
      rw [hr]
      rfl
    rw [Scheme.Modules.globalSectionsSmul_app] at hsm0
    change 𝒳.presheaf.map U.leTop.op (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) • s = 0
      at hsm0
    have hgerm0 : 𝒬.presheaf.germ U x hxU
        (𝒳.presheaf.map U.leTop.op
          (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) • s) = 0 := by
      rw [hsm0, map_zero]
    rw [𝒬.germ_smul x U hxU, 𝒳.presheaf.germ_res_apply] at hgerm0
    obtain ⟨u, hu⟩ := hunit_x
    have hsm : (u : 𝒳.presheaf.stalk x) • 𝒬.presheaf.germ U x hxU s = 0 := by
      rwa [hu]
    have hinv :=
      congrArg (fun z : 𝒬.presheaf.stalk x ↦ (↑u⁻¹ : 𝒳.presheaf.stalk x) • z) hsm
    simpa [smul_smul, Units.inv_mul, one_smul, smul_zero] using hinv
  rw [mem_supportSet_iff] at hx
  exact (not_nontrivial_iff_subsingleton.mpr hsub) hx

/-- The special fiber `𝒳_s = 𝒳 ×_{Spec R} Spec κ` over the residue field `κ` of
`R = K°`. -/
noncomputable abbrev specialFiber (R : Type u) [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))] : Scheme.{u} :=
  pullback (𝒳 ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))

/-- The canonical projection `𝒳_s ⟶ 𝒳`. -/
noncomputable abbrev specialFiberFst (R : Type u) [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))] :
    specialFiber R 𝒳 ⟶ 𝒳 :=
  pullback.fst (𝒳 ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))

/-- The canonical structure morphism `𝒳_s ⟶ Spec κ`. -/
noncomputable abbrev specialFiberSnd (R : Type u) [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))] :
    specialFiber R 𝒳 ⟶ Spec (.of (IsLocalRing.ResidueField R)) :=
  pullback.snd (𝒳 ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))

lemma specialFiber_range_fst (R : Type u) [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))] :
    Set.range (specialFiberFst R 𝒳) =
      (𝒳 ↘ Spec (.of R)) ⁻¹' {IsLocalRing.closedPoint R} := by
  let iκ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  ext x
  simp only [Set.mem_range, Set.mem_preimage]
  constructor
  · rintro ⟨z, rfl⟩
    have hw := congrArg (fun f : specialFiber R 𝒳 ⟶ Spec (.of R) ↦ f z)
      (IsPullback.of_hasPullback (𝒳 ↘ Spec (.of R)) iκ).w
    change (𝒳 ↘ Spec (.of R)) (specialFiberFst R 𝒳 z) = iκ (specialFiberSnd R 𝒳 z) at hw
    rw [hw]
    apply PrimeSpectrum.ext
    ext r
    change IsLocalRing.residue R r ∈ (specialFiberSnd R 𝒳 z).asIdeal ↔
      r ∈ IsLocalRing.maximalIdeal R
    have hbot : (specialFiberSnd R 𝒳 z).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right (specialFiberSnd R 𝒳 z).isPrime.ne_top
    rw [hbot, Ideal.mem_bot, IsLocalRing.residue_eq_zero_iff]
  · intro hx
    let pt : Spec (.of (IsLocalRing.ResidueField R)) := ⟨⊥, Ideal.isPrime_bot⟩
    have hpt : iκ pt = IsLocalRing.closedPoint R := by
      apply PrimeSpectrum.ext
      ext r
      change IsLocalRing.residue R r ∈ (⊥ : Ideal (IsLocalRing.ResidueField R)) ↔
        r ∈ IsLocalRing.maximalIdeal R
      rw [Ideal.mem_bot, IsLocalRing.residue_eq_zero_iff]
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback x pt (hx.trans hpt.symm)
    exact ⟨z, hz⟩

/-- Closed support inside the special fiber `𝒳_s` of a finite-type quasicoherent module sheaf `𝒬`
on `𝒳`. -/
@[expose]
noncomputable def specialFiberSupport (R : Type u) [CommRing R] [IsLocalRing R]
    {𝒳 : Scheme.{u}} (𝒬 : 𝒳.Modules) [𝒬.IsQuasicoherent] [𝒬.IsFiniteType]
    [𝒳.Over (Spec (.of R))] : Closeds (specialFiber R 𝒳) :=
  ⟨specialFiberFst R 𝒳 ⁻¹' supportSet 𝒬,
    (isClosed_supportSet 𝒬).preimage (specialFiberFst R 𝒳).continuous⟩

@[simp]
lemma coe_specialFiberSupport (R : Type u) [CommRing R] [IsLocalRing R]
    {𝒳 : Scheme.{u}} (𝒬 : 𝒳.Modules) [𝒬.IsQuasicoherent] [𝒬.IsFiniteType]
    [𝒳.Over (Spec (.of R))] :
    (specialFiberSupport R 𝒬 : Set (specialFiber R 𝒳)) =
      specialFiberFst R 𝒳 ⁻¹' supportSet 𝒬 := rfl

lemma isZero_iff_specialFiberSupport_eq_bot (K : Type u) [NormedField K] [IsUltrametricDist K]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (𝒬 : 𝒳.Modules) [𝒬.IsQuasicoherent] [𝒬.IsFiniteType]
    (ht : AlgebraicGeometry.ValEuler.IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬) :
    IsZero 𝒬 ↔ specialFiberSupport (NormedField.valuationSubring K) 𝒬 = ⊥ := by
  let R := NormedField.valuationSubring K
  rw [isZero_iff_supportCloseds_eq_bot]
  constructor
  · intro h
    apply SetLike.ext
    intro z
    change specialFiberFst R 𝒳 z ∈ supportSet 𝒬 ↔ False
    refine iff_false_intro fun hz ↦ ?_
    have hz' : specialFiberFst R 𝒳 z ∈ (supportCloseds 𝒬 : Set 𝒳) := hz
    rw [h] at hz'
    exact hz'
  · intro h
    apply SetLike.ext
    intro x
    change x ∈ supportSet 𝒬 ↔ False
    refine iff_false_intro fun hx ↦ ?_
    have hx_sf : (𝒳 ↘ Spec (.of R)) x = IsLocalRing.closedPoint R :=
      supportSet_subset_specialFiber K ht x hx
    have hx_rng : x ∈ Set.range (specialFiberFst R 𝒳) := by
      rw [specialFiber_range_fst]
      exact hx_sf
    obtain ⟨z, rfl⟩ := hx_rng
    have hz : z ∈ (specialFiberSupport R 𝒬 : Set (specialFiber R 𝒳)) := hx
    rw [h] at hz
    exact hz

end Support

section SectionAvoidanceAndMult

/-- Finite-field-safe homogeneous prime avoidance on `Proj 𝒜`: given a finite set `T` of
points in `Proj 𝒜` where degree-1 standard opens cover `Proj 𝒜`, there exist `D ≥ 1` and a
homogeneous element `f ∈ 𝒜 D` such that `T ⊆ Proj.basicOpen 𝒜 f`. -/
theorem exists_homogeneous_avoiding_finset {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] {ι : Type u} (f : ι → A)
    (hf : ∀ i, f i ∈ 𝒜 1) (hcover : ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤)
    (T : Finset (Proj 𝒜)) :
    ∃ (D : ℕ) (_ : 1 ≤ D) (g : 𝒜 D), ∀ p ∈ T, p ∈ Proj.basicOpen 𝒜 (g : A) := by
  classical
  have hex_deg1 (p : Proj 𝒜) : ∃ i : ι, f i ∉ p.asHomogeneousIdeal := by
    have hp : p ∈ ⨆ i, Proj.basicOpen 𝒜 (f i) := hcover.symm ▸ Opens.mem_top p
    exact Opens.mem_iSup.mp hp
  by_cases hT0 : T = ∅
  · subst hT0
    rcases isEmpty_or_nonempty ι with _ | hne
    · refine ⟨1, le_rfl, ⟨0, zero_mem _⟩,
        fun p hp ↦ False.elim (Finset.notMem_empty p hp)⟩
    · obtain ⟨i₀⟩ := hne
      refine ⟨1, le_rfl, ⟨f i₀, hf i₀⟩,
        fun p hp ↦ False.elim (Finset.notMem_empty p hp)⟩
  let Tmax : Finset (Proj 𝒜) :=
    T.filter fun p ↦ ∀ q ∈ T, p.asHomogeneousIdeal ≤ q.asHomogeneousIdeal →
      q.asHomogeneousIdeal ≤ p.asHomogeneousIdeal
  have hex_max_subset : ∀ (n : ℕ) (S : Finset (Proj 𝒜)), S.card = n → S.Nonempty →
      ∃ q ∈ S, ∀ s ∈ S, q.asHomogeneousIdeal ≤ s.asHomogeneousIdeal →
        s.asHomogeneousIdeal ≤ q.asHomogeneousIdeal := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard hSne
      obtain ⟨q, hq⟩ := hSne
      by_cases hqmax : ∀ s ∈ S, q.asHomogeneousIdeal ≤ s.asHomogeneousIdeal →
          s.asHomogeneousIdeal ≤ q.asHomogeneousIdeal
      · exact ⟨q, hq, hqmax⟩
      · push Not at hqmax
        obtain ⟨s, hs, _, hsnot⟩ := hqmax
        let S' := S.filter (fun r ↦ s.asHomogeneousIdeal ≤ r.asHomogeneousIdeal)
        have hq_not : q ∉ S' := fun hm ↦ hsnot (Finset.mem_filter.mp hm).2
        have hlt : S'.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, fun heq ↦
              hq_not (heq ▸ hq)⟩)
        obtain ⟨m, hmS', hm_max⟩ :=
          ih S'.card hlt S' rfl ⟨s, Finset.mem_filter.mpr ⟨hs, le_rfl⟩⟩
        rw [Finset.mem_filter] at hmS'
        exact ⟨m, hmS'.1, fun t ht hmt ↦
          hm_max t (Finset.mem_filter.mpr ⟨ht, hmS'.2.trans hmt⟩) hmt⟩
  have hT_spec (p : Proj 𝒜) (hp : p ∈ T) :
      ∃ q ∈ Tmax, p.asHomogeneousIdeal ≤ q.asHomogeneousIdeal := by
    let F := T.filter (fun r ↦ p.asHomogeneousIdeal ≤ r.asHomogeneousIdeal)
    obtain ⟨q, hq, hq_max⟩ :=
      hex_max_subset F.card F rfl ⟨p, Finset.mem_filter.mpr ⟨hp, le_rfl⟩⟩
    rw [Finset.mem_filter] at hq
    refine ⟨q, Finset.mem_filter.mpr ⟨hq.1, fun s hs hqs ↦ ?_⟩, hq.2⟩
    exact hq_max s (Finset.mem_filter.mpr ⟨hs, hq.2.trans hqs⟩) hqs
  have hTmax_ne : Tmax.Nonempty := by
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
    obtain ⟨q, hq, -⟩ := hT_spec p hp
    exact ⟨q, hq⟩
  by_cases hcard : Tmax.card ≤ 1
  · obtain ⟨p₀, hp₀⟩ := hTmax_ne
    obtain ⟨i₀, hi₀⟩ := hex_deg1 p₀
    refine ⟨1, le_rfl, ⟨f i₀, hf i₀⟩, fun p hp ↦ ?_⟩
    obtain ⟨q, hq, hpq⟩ := hT_spec p hp
    have hqp : q = p₀ := Finset.card_le_one.mp hcard q hq p₀ hp₀
    rw [hqp] at hpq
    exact fun hfmem ↦ hi₀ (hpq hfmem)
  have hpair (p q : Proj 𝒜) (hp : p ∈ Tmax) (hq : q ∈ Tmax) (hne : p ≠ q) :
      ∃ (d : ℕ) (_ : 1 ≤ d) (g : 𝒜 d),
        (g : A) ∈ q.asHomogeneousIdeal ∧ (g : A) ∉ p.asHomogeneousIdeal := by
    have hq_not_le_p : ¬ q.asHomogeneousIdeal ≤ p.asHomogeneousIdeal := fun hle ↦ by
      have hp_le_q : p.asHomogeneousIdeal ≤ q.asHomogeneousIdeal :=
        (Finset.mem_filter.mp hq).2 p (Finset.mem_filter.mp hp).1 hle
      exact hne (ProjectiveSpectrum.ext (le_antisymm hp_le_q hle))
    obtain ⟨x, hxq, hxp⟩ := IsConcreteLE.not_le_iff_exists.mp hq_not_le_p
    let dec := DirectSum.decompose 𝒜 x
    have hx_sum : ∑ d ∈ dec.support, (dec d : A) = x := DirectSum.sum_support_decompose 𝒜 x
    have hex_comp : ∃ d ∈ dec.support, (dec d : A) ∉ p.asHomogeneousIdeal := by
      by_contra hall
      push Not at hall
      exact hxp (hx_sum ▸ p.asHomogeneousIdeal.toIdeal.sum_mem fun d hd ↦ hall d hd)
    obtain ⟨d, _, hd_not⟩ := hex_comp
    have hd_q : (dec d : A) ∈ q.asHomogeneousIdeal :=
      q.asHomogeneousIdeal.2 d hxq
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · obtain ⟨i, hi⟩ := hex_deg1 p
      refine ⟨1, le_rfl, ⟨f i * (dec 0 : A), by
        simpa [add_zero] using SetLike.mul_mem_graded (hf i) (dec 0).2⟩, ?_, ?_⟩
      · exact Ideal.mul_mem_left q.asHomogeneousIdeal.toIdeal _ hd_q
      · intro hm
        rcases p.isPrime.mem_or_mem hm with hm1 | hm2
        · exact hi hm1
        · exact hd_not hm2
    · exact ⟨d, hd_pos, dec d, hd_q, hd_not⟩
  have hex_gp (p : Proj 𝒜) : ∃ (dp : ℕ) (_ : 1 ≤ dp) (gp : 𝒜 dp),
      (p ∈ Tmax → (gp : A) ∉ p.asHomogeneousIdeal ∧
        ∀ q ∈ Tmax, q ≠ p → (gp : A) ∈ q.asHomogeneousIdeal) := by
    by_cases hp : p ∈ Tmax
    · have hpair' : ∀ q ∈ Tmax.erase p,
          ∃ (d : ℕ) (_ : 1 ≤ d) (g : 𝒜 d),
            (g : A) ∈ q.asHomogeneousIdeal ∧ (g : A) ∉ p.asHomogeneousIdeal := by
        intro q hq
        rw [Finset.mem_erase] at hq
        exact hpair p q hp hq.2 hq.1.symm
      choose d hd_pos g hg_q hg_not_p using fun q : {q // q ∈ Tmax.erase p} ↦ hpair' q.1 q.2
      let dp := ∑ q : {q // q ∈ Tmax.erase p}, d q
      have hne_er : (Tmax.erase p).Nonempty := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_not_ge hcard)
        by_cases hap : a = p
        · exact ⟨b, Finset.mem_erase.mpr ⟨fun hbp ↦ hab (hap.trans hbp.symm), hb⟩⟩
        · exact ⟨a, Finset.mem_erase.mpr ⟨hap, ha⟩⟩
      have hdp_pos : 1 ≤ dp := by
        obtain ⟨q₀, hq₀⟩ := hne_er
        exact (hd_pos ⟨q₀, hq₀⟩).trans
          (Finset.single_le_sum (fun q _ ↦ Nat.zero_le (d q))
            (Finset.mem_univ (⟨q₀, hq₀⟩ : {q // q ∈ Tmax.erase p})))
      have hprod_mem : (∏ q : {q // q ∈ Tmax.erase p}, (g q : A)) ∈ 𝒜 dp := by
        have hgen : ∀ S : Finset {q // q ∈ Tmax.erase p},
            (∏ q ∈ S, (g q : A)) ∈ 𝒜 (∑ q ∈ S, d q) := by
          intro S
          induction S using Finset.induction with
          | empty => simpa using SetLike.one_mem_graded (A := 𝒜)
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            exact SetLike.mul_mem_graded (g a).2 ih
        exact hgen Finset.univ
      refine ⟨dp, hdp_pos,
        ⟨∏ q : {q // q ∈ Tmax.erase p}, (g q : A), hprod_mem⟩, fun _ ↦ ?_⟩
      refine ⟨?_, fun q hq hqp ↦ ?_⟩
      · intro hmem
        obtain ⟨q, _, hqm⟩ := (p.isPrime.prod_mem_iff).mp hmem
        exact hg_not_p q hqm
      · let q' : {q // q ∈ Tmax.erase p} := ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩⟩
        have hfac :=
          Finset.prod_erase_mul Finset.univ (fun r : {q // q ∈ Tmax.erase p} ↦ (g r : A))
            (Finset.mem_univ q')
        change (∏ r : {q // q ∈ Tmax.erase p}, (g r : A)) ∈ q.asHomogeneousIdeal
        rw [← hfac]
        exact Ideal.mul_mem_left _ _ (hg_q q')
    · exact ⟨1, le_rfl, ⟨0, zero_mem _⟩, fun hp' ↦ False.elim (hp hp')⟩
  choose dp hdp_pos gp hgp using hex_gp
  let D := ∏ p ∈ Tmax, dp p
  have hD_pos : 1 ≤ D := Finset.one_le_prod fun p _ ↦ hdp_pos p
  have hterm_mem (p : Proj 𝒜) (hp : p ∈ Tmax) :
      ((gp p : A) ^ (D / dp p)) ∈ 𝒜 D := by
    convert SetLike.pow_mem_graded (D / dp p) (gp p).2 using 2
    rw [smul_eq_mul, Nat.div_mul_cancel (Finset.dvd_prod_of_mem dp hp)]
  let G : A := ∑ p ∈ Tmax, (gp p : A) ^ (D / dp p)
  have hG_mem : G ∈ 𝒜 D := sum_mem fun p hp ↦ hterm_mem p hp
  refine ⟨D, hD_pos, ⟨G, hG_mem⟩, fun p hp ↦ ?_⟩
  obtain ⟨r, hr, hpr⟩ := hT_spec p hp
  change G ∉ p.asHomogeneousIdeal
  intro hGp
  have hGr : G ∈ r.asHomogeneousIdeal := hpr hGp
  have hdiff : (gp r : A) ^ (D / dp r) ∈ r.asHomogeneousIdeal := by
    have hsum_er : ∑ q ∈ Tmax.erase r, (gp q : A) ^ (D / dp q) ∈ r.asHomogeneousIdeal := by
      refine r.asHomogeneousIdeal.toIdeal.sum_mem fun q hq ↦ ?_
      rw [Finset.mem_erase] at hq
      have hdiv_pos : 1 ≤ D / dp q := Nat.div_pos
        (Nat.le_of_dvd hD_pos (Finset.dvd_prod_of_mem dp hq.2)) (hdp_pos q)
      have hrq : (gp q : A) ∈ r.asHomogeneousIdeal := (hgp q hq.2).2 r hr hq.1.symm
      rw [← Nat.sub_add_cancel hdiv_pos, pow_succ]
      exact Ideal.mul_mem_left _ _ hrq
    have hG_eq : G = (gp r : A) ^ (D / dp r) +
        ∑ q ∈ Tmax.erase r, (gp q : A) ^ (D / dp q) :=
      (Finset.add_sum_erase Tmax (fun q ↦ (gp q : A) ^ (D / dp q)) hr).symm
    have hsub := r.asHomogeneousIdeal.toIdeal.sub_mem hGr hsum_er
    simpa [hG_eq] using hsub
  exact (hgp r hr).1 (r.isPrime.mem_of_pow_mem (D / dp r) hdiff)

private lemma exists_section_avoiding_finset_isAffineOpen {Y : Scheme.{u}} (L : InvertibleSheaf Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (S_pt : Finset Y) (hSU : ∀ x ∈ S_pt, x ∈ U) :
    ∃ t : Γ(L.obj, U), ∀ x ∈ S_pt, x ∈ L.obj.nonvanishingLocus t := by
  classical
  by_cases hS0 : S_pt = ∅
  · subst hS0
    exact ⟨0, fun x hx ↦ False.elim (Finset.notMem_empty x hx)⟩
  let pOf (x : Y) (hx : x ∈ U) : PrimeSpectrum Γ(Y, U) := hU.primeIdealOf ⟨x, hx⟩
  have hmem_of_le {x y : Y} (hxU : x ∈ U) (hyU : y ∈ U)
      (hle : (pOf x hxU).asIdeal ≤ (pOf y hyU).asIdeal)
      {O : Y.Opens} (hyO : y ∈ O) : x ∈ O := by
    obtain ⟨b, hb_le, hyb⟩ := hU.exists_basicOpen_le ⟨y, hyO⟩ hyU
    have hb_not_y : b ∉ (pOf y hyU).asIdeal := by
      have hyb' : hU.fromSpec (pOf y hyU) ∈ Y.basicOpen b := by
        rw [hU.fromSpec_primeIdealOf]
        exact hyb
      change pOf y hyU ∈ hU.fromSpec ⁻¹ᵁ Y.basicOpen b at hyb'
      rw [hU.fromSpec_preimage_basicOpen b] at hyb'
      exact (PrimeSpectrum.mem_basicOpen b _).mp hyb'
    have hb_not_x : b ∉ (pOf x hxU).asIdeal := fun hbx ↦ hb_not_y (hle hbx)
    have hxb : x ∈ Y.basicOpen b := by
      have hx_pre : pOf x hxU ∈ PrimeSpectrum.basicOpen b :=
        (PrimeSpectrum.mem_basicOpen b _).mpr hb_not_x
      rw [← hU.fromSpec_preimage_basicOpen b] at hx_pre
      change hU.fromSpec (pOf x hxU) ∈ Y.basicOpen b at hx_pre
      rwa [hU.fromSpec_primeIdealOf] at hx_pre
    exact hb_le hxb
  let Smax : Finset Y := S_pt.filter fun x ↦
    if hx : x ∈ U then
      ∀ y ∈ S_pt, ∀ hy : y ∈ U, (pOf x hx).asIdeal ≤ (pOf y hy).asIdeal →
        (pOf y hy).asIdeal ≤ (pOf x hx).asIdeal
    else False
  have hex_max_sub : ∀ (n : ℕ) (S : Finset Y), S.card = n → S.Nonempty →
      (∀ x ∈ S, x ∈ U) →
      ∃ y ∈ S, ∀ z ∈ S, ∀ (hy : y ∈ U) (hz : z ∈ U),
        (pOf y hy).asIdeal ≤ (pOf z hz).asIdeal →
          (pOf z hz).asIdeal ≤ (pOf y hy).asIdeal := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard hSne hS_U
      obtain ⟨q, hq⟩ := hSne
      have hqU : q ∈ U := hS_U q hq
      by_cases hqmax : ∀ z ∈ S, ∀ hz : z ∈ U,
          (pOf q hqU).asIdeal ≤ (pOf z hz).asIdeal →
            (pOf z hz).asIdeal ≤ (pOf q hqU).asIdeal
      · exact ⟨q, hq, fun z hz _ hzU hle ↦ hqmax z hz hzU hle⟩
      · push Not at hqmax
        obtain ⟨s, hs, hsU, _, hsnot⟩ := hqmax
        let S' := S.filter fun r ↦
          if hr : r ∈ U then (pOf s hsU).asIdeal ≤ (pOf r hr).asIdeal else False
        have hq_not : q ∉ S' := fun hm ↦ by
          have hm2 := (Finset.mem_filter.mp hm).2
          simp only [hqU, ↓reduceDIte] at hm2
          exact hsnot hm2
        have hlt : S'.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, fun heq ↦
              hq_not (heq ▸ hq)⟩)
        have hS'_U : ∀ r ∈ S', r ∈ U := fun r hr ↦ hS_U r (Finset.filter_subset _ S hr)
        have hsS' : s ∈ S' := Finset.mem_filter.mpr ⟨hs, by simp [hsU]⟩
        obtain ⟨m, hmS', hm_max⟩ := ih S'.card hlt S' rfl ⟨s, hsS'⟩ hS'_U
        have hmS : m ∈ S := Finset.filter_subset _ S hmS'
        have hmU : m ∈ U := hS_U m hmS
        have hsm : (pOf s hsU).asIdeal ≤ (pOf m hmU).asIdeal := by
          have := (Finset.mem_filter.mp hmS').2
          simpa [hmU] using this
        refine ⟨m, hmS, fun z hz _ hzU hmz ↦ ?_⟩
        exact hm_max z
          (Finset.mem_filter.mpr ⟨hz, by simpa [hzU] using hsm.trans hmz⟩) hmU hzU hmz
  have hS_spec (x : Y) (hx : x ∈ S_pt) :
      ∃ y ∈ Smax, ∀ (hxU : x ∈ U) (hyU : y ∈ U),
        (pOf x hxU).asIdeal ≤ (pOf y hyU).asIdeal := by
    have hxU : x ∈ U := hSU x hx
    let F := S_pt.filter fun r ↦
      if hr : r ∈ U then (pOf x hxU).asIdeal ≤ (pOf r hr).asIdeal else False
    have hFU : ∀ r ∈ F, r ∈ U := fun r hr ↦ hSU r (Finset.filter_subset _ S_pt hr)
    obtain ⟨y, hyF, hy_max⟩ :=
      hex_max_sub F.card F rfl ⟨x, Finset.mem_filter.mpr ⟨hx, by simp [hxU]⟩⟩ hFU
    have hyS : y ∈ S_pt := (Finset.mem_filter.mp hyF).1
    have hyU : y ∈ U := hSU y hyS
    have hxy : (pOf x hxU).asIdeal ≤ (pOf y hyU).asIdeal := by
      have := (Finset.mem_filter.mp hyF).2
      simpa [hyU] using this
    refine ⟨y, Finset.mem_filter.mpr ⟨hyS, ?_⟩, fun _ _ ↦ hxy⟩
    simp only [hyU, ↓reduceDIte]
    intro z hz hzU hyz
    exact hy_max z
      (Finset.mem_filter.mpr ⟨hz, by simpa [hzU] using hxy.trans hyz⟩) hyU hzU hyz
  have hSmax_U : ∀ x ∈ Smax, x ∈ U := fun x hx ↦ hSU x (Finset.filter_subset _ S_pt hx)
  have hlocal (x : Y) (hx : x ∈ Smax) :
      ∃ sx : Γ(L.obj, U), x ∈ L.obj.nonvanishingLocus sx := by
    have hxU : x ∈ U := hSmax_U x hx
    obtain ⟨V, tr, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    obtain ⟨a, ha_le, hxa⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hxU
    have haU : Y.basicOpen a ≤ U := Y.basicOpen_le a
    let g : Γ(L.obj, Y.basicOpen a) := L.obj.presheaf.map (homOfLE ha_le).op
      (Scheme.Modules.trivializationGenerator L.obj tr)
    have hg_nv : L.obj.nonvanishingLocus g = Y.basicOpen a := by
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact inf_eq_left.mpr ha_le
    obtain ⟨k, sx, hsx⟩ := L.obj.exists_pow_smul_eq_map hU a rfl haU g
    refine ⟨sx, ?_⟩
    have hnv : Y.basicOpen a ⊓ L.obj.nonvanishingLocus sx = Y.basicOpen a := by
      rw [← Scheme.Modules.nonvanishingLocus_map (M := L.obj) (homOfLE haU) sx, ← hsx,
        Scheme.Modules.nonvanishingLocus_smul, hg_nv]
      have hunit : IsUnit (Y.presheaf.map (homOfLE haU).op a ^ k) :=
        (Y.toRingedSpace.isUnit_res_basicOpen a).pow k
      have htop : Y.basicOpen (Y.presheaf.map (homOfLE haU).op a ^ k) = Y.basicOpen a := by
        apply le_antisymm (Y.basicOpen_le _)
        intro y hy
        exact (Scheme.mem_basicOpen Y _ y hy).mpr (hunit.map (Y.presheaf.germ _ y hy).hom)
      rw [htop, inf_idem]
    have hmem := SetLike.ext_iff.mp hnv x
    exact (hmem.mpr hxa).2
  choose sx hsx_nv using fun x : {x // x ∈ Smax} ↦ hlocal x.1 x.2
  have hex_bx (x y : Smax) (hne : x ≠ y) :
      ∃ b : Γ(Y, U), b ∈ (pOf y.1 (hSmax_U y.1 y.2)).asIdeal ∧
        b ∉ (pOf x.1 (hSmax_U x.1 x.2)).asIdeal := by
    have hxU := hSmax_U x.1 x.2
    have hyU := hSmax_U y.1 y.2
    have hnot : ¬ (pOf y.1 hyU).asIdeal ≤ (pOf x.1 hxU).asIdeal := by
      intro hle
      have hxy : (pOf x.1 hxU).asIdeal ≤ (pOf y.1 hyU).asIdeal := by
        have hfx := (Finset.mem_filter.mp y.2).2
        simp only [hyU, ↓reduceDIte] at hfx
        exact hfx x.1 (Finset.filter_subset _ S_pt x.2) hxU hle
      apply hne
      apply Subtype.ext
      have heq_pt : pOf x.1 hxU = pOf y.1 hyU :=
        PrimeSpectrum.ext (le_antisymm hxy hle)
      have heq_base := congrArg hU.fromSpec.base heq_pt
      rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at heq_base
      exact heq_base
    exact IsConcreteLE.not_le_iff_exists.mp hnot
  let bx (x y : Smax) : Γ(Y, U) :=
    if h : x ≠ y then Classical.choose (hex_bx x y h) else 1
  have hbx_mem {x y : Smax} (hne : x ≠ y) :
      bx x y ∈ (pOf y.1 (hSmax_U y.1 y.2)).asIdeal := by
    dsimp only [bx]
    split_ifs
    exact (Classical.choose_spec (hex_bx x y hne)).1
  have hbx_not {x y : Smax} (hne : x ≠ y) :
      bx x y ∉ (pOf x.1 (hSmax_U x.1 x.2)).asIdeal := by
    dsimp only [bx]
    split_ifs
    exact (Classical.choose_spec (hex_bx x y hne)).2
  let c : Smax → Γ(Y, U) := fun x ↦ ∏ y ∈ Finset.univ.erase x, bx x y
  have hc_mem (x y : Smax) (hne : x ≠ y) :
      c x ∈ (pOf y.1 (hSmax_U y.1 y.2)).asIdeal := by
    have hy_er : y ∈ Finset.univ.erase x :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩
    have hfac := Finset.prod_erase_mul (Finset.univ.erase x) (fun z ↦ bx x z) hy_er
    dsimp only [c]
    rw [← hfac]
    exact Ideal.mul_mem_left _ _ (hbx_mem hne)
  have hc_not (x : Smax) : c x ∉ (pOf x.1 (hSmax_U x.1 x.2)).asIdeal := by
    intro hmem
    obtain ⟨y, hy, hym⟩ :=
      ((pOf x.1 (hSmax_U x.1 x.2)).isPrime.prod_mem_iff).mp hmem
    have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    exact hbx_not hne hym
  let t : Γ(L.obj, U) := ∑ x : Smax, c x • sx x
  refine ⟨t, fun z hz ↦ ?_⟩
  obtain ⟨r, hr_max, hr_le⟩ := hS_spec z hz
  have hzU : z ∈ U := hSU z hz
  have hrU : r ∈ U := hSmax_U r hr_max
  suffices hr_nv : r ∈ L.obj.nonvanishingLocus t from
    hmem_of_le hzU hrU (hr_le hzU hrU) hr_nv
  let r' : Smax := ⟨r, hr_max⟩
  obtain ⟨V, tr, hrV⟩ := Scheme.Modules.exists_mem_trivialization L.obj r
  let W : Y.Opens := U ⊓ V
  have hrW : r ∈ W := ⟨hrU, hrV⟩
  let iUV : W ⟶ U := homOfLE inf_le_left
  let iWV : W ⟶ V := homOfLE inf_le_right
  let coord : Γ(L.obj, W) →ₗ[Γ(Y, W)] Γ(Y, W) :=
    Scheme.Modules.trivializationCoordinate L.obj tr iWV
  have hnv_t :
      W ⊓ L.obj.nonvanishingLocus t = Y.basicOpen (coord (L.obj.presheaf.map iUV.op t)) :=
    (Scheme.Modules.nonvanishingLocus_map (M := L.obj) iUV t).symm.trans
      (Scheme.Modules.nonvanishingLocus_eq_basicOpen tr iWV _)
  have hnv_r : W ⊓ L.obj.nonvanishingLocus (sx r') =
      Y.basicOpen (coord (L.obj.presheaf.map iUV.op (sx r'))) :=
    (Scheme.Modules.nonvanishingLocus_map (M := L.obj) iUV (sx r')).symm.trans
      (Scheme.Modules.nonvanishingLocus_eq_basicOpen tr iWV _)
  have hr_basic : r ∈ Y.basicOpen (coord (L.obj.presheaf.map iUV.op (sx r'))) := by
    have h1 := SetLike.ext_iff.mp hnv_r r
    exact h1.mp ⟨hrW, hsx_nv r'⟩
  have hunit_sr :
      IsUnit (Y.presheaf.germ W r hrW (coord (L.obj.presheaf.map iUV.op (sx r')))) :=
    (Scheme.mem_basicOpen Y _ r hrW).mp hr_basic
  let η : U := ⟨r, hrU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf η
  let _ := hU.isLocalization_stalk η
  have hgerm_in_max (b : Γ(Y, U)) (hb : b ∈ (pOf r hrU).asIdeal) :
      Y.presheaf.germ U r hrU b ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk r) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 : hU.fromSpec (pOf r hrU) ∈ Y.basicOpen b := by
      rw [hU.fromSpec_primeIdealOf]
      exact (Scheme.mem_basicOpen Y b r hrU).mpr hu
    change pOf r hrU ∈ hU.fromSpec ⁻¹ᵁ Y.basicOpen b at h1
    rw [hU.fromSpec_preimage_basicOpen b] at h1
    exact (PrimeSpectrum.mem_basicOpen b _).mp h1 hb
  have hc_r_unit : IsUnit (Y.presheaf.germ U r hrU (c r')) :=
    IsLocalization.map_units (Y.presheaf.stalk (η : Y))
      ⟨c r', show c r' ∈ (hU.primeIdealOf η).asIdeal.primeCompl from hc_not r'⟩
  have hcoord_t :
      coord (L.obj.presheaf.map iUV.op t) =
        ∑ x : Smax, Y.presheaf.map iUV.op (c x) * coord (L.obj.presheaf.map iUV.op (sx x)) := by
    dsimp only [t]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [L.obj.map_smul, LinearMap.map_smul, smul_eq_mul]
  have hgerm_t :
      Y.presheaf.germ W r hrW (coord (L.obj.presheaf.map iUV.op t)) =
        Y.presheaf.germ U r hrU (c r') *
          Y.presheaf.germ W r hrW (coord (L.obj.presheaf.map iUV.op (sx r'))) +
        ∑ x ∈ Finset.univ.erase r',
          Y.presheaf.germ U r hrU (c x) *
            Y.presheaf.germ W r hrW (coord (L.obj.presheaf.map iUV.op (sx x))) := by
    rw [hcoord_t, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r')]
    congr 1
    · rw [map_mul, Y.presheaf.germ_res_apply]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, Y.presheaf.germ_res_apply]
  have hsum_max :
      (∑ x ∈ Finset.univ.erase r',
        Y.presheaf.germ U r hrU (c x) *
          Y.presheaf.germ W r hrW (coord (L.obj.presheaf.map iUV.op (sx x)))) ∈
        IsLocalRing.maximalIdeal (Y.presheaf.stalk r) := by
    refine (IsLocalRing.maximalIdeal (Y.presheaf.stalk r)).sum_mem fun x hx ↦ ?_
    exact Ideal.mul_mem_right _ _
      (hgerm_in_max (c x) (hc_mem x r' (Finset.ne_of_mem_erase hx)))
  have hunit_sum : IsUnit (Y.presheaf.germ W r hrW (coord (L.obj.presheaf.map iUV.op t))) := by
    rw [hgerm_t]
    by_contra hnu
    have hmem_sum :
        Y.presheaf.germ U r hrU (c r') *
          Y.presheaf.germ W r hrW (coord (L.obj.presheaf.map iUV.op (sx r'))) +
        ∑ x ∈ Finset.univ.erase r',
          Y.presheaf.germ U r hrU (c x) *
            Y.presheaf.germ W r hrW (coord (L.obj.presheaf.map iUV.op (sx x))) ∈
          IsLocalRing.maximalIdeal (Y.presheaf.stalk r) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hprod_mem := (IsLocalRing.maximalIdeal (Y.presheaf.stalk r)).sub_mem hmem_sum hsum_max
    rw [add_sub_cancel_right] at hprod_mem
    exact (IsLocalRing.mem_maximalIdeal _).mp hprod_mem (hc_r_unit.mul hunit_sr)
  have hr_basic_t : r ∈ Y.basicOpen (coord (L.obj.presheaf.map iUV.op t)) :=
    (Scheme.mem_basicOpen Y _ r hrW).mpr hunit_sum
  exact (SetLike.ext_iff.mp hnv_t r |>.mpr hr_basic_t).2

/-- On any projective `R`-scheme `𝒳` and invertible sheaf `L`, for any finite set
`S_pt : Finset 𝒳` there exist invertible sheaves `A, B` with `[B] = [A] · [L]` in `Pic(𝒳)`
and global sections `sA : Γ(A.obj, ⊤)`, `sB : Γ(B.obj, ⊤)` both nonvanishing at every point of
`S_pt`. -/
theorem exists_avoiding_finset_pair (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] [𝒳.IsProjectiveOver R]
    (L : InvertibleSheaf 𝒳) (S_pt : Finset 𝒳) :
    ∃ (A B : InvertibleSheaf 𝒳) (sA : Γ(A.obj, ⊤)) (sB : Γ(B.obj, ⊤)),
      LineBundleClass.mk B = LineBundleClass.mk A * LineBundleClass.mk L ∧
      (∀ x ∈ S_pt, x ∈ A.obj.nonvanishingLocus sA) ∧
      (∀ x ∈ S_pt, x ∈ B.obj.nonvanishingLocus sB) := by
  classical
  obtain ⟨N, i, _, _⟩ := ProperFiniteness.exists_closedImmersion_projSpace_of_isProjectiveOver
    (R := R) (X := 𝒳)
  let T : Finset (ProperFiniteness.projSpace R N) := S_pt.image i.base
  obtain ⟨D, hD_pos, g, hg⟩ := exists_homogeneous_avoiding_finset
    (fun j : ULift.{u} (Fin (N + 2)) ↦ ProperFiniteness.coord R N j.down)
    (fun j ↦ ProperFiniteness.coord_mem R N j.down)
    (Equiv.ulift.iSup_comp.trans (ProperFiniteness.iSup_chartOpen_eq_top R N)) T
  let OD : InvertibleSheaf (ProperFiniteness.projSpace R N) :=
    ⟨Proj.twistingSheaf (ProperFiniteness.symGraded R N) (D : ℤ), inferInstance⟩
  let s_proj : Γ(OD.obj, ⊤) :=
    Proj.toTwistingSheaf (ProperFiniteness.symGraded R N) rfl ⊤ g
  have hnv_proj :
      OD.obj.nonvanishingLocus s_proj =
        Proj.basicOpen (ProperFiniteness.symGraded R N) g.1 :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun j : ULift.{u} (Fin (N + 2)) ↦ ProperFiniteness.coord R N j.down)
      (fun j ↦ ProperFiniteness.coord_mem R N j.down)
      (Equiv.ulift.iSup_comp.trans (ProperFiniteness.iSup_chartOpen_eq_top R N)) D g
  have haff_proj : IsAffineOpen (OD.obj.nonvanishingLocus s_proj) := by
    rw [hnv_proj]
    exact Proj.isAffineOpen_basicOpen (ProperFiniteness.symGraded R N) g.1 g.2 hD_pos
  let L₀ : InvertibleSheaf 𝒳 := (InvertibleSheaf.pullback i).obj OD
  let s₀ : Γ(L₀.obj, ⊤) := i.pullbackSections OD.obj ⊤ s_proj
  have hnv₀ : L₀.obj.nonvanishingLocus s₀ = i ⁻¹ᵁ OD.obj.nonvanishingLocus s_proj :=
    InvertibleSheaf.nonvanishingLocus_pullbackSections i OD ⊤ s_proj
  have hS_U : ∀ x ∈ S_pt, x ∈ L₀.obj.nonvanishingLocus s₀ := fun x hx ↦ by
    rw [hnv₀, Scheme.Hom.mem_preimage, hnv_proj]
    exact hg (i.base x) (Finset.mem_image_of_mem i.base hx)
  have hUaff : IsAffineOpen (L₀.obj.nonvanishingLocus s₀) := by
    rw [hnv₀]
    exact haff_proj.preimage i
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := by
    rw [← Limits.terminal.comp_from (𝒳 ↘ Spec (.of R))]
    exact inferInstance
  have _ : QuasiSeparatedSpace 𝒳 := quasiSeparatedSpace_of_quasiSeparated (terminal.from 𝒳)
  obtain ⟨t, ht⟩ := exists_section_avoiding_finset_isAffineOpen L hUaff S_pt hS_U
  obtain ⟨k, hk_pos, sB, -, hsB⟩ :=
    InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq L₀ L s₀ t
  refine ⟨InvertibleSheaf.npow L₀ k, InvertibleSheaf.tensorPowLeft L₀ L k,
    InvertibleSheaf.npowSection L₀ k ⊤ s₀, sB, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [InvertibleSheaf.mk_tensorPowLeft, InvertibleSheaf.mk_npow]
  · rw [InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L₀ hk_pos]
    exact hS_U x hx
  · rw [hsB]
    exact ht x hx

/-- The multiplication morphism `M^∨ ⊗ 𝒬 ⟶ 𝒬` induced by a global section
`s : Γ(M.obj, ⊤)`. -/
@[expose]
noncomputable def multSectionMor {Y : Scheme.{u}} (M : InvertibleSheaf Y) (s : Γ(M.obj, ⊤))
    (𝒬 : Y.Modules) : (InvertibleSheaf.dual M).obj ⊗ 𝒬 ⟶ 𝒬 :=
  (InvertibleSheaf.dualEvaluationHom M s ⊗ₘ 𝟙 𝒬) ≫ (λ_ 𝒬).hom

private lemma isIso_stalkMapLinear_dualEvaluationHom {Y : Scheme.{u}} (M : InvertibleSheaf Y)
    (s : Γ(M.obj, ⊤)) {x : Y} (hx : x ∈ M.obj.nonvanishingLocus s) :
    Function.Bijective (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s)) := by
  obtain ⟨V, tr, hxV⟩ := Scheme.Modules.exists_mem_trivialization M.obj x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  let c : Γ(Y, U) := Scheme.Modules.trivializationCoordinate M.obj tr (homOfLE hUV)
    (M.obj.presheaf.map U.leTop.op s)
  have hx_basic : x ∈ Y.basicOpen c := by
    have hmap := Scheme.Modules.nonvanishingLocus_map (M := M.obj) U.leTop s
    have hbasic := Scheme.Modules.nonvanishingLocus_eq_basicOpen tr (homOfLE hUV)
      (M.obj.presheaf.map U.leTop.op s)
    have heq : U ⊓ M.obj.nonvanishingLocus s = Y.basicOpen c := hmap.symm.trans hbasic
    exact (SetLike.ext_iff.mp heq x).mp ⟨hxU, hx⟩
  have hunit_c : IsUnit (Y.presheaf.germ U x hxU c) :=
    (Scheme.mem_basicOpen Y c x hxU).mp hx_basic
  have hc_mem : c ∈ (InvertibleSheaf.dualEvaluationHom M s).imageIdeal U := by
    rw [InvertibleSheaf.imageIdeal_dualEvaluationHom_eq_span M tr (homOfLE hUV) s]
    exact Ideal.subset_span (Set.mem_singleton c)
  rw [Scheme.Modules.Hom.mem_imageIdeal] at hc_mem
  obtain ⟨α, hα⟩ := hc_mem
  let η : U := ⟨x, hxU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf η
  let _ := (𝟙_ Y.Modules).moduleSectionStalk η
  have _ := (𝟙_ Y.Modules).isScalarTower_sectionStalk η
  have _ := hU.isLocalization_stalk η
  have _ := (𝟙_ Y.Modules).isLocalizedModule_germₗ η hU
  let eU : (𝟙_ Y.Modules).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x :=
    IsLocalizedModule.mapEquiv (hU.primeIdealOf η).asIdeal.primeCompl
      ((𝟙_ Y.Modules).germₗ η) (Algebra.linearMap Γ(Y, U) (Y.presheaf.stalk x))
      (Y.presheaf.stalk x) (LinearEquiv.refl Γ(Y, U) Γ(Y, U))
  have heU_germ (r : Γ(Y, U)) :
      eU ((𝟙_ Y.Modules).presheaf.germ U x hxU r) = Y.presheaf.germ U x hxU r := by
    have hg : (𝟙_ Y.Modules).germₗ η r = (𝟙_ Y.Modules).presheaf.germ U x hxU r :=
      (𝟙_ Y.Modules).germₗ_apply η r
    rw [← hg]
    dsimp only [eU, IsLocalizedModule.mapExtendScalars]
    erw [IsLocalizedModule.mapEquiv_apply]
    exact IsLocalizedModule.map_apply (hU.primeIdealOf η).asIdeal.primeCompl
      ((𝟙_ Y.Modules).germₗ η) (Algebra.linearMap Γ(Y, U) (Y.presheaf.stalk x)) (.id) r
  obtain ⟨eD⟩ := stalk_invertible_linearEquiv (InvertibleSheaf.dual M) x
  let eDU := eD.trans eU
  let f : Y.presheaf.stalk x →ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x :=
    eU.toLinearMap.comp
      ((stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s)).comp eDU.symm.toLinearMap)
  have hf_surj : Function.Surjective f := by
    obtain ⟨u, hu⟩ := hunit_c
    let v : Y.presheaf.stalk x :=
      (↑u⁻¹ : Y.presheaf.stalk x) •
        eDU ((InvertibleSheaf.dual M).obj.presheaf.germ U x hxU α)
    have hfv : f v = 1 := by
      have hv' : eDU.symm v =
          (↑u⁻¹ : Y.presheaf.stalk x) •
            ((InvertibleSheaf.dual M).obj.presheaf.germ U x hxU α) := by
        dsimp only [v]
        rw [LinearEquiv.map_smul, eDU.symm_apply_apply]
      change eU (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s) (eDU.symm v)) = 1
      rw [hv', LinearMap.map_smul, stalkMapLinear_germ, hα, LinearEquiv.map_smul]
      erw [heU_germ]
      rw [← hu, smul_eq_mul, Units.inv_mul]
    intro r
    refine ⟨r • v, ?_⟩
    rw [LinearMap.map_smul, hfv, smul_eq_mul, mul_one]
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨v, hv⟩ := hf_surj 1
    have h1 : f (y • v) = y • f v := LinearMap.map_smul f y v
    simp only [hv, smul_eq_mul, mul_one] at h1
    have h2 : f (y • v) = v • f y := by
      rw [smul_eq_mul, mul_comm, ← smul_eq_mul, LinearMap.map_smul]
    rw [hy, smul_zero] at h2
    exact h1.symm.trans h2
  have hf_bij : Function.Bijective f := ⟨hf_inj, hf_surj⟩
  have hcomp_bij : Function.Bijective
      (eU.toLinearMap.comp (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s))) := by
    have : (eU.toLinearMap.comp (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s))) =
        f.comp eDU.toLinearMap := by
      ext z
      exact congrArg (fun w ↦ eU (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s) w))
        (eDU.symm_apply_apply z).symm
    rw [this]
    exact hf_bij.comp eDU.bijective
  exact (Function.Bijective.of_comp_iff' eU.bijective _).mp hcomp_bij

private lemma subsingleton_stalk_kernel_cokernel_multSectionMor {Y : Scheme.{u}}
    (M : InvertibleSheaf Y) (s : Γ(M.obj, ⊤)) (𝒬 : Y.Modules)
    [𝒬.IsCoherent] {x : Y} (hx : x ∈ M.obj.nonvanishingLocus s) :
    Subsingleton ((kernel (multSectionMor M s 𝒬)).presheaf.stalk x) ∧
      Subsingleton ((cokernel (multSectionMor M s 𝒬)).presheaf.stalk x) := by
  have hbij_ev := isIso_stalkMapLinear_dualEvaluationHom M s hx
  have hbij_wh : Function.Bijective
      (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s ⊗ₘ 𝟙 𝒬)) := by
    have hnat :=
      tensorStalkLinearEquiv_naturality (InvertibleSheaf.dualEvaluationHom M s) (𝟙 𝒬) x
    have hid : stalkMapLinear x (𝟙 𝒬) = LinearMap.id := stalkMapLinear_id x 𝒬
    let e_ev := LinearEquiv.ofBijective _ hbij_ev
    let e_congr := TensorProduct.congr e_ev
      (LinearEquiv.refl (Y.presheaf.stalk x) (𝒬.presheaf.stalk x))
    have hmap : TensorProduct.map (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s))
        (stalkMapLinear x (𝟙 𝒬)) = e_congr.toLinearMap := by
      rw [hid]
      rfl
    have hbij_rhs : Function.Bijective
        ((TensorProduct.map (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s))
            (stalkMapLinear x (𝟙 𝒬))).comp
          (tensorStalkLinearEquiv (InvertibleSheaf.dual M).obj 𝒬 x).toLinearMap) := by
      rw [hmap]
      exact e_congr.bijective.comp
        (tensorStalkLinearEquiv (InvertibleSheaf.dual M).obj 𝒬 x).bijective
    rw [← hnat] at hbij_rhs
    exact (Function.Bijective.of_comp_iff'
      (tensorStalkLinearEquiv (𝟙_ Y.Modules) 𝒬 x).bijective _).mp hbij_rhs
  have hbij_lam : Function.Bijective (stalkMapLinear x (λ_ 𝒬).hom) :=
    (stalkLinearEquivOfIso x (λ_ 𝒬)).bijective
  have hbij_mult : Function.Bijective (stalkMapLinear x (multSectionMor M s 𝒬)) := by
    have hcomp : stalkMapLinear x (multSectionMor M s 𝒬) =
        (stalkMapLinear x (λ_ 𝒬).hom).comp
          (stalkMapLinear x (InvertibleSheaf.dualEvaluationHom M s ⊗ₘ 𝟙 𝒬)) :=
      (stalkMapLinear_comp x _ _).symm
    rw [hcomp]
    exact hbij_lam.comp hbij_wh
  have _ : M.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M.obj)
  have _ : (InvertibleSheaf.dual M).obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (InvertibleSheaf.dual M).obj)
  have _ : ((InvertibleSheaf.dual M).obj ⊗ 𝒬).IsCoherent := inferInstance
  have _ : (kernel (multSectionMor M s 𝒬)).IsCoherent := inferInstance
  have _ : (cokernel (multSectionMor M s 𝒬)).IsCoherent := inferInstance
  let S₁ : ShortComplex Y.Modules := ShortComplex.mk (kernel.ι (multSectionMor M s 𝒬))
    (Abelian.factorThruImage (multSectionMor M s 𝒬)) (by
      rw [← cancel_mono (Abelian.image.ι (multSectionMor M s 𝒬)), Category.assoc,
        Abelian.image.fac, kernel.condition, Limits.zero_comp])
  have hS₁ : S₁.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
    exact ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
      (fun {T} k hk ↦ kernel.lift _ k (by
        rw [← Abelian.image.fac (multSectionMor M s 𝒬), ← Category.assoc, hk,
          Limits.zero_comp]))
      (fun _ _ ↦ kernel.lift_ι _ _ _)
      (fun _ _ _ hm ↦ by rw [← cancel_mono (kernel.ι _), hm, kernel.lift_ι]))
  let S₂ : ShortComplex Y.Modules := ShortComplex.mk (Abelian.image.ι (multSectionMor M s 𝒬))
    (cokernel.π (multSectionMor M s 𝒬)) (by
      rw [← cancel_epi (Abelian.factorThruImage (multSectionMor M s 𝒬)), ← Category.assoc,
        Abelian.image.fac, cokernel.condition, Limits.comp_zero])
  have hS₂ : S₂.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
    exact ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ _ _
      (fun {T} k hk ↦ cokernel.desc _ k (by
        rw [← Abelian.image.fac (multSectionMor M s 𝒬), Category.assoc, hk, Limits.comp_zero]))
      (fun _ _ ↦ cokernel.π_desc _ _ _)
      (fun _ _ _ hm ↦ by rw [← cancel_epi (cokernel.π _), hm, cokernel.π_desc]))
  have _ : (cokernel (kernel.ι (multSectionMor M s 𝒬))).IsCoherent :=
    Scheme.Modules.instIsCoherentCokernel _
  have _ : (Abelian.image (multSectionMor M s 𝒬)).IsCoherent :=
    Scheme.Modules.IsCoherent.of_iso (asIso (Abelian.coimageImageComparison _))
  obtain ⟨hinj₁, -, hex₁⟩ := stalk_shortExact_linear hS₁ x
  obtain ⟨-, hsurj₂, hex₂⟩ := stalk_shortExact_linear hS₂ x
  have hker_sub : Subsingleton ((kernel (multSectionMor M s 𝒬)).presheaf.stalk x) := by
    refine ⟨fun a b ↦ hinj₁ (hbij_mult.1 ?_)⟩
    have hfac : stalkMapLinear x (multSectionMor M s 𝒬) =
        (stalkMapLinear x (Abelian.image.ι (multSectionMor M s 𝒬))).comp
          (stalkMapLinear x (Abelian.factorThruImage (multSectionMor M s 𝒬))) := by
      rw [stalkMapLinear_comp, Abelian.image.fac]
    change stalkMapLinear x (multSectionMor M s 𝒬) (stalkMapLinear x S₁.f a) =
      stalkMapLinear x (multSectionMor M s 𝒬) (stalkMapLinear x S₁.f b)
    have hzero (z : (kernel (multSectionMor M s 𝒬)).presheaf.stalk x) :
        stalkMapLinear x (Abelian.factorThruImage (multSectionMor M s 𝒬))
          (stalkMapLinear x S₁.f z) = 0 := by
      change (stalkMapLinear x S₁.g).comp (stalkMapLinear x S₁.f) z = 0
      rw [stalkMapLinear_comp, S₁.zero]
      obtain ⟨U, hxU, s₀, rfl⟩ := (kernel (multSectionMor M s 𝒬)).presheaf.exists_germ_eq z
      rw [stalkMapLinear_germ]
      simp [map_zero]
    rw [hfac, LinearMap.comp_apply, LinearMap.comp_apply, hzero a, hzero b]
  have hcok_sub : Subsingleton ((cokernel (multSectionMor M s 𝒬)).presheaf.stalk x) := by
    refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ z : (cokernel (multSectionMor M s 𝒬)).presheaf.stalk x, z = 0 from
      (h0 a).trans (h0 b).symm
    intro z
    obtain ⟨w, rfl⟩ := hsurj₂ z
    obtain ⟨y, hy⟩ := hbij_mult.2 w
    have hfac : stalkMapLinear x (multSectionMor M s 𝒬) =
        (stalkMapLinear x (Abelian.image.ι (multSectionMor M s 𝒬))).comp
          (stalkMapLinear x (Abelian.factorThruImage (multSectionMor M s 𝒬))) := by
      rw [stalkMapLinear_comp, Abelian.image.fac]
    rw [← hy, hfac, LinearMap.comp_apply]
    change (stalkMapLinear x S₂.g).comp (stalkMapLinear x S₂.f) _ = 0
    rw [stalkMapLinear_comp, S₂.zero]
    obtain ⟨U, hxU, s₀, hs₀⟩ :=
      (Abelian.image (multSectionMor M s 𝒬)).presheaf.exists_germ_eq
        ((stalkMapLinear x (Abelian.factorThruImage (multSectionMor M s 𝒬))) y)
    rw [← hs₀, stalkMapLinear_germ]
    simp [map_zero]
  exact ⟨hker_sub, hcok_sub⟩

/-- Both the kernel and cokernel of `multSectionMor M s 𝒬` are supported inside
`supportSet 𝒬 \ (M.obj.nonvanishingLocus s : Set Y)`. -/
theorem supportSet_kernel_cokernel_multSectionMor_subset {Y : Scheme.{u}}
    (M : InvertibleSheaf Y) (s : Γ(M.obj, ⊤)) (𝒬 : Y.Modules) [𝒬.IsCoherent]
    [(kernel (multSectionMor M s 𝒬)).IsCoherent]
    [(cokernel (multSectionMor M s 𝒬)).IsCoherent] :
    supportSet (kernel (multSectionMor M s 𝒬)) ⊆
        supportSet 𝒬 \ (M.obj.nonvanishingLocus s : Set Y) ∧
      supportSet (cokernel (multSectionMor M s 𝒬)) ⊆
        supportSet 𝒬 \ (M.obj.nonvanishingLocus s : Set Y) := by
  have _ : M.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M.obj)
  have _ : (InvertibleSheaf.dual M).obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (InvertibleSheaf.dual M).obj)
  have _ : ((InvertibleSheaf.dual M).obj ⊗ 𝒬).IsCoherent := inferInstance
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hx_sub : supportSet (kernel (multSectionMor M s 𝒬)) ⊆
        supportSet ((InvertibleSheaf.dual M).obj ⊗ 𝒬) :=
      supportSet_subset_of_mono (kernel.ι (multSectionMor M s 𝒬))
    rw [supportSet_tensor_invertible] at hx_sub
    exact hx_sub hx
  · intro hxnv
    have hsub := (subsingleton_stalk_kernel_cokernel_multSectionMor M s 𝒬 hxnv).1
    exact not_nontrivial_iff_subsingleton.mpr hsub hx
  · exact supportSet_subset_of_epi (cokernel.π (multSectionMor M s 𝒬)) hx
  · intro hxnv
    have hsub := (subsingleton_stalk_kernel_cokernel_multSectionMor M s 𝒬 hxnv).2
    exact not_nontrivial_iff_subsingleton.mpr hsub hx

end SectionAvoidanceAndMult

end AlgebraicGeometry.ValPositivity
