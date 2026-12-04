module

public import PaperLib.GroupTheory.GroupHomology.FiveTerm.Coinvariants
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.GroupTheory.Torsion
public import TauCeti.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Inflation

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction
import TauCeti.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.PrimaryComponent

/-!
# Extension Homology, Cohomology, and Tate Cohomology Isomorphisms

Higher-degree corestriction–coinflation exactness in group homology over an arbitrary commutative
ring `k`, field-linear duality between trivial group cohomology and group homology, the extension
homology isomorphism lemma for extensions `1 → T → E → Q → 1` whose kernel `T` has trivial
homology, extension closure of trivial homology, finite coprime-order criteria, cohomology and
Tate cohomology companions (including integral `p`-primary Tate cohomology in all integer degrees),
and a concrete counterexample (`V₄ ⋊ C₃`) showing that the extension lemma fails when the roles
of `T` and `Q` are reversed.

## Main declarations

* `groupHomology.HCoresCoinf`, `groupHomology.epi_coinf`, `groupHomology.HCoresCoinf_exact`,
  `groupHomology.isIso_coinf`, `groupHomology.isIso_coinf_all`.
* `groupHomology.groupCohomologyIsoDualGroupHomology`,
  `groupHomology.subsingleton_groupCohomology_trivial_iff`.
* `groupHomology.HasTrivialHomology`, `groupHomology.hasTrivialHomology_def`,
  `groupHomology.hasTrivialHomology_iff`, `groupHomology.hasTrivialHomology_iff_isZero`,
  `groupHomology.hasTrivialHomology_congr`, `groupHomology.hasTrivialHomology_iff_cohomology`.
* `groupHomology.trivialToRes`, `groupHomology.resTrivialTo`,
  `groupHomology.isIso_map_quotientGroupMk'_of_subsingleton`,
  `groupHomology.isIso_map_of_surjective`, `groupHomology.isIso_map_of_extension`,
  `groupHomology.HasTrivialHomology.isIso_map_quotientGroupMk'`,
  `groupHomology.HasTrivialHomology.isIso_map_of_extension`,
  `groupHomology.HasTrivialHomology.of_normal`, `groupHomology.HasTrivialHomology.of_extension`.
* `groupHomology.hasTrivialHomology_of_isUnit_natCard`,
  `groupHomology.hasTrivialHomology_zmod_of_coprime`,
  `groupHomology.hasTrivialHomology_zmod_of_not_dvd`,
  `groupHomology.isIso_map_quotientGroupMk'_zmod_of_coprime`.
* `groupCohomology.isIso_map_quotientGroupMk'_of_subsingleton`,
  `groupCohomology.isIso_map_of_extension`,
  `groupCohomology.isIso_map_of_extension_of_hasTrivialHomology`.
* `TateCohomology.isIso_infl_of_subsingleton`,
  `TateCohomology.isIso_posMap_of_extension_of_hasTrivialHomology`,
  `TateCohomology.tateCohomologyIsoQuotientOfIsUnitCard`,
  `TateCohomology.tateCohomologyIsoQuotientZModOfCoprime`,
  `TateCohomology.pPowerTorsionTateCohomologyEquivQuotient`,
  `TateCohomology.primaryComponentTateCohomologyEquivQuotient`,
  `TateCohomology.bijOn_pPowerTorsion_posMap_int`.
* `groupHomology.hasTrivialHomology_zmod_two_multiplicative_zmod_three`,
  `groupHomology.not_hasTrivialHomology_zmod_two_multiplicative_zmod_two_prod`,
  `groupHomology.exists_extension_trivial_quotient_not_iso_homology`.
-/

public noncomputable section

open CategoryTheory Limits Rep Representation

universe u

namespace groupHomology

section HigherCoresCoinf

variable {k G : Type u} [CommRing k] [Group G]

private theorem map_eq_zero_of_eq_one {H : Type u} [Group H] {A : Rep.{u} k G} {B : Rep.{u} k H}
    {f : G →* H} (φ : A ⟶ Rep.res f B) (n : ℕ) [NeZero n] (hf : f = 1) :
    map f φ n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  let f₁ : G →* PUnit.{u + 1} := 1
  let f₂ : PUnit.{u + 1} →* H := 1
  have hcomp : f = f₂.comp f₁ := by ext g; simp [hf, f₁, f₂]
  subst hcomp
  let ψ : Rep.res f₂ B ⟶ Rep.res f₂ B := 𝟙 (Rep.res f₂ B)
  have h0 : map f₂ ψ (m + 1) = 0 :=
    (isZero_groupHomology_succ_of_subsingleton (Rep.res f₂ B) m).eq_of_src _ _
  have hfac := map_comp f₁ f₂ φ ψ (m + 1)
  have hφ : φ ≫ (Rep.resFunctor f₁).map ψ = φ := by ext; rfl
  rw [hφ, h0, Limits.comp_zero] at hfac
  exact hfac

/-- The positive-degree corestriction–coinflation short complex
`Hₙ(N, Res_N A) ⟶ Hₙ(G, A) ⟶ Hₙ(G ⧸ N, A_N)` for a normal subgroup `N ◁ G`. -/
@[expose, simps]
def HCoresCoinf (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) [NeZero n] :
    ShortComplex (ModuleCat.{u} k) where
  X₁ := groupHomology (Rep.res N.subtype A) n
  X₂ := groupHomology A n
  X₃ := groupHomology (A.quotientToCoinvariants N) n
  f := map N.subtype (𝟙 (Rep.res N.subtype A)) n
  g := coinf A N n
  zero := by
    rw [coinf_def]
    let ψ : A ⟶ Rep.res (QuotientGroup.mk' N) (A.quotientToCoinvariants N) :=
      Rep.toCoinvariantsMkQ A N
    change map N.subtype (𝟙 (Rep.res N.subtype A)) n ≫ map (QuotientGroup.mk' N) ψ n = 0
    rw [← map_comp]
    exact map_eq_zero_of_eq_one _ n (QuotientGroup.mk'_comp_subtype N)

private abbrev coinvariantShiftRight (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    ShortComplex (Rep.{u} k (G ⧸ N)) :=
  ShortComplex.mk (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N)
    (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N) (by
      rw [← Rep.quotientToCoinvariantsMap_comp, Rep.dimensionShiftDownι_comp_indBotCounit]
      refine Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun y ↦ ?_
      obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective _ y
      exact (Rep.quotientToCoinvariantsMap_mk (0 : Rep.dimensionShiftDown A ⟶ A) N m).trans
        (map_zero _))

private theorem coinvariantShiftRight_shortExact (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (h1 : IsZero (groupHomology (Rep.res N.subtype A) 1)) :
    (coinvariantShiftRight A N).ShortExact := by
  have hsub : Subsingleton (quotientHomologyRep A N 1).V := ModuleCat.subsingleton_of_isZero h1
  have hI := coinvariantIndBotShortComplex_shortExact A N
  have hmono_p : Mono (coinvariantShiftProj A N) := by
    rw [Rep.mono_iff_injective]
    intro x y hxy
    have hker : x - y ∈
        LinearMap.ker (Rep.quotientToCoinvariantsMap
          (Rep.dimensionShiftDownι A) N).hom.toLinearMap := by
      rw [LinearMap.mem_ker]
      have h0 : (coinvariantShiftProj A N).hom (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      exact (coe_coinvariantShiftProj_apply A N (x - y)).symm.trans (congrArg Subtype.val h0)
    rw [← range_coinvariantConnectingHom_eq_ker] at hker
    rcases hker with ⟨z, hz⟩
    rw [Subsingleton.elim z 0, map_zero] at hz
    exact sub_eq_zero.1 hz.symm
  have hmono_ι : Mono (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N) := by
    have : Mono (coinvariantIndBotKerι A N) := hI.mono_f
    rw [← coinvariantShiftProj_comp_ι A N]
    exact mono_comp _ _
  have hex : (coinvariantShiftRight A N).Exact :=
    (forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat k)).reflects_exact_of_faithful _ <|
      (ShortComplex.moduleCat_exact_iff _).2 fun y hy ↦ by
        have hy' : y ∈ LinearMap.ker
            (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N).hom.toLinearMap := hy
        rwa [← range_quotientToCoinvariants_dimensionShiftDownι_eq_ker] at hy'
  exact ShortComplex.ShortExact.mk' hex hmono_ι hI.epi_g

private theorem epi_coinf_and_HCoresCoinf_exact (N : Subgroup G) [N.Normal] (n : ℕ) :
    ∀ A : Rep.{u} k G,
      (∀ i < n, IsZero (groupHomology (Rep.res N.subtype A) (i + 1))) →
        Epi (coinf A N (n + 1)) ∧ (HCoresCoinf A N (n + 1)).Exact := by
  induction n with
  | zero =>
    intro A _
    refine ⟨epi_coinf_one A N, ShortComplex.exact_of_iso ?_ (H1CoresCoinf_exact A N)⟩
    let i₁ : (H1CoresCoinf A N).X₁ ≅ (HCoresCoinf A N 1).X₁ := Iso.refl _
    let i₂ : (H1CoresCoinf A N).X₂ ≅ (HCoresCoinf A N 1).X₂ := Iso.refl _
    let i₃ : (H1CoresCoinf A N).X₃ ≅ (HCoresCoinf A N 1).X₃ := Iso.refl _
    exact ShortComplex.isoMk i₁ i₂ i₃
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans ((coinf_def A N 1).trans (Category.comp_id _).symm))
  | succ n ih =>
    intro A hA
    have hX := shiftSES_shortExact A
    have hXN := shiftSES_res_shortExact A N.subtype
    have hY := coinvariantShiftRight_shortExact A N (hA 0 n.succ_pos)
    obtain ⟨hepi, hexact⟩ := ih (Rep.dimensionShiftDown A) fun i hi ↦
      (isZero_res_dimensionShiftDown_iff A N i).2 (hA (i + 1) (by omega))
    let e₃ : groupHomology (A.quotientToCoinvariants N) (n + 2) ≅
        groupHomology ((Rep.dimensionShiftDown A).quotientToCoinvariants N) (n + 1) :=
      (map_chainsFunctor_shortExact hY).δIso (n + 2) (n + 1) rfl
        (isZero_quotientToCoinvariants_indBot_succ A.V N (n + 1))
        (isZero_quotientToCoinvariants_indBot_succ A.V N n)
    let Φ : shiftSES A ⟶
        (coinvariantShiftRight A N).map (Rep.resFunctor (QuotientGroup.mk' N)) :=
      { τ₁ := Rep.toCoinvariantsMkQ (Rep.dimensionShiftDown A) N
        τ₂ := Rep.toCoinvariantsMkQ (Rep.indBot k G A.V) N
        τ₃ := Rep.toCoinvariantsMkQ A N
        comm₁₂ := Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun m ↦
          Rep.quotientToCoinvariantsMap_mk (Rep.dimensionShiftDownι A) N m
        comm₂₃ := Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun m ↦
          Rep.quotientToCoinvariantsMap_mk (Rep.indBotCounit A) N m }
    have h₁₂ : (HCoresCoinf A N (n + 2)).f ≫ (dimensionShiftDownIso A n).hom =
        (dimensionShiftDownResIso A N n).hom ≫
          (HCoresCoinf (Rep.dimensionShiftDown A) N (n + 1)).f := by
      rw [HCoresCoinf_f, HCoresCoinf_f, dimensionShiftDownIso_hom, dimensionShiftDownResIso_hom]
      exact (TauCeti.groupHomology.δ_naturality N.subtype hXN hX (𝟙 _) (n + 2) (n + 1) rfl).symm
    have h₂₃ : (HCoresCoinf A N (n + 2)).g ≫ e₃.hom =
        (dimensionShiftDownIso A n).hom ≫
          (HCoresCoinf (Rep.dimensionShiftDown A) N (n + 1)).g := by
      rw [HCoresCoinf_g, HCoresCoinf_g, coinf_def, coinf_def, dimensionShiftDownIso_hom]
      exact (TauCeti.groupHomology.δ_naturality (QuotientGroup.mk' N) hX hY Φ
        (n + 2) (n + 1) rfl).symm
    have hg : coinf A N (n + 2) =
        (dimensionShiftDownIso A n).hom ≫ coinf (Rep.dimensionShiftDown A) N (n + 1) ≫ e₃.inv := by
      have h' : (coinf A N (n + 2) ≫ e₃.hom) ≫ e₃.inv =
          ((dimensionShiftDownIso A n).hom ≫ coinf (Rep.dimensionShiftDown A) N (n + 1)) ≫
            e₃.inv := congrArg (· ≫ e₃.inv) h₂₃
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'
    refine ⟨?_, ShortComplex.exact_of_iso
      (ShortComplex.isoMk (dimensionShiftDownResIso A N n)
        (dimensionShiftDownIso A n) e₃ h₁₂.symm h₂₃.symm).symm hexact⟩
    rw [hg]
    have : Epi (dimensionShiftDownIso A n).hom := IsIso.epi_of_iso _
    have : Epi e₃.inv := IsIso.epi_of_iso _
    exact epi_comp _ _

/-- **Coinflation is surjective**: if `Hᵢ(N, Res_N A) = 0` for `0 < i ≤ n`, then coinflation
`Hₙ₊₁(G, A) ⟶ Hₙ₊₁(G ⧸ N, A_N)` is an epimorphism. -/
theorem epi_coinf (A : Rep.{u} k G) {N : Subgroup G} [N.Normal] (n : ℕ)
    (hA : ∀ i < n, IsZero (groupHomology (Rep.res N.subtype A) (i + 1))) :
    Epi (coinf A N (n + 1)) :=
  (epi_coinf_and_HCoresCoinf_exact N n A hA).1

/-- **Higher-degree corestriction–coinflation exactness**: if `Hᵢ(N, Res_N A) = 0` for
`0 < i ≤ n`, then `Hₙ₊₁(N, Res_N A) ⟶ Hₙ₊₁(G, A) ⟶ Hₙ₊₁(G ⧸ N, A_N)` is exact. -/
theorem HCoresCoinf_exact (A : Rep.{u} k G) {N : Subgroup G} [N.Normal] (n : ℕ)
    (hA : ∀ i < n, IsZero (groupHomology (Rep.res N.subtype A) (i + 1))) :
    (HCoresCoinf A N (n + 1)).Exact :=
  (epi_coinf_and_HCoresCoinf_exact N n A hA).2

/-- **Coinflation is an isomorphism** when `Hᵢ(N, Res_N A) = 0` for `0 < i ≤ n + 1`:
`coinf A N (n + 1) : Hₙ₊₁(G, A) ⟶ Hₙ₊₁(G ⧸ N, A_N)` is both epi and mono. -/
theorem isIso_coinf (A : Rep.{u} k G) {N : Subgroup G} [N.Normal] (n : ℕ)
    (hA : ∀ i ≤ n, IsZero (groupHomology (Rep.res N.subtype A) (i + 1))) :
    IsIso (coinf A N (n + 1)) := by
  have : Epi (coinf A N (n + 1)) := epi_coinf A n fun i hi ↦ hA i hi.le
  have hex := HCoresCoinf_exact A n fun i hi ↦ hA i hi.le
  have hf0 : (HCoresCoinf A N (n + 1)).f = 0 := (hA n le_rfl).eq_of_src _ _
  have : Mono (coinf A N (n + 1)) := hex.mono_g hf0
  exact isIso_of_mono_of_epi _

/-- **All-degree coinflation isomorphism**: if `Hᵢ(N, Res_N A) = 0` for every `i ≥ 1`, then
`coinf A N n : Hₙ(G, A) ⟶ Hₙ(G ⧸ N, A_N)` is an isomorphism for every `n : ℕ`. -/
theorem isIso_coinf_all (A : Rep.{u} k G) {N : Subgroup G} [N.Normal]
    (hA : ∀ i : ℕ, IsZero (groupHomology (Rep.res N.subtype A) (i + 1))) (n : ℕ) :
    IsIso (coinf A N n) := by
  cases n with
  | zero => exact isIso_coinf_zero A N
  | succ m => exact isIso_coinf A m fun i _ ↦ hA i

end HigherCoresCoinf

section FieldDuality

variable (k G : Type u) [Field k] [Group G]

/-- Dual of a short complex of `k`-vector spaces. -/
private def dualShortComplex (S : ShortComplex (ModuleCat.{u} k)) :
    ShortComplex (ModuleCat.{u} k) where
  X₁ := ModuleCat.of k (Module.Dual k S.X₃)
  X₂ := ModuleCat.of k (Module.Dual k S.X₂)
  X₃ := ModuleCat.of k (Module.Dual k S.X₁)
  f := ModuleCat.ofHom S.g.hom.dualMap
  g := ModuleCat.ofHom S.f.hom.dualMap
  zero := ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
    change φ (S.g.hom (S.f.hom x)) = 0
    have h0 : S.g.hom (S.f.hom x) = 0 := congr($(S.zero).hom x)
    rw [h0, map_zero]

/-- Over a field `k`, homology of the dual short complex is canonically isomorphic to the linear
dual of the homology. -/
private def dualShortComplexHomologyIso (S : ShortComplex (ModuleCat.{u} k)) :
    (dualShortComplex k S).homology ≅ ModuleCat.of k (Module.Dual k S.homology) := by
  let f := S.f.hom
  let g := S.g.hom
  let hfg : LinearMap.range f ≤ LinearMap.ker g :=
    LinearMap.range_le_ker_iff.2 (ModuleCat.hom_ext_iff.1 S.zero)
  let B : Submodule k (LinearMap.ker g) := (LinearMap.range f).submoduleOf (LinearMap.ker g)
  let H := LinearMap.ker g ⧸ B
  let toDualH : LinearMap.ker (dualShortComplex k S).g.hom →ₗ[k] Module.Dual k H :=
    { toFun φ := B.liftQ (φ.1.comp (LinearMap.ker g).subtype) (by
        intro ⟨x, hx⟩ hxb
        have hmem : x ∈ LinearMap.range f := hxb
        have hker : φ.1 ∈ (LinearMap.range f).dualAnnihilator := by
          rw [← LinearMap.ker_dualMap_eq_dualAnnihilator_range]; exact φ.2
        exact (Submodule.mem_dualAnnihilator _).1 hker x hmem)
      map_add' φ ψ := by ext ⟨x, hx⟩; rfl
      map_smul' r φ := by ext ⟨x, hx⟩; rfl }
  have hsurj : Function.Surjective toDualH := by
    intro ψ
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker g)
    let φ₀ : Module.Dual k (LinearMap.ker g) := ψ.comp B.mkQ
    let φ : Module.Dual k S.X₂ := LinearMap.ofIsCompl hW φ₀ 0
    have hφ_ker : ∀ u : LinearMap.ker g, φ u.1 = ψ (B.mkQ u) := fun u ↦ by
      simp [φ, φ₀]; rfl
    have hφ_mem : φ ∈ LinearMap.ker (dualShortComplex k S).g.hom := by
      change φ ∈ LinearMap.ker f.dualMap
      rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, Submodule.mem_dualAnnihilator]
      intro x hx
      have hx' : x ∈ LinearMap.ker g := hfg hx
      have h0 : B.mkQ ⟨x, hx'⟩ = 0 := (Submodule.Quotient.mk_eq_zero B).2 hx
      rw [show x = (⟨x, hx'⟩ : LinearMap.ker g).1 from rfl, hφ_ker, h0, map_zero]
    refine ⟨⟨φ, hφ_mem⟩, LinearMap.ext fun q ↦ Submodule.Quotient.induction_on B q fun u ↦ ?_⟩
    exact hφ_ker u
  have hker_eq : LinearMap.ker toDualH =
      (LinearMap.range g.dualMap).submoduleOf (LinearMap.ker (dualShortComplex k S).g.hom) := by
    ext ⟨φ, hφ⟩
    let φ' : Module.Dual k S.X₂ := φ
    constructor
    · intro h0
      have hann : φ' ∈ (LinearMap.ker g).dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro x hx
        exact LinearMap.congr_fun h0 (B.mkQ ⟨x, hx⟩)
      rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hann
      exact hann
    · intro hmem
      have hann : φ' ∈ (LinearMap.ker g).dualAnnihilator := by
        rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker]; exact hmem
      rw [LinearMap.mem_ker]
      ext ⟨x, hx⟩
      exact (Submodule.mem_dualAnnihilator _).1 hann x hx
  have hrange_eq : LinearMap.range (dualShortComplex k S).moduleCatToCycles =
      (LinearMap.range g.dualMap).submoduleOf (LinearMap.ker (dualShortComplex k S).g.hom) := by
    ext ⟨φ, hφ⟩
    constructor
    · rintro ⟨ψ, hψ⟩; exact ⟨ψ, congrArg Subtype.val hψ⟩
    · rintro ⟨ψ, hψ⟩; exact ⟨ψ, Subtype.ext hψ⟩
  let e₁₂ : (dualShortComplex k S).homology ≅ ModuleCat.of k (Module.Dual k H) :=
    (dualShortComplex k S).moduleCatHomologyIso ≪≫
      ((Submodule.quotEquivOfEq _ _ (hrange_eq.trans hker_eq.symm)).trans
        (LinearMap.quotKerEquivOfSurjective toDualH hsurj)).toModuleIso
  have hrange_S : LinearMap.range S.moduleCatToCycles = B := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, hy⟩; exact ⟨y, Subtype.ext hy⟩
  let eH : S.homology ≅ ModuleCat.of k H :=
    S.moduleCatHomologyIso ≪≫ (Submodule.quotEquivOfEq _ _ hrange_S).toModuleIso
  exact e₁₂ ≪≫ eH.toLinearEquiv.dualMap.toModuleIso

/-- Canonical linear equivalence `((α →₀ k) →ₗ[k] k) ≃ₗ[k] (α → k)`. -/
private def finsuppDualEquivFun (α : Type u) :
    Module.Dual k (α →₀ k) ≃ₗ[k] (α → k) where
  toFun φ a := φ (Finsupp.single a 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Finsupp.lsum k fun a ↦ LinearMap.smulRight LinearMap.id (f a)
  left_inv φ := Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring <| by simp
  right_inv f := funext fun a ↦ by simp

private theorem finsuppDualEquivFun_comp_dualMap_d (m : ℕ) :
    ((finsuppDualEquivFun k (Fin (m + 1) → G)).toLinearMap ∘ₗ
        (inhomogeneousChains.d (Rep.trivial k G k) m).hom.dualMap) =
      (inhomogeneousCochains.d (Rep.trivial k G k) m).hom ∘ₗ
        (finsuppDualEquivFun k (Fin m → G)).toLinearMap := by
  ext φ g
  change φ (inhomogeneousChains.d (Rep.trivial k G k) m (Finsupp.single g 1)) = _
  rw [inhomogeneousChains.d_single, map_add, map_sum]
  simp only [map_smul]
  rfl

/-- **Field-linear duality between trivial group cohomology and group homology**: over any field
`k` and for any (possibly infinite) group `G`, `Hⁿ(G, k) ≅ Hom_k(Hₙ(G, k), k)` for all `n : ℕ`. -/
def groupCohomologyIsoDualGroupHomology (n : ℕ) :
    groupCohomology (Rep.trivial k G k) n ≅
      ModuleCat.of k (Module.Dual k (groupHomology (Rep.trivial k G k) n)) := by
  let C := inhomogeneousChains (Rep.trivial k G k)
  let D := groupCohomology.inhomogeneousCochains (Rep.trivial k G k)
  cases n with
  | zero =>
    let eH0 : groupHomology (Rep.trivial k G k) 0 ≅ ModuleCat.of k k :=
      H0IsoOfIsTrivial (Rep.trivial k G k)
    let eC0 : groupCohomology (Rep.trivial k G k) 0 ≅ ModuleCat.of k k :=
      groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)
    let eDualK : ModuleCat.of k k ≅ ModuleCat.of k (Module.Dual k k) :=
      ({ toFun := LinearMap.mul k k
         map_add' := map_add (LinearMap.mul k k)
         map_smul' := map_smul (LinearMap.mul k k)
         invFun := fun φ ↦ φ 1
         left_inv := fun x ↦ by simp
         right_inv := fun φ ↦ LinearMap.ext fun x ↦ by
           change φ 1 * x = φ x
           rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one] } :
        k ≃ₗ[k] Module.Dual k k).toModuleIso
    exact eC0 ≪≫ eDualK ≪≫ eH0.toLinearEquiv.dualMap.toModuleIso
  | succ m =>
    have hprev : (ComplexShape.down ℕ).prev (m + 1) = m + 2 := by simp
    have hnext : (ComplexShape.down ℕ).next (m + 1) = m := by simp
    let S : ShortComplex (ModuleCat.{u} k) := C.sc' (m + 2) (m + 1) m
    let T : ShortComplex (ModuleCat.{u} k) := D.sc' m (m + 1) (m + 2)
    let e₁ : T.X₁ ≅ (dualShortComplex k S).X₁ :=
      (finsuppDualEquivFun k (Fin m → G)).symm.toModuleIso
    let e₂ : T.X₂ ≅ (dualShortComplex k S).X₂ :=
      (finsuppDualEquivFun k (Fin (m + 1) → G)).symm.toModuleIso
    let e₃ : T.X₃ ≅ (dualShortComplex k S).X₃ :=
      (finsuppDualEquivFun k (Fin (m + 2) → G)).symm.toModuleIso
    have hS_g : S.g = inhomogeneousChains.d (Rep.trivial k G k) m :=
      inhomogeneousChains.d_def _ m
    have hT_f : T.f = inhomogeneousCochains.d (Rep.trivial k G k) m :=
      groupCohomology.inhomogeneousCochains.d_def _ m
    have hS_f : S.f = inhomogeneousChains.d (Rep.trivial k G k) (m + 1) :=
      inhomogeneousChains.d_def _ (m + 1)
    have hT_g : T.g = inhomogeneousCochains.d (Rep.trivial k G k) (m + 1) :=
      groupCohomology.inhomogeneousCochains.d_def _ (m + 1)
    have hTS : T ≅ dualShortComplex k S :=
      ShortComplex.isoMk e₁ e₂ e₃
        (by
          rw [← cancel_mono e₂.inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
            Category.comp_id, ← cancel_epi e₁.inv, ← Category.assoc, ← Category.assoc,
            Iso.inv_hom_id, Category.id_comp]
          refine ModuleCat.hom_ext ?_
          change (finsuppDualEquivFun k (Fin (m + 1) → G)).toLinearMap ∘ₗ S.g.hom.dualMap =
            T.f.hom ∘ₗ (finsuppDualEquivFun k (Fin m → G)).toLinearMap
          rw [hS_g, hT_f]
          exact finsuppDualEquivFun_comp_dualMap_d k G m)
        (by
          rw [← cancel_mono e₃.inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
            Category.comp_id, ← cancel_epi e₂.inv, ← Category.assoc, ← Category.assoc,
            Iso.inv_hom_id, Category.id_comp]
          refine ModuleCat.hom_ext ?_
          change (finsuppDualEquivFun k (Fin (m + 2) → G)).toLinearMap ∘ₗ S.f.hom.dualMap =
            T.g.hom ∘ₗ (finsuppDualEquivFun k (Fin (m + 1) → G)).toLinearMap
          rw [hS_f, hT_g]
          exact finsuppDualEquivFun_comp_dualMap_d k G (m + 1))
    let eC : groupCohomology (Rep.trivial k G k) (m + 1) ≅ T.homology :=
      D.homologyIsoSc' m (m + 1) (m + 2) (by simp) (by simp)
    let eH : groupHomology (Rep.trivial k G k) (m + 1) ≅ S.homology :=
      C.homologyIsoSc' (m + 2) (m + 1) m hprev hnext
    exact eC ≪≫ ShortComplex.homologyMapIso hTS ≪≫ dualShortComplexHomologyIso k S ≪≫
      eH.toLinearEquiv.dualMap.toModuleIso

private theorem subsingleton_dual_iff {V : Type u} [AddCommGroup V] [Module k V] :
    Subsingleton (Module.Dual k V) ↔ Subsingleton V := by
  constructor
  · intro h
    refine subsingleton_of_forall_eq 0 fun v ↦ ?_
    let b := Module.Basis.ofVectorSpace k V
    apply b.repr.injective
    ext i
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have h0 : b.coord i = 0 := Subsingleton.elim _ _
    exact LinearMap.congr_fun h0 v
  · intro _
    exact subsingleton_of_forall_eq 0 fun φ ↦ LinearMap.ext fun v ↦ by
      rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]

/-- Over a field `k`, `Hⁿ(G, k)` vanishes if and only if `Hₙ(G, k)` vanishes. -/
theorem subsingleton_groupCohomology_trivial_iff (n : ℕ) :
    Subsingleton (groupCohomology (Rep.trivial k G k) n) ↔
      Subsingleton (groupHomology (Rep.trivial k G k) n) := by
  have e := (groupCohomologyIsoDualGroupHomology k G n).toLinearEquiv.toEquiv
  exact e.subsingleton_congr.trans (subsingleton_dual_iff k)

end FieldDuality

section TrivialHomologyAndExtension

variable {k E Q T : Type u} [CommRing k] [Group E] [Group Q] [Group T]

/-- Canonical representation morphism `Rep.trivial k E M ⟶ Rep.res φ (Rep.trivial k Q M)`
with underlying identity map on `M`. -/
def trivialToRes (φ : E →* Q) (M : Type u) [AddCommGroup M] [Module k M] :
    Rep.trivial k E M ⟶ Rep.res φ (Rep.trivial k Q M) :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩

/-- Defining expression for `groupHomology.trivialToRes`. -/
theorem trivialToRes_def (φ : E →* Q) (M : Type u) [AddCommGroup M] [Module k M] :
    trivialToRes (k := k) φ M = Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ := (rfl)

@[simp, grind =]
theorem trivialToRes_hom_apply (φ : E →* Q) (M : Type u) [AddCommGroup M] [Module k M] (m : M) :
    (trivialToRes (k := k) φ M).hom m = m := (rfl)

/-- Canonical representation morphism `Rep.res φ (Rep.trivial k Q M) ⟶ Rep.trivial k E M`
with underlying identity map on `M`. -/
def resTrivialTo (φ : E →* Q) (M : Type u) [AddCommGroup M] [Module k M] :
    Rep.res φ (Rep.trivial k Q M) ⟶ Rep.trivial k E M :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩

/-- Defining expression for `groupHomology.resTrivialTo`. -/
theorem resTrivialTo_def (φ : E →* Q) (M : Type u) [AddCommGroup M] [Module k M] :
    resTrivialTo (k := k) φ M = Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ := (rfl)

@[simp, grind =]
theorem resTrivialTo_hom_apply (φ : E →* Q) (M : Type u) [AddCommGroup M] [Module k M] (m : M) :
    (resTrivialTo (k := k) φ M).hom m = m := (rfl)

end TrivialHomologyAndExtension

section TrivialHomologyPredicate

/-- A group `G` has *trivial `k`-homology* if its positive-degree group homology with trivial
coefficients `k` vanishes in every degree `n ≥ 1`. -/
def HasTrivialHomology (k : Type u) [CommRing k] (G : Type u) [Group G] : Prop :=
  ∀ n : ℕ, Subsingleton (groupHomology (Rep.trivial k G k) (n + 1))

/-- Defining expression for `groupHomology.HasTrivialHomology`. -/
theorem hasTrivialHomology_def (k : Type u) [CommRing k] (G : Type u) [Group G] :
    HasTrivialHomology k G ↔
      ∀ n : ℕ, Subsingleton (groupHomology (Rep.trivial k G k) (n + 1)) := Iff.rfl

/-- `G` has trivial `k`-homology iff `Hₙ(G, k)` is subsingleton for all `n ≥ 1`. -/
@[simp, grind =]
theorem hasTrivialHomology_iff (k : Type u) [CommRing k] (G : Type u) [Group G] :
    HasTrivialHomology k G ↔
      ∀ n : ℕ, 1 ≤ n → Subsingleton (groupHomology (Rep.trivial k G k) n) :=
  ⟨fun h n hn ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact h m,
   fun h m ↦ h (m + 1) (Nat.succ_le_succ (Nat.zero_le m))⟩

/-- `G` has trivial `k`-homology iff `Hₙ₊₁(G, k)` is categorical zero for all `n : ℕ`. -/
theorem hasTrivialHomology_iff_isZero (k : Type u) [CommRing k] (G : Type u) [Group G] :
    HasTrivialHomology k G ↔
      ∀ n : ℕ, IsZero (groupHomology (Rep.trivial k G k) (n + 1)) :=
  forall_congr' fun _ ↦ ModuleCat.isZero_iff_subsingleton.symm

/-- Trivial `k`-homology is invariant under group isomorphism. -/
theorem hasTrivialHomology_congr (k : Type u) [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : HasTrivialHomology k G₁ ↔ HasTrivialHomology k G₂ := by
  refine forall_congr' fun n ↦ ?_
  let iso : groupHomology (Rep.trivial k G₁ k) (n + 1) ≅
      groupHomology (Rep.trivial k G₂ k) (n + 1) :=
    mapIso e (LinearEquiv.refl k k) (fun _ ↦ rfl) (n + 1)
  exact iso.toLinearEquiv.toEquiv.subsingleton_congr

/-- Over a field `k`, `G` has trivial `k`-homology iff its positive-degree `k`-cohomology
vanishes. -/
theorem hasTrivialHomology_iff_cohomology (k : Type u) [Field k] (G : Type u) [Group G] :
    HasTrivialHomology k G ↔
      ∀ n : ℕ, Subsingleton (groupCohomology (Rep.trivial k G k) (n + 1)) :=
  forall_congr' fun n ↦ (subsingleton_groupCohomology_trivial_iff k G (n + 1)).symm

end TrivialHomologyPredicate

section ExtensionHomology

variable {k E Q T : Type u} [CommRing k] [Group E] [Group Q] [Group T]

private def quotientToCoinvariantsTrivialIso (N : Subgroup E) [N.Normal] (M : Type u)
    [AddCommGroup M] [Module k M] :
    (Rep.trivial k E M).quotientToCoinvariants N ≅ Rep.trivial k (E ⧸ N) M := by
  have hker : Coinvariants.ker ((Rep.trivial k E M).ρ.comp N.subtype) = ⊥ :=
    Submodule.span_eq_bot.2 <| by
      rintro _ ⟨⟨x, m⟩, rfl⟩
      simp
  let e : Coinvariants ((Rep.trivial k E M).ρ.comp N.subtype) ≃ₗ[k] M :=
    (Submodule.quotEquivOfEq _ _ hker).trans (Submodule.quotEquivOfEqBot ⊥ rfl)
  refine Rep.mkIso <| Representation.Equiv.mk e fun q ↦
    QuotientGroup.induction_on q fun g ↦ LinearMap.ext fun y ↦ ?_
  obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective _ y
  rfl

private theorem toCoinvariantsMkQ_comp_quotientToCoinvariantsTrivialIso (N : Subgroup E) [N.Normal]
    (M : Type u) [AddCommGroup M] [Module k M] :
    let ψ : Rep.trivial k E M ⟶
        Rep.res (QuotientGroup.mk' N) ((Rep.trivial k E M).quotientToCoinvariants N) :=
      Rep.toCoinvariantsMkQ (Rep.trivial k E M) N
    (ψ ≫ (Rep.resFunctor (QuotientGroup.mk' N)).map
        (quotientToCoinvariantsTrivialIso (k := k) N M).hom).hom.toLinearMap =
      (trivialToRes (k := k) (QuotientGroup.mk' N) M).hom.toLinearMap := by
  ext m
  rfl

/-- **Extension homology isomorphism (normal subgroup form)**: if `N ◁ E` has trivial homology
with trivial coefficients `M` in all positive degrees, then `QuotientGroup.mk' N : E →* E ⧸ N`
induces an isomorphism `Hₙ(E, M) ⟶ Hₙ(E ⧸ N, M)` in every degree `n : ℕ`. -/
theorem isIso_map_quotientGroupMk'_of_subsingleton (N : Subgroup E) [N.Normal]
    (M : Type u) [AddCommGroup M] [Module k M]
    (hN : ∀ i : ℕ, Subsingleton (groupHomology (Rep.trivial k N M) (i + 1))) (n : ℕ) :
    IsIso (map (QuotientGroup.mk' N) (trivialToRes (k := k) (QuotientGroup.mk' N) M) n) := by
  have hN_res : ∀ i : ℕ, IsZero (groupHomology (Rep.res N.subtype (Rep.trivial k E M)) (i + 1)) :=
    fun i ↦ by
      have := hN i
      have e : groupHomology (Rep.res N.subtype (Rep.trivial k E M)) (i + 1) ≅
          groupHomology (Rep.trivial k N M) (i + 1) :=
        mapIso (MulEquiv.refl N) (LinearEquiv.refl k M) (fun _ ↦ rfl) (i + 1)
      exact (ModuleCat.isZero_of_subsingleton _).of_iso e
  have : IsIso (coinf (Rep.trivial k E M) N n) := isIso_coinf_all (Rep.trivial k E M) hN_res n
  let isoQ : groupHomology ((Rep.trivial k E M).quotientToCoinvariants N) n ≅
      groupHomology (Rep.trivial k (E ⧸ N) M) n :=
    (functor k (E ⧸ N) n).mapIso (quotientToCoinvariantsTrivialIso (k := k) N M)
  have : IsIso isoQ.hom := isoQ.isIso_hom
  have hfac : map (QuotientGroup.mk' N) (trivialToRes (k := k) (QuotientGroup.mk' N) M) n =
      coinf (Rep.trivial k E M) N n ≫ isoQ.hom := by
    rw [coinf_def]
    let ψ : Rep.trivial k E M ⟶
        Rep.res (QuotientGroup.mk' N) ((Rep.trivial k E M).quotientToCoinvariants N) :=
      Rep.toCoinvariantsMkQ (Rep.trivial k E M) N
    let φ : (Rep.trivial k E M).quotientToCoinvariants N ⟶
        Rep.res (MonoidHom.id (E ⧸ N)) (Rep.trivial k (E ⧸ N) M) :=
      (quotientToCoinvariantsTrivialIso (k := k) N M).hom
    have hcomp := map_comp (QuotientGroup.mk' N) (MonoidHom.id (E ⧸ N)) ψ φ n
    change map (QuotientGroup.mk' N) (trivialToRes (k := k) (QuotientGroup.mk' N) M) n =
      map (QuotientGroup.mk' N) ψ n ≫ map (MonoidHom.id (E ⧸ N)) φ n
    rw [← hcomp]
    exact map_congr rfl (toCoinvariantsMkQ_comp_quotientToCoinvariantsTrivialIso N M).symm n
  rw [hfac]
  exact IsIso.comp_isIso

/-- **Extension homology isomorphism (surjective homomorphism form)**: if `π : E →* Q` is
surjective and `π.ker` has trivial homology with trivial coefficients `M` in all positive degrees,
then `π` induces an isomorphism `Hₙ(E, M) ⟶ Hₙ(Q, M)` in every degree `n : ℕ`. -/
theorem isIso_map_of_surjective {π : E →* Q} (hπ : Function.Surjective π)
    (M : Type u) [AddCommGroup M] [Module k M]
    (hker : ∀ i : ℕ, Subsingleton (groupHomology (Rep.trivial k π.ker M) (i + 1))) (n : ℕ) :
    IsIso (map π (trivialToRes (k := k) π M) n) := by
  let e : E ⧸ π.ker ≃* Q := QuotientGroup.quotientKerEquivOfSurjective π hπ
  have hcomp : e.toMonoidHom.comp (QuotientGroup.mk' π.ker) = π := by
    ext g; rfl
  let isoE : groupHomology (Rep.trivial k (E ⧸ π.ker) M) n ≅
      groupHomology (Rep.trivial k Q M) n :=
    mapIso e (LinearEquiv.refl k M) (fun _ ↦ rfl) n
  have : IsIso isoE.hom := isoE.isIso_hom
  have : IsIso (map (QuotientGroup.mk' π.ker)
      (trivialToRes (k := k) (QuotientGroup.mk' π.ker) M) n) :=
    isIso_map_quotientGroupMk'_of_subsingleton π.ker M hker n
  have hfac : map π (trivialToRes (k := k) π M) n =
      map (QuotientGroup.mk' π.ker) (trivialToRes (k := k) (QuotientGroup.mk' π.ker) M) n ≫
        isoE.hom := by
    have hcomp' := map_comp (QuotientGroup.mk' π.ker) e.toMonoidHom
      (trivialToRes (k := k) (QuotientGroup.mk' π.ker) M)
      (trivialToRes (k := k) e.toMonoidHom M) n
    have hisoE : isoE.hom = map e.toMonoidHom (trivialToRes (k := k) e.toMonoidHom M) n :=
      map_congr rfl rfl n
    rw [hisoE, ← hcomp']
    exact map_congr hcomp.symm rfl n
  rw [hfac]
  exact IsIso.comp_isIso

/-- **Extension homology isomorphism (short exact sequence form)**: for any group extension
`1 → T → E → Q → 1` (`ι` injective, `π` surjective, `ι.range = π.ker`), if `T` has trivial
homology with trivial coefficients `M` in all positive degrees, then `π : E →* Q` induces an
isomorphism `Hₙ(E, M) ⟶ Hₙ(Q, M)` in every degree `n : ℕ`. -/
theorem isIso_map_of_extension {ι : T →* E} {π : E →* Q}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : ι.range = π.ker)
    (M : Type u) [AddCommGroup M] [Module k M]
    (hT : ∀ i : ℕ, Subsingleton (groupHomology (Rep.trivial k T M) (i + 1))) (n : ℕ) :
    IsIso (map π (trivialToRes (k := k) π M) n) := by
  let e : T ≃* π.ker := (MonoidHom.ofInjective hι).trans (MulEquiv.subgroupCongr hex)
  refine isIso_map_of_surjective hπ M (fun i ↦ ?_) n
  have := hT i
  let isoT : groupHomology (Rep.trivial k T M) (i + 1) ≅
      groupHomology (Rep.trivial k π.ker M) (i + 1) :=
    mapIso e (LinearEquiv.refl k M) (fun _ ↦ rfl) (i + 1)
  exact isoT.toLinearEquiv.toEquiv.symm.subsingleton

namespace HasTrivialHomology

/-- If `N ◁ E` has trivial `k`-homology, then `QuotientGroup.mk' N : E →* E ⧸ N` induces an
isomorphism on `Hₙ(-, k)` for every `n : ℕ`. -/
theorem isIso_map_quotientGroupMk' {N : Subgroup E} [N.Normal] (hN : HasTrivialHomology k N)
    (n : ℕ) :
    IsIso (map (QuotientGroup.mk' N) (trivialToRes (k := k) (QuotientGroup.mk' N) k) n) :=
  isIso_map_quotientGroupMk'_of_subsingleton N k hN n

/-- If `π : E →* Q` is surjective and `π.ker` has trivial `k`-homology, then `π` induces an
isomorphism on `Hₙ(-, k)` for every `n : ℕ`. -/
theorem isIso_map_of_surjective {π : E →* Q} (hπ : Function.Surjective π)
    (hker : HasTrivialHomology k π.ker) (n : ℕ) :
    IsIso (map π (trivialToRes (k := k) π k) n) :=
  groupHomology.isIso_map_of_surjective hπ k hker n

/-- If `1 → T → E → Q → 1` is an exact sequence of groups and `T` has trivial `k`-homology, then
`π : E →* Q` induces an isomorphism on `Hₙ(-, k)` for every `n : ℕ`. -/
theorem isIso_map_of_extension {ι : T →* E} {π : E →* Q}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : ι.range = π.ker)
    (hT : HasTrivialHomology k T) (n : ℕ) :
    IsIso (map π (trivialToRes (k := k) π k) n) :=
  groupHomology.isIso_map_of_extension hι hπ hex k hT n

/-- **Extension closure of trivial homology (normal subgroup form)**: if `N ◁ E` and both `N` and
`E ⧸ N` have trivial `k`-homology, then `E` has trivial `k`-homology. -/
theorem of_normal {N : Subgroup E} [N.Normal]
    (hN : HasTrivialHomology k N) (hQ : HasTrivialHomology k (E ⧸ N)) :
    HasTrivialHomology k E := fun n ↦ by
  have := hN.isIso_map_quotientGroupMk' (n + 1)
  have := hQ n
  exact (asIso (map (QuotientGroup.mk' N)
    (trivialToRes (k := k) (QuotientGroup.mk' N) k) (n + 1))).toLinearEquiv.toEquiv.subsingleton

/-- **Extension closure of trivial homology**: any extension `1 → T → E → Q → 1` of two groups
having trivial `k`-homology again has trivial `k`-homology. -/
theorem of_extension {ι : T →* E} {π : E →* Q}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : ι.range = π.ker)
    (hT : HasTrivialHomology k T) (hQ : HasTrivialHomology k Q) :
    HasTrivialHomology k E := fun n ↦ by
  have := hT.isIso_map_of_extension hι hπ hex (n + 1)
  have := hQ n
  exact (asIso (map π (trivialToRes (k := k) π k) (n + 1))).toLinearEquiv.toEquiv.subsingleton

end HasTrivialHomology

section FiniteCoprime

/-- A finite group whose order is a unit in `k` has trivial `k`-homology. -/
theorem hasTrivialHomology_of_isUnit_natCard [Finite T] (h : IsUnit (Nat.card T : k)) :
    HasTrivialHomology k T :=
  fun n ↦ subsingleton_of_isUnit_natCard (Rep.trivial k T k) h n

/-- A finite group of order coprime to `p` has trivial mod `p` homology. -/
theorem hasTrivialHomology_zmod_of_coprime {G : Type} [Group G] [Finite G] {p : ℕ}
    (h : Nat.Coprime (Nat.card G) p) :
    HasTrivialHomology (ZMod p) G :=
  hasTrivialHomology_of_isUnit_natCard ((ZMod.isUnit_iff_coprime (Nat.card G) p).2 h)

/-- For prime `p`, a finite group whose order is not divisible by `p` has trivial mod `p`
homology. -/
theorem hasTrivialHomology_zmod_of_not_dvd {G : Type} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (h : ¬ p ∣ Nat.card G) :
    HasTrivialHomology (ZMod p) G :=
  hasTrivialHomology_zmod_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd ‹Fact p.Prime›.out).2 h).symm

/-- If `N ◁ E` is finite of order coprime to `p`, then `QuotientGroup.mk' N : E →* E ⧸ N` induces
an isomorphism on mod `p` homology in every degree `n : ℕ`. -/
theorem isIso_map_quotientGroupMk'_zmod_of_coprime {G : Type} [Group G]
    (N : Subgroup G) [N.Normal] [Finite N] {p : ℕ} (h : Nat.Coprime (Nat.card N) p) (n : ℕ) :
    IsIso (map (QuotientGroup.mk' N)
      (trivialToRes (k := ZMod p) (QuotientGroup.mk' N) (ZMod p)) n) :=
  (hasTrivialHomology_zmod_of_coprime h).isIso_map_quotientGroupMk' n

end FiniteCoprime

end ExtensionHomology

end groupHomology

namespace groupCohomology

section ExtensionCohomology

variable {k E Q T : Type u} [CommRing k] [Group E] [Group Q] [Group T]

private def trivialIsoQuotientToInvariants (N : Subgroup E) [N.Normal] (M : Type u)
    [AddCommGroup M] [Module k M] :
    Rep.trivial k (E ⧸ N) M ≅ (Rep.trivial k E M).quotientToInvariants N :=
  Rep.mkIso <| Representation.Equiv.mk
    (LinearEquiv.ofTop _ (Representation.invariants_eq_top _)).symm fun q ↦
      QuotientGroup.induction_on q fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl

private theorem isIso_map_quotientGroupMk'_zero (N : Subgroup E) [N.Normal]
    (M : Type u) [AddCommGroup M] [Module k M] :
    IsIso (map (QuotientGroup.mk' N) (groupHomology.resTrivialTo (k := k) (QuotientGroup.mk' N) M)
      0) := by
  have hcomm : map (QuotientGroup.mk' N)
        (groupHomology.resTrivialTo (k := k) (QuotientGroup.mk' N) M) 0 ≫
      (H0IsoOfIsTrivial (Rep.trivial k E M)).hom =
      (H0IsoOfIsTrivial (Rep.trivial k (E ⧸ N) M)).hom := by
    rw [H0IsoOfIsTrivial_hom, H0IsoOfIsTrivial_hom]
    have h := map_H0Iso_hom_f (QuotientGroup.mk' N)
      (groupHomology.resTrivialTo (k := k) (QuotientGroup.mk' N) M)
    exact h.trans (ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl)
  have hfac : map (QuotientGroup.mk' N)
      (groupHomology.resTrivialTo (k := k) (QuotientGroup.mk' N) M) 0 =
      (H0IsoOfIsTrivial (Rep.trivial k (E ⧸ N) M)).hom ≫
        (H0IsoOfIsTrivial (Rep.trivial k E M)).inv :=
    (Iso.eq_comp_inv _).2 hcomm
  rw [hfac]
  exact IsIso.comp_isIso

/-- **Extension cohomology isomorphism (normal subgroup form)**: if `N ◁ E` has trivial cohomology
with trivial coefficients `M` in all positive degrees, then `QuotientGroup.mk' N : E →* E ⧸ N`
induces an isomorphism `Hⁿ(E ⧸ N, M) ⟶ Hⁿ(E, M)` in every degree `n : ℕ`. -/
theorem isIso_map_quotientGroupMk'_of_subsingleton (N : Subgroup E) [N.Normal]
    (M : Type u) [AddCommGroup M] [Module k M]
    (hN : ∀ i : ℕ, Subsingleton (groupCohomology (Rep.trivial k N M) (i + 1))) (n : ℕ) :
    IsIso (map (QuotientGroup.mk' N) (groupHomology.resTrivialTo (k := k) (QuotientGroup.mk' N) M)
      n) := by
  cases n with
  | zero => exact isIso_map_quotientGroupMk'_zero N M
  | succ m =>
    have hN_res : ∀ i ≤ m,
        IsZero (groupCohomology (Rep.res N.subtype (Rep.trivial k E M)) (i + 1)) := fun i _ ↦ by
      have := hN i
      have e : groupCohomology (Rep.res N.subtype (Rep.trivial k E M)) (i + 1) ≅
          groupCohomology (Rep.trivial k N M) (i + 1) :=
        mapIso (MulEquiv.refl N) (LinearEquiv.refl k M) (fun _ ↦ rfl) (i + 1)
      exact (ModuleCat.isZero_of_subsingleton _).of_iso e
    have : IsIso (HInfRes (Rep.trivial k E M) N (m + 1)).f :=
      TauCeti.groupCohomology.isIso_HInfRes_f (Rep.trivial k E M) m hN_res
    let isoQ : groupCohomology (Rep.trivial k (E ⧸ N) M) (m + 1) ≅
        groupCohomology ((Rep.trivial k E M).quotientToInvariants N) (m + 1) :=
      (functor k (E ⧸ N) (m + 1)).mapIso (trivialIsoQuotientToInvariants (k := k) N M)
    have : IsIso isoQ.hom := isoQ.isIso_hom
    let φ₁ : Rep.res (MonoidHom.id (E ⧸ N)) (Rep.trivial k (E ⧸ N) M) ⟶
        (Rep.trivial k E M).quotientToInvariants N :=
      (trivialIsoQuotientToInvariants (k := k) N M).hom
    let φ₂ : Rep.res (QuotientGroup.mk' N) ((Rep.trivial k E M).quotientToInvariants N) ⟶
        Rep.trivial k E M :=
      Rep.ofHom ((Rep.trivial k E M).ρ.quotientToInvariants_lift N)
    have hcomp := map_comp (MonoidHom.id (E ⧸ N)) (QuotientGroup.mk' N) φ₁ φ₂ (m + 1)
    have hfac : map (QuotientGroup.mk' N)
        (groupHomology.resTrivialTo (k := k) (QuotientGroup.mk' N) M) (m + 1) =
        isoQ.hom ≫ (HInfRes (Rep.trivial k E M) N (m + 1)).f := by
      change map (QuotientGroup.mk' N)
          (groupHomology.resTrivialTo (k := k) (QuotientGroup.mk' N) M) (m + 1) =
        map (MonoidHom.id (E ⧸ N)) φ₁ (m + 1) ≫ map (QuotientGroup.mk' N) φ₂ (m + 1)
      rw [← hcomp]
      exact map_congr rfl (LinearMap.ext fun _ ↦ rfl) (m + 1)
    rw [hfac]
    exact IsIso.comp_isIso

/-- **Extension cohomology isomorphism (short exact sequence form)**: for any exact sequence
`1 → T → E → Q → 1`, if `T` has trivial cohomology with trivial coefficients `M` in all positive
degrees, then `π : E →* Q` induces an isomorphism `Hⁿ(Q, M) ⟶ Hⁿ(E, M)` in every degree `n`. -/
theorem isIso_map_of_extension {ι : T →* E} {π : E →* Q}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : ι.range = π.ker)
    (M : Type u) [AddCommGroup M] [Module k M]
    (hT : ∀ i : ℕ, Subsingleton (groupCohomology (Rep.trivial k T M) (i + 1))) (n : ℕ) :
    IsIso (map π (groupHomology.resTrivialTo (k := k) π M) n) := by
  let eK : T ≃* π.ker := (MonoidHom.ofInjective hι).trans (MulEquiv.subgroupCongr hex)
  have hker : ∀ i : ℕ, Subsingleton (groupCohomology (Rep.trivial k π.ker M) (i + 1)) := fun i ↦ by
    have := hT i
    let isoT : groupCohomology (Rep.trivial k T M) (i + 1) ≅
        groupCohomology (Rep.trivial k π.ker M) (i + 1) :=
      mapIso eK (LinearEquiv.refl k M) (fun _ ↦ rfl) (i + 1)
    exact isoT.toLinearEquiv.toEquiv.symm.subsingleton
  let eQ : E ⧸ π.ker ≃* Q := QuotientGroup.quotientKerEquivOfSurjective π hπ
  have hcomp : eQ.toMonoidHom.comp (QuotientGroup.mk' π.ker) = π := by ext g; rfl
  let isoQ : groupCohomology (Rep.trivial k Q M) n ≅
      groupCohomology (Rep.trivial k (E ⧸ π.ker) M) n :=
    mapIso eQ.symm (LinearEquiv.refl k M) (fun _ ↦ rfl) n
  have : IsIso isoQ.hom := isoQ.isIso_hom
  have : IsIso (map (QuotientGroup.mk' π.ker)
      (groupHomology.resTrivialTo (k := k) (QuotientGroup.mk' π.ker) M) n) :=
    isIso_map_quotientGroupMk'_of_subsingleton π.ker M hker n
  have hfac : map π (groupHomology.resTrivialTo (k := k) π M) n =
      isoQ.hom ≫ map (QuotientGroup.mk' π.ker)
        (groupHomology.resTrivialTo (k := k) (QuotientGroup.mk' π.ker) M) n := by
    have hcomp' := map_comp eQ.toMonoidHom (QuotientGroup.mk' π.ker)
      (groupHomology.resTrivialTo (k := k) eQ.toMonoidHom M)
      (groupHomology.resTrivialTo (k := k) (QuotientGroup.mk' π.ker) M) n
    have hisoQ : isoQ.hom = map eQ.toMonoidHom
        (groupHomology.resTrivialTo (k := k) eQ.toMonoidHom M) n :=
      map_congr rfl (LinearMap.ext fun _ ↦ rfl) n
    rw [hisoQ, ← hcomp']
    exact map_congr hcomp.symm (LinearMap.ext fun _ ↦ rfl) n
  rw [hfac]
  exact IsIso.comp_isIso

end ExtensionCohomology

/-- Over a field `k` (in particular `ZMod p` for prime `p`), if `1 → T → E → Q → 1` is exact and
`T` has trivial `k`-homology, then `π : E →* Q` induces an isomorphism on `Hⁿ(-, k)` in every
degree `n : ℕ`. -/
theorem isIso_map_of_extension_of_hasTrivialHomology {k E Q T : Type u} [Field k]
    [Group E] [Group Q] [Group T] {ι : T →* E} {π : E →* Q}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : ι.range = π.ker)
    (hT : groupHomology.HasTrivialHomology k T) (n : ℕ) :
    IsIso (map π (groupHomology.resTrivialTo (k := k) π k) n) :=
  isIso_map_of_extension hι hπ hex k ((groupHomology.hasTrivialHomology_iff_cohomology k T).1 hT) n

end groupCohomology

namespace TateCohomology

/-- Over a field `k`, if `1 → T → E → Q → 1` is an exact sequence of finite groups and `T` has
trivial `k`-homology, then positive-degree Tate change-of-group along `π : E →* Q` is an
isomorphism for every `n ≠ 0`. -/
theorem isIso_posMap_of_extension_of_hasTrivialHomology {k E Q T : Type u} [Field k]
    [Group E] [Group Q] [Group T] [Fintype E] [Fintype Q]
    {ι : T →* E} {π : E →* Q} (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : ι.range = π.ker) (hT : groupHomology.HasTrivialHomology k T) (n : ℕ) [NeZero n] :
    IsIso (TauCeti.TateCohomology.posMap π (groupHomology.resTrivialTo (k := k) π k) n) := by
  have hf : IsIso (groupCohomology.map π (groupHomology.resTrivialTo (k := k) π k) n) :=
    groupCohomology.isIso_map_of_extension_of_hasTrivialHomology hι hπ hex hT n
  let e : tateCohomology (Rep.trivial k Q k) n ≅ tateCohomology (Rep.trivial k E k) n :=
    (isoGroupCohomology n).app (Rep.trivial k Q k) ≪≫ @asIso _ _ _ _ _ hf ≪≫
      ((isoGroupCohomology n).app (Rep.trivial k E k)).symm
  have h : TauCeti.TateCohomology.posMap π (groupHomology.resTrivialTo (k := k) π k) n = e.hom := by
    rw [TauCeti.TateCohomology.posMap_def]; rfl
  rw [h]
  exact e.isIso_hom

section FiniteExtension

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable {k E : Type u} [CommRing k] [Group E] [Fintype E]

/-- In every positive degree `n ≠ 0`, Tate inflation `Ĥⁿ(E ⧸ N, M^N) ⟶ Ĥⁿ(E, M)` is an
isomorphism whenever `Hⁱ(N, Res_N M) = 0` for all `i ≥ 1`. -/
theorem isIso_infl_of_subsingleton (N : Subgroup E) [N.Normal] (M : Rep.{u} k E)
    (hN : ∀ i : ℕ, Subsingleton (groupCohomology (Rep.res N.subtype M) (i + 1)))
    (n : ℕ) [NeZero n] :
    IsIso (TauCeti.TateCohomology.infl N M n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  have hN0 : ∀ i ≤ m, IsZero (groupCohomology (Rep.res N.subtype M) (i + 1)) := fun i _ ↦ by
    have := hN i; exact ModuleCat.isZero_of_subsingleton _
  have : IsIso ((groupCohomology.infNatTrans k N (m + 1)).app M) :=
    TauCeti.groupCohomology.isIso_HInfRes_f M m hN0
  rw [TauCeti.TateCohomology.infl_def]
  exact IsIso.comp_isIso

private theorem norm_trivial_apply (G : Type u) [Group G] [Fintype G]
    (M : Type u) [AddCommGroup M] [Module k M] (m : M) :
    (Representation.trivial k G M).norm m = Nat.card G • m := by
  simp [Representation.norm, Nat.card_eq_fintype_card]

private def tateCohomologyIsoQuotientOfBijectiveNsmul (N : Subgroup E) [N.Normal]
    (M : Type u) [AddCommGroup M] [Module k M]
    (hbij : Function.Bijective fun m : M ↦ Nat.card N • m) (n : ℤ) :
    tateCohomology (Rep.trivial k E M) n ≅ tateCohomology (Rep.trivial k (E ⧸ N) M) n := by
  match n with
  | Int.ofNat 0 =>
    have hcard : Nat.card E = Nat.card (E ⧸ N) * Nat.card N :=
      N.card_eq_card_quotient_mul_card_subgroup
    have hrange : LinearMap.range (Rep.trivial k E M).ρ.norm =
        LinearMap.range (Rep.trivial k (E ⧸ N) M).ρ.norm := by
      ext m
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨Nat.card N • x, ?_⟩
        change (Representation.trivial k (E ⧸ N) M).norm (Nat.card N • x) =
          (Representation.trivial k E M).norm x
        rw [norm_trivial_apply, norm_trivial_apply, hcard, mul_smul]
      · rintro ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := hbij.2 x
        refine ⟨y, ?_⟩
        change (Representation.trivial k E M).norm y = (Representation.trivial k (E ⧸ N) M).norm x
        rw [norm_trivial_apply, norm_trivial_apply, hcard, mul_smul]
        exact congrArg (Nat.card (E ⧸ N) • ·) hy
    let eE := (TauCeti.TateCohomology.H0IsoNormQuotient (Rep.trivial k E M)).toLinearEquiv
    let eQ := (TauCeti.TateCohomology.H0IsoNormQuotient (Rep.trivial k (E ⧸ N) M)).toLinearEquiv
    let eInv : (Rep.trivial k E M).ρ.invariants ≃ₗ[k] (Rep.trivial k (E ⧸ N) M).ρ.invariants :=
      (LinearEquiv.ofTop _ (Representation.invariants_eq_top _)).trans
        (LinearEquiv.ofTop _ (Representation.invariants_eq_top _)).symm
    have hsub : Submodule.map eInv.toLinearMap
        ((LinearMap.range (Rep.trivial k E M).ρ.norm).submoduleOf _) =
        (LinearMap.range (Rep.trivial k (E ⧸ N) M).ρ.norm).submoduleOf _ := by
      ext ⟨m, hm⟩
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨⟨x, hx⟩, hxmem, hxm⟩
        have hx' : x = m := congrArg Subtype.val hxm
        have hmem : x ∈ LinearMap.range (Rep.trivial k E M).ρ.norm := hxmem
        rw [hx', hrange] at hmem
        exact hmem
      · intro hm'
        have hmem : m ∈ LinearMap.range (Rep.trivial k (E ⧸ N) M).ρ.norm := hm'
        rw [← hrange] at hmem
        refine ⟨⟨m, fun _ ↦ rfl⟩, hmem, rfl⟩
    exact (eE.trans ((Submodule.Quotient.equiv _ _ eInv hsub).trans eQ.symm)).toModuleIso
  | Int.ofNat (m + 1) =>
    have hN_sub : ∀ i : ℕ, Subsingleton (groupCohomology (Rep.trivial k N M) (i + 1)) :=
      fun i ↦ groupCohomology.subsingleton_of_bijective_nsmul (Rep.trivial k N M) hbij i
    have hIso : IsIso (groupCohomology.map (QuotientGroup.mk' N)
        (groupHomology.resTrivialTo (k := k) (QuotientGroup.mk' N) M) (m + 1)) :=
      groupCohomology.isIso_map_quotientGroupMk'_of_subsingleton N M hN_sub (m + 1)
    exact (isoGroupCohomology (m + 1)).app (Rep.trivial k E M) ≪≫
      (@asIso _ _ _ _ _ hIso).symm ≪≫
      ((isoGroupCohomology (m + 1)).app (Rep.trivial k (E ⧸ N) M)).symm
  | Int.negSucc 0 =>
    have hcard : Nat.card E = Nat.card (E ⧸ N) * Nat.card N :=
      N.card_eq_card_quotient_mul_card_subgroup
    have hker : LinearMap.ker (Rep.trivial k E M).ρ.norm =
        LinearMap.ker (Rep.trivial k (E ⧸ N) M).ρ.norm := by
      ext m
      change (Representation.trivial k E M).norm m = 0 ↔
        (Representation.trivial k (E ⧸ N) M).norm m = 0
      rw [norm_trivial_apply, norm_trivial_apply, hcard, mul_comm (Nat.card (E ⧸ N)), mul_smul]
      exact ⟨fun h ↦ hbij.1 (by simpa only [smul_zero] using h),
        fun h ↦ by rw [h, smul_zero]⟩
    have hckE : Representation.Coinvariants.ker (Rep.trivial k E M).ρ = ⊥ :=
      Submodule.span_eq_bot.2 <| by rintro _ ⟨⟨_, _⟩, rfl⟩; simp
    have hckQ : Representation.Coinvariants.ker (Rep.trivial k (E ⧸ N) M).ρ = ⊥ :=
      Submodule.span_eq_bot.2 <| by rintro _ ⟨⟨_, _⟩, rfl⟩; simp
    let eE := (TauCeti.TateCohomology.HNegOneIsoNormKernelQuotient
      (Rep.trivial k E M)).toLinearEquiv
    let eQ := (TauCeti.TateCohomology.HNegOneIsoNormKernelQuotient
      (Rep.trivial k (E ⧸ N) M)).toLinearEquiv
    let eK : LinearMap.ker (Rep.trivial k E M).ρ.norm ≃ₗ[k]
        LinearMap.ker (Rep.trivial k (E ⧸ N) M).ρ.norm := LinearEquiv.ofEq _ _ hker
    have hsub : Submodule.map eK.toLinearMap
        ((Representation.Coinvariants.ker (Rep.trivial k E M).ρ).submoduleOf _) =
        (Representation.Coinvariants.ker (Rep.trivial k (E ⧸ N) M).ρ).submoduleOf _ := by
      rw [hckE, hckQ]
      ext ⟨m, hm⟩
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨⟨x, _⟩, hx0, hxm⟩
        have hx : x = 0 := (Submodule.mem_bot k).1 hx0
        exact (Submodule.mem_bot k).2 ((congrArg Subtype.val hxm).symm.trans hx)
      · intro hm0
        have hm' : m = 0 := (Submodule.mem_bot k).1 hm0
        exact ⟨⟨0, Submodule.zero_mem _⟩, (Submodule.mem_bot k).2 rfl, Subtype.ext hm'.symm⟩
    exact (eE.trans ((Submodule.Quotient.equiv _ _ eK hsub).trans eQ.symm)).toModuleIso
  | Int.negSucc (m + 1) =>
    have hN_sub : ∀ i : ℕ, Subsingleton (groupHomology (Rep.trivial k N M) (i + 1)) :=
      fun i ↦ groupHomology.subsingleton_of_bijective_nsmul (Rep.trivial k N M) hbij i
    have hIso : IsIso (groupHomology.map (QuotientGroup.mk' N)
        (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' N) M) (m + 1)) :=
      groupHomology.isIso_map_quotientGroupMk'_of_subsingleton N M hN_sub (m + 1)
    exact (isoGroupHomology (Int.negSucc (m + 1)) (m + 1) (Int.negSucc_eq (m + 1))).app
        (Rep.trivial k E M) ≪≫
      @asIso _ _ _ _ _ hIso ≪≫
      ((isoGroupHomology (Int.negSucc (m + 1)) (m + 1) (Int.negSucc_eq (m + 1))).app
        (Rep.trivial k (E ⧸ N) M)).symm

/-- **All-degree Tate cohomology isomorphism for coprime-order normal subgroups**: if `N ◁ E`
has order invertible in `k`, then `Ĥⁿ(E, M) ≅ Ĥⁿ(E ⧸ N, M)` for every trivial `k`-module `M`
(in particular `M = k`) and every integer degree `n : ℤ`. -/
def tateCohomologyIsoQuotientOfIsUnitCard (N : Subgroup E) [N.Normal]
    (M : Type u) [AddCommGroup M] [Module k M] (hN : IsUnit (Nat.card N : k)) (n : ℤ) :
    tateCohomology (Rep.trivial k E M) n ≅ tateCohomology (Rep.trivial k (E ⧸ N) M) n :=
  tateCohomologyIsoQuotientOfBijectiveNsmul N M (by
    simpa only [Units.smul_def, IsUnit.unit_spec, Nat.cast_smul_eq_nsmul] using
      (MulAction.bijective hN.unit : Function.Bijective fun m : M ↦ hN.unit • m)) n

/-- **All-degree mod `p` Tate cohomology isomorphism**: if `N ◁ E` has order coprime to `p`,
then `Ĥⁿ(E, ℤ/p) ≅ Ĥⁿ(E ⧸ N, ℤ/p)` for every integer degree `n : ℤ`. -/
def tateCohomologyIsoQuotientZModOfCoprime {G : Type} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] {p : ℕ} (hN : Nat.Coprime (Nat.card N) p) (n : ℤ) :
    tateCohomology (Rep.trivial (ZMod p) G (ZMod p)) n ≅
      tateCohomology (Rep.trivial (ZMod p) (G ⧸ N) (ZMod p)) n :=
  tateCohomologyIsoQuotientOfIsUnitCard N (ZMod p)
    ((ZMod.isUnit_iff_coprime (Nat.card N) p).2 hN) n

section IntegralPrimary

variable {G : Type} [Group G] [Fintype G]

private theorem bijective_nsmul_of_forall_pow_coprime {M : Type*} [AddCommGroup M]
    {a p : ℕ} (hcop : Nat.Coprime a p) (hkill : ∀ x : M, ∃ r : ℕ, a ^ r • x = 0) :
    Function.Bijective fun x : M ↦ p • x := by
  constructor
  · intro x y hxy
    have hsub : p • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hxy
    obtain ⟨r, hr⟩ := hkill (x - y)
    have h0 := (nsmul_eq_zero_iff_of_coprime (hcop.pow_left r)).1 ⟨hr, hsub⟩
    exact sub_eq_zero.1 h0
  · intro y
    obtain ⟨r, hr⟩ := hkill y
    have hcp : Nat.Coprime (a ^ r) p := hcop.pow_left r
    have hbez : ((a ^ r : ℕ) : ℤ) * Nat.gcdA (a ^ r) p + (p : ℤ) * Nat.gcdB (a ^ r) p = 1 := by
      have h := Nat.gcd_eq_gcd_ab (a ^ r) p
      rw [hcp.gcd_eq_one, Nat.cast_one] at h
      exact h.symm
    refine ⟨Nat.gcdB (a ^ r) p • y, ?_⟩
    calc p • (Nat.gcdB (a ^ r) p • y)
        = ((p : ℤ) * Nat.gcdB (a ^ r) p) • y := by rw [← natCast_zsmul, mul_smul]
      _ = (1 - ((a ^ r : ℕ) : ℤ) * Nat.gcdA (a ^ r) p) • y := by
          rw [show (p : ℤ) * Nat.gcdB (a ^ r) p =
            1 - ((a ^ r : ℕ) : ℤ) * Nat.gcdA (a ^ r) p by linarith]
      _ = y - Nat.gcdA (a ^ r) p • (a ^ r • y) := by
          rw [sub_smul, one_smul, mul_comm, mul_smul, natCast_zsmul]
      _ = y := by rw [hr, smul_zero, sub_zero]

private def intToLocAwayRep (H : Type) [Group H] (m : ℕ) :
    Rep.trivial ℤ H ℤ ⟶ Rep.trivial ℤ H (Localization.Away (m : ℤ)) :=
  Rep.ofHom ⟨Algebra.linearMap ℤ (Localization.Away (m : ℤ)), fun _ ↦ rfl⟩

private theorem bijOn_pPowerTorsion_intToLocAway (H : Type) [Group H] [Fintype H]
    {m p : ℕ} [Fact p.Prime] (hm : 0 < m) (hcop : Nat.Coprime m p) (n : ℤ) :
    Set.BijOn ((tateCohomologyFunctor n).map (intToLocAwayRep H m))
      (TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ H ℤ) n))
      (TauCeti.pPowerTorsion p ℤ
        (tateCohomology (Rep.trivial ℤ H (Localization.Away (m : ℤ))) n)) := by
  let f := intToLocAwayRep H m
  have hfinj : Function.Injective f.hom := by
    have hmem : Submonoid.powers (m : ℤ) ≤ nonZeroDivisors ℤ := by
      rintro x ⟨r, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero r (Nat.cast_ne_zero.2 hm.ne'))
    exact IsLocalization.injective (Localization.Away (m : ℤ)) hmem
  have : Mono f := (Rep.mono_iff_injective f).2 hfinj
  have hK : Function.Bijective fun a : (kernel f).V ↦ p • a := by
    have hsub : Subsingleton (kernel f).V := by
      have : Mono (kernel.ι f) := inferInstance
      have h0 : kernel.ι f = 0 := (cancel_mono f).1 (by rw [kernel.condition, Limits.zero_comp])
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      apply (Rep.mono_iff_injective (kernel.ι f)).1 inferInstance
      rw [h0]; rfl
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hC : Function.Bijective fun a : (cokernel f).V ↦ p • a := by
    refine bijective_nsmul_of_forall_pow_coprime hcop fun y ↦ ?_
    obtain ⟨x, rfl⟩ := (Rep.epi_iff_surjective (cokernel.π f)).1 inferInstance y
    obtain ⟨⟨z, ⟨s, ⟨r, rfl⟩⟩⟩, hx⟩ :=
      IsLocalization.surj (Submonoid.powers (m : ℤ)) x
    refine ⟨r, ?_⟩
    have hpow : m ^ r • x = f.hom z := by
      change (m ^ r : ℕ) • (x : Localization.Away (m : ℤ)) =
        algebraMap ℤ (Localization.Away (m : ℤ)) z
      calc (m ^ r : ℕ) • (x : Localization.Away (m : ℤ))
          = ((m ^ r : ℕ) : Localization.Away (m : ℤ)) * x := nsmul_eq_mul _ _
        _ = algebraMap ℤ (Localization.Away (m : ℤ)) ((m : ℤ) ^ r) * x := by
            rw [map_pow, map_natCast, Nat.cast_pow]
        _ = x * algebraMap ℤ (Localization.Away (m : ℤ)) ((m : ℤ) ^ r) := mul_comm _ _
        _ = algebraMap ℤ (Localization.Away (m : ℤ)) z := hx
    rw [← map_nsmul, hpow]
    exact congr($(cokernel.condition f).hom z)
  exact TauCeti.TateCohomology.bijOn_pPowerTorsion_map f hK hC n

private theorem bijective_nsmul_locAway (m : ℕ) :
    Function.Bijective fun a : Localization.Away (m : ℤ) ↦ m • a := by
  have hu : IsUnit (algebraMap ℤ (Localization.Away (m : ℤ)) (m : ℤ)) :=
    IsLocalization.Away.algebraMap_isUnit (m : ℤ)
  have heq : (fun a : Localization.Away (m : ℤ) ↦ m • a) =
      fun a ↦ hu.unit • a := by
    ext a
    rw [Units.smul_def, IsUnit.unit_spec, smul_eq_mul, map_natCast, nsmul_eq_mul]
  rw [heq]
  exact MulAction.bijective hu.unit

/-- **All-degree integral `p`-primary Tate cohomology equivalence**: if `N ◁ G` is a normal
subgroup of a finite group `G` with `Nat.Coprime (Nat.card N) p` (`p` prime), then the `p`-power
torsion of `Ĥⁿ(G, ℤ)` is `ℤ`-linearly equivalent to the `p`-power torsion of `Ĥⁿ(G ⧸ N, ℤ)`
in every integer degree `n : ℤ`. -/
def pPowerTorsionTateCohomologyEquivQuotient (N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.Coprime (Nat.card N) p) (n : ℤ) :
    TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ G ℤ) n) ≃ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ (G ⧸ N) ℤ) n) := by
  let R := Localization.Away (Nat.card N : ℤ)
  let fG := ((tateCohomologyFunctor n).map (intToLocAwayRep G (Nat.card N))).hom
  let fQ := ((tateCohomologyFunctor n).map (intToLocAwayRep (G ⧸ N) (Nat.card N))).hom
  have hbijG := bijOn_pPowerTorsion_intToLocAway G (Nat.card_pos (α := N)) hN n
  have hbijQ := bijOn_pPowerTorsion_intToLocAway (G ⧸ N) (Nat.card_pos (α := N)) hN n
  let eG : TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ G ℤ) n) ≃+
      TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ G R) n) :=
    AddEquiv.ofBijective
      ((LinearMap.restrict fG fun x hx ↦ hbijG.mapsTo hx).toAddMonoidHom)
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ Subtype.ext (hbijG.injOn hx hy (congrArg Subtype.val hxy)),
       fun ⟨y, hy⟩ ↦ by
         obtain ⟨x, hx, hxy⟩ := hbijG.surjOn hy
         exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let eQ : TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ (G ⧸ N) ℤ) n) ≃+
      TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ (G ⧸ N) R) n) :=
    AddEquiv.ofBijective
      ((LinearMap.restrict fQ fun x hx ↦ hbijQ.mapsTo hx).toAddMonoidHom)
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ Subtype.ext (hbijQ.injOn hx hy (congrArg Subtype.val hxy)),
       fun ⟨y, hy⟩ ↦ by
         obtain ⟨x, hx, hxy⟩ := hbijQ.surjOn hy
         exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let eR : tateCohomology (Rep.trivial ℤ G R) n ≅ tateCohomology (Rep.trivial ℤ (G ⧸ N) R) n :=
    tateCohomologyIsoQuotientOfBijectiveNsmul N R (bijective_nsmul_locAway (Nat.card N)) n
  let eRp : TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ G R) n) ≃+
      TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ (G ⧸ N) R) n) :=
    AddEquiv.ofBijective
      ((LinearMap.restrict eR.hom.hom
        fun x hx ↦ TauCeti.mapsTo_pPowerTorsion eR.hom.hom hx).toAddMonoidHom)
      ⟨fun ⟨x, _⟩ ⟨y, _⟩ hxy ↦ Subtype.ext (eR.toLinearEquiv.injective (congrArg Subtype.val hxy)),
       fun ⟨y, hy⟩ ↦ ⟨⟨eR.inv.hom y, TauCeti.mapsTo_pPowerTorsion eR.inv.hom hy⟩,
         Subtype.ext (eR.inv_hom_id_apply y)⟩⟩
  exact (eG.trans (eRp.trans eQ.symm)).toIntLinearEquiv

/-- **All-degree `AddCommGroup.primaryComponent` isomorphism for integral Tate cohomology**:
if `N ◁ G` has order coprime to prime `p`, then the `p`-primary component of `Ĥⁿ(G, ℤ)` is
isomorphic to the `p`-primary component of `Ĥⁿ(G ⧸ N, ℤ)` for every `n : ℤ`. -/
def primaryComponentTateCohomologyEquivQuotient (N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.Coprime (Nat.card N) p) (n : ℤ) :
    AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ G ℤ) n) p ≃+
      AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ (G ⧸ N) ℤ) n) p :=
  let e1 : AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ G ℤ) n) p ≃+
      TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ G ℤ) n) :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨x, TauCeti.mem_pPowerTorsion_iff.2 (AddCommGroup.mem_primaryComponent.1 hx)⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨x, AddCommGroup.mem_primaryComponent.2 (TauCeti.mem_pPowerTorsion_iff.1 hx)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let e2 : TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ (G ⧸ N) ℤ) n) ≃+
      AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ (G ⧸ N) ℤ) n) p :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨x, AddCommGroup.mem_primaryComponent.2 (TauCeti.mem_pPowerTorsion_iff.1 hx)⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨x, TauCeti.mem_pPowerTorsion_iff.2 (AddCommGroup.mem_primaryComponent.1 hx)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  e1.trans ((pPowerTorsionTateCohomologyEquivQuotient N hN n).toAddEquiv.trans e2)

/-- **Positive-degree integral `p`-primary Tate inflation**: if `N ◁ G` has order coprime to
prime `p`, then for every `n ≠ 0`, `TauCeti.TateCohomology.posMap (QuotientGroup.mk' N)`
restricts to a bijection on `p`-power torsion `Ĥⁿ(G ⧸ N, ℤ)[p^∞] → Ĥⁿ(G, ℤ)[p^∞]`. -/
theorem bijOn_pPowerTorsion_posMap_int (N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.Coprime (Nat.card N) p) (n : ℕ) [NeZero n] :
    Set.BijOn
      (TauCeti.TateCohomology.posMap (QuotientGroup.mk' N)
        (groupHomology.resTrivialTo (k := ℤ) (QuotientGroup.mk' N) ℤ) n)
      (TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ (G ⧸ N) ℤ) n))
      (TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ G ℤ) n)) := by
  let R := Localization.Away (Nat.card N : ℤ)
  have hbijN : Function.Bijective fun a : R ↦ Nat.card N • a := bijective_nsmul_locAway (Nat.card N)
  have hN_sub : ∀ i : ℕ, Subsingleton (groupCohomology (Rep.trivial ℤ N R) (i + 1)) :=
    fun i ↦ groupCohomology.subsingleton_of_bijective_nsmul (Rep.trivial ℤ N R) hbijN i
  have hf : IsIso (groupCohomology.map (QuotientGroup.mk' N)
      (groupHomology.resTrivialTo (k := ℤ) (QuotientGroup.mk' N) R) n) :=
    groupCohomology.isIso_map_quotientGroupMk'_of_subsingleton N R hN_sub n
  let eR : tateCohomology (Rep.trivial ℤ (G ⧸ N) R) n ≅ tateCohomology (Rep.trivial ℤ G R) n :=
    (isoGroupCohomology n).app (Rep.trivial ℤ (G ⧸ N) R) ≪≫ @asIso _ _ _ _ _ hf ≪≫
      ((isoGroupCohomology n).app (Rep.trivial ℤ G R)).symm
  have heR : TauCeti.TateCohomology.posMap (QuotientGroup.mk' N)
      (groupHomology.resTrivialTo (k := ℤ) (QuotientGroup.mk' N) R) n = eR.hom := by
    rw [TauCeti.TateCohomology.posMap_def]; rfl
  have hbijG := bijOn_pPowerTorsion_intToLocAway G (Nat.card_pos (α := N)) hN n
  have hbijQ := bijOn_pPowerTorsion_intToLocAway (G ⧸ N) (Nat.card_pos (α := N)) hN n
  have hnat : TauCeti.TateCohomology.posMap (QuotientGroup.mk' N)
        (groupHomology.resTrivialTo (k := ℤ) (QuotientGroup.mk' N) ℤ) n ≫
      (tateCohomologyFunctor n).map (intToLocAwayRep G (Nat.card N)) =
      (tateCohomologyFunctor n).map (intToLocAwayRep (G ⧸ N) (Nat.card N)) ≫ eR.hom := by
    rw [← heR, TauCeti.TateCohomology.posMap_comp_map, TauCeti.TateCohomology.map_comp_posMap]
    rfl
  have hbijR : Set.BijOn eR.hom
      (TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ (G ⧸ N) R) n))
      (TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ G R) n)) :=
    Set.InvOn.bijOn ⟨fun x _ ↦ eR.hom_inv_id_apply x, fun y _ ↦ eR.inv_hom_id_apply y⟩
      (TauCeti.mapsTo_pPowerTorsion eR.hom.hom) (TauCeti.mapsTo_pPowerTorsion eR.inv.hom)
  have hcomp_bij : Set.BijOn
      (((tateCohomologyFunctor n).map (intToLocAwayRep G (Nat.card N))).hom ∘
        (TauCeti.TateCohomology.posMap (QuotientGroup.mk' N)
          (groupHomology.resTrivialTo (k := ℤ) (QuotientGroup.mk' N) ℤ) n).hom)
      (TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ (G ⧸ N) ℤ) n))
      (TauCeti.pPowerTorsion p ℤ (tateCohomology (Rep.trivial ℤ G R) n)) := by
    have hfun : (((tateCohomologyFunctor n).map (intToLocAwayRep G (Nat.card N))).hom ∘
        (TauCeti.TateCohomology.posMap (QuotientGroup.mk' N)
          (groupHomology.resTrivialTo (k := ℤ) (QuotientGroup.mk' N) ℤ) n).hom) =
        eR.hom.hom ∘
          ((tateCohomologyFunctor n).map (intToLocAwayRep (G ⧸ N) (Nat.card N))).hom := by
      ext x; exact congr($(hnat).hom x)
    rw [hfun]
    exact hbijR.comp hbijQ
  refine ⟨TauCeti.mapsTo_pPowerTorsion _, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hcomp_bij.injOn hx hy
      (congrArg ((tateCohomologyFunctor n).map (intToLocAwayRep G (Nat.card N))).hom hxy)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hcomp_bij.surjOn (hbijG.mapsTo hy)
    exact ⟨x, hx, hbijG.injOn (TauCeti.mapsTo_pPowerTorsion _ hx) hy hxy⟩

end IntegralPrimary

end FiniteExtension

end TateCohomology

namespace groupHomology

section WitnessesAndCounterexample

/-- Positive witness on a nontrivial group: `Multiplicative (ZMod 3)` has trivial mod `2`
homology. -/
theorem hasTrivialHomology_zmod_two_multiplicative_zmod_three :
    HasTrivialHomology (ZMod 2) (Multiplicative (ZMod 3)) :=
  hasTrivialHomology_zmod_of_coprime (by
    have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hcard]; decide)

private theorem not_subsingleton_H1_klein :
    ¬ Subsingleton (groupHomology
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 2)) 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hsub
  rw [← subsingleton_groupCohomology_trivial_iff (ZMod 2) (Multiplicative (ZMod 2 × ZMod 2)) 1]
    at hsub
  let e := groupCohomology.H1IsoOfIsTrivial
    (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 2))
  let φ : Additive (Multiplicative (ZMod 2 × ZMod 2)) →+ ZMod 2 :=
    { toFun := fun x ↦ (Additive.toMul x).toAdd.1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have h0 : φ = 0 := e.toLinearEquiv.symm.injective (Subsingleton.elim _ _)
  have h10 : φ (Additive.ofMul (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))) = 0 := by
    rw [h0]; rfl
  exact one_ne_zero h10

/-- Negative witness on a nontrivial group: `Multiplicative (ZMod 2 × ZMod 2)` does not have
trivial mod `2` homology. -/
theorem not_hasTrivialHomology_zmod_two_multiplicative_zmod_two_prod :
    ¬ HasTrivialHomology (ZMod 2) (Multiplicative (ZMod 2 × ZMod 2)) :=
  fun h ↦ not_subsingleton_H1_klein (h 0)

private def kleinAutStep : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun x := Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1 + x.toAdd.2)
  invFun x := Multiplicative.ofAdd (x.toAdd.1 + x.toAdd.2, x.toAdd.1)
  left_inv x := by
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  right_inv x := by
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  map_mul' x y := by
    rcases x with ⟨a₁, b₁⟩
    rcases y with ⟨a₂, b₂⟩
    change Multiplicative.ofAdd (b₁ + b₂, (a₁ + a₂) + (b₁ + b₂)) =
      Multiplicative.ofAdd (b₁ + b₂, (a₁ + b₁) + (a₂ + b₂))
    congr 1; ext
    · rfl
    · ring

private theorem kleinAutStep_pow_three : kleinAutStep ^ 3 = 1 := by
  ext x
  · rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  · rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl

private def kleinAction : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun q := kleinAutStep ^ q.toAdd.val
  map_one' := rfl
  map_mul' q₁ q₂ := by
    change kleinAutStep ^ (q₁.toAdd + q₂.toAdd).val =
      kleinAutStep ^ q₁.toAdd.val * kleinAutStep ^ q₂.toAdd.val
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (q₁.toAdd.val + q₂.toAdd.val) 3
    conv_rhs => rw [← hdiv, pow_add, pow_mul, kleinAutStep_pow_three, one_pow, one_mul]

private theorem subsingleton_H1_kleinSemidirect :
    Subsingleton (groupHomology
      (Rep.trivial (ZMod 2)
        (SemidirectProduct (Multiplicative (ZMod 2 × ZMod 2))
          (Multiplicative (ZMod 3)) kleinAction)
        (ZMod 2)) 1) := by
  let T := Multiplicative (ZMod 2 × ZMod 2)
  let Q := Multiplicative (ZMod 3)
  let E := SemidirectProduct T Q kleinAction
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← subsingleton_groupCohomology_trivial_iff (ZMod 2) E 1]
  let e := groupCohomology.H1IsoOfIsTrivial (Rep.trivial (ZMod 2) E (ZMod 2))
  refine e.toLinearEquiv.toEquiv.subsingleton_congr.2 ?_
  refine subsingleton_of_forall_eq 0 fun φ ↦ AddMonoidHom.ext fun x ↦ ?_
  have hinr : ∀ q : Q, φ (Additive.ofMul (SemidirectProduct.inr q)) = 0 := fun q ↦ by
    have h3 : (3 : ℕ) • φ (Additive.ofMul (SemidirectProduct.inr q)) = 0 := by
      rw [← map_nsmul]
      have hq3 : q ^ 3 = 1 := by
        change Multiplicative.ofAdd (3 • q.toAdd) = Multiplicative.ofAdd 0
        congr 1
        have h30 : ((3 : ℕ) : ZMod 3) = 0 := rfl
        rw [nsmul_eq_mul, h30, zero_mul]
      change φ (Additive.ofMul (SemidirectProduct.inr q ^ 3)) = 0
      rw [← map_pow, hq3, map_one]; exact φ.map_zero
    have h3eq : (3 : ℕ) • φ (Additive.ofMul (SemidirectProduct.inr q)) =
        φ (Additive.ofMul (SemidirectProduct.inr q)) := by
      have h31 : ((3 : ℕ) : ZMod 2) = 1 := rfl
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), h31, one_smul]
    exact h3eq.symm.trans h3
  have hconj : ∀ t : T,
      φ (Additive.ofMul (SemidirectProduct.inl (kleinAutStep t))) =
        φ (Additive.ofMul (SemidirectProduct.inl t)) := fun t ↦ by
    let q1 : Q := Multiplicative.ofAdd 1
    have hrel : (SemidirectProduct.inr q1 * SemidirectProduct.inl t : E) =
        SemidirectProduct.inl (kleinAutStep t) * SemidirectProduct.inr q1 := by
      apply SemidirectProduct.ext
      · change 1 * kleinAction q1 t = kleinAutStep t * kleinAction 1 1
        simp only [one_mul, map_one, mul_one]
        change (kleinAutStep ^ (1 : ZMod 3).val) t = kleinAutStep t
        rw [ZMod.val_one, pow_one]
      · change q1 * 1 = 1 * q1
        simp
    have hφ := congrArg (fun g : E ↦ φ (Additive.ofMul g)) hrel
    simp only [ofMul_mul, map_add, hinr, zero_add, add_zero] at hφ
    exact hφ.symm
  let e1 : T := Multiplicative.ofAdd (1, 0)
  let e2 : T := Multiplicative.ofAdd (0, 1)
  have he12 : kleinAutStep e1 = e2 := rfl
  have he21 : kleinAutStep e2 = e1 * e2 := rfl
  have hf2 : φ (Additive.ofMul (SemidirectProduct.inl e2)) =
      φ (Additive.ofMul (SemidirectProduct.inl e1)) := by
    rw [← he12, hconj]
  have hf1 : φ (Additive.ofMul (SemidirectProduct.inl e1)) = 0 := by
    have h := hconj e2
    rw [he21, map_mul, ofMul_mul, map_add] at h
    exact add_eq_right.1 h
  have hf2' : φ (Additive.ofMul (SemidirectProduct.inl e2)) = 0 := hf2.trans hf1
  have hinl : ∀ t : T, φ (Additive.ofMul (SemidirectProduct.inl t)) = 0 := fun t ↦ by
    rcases t with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · change φ (Additive.ofMul (SemidirectProduct.inl 1)) = 0
      rw [map_one]; exact φ.map_zero
    · exact hf2'
    · exact hf1
    · change φ (Additive.ofMul (SemidirectProduct.inl (e1 * e2))) = 0
      rw [map_mul, ofMul_mul, map_add, hf1, hf2', add_zero]
  have hdecomp : x.toMul = SemidirectProduct.inl x.toMul.left *
      SemidirectProduct.inr x.toMul.right :=
    SemidirectProduct.ext
      (by change x.toMul.left = x.toMul.left * kleinAction 1 1; simp)
      (by change x.toMul.right = 1 * x.toMul.right; simp)
  rw [show x = Additive.ofMul x.toMul from rfl, hdecomp, ofMul_mul, map_add, hinl, hinr,
    add_zero]
  rfl

/-- **Sharpness counterexample for reversing `T` and `Q` in the extension homology lemma**:
there exist finite nontrivial groups `T`, `E`, `Q` and a short exact sequence
`1 → T → E → Q → 1` (realized by `1 → V₄ → V₄ ⋊ C₃ → C₃ → 1`, i.e., `V₄ ◁ A₄`) such that
the quotient `Q` has trivial mod `2` homology, yet the inclusion `ι : T →* E` does not induce
an isomorphism on `H₁(-, ℤ/2)` — in fact `H₁(T, ℤ/2)` is nontrivial while `H₁(E, ℤ/2)` is
subsingleton. -/
theorem exists_extension_trivial_quotient_not_iso_homology :
    ∃ (T E Q : Type) (_ : Group T) (_ : Group E) (_ : Group Q)
      (_ : Finite T) (_ : Finite E) (_ : Finite Q)
      (_ : Nontrivial T) (_ : Nontrivial E) (_ : Nontrivial Q)
      (ι : T →* E) (π : E →* Q),
      Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
      HasTrivialHomology (ZMod 2) Q ∧
      ¬ IsIso (map ι (trivialToRes (k := ZMod 2) ι (ZMod 2)) 1) ∧
      IsEmpty (groupHomology (Rep.trivial (ZMod 2) T (ZMod 2)) 1 ≅
        groupHomology (Rep.trivial (ZMod 2) E (ZMod 2)) 1) := by
  let T := Multiplicative (ZMod 2 × ZMod 2)
  let Q := Multiplicative (ZMod 3)
  let E := SemidirectProduct T Q kleinAction
  have hFinE : Finite E :=
    Finite.of_equiv (T × Q)
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun g ↦ (g.left, g.right)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hNT : Nontrivial T :=
    ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩⟩
  have hNQ : Nontrivial Q := ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hNE : Nontrivial E :=
    ⟨⟨1, SemidirectProduct.inr (Multiplicative.ofAdd 1), fun h ↦ by
      have := congrArg SemidirectProduct.right h
      exact (by decide : (Multiplicative.ofAdd (0 : ZMod 3)) ≠ Multiplicative.ofAdd 1) this⟩⟩
  have hE_sub := subsingleton_H1_kleinSemidirect
  let ι : T →* E := SemidirectProduct.inl
  let π : E →* Q := SemidirectProduct.rightHom
  refine ⟨T, E, Q, inferInstance, inferInstance, inferInstance,
    inferInstance, hFinE, inferInstance, hNT, hNE, hNQ,
    ι, π,
    SemidirectProduct.inl_injective, SemidirectProduct.rightHom_surjective,
    SemidirectProduct.range_inl_eq_ker_rightHom,
    hasTrivialHomology_zmod_two_multiplicative_zmod_three, ?_, ?_⟩
  · intro hiso
    exact not_subsingleton_H1_klein
      ((asIso (map ι (trivialToRes (k := ZMod 2) ι (ZMod 2))
        1)).toLinearEquiv.toEquiv.subsingleton)
  · exact ⟨fun iso ↦ not_subsingleton_H1_klein iso.toLinearEquiv.toEquiv.subsingleton⟩

end WitnessesAndCounterexample

end groupHomology

end
