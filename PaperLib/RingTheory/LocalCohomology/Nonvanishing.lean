module

public import PaperLib.RingTheory.Depth.LocalCohomology
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.ZMod.LocalRing
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

import PaperLib.RingTheory.Depth.Bass
import PaperLib.RingTheory.KrullDimension.ModuleSupport
import PaperLib.RingTheory.KrullDimension.PowerSeries
import PaperLib.RingTheory.LocalCohomology.Principal
import PaperLib.RingTheory.LocalCohomology.RightDerived
import PaperLib.RingTheory.MatlisDuality.CompletionDual
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.RingTheory.KrullDimension.Module

/-!
# Artinianness, Grothendieck Nonvanishing, and Dimension-≤-1 Characterization of Local Cohomology

Over a commutative Noetherian local ring `(B, 𝔪)` and a finitely generated `B`-module `M`, this
module proves:

1. **Artinianness of local cohomology**: every local cohomology module `H^i_𝔪(M)` is Artinian
   (`localCohomology.isArtinian_localCohomology_maximalIdeal`), constructed by inductively resolving
   `M` via injective envelopes, bounding the socle of `𝔪.powerTorsion E^n` via `Ext^n_B(k, M)`,
   embedding `𝔪.powerTorsion E^n` into a finite power of the residue-field injective hull `E(k)`,
   and computing `H^i_𝔪(M)` from the acyclic resolution `E^•`.
2. **Low-dimensional Grothendieck nonvanishing**: `H^d_𝔪(M)` is nontrivial when
   `Module.supportDim B M = d` for `d ∈ {0, 1, 2}`
   (`localCohomology.nontrivial_localCohomology_zero_of_supportDim_eq_zero`,
   `localCohomology.nontrivial_localCohomology_one_of_supportDim_eq_one`,
   `localCohomology.nontrivial_localCohomology_two_of_supportDim_eq_two`), together with the
   regular-element dimension descent lemma (`Module.supportDim_quotSMulTop_eq_sub_one`).
3. **Dimension-≤-1 cohomological characterization**: if `H^i_𝔪(M) = 0` for all `i > 1`, then
   `Module.supportDim B M ≤ 1` (`Module.supportDim_le_one_of_forall_gt_one_isZero`), and
   specializing to `M = B` yields `ringKrullDim B ≤ 1`
   (`IsLocalRing.ringKrullDim_le_one_of_forall_gt_one_isZero`).
4. **Concrete nontrivial witnesses**: `ZMod 4` and `ℤ ⧸ (4)` in dimension `0`, `ℤ_{(2)}` in
   dimension `1`, and `MvPowerSeries (Fin 2) ℚ` in dimension `2`.

## Main declarations

- `localCohomology.isArtinian_localCohomology_maximalIdeal`
- `Module.supportDim_quotSMulTop_eq_sub_one`
- `localCohomology.nontrivial_localCohomology_zero_of_supportDim_eq_zero`
- `localCohomology.nontrivial_localCohomology_one_of_supportDim_eq_one`
- `localCohomology.nontrivial_localCohomology_two_of_supportDim_eq_two`
- `Module.supportDim_le_one_of_forall_gt_one_isZero`
- `IsLocalRing.ringKrullDim_le_one_of_forall_gt_one_isZero`
- `localCohomology.localCohomology_witness_zmod_four`,
  `localCohomology.localCohomology_witness_quotient_four_int`,
  `localCohomology.localCohomology_witness_localization_two_int`,
  `localCohomology.localCohomology_witness_mvPowerSeries_fin_two_rat`
-/

public section

universe u

open CategoryTheory Limits IsLocalRing Pointwise

/-! ### 1. Injective-envelope resolutions and Artinianness of `H^i_𝔪(M)` -/

section ArtinianLocalCohomology

private structure EnvStage (B : Type u) [CommRing B] where
  K : Type u
  [instAddK : AddCommGroup K]
  [instModK : Module B K]
  E : Type u
  [instAddE : AddCommGroup E]
  [instModE : Module B E]
  ι : K →ₗ[B] E
  isEnv : TauCeti.IsInjectiveEnvelope ι

attribute [local instance] EnvStage.instAddK EnvStage.instModK
  EnvStage.instAddE EnvStage.instModE

private noncomputable def envStep (B : Type u) [CommRing B]
    (M : Type u) [AddCommGroup M] [Module B M] : ℕ → EnvStage B
  | 0 =>
    let h := TauCeti.exists_isInjectiveEnvelope B M
    { K := M, instAddK := ‹_›, instModK := ‹_›, E := h.choose, instAddE := h.choose_spec.choose,
      instModE := h.choose_spec.choose_spec.choose,
      ι := h.choose_spec.choose_spec.choose_spec.choose,
      isEnv := h.choose_spec.choose_spec.choose_spec.choose_spec }
  | n + 1 =>
    let s := envStep B M n
    let Knext := s.E ⧸ LinearMap.range s.ι
    let h := TauCeti.exists_isInjectiveEnvelope B Knext
    { K := Knext, instAddK := inferInstance, instModK := inferInstance,
      E := h.choose, instAddE := h.choose_spec.choose,
      instModE := h.choose_spec.choose_spec.choose,
      ι := h.choose_spec.choose_spec.choose_spec.choose,
      isEnv := h.choose_spec.choose_spec.choose_spec.choose_spec }

private noncomputable def envMkQ (B : Type u) [CommRing B]
    (M : Type u) [AddCommGroup M] [Module B M] (n : ℕ) :
    (envStep B M n).E →ₗ[B] (envStep B M (n + 1)).K :=
  (LinearMap.range (envStep B M n).ι).mkQ

private lemma envMkQ_apply_ι {B : Type u} [CommRing B]
    {M : Type u} [AddCommGroup M] [Module B M] (n : ℕ) (x : (envStep B M n).K) :
    envMkQ B M n ((envStep B M n).ι x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

private lemma envMkQ_eq_zero_iff {B : Type u} [CommRing B]
    {M : Type u} [AddCommGroup M] [Module B M] (n : ℕ) (y : (envStep B M n).E) :
    envMkQ B M n y = 0 ↔ y ∈ LinearMap.range (envStep B M n).ι :=
  Submodule.Quotient.mk_eq_zero _

private lemma envMkQ_surjective {B : Type u} [CommRing B]
    {M : Type u} [AddCommGroup M] [Module B M] (n : ℕ) :
    Function.Surjective (envMkQ B M n) :=
  Submodule.mkQ_surjective _

private noncomputable def envCocomplex (B : Type u) [CommRing B]
    (M : Type u) [AddCommGroup M] [Module B M] :
    CochainComplex (ModuleCat.{u} B) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of B (envStep B M n).E)
    (fun n ↦ ModuleCat.ofHom ((envStep B M (n + 1)).ι.comp (envMkQ B M n)))
    fun n ↦ by
      apply ModuleCat.hom_ext
      ext x
      change (envStep B M (n + 2)).ι (envMkQ B M (n + 1)
        ((envStep B M (n + 1)).ι (envMkQ B M n x))) = 0
      rw [envMkQ_apply_ι, map_zero]

private lemma envCocomplex_d (B : Type u) [CommRing B]
    (M : Type u) [AddCommGroup M] [Module B M] (n : ℕ) :
    (envCocomplex B M).d n (n + 1) =
      ModuleCat.ofHom ((envStep B M (n + 1)).ι.comp (envMkQ B M n)) := by
  dsimp only [envCocomplex]
  exact CochainComplex.of_d _ _ n

private lemma envCocomplex_exact₀ {B : Type u} [CommRing B]
    (M : Type u) [AddCommGroup M] [Module B M] :
    let η : ModuleCat.of B M ⟶ (envCocomplex B M).X 0 := ModuleCat.ofHom (envStep B M 0).ι
    have hη : η ≫ (envCocomplex B M).d 0 1 = 0 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, envCocomplex_d]
      apply ModuleCat.hom_ext
      ext x
      exact (congrArg (envStep B M 1).ι (envMkQ_apply_ι 0 (x : (envStep B M 0).K))).trans
        (map_zero _)
    (ShortComplex.mk η ((envCocomplex B M).d 0 1) hη).Exact := by
  intro η hη
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  change ((envCocomplex B M).d 0 1) x = 0 at hx
  rw [show (1 : ℕ) = 0 + 1 from rfl, envCocomplex_d] at hx
  have hx' : (envStep B M 1).ι (envMkQ B M 0 x) = 0 := hx
  have hmk : envMkQ B M 0 x = 0 := (envStep B M 1).isEnv.injective (hx'.trans (map_zero _).symm)
  exact (envMkQ_eq_zero_iff 0 x).mp hmk

private lemma envCocomplex_exactAt_succ {B : Type u} [CommRing B]
    (M : Type u) [AddCommGroup M] [Module B M] (j : ℕ) :
    (envCocomplex B M).ExactAt (j + 1) := by
  rw [HomologicalComplex.exactAt_iff' (envCocomplex B M) j (j + 1) (j + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro y hy
  change ((envCocomplex B M).d (j + 1) (j + 2)) y = 0 at hy
  rw [envCocomplex_d] at hy
  have hy' : (envStep B M (j + 2)).ι (envMkQ B M (j + 1) y) = 0 := hy
  have hmk : envMkQ B M (j + 1) y = 0 :=
    (envStep B M (j + 2)).isEnv.injective (hy'.trans (map_zero _).symm)
  obtain ⟨z, rfl⟩ := (envMkQ_eq_zero_iff (j + 1) y).mp hmk
  obtain ⟨w, rfl⟩ := envMkQ_surjective (B := B) (M := M) j z
  refine ⟨w, ?_⟩
  change ((envCocomplex B M).d j (j + 1)) w = _
  rw [envCocomplex_d]
  rfl

private lemma range_le_of_isEssential_residueField {B : Type u} [CommRing B] [IsLocalRing B]
    {K E : Type u} [AddCommGroup K] [Module B K] [AddCommGroup E] [Module B E]
    {ι : K →ₗ[B] E} (hess : TauCeti.IsEssential (LinearMap.range ι))
    (f : ResidueField B →ₗ[B] E) : LinearMap.range f ≤ LinearMap.range ι := by
  by_cases hf : f = 0
  · rw [hf, LinearMap.range_zero]
    exact bot_le
  have hf1 : f 1 ≠ 0 := fun h1 ↦ hf <| LinearMap.ext fun y ↦ by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
    have hy : IsLocalRing.residue B r = r • (1 : ResidueField B) := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    rw [hy, map_smul, h1, smul_zero, LinearMap.zero_apply]
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    by_contra hx0
    obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective x⁻¹
    have hrx : r • x = 1 := by
      rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq, hr, inv_mul_cancel₀ hx0]
    exact hf1 (by rw [← hrx, map_smul, hx, smul_zero])
  have hsimple_res : IsSimpleModule B (ResidueField B) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal B, maximalIdeal.isMaximal B,
      ⟨(TauCeti.quotientEquivResidueField (maximalIdeal.isMaximal B)).symm⟩⟩
  have hsimple : IsSimpleModule B (LinearMap.range f) :=
    IsSimpleModule.congr (LinearEquiv.ofInjective f hinj).symm
  exact hess.atom_le (isSimpleModule_iff_isAtom.mp hsimple)

private lemma injective_ext_postcomp_envStep {B : Type u} [CommRing B] [IsLocalRing B]
    (M : Type u) [AddCommGroup M] [Module B M] (n i : ℕ) :
    let s := envStep B M n
    let t := envStep B M (n + 1)
    let K₀ := ModuleCat.of B (Shrink.{u} (B ⧸ maximalIdeal B))
    let ιn : ModuleCat.of B s.K ⟶ ModuleCat.of B s.E := ModuleCat.ofHom s.ι
    let πn : ModuleCat.of B s.E ⟶ ModuleCat.of B t.K :=
      ModuleCat.ofHom (LinearMap.range s.ι).mkQ
    have hS : (ShortComplex.mk ιn πn (by
        apply ModuleCat.hom_ext
        ext x
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)).ShortExact :=
      ModuleCat.shortComplex_shortExact _
        (LinearMap.exact_map_mkQ_range s.ι) s.isEnv.injective (Submodule.mkQ_surjective _)
    Function.Injective
      (CategoryTheory.Abelian.Ext.postcompOfLinear hS.extClass B K₀ (rfl : i + 1 = i + 1)) := by
  intro s t K₀ ιn πn hS
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro α hα
  rw [LinearMap.mem_ker, TauCeti.coe_postcompOfLinear] at hα
  obtain ⟨β, rfl⟩ := CategoryTheory.Abelian.Ext.covariant_sequence_exact₃ K₀ hS α rfl hα
  cases i with
  | zero =>
    obtain ⟨g, rfl⟩ := (CategoryTheory.Abelian.Ext.mk₀_bijective K₀
      (ModuleCat.of B s.E)).2 β
    have hg0 : g ≫ πn = 0 := by
      apply ModuleCat.hom_ext; ext x
      have eK := Shrink.linearEquiv.{u, u} B (B ⧸ maximalIdeal B)
      have eRes := TauCeti.quotientEquivResidueField (maximalIdeal.isMaximal B)
      let f : ResidueField B →ₗ[B] s.E :=
        g.hom.comp (eK.symm.toLinearMap.comp eRes.symm.toLinearMap)
      have hrange := range_le_of_isEssential_residueField s.isEnv.isEssential_range f
      have hx : g.hom x ∈ LinearMap.range s.ι := hrange ⟨eRes (eK x), by simp [f]⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [CategoryTheory.Abelian.Ext.mk₀_comp_mk₀, hg0, CategoryTheory.Abelian.Ext.mk₀_zero]
  | succ m =>
    have : CategoryTheory.Injective (ModuleCat.of B s.E) :=
      Module.injective_object_of_injective_module B s.E (inj := s.isEnv.moduleInjective)
    have hsub : Subsingleton (CategoryTheory.Abelian.Ext K₀ (ModuleCat.of B s.E) (m + 1)) :=
      CategoryTheory.Abelian.Ext.subsingleton_of_injective K₀ (ModuleCat.of B s.E) m
    rw [Subsingleton.elim β 0, CategoryTheory.Abelian.Ext.zero_comp]

private lemma finite_ext_envK {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M] :
    ∀ n i : ℕ, Module.Finite B
      (CategoryTheory.Abelian.Ext (ModuleCat.of B (Shrink.{u} (B ⧸ maximalIdeal B)))
        (ModuleCat.of B (envStep B M n).K) i) := by
  intro n
  induction n with
  | zero =>
    intro i
    have : Module.Finite (ResidueField B)
        (CategoryTheory.Abelian.Ext (ModuleCat.of B (Shrink.{u} (B ⧸ maximalIdeal B)))
          (ModuleCat.of B (envStep B M 0).K) i) :=
      IsLocalRing.instFiniteResidueFieldExt (ModuleCat.of B M) i
    exact Module.Finite.trans (ResidueField B) _
  | succ n ih =>
    intro i
    have : Module.Finite B
        (CategoryTheory.Abelian.Ext (ModuleCat.of B (Shrink.{u} (B ⧸ maximalIdeal B)))
          (ModuleCat.of B (envStep B M n).K) (i + 1)) := ih (i + 1)
    have : IsNoetherian B
        (CategoryTheory.Abelian.Ext (ModuleCat.of B (Shrink.{u} (B ⧸ maximalIdeal B)))
          (ModuleCat.of B (envStep B M n).K) (i + 1)) :=
      isNoetherian_of_isNoetherianRing_of_finite B _
    have hinj := injective_ext_postcomp_envStep (B := B) M n i
    have : IsNoetherian B
        (CategoryTheory.Abelian.Ext (ModuleCat.of B (Shrink.{u} (B ⧸ maximalIdeal B)))
          (ModuleCat.of B (envStep B M (n + 1)).K) i) :=
      isNoetherian_of_injective _ hinj
    exact Module.IsNoetherian.finite B _

private lemma isArtinian_powerTorsion_envE {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M] (n : ℕ) :
    IsArtinian B ((maximalIdeal B).powerTorsion (envStep B M n).E) := by
  let s := envStep B M n
  let 𝔪 := maximalIdeal B
  let Q := 𝔪.powerTorsion s.E
  let S := TauCeti.socle B Q
  have hQ_prim : ∀ x : Q, x ∈ 𝔪.primaryComponent Q := fun x ↦ by
    have htop : 𝔪.primaryComponent Q = ⊤ := by
      change 𝔪.primaryComponent (𝔪.powerTorsion s.E) = ⊤
      rw [Ideal.powerTorsion_eq_primaryComponent]
      exact Ideal.primaryComponent_primaryComponent_eq_top 𝔪
    rw [htop]
    exact Submodule.mem_top
  have hess_torsion : TauCeti.IsEssential (Submodule.torsionBySet B Q 𝔪) :=
    TauCeti.isEssential_torsionBySet_of_mem_primaryComponent hQ_prim
  have hess_socle : TauCeti.IsEssential S := by
    change TauCeti.IsEssential (TauCeti.socle B Q)
    rw [TauCeti.socle_eq_torsionBySet_maximalIdeal B Q]
    exact hess_torsion
  -- Embed `socle B Q` `B`-linearly into `Ext^0(k, K_n)`, which is finite over `B`.
  let toSocleE : S →ₗ[B] TauCeti.socle B s.E :=
    { toFun := fun x ↦ ⟨x.1.1, by
        have hx : (x : Q) ∈ Submodule.torsionBySet B Q 𝔪 :=
          TauCeti.socle_eq_torsionBySet_maximalIdeal B Q ▸ x.2
        rw [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff]
        rw [Submodule.mem_torsionBySet_iff] at hx
        intro a
        exact congrArg Subtype.val (hx a)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have htoSocleE_inj : Function.Injective toSocleE := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : TauCeti.socle B s.E ↦ (z : s.E)) hxy))
  let compιn : (ResidueField B →ₗ[B] s.K) →ₗ[B] (ResidueField B →ₗ[B] s.E) :=
    { toFun := fun g ↦ s.ι.comp g
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hcompιn_bij : Function.Bijective compιn := by
    refine ⟨fun f g hfg ↦ LinearMap.ext fun y ↦
      s.isEnv.injective (LinearMap.congr_fun hfg y), fun f ↦ ?_⟩
    have hrange := range_le_of_isEssential_residueField s.isEnv.isEssential_range f
    choose g hg using fun y ↦ hrange ⟨y, rfl⟩
    refine ⟨{ toFun := g
              map_add' := fun a b ↦ s.isEnv.injective (by
                rw [map_add, hg, hg, hg, map_add])
              map_smul' := fun r a ↦ s.isEnv.injective (by
                rw [map_smul, hg, hg, map_smul]; rfl) },
      LinearMap.ext fun y ↦ hg y⟩
  let eHom : (ResidueField B →ₗ[B] s.E) ≃ₗ[B] (ResidueField B →ₗ[B] s.K) :=
    (LinearEquiv.ofBijective compιn hcompιn_bij).symm
  let eK := Shrink.linearEquiv.{u, u} B (B ⧸ 𝔪)
  let eRes := TauCeti.quotientEquivResidueField (maximalIdeal.isMaximal B)
  let kMod := ModuleCat.of B (Shrink.{u} (B ⧸ 𝔪))
  let eArrow : (ResidueField B →ₗ[B] s.K) ≃ₗ[B] (Shrink.{u} (B ⧸ 𝔪) →ₗ[B] s.K) :=
    (eRes.symm.trans eK.symm).arrowCongr (LinearEquiv.refl B s.K)
  let eHomCat : (kMod ⟶ ModuleCat.of B s.K) ≃ₗ[B] (Shrink.{u} (B ⧸ 𝔪) →ₗ[B] s.K) :=
    ModuleCat.homLinearEquiv
  let eExt₀ : CategoryTheory.Abelian.Ext kMod (ModuleCat.of B s.K) 0 ≃ₗ[B]
      (kMod ⟶ ModuleCat.of B s.K) :=
    CategoryTheory.Abelian.Ext.linearEquiv₀
  let eExt : (ResidueField B →ₗ[B] s.K) ≃ₗ[B]
      CategoryTheory.Abelian.Ext kMod (ModuleCat.of B s.K) 0 :=
    eArrow.trans (eHomCat.symm.trans eExt₀.symm)
  let embExt : S →ₗ[B] CategoryTheory.Abelian.Ext kMod (ModuleCat.of B s.K) 0 :=
    eExt.toLinearMap.comp (eHom.toLinearMap.comp
      ((IsLocalRing.residueFieldHomEquivSocle B s.E).symm.toLinearMap.comp toSocleE))
  have hembExt_inj : Function.Injective embExt :=
    eExt.injective.comp (eHom.injective.comp
      ((IsLocalRing.residueFieldHomEquivSocle B s.E).symm.injective.comp htoSocleE_inj))
  have : Module.Finite B (CategoryTheory.Abelian.Ext kMod (ModuleCat.of B s.K) 0) :=
    finite_ext_envK M n 0
  have : IsNoetherian B (CategoryTheory.Abelian.Ext kMod (ModuleCat.of B s.K) 0) :=
    isNoetherian_of_isNoetherianRing_of_finite B _
  have : IsNoetherian B S := isNoetherian_of_injective embExt hembExt_inj
  have : Module.Finite B S := Module.IsNoetherian.finite B S
  have : Module.Finite (ResidueField B) S := Module.Finite.of_restrictScalars_finite B _ S
  let b := Module.finBasis (ResidueField B) S
  let r := Module.finrank (ResidueField B) S
  let eS : S ≃ₗ[B] (Fin r → ResidueField B) := b.equivFun.restrictScalars B
  -- Choose an injective hull `Ek` of `ResidueField B` and extend `S → Fin r → Ek` to `Q`.
  obtain ⟨Ek, _, _, ιk, hιk⟩ := TauCeti.exists_isInjectiveEnvelope B (ResidueField B)
  let embPi : S →ₗ[B] (Fin r → Ek) :=
    (LinearMap.pi fun j ↦ ιk.comp (LinearMap.proj j)).comp eS.toLinearMap
  have hembPi_inj : Function.Injective embPi := by
    intro a b hab
    exact eS.injective (funext fun j ↦ hιk.injective (congrFun hab j))
  have : Module.Injective B Ek := hιk.moduleInjective
  obtain ⟨j, hj⟩ := Module.Injective.extension_property B (Fin r → Ek) S Q S.subtype
    S.injective_subtype embPi
  have hess_range : TauCeti.IsEssential (LinearMap.range S.subtype) := by
    rw [Submodule.range_subtype]
    exact hess_socle
  have hj_inj : Function.Injective j :=
    hess_range.injective_of_injective_comp (by rw [hj]; exact hembPi_inj)
  exact (hιk.exists_injective_pi_iff_isArtinian (M := Q)).mp ⟨r, j, hj_inj⟩

namespace localCohomology

/-- **Artinianness of local cohomology over a Noetherian local ring.** Over a Noetherian local
ring `(B, 𝔪)`, every local cohomology module `H^i_𝔪(M)` of a finitely generated `B`-module `M`
is Artinian over `B`. -/
theorem isArtinian_localCohomology_maximalIdeal {B M : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M] (i : ℕ) :
    IsArtinian B ((_root_.localCohomology (maximalIdeal B) i).obj (ModuleCat.of B M)) := by
  let K := envCocomplex B M
  let η : ModuleCat.of B M ⟶ K.X 0 := ModuleCat.ofHom (envStep B M 0).ι
  have : Mono η := (ModuleCat.mono_iff_injective η).mpr (envStep B M 0).isEnv.injective
  have hη : η ≫ K.d 0 1 = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, envCocomplex_d]
    apply ModuleCat.hom_ext
    ext x
    exact (congrArg (envStep B M 1).ι (envMkQ_apply_ι 0 (x : (envStep B M 0).K))).trans
      (map_zero _)
  have hη_ex : (ShortComplex.mk η (K.d 0 1) hη).Exact := envCocomplex_exact₀ M
  have hK : ∀ j, K.ExactAt (j + 1) := envCocomplex_exactAt_succ M
  have hT : ∀ j k, IsZero ((_root_.localCohomology (maximalIdeal B) (k + 1)).obj (K.X j)) := by
    intro j k
    have : CategoryTheory.Injective (K.X j) :=
      Module.injective_object_of_injective_module B (envStep B M j).E
        (inj := (envStep B M j).isEnv.moduleInjective)
    exact isZero_succ_of_injective (maximalIdeal B) k (K.X j)
  let e := K.isoLocalCohomologyOfResolution (maximalIdeal B) η hη hη_ex hK hT i
  let FK := ((maximalIdeal B).powerTorsionFunctor.mapHomologicalComplex
    (ComplexShape.up ℕ)).obj K
  have hArtX : IsArtinian B (FK.X i) := isArtinian_powerTorsion_envE M i
  have hArtCyc : IsArtinian B (FK.cycles i) :=
    isArtinian_of_injective (FK.iCycles i).hom
      ((ModuleCat.mono_iff_injective (FK.iCycles i)).mp inferInstance)
  have hArtHom : IsArtinian B (FK.homology i) :=
    isArtinian_of_surjective _ (FK.homologyπ i).hom
      ((ModuleCat.epi_iff_surjective (FK.homologyπ i)).mp inferInstance)
  exact isArtinian_of_linearEquiv e.symm.toLinearEquiv

end localCohomology

end ArtinianLocalCohomology

/-! ### 2. Support-dimension torsion quotients and regular-element descent -/

section SupportDimHelpers

private lemma supportDim_powerTorsion_maximalIdeal_le_zero {B M : Type*} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M] :
    Module.supportDim B ((maximalIdeal B).powerTorsion M) ≤ 0 := by
  let T := (maximalIdeal B).powerTorsion M
  have hT_fg : T.FG := IsNoetherian.noetherian T
  have hT_prim : T ≤ (maximalIdeal B).primaryComponent M := by
    rw [← Ideal.powerTorsion_eq_primaryComponent]
  obtain ⟨k, hk⟩ := (maximalIdeal B).exists_le_torsionBySet_pow_of_le_primaryComponent hT_fg hT_prim
  have hsub : Subsingleton (Module.support B T) := ⟨fun p q ↦ by
    have hpow : ∀ r : Module.support B T, (maximalIdeal B) ^ k ≤ r.1.asIdeal := fun r ↦
      le_trans (fun a ha ↦ Module.mem_annihilator.mpr fun ⟨_, hx⟩ ↦
        Subtype.ext ((Submodule.mem_torsionBySet_iff _ _).mp (hk hx) ⟨a, ha⟩))
        (Module.annihilator_le_of_mem_support r.2)
    have hp_eq : p.1.asIdeal = maximalIdeal B :=
      le_antisymm (le_maximalIdeal p.1.isPrime.ne_top) (p.1.isPrime.le_of_pow_le (hpow p))
    have hq_eq : q.1.asIdeal = maximalIdeal B :=
      le_antisymm (le_maximalIdeal q.1.isPrime.ne_top) (q.1.isPrime.le_of_pow_le (hpow q))
    exact Subtype.ext (PrimeSpectrum.ext (hp_eq.trans hq_eq.symm))⟩
  rw [Module.supportDim]
  exact Order.krullDim_nonpos_iff_forall_isMax.mpr fun a b _ ↦ le_of_eq (Subsingleton.elim b a)

private lemma supportDim_quotient_powerTorsion_maximalIdeal_eq {B M : Type*} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    {d : ℕ} (hd : 1 ≤ d) (hdim : Module.supportDim B M = d) :
    Module.supportDim B (M ⧸ (maximalIdeal B).powerTorsion M) = d := by
  have hmax := ((maximalIdeal B).powerTorsion M).supportDim_eq_max_quotient
  have hle : Module.supportDim B ((maximalIdeal B).powerTorsion M) ≤ 0 :=
    supportDim_powerTorsion_maximalIdeal_le_zero
  have hlt : Module.supportDim B ((maximalIdeal B).powerTorsion M) < (d : WithBot ℕ∞) :=
    hle.trans_lt (WithBot.coe_lt_coe.mpr (by exact_mod_cast hd))
  rw [hdim] at hmax
  rcases le_total (Module.supportDim B ((maximalIdeal B).powerTorsion M))
      (Module.supportDim B (M ⧸ (maximalIdeal B).powerTorsion M)) with h | h
  · rw [max_eq_right h] at hmax
    exact hmax.symm
  · rw [max_eq_left h] at hmax
    exact absurd hmax.symm hlt.ne

private lemma powerTorsion_maximalIdeal_eq_top_of_supportDim_le_zero {B M : Type*} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hdim : Module.supportDim B M ≤ 0) :
    (maximalIdeal B).powerTorsion M = ⊤ := by
  rcases subsingleton_or_nontrivial M with hsub | hntr
  · exact Submodule.eq_top_iff'.mpr fun m ↦ by
      rw [Subsingleton.elim m 0]
      exact Submodule.zero_mem _
  have h0 : Module.supportDim B M = 0 :=
    le_antisymm hdim (Module.supportDim_nonneg_of_nontrivial B M)
  have hsupp := support_of_supportDim_eq_zero B M h0
  rw [Module.support_eq_zeroLocus] at hsupp
  have hrad : maximalIdeal B ≤ (Module.annihilator B M).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun p hp_mem ↦ ?_
    obtain ⟨hann, hp⟩ := hp_mem
    have hp_mem' : (⟨p, hp⟩ : PrimeSpectrum B) ∈
        PrimeSpectrum.zeroLocus (Module.annihilator B M) := hann
    rw [hsupp, PrimeSpectrum.mem_zeroLocus] at hp_mem'
    exact hp_mem'
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  refine Submodule.eq_top_iff'.mpr fun m ↦ Ideal.mem_powerTorsion_iff.mpr ⟨k, fun a ha ↦ ?_⟩
  exact Module.mem_annihilator.mp (hk ha) m

private lemma exists_mem_maximalIdeal_isSMulRegular_of_subsingleton_zero {B : Type u} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] {M : Type u} [AddCommGroup M] [Module B M]
    [Module.Finite B M]
    (h0 : Subsingleton ((localCohomology (maximalIdeal B) 0).obj (ModuleCat.of B M))) :
    ∃ x ∈ maximalIdeal B, IsSMulRegular M x := by
  have hpt : (maximalIdeal B).powerTorsion M = ⊥ := by
    rw [← Submodule.subsingleton_iff_eq_bot]
    exact (localCohomology.zeroObjLinearEquiv (maximalIdeal B)
      (ModuleCat.of B M)).symm.toEquiv.subsingleton
  have htor : Submodule.torsionBySet B M (maximalIdeal B) = ⊥ :=
    le_bot_iff.mp (((maximalIdeal B).torsionBySet_le_powerTorsion M).trans hpt.le)
  exact ((maximalIdeal B).one_le_depth_iff_exists_isSMulRegular (ModuleCat.of B M)).mp
    (((maximalIdeal B).one_le_depth_iff_torsionBySet_eq_bot (ModuleCat.of B M)).mpr htor)

end SupportDimHelpers

namespace Module

/-- **Support-dimension descent along a regular element.** Over a Noetherian local ring `(B, 𝔪)`,
for a finitely generated module `M` of finite support Krull dimension `d ≥ 1` and an `M`-regular
element `x ∈ 𝔪`, the quotient `M ⧸ x • ⊤` (`QuotSMulTop x M`) has support Krull dimension
`d - 1`. -/
theorem supportDim_quotSMulTop_eq_sub_one {B M : Type*} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    {x : B} (hx : x ∈ maximalIdeal B) (reg : IsSMulRegular M x)
    {d : ℕ} (hd : 1 ≤ d) (hdim : Module.supportDim B M = d) :
    Module.supportDim B (QuotSMulTop x M) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
  have : Nontrivial M := (Module.supportDim_ne_bot_iff_nontrivial B M).mp (by simp [hdim])
  have : Nontrivial (QuotSMulTop x M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
  obtain ⟨e, he⟩ := Module.exists_supportDim_eq_natCast (R := B) (M := QuotSMulTop x M)
  have hdrop := Module.supportDim_quotSMulTop_succ_eq_supportDim reg hx
  rw [he, hdim] at hdrop
  have hed : e + 1 = d := by exact_mod_cast hdrop
  rw [he, show e = d - 1 by omega]

end Module

/-! ### 3. Grothendieck nonvanishing in dimensions `0`, `1`, and `2` -/

section LowDimNonvanishing

namespace localCohomology

/-- **Grothendieck nonvanishing in support dimension `0`.** Over a Noetherian local ring `(B, 𝔪)`,
if a finitely generated `B`-module `M` has `Module.supportDim B M = 0`, then `H^0_𝔪(M)` is
nontrivial. -/
theorem nontrivial_localCohomology_zero_of_supportDim_eq_zero {B M : Type u} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hdim : Module.supportDim B M = 0) :
    Nontrivial ((_root_.localCohomology (maximalIdeal B) 0).obj (ModuleCat.of B M)) := by
  have : Nontrivial M := (Module.supportDim_ne_bot_iff_nontrivial B M).mp (by simp [hdim])
  have hpt : (maximalIdeal B).powerTorsion M = ⊤ :=
    powerTorsion_maximalIdeal_eq_top_of_supportDim_le_zero hdim.le
  have e : ((_root_.localCohomology (maximalIdeal B) 0).obj (ModuleCat.of B M)) ≃ₗ[B] M :=
    (zeroObjLinearEquiv (maximalIdeal B) (ModuleCat.of B M)).trans
      ((LinearEquiv.ofEq _ _ hpt).trans Submodule.topEquiv)
  exact e.toEquiv.nontrivial_congr.mpr inferInstance

/-- **Grothendieck nonvanishing in support dimension `1`.** Over a Noetherian local ring `(B, 𝔪)`,
if a finitely generated `B`-module `M` has `Module.supportDim B M = 1`, then `H^1_𝔪(M)` is
nontrivial. -/
theorem nontrivial_localCohomology_one_of_supportDim_eq_one {B M : Type u} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hdim : Module.supportDim B M = 1) :
    Nontrivial ((_root_.localCohomology (maximalIdeal B) 1).obj (ModuleCat.of B M)) := by
  let 𝔪 := maximalIdeal B
  let M' := M ⧸ 𝔪.powerTorsion M
  have hdim' : Module.supportDim B M' = 1 :=
    supportDim_quotient_powerTorsion_maximalIdeal_eq le_rfl hdim
  have h0' : Subsingleton ((_root_.localCohomology 𝔪 0).obj (ModuleCat.of B M')) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_zero_quotient_powerTorsion 𝔪 M)
  obtain ⟨x, hx, reg⟩ := exists_mem_maximalIdeal_isSMulRegular_of_subsingleton_zero h0'
  have hdimQ : Module.supportDim B (QuotSMulTop x M') = 0 := by
    simpa using Module.supportDim_quotSMulTop_eq_sub_one hx reg le_rfl hdim'
  have hQ_ntr :
      Nontrivial ((_root_.localCohomology 𝔪 0).obj (ModuleCat.of B (QuotSMulTop x M'))) :=
    nontrivial_localCohomology_zero_of_supportDim_eq_zero hdimQ
  have hS := reg.smulShortComplex_shortExact (M := ModuleCat.of B M')
  have hex := function_exact_map_g_δ 𝔪 hS 0
  have hinj : Function.Injective (δ 𝔪 hS 0) := by
    intro a b hab
    obtain ⟨w, hw⟩ := (hex (a - b)).mp (by rw [map_sub, hab, sub_self])
    have hw0 : w = 0 := @Subsingleton.elim _ h0' w 0
    rw [hw0, map_zero] at hw
    exact sub_eq_zero.mp hw.symm
  have hntr' : Nontrivial ((_root_.localCohomology 𝔪 1).obj (ModuleCat.of B M')) :=
    @Function.Injective.nontrivial _ _ hQ_ntr _ hinj
  exact (quotientPowerTorsionSuccLinearEquiv 𝔪 M 0).toEquiv.nontrivial_congr.mpr
    hntr'

/-- **Grothendieck nonvanishing in support dimension `2`.** Over a Noetherian local ring `(B, 𝔪)`,
if a finitely generated `B`-module `M` has `Module.supportDim B M = 2`, then `H^2_𝔪(M)` is
nontrivial. -/
theorem nontrivial_localCohomology_two_of_supportDim_eq_two {B M : Type u} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hdim : Module.supportDim B M = 2) :
    Nontrivial ((_root_.localCohomology (maximalIdeal B) 2).obj (ModuleCat.of B M)) := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  let 𝔪 := maximalIdeal B
  let M' := M ⧸ 𝔪.powerTorsion M
  have hdim' : Module.supportDim B M' = 2 :=
    supportDim_quotient_powerTorsion_maximalIdeal_eq (by decide) hdim
  have h0' : Subsingleton ((_root_.localCohomology 𝔪 0).obj (ModuleCat.of B M')) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_zero_quotient_powerTorsion 𝔪 M)
  have h2' : Subsingleton ((_root_.localCohomology 𝔪 2).obj (ModuleCat.of B M')) :=
    (quotientPowerTorsionSuccLinearEquiv 𝔪 M 1).symm.toEquiv.subsingleton_congr.mpr
      hnot
  obtain ⟨x, hx, reg_x⟩ := exists_mem_maximalIdeal_isSMulRegular_of_subsingleton_zero h0'
  -- Stabilize `n ↦ range (x ^ n • id)` on the Artinian module `H^1_𝔪(M')`.
  let H1 := (_root_.localCohomology 𝔪 1).obj (ModuleCat.of B M')
  have : IsArtinian B H1 := isArtinian_localCohomology_maximalIdeal 1
  let chain : ℕ →o (Submodule B H1)ᵒᵈ :=
    ⟨fun n ↦ OrderDual.toDual (LinearMap.range (x ^ n • LinearMap.id : H1 →ₗ[B] H1)),
      fun m n hmn a ⟨b, hb⟩ ↦ ⟨x ^ (n - m) • b, by
        dsimp at hb ⊢
        rw [← smul_assoc, smul_eq_mul, ← pow_add, ← hb, add_tsub_cancel_of_le hmn]⟩⟩
  have hev := IsArtinian.eventuallyConst_of_isArtinian chain
  rw [Filter.eventuallyConst_atTop] at hev
  obtain ⟨n₀, hn₀⟩ := hev
  let n₁ : ℕ := max n₀ 1
  let y : B := x ^ n₁
  have hy_mem : y ∈ 𝔪 :=
    Ideal.pow_le_self (by positivity) (Ideal.pow_mem_pow hx n₁)
  have reg_y : IsSMulRegular M' y := reg_x.pow n₁
  have reg_y2 : IsSMulRegular M' (y ^ 2) := reg_y.pow 2
  have hrange_eq : LinearMap.range (y • LinearMap.id : H1 →ₗ[B] H1) =
      LinearMap.range (y ^ 2 • LinearMap.id : H1 →ₗ[B] H1) := by
    have h1 := congrArg OrderDual.ofDual (hn₀ n₁ (le_max_left n₀ 1))
    have h2 := congrArg OrderDual.ofDual
      (hn₀ (2 * n₁) (le_trans (le_max_left n₀ 1) (Nat.le_mul_of_pos_left n₁ (by decide))))
    change LinearMap.range (x ^ n₁ • LinearMap.id : H1 →ₗ[B] H1) =
        LinearMap.range (x ^ n₀ • LinearMap.id : H1 →ₗ[B] H1) at h1
    change LinearMap.range (x ^ (2 * n₁) • LinearMap.id : H1 →ₗ[B] H1) =
        LinearMap.range (x ^ n₀ • LinearMap.id : H1 →ₗ[B] H1) at h2
    rw [show y ^ 2 = x ^ (2 * n₁) by dsimp only [y]; rw [← pow_mul, mul_comm]]
    exact h1.trans h2.symm
  -- Compare `M' / y^2 M' → M' / y M'` on `H^1_𝔪`.
  let N := QuotSMulTop y M'
  let N2 := QuotSMulTop (y ^ 2) M'
  have hle : y ^ 2 • (⊤ : Submodule B M') ≤ y • (⊤ : Submodule B M') := by
    rintro _ ⟨m, -, rfl⟩
    change y ^ 2 • m ∈ y • (⊤ : Submodule B M')
    rw [pow_two, mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  let qLin : N2 →ₗ[B] N := Submodule.factor hle
  have hq_surj : Function.Surjective qLin := Submodule.factor_surjective hle
  let S₁ := (ModuleCat.of B M').smulShortComplex y
  let S₂ := (ModuleCat.of B M').smulShortComplex (y ^ 2)
  have hS₁ : S₁.ShortExact := reg_y.smulShortComplex_shortExact
  have hS₂ : S₂.ShortExact := reg_y2.smulShortComplex_shortExact
  let q : S₂.X₃ ⟶ S₁.X₃ := ModuleCat.ofHom qLin
  have hg₁_surj : Function.Surjective ((_root_.localCohomology 𝔪 1).map S₁.g) := by
    intro z
    have hδ0 : δ 𝔪 hS₁ 1 z = 0 := @Subsingleton.elim _ h2' _ 0
    exact (function_exact_map_g_δ 𝔪 hS₁ 1 z).mp hδ0
  have hg₂_surj : Function.Surjective ((_root_.localCohomology 𝔪 1).map S₂.g) := by
    intro z
    have hδ0 : δ 𝔪 hS₂ 1 z = 0 := @Subsingleton.elim _ h2' _ 0
    exact (function_exact_map_g_δ 𝔪 hS₂ 1 z).mp hδ0
  have hq_comm : S₂.g ≫ q = S₁.g := by
    apply ModuleCat.hom_ext
    ext m
    rfl
  have hHq_bij : Function.Bijective ((_root_.localCohomology 𝔪 1).map q) := by
    refine ⟨?_, fun z ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨w, rfl⟩ := hg₂_surj z
      have hw₁ : ((_root_.localCohomology 𝔪 1).map S₁.g) w = 0 := by
        have hz' : ((_root_.localCohomology 𝔪 1).map S₂.g ≫
            (_root_.localCohomology 𝔪 1).map q) w = 0 := hz
        rwa [← Functor.map_comp, hq_comm] at hz'
      obtain ⟨u, hu⟩ := (function_exact_map_f_map_g 𝔪 hS₁ 1 w).mp hw₁
      have hu_mem : w ∈ LinearMap.range (y • LinearMap.id : H1 →ₗ[B] H1) := by
        refine ⟨u, ?_⟩
        rw [← hu]
        have hmap : (_root_.localCohomology 𝔪 1).map S₁.f = y • 𝟙 H1 := by
          change (_root_.localCohomology 𝔪 1).map (y • 𝟙 (ModuleCat.of B M')) = y • 𝟙 H1
          rw [Functor.map_smul, CategoryTheory.Functor.map_id]
        rw [hmap]
        rfl
      rw [hrange_eq] at hu_mem
      obtain ⟨v, hv⟩ := hu_mem
      have hv_eq : ((_root_.localCohomology 𝔪 1).map S₂.f) v = w := by
        have hmap : (_root_.localCohomology 𝔪 1).map S₂.f = y ^ 2 • 𝟙 H1 := by
          change (_root_.localCohomology 𝔪 1).map (y ^ 2 • 𝟙 (ModuleCat.of B M')) = y ^ 2 • 𝟙 H1
          rw [Functor.map_smul, CategoryTheory.Functor.map_id]
        rw [hmap]
        exact hv
      rw [← hv_eq]
      exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
        (map_f_comp_map_g 𝔪 S₂ 1)) v
    · obtain ⟨w, hw⟩ := hg₁_surj z
      refine ⟨((_root_.localCohomology 𝔪 1).map S₂.g) w, ?_⟩
      change ((_root_.localCohomology 𝔪 1).map S₂.g ≫
        (_root_.localCohomology 𝔪 1).map q) w = z
      rw [← Functor.map_comp, hq_comm]
      exact hw
  -- Build `0 → N →[μ_y] N₂ →[q] N → 0` and deduce `H^0_𝔪(N) ↠ H^1_𝔪(N)`.
  let μLin : N →ₗ[B] N2 :=
    (y • (⊤ : Submodule B M')).liftQ
      ((y ^ 2 • (⊤ : Submodule B M')).mkQ.comp (DistribSMul.toLinearMap B M' y)) fun m hm ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, DistribSMul.toLinearMap_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_smul_pointwise_iff_exists]
        rw [Submodule.mem_smul_pointwise_iff_exists] at hm
        obtain ⟨m₀, -, rfl⟩ := hm
        exact ⟨m₀, Submodule.mem_top, by rw [pow_two, mul_smul]⟩
  have hμ_inj : Function.Injective μLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [LinearMap.mem_ker] at hz
    have hz' : (y ^ 2 • (⊤ : Submodule B M')).mkQ (y • m) = 0 := hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists] at hz'
    obtain ⟨m₀, -, hm₀⟩ := hz'
    rw [pow_two, mul_smul] at hm₀
    have hm_eq : m = y • m₀ := reg_y hm₀.symm
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨m₀, Submodule.mem_top, hm_eq.symm⟩
  have hμq_zero : qLin.comp μLin = 0 := by
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ z
    change qLin (μLin ((y • (⊤ : Submodule B M')).mkQ m)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_pointwise_smul m y (⊤ : Submodule B M') Submodule.mem_top)
  have hμq_exact : Function.Exact μLin qLin := by
    rw [LinearMap.exact_iff]
    refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr hμq_zero)
    intro z hz
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ z
    have hm : (y • (⊤ : Submodule B M')).mkQ m = 0 := hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists] at hm
    obtain ⟨m₀, -, hm₀⟩ := hm
    exact ⟨(y • (⊤ : Submodule B M')).mkQ m₀, congrArg (y ^ 2 • (⊤ : Submodule B M')).mkQ hm₀⟩
  let S₃ := ModuleCat.shortComplexOfCompEqZero μLin qLin hμq_zero
  have hS₃ : S₃.ShortExact := ModuleCat.shortComplex_shortExact S₃ hμq_exact hμ_inj hq_surj
  have hHμ_zero : (_root_.localCohomology 𝔪 1).map S₃.f = 0 := by
    apply ModuleCat.hom_ext
    ext w
    apply hHq_bij.1
    change ((_root_.localCohomology 𝔪 1).map S₃.f ≫ (_root_.localCohomology 𝔪 1).map S₃.g) w =
      ((_root_.localCohomology 𝔪 1).map S₃.g) 0
    rw [← Functor.map_comp, S₃.zero, Functor.map_zero, map_zero]
    rfl
  have hδ₃_surj : Function.Surjective (δ 𝔪 hS₃ 0) := fun w ↦ by
    have hw : ((_root_.localCohomology 𝔪 1).map S₃.f) w = 0 := by rw [hHμ_zero]; rfl
    exact (function_exact_δ_map_f 𝔪 hS₃ 0 w).mp hw
  -- Thus `H^1_𝔪(N)` is finitely generated over `B`, and hence so is `H^1_𝔪(N')`.
  have : Module.Finite B ((_root_.localCohomology 𝔪 0).obj (ModuleCat.of B N)) := by
    have hfg : (𝔪.powerTorsion N).FG := IsNoetherian.noetherian _
    exact Module.Finite.equiv
      (zeroObjLinearEquiv 𝔪 (ModuleCat.of B N)).symm
  have : Module.Finite B ((_root_.localCohomology 𝔪 1).obj (ModuleCat.of B N)) :=
    Module.Finite.of_surjective (δ 𝔪 hS₃ 0).hom hδ₃_surj
  have hdimN : Module.supportDim B N = 1 := by
    simpa using Module.supportDim_quotSMulTop_eq_sub_one hy_mem reg_y (by decide) hdim'
  let N' := N ⧸ 𝔪.powerTorsion N
  have hdimN' : Module.supportDim B N' = 1 :=
    supportDim_quotient_powerTorsion_maximalIdeal_eq le_rfl hdimN
  have : Module.Finite B ((_root_.localCohomology 𝔪 1).obj (ModuleCat.of B N')) :=
    Module.Finite.equiv (quotientPowerTorsionSuccLinearEquiv 𝔪 N 0)
  have hH1_prim : (⊤ : Submodule B ((_root_.localCohomology 𝔪 1).obj (ModuleCat.of B N'))) ≤
      𝔪.primaryComponent ((_root_.localCohomology 𝔪 1).obj (ModuleCat.of B N')) := by
    rw [← Ideal.powerTorsion_eq_primaryComponent, powerTorsion_obj_eq_top]
  obtain ⟨L, hL⟩ := 𝔪.exists_le_torsionBySet_pow_of_le_primaryComponent
    Module.Finite.fg_top hH1_prim
  -- Pick `N'`-regular `z ∈ 𝔪` and inject `N' / z^{L+1} N' ↪ H^1_𝔪(N')`.
  have h0N' : Subsingleton ((_root_.localCohomology 𝔪 0).obj (ModuleCat.of B N')) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_zero_quotient_powerTorsion 𝔪 N)
  obtain ⟨z, hz, reg_z⟩ := exists_mem_maximalIdeal_isSMulRegular_of_subsingleton_zero h0N'
  have hzL1_mem : z ^ (L + 1) ∈ 𝔪 :=
    Ideal.pow_le_self (Nat.succ_ne_zero L) (Ideal.pow_mem_pow hz (L + 1))
  have reg_zL1 : IsSMulRegular N' (z ^ (L + 1)) := reg_z.pow (L + 1)
  let Q := QuotSMulTop (z ^ (L + 1)) N'
  have hdimQ : Module.supportDim B Q = 0 := by
    simpa using Module.supportDim_quotSMulTop_eq_sub_one hzL1_mem reg_zL1 le_rfl hdimN'
  have hQ_pt : 𝔪.powerTorsion Q = ⊤ :=
    powerTorsion_maximalIdeal_eq_top_of_supportDim_le_zero hdimQ.le
  have hSz := reg_zL1.smulShortComplex_shortExact (M := ModuleCat.of B N')
  let eQ : Q ≃ₗ[B] ((_root_.localCohomology 𝔪 0).obj ((ModuleCat.of B N').smulShortComplex
      (z ^ (L + 1))).X₃) :=
    ((Submodule.topEquiv (R := B) (M := Q)).symm.trans
      (LinearEquiv.ofEq _ _ hQ_pt.symm)).trans
      (zeroObjLinearEquiv 𝔪 (ModuleCat.of B Q)).symm
  have hδz_inj : Function.Injective (δ 𝔪 hSz 0) := by
    intro a b hab
    obtain ⟨w, hw⟩ := (function_exact_map_g_δ 𝔪 hSz 0 (a - b)).mp
      (by rw [map_sub, hab, sub_self])
    have hw0 : w = 0 := @Subsingleton.elim _ h0N' w 0
    rw [hw0, map_zero] at hw
    exact sub_eq_zero.mp hw.symm
  have hzL_kill_Q : ∀ q : Q, z ^ L • q = 0 := fun q ↦ by
    apply eQ.injective
    apply hδz_inj
    rw [map_zero, map_zero, map_smul, map_smul]
    exact (Submodule.mem_torsionBySet_iff _ _).mp (hL Submodule.mem_top)
      ⟨z ^ L, Ideal.pow_mem_pow hz L⟩
  have hsmul_top : z • (⊤ : Submodule B N') = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hu0 : (z ^ (L + 1) • (⊤ : Submodule B N')).mkQ (z ^ L • u) = 0 := by
      have hq0 := hzL_kill_Q ((z ^ (L + 1) • (⊤ : Submodule B N')).mkQ u)
      rwa [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul] at hq0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists] at hu0
    obtain ⟨v, -, hv⟩ := hu0
    rw [pow_succ, mul_smul] at hv
    have huv : u = z • v := (reg_z.pow L) hv.symm
    rw [huv]
    exact Submodule.smul_mem_pointwise_smul v z (⊤ : Submodule B N') Submodule.mem_top
  have : Nontrivial N' := (Module.supportDim_ne_bot_iff_nontrivial B N').mp (by simp [hdimN'])
  have : Nontrivial (QuotSMulTop z N') := nontrivial_quotSMulTop_of_mem_maximalIdeal N' hz
  have : Subsingleton (QuotSMulTop z N') := Submodule.Quotient.subsingleton_iff.mpr hsmul_top
  exact false_of_nontrivial_of_subsingleton (QuotSMulTop z N')

end localCohomology

end LowDimNonvanishing

/-! ### 4. Dimension-≤-1 cohomological characterization -/

section DimensionLeOne

private lemma false_of_supportDim_eq_add_two_of_forall_gt_one_isZero {B : Type u} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] :
    ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M],
      Module.supportDim B M = (k + 2 : ℕ) →
      (∀ i > 1, Subsingleton ((localCohomology (maximalIdeal B) i).obj (ModuleCat.of B M))) →
      False
  | 0, M, _, _, _, hdim, h => by
    have := localCohomology.nontrivial_localCohomology_two_of_supportDim_eq_two hdim
    have := h 2 (by decide)
    exact false_of_nontrivial_of_subsingleton
      ((localCohomology (maximalIdeal B) 2).obj (ModuleCat.of B M))
  | k + 1, M, _, _, _, hdim, h => by
    let 𝔪 := maximalIdeal B
    let M' := M ⧸ 𝔪.powerTorsion M
    have hdim' : Module.supportDim B M' = (k + 3 : ℕ) :=
      supportDim_quotient_powerTorsion_maximalIdeal_eq (by omega) hdim
    have h0' : Subsingleton ((localCohomology 𝔪 0).obj (ModuleCat.of B M')) :=
      ModuleCat.isZero_iff_subsingleton.mp (localCohomology.isZero_zero_quotient_powerTorsion 𝔪 M)
    obtain ⟨x, hx, reg⟩ := exists_mem_maximalIdeal_isSMulRegular_of_subsingleton_zero h0'
    have hvan' : ∀ i > 1, Subsingleton ((localCohomology 𝔪 i).obj (ModuleCat.of B M')) := by
      intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact (localCohomology.quotientPowerTorsionSuccLinearEquiv 𝔪
        M j).symm.toEquiv.subsingleton_congr.mpr (h (j + 1) hi)
    have hdimQ : Module.supportDim B (QuotSMulTop x M') = (k + 2 : ℕ) := by
      simpa using Module.supportDim_quotSMulTop_eq_sub_one hx reg (by omega) hdim'
    have hvanQ : ∀ i > 1,
        Subsingleton ((localCohomology 𝔪 i).obj (ModuleCat.of B (QuotSMulTop x M'))) := by
      intro i hi
      have hS := reg.smulShortComplex_shortExact (M := ModuleCat.of B M')
      have h1 : Subsingleton ((localCohomology 𝔪 i).obj (ModuleCat.of B M')) := hvan' i hi
      have h2 : Subsingleton ((localCohomology 𝔪 (i + 1)).obj (ModuleCat.of B M')) :=
        hvan' (i + 1) (by omega)
      refine ⟨fun a b ↦ ?_⟩
      have hδ : localCohomology.δ 𝔪 hS i (a - b) = 0 := @Subsingleton.elim _ h2 _ 0
      obtain ⟨w, hw⟩ := (localCohomology.function_exact_map_g_δ 𝔪 hS i (a - b)).mp hδ
      have hw0 : w = 0 := @Subsingleton.elim _ h1 w 0
      rw [hw0, map_zero] at hw
      exact sub_eq_zero.mp hw.symm
    exact false_of_supportDim_eq_add_two_of_forall_gt_one_isZero k (QuotSMulTop x M') hdimQ hvanQ

namespace Module

/-- **Dimension-`≤ 1` cohomological characterization for modules (Brodmann–Sharp, Thm. 6.1.2 /
`dim ≤ 1` case).** Over a Noetherian local ring `(B, 𝔪)`, if `M` is finitely generated and
`H^i_𝔪(M) = 0` for all `i > 1`, then `Module.supportDim B M ≤ 1`. -/
theorem supportDim_le_one_of_forall_gt_one_isZero {B M : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    (h : ∀ i > 1, Subsingleton ((localCohomology (maximalIdeal B) i).obj (ModuleCat.of B M))) :
    Module.supportDim B M ≤ 1 := by
  rcases subsingleton_or_nontrivial M with hsub | hntr
  · rw [Module.supportDim_eq_bot_of_subsingleton]
    exact bot_le
  obtain ⟨d, hd⟩ := Module.exists_supportDim_eq_natCast (R := B) (M := M)
  by_contra hgt
  rw [hd] at hgt
  have hd2 : 2 ≤ d := by
    by_contra hd1
    exact hgt (by exact_mod_cast (by omega : d ≤ 1))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2
  exact false_of_supportDim_eq_add_two_of_forall_gt_one_isZero k M hd h

end Module

namespace IsLocalRing

/-- **Dimension-`≤ 1` cohomological characterization for Noetherian local rings.** If `(B, 𝔪)` is a
Noetherian local ring with `H^i_𝔪(B) = 0` for all `i > 1`, then `ringKrullDim B ≤ 1`. -/
theorem ringKrullDim_le_one_of_forall_gt_one_isZero {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B]
    (h : ∀ i > 1, Subsingleton ((localCohomology (maximalIdeal B) i).obj (ModuleCat.of B B))) :
    ringKrullDim B ≤ 1 := by
  rw [← Module.supportDim_self_eq_ringKrullDim]
  exact Module.supportDim_le_one_of_forall_gt_one_isZero h

end IsLocalRing

end DimensionLeOne

/-! ### 5. Concrete `[Nontrivial]` witnesses in dimensions `0`, `1`, and `2` -/

section Witnesses

namespace localCohomology

/-- **Dimension-`0` witness on `ZMod 4`.** Over the Artinian local ring `ZMod (2 ^ 2) = ZMod 4`,
`ringKrullDim (ZMod 4) = 0`, `H^0_𝔪(ZMod 4)` is Artinian and nontrivial, and `H^i_𝔪(ZMod 4) = 0`
for all `i > 0`. -/
theorem localCohomology_witness_zmod_four :
    let _ : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
    Nontrivial (ZMod 4) ∧ ringKrullDim (ZMod 4) = 0 ∧
      IsArtinian (ZMod 4)
        ((_root_.localCohomology (maximalIdeal (ZMod 4)) 0).obj (ModuleCat.of (ZMod 4) (ZMod 4))) ∧
      Nontrivial
        ((_root_.localCohomology (maximalIdeal (ZMod 4)) 0).obj (ModuleCat.of (ZMod 4) (ZMod 4))) ∧
      ∀ i > 0, Subsingleton
        ((_root_.localCohomology (maximalIdeal (ZMod 4)) i).obj
          (ModuleCat.of (ZMod 4) (ZMod 4))) := by
  intro _
  have hdim : ringKrullDim (ZMod 4) = 0 :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  have hsupp : Module.supportDim (ZMod 4) (ZMod 4) = 0 :=
    (Module.supportDim_self_eq_ringKrullDim (ZMod 4)).trans hdim
  refine ⟨inferInstance, hdim, isArtinian_localCohomology_maximalIdeal 0,
    nontrivial_localCohomology_zero_of_supportDim_eq_zero hsupp, fun i hi ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact ModuleCat.isZero_iff_subsingleton.mp
    (isZero_succ_of_le_maximalIdeal_of_isArtinianRing le_rfl j
      (ModuleCat.of (ZMod 4) (ZMod 4)))

/-- **Dimension-`0` witness on `ℤ ⧸ (4)`.** Equipped with its canonical local-ring structure,
`R₀ = ℤ ⧸ Ideal.span {(4 : ℤ)}` satisfies `Nontrivial R₀`, `ringKrullDim R₀ = 0`, and
`Nontrivial (H^0_𝔪(R₀))`. -/
theorem localCohomology_witness_quotient_four_int :
    let R₀ := ℤ ⧸ Ideal.span {(4 : ℤ)}
    let _ : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
    let _ : IsLocalRing R₀ := (Int.quotientSpanNatEquivZMod 4).symm.isLocalRing
    Nontrivial R₀ ∧ ringKrullDim R₀ = 0 ∧
      Nontrivial ((_root_.localCohomology (maximalIdeal R₀) 0).obj (ModuleCat.of R₀ R₀)) := by
  intro R₀ _ _
  have e : R₀ ≃+* ZMod 4 := Int.quotientSpanNatEquivZMod 4
  have hdim : ringKrullDim R₀ = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv e]
    exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  have hsupp : Module.supportDim R₀ R₀ = 0 :=
    (Module.supportDim_self_eq_ringKrullDim R₀).trans hdim
  exact ⟨e.toEquiv.nontrivial, hdim, nontrivial_localCohomology_zero_of_supportDim_eq_zero hsupp⟩

/-- **Dimension-`1` witness on `ℤ_{(2)}`.** Over `R₁ = Localization.AtPrime (Ideal.span {(2 : ℤ)})`,
`R₁` is a `1`-dimensional Noetherian local domain (`ringKrullDim R₁ = 1`), `H^0_𝔪(R₁) = 0`,
`H^1_𝔪(R₁)` is Artinian and nontrivial, and `H^i_𝔪(R₁) = 0` for all `i > 1`. -/
theorem localCohomology_witness_localization_two_int :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime Int.prime_two
    let R₁ := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    Nontrivial R₁ ∧ ringKrullDim R₁ = 1 ∧
      Subsingleton ((_root_.localCohomology (maximalIdeal R₁) 0).obj (ModuleCat.of R₁ R₁)) ∧
      IsArtinian R₁ ((_root_.localCohomology (maximalIdeal R₁) 1).obj (ModuleCat.of R₁ R₁)) ∧
      Nontrivial ((_root_.localCohomology (maximalIdeal R₁) 1).obj (ModuleCat.of R₁ R₁)) ∧
      ∀ i > 1, Subsingleton
        ((_root_.localCohomology (maximalIdeal R₁) i).obj (ModuleCat.of R₁ R₁)) := by
  intro _ R₁
  have hdim : ringKrullDim R₁ = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Ideal.span {(2 : ℤ)}) R₁]
    have hht : (Ideal.span {(2 : ℤ)}).height = 1 :=
      Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero (by decide)) Int.prime_two.not_isUnit
    exact WithBot.coe_eq_one.mpr hht
  have hsupp : Module.supportDim R₁ R₁ = 1 :=
    (Module.supportDim_self_eq_ringKrullDim R₁).trans hdim
  have hmax : maximalIdeal R₁ = Ideal.span {(2 : R₁)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton, map_ofNat]
  have h0 : Subsingleton
      ((_root_.localCohomology (maximalIdeal R₁) 0).obj (ModuleCat.of R₁ R₁)) := by
    have h2ne : (2 : R₁) ≠ 0 := fun h0 ↦ absurd (IsLocalization.injective R₁
      (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
      (show algebraMap ℤ R₁ 2 = algebraMap ℤ R₁ 0 by simpa using h0)) (by decide)
    have hpt : (maximalIdeal R₁).powerTorsion R₁ = ⊥ := by
      rw [eq_bot_iff]; intro x hx; obtain ⟨n, hn⟩ := Ideal.mem_powerTorsion_iff.mp hx
      have hmul := hn ((2 : R₁) ^ n) (by
        rw [hmax, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
      rw [smul_eq_mul, mul_eq_zero] at hmul
      exact (Submodule.mem_bot R₁).mpr (hmul.resolve_left (pow_ne_zero n h2ne))
    have : Subsingleton ((maximalIdeal R₁).powerTorsion R₁) := hpt ▸ inferInstance
    exact (zeroObjLinearEquiv (maximalIdeal R₁)
      (ModuleCat.of R₁ R₁)).toEquiv.subsingleton
  refine ⟨inferInstance, hdim, h0, isArtinian_localCohomology_maximalIdeal 1,
    nontrivial_localCohomology_one_of_supportDim_eq_one hsupp, fun i hi ↦ ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
  rw [hj, hmax]
  exact ModuleCat.isZero_iff_subsingleton.mp
    (isZero_principal_add_two_of_isNoetherianRing (2 : R₁) j
      (ModuleCat.of R₁ R₁))

/-- **Dimension-`2` sharpness witness on `ℚ⟦X₀, X₁⟧`.** Over `R₂ = MvPowerSeries (Fin 2) ℚ`,
`ringKrullDim R₂ = 2`, `H^2_𝔪(R₂)` is Artinian and nontrivial, and consequently `H^i_𝔪(R₂)` cannot
vanish for all `i > 1`. -/
theorem localCohomology_witness_mvPowerSeries_fin_two_rat :
    let R₂ := MvPowerSeries (Fin 2) ℚ
    Nontrivial R₂ ∧ ringKrullDim R₂ = 2 ∧
      IsArtinian R₂ ((_root_.localCohomology (maximalIdeal R₂) 2).obj (ModuleCat.of R₂ R₂)) ∧
      Nontrivial ((_root_.localCohomology (maximalIdeal R₂) 2).obj (ModuleCat.of R₂ R₂)) := by
  intro R₂
  have hdim : ringKrullDim R₂ = 2 := by
    rw [MvPowerSeries.ringKrullDim_of_field ℚ]; simp
  exact ⟨inferInstance, hdim, isArtinian_localCohomology_maximalIdeal 2,
    nontrivial_localCohomology_two_of_supportDim_eq_two
      ((Module.supportDim_self_eq_ringKrullDim R₂).trans hdim)⟩

end localCohomology

end Witnesses

end
