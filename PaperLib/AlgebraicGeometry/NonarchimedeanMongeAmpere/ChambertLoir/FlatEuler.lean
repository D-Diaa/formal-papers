module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.CoherentMumford
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.Homology.EulerCharacteristic.Fiber
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FlasqueLeray
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Homology.EulerCharacteristic.Basic
import TauCeti.Algebra.Homology.ModuleCat.FiniteFreeResolution
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Flat
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
import TauCeti.RingTheory.Flat.Pi

/-!
# Flatness of Invertible-Sheaf Čech Complexes and Invariance of Fiber Euler Characteristics

For a projective flat scheme `𝒳` over a commutative valuation domain `R` and any invertible sheaf
`ℒ` on `𝒳`:
1. Every stalk of `ℒ` is flat over `R` (`moduleFlat_stalk_of_invertibleSheaf`).
2. Using a `ULift (Fin n₀)`-indexed finite affine open cover of `𝒳`, the extended ordered Čech
   complex `K` of `ℒ` is bounded in `[0, n₀]`, degreewise flat over `R`, with coherent cohomology
   (`ProjOkaCoherence.moduleIsCoherent_cohomology_of_isProjective_flat`), and computes
   `Cohomology (g^* ℒ) q` on every field base change `Y = 𝒳 ×_R Spec k`.
3. Passing to a finite projective model `P ⟶ K`
   (`CoherentMumford.exists_quasiIso_finite_projective`) and using local constancy of the fiber
   homology Euler characteristic on `PrimeSpectrum R`
   (`CochainComplex.isLocallyConstant_homologyEulerChar_fiber`), we prove that
   `eulerCharBelow k₁ Y₁ (g₁^* ℒ) (m₁ + 1) = eulerCharBelow k₂ Y₂ (g₂^* ℒ) (m₂ + 1)` for any two
   field base changes and any cutoffs above the topological Krull dimensions of `Y₁` and `Y₂`.
-/

public section

open CategoryTheory Limits HomologicalComplex Opposite TopologicalSpace
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

universe u

namespace AlgebraicGeometry.FlatEuler

section StalkFlatness

/-- Every stalk of an invertible sheaf on a scheme flat over `Spec R` is a flat `R`-module. -/
theorem moduleFlat_stalk_of_invertibleSheaf {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] [Flat (𝒳 ↘ Spec (.of R))] (ℒ : InvertibleSheaf 𝒳) (x : 𝒳) :
    Module.Flat R (ℒ.obj.presheaf.stalk x) := by
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj x
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let _ : Algebra R Γ(𝒳, W) :=
    ((𝒳.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  have hFl : ((𝒳.baseRingToStructurePresheaf R).app (op W)).hom.Flat := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    exact flat_of_isAffineOpen (R := R) W hW
  have _ : Module.Flat R Γ(𝒳, W) := RingHom.flat_algebraMap_iff.mp hFl
  have _ : IsScalarTower R Γ(𝒳, W) Γ(ℒ.obj, W) := IsScalarTower.of_compHom _ _ _
  let e := (Scheme.Modules.trivializationCoordinate ℒ.obj t (homOfLE hWV)).restrictScalars R
  have _ : Module.Flat R Γ(ℒ.obj, W) := Module.Flat.of_linearEquiv e
  exact Scheme.Modules.flat_stalk_of_flat_sections R ℒ.obj hW ⟨x, hxW⟩

end StalkFlatness

section OrderedCechAndExtend

private noncomputable def mapExtendIso {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c) (e : c.Embedding c') :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e := by
  classical
  refine HomologicalComplex.Hom.isoOfComponents (fun i' ↦ ?_) (fun i' j' _ ↦ ?_)
  · by_cases hi : ∃ i, e.f i = i'
    · exact F.mapIso (K.extendXIso e hi.choose_spec) ≪≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi.choose_spec).symm
    · exact (F.map_isZero (K.isZero_extend_X e i' (by simpa using hi))).iso
        (((F.mapHomologicalComplex c).obj K).isZero_extend_X e i' (by simpa using hi))
  · by_cases hi : ∃ i, e.f i = i'
    · by_cases hj : ∃ j, e.f j = j'
      · simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d,
          hi, hj, ↓reduceDIte, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
        rw [K.extend_d_eq e hi.choose_spec hj.choose_spec,
          ((F.mapHomologicalComplex c).obj K).extend_d_eq e hi.choose_spec hj.choose_spec]
        simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
        simp only [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp,
          Functor.mapHomologicalComplex_obj_d]
      · simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d,
          hj, ↓reduceDIte]
        have hzj := ((F.mapHomologicalComplex c).obj K).isZero_extend_X e j' (by simpa using hj)
        exact hzj.eq_of_tgt _ _
    · simp only [Functor.mapHomologicalComplex_obj_X, hi, ↓reduceDIte]
      have hzi := F.map_isZero (K.isZero_extend_X e i' (by simpa using hi))
      exact hzi.eq_of_src _ _

private lemma flat_strictMonoCechComplex_X {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] [Flat (𝒳 ↘ Spec (.of R))] {ι : Type u} [Finite ι]
    [LinearOrder ι] (U : ι → 𝒳.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (ℒ : InvertibleSheaf 𝒳) (n : ℕ) :
    Module.Flat R
      (((strictMonoCechComplexFunctor U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj)).X n) := by
  let P := (Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj
  have hP (s : Finset ι) (hs : s.Nonempty) : Module.Flat R (P.obj (op (s.inf U))) :=
    Scheme.Modules.flat_sections_of_flat_stalk R ℒ.obj (hU s hs) fun x ↦
      moduleFlat_stalk_of_invertibleSheaf (R := R) ℒ x.1
  have hfac (a : {a : Fin (n + 1) → ι // StrictMono a}) :
      Module.Flat R (P.obj (op (∏ᶜ fun j ↦ U (a.1 j)))) :=
    CompleteLattice.finite_product_of_forall_finset_inf
      (p := fun W ↦ Module.Flat R (P.obj (op W))) U hP a.1
  let e : ((strictMonoCechComplexFunctor U).obj P).X n ≅
      ∏ᶜ fun a : {a : Fin (n + 1) → ι // StrictMono a} ↦
        P.obj (op (∏ᶜ fun j ↦ U (a.1 j))) :=
    IsLimit.conePointUniqueUpToIso (isLimitStrictMonoCechComplexFan U P n) (productIsProduct _)
  exact Module.Flat.of_linearEquiv (e ≪≫ ModuleCat.piIsoPi _).toLinearEquiv

private noncomputable def extendScalarsCompObjIso {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] (f : R →+* S) (g : S →+* T) (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex (.up ℤ)).obj P ≅
      ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℤ)).obj
        (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj P) :=
  (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm (.up ℤ)).symm.app P

private lemma homologyEulerChar_extendScalars_comp_field {R : Type u} [CommRing R]
    {k₁ k₂ : Type u} [Field k₁] [Field k₂] (f : R →+* k₁) (g : k₁ →+* k₂)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] :
    (((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex (.up ℤ)).obj P).homologyEulerChar =
      (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj P).homologyEulerChar := by
  let P₁ := ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj P
  rw [HomologicalComplex.homologyEulerChar_eq_of_iso (extendScalarsCompObjIso f g P)]
  let _ : Algebra k₁ k₂ := g.toAlgebra
  let G := ModuleCat.extendScalars.{u, u, u} (algebraMap k₁ k₂)
  have _ := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k₁ k₂))
  have _ : G.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels G
  let F := G.mapHomologicalComplex (.up ℤ)
  have hdim (i : ℤ) :
      Module.finrank k₂ ((F.obj P₁).homology i) = Module.finrank k₁ (P₁.homology i) := by
    let e := ((P₁.sc i).mapHomologyIso G).toLinearEquiv ≪≫ₗ
      (ModuleCat.extendScalarsAlgebraMapIso (S := k₂) (P₁.homology i)).toLinearEquiv
    change Module.finrank k₂ ((P₁.sc i).map G).homology = Module.finrank k₁ (P₁.homology i)
    rw [e.finrank_eq, Module.finrank_baseChange]
  have hP1_zero (i : ℤ) (hi : i ∉ Finset.Icc a b) : IsZero (P₁.X i) :=
    (ModuleCat.extendScalars f).map_isZero (P.isZero_X_of_notMem_Icc a b hi)
  have hsub1 : (GradedObject.finrankSupport fun i : ℤ ↦ (F.obj P₁).homology i) ⊆
      Finset.Icc a b := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro i hi
    exact ModuleCat.finrank_eq_zero_of_isZero
      (ShortComplex.isZero_homology_of_isZero_X₂ _
        (G.map_isZero (hP1_zero i fun h ↦ hi (Finset.mem_coe.2 h))))
  have hsub2 : (GradedObject.finrankSupport fun i : ℤ ↦ P₁.homology i) ⊆ Finset.Icc a b := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro i hi
    exact ModuleCat.finrank_eq_zero_of_isZero
      (ShortComplex.isZero_homology_of_isZero_X₂ _ (hP1_zero i fun h ↦ hi (Finset.mem_coe.2 h)))
  change (F.obj P₁).homologyEulerChar = P₁.homologyEulerChar
  rw [HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
      (F.obj P₁) (Finset.Icc a b) hsub1,
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
      P₁ (Finset.Icc a b) hsub2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hdim i]

end OrderedCechAndExtend

section FiberEulerInvariance

/-- **Cohomology and base change Euler-characteristic invariance**: for any invertible sheaf `ℒ` on
a projective flat scheme `𝒳` over a valuation domain `R`, and any two field base changes
`Y₁ = 𝒳 ×_R Spec k₁` and `Y₂ = 𝒳 ×_R Spec k₂`, the Euler characteristic of `g₁^* ℒ` on `Y₁`
equals the Euler characteristic of `g₂^* ℒ` on `Y₂` once truncated above their topological Krull
dimensions. -/
theorem eulerCharBelow_baseChange_eq {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] [𝒳.IsProjectiveOver R]
    [Flat (𝒳 ↘ Spec (.of R))] (ℒ : InvertibleSheaf 𝒳)
    (k₁ : Type u) [Field k₁] [Algebra R k₁] {Y₁ : Scheme.{u}} [Y₁.Over (Spec (.of k₁))]
    {g₁ : Y₁ ⟶ 𝒳}
    (H₁ : IsPullback g₁ (Y₁ ↘ Spec (.of k₁)) (𝒳 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R k₁))))
    (k₂ : Type u) [Field k₂] [Algebra R k₂] {Y₂ : Scheme.{u}} [Y₂.Over (Spec (.of k₂))]
    {g₂ : Y₂ ⟶ 𝒳}
    (H₂ : IsPullback g₂ (Y₂ ↘ Spec (.of k₂)) (𝒳 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R k₂))))
    {m₁ m₂ : ℕ} [NoetherianSpace Y₁] [NoetherianSpace Y₂]
    (hm₁ : topologicalKrullDim Y₁ ≤ m₁) (hm₂ : topologicalKrullDim Y₂ ≤ m₂) :
    Scheme.Modules.eulerCharBelow k₁ Y₁ ((Scheme.Modules.pullback g₁).obj ℒ.obj) (m₁ + 1) =
      Scheme.Modules.eulerCharBelow k₂ Y₂ ((Scheme.Modules.pullback g₂).obj ℒ.obj) (m₂ + 1) := by
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := by
    rw [← Limits.terminal.comp_from (𝒳 ↘ Spec (.of R))]
    exact inferInstanceAs (IsSeparated ((𝒳 ↘ Spec (.of R)) ≫ terminal.from (Spec (.of R))))
  let 𝒰 := 𝒳.affineCover.finiteSubcover
  let _ : Fintype 𝒰.I₀ := Fintype.ofFinite 𝒰.I₀
  let n₀ := Fintype.card 𝒰.I₀
  let ι := ULift.{u} (Fin n₀)
  let _ : LinearOrder ι := LinearOrder.lift' ULift.down ULift.down_injective
  let eIdx : ι ≃ 𝒰.I₀ := Equiv.ulift.trans (Fintype.equivFin 𝒰.I₀).symm
  let U : ι → 𝒳.Opens := fun i ↦ (𝒰.f (eIdx i)).opensRange
  have hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U) := fun s hs ↦
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f (eIdx i))
  have hcover : ⨆ i, U i = ⊤ := by
    rw [← 𝒰.iSup_opensRange]
    exact eIdx.surjective.iSup_comp fun j ↦ (𝒰.f j).opensRange
  let Psh := (Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj
  let C_sm := (strictMonoCechComplexFunctor U).obj Psh
  let eNat : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ) :=
    ComplexShape.embeddingUpNat
  let K : CochainComplex (ModuleCat.{u} R) ℤ := C_sm.extend eNat
  have hcard : Nat.card ι = n₀ := by simp [ι]
  have hK_ge : K.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact C_sm.isZero_extend_X eNat i fun n hn ↦ by
      have : (n : ℤ) = i := hn.symm ▸ rfl
      omega
  have hK_le : K.IsStrictlyLE (n₀ : ℤ) := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    by_cases hex : ∃ n : ℕ, eNat.f n = i
    · obtain ⟨n, hn⟩ := hex
      have hn' : n₀ ≤ n := by
        have : (n : ℤ) = i := hn.symm ▸ rfl
        omega
      have hz : IsZero (C_sm.X n) :=
        isZero_strictMonoCechComplexFunctor_obj_X U (hcard.symm ▸ hn') Psh
      exact hz.of_iso (C_sm.extendXIso eNat hn)
    · exact C_sm.isZero_extend_X eNat i (by simpa using hex)
  have hK_flat (i : ℤ) : Module.Flat R (K.X i) := by
    by_cases hex : ∃ n : ℕ, eNat.f n = i
    · obtain ⟨n, hn⟩ := hex
      have _ := flat_strictMonoCechComplex_X (R := R) U hU ℒ n
      exact Module.Flat.of_linearEquiv (C_sm.extendXIso eNat hn).toLinearEquiv
    · have hz := ModuleCat.subsingleton_of_isZero (C_sm.isZero_extend_X eNat i (by simpa using hex))
      infer_instance
  have hK_coh (i : ℤ) : Module.IsCoherent R (K.homology i) := by
    by_cases hex : ∃ n : ℕ, eNat.f n = i
    · obtain ⟨n, hn⟩ := hex
      have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
      have _ : ℒ.obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℒ.obj)
      have _ : ℒ.obj.IsCoherent := inferInstance
      have _ : Module.IsCoherent R (Cohomology ℒ.obj n) :=
        moduleIsCoherent_cohomology_of_isProjective_flat ℒ.obj n
      let e1 : K.homology i ≅ C_sm.homology n := C_sm.extendHomologyIso eNat hn
      let e2 : C_sm.homology n ≅ ((cechComplexFunctor U).obj Psh).homology n :=
        ((strictMonoCechComplexHomotopyEquiv U Psh).toHomologyIso n).symm
      let e3 := (Scheme.Modules.homologyCechComplexLinearEquiv (S := CommRingCat.of R)
        U hU hcover ℒ.obj n).symm
      exact Module.IsCoherent.of_equiv (e1.toLinearEquiv ≪≫ₗ e2.toLinearEquiv ≪≫ₗ e3.symm).symm
    · have hz : IsZero (K.homology i) :=
        (C_sm.extend_exactAt eNat i (by simpa using hex)).isZero_homology
      have _ := ModuleCat.subsingleton_of_isZero hz
      have _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
      exact Module.IsCoherent.of_subsingleton R (K.homology i)
  obtain ⟨P, ψ, _, _, hPfinproj, hψ, hψ_bc⟩ :=
    CoherentMumford.exists_quasiIso_finite_projective K 0 (n₀ : ℤ) hK_flat hK_coh
  have hcomp_euler (k : Type u) [Field k] [Algebra R k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
      {g : Y ⟶ 𝒳}
      (H : IsPullback g (Y ↘ Spec (.of k)) (𝒳 ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R k))))
      [NoetherianSpace Y] {m : ℕ} (hm : topologicalKrullDim Y ≤ m) :
      Scheme.Modules.eulerCharBelow k Y ((Scheme.Modules.pullback g).obj ℒ.obj) (m + 1) =
        (((ModuleCat.extendScalars (algebraMap R k)).mapHomologicalComplex
          (.up ℤ)).obj P).homologyEulerChar := by
    let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R k)
    let P_k := (F.mapHomologicalComplex (.up ℤ)).obj P
    let K_k := (F.mapHomologicalComplex (.up ℤ)).obj K
    have _ : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map ψ) :=
      hψ_bc k (algebraMap R k)
    have heq (q : ℕ) :
        Nonempty (Cohomology ((Scheme.Modules.pullback g).obj ℒ.obj) q ≃ₗ[k]
          P_k.homology (q : ℤ)) := by
      obtain ⟨eC⟩ :=
        nonempty_linearEquiv_homology_extendScalars_cechComplex_cohomology_pullback_of_iSup_eq_top
          H ℒ.obj U hU hcover q
      let eH : (((F.mapHomologicalComplex (.up ℕ)).obj ((cechComplexFunctor U).obj Psh)).homology
          q) ≅ ((F.mapHomologicalComplex (.up ℕ)).obj C_sm).homology q :=
        (F.mapHomotopyEquiv (strictMonoCechComplexHomotopyEquiv U Psh)).toHomologyIso q
      let eExt : ((F.mapHomologicalComplex (.up ℕ)).obj C_sm).extend eNat ≅ K_k :=
        (mapExtendIso F C_sm eNat).symm
      let e1 := eH.toLinearEquiv
      let e2 := (((F.mapHomologicalComplex (.up ℕ)).obj C_sm).extendHomologyIso
        eNat (rfl : eNat.f q = (q : ℤ))).symm.toLinearEquiv
      let e3 := (HomologicalComplex.homologyMapIso eExt (q : ℤ)).toLinearEquiv
      let e4 := (asIso (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (.up ℤ)).map ψ) (q : ℤ))).symm.toLinearEquiv
      exact ⟨eC.symm ≪≫ₗ e1 ≪≫ₗ e2 ≪≫ₗ e3 ≪≫ₗ e4⟩
    have hvan : ∀ q, n₀ < q →
        Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj ℒ.obj) q) := by
      intro q hq
      obtain ⟨e⟩ := heq q
      have hzX : IsZero (P_k.X (q : ℤ)) :=
        F.map_isZero (P.isZero_of_isStrictlyLE (n₀ : ℤ) (q : ℤ) (by omega))
      have hz : IsZero (P_k.homology (q : ℤ)) :=
        ShortComplex.isZero_homology_of_isZero_X₂ _ hzX
      have _ := ModuleCat.subsingleton_of_isZero hz
      exact e.toEquiv.subsingleton_congr.mpr inferInstance
    have hcut_Y :
        Scheme.Modules.eulerCharBelow k Y ((Scheme.Modules.pullback g).obj ℒ.obj) (m + 1) =
          Scheme.Modules.eulerCharBelow k Y ((Scheme.Modules.pullback g).obj ℒ.obj) (n₀ + 1) := by
      have ha (M : Y.Modules) :
          ∀ a b : ℕ, (∀ q, a < q → Subsingleton (Cohomology M q)) → a ≤ b →
            Scheme.Modules.eulerCharBelow k Y M (a + 1) =
              Scheme.Modules.eulerCharBelow k Y M (b + 1) := by
        intro a b ha_van hab
        induction hab with
        | refl => rfl
        | @step b hle ih =>
          rw [Scheme.Modules.eulerCharBelow_succ k M (b + 1), ih]
          have _ := ha_van (b + 1) (Nat.lt_succ_of_le hle)
          simp [Module.finrank_zero_of_subsingleton]
      exact (ha _ m (max m n₀) (fun q hq ↦
          subsingleton_cohomology_of_topologicalKrullDim_le hm _ hq) (le_max_left _ _)).trans
        (ha _ n₀ (max m n₀) hvan (le_max_right _ _)).symm
    rw [hcut_Y]
    have hsub_P : (GradedObject.finrankSupport fun i : ℤ ↦ P_k.homology i) ⊆
        Finset.Icc 0 (n₀ : ℤ) := by
      rw [GradedObject.finrankSupport_subset_iff]
      intro i hi
      exact ModuleCat.finrank_eq_zero_of_isZero
        (ShortComplex.isZero_homology_of_isZero_X₂ _
          (F.map_isZero (P.isZero_X_of_notMem_Icc 0 (n₀ : ℤ) fun h ↦ hi (Finset.mem_coe.2 h))))
    rw [HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
      P_k (Finset.Icc 0 (n₀ : ℤ)) hsub_P]
    have hIcc : Finset.Icc (0 : ℤ) (n₀ : ℤ) = (Finset.range (n₀ + 1)).map Nat.castEmbedding := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
      constructor
      · rintro ⟨hi0, hin⟩
        refine ⟨i.toNat, by omega, by omega⟩
      · rintro ⟨q, hq, rfl⟩
        omega
    have heuler (M : Y.Modules) (n : ℕ) :
        Scheme.Modules.eulerCharBelow k Y M n =
          ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * (Module.finrank k (Cohomology M q) : ℤ) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Scheme.Modules.eulerCharBelow_succ, ih, Finset.sum_range_succ]
    rw [hIcc, Finset.sum_map, heuler]
    simp only [Nat.castEmbedding_apply, ComplexShape.eulerCharSignsUpInt_χ]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    obtain ⟨e⟩ := heq q
    have hsign : ∀ q' : ℕ, ((q' : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ q' := fun q' ↦ by
      induction q' with
      | zero => simp
      | succ q' ih => rw [Nat.cast_succ, Int.negOnePow_add, Units.val_mul, ih, pow_succ]; simp
    rw [e.finrank_eq, hsign q]
    rfl
  have hconst (k : Type u) [Field k] [Algebra R k] :
      (((ModuleCat.extendScalars (algebraMap R k)).mapHomologicalComplex (.up ℤ)).obj
          P).homologyEulerChar =
        (((ModuleCat.extendScalars (algebraMap R (FractionRing R))).mapHomologicalComplex
          (.up ℤ)).obj P).homologyEulerChar := by
    let p : PrimeSpectrum R := ⟨RingHom.ker (algebraMap R k), RingHom.ker_isPrime _⟩
    let _ : p.asIdeal.IsPrime := p.isPrime
    have hfu : p.asIdeal.primeCompl ≤ Submonoid.comap (algebraMap R k) (IsUnit.submonoid k) :=
      fun x hx ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ hx (by simpa [p, RingHom.mem_ker] using h0)
    let f' : p.asIdeal.ResidueField →+* k :=
      Ideal.ResidueField.lift p.asIdeal (algebraMap R k) le_rfl hfu
    have hfac : algebraMap R k = f'.comp (algebraMap R p.asIdeal.ResidueField) := by
      ext r
      exact (Ideal.ResidueField.lift_algebraMap p.asIdeal (algebraMap R k) le_rfl hfu r).symm
    rw [hfac, homologyEulerChar_extendScalars_comp_field (algebraMap R p.asIdeal.ResidueField) f'
      P 0 (n₀ : ℤ)]
    let p₀ : PrimeSpectrum R := ⟨RingHom.ker (algebraMap R (FractionRing R)), RingHom.ker_isPrime _⟩
    let _ : p₀.asIdeal.IsPrime := p₀.isPrime
    have hfu₀ : p₀.asIdeal.primeCompl ≤
        Submonoid.comap (algebraMap R (FractionRing R)) (IsUnit.submonoid (FractionRing R)) :=
      fun x hx ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ hx (by simpa [p₀, RingHom.mem_ker] using h0)
    let f₀' : p₀.asIdeal.ResidueField →+* FractionRing R :=
      Ideal.ResidueField.lift p₀.asIdeal (algebraMap R (FractionRing R)) le_rfl hfu₀
    have hfac₀ :
        algebraMap R (FractionRing R) = f₀'.comp (algebraMap R p₀.asIdeal.ResidueField) := by
      ext r
      exact (Ideal.ResidueField.lift_algebraMap p₀.asIdeal (algebraMap R (FractionRing R))
        le_rfl hfu₀ r).symm
    rw [hfac₀, homologyEulerChar_extendScalars_comp_field (algebraMap R p₀.asIdeal.ResidueField) f₀'
      P 0 (n₀ : ℤ)]
    have hloc := CochainComplex.isLocallyConstant_homologyEulerChar_fiber P
      (fun i ↦ (hPfinproj i).1) 0 (n₀ : ℤ) (fun i ↦ (hPfinproj i).2)
    have _ : PreconnectedSpace (PrimeSpectrum R) := inferInstance
    exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ p) (Set.mem_univ p₀)
  rw [hcomp_euler k₁ H₁ hm₁, hcomp_euler k₂ H₂ hm₂, hconst k₁, hconst k₂]

end FiberEulerInvariance

end AlgebraicGeometry.FlatEuler
