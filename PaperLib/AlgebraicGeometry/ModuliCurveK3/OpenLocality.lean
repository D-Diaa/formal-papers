module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.FiniteCohomology
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-!
# Affine Pushforward Cohomology, Leray Čech Comparison, and Open Locality

This module develops cohomological tools on top of `FiniteCohomology`:
1. Cohomology preservation for affine morphisms (`hasFiniteCohom_pushforward_iff_of_isAffineHom`,
   `eulerChar_pushforward_of_isAffineHom`,
   `cohomologyPushforwardBaseLinearEquivOfIsAffineHom`).
2. Base-ring linear Čech cohomology for arbitrary finite Leray covers
   (`homologyCechComplexLinearEquivOfLeray`, `homologyCechComplexLinearEquivOfLeray_naturality`).
3. Zariski locality of short exact sequences of module sheaves (`shortExact_iff_of_iSup_eq_top`)
   and exactness of the open Mayer–Vietoris short complex (`shortExact_openMayerVietorisComplex`).
4. Tensor-product exactness and `finrank` formulas for four-term exact sequences over a field
   (`kerRTensorLinearEquiv`, `cokerRTensorLinearEquiv`,
   `finiteDimensional_and_finrank_of_fourTermExact_tensor`).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite TensorProduct
open Scheme.Modules TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace AlgebraicGeometry

universe u

section AffinePushforwardCohomology

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Affine pushforward isomorphism in cohomology.** For an affine morphism `f : X ⟶ Y` over
`Spec R` where `Y` is quasi-compact with affine diagonal, pushing forward a quasi-coherent module
sheaf `M` preserves cohomology in all degrees as an `R`-module. -/
def cohomologyPushforwardBaseLinearEquivOfIsAffineHom [IsAffineHom f]
    [CompactSpace Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (R : Type u) [CommRing R] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    [Scheme.Hom.IsOver f (Spec (.of R))] (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    Cohomology ((pushforward f).obj M) n ≃ₗ[R] Cohomology M n := by
  let 𝒰 := Y.affineCover.finiteSubcover
  let U : 𝒰.I₀ → Y.Opens := fun i ↦ (𝒰.f i).opensRange
  have hU : ∀ s : Finset 𝒰.I₀, s.Nonempty → IsAffineOpen (s.inf U) := fun s hs ↦
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  have hM : ∀ s : Finset 𝒰.I₀, s.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn M (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)) := fun s hs q ↦
    subsingleton_cohomologyOn_succ_of_isAffineOpen M
      (f.isAffineOpen_finset_inf_preimage hU s hs) q
  exact cohomologyPushforwardBaseLinearEquivOfLerayCover f U hU 𝒰.iSup_opensRange R M hM n

/-- Pushforward along an affine morphism to a quasi-compact scheme with affine diagonal preserves
`HasFiniteCohom` for quasi-coherent sheaves. -/
theorem hasFiniteCohom_pushforward_iff_of_isAffineHom [IsAffineHom f]
    [CompactSpace Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [Scheme.Hom.IsOver f (Spec (.of k))] (M : X.Modules) [M.IsQuasicoherent] :
    HasFiniteCohom k Y ((pushforward f).obj M) ↔ HasFiniteCohom k X M := by
  let 𝒰 := Y.affineCover.finiteSubcover
  let U : 𝒰.I₀ → Y.Opens := fun i ↦ (𝒰.f i).opensRange
  have hU : ∀ s : Finset 𝒰.I₀, s.Nonempty → IsAffineOpen (s.inf U) := fun s hs ↦
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  have hM : ∀ s : Finset 𝒰.I₀, s.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn M (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)) := fun s hs q ↦
    subsingleton_cohomologyOn_succ_of_isAffineOpen M
      (f.isAffineOpen_finset_inf_preimage hU s hs) q
  exact hasFiniteCohom_of_lerayCover f U hU 𝒰.iSup_opensRange k M hM

/-- Pushforward along an affine morphism to a quasi-compact scheme with affine diagonal preserves
`eulerChar` for quasi-coherent sheaves. -/
theorem eulerChar_pushforward_of_isAffineHom [IsAffineHom f]
    [CompactSpace Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [Scheme.Hom.IsOver f (Spec (.of k))] (M : X.Modules) [M.IsQuasicoherent]
    (hfin : HasFiniteCohom k X M) :
    eulerChar k ((pushforward f).obj M) = eulerChar k M := by
  let 𝒰 := Y.affineCover.finiteSubcover
  let U : 𝒰.I₀ → Y.Opens := fun i ↦ (𝒰.f i).opensRange
  have hU : ∀ s : Finset 𝒰.I₀, s.Nonempty → IsAffineOpen (s.inf U) := fun s hs ↦
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  have hM : ∀ s : Finset 𝒰.I₀, s.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn M (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)) := fun s hs q ↦
    subsingleton_cohomologyOn_succ_of_isAffineOpen M
      (f.isAffineOpen_finset_inf_preimage hU s hs) q
  have hfinY : HasFiniteCohom k Y ((pushforward f).obj M) :=
    (hasFiniteCohom_of_lerayCover f U hU 𝒰.iSup_opensRange k M hM).mpr hfin
  exact (eulerChar_of_lerayCover f U hU 𝒰.iSup_opensRange k M hM hfinY).symm

/-- Pushing forward a quasi-coherent sheaf from an affine scheme along an affine morphism to a
scheme covered by two affine opens with affine intersection kills all higher cohomology. -/
theorem subsingleton_cohomology_pushforward_succ_of_isAffine_of_twoAffineCover [IsAffineHom f]
    [IsAffine X] {W₀ W₁ : Y.Opens} (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁)
    (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁)) (hcov : W₀ ⊔ W₁ = ⊤) (M : X.Modules) [M.IsQuasicoherent]
    (q : ℕ) : Subsingleton (Cohomology ((pushforward f).obj M) (q + 1)) := by
  let U : ULift.{u} Bool → Y.Opens := fun b ↦ if b.down then W₀ else W₁
  have hU : ∀ s : Finset (ULift.{u} Bool), s.Nonempty → IsAffineOpen (s.inf U) := by
    intro s hs
    by_cases h0 : ULift.up true ∈ s <;> by_cases h1 : ULift.up false ∈ s
    · have hs_eq : s = {ULift.up true, ULift.up false} := by
        ext ⟨b⟩
        cases b <;> simp [h0, h1]
      rw [hs_eq]
      simpa [U] using hW₀₁
    · have hs_eq : s = {ULift.up true} := by
        ext ⟨b⟩
        cases b <;> simp [h0, h1]
      rw [hs_eq]
      simpa [U] using hW₀
    · have hs_eq : s = {ULift.up false} := by
        ext ⟨b⟩
        cases b <;> simp [h0, h1]
      rw [hs_eq]
      simpa [U] using hW₁
    · rcases hs with ⟨⟨b⟩, hb⟩
      cases b
      · exact False.elim (h1 hb)
      · exact False.elim (h0 hb)
  have hcovU : ⨆ b : ULift.{u} Bool, U b = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hcov]
    exact sup_le (le_iSup_of_le (ULift.up true) le_rfl) (le_iSup_of_le (ULift.up false) le_rfl)
  have hM : ∀ s : Finset (ULift.{u} Bool), s.Nonempty → ∀ n : ℕ,
      Subsingleton (cohomologyOn M (n + 1) (s.inf fun b ↦ f ⁻¹ᵁ U b)) := fun s hs n ↦
    subsingleton_cohomologyOn_succ_of_isAffineOpen M
      (f.isAffineOpen_finset_inf_preimage hU s hs) n
  have e := cohomologyPushforwardIsoOfLerayCover f U hU hcovU M hM (q + 1)
  have := subsingleton_cohomology_succ_of_isAffine M q
  exact e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton

end AffinePushforwardCohomology

section LerayCechLinear

variable {S : Type u} [CommRing S] {X : Scheme.{u}} [Scheme.Over X (Spec (.of S))] {ι : Type u}
  [Finite ι] (U : ι → X.Opens) (hcover : ⨆ i, U i = ⊤)

private def lerayHomologyCechIso₁ (M : X.Modules) (n : ℕ) :
    (forget₂ (ModuleCat.{u} S) Ab).obj
        (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n) ≅
      (((forget₂ (ModuleCat.{u} S) Ab).mapHomologicalComplex _).obj
        ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M))).homology n :=
  ((((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).sc n).mapHomologyIso
    (forget₂ (ModuleCat.{u} S) Ab)).symm

private def lerayHomologyCechIso₂ (M : X.Modules) (n : ℕ) :
    (((forget₂ (ModuleCat.{u} S) Ab).mapHomologicalComplex _).obj
        ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M))).homology n ≅
      ((cechComplexFunctor U).obj M.presheaf).homology n :=
  HomologicalComplex.homologyMapIso
    ((cechComplexFunctorMapIso U (forget₂ (ModuleCat.{u} S) Ab)).app _ ≪≫
      (cechComplexFunctor U).mapIso (sectionsBasePresheafCompForget₂Iso S M)) n

omit [Finite ι] in
@[reassoc]
private lemma lerayHomologyCechIso₁_naturality {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    (forget₂ (ModuleCat.{u} S) Ab).map (HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n) ≫
        (lerayHomologyCechIso₁ U N n).hom =
      (lerayHomologyCechIso₁ U M n).hom ≫ HomologicalComplex.homologyMap
        (((forget₂ (ModuleCat.{u} S) Ab).mapHomologicalComplex _).map
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f))) n :=
  ShortComplex.mapHomologyIso_inv_naturality _ _

@[reassoc]
private lemma lerayHomologyCechIso₂_naturality {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((forget₂ (ModuleCat.{u} S) Ab).mapHomologicalComplex _).map
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f))) n ≫
        (lerayHomologyCechIso₂ U N n).hom =
      (lerayHomologyCechIso₂ U M n).hom ≫ HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map f.mapPresheaf) n := by
  have h : ((forget₂ (ModuleCat.{u} S) Ab).mapHomologicalComplex _).map
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) ≫
        ((cechComplexFunctorMapIso U (forget₂ (ModuleCat.{u} S) Ab)).app _ ≪≫
          (cechComplexFunctor U).mapIso (sectionsBasePresheafCompForget₂Iso S N)).hom =
      ((cechComplexFunctorMapIso U (forget₂ (ModuleCat.{u} S) Ab)).app _ ≪≫
          (cechComplexFunctor U).mapIso (sectionsBasePresheafCompForget₂Iso S M)).hom ≫
        (cechComplexFunctor U).map f.mapPresheaf := by
    rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom, Functor.mapIso_hom,
      Functor.mapIso_hom, ← Category.assoc,
      ← Functor.comp_map (cechComplexFunctor U) (Functor.mapHomologicalComplex _ _),
      (cechComplexFunctorMapIso U (forget₂ (ModuleCat.{u} S) Ab)).hom.naturality,
      Category.assoc, Functor.comp_map]
    have h' : ((Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u} S) Ab)).map
          ((sectionsBasePresheafFunctor S).map f) ≫ (sectionsBasePresheafCompForget₂Iso S N).hom =
        (sectionsBasePresheafCompForget₂Iso S M).hom ≫ f.mapPresheaf :=
      sectionsBasePresheafCompForget₂Iso_hom_naturality S f
    rw [← Functor.map_comp (cechComplexFunctor U), h', Functor.map_comp]
    simp only [Category.assoc]
  simp only [lerayHomologyCechIso₂, HomologicalComplex.homologyMapIso_hom]
  rw [← HomologicalComplex.homologyMap_comp, h, HomologicalComplex.homologyMap_comp]

private def lerayHomologyCechAddIso (M : X.Modules)
    (hM : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ, Subsingleton (cohomologyOn M (q + 1) (s.inf U)))
    (n : ℕ) :
    (forget₂ (ModuleCat.{u} S) Ab).obj
        (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n) ≅
      AddCommGrpCat.of (Cohomology M n) :=
  lerayHomologyCechIso₁ U M n ≪≫ lerayHomologyCechIso₂ U M n ≪≫
    TauCeti.Topology.homologyCechComplexIsoH U hcover
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) hM n

private lemma lerayHomologyCechAddIso_naturality {M N : X.Modules}
    (hM : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ, Subsingleton (cohomologyOn M (q + 1) (s.inf U)))
    (hN : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ, Subsingleton (cohomologyOn N (q + 1) (s.inf U)))
    (f : M ⟶ N) (n : ℕ) :
    (forget₂ (ModuleCat.{u} S) Ab).map (HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n) ≫
        (lerayHomologyCechAddIso U hcover N hN n).hom =
      (lerayHomologyCechAddIso U hcover M hM n).hom ≫ (cohomologyFunctor X n).map f := by
  have hH := TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom U hcover hM hN
    ((SheafOfModules.toSheaf X.ringCatSheaf).map f) n
  exact ((lerayHomologyCechIso₁_naturality_assoc U f n _).trans (congrArg (_ ≫ ·)
    ((lerayHomologyCechIso₂_naturality_assoc U f n _).trans (congrArg (_ ≫ ·) hH)))).trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

/-- **Leray Čech cohomology over the base ring.** For any finite open cover `U` of `X` whose
nonempty finite intersections are acyclic for `M`, the Čech cohomology of the presheaf of
`S`-modules of sections is `S`-linearly equivalent to `Hⁿ(X, M)`. -/
def homologyCechComplexLinearEquivOfLeray (M : X.Modules)
    (hM : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ, Subsingleton (cohomologyOn M (q + 1) (s.inf U)))
    (n : ℕ) :
    ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n ≃ₗ[S]
      Cohomology M n where
  toAddEquiv := (lerayHomologyCechAddIso U hcover M hM n).addCommGroupIsoToAddEquiv
  map_smul' s x := by
    have h := ConcreteCategory.congr_hom (lerayHomologyCechAddIso_naturality U hcover hM hM
      (M.globalSectionsSmul (baseRingToGlobalSections S X s)) n) x
    have hx : (forget₂ (ModuleCat.{u} S) Ab).map (HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map
          (M.globalSectionsSmul (baseRingToGlobalSections S X s)))) n) x = s • x := by
      rw [sectionsBasePresheafFunctor_map_globalSectionsSmul, Functor.map_smul,
        CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_smul,
        HomologicalComplex.homologyMap_id]
      rfl
    change (lerayHomologyCechAddIso U hcover M hM n).hom (s • x) =
      s • (lerayHomologyCechAddIso U hcover M hM n).hom x
    rw [base_smul_cohomology, cohomology_smul, ← hx]
    exact h

/-- Naturality of `homologyCechComplexLinearEquivOfLeray` in the coefficient sheaf. -/
theorem homologyCechComplexLinearEquivOfLeray_naturality {M N : X.Modules}
    (hM : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ, Subsingleton (cohomologyOn M (q + 1) (s.inf U)))
    (hN : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ, Subsingleton (cohomologyOn N (q + 1) (s.inf U)))
    (f : M ⟶ N) (n : ℕ)
    (x : ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n) :
    homologyCechComplexLinearEquivOfLeray U hcover N hN n
        (HomologicalComplex.homologyMap
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n x) =
      cohomologyMapBaseLinear S X f n
        (homologyCechComplexLinearEquivOfLeray U hcover M hM n x) := by
  rw [cohomologyMapBaseLinear_apply]
  exact ConcreteCategory.congr_hom (lerayHomologyCechAddIso_naturality U hcover hM hN f n) x

end LerayCechLinear

section OpenLocality

/-- A short complex of sheaves of modules on `X` is short exact if and only if its restriction to
every member of an open cover of `X` is short exact. -/
theorem shortExact_iff_of_iSup_eq_top {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens)
    (hU : iSup U = ⊤) (S : ShortComplex X.Modules) :
    S.ShortExact ↔ ∀ i, (S.map (restrictFunctor (U i).ι)).ShortExact := by
  constructor
  · intro hS i
    exact hS.map_of_exact (restrictFunctor (U i).ι)
  · intro h
    have hmono : Mono S.f := by
      have hz : IsZero (kernel S.f) := (isZero_iff_of_iSup_eq_top U hU (kernel S.f)).2 fun i ↦ by
        have : Mono ((restrictFunctor (U i).ι).map S.f) := (h i).mono_f
        exact IsZero.of_iso
          (KernelFork.IsLimit.isZero_of_mono (kernelIsKernel ((restrictFunctor (U i).ι).map S.f)))
          (PreservesKernel.iso (restrictFunctor (U i).ι) S.f)
      exact Preadditive.mono_of_isZero_kernel' _ (kernelIsKernel S.f) hz
    have hepi : Epi S.g := by
      have hz : IsZero (cokernel S.g) :=
        (isZero_iff_of_iSup_eq_top U hU (cokernel S.g)).2 fun i ↦ by
          have : Epi ((restrictFunctor (U i).ι).map S.g) := (h i).epi_g
          exact IsZero.of_iso
            (CokernelCofork.IsColimit.isZero_of_epi
              (cokernelIsCokernel ((restrictFunctor (U i).ι).map S.g)))
            (PreservesCokernel.iso (restrictFunctor (U i).ι) S.g)
      exact Preadditive.epi_of_isZero_cokernel' _ (cokernelIsCokernel S.g) hz
    have hex : S.Exact := by
      rw [ShortComplex.exact_iff_isZero_homology]
      exact (isZero_iff_of_iSup_eq_top U hU S.homology).2 fun i ↦
        IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 (h i).exact)
          (S.mapHomologyIso (restrictFunctor (U i).ι)).symm
    exact .mk' hex hmono hepi

/-- The pushforward `U.ι_* (M|_U)` of the restriction of `M` to an open subset `U`. -/
abbrev openPushRestrict {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) : X.Modules :=
  (pushforward U.ι).obj (M.restrict U.ι)

/-- The canonical adjunction unit `M ⟶ openPushRestrict U M`. -/
def openPushRestrictUnit {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) :
    M ⟶ openPushRestrict U M :=
  (restrictAdjunction U.ι).unit.app M

/-- Evaluation of `openPushRestrictUnit` on sections over an open `W`. -/
@[simp]
lemma openPushRestrictUnit_app {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) (W : X.Opens) :
    (openPushRestrictUnit U M).app W =
      M.presheaf.map (homOfLE (Scheme.Hom.image_preimage_le U.ι W)).op :=
  restrictAdjunction_unit_app_app (f := U.ι) M W

/-- Monotonicity of `U.ι ''ᵁ (U.ι ⁻¹ᵁ W)` with respect to `V ≤ U`. -/
lemma openPushRestrict_image_le {X : Scheme.{u}} {V U : X.Opens} (h : V ≤ U)
    (W : X.Opens) :
    V.ι ''ᵁ (V.ι ⁻¹ᵁ W) ≤ U.ι ''ᵁ (U.ι ⁻¹ᵁ W) := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_le_inf_right W h

private def openPushRestrictResMap {X : Scheme.{u}} {V U : X.Opens} (h : V ≤ U) (M : X.Modules)
    (W : X.Opensᵒᵖ) :
    ((openPushRestrict U M).val.obj W) ⟶ ((openPushRestrict V M).val.obj W) :=
  ModuleCat.ofHom (R := X.ringCatSheaf.obj.obj W)
    (X := (openPushRestrict U M).val.obj W) (Y := (openPushRestrict V M).val.obj W)
    { toFun := fun x ↦
        let y : Γ(M, U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop)) := x
        M.presheaf.map (homOfLE (openPushRestrict_image_le h W.unop)).op y
      map_add' := fun x₁ x₂ ↦
        let y₁ : Γ(M, U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop)) := x₁
        let y₂ : Γ(M, U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop)) := x₂
        map_add (M.presheaf.map (homOfLE (openPushRestrict_image_le h W.unop)).op).hom y₁ y₂
      map_smul' := fun r x ↦ by
        let r' : Γ(X, W.unop) := r
        let y : Γ(M, U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop)) := x
        have h1 : (U.ι.app W.unop ≫ (U.ι.appIso (U.ι ⁻¹ᵁ W.unop)).inv) r' =
            X.presheaf.map (homOfLE (U.ι.image_preimage_le W.unop)).op r' :=
          ConcreteCategory.congr_hom (U.ι.app_appIso_inv W.unop) r'
        have h2 : (V.ι.app W.unop ≫ (V.ι.appIso (V.ι ⁻¹ᵁ W.unop)).inv) r' =
            X.presheaf.map (homOfLE (V.ι.image_preimage_le W.unop)).op r' :=
          ConcreteCategory.congr_hom (V.ι.app_appIso_inv W.unop) r'
        change M.presheaf.map (homOfLE (openPushRestrict_image_le h W.unop)).op
            ((U.ι.app W.unop ≫ (U.ι.appIso (U.ι ⁻¹ᵁ W.unop)).inv) r' • y) =
          (V.ι.app W.unop ≫ (V.ι.appIso (V.ι ⁻¹ᵁ W.unop)).inv) r' •
            M.presheaf.map (homOfLE (openPushRestrict_image_le h W.unop)).op y
        rw [M.map_smul, h1, h2]
        congr 1
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl }

/-- For `V ≤ U`, the canonical restriction morphism `U.ι_* (M|_U) ⟶ V.ι_* (M|_V)`. -/
def openPushRestrictRes {X : Scheme.{u}} {V U : X.Opens} (h : V ≤ U) (M : X.Modules) :
    openPushRestrict U M ⟶ openPushRestrict V M :=
  SheafOfModules.Hom.mk
    { app := openPushRestrictResMap h M
      naturality := fun {W W'} i ↦ by
        ext x
        let y : Γ(M, U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop)) := x
        have h1 : U.ι ''ᵁ (U.ι ⁻¹ᵁ W'.unop) ≤ U.ι ''ᵁ (U.ι ⁻¹ᵁ W.unop) :=
          Scheme.Hom.image_mono U.ι (U.ι.preimage_mono i.unop.le)
        have h2 : V.ι ''ᵁ (V.ι ⁻¹ᵁ W'.unop) ≤ V.ι ''ᵁ (V.ι ⁻¹ᵁ W.unop) :=
          Scheme.Hom.image_mono V.ι (V.ι.preimage_mono i.unop.le)
        change M.presheaf.map (homOfLE (openPushRestrict_image_le h W'.unop)).op
            (M.presheaf.map (homOfLE h1).op y) =
          M.presheaf.map (homOfLE h2).op
            (M.presheaf.map (homOfLE (openPushRestrict_image_le h W.unop)).op y)
        rw [← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply]
        rfl }

/-- Evaluation of `openPushRestrictRes` on sections over an open `W`. -/
@[simp]
lemma openPushRestrictRes_app {X : Scheme.{u}} {V U : X.Opens} (h : V ≤ U) (M : X.Modules)
    (W : X.Opens) :
    (openPushRestrictRes h M).app W =
      M.presheaf.map (homOfLE (openPushRestrict_image_le h W)).op := by
  rfl

/-- Composing the adjunction unit `M ⟶ U_* M|_U` with `openPushRestrictRes` yields the unit for
the smaller open `V`. -/
lemma openPushRestrictUnit_comp_openPushRestrictRes {X : Scheme.{u}} {V U : X.Opens}
    (h : V ≤ U) (M : X.Modules) :
    openPushRestrictUnit U M ≫ openPushRestrictRes h M =
      openPushRestrictUnit V M := by
  refine hom_ext _ _ fun W ↦ ?_
  rw [Hom.comp_app, openPushRestrictUnit_app, openPushRestrictRes_app, openPushRestrictUnit_app]
  change (M.presheaf.map _ ≫ M.presheaf.map _ :
    M.presheaf.obj (op W) ⟶ M.presheaf.obj (op (V.ι ''ᵁ (V.ι ⁻¹ᵁ W)))) = _
  rw [← M.presheaf.map_comp]
  congr 1

/-- The open Mayer–Vietoris short complex
`0 ⟶ M ⟶ U₀_* M|_{U₀} ⊞ U₁_* M|_{U₁} ⟶ (U₀ ⊓ U₁)_* M|_{U₀ ⊓ U₁} ⟶ 0`. -/
@[expose]
def openMayerVietorisComplex {X : Scheme.{u}} (U₀ U₁ : X.Opens) (M : X.Modules) :
    ShortComplex X.Modules :=
  ShortComplex.mk
    (biprod.lift (openPushRestrictUnit U₀ M) (openPushRestrictUnit U₁ M))
    (biprod.desc (openPushRestrictRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) M)
      (-openPushRestrictRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) M))
    (by
      rw [biprod.lift_desc, Preadditive.comp_neg, openPushRestrictUnit_comp_openPushRestrictRes,
        openPushRestrictUnit_comp_openPushRestrictRes, add_neg_cancel])

/-- A biproduct short complex `0 → A →^{(e₁, f)} B₁ ⊞ B₂ →^{(g, -e₂)} C → 0` with `e₁` and `e₂`
isomorphisms and `e₁ ≫ g = f ≫ e₂` is short exact. -/
private lemma shortExact_of_biprod_iso_left {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞]
    {A B₁ B₂ C : 𝒞} (e₁ : A ⟶ B₁) (f : A ⟶ B₂) (g : B₁ ⟶ C) (e₂ : B₂ ⟶ C)
    [IsIso e₁] [IsIso e₂] (hcomm : e₁ ≫ g = f ≫ e₂) :
    (ShortComplex.mk (biprod.lift e₁ f) (biprod.desc g (-e₂))
      (by rw [biprod.lift_desc, Preadditive.comp_neg, hcomm, add_neg_cancel])).ShortExact := by
  let S := ShortComplex.mk (biprod.lift e₁ f) (biprod.desc g (-e₂))
    (by rw [biprod.lift_desc, Preadditive.comp_neg, hcomm, add_neg_cancel])
  let S₀ := ShortComplex.mk (biprod.inl : A ⟶ A ⊞ C) (biprod.snd : A ⊞ C ⟶ C) biprod.inl_snd
  have hS₀ : S₀.ShortExact := ShortComplex.Splitting.shortExact
    { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd,
      id := biprod.total }
  let φ : A ⊞ C ⟶ B₁ ⊞ B₂ :=
    biprod.desc (biprod.lift e₁ f) (biprod.lift 0 (-inv e₂))
  let ψ : B₁ ⊞ B₂ ⟶ A ⊞ C :=
    biprod.desc (biprod.lift (inv e₁) g) (biprod.lift 0 (-e₂))
  have hφψ : φ ≫ ψ = 𝟙 (A ⊞ C) := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp [φ, ψ]
    · simp [φ, ψ, hcomm]
    · simp [φ, ψ]
    · simp [φ, ψ]
  have hψφ : ψ ≫ φ = 𝟙 (B₁ ⊞ B₂) := by
    have hg : g ≫ inv e₂ = inv e₁ ≫ f := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, hcomm, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp [φ, ψ]
    · simp [φ, ψ, hg]
    · simp [φ, ψ]
    · simp [φ, ψ]
  let eMid : A ⊞ C ≅ B₁ ⊞ B₂ := ⟨φ, ψ, hφψ, hψφ⟩
  let iso : S₀ ≅ S :=
    ShortComplex.isoMk (Iso.refl A) eMid (Iso.refl C)
      (by simp [S₀, S, eMid, φ])
      (by
        apply biprod.hom_ext'
        · simp [S₀, S, eMid, φ, hcomm]
        · simp [S₀, S, eMid, φ])
  exact ShortComplex.shortExact_of_iso iso hS₀

private lemma isIso_openPushRestrictRes_left_app {X : Scheme.{u}} {U₀ U₁ W : X.Opens}
    (M : X.Modules) (hW : W ≤ U₁) :
    IsIso ((openPushRestrictRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) M).app W) := by
  have hEq : (U₀ ⊓ U₁).ι ''ᵁ ((U₀ ⊓ U₁).ι ⁻¹ᵁ W) = U₀.ι ''ᵁ (U₀.ι ⁻¹ᵁ W) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_assoc, inf_eq_right.2 hW]
  have hhom : homOfLE (openPushRestrict_image_le (inf_le_left : U₀ ⊓ U₁ ≤ U₀) W) = eqToHom hEq :=
    Subsingleton.elim _ _
  rw [openPushRestrictRes_app, hhom]
  exact Functor.map_isIso M.presheaf (eqToHom hEq).op

private lemma isIso_openPushRestrictRes_right_app {X : Scheme.{u}} {U₀ U₁ W : X.Opens}
    (M : X.Modules) (hW : W ≤ U₀) :
    IsIso ((openPushRestrictRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) M).app W) := by
  have hEq : (U₀ ⊓ U₁).ι ''ᵁ ((U₀ ⊓ U₁).ι ⁻¹ᵁ W) = U₁.ι ''ᵁ (U₁.ι ⁻¹ᵁ W) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_comm U₀ U₁, inf_assoc, inf_eq_right.2 hW]
  have hhom : homOfLE (openPushRestrict_image_le (inf_le_right : U₀ ⊓ U₁ ≤ U₁) W) = eqToHom hEq :=
    Subsingleton.elim _ _
  rw [openPushRestrictRes_app, hhom]
  exact Functor.map_isIso M.presheaf (eqToHom hEq).op

/-- The open Mayer–Vietoris short complex is short exact whenever `U₀ ⊔ U₁ = ⊤`. -/
theorem shortExact_openMayerVietorisComplex {X : Scheme.{u}} {U₀ U₁ : X.Opens}
    (hcov : U₀ ⊔ U₁ = ⊤) (M : X.Modules) :
    (openMayerVietorisComplex U₀ U₁ M).ShortExact := by
  let V : Bool → X.Opens := fun b ↦ if b then U₀ else U₁
  have hV : iSup V = ⊤ := by
    rw [iSup_bool_eq]
    exact hcov
  refine (shortExact_iff_of_iSup_eq_top V hV _).2 fun b ↦ ?_
  cases b
  · -- Restrict to `U₁`: `η₁` and `ρ₀` become isomorphisms.
    have : PreservesBinaryBiproducts (restrictFunctor U₁.ι) :=
      preservesBinaryBiproducts_of_preservesBinaryProducts (restrictFunctor U₁.ι)
    have he₁ : IsIso ((restrictFunctor U₁.ι).map (openPushRestrictUnit U₁ M)) :=
      isIso_restrictFunctor_map_of_isIso_app _ U₁ fun W hW ↦
        isIso_restrictAdjunction_unit_app_app U₁ M hW
    have he₀ : IsIso ((restrictFunctor U₁.ι).map
        (openPushRestrictRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) M)) :=
      isIso_restrictFunctor_map_of_isIso_app _ U₁ fun W hW ↦
        isIso_openPushRestrictRes_left_app M hW
    have hcomm : (restrictFunctor U₁.ι).map (openPushRestrictUnit U₁ M) ≫
        (restrictFunctor U₁.ι).map (openPushRestrictRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) M) =
        (restrictFunctor U₁.ι).map (openPushRestrictUnit U₀ M) ≫
        (restrictFunctor U₁.ι).map (openPushRestrictRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) M) := by
      rw [← (restrictFunctor U₁.ι).map_comp, ← (restrictFunctor U₁.ι).map_comp,
        openPushRestrictUnit_comp_openPushRestrictRes,
        openPushRestrictUnit_comp_openPushRestrictRes]
    let eBiprod : (restrictFunctor U₁.ι).obj (openPushRestrict U₀ M ⊞ openPushRestrict U₁ M) ≅
        (restrictFunctor U₁.ι).obj (openPushRestrict U₁ M) ⊞
          (restrictFunctor U₁.ι).obj (openPushRestrict U₀ M) :=
      (restrictFunctor U₁.ι).mapBiprod (openPushRestrict U₀ M) (openPushRestrict U₁ M) ≪≫
        biprod.braiding _ _
    let eNeg : (restrictFunctor U₁.ι).obj (openPushRestrict (U₀ ⊓ U₁) M) ≅
        (restrictFunctor U₁.ι).obj (openPushRestrict (U₀ ⊓ U₁) M) :=
      { hom := -𝟙 _
        inv := -𝟙 _
        hom_inv_id := by simp
        inv_hom_id := by simp }
    have hsplit := shortExact_of_biprod_iso_left
      ((restrictFunctor U₁.ι).map (openPushRestrictUnit U₁ M))
      ((restrictFunctor U₁.ι).map (openPushRestrictUnit U₀ M))
      ((restrictFunctor U₁.ι).map (openPushRestrictRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) M))
      ((restrictFunctor U₁.ι).map (openPushRestrictRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) M)) hcomm
    let iso : (openMayerVietorisComplex U₀ U₁ M).map (restrictFunctor U₁.ι) ≅
        ShortComplex.mk
          (biprod.lift ((restrictFunctor U₁.ι).map (openPushRestrictUnit U₁ M))
            ((restrictFunctor U₁.ι).map (openPushRestrictUnit U₀ M)))
          (biprod.desc
            ((restrictFunctor U₁.ι).map (openPushRestrictRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) M))
            (-(restrictFunctor U₁.ι).map (openPushRestrictRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) M)))
          (by rw [biprod.lift_desc, Preadditive.comp_neg, hcomm, add_neg_cancel]) :=
      ShortComplex.isoMk (Iso.refl _) eBiprod eNeg
        (by
          dsimp only [openMayerVietorisComplex, ShortComplex.map_f, Iso.refl_hom,
            eBiprod, Iso.trans_hom]
          rw [Category.id_comp, ← Category.assoc, biprod.map_lift_mapBiprod]
          apply biprod.hom_ext <;> simp)
        (by
          dsimp only [openMayerVietorisComplex, ShortComplex.map_g, eBiprod, Iso.trans_hom, eNeg]
          rw [← Functor.map_neg, ← biprod.mapBiprod_hom_desc, Category.assoc, Category.assoc]
          congr 1
          apply biprod.hom_ext' <;> simp)
    exact ShortComplex.shortExact_of_iso iso.symm hsplit
  · -- Restrict to `U₀`: `η₀` and `ρ₁` become isomorphisms.
    have : PreservesBinaryBiproducts (restrictFunctor U₀.ι) :=
      preservesBinaryBiproducts_of_preservesBinaryProducts (restrictFunctor U₀.ι)
    have he₀ : IsIso ((restrictFunctor U₀.ι).map (openPushRestrictUnit U₀ M)) :=
      isIso_restrictFunctor_map_of_isIso_app _ U₀ fun W hW ↦
        isIso_restrictAdjunction_unit_app_app U₀ M hW
    have he₁ : IsIso ((restrictFunctor U₀.ι).map
        (openPushRestrictRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) M)) :=
      isIso_restrictFunctor_map_of_isIso_app _ U₀ fun W hW ↦
        isIso_openPushRestrictRes_right_app M hW
    have hcomm : (restrictFunctor U₀.ι).map (openPushRestrictUnit U₀ M) ≫
        (restrictFunctor U₀.ι).map (openPushRestrictRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) M) =
        (restrictFunctor U₀.ι).map (openPushRestrictUnit U₁ M) ≫
        (restrictFunctor U₀.ι).map (openPushRestrictRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) M) := by
      rw [← (restrictFunctor U₀.ι).map_comp, ← (restrictFunctor U₀.ι).map_comp,
        openPushRestrictUnit_comp_openPushRestrictRes,
        openPushRestrictUnit_comp_openPushRestrictRes]
    let eBiprod : (restrictFunctor U₀.ι).obj (openPushRestrict U₀ M ⊞ openPushRestrict U₁ M) ≅
        (restrictFunctor U₀.ι).obj (openPushRestrict U₀ M) ⊞
          (restrictFunctor U₀.ι).obj (openPushRestrict U₁ M) :=
      (restrictFunctor U₀.ι).mapBiprod (openPushRestrict U₀ M) (openPushRestrict U₁ M)
    have hsplit := shortExact_of_biprod_iso_left
      ((restrictFunctor U₀.ι).map (openPushRestrictUnit U₀ M))
      ((restrictFunctor U₀.ι).map (openPushRestrictUnit U₁ M))
      ((restrictFunctor U₀.ι).map (openPushRestrictRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) M))
      ((restrictFunctor U₀.ι).map (openPushRestrictRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) M)) hcomm
    let iso : (openMayerVietorisComplex U₀ U₁ M).map (restrictFunctor U₀.ι) ≅
        ShortComplex.mk
          (biprod.lift ((restrictFunctor U₀.ι).map (openPushRestrictUnit U₀ M))
            ((restrictFunctor U₀.ι).map (openPushRestrictUnit U₁ M)))
          (biprod.desc
            ((restrictFunctor U₀.ι).map (openPushRestrictRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) M))
            (-(restrictFunctor U₀.ι).map (openPushRestrictRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) M)))
          (by rw [biprod.lift_desc, Preadditive.comp_neg, hcomm, add_neg_cancel]) :=
      ShortComplex.isoMk (Iso.refl _) eBiprod (Iso.refl _)
        (by
          dsimp only [openMayerVietorisComplex, ShortComplex.map_f, Iso.refl_hom, eBiprod]
          rw [Category.id_comp, biprod.map_lift_mapBiprod])
        (by
          dsimp only [openMayerVietorisComplex, ShortComplex.map_g, Iso.refl_hom, eBiprod]
          rw [Category.comp_id, ← Functor.map_neg, ← biprod.mapBiprod_hom_desc])
    exact ShortComplex.shortExact_of_iso iso.symm hsplit

end OpenLocality

section LinearAlgebraKunneth

variable (k : Type u) [Field k]

/-- For a `k`-linear map `d : A →ₗ[k] B` and a `k`-vector space `V`,
`ker (d ⊗ id_V) ≃ (ker d) ⊗ V`. -/
def kerRTensorLinearEquiv {A B V : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup V] [Module k V]
    (d : A →ₗ[k] B) :
    LinearMap.ker (LinearMap.rTensor V d) ≃ₗ[k] LinearMap.ker d ⊗[k] V := by
  have hflat : Module.Flat k V := Module.Flat.of_free
  have h1 : Function.Exact (LinearMap.ker d).subtype d.rangeRestrict := by
    intro a
    simp [LinearMap.rangeRestrict, Subtype.ext_iff]
  have h2 : Function.Injective (LinearMap.rTensor V (LinearMap.ker d).subtype) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have h3 : Function.Injective (LinearMap.rTensor V (LinearMap.range d).subtype) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have hex : Function.Exact (LinearMap.rTensor V (LinearMap.ker d).subtype)
      (LinearMap.rTensor V d.rangeRestrict) := Module.Flat.rTensor_exact V h1
  have hker_eq : LinearMap.ker (LinearMap.rTensor V d) =
      LinearMap.range (LinearMap.rTensor V (LinearMap.ker d).subtype) := by
    ext x
    rw [LinearMap.mem_ker, ← hex.linearMap_ker_eq, LinearMap.mem_ker]
    have hcomp : LinearMap.rTensor V d =
        (LinearMap.rTensor V (LinearMap.range d).subtype).comp
          (LinearMap.rTensor V d.rangeRestrict) := by
      rw [← LinearMap.rTensor_comp]
      rfl
    rw [hcomp, LinearMap.comp_apply]
    exact ⟨fun h ↦ h3 (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
  exact (LinearEquiv.ofEq _ _ hker_eq).trans (LinearEquiv.ofInjective _ h2).symm

/-- For a `k`-linear map `d : A →ₗ[k] B` and a `k`-vector space `V`,
`(B ⊗ V) ⧸ range (d ⊗ id_V) ≃ (B ⧸ range d) ⊗ V`. -/
def cokerRTensorLinearEquiv {A B V : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup V] [Module k V]
    (d : A →ₗ[k] B) :
    ((B ⊗[k] V) ⧸ LinearMap.range (LinearMap.rTensor V d)) ≃ₗ[k]
      (B ⧸ LinearMap.range d) ⊗[k] V := by
  have hflat : Module.Flat k V := Module.Flat.of_free
  have h1 : Function.Exact (LinearMap.range d).subtype (LinearMap.range d).mkQ :=
    LinearMap.exact_subtype_mkQ _
  have hsurj_r : Function.Surjective (LinearMap.rTensor V d.rangeRestrict) :=
    LinearMap.rTensor_surjective V (LinearMap.surjective_rangeRestrict d)
  have hsurj_q : Function.Surjective (LinearMap.rTensor V (LinearMap.range d).mkQ) :=
    LinearMap.rTensor_surjective V (Submodule.mkQ_surjective _)
  have hex : Function.Exact (LinearMap.rTensor V (LinearMap.range d).subtype)
      (LinearMap.rTensor V (LinearMap.range d).mkQ) := Module.Flat.rTensor_exact V h1
  have hker_eq : LinearMap.ker (LinearMap.rTensor V (LinearMap.range d).mkQ) =
      LinearMap.range (LinearMap.rTensor V d) := by
    rw [hex.linearMap_ker_eq]
    have hcomp : LinearMap.rTensor V d =
        (LinearMap.rTensor V (LinearMap.range d).subtype).comp
          (LinearMap.rTensor V d.rangeRestrict) := by
      rw [← LinearMap.rTensor_comp]
      rfl
    rw [hcomp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj_r, Submodule.map_top]
  exact (Submodule.quotEquivOfEq _ _ hker_eq.symm).trans
    ((LinearMap.rTensor V (LinearMap.range d).mkQ).quotKerEquivOfSurjective hsurj_q)

/-- Exactness and `finrank` calculation for a 4-term exact sequence
`A ⊗ V₀ →^{d ⊗ id} B ⊗ V₀ → E → A ⊗ V₁ →^{d ⊗ id} B ⊗ V₁` over a field `k`. -/
theorem finiteDimensional_and_finrank_of_fourTermExact_tensor
    {A B V₀ V₁ E : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup V₀] [Module k V₀] [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup E] [Module k E]
    (d : A →ₗ[k] B) (δ : B ⊗[k] V₀ →ₗ[k] E) (ι : E →ₗ[k] A ⊗[k] V₁)
    (h1 : Function.Exact (LinearMap.rTensor V₀ d) δ)
    (h2 : Function.Exact δ ι)
    (h3 : Function.Exact ι (LinearMap.rTensor V₁ d))
    [FiniteDimensional k (LinearMap.ker d)]
    [FiniteDimensional k (B ⧸ LinearMap.range d)]
    [FiniteDimensional k V₀] [FiniteDimensional k V₁] :
    FiniteDimensional k E ∧
      finrank k E = finrank k (B ⧸ LinearMap.range d) * finrank k V₀ +
        finrank k (LinearMap.ker d) * finrank k V₁ := by
  have hkerδ : LinearMap.ker δ = LinearMap.range (LinearMap.rTensor V₀ d) := h1.linearMap_ker_eq
  have hranδ : LinearMap.range δ = LinearMap.ker ι := h2.linearMap_ker_eq.symm
  have hranι : LinearMap.range ι = LinearMap.ker (LinearMap.rTensor V₁ d) :=
    h3.linearMap_ker_eq.symm
  let eCoker : LinearMap.range δ ≃ₗ[k] (B ⧸ LinearMap.range d) ⊗[k] V₀ :=
    (δ.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hkerδ)).trans
      (cokerRTensorLinearEquiv k d)
  let eKer : LinearMap.range ι ≃ₗ[k] LinearMap.ker d ⊗[k] V₁ :=
    (LinearEquiv.ofEq _ _ hranι).trans (kerRTensorLinearEquiv k d)
  have hfd_kerι : FiniteDimensional k (LinearMap.ker ι) := by
    rw [← hranδ]
    exact Module.Finite.equiv eCoker.symm
  have hfd_ranι : FiniteDimensional k (LinearMap.range ι) :=
    Module.Finite.equiv eKer.symm
  have hfdE : FiniteDimensional k E := by
    have hex' : Function.Exact (LinearMap.ker ι).subtype ι.rangeRestrict := by
      intro x
      simp [LinearMap.rangeRestrict, Subtype.ext_iff]
    exact Module.Finite.of_exact hex' (LinearMap.surjective_rangeRestrict ι)
  refine ⟨hfdE, ?_⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker ι
  rw [← hranδ, eCoker.finrank_eq, eKer.finrank_eq, Module.finrank_tensorProduct,
    Module.finrank_tensorProduct, add_comm] at hdim
  exact hdim.symm

end LinearAlgebraKunneth

end AlgebraicGeometry
