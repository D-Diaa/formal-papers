module

public import PaperLib.RepresentationTheory.Quiver.CyclicTube
public import PaperLib.RepresentationTheory.Quiver.RegularTubeRay
public import Mathlib.Algebra.Colimit.Module

/-!
# Direct-Limit Realization Functor from an Orbit Tube to the Cyclic Tube Category

For an algebraically closed field `k`, a finite Euclidean quiver `Q`, and a regular simple
left `pathAlgebra k Q`-module `S` of minimal `τ`-period `r = regularSimplePeriod hS ≥ 1`, this
module constructs the exact, `k`-linear, faithful realization functor

`regularTubeToTubeCat hS : (orbitTube.{u, v, w} hS).FullSubcategory ⥤ TubeCat.{max u v w} k r`

via the direct limit of `Hom(regularTubeRay hS u l, M)` along the iterated ray projections
`regularTubeRayProjLe hS u hlm`:

1. **Direct-limit vertex spaces and stabilization**:
   `regularTubeVertexSpace`, `regularTubeVertexSpaceOf`, `of_zero_injective_regularTubeVertexSpace`,
   `exists_stabilize_regularTubeRay_hom`, `regularTubeVertexSpaceOfEquiv`, and
   `instFiniteDimensionalRegularTubeVertexSpace`.
2. **Cyclic quiver representation and functoriality**:
   `regularTubeArrowMap`, `regularTubeRep`, `regularTubeRepMap`, exactness `regularTubeRep_exact`,
   and nilpotency `isTubeNilpotent_regularTubeRep`.
3. **Realization functor, faithfulness, and simple `Hom` identification**:
   `regularTubeToTubeCat`, `instAdditiveRegularTubeToTubeCat`, `instLinearRegularTubeToTubeCat`,
   `regularTubeToTubeCat_map_shortExact`, `isZero_of_isZero_regularTubeToTubeCat`,
   `instFaithfulRegularTubeToTubeCat`, `regularTubeVertexSpaceKerEquivOrbitSimple`,
   `tubeIndecSelfHomEquiv`, and `regularTubeToTubeCatOrbitSimpleIso`.

## Main definitions

* `PaperLib.RepresentationTheory.Quiver.regularTubeVertexSpace`,
  `PaperLib.RepresentationTheory.Quiver.regularTubeRep`,
  `PaperLib.RepresentationTheory.Quiver.regularTubeToTubeCat`,
  `PaperLib.RepresentationTheory.Quiver.regularTubeVertexSpaceKerEquivOrbitSimple`,
  `PaperLib.RepresentationTheory.Quiver.regularTubeToTubeCatOrbitSimpleIso`.

## Main results

* `PaperLib.RepresentationTheory.Quiver.exists_stabilize_regularTubeRay_hom`,
  `PaperLib.RepresentationTheory.Quiver.regularTubeRep_exact`,
  `PaperLib.RepresentationTheory.Quiver.isTubeNilpotent_regularTubeRep`,
  `PaperLib.RepresentationTheory.Quiver.regularTubeToTubeCat_map_shortExact`,
  `PaperLib.RepresentationTheory.Quiver.instFaithfulRegularTubeToTubeCat`.

## References

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.6.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. XII–XIII.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti TauCeti.QuiverRep
open _root_.RepresentationTheory.Quiver
open scoped BigOperators ZeroObject ModuleCat

namespace PaperLib.RepresentationTheory.Quiver

universe u v w

local instance instFinDimFullSubObjRegTubeFunc {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : FiniteDimensional k M.obj :=
  (ModuleCat.finDimProp_iff k Λ _).mp M.2

local instance instClosedUnderFiniteProductsFinDimRegTubeFunc (k Λ : Type u) [Field k] [Ring Λ]
    [Algebra k Λ] : (ModuleCat.finDimProp k Λ).IsClosedUnderFiniteProducts := .mk'

/-! ### 1. Private Helpers: Short Exactness, Dimension Helpers, and Orbit Tube Induction -/

section Helpers

private abbrev fmHom {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {M N : (ModuleCat.finDimProp k Λ).FullSubcategory} (f : M.obj ⟶ N.obj) : M ⟶ N :=
  (ModuleCat.finDimProp k Λ).homMk f

private lemma fm_ext {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {M N : (ModuleCat.finDimProp k Λ).FullSubcategory} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  (ModuleCat.finDimProp k Λ).hom_ext h

private lemma finMod_isZero_iff {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : IsZero M ↔ IsZero M.obj :=
  (IsZero.iff_id_eq_zero M).trans
    ⟨fun h ↦ (IsZero.iff_id_eq_zero M.obj).mpr (congrArg (·.hom) h),
     fun h ↦ fm_ext ((IsZero.iff_id_eq_zero M.obj).mp h)⟩

private lemma fullSub_shortExact_of_map_mod {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    [P.IsClosedUnderFiniteProducts] {sc : ShortComplex P.FullSubcategory}
    (hsc : (sc.map P.ι).ShortExact) : sc.ShortExact :=
  (ExactStructure.abelian_conflation sc).mp
    ((TauCeti.ExactStructure.reflectsConflations_abelian_of_faithful P.ι).reflects_conflation
      ((ExactStructure.abelian_conflation (sc.map P.ι)).mpr hsc))

private lemma fullSub_shortExact_map {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    {sc : ShortComplex P.FullSubcategory} (hsc : sc.ShortExact) :
    (sc.map P.ι).ShortExact :=
  have := hsc.mono_f
  have := hsc.epi_g
  have := P.preservesKernels_ι
  have := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  .mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit (.ofι sc.f sc.zero)
    hsc.fIsKernel P.ι)) (P.ι.map_mono sc.f) (P.ι.map_epi sc.g)

private lemma finiteDimensional_hom_moduleCat {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (X Y : ModuleCat.{u} Λ) [FiniteDimensional k X] [FiniteDimensional k Y] :
    FiniteDimensional k (X ⟶ Y) := by
  let ev : (X ⟶ Y) →ₗ[k] (X →ₗ[k] Y) :=
    { toFun := fun f ↦ f.hom.restrictScalars k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective ev fun _ _ hfg ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.congr_fun hfg x)

private lemma injective_of_finrank_eq_one_of_ne_zero {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (T : V →ₗ[k] W) (hdim : Module.finrank k V = 1) {v₀ : V} (hv₀ : T v₀ ≠ 0) :
    Function.Injective T := by
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv₀ (by rw [h0, T.map_zero])
  have hspan := (finrank_eq_one_iff_of_ne_zero' v₀ hv₀_ne).mp hdim
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := hspan x
  rw [T.map_smul, smul_eq_zero] at hx
  rcases hx with rfl | h0
  · exact zero_smul k v₀
  · exact absurd h0 hv₀

private lemma orbitTube_induction {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S)
    {P : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory → Prop}
    (hzero : ∀ A, IsZero A → P A) (hsimple : ∀ u, P (orbitSimple.{u, v, w} hS u))
    (hext : ∀ ⦃sc : ShortComplex (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory⦄,
      sc.ShortExact → orbitTube.{u, v, w} hS sc.X₁ → orbitTube.{u, v, w} hS sc.X₃ →
      P sc.X₁ → P sc.X₃ → P sc.X₂) :
    ∀ ⦃A : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory⦄,
      orbitTube.{u, v, w} hS A → P A := by
  let _ := orbitTube_containsZero.{u, v, w} hS
  let _ := orbitTube_isClosedUnderKernels.{u, v, w} hS
  let _ := orbitTube_isClosedUnderCokernels.{u, v, w} hS
  have hmain : ∀ (n : ℕ) (A : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory),
      totalDim.{u, v, w} k Q A.obj ≤ n → orbitTube.{u, v, w} hS A → P A := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro A hAn hA
    by_cases hAz : IsZero A
    · exact hzero A hAz
    · obtain ⟨u, ⟨f, g, hfg⟩⟩ :=
        exists_nontrivial_hom_orbitSimple_of_orbitTube.{u, v, w} hS hA hAz
      let φ : orbitSimple.{u, v, w} hS u ⟶ A := fmHom (f - g)
      have hφ_ne : φ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hfg (congrArg (·.hom) h0)
      let Λ := pathAlgebra k Q
      have hK_mem : (ModuleCat.finDimProp k Λ) (Limits.kernel φ.hom) :=
        (ModuleCat.finDimProp_iff k Λ _).mpr
          (FiniteDimensional.of_injective ((Limits.kernel.ι φ.hom).hom.restrictScalars k)
            ((ModuleCat.mono_iff_injective (Limits.kernel.ι φ.hom)).mp inferInstance))
      let K : (ModuleCat.finDimProp k Λ).FullSubcategory := ⟨Limits.kernel φ.hom, hK_mem⟩
      let κ : K ⟶ orbitSimple.{u, v, w} hS u := fmHom (Limits.kernel.ι φ.hom)
      have hκ_mono : Mono κ.hom := by change Mono (Limits.kernel.ι φ.hom); infer_instance
      have hK_tube : orbitTube.{u, v, w} hS K :=
        (orbitTube_isClosedUnderKernels.{u, v, w} hS).kernels_le K
          (.of_isLimit φ (KernelFork.ofι κ (fm_ext (Limits.kernel.condition φ.hom)))
            (KernelFork.IsLimit.ofι κ (fm_ext (Limits.kernel.condition φ.hom))
              (fun {W} m hm ↦ fmHom (Limits.kernel.lift φ.hom m.hom (congrArg (·.hom) hm)))
              (fun m hm ↦ fm_ext (Limits.kernel.lift_ι φ.hom m.hom (congrArg (·.hom) hm)))
              (fun m hm m' eq ↦ fm_ext <| (cancel_mono (Limits.kernel.ι φ.hom)).mp
                ((congrArg (·.hom) eq).trans (Limits.kernel.lift_ι _ _ _).symm)))
            ⟨orbitTube_orbitSimple.{u, v, w} hS u, hA⟩)
      have hK_reg := orbitTube_le_regularClass.{u, v, w} hS K hK_tube
      have hnzK : ¬ IsIso κ.hom := fun _ ↦ hφ_ne <| fm_ext <| by
        have h0 : κ.hom ≫ φ.hom = 0 := Limits.kernel.condition φ.hom
        exact (cancel_epi κ.hom).mp (h0.trans Limits.comp_zero.symm)
      have hK0 : IsZero K :=
        (((isRegularSimple_iff (orbitSimple.{u, v, w} hS u)).mp
          (isRegularSimple_orbitSimple.{u, v, w} hS u)).2.2 hK_reg κ hκ_mono).resolve_right
          hnzK
      have hκ0 : Limits.kernel.ι φ.hom = 0 := ((finMod_isZero_iff K).mp hK0).eq_of_src _ 0
      have hφ_mono : Mono φ.hom :=
        (ShortComplex.exact_of_f_is_kernel
          (ShortComplex.mk (Limits.kernel.ι φ.hom) φ.hom (Limits.kernel.condition φ.hom))
          (Limits.kernelIsKernel φ.hom)).mono_g_iff.mpr hκ0
      have hC_mem : (ModuleCat.finDimProp k Λ) (Limits.cokernel φ.hom) :=
        (ModuleCat.finDimProp_iff k Λ _).mpr
          (Module.Finite.of_surjective ((Limits.cokernel.π φ.hom).hom.restrictScalars k)
            ((ModuleCat.epi_iff_surjective (Limits.cokernel.π φ.hom)).mp inferInstance))
      let C : (ModuleCat.finDimProp k Λ).FullSubcategory := ⟨Limits.cokernel φ.hom, hC_mem⟩
      let q : A ⟶ C := fmHom (Limits.cokernel.π φ.hom)
      have hq_zero : φ.hom ≫ q.hom = 0 := Limits.cokernel.condition φ.hom
      have hq_epi : Epi q.hom := by change Epi (Limits.cokernel.π φ.hom); infer_instance
      let sc_mod : ShortComplex (ModuleCat.{max u v w} Λ) := ShortComplex.mk φ.hom q.hom hq_zero
      have hsc_mod : sc_mod.ShortExact :=
        ShortComplex.ShortExact.mk'
          (ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel φ.hom))
          hφ_mono hq_epi
      have hsc_fm : (ShortComplex.mk φ q (fm_ext hq_zero)).ShortExact :=
        fullSub_shortExact_of_map_mod (ModuleCat.finDimProp k Λ) hsc_mod
      have hC_tube : orbitTube.{u, v, w} hS C :=
        (orbitTube_isClosedUnderCokernels.{u, v, w} hS).cokernels_le C
          (.of_isColimit φ (CokernelCofork.ofπ q (fm_ext hq_zero)) hsc_fm.gIsCokernel
            ⟨orbitTube_orbitSimple.{u, v, w} hS u, hA⟩)
      have hC_tot : totalDim.{u, v, w} k Q C.obj < n := by
        have : FiniteDimensional k sc_mod.X₁ := (orbitSimple.{u, v, w} hS u).2
        have : FiniteDimensional k sc_mod.X₂ := A.2
        have : FiniteDimensional k sc_mod.X₃ := C.2
        have htot := totalDim_shortExact.{u, v, w} hsc_mod
        change totalDim.{u, v, w} k Q A.obj =
          totalDim.{u, v, w} k Q (orbitSimple.{u, v, w} hS u).obj +
          totalDim.{u, v, w} k Q C.obj at htot
        have hpos : 0 < totalDim.{u, v, w} k Q (orbitSimple.{u, v, w} hS u).obj :=
          totalDim_pos_of_not_isZero.{u, v, w} _
            ((finMod_isZero_iff _).not.mp (isRegularSimple_orbitSimple.{u, v, w} hS u).not_isZero)
        omega
      exact hext hsc_fm (orbitTube_orbitSimple.{u, v, w} hS u) hC_tube
        (hsimple u) (ih _ hC_tot C (le_refl _) hC_tube)
  exact fun A hA ↦ hmain _ A (le_refl _) hA

end Helpers

/-! ### 2. Direct-Limit Vertex Spaces and Stabilization -/

section DirectLimitSpace

variable {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v}
  [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
  {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
  (hS : isRegularSimple k (pathAlgebra k Q) S)

/-- Transition linear map `Hom(P(u, l), M) →ₗ[k] Hom(P(u, m), M)` given by precomposition
with `regularTubeRayProjLe hS u hlm`. -/
@[expose] noncomputable def regularTubeTransition
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l m : ℕ) (hlm : l ≤ m) :
    ((regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj) →ₗ[k]
      ((regularTubeRay.{u, v, w} hS u m).obj ⟶ M.obj) where
  toFun f := (regularTubeRayProjLe.{u, v, w} hS u hlm).hom ≫ f
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private lemma regularTubeTransition_apply
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    {l m : ℕ} (hlm : l ≤ m) (f : (regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj) :
    regularTubeTransition.{u, v, w} hS M u l m hlm f =
      (regularTubeRayProjLe.{u, v, w} hS u hlm).hom ≫ f := rfl

private lemma regularTubeTransition_injective
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    {l m : ℕ} (hlm : l ≤ m) :
    Function.Injective (regularTubeTransition.{u, v, w} hS M u l m hlm) := by
  intro f g h
  have := epi_regularTubeRayProjLe_hom.{u, v, w} hS u hlm
  exact (cancel_epi (regularTubeRayProjLe.{u, v, w} hS u hlm).hom).mp h

private instance instDirectedSystemRegularTubeTransition
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    DirectedSystem (fun l ↦ (regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj)
      (fun l m hlm x ↦ regularTubeTransition.{u, v, w} hS M u l m hlm x) where
  map_self l x := by
    dsimp [regularTubeTransition]
    rw [regularTubeRayProjLe_refl.{u, v, w}, ObjectProperty.FullSubcategory.id_hom,
      Category.id_comp]
  map_map {l m n} hlm hmn x := by
    dsimp [regularTubeTransition]
    rw [← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
      regularTubeRayProjLe_comp.{u, v, w}]

/-- Direct-limit vertex vector space `lim_l Hom(P(u, l), M)` at cyclic vertex `u`. -/
abbrev regularTubeVertexSpace
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) : Type (max u v w) :=
  Module.DirectLimit (fun l ↦ (regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj)
    (regularTubeTransition.{u, v, w} hS M u)

/-- Canonical map `Hom(P(u, l), M) →ₗ[k] regularTubeVertexSpace hS M u` into the direct limit. -/
noncomputable def regularTubeVertexSpaceOf
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    ((regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj) →ₗ[k]
      regularTubeVertexSpace.{u, v, w} hS M u :=
  Module.DirectLimit.of k ℕ (fun n ↦ (regularTubeRay.{u, v, w} hS u n).obj ⟶ M.obj)
    (regularTubeTransition.{u, v, w} hS M u) l

/-- Precomposing with `regularTubeRayProjLe hS u hlm` commutes with `regularTubeVertexSpaceOf`. -/
@[simp] theorem regularTubeVertexSpaceOf_projLe
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) {l m : ℕ} (hlm : l ≤ m)
    (f : (regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj) :
    regularTubeVertexSpaceOf.{u, v, w} hS M u m
        ((regularTubeRayProjLe.{u, v, w} hS u hlm).hom ≫ f) =
      regularTubeVertexSpaceOf.{u, v, w} hS M u l f := by
  dsimp [regularTubeVertexSpaceOf]
  rw [← regularTubeTransition_apply.{u, v, w} hS M u hlm f]
  exact Module.DirectLimit.of_f (R := k) (ι := ℕ)
    (G := fun n ↦ (regularTubeRay.{u, v, w} hS u n).obj ⟶ M.obj)
    (f := regularTubeTransition.{u, v, w} hS M u)

/-- Every vector in `regularTubeVertexSpace hS M u` comes from some finite ray level `l`. -/
theorem regularTubeVertexSpace_exists_of
    {M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    {u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)}
    (z : regularTubeVertexSpace.{u, v, w} hS M u) :
    ∃ (l : ℕ) (f : (regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj),
      regularTubeVertexSpaceOf.{u, v, w} hS M u l f = z :=
  Module.DirectLimit.exists_of z

/-- Induction principle on `regularTubeVertexSpace hS M u` along generators from ray levels. -/
theorem regularTubeVertexSpace_induction_on
    {M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    {u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)}
    {P : regularTubeVertexSpace.{u, v, w} hS M u → Prop}
    (z : regularTubeVertexSpace.{u, v, w} hS M u)
    (ih : ∀ (l : ℕ) (f : (regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj),
      P (regularTubeVertexSpaceOf.{u, v, w} hS M u l f)) : P z :=
  Module.DirectLimit.induction_on z ih

/-- Every canonical insertion `regularTubeVertexSpaceOf hS M u l` is injective. -/
theorem regularTubeVertexSpaceOf_injective
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    Function.Injective (regularTubeVertexSpaceOf.{u, v, w} hS M u l) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨m, hlm, hm⟩ := Module.DirectLimit.of.zero_exact (by exact hf)
  exact regularTubeTransition_injective.{u, v, w} hS M u hlm
    (hm.trans (regularTubeTransition.{u, v, w} hS M u l m hlm).map_zero.symm)

/-- At level `0`, `regularTubeVertexSpaceOf hS M u 0` is injective. -/
theorem of_zero_injective_regularTubeVertexSpace
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    Function.Injective (regularTubeVertexSpaceOf.{u, v, w} hS M u 0) :=
  regularTubeVertexSpaceOf_injective.{u, v, w} hS M u 0

private lemma exists_stabilize_regularTubeRay_hom_at
    {M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hM : orbitTube.{u, v, w} hS M) (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    ∃ l₀ : ℕ, ∀ m : ℕ, ∀ hlm : l₀ ≤ m,
      Function.Bijective (regularTubeTransition.{u, v, w} hS M u l₀ m hlm) := by
  classical
  obtain ⟨B, hB⟩ := exists_regularTubeRay_hom_dim_bound.{u, v, w} hS hM u
  let D : Finset ℕ := (Finset.range (B + 1)).filter
    (fun d ↦ ∃ l : ℕ, Module.finrank k ((regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj) = d)
  have hD_ne : D.Nonempty :=
    ⟨Module.finrank k ((regularTubeRay.{u, v, w} hS u 0).obj ⟶ M.obj),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB 0)), 0, rfl⟩⟩
  obtain ⟨l₀, hl₀⟩ := (Finset.mem_filter.mp (D.max'_mem hD_ne)).2
  refine ⟨l₀, fun m hlm ↦ ?_⟩
  have _ := finiteDimensional_hom_moduleCat (k := k) (regularTubeRay.{u, v, w} hS u l₀).obj M.obj
  have _ := finiteDimensional_hom_moduleCat (k := k) (regularTubeRay.{u, v, w} hS u m).obj M.obj
  have hle : Module.finrank k ((regularTubeRay.{u, v, w} hS u l₀).obj ⟶ M.obj) ≤
      Module.finrank k ((regularTubeRay.{u, v, w} hS u m).obj ⟶ M.obj) :=
    (regularTubeTransition.{u, v, w} hS M u l₀ m hlm).finrank_le_finrank_of_injective
      (regularTubeTransition_injective.{u, v, w} hS M u hlm)
  have hge : Module.finrank k ((regularTubeRay.{u, v, w} hS u m).obj ⟶ M.obj) ≤
      Module.finrank k ((regularTubeRay.{u, v, w} hS u l₀).obj ⟶ M.obj) := by
    rw [hl₀]
    exact D.le_max' _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB m)), m, rfl⟩)
  have hinj := regularTubeTransition_injective.{u, v, w} hS M u hlm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm hle hge)).mp hinj⟩

/-- Stabilization of `Hom(P(u, l), M)` for `M ∈ orbitTube hS`: there is a uniform threshold
`L₀` beyond which every canonical map `regularTubeVertexSpaceOf hS M u l` is bijective. -/
theorem exists_stabilize_regularTubeRay_hom
    {M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hM : orbitTube.{u, v, w} hS M) :
    ∃ L₀ : ℕ, ∀ (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ), L₀ ≤ l →
      Function.Bijective (regularTubeVertexSpaceOf.{u, v, w} hS M u l) := by
  choose l_u hl_u using fun u ↦ exists_stabilize_regularTubeRay_hom_at.{u, v, w} hS hM u
  refine ⟨∑ u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS), l_u u, fun u l hLl ↦ ?_⟩
  have hl₀l : l_u u ≤ l :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)).trans hLl
  refine ⟨regularTubeVertexSpaceOf_injective.{u, v, w} hS M u l, fun z ↦ ?_⟩
  obtain ⟨m, y, rfl⟩ := regularTubeVertexSpace_exists_of.{u, v, w} hS z
  let n := max l m
  have hl₀n : l_u u ≤ n := hl₀l.trans (le_max_left l m)
  obtain ⟨x₀, hx₀⟩ := (hl_u u n hl₀n).2
    (regularTubeTransition.{u, v, w} hS M u m n (le_max_right l m) y)
  refine ⟨regularTubeTransition.{u, v, w} hS M u (l_u u) l hl₀l x₀, ?_⟩
  rw [← regularTubeVertexSpaceOf_projLe.{u, v, w} hS M u (le_max_left l m)]
  have hcomp : (regularTubeRayProjLe.{u, v, w} hS u (le_max_left l m)).hom ≫
      regularTubeTransition.{u, v, w} hS M u (l_u u) l hl₀l x₀ =
      regularTubeTransition.{u, v, w} hS M u (l_u u) n hl₀n x₀ := by
    simp only [regularTubeTransition_apply, ← Category.assoc,
      ← ObjectProperty.FullSubcategory.comp_hom, regularTubeRayProjLe_comp.{u, v, w}]
  rw [hcomp, hx₀, regularTubeTransition_apply,
    regularTubeVertexSpaceOf_projLe.{u, v, w} hS M u (le_max_right l m)]

/-- Linear isomorphism `Hom(P(u, l), M) ≃ₗ[k] regularTubeVertexSpace hS M u` above a
stabilization level. -/
noncomputable def regularTubeVertexSpaceOfEquiv
    {M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ)
    (hl : Function.Bijective (regularTubeVertexSpaceOf.{u, v, w} hS M u l)) :
    ((regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj) ≃ₗ[k]
      regularTubeVertexSpace.{u, v, w} hS M u :=
  LinearEquiv.ofBijective (regularTubeVertexSpaceOf.{u, v, w} hS M u l) hl

/-- For `orbitTube hS M`, every vertex space `regularTubeVertexSpace hS M u` is
finite-dimensional over `k`. -/
theorem finiteDimensional_regularTubeVertexSpace
    {M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hM : orbitTube.{u, v, w} hS M) (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    FiniteDimensional k (regularTubeVertexSpace.{u, v, w} hS M u) := by
  obtain ⟨L₀, hL₀⟩ := exists_stabilize_regularTubeRay_hom.{u, v, w} hS hM
  have _ := finiteDimensional_hom_moduleCat (k := k) (regularTubeRay.{u, v, w} hS u L₀).obj M.obj
  exact (regularTubeVertexSpaceOfEquiv.{u, v, w} hS u L₀ (hL₀ u L₀ (le_refl L₀))).finiteDimensional

noncomputable instance instFiniteDimensionalRegularTubeVertexSpace
    (M : (orbitTube.{u, v, w} hS).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    FiniteDimensional k (regularTubeVertexSpace.{u, v, w} hS M.obj u) :=
  finiteDimensional_regularTubeVertexSpace.{u, v, w} hS M.2 u

end DirectLimitSpace

/-! ### 3. Arrow Maps, Cyclic Representation, Exactness, and Nilpotency -/

section RepAndExactness

variable {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v}
  [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
  {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
  (hS : isRegularSimple k (pathAlgebra k Q) S)

private lemma regularTubeRayIncl_zero_comp_proj
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    regularTubeRayIncl.{u, v, w} hS u 0 ≫ regularTubeRayProj.{u, v, w} hS u 0 = 0 := by
  have : IsIso (regularTubeRayTopProj.{u, v, w} hS u 0) := by
    rw [regularTubeRayTopProj_zero.{u, v, w}]; infer_instance
  rw [← cancel_mono (regularTubeRayTopProj.{u, v, w} hS u 0), Limits.zero_comp, Category.assoc,
    regularTubeRayProj_comp_topProj.{u, v, w}, regularTubeRayIncl_comp_topProj.{u, v, w}]

private lemma regularTubeRayCast_comp_projLe
    {u₁ u₂ : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} (h : u₁ = u₂) {l m : ℕ}
    (hlm : l ≤ m) :
    eqToHom (congrArg (fun w ↦ regularTubeRay.{u, v, w} hS w m) h) ≫
        regularTubeRayProjLe.{u, v, w} hS u₂ hlm =
      regularTubeRayProjLe.{u, v, w} hS u₁ hlm ≫
        eqToHom (congrArg (fun w ↦ regularTubeRay.{u, v, w} hS w l) h) := by
  cases h; simp

private noncomputable def regularTubeArrowStep
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    {u v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} (e : u ⟶ v) :
    ∀ l : ℕ, ((regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj) →ₗ[k]
      regularTubeVertexSpace.{u, v, w} hS M v
  | 0 => 0
  | l + 1 =>
    let cast := eqToHom (congrArg (fun w ↦ regularTubeRay.{u, v, w} hS w l)
      (CyclicQuiver.ext e.down))
    let pre : ((regularTubeRay.{u, v, w} hS u (l + 1)).obj ⟶ M.obj) →ₗ[k]
        ((regularTubeRay.{u, v, w} hS v l).obj ⟶ M.obj) :=
      { toFun := fun f ↦ (cast ≫ regularTubeRayIncl.{u, v, w} hS u l).hom ≫ f
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    (regularTubeVertexSpaceOf.{u, v, w} hS M v l).comp pre

private lemma regularTubeArrowStep_compat
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    {u v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} (e : u ⟶ v)
    (l m : ℕ) (hlm : l ≤ m) (f : (regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj) :
    regularTubeArrowStep.{u, v, w} hS M e m (regularTubeTransition.{u, v, w} hS M u l m hlm f) =
      regularTubeArrowStep.{u, v, w} hS M e l f := by
  cases l with
  | zero =>
    cases m with
    | zero => simp [regularTubeArrowStep]
    | succ m' =>
      dsimp [regularTubeArrowStep, regularTubeTransition]
      have hzero : regularTubeRayIncl.{u, v, w} hS u m' ≫
          regularTubeRayProjLe.{u, v, w} hS u (Nat.zero_le (m' + 1)) = 0 := by
        rw [← regularTubeRayProjLe_comp.{u, v, w} hS u (Nat.le_succ 0)
            (Nat.succ_le_succ (Nat.zero_le m')),
          ← Category.assoc, regularTubeRayIncl_comp_projLe.{u, v, w} hS u (Nat.zero_le m'),
          Category.assoc, regularTubeRayProjLe_step.{u, v, w},
          regularTubeRayIncl_zero_comp_proj.{u, v, w}, Limits.comp_zero]
      have hzero' : ((eqToHom (congrArg (fun w ↦ regularTubeRay.{u, v, w} hS w m')
            (CyclicQuiver.ext e.down))).hom ≫ (regularTubeRayIncl.{u, v, w} hS u m').hom) ≫
          (regularTubeRayProjLe.{u, v, w} hS u (Nat.zero_le (m' + 1))).hom = 0 := by
        rw [← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.FullSubcategory.comp_hom,
          Category.assoc, hzero, Limits.comp_zero]
        rfl
      rw [← Category.assoc, hzero', Limits.zero_comp, map_zero]
  | succ l' =>
    cases m with
    | zero => omega
    | succ m' =>
      have hlm' : l' ≤ m' := Nat.le_of_succ_le_succ hlm
      dsimp [regularTubeArrowStep, regularTubeTransition]
      have hcomm : (eqToHom (congrArg (fun w ↦ regularTubeRay.{u, v, w} hS w m')
            (CyclicQuiver.ext e.down)) ≫ regularTubeRayIncl.{u, v, w} hS u m') ≫
          regularTubeRayProjLe.{u, v, w} hS u hlm =
          regularTubeRayProjLe.{u, v, w} hS v hlm' ≫
            (eqToHom (congrArg (fun w ↦ regularTubeRay.{u, v, w} hS w l')
              (CyclicQuiver.ext e.down)) ≫ regularTubeRayIncl.{u, v, w} hS u l') := by
        rw [Category.assoc, regularTubeRayIncl_comp_projLe.{u, v, w} hS u hlm', ← Category.assoc,
          regularTubeRayCast_comp_projLe.{u, v, w} hS (CyclicQuiver.ext e.down) hlm',
          Category.assoc]
      have hcomm' := congrArg (·.hom) hcomm
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.FullSubcategory.comp_hom] at hcomm'
      rw [← Category.assoc, hcomm', Category.assoc, Category.assoc]
      simp [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]

/-- Arrow action `regularTubeVertexSpace hS M u →ₗ[k] regularTubeVertexSpace hS M v` for
`e : u ⟶ v`, induced by precomposition with `regularTubeRayIncl` on `l + 1` and `0` on `l = 0`. -/
noncomputable def regularTubeArrowMap
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    {u v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} (e : u ⟶ v) :
    regularTubeVertexSpace.{u, v, w} hS M u →ₗ[k]
      regularTubeVertexSpace.{u, v, w} hS M v :=
  Module.DirectLimit.lift k ℕ (fun l ↦ (regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj)
    (regularTubeTransition.{u, v, w} hS M u) (regularTubeArrowStep.{u, v, w} hS M e)
    (fun l m hlm f ↦ regularTubeArrowStep_compat.{u, v, w} hS M e l m hlm f)

/-- `regularTubeArrowMap` kills elements at ray level `0`. -/
@[simp] theorem regularTubeArrowMap_of_zero
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    {u v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} (e : u ⟶ v)
    (f : (regularTubeRay.{u, v, w} hS u 0).obj ⟶ M.obj) :
    regularTubeArrowMap.{u, v, w} hS M e (regularTubeVertexSpaceOf.{u, v, w} hS M u 0 f) = 0 := by
  dsimp [regularTubeArrowMap, regularTubeVertexSpaceOf]
  exact Module.DirectLimit.lift_of (regularTubeArrowStep.{u, v, w} hS M e) _ f

/-- `regularTubeArrowMap` on ray level `l + 1` precomposes with `regularTubeRayIncl hS u l`. -/
@[simp] theorem regularTubeArrowMap_of_succ
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    {u v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} (e : u ⟶ v) (l : ℕ)
    (f : (regularTubeRay.{u, v, w} hS u (l + 1)).obj ⟶ M.obj) :
    regularTubeArrowMap.{u, v, w} hS M e (regularTubeVertexSpaceOf.{u, v, w} hS M u (l + 1) f) =
      regularTubeVertexSpaceOf.{u, v, w} hS M v l
        ((eqToHom (congrArg (fun w ↦ regularTubeRay.{u, v, w} hS w l)
          (CyclicQuiver.ext e.down)) ≫ regularTubeRayIncl.{u, v, w} hS u l).hom ≫ f) := by
  dsimp [regularTubeArrowMap, regularTubeVertexSpaceOf]
  exact Module.DirectLimit.lift_of (regularTubeArrowStep.{u, v, w} hS M e) _ f

/-- Ambient representation of `CyclicQuiver (regularSimplePeriod hS)` associated to `M`. -/
@[expose] noncomputable def regularTubeRep
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    QuiverRep.{max u v w, 0, 0, max u v w} k (CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :=
  Paths.lift
    { obj := fun u ↦ ModuleCat.of k (regularTubeVertexSpace.{u, v, w} hS M u)
      map := fun e ↦ ModuleCat.ofHom (regularTubeArrowMap.{u, v, w} hS M e) }

/-- Vertex space of `regularTubeRep hS M` at `u`. -/
@[simp] theorem regularTubeRep_obj
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    ((regularTubeRep.{u, v, w} hS M).obj ((Paths.of _).obj u) : Type (max u v w)) =
      regularTubeVertexSpace.{u, v, w} hS M u := rfl

/-- Action of a single arrow path `e.toPath` on `regularTubeRep hS M`. -/
@[simp] theorem regularTubeRep_map_toPath
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    {u v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} (e : u ⟶ v) :
    ((regularTubeRep.{u, v, w} hS M).map (Quiver.Hom.toPath e)).hom =
      regularTubeArrowMap.{u, v, w} hS M e := by
  dsimp [regularTubeRep]
  change (𝟙 _ ≫ ModuleCat.ofHom (regularTubeArrowMap.{u, v, w} hS M e)).hom = _
  rw [Category.id_comp]; rfl

/-- Induced linear map on `regularTubeVertexSpace` at vertex `u` from `φ : M ⟶ N`. -/
noncomputable def regularTubeVertexMap
    {M N : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory} (φ : M ⟶ N)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    regularTubeVertexSpace.{u, v, w} hS M u →ₗ[k]
      regularTubeVertexSpace.{u, v, w} hS N u :=
  Module.DirectLimit.map
    (fun l ↦
      { toFun := fun f ↦ f ≫ φ.hom
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp })
    (fun l m hlm ↦ by ext f; simp [regularTubeTransition, Category.assoc])

/-- Action of `regularTubeVertexMap` on generators from ray level `l`. -/
@[simp] theorem regularTubeVertexMap_of
    {M N : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory} (φ : M ⟶ N)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ)
    (f : (regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj) :
    regularTubeVertexMap.{u, v, w} hS φ u (regularTubeVertexSpaceOf.{u, v, w} hS M u l f) =
      regularTubeVertexSpaceOf.{u, v, w} hS N u l (f ≫ φ.hom) := by
  dsimp [regularTubeVertexMap, regularTubeVertexSpaceOf]
  simp only [Module.DirectLimit.map_apply_of]
  rfl

@[simp] theorem regularTubeVertexMap_id
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    regularTubeVertexMap.{u, v, w} hS (𝟙 M) u = LinearMap.id := by
  apply Module.DirectLimit.hom_ext; intro l; ext f
  change regularTubeVertexMap.{u, v, w} hS (𝟙 M) u
    (regularTubeVertexSpaceOf.{u, v, w} hS M u l f) =
    regularTubeVertexSpaceOf.{u, v, w} hS M u l f
  simp

@[simp] theorem regularTubeVertexMap_comp
    {L M N : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (φ : L ⟶ M) (ψ : M ⟶ N) (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    regularTubeVertexMap.{u, v, w} hS (φ ≫ ψ) u =
      (regularTubeVertexMap.{u, v, w} hS ψ u).comp (regularTubeVertexMap.{u, v, w} hS φ u) := by
  apply Module.DirectLimit.hom_ext; intro l; ext f
  change regularTubeVertexMap.{u, v, w} hS (φ ≫ ψ) u
      (regularTubeVertexSpaceOf.{u, v, w} hS L u l f) =
    regularTubeVertexMap.{u, v, w} hS ψ u
      (regularTubeVertexMap.{u, v, w} hS φ u (regularTubeVertexSpaceOf.{u, v, w} hS L u l f))
  simp [Category.assoc]

private lemma regularTubeArrowMap_naturality
    {M N : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory} (φ : M ⟶ N)
    {u v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} (e : u ⟶ v) :
    (regularTubeVertexMap.{u, v, w} hS φ v).comp (regularTubeArrowMap.{u, v, w} hS M e) =
      (regularTubeArrowMap.{u, v, w} hS N e).comp (regularTubeVertexMap.{u, v, w} hS φ u) := by
  apply Module.DirectLimit.hom_ext; intro l; ext f
  change regularTubeVertexMap.{u, v, w} hS φ v
      (regularTubeArrowMap.{u, v, w} hS M e (regularTubeVertexSpaceOf.{u, v, w} hS M u l f)) =
    regularTubeArrowMap.{u, v, w} hS N e
      (regularTubeVertexMap.{u, v, w} hS φ u (regularTubeVertexSpaceOf.{u, v, w} hS M u l f))
  cases l with
  | zero => simp
  | succ l' => simp [Category.assoc]

/-- Natural transformation `regularTubeRep hS M ⟶ regularTubeRep hS N` induced by `φ : M ⟶ N`. -/
noncomputable def regularTubeRepMap
    {M N : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory} (φ : M ⟶ N) :
    regularTubeRep.{u, v, w} hS M ⟶ regularTubeRep.{u, v, w} hS N where
  app u := ModuleCat.ofHom (regularTubeVertexMap.{u, v, w} hS φ u)
  naturality {x y} p := by
    suffices h : ∀ {a b : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)}
        (q : Quiver.Path a b) (z : regularTubeVertexSpace.{u, v, w} hS M a),
        regularTubeVertexMap.{u, v, w} hS φ b
            (((regularTubeRep.{u, v, w} hS M).map
              (q : (Paths.of _).obj a ⟶ (Paths.of _).obj b)).hom z) =
          ((regularTubeRep.{u, v, w} hS N).map
            (q : (Paths.of _).obj a ⟶ (Paths.of _).obj b)).hom
              (regularTubeVertexMap.{u, v, w} hS φ a z) by
      apply ModuleCat.hom_ext; ext z; exact h p z
    intro a b q
    induction q with
    | nil => intro z; rfl
    | @cons b c q e ih =>
      intro z
      have h1 := LinearMap.congr_fun (regularTubeArrowMap_naturality.{u, v, w} hS φ e)
        (((regularTubeRep.{u, v, w} hS M).map
          (q : (Paths.of _).obj a ⟶ (Paths.of _).obj b)).hom z)
      exact h1.trans (congrArg (regularTubeArrowMap.{u, v, w} hS N e) (ih z))

@[simp] theorem regularTubeRepMap_app
    {M N : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory} (φ : M ⟶ N)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    ((regularTubeRepMap.{u, v, w} hS φ).app ((Paths.of _).obj u)).hom =
      regularTubeVertexMap.{u, v, w} hS φ u := by
  rfl

@[simp] theorem regularTubeRepMap_id
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    regularTubeRepMap.{u, v, w} hS (𝟙 M) = 𝟙 (regularTubeRep.{u, v, w} hS M) := by
  apply NatTrans.ext; funext (u : CyclicQuiver _); apply ModuleCat.hom_ext
  change regularTubeVertexMap.{u, v, w} hS (𝟙 M) u = LinearMap.id
  simp

@[simp] theorem regularTubeRepMap_comp
    {L M N : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (φ : L ⟶ M) (ψ : M ⟶ N) :
    regularTubeRepMap.{u, v, w} hS (φ ≫ ψ) =
      regularTubeRepMap.{u, v, w} hS φ ≫ regularTubeRepMap.{u, v, w} hS ψ := by
  apply NatTrans.ext; funext (u : CyclicQuiver _); apply ModuleCat.hom_ext
  change regularTubeVertexMap.{u, v, w} hS (φ ≫ ψ) u =
    (regularTubeVertexMap.{u, v, w} hS ψ u).comp (regularTubeVertexMap.{u, v, w} hS φ u)
  simp

@[simp] theorem regularTubeRepMap_zero
    (M N : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    regularTubeRepMap.{u, v, w} hS (0 : M ⟶ N) = 0 := by
  apply NatTrans.ext; funext (u : CyclicQuiver _); apply ModuleCat.hom_ext
  ext z
  obtain ⟨l, f, rfl⟩ := regularTubeVertexSpace_exists_of.{u, v, w} hS z
  change regularTubeVertexMap.{u, v, w} hS (0 : M ⟶ N) u
    (regularTubeVertexSpaceOf.{u, v, w} hS M u l f) = 0
  simp

@[simp] theorem regularTubeRepMap_add
    {M N : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory} (φ ψ : M ⟶ N) :
    regularTubeRepMap.{u, v, w} hS (φ + ψ) =
      regularTubeRepMap.{u, v, w} hS φ + regularTubeRepMap.{u, v, w} hS ψ := by
  apply NatTrans.ext; funext (u : CyclicQuiver _); apply ModuleCat.hom_ext
  ext z
  obtain ⟨l, f, rfl⟩ := regularTubeVertexSpace_exists_of.{u, v, w} hS z
  change regularTubeVertexMap.{u, v, w} hS (φ + ψ) u
      (regularTubeVertexSpaceOf.{u, v, w} hS M u l f) =
    regularTubeVertexMap.{u, v, w} hS φ u (regularTubeVertexSpaceOf.{u, v, w} hS M u l f) +
      regularTubeVertexMap.{u, v, w} hS ψ u (regularTubeVertexSpaceOf.{u, v, w} hS M u l f)
  simp [ObjectProperty.add_hom, Preadditive.comp_add]

@[simp] theorem regularTubeRepMap_smul
    {M N : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory} (c : k) (φ : M ⟶ N) :
    regularTubeRepMap.{u, v, w} hS (c • φ) = c • regularTubeRepMap.{u, v, w} hS φ := by
  apply NatTrans.ext; funext (u : CyclicQuiver _); apply ModuleCat.hom_ext
  ext z
  obtain ⟨l, f, rfl⟩ := regularTubeVertexSpace_exists_of.{u, v, w} hS z
  change regularTubeVertexMap.{u, v, w} hS (c • φ) u
      (regularTubeVertexSpaceOf.{u, v, w} hS M u l f) =
    c • regularTubeVertexMap.{u, v, w} hS φ u (regularTubeVertexSpaceOf.{u, v, w} hS M u l f)
  simp [ObjectProperty.smul_hom, Linear.comp_smul]

/-- Vertexwise exactness of `regularTubeRepMap` on any short exact sequence whose left term lies in
`orbitTube hS`. -/
theorem regularTubeVertexMap_shortExact
    (sc : ShortComplex (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (hsc : sc.ShortExact) (h₁ : orbitTube.{u, v, w} hS sc.X₁)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    (ShortComplex.moduleCatMk
      (regularTubeVertexMap.{u, v, w} hS sc.f u)
      (regularTubeVertexMap.{u, v, w} hS sc.g u) (by
        apply Module.DirectLimit.hom_ext; intro l; ext f
        change regularTubeVertexMap.{u, v, w} hS sc.g u
          (regularTubeVertexMap.{u, v, w} hS sc.f u
            (regularTubeVertexSpaceOf.{u, v, w} hS sc.X₁ u l f)) = 0
        simp [Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, sc.zero])).ShortExact := by
  have hsc_mod := fullSub_shortExact_map (ModuleCat.finDimProp k (pathAlgebra k Q)) hsc
  have : Mono sc.f.hom := hsc_mod.mono_f
  have hmono : Mono (ModuleCat.ofHom (regularTubeVertexMap.{u, v, w} hS sc.f u)) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨l, f, rfl⟩ := regularTubeVertexSpace_exists_of.{u, v, w} hS z
    change regularTubeVertexMap.{u, v, w} hS sc.f u
      (regularTubeVertexSpaceOf.{u, v, w} hS sc.X₁ u l f) = 0 at hz
    rw [regularTubeVertexMap_of] at hz
    obtain ⟨m, hlm, hm⟩ := Module.DirectLimit.of.zero_exact hz
    have hm0 : ((regularTubeRayProjLe.{u, v, w} hS u hlm).hom ≫ f) ≫ sc.f.hom = 0 := by
      simpa [regularTubeTransition_apply, Category.assoc] using hm
    have hpf : (regularTubeRayProjLe.{u, v, w} hS u hlm).hom ≫ f = 0 :=
      (cancel_mono sc.f.hom).mp (hm0.trans Limits.zero_comp.symm)
    rw [← regularTubeVertexSpaceOf_projLe.{u, v, w} hS sc.X₁ u hlm f, hpf, map_zero]
  have hepi : Epi (ModuleCat.ofHom (regularTubeVertexMap.{u, v, w} hS sc.g u)) := by
    rw [ModuleCat.epi_iff_surjective]
    obtain ⟨m, hm⟩ := exists_regularTubeRay_ext_kill_of_orbitTube.{u, v, w} hS h₁
    intro w
    obtain ⟨l, x₃, rfl⟩ := regularTubeVertexSpace_exists_of.{u, v, w} hS w
    let p := (regularTubeRayProjLe.{u, v, w} hS u (Nat.le_add_right l m)).hom
    have hkill : (Ext.mk₀ (p ≫ x₃)).comp hsc_mod.extClass (zero_add 1) = 0 := by
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc (Ext.mk₀ p) (Ext.mk₀ x₃)
        hsc_mod.extClass (zero_add 0) (add_zero 1) (zero_add 1)]
      exact hm l u ((Ext.mk₀ x₃).comp hsc_mod.extClass (add_zero 1))
    obtain ⟨e₂, he₂⟩ := Ext.covariant_sequence_exact₃
      (regularTubeRay.{u, v, w} hS u (l + m)).obj hsc_mod (Ext.mk₀ (p ≫ x₃)) (zero_add 1) hkill
    refine ⟨regularTubeVertexSpaceOf.{u, v, w} hS sc.X₂ u (l + m)
      (Ext.linearEquiv₀ (R := k) e₂), ?_⟩
    change regularTubeVertexMap.{u, v, w} hS sc.g u
      (regularTubeVertexSpaceOf.{u, v, w} hS sc.X₂ u (l + m) (Ext.linearEquiv₀ (R := k) e₂)) = _
    have hcomp : Ext.linearEquiv₀ (R := k) e₂ ≫ sc.g.hom = p ≫ x₃ := by
      apply (Ext.linearEquiv₀ (R := k)).symm.injective
      rw [Ext.linearEquiv₀_symm_apply, Ext.linearEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
        Ext.mk₀_linearEquiv₀_apply]
      exact he₂
    rw [regularTubeVertexMap_of, hcomp, regularTubeVertexSpaceOf_projLe]
  refine ShortComplex.ShortExact.mk' ?_ hmono hepi
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  obtain ⟨l, x₂, rfl⟩ := regularTubeVertexSpace_exists_of.{u, v, w} hS z
  change regularTubeVertexMap.{u, v, w} hS sc.g u
    (regularTubeVertexSpaceOf.{u, v, w} hS sc.X₂ u l x₂) = 0 at hz
  rw [regularTubeVertexMap_of] at hz
  obtain ⟨m, hlm, hm⟩ := Module.DirectLimit.of.zero_exact hz
  let x₂' := (regularTubeRayProjLe.{u, v, w} hS u hlm).hom ≫ x₂
  have hx₂' : (Ext.mk₀ x₂').comp (Ext.mk₀ sc.g.hom) (add_zero 0) = 0 := by
    rw [Ext.mk₀_comp_mk₀]
    have hx0 : x₂' ≫ sc.g.hom = 0 := by
      simpa [x₂', regularTubeTransition_apply, Category.assoc] using hm
    rw [hx0, Ext.mk₀_zero]
  obtain ⟨e₁, he₁⟩ := Ext.covariant_sequence_exact₂
    (regularTubeRay.{u, v, w} hS u m).obj hsc_mod (Ext.mk₀ x₂') hx₂'
  refine ⟨regularTubeVertexSpaceOf.{u, v, w} hS sc.X₁ u m (Ext.linearEquiv₀ (R := k) e₁), ?_⟩
  have hcomp : Ext.linearEquiv₀ (R := k) e₁ ≫ sc.f.hom = x₂' := by
    apply (Ext.linearEquiv₀ (R := k)).symm.injective
    rw [Ext.linearEquiv₀_symm_apply, Ext.linearEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
      Ext.mk₀_linearEquiv₀_apply]
    exact he₁
  change regularTubeVertexMap.{u, v, w} hS sc.f u
    (regularTubeVertexSpaceOf.{u, v, w} hS sc.X₁ u m (Ext.linearEquiv₀ (R := k) e₁)) = _
  rw [regularTubeVertexMap_of, hcomp]
  exact regularTubeVertexSpaceOf_projLe.{u, v, w} hS sc.X₂ u hlm x₂

/-- Exactness of `regularTubeRepMap` on short exact sequences in `FinMod` with left term in
`orbitTube hS`. -/
theorem regularTubeRep_exact
    (sc : ShortComplex (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (hsc : sc.ShortExact) (h₁ : orbitTube.{u, v, w} hS sc.X₁) :
    (ShortComplex.mk (regularTubeRepMap.{u, v, w} hS sc.f)
      (regularTubeRepMap.{u, v, w} hS sc.g)
      (by rw [← regularTubeRepMap_comp, sc.zero, regularTubeRepMap_zero])).ShortExact := by
  let r := regularSimplePeriod.{u, v, w} hS
  let E (v : Paths (CyclicQuiver r)) :
      QuiverRep.{max u v w, 0, 0, max u v w} k (CyclicQuiver r) ⥤ ModuleCat.{max u v w} k :=
    (evaluation (Paths (CyclicQuiver r)) (ModuleCat.{max u v w} k)).obj v
  have hrefl : JointlyReflectIsomorphisms E :=
    ⟨fun f _ ↦ by
      have hiso : ∀ v, IsIso (f.app v) := fun v ↦ inferInstanceAs
        (IsIso (((evaluation (Paths (CyclicQuiver r)) (ModuleCat.{max u v w} k)).obj v).map f))
      exact NatIso.isIso_of_isIso_app f⟩
  refine (hrefl.shortExact_iff _).mpr fun v ↦ ?_
  exact regularTubeVertexMap_shortExact.{u, v, w} hS sc hsc h₁ v

/-- Every object `M ∈ orbitTube hS` yields a finite-dimensional nilpotent representation
`regularTubeRep hS M` of `CyclicQuiver (regularSimplePeriod hS)`. -/
theorem isTubeNilpotent_regularTubeRep
    {M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hM : orbitTube.{u, v, w} hS M) :
    isTubeNilpotent.{max u v w} k (regularSimplePeriod.{u, v, w} hS)
      (regularTubeRep.{u, v, w} hS M) := by
  refine orbitTube_induction.{u, v, w} hS
    (P := fun N ↦ isTubeNilpotent.{max u v w} k (regularSimplePeriod.{u, v, w} hS)
      (regularTubeRep.{u, v, w} hS N))
    (fun N hNz ↦ ?_) (fun w ↦ ?_) (fun sc hsc h₁ _ ih₁ ih₃ ↦ ?_) hM
  · have hN0 : IsZero N.obj := (finMod_isZero_iff N).mp hNz
    have hsub : ∀ u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS),
        Subsingleton (regularTubeVertexSpace.{u, v, w} hS N u) := fun u ↦ ⟨fun x y ↦ by
      obtain ⟨l₁, f₁, rfl⟩ := regularTubeVertexSpace_exists_of.{u, v, w} hS x
      obtain ⟨l₂, f₂, rfl⟩ := regularTubeVertexSpace_exists_of.{u, v, w} hS y
      rw [hN0.eq_of_tgt f₁ 0, hN0.eq_of_tgt f₂ 0, map_zero, map_zero]⟩
    refine ⟨isFinDim_iff.mpr fun u ↦ ?_, 0, fun {u v} p _ ↦ ?_⟩
    · have : Subsingleton ((regularTubeRep.{u, v, w} hS N).obj u) := hsub u
      exact FiniteDimensional.of_injective (0 : _ →ₗ[k] k)
        (Function.injective_of_subsingleton _)
    · let v' : CyclicQuiver _ := v
      apply ModuleCat.hom_ext; ext x
      exact (hsub v').elim _ 0
  · have hw := orbitTube_orbitSimple.{u, v, w} hS w
    refine ⟨isFinDim_iff.mpr fun u ↦ ?_, 1, fun {u v} p hp ↦ ?_⟩
    · exact finiteDimensional_regularTubeVertexSpace.{u, v, w} hS hw u
    · cases p with
      | nil => exact absurd hp (by simp)
      | @cons b₀ _ q e =>
        have harrow : ∀ {b c : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} (e' : b ⟶ c),
            regularTubeArrowMap.{u, v, w} hS (orbitSimple.{u, v, w} hS w) e' = 0 := by
          intro b c e'
          apply Module.DirectLimit.hom_ext; intro l; ext f
          change regularTubeArrowMap.{u, v, w} hS (orbitSimple.{u, v, w} hS w) e'
            (regularTubeVertexSpaceOf.{u, v, w} hS (orbitSimple.{u, v, w} hS w) b l f) = 0
          cases l with
          | zero => simp
          | succ l' =>
            rw [regularTubeArrowMap_of_succ]
            obtain ⟨g, hg⟩ := (topProj_precomp_bijective_orbitSimple.{u, v, w} hS b w (l' + 1)).2 f
            dsimp only at hg
            rw [← hg, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
              ← Category.assoc (regularTubeRayIncl.{u, v, w} hS b l').hom,
              regularTubeRayIncl_comp_topProj_hom.{u, v, w}, Limits.zero_comp,
              Limits.comp_zero, map_zero]
        apply ModuleCat.hom_ext; ext x
        have hres :
            regularTubeArrowMap.{u, v, w} hS (orbitSimple.{u, v, w} hS w) e
              (((regularTubeRep.{u, v, w} hS (orbitSimple.{u, v, w} hS w)).map q).hom x) = 0 := by
          rw [harrow e]; rfl
        exact hres
  · exact (isTubeNilpotent k (regularSimplePeriod.{u, v, w} hS)).prop_X₂_of_shortExact
      (regularTubeRep_exact.{u, v, w} hS sc hsc h₁) ih₁ ih₃

end RepAndExactness

/-! ### 4. The Exact Faithful Realization Functor and Simple Hom Identification -/

section RealizationFunctor

variable {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v}
  [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
  {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
  (hS : isRegularSimple k (pathAlgebra k Q) S)

/-- The direct-limit realization functor from `(orbitTube hS).FullSubcategory`
to the nilpotent cyclic tube category `TubeCat k (regularSimplePeriod hS)`. -/
@[expose] noncomputable def regularTubeToTubeCat :
    (orbitTube.{u, v, w} hS).FullSubcategory ⥤
      TubeCat.{max u v w} k (regularSimplePeriod.{u, v, w} hS) where
  obj M :=
    ⟨regularTubeRep.{u, v, w} hS M.obj, isTubeNilpotent_regularTubeRep.{u, v, w} hS M.2⟩
  map φ := ObjectProperty.homMk (regularTubeRepMap.{u, v, w} hS φ.hom)
  map_id M := by apply ObjectProperty.hom_ext; exact regularTubeRepMap_id.{u, v, w} hS M.obj
  map_comp φ ψ := by
    apply ObjectProperty.hom_ext; exact regularTubeRepMap_comp.{u, v, w} hS φ.hom ψ.hom

@[simp] theorem regularTubeToTubeCat_obj_obj (M : (orbitTube.{u, v, w} hS).FullSubcategory) :
    ((regularTubeToTubeCat.{u, v, w} hS).obj M).obj = regularTubeRep.{u, v, w} hS M.obj := rfl

@[simp] theorem regularTubeToTubeCat_map_hom
    {M N : (orbitTube.{u, v, w} hS).FullSubcategory} (φ : M ⟶ N) :
    ((regularTubeToTubeCat.{u, v, w} hS).map φ).hom = regularTubeRepMap.{u, v, w} hS φ.hom := rfl

/-- `regularTubeToTubeCat hS` is an additive functor (hence preserves zero morphisms and finite
biproducts). -/
instance instAdditiveRegularTubeToTubeCat : (regularTubeToTubeCat.{u, v, w} hS).Additive where
  map_add {M N φ ψ} := by
    apply ObjectProperty.hom_ext
    change regularTubeRepMap.{u, v, w} hS (φ + ψ).hom =
      regularTubeRepMap.{u, v, w} hS φ.hom + regularTubeRepMap.{u, v, w} hS ψ.hom
    rw [ObjectProperty.add_hom, regularTubeRepMap_add]

/-- `regularTubeToTubeCat hS` is a `k`-linear functor. -/
instance instLinearRegularTubeToTubeCat : (regularTubeToTubeCat.{u, v, w} hS).Linear k where
  map_smul {M N φ c} := by
    apply ObjectProperty.hom_ext
    change regularTubeRepMap.{u, v, w} hS (c • φ).hom =
      c • regularTubeRepMap.{u, v, w} hS φ.hom
    rw [ObjectProperty.smul_hom, regularTubeRepMap_smul]

/-- `regularTubeToTubeCat hS` sends every short exact sequence in `(orbitTube hS).FullSubcategory`
to a short exact sequence in `TubeCat k r`. -/
theorem regularTubeToTubeCat_map_shortExact
    {sc : ShortComplex (orbitTube.{u, v, w} hS).FullSubcategory} (hsc : sc.ShortExact) :
    (sc.map (regularTubeToTubeCat.{u, v, w} hS)).ShortExact := by
  let _ := orbitTube_containsZero.{u, v, w} hS
  let _ := orbitTube_isClosedUnderKernels.{u, v, w} hS
  let _ := orbitTube_isClosedUnderCokernels.{u, v, w} hS
  have hsc_fm := fullSub_shortExact_map (orbitTube.{u, v, w} hS) hsc
  rw [← ShortExact.shortExact_map_iff
    (isTubeNilpotent.{max u v w} k (regularSimplePeriod.{u, v, w} hS)).ι]
  exact regularTubeRep_exact.{u, v, w} hS (sc.map (orbitTube.{u, v, w} hS).ι) hsc_fm sc.X₁.2

/-- `regularTubeToTubeCat hS` reflects zero objects (conservativity on zero). -/
theorem isZero_of_isZero_regularTubeToTubeCat
    {M : (orbitTube.{u, v, w} hS).FullSubcategory}
    (hz : IsZero ((regularTubeToTubeCat.{u, v, w} hS).obj M)) : IsZero M := by
  let _ := orbitTube_containsZero.{u, v, w} hS
  let _ := orbitTube_isClosedUnderKernels.{u, v, w} hS
  let _ := orbitTube_isClosedUnderCokernels.{u, v, w} hS
  by_contra hnz
  have hnz_fm : ¬ IsZero M.obj := fun h0 ↦ hnz <| (IsZero.iff_id_eq_zero M).mpr <| by
    apply ObjectProperty.hom_ext; exact (IsZero.iff_id_eq_zero M.obj).mp h0
  obtain ⟨u, ⟨f, g, hfg⟩⟩ :=
    exists_nontrivial_hom_orbitSimple_of_orbitTube.{u, v, w} hS M.2 hnz_fm
  let φ : (regularTubeRay.{u, v, w} hS u 0).obj ⟶ M.obj.obj :=
    (eqToHom (regularTubeRay_zero.{u, v, w} hS u)).hom ≫ (f - g)
  have hφ_ne : φ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hfg <|
    (cancel_epi (eqToHom (regularTubeRay_zero.{u, v, w} hS u)).hom).mp
      (h0.trans Limits.comp_zero.symm)
  have hval_ne : regularTubeVertexSpaceOf.{u, v, w} hS M.obj u 0 φ ≠ 0 := fun h0 ↦
    hφ_ne (of_zero_injective_regularTubeVertexSpace.{u, v, w} hS M.obj u
      (h0.trans (map_zero _).symm))
  have hzu : IsZero (ModuleCat.of k (regularTubeVertexSpace.{u, v, w} hS M.obj u)) :=
    ((isTubeNilpotent k (regularSimplePeriod.{u, v, w} hS)).ι ⋙
      (evaluation _ _).obj ((Paths.of _).obj u)).map_isZero hz
  exact hval_ne (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (hzu.eq_of_src (𝟙 _) 0)) _)

/-- `regularTubeToTubeCat hS` is a faithful functor. -/
instance instFaithfulRegularTubeToTubeCat : (regularTubeToTubeCat.{u, v, w} hS).Faithful where
  map_injective {M N f g} hfg := by
    let _ := orbitTube_containsZero.{u, v, w} hS
    let _ := orbitTube_isClosedUnderIsomorphisms.{u, v, w} hS
    let _ := orbitTube_isClosedUnderFiniteProducts.{u, v, w} hS
    let _ := orbitTube_isClosedUnderKernels.{u, v, w} hS
    let _ := orbitTube_isClosedUnderCokernels.{u, v, w} hS
    let F := regularTubeToTubeCat.{u, v, w} hS
    have hdiff : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
    suffices h0 : f - g = 0 from sub_eq_zero.mp h0
    let h := f - g
    let I := Abelian.image h
    let p : M ⟶ I := Abelian.factorThruImage h
    let i : I ⟶ N := Abelian.image.ι h
    have hp_epi : Epi p := inferInstance
    have hi_mono : Mono i := inferInstance
    have hpi : p ≫ i = h := Abelian.image.fac h
    have hsc_p : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
        inferInstance hp_epi
    have hsc_i : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i))
        hi_mono inferInstance
    have hpF : Epi (F.map p) := (regularTubeToTubeCat_map_shortExact.{u, v, w} hS hsc_p).epi_g
    have hiF : Mono (F.map i) := (regularTubeToTubeCat_map_shortExact.{u, v, w} hS hsc_i).mono_f
    have hFi : F.map i = 0 := (cancel_epi (F.map p)).mp <| by
      rw [← F.map_comp, hpi, hdiff, Limits.comp_zero]
    have hFz : IsZero (F.obj I) := (IsZero.iff_id_eq_zero _).mpr <|
      (cancel_mono (F.map i)).mp (by rw [Category.id_comp, hFi, Limits.zero_comp])
    have hIz : IsZero I := isZero_of_isZero_regularTubeToTubeCat.{u, v, w} hS hFz
    change h = 0
    rw [← hpi, hIz.eq_of_src i 0, Limits.comp_zero]

/-- At each cyclic vertex `v`, the kernel of the outgoing arrow map on `regularTubeVertexSpace`
is `k`-linearly isomorphic to `Hom(orbitSimple hS v, M)`. -/
noncomputable def regularTubeVertexSpaceKerEquivOrbitSimple
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    LinearMap.ker (regularTubeArrowMap.{u, v, w} hS M (cyclicStepFrom v)) ≃ₗ[k]
      ((orbitSimple.{u, v, w} hS v).obj ⟶ M.obj) := by
  have hrange : LinearMap.range (regularTubeVertexSpaceOf.{u, v, w} hS M v 0) =
      LinearMap.ker (regularTubeArrowMap.{u, v, w} hS M (cyclicStepFrom v)) := by
    ext z
    constructor
    · rintro ⟨f, rfl⟩
      rw [LinearMap.mem_ker, regularTubeArrowMap_of_zero]
    · intro hz
      rw [LinearMap.mem_ker] at hz
      obtain ⟨l, f, rfl⟩ := regularTubeVertexSpace_exists_of.{u, v, w} hS z
      cases l with
      | zero => exact ⟨f, rfl⟩
      | succ l' =>
        rw [regularTubeArrowMap_of_succ] at hz
        have hzero := regularTubeVertexSpaceOf_injective.{u, v, w} hS M ⟨v.val - 1⟩ l'
          (hz.trans (map_zero _).symm)
        have hcast_eq : (eqToHom (congrArg (fun w ↦ regularTubeRay.{u, v, w} hS w l')
            (CyclicQuiver.ext (cyclicStepFrom v).down))) = 𝟙 _ := eqToHom_refl _ _
        rw [hcast_eq, Category.id_comp] at hzero
        have hx : (Ext.mk₀ (regularTubeRayIncl.{u, v, w} hS v l').hom).comp (Ext.mk₀ f)
            (zero_add 0) = 0 := by
          rw [Ext.mk₀_comp_mk₀, hzero, Ext.mk₀_zero]
        obtain ⟨x, hx'⟩ := Ext.contravariant_sequence_exact₂
          (shortExact_regularTubeRay_top.{u, v, w} hS v l') M.obj (Ext.mk₀ f) hx
        let h := Ext.linearEquiv₀ (R := k) x
        have hh : (regularTubeRayTopProj.{u, v, w} hS v (l' + 1)).hom ≫ h = f := by
          apply (Ext.linearEquiv₀ (R := k)).symm.injective
          rw [Ext.linearEquiv₀_symm_apply, Ext.linearEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
            Ext.mk₀_linearEquiv₀_apply, hx']
        refine ⟨(regularTubeRayTopProj.{u, v, w} hS v 0).hom ≫ h, ?_⟩
        rw [← regularTubeVertexSpaceOf_projLe.{u, v, w} hS M v (Nat.zero_le (l' + 1)),
          ← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
          regularTubeRayProjLe_comp_topProj.{u, v, w} hS v (Nat.zero_le (l' + 1)), hh]
  let iso0 : (regularTubeRay.{u, v, w} hS v 0).obj ≅ (orbitSimple.{u, v, w} hS v).obj :=
    (ModuleCat.finDimProp k (pathAlgebra k Q)).ι.mapIso
      (eqToIso (regularTubeRay_zero.{u, v, w} hS v))
  let e0 : ((regularTubeRay.{u, v, w} hS v 0).obj ⟶ M.obj) ≃ₗ[k]
      ((orbitSimple.{u, v, w} hS v).obj ⟶ M.obj) :=
    { toFun := fun f ↦ iso0.inv ≫ f
      invFun := fun g ↦ iso0.hom ≫ g
      left_inv := fun f ↦ by simp
      right_inv := fun g ↦ by simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  exact ((LinearEquiv.ofInjective (regularTubeVertexSpaceOf.{u, v, w} hS M v 0)
    (of_zero_injective_regularTubeVertexSpace.{u, v, w} hS M v)).trans
    (LinearEquiv.ofEq _ _ hrange)).symm.trans e0

/-- For `m : ℤ` over cyclic vertex `v`, morphisms `tubeIndec k r m m ⟶ F(M)` correspond
`k`-linearly to morphisms `orbitSimple hS v ⟶ M` via evaluating on `tubeBasis`. -/
noncomputable def tubeIndecSelfHomEquiv
    (M : (orbitTube.{u, v, w} hS).FullSubcategory)
    {v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} {m : ℤ}
    (hv : cyclicVertex (regularSimplePeriod.{u, v, w} hS) m = v) :
    (tubeIndec.{max u v w} k (regularSimplePeriod.{u, v, w} hS) m m ⟶
        (regularTubeToTubeCat.{u, v, w} hS).obj M) ≃ₗ[k]
      ((orbitSimple.{u, v, w} hS v).obj ⟶ M.obj.obj) := by
  subst hv
  let e₁ : (tubeIndec.{max u v w} k (regularSimplePeriod.{u, v, w} hS) m m ⟶
      (regularTubeToTubeCat.{u, v, w} hS).obj M) ≃ₗ[k]
    ((tubeIndec.{max u v w} k (regularSimplePeriod.{u, v, w} hS) m m).obj ⟶
      ((regularTubeToTubeCat.{u, v, w} hS).obj M).obj) :=
    InducedCategory.homLinearEquiv
  let e₂ := tubeIndecHomLinearEquiv (k := k) (r := regularSimplePeriod.{u, v, w} hS)
    (le_refl m) (regularTubeRep.{u, v, w} hS M.obj)
  have hp_eq : cyclicIntPath (regularSimplePeriod.{u, v, w} hS)
      (a := m - 1) (b := m) (by omega) =
      (cyclicStep (regularSimplePeriod.{u, v, w} hS) m).toPath := by
    apply cyclicPath_unique_of_length_eq
    rw [length_cyclicIntPath]
    change (m - (m - 1)).toNat = 1
    omega
  have hstep_eq : ∀ {v₁ v₂ : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} (h : v₁ = v₂)
      (a₁ : cyclicVertex (regularSimplePeriod.{u, v, w} hS) m ⟶ v₁)
      (a₂ : cyclicVertex (regularSimplePeriod.{u, v, w} hS) m ⟶ v₂)
      (x : regularTubeVertexSpace.{u, v, w} hS M.obj
        (cyclicVertex (regularSimplePeriod.{u, v, w} hS) m)),
      regularTubeArrowMap.{u, v, w} hS M.obj a₁ x = 0 ↔
        regularTubeArrowMap.{u, v, w} hS M.obj a₂ x = 0 := by
    rintro v₁ _ rfl a₁ a₂ x
    rw [Subsingleton.elim a₁ a₂]
  have hv₁ : cyclicVertex (regularSimplePeriod.{u, v, w} hS) (m - 1) =
      ⟨(cyclicVertex (regularSimplePeriod.{u, v, w} hS) m).val - 1⟩ :=
    CyclicQuiver.ext (by simp [cyclicVertex_def])
  have hmap : ∀ y : regularTubeVertexSpace.{u, v, w} hS M.obj
        (cyclicVertex (regularSimplePeriod.{u, v, w} hS) m),
      ((regularTubeRep.{u, v, w} hS M.obj).map
        (cyclicIntPath (regularSimplePeriod.{u, v, w} hS)
          (a := m - 1) (b := m) (by omega) :
          (Paths.of _).obj (cyclicVertex (regularSimplePeriod.{u, v, w} hS) m) ⟶
            (Paths.of _).obj (cyclicVertex (regularSimplePeriod.{u, v, w} hS) (m - 1)))).hom y =
        regularTubeArrowMap.{u, v, w} hS M.obj
          (cyclicStep (regularSimplePeriod.{u, v, w} hS) m) y := fun y ↦ by
    have hq := congrArg (fun q :
        (Paths.of _).obj (cyclicVertex (regularSimplePeriod.{u, v, w} hS) m) ⟶
          (Paths.of _).obj (cyclicVertex (regularSimplePeriod.{u, v, w} hS) (m - 1)) ↦
        ((regularTubeRep.{u, v, w} hS M.obj).map q).hom y) hp_eq
    exact hq.trans (LinearMap.congr_fun (regularTubeRep_map_toPath.{u, v, w} hS M.obj
      (cyclicStep (regularSimplePeriod.{u, v, w} hS) m)) y)
  let e_ker :
      LinearMap.ker (((regularTubeRep.{u, v, w} hS M.obj).map
        (cyclicIntPath (regularSimplePeriod.{u, v, w} hS)
          (a := m - 1) (b := m) (by omega))).hom) ≃ₗ[k]
        LinearMap.ker (regularTubeArrowMap.{u, v, w} hS M.obj
          (cyclicStepFrom (cyclicVertex (regularSimplePeriod.{u, v, w} hS) m))) :=
    { toFun := fun x ↦ ⟨x.1, by
        have hx : ((regularTubeRep.{u, v, w} hS M.obj).map _).hom x.1 = 0 :=
          LinearMap.mem_ker.mp x.2
        rw [hmap x.1] at hx
        exact LinearMap.mem_ker.mpr ((hstep_eq hv₁ _ _ x.1).mp hx)⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx := LinearMap.mem_ker.mp x.2
        change ((regularTubeRep.{u, v, w} hS M.obj).map _).hom x.1 = 0
        rw [hmap x.1]
        exact (hstep_eq hv₁ _ _ x.1).mpr hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ((e₁.trans e₂).trans e_ker).trans
    (regularTubeVertexSpaceKerEquivOrbitSimple.{u, v, w} hS M.obj
      (cyclicVertex (regularSimplePeriod.{u, v, w} hS) m))

/-- `regularTubeToTubeCat hS` sends the cyclic orbit simple `orbitSimple hS u` to the
length-`1` uniserial representation `tubeIndec k r m m` whenever `cyclicVertex r m = u`. -/
noncomputable def regularTubeToTubeCatOrbitSimpleIso
    {u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)} {m : ℤ}
    (hu : cyclicVertex (regularSimplePeriod.{u, v, w} hS) m = u) :
    (regularTubeToTubeCat.{u, v, w} hS).obj
        ⟨orbitSimple.{u, v, w} hS u, orbitTube_orbitSimple.{u, v, w} hS u⟩ ≅
      tubeIndec.{max u v w} k (regularSimplePeriod.{u, v, w} hS) m m := by
  let _ := orbitTube_containsZero.{u, v, w} hS
  let _ := orbitTube_isClosedUnderIsomorphisms.{u, v, w} hS
  let _ := orbitTube_isClosedUnderFiniteProducts.{u, v, w} hS
  subst hu
  let r := regularSimplePeriod.{u, v, w} hS
  let Su : (orbitTube.{u, v, w} hS).FullSubcategory :=
    ⟨orbitSimple.{u, v, w} hS (cyclicVertex r m),
      orbitTube_orbitSimple.{u, v, w} hS (cyclicVertex r m)⟩
  let φ : tubeIndec.{max u v w} k r m m ⟶ (regularTubeToTubeCat.{u, v, w} hS).obj Su :=
    (tubeIndecSelfHomEquiv.{u, v, w} hS Su rfl).symm
      (𝟙 (orbitSimple.{u, v, w} hS (cyclicVertex r m)).obj)
  have hbij_of0 : ∀ w : CyclicQuiver r,
      Function.Bijective
        (regularTubeVertexSpaceOf.{u, v, w} hS (orbitSimple.{u, v, w} hS (cyclicVertex r m)) w 0) :=
    fun w ↦ by
      obtain ⟨L₀, hL₀⟩ := exists_stabilize_regularTubeRay_hom.{u, v, w} hS
        (orbitTube_orbitSimple.{u, v, w} hS (cyclicVertex r m))
      have _ := finiteDimensional_hom_moduleCat (k := k)
        (regularTubeRay.{u, v, w} hS w 0).obj
        (orbitSimple.{u, v, w} hS (cyclicVertex r m)).obj
      have _ := finiteDimensional_hom_moduleCat (k := k)
        (regularTubeRay.{u, v, w} hS w L₀).obj
        (orbitSimple.{u, v, w} hS (cyclicVertex r m)).obj
      have hdim_eq :
          Module.finrank k ((regularTubeRay.{u, v, w} hS w 0).obj ⟶
            (orbitSimple.{u, v, w} hS (cyclicVertex r m)).obj) =
          Module.finrank k ((regularTubeRay.{u, v, w} hS w L₀).obj ⟶
            (orbitSimple.{u, v, w} hS (cyclicVertex r m)).obj) := by
        rw [finrank_hom_regularTubeRay_orbitSimple.{u, v, w},
          finrank_hom_regularTubeRay_orbitSimple.{u, v, w}]
      have hinj := regularTubeTransition_injective.{u, v, w} hS
        (orbitSimple.{u, v, w} hS (cyclicVertex r m)) w (Nat.zero_le L₀)
      have htrans_bij : Function.Bijective (regularTubeTransition.{u, v, w} hS
          (orbitSimple.{u, v, w} hS (cyclicVertex r m)) w 0 L₀ (Nat.zero_le L₀)) :=
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩
      have hcomp : regularTubeVertexSpaceOf.{u, v, w} hS
          (orbitSimple.{u, v, w} hS (cyclicVertex r m)) w 0 =
          (regularTubeVertexSpaceOf.{u, v, w} hS
            (orbitSimple.{u, v, w} hS (cyclicVertex r m)) w L₀).comp
            (regularTubeTransition.{u, v, w} hS
              (orbitSimple.{u, v, w} hS (cyclicVertex r m)) w 0 L₀ (Nat.zero_le L₀)) := by
        ext f; exact (regularTubeVertexSpaceOf_projLe.{u, v, w} hS _ w (Nat.zero_le L₀) f).symm
      rw [hcomp]
      exact (hL₀ w L₀ (le_refl L₀)).comp htrans_bij
  have hiso_app : ∀ w : CyclicQuiver r, IsIso (φ.hom.app ((Paths.of _).obj w)) := fun w ↦ by
    have _ : FiniteDimensional k (tubeSpace k r m m w) := inferInstance
    have _ : FiniteDimensional k (regularTubeVertexSpace.{u, v, w} hS Su.obj w) :=
      instFiniteDimensionalRegularTubeVertexSpace.{u, v, w} hS Su w
    have hdim_dom : Module.finrank k (tubeSpace k r m m w) =
        if w = cyclicVertex r m then 1 else 0 := by
      change Module.finrank k (↥(tubeSupport r m m w) → k) = _
      rw [Module.finrank_pi, Fintype.card_coe]
      split_ifs with hwu
      · rw [hwu, Finset.card_eq_one]
        exact ⟨m, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_tubeSupport_iff.mpr
          ⟨⟨le_refl m, le_refl m⟩, rfl⟩, fun x hx ↦ by
            have := (mem_tubeSupport_iff.mp hx).1; omega⟩⟩
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxm := (mem_tubeSupport_iff.mp hx).1
        have hxv := (mem_tubeSupport_iff.mp hx).2
        have : x = m := by omega
        subst this; exact hwu hxv.symm
    have hdim_cod : Module.finrank k (regularTubeVertexSpace.{u, v, w} hS Su.obj w) =
        if w = cyclicVertex r m then 1 else 0 := by
      rw [← (regularTubeVertexSpaceOfEquiv.{u, v, w} hS w 0 (hbij_of0 w)).finrank_eq,
        finrank_hom_regularTubeRay_orbitSimple.{u, v, w}]
    have hbij : Function.Bijective (φ.hom.app ((Paths.of _).obj w)).hom := by
      by_cases hwu : w = cyclicVertex r m
      · rcases hwu with rfl
        have hdim1 : Module.finrank k (tubeSpace k r m m (cyclicVertex r m)) = 1 := by
          simp only [↓reduceIte] at hdim_dom; exact hdim_dom
        have hdim_eq : Module.finrank k (tubeSpace k r m m (cyclicVertex r m)) =
            Module.finrank k (regularTubeVertexSpace.{u, v, w} hS Su.obj (cyclicVertex r m)) :=
          hdim_dom.trans hdim_cod.symm
        have hinj := injective_of_finrank_eq_one_of_ne_zero
          (φ.hom.app ((Paths.of _).obj (cyclicVertex r m))).hom hdim1
          (v₀ := (tubeBasis k r m m ⟨le_refl m, le_refl m⟩ :
            tubeSpace k r m m (cyclicVertex r m))) <| by
          have htop : (tubeIndecSelfHomEquiv.{u, v, w} hS Su rfl) φ =
              𝟙 (orbitSimple.{u, v, w} hS (cyclicVertex r m)).obj :=
            (tubeIndecSelfHomEquiv.{u, v, w} hS Su rfl).apply_symm_apply _
          have hne_id : (𝟙 (orbitSimple.{u, v, w} hS (cyclicVertex r m)).obj) ≠ 0 := fun h0 ↦
            (isRegularSimple_orbitSimple.{u, v, w} hS (cyclicVertex r m)).not_isZero
              ((finMod_isZero_iff _).mpr ((IsZero.iff_id_eq_zero _).mpr h0))
          intro hzero
          apply hne_id
          calc 𝟙 (orbitSimple.{u, v, w} hS (cyclicVertex r m)).obj
              = (tubeIndecSelfHomEquiv.{u, v, w} hS Su rfl) φ := htop.symm
            _ = 0 := by
              unfold tubeIndecSelfHomEquiv
              rw [LinearEquiv.trans_apply]
              refine (map_eq_zero_iff _ (LinearEquiv.injective _)).mpr ?_
              rw [LinearEquiv.trans_apply]
              refine (map_eq_zero_iff _ (LinearEquiv.injective _)).mpr ?_
              apply Subtype.ext
              simp only [ZeroMemClass.coe_zero]
              have h1 :
                  (((InducedCategory.homLinearEquiv (R := k)
                      (X := tubeIndec k (regularSimplePeriod.{u, v, w} hS) m m)
                      (Y := (regularTubeToTubeCat.{u, v, w} hS).obj Su)).trans
                    (tubeIndecHomLinearEquiv (k := k) (r := regularSimplePeriod.{u, v, w} hS)
                      (le_refl m) (regularTubeRep.{u, v, w} hS Su.obj))) φ).1 =
                    (tubeIndecHomLinearEquiv (k := k) (r := regularSimplePeriod.{u, v, w} hS)
                      (le_refl m) (regularTubeRep.{u, v, w} hS Su.obj) φ.hom).1 :=
                rfl
              exact h1.trans ((tubeIndecHomLinearEquiv_apply_val (le_refl m)
                (regularTubeRep.{u, v, w} hS Su.obj) φ.hom).trans hzero)
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩
      · have hdim_dom0 : Module.finrank k (tubeSpace k r m m w) = 0 := by
          simp only [hwu, ↓reduceIte] at hdim_dom; exact hdim_dom
        have hdim_cod0 :
            Module.finrank k (regularTubeVertexSpace.{u, v, w} hS Su.obj w) = 0 := by
          simp only [hwu, ↓reduceIte] at hdim_cod; exact hdim_cod
        have hsub₁ : Subsingleton (tubeSpace k r m m w) := Module.finrank_zero_iff.mp hdim_dom0
        have hsub₂ : Subsingleton (regularTubeVertexSpace.{u, v, w} hS Su.obj w) :=
          Module.finrank_zero_iff.mp hdim_cod0
        let _ : Subsingleton ((tubeIndec k r m m).obj.obj ((Paths.of _).obj w)) := hsub₁
        let _ : Subsingleton (((regularTubeToTubeCat.{u, v, w} hS).obj Su).obj.obj
            ((Paths.of _).obj w)) := hsub₂
        exact ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    have : Mono (φ.hom.app ((Paths.of _).obj w)) :=
      (ModuleCat.mono_iff_injective _).mpr hbij.1
    have : Epi (φ.hom.app ((Paths.of _).obj w)) :=
      (ModuleCat.epi_iff_surjective _).mpr hbij.2
    exact isIso_of_mono_of_epi _
  have : ∀ X : Paths (CyclicQuiver r), IsIso (φ.hom.app X) := fun w ↦ hiso_app w
  have hiso_nat : IsIso φ.hom := NatIso.isIso_of_isIso_app φ.hom
  have : IsIso ((isTubeNilpotent k r).ι.map φ) := hiso_nat
  have hiso_phi : IsIso φ := isIso_of_reflects_iso φ (isTubeNilpotent k r).ι
  exact (asIso φ).symm

end RealizationFunctor

end PaperLib.RepresentationTheory.Quiver
