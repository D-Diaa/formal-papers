/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Category.SemimoduleCat
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.EquationalCriterion

import Mathlib.Algebra.Category.MonCat.FilteredColimits

/-!
# Limit-Preserving Flat Semimodules, Rectifiable Relations, and Lazard's Theorem

This module develops genuine categorical (limit-preserving) flatness for semimodules over
commutative semirings (`Module.IsLimitFlat`), rectifiable linear relations
(`Module.IsRectifiableRelation`), finite coequalizer presentations
(`LinearMap.IsCoequalizerPresentation`), Lazard's theorem for commutative semirings
(`Module.isLimitFlat_tfae`), the matrix equational criterion for flatness
(`Module.isLimitFlat_iff_matrix_eq`), and agreement with `Module.Flat` over commutative rings
(`Module.isLimitFlat_iff_flat`).

## Main declarations

- `TensorProduct.eqLocusMap`, `Module.IsLimitFlat`, `Module.isLimitFlat_iff_preservesFiniteLimits`,
  `Module.isLimitFlat_iff_flat`: canonical equalizer comparison map, genuine limit-preserving
  flatness over commutative semirings, finite-limit preservation characterization, and agreement
  with mono-flatness over commutative rings.
- `Module.eqLocusMap_bijective_of_free`, `Module.IsLimitFlat.of_free`, `Module.IsLimitFlat.self`,
  `Module.eqLocusMap_bijective_of_isColimit`: equalizer preservation for free semimodules and
  filtered colimits.
- `Module.IsRectifiableRelation`, `Module.isRectifiableRelation_iff_exists_factorization`,
  `Module.isRectifiableRelation_of_eqLocusMap_surjective`,
  `Module.IsLimitFlat.isRectifiableRelation`, `Module.exists_factorization_of_comp_eq`: rectifiable
  linear relations, coordinate/equalizer characterizations, and simultaneous rectification.
- `LinearMap.IsCoequalizerPresentation`, `SemimoduleCat.FiniteFreeOver`, `SemimoduleCat.FPOver`,
  `SemimoduleCat.instIsFilteredFPOver`, `SemimoduleCat.fpOverColimitCoconeIsColimit`,
  `Module.isLimitFlat_iff_rectifiable`, `Module.IsLimitFlat.eqLocusMap_bijective`,
  `Module.isLimitFlat_tfae`, `Module.isLimitFlat_iff_matrix_eq`: finite coequalizer presentations,
  filtered category of finitely presented semimodules over `M`, Lazard's theorem,
  universe-polymorphic equalizer preservation, and the matrix equational criterion.
- `Module.isLimitFlat_nat_witness`, `Module.not_isLimitFlat_zmod_two`: nontrivial positive and
  negative witnesses for `Module.IsLimitFlat`.
-/

@[expose] public section

open CategoryTheory Limits TensorProduct

universe u v w w₁ w₂

section EqLocusMap

variable {R : Type u} [CommSemiring R]

/-- Canonical `R`-linear comparison map from `M ⊗[R] LinearMap.eqLocus f g` to
`LinearMap.eqLocus (f.lTensor M) (g.lTensor M)` sending `m ⊗ₜ x` to `m ⊗ₜ x.1`. -/
def TensorProduct.eqLocusMap (M : Type v) [AddCommMonoid M] [Module R M]
    {N₁ : Type w₁} {N₂ : Type w₂} [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] (f g : N₁ →ₗ[R] N₂) :
    M ⊗[R] LinearMap.eqLocus f g →ₗ[R] LinearMap.eqLocus (f.lTensor M) (g.lTensor M) :=
  ((LinearMap.eqLocus f g).subtype.lTensor M).codRestrict
    (LinearMap.eqLocus (f.lTensor M) (g.lTensor M)) fun z ↦
      TensorProduct.inductionOn z
        (fun m x ↦ LinearMap.mem_eqLocus.mpr (by simpa using congrArg (m ⊗ₜ[R] ·) x.2))
        (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)

theorem TensorProduct.eqLocusMap_def (M : Type v) [AddCommMonoid M] [Module R M]
    {N₁ : Type w₁} {N₂ : Type w₂} [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] (f g : N₁ →ₗ[R] N₂) :
    TensorProduct.eqLocusMap M f g =
      ((LinearMap.eqLocus f g).subtype.lTensor M).codRestrict
        (LinearMap.eqLocus (f.lTensor M) (g.lTensor M)) fun z ↦
          TensorProduct.inductionOn z
            (fun m x ↦ LinearMap.mem_eqLocus.mpr (by simpa using congrArg (m ⊗ₜ[R] ·) x.2))
            (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy) :=
  rfl

@[simp, grind =]
theorem TensorProduct.coe_eqLocusMap_apply (M : Type v) [AddCommMonoid M] [Module R M]
    {N₁ : Type w₁} {N₂ : Type w₂} [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] (f g : N₁ →ₗ[R] N₂)
    (z : M ⊗[R] LinearMap.eqLocus f g) :
    (TensorProduct.eqLocusMap M f g z : M ⊗[R] N₁) = (LinearMap.eqLocus f g).subtype.lTensor M z :=
  rfl

@[simp, grind =]
theorem TensorProduct.eqLocusMap_tmul (M : Type v) [AddCommMonoid M] [Module R M]
    {N₁ : Type w₁} {N₂ : Type w₂} [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] (f g : N₁ →ₗ[R] N₂)
    (m : M) (x : LinearMap.eqLocus f g) :
    TensorProduct.eqLocusMap M f g (m ⊗ₜ[R] x) =
      ⟨m ⊗ₜ[R] (x : N₁), LinearMap.mem_eqLocus.mpr (by simpa using congrArg (m ⊗ₜ[R] ·) x.2)⟩ :=
  rfl

end EqLocusMap

namespace Module

/-- An `R`-semimodule `M` over a commutative semiring `R` is *limit-flat* (genuine categorical
flatness in the sense of Katsov and Borger–Jun) if `M ⊗[R] -` preserves equalizers of all pairs of
`R`-linear maps between `R`-semimodules in the base universe; by Lazard's theorem this implies
preservation of equalizers across all universes and preservation of all finite limits. -/
@[mk_iff]
class IsLimitFlat (R : Type u) [CommSemiring R] (M : Type v) [AddCommMonoid M] [Module R M] :
    Prop where
  /-- The canonical map `M ⊗[R] eqLocus f g → eqLocus (1 ⊗ f) (1 ⊗ g)` is bijective. -/
  out : ∀ ⦃N₁ N₂ : Type u⦄ [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    (f g : N₁ →ₗ[R] N₂), Function.Bijective (TensorProduct.eqLocusMap M f g)

end Module

namespace SemimoduleCat

section CategoricalFlatness

variable {R : Type u} [CommSemiring R]

/-- Concrete equalizer fork on `LinearMap.eqLocus f.hom g.hom` in `SemimoduleCat.{v} R`. -/
def eqLocusFork {N₁ N₂ : SemimoduleCat.{v} R} (f g : N₁ ⟶ N₂) : Fork f g :=
  Fork.ofι (ofHom (LinearMap.eqLocus f.hom g.hom).subtype) <|
    hom_ext <| LinearMap.ext fun x ↦ x.2

theorem eqLocusFork_pt_def {N₁ N₂ : SemimoduleCat.{v} R} (f g : N₁ ⟶ N₂) :
    (eqLocusFork f g).pt = of R (LinearMap.eqLocus f.hom g.hom) :=
  rfl

@[simp, grind =]
theorem eqLocusFork_ι_apply {N₁ N₂ : SemimoduleCat.{v} R} (f g : N₁ ⟶ N₂)
    (x : LinearMap.eqLocus f.hom g.hom) :
    (eqLocusFork f g).ι.hom x = x.1 :=
  rfl

/-- `eqLocusFork f g` is a limit cone in `SemimoduleCat.{v} R`. -/
def eqLocusForkIsLimit {N₁ N₂ : SemimoduleCat.{v} R} (f g : N₁ ⟶ N₂) :
    IsLimit (eqLocusFork f g) :=
  Fork.IsLimit.mk _
    (fun s ↦ ofHom <| s.ι.hom.codRestrict (LinearMap.eqLocus f.hom g.hom) fun x ↦
      congrArg (fun k : s.pt ⟶ N₂ ↦ k.hom x) s.condition)
    (fun _ ↦ rfl)
    (fun _ _ hm ↦ hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
      congrArg (fun k : _ ⟶ N₁ ↦ k.hom x) hm)

/-- Concrete product fan on `∀ i : Fin n, Z i` in `SemimoduleCat.{v} R`. -/
def finPiFan {n : ℕ} (Z : Fin n → SemimoduleCat.{v} R) : Fan Z :=
  Fan.mk (of R (∀ i : Fin n, Z i)) fun i ↦ ofHom (LinearMap.proj i)

/-- `finPiFan Z` is a limit cone in `SemimoduleCat.{v} R`. -/
def finPiFanIsLimit {n : ℕ} (Z : Fin n → SemimoduleCat.{v} R) : IsLimit (finPiFan Z) where
  lift s := ofHom (LinearMap.pi fun j ↦ (s.π.app ⟨j⟩).hom)
  fac _ j := by cases j; rfl
  uniq _ _ hm := hom_ext <| LinearMap.ext fun x ↦ funext fun i ↦
    congrArg (fun k : _ ⟶ Z i ↦ k.hom x) (hm ⟨i⟩)

/-- Left tensoring `tensorLeft M` on `SemimoduleCat.{u} R` preserves all finite products. -/
noncomputable instance instPreservesFiniteProductsTensorLeft (M : SemimoduleCat.{u} R) :
    PreservesFiniteProducts (MonoidalCategory.tensorLeft M) where
  preserves n := by
    have : ∀ Z : Fin n → SemimoduleCat.{u} R,
        PreservesLimit (Discrete.functor Z) (MonoidalCategory.tensorLeft M) := fun Z ↦ by
      refine preservesLimit_of_preserves_limit_cone (finPiFanIsLimit Z) ?_
      change IsLimit ((MonoidalCategory.tensorLeft M).mapCone
        (Fan.mk (of R (∀ i : Fin n, Z i)) fun i ↦ ofHom (LinearMap.proj i)))
      refine (isLimitMapConeFanMkEquiv (MonoidalCategory.tensorLeft M) Z
        (fun i ↦ ofHom (LinearMap.proj i))).symm ?_
      let eEquiv := TensorProduct.piRight R R M (fun i ↦ Z i)
      refine IsLimit.ofIsoLimit
        (finPiFanIsLimit (fun i ↦ (MonoidalCategory.tensorLeft M).obj (Z i)))
        (Cone.ext eEquiv.toModuleIsoₛ.symm fun ⟨i⟩ ↦ hom_ext <| LinearMap.ext fun f ↦ ?_)
      have hf : (MonoidalCategory.tensorLeft M).map (ofHom (LinearMap.proj i)) (eEquiv.symm f) =
          eEquiv (eEquiv.symm f) i :=
        TensorProduct.inductionOn (motive := fun w ↦ (LinearMap.proj i).lTensor M w = eEquiv w i)
          (eEquiv.symm f) (fun _ _ ↦ rfl)
          (fun _ _ hx hy ↦ by rw [map_add, map_add, Pi.add_apply, hx, hy])
      exact (congrArg (· i) (eEquiv.apply_symm_apply f)).symm.trans hf.symm
    exact preservesLimitsOfShape_of_discrete (MonoidalCategory.tensorLeft M)

private theorem isLimit_tensorLeft_eqLocusFork_iff (M : SemimoduleCat.{u} R)
    {N₁ N₂ : SemimoduleCat.{u} R} (f g : N₁ ⟶ N₂) :
    Nonempty (IsLimit ((MonoidalCategory.tensorLeft M).mapCone (eqLocusFork f g))) ↔
      Function.Bijective (TensorProduct.eqLocusMap M f.hom g.hom) := by
  let hcond : (eqLocusFork f g).ι ≫ f = (eqLocusFork f g).ι ≫ g := (eqLocusFork f g).condition
  let c' : Fork ((MonoidalCategory.tensorLeft M).map f) ((MonoidalCategory.tensorLeft M).map g) :=
    Fork.ofι ((MonoidalCategory.tensorLeft M).map (eqLocusFork f g).ι)
      (by simp only [← Functor.map_comp, hcond])
  have heq : Nonempty (IsLimit ((MonoidalCategory.tensorLeft M).mapCone (eqLocusFork f g))) ↔
      Nonempty (IsLimit c') :=
    (isLimitMapConeForkEquiv (MonoidalCategory.tensorLeft M) hcond).nonempty_congr
  rw [heq]
  let c₀ := eqLocusFork ((MonoidalCategory.tensorLeft M).map f)
    ((MonoidalCategory.tensorLeft M).map g)
  let hc₀ := eqLocusForkIsLimit ((MonoidalCategory.tensorLeft M).map f)
    ((MonoidalCategory.tensorLeft M).map g)
  let φ : c'.pt ⟶ c₀.pt := ofHom (TensorProduct.eqLocusMap M f.hom g.hom)
  have hφ : φ ≫ c₀.ι = c'.ι := rfl
  refine ⟨fun ⟨hc'⟩ ↦ ?_, fun hbij ↦ ?_⟩
  · let iso : c'.pt ≅ c₀.pt := IsLimit.conePointUniqueUpToIso hc' hc₀
    have hiso : iso.hom = φ := Fork.IsLimit.hom_ext hc₀
      ((IsLimit.conePointUniqueUpToIso_hom_comp hc' hc₀ .zero).trans hφ.symm)
    have : IsIso φ := hiso ▸ inferInstance
    exact (isIso_iff_bijective φ).mp this
  · have : IsIso φ := (isIso_iff_bijective φ).mpr hbij
    refine ⟨IsLimit.ofIsoLimit hc₀ (Fork.ext (asIso φ).symm ?_)⟩
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
    exact hφ.symm

end CategoricalFlatness

end SemimoduleCat

namespace Module

/-- Over a commutative semiring `R`, an `R`-semimodule `M : SemimoduleCat.{u} R` is limit-flat if
and only if the functor `tensorLeft M : SemimoduleCat.{u} R ⥤ SemimoduleCat.{u} R` preserves all
finite limits. -/
theorem isLimitFlat_iff_preservesFiniteLimits {R : Type u} [CommSemiring R]
    (M : SemimoduleCat.{u} R) :
    IsLimitFlat R M ↔ PreservesFiniteLimits (MonoidalCategory.tensorLeft M) := by
  refine ⟨fun hM ↦ ?_, fun _ ↦ ⟨fun N₁ N₂ _ _ _ _ f g ↦ ?_⟩⟩
  · have : PreservesLimitsOfShape WalkingParallelPair (MonoidalCategory.tensorLeft M) :=
      ⟨fun {K} ↦ by
        obtain ⟨hc⟩ := (SemimoduleCat.isLimit_tensorLeft_eqLocusFork_iff M
          (K.map .left) (K.map .right)).mpr (hM.out (K.map .left).hom (K.map .right).hom)
        have := preservesLimit_of_preserves_limit_cone
          (SemimoduleCat.eqLocusForkIsLimit (K.map .left) (K.map .right)) hc
        exact preservesLimit_of_iso_diagram (MonoidalCategory.tensorLeft M)
          (diagramIsoParallelPair K).symm⟩
    exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts _
  · exact (SemimoduleCat.isLimit_tensorLeft_eqLocusFork_iff M
      (SemimoduleCat.ofHom f) (SemimoduleCat.ofHom g)).mp
      ⟨isLimitOfPreserves (MonoidalCategory.tensorLeft M)
        (SemimoduleCat.eqLocusForkIsLimit (SemimoduleCat.ofHom f) (SemimoduleCat.ofHom g))⟩

end Module

namespace SemimoduleCat.FilteredColimits

open CategoryTheory.IsFiltered renaming max → max'

section
variable {R : Type u} [Semiring R] {J : Type v} [SmallCategory J] [IsFiltered J]
  (F : J ⥤ SemimoduleCat.{max v w} R)
private noncomputable def filteredColimACM : AddCommMonCat.{max v w} :=
  AddCommMonCat.FilteredColimits.colimit.{v, w}
    (F ⋙ forget₂ (SemimoduleCat R) AddCommMonCat.{max v w})

private noncomputable def filteredColimMk : (Σ j, F.obj j) → filteredColimACM F :=
  fun x ↦ (F ⋙ forget (SemimoduleCat R)).ιColimitType x.1 x.2

private theorem filteredColimMk_surjective (m : filteredColimACM F) :
    ∃ (j : J) (x : F.obj j), filteredColimMk F ⟨j, x⟩ = m :=
  (F ⋙ forget (SemimoduleCat R)).ιColimitType_jointly_surjective m

private theorem filteredColimMk_eq (x y : Σ j, F.obj j)
    (h : ∃ (k : J) (f : x.1 ⟶ k) (g : y.1 ⟶ k), F.map f x.2 = F.map g y.2) :
    filteredColimMk F x = filteredColimMk F y :=
  Quot.eqvGen_sound (Types.FilteredColimit.eqvGen_colimitTypeRel_of_rel
    (F ⋙ forget (SemimoduleCat R)) x y h)

private noncomputable instance instSMulFilteredColimACM : SMul R (filteredColimACM F) where
  smul r := Quot.lift (fun a : Σ j, F.obj j ↦ filteredColimMk F ⟨a.1, r • a.2⟩) fun a b h ↦ by
    obtain ⟨k, f, g, hfg⟩ :=
      Types.FilteredColimit.rel_of_colimitTypeRel (F ⋙ forget (SemimoduleCat R)) a b h
    have hfg' : (F.map f).hom a.2 = (F.map g).hom b.2 := hfg
    exact filteredColimMk_eq F _ _ ⟨k, f, g, by simpa only [map_smul] using congrArg (r • ·) hfg'⟩

@[simp] private theorem filteredColim_smul_mk (r : R) (x : Σ j, F.obj j) :
    r • filteredColimMk F x = filteredColimMk F ⟨x.1, r • x.2⟩ := rfl

private theorem filteredColim_zero_eq (j : J) :
    (0 : filteredColimACM F) = filteredColimMk F ⟨j, 0⟩ :=
  AddMonCat.FilteredColimits.colimit_zero_eq
    (F ⋙ forget₂ (SemimoduleCat R) AddCommMonCat.{max v w} ⋙
      forget₂ AddCommMonCat AddMonCat.{max v w}) j

private theorem filteredColim_add_mk_eq (x y : Σ j, F.obj j) (k : J) (f : x.1 ⟶ k) (g : y.1 ⟶ k) :
    filteredColimMk F x + filteredColimMk F y =
      filteredColimMk F ⟨k, (F.map f).hom x.2 + (F.map g).hom y.2⟩ :=
  AddMonCat.FilteredColimits.colimit_add_mk_eq
    (F ⋙ forget₂ (SemimoduleCat R) AddCommMonCat.{max v w} ⋙
      forget₂ AddCommMonCat AddMonCat.{max v w}) x y k f g

private noncomputable instance instModuleFilteredColimACM : Module R (filteredColimACM F) where
  one_smul x := by obtain ⟨j, x, rfl⟩ := filteredColimMk_surjective F x; simp
  mul_smul r s x := by obtain ⟨j, x, rfl⟩ := filteredColimMk_surjective F x; simp [mul_smul]
  smul_zero r := by
    rw [filteredColim_zero_eq F (IsFiltered.nonempty.some : J), filteredColim_smul_mk, smul_zero]
  zero_smul x := by
    obtain ⟨j, x, rfl⟩ := filteredColimMk_surjective F x; simp [← filteredColim_zero_eq F j]
  smul_add r x y := by
    obtain ⟨i, x, rfl⟩ := filteredColimMk_surjective F x
    obtain ⟨j, y, rfl⟩ := filteredColimMk_surjective F y
    rw [filteredColim_smul_mk, filteredColim_smul_mk,
      filteredColim_add_mk_eq F ⟨i, _⟩ ⟨j, _⟩ (max' i j) (IsFiltered.leftToMax i j)
        (IsFiltered.rightToMax i j),
      filteredColim_smul_mk, smul_add,
      filteredColim_add_mk_eq F ⟨i, _⟩ ⟨j, _⟩ (max' i j) (IsFiltered.leftToMax i j)
        (IsFiltered.rightToMax i j),
      map_smul, map_smul]
  add_smul r s x := by
    obtain ⟨j, x, rfl⟩ := filteredColimMk_surjective F x
    rw [filteredColim_smul_mk, filteredColim_smul_mk, filteredColim_smul_mk, add_smul,
      filteredColim_add_mk_eq F ⟨j, r • x⟩ ⟨j, s • x⟩ j (𝟙 j) (𝟙 j)]
    simp

private noncomputable def filteredColimitCocone : Cocone F where
  pt := of R (filteredColimACM F)
  ι := { app := fun j ↦ ofHom
           { ((AddCommMonCat.FilteredColimits.colimitCocone.{v, w}
               (F ⋙ forget₂ (SemimoduleCat R) AddCommMonCat.{max v w})).ι.app j).hom with
             map_smul' := fun r x ↦ filteredColim_smul_mk F r ⟨j, x⟩ }
         naturality := fun _ _ u ↦ hom_ext <| LinearMap.ext fun x ↦
           ConcreteCategory.congr_hom ((forget AddCommMonCat).congr_map
             ((AddCommMonCat.FilteredColimits.colimitCocone.{v, w}
               (F ⋙ forget₂ (SemimoduleCat R) AddCommMonCat.{max v w})).ι.naturality u)) x }

private noncomputable def filteredColimitDesc (t : Cocone F) :
    (filteredColimitCocone F).pt ⟶ t.pt :=
  let h := AddCommMonCat.FilteredColimits.colimitCoconeIsColimit.{v, w}
    (F ⋙ forget₂ (SemimoduleCat R) AddCommMonCat.{max v w})
  let f : filteredColimACM F →+ t.pt :=
    (h.desc ((forget₂ (SemimoduleCat R) AddCommMonCat.{max v w}).mapCocone t)).hom
  have hf {j : J} (x : F.obj j) : f (filteredColimMk F ⟨j, x⟩) = (t.ι.app j).hom x :=
    ConcreteCategory.congr_hom ((forget AddCommMonCat).congr_map
      (h.fac ((forget₂ (SemimoduleCat R) AddCommMonCat.{max v w}).mapCocone t) j)) x
  ofHom (X := of R (filteredColimACM F)) (Y := t.pt)
    { f with
      map_smul' := fun r x ↦ by obtain ⟨j, x, rfl⟩ := filteredColimMk_surjective F x; simp [hf] }

private theorem ι_filteredColimitDesc (t : Cocone F) (j : J) :
    (filteredColimitCocone F).ι.app j ≫ filteredColimitDesc F t = t.ι.app j :=
  hom_ext <| LinearMap.ext fun x ↦
    ConcreteCategory.congr_hom ((forget AddCommMonCat).congr_map
      ((AddCommMonCat.FilteredColimits.colimitCoconeIsColimit.{v, w}
        (F ⋙ forget₂ (SemimoduleCat R) AddCommMonCat.{max v w})).fac
          ((forget₂ (SemimoduleCat R) AddCommMonCat.{max v w}).mapCocone t) j)) x

private noncomputable def filteredColimitCoconeIsColimit : IsColimit (filteredColimitCocone F) where
  desc := filteredColimitDesc F
  fac := ι_filteredColimitDesc F
  uniq t m hm := hom_ext <| LinearMap.ext fun (y : filteredColimACM F) ↦ by
    obtain ⟨j, x, rfl⟩ := filteredColimMk_surjective F y
    exact (congrArg (fun k : F.obj j ⟶ t.pt ↦ k.hom x) (hm j)).trans
      (congrArg (fun k : F.obj j ⟶ t.pt ↦ k.hom x) (ι_filteredColimitDesc F t j)).symm

private noncomputable instance instHasColimitFiltered : HasColimit F :=
  HasColimit.mk ⟨filteredColimitCocone F, filteredColimitCoconeIsColimit F⟩

private noncomputable instance instPreservesFilteredColimitsForget :
    PreservesColimitsOfShape J (forget (SemimoduleCat.{max v w} R)) where
  preservesColimit := fun {G} ↦ by
    let eACM : AddCommMonCat.FilteredColimits.colimit.{v, w}
          (G ⋙ forget₂ (SemimoduleCat.{max v w} R) AddCommMonCat.{max v w}) ≅
        ((forget₂ (SemimoduleCat.{max v w} R) AddCommMonCat.{max v w}).mapCocone
          (filteredColimitCocone G)).pt :=
      { hom := AddCommMonCat.ofHom (.id _), inv := AddCommMonCat.ofHom (.id _),
        hom_inv_id := rfl, inv_hom_id := rfl }
    let h1 : PreservesColimit G (forget₂ (SemimoduleCat.{max v w} R) AddCommMonCat.{max v w}) :=
      preservesColimit_of_preserves_colimit_cocone (filteredColimitCoconeIsColimit G)
        (IsColimit.ofIsoColimit (AddCommMonCat.FilteredColimits.colimitCoconeIsColimit.{v, w} _)
          (Cocone.ext eACM fun _ ↦ rfl))
    let h2 : PreservesColimit (G ⋙ forget₂ (SemimoduleCat.{max v w} R) AddCommMonCat.{max v w})
        (forget AddCommMonCat.{max v w}) :=
      preservesColimit_of_preserves_colimit_cocone
        (AddCommMonCat.FilteredColimits.colimitCoconeIsColimit.{v, w} _)
        (Types.TypeMax.colimitCoconeIsColimit _)
    exact Limits.comp_preservesColimit
      (forget₂ (SemimoduleCat.{max v w} R) AddCommMonCat.{max v w}) (forget AddCommMonCat.{max v w})

private theorem isColimit_filtered_surjective {c : Cocone F} (hc : IsColimit c) (z : c.pt) :
    ∃ (j : J) (x : F.obj j), (c.ι.app j).hom x = z :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget (SemimoduleCat.{max v w} R)) hc) z

private theorem isColimit_filtered_eq_iff {c : Cocone F} (hc : IsColimit c) {j : J}
    (x y : F.obj j) :
    (c.ι.app j).hom x = (c.ι.app j).hom y ↔
      ∃ (k : J) (u : j ⟶ k), (F.map u).hom x = (F.map u).hom y :=
  Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (forget (SemimoduleCat.{max v w} R)) hc) x y

private noncomputable def filteredColimLift {Q : Type w₁} [AddCommMonoid Q] [Module R Q]
    (g : ∀ j : J, F.obj j →ₗ[R] Q)
    (hg : ∀ ⦃j k : J⦄ (u : j ⟶ k) (x : F.obj j), g k ((F.map u).hom x) = g j x) :
    filteredColimACM F →ₗ[R] Q where
  toFun := Quot.lift (fun a : Σ j, F.obj j ↦ g a.1 a.2) fun a b h ↦ by
    obtain ⟨k, u, v, huv⟩ :=
      Types.FilteredColimit.rel_of_colimitTypeRel (F ⋙ forget (SemimoduleCat R)) a b h
    have huv' : (F.map u).hom a.2 = (F.map v).hom b.2 := huv
    rw [← hg u a.2, ← hg v b.2, huv']
  map_add' x y := by
    obtain ⟨i, x, rfl⟩ := filteredColimMk_surjective F x
    obtain ⟨j, y, rfl⟩ := filteredColimMk_surjective F y
    rw [filteredColim_add_mk_eq F ⟨i, x⟩ ⟨j, y⟩ (max' i j) (IsFiltered.leftToMax i j)
      (IsFiltered.rightToMax i j)]
    change g (max' i j) ((F.map (IsFiltered.leftToMax i j)).hom x +
      (F.map (IsFiltered.rightToMax i j)).hom y) = g i x + g j y
    rw [map_add, hg, hg]
  map_smul' r x := by
    obtain ⟨j, x, rfl⟩ := filteredColimMk_surjective F x
    rw [filteredColim_smul_mk]; exact map_smul (g j) r x
end

section CommSemiring

variable {R : Type u} [CommSemiring R] {J : Type v} [SmallCategory J] [IsFiltered J]
  (F : J ⥤ SemimoduleCat.{max v w} R)

private theorem isColimit_rTensor_surjective {c : Cocone F} (hc : IsColimit c)
    {P : Type w₁} [AddCommMonoid P] [Module R P] (z : c.pt ⊗[R] P) :
    ∃ (j : J) (x : F.obj j ⊗[R] P), (c.ι.app j).hom.rTensor P x = z := by
  refine TensorProduct.inductionOn z (fun m p ↦ ?_) (fun z₁ z₂ ⟨j₁, x₁, hx₁⟩ ⟨j₂, x₂, hx₂⟩ ↦ ?_)
  · obtain ⟨j, v, rfl⟩ := isColimit_filtered_surjective F hc m
    exact ⟨j, v ⊗ₜ[R] p, rfl⟩
  · refine ⟨max' j₁ j₂, (F.map (IsFiltered.leftToMax j₁ j₂)).hom.rTensor P x₁ +
        (F.map (IsFiltered.rightToMax j₁ j₂)).hom.rTensor P x₂, ?_⟩
    rw [map_add, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
      show (c.ι.app _).hom ∘ₗ (F.map (IsFiltered.leftToMax j₁ j₂)).hom = (c.ι.app j₁).hom from
        congrArg Hom.hom (c.w _),
      show (c.ι.app _).hom ∘ₗ (F.map (IsFiltered.rightToMax j₁ j₂)).hom = (c.ι.app j₂).hom from
        congrArg Hom.hom (c.w _),
      hx₁, hx₂]

private theorem isColimit_rTensor_eq_iff {c : Cocone F} (hc : IsColimit c)
    {P : Type w₁} [AddCommMonoid P] [Module R P] {j : J} (x y : F.obj j ⊗[R] P) :
    (c.ι.app j).hom.rTensor P x = (c.ι.app j).hom.rTensor P y ↔
      ∃ (k : J) (u : j ⟶ k), (F.map u).hom.rTensor P x = (F.map u).hom.rTensor P y := by
  constructor
  · intro hxy
    let iso : c.pt ≅ (filteredColimitCocone F).pt :=
      IsColimit.coconePointUniqueUpToIso hc (filteredColimitCoconeIsColimit F)
    let FP : J ⥤ SemimoduleCat.{max v (max w w₁)} R :=
      { obj := fun i ↦ of R (ULift.{v} (F.obj i ⊗[R] P))
        map := fun {i k} u ↦ ofHom
          ((ULift.moduleEquiv (R := R) (M := F.obj k ⊗[R] P)).symm.toLinearMap ∘ₗ
            ((F.map u).hom.rTensor P) ∘ₗ
            (ULift.moduleEquiv (R := R) (M := F.obj i ⊗[R] P)).toLinearMap)
        map_id := fun i ↦ hom_ext <| LinearMap.ext fun ⟨z⟩ ↦ by simp
        map_comp := fun u v ↦ hom_ext <| LinearMap.ext fun ⟨z⟩ ↦ by
          simp [LinearMap.rTensor_comp_apply] }
    let cFP := filteredColimitCocone.{u, v, max w w₁} FP
    let ιFP (i : J) : F.obj i ⊗[R] P →ₗ[R] cFP.pt :=
      (cFP.ι.app i).hom ∘ₗ (ULift.moduleEquiv (R := R) (M := F.obj i ⊗[R] P)).symm.toLinearMap
    let bil : filteredColimACM F →ₗ[R] P →ₗ[R] cFP.pt :=
      filteredColimLift F (fun i ↦ LinearMap.compr₂ (TensorProduct.mk R (F.obj i) P) (ιFP i))
        (fun i k u v ↦ LinearMap.ext fun p ↦
          congrArg (fun m : FP.obj i ⟶ cFP.pt ↦ m.hom (ULift.up (v ⊗ₜ[R] p)))
            (cFP.ι.naturality u))
    let ψ : c.pt ⊗[R] P →ₗ[R] cFP.pt := (TensorProduct.lift bil) ∘ₗ (iso.hom.hom.rTensor P)
    have hψ (i : J) (z : F.obj i ⊗[R] P) : ψ ((c.ι.app i).hom.rTensor P z) = ιFP i z := by
      have hψ_eq : ψ ∘ₗ (c.ι.app i).hom.rTensor P = ιFP i := TensorProduct.ext' fun v p ↦ by
        have hcomp : iso.hom.hom ((c.ι.app i).hom v) = filteredColimMk F ⟨i, v⟩ :=
          congrArg (fun m : F.obj i ⟶ (filteredColimitCocone F).pt ↦ m.hom v)
            (IsColimit.comp_coconePointUniqueUpToIso_hom hc (filteredColimitCoconeIsColimit F) i)
        change TensorProduct.lift bil (iso.hom.hom ((c.ι.app i).hom v) ⊗ₜ[R] p) = ιFP i (v ⊗ₜ[R] p)
        rw [hcomp, TensorProduct.lift.tmul]; rfl
      exact LinearMap.congr_fun hψ_eq z
    have heq : (cFP.ι.app j).hom (ULift.up x) = (cFP.ι.app j).hom (ULift.up y) := by
      change ιFP j x = ιFP j y; rw [← hψ j x, ← hψ j y, hxy]
    obtain ⟨k, u, hu⟩ :=
      (isColimit_filtered_eq_iff.{u, v, max w w₁} FP
        (filteredColimitCoconeIsColimit.{u, v, max w w₁} FP) (ULift.up x) (ULift.up y)).mp heq
    exact ⟨k, u, congrArg ULift.down hu⟩
  · rintro ⟨k, u, hu⟩
    rw [show (c.ι.app j).hom = (c.ι.app k).hom ∘ₗ (F.map u).hom from congrArg Hom.hom (c.w u).symm,
      LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply, hu]

end CommSemiring

end SemimoduleCat.FilteredColimits

namespace Module

section FreeAndFilteredEqLocus

variable {R : Type u} [CommSemiring R]

private theorem rTensor_lTensor_comm {M : Type v} {M' : Type w} [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] (e : M →ₗ[R] M') {N₁ : Type w₁} {N₂ : Type w₂}
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂] (f : N₁ →ₗ[R] N₂)
    (z : M ⊗[R] N₁) : f.lTensor M' (e.rTensor N₁ z) = e.rTensor N₂ (f.lTensor M z) := by
  change (f.lTensor M' ∘ₗ e.rTensor N₁) z = (e.rTensor N₂ ∘ₗ f.lTensor M) z
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

private theorem eqLocusMap_congr_left {M : Type v} {M' : Type w} [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] (e : M ≃ₗ[R] M') {N₁ : Type w₁} {N₂ : Type w₂}
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂] (f g : N₁ →ₗ[R] N₂)
    (hM' : Function.Bijective (TensorProduct.eqLocusMap M' f g)) :
    Function.Bijective (TensorProduct.eqLocusMap M f g) := by
  let eL := e.rTensor (LinearMap.eqLocus f g)
  let eN₁ := e.rTensor N₁
  let eR : LinearMap.eqLocus (f.lTensor M) (g.lTensor M) ≃ₗ[R]
      LinearMap.eqLocus (f.lTensor M') (g.lTensor M') :=
    { toFun := fun z ↦ ⟨eN₁ z.1, LinearMap.mem_eqLocus.mpr <| by
        change f.lTensor M' (e.toLinearMap.rTensor N₁ z.1) =
          g.lTensor M' (e.toLinearMap.rTensor N₁ z.1)
        rw [rTensor_lTensor_comm, rTensor_lTensor_comm, z.2]⟩
      invFun := fun z ↦ ⟨eN₁.symm z.1, LinearMap.mem_eqLocus.mpr <| by
        change f.lTensor M (e.symm.toLinearMap.rTensor N₁ z.1) =
          g.lTensor M (e.symm.toLinearMap.rTensor N₁ z.1)
        rw [rTensor_lTensor_comm, rTensor_lTensor_comm, z.2]⟩
      left_inv := fun z ↦ Subtype.ext (eN₁.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (eN₁.apply_symm_apply z.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eN₁ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul eN₁ r x.1) }
  have hlin : eR.toLinearMap ∘ₗ TensorProduct.eqLocusMap M f g =
      TensorProduct.eqLocusMap M' f g ∘ₗ eL.toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ Subtype.ext rfl
  refine (Function.Bijective.of_comp_iff' eR.bijective _).mp ?_
  rw [show ⇑eR ∘ ⇑(TensorProduct.eqLocusMap M f g) =
    ⇑(TensorProduct.eqLocusMap M' f g) ∘ ⇑eL from funext fun z ↦ LinearMap.congr_fun hlin z]
  exact hM'.comp eL.bijective

private theorem eqLocusMap_finsupp_bijective (ι : Type v) {N₁ : Type w₁} {N₂ : Type w₂}
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂] (f g : N₁ →ₗ[R] N₂) :
    Function.Bijective (TensorProduct.eqLocusMap (ι →₀ R) f g) := by
  classical
  let eL := TensorProduct.finsuppScalarLeft R (LinearMap.eqLocus f g) ι
  let eN₁ := TensorProduct.finsuppScalarLeft R N₁ ι
  let eN₂ := TensorProduct.finsuppScalarLeft R N₂ ι
  have hnat (h : N₁ →ₗ[R] N₂) (z : (ι →₀ R) ⊗[R] N₁) (i : ι) :
      eN₂ (h.lTensor (ι →₀ R) z) i = h (eN₁ z i) :=
    TensorProduct.inductionOn z (fun _ _ ↦ by simp [eN₁, eN₂]) fun _ _ hx hy ↦ by
      rw [map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply, map_add]
  have hsub (w : (ι →₀ R) ⊗[R] LinearMap.eqLocus f g) (i : ι) :
      eN₁ ((LinearMap.eqLocus f g).subtype.lTensor (ι →₀ R) w) i = (eL w i : N₁) :=
    TensorProduct.inductionOn w (fun _ _ ↦ by simp [eL, eN₁]) fun _ _ hx hy ↦ by
      rw [map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply]; rfl
  refine ⟨fun w₁ w₂ hw ↦ eL.injective <| Finsupp.ext fun i ↦ Subtype.ext ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · simpa only [TensorProduct.coe_eqLocusMap_apply, hsub] using
      congrArg (fun z : LinearMap.eqLocus (f.lTensor _) (g.lTensor _) ↦ eN₁ z.1 i) hw
  · have hmem (i : ι) : eN₁ z i ∈ LinearMap.eqLocus f g := by
      rw [LinearMap.mem_eqLocus, ← hnat f z i, ← hnat g z i, LinearMap.mem_eqLocus.mp hz]
    let q : ι →₀ LinearMap.eqLocus f g :=
      { support := (eN₁ z).support, toFun := fun i ↦ ⟨eN₁ z i, hmem i⟩,
        mem_support_toFun := fun i ↦ by
          rw [(eN₁ z).mem_support_iff]
          exact not_congr ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩ }
    refine ⟨eL.symm q, Subtype.ext <| eN₁.injective <| Finsupp.ext fun i ↦ ?_⟩
    rw [TensorProduct.coe_eqLocusMap_apply, hsub, eL.apply_symm_apply]; rfl

/-- Tensoring on the left with any free `R`-semimodule preserves equalizers across all universes. -/
theorem eqLocusMap_bijective_of_free (F : Type v) [AddCommMonoid F] [Module R F] [Module.Free R F]
    {N₁ : Type w₁} {N₂ : Type w₂} [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    (f g : N₁ →ₗ[R] N₂) : Function.Bijective (TensorProduct.eqLocusMap F f g) :=
  eqLocusMap_congr_left (Module.Free.chooseBasis R F).repr f g (eqLocusMap_finsupp_bijective _ f g)

/-- Free semimodules over a commutative semiring are limit-flat. -/
instance IsLimitFlat.of_free (F : Type v) [AddCommMonoid F] [Module R F] [Module.Free R F] :
    IsLimitFlat R F := ⟨fun _ _ _ _ _ _ f g ↦ eqLocusMap_bijective_of_free F f g⟩

/-- Every commutative semiring is limit-flat as a semimodule over itself. -/
instance IsLimitFlat.self : IsLimitFlat R R := inferInstance

/-- Any filtered colimit in `SemimoduleCat R` of objects preserving equalizers across all universes
also preserves equalizers across all universes. -/
theorem eqLocusMap_bijective_of_isColimit {J : Type v} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ SemimoduleCat.{max v w} R) {c : Cocone D} (hc : IsColimit c)
    (hD : ∀ (j : J) ⦃P₁ : Type w₁⦄ ⦃P₂ : Type w₂⦄ [AddCommMonoid P₁] [Module R P₁]
      [AddCommMonoid P₂] [Module R P₂] (f g : P₁ →ₗ[R] P₂),
      Function.Bijective (TensorProduct.eqLocusMap (D.obj j) f g))
    {N₁ : Type w₁} {N₂ : Type w₂} [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    (f g : N₁ →ₗ[R] N₂) : Function.Bijective (TensorProduct.eqLocusMap c.pt f g) := by
  constructor
  · intro z₁ z₂ hz
    obtain ⟨j₁, x₁, rfl⟩ := SemimoduleCat.FilteredColimits.isColimit_rTensor_surjective D hc z₁
    obtain ⟨j₂, x₂, rfl⟩ := SemimoduleCat.FilteredColimits.isColimit_rTensor_surjective D hc z₂
    let j₀ := CategoryTheory.IsFiltered.max j₁ j₂
    let y₁ := (D.map (IsFiltered.leftToMax j₁ j₂)).hom.rTensor (LinearMap.eqLocus f g) x₁
    let y₂ := (D.map (IsFiltered.rightToMax j₁ j₂)).hom.rTensor (LinearMap.eqLocus f g) x₂
    have hy₁ : (c.ι.app j₀).hom.rTensor _ y₁ = (c.ι.app j₁).hom.rTensor _ x₁ := by
      rw [← LinearMap.rTensor_comp_apply,
        show (c.ι.app j₀).hom ∘ₗ (D.map (IsFiltered.leftToMax j₁ j₂)).hom = (c.ι.app j₁).hom from
          congrArg SemimoduleCat.Hom.hom (c.w (IsFiltered.leftToMax j₁ j₂))]
    have hy₂ : (c.ι.app j₀).hom.rTensor _ y₂ = (c.ι.app j₂).hom.rTensor _ x₂ := by
      rw [← LinearMap.rTensor_comp_apply,
        show (c.ι.app j₀).hom ∘ₗ (D.map (IsFiltered.rightToMax j₁ j₂)).hom = (c.ι.app j₂).hom from
          congrArg SemimoduleCat.Hom.hom (c.w (IsFiltered.rightToMax j₁ j₂))]
    rw [← hy₁, ← hy₂] at hz ⊢
    have heq₁ : (c.ι.app j₀).hom.rTensor N₁ (TensorProduct.eqLocusMap (D.obj j₀) f g y₁).1 =
        (c.ι.app j₀).hom.rTensor N₁ (TensorProduct.eqLocusMap (D.obj j₀) f g y₂).1 := by
      simp only [TensorProduct.coe_eqLocusMap_apply,
        ← rTensor_lTensor_comm (c.ι.app j₀).hom (LinearMap.eqLocus f g).subtype]
      exact congrArg Subtype.val hz
    obtain ⟨k, u, hu⟩ :=
      (SemimoduleCat.FilteredColimits.isColimit_rTensor_eq_iff D hc _ _).mp heq₁
    have hinj := (hD k f g).1 <| Subtype.ext <|
      (rTensor_lTensor_comm (D.map u).hom _ y₁).trans
        (hu.trans (rTensor_lTensor_comm (D.map u).hom _ y₂).symm)
    exact (SemimoduleCat.FilteredColimits.isColimit_rTensor_eq_iff D hc y₁ y₂).mpr ⟨k, u, hinj⟩
  · rintro ⟨z, hz⟩
    obtain ⟨j, x, rfl⟩ := SemimoduleCat.FilteredColimits.isColimit_rTensor_surjective D hc z
    have hfg : (c.ι.app j).hom.rTensor N₂ (f.lTensor (D.obj j) x) =
        (c.ι.app j).hom.rTensor N₂ (g.lTensor (D.obj j) x) := by
      rw [← rTensor_lTensor_comm (c.ι.app j).hom f x, ← rTensor_lTensor_comm (c.ι.app j).hom g x]
      exact LinearMap.mem_eqLocus.mp hz
    obtain ⟨k, u, hu⟩ :=
      (SemimoduleCat.FilteredColimits.isColimit_rTensor_eq_iff D hc _ _).mp hfg
    let x' := (D.map u).hom.rTensor N₁ x
    have hx' : x' ∈ LinearMap.eqLocus (f.lTensor (D.obj k)) (g.lTensor (D.obj k)) := by
      rw [LinearMap.mem_eqLocus, rTensor_lTensor_comm, rTensor_lTensor_comm, hu]
    obtain ⟨w, hw⟩ := (hD k f g).2 ⟨x', hx'⟩
    refine ⟨(c.ι.app k).hom.rTensor _ w, Subtype.ext ?_⟩
    rw [TensorProduct.coe_eqLocusMap_apply, rTensor_lTensor_comm,
      show (LinearMap.eqLocus f g).subtype.lTensor (D.obj k) w = x' from congrArg Subtype.val hw,
      ← LinearMap.rTensor_comp_apply,
      show (c.ι.app k).hom ∘ₗ (D.map u).hom = (c.ι.app j).hom from
        congrArg SemimoduleCat.Hom.hom (c.w u)]

end FreeAndFilteredEqLocus

section RectifiableRelations

variable {R : Type u} [CommSemiring R] {M : Type v} [AddCommMonoid M] [Module R M]

/-- A linear relation `∑ i, r i • x i = ∑ i, s i • x i` of type `(r, s)` in an `R`-semimodule `M`
is *rectifiable* if there exist `n : ℕ`, a matrix `a : Matrix (Fin m) (Fin n) R`, and elements
`y : Fin n → M` such that `x i = ∑ j, a i j • y j` for all `i` and
`∑ i, r i * a i j = ∑ i, s i * a i j` for all `j`. -/
def IsRectifiableRelation {m : ℕ} (r s : Fin m → R) (x : Fin m → M) : Prop :=
  ∃ (n : ℕ) (a : Matrix (Fin m) (Fin n) R) (y : Fin n → M),
    (∀ i, x i = ∑ j, a i j • y j) ∧ ∀ j, ∑ i, r i * a i j = ∑ i, s i * a i j

theorem isRectifiableRelation_def {m : ℕ} (r s : Fin m → R) (x : Fin m → M) :
    IsRectifiableRelation r s x ↔
      ∃ (n : ℕ) (a : Matrix (Fin m) (Fin n) R) (y : Fin n → M),
        (∀ i, x i = ∑ j, a i j • y j) ∧ ∀ j, ∑ i, r i * a i j = ∑ i, s i * a i j := Iff.rfl

/-- Any rectifiable relation `(r, s)` on `x` satisfies `∑ i, r i • x i = ∑ i, s i • x i`. -/
theorem sum_smul_eq_of_isRectifiableRelation {m : ℕ} {r s : Fin m → R} {x : Fin m → M}
    (h : IsRectifiableRelation r s x) : ∑ i, r i • x i = ∑ i, s i • x i := by
  obtain ⟨n, a, y, hx, ha⟩ := h
  calc
    ∑ i, r i • x i = ∑ j, (∑ i, r i * a i j) • y j := by
      simp_rw [hx, Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
    _ = ∑ j, (∑ i, s i * a i j) • y j := by simp_rw [ha]
    _ = ∑ i, s i • x i := by
      simp_rw [hx, Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm

/-- Coordinate-system factorization characterization of rectifiable relations: a relation of type
`(r, s)` on `x : Fin m → M` is rectifiable if and only if the map `(Fin m → R) →ₗ[R] M` sending
`e_i ↦ x i` factors through a finite free module `Fin n → R` via
`α : (Fin m → R) →ₗ[R] (Fin n → R)` and `β : (Fin n → R) →ₗ[R] M` with `α r = α s`. -/
theorem isRectifiableRelation_iff_exists_factorization {m : ℕ} (r s : Fin m → R) (x : Fin m → M) :
    IsRectifiableRelation r s x ↔
      ∃ (n : ℕ) (α : (Fin m → R) →ₗ[R] (Fin n → R)) (β : (Fin n → R) →ₗ[R] M),
        (∀ v : Fin m → R, ∑ i, v i • x i = β (α v)) ∧ α r = α s := by
  classical
  constructor
  · rintro ⟨n, a, y, hx, ha⟩
    refine ⟨n,
      { toFun := fun v j ↦ ∑ i, v i * a i j
        map_add' := fun u v ↦ funext fun j ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ funext fun j ↦ by simp [mul_assoc, Finset.mul_sum] },
      { toFun := fun w ↦ ∑ j, w j • y j
        map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c w ↦ by simp [mul_smul, Finset.smul_sum] },
      fun v ↦ ?_, funext ha⟩
    calc
      ∑ i, v i • x i = ∑ i, v i • ∑ j, a i j • y j := Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
      _ = ∑ j, (∑ i, v i * a i j) • y j := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
  · rintro ⟨n, α, β, hβ, hα⟩
    refine ⟨n, fun i j ↦ α (Pi.single i 1) j, fun j ↦ β (Pi.single j 1), fun i ↦ ?_, fun j ↦ ?_⟩
    · have hsum : ∑ k : Fin m, (Pi.single i (1 : R) : Fin m → R) k • x k = x i := by
        rw [Finset.sum_eq_single i (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, zero_smul])
          (fun hi' ↦ absurd (Finset.mem_univ i) hi')]; simp
      have hw (w : Fin n → R) : w = ∑ j : Fin n, w j • Pi.single j (1 : R) := by
        ext k; simp [Pi.single_apply]
      rw [← hsum, hβ (Pi.single i 1)]
      conv_lhs => rw [hw (α (Pi.single i 1))]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul β _ _
    · have hlin (v : Fin m → R) : α v j = ∑ i, v i * α (Pi.single i 1) j := by
        have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : R) := by ext k; simp [Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smul]
      rw [← hlin r, ← hlin s, hα]

/-- Canonical dot-product linear form `(Fin m → R) →ₗ[R] R` sending `v ↦ ∑ i, r i * v i`. -/
def dotLinearMap {m : ℕ} (r : Fin m → R) : (Fin m → R) →ₗ[R] R where
  toFun v := ∑ i, r i * v i
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem dotLinearMap_apply {m : ℕ} (r v : Fin m → R) : dotLinearMap r v = ∑ i, r i * v i := rfl

/-- If the equalizer comparison map `TensorProduct.eqLocusMap M (dotLinearMap r) (dotLinearMap s)`
is surjective, then every relation in `M` of type `(r, s)` is rectifiable. -/
theorem isRectifiableRelation_of_eqLocusMap_surjective {m : ℕ} (r s : Fin m → R)
    (hsurj : Function.Surjective
      (TensorProduct.eqLocusMap M (dotLinearMap r) (dotLinearMap s)))
    {x : Fin m → M} (hx : ∑ i, r i • x i = ∑ i, s i • x i) :
    IsRectifiableRelation r s x := by
  classical
  let ePi := TensorProduct.piScalarRight R R M (Fin m)
  let z : M ⊗[R] (Fin m → R) := ∑ i : Fin m, x i ⊗ₜ[R] Pi.single i (1 : R)
  have hdot (c : Fin m → R) :
      TensorProduct.rid R M ((dotLinearMap c).lTensor M z) = ∑ i, c i • x i := by
    simp only [z, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, dotLinearMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, mul_one]
  have hz : z ∈ LinearMap.eqLocus ((dotLinearMap r).lTensor M) ((dotLinearMap s).lTensor M) :=
    LinearMap.mem_eqLocus.mpr <| (TensorProduct.rid R M).injective <| by rw [hdot r, hdot s, hx]
  obtain ⟨w, hw⟩ := hsurj ⟨z, hz⟩
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset w
  let eFin := S.equivFin
  refine ⟨S.card, fun i j ↦ ((eFin.symm j).1.2 : Fin m → R) i, fun j ↦ (eFin.symm j).1.1,
    fun i ↦ ?_, fun j ↦ (eFin.symm j).1.2.2⟩
  have hw' : (LinearMap.eqLocus (dotLinearMap r) (dotLinearMap s)).subtype.lTensor M w = z :=
    congrArg Subtype.val hw
  have hePi_z : ePi z i = x i := by
    simp only [ePi, z, map_sum, Finset.sum_apply, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul]
    rw [Finset.sum_eq_single i (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb.symm, zero_smul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_smul]
  rw [← hePi_z, ← hw', hS, map_sum, map_sum, Finset.sum_apply]
  simp only [ePi, LinearMap.lTensor_tmul, Submodule.coe_subtype, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  exact (Finset.sum_attach S fun p ↦ (p.2 : Fin m → R) i • p.1).symm.trans <|
    Fintype.sum_equiv eFin (fun q ↦ (q.1.2 : Fin m → R) i • q.1.1)
      (fun j ↦ ((eFin.symm j).1.2 : Fin m → R) i • (eFin.symm j).1.1) fun _ ↦ by simp

/-- In a limit-flat semimodule, every linear relation is rectifiable. -/
theorem IsLimitFlat.isRectifiableRelation [IsLimitFlat R M] {m : ℕ} {r s : Fin m → R}
    {x : Fin m → M} (hx : ∑ i, r i • x i = ∑ i, s i • x i) :
    IsRectifiableRelation r s x :=
  isRectifiableRelation_of_eqLocusMap_surjective r s
    (IsLimitFlat.out (dotLinearMap r) (dotLinearMap s)).2 hx

/-- Simultaneous rectification of `k` linear relations: if all relations in `M` are rectifiable
and `β ∘ₗ p = β ∘ₗ q`, then `β` factors through some `Fin n → R` via `α` equalizing `p` and `q`. -/
theorem exists_factorization_of_comp_eq
    (hrect : ∀ ⦃l : ℕ⦄ (r s : Fin l → R) (x : Fin l → M),
      ∑ i, r i • x i = ∑ i, s i • x i → IsRectifiableRelation r s x)
    {k m : ℕ} (p q : (Fin k → R) →ₗ[R] (Fin m → R)) (β : (Fin m → R) →ₗ[R] M)
    (hβ : β ∘ₗ p = β ∘ₗ q) :
    ∃ (n : ℕ) (α : (Fin m → R) →ₗ[R] (Fin n → R)) (γ : (Fin n → R) →ₗ[R] M),
      γ ∘ₗ α = β ∧ α ∘ₗ p = α ∘ₗ q := by
  classical
  induction k generalizing m with
  | zero =>
    refine ⟨m, .id, β, rfl, LinearMap.ext fun v ↦ ?_⟩
    rw [Subsingleton.elim v 0, map_zero, map_zero]
  | succ k ih =>
    let inl : (Fin k → R) →ₗ[R] (Fin (k + 1) → R) :=
      { toFun := fun v ↦ Fin.snoc v 0
        map_add' := fun u v ↦ by ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
        map_smul' := fun c v ↦ by ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i }
    obtain ⟨n₀, α₀, γ₀, hγ₀, hα₀⟩ := ih (p ∘ₗ inl) (q ∘ₗ inl) β
      (by rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hβ])
    let elast : Fin (k + 1) → R := Pi.single (Fin.last k) 1
    let r : Fin n₀ → R := α₀ (p elast)
    let s : Fin n₀ → R := α₀ (q elast)
    have hsum_γ₀ (w : Fin n₀ → R) : ∑ j, w j • γ₀ (Pi.single j 1) = γ₀ w := by
      have hw : w = ∑ j : Fin n₀, w j • Pi.single j (1 : R) := by ext j; simp [Pi.single_apply]
      conv_rhs => rw [hw]
      rw [map_sum]; exact (Finset.sum_congr rfl fun j _ ↦ map_smul γ₀ _ _).symm
    have hrs : ∑ j, r j • γ₀ (Pi.single j 1) = ∑ j, s j • γ₀ (Pi.single j 1) := by
      rw [hsum_γ₀, hsum_γ₀]
      exact (congrArg (· (p elast)) hγ₀).trans
        ((LinearMap.congr_fun hβ elast).trans (congrArg (· (q elast)) hγ₀).symm)
    obtain ⟨n, α₁, γ, hγ, hα₁⟩ := (isRectifiableRelation_iff_exists_factorization r s
      (fun j ↦ γ₀ (Pi.single j 1))).mp (hrect r s _ hrs)
    have hγ₁ : γ ∘ₗ α₁ = γ₀ := LinearMap.ext fun w ↦ by rw [LinearMap.comp_apply, ← hγ w, hsum_γ₀]
    refine ⟨n, α₁ ∘ₗ α₀, γ, by rw [← LinearMap.comp_assoc, hγ₁, hγ₀], LinearMap.ext fun v ↦ ?_⟩
    have hv : v = inl (Fin.init v) + v (Fin.last k) • elast := by
      ext i; refine Fin.lastCases (by simp [inl, elast]) (fun j ↦ by simp [inl, elast, Fin.init]) i
    rw [hv, map_add, map_add, map_smul, map_smul]
    have hinl : (α₁ ∘ₗ α₀) (p (inl (Fin.init v))) = (α₁ ∘ₗ α₀) (q (inl (Fin.init v))) :=
      congrArg α₁ (LinearMap.congr_fun hα₀ (Fin.init v))
    have hlast : (α₁ ∘ₗ α₀) (p elast) = (α₁ ∘ₗ α₀) (q elast) := hα₁
    simp only [LinearMap.comp_apply] at hinl hlast ⊢
    rw [hinl, hlast]

end RectifiableRelations

end Module

private def singleFreeMap {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    (m : M) : (Fin 1 → R) →ₗ[R] M :=
  (LinearMap.proj 0).smulRight m

section CoequalizerPresentations

variable {R : Type u} [CommSemiring R]

/-- A pair of `R`-linear maps `p, q : (Fin k → R) →ₗ[R] (Fin m → R)` together with a surjection
`π : (Fin m → R) →ₗ[R] N` forms a *finite coequalizer presentation* of `N` if `π ∘ₗ p = π ∘ₗ q`
and every `R`-linear map out of `Fin m → R` equalizing `p` and `q` factors through `π`. -/
def LinearMap.IsCoequalizerPresentation {N : Type v} [AddCommMonoid N] [Module R N] {k m : ℕ}
    (p q : (Fin k → R) →ₗ[R] (Fin m → R)) (π : (Fin m → R) →ₗ[R] N) : Prop :=
  π ∘ₗ p = π ∘ₗ q ∧ Function.Surjective π ∧
    ∀ ⦃Q : Type u⦄ [AddCommMonoid Q] [Module R Q] (g : (Fin m → R) →ₗ[R] Q),
      g ∘ₗ p = g ∘ₗ q → ∃ h : N →ₗ[R] Q, h ∘ₗ π = g

theorem LinearMap.isCoequalizerPresentation_def {N : Type v} [AddCommMonoid N] [Module R N]
    {k m : ℕ} (p q : (Fin k → R) →ₗ[R] (Fin m → R)) (π : (Fin m → R) →ₗ[R] N) :
    LinearMap.IsCoequalizerPresentation p q π ↔
      π ∘ₗ p = π ∘ₗ q ∧ Function.Surjective π ∧
        ∀ ⦃Q : Type u⦄ [AddCommMonoid Q] [Module R Q] (g : (Fin m → R) →ₗ[R] Q),
          g ∘ₗ p = g ∘ₗ q → ∃ h : N →ₗ[R] Q, h ∘ₗ π = g := Iff.rfl

/-- Universe-polymorphic universal property of a finite coequalizer presentation: any `R`-linear
map `g : (Fin m → R) →ₗ[R] Q` into an `R`-semimodule `Q` in *any* universe `w` with
`g ∘ₗ p = g ∘ₗ q` factors uniquely through `π`. -/
theorem LinearMap.IsCoequalizerPresentation.existsUnique_comp_eq {N : Type v} [AddCommMonoid N]
    [Module R N] {k m : ℕ} {p q : (Fin k → R) →ₗ[R] (Fin m → R)} {π : (Fin m → R) →ₗ[R] N}
    (hπ : LinearMap.IsCoequalizerPresentation p q π) {Q : Type w} [AddCommMonoid Q] [Module R Q]
    (g : (Fin m → R) →ₗ[R] Q) (hg : g ∘ₗ p = g ∘ₗ q) :
    ∃! h : N →ₗ[R] Q, h ∘ₗ π = g := by
  let c : ModuleCon R (Fin m → R) := ModuleCon.ker g.toDistribMulActionHom
  let mkC : (Fin m → R) →ₗ[R] c.Quotient :=
    { toAddHom := c.mk'.toAddHom, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨h₀, hh₀⟩ := hπ.2.2 mkC (LinearMap.ext fun v ↦ Quotient.sound' (LinearMap.congr_fun hg v))
  let descC : c.Quotient →ₗ[R] Q :=
    { toFun := fun q ↦ Quotient.liftOn' q g fun _ _ hxy ↦ hxy
      map_add' := fun x y ↦ Quotient.inductionOn₂' x y fun u v ↦ map_add g u v
      map_smul' := fun r x ↦ Quotient.inductionOn' x fun u ↦ map_smul g r u }
  refine ⟨descC ∘ₗ h₀, LinearMap.ext fun v ↦ congrArg descC (LinearMap.congr_fun hh₀ v),
    fun h₁ hh₁ ↦ LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hπ.2.1 y
  exact (LinearMap.congr_fun hh₁ v).trans (congrArg descC (LinearMap.congr_fun hh₀ v)).symm

/-- Congruence on `Fin m → R` generated by a pair `p, q : (Fin k → R) →ₗ[R] (Fin m → R)`. -/
def LinearMap.coeqModuleCon {k m : ℕ} (p q : (Fin k → R) →ₗ[R] (Fin m → R)) :
    ModuleCon R (Fin m → R) :=
  SMulCon.addConGen' (fun u v ↦ ∃ (r : R) (x : Fin k → R), u = r • p x ∧ v = r • q x)
    fun s _ _ ⟨r, x, hu, hv⟩ ↦ ⟨s * r, x, by rw [hu, mul_smul], by rw [hv, mul_smul]⟩

/-- Canonical projection `(Fin m → R) →ₗ[R] (coeqModuleCon p q).Quotient`. -/
def LinearMap.coeqProj {k m : ℕ} (p q : (Fin k → R) →ₗ[R] (Fin m → R)) :
    (Fin m → R) →ₗ[R] (LinearMap.coeqModuleCon p q).Quotient where
  toAddHom := (LinearMap.coeqModuleCon p q).mk'.toAddHom
  map_smul' _ _ := rfl

/-- `LinearMap.coeqProj p q` is a finite coequalizer presentation for any `p, q`. -/
theorem LinearMap.isCoequalizerPresentation_coeqProj {k m : ℕ}
    (p q : (Fin k → R) →ₗ[R] (Fin m → R)) :
    LinearMap.IsCoequalizerPresentation p q (LinearMap.coeqProj p q) := by
  refine ⟨LinearMap.ext fun x ↦ Quotient.sound' <| AddConGen.Rel.of _ _ ⟨1, x, by simp, by simp⟩,
    Quotient.mk''_surjective, fun Q _ _ g hg ↦ ?_⟩
  have hle : (LinearMap.coeqModuleCon p q).toAddCon ≤ AddCon.ker g.toAddMonoidHom :=
    AddCon.addConGen_le.mpr fun u v ⟨r, x, hu, hv⟩ ↦ by
      change g u = g v
      rw [hu, hv, map_smul, map_smul]
      exact congrArg (r • ·) (LinearMap.congr_fun hg x)
  exact ⟨{ toAddHom := (AddCon.lift _ g.toAddMonoidHom hle).toAddHom
           map_smul' := fun r x ↦ Quotient.inductionOn' x fun v ↦ map_smul g r v },
    LinearMap.ext fun _ ↦ rfl⟩

/-- Every finite free module `Fin m → R` admits a finite coequalizer presentation with `0`
relations. -/
theorem LinearMap.isCoequalizerPresentation_id (m : ℕ) :
    LinearMap.IsCoequalizerPresentation (0 : (Fin 0 → R) →ₗ[R] (Fin m → R)) 0
      (LinearMap.id : (Fin m → R) →ₗ[R] (Fin m → R)) :=
  ⟨rfl, Function.surjective_id, fun _ _ _ g _ ↦ ⟨g, rfl⟩⟩

end CoequalizerPresentations

namespace SemimoduleCat

section FiniteFreeOver

variable {R : Type u} [CommSemiring R]

/-- Category of finite free `R`-semimodules `Fin n → R` equipped with a map to `M`. -/
structure FiniteFreeOver (M : Type v) [AddCommMonoid M] [Module R M] where
  /-- Rank of the finite free domain `Fin rank → R`. -/
  rank : ℕ
  /-- Structure map `(Fin rank → R) →ₗ[R] M`. -/
  hom : (Fin rank → R) →ₗ[R] M

/-- Morphism in `FiniteFreeOver M` commuting over `M`. -/
@[ext]
structure FiniteFreeOver.Hom {M : Type v} [AddCommMonoid M] [Module R M]
    (P Q : FiniteFreeOver (R := R) M) where
  /-- Underlying `R`-linear map `(Fin P.rank → R) →ₗ[R] (Fin Q.rank → R)`. -/
  map : (Fin P.rank → R) →ₗ[R] (Fin Q.rank → R)
  /-- Compatibility `Q.hom ∘ₗ map = P.hom`. -/
  w : Q.hom ∘ₗ map = P.hom

/-- Category structure on `FiniteFreeOver M` given by `R`-linear maps commuting over `M`. -/
instance instCategoryFiniteFreeOver (M : Type v) [AddCommMonoid M] [Module R M] :
    Category (FiniteFreeOver (R := R) M) where
  Hom := FiniteFreeOver.Hom
  id _ := ⟨.id, rfl⟩
  comp u v := ⟨v.map ∘ₗ u.map, by rw [← LinearMap.comp_assoc, v.w, u.w]⟩

end FiniteFreeOver

section FPOver

variable (R : Type u) [CommSemiring R] (M : Type u) [AddCommMonoid M] [Module R M]

/-- Object property on `Over (of R M)` cutting out objects whose domain admits a finite
coequalizer presentation. -/
def isFinitelyPresentedOverProp : ObjectProperty (Over (of R M)) :=
  fun f ↦ ∃ (k m : ℕ) (p q : (Fin k → R) →ₗ[R] (Fin m → R)) (π : (Fin m → R) →ₗ[R] f.left),
    LinearMap.IsCoequalizerPresentation p q π

/-- Full subcategory `FP_M` of `Over (SemimoduleCat.of R M)` spanned by finitely presented
`R`-semimodules mapping to `M`. -/
abbrev FPOver := (isFinitelyPresentedOverProp R M).FullSubcategory

/-- Projection functor `FPOver R M ⥤ SemimoduleCat.{u} R` sending `(N → M)` to `N`. -/
abbrev FPOver.proj : FPOver R M ⥤ SemimoduleCat.{u} R :=
  (isFinitelyPresentedOverProp R M).ι ⋙ Over.forget (of R M)

/-- Canonical cocone on `FPOver.proj R M` with vertex `SemimoduleCat.of R M`. -/
def fpOverColimitCocone : Cocone (FPOver.proj R M) where
  pt := of R M
  ι :=
    { app := fun X ↦ X.obj.hom
      naturality := fun _ _ u ↦ by simp }

/-- Canonical functor embedding `FiniteFreeOver M` into `FPOver R M`. -/
def finiteFreeToFPOver : FiniteFreeOver (R := R) M ⥤ FPOver R M where
  obj P :=
    ⟨Over.mk (ofHom P.hom), 0, P.rank, 0, 0, .id, LinearMap.isCoequalizerPresentation_id P.rank⟩
  map u := ObjectProperty.homMk (Over.homMk (ofHom u.map) (hom_ext u.w))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def finSumEquiv (m₁ m₂ : ℕ) : ((Fin m₁ → R) × (Fin m₂ → R)) ≃ₗ[R] (Fin (m₁ + m₂) → R) where
  toFun vw := Fin.append vw.1 vw.2
  invFun u := (fun i ↦ u (Fin.castAdd m₂ i), fun j ↦ u (Fin.natAdd m₁ j))
  left_inv _ := Prod.ext (funext fun _ ↦ by simp [Fin.append_left])
    (funext fun _ ↦ by simp [Fin.append_right])
  right_inv _ := funext <| Fin.addCases (fun _ ↦ by simp [Fin.append_left])
    (fun _ ↦ by simp [Fin.append_right])
  map_add' _ _ := funext <| Fin.addCases (by simp [Fin.append_left]) (by simp [Fin.append_right])
  map_smul' _ _ := funext <| Fin.addCases (by simp [Fin.append_left]) (by simp [Fin.append_right])

/-- `FPOver R M` is a filtered category. -/
instance instIsFilteredFPOver : IsFiltered (FPOver R M) := by
  have : Nonempty (FPOver R M) := ⟨(finiteFreeToFPOver R M).obj ⟨0, 0⟩⟩
  suffices IsFilteredOrEmpty (FPOver R M) from IsFiltered.mk
  refine ⟨fun X₁ X₂ ↦ ?_, fun X Y u₁ u₂ ↦ ?_⟩
  · obtain ⟨k₁, m₁, p₁, q₁, π₁, hπ₁⟩ := X₁.property
    obtain ⟨k₂, m₂, p₂, q₂, π₂, hπ₂⟩ := X₂.property
    let eK := finSumEquiv R k₁ k₂
    let eM := finSumEquiv R m₁ m₂
    let p : (Fin (k₁ + k₂) → R) →ₗ[R] (Fin (m₁ + m₂) → R) :=
      eM.toLinearMap ∘ₗ p₁.prodMap p₂ ∘ₗ eK.symm.toLinearMap
    let q : (Fin (k₁ + k₂) → R) →ₗ[R] (Fin (m₁ + m₂) → R) :=
      eM.toLinearMap ∘ₗ q₁.prodMap q₂ ∘ₗ eK.symm.toLinearMap
    let π : (Fin (m₁ + m₂) → R) →ₗ[R] (X₁.obj.left × X₂.obj.left) :=
      (π₁.prodMap π₂) ∘ₗ eM.symm.toLinearMap
    have hπ : LinearMap.IsCoequalizerPresentation p q π := by
      refine ⟨LinearMap.ext fun v ↦ ?_, (hπ₁.2.1.prodMap hπ₂.2.1).comp eM.symm.surjective,
        fun Q _ _ g hg ↦ ?_⟩
      · change (π₁.prodMap π₂) (eM.symm (eM ((p₁.prodMap p₂) (eK.symm v)))) =
          (π₁.prodMap π₂) (eM.symm (eM ((q₁.prodMap q₂) (eK.symm v))))
        rw [eM.symm_apply_apply, eM.symm_apply_apply]
        exact Prod.ext (LinearMap.congr_fun hπ₁.1 (eK.symm v).1)
          (LinearMap.congr_fun hπ₂.1 (eK.symm v).2)
      · let g₁ := g ∘ₗ eM.toLinearMap ∘ₗ LinearMap.inl R (Fin m₁ → R) (Fin m₂ → R)
        let g₂ := g ∘ₗ eM.toLinearMap ∘ₗ LinearMap.inr R (Fin m₁ → R) (Fin m₂ → R)
        obtain ⟨h₁, hh₁⟩ := hπ₁.2.2 g₁ <| LinearMap.ext fun v ↦ by
          simpa [p, q, g₁] using LinearMap.congr_fun hg (eK (v, 0))
        obtain ⟨h₂, hh₂⟩ := hπ₂.2.2 g₂ <| LinearMap.ext fun v ↦ by
          simpa [p, q, g₂] using LinearMap.congr_fun hg (eK (0, v))
        refine ⟨h₁.coprod h₂, LinearMap.ext fun w ↦ ?_⟩
        have hdecomp : eM.symm w = LinearMap.inl R _ _ (eM.symm w).1 +
            LinearMap.inr R _ _ (eM.symm w).2 := by ext <;> simp
        calc
          (h₁.coprod h₂) (π w) = (h₁ ∘ₗ π₁) (eM.symm w).1 + (h₂ ∘ₗ π₂) (eM.symm w).2 := rfl
          _ = g₁ (eM.symm w).1 + g₂ (eM.symm w).2 := by rw [hh₁, hh₂]
          _ = g (eM (LinearMap.inl R _ _ (eM.symm w).1 + LinearMap.inr R _ _ (eM.symm w).2)) := by
            simp only [g₁, g₂, LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_add]
          _ = g w := by rw [← hdecomp, eM.apply_symm_apply]
    let Z : FPOver R M := ⟨Over.mk (ofHom (X₁.obj.hom.hom.coprod X₂.obj.hom.hom)),
      k₁ + k₂, m₁ + m₂, p, q, π, hπ⟩
    exact ⟨Z, ObjectProperty.homMk (Over.homMk (ofHom (LinearMap.inl R _ _))
        (hom_ext <| LinearMap.ext fun _ ↦ by simp [Z])),
      ObjectProperty.homMk (Over.homMk (ofHom (LinearMap.inr R _ _))
        (hom_ext <| LinearMap.ext fun _ ↦ by simp [Z])), trivial⟩
  · classical
    obtain ⟨kX, mX, pX, qX, πX, hπX⟩ := X.property
    obtain ⟨kY, mY, pY, qY, πY, hπY⟩ := Y.property
    choose w₁ hw₁ using fun i : Fin mX ↦ hπY.2.1 (u₁.hom.left.hom (πX (Pi.single i 1)))
    choose w₂ hw₂ using fun i : Fin mX ↦ hπY.2.1 (u₂.hom.left.hom (πX (Pi.single i 1)))
    let L₁ : (Fin mX → R) →ₗ[R] (Fin mY → R) := Fintype.linearCombination R w₁
    let L₂ : (Fin mX → R) →ₗ[R] (Fin mY → R) := Fintype.linearCombination R w₂
    have hL (u : X ⟶ Y) (w : Fin mX → Fin mY → R)
        (hw : ∀ i, πY (w i) = u.hom.left.hom (πX (Pi.single i 1))) (v : Fin mX → R) :
        πY (Fintype.linearCombination R w v) = u.hom.left.hom (πX v) := by
      have hv : v = ∑ i : Fin mX, v i • Pi.single i (1 : R) := by ext; simp [Pi.single_apply]
      rw [Fintype.linearCombination_apply, map_sum]
      conv_rhs => rw [hv]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hw i, ← map_smul, ← map_smul]
    let eK := finSumEquiv R kY mX
    let P : (Fin (kY + mX) → R) →ₗ[R] (Fin mY → R) := (pY.coprod L₁) ∘ₗ eK.symm.toLinearMap
    let Q : (Fin (kY + mX) → R) →ₗ[R] (Fin mY → R) := (qY.coprod L₂) ∘ₗ eK.symm.toLinearMap
    let πZ := LinearMap.coeqProj P Q
    have hπZ := LinearMap.isCoequalizerPresentation_coeqProj P Q
    obtain ⟨qMap, hqMap⟩ := hπY.2.2 πZ <| LinearMap.ext fun v ↦ by
      simpa [P, Q] using LinearMap.congr_fun hπZ.1 (eK (v, 0))
    have hYM : (Y.obj.hom.hom ∘ₗ πY) ∘ₗ P = (Y.obj.hom.hom ∘ₗ πY) ∘ₗ Q := LinearMap.ext fun z ↦ by
      simp only [P, Q, L₁, L₂, LinearMap.comp_apply, LinearMap.coprod_apply, map_add]
      congr 1
      · exact congrArg Y.obj.hom.hom (LinearMap.congr_fun hπY.1 (eK.symm z).1)
      · rw [hL u₁ w₁ hw₁, hL u₂ w₂ hw₂]
        exact (congrArg (fun k : X.obj.left ⟶ of R M ↦ k.hom (πX (eK.symm z).2))
          (Over.w u₁.hom)).trans
          (congrArg (fun k : X.obj.left ⟶ of R M ↦ k.hom (πX (eK.symm z).2)) (Over.w u₂.hom)).symm
    obtain ⟨homZ, hhomZ⟩ := hπZ.2.2 (Y.obj.hom.hom ∘ₗ πY) hYM
    let Z : FPOver R M := ⟨Over.mk (ofHom homZ), kY + mX, mY, P, Q, πZ, hπZ⟩
    have hq_w : homZ ∘ₗ qMap = Y.obj.hom.hom := LinearMap.ext fun y ↦ by
      obtain ⟨v, rfl⟩ := hπY.2.1 y
      exact (congrArg homZ (LinearMap.congr_fun hqMap v)).trans (LinearMap.congr_fun hhomZ v)
    refine ⟨Z, ObjectProperty.homMk (Over.homMk (ofHom qMap) (hom_ext hq_w)), ?_⟩
    ext1; apply Over.OverMorphism.ext; apply hom_ext; apply LinearMap.ext; intro x
    obtain ⟨v, rfl⟩ := hπX.2.1 x
    change qMap (u₁.hom.left.hom (πX v)) = qMap (u₂.hom.left.hom (πX v))
    rw [← hL u₁ w₁ hw₁, ← hL u₂ w₂ hw₂]
    change (qMap ∘ₗ πY) (L₁ v) = (qMap ∘ₗ πY) (L₂ v)
    rw [hqMap]
    simpa [P, Q] using LinearMap.congr_fun hπZ.1 (eK (0, v))

/-- `SemimoduleCat.of R M` is the colimit of `FPOver.proj R M` via `fpOverColimitCocone R M`. -/
noncomputable def fpOverColimitCoconeIsColimit : IsColimit (fpOverColimitCocone R M) := by
  let e1 : Fin 1 → R := fun _ ↦ 1
  let p1 (m : M) : FiniteFreeOver (R := R) M :=
    ⟨1, (LinearMap.proj (R := R) (φ := fun _ : Fin 1 ↦ R) 0).smulRight m⟩
  let app1 (t : Cocone (FPOver.proj R M)) (m : M) : t.pt :=
    ((t.ι.app ((finiteFreeToFPOver R M).obj (p1 m))).hom : (Fin 1 → R) →ₗ[R] t.pt) e1
  have hwFree (t : Cocone (FPOver.proj R M)) {P Q : FiniteFreeOver (R := R) M} (u : P ⟶ Q)
      (v : Fin P.rank → R) :
      ((t.ι.app ((finiteFreeToFPOver R M).obj Q)).hom : (Fin Q.rank → R) →ₗ[R] t.pt) (u.map v) =
        ((t.ι.app ((finiteFreeToFPOver R M).obj P)).hom : (Fin P.rank → R) →ₗ[R] t.pt) v :=
    LinearMap.congr_fun (congrArg Hom.hom (t.w ((finiteFreeToFPOver R M).map u))) v
  refine
    { desc := fun t ↦ ofHom
        { toFun := app1 t
          map_add' := fun m₁ m₂ ↦ by
            let β : (Fin 2 → R) →ₗ[R] M :=
              (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 0).smulRight m₁ +
                (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 1).smulRight m₂
            let i₁ : p1 m₁ ⟶ ⟨2, β⟩ :=
              ⟨singleFreeMap ![1, 0], LinearMap.ext fun r ↦ by simp [p1, singleFreeMap, β]⟩
            let i₂ : p1 m₂ ⟶ ⟨2, β⟩ :=
              ⟨singleFreeMap ![0, 1], LinearMap.ext fun r ↦ by simp [p1, singleFreeMap, β]⟩
            let i₁₂ : p1 (m₁ + m₂) ⟶ ⟨2, β⟩ :=
              ⟨singleFreeMap ![1, 1], LinearMap.ext fun r ↦ by
                simp [p1, singleFreeMap, β, smul_add]⟩
            let fβ : (Fin 2 → R) →ₗ[R] t.pt := (t.ι.app ((finiteFreeToFPOver R M).obj ⟨2, β⟩)).hom
            have h₁ : fβ ![1, 0] = app1 t m₁ := by
              have h := hwFree t i₁ e1
              have hi : i₁.map e1 = ![1, 0] := by simp [i₁, singleFreeMap, e1]
              exact hi ▸ h
            have h₂ : fβ ![0, 1] = app1 t m₂ := by
              have h := hwFree t i₂ e1
              have hi : i₂.map e1 = ![0, 1] := by simp [i₂, singleFreeMap, e1]
              exact hi ▸ h
            have h₁₂ : fβ ![1, 1] = app1 t (m₁ + m₂) := by
              have h := hwFree t i₁₂ e1
              have hi : i₁₂.map e1 = ![1, 1] := by simp [i₁₂, singleFreeMap, e1]
              exact hi ▸ h
            have hsum : (![(1 : R), 1] : Fin 2 → R) = ![1, 0] + ![0, 1] := by
              ext i; fin_cases i <;> simp
            rw [← h₁₂, hsum, map_add, h₁, h₂]
          map_smul' := fun c m ↦ by
            let u : p1 (c • m) ⟶ p1 m :=
              ⟨c • LinearMap.id, LinearMap.ext fun r ↦ by
                simp only [p1, LinearMap.comp_apply, LinearMap.smulRight_apply,
                  LinearMap.proj_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
                  smul_eq_mul]
                rw [mul_comm, mul_smul]⟩
            let fm : (Fin 1 → R) →ₗ[R] t.pt := (t.ι.app ((finiteFreeToFPOver R M).obj (p1 m))).hom
            have hu : fm (c • e1) = app1 t (c • m) := hwFree t u e1
            rw [map_smul] at hu
            exact hu.symm }
      fac := fun t X ↦ hom_ext <| LinearMap.ext fun x ↦ by
        let mor : (finiteFreeToFPOver R M).obj (p1 (X.obj.hom.hom x)) ⟶ X :=
          ObjectProperty.homMk (Over.homMk (ofHom (singleFreeMap x))
            (hom_ext <| LinearMap.ext fun r ↦ by
              change X.obj.hom.hom (r 0 • x) = r 0 • X.obj.hom.hom x
              exact map_smul X.obj.hom.hom (r 0) x))
        have hmor : (t.ι.app X).hom ((singleFreeMap x) e1) = app1 t (X.obj.hom.hom x) :=
          LinearMap.congr_fun (congrArg Hom.hom (t.w mor)) e1
        have hx : (singleFreeMap x) e1 = x := one_smul R x
        exact (hx ▸ hmor).symm
      uniq := fun t m hm ↦ hom_ext <| LinearMap.ext fun y ↦ by
        have hy : m.hom ((p1 y).hom e1) = app1 t y :=
          LinearMap.congr_fun (congrArg Hom.hom
            (hm ((finiteFreeToFPOver R M).obj (p1 y)))) e1
        have hy0 : (p1 y).hom e1 = y := one_smul R y
        change m.hom y = app1 t y
        rw [← hy, hy0] }

end FPOver

end SemimoduleCat

namespace Module

section LazardTheorem

variable {R : Type u} [CommSemiring R]

private abbrev FiniteFreeOverSmall (M : Type v) [AddCommMonoid M] [Module R M] :=
  AsSmall.{max u v} (SemimoduleCat.FiniteFreeOver (R := R) M)

private def finiteFreeOverDiagram {M : Type v} [AddCommMonoid M] [Module R M] :
    FiniteFreeOverSmall (R := R) M ⥤ SemimoduleCat.{max u v} R where
  obj P := SemimoduleCat.of R (ULift.{v} (Fin (AsSmall.down.obj P).rank → R))
  map u := SemimoduleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
    (AsSmall.down.map u).map ∘ₗ ULift.moduleEquiv.toLinearMap)
  map_id _ := SemimoduleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  map_comp _ _ := SemimoduleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

private theorem isFiltered_finiteFreeOver_of_rectifiable {M : Type v} [AddCommMonoid M] [Module R M]
    (hrect : ∀ ⦃m : ℕ⦄ (r s : Fin m → R) (x : Fin m → M),
      ∑ i, r i • x i = ∑ i, s i • x i → IsRectifiableRelation r s x) :
    IsFiltered (FiniteFreeOverSmall (R := R) M) := by
  have : Nonempty (FiniteFreeOverSmall (R := R) M) := ⟨AsSmall.up.obj ⟨0, 0⟩⟩
  suffices IsFilteredOrEmpty (FiniteFreeOverSmall (R := R) M) from IsFiltered.mk
  refine ⟨fun ⟨P₁⟩ ⟨P₂⟩ ↦ ?_, fun ⟨P⟩ ⟨Q⟩ ⟨u₁⟩ ⟨u₂⟩ ↦ ?_⟩
  · let e := SemimoduleCat.finSumEquiv R P₁.rank P₂.rank
    let S : SemimoduleCat.FiniteFreeOver M :=
      ⟨P₁.rank + P₂.rank, (P₁.hom.coprod P₂.hom) ∘ₗ e.symm.toLinearMap⟩
    exact ⟨⟨S⟩, ⟨⟨e.toLinearMap ∘ₗ LinearMap.inl R _ _, LinearMap.ext fun _ ↦ by simp [S]⟩⟩,
      ⟨⟨e.toLinearMap ∘ₗ LinearMap.inr R _ _, LinearMap.ext fun _ ↦ by simp [S]⟩⟩, trivial⟩
  · obtain ⟨n, α, γ, hγ, hα⟩ := exists_factorization_of_comp_eq hrect u₁.map u₂.map Q.hom
      (u₁.w.trans u₂.w.symm)
    exact ⟨⟨⟨n, γ⟩⟩, ⟨⟨α, hγ⟩⟩, congrArg ULift.up (SemimoduleCat.FiniteFreeOver.Hom.ext hα)⟩

private noncomputable def finiteFreeOverCocone {M : Type v} [AddCommMonoid M] [Module R M] :
    Cocone (finiteFreeOverDiagram (R := R) (M := M)) where
  pt := SemimoduleCat.of R (ULift.{u} M)
  ι :=
    { app := fun P ↦ SemimoduleCat.ofHom
        (ULift.moduleEquiv.symm.toLinearMap ∘ₗ (AsSmall.down.obj P).hom ∘ₗ
          ULift.moduleEquiv.toLinearMap)
      naturality := fun _ _ u ↦ SemimoduleCat.hom_ext <| LinearMap.ext fun v ↦
        congrArg ULift.up (LinearMap.congr_fun (AsSmall.down.map u).w (ULift.down v)) }

private noncomputable def finiteFreeOverCoconeIsColimit {M : Type v} [AddCommMonoid M] [Module R M]
    (hrect : ∀ ⦃m : ℕ⦄ (r s : Fin m → R) (x : Fin m → M),
      ∑ i, r i • x i = ∑ i, s i • x i → IsRectifiableRelation r s x) :
    IsColimit (finiteFreeOverCocone (R := R) (M := M)) := by
  have : IsFiltered (FiniteFreeOverSmall (R := R) M) :=
    isFiltered_finiteFreeOver_of_rectifiable hrect
  let D := finiteFreeOverDiagram (R := R) (M := M)
  let c₀ := SemimoduleCat.FilteredColimits.filteredColimitCocone.{u, max u v, max u v} D
  let hc₀ := SemimoduleCat.FilteredColimits.filteredColimitCoconeIsColimit.{u, max u v, max u v} D
  let φ : c₀.pt ⟶ (finiteFreeOverCocone (R := R) (M := M)).pt :=
    hc₀.desc (finiteFreeOverCocone (R := R) (M := M))
  have hbij : Function.Bijective φ.hom := by
    constructor
    · intro z₁ z₂ hz
      obtain ⟨j₁, x₁, rfl⟩ := SemimoduleCat.FilteredColimits.isColimit_filtered_surjective D hc₀ z₁
      obtain ⟨j₂, x₂, rfl⟩ := SemimoduleCat.FilteredColimits.isColimit_filtered_surjective D hc₀ z₂
      let j₀ := CategoryTheory.IsFiltered.max j₁ j₂
      let y₁ : ULift.{v} (Fin (AsSmall.down.obj j₀).rank → R) :=
        (D.map (IsFiltered.leftToMax j₁ j₂)).hom x₁
      let y₂ : ULift.{v} (Fin (AsSmall.down.obj j₀).rank → R) :=
        (D.map (IsFiltered.rightToMax j₁ j₂)).hom x₂
      have hy₁ : (c₀.ι.app j₀).hom y₁ = (c₀.ι.app j₁).hom x₁ :=
        congrArg (fun k : _ ⟶ c₀.pt ↦ k.hom x₁) (c₀.w (IsFiltered.leftToMax j₁ j₂))
      have hy₂ : (c₀.ι.app j₀).hom y₂ = (c₀.ι.app j₂).hom x₂ :=
        congrArg (fun k : _ ⟶ c₀.pt ↦ k.hom x₂) (c₀.w (IsFiltered.rightToMax j₁ j₂))
      rw [← hy₁, ← hy₂] at hz ⊢
      have hfac := congrArg SemimoduleCat.Hom.hom
        (hc₀.fac (finiteFreeOverCocone (R := R) (M := M)) j₀)
      have heqM : (AsSmall.down.obj j₀).hom y₁.down = (AsSmall.down.obj j₀).hom y₂.down :=
        ULift.up.inj <| (LinearMap.congr_fun hfac y₁).symm.trans (hz.trans
          (LinearMap.congr_fun hfac y₂))
      obtain ⟨n, α, γ, hγ, hα⟩ := exists_factorization_of_comp_eq hrect
        (singleFreeMap y₁.down) (singleFreeMap y₂.down) (AsSmall.down.obj j₀).hom
        (LinearMap.ext fun r ↦ by simp [singleFreeMap, heqM])
      refine (SemimoduleCat.FilteredColimits.isColimit_filtered_eq_iff D hc₀ y₁ y₂).mpr
        ⟨AsSmall.up.obj ⟨n, γ⟩, AsSmall.up.map ⟨α, hγ⟩, congrArg ULift.up ?_⟩
      change α y₁.down = α y₂.down
      simpa [singleFreeMap] using LinearMap.congr_fun hα (fun _ ↦ 1)
    · intro zm
      let m : M := ULift.down zm
      let P : FiniteFreeOverSmall (R := R) M := AsSmall.up.obj ⟨1, singleFreeMap m⟩
      refine ⟨(c₀.ι.app P).hom (ULift.up fun _ ↦ 1), ?_⟩
      have hfac := LinearMap.congr_fun
        (congrArg SemimoduleCat.Hom.hom (hc₀.fac (finiteFreeOverCocone (R := R) (M := M)) P))
        (ULift.up fun _ ↦ 1)
      exact hfac.trans (by change ULift.up ((1 : R) • m) = zm; rw [one_smul]; rfl)
  have : IsIso φ := (SemimoduleCat.isIso_iff_bijective φ).mpr hbij
  exact IsColimit.ofIsoColimit hc₀ (Cocone.ext (asIso φ) fun j ↦ hc₀.fac _ j)

private theorem eqLocusMap_bijective_of_rectifiable {M : Type v} [AddCommMonoid M] [Module R M]
    (hrect : ∀ ⦃m : ℕ⦄ (r s : Fin m → R) (x : Fin m → M),
      ∑ i, r i • x i = ∑ i, s i • x i → IsRectifiableRelation r s x)
    {N₁ : Type w₁} {N₂ : Type w₂} [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] (f g : N₁ →ₗ[R] N₂) :
    Function.Bijective (TensorProduct.eqLocusMap M f g) := by
  have : IsFiltered (FiniteFreeOverSmall (R := R) M) :=
    isFiltered_finiteFreeOver_of_rectifiable hrect
  have hbij : Function.Bijective (TensorProduct.eqLocusMap (ULift.{u} M) f g) :=
    eqLocusMap_bijective_of_isColimit.{u, max u v, max u v}
      (finiteFreeOverDiagram (R := R) (M := M)) (finiteFreeOverCoconeIsColimit hrect)
      (fun j _ _ _ _ _ _ f' g' ↦
        eqLocusMap_congr_left (ULift.moduleEquiv (R := R)
          (M := Fin (AsSmall.down.obj j).rank → R)) f' g' (eqLocusMap_bijective_of_free _ f' g'))
      f g
  exact eqLocusMap_congr_left (ULift.moduleEquiv (R := R) (M := M)).symm f g hbij

/-- Universe-polymorphic characterization of limit-flatness by rectifiability of all linear
relations. -/
theorem isLimitFlat_iff_rectifiable {M : Type v} [AddCommMonoid M] [Module R M] :
    IsLimitFlat R M ↔ ∀ ⦃m : ℕ⦄ (r s : Fin m → R) (x : Fin m → M),
      ∑ i, r i • x i = ∑ i, s i • x i → IsRectifiableRelation r s x :=
  ⟨fun _ _ _ _ _ hx ↦ IsLimitFlat.isRectifiableRelation hx,
    fun hrect ↦ ⟨fun _ _ _ _ _ _ f g ↦ eqLocusMap_bijective_of_rectifiable hrect f g⟩⟩

/-- Limit-flatness of `M` implies bijectivity of `TensorProduct.eqLocusMap M f g` for semimodules
`N₁, N₂` in *arbitrary* universes `w₁, w₂`. -/
theorem IsLimitFlat.eqLocusMap_bijective (M : Type v) [AddCommMonoid M] [Module R M]
    [IsLimitFlat R M] {N₁ : Type w₁} {N₂ : Type w₂} [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] (f g : N₁ →ₗ[R] N₂) :
    Function.Bijective (TensorProduct.eqLocusMap M f g) :=
  eqLocusMap_bijective_of_rectifiable (fun _ _ _ _ hx ↦ IsLimitFlat.isRectifiableRelation hx) f g

/-- **Lazard's theorem for commutative semirings**: for an `R`-semimodule `M : Type u`, the
following five conditions are equivalent:
1. Every `R`-linear map `N →ₗ[R] M` from a finitely presented `R`-semimodule `N` factors through a
   finite free `R`-semimodule `Fin n → R`;
2. The canonical embedding `finiteFreeToFPOver R M : FiniteFreeOver M ⥤ FPOver R M` is final
   (and `FiniteFreeOver M` is filtered);
3. `SemimoduleCat.of R M` is isomorphic to a small filtered colimit of free `R`-semimodules in
   `SemimoduleCat.{u} R`;
4. `M` is limit-flat (`Module.IsLimitFlat R M`);
5. Every linear relation in `M` is rectifiable. -/
theorem isLimitFlat_tfae (M : Type u) [AddCommMonoid M] [Module R M] :
    List.TFAE [
      ∀ ⦃N : Type u⦄ [AddCommMonoid N] [Module R N] {k m : ℕ}
        (p q : (Fin k → R) →ₗ[R] (Fin m → R)) (π : (Fin m → R) →ₗ[R] N),
        LinearMap.IsCoequalizerPresentation p q π → ∀ φ : N →ₗ[R] M,
          ∃ (n : ℕ) (α : N →ₗ[R] (Fin n → R)) (β : (Fin n → R) →ₗ[R] M), β ∘ₗ α = φ,
      ∃ (_ : IsFiltered (SemimoduleCat.FiniteFreeOver (R := R) M)),
        Functor.Final (SemimoduleCat.finiteFreeToFPOver R M),
      ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
        (D : J ⥤ SemimoduleCat.{u} R) (_ : HasColimit D),
        (∀ j : J, Module.Free R (D.obj j)) ∧
          Nonempty (SemimoduleCat.of R M ≅ colimit D),
      IsLimitFlat R M,
      ∀ ⦃m : ℕ⦄ (r s : Fin m → R) (x : Fin m → M),
        ∑ i, r i • x i = ∑ i, s i • x i → IsRectifiableRelation r s x] := by
  tfae_have 1 → 2
  | h1 => by
    have hdom (X : SemimoduleCat.FPOver R M) :
        ∃ P : SemimoduleCat.FiniteFreeOver (R := R) M,
          Nonempty (X ⟶ (SemimoduleCat.finiteFreeToFPOver R M).obj P) := by
      obtain ⟨k, m, p, q, π, hπ⟩ := X.property
      obtain ⟨n, α, β, hβ⟩ := h1 p q π hπ X.obj.hom.hom
      exact ⟨⟨n, β⟩, ⟨ObjectProperty.homMk (Over.homMk (SemimoduleCat.ofHom α)
        (SemimoduleCat.hom_ext hβ))⟩⟩
    have hcoeq : ∀ {X : SemimoduleCat.FPOver R M} {P : SemimoduleCat.FiniteFreeOver (R := R) M}
        (s₁ s₂ : X ⟶ (SemimoduleCat.finiteFreeToFPOver R M).obj P),
        ∃ (Q : SemimoduleCat.FiniteFreeOver (R := R) M) (t : P ⟶ Q),
          s₁ ≫ (SemimoduleCat.finiteFreeToFPOver R M).map t =
            s₂ ≫ (SemimoduleCat.finiteFreeToFPOver R M).map t := fun {X P} s₁ s₂ ↦ by
      let Z := CategoryTheory.IsFiltered.coeq s₁ s₂
      let hZ := CategoryTheory.IsFiltered.coeqHom s₁ s₂
      obtain ⟨Q, ⟨u⟩⟩ := hdom Z
      refine ⟨Q, ⟨u.hom.left.hom ∘ₗ hZ.hom.left.hom, ?_⟩, ?_⟩
      · have hw₁ := congrArg SemimoduleCat.Hom.hom (Over.w u.hom)
        have hw₂ := congrArg SemimoduleCat.Hom.hom (Over.w hZ.hom)
        exact (LinearMap.comp_assoc _ _ _).symm.trans ((congrArg (· ∘ₗ _) hw₁).trans hw₂)
      · ext1; apply Over.OverMorphism.ext; apply SemimoduleCat.hom_ext
        exact congrArg (fun k : X ⟶ Z ↦ u.hom.left.hom ∘ₗ k.hom.left.hom)
          (CategoryTheory.IsFiltered.coeq_condition s₁ s₂)
    have hfilt : IsFiltered (SemimoduleCat.FiniteFreeOver (R := R) M) := by
      have : Nonempty (SemimoduleCat.FiniteFreeOver (R := R) M) := ⟨⟨0, 0⟩⟩
      suffices IsFilteredOrEmpty (SemimoduleCat.FiniteFreeOver (R := R) M) from IsFiltered.mk
      refine ⟨fun P₁ P₂ ↦ ?_, fun P Q u₁ u₂ ↦ ?_⟩
      · let e := SemimoduleCat.finSumEquiv R P₁.rank P₂.rank
        let S : SemimoduleCat.FiniteFreeOver M :=
          ⟨P₁.rank + P₂.rank, (P₁.hom.coprod P₂.hom) ∘ₗ e.symm.toLinearMap⟩
        exact ⟨S, ⟨e.toLinearMap ∘ₗ LinearMap.inl R _ _, LinearMap.ext fun _ ↦ by simp [S]⟩,
          ⟨e.toLinearMap ∘ₗ LinearMap.inr R _ _, LinearMap.ext fun _ ↦ by simp [S]⟩, trivial⟩
      · obtain ⟨Q', t, ht⟩ := hcoeq ((SemimoduleCat.finiteFreeToFPOver R M).map u₁)
          ((SemimoduleCat.finiteFreeToFPOver R M).map u₂)
        exact ⟨Q', t, SemimoduleCat.FiniteFreeOver.Hom.ext <|
          congrArg (fun k : (SemimoduleCat.finiteFreeToFPOver R M).obj P ⟶
            (SemimoduleCat.finiteFreeToFPOver R M).obj Q' ↦ k.hom.left.hom) ht⟩
    exact ⟨hfilt, Functor.final_of_exists_of_isFiltered _ hdom hcoeq⟩
  tfae_have 2 → 3
  | ⟨hfilt, hfinal⟩ => by
    let D : SemimoduleCat.FiniteFreeOver (R := R) M ⥤ SemimoduleCat.{u} R :=
      SemimoduleCat.finiteFreeToFPOver R M ⋙ SemimoduleCat.FPOver.proj R M
    let hcW : IsColimit ((SemimoduleCat.fpOverColimitCocone R M).whisker
        (SemimoduleCat.finiteFreeToFPOver R M)) :=
      (Functor.Final.isColimitWhiskerEquiv (SemimoduleCat.finiteFreeToFPOver R M)
        (SemimoduleCat.fpOverColimitCocone R M)).symm
        (SemimoduleCat.fpOverColimitCoconeIsColimit R M)
    exact ⟨SemimoduleCat.FiniteFreeOver (R := R) M, inferInstance, hfilt, D, inferInstance,
      fun P ↦ inferInstanceAs (Module.Free R (Fin P.rank → R)),
      ⟨hcW.coconePointUniqueUpToIso (colimit.isColimit D)⟩⟩
  tfae_have 3 → 4
  | ⟨J, _, _, D, _, hfree, ⟨iso⟩⟩ => ⟨fun N₁ N₂ _ _ _ _ f g ↦ by
    have hcolim := eqLocusMap_bijective_of_isColimit.{u, u, u} D (colimit.isColimit D)
      (fun j _ _ _ _ _ _ f' g' ↦
        have := hfree j
        eqLocusMap_bijective_of_free (D.obj j) f' g') f g
    exact eqLocusMap_congr_left iso.toLinearEquivₛ f g hcolim⟩
  tfae_have 4 → 5
  | h4 => fun _ _ _ _ hx ↦ @IsLimitFlat.isRectifiableRelation R _ M _ _ h4 _ _ _ _ hx
  tfae_have 5 → 1
  | h5 => fun N _ _ k m p q π hπ φ ↦ by
    obtain ⟨n, α, β, hβ, hα⟩ := exists_factorization_of_comp_eq h5 p q (φ ∘ₗ π)
      (by rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hπ.1])
    obtain ⟨αbar, hαbar, -⟩ := hπ.existsUnique_comp_eq α hα
    refine ⟨n, αbar, β, LinearMap.ext fun y ↦ ?_⟩
    obtain ⟨v, rfl⟩ := hπ.2.1 y
    exact (congrArg β (LinearMap.congr_fun hαbar v)).trans (LinearMap.congr_fun hβ v)
  tfae_finish

/-- **Matrix equational criterion for flatness** over a commutative semiring: `M` is limit-flat if
and only if whenever `r, s : Matrix Unit (Fin m) R` and `x : Fin m → M` satisfy
`∑ i, r () i • x i = ∑ i, s () i • x i`, there exist `n : ℕ`, `a : Matrix (Fin m) (Fin n) R`, and
`y : Fin n → M` such that `x i = ∑ j, a i j • y j` for all `i` and `r * a = s * a`. -/
theorem isLimitFlat_iff_matrix_eq {M : Type v} [AddCommMonoid M] [Module R M] :
    IsLimitFlat R M ↔ ∀ ⦃m : ℕ⦄ (r s : Matrix Unit (Fin m) R) (x : Fin m → M),
      ∑ i, r () i • x i = ∑ i, s () i • x i →
        ∃ (n : ℕ) (a : Matrix (Fin m) (Fin n) R) (y : Fin n → M),
          (∀ i, x i = ∑ j, a i j • y j) ∧ r * a = s * a := by
  rw [isLimitFlat_iff_rectifiable]
  exact ⟨fun h _ r s x hx ↦ let ⟨n, a, y, hxy, ha⟩ := h (r ()) (s ()) x hx
    ⟨n, a, y, hxy, Matrix.ext fun ⟨⟩ j ↦ ha j⟩,
    fun h _ r s x hx ↦ let ⟨n, a, y, hxy, ha⟩ := h (fun _ ↦ r) (fun _ ↦ s) x hx
    ⟨n, a, y, hxy, fun j ↦ congrArg (· () j) ha⟩⟩

end LazardTheorem

section Ring

/-- Over a commutative ring, limit-flatness (`Module.IsLimitFlat`) agrees with Mathlib's
mono-flatness (`Module.Flat`). -/
theorem isLimitFlat_iff_flat {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] :
    IsLimitFlat R M ↔ Module.Flat R M := by
  rw [isLimitFlat_iff_rectifiable, Module.Flat.iff_forall_isTrivialRelation]
  refine ⟨fun h l f x hfx ↦ ?_, fun h m r s x hrs ↦ ?_⟩
  · obtain ⟨k, a, y, hx, ha⟩ := h f 0 x (by simpa using hfx)
    exact ⟨k, a, y, hx, fun j ↦ by simpa using ha j⟩
  · have hsub : ∑ i, (r i - s i) • x i = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hrs, sub_self]
    obtain ⟨k, a, y, hx, ha⟩ := h hsub
    exact ⟨k, a, y, hx,
      fun j ↦ sub_eq_zero.mp (by simpa [sub_mul, Finset.sum_sub_distrib] using ha j)⟩

end Ring

section Witnesses

/-- Positive non-ring witness: `ℕ` over `ℕ` is nontrivial and limit-flat. -/
theorem isLimitFlat_nat_witness : Nontrivial ℕ ∧ IsLimitFlat ℕ ℕ :=
  ⟨inferInstance, inferInstance⟩

/-- Negative witness: `ZMod 2` is nontrivial and not limit-flat over `ℤ`. -/
theorem not_isLimitFlat_zmod_two : Nontrivial (ZMod 2) ∧ ¬ IsLimitFlat ℤ (ZMod 2) := by
  refine ⟨inferInstance, fun hFlat ↦ ?_⟩
  have hrs : ∑ i : Fin 1, (![(2 : ℤ)] i) • (![(1 : ZMod 2)] i) =
      ∑ i : Fin 1, (![(0 : ℤ)] i) • (![(1 : ZMod 2)] i) := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero,
      zero_smul]
    rfl
  obtain ⟨n, a, y, hy, ha⟩ := @IsLimitFlat.isRectifiableRelation ℤ _ (ZMod 2) _ _ hFlat _ _ _ _ hrs
  have ha0 (j : Fin n) : a 0 j = 0 := by
    have := ha j
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero,
      zero_mul] at this
    omega
  have h1 : (1 : ZMod 2) = 0 := by
    calc
      (1 : ZMod 2) = ![(1 : ZMod 2)] 0 := rfl
      _ = ∑ j, a 0 j • y j := hy 0
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [ha0 j, zero_smul]
  exact one_ne_zero h1

end Witnesses

end Module
