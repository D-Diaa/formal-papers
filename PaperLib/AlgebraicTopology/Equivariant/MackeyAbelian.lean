/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Equivariant.MackeyOperations
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Abelian and Derived Category Structure on Dress–Green Mackey Functors

Under standard Lean axioms, this module equips the category of Dress–Green Mackey functors
`AlgebraicTopology.MackeyFunctor R G` over any ring `R` and finite group `G` with scoped
preadditive, finite-product, kernel, cokernel, normal-mono, normal-epi, abelian, and standard
derived category structures computed subgroup-wise in `R`-modules.

## Main definitions

- `PaperLib.AlgebraicTopology.Equivariant.kerMackey`
- `PaperLib.AlgebraicTopology.Equivariant.kerMackeyι`
- `PaperLib.AlgebraicTopology.Equivariant.isLimitKerMackey`
- `PaperLib.AlgebraicTopology.Equivariant.cokerMackey`
- `PaperLib.AlgebraicTopology.Equivariant.cokerMackeyπ`
- `PaperLib.AlgebraicTopology.Equivariant.isColimitCokerMackey`
- `PaperLib.AlgebraicTopology.Equivariant.instPreadditiveMackeyFunctor`
- `PaperLib.AlgebraicTopology.Equivariant.instHasZeroObjectMackeyFunctor`
- `PaperLib.AlgebraicTopology.Equivariant.instHasFiniteProductsMackeyFunctor`
- `PaperLib.AlgebraicTopology.Equivariant.instHasKernelsMackeyFunctor`
- `PaperLib.AlgebraicTopology.Equivariant.instHasCokernelsMackeyFunctor`
- `PaperLib.AlgebraicTopology.Equivariant.instIsNormalMonoCategoryMackeyFunctor`
- `PaperLib.AlgebraicTopology.Equivariant.instIsNormalEpiCategoryMackeyFunctor`
- `PaperLib.AlgebraicTopology.Equivariant.instAbelianMackeyFunctor`
- `PaperLib.AlgebraicTopology.Equivariant.instHasDerivedCategoryMackeyFunctor`

## References

- A. W. M. Dress (1973), *Contributions to the theory of induced representations*,
  Lecture Notes in Math. 342, Springer-Verlag, 1973, 183–240, doi:10.1007/bfb0073727.
- J. Thévenaz and P. Webb (1995), *The structure of Mackey functors*,
  Trans. Amer. Math. Soc. 347 (1995), 1865–1961, doi:10.1090/S0002-9947-1995-1261590-5.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicTopology (MackeyFunctor)

namespace PaperLib.AlgebraicTopology.Equivariant

universe v u w

section MackeyAbelian

variable {R : Type v} [Ring R] {G : Type u} [Group G] [Finite G]

/-- Scoped preadditive category structure on `MackeyFunctor R G` over a ring `R`. -/
scoped instance instPreadditiveMackeyFunctor : Preadditive (MackeyFunctor.{v, u, w} R G) where
  homGroup M N :=
    let _ : ∀ H, AddCommGroup (N.obj H) := fun H ↦ MackeyFunctor.instAddCommGroupObj N H
    let _ : Neg (MackeyFunctor.Hom M N) := ⟨fun η ↦
      { app := fun H ↦ -η.app H
        naturality_res := fun h ↦ by ext x; simp [← DFunLike.congr_fun (η.naturality_res h) x]
        naturality_tr := fun h ↦ by ext x; simp [← DFunLike.congr_fun (η.naturality_tr h) x]
        naturality_conj := fun g h ↦ by
          ext x; simp [← DFunLike.congr_fun (η.naturality_conj g h) x] }⟩
    let _ : Sub (MackeyFunctor.Hom M N) := ⟨fun η θ ↦ η + -θ⟩
    let _ : SMul ℤ (MackeyFunctor.Hom M N) := ⟨fun z η ↦
      { app := fun H ↦ z • η.app H
        naturality_res := fun h ↦ by
          ext x; simpa using congrArg (z • ·) (DFunLike.congr_fun (η.naturality_res h) x)
        naturality_tr := fun h ↦ by
          ext x; simpa using congrArg (z • ·) (DFunLike.congr_fun (η.naturality_tr h) x)
        naturality_conj := fun g h ↦ by
          ext x; simpa using congrArg (z • ·) (DFunLike.congr_fun (η.naturality_conj g h) x) }⟩
    Function.Injective.addCommGroup (M₁ := MackeyFunctor.Hom M N)
      (M₂ := ∀ H : Subgroup G, M.obj H →ₗ[R] N.obj H)
      MackeyFunctor.Hom.app (fun _ _ h ↦ MackeyFunctor.Hom.ext h)
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ funext fun _ ↦ (sub_eq_add_neg _ _).symm)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  add_comp _ _ _ _ _ _ := MackeyFunctor.Hom.ext (funext fun _ ↦ LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := MackeyFunctor.Hom.ext (funext fun _ ↦ LinearMap.add_comp _ _ _)

@[simp] private lemma mackey_zero_app {M N : MackeyFunctor.{v, u, w} R G} (H : Subgroup G) :
    ((0 : M ⟶ N) : MackeyFunctor.Hom M N).app H = 0 := rfl

/-- Scoped zero object in `MackeyFunctor R G`, realized by `MackeyFunctor.const R G PUnit`. -/
scoped instance instHasZeroObjectMackeyFunctor : HasZeroObject (MackeyFunctor.{v, u, w} R G) := by
  refine IsZero.hasZeroObject (X := MackeyFunctor.const R G PUnit.{w + 1}) ?_
  rw [IsZero.iff_id_eq_zero]
  exact MackeyFunctor.Hom.ext (funext fun _ ↦ LinearMap.ext fun _ ↦ rfl)

/-- Pointwise finite product of a `Fin n`-indexed family of Mackey functors. -/
private def mackeyFinProd {n : ℕ} (F : Discrete (Fin n) ⥤ MackeyFunctor.{v, u, w} R G) :
    MackeyFunctor.{v, u, w} R G where
  obj H := ∀ i : Fin n, (F.obj ⟨i⟩).obj H
  res h :=
    { toFun := fun x i ↦ (F.obj ⟨i⟩).res h (x i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  tr h :=
    { toFun := fun x i ↦ (F.obj ⟨i⟩).tr h (x i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  conj g h :=
    { toFun := fun x i ↦ (F.obj ⟨i⟩).conj g h (x i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  res_refl H := LinearMap.ext fun x ↦ funext fun i ↦ (F.obj ⟨i⟩).res_refl_apply H (x i)
  res_comp h₁ h₂ := LinearMap.ext fun x ↦ funext fun i ↦ (F.obj ⟨i⟩).res_comp_apply h₁ h₂ (x i)
  tr_refl H := LinearMap.ext fun x ↦ funext fun i ↦ (F.obj ⟨i⟩).tr_refl_apply H (x i)
  tr_comp h₁ h₂ := LinearMap.ext fun x ↦ funext fun i ↦ (F.obj ⟨i⟩).tr_comp_apply h₁ h₂ (x i)
  conj_one H h := LinearMap.ext fun x ↦ funext fun i ↦ (F.obj ⟨i⟩).conj_one_apply H h (x i)
  conj_mul g₁ g₂ h₁ h₂ h := LinearMap.ext fun x ↦ funext fun i ↦
    DFunLike.congr_fun ((F.obj ⟨i⟩).conj_mul g₁ g₂ h₁ h₂ h) (x i)
  conj_mem hh h := LinearMap.ext fun x ↦ funext fun i ↦
    DFunLike.congr_fun ((F.obj ⟨i⟩).conj_mem hh h) (x i)
  conj_res g hKH hK hH hK'H' := LinearMap.ext fun x ↦ funext fun i ↦
    DFunLike.congr_fun ((F.obj ⟨i⟩).conj_res g hKH hK hH hK'H') (x i)
  conj_tr g hKH hK hH hK'H' := LinearMap.ext fun x ↦ funext fun i ↦
    DFunLike.congr_fun ((F.obj ⟨i⟩).conj_tr g hKH hK hH hK'H') (x i)
  mackey {H K L} hHL hKL := LinearMap.ext fun x ↦ funext fun i ↦ by classical
    let _ := Fintype.ofFinite
      (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L))
    have hm := DFunLike.congr_fun ((F.obj ⟨i⟩).mackey hHL hKL) (x i)
    rw [finsum_eq_sum_of_fintype] at hm ⊢
    simpa only [LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.coe_mk,
      AddHom.coe_mk] using hm

/-- Scoped finite products in `MackeyFunctor R G`. -/
scoped instance instHasFiniteProductsMackeyFunctor :
    HasFiniteProducts (MackeyFunctor.{v, u, w} R G) where
  out _ := ⟨fun F ↦ ⟨⟨
    { pt := mackeyFinProd F
      π := Discrete.natTrans fun i ↦
        ⟨fun _ ↦ LinearMap.proj i.as, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩ },
    { lift := fun s ↦
        { app := fun H ↦ LinearMap.pi fun i ↦ (s.π.app ⟨i⟩).app H
          naturality_res := fun h ↦ LinearMap.ext fun x ↦ funext fun i ↦
            DFunLike.congr_fun ((s.π.app ⟨i⟩).naturality_res h) x
          naturality_tr := fun h ↦ LinearMap.ext fun x ↦ funext fun i ↦
            DFunLike.congr_fun ((s.π.app ⟨i⟩).naturality_tr h) x
          naturality_conj := fun g h ↦ LinearMap.ext fun x ↦ funext fun i ↦
            DFunLike.congr_fun ((s.π.app ⟨i⟩).naturality_conj g h) x }
      fac := fun _ ⟨_⟩ ↦ MackeyFunctor.Hom.ext (funext fun _ ↦ rfl)
      uniq := fun s _ hm ↦ MackeyFunctor.Hom.ext (funext fun H ↦ LinearMap.ext fun x ↦
        funext fun i ↦ DFunLike.congr_fun (congrArg (fun η : s.pt ⟶ F.obj ⟨i⟩ ↦ η.app H)
          (hm ⟨i⟩)) x) }⟩⟩⟩

/-- Pointwise kernel Mackey functor `ker(f)` of a morphism `f : M ⟶ N`. -/
def kerMackey {M N : MackeyFunctor.{v, u, w} R G} (f : M ⟶ N) :
    MackeyFunctor.{v, u, w} R G where
  obj H := LinearMap.ker (f.app H)
  res h :=
    { toFun := fun x ↦ ⟨M.res h x.1, by
        have := DFunLike.congr_fun (f.naturality_res h) x.1
        simp only [LinearMap.comp_apply] at this
        rw [LinearMap.mem_ker, this, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  tr h :=
    { toFun := fun x ↦ ⟨M.tr h x.1, by
        have := DFunLike.congr_fun (f.naturality_tr h) x.1
        simp only [LinearMap.comp_apply] at this
        rw [LinearMap.mem_ker, this, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  conj g h :=
    { toFun := fun x ↦ ⟨M.conj g h x.1, by
        have := DFunLike.congr_fun (f.naturality_conj g h) x.1
        simp only [LinearMap.comp_apply] at this
        rw [LinearMap.mem_ker, this, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  res_refl H := LinearMap.ext fun x ↦ Subtype.ext (M.res_refl_apply H x.1)
  res_comp h₁ h₂ := LinearMap.ext fun x ↦ Subtype.ext (M.res_comp_apply h₁ h₂ x.1)
  tr_refl H := LinearMap.ext fun x ↦ Subtype.ext (M.tr_refl_apply H x.1)
  tr_comp h₁ h₂ := LinearMap.ext fun x ↦ Subtype.ext (M.tr_comp_apply h₁ h₂ x.1)
  conj_one H h := LinearMap.ext fun x ↦ Subtype.ext (M.conj_one_apply H h x.1)
  conj_mul g₁ g₂ h₁ h₂ h := LinearMap.ext fun x ↦ Subtype.ext
    (DFunLike.congr_fun (M.conj_mul g₁ g₂ h₁ h₂ h) x.1)
  conj_mem hh h := LinearMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (M.conj_mem hh h) x.1)
  conj_res g hKH hK hH hK'H' := LinearMap.ext fun x ↦ Subtype.ext
    (DFunLike.congr_fun (M.conj_res g hKH hK hH hK'H') x.1)
  conj_tr g hKH hK hH hK'H' := LinearMap.ext fun x ↦ Subtype.ext
    (DFunLike.congr_fun (M.conj_tr g hKH hK hH hK'H') x.1)
  mackey {H K L} hHL hKL := LinearMap.ext fun x ↦ Subtype.ext <| by classical
    let _ := Fintype.ofFinite
      (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L))
    have hm := DFunLike.congr_fun (M.mackey hHL hKL) x.1
    rw [finsum_eq_sum_of_fintype] at hm ⊢
    simpa only [LinearMap.comp_apply, LinearMap.sum_apply, Submodule.coe_sum, LinearMap.coe_mk,
      AddHom.coe_mk] using hm

/-- Inclusion morphism `kerMackey f ⟶ M`. -/
def kerMackeyι {M N : MackeyFunctor.{v, u, w} R G} (f : M ⟶ N) : kerMackey f ⟶ M where
  app H := (LinearMap.ker (f.app H)).subtype
  naturality_res _ := rfl
  naturality_tr _ := rfl
  naturality_conj _ _ := rfl

/-- Composition `kerMackeyι f ≫ f` vanishes. -/
theorem kerMackeyι_comp {M N : MackeyFunctor.{v, u, w} R G} (f : M ⟶ N) :
    kerMackeyι f ≫ f = 0 :=
  MackeyFunctor.Hom.ext (funext fun _ ↦ LinearMap.ext fun x ↦ LinearMap.mem_ker.mp x.2)

/-- Limit cone witness for the pointwise kernel `kerMackey f`. -/
def isLimitKerMackey {M N : MackeyFunctor.{v, u, w} R G} (f : M ⟶ N) :
    IsLimit (KernelFork.ofι (kerMackeyι f) (kerMackeyι_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {P} k hk ↦
      { app := fun H ↦
          { toFun := fun p ↦ ⟨k.app H p, by
              have h0 := DFunLike.congr_fun (congrArg (fun η : P ⟶ N ↦ η.app H) hk) p
              simpa using h0⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
        naturality_res := fun h ↦ LinearMap.ext fun p ↦ Subtype.ext
          (DFunLike.congr_fun (k.naturality_res h) p)
        naturality_tr := fun h ↦ LinearMap.ext fun p ↦ Subtype.ext
          (DFunLike.congr_fun (k.naturality_tr h) p)
        naturality_conj := fun g h ↦ LinearMap.ext fun p ↦ Subtype.ext
          (DFunLike.congr_fun (k.naturality_conj g h) p) })
    (fun _ _ ↦ MackeyFunctor.Hom.ext (funext fun _ ↦ rfl))
    (fun {P} _ _ _ hm ↦ MackeyFunctor.Hom.ext (funext fun H ↦ LinearMap.ext fun p ↦ Subtype.ext
      (DFunLike.congr_fun (congrArg (fun η : P ⟶ M ↦ η.app H) hm) p)))

/-- Scoped kernels in `MackeyFunctor R G`. -/
scoped instance instHasKernelsMackeyFunctor : HasKernels (MackeyFunctor.{v, u, w} R G) :=
  HasKernels.mk fun f ↦ HasLimit.mk ⟨_, isLimitKerMackey f⟩

/-- Pointwise cokernel Mackey functor `coker(f)` of a morphism `f : M ⟶ N`. -/
def cokerMackey {M N : MackeyFunctor.{v, u, w} R G} (f : M ⟶ N) :
    MackeyFunctor.{v, u, w} R G :=
  let _ : ∀ H, AddCommGroup (M.obj H) := fun H ↦ MackeyFunctor.instAddCommGroupObj M H
  let _ : ∀ H, AddCommGroup (N.obj H) := fun H ↦ MackeyFunctor.instAddCommGroupObj N H
  { obj := fun H ↦ N.obj H ⧸ LinearMap.range (f.app H)
    res := fun {K H} h ↦ Submodule.mapQ _ _ (N.res h) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨M.res h x, DFunLike.congr_fun (f.naturality_res h) x⟩)
    tr := fun {K H} h ↦ Submodule.mapQ _ _ (N.tr h) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨M.tr h x, DFunLike.congr_fun (f.naturality_tr h) x⟩)
    conj := fun {H K} g h ↦ Submodule.mapQ _ _ (N.conj g h) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨M.conj g h x, DFunLike.congr_fun (f.naturality_conj g h) x⟩)
    res_refl := fun H ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
      congrArg (Submodule.Quotient.mk) (N.res_refl_apply H x)
    res_comp := fun h₁ h₂ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
      congrArg (Submodule.Quotient.mk) (N.res_comp_apply h₁ h₂ x)
    tr_refl := fun H ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
      congrArg (Submodule.Quotient.mk) (N.tr_refl_apply H x)
    tr_comp := fun h₁ h₂ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
      congrArg (Submodule.Quotient.mk) (N.tr_comp_apply h₁ h₂ x)
    conj_one := fun H h ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
      congrArg (Submodule.Quotient.mk) (N.conj_one_apply H h x)
    conj_mul := fun g₁ g₂ h₁ h₂ h ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
      congrArg (Submodule.Quotient.mk) (DFunLike.congr_fun (N.conj_mul g₁ g₂ h₁ h₂ h) x)
    conj_mem := fun hh h ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
      congrArg (Submodule.Quotient.mk) (DFunLike.congr_fun (N.conj_mem hh h) x)
    conj_res := fun g hKH hK hH hK'H' ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
      congrArg (Submodule.Quotient.mk) (DFunLike.congr_fun (N.conj_res g hKH hK hH hK'H') x)
    conj_tr := fun g hKH hK hH hK'H' ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦
      congrArg (Submodule.Quotient.mk) (DFunLike.congr_fun (N.conj_tr g hKH hK hH hK'H') x)
    mackey := fun {H K L} hHL hKL ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
      classical
      let _ := Fintype.ofFinite
        (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L))
      have hm := DFunLike.congr_fun (N.mackey hHL hKL) x
      rw [finsum_eq_sum_of_fintype] at hm ⊢
      have hq := congrArg (Submodule.mkQ (LinearMap.range (f.app K))) hm
      simpa only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
        Submodule.mkQ_apply, Submodule.mapQ_apply] using hq }

/-- Quotient projection `N ⟶ cokerMackey f`. -/
def cokerMackeyπ {M N : MackeyFunctor.{v, u, w} R G} (f : M ⟶ N) : N ⟶ cokerMackey f :=
  let _ : ∀ H, AddCommGroup (N.obj H) := fun H ↦ MackeyFunctor.instAddCommGroupObj N H
  { app := fun H ↦ Submodule.mkQ (LinearMap.range (f.app H))
    naturality_res := fun _ ↦ rfl
    naturality_tr := fun _ ↦ rfl
    naturality_conj := fun _ _ ↦ rfl }

/-- Composition `f ≫ cokerMackeyπ f` vanishes. -/
theorem comp_cokerMackeyπ {M N : MackeyFunctor.{v, u, w} R G} (f : M ⟶ N) :
    f ≫ cokerMackeyπ f = 0 := by
  let _ : ∀ H, AddCommGroup (N.obj H) := fun H ↦ MackeyFunctor.instAddCommGroupObj N H
  exact MackeyFunctor.Hom.ext (funext fun H ↦ LinearMap.ext fun x ↦
    (Submodule.Quotient.mk_eq_zero (LinearMap.range (f.app H))).mpr ⟨x, rfl⟩)

/-- Colimit cocone witness for the pointwise cokernel `cokerMackey f`. -/
def isColimitCokerMackey {M N : MackeyFunctor.{v, u, w} R G} (f : M ⟶ N) :
    IsColimit (CokernelCofork.ofπ (cokerMackeyπ f) (comp_cokerMackeyπ f)) := by
  let _ : ∀ H, AddCommGroup (N.obj H) := fun H ↦ MackeyFunctor.instAddCommGroupObj N H
  let _ : ∀ (P : MackeyFunctor.{v, u, w} R G) H, AddCommGroup (P.obj H) :=
    fun P H ↦ MackeyFunctor.instAddCommGroupObj P H
  refine CokernelCofork.IsColimit.ofπ _ _ (fun {P} k hk ↦ ?_) (fun _ _ ↦ ?_)
    (fun {P} _ _ _ hm ↦ ?_)
  · refine
      { app := fun H ↦ Submodule.liftQ (LinearMap.range (f.app H)) (k.app H) (by
          rintro _ ⟨x, rfl⟩
          have h0 := DFunLike.congr_fun (congrArg (fun η : M ⟶ P ↦ η.app H) hk) x
          simpa using h0)
        naturality_res := fun h ↦ Submodule.linearMap_qext _ (k.naturality_res h)
        naturality_tr := fun h ↦ Submodule.linearMap_qext _ (k.naturality_tr h)
        naturality_conj := fun g h ↦ Submodule.linearMap_qext _ (k.naturality_conj g h) }
  · exact MackeyFunctor.Hom.ext (funext fun _ ↦ rfl)
  · exact MackeyFunctor.Hom.ext (funext fun H ↦ Submodule.linearMap_qext _
      (congrArg (fun η : N ⟶ P ↦ η.app H) hm))

/-- Scoped cokernels in `MackeyFunctor R G`. -/
scoped instance instHasCokernelsMackeyFunctor : HasCokernels (MackeyFunctor.{v, u, w} R G) :=
  HasCokernels.mk fun f ↦ HasColimit.mk ⟨_, isColimitCokerMackey f⟩

/-- Monomorphisms in `MackeyFunctor R G` are subgroup-wise injective. -/
theorem app_injective_of_mono {M N : MackeyFunctor.{v, u, w} R G} (f : M ⟶ N) [Mono f]
    (H : Subgroup G) : Function.Injective (f.app H) := by
  let _ : AddCommGroup (M.obj H) := MackeyFunctor.instAddCommGroupObj M H
  let _ : AddCommGroup (N.obj H) := MackeyFunctor.instAddCommGroupObj N H
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hzero : kerMackeyι f = 0 := (cancel_mono f).mp (by rw [kerMackeyι_comp, zero_comp])
  have h0 := DFunLike.congr_fun (congrArg (fun η : kerMackey f ⟶ M ↦ η.app H) hzero) ⟨x, hx⟩
  exact h0

/-- Epimorphisms in `MackeyFunctor R G` are subgroup-wise surjective. -/
theorem app_surjective_of_epi {M N : MackeyFunctor.{v, u, w} R G} (f : M ⟶ N) [Epi f]
    (H : Subgroup G) : Function.Surjective (f.app H) := by
  let _ : AddCommGroup (N.obj H) := MackeyFunctor.instAddCommGroupObj N H
  have hzero : cokerMackeyπ f = 0 := (cancel_epi f).mp (by rw [comp_cokerMackeyπ, comp_zero])
  intro y
  have hy : Submodule.mkQ (LinearMap.range (f.app H)) y = 0 :=
    DFunLike.congr_fun (congrArg (fun η : N ⟶ cokerMackey f ↦ η.app H) hzero) y
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (f.app H))).mp hy

/-- Scoped normal-mono structure on `MackeyFunctor R G`. -/
scoped instance instIsNormalMonoCategoryMackeyFunctor :
    IsNormalMonoCategory (MackeyFunctor.{v, u, w} R G) := by
  refine ⟨fun {M N} f _ ↦ ⟨{
    Z := cokerMackey f
    g := cokerMackeyπ f
    w := comp_cokerMackeyπ f
    isLimit := ?_ }⟩⟩
  let _ : ∀ H, AddCommGroup (N.obj H) := fun H ↦ MackeyFunctor.instAddCommGroupObj N H
  have hinj : ∀ H, Function.Injective (f.app H) := app_injective_of_mono f
  have hmemOf : ∀ {P : MackeyFunctor.{v, u, w} R G} (k : P ⟶ N) (_hk : k ≫ cokerMackeyπ f = 0)
      (H : Subgroup G) (p : P.obj H), k.app H p ∈ LinearMap.range (f.app H) := fun {P} k hk H p ↦ by
    have h0 := DFunLike.congr_fun (congrArg (fun η : P ⟶ cokerMackey f ↦ η.app H) hk) p
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (f.app H))).mp h0
  refine KernelFork.IsLimit.ofι _ _ (fun {P} k hk ↦ ?_) (fun {P} k hk ↦ ?_)
    (fun {P} k _ m hm ↦ ?_)
  · let liftFun : ∀ H, P.obj H → M.obj H := fun H p ↦ (hmemOf k hk H p).choose
    have hliftSpec : ∀ H (p : P.obj H), f.app H (liftFun H p) = k.app H p :=
      fun H p ↦ (hmemOf k hk H p).choose_spec
    refine
      { app := fun H ↦
          { toFun := liftFun H
            map_add' := fun x y ↦ hinj H (by
              rw [map_add, hliftSpec, hliftSpec, hliftSpec, map_add])
            map_smul' := fun r x ↦ hinj H (by
              rw [map_smul, hliftSpec, hliftSpec, map_smul, RingHom.id_apply]) }
        naturality_res := fun {K H} h ↦ LinearMap.ext fun p ↦ hinj K (by
          change f.app K (liftFun K (P.res h p)) = f.app K (M.res h (liftFun H p))
          have hf := DFunLike.congr_fun (f.naturality_res h) (liftFun H p)
          have hk' := DFunLike.congr_fun (k.naturality_res h) p
          simp only [LinearMap.comp_apply] at hf hk'
          rw [hliftSpec, hf, hliftSpec, hk'])
        naturality_tr := fun {K H} h ↦ LinearMap.ext fun p ↦ hinj H (by
          change f.app H (liftFun H (P.tr h p)) = f.app H (M.tr h (liftFun K p))
          have hf := DFunLike.congr_fun (f.naturality_tr h) (liftFun K p)
          have hk' := DFunLike.congr_fun (k.naturality_tr h) p
          simp only [LinearMap.comp_apply] at hf hk'
          rw [hliftSpec, hf, hliftSpec, hk'])
        naturality_conj := fun {H K} g h ↦ LinearMap.ext fun p ↦ hinj K (by
          change f.app K (liftFun K (P.conj g h p)) = f.app K (M.conj g h (liftFun H p))
          have hf := DFunLike.congr_fun (f.naturality_conj g h) (liftFun H p)
          have hk' := DFunLike.congr_fun (k.naturality_conj g h) p
          simp only [LinearMap.comp_apply] at hf hk'
          rw [hliftSpec, hf, hliftSpec, hk']) }
  · exact MackeyFunctor.Hom.ext (funext fun H ↦ LinearMap.ext fun p ↦ (hmemOf k hk H p).choose_spec)
  · exact MackeyFunctor.Hom.ext (funext fun H ↦ LinearMap.ext fun p ↦ hinj H <| by
      have hmH := DFunLike.congr_fun (congrArg (fun η : P ⟶ N ↦ η.app H) hm) p
      have hk0 : k ≫ cokerMackeyπ f = 0 := by
        rw [← hm, Category.assoc, comp_cokerMackeyπ, comp_zero]
      have hch := (hmemOf k hk0 H p).choose_spec
      simpa using hmH.trans hch.symm)

/-- Scoped normal-epi structure on `MackeyFunctor R G`. -/
scoped instance instIsNormalEpiCategoryMackeyFunctor :
    IsNormalEpiCategory (MackeyFunctor.{v, u, w} R G) := by
  refine ⟨fun {M N} f _ ↦ ⟨{
    W := kerMackey f
    g := kerMackeyι f
    w := kerMackeyι_comp f
    isColimit := ?_ }⟩⟩
  let _ : ∀ H, AddCommGroup (M.obj H) := fun H ↦ MackeyFunctor.instAddCommGroupObj M H
  let _ : ∀ H, AddCommGroup (N.obj H) := fun H ↦ MackeyFunctor.instAddCommGroupObj N H
  have hsurj : ∀ H, Function.Surjective (f.app H) := app_surjective_of_epi f
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun {P} k hk ↦ ?_) (fun {P} k hk ↦ ?_) (fun {P} k _ m hm ↦ ?_)
  · let _ : ∀ H, AddCommGroup (P.obj H) := fun H ↦ MackeyFunctor.instAddCommGroupObj P H
    have hker : ∀ H (x : M.obj H), f.app H x = 0 → k.app H x = 0 := fun H x hx ↦
      DFunLike.congr_fun (congrArg (fun η : kerMackey f ⟶ P ↦ η.app H) hk) ⟨x, hx⟩
    have hwd : ∀ H {x y : M.obj H}, f.app H x = f.app H y → k.app H x = k.app H y :=
      fun H {x y} hxy ↦ sub_eq_zero.mp (by
        rw [← map_sub]; exact hker H (x - y) (by rw [map_sub, hxy, sub_self]))
    let descFun : ∀ H, N.obj H → P.obj H := fun H y ↦ k.app H (hsurj H y).choose
    have hdescSpec : ∀ H (x : M.obj H), descFun H (f.app H x) = k.app H x :=
      fun H x ↦ hwd H (hsurj H (f.app H x)).choose_spec
    refine
      { app := fun H ↦
          { toFun := descFun H
            map_add' := fun y₁ y₂ ↦ by
              obtain ⟨x₁, rfl⟩ := hsurj H y₁; obtain ⟨x₂, rfl⟩ := hsurj H y₂
              rw [← map_add, hdescSpec, hdescSpec, hdescSpec, map_add]
            map_smul' := fun r y ↦ by
              obtain ⟨x, rfl⟩ := hsurj H y
              rw [← map_smul, hdescSpec, hdescSpec, map_smul, RingHom.id_apply] }
        naturality_res := fun {K H} h ↦ LinearMap.ext fun y ↦ by
          obtain ⟨x, rfl⟩ := hsurj H y
          change descFun K (N.res h (f.app H x)) = P.res h (descFun H (f.app H x))
          have hf := DFunLike.congr_fun (f.naturality_res h) x
          have hk' := DFunLike.congr_fun (k.naturality_res h) x
          simp only [LinearMap.comp_apply] at hf hk'
          rw [← hf, hdescSpec, hdescSpec, hk']
        naturality_tr := fun {K H} h ↦ LinearMap.ext fun y ↦ by
          obtain ⟨x, rfl⟩ := hsurj K y
          change descFun H (N.tr h (f.app K x)) = P.tr h (descFun K (f.app K x))
          have hf := DFunLike.congr_fun (f.naturality_tr h) x
          have hk' := DFunLike.congr_fun (k.naturality_tr h) x
          simp only [LinearMap.comp_apply] at hf hk'
          rw [← hf, hdescSpec, hdescSpec, hk']
        naturality_conj := fun {H K} g h ↦ LinearMap.ext fun y ↦ by
          obtain ⟨x, rfl⟩ := hsurj H y
          change descFun K (N.conj g h (f.app H x)) = P.conj g h (descFun H (f.app H x))
          have hf := DFunLike.congr_fun (f.naturality_conj g h) x
          have hk' := DFunLike.congr_fun (k.naturality_conj g h) x
          simp only [LinearMap.comp_apply] at hf hk'
          rw [← hf, hdescSpec, hdescSpec, hk'] }
  · let _ : ∀ H, AddCommGroup (P.obj H) := fun H ↦ MackeyFunctor.instAddCommGroupObj P H
    have hker : ∀ H (x : M.obj H), f.app H x = 0 → k.app H x = 0 := fun H x hx ↦
      DFunLike.congr_fun (congrArg (fun η : kerMackey f ⟶ P ↦ η.app H) hk) ⟨x, hx⟩
    exact MackeyFunctor.Hom.ext (funext fun H ↦ LinearMap.ext fun x ↦ sub_eq_zero.mp (by
      change k.app H (hsurj H (f.app H x)).choose - k.app H x = 0
      rw [← map_sub]
      exact hker H ((hsurj H (f.app H x)).choose - x)
        (by rw [map_sub, (hsurj H (f.app H x)).choose_spec, sub_self])))
  · exact MackeyFunctor.Hom.ext (funext fun H ↦ LinearMap.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := hsurj H y
      have hmH := DFunLike.congr_fun (congrArg (fun η : M ⟶ P ↦ η.app H) hm) x
      let _ : AddCommGroup (P.obj H) := MackeyFunctor.instAddCommGroupObj P H
      have hker : ∀ z : M.obj H, f.app H z = 0 → k.app H z = 0 := fun z hz ↦ by
        have hcomp : kerMackeyι f ≫ k = 0 := by
          rw [← hm, ← Category.assoc, kerMackeyι_comp, zero_comp]
        exact DFunLike.congr_fun (congrArg (fun η : kerMackey f ⟶ P ↦ η.app H) hcomp) ⟨z, hz⟩
      have hdesc : k.app H (hsurj H (f.app H x)).choose = k.app H x := sub_eq_zero.mp (by
        rw [← map_sub]
        exact hker ((hsurj H (f.app H x)).choose - x)
          (by rw [map_sub, (hsurj H (f.app H x)).choose_spec, sub_self]))
      simpa using hmH.trans hdesc.symm)

/-- Scoped abelian category structure on `MackeyFunctor R G` over any ring `R` and finite group
`G`. -/
scoped instance instAbelianMackeyFunctor : Abelian (MackeyFunctor.{v, u, w} R G) := Abelian.mk

/-- Scoped standard derived category structure on `MackeyFunctor R G`. -/
scoped instance instHasDerivedCategoryMackeyFunctor :
    HasDerivedCategory (MackeyFunctor.{v, u, w} R G) :=
  HasDerivedCategory.standard (MackeyFunctor.{v, u, w} R G)

end MackeyAbelian

/-- Exact restriction functor from $G$-Mackey functors to $H$-Mackey functors for any trivial
group $H$ (`[Subsingleton H]`), obtained by evaluating at the trivial subgroup $\perp \le G$. -/
def restrictTrivial (R : Type v) [Ring R] (G : Type u) [Group G] [Finite G]
    (H : Type*) [Group H] [Subsingleton H] :
    MackeyFunctor.{v, u, w} R G ⥤ MackeyFunctor.{v, _, w} R H where
  obj M :=
    { obj := fun _ ↦ M.obj ⊥
      addCommMonoid := fun _ ↦ M.addCommMonoid ⊥
      module := fun _ ↦ M.module ⊥
      res := fun _ ↦ LinearMap.id
      tr := fun _ ↦ LinearMap.id
      conj := fun _ _ ↦ LinearMap.id
      res_refl := fun _ ↦ rfl
      res_comp := fun _ _ ↦ rfl
      tr_refl := fun _ ↦ rfl
      tr_comp := fun _ _ ↦ rfl
      conj_one := fun _ _ ↦ rfl
      conj_mul := fun _ _ _ _ _ ↦ rfl
      conj_mem := fun _ _ ↦ rfl
      conj_res := fun _ _ _ _ _ ↦ rfl
      conj_tr := fun _ _ _ _ _ ↦ rfl
      mackey := fun {A B C} _ _ ↦ by
        let _ : Subsingleton C :=
          ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
        let _ : Unique (DoubleCoset.Quotient
            (B.subgroupOf C : Set C) (A.subgroupOf C : Set C)) :=
          ⟨⟨DoubleCoset.mk _ _ (1 : C)⟩, fun q ↦ Quotient.inductionOn' q fun x ↦
            congrArg (DoubleCoset.mk _ _) (Subsingleton.elim x (1 : C))⟩
        rw [finsum_unique]
        rfl }
  map η :=
    { app := fun _ ↦ η.app ⊥
      naturality_res := fun _ ↦ rfl
      naturality_tr := fun _ ↦ rfl
      naturality_conj := fun _ _ ↦ rfl }
  map_id _ := MackeyFunctor.Hom.ext (funext fun _ ↦ rfl)
  map_comp _ _ := MackeyFunctor.Hom.ext (funext fun _ ↦ rfl)

section MackeyRestrict

variable {R : Type v} [Ring R] {G : Type u} [Group G] [Finite G]

/-- Additivity of `restrictTrivial`. -/
scoped instance instAdditiveRestrictTrivial (H : Type*) [Group H] [Subsingleton H] :
    (restrictTrivial.{v, u, w} R G H).Additive where
  map_add := by intro _ _ _ _; exact MackeyFunctor.Hom.ext (funext fun _ ↦ rfl)

private def restrictTrivialKerIso (H : Type*) [Group H] [Subsingleton H]
    {M N : MackeyFunctor.{v, u, w} R G} (h : M ⟶ N) :
    (restrictTrivial.{v, u, w} R G H).obj (kerMackey h) ≅
      kerMackey ((restrictTrivial.{v, u, w} R G H).map h) :=
  let _ : ∀ K, AddCommGroup (M.obj K) := fun K ↦ MackeyFunctor.instAddCommGroupObj M K
  let _ : ∀ K, AddCommGroup (N.obj K) := fun K ↦ MackeyFunctor.instAddCommGroupObj N K
  { hom :=
      { app := fun _ ↦ LinearMap.id
        naturality_res := fun _ ↦ LinearMap.ext fun _ ↦ rfl
        naturality_tr := fun _ ↦ LinearMap.ext fun _ ↦ rfl
        naturality_conj := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
    inv :=
      { app := fun _ ↦ LinearMap.id
        naturality_res := fun _ ↦ LinearMap.ext fun _ ↦ rfl
        naturality_tr := fun _ ↦ LinearMap.ext fun _ ↦ rfl
        naturality_conj := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
    hom_inv_id := MackeyFunctor.Hom.ext (funext fun _ ↦ rfl)
    inv_hom_id := MackeyFunctor.Hom.ext (funext fun _ ↦ rfl) }

private def restrictTrivialCokerIso (H : Type*) [Group H] [Subsingleton H]
    {M N : MackeyFunctor.{v, u, w} R G} (h : M ⟶ N) :
    (restrictTrivial.{v, u, w} R G H).obj (cokerMackey h) ≅
      cokerMackey ((restrictTrivial.{v, u, w} R G H).map h) :=
  let _ : ∀ K, AddCommGroup (N.obj K) := fun K ↦ MackeyFunctor.instAddCommGroupObj N K
  { hom :=
      { app := fun _ ↦ LinearMap.id
        naturality_res := fun _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl
        naturality_tr := fun _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl
        naturality_conj := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl }
    inv :=
      { app := fun _ ↦ LinearMap.id
        naturality_res := fun _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl
        naturality_tr := fun _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl
        naturality_conj := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl }
    hom_inv_id := MackeyFunctor.Hom.ext (funext fun _ ↦ rfl)
    inv_hom_id := MackeyFunctor.Hom.ext (funext fun _ ↦ rfl) }

private instance instPreservesEqualizersRestrictTrivial (H : Type*) [Group H] [Subsingleton H] :
    PreservesLimitsOfShape WalkingParallelPair (restrictTrivial.{v, u, w} R G H) := by
  let F := restrictTrivial.{v, u, w} R G H
  refine ⟨fun {K} ↦ ?_⟩
  let f : K.obj .zero ⟶ K.obj .one := K.map WalkingParallelPairHom.left
  let g : K.obj .zero ⟶ K.obj .one := K.map WalkingParallelPairHom.right
  have hK : K ≅ parallelPair f g := diagramIsoParallelPair K
  have hcond : kerMackeyι (f - g) ≫ f = kerMackeyι (f - g) ≫ g :=
    sub_eq_zero.mp (by rw [← Preadditive.comp_sub]; exact kerMackeyι_comp (f - g))
  let c : Fork f g := Fork.ofι (kerMackeyι (f - g)) hcond
  have hc : IsLimit c := Fork.IsLimit.mk _
    (fun s ↦ (isLimitKerMackey (f - g)).lift (KernelFork.ofι s.ι (by
      rw [Preadditive.comp_sub, Fork.condition, sub_self])))
    (fun s ↦ (isLimitKerMackey (f - g)).fac (KernelFork.ofι s.ι _) .zero)
    (fun s m hm ↦ (isLimitKerMackey (f - g)).uniq (KernelFork.ofι s.ι _) m fun j ↦ by
      have hm' : m ≫ kerMackeyι (f - g) = s.ι := hm
      cases j with
      | zero => exact hm'
      | one => simp only [KernelFork.ofι, Fork.ofι_π_app, ← Category.assoc, hm'])
  let e : F.obj (kerMackey (f - g)) ≅ kerMackey (F.map (f - g)) :=
    restrictTrivialKerIso H (f - g)
  have heι : e.hom ≫ kerMackeyι (F.map (f - g)) = F.map (kerMackeyι (f - g)) := rfl
  have hFc : IsLimit (F.mapCone c) :=
    (isLimitMapConeForkEquiv F hcond).symm <|
      Fork.IsLimit.mk _
        (fun s ↦
          (isLimitKerMackey (F.map (f - g))).lift (KernelFork.ofι s.ι (by
            rw [F.map_sub, Preadditive.comp_sub, Fork.condition, sub_self])) ≫ e.inv)
        (fun s ↦ by
          calc ((isLimitKerMackey (F.map (f - g))).lift (KernelFork.ofι s.ι _) ≫ e.inv) ≫
                F.map (kerMackeyι (f - g))
              = (isLimitKerMackey (F.map (f - g))).lift (KernelFork.ofι s.ι _) ≫
                  (e.inv ≫ e.hom ≫ kerMackeyι (F.map (f - g))) := by
                rw [Category.assoc, heι]
            _ = (isLimitKerMackey (F.map (f - g))).lift (KernelFork.ofι s.ι _) ≫
                  kerMackeyι (F.map (f - g)) := by
                rw [e.inv_hom_id_assoc]
            _ = s.ι := (isLimitKerMackey (F.map (f - g))).fac (KernelFork.ofι s.ι _) .zero)
        (fun s m hm ↦ by
          have hm' : (m ≫ e.hom) ≫ kerMackeyι (F.map (f - g)) = s.ι := by
            rw [Category.assoc, heι]; exact hm
          have huniq : m ≫ e.hom =
              (isLimitKerMackey (F.map (f - g))).lift (KernelFork.ofι s.ι (by
                rw [F.map_sub, Preadditive.comp_sub, Fork.condition, sub_self])) :=
            (isLimitKerMackey (F.map (f - g))).uniq (KernelFork.ofι s.ι _) (m ≫ e.hom) fun j ↦ by
              cases j with
              | zero => exact hm'
              | one => simp only [KernelFork.ofι, Fork.ofι_π_app, ← Category.assoc, hm']
          rw [← huniq, Category.assoc, e.hom_inv_id]
          exact (Category.comp_id m).symm)
  have : PreservesLimit (parallelPair f g) F := preservesLimit_of_preserves_limit_cone hc hFc
  exact preservesLimit_of_iso_diagram F hK.symm

private instance instPreservesCoequalizersRestrictTrivial (H : Type*) [Group H] [Subsingleton H] :
    PreservesColimitsOfShape WalkingParallelPair (restrictTrivial.{v, u, w} R G H) := by
  let F := restrictTrivial.{v, u, w} R G H
  refine ⟨fun {K} ↦ ?_⟩
  let f : K.obj .zero ⟶ K.obj .one := K.map WalkingParallelPairHom.left
  let g : K.obj .zero ⟶ K.obj .one := K.map WalkingParallelPairHom.right
  have hK : K ≅ parallelPair f g := diagramIsoParallelPair K
  have hcond : f ≫ cokerMackeyπ (f - g) = g ≫ cokerMackeyπ (f - g) :=
    sub_eq_zero.mp (by rw [← Preadditive.sub_comp]; exact comp_cokerMackeyπ (f - g))
  let c : Cofork f g := Cofork.ofπ (cokerMackeyπ (f - g)) hcond
  have hc : IsColimit c := Cofork.IsColimit.mk _
    (fun s ↦ (isColimitCokerMackey (f - g)).desc (CokernelCofork.ofπ s.π (by
      rw [Preadditive.sub_comp, Cofork.condition, sub_self])))
    (fun s ↦ (isColimitCokerMackey (f - g)).fac (CokernelCofork.ofπ s.π _) .one)
    (fun s m hm ↦ (isColimitCokerMackey (f - g)).uniq (CokernelCofork.ofπ s.π _) m fun j ↦ by
      have hm' : cokerMackeyπ (f - g) ≫ m = s.π := hm
      cases j with
      | zero => simp only [CokernelCofork.ofπ, Cofork.ofπ_ι_app, Category.assoc, hm']
      | one => exact hm')
  let e : F.obj (cokerMackey (f - g)) ≅ cokerMackey (F.map (f - g)) :=
    restrictTrivialCokerIso H (f - g)
  have heπ : F.map (cokerMackeyπ (f - g)) ≫ e.hom = cokerMackeyπ (F.map (f - g)) := rfl
  have hFc : IsColimit (F.mapCocone c) :=
    (isColimitMapCoconeCoforkEquiv F hcond).symm <|
      Cofork.IsColimit.mk _
        (fun s ↦
          e.hom ≫ (isColimitCokerMackey (F.map (f - g))).desc (CokernelCofork.ofπ s.π (by
            rw [F.map_sub, Preadditive.sub_comp, Cofork.condition, sub_self])))
        (fun s ↦ by
          change F.map (cokerMackeyπ (f - g)) ≫ _ = s.π
          rw [← Category.assoc, heπ]
          exact (isColimitCokerMackey (F.map (f - g))).fac (CokernelCofork.ofπ s.π _) .one)
        (fun s m hm ↦ by
          have hm' : cokerMackeyπ (F.map (f - g)) ≫ (e.inv ≫ m) = s.π := by
            rw [← heπ, Category.assoc, e.hom_inv_id_assoc]; exact hm
          have huniq : e.inv ≫ m =
              (isColimitCokerMackey (F.map (f - g))).desc (CokernelCofork.ofπ s.π (by
                rw [F.map_sub, Preadditive.sub_comp, Cofork.condition, sub_self])) :=
            (isColimitCokerMackey (F.map (f - g))).uniq (CokernelCofork.ofπ s.π _) (e.inv ≫ m)
              fun j ↦ by
                cases j with
                | zero => simp only [CokernelCofork.ofπ, Cofork.ofπ_ι_app, Category.assoc, hm']
                | one => exact hm'
          rw [← huniq, e.hom_inv_id_assoc])
  have : PreservesColimit (parallelPair f g) F :=
    preservesColimit_of_preserves_colimit_cocone hc hFc
  exact preservesColimit_of_iso_diagram F hK.symm

/-- `restrictTrivial` preserves finite limits. -/
scoped instance instPreservesFiniteLimitsRestrictTrivial (H : Type*) [Group H] [Subsingleton H] :
    PreservesFiniteLimits (restrictTrivial.{v, u, w} R G H) :=
  preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts (restrictTrivial.{v, u, w} R G H)

/-- `restrictTrivial` preserves finite colimits. -/
scoped instance instPreservesFiniteColimitsRestrictTrivial (H : Type*) [Group H] [Subsingleton H] :
    PreservesFiniteColimits (restrictTrivial.{v, u, w} R G H) :=
  preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts
    (restrictTrivial.{v, u, w} R G H)

example : Abelian (MackeyFunctor.{0, 0, 0} ℤ PUnit) := inferInstance

end MackeyRestrict

end PaperLib.AlgebraicTopology.Equivariant
