module

public import PaperLib.Algebra.GraphAlgebra.CoveringTruncation
public import TauCeti.CategoryTheory.GrothendieckGroup.Graded
public import TauCeti.CategoryTheory.GrothendieckGroup.Split

import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Graded Grothendieck Groups and the Talented Monoid Isomorphism for Leavitt Path Algebras

This module develops the canonical graded Grothendieck group `Algebra.GradedK0 𝒜` of finitely
generated graded projective modules over a $\mathbb{Z}$-graded algebra $(A, \mathcal{A})$,
together with its positive cone `Algebra.GradedK0.positiveCone 𝒜`, $\mathbb{Z}$-shift action
`Algebra.GradedK0.shiftZPow 𝒜`, and order-preserving $\mathbb{Z}$-isomorphisms
`Algebra.GradedK0.OrderZEquiv 𝒜 ℬ`, and proves the Ara–Hazrat–Li–Sims isomorphism
$T_V \cong K_0^{\mathrm{gr}}(L_k(V))^+$ for every finite quiver $V$ over a field $k$.

## Main declarations

* `Algebra.GradedK0`, `Algebra.GradedK0.of`, `Algebra.GradedK0.gradedFiniteProjectiveModulesShift`,
  `Algebra.GradedK0.shiftZPow`, `Algebra.GradedK0.positiveCone`,
  `Algebra.GradedK0.positiveConeShift`, `Algebra.GradedK0.OrderZEquiv`,
  `Algebra.GradedK0.OrderZEquiv.toPositiveConeEquiv`.
* `Quiver.TalentedMonoid.ZEquiv`,
  `Quiver.LeavittPathAlgebra.vertexProjectiveRegularIsoDirectSum`,
  `Quiver.LeavittPathAlgebra.splitK0_of_vertexProjective_regular`,
  `Quiver.LeavittPathAlgebra.talentedToGradedK0PositiveCone`.
* `Quiver.TalentedMonoid.gradedK0PositiveConeEquiv`,
  `Quiver.TalentedMonoid.nonempty_zEquiv_iff_nonempty_gradedK0OrderZEquiv`,
  `Quiver.TalentedMonoid.gradedK0_rat_orientedA2_vertex_rel`,
  `Quiver.TalentedMonoid.gradedK0_rat_orientedA2_v₀_ne_v₁`.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject

/-! ### 1. Canonical graded Grothendieck group `Algebra.GradedK0` -/

namespace Algebra

section GradedK0Def

universe uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A)

/-- The **canonical graded Grothendieck group** $K_0^{\mathrm{gr}}(A)$ of a $\mathbb{Z}$-graded
algebra `(A, 𝒜)`, defined as the split Grothendieck group of `TauCeti.gradedFiniteProjectiveModules
𝒜`. -/
abbrev GradedK0 : Type uA :=
  TauCeti.SplitK0.{uA} (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory

namespace GradedK0

/-- The class of a finitely generated graded projective `𝒜`-module in `GradedK0 𝒜`. -/
noncomputable abbrev of (P : (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    GradedK0 𝒜 :=
  TauCeti.SplitK0.of.{uA} P

/-- The grading-shift autoequivalence restricted to
`(TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory`. -/
noncomputable def gradedFiniteProjectiveModulesShift :
    (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory ≌
      (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory :=
  (TauCeti.GradedModuleCat.shift 𝒜).congrFullSubcategory TauCeti.gradedFiniteProjectiveModules_shift

/-- The functor of `gradedFiniteProjectiveModulesShift 𝒜` shifts the underlying graded module by
`1`. -/
@[simp] theorem gradedFiniteProjectiveModulesShift_functor_obj_obj
    (P : (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    ((gradedFiniteProjectiveModulesShift 𝒜).functor.obj P).obj = P.obj.shiftObj 1 :=
  (TauCeti.GradedModuleCat.shift 𝒜).congrFullSubcategory_functor_obj_obj
    TauCeti.gradedFiniteProjectiveModules_shift P

/-- The inverse of `gradedFiniteProjectiveModulesShift 𝒜` shifts the underlying graded module by
`-1`. -/
@[simp] theorem gradedFiniteProjectiveModulesShift_inverse_obj_obj
    (P : (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    ((gradedFiniteProjectiveModulesShift 𝒜).inverse.obj P).obj = P.obj.shiftObj (-1) :=
  (TauCeti.GradedModuleCat.shift 𝒜).congrFullSubcategory_inverse_obj_obj
    TauCeti.gradedFiniteProjectiveModules_shift P

/-- The $\mathbb{Z}$-shift action on `GradedK0 𝒜`, sending `m : ℤ` to `[P] ↦ [P{m}]`. -/
noncomputable def shiftZPow : ℤ →+ AddAut (GradedK0 𝒜) :=
  TauCeti.SplitK0.shiftZPow.{uA} (gradedFiniteProjectiveModulesShift 𝒜)

/-- Definitional unfolding of `GradedK0.shiftZPow`. -/
lemma shiftZPow_def :
    shiftZPow 𝒜 = TauCeti.SplitK0.shiftZPow.{uA} (gradedFiniteProjectiveModulesShift 𝒜) := (rfl)

/-- Applying `shiftZPow 𝒜 1` to the class of `P` yields the class of `P{1}`. -/
theorem shiftZPow_one_of
    (P : (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    shiftZPow 𝒜 1 (of 𝒜 P) =
      of 𝒜 ⟨P.obj.shiftObj 1, TauCeti.gradedFiniteProjectiveModules_shiftObj P.property 1⟩ := by
  rw [shiftZPow_def, TauCeti.SplitK0.shiftZPow_one_apply_of]
  exact TauCeti.SplitK0.of_congr.{uA} <| ObjectProperty.isoMk _ <|
    eqToIso (gradedFiniteProjectiveModulesShift_functor_obj_obj 𝒜 P)

/-- Applying `shiftZPow 𝒜 (-1)` to the class of `P` yields the class of `P{-1}`. -/
theorem shiftZPow_neg_one_of
    (P : (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    shiftZPow 𝒜 (-1) (of 𝒜 P) =
      of 𝒜
        ⟨P.obj.shiftObj (-1), TauCeti.gradedFiniteProjectiveModules_shiftObj P.property (-1)⟩ := by
  have h := TauCeti.SplitK0.shiftZPow_sub_one_apply.{uA} (gradedFiniteProjectiveModulesShift 𝒜) 0
    (of 𝒜 P)
  simp only [zero_sub, map_zero, AddAut.zero_apply, TauCeti.SplitK0.mapEquiv_symm_of] at h
  rw [shiftZPow_def, h]
  exact TauCeti.SplitK0.of_congr.{uA} <| ObjectProperty.isoMk _ <|
    eqToIso (gradedFiniteProjectiveModulesShift_inverse_obj_obj 𝒜 P)

/-- Applying `shiftZPow 𝒜 m` to the class of `P` yields the class of the internal shift `P{m}`. -/
@[simp] theorem shiftZPow_of (m : ℤ)
    (P : (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    shiftZPow 𝒜 m (of 𝒜 P) =
      of 𝒜 ⟨P.obj.shiftObj m, TauCeti.gradedFiniteProjectiveModules_shiftObj P.property m⟩ := by
  induction m using Int.induction_on with
  | zero =>
    simp only [map_zero, AddAut.zero_apply]
    exact TauCeti.SplitK0.of_congr.{uA} <| ObjectProperty.isoMk _ <|
      ((TauCeti.GradedModuleCat.shiftFunctorZeroIso 𝒜).app P.obj).symm
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, map_add, AddAut.add_apply, ih, shiftZPow_one_of]
    exact TauCeti.SplitK0.of_congr.{uA} <| ObjectProperty.isoMk _ <|
      (TauCeti.GradedModuleCat.shiftFunctorAddIso 𝒜 (n : ℤ) 1).app P.obj ≪≫
        eqToIso (congrArg P.obj.shiftObj (add_comm (n : ℤ) 1))
  | pred n ih =>
    rw [sub_eq_neg_add, map_add, AddAut.add_apply, ih, shiftZPow_neg_one_of]
    exact TauCeti.SplitK0.of_congr.{uA} <| ObjectProperty.isoMk _ <|
      (TauCeti.GradedModuleCat.shiftFunctorAddIso 𝒜 (-(n : ℤ)) (-1)).app P.obj ≪≫
        eqToIso (congrArg P.obj.shiftObj (by omega))

/-- The **positive cone** $K_0^{\mathrm{gr}}(A)^+$ inside `GradedK0 𝒜`, consisting of the classes
`of 𝒜 P` of finitely generated graded projective `𝒜`-modules. -/
noncomputable def positiveCone : AddSubmonoid (GradedK0 𝒜) where
  carrier :=
    {x | ∃ P : (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory, x = of 𝒜 P}
  zero_mem' :=
    ⟨(0 : (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory),
      (TauCeti.SplitK0.of_zero.{uA}).symm⟩
  add_mem' := by
    rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨P ⊞ Q, (TauCeti.SplitK0.of_biprod.{uA} P Q).symm⟩

variable {𝒜}

/-- Membership characterization for `GradedK0.positiveCone 𝒜`. -/
@[simp, grind =] theorem mem_positiveCone_iff {x : GradedK0 𝒜} :
    x ∈ positiveCone 𝒜 ↔
      ∃ P : (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory, x = of 𝒜 P := Iff.rfl

/-- Every object class `of 𝒜 P` lies in `GradedK0.positiveCone 𝒜`. -/
theorem of_mem_positiveCone
    (P : (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    of 𝒜 P ∈ positiveCone 𝒜 := ⟨P, rfl⟩

/-- `GradedK0.positiveCone 𝒜` is invariant under every shift `shiftZPow 𝒜 m`. -/
theorem shiftZPow_mem_positiveCone (m : ℤ) {x : GradedK0 𝒜} (hx : x ∈ positiveCone 𝒜) :
    shiftZPow 𝒜 m x ∈ positiveCone 𝒜 := by
  obtain ⟨P, rfl⟩ := mem_positiveCone_iff.mp hx; rw [shiftZPow_of]; exact of_mem_positiveCone _

/-- Membership in `GradedK0.positiveCone 𝒜` is invariant under `shiftZPow 𝒜 m`. -/
@[grind =] theorem shiftZPow_mem_positiveCone_iff (m : ℤ) {x : GradedK0 𝒜} :
    shiftZPow 𝒜 m x ∈ positiveCone 𝒜 ↔ x ∈ positiveCone 𝒜 :=
  ⟨fun h ↦ by
    simpa only [← AddAut.add_apply, ← map_add, neg_add_cancel, map_zero,
      AddAut.zero_apply] using shiftZPow_mem_positiveCone (𝒜 := 𝒜) (-m) h,
   shiftZPow_mem_positiveCone (𝒜 := 𝒜) m⟩

/-- The induced $\mathbb{Z}$-shift automorphism on `GradedK0.positiveCone 𝒜`. -/
noncomputable def positiveConeShift (m : ℤ) : positiveCone 𝒜 ≃+ positiveCone 𝒜 where
  toFun x := ⟨shiftZPow 𝒜 m x.1, shiftZPow_mem_positiveCone m x.2⟩
  invFun x := ⟨shiftZPow 𝒜 (-m) x.1, shiftZPow_mem_positiveCone (-m) x.2⟩
  left_inv x := Subtype.ext <| by
    simp only [← AddAut.add_apply, ← map_add, neg_add_cancel, map_zero, AddAut.zero_apply]
  right_inv x := Subtype.ext <| by
    simp only [← AddAut.add_apply, ← map_add, add_neg_cancel, map_zero, AddAut.zero_apply]
  map_add' x y := Subtype.ext (map_add (shiftZPow 𝒜 m) x.1 y.1)

/-- Evaluating `positiveConeShift m` extracts the ambient `shiftZPow 𝒜 m` action. -/
@[simp, grind =] theorem coe_positiveConeShift (m : ℤ) (x : positiveCone 𝒜) :
    (positiveConeShift m x : GradedK0 𝒜) = shiftZPow 𝒜 m x.1 := (rfl)

/-- `positiveConeShift 0` is the identity automorphism. -/
@[simp] theorem positiveConeShift_zero :
    positiveConeShift (𝒜 := 𝒜) 0 = AddEquiv.refl (positiveCone 𝒜) :=
  AddEquiv.ext fun x ↦ Subtype.ext <| by simp

/-- `positiveConeShift` is an additive $\mathbb{Z}$-action. -/
theorem positiveConeShift_add (m₁ m₂ : ℤ) :
    positiveConeShift (𝒜 := 𝒜) (m₁ + m₂) =
      (positiveConeShift m₁).trans (positiveConeShift m₂) :=
  AddEquiv.ext fun x ↦ Subtype.ext <| by
    simp only [coe_positiveConeShift, AddEquiv.trans_apply, add_comm m₁ m₂, map_add,
      AddAut.add_apply]

end GradedK0
end GradedK0Def

section OrderZEquivDef

universe uk uk' uA uB

namespace GradedK0

/-- An **order-preserving $\mathbb{Z}$-equivariant isomorphism** between graded Grothendieck
groups `GradedK0 𝒜` and `GradedK0 ℬ`, extending `GradedK0 𝒜 ≃+ GradedK0 ℬ` and preserving both
the shift action `shiftZPow` and the positive cone `positiveCone`. -/
structure OrderZEquiv {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
    {k' : Type uk'} [CommRing k'] {B : Type uB} [Ring B] [Algebra k' B]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
    (ℬ : ℤ → Submodule k' B) [GradedAlgebra ℬ]
    extends GradedK0 𝒜 ≃+ GradedK0 ℬ where
  /-- Compatibility with the $\mathbb{Z}$-shift actions on `GradedK0`. -/
  map_shiftZPow : ∀ (m : ℤ) (x : GradedK0 𝒜),
    toFun (shiftZPow 𝒜 m x) = shiftZPow ℬ m (toFun x)
  /-- Exact preservation and reflection of the positive cone. -/
  mem_positiveCone_iff : ∀ x : GradedK0 𝒜, x ∈ positiveCone 𝒜 ↔ toFun x ∈ positiveCone ℬ

namespace OrderZEquiv

/-- Identity `OrderZEquiv`. -/
noncomputable def refl {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] : OrderZEquiv 𝒜 𝒜 where
  __ := AddEquiv.refl (GradedK0 𝒜)
  map_shiftZPow _ _ := rfl
  mem_positiveCone_iff _ := Iff.rfl

section

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {k' : Type uk'} [CommRing k'] {B : Type uB} [Ring B] [Algebra k' B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k' B} [GradedAlgebra ℬ]

/-- Inverse `OrderZEquiv`. -/
@[symm] noncomputable def symm (e : OrderZEquiv 𝒜 ℬ) : OrderZEquiv ℬ 𝒜 where
  __ := e.toAddEquiv.symm
  map_shiftZPow m y := e.toAddEquiv.injective <| by
    have h := e.map_shiftZPow m (e.toAddEquiv.symm y)
    simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, AddEquiv.coe_toEquiv,
      AddEquiv.apply_symm_apply] at h ⊢
    exact h.symm
  mem_positiveCone_iff y := by
    have h := e.mem_positiveCone_iff (e.toAddEquiv.symm y)
    simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, AddEquiv.coe_toEquiv,
      AddEquiv.apply_symm_apply] at h
    exact h.symm

/-- Every `OrderZEquiv 𝒜 ℬ` restricts to an additive monoid isomorphism
`positiveCone 𝒜 ≃+ positiveCone ℬ`. -/
noncomputable def toPositiveConeEquiv (e : OrderZEquiv 𝒜 ℬ) :
    positiveCone 𝒜 ≃+ positiveCone ℬ where
  toFun x := ⟨e.toAddEquiv x.1, (e.mem_positiveCone_iff x.1).mp x.2⟩
  invFun y := ⟨e.toAddEquiv.symm y.1,
    (e.mem_positiveCone_iff (e.toAddEquiv.symm y.1)).mpr (by simp [y.2])⟩
  left_inv x := Subtype.ext (e.toAddEquiv.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.toAddEquiv.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (e.toAddEquiv.map_add x.1 y.1)

/-- Evaluating `e.toPositiveConeEquiv` agrees with `e.toAddEquiv` on underlying elements. -/
@[simp, grind =] theorem coe_toPositiveConeEquiv (e : OrderZEquiv 𝒜 ℬ) (x : positiveCone 𝒜) :
    (e.toPositiveConeEquiv x : GradedK0 ℬ) = e.toAddEquiv x.1 := (rfl)

/-- `e.toPositiveConeEquiv` intertwines the $\mathbb{Z}$-shift actions on the positive cones. -/
theorem toPositiveConeEquiv_shift (e : OrderZEquiv 𝒜 ℬ) (m : ℤ) (x : positiveCone 𝒜) :
    e.toPositiveConeEquiv (positiveConeShift m x) =
      positiveConeShift m (e.toPositiveConeEquiv x) :=
  Subtype.ext (e.map_shiftZPow m x.1)

end

end OrderZEquiv
end GradedK0
end OrderZEquivDef
end Algebra

/-! ### 2. Vertex projectives and forward homomorphism `T_V →+ K_0^gr(L_k(V))^+` -/

namespace Quiver

section TalentedZEquiv

universe u₁ v₁ u₂ v₂

/-- A **$\mathbb{Z}$-equivariant additive monoid isomorphism** between talented monoids
`TalentedMonoid V` and `TalentedMonoid W`. -/
structure TalentedMonoid.ZEquiv (V : Type u₁) [Quiver.{v₁} V]
    (W : Type u₂) [Quiver.{v₂} W] extends TalentedMonoid V ≃+ TalentedMonoid W where
  /-- Compatibility with the $\mathbb{Z}$-shift actions. -/
  map_shift : ∀ (m : ℤ) (x : TalentedMonoid V),
    toFun (TalentedMonoid.shift m x) = TalentedMonoid.shift m (toFun x)

end TalentedZEquiv

namespace LeavittPathAlgebra

section VertexProjectives

universe uk u v

variable (k : Type uk) [CommRing k] {V : Type u} [Quiver.{v} V] [Finite V]

private lemma mul_vertex_of_mem_span {u : V} {x : LeavittPathAlgebra k V}
    (hx : x ∈ (Ideal.span {vertex k u} : Ideal (LeavittPathAlgebra k V))) :
    x * vertex k u = x := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx; rw [mul_assoc, vertex_mul_self]

/-- **Cuntz–Krieger direct-sum decomposition of vertex projectives**: at any regular vertex
`u : V`, `L_k(V) p_u` is graded-isomorphic to `⨁_{s : Star u} (L_k(V) p_{s.1}){1}`. -/
noncomputable def vertexProjectiveRegularIsoDirectSum {u : V} (hu : IsRegularVertex u) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    vertexModule k u ≅
      TauCeti.GradedModuleCat.directSumObj
        (fun s : Star u ↦ (vertexModule k s.1).shiftObj 1) := by
  classical
  intro _
  have _ : Finite (Star u) := hu.2
  let _ : Fintype (Star u) := Fintype.ofFinite (Star u)
  let A := LeavittPathAlgebra k V
  let M : Type (max uk u v) := (Ideal.span {vertex k u} : Ideal A)
  let F : Star u → Type (max uk u v) := fun s ↦ (Ideal.span {vertex k s.1} : Ideal A)
  let toFun : M →ₗ[A] DirectSum (Star u) F :=
    (DirectSum.linearEquivFunOnFintype A (Star u) F).symm.toLinearMap ∘ₗ
      LinearMap.pi fun s : Star u ↦
        ⟨⟨fun x ↦ ⟨x.1 * ghostArrow k s.2, Ideal.mem_span_singleton'.mpr
          ⟨x.1 * ghostArrow k s.2, by rw [mul_assoc, ghostArrow_mul_vertex]⟩⟩,
          fun x y ↦ Subtype.ext (add_mul x.1 y.1 _)⟩, fun a x ↦ Subtype.ext (mul_assoc a x.1 _)⟩
  let invFun : DirectSum (Star u) F →ₗ[A] M :=
    DirectSum.toModule A (Star u) M fun s : Star u ↦
      ⟨⟨fun y ↦ ⟨y.1 * arrow k s.2, Ideal.mem_span_singleton'.mpr
        ⟨y.1 * arrow k s.2, by rw [mul_assoc, arrow_mul_vertex]⟩⟩,
        fun y₁ y₂ ↦ Subtype.ext (add_mul y₁.1 y₂.1 _)⟩, fun a y ↦ Subtype.ext (mul_assoc a y.1 _)⟩
  have hcoord : ∀ (x : M) (s : Star u), ((toFun x) s).1 = x.1 * ghostArrow k s.2 := fun x s ↦
    congrArg Subtype.val <| congrFun
      ((DirectSum.linearEquivFunOnFintype A (Star u) F).apply_symm_apply
        (fun t : Star u ↦ (⟨x.1 * ghostArrow k t.2, Ideal.mem_span_singleton'.mpr
          ⟨x.1 * ghostArrow k t.2, by rw [mul_assoc, ghostArrow_mul_vertex]⟩⟩ : F t))) s
  have hinv : ∀ y : DirectSum (Star u) F, (invFun y).1 = ∑ s : Star u, (y s).1 * arrow k s.2 := by
    intro y
    conv_lhs => rw [(by simpa [DirectSum.lof_eq_of] using
      (DirectSum.sum_univ_of (β := F) y).symm :
        y = ∑ s : Star u, DirectSum.lof A (Star u) F s (y s))]
    rw [map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (DirectSum.toModule A (Star u) M _ (DirectSum.lof A (Star u) F s (y s))).1 = _
    rw [DirectSum.toModule_lof]; rfl
  have hleft : ∀ x : M, invFun (toFun x) = x := fun x ↦ Subtype.ext <| by
    rw [hinv]; simp_rw [hcoord, mul_assoc, ← Finset.mul_sum, ← vertex_eq_sum_star k hu]
    exact mul_vertex_of_mem_span k x.2
  have hright : ∀ y : DirectSum (Star u) F, toFun (invFun y) = y := fun y ↦ by
    ext s; rw [hcoord, hinv, Finset.sum_mul, Finset.sum_eq_single s]
    · rw [mul_assoc, arrow_mul_ghostArrow_self]; exact mul_vertex_of_mem_span k (y s).2
    · intro t _ hts; rw [mul_assoc, arrow_mul_ghostArrow_of_star_ne k t.2 s.2 hts, mul_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  let e : (vertexModule k u) ≃ₗ[A]
      (TauCeti.GradedModuleCat.directSumObj (fun s : Star u ↦ (vertexModule k s.1).shiftObj 1)) :=
    LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext hright) (LinearMap.ext hleft)
  refine TauCeti.GradedModuleCat.isoMk e fun p x ↦ ?_
  have hhom (w : V) : (Ideal.span {vertex k w} : Ideal A).IsHomogeneous (grade k V) :=
    Ideal.isHomogeneous_span_singleton (grade k V) ⟨0, vertex_mem_grade_zero k w⟩
  have hmemN : ∀ y : TauCeti.GradedModuleCat.directSumObj
      (fun s : Star u ↦ (vertexModule k s.1).shiftObj 1),
      y ∈ (TauCeti.GradedModuleCat.directSumObj
        (fun s : Star u ↦ (vertexModule k s.1).shiftObj 1)).grading.piece p ↔
        ∀ s : Star u, (y s).1 ∈ grade k V (p - 1) := fun y ↦ by
    change y ∈ (TauCeti.InternalGrading.directSum _).piece p ↔ _
    rw [TauCeti.InternalGrading.directSum_piece, TauCeti.InternalGrading.mem_directSumPiece_iff]
    refine forall_congr' fun s ↦ ?_
    rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff]
    exact TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff (hhom s.1)
  rw [TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff (hhom u), hmemN]
  refine ⟨fun hx s ↦ ?_, fun hex ↦ ?_⟩
  · change ((toFun x) s).1 ∈ grade k V (p - 1); rw [hcoord, sub_eq_add_neg]
    exact mul_mem_grade k V hx (ghostArrow_mem_grade_neg_one k s.2)
  · rw [show x.1 = ∑ s : Star u, ((toFun x) s).1 * arrow k s.2 from
      (congrArg Subtype.val (hleft x)).symm.trans (hinv (toFun x))]
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    exact (by omega : p - 1 + 1 = p) ▸ mul_mem_grade k V (hex s) (arrow_mem_grade_one k s.2)

private lemma splitK0_of_directSumObj {n : ℕ} (u : Fin n → V) (l : Fin n → ℤ) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    Algebra.GradedK0.of (grade k V)
        ⟨TauCeti.GradedModuleCat.directSumObj fun j ↦ (vertexModule k (u j)).shiftObj (l j),
          gradedFiniteProjectiveModules_directSumObj k u l⟩ =
      ∑ j : Fin n, Algebra.GradedK0.shiftZPow (grade k V) (l j)
        (Algebra.GradedK0.of (grade k V) (vertexProjective k (u j))) := by
  intro _
  let f : Fin n → (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory :=
    fun j ↦ ⟨(vertexModule k (u j)).shiftObj (l j),
      TauCeti.gradedFiniteProjectiveModules_shiftObj
        (gradedFiniteProjectiveModules_vertexModule k (u j)) (l j)⟩
  let _ : HasFiniteBiproducts (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory :=
    TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts
  let hIso : (⟨TauCeti.GradedModuleCat.directSumObj fun j ↦ (vertexModule k (u j)).shiftObj (l j),
        gradedFiniteProjectiveModules_directSumObj k u l⟩ :
      (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory) ≅ ⨁ f :=
    ObjectProperty.isoMk _
      (directSumObjIsoBiproduct k (fun j ↦ (f j).obj) ≪≫
        (finiteProjectiveBiproductIso k f).symm)
  have h1 : Algebra.GradedK0.of (grade k V)
      ⟨TauCeti.GradedModuleCat.directSumObj fun j ↦ (vertexModule k (u j)).shiftObj (l j),
        gradedFiniteProjectiveModules_directSumObj k u l⟩ =
      Algebra.GradedK0.of (grade k V) (⨁ f) :=
    TauCeti.SplitK0.of_congr.{max uk u v} hIso
  have h2 : Algebra.GradedK0.of (grade k V) (⨁ f) =
      ∑ j : Fin n, Algebra.GradedK0.of (grade k V) (f j) :=
    TauCeti.SplitK0.of_biproduct.{max uk u v} f
  rw [h1, h2]
  exact Finset.sum_congr rfl fun j _ ↦
    (Algebra.GradedK0.shiftZPow_of (grade k V) (l j) (vertexProjective k (u j))).symm

/-- Class relation in `Algebra.GradedK0 (grade k V)` at a regular vertex `u`. -/
theorem splitK0_of_vertexProjective_regular {u : V} (hu : IsRegularVertex u) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    Algebra.GradedK0.of (grade k V) (vertexProjective k u) =
      ∑ᶠ s : Star u,
        Algebra.GradedK0.shiftZPow (grade k V) 1
          (Algebra.GradedK0.of (grade k V) (vertexProjective k s.1)) := by
  classical
  intro _; have _ : Finite (Star u) := hu.2
  obtain ⟨n, ⟨eStar⟩⟩ := Finite.exists_equiv_fin (Star u)
  let _ : Fintype (Star u) := Fintype.ofFinite (Star u)
  rw [finsum_eq_sum_of_fintype]
  let f : Fin n → (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory :=
    fun i ↦ ⟨(vertexModule k (eStar.symm i).1).shiftObj 1,
      TauCeti.gradedFiniteProjectiveModules_shiftObj
        (gradedFiniteProjectiveModules_vertexModule k (eStar.symm i).1) 1⟩
  let _ : HasFiniteBiproducts (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory :=
    TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts
  let _ : HasFiniteBiproducts (TauCeti.GradedModuleCat.{max uk u v} (grade k V)) :=
    TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts
  let eIdx : TauCeti.GradedModuleCat.directSumObj
        (fun s : Star u ↦ (vertexModule k s.1).shiftObj 1) ≅
      TauCeti.GradedModuleCat.directSumObj (fun i : Fin n ↦ (f i).obj) := by
    let F1 : Star u → Type (max uk u v) := fun s ↦ (Ideal.span {vertex k s.1} : Ideal _)
    let F2 : Fin n → Type (max uk u v) :=
      fun i ↦ (Ideal.span {vertex k (eStar.symm i).1} : Ideal _)
    let toL : DirectSum (Star u) F1 →ₗ[LeavittPathAlgebra k V] DirectSum (Fin n) F2 :=
      (DirectSum.linearEquivFunOnFintype (LeavittPathAlgebra k V) (Fin n) F2).symm.toLinearMap ∘ₗ
        LinearMap.pi fun i : Fin n ↦ ⟨⟨fun x ↦ x (eStar.symm i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let invL : DirectSum (Fin n) F2 →ₗ[LeavittPathAlgebra k V] DirectSum (Star u) F1 :=
      DirectSum.toModule (LeavittPathAlgebra k V) (Fin n) (DirectSum (Star u) F1) fun i ↦
        DirectSum.lof (LeavittPathAlgebra k V) (Star u) F1 (eStar.symm i)
    have hto : ∀ (x : DirectSum (Star u) F1) (i : Fin n), toL x i = x (eStar.symm i) := fun x i ↦
      congrFun ((DirectSum.linearEquivFunOnFintype (LeavittPathAlgebra k V)
        (Fin n) F2).apply_symm_apply (fun j : Fin n ↦ x (eStar.symm j))) i
    have hinv_apply : ∀ (y : DirectSum (Fin n) F2) (i : Fin n),
        invL y (eStar.symm i) = y i := fun y i ↦ by
      conv_lhs => rw [(by simpa [DirectSum.lof_eq_of] using
        (DirectSum.sum_univ_of (β := F2) y).symm :
          y = ∑ j : Fin n, DirectSum.lof (LeavittPathAlgebra k V) (Fin n) F2 j (y j))]
      rw [map_sum]
      change DirectSum.component (LeavittPathAlgebra k V) (Star u) F1 (eStar.symm i)
        (∑ j : Fin n, invL (DirectSum.lof (LeavittPathAlgebra k V) (Fin n) F2 j (y j))) = y i
      rw [map_sum, Finset.sum_eq_single i]
      · change (DirectSum.toModule (LeavittPathAlgebra k V) (Fin n) (DirectSum (Star u) F1) _
          (DirectSum.lof (LeavittPathAlgebra k V) (Fin n) F2 i (y i))) (eStar.symm i) = y i
        rw [DirectSum.toModule_lof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
      · intro j _ hji
        change (DirectSum.toModule (LeavittPathAlgebra k V) (Fin n) (DirectSum (Star u) F1) _
          (DirectSum.lof (LeavittPathAlgebra k V) (Fin n) F2 j (y j))) (eStar.symm i) = 0
        rw [DirectSum.toModule_lof, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ (fun heq ↦ hji (eStar.symm.injective heq).symm)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    let eLin : DirectSum (Star u) F1 ≃ₗ[LeavittPathAlgebra k V] DirectSum (Fin n) F2 :=
      LinearEquiv.ofLinearMap toL invL
        (LinearMap.ext fun y ↦ by
          ext i; simp only [LinearMap.comp_apply, LinearMap.id_apply, hto, hinv_apply])
        (LinearMap.ext fun x ↦ by
          ext s; rw [(eStar.symm_apply_apply s).symm]
          simp only [LinearMap.comp_apply, LinearMap.id_apply, hinv_apply, hto])
    refine TauCeti.GradedModuleCat.isoMk eLin fun p x ↦ ?_
    change x ∈ (TauCeti.InternalGrading.directSum _).piece p ↔
      toL x ∈ (TauCeti.InternalGrading.directSum _).piece p
    rw [TauCeti.InternalGrading.directSum_piece, TauCeti.InternalGrading.directSum_piece,
      TauCeti.InternalGrading.mem_directSumPiece_iff,
      TauCeti.InternalGrading.mem_directSumPiece_iff]
    refine ⟨fun hx i ↦ by rw [hto]; exact hx (eStar.symm i), fun hx s ↦ ?_⟩
    have h := hx (eStar s); rw [hto] at h; exact (eStar.symm_apply_apply s) ▸ h
  have hIso : vertexProjective k u ≅ ⨁ f := ObjectProperty.isoMk _
    (vertexProjectiveRegularIsoDirectSum k hu ≪≫ eIdx ≪≫
      directSumObjIsoBiproduct k (fun i : Fin n ↦ (f i).obj) ≪≫
        (finiteProjectiveBiproductIso k f).symm)
  have h1 : Algebra.GradedK0.of (grade k V) (vertexProjective k u) =
      Algebra.GradedK0.of (grade k V) (⨁ f) :=
    TauCeti.SplitK0.of_congr.{max uk u v} hIso
  have h2 : Algebra.GradedK0.of (grade k V) (⨁ f) =
      ∑ i : Fin n, Algebra.GradedK0.of (grade k V) (f i) :=
    TauCeti.SplitK0.of_biproduct.{max uk u v} f
  rw [h1, h2, ← eStar.symm.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦
    (Algebra.GradedK0.shiftZPow_one_of (grade k V) (vertexProjective k (eStar.symm i).1)).symm

variable (V) in
/-- **Forward $\mathbb{Z}$-equivariant additive monoid homomorphism**
$T_V \to K_0^{\mathrm{gr}}(L_k(V))^+$, sending $[a_v(n)]$ to $[L_k(V) p_v \{n\}]$. -/
noncomputable def talentedToGradedK0PositiveCone :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    TalentedMonoid V →+ Algebra.GradedK0.positiveCone (grade k V) :=
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  TalentedMonoid.liftEquivariant
    (Algebra.GradedK0.positiveConeShift (𝒜 := grade k V))
    (Algebra.GradedK0.positiveConeShift_add (𝒜 := grade k V))
    (fun v ↦ ⟨Algebra.GradedK0.of (grade k V) (vertexProjective k v),
      Algebra.GradedK0.of_mem_positiveCone _⟩)
    (fun u hu ↦ by
      have _ : Finite (Star u) := hu.2
      apply Subtype.ext
      change Algebra.GradedK0.of (grade k V) (vertexProjective k u) =
        (Algebra.GradedK0.positiveCone (grade k V)).subtype
          (∑ᶠ s : Star u, Algebra.GradedK0.positiveConeShift 1
            ⟨Algebra.GradedK0.of (grade k V) (vertexProjective k s.1),
              Algebra.GradedK0.of_mem_positiveCone _⟩)
      rw [AddMonoidHom.map_finsum _ (Set.toFinite _)]
      exact splitK0_of_vertexProjective_regular k hu)

/-- Evaluation of `talentedToGradedK0PositiveCone` on a shifted generator. -/
@[simp]
theorem coe_talentedToGradedK0PositiveCone_of (v : V) (n : ℤ) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    (talentedToGradedK0PositiveCone k V (TalentedMonoid.of v n) :
        Algebra.GradedK0 (grade k V)) =
      Algebra.GradedK0.shiftZPow (grade k V) n
        (Algebra.GradedK0.of (grade k V) (vertexProjective k v)) := by
  intro _; rw [talentedToGradedK0PositiveCone]
  simp only [TalentedMonoid.liftEquivariant_of, Algebra.GradedK0.coe_positiveConeShift]

/-- `talentedToGradedK0PositiveCone` intertwines `TalentedMonoid.shift m` with
`Algebra.GradedK0.positiveConeShift m`. -/
theorem talentedToGradedK0PositiveCone_shift (m : ℤ) (x : TalentedMonoid V) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    talentedToGradedK0PositiveCone k V (TalentedMonoid.shift m x) =
      Algebra.GradedK0.positiveConeShift m (talentedToGradedK0PositiveCone k V x) := by
  intro _; exact TalentedMonoid.liftEquivariant_shift _ _ _ _ m x

end VertexProjectives

/-! ### 3. Ara–Hazrat–Li–Sims isomorphism $T_V \cong K_0^{\mathrm{gr}}(L_k(V))^+$ -/

section AraHazratLiSims

universe uk u v

section LinearAlgHelpers

private lemma exists_fin_rank_factorization_of_idempotent {k : Type uk} [Field k] {ι : Type*}
    [Fintype ι] {E : Matrix ι ι k} (hE : E * E = E) :
    ∃ (r : ℕ) (U : Matrix ι (Fin r) k) (V' : Matrix (Fin r) ι k),
      U * V' = E ∧ V' * U = 1 := by
  classical
  let T : (ι → k) →ₗ[k] (ι → k) := Matrix.toLin' E
  let r : ℕ := Module.finrank k (LinearMap.range T)
  let B := Module.finBasis k (LinearMap.range T)
  let incl : (Fin r → k) →ₗ[k] (ι → k) :=
    (LinearMap.range T).subtype ∘ₗ (B.equivFun).symm.toLinearMap
  let proj : (ι → k) →ₗ[k] (Fin r → k) := (B.equivFun).toLinearMap ∘ₗ T.rangeRestrict
  have hUV : incl ∘ₗ proj = T := by
    apply LinearMap.ext; intro x; ext i
    dsimp only [incl, proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact congrFun (congrArg Subtype.val ((B.equivFun).symm_apply_apply (T.rangeRestrict x))) i
  have hVU : proj ∘ₗ incl = LinearMap.id := by
    apply LinearMap.ext; intro v; ext j
    dsimp only [incl, proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
    obtain ⟨w, hw⟩ := ((B.equivFun).symm v).2
    have hT : T.rangeRestrict (((B.equivFun).symm v : LinearMap.range T) : ι → k) =
        (B.equivFun).symm v := by
      apply Subtype.ext; change T (((B.equivFun).symm v : LinearMap.range T) : ι → k) = _
      rw [← hw]; change (Matrix.toLin' E ∘ₗ Matrix.toLin' E) w = Matrix.toLin' E w
      rw [← Matrix.toLin'_mul, hE]
    exact congrFun (by rw [Submodule.coe_subtype, hT, B.equivFun.apply_symm_apply] :
      B.equivFun (T.rangeRestrict ((LinearMap.range T).subtype ((B.equivFun).symm v))) = v) j
  refine ⟨r, LinearMap.toMatrix' incl, LinearMap.toMatrix' proj, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hUV, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, hVU, LinearMap.toMatrix'_id]

private lemma finrank_range_mul_comm_of_idempotent {k : Type uk} [Field k] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (U : Matrix ι₁ ι₂ k) (V' : Matrix ι₂ ι₁ k)
    (h1 : (U * V') * (U * V') = U * V') (h2 : (V' * U) * (V' * U) = V' * U) :
    Module.finrank k (LinearMap.range (Matrix.toLin' (U * V'))) =
      Module.finrank k (LinearMap.range (Matrix.toLin' (V' * U))) := by
  let A := Matrix.toLin' U; let B := Matrix.toLin' V'
  have hAB : LinearMap.range (Matrix.toLin' (U * V')) = LinearMap.range (A ∘ₗ B) := by
    rw [Matrix.toLin'_mul]
  have hBA : LinearMap.range (Matrix.toLin' (V' * U)) = LinearMap.range (B ∘ₗ A) := by
    rw [Matrix.toLin'_mul]
  rw [hAB, hBA]
  let e : LinearMap.range (A ∘ₗ B) ≃ₗ[k] LinearMap.range (B ∘ₗ A) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨B z, by obtain ⟨w, rfl⟩ := hz; exact ⟨B w, rfl⟩⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨A y, by obtain ⟨w, rfl⟩ := hy; exact ⟨A w, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add B _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul B c _)
      left_inv := fun ⟨z, ⟨w, hw⟩⟩ ↦ Subtype.ext <| by
        subst hw; change (Matrix.toLin' U ∘ₗ Matrix.toLin' V')
          ((Matrix.toLin' U ∘ₗ Matrix.toLin' V') w) = (Matrix.toLin' U ∘ₗ Matrix.toLin' V') w
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul_apply, h1]
      right_inv := fun ⟨y, ⟨w, hw⟩⟩ ↦ Subtype.ext <| by
        subst hw; change (Matrix.toLin' V' ∘ₗ Matrix.toLin' U)
          ((Matrix.toLin' V' ∘ₗ Matrix.toLin' U) w) = (Matrix.toLin' V' ∘ₗ Matrix.toLin' U) w
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul_apply, h2] }
  exact e.finrank_eq

private lemma path_isSink_start {V : Type u} [Quiver.{v} V] {a b : V}
    (ha : TauCeti.Quiver.IsSink a) (p : Path a b) : a = b := by
  induction p with
  | nil => rfl
  | @cons x y _ e ih =>
    subst ih
    exact False.elim (((TauCeti.Quiver.isSink_iff a).mp ha y).false e)

private lemma path_isSink_self_eq_nil {V : Type u} [Quiver.{v} V] {a : V}
    (ha : TauCeti.Quiver.IsSink a) (p : Path a a) : p = .nil := by
  cases p with
  | nil => rfl
  | cons p' e =>
    exact False.elim (((TauCeti.Quiver.isSink_iff a).mp ha a).false
      ((path_isSink_start ha p') ▸ e))

end LinearAlgHelpers

section MainIsomorphism

private lemma exists_iso_directSumObj_vertexModule (k : Type uk) [Field k] {V : Type u}
    [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (P : (let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
      (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory)) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    ∃ (K : ℕ) (u : Fin K → V) (l : Fin K → ℤ),
      Nonempty (P.obj ≅ TauCeti.GradedModuleCat.directSumObj
        (fun j : Fin K ↦ (vertexModule k (u j)).shiftObj (l j))) := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  obtain ⟨m, N, ⟨ret⟩⟩ := exists_uniformFree_retract k P
  let E := homToBlockMat k (ret.r ≫ ret.i)
  obtain ⟨M, hNM, Z, hZ⟩ := exists_pad_family_mem_range_coveringTruncAlgHom k (ι := Fin m × Fin m) N
    (fun p ↦ E p.1 p.2) (fun p i j ↦ homToBlockMat_mem_grade k (ret.r ≫ ret.i) p.1 p.2 i j)
  let ret' := ret.trans (uniformFreePadRetract k m hNM)
  let Ecov : Matrix (Fin m) (Fin m) (LeavittPathAlgebra k (CoveringTrunc V M)) :=
    Matrix.of fun a b ↦ Z (a, b)
  have hEcov_map : Ecov.map (coveringTruncAlgHom k M) = homToBlockMat k (ret'.r ≫ ret'.i) := by
    ext a b i j
    change coveringTruncAlgHom k M (Z (a, b)) i j = _
    rw [hZ (a, b)]
    have hpad := homToBlockMat_uniformFreePad k hNM (ret.r ≫ ret.i)
    have hrr : ret'.r ≫ ret'.i =
        (uniformFreePadRetract k m hNM).r ≫ (ret.r ≫ ret.i) ≫
          (uniformFreePadRetract k m hNM).i := by
      simp only [ret', Retract.trans, Category.assoc]
    rw [hrr, hpad]
    rfl
  have hEcov_idem : Ecov * Ecov = Ecov := by
    have hmap : (Ecov * Ecov).map (coveringTruncAlgHom k M) =
        Ecov.map (coveringTruncAlgHom k M) := by
      rw [show (Ecov * Ecov).map (coveringTruncAlgHom k M) =
          Ecov.map (coveringTruncAlgHom k M) * Ecov.map (coveringTruncAlgHom k M) from by
        ext a c; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]]
      rw [hEcov_map, ← homToBlockMat_comp, Category.assoc, ← Category.assoc ret'.i, ret'.retract,
        Category.id_comp]
    ext a b
    exact coveringTruncAlgHom_injective k M (congrFun (congrFun hmap a) b)
  let hacyc := CoveringTrunc.isAcyclic (V := V) (N := M)
  let Sink := {s : CoveringTrunc V M // TauCeti.Quiver.IsSink s}
  let _ : Fintype Sink := Fintype.ofFinite Sink
  let _ : DecidableEq Sink := Classical.decEq Sink
  let _ : ∀ s : Sink, Fintype (SinkEndingPath s) :=
    fun s ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s)
  let _ : ∀ s : Sink, DecidableEq (SinkEndingPath s) := fun s ↦ Classical.decEq _
  let Φ := acyclicMatrixAlgEquiv k (V := CoveringTrunc V M) hacyc
  let B (s : Sink) : Matrix (Fin m × SinkEndingPath s) (Fin m × SinkEndingPath s) k :=
    Matrix.of fun (a, p) (b, q) ↦ Φ (Ecov a b) s p q
  have hB_idem : ∀ s : Sink, B s * B s = B s := fun s ↦ by
    ext ⟨a, p⟩ ⟨b, q⟩
    simp only [B, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    calc ∑ c : Fin m, ∑ r : SinkEndingPath s, Φ (Ecov a c) s p r * Φ (Ecov c b) s r q
        = ∑ c : Fin m, (Φ (Ecov a c) s * Φ (Ecov c b) s) p q :=
          Finset.sum_congr rfl fun c _ ↦ rfl
      _ = Φ (∑ c : Fin m, Ecov a c * Ecov c b) s p q := by
          simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, Matrix.sum_apply]
      _ = Φ ((Ecov * Ecov) a b) s p q := rfl
      _ = Φ (Ecov a b) s p q := by rw [hEcov_idem]
  choose r U V' hUV hVU using fun s : Sink ↦ exists_fin_rank_factorization_of_idempotent (hB_idem s)
  let K : ℕ := ∑ s : Sink, r s
  let eIdx : Fin K ≃ Σ s : Sink, Fin (r s) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp [K])).symm
  let xOf : Fin K → CoveringTrunc V M := fun j ↦ (eIdx j).1.1
  let e₀ (s : Sink) : SinkEndingPath s := ⟨s.1, .nil⟩
  let Pcov : Matrix (Fin m) (Fin K) (LeavittPathAlgebra k (CoveringTrunc V M)) :=
    Matrix.of fun a j ↦ Φ.symm (Pi.single (eIdx j).1 (Matrix.of fun p q ↦
      if q = e₀ (eIdx j).1 then U (eIdx j).1 (a, p) (eIdx j).2 else 0))
  let Qcov : Matrix (Fin K) (Fin m) (LeavittPathAlgebra k (CoveringTrunc V M)) :=
    Matrix.of fun j b ↦ Φ.symm (Pi.single (eIdx j).1 (Matrix.of fun p q ↦
      if p = e₀ (eIdx j).1 then V' (eIdx j).1 (eIdx j).2 (b, q) else 0))
  let Dcov : Matrix (Fin K) (Fin K) (LeavittPathAlgebra k (CoveringTrunc V M)) :=
    Matrix.diagonal fun j ↦ vertex k (xOf j)
  have hPQ : Pcov * Qcov = Ecov := by
    ext a b; apply Φ.injective; funext s; ext p q
    change Φ (∑ j : Fin K, Pcov a j * Qcov j b) s p q = Φ (Ecov a b) s p q
    rw [map_sum, Finset.sum_apply, Matrix.sum_apply]
    simp_rw [map_mul, Pi.mul_apply]
    rw [← eIdx.symm.sum_comp, Fintype.sum_sigma]
    have hsum : (∑ x : Sink, ∑ l : Fin (r x),
          (Φ (Pcov a (eIdx.symm ⟨x, l⟩)) s * Φ (Qcov (eIdx.symm ⟨x, l⟩) b) s) p q) =
        ∑ l : Fin (r s),
          (Φ (Pcov a (eIdx.symm ⟨s, l⟩)) s * Φ (Qcov (eIdx.symm ⟨s, l⟩) b) s) p q := by
      rw [Finset.sum_eq_single s]
      · intro s' _ hs'; refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hP : Φ (Pcov a (eIdx.symm ⟨s', l⟩)) s = 0 := by
          change Φ (Φ.symm (Pi.single (eIdx (eIdx.symm ⟨s', l⟩)).1 _)) s = 0
          rw [Φ.apply_symm_apply, eIdx.apply_symm_apply, Pi.single_eq_of_ne hs'.symm]
        rw [hP, zero_mul, Matrix.zero_apply]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hsum]
    have hinner : (∑ l : Fin (r s),
          (Φ (Pcov a (eIdx.symm ⟨s, l⟩)) s * Φ (Qcov (eIdx.symm ⟨s, l⟩) b) s) p q) =
        ∑ l : Fin (r s), U s (a, p) l * V' s l (b, q) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hP : Φ (Pcov a (eIdx.symm ⟨s, l⟩)) s =
          Matrix.of fun p' q' ↦ if q' = e₀ s then U s (a, p') l else 0 := by
        change Φ (Φ.symm (Pi.single (eIdx (eIdx.symm ⟨s, l⟩)).1 (Matrix.of fun p' q' ↦
          if q' = e₀ (eIdx (eIdx.symm ⟨s, l⟩)).1 then
            U (eIdx (eIdx.symm ⟨s, l⟩)).1 (a, p') (eIdx (eIdx.symm ⟨s, l⟩)).2 else 0))) s = _
        rw [Φ.apply_symm_apply, eIdx.apply_symm_apply, Pi.single_eq_same]
      have hQ : Φ (Qcov (eIdx.symm ⟨s, l⟩) b) s =
          Matrix.of fun p' q' ↦ if p' = e₀ s then V' s l (b, q') else 0 := by
        change Φ (Φ.symm (Pi.single (eIdx (eIdx.symm ⟨s, l⟩)).1 (Matrix.of fun p' q' ↦
          if p' = e₀ (eIdx (eIdx.symm ⟨s, l⟩)).1 then
            V' (eIdx (eIdx.symm ⟨s, l⟩)).1 (eIdx (eIdx.symm ⟨s, l⟩)).2 (b, q') else 0))) s = _
        rw [Φ.apply_symm_apply, eIdx.apply_symm_apply, Pi.single_eq_same]
      rw [hP, hQ, Matrix.mul_apply, Finset.sum_eq_single (e₀ s)]
      · simp [Matrix.of_apply]
      · intro r' _ hr'; simp [Matrix.of_apply, hr']
      · intro hr; exact absurd (Finset.mem_univ (e₀ s)) hr
    rw [hinner]
    change (U s * V' s) (a, p) (b, q) = B s (a, p) (b, q)
    rw [hUV s]
  have hQP : Qcov * Pcov = Dcov := by
    ext j₁ j₂; apply Φ.injective; funext s; ext p q
    change Φ (∑ b : Fin m, Qcov j₁ b * Pcov b j₂) s p q = Φ (Dcov j₁ j₂) s p q
    rw [map_sum, Finset.sum_apply, Matrix.sum_apply]
    simp_rw [map_mul, Pi.mul_apply]
    rcases h1 : eIdx j₁ with ⟨s₁, l₁⟩
    rcases h2 : eIdx j₂ with ⟨s₂, l₂⟩
    by_cases hs1 : s = s₁
    · subst hs1
      by_cases hs2 : s = s₂
      · subst hs2
        have hLHS : (∑ b : Fin m, (Φ (Qcov j₁ b) s * Φ (Pcov b j₂) s) p q) =
            if p = e₀ s ∧ q = e₀ s then (V' s * U s) l₁ l₂ else 0 := by
          by_cases hpq : p = e₀ s ∧ q = e₀ s
          · rw [ite_eq_left hpq]; rcases hpq with ⟨rfl, rfl⟩
            simp only [Matrix.mul_apply]
            have hterm : ∀ b : Fin m,
                (∑ r' : SinkEndingPath s, Φ (Qcov j₁ b) s (e₀ s) r' *
                  Φ (Pcov b j₂) s r' (e₀ s)) =
                ∑ r' : SinkEndingPath s, V' s l₁ (b, r') * U s (b, r') l₂ := fun b ↦ by
              refine Finset.sum_congr rfl fun r' _ ↦ ?_
              have hQ : Φ (Qcov j₁ b) s (e₀ s) r' = V' s l₁ (b, r') := by
                change (Φ (Φ.symm (Pi.single (eIdx j₁).1 (Matrix.of fun p q ↦
                  if p = e₀ (eIdx j₁).1 then V' (eIdx j₁).1 (eIdx j₁).2 (b, q) else 0))) s)
                  (e₀ s) r' = _
                rw [Φ.apply_symm_apply, h1, Pi.single_eq_same]; simp [Matrix.of_apply]
              have hP : Φ (Pcov b j₂) s r' (e₀ s) = U s (b, r') l₂ := by
                change (Φ (Φ.symm (Pi.single (eIdx j₂).1 (Matrix.of fun p q ↦
                  if q = e₀ (eIdx j₂).1 then U (eIdx j₂).1 (b, p) (eIdx j₂).2 else 0))) s)
                  r' (e₀ s) = _
                rw [Φ.apply_symm_apply, h2, Pi.single_eq_same]; simp [Matrix.of_apply]
              rw [hQ, hP]
            simp_rw [hterm]
            exact (Fintype.sum_prod_type fun x : Fin m × SinkEndingPath s ↦
              V' s l₁ x * U s x l₂).symm
          · rw [ite_eq_right hpq]; refine Finset.sum_eq_zero fun b _ ↦ ?_
            rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r' _ ↦ ?_
            have hQ : Φ (Qcov j₁ b) s p r' = if p = e₀ s then V' s l₁ (b, r') else 0 := by
              change (Φ (Φ.symm (Pi.single (eIdx j₁).1 (Matrix.of fun p' q' ↦
                if p' = e₀ (eIdx j₁).1 then V' (eIdx j₁).1 (eIdx j₁).2 (b, q') else 0))) s)
                p r' = _
              rw [Φ.apply_symm_apply, h1, Pi.single_eq_same]; rfl
            have hP : Φ (Pcov b j₂) s r' q = if q = e₀ s then U s (b, r') l₂ else 0 := by
              change (Φ (Φ.symm (Pi.single (eIdx j₂).1 (Matrix.of fun p' q' ↦
                if q' = e₀ (eIdx j₂).1 then U (eIdx j₂).1 (b, p') (eIdx j₂).2 else 0))) s)
                r' q = _
              rw [Φ.apply_symm_apply, h2, Pi.single_eq_same]; rfl
            rw [hQ, hP]
            by_cases hp : p = e₀ s
            · rw [ite_eq_right (fun hq ↦ hpq ⟨hp, hq⟩), mul_zero]
            · rw [ite_eq_right hp, zero_mul]
        rw [hLHS]
        by_cases hj : j₁ = j₂
        · subst hj
          have hl : l₁ = l₂ := eq_of_heq (Sigma.mk.inj (h1.symm.trans h2)).2
          subst hl
          rw [show Dcov j₁ j₁ = vertex k s.1 from by simp [Dcov, xOf, h1]]
          rw [acyclicMatrixAlgEquiv_vertex_apply]
          by_cases hpq : p = e₀ s ∧ q = e₀ s
          · rw [ite_eq_left hpq, ite_eq_left ⟨hpq.1.trans hpq.2.symm, by rw [hpq.1]⟩,
              hVU s, Matrix.one_apply_eq]
          · rw [ite_eq_right hpq, ite_eq_right]
            rintro ⟨rfl, hps⟩; apply hpq
            cases p with
            | mk v γ =>
              dsimp only at hps; subst hps
              have heq : (⟨s.1, γ⟩ : SinkEndingPath s) = e₀ s :=
                Sigma.ext rfl (heq_of_eq (path_isSink_self_eq_nil s.2 γ))
              exact ⟨heq, heq⟩
        · have hl : l₁ ≠ l₂ := fun hl ↦ hj (eIdx.injective (h1.trans (by subst hl; exact h2.symm)))
          rw [show Dcov j₁ j₂ = 0 from Matrix.diagonal_apply_ne _ hj, map_zero, Pi.zero_apply,
            Matrix.zero_apply]
          split_ifs
          · rw [hVU s, Matrix.one_apply_ne hl]
          · rfl
      · have hLHS : (∑ b : Fin m, (Φ (Qcov j₁ b) s * Φ (Pcov b j₂) s) p q) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hP : Φ (Pcov b j₂) s = 0 := by
            change Φ (Φ.symm (Pi.single (eIdx j₂).1 _)) s = 0
            rw [Φ.apply_symm_apply, h2, Pi.single_eq_of_ne hs2]
          rw [hP, mul_zero, Matrix.zero_apply]
        have hj : j₁ ≠ j₂ := fun hj ↦ hs2 (by subst hj; exact congrArg Sigma.fst (h1.symm.trans h2))
        rw [hLHS, show Dcov j₁ j₂ = 0 from Matrix.diagonal_apply_ne _ hj, map_zero, Pi.zero_apply,
          Matrix.zero_apply]
    · have hLHS : (∑ b : Fin m, (Φ (Qcov j₁ b) s * Φ (Pcov b j₂) s) p q) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hQ : Φ (Qcov j₁ b) s = 0 := by
          change Φ (Φ.symm (Pi.single (eIdx j₁).1 _)) s = 0
          rw [Φ.apply_symm_apply, h1, Pi.single_eq_of_ne hs1]
        rw [hQ, zero_mul, Matrix.zero_apply]
      rw [hLHS]
      by_cases hj : j₁ = j₂
      · subst hj
        rw [show Dcov j₁ j₁ = vertex k s₁.1 from by simp [Dcov, xOf, h1]]
        rw [acyclicMatrixAlgEquiv_vertex_apply, ite_eq_right]
        rintro ⟨_, hp1⟩
        exact hs1 (Subtype.ext (path_isSink_start s₁.2 (hp1 ▸ p.2)).symm)
      · rw [show Dcov j₁ j₂ = 0 from Matrix.diagonal_apply_ne _ hj, map_zero, Pi.zero_apply,
          Matrix.zero_apply]
  let c := coveringTruncAlgHom k (V := V) M
  let Pmat := Pcov.map c
  let Qmat := Qcov.map c
  have hPmem : ∀ a j i' j', Pmat a j i' j' ∈ grade k V ((i'.1 : ℤ) - (j'.1 : ℤ)) :=
    fun a j i' j' ↦ coveringTruncAlgHom_mem_grade k M (Pcov a j) i' j'
  have hQmem : ∀ j b i' j', Qmat j b i' j' ∈ grade k V ((i'.1 : ℤ) - (j'.1 : ℤ)) :=
    fun j b i' j' ↦ coveringTruncAlgHom_mem_grade k M (Qcov j b) i' j'
  let pHom := blockMatToHom k Pmat hPmem
  let qHom := blockMatToHom k Qmat hQmem
  obtain ⟨retQ, hretQ⟩ := vertexSum_retract k (V := V) xOf
  have hDcov_idem : Dcov * Dcov = Dcov := by
    ext j₁ j₂; by_cases hj : j₁ = j₂
    · subst hj; simp [Dcov, vertex_mul_self]
    · simp [Dcov, hj]
  have hpDq : pHom ≫ (retQ.r ≫ retQ.i) ≫ qHom = ret'.r ≫ ret'.i := by
    apply homToBlockMat_injective k
    rw [homToBlockMat_comp, homToBlockMat_comp, homToBlockMat_blockMatToHom,
      homToBlockMat_blockMatToHom, hretQ, ← hEcov_map]
    have hmul : Pmat * (Dcov.map c * Qmat) = (Pcov * Dcov * Qcov).map c := by
      ext a b
      simp only [Pmat, Qmat, Matrix.mul_assoc, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    have heq : Pcov * Dcov * Qcov = Ecov := by
      rw [← hQP, ← Matrix.mul_assoc, hPQ, Matrix.mul_assoc, hPQ, hEcov_idem]
    exact hmul.trans (congrArg (Matrix.map · c) heq)
  have hqEp : qHom ≫ (ret'.r ≫ ret'.i) ≫ pHom = retQ.r ≫ retQ.i := by
    apply homToBlockMat_injective k
    rw [homToBlockMat_comp, homToBlockMat_comp, homToBlockMat_blockMatToHom,
      homToBlockMat_blockMatToHom, ← hEcov_map, hretQ]
    have hmul : Qmat * (Ecov.map c * Pmat) = (Qcov * Ecov * Pcov).map c := by
      ext j₁ j₂
      simp only [Pmat, Qmat, Matrix.mul_assoc, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    have heq : Qcov * Ecov * Pcov = Dcov := by
      rw [← hPQ, ← Matrix.mul_assoc, hQP, Matrix.mul_assoc, hQP, hDcov_idem]
    exact hmul.trans (congrArg (Matrix.map · c) heq)
  refine ⟨K, fun j ↦ (xOf j).vertex, fun j ↦ (xOf j).level, ⟨{
    hom := ret'.i ≫ pHom ≫ retQ.r
    inv := retQ.i ≫ qHom ≫ ret'.r
    hom_inv_id := by
      calc (ret'.i ≫ pHom ≫ retQ.r) ≫ (retQ.i ≫ qHom ≫ ret'.r)
          = ret'.i ≫ (pHom ≫ (retQ.r ≫ retQ.i) ≫ qHom) ≫ ret'.r := by simp only [Category.assoc]
        _ = ret'.i ≫ (ret'.r ≫ ret'.i) ≫ ret'.r := by rw [hpDq]
        _ = (ret'.i ≫ ret'.r) ≫ (ret'.i ≫ ret'.r) := by simp only [Category.assoc]
        _ = 𝟙 P.obj := by rw [ret'.retract, Category.id_comp]
    inv_hom_id := by
      calc (retQ.i ≫ qHom ≫ ret'.r) ≫ (ret'.i ≫ pHom ≫ retQ.r)
          = retQ.i ≫ (qHom ≫ (ret'.r ≫ ret'.i) ≫ pHom) ≫ retQ.r := by simp only [Category.assoc]
        _ = retQ.i ≫ (retQ.r ≫ retQ.i) ≫ retQ.r := by rw [hqEp]
        _ = (retQ.i ≫ retQ.r) ≫ (retQ.i ≫ retQ.r) := by simp only [Category.assoc]
        _ = 𝟙 _ := by rw [retQ.retract, Category.id_comp] }⟩⟩

private lemma exists_fin_sum_talentedOf {V : Type u} [Quiver.{v} V] (x : TalentedMonoid V) :
    ∃ (K : ℕ) (u : Fin K → V) (l : Fin K → ℤ),
      x = ∑ i : Fin K, TalentedMonoid.of (u i) (l i) := by
  obtain ⟨f, rfl⟩ := TalentedMonoid.mk_surjective x
  induction f using Finsupp.induction with
  | zero => exact ⟨0, finZeroElim, finZeroElim, by simp⟩
  | single_add p c f' _ _ ih =>
    obtain ⟨K, u, l, hih⟩ := ih
    rw [map_add, hih]
    have hstep : ∀ n : ℕ, ∃ (K' : ℕ) (u' : Fin K' → V) (l' : Fin K' → ℤ),
        TalentedMonoid.mk (Finsupp.single p n) + ∑ i : Fin K, TalentedMonoid.of (u i) (l i) =
          ∑ i : Fin K', TalentedMonoid.of (u' i) (l' i) := by
      intro n; induction n with
      | zero => exact ⟨K, u, l, by simp⟩
      | succ n ihn =>
        obtain ⟨K', u', l', hK'⟩ := ihn
        refine ⟨K' + 1, Fin.snoc u' p.1, Fin.snoc l' p.2, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [← hK', Finsupp.single_add p n 1, map_add, TalentedMonoid.mk_single_one, add_assoc,
          add_comm (TalentedMonoid.of p.1 p.2), ← add_assoc]
    exact hstep c

/-- **Surjectivity of $T_V \to K_0^{\mathrm{gr}}(L_k(V))^+$** (Ara–Hazrat–Li–Sims) over any
field `k` and finite quiver `V`. -/
theorem talentedToGradedK0PositiveCone_surjective (k : Type uk) [Field k] (V : Type u)
    [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)] :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    Function.Surjective (talentedToGradedK0PositiveCone k V) := by
  intro _ y
  obtain ⟨P, hP⟩ := Algebra.GradedK0.mem_positiveCone_iff.mp y.2
  obtain ⟨K, u, l, ⟨e⟩⟩ := exists_iso_directSumObj_vertexModule k P
  refine ⟨∑ j : Fin K, TalentedMonoid.of (u j) (l j), Subtype.ext ?_⟩
  rw [hP, map_sum]
  change (Algebra.GradedK0.positiveCone (grade k V)).subtype
    (∑ j : Fin K, talentedToGradedK0PositiveCone k V (TalentedMonoid.of (u j) (l j))) = _
  rw [map_sum]
  simp_rw [AddSubmonoid.coe_subtype, coe_talentedToGradedK0PositiveCone_of]
  rw [← splitK0_of_directSumObj k u l]
  exact TauCeti.SplitK0.of_congr.{max uk u v} (ObjectProperty.isoMk _ e.symm)

/-- **Injectivity of $T_V \to K_0^{\mathrm{gr}}(L_k(V))^+$** (Ara–Hazrat–Li–Sims) over any field
`k` and finite quiver `V`. -/
theorem talentedToGradedK0PositiveCone_injective (k : Type uk) [Field k] (V : Type u)
    [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)] :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    Function.Injective (talentedToGradedK0PositiveCone k V) := by
  intro _ x y hxy
  obtain ⟨K₁, u₁, l₁, rfl⟩ := exists_fin_sum_talentedOf x
  obtain ⟨K₂, u₂, l₂, rfl⟩ := exists_fin_sum_talentedOf y
  have hxy' :
      ∑ i : Fin K₁, (Algebra.GradedK0.shiftZPow (grade k V) (l₁ i))
        (Algebra.GradedK0.of (grade k V) (vertexProjective k (u₁ i))) =
      ∑ j : Fin K₂, (Algebra.GradedK0.shiftZPow (grade k V) (l₂ j))
        (Algebra.GradedK0.of (grade k V) (vertexProjective k (u₂ j))) := by
    have h := congrArg (Algebra.GradedK0.positiveCone (grade k V)).subtype hxy
    simp only [map_sum, AddSubmonoid.coe_subtype, coe_talentedToGradedK0PositiveCone_of] at h
    exact h
  let P₁ : (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory :=
    ⟨TauCeti.GradedModuleCat.directSumObj fun i ↦ (vertexModule k (u₁ i)).shiftObj (l₁ i),
      gradedFiniteProjectiveModules_directSumObj k u₁ l₁⟩
  let P₂ : (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory :=
    ⟨TauCeti.GradedModuleCat.directSumObj fun j ↦ (vertexModule k (u₂ j)).shiftObj (l₂ j),
      gradedFiniteProjectiveModules_directSumObj k u₂ l₂⟩
  have hSplit : Algebra.GradedK0.of (grade k V) P₁ = Algebra.GradedK0.of (grade k V) P₂ := by
    rw [splitK0_of_directSumObj, splitK0_of_directSumObj]; exact hxy'
  obtain ⟨T, ⟨hIsoT⟩⟩ := (TauCeti.SplitK0.of_eq_of_iff.{max uk u v}).mp hSplit
  obtain ⟨K₃, u₃, l₃, ⟨eT⟩⟩ := exists_iso_directSumObj_vertexModule k T
  let M : ℕ := max (∑ i : Fin K₁, (l₁ i).natAbs)
    (max (∑ j : Fin K₂, (l₂ j).natAbs) (∑ r : Fin K₃, (l₃ r).natAbs))
  have hbd₁ : ∀ i : Fin K₁, (l₁ i).natAbs ≤ M := fun i ↦
    (Finset.single_le_sum (f := fun a ↦ (l₁ a).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans (le_max_left _ _)
  have hbd₂ : ∀ j : Fin K₂, (l₂ j).natAbs ≤ M := fun j ↦
    ((Finset.single_le_sum (f := fun b ↦ (l₂ b).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hbd₃ : ∀ r : Fin K₃, (l₃ r).natAbs ≤ M := fun r ↦
    ((Finset.single_le_sum (f := fun c ↦ (l₃ c).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ r)).trans (le_max_right _ _)).trans (le_max_right _ _)
  let xOf₁ : Fin K₁ → CoveringTrunc V M :=
    fun i ↦ CoveringTrunc.ofVertexLevel (u₁ i) (l₁ i) (hbd₁ i)
  let xOf₂ : Fin K₂ → CoveringTrunc V M :=
    fun j ↦ CoveringTrunc.ofVertexLevel (u₂ j) (l₂ j) (hbd₂ j)
  let xOf₃ : Fin K₃ → CoveringTrunc V M :=
    fun r ↦ CoveringTrunc.ofVertexLevel (u₃ r) (l₃ r) (hbd₃ r)
  let xOf₁₃ : Fin (K₁ + K₃) → CoveringTrunc V M := Sum.elim xOf₁ xOf₃ ∘ finSumFinEquiv.symm
  let xOf₂₃ : Fin (K₂ + K₃) → CoveringTrunc V M := Sum.elim xOf₂ xOf₃ ∘ finSumFinEquiv.symm
  obtain ⟨ret₁, hret₁⟩ := vertexSum_retract k (V := V) xOf₁₃
  obtain ⟨ret₂, hret₂⟩ := vertexSum_retract k (V := V) xOf₂₃
  obtain ⟨fHom, gHom, hfg, hgf⟩ :
      ∃ (fHom : uniformFree k (V := V) (K₁ + K₃) M ⟶ uniformFree k (V := V) (K₂ + K₃) M)
        (gHom : uniformFree k (V := V) (K₂ + K₃) M ⟶ uniformFree k (V := V) (K₁ + K₃) M),
        fHom ≫ gHom = ret₁.r ≫ ret₁.i ∧ gHom ≫ fHom = ret₂.r ≫ ret₂.i := by
    let Tdir := TauCeti.GradedModuleCat.directSumObj
      (fun r : Fin K₃ ↦ (vertexModule k (u₃ r)).shiftObj (l₃ r))
    have hEq₁ : TauCeti.GradedModuleCat.directSumObj
          (fun a : Fin (K₁ + K₃) ↦ (vertexModule k (xOf₁₃ a).vertex).shiftObj (xOf₁₃ a).level) =
        TauCeti.GradedModuleCat.directSumObj
          (fun i : Fin (K₁ + K₃) ↦
            (vertexModule k ((Sum.elim u₁ u₃ ∘ finSumFinEquiv.symm) i)).shiftObj
              ((Sum.elim l₁ l₃ ∘ finSumFinEquiv.symm) i)) :=
      congrArg TauCeti.GradedModuleCat.directSumObj <| funext fun a ↦ by
        dsimp only [xOf₁₃, xOf₁, xOf₃, Function.comp_apply]
        rcases finSumFinEquiv.symm a with i | r <;>
          simp only [Sum.elim_inl, Sum.elim_inr, CoveringTrunc.ofVertexLevel_vertex,
            CoveringTrunc.ofVertexLevel_level]
    have hEq₂ : TauCeti.GradedModuleCat.directSumObj
          (fun b : Fin (K₂ + K₃) ↦ (vertexModule k (xOf₂₃ b).vertex).shiftObj (xOf₂₃ b).level) =
        TauCeti.GradedModuleCat.directSumObj
          (fun i : Fin (K₂ + K₃) ↦
            (vertexModule k ((Sum.elim u₂ u₃ ∘ finSumFinEquiv.symm) i)).shiftObj
              ((Sum.elim l₂ l₃ ∘ finSumFinEquiv.symm) i)) :=
      congrArg TauCeti.GradedModuleCat.directSumObj <| funext fun b ↦ by
        dsimp only [xOf₂₃, xOf₂, xOf₃, Function.comp_apply]
        rcases finSumFinEquiv.symm b with j | r <;>
          simp only [Sum.elim_inl, Sum.elim_inr, CoveringTrunc.ofVertexLevel_vertex,
            CoveringTrunc.ofVertexLevel_level]
    let d₁ : TauCeti.GradedModuleCat.directSumObj
          (fun i : Fin (K₁ + K₃) ↦
            (vertexModule k ((Sum.elim u₁ u₃ ∘ finSumFinEquiv.symm) i)).shiftObj
              ((Sum.elim l₁ l₃ ∘ finSumFinEquiv.symm) i)) ≅ P₁.obj ⊞ Tdir :=
      directSumObjFinAddIsoBiprod k u₁ l₁ u₃ l₃
    let d₂ : TauCeti.GradedModuleCat.directSumObj
          (fun i : Fin (K₂ + K₃) ↦
            (vertexModule k ((Sum.elim u₂ u₃ ∘ finSumFinEquiv.symm) i)).shiftObj
              ((Sum.elim l₂ l₃ ∘ finSumFinEquiv.symm) i)) ≅ P₂.obj ⊞ Tdir :=
      directSumObjFinAddIsoBiprod k u₂ l₂ u₃ l₃
    have eMid : (P₁.obj ⊞ Tdir) ≅ (P₂.obj ⊞ Tdir) :=
      Iso.trans (biprod.mapIso (Iso.refl P₁.obj) eT.symm) <|
      Iso.trans (fullSubcategoryBiprodIso k P₁ T).symm <|
      Iso.trans ((TauCeti.gradedFiniteProjectiveModules (grade k V)).ι.mapIso hIsoT) <|
      Iso.trans (fullSubcategoryBiprodIso k P₂ T) (biprod.mapIso (Iso.refl P₂.obj) eT)
    let eIso := Iso.trans (Iso.trans (eqToIso hEq₁) d₁)
      (Iso.trans eMid (Iso.trans (eqToIso hEq₂) d₂).symm)
    refine ⟨ret₁.r ≫ eIso.hom ≫ ret₂.i, ret₂.r ≫ eIso.inv ≫ ret₁.i, ?_, ?_⟩
    · calc (ret₁.r ≫ eIso.hom ≫ ret₂.i) ≫ (ret₂.r ≫ eIso.inv ≫ ret₁.i)
          = ret₁.r ≫ eIso.hom ≫ (ret₂.i ≫ ret₂.r) ≫ eIso.inv ≫ ret₁.i := by
            simp only [Category.assoc]
        _ = ret₁.r ≫ (eIso.hom ≫ eIso.inv) ≫ ret₁.i := by
            rw [ret₂.retract, Category.id_comp, Category.assoc]
        _ = ret₁.r ≫ ret₁.i := by rw [eIso.hom_inv_id, Category.id_comp]
    · calc (ret₂.r ≫ eIso.inv ≫ ret₁.i) ≫ (ret₁.r ≫ eIso.hom ≫ ret₂.i)
          = ret₂.r ≫ eIso.inv ≫ (ret₁.i ≫ ret₁.r) ≫ eIso.hom ≫ ret₂.i := by
            simp only [Category.assoc]
        _ = ret₂.r ≫ (eIso.inv ≫ eIso.hom) ≫ ret₂.i := by
            rw [ret₁.retract, Category.id_comp, Category.assoc]
        _ = ret₂.r ≫ ret₂.i := by rw [eIso.inv_hom_id, Category.id_comp]
  let Fmat := homToBlockMat k fHom
  let Gmat := homToBlockMat k gHom
  obtain ⟨M', hMM', Z', hZ'⟩ := exists_pad_family_mem_range_coveringTruncAlgHom k
    (ι := Fin (K₁ + K₃) × Fin (K₂ + K₃) ⊕ Fin (K₂ + K₃) × Fin (K₁ + K₃)) M
    (Sum.elim (fun p ↦ Fmat p.1 p.2) (fun q ↦ Gmat q.1 q.2))
    (fun s i j ↦ by
      rcases s with ⟨a, b⟩ | ⟨b, a⟩
      · exact homToBlockMat_mem_grade k fHom a b i j
      · exact homToBlockMat_mem_grade k gHom b a i j)
  let c' := coveringTruncAlgHom k (V := V) M'
  let Ucov : Matrix (Fin (K₁ + K₃)) (Fin (K₂ + K₃)) (LeavittPathAlgebra k (CoveringTrunc V M')) :=
    Matrix.of fun a b ↦ Z' (Sum.inl (a, b))
  let Vcov : Matrix (Fin (K₂ + K₃)) (Fin (K₁ + K₃)) (LeavittPathAlgebra k (CoveringTrunc V M')) :=
    Matrix.of fun b a ↦ Z' (Sum.inr (b, a))
  let xOf₁₃' : Fin (K₁ + K₃) → CoveringTrunc V M' := CoveringTrunc.shift hMM' ∘ xOf₁₃
  let xOf₂₃' : Fin (K₂ + K₃) → CoveringTrunc V M' := CoveringTrunc.shift hMM' ∘ xOf₂₃
  let D₁ : Matrix (Fin (K₁ + K₃)) (Fin (K₁ + K₃)) (LeavittPathAlgebra k (CoveringTrunc V M')) :=
    Matrix.diagonal fun a ↦ vertex k (xOf₁₃' a)
  let D₂ : Matrix (Fin (K₂ + K₃)) (Fin (K₂ + K₃)) (LeavittPathAlgebra k (CoveringTrunc V M')) :=
    Matrix.diagonal fun b ↦ vertex k (xOf₂₃' b)
  let u₁' := uniformFreePadRetract k (V := V) (K₁ + K₃) hMM'
  let u₂' := uniformFreePadRetract k (V := V) (K₂ + K₃) hMM'
  have hUmap : Ucov.map c' = Fmat.map (padMat hMM') := by
    ext a b i j; change c' (Z' (Sum.inl (a, b))) i j = padMat hMM' (Fmat a b) i j
    rw [hZ' (Sum.inl (a, b))]; rfl
  have hVmap : Vcov.map c' = Gmat.map (padMat hMM') := by
    ext b a i j; change c' (Z' (Sum.inr (b, a))) i j = padMat hMM' (Gmat b a) i j
    rw [hZ' (Sum.inr (b, a))]; rfl
  have hUV : Ucov * Vcov = D₁ := by
    have hmap : (Ucov * Vcov).map c' = D₁.map c' := by
      have hmul : (Ucov * Vcov).map c' = Ucov.map c' * Vcov.map c' := by
        ext a b; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
      rw [hmul, hUmap, hVmap, ← homToBlockMat_uniformFreePad k hMM' fHom,
        ← homToBlockMat_uniformFreePad k hMM' gHom, ← homToBlockMat_comp]
      have hcomp : (u₁'.r ≫ fHom ≫ u₂'.i) ≫ (u₂'.r ≫ gHom ≫ u₁'.i) =
          u₁'.r ≫ (ret₁.r ≫ ret₁.i) ≫ u₁'.i := by
        calc (u₁'.r ≫ fHom ≫ u₂'.i) ≫ (u₂'.r ≫ gHom ≫ u₁'.i)
            = u₁'.r ≫ fHom ≫ (u₂'.i ≫ u₂'.r) ≫ gHom ≫ u₁'.i := by simp only [Category.assoc]
          _ = u₁'.r ≫ (fHom ≫ gHom) ≫ u₁'.i := by
              rw [u₂'.retract, Category.id_comp, Category.assoc]
          _ = u₁'.r ≫ (ret₁.r ≫ ret₁.i) ≫ u₁'.i := by rw [hfg]
      rw [hcomp, homToBlockMat_uniformFreePad, hret₁]
      ext a a'; simp only [Matrix.map_apply, D₁]
      by_cases ha : a = a'
      · subst ha; simp only [Matrix.diagonal_apply_eq, padMat_coveringTruncAlgHom_vertex, xOf₁₃',
          Function.comp_apply]; rfl
      · simp only [Matrix.diagonal_apply_ne _ ha, map_zero, padMat_zero hMM']
    ext a a'
    exact coveringTruncAlgHom_injective k M' (congrFun (congrFun hmap a) a')
  have hVU : Vcov * Ucov = D₂ := by
    have hmap : (Vcov * Ucov).map c' = D₂.map c' := by
      have hmul : (Vcov * Ucov).map c' = Vcov.map c' * Ucov.map c' := by
        ext a b; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
      rw [hmul, hVmap, hUmap, ← homToBlockMat_uniformFreePad k hMM' gHom,
        ← homToBlockMat_uniformFreePad k hMM' fHom, ← homToBlockMat_comp]
      have hcomp : (u₂'.r ≫ gHom ≫ u₁'.i) ≫ (u₁'.r ≫ fHom ≫ u₂'.i) =
          u₂'.r ≫ (ret₂.r ≫ ret₂.i) ≫ u₂'.i := by
        calc (u₂'.r ≫ gHom ≫ u₁'.i) ≫ (u₁'.r ≫ fHom ≫ u₂'.i)
            = u₂'.r ≫ gHom ≫ (u₁'.i ≫ u₁'.r) ≫ fHom ≫ u₂'.i := by simp only [Category.assoc]
          _ = u₂'.r ≫ (gHom ≫ fHom) ≫ u₂'.i := by
              rw [u₁'.retract, Category.id_comp, Category.assoc]
          _ = u₂'.r ≫ (ret₂.r ≫ ret₂.i) ≫ u₂'.i := by rw [hgf]
      rw [hcomp, homToBlockMat_uniformFreePad, hret₂]
      ext b b'; simp only [Matrix.map_apply, D₂]
      by_cases hb : b = b'
      · subst hb; simp only [Matrix.diagonal_apply_eq, padMat_coveringTruncAlgHom_vertex, xOf₂₃',
          Function.comp_apply]; rfl
      · simp only [Matrix.diagonal_apply_ne _ hb, map_zero, padMat_zero hMM']
    ext b b'
    exact coveringTruncAlgHom_injective k M' (congrFun (congrFun hmap b) b')
  let hacyc := CoveringTrunc.isAcyclic (V := V) (N := M')
  let Sink := {s : CoveringTrunc V M' // TauCeti.Quiver.IsSink s}
  let _ : ∀ s : Sink, Fintype (SinkEndingPath s) :=
    fun s ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s)
  let _ : ∀ s : Sink, DecidableEq (SinkEndingPath s) := fun s ↦ Classical.decEq _
  let Φ := acyclicMatrixAlgEquiv k (V := CoveringTrunc V M') hacyc
  have hSink_eq : ∀ s : Sink,
      ∑ a : Fin (K₁ + K₃), Nat.card (Path (xOf₁₃' a) s.1) =
        ∑ b : Fin (K₂ + K₃), Nat.card (Path (xOf₂₃' b) s.1) := fun s ↦ by
    let As : Matrix (Fin (K₁ + K₃) × SinkEndingPath s)
        (Fin (K₂ + K₃) × SinkEndingPath s) k :=
      Matrix.of fun (a, p) (b, q) ↦ Φ (Ucov a b) s p q
    let Bs : Matrix (Fin (K₂ + K₃) × SinkEndingPath s)
        (Fin (K₁ + K₃) × SinkEndingPath s) k :=
      Matrix.of fun (b, p) (a, q) ↦ Φ (Vcov b a) s p q
    let D₁s : Matrix (Fin (K₁ + K₃) × SinkEndingPath s)
        (Fin (K₁ + K₃) × SinkEndingPath s) k :=
      Matrix.of fun (a, p) (a', q) ↦
        Φ (if a = a' then vertex k (xOf₁₃' a) else 0) s p q
    let D₂s : Matrix (Fin (K₂ + K₃) × SinkEndingPath s)
        (Fin (K₂ + K₃) × SinkEndingPath s) k :=
      Matrix.of fun (b, p) (b', q) ↦
        Φ (if b = b' then vertex k (xOf₂₃' b) else 0) s p q
    have hAsBs : As * Bs = D₁s := by
      ext ⟨a, p⟩ ⟨a', q⟩
      simp only [As, Bs, D₁s, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
      calc ∑ b : Fin (K₂ + K₃), ∑ r : SinkEndingPath s, Φ (Ucov a b) s p r * Φ (Vcov b a') s r q
          = ∑ b : Fin (K₂ + K₃), (Φ (Ucov a b) s * Φ (Vcov b a') s) p q :=
            Finset.sum_congr rfl fun _ _ ↦ rfl
        _ = Φ (∑ b : Fin (K₂ + K₃), Ucov a b * Vcov b a') s p q := by
            simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, Matrix.sum_apply]
        _ = Φ ((Ucov * Vcov) a a') s p q := rfl
        _ = Φ (if a = a' then vertex k (xOf₁₃' a) else 0) s p q := by
            rw [hUV]; by_cases ha : a = a' <;> simp [D₁, ha]
    have hBsAs : Bs * As = D₂s := by
      ext ⟨b, p⟩ ⟨b', q⟩
      simp only [As, Bs, D₂s, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
      calc ∑ a : Fin (K₁ + K₃), ∑ r : SinkEndingPath s, Φ (Vcov b a) s p r * Φ (Ucov a b') s r q
          = ∑ a : Fin (K₁ + K₃), (Φ (Vcov b a) s * Φ (Ucov a b') s) p q :=
            Finset.sum_congr rfl fun _ _ ↦ rfl
        _ = Φ (∑ a : Fin (K₁ + K₃), Vcov b a * Ucov a b') s p q := by
            simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, Matrix.sum_apply]
        _ = Φ ((Vcov * Ucov) b b') s p q := rfl
        _ = Φ (if b = b' then vertex k (xOf₂₃' b) else 0) s p q := by
            rw [hVU]; by_cases hb : b = b' <;> simp [D₂, hb]
    have hD_idem {m : ℕ} (xOf' : Fin m → CoveringTrunc V M') :
        let Ds : Matrix (Fin m × SinkEndingPath s) (Fin m × SinkEndingPath s) k :=
          Matrix.of fun (a, p) (a', q) ↦ Φ (if a = a' then vertex k (xOf' a) else 0) s p q
        Ds * Ds = Ds := by
      intro Ds; ext ⟨a, p⟩ ⟨a', q⟩
      simp only [Ds, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
      have hmul : (∑ c : Fin m, ∑ r : SinkEndingPath s,
            Φ (if a = c then vertex k (xOf' a) else 0) s p r *
              Φ (if c = a' then vertex k (xOf' c) else 0) s r q) =
          Φ (∑ c : Fin m, (if a = c then vertex k (xOf' a) else 0) *
            (if c = a' then vertex k (xOf' c) else 0)) s p q := by
        simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, Matrix.sum_apply]; rfl
      rw [hmul]
      have hsum : (∑ c : Fin m, (if a = c then vertex k (xOf' a) else 0) *
            (if c = a' then vertex k (xOf' c) else 0)) =
          if a = a' then vertex k (xOf' a) else 0 := by
        by_cases ha : a = a'
        · subst ha; rw [Finset.sum_eq_single a]
          · simp [vertex_mul_self]
          · intro c _ hca; simp [hca.symm]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]; apply Finset.sum_eq_zero; intro c _
          by_cases hac : a = c
          · subst hac; simp [ha]
          · simp [hac]
      rw [hsum]
    have hfr := finrank_range_mul_comm_of_idempotent As Bs
      (hAsBs.symm ▸ hD_idem xOf₁₃') (hBsAs.symm ▸ hD_idem xOf₂₃')
    rw [hAsBs, hBsAs] at hfr
    have h1 := finrank_range_acyclicDiagonalVertexBlock k xOf₁₃' s
    have h2 := finrank_range_acyclicDiagonalVertexBlock k xOf₂₃' s
    change Module.finrank k (LinearMap.range (Matrix.toLin' D₁s)) = _ at h1
    change Module.finrank k (LinearMap.range (Matrix.toLin' D₂s)) = _ at h2
    exact h1.symm.trans (hfr.trans h2)
  have hGraphEq :
      (∑ a : Fin (K₁ + K₃), GraphMonoid.of (xOf₁₃' a)) =
        ∑ b : Fin (K₂ + K₃), GraphMonoid.of (xOf₂₃' b) := by
    apply (GraphMonoid.acyclicSinkAddEquiv hacyc).injective
    ext s
    let ev : (Sink →₀ ℕ) →+ ℕ := ⟨⟨fun f ↦ f s, rfl⟩, fun _ _ ↦ rfl⟩
    have hev : ∀ f : Sink →₀ ℕ, ev f = f s := fun _ ↦ rfl
    change ev ((GraphMonoid.acyclicSinkAddEquiv hacyc) (∑ a, GraphMonoid.of (xOf₁₃' a))) =
      ev ((GraphMonoid.acyclicSinkAddEquiv hacyc) (∑ b, GraphMonoid.of (xOf₂₃' b)))
    simp only [map_sum]
    simp only [hev]
    rw [Finset.sum_congr rfl fun a _ ↦ GraphMonoid.acyclicSinkAddEquiv_of_apply hacyc (xOf₁₃' a) s,
      Finset.sum_congr rfl fun b _ ↦ GraphMonoid.acyclicSinkAddEquiv_of_apply hacyc (xOf₂₃' b) s]
    exact hSink_eq s
  have hTalEq := congrArg CoveringTrunc.toTalentedMonoid hGraphEq
  simp only [map_sum, xOf₁₃', xOf₂₃', Function.comp_apply, CoveringTrunc.toTalentedMonoid_of,
    CoveringTrunc.shift_vertex, CoveringTrunc.shift_level, xOf₁₃, xOf₂₃, xOf₁, xOf₂] at hTalEq
  have hSplitSum {K₀ : ℕ} (u₀ : Fin K₀ → V) (l₀ : Fin K₀ → ℤ)
      (hbd₀ : ∀ i, (l₀ i).natAbs ≤ M) :
      (∑ a : Fin (K₀ + K₃),
        TalentedMonoid.of (Sum.elim (fun i ↦ CoveringTrunc.ofVertexLevel (u₀ i) (l₀ i) (hbd₀ i))
          xOf₃ (finSumFinEquiv.symm a)).vertex
          (Sum.elim (fun i ↦ CoveringTrunc.ofVertexLevel (u₀ i) (l₀ i) (hbd₀ i))
          xOf₃ (finSumFinEquiv.symm a)).level) =
      (∑ i : Fin K₀, TalentedMonoid.of (u₀ i) (l₀ i)) +
        (∑ r : Fin K₃, TalentedMonoid.of (u₃ r) (l₃ r)) := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; congr 1 <;>
      refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      simp [xOf₃, CoveringTrunc.ofVertexLevel_vertex, CoveringTrunc.ofVertexLevel_level]
  rw [hSplitSum u₁ l₁ hbd₁, hSplitSum u₂ l₂ hbd₂] at hTalEq
  exact add_right_cancel hTalEq

end MainIsomorphism
end AraHazratLiSims

end LeavittPathAlgebra

namespace TalentedMonoid

section AraHazratLiSimsEquiv

universe uk u v

variable (k : Type uk) [Field k] (V : Type u) [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]

/-- **Ara–Hazrat–Li–Sims isomorphism** $T_V \simeq_+ K_0^{\mathrm{gr}}(L_k(V))^+$ for any field
`k` and finite quiver `V`. -/
noncomputable def gradedK0PositiveConeEquiv :
    let _ : GradedAlgebra (LeavittPathAlgebra.grade k V) := LeavittPathAlgebra.gradedAlgebra k V
    TalentedMonoid V ≃+
      Algebra.GradedK0.positiveCone (LeavittPathAlgebra.grade k V) :=
  let _ : GradedAlgebra (LeavittPathAlgebra.grade k V) := LeavittPathAlgebra.gradedAlgebra k V
  AddEquiv.ofBijective (LeavittPathAlgebra.talentedToGradedK0PositiveCone k V)
    ⟨LeavittPathAlgebra.talentedToGradedK0PositiveCone_injective k V,
      LeavittPathAlgebra.talentedToGradedK0PositiveCone_surjective k V⟩

variable {k V}

/-- `gradedK0PositiveConeEquiv k V` evaluates via `talentedToGradedK0PositiveCone k V`. -/
@[simp] theorem gradedK0PositiveConeEquiv_apply (x : TalentedMonoid V) :
    let _ : GradedAlgebra (LeavittPathAlgebra.grade k V) := LeavittPathAlgebra.gradedAlgebra k V
    gradedK0PositiveConeEquiv k V x = LeavittPathAlgebra.talentedToGradedK0PositiveCone k V x := by
  intro _; rfl

/-- Evaluation of `gradedK0PositiveConeEquiv k V` on a generator `TalentedMonoid.of v n`. -/
theorem gradedK0PositiveConeEquiv_of (v : V) (n : ℤ) :
    let _ : GradedAlgebra (LeavittPathAlgebra.grade k V) := LeavittPathAlgebra.gradedAlgebra k V
    (gradedK0PositiveConeEquiv k V (of v n) :
        Algebra.GradedK0 (LeavittPathAlgebra.grade k V)) =
      Algebra.GradedK0.shiftZPow (LeavittPathAlgebra.grade k V) n
        (Algebra.GradedK0.of (LeavittPathAlgebra.grade k V)
          (LeavittPathAlgebra.vertexProjective k v)) := by
  intro _
  exact LeavittPathAlgebra.coe_talentedToGradedK0PositiveCone_of k v n

/-- `gradedK0PositiveConeEquiv k V` intertwines `TalentedMonoid.shift` with
`Algebra.GradedK0.positiveConeShift`. -/
theorem gradedK0PositiveConeEquiv_shift (m : ℤ) (x : TalentedMonoid V) :
    let _ : GradedAlgebra (LeavittPathAlgebra.grade k V) := LeavittPathAlgebra.gradedAlgebra k V
    gradedK0PositiveConeEquiv k V (shift m x) =
      Algebra.GradedK0.positiveConeShift m (gradedK0PositiveConeEquiv k V x) := by
  intro _
  exact LeavittPathAlgebra.talentedToGradedK0PositiveCone_shift k m x

/-- The inverse of `gradedK0PositiveConeEquiv k V` intertwines `positiveConeShift` with
`TalentedMonoid.shift`. -/
theorem gradedK0PositiveConeEquiv_symm_shift (m : ℤ)
    (y : let _ : GradedAlgebra (LeavittPathAlgebra.grade k V) :=
        LeavittPathAlgebra.gradedAlgebra k V
      Algebra.GradedK0.positiveCone (LeavittPathAlgebra.grade k V)) :
    let _ : GradedAlgebra (LeavittPathAlgebra.grade k V) := LeavittPathAlgebra.gradedAlgebra k V
    (gradedK0PositiveConeEquiv k V).symm (Algebra.GradedK0.positiveConeShift m y) =
      shift m ((gradedK0PositiveConeEquiv k V).symm y) := by
  intro _
  apply (gradedK0PositiveConeEquiv k V).injective
  rw [gradedK0PositiveConeEquiv_shift, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end AraHazratLiSimsEquiv

section ClassificationEquiv

universe uk₁ uk₂ u₁ v₁ u₂ v₂

private noncomputable def liftPositiveConeHom
    {k₁ : Type uk₁} [CommRing k₁] {A : Type u₁} [Ring A] [Algebra k₁ A]
    (𝒜 : ℤ → Submodule k₁ A)
    {k₂ : Type uk₂} [CommRing k₂] {B : Type u₂} [Ring B] [Algebra k₂ B]
    (ℬ : ℤ → Submodule k₂ B)
    (ψ : Algebra.GradedK0.positiveCone 𝒜 →+ Algebra.GradedK0.positiveCone ℬ) :
    Algebra.GradedK0 𝒜 →+ Algebra.GradedK0 ℬ :=
  TauCeti.SplitK0.lift.{u₁}
    { obj := fun P ↦ (ψ ⟨Algebra.GradedK0.of 𝒜 P, Algebra.GradedK0.of_mem_positiveCone P⟩).1
      map_iso := fun P₁ P₂ ePQ ↦ by
        have h : Algebra.GradedK0.of 𝒜 P₁ = Algebra.GradedK0.of 𝒜 P₂ :=
          TauCeti.SplitK0.of_congr.{u₁} ePQ
        simp only [h]
      map_biprod := fun P Q ↦ by
        have hadd : (⟨Algebra.GradedK0.of 𝒜 (P ⊞ Q),
            Algebra.GradedK0.of_mem_positiveCone (P ⊞ Q)⟩ :
            Algebra.GradedK0.positiveCone 𝒜) =
          ⟨Algebra.GradedK0.of 𝒜 P, Algebra.GradedK0.of_mem_positiveCone P⟩ +
          ⟨Algebra.GradedK0.of 𝒜 Q, Algebra.GradedK0.of_mem_positiveCone Q⟩ :=
          Subtype.ext (TauCeti.SplitK0.of_biprod.{u₁} P Q)
        rw [hadd, map_add, AddSubmonoid.coe_add] }

private lemma liftPositiveConeHom_of
    {k₁ : Type uk₁} [CommRing k₁] {A : Type u₁} [Ring A] [Algebra k₁ A]
    (𝒜 : ℤ → Submodule k₁ A)
    {k₂ : Type uk₂} [CommRing k₂] {B : Type u₂} [Ring B] [Algebra k₂ B]
    (ℬ : ℤ → Submodule k₂ B)
    (ψ : Algebra.GradedK0.positiveCone 𝒜 →+ Algebra.GradedK0.positiveCone ℬ)
    (P : (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    liftPositiveConeHom 𝒜 ℬ ψ (Algebra.GradedK0.of 𝒜 P) =
      (ψ ⟨Algebra.GradedK0.of 𝒜 P, Algebra.GradedK0.of_mem_positiveCone P⟩).1 :=
  TauCeti.SplitK0.lift_of.{u₁} _ P

private noncomputable def orderZEquivOfPositiveConeEquiv
    {k₁ : Type uk₁} [CommRing k₁] {A : Type u₁} [Ring A] [Algebra k₁ A]
    (𝒜 : ℤ → Submodule k₁ A) [GradedAlgebra 𝒜]
    {k₂ : Type uk₂} [CommRing k₂] {B : Type u₂} [Ring B] [Algebra k₂ B]
    (ℬ : ℤ → Submodule k₂ B) [GradedAlgebra ℬ]
    (ψ : Algebra.GradedK0.positiveCone 𝒜 ≃+ Algebra.GradedK0.positiveCone ℬ)
    (hψ_shift : ∀ (m : ℤ) (x : Algebra.GradedK0.positiveCone 𝒜),
      ψ (Algebra.GradedK0.positiveConeShift m x) =
        Algebra.GradedK0.positiveConeShift m (ψ x)) :
    Algebra.GradedK0.OrderZEquiv 𝒜 ℬ := by
  let F := liftPositiveConeHom 𝒜 ℬ ψ.toAddMonoidHom
  let G := liftPositiveConeHom ℬ 𝒜 ψ.symm.toAddMonoidHom
  have hGF : G.comp F = AddMonoidHom.id _ := by
    apply TauCeti.SplitK0.hom_ext.{u₁}; intro P
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, F, G, liftPositiveConeHom_of,
      AddEquiv.coe_toAddMonoidHom]
    obtain ⟨Q, hQ⟩ := Algebra.GradedK0.mem_positiveCone_iff.mp
      (ψ ⟨Algebra.GradedK0.of 𝒜 P, Algebra.GradedK0.of_mem_positiveCone P⟩).2
    rw [hQ, liftPositiveConeHom_of, AddEquiv.coe_toAddMonoidHom,
      (Subtype.ext hQ.symm : (⟨Algebra.GradedK0.of ℬ Q, Algebra.GradedK0.of_mem_positiveCone Q⟩ :
        Algebra.GradedK0.positiveCone ℬ) =
        ψ ⟨Algebra.GradedK0.of 𝒜 P, Algebra.GradedK0.of_mem_positiveCone P⟩),
      ψ.symm_apply_apply]
  have hFG : F.comp G = AddMonoidHom.id _ := by
    apply TauCeti.SplitK0.hom_ext.{u₂}; intro Q
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, F, G, liftPositiveConeHom_of,
      AddEquiv.coe_toAddMonoidHom]
    obtain ⟨P, hP⟩ := Algebra.GradedK0.mem_positiveCone_iff.mp
      (ψ.symm ⟨Algebra.GradedK0.of ℬ Q, Algebra.GradedK0.of_mem_positiveCone Q⟩).2
    rw [hP, liftPositiveConeHom_of, AddEquiv.coe_toAddMonoidHom,
      (Subtype.ext hP.symm : (⟨Algebra.GradedK0.of 𝒜 P, Algebra.GradedK0.of_mem_positiveCone P⟩ :
        Algebra.GradedK0.positiveCone 𝒜) =
        ψ.symm ⟨Algebra.GradedK0.of ℬ Q, Algebra.GradedK0.of_mem_positiveCone Q⟩),
      ψ.apply_symm_apply]
  refine {
    toAddEquiv := AddMonoidHom.toAddEquiv F G hGF hFG
    map_shiftZPow := fun m x ↦ ?_
    mem_positiveCone_iff := fun x ↦ ?_ }
  · suffices F.comp (Algebra.GradedK0.shiftZPow 𝒜 m).toAddMonoidHom =
        (Algebra.GradedK0.shiftZPow ℬ m).toAddMonoidHom.comp F from
      DFunLike.congr_fun this x
    apply TauCeti.SplitK0.hom_ext.{u₁}; intro P
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      Algebra.GradedK0.shiftZPow_of, F, liftPositiveConeHom_of]
    have hEq : (⟨Algebra.GradedK0.of 𝒜
        ⟨P.obj.shiftObj m, TauCeti.gradedFiniteProjectiveModules_shiftObj P.property m⟩,
          Algebra.GradedK0.of_mem_positiveCone _⟩ : Algebra.GradedK0.positiveCone 𝒜) =
        Algebra.GradedK0.positiveConeShift m
          ⟨Algebra.GradedK0.of 𝒜 P, Algebra.GradedK0.of_mem_positiveCone P⟩ :=
      Subtype.ext <| by rw [Algebra.GradedK0.coe_positiveConeShift, Algebra.GradedK0.shiftZPow_of]
    rw [hEq, hψ_shift]
    exact Algebra.GradedK0.coe_positiveConeShift m _
  · refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨P, rfl⟩ := Algebra.GradedK0.mem_positiveCone_iff.mp hx
      change F (Algebra.GradedK0.of 𝒜 P) ∈ _
      rw [liftPositiveConeHom_of]; exact (ψ _).2
    · obtain ⟨Q, hQ⟩ := Algebra.GradedK0.mem_positiveCone_iff.mp hx
      have hx' : x = G (Algebra.GradedK0.of ℬ Q) := by
        have := congrArg G hQ
        change G (F x) = G (Algebra.GradedK0.of ℬ Q) at this
        rwa [← AddMonoidHom.comp_apply, hGF, AddMonoidHom.id_apply] at this
      rw [hx', liftPositiveConeHom_of]; exact (ψ.symm _).2

/-- For finite quivers `V, W` and fields `k₁, k₂`, there exists a $\mathbb{Z}$-equivariant
additive monoid isomorphism $T_V \cong T_W$ if and only if there exists an order-preserving
$\mathbb{Z}$-equivariant isomorphism $K_0^{\mathrm{gr}}(L_{k_1}(V)) \cong
K_0^{\mathrm{gr}}(L_{k_2}(W))$. -/
theorem nonempty_zEquiv_iff_nonempty_gradedK0OrderZEquiv
    (k₁ : Type uk₁) [Field k₁] (k₂ : Type uk₂) [Field k₂]
    {V : Type u₁} [Quiver.{v₁} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {W : Type u₂} [Quiver.{v₂} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)] :
    let _ : GradedAlgebra (LeavittPathAlgebra.grade k₁ V) :=
      LeavittPathAlgebra.gradedAlgebra k₁ V
    let _ : GradedAlgebra (LeavittPathAlgebra.grade k₂ W) :=
      LeavittPathAlgebra.gradedAlgebra k₂ W
    Nonempty (ZEquiv V W) ↔
      Nonempty (Algebra.GradedK0.OrderZEquiv
        (LeavittPathAlgebra.grade k₁ V) (LeavittPathAlgebra.grade k₂ W)) := by
  let _ : GradedAlgebra (LeavittPathAlgebra.grade k₁ V) := LeavittPathAlgebra.gradedAlgebra k₁ V
  let _ : GradedAlgebra (LeavittPathAlgebra.grade k₂ W) := LeavittPathAlgebra.gradedAlgebra k₂ W
  refine ⟨fun ⟨f⟩ ↦ ⟨orderZEquivOfPositiveConeEquiv
      (LeavittPathAlgebra.grade k₁ V) (LeavittPathAlgebra.grade k₂ W)
      ((gradedK0PositiveConeEquiv k₁ V).symm.trans
        (f.toAddEquiv.trans (gradedK0PositiveConeEquiv k₂ W))) fun m x ↦ ?_⟩,
    fun ⟨e⟩ ↦ ⟨{
      toAddEquiv := (gradedK0PositiveConeEquiv k₁ V).trans
        (e.toPositiveConeEquiv.trans (gradedK0PositiveConeEquiv k₂ W).symm)
      map_shift := fun m x ↦ ?_ }⟩⟩
  · simp only [AddEquiv.trans_apply, gradedK0PositiveConeEquiv_symm_shift]
    exact (congrArg (gradedK0PositiveConeEquiv k₂ W) (f.map_shift m _)).trans
      (gradedK0PositiveConeEquiv_shift m _)
  · simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, AddEquiv.coe_toEquiv,
      AddEquiv.trans_apply, gradedK0PositiveConeEquiv_shift, e.toPositiveConeEquiv_shift,
      gradedK0PositiveConeEquiv_symm_shift]

end ClassificationEquiv

section OrientedA2Witnesses

/-- Concrete $K_0^{\mathrm{gr}}$ relation on `Quiver.OrientedA2` over `ℚ`: `[L_ℚ(A₂) p_{v₀}] =
[L_ℚ(A₂) p_{v₁} {1}]` in `Algebra.GradedK0 (grade ℚ OrientedA2)`. -/
theorem gradedK0_rat_orientedA2_vertex_rel :
    let _ : GradedAlgebra (LeavittPathAlgebra.grade ℚ OrientedA2) :=
      LeavittPathAlgebra.gradedAlgebra ℚ OrientedA2
    Algebra.GradedK0.of (LeavittPathAlgebra.grade ℚ OrientedA2)
        (LeavittPathAlgebra.vertexProjective ℚ OrientedA2.v₀) =
      Algebra.GradedK0.shiftZPow (LeavittPathAlgebra.grade ℚ OrientedA2) 1
        (Algebra.GradedK0.of (LeavittPathAlgebra.grade ℚ OrientedA2)
          (LeavittPathAlgebra.vertexProjective ℚ OrientedA2.v₁)) := by
  intro _
  rw [LeavittPathAlgebra.splitK0_of_vertexProjective_regular ℚ OrientedA2.isRegularVertex_v₀,
    finsum_eq_sum_of_fintype, Fintype.sum_unique]
  rfl

/-- Concrete separation witness in `Algebra.GradedK0 (grade ℚ OrientedA2)`: the vertex classes
`[L_ℚ(A₂) p_{v₀}]` and `[L_ℚ(A₂) p_{v₁}]` are distinct. -/
theorem gradedK0_rat_orientedA2_v₀_ne_v₁ :
    let _ : GradedAlgebra (LeavittPathAlgebra.grade ℚ OrientedA2) :=
      LeavittPathAlgebra.gradedAlgebra ℚ OrientedA2
    Algebra.GradedK0.of (LeavittPathAlgebra.grade ℚ OrientedA2)
        (LeavittPathAlgebra.vertexProjective ℚ OrientedA2.v₀) ≠
      Algebra.GradedK0.of (LeavittPathAlgebra.grade ℚ OrientedA2)
        (LeavittPathAlgebra.vertexProjective ℚ OrientedA2.v₁) := by
  intro _ h
  have _ : ∀ a b : OrientedA2, Finite (a ⟶ b) := fun a b ↦
    @Finite.of_subsingleton (a ⟶ b) ⟨fun e₁ e₂ ↦ by cases e₁; cases e₂; rfl⟩
  have hCone :
      LeavittPathAlgebra.talentedToGradedK0PositiveCone ℚ OrientedA2 (of OrientedA2.v₀ 0) =
        LeavittPathAlgebra.talentedToGradedK0PositiveCone ℚ OrientedA2 (of OrientedA2.v₁ 0) := by
    apply Subtype.ext
    rw [LeavittPathAlgebra.coe_talentedToGradedK0PositiveCone_of,
      LeavittPathAlgebra.coe_talentedToGradedK0PositiveCone_of]
    simpa only [map_zero, AddAut.zero_apply] using h
  have hTal := LeavittPathAlgebra.talentedToGradedK0PositiveCone_injective ℚ OrientedA2 hCone
  have hrel : of OrientedA2.v₀ 0 = of OrientedA2.v₁ 1 := by
    rw [of_eq_sum_star_succ OrientedA2.isRegularVertex_v₀ 0, finsum_eq_sum_of_fintype,
      Fintype.sum_unique]; rfl
  have h10 : of OrientedA2.v₁ 1 = of OrientedA2.v₁ 0 := hrel.symm.trans hTal
  rw [of_def, of_def, mk_eq_mk_iff_exists_step] at h10
  obtain ⟨c, hc1, hc0⟩ := h10
  have hstep_sink : ∀ (n : ℤ) {b : (OrientedA2 × ℤ) →₀ ℕ},
      Step (Finsupp.single (OrientedA2.v₁, n) 1) b →
        b = Finsupp.single (OrientedA2.v₁, n) 1 := by
    intro n b hb
    rcases Relation.ReflTransGen.cases_head hb with rfl | ⟨y, hy, _⟩
    · rfl
    · obtain ⟨u, m, r, hu, hr, _⟩ := (step1_def _ _).mp hy
      have hcnt := congrArg (fun f : (OrientedA2 × ℤ) →₀ ℕ ↦ f (u, m)) hr
      simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at hcnt
      by_cases heq : (OrientedA2.v₁, n) = (u, m)
      · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact absurd hu OrientedA2.not_isRegularVertex_v₁
      · rw [ite_eq_right (fun h ↦ absurd h heq)] at hcnt; omega
  have hsing := (hstep_sink 1 hc1).symm.trans (hstep_sink 0 hc0)
  have h01 := congrArg (fun f : (OrientedA2 × ℤ) →₀ ℕ ↦ f (OrientedA2.v₁, 1)) hsing
  simp at h01

end OrientedA2Witnesses
end TalentedMonoid
end Quiver

