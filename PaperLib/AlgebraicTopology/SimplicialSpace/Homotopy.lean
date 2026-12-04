module

public import PaperLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import PaperLib.AlgebraicTopology.SimplicialSpace.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import PaperLib.Topology.CategoryTheory.Nerve
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization

/-!
# Combinatorial Simplicial Homotopies, Prism Realization, and Décalage Contractions

Discrete-interval cylinder calculus for combinatorial simplicial homotopies in an arbitrary
category `C`, prism realization of combinatorial simplicial homotopies in
`SimplicialObject TopCat.{u}` onto thin geometric realizations, and resulting homotopy equivalences
for simplicial homotopy equivalences, augmented extra degeneracies, and Illusie's initial and final
décalages.

## Main declarations

- `CategoryTheory.SimplicialObject.Homotopy.cylinderStep`,
  `CategoryTheory.SimplicialObject.Homotopy.map_comp_cylinderStep`,
  `CategoryTheory.SimplicialObject.discreteCylinder`,
  `CategoryTheory.SimplicialObject.discreteCylinderι₀`,
  `CategoryTheory.SimplicialObject.discreteCylinderι₁`,
  `CategoryTheory.SimplicialObject.Homotopy.toDiscreteCylinder`.
- `SSet.Homotopy.ofSimplicialObjectHomotopy`, `SSet.homotopyEquivSimplicialObjectHomotopy`.
- `CategoryTheory.SimplicialObject.Homotopy.toGeometricRealization`,
  `CategoryTheory.SimplicialObject.geometricRealization.map_homotopic_of_homotopy`,
  `CategoryTheory.SimplicialObject.geometricRealization`
    (`isWeakHomotopyEquivalence_map_iff_of_homotopy`).
- `CategoryTheory.SimplicialObject.HomotopyEquiv.toGeometricRealizationHomotopyEquiv`,
  `CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.geometricRealizationHomotopyEquiv`,
  `CategoryTheory.SimplicialObject.decalageGeometricRealizationHomotopyEquiv`,
  `CategoryTheory.SimplicialObject.finalDecalageGeometricRealizationHomotopyEquiv`.
-/

public noncomputable section

open CategoryTheory Convexity Limits MonoidalCategory Opposite Set Topology
open scoped Simplicial

universe v u

namespace CategoryTheory.SimplicialObject

section CylinderStep

variable {C : Type u} [Category.{v} C] {X Y : SimplicialObject C} {f g : X ⟶ Y}

/-- For a combinatorial simplicial homotopy `H : Homotopy f g` and `k : Fin (n + 2)`,
`H.cylinderStep k : X _⦋n⦌ ⟶ Y _⦋n⦌` sends `0` to `H.h 0 ≫ Y.δ 0` and `i.succ` to
`H.h i ≫ Y.δ i.succ`. -/
@[expose] def Homotopy.cylinderStep (H : Homotopy f g) {n : ℕ} (k : Fin (n + 2)) :
    X _⦋n⦌ ⟶ Y _⦋n⦌ := Fin.cases (H.h 0 ≫ Y.δ 0) (fun i ↦ H.h i ≫ Y.δ i.succ) k

/-- Definitional formula for `CategoryTheory.SimplicialObject.Homotopy.cylinderStep`. -/
theorem Homotopy.cylinderStep_def (H : Homotopy f g) {n : ℕ} (k : Fin (n + 2)) :
    H.cylinderStep k = Fin.cases (H.h 0 ≫ Y.δ 0) (fun i ↦ H.h i ≫ Y.δ i.succ) k := rfl

/-- Evaluating `H.cylinderStep` at `0` recovers `g.app (Opposite.op ⦋n⦌)`. -/
@[simp, grind =] theorem Homotopy.cylinderStep_zero (H : Homotopy f g) {n : ℕ} :
    H.cylinderStep (0 : Fin (n + 2)) = g.app (Opposite.op ⦋n⦌) := H.h_zero_comp_δ_zero n

/-- Evaluating `H.cylinderStep` at `i.succ` gives `H.h i ≫ Y.δ i.succ`. -/
@[simp, grind =] theorem Homotopy.cylinderStep_succ (H : Homotopy f g) {n : ℕ} (i : Fin (n + 1)) :
    H.cylinderStep i.succ = H.h i ≫ Y.δ i.succ := rfl

/-- Evaluating `H.cylinderStep` at `Fin.last (n + 1)` recovers `f.app (Opposite.op ⦋n⦌)`. -/
@[simp, grind =] theorem Homotopy.cylinderStep_last (H : Homotopy f g) {n : ℕ} :
    H.cylinderStep (Fin.last (n + 1)) = f.app (Opposite.op ⦋n⦌) := by
  rw [← Fin.succ_last, Homotopy.cylinderStep_succ, Fin.succ_last, H.h_last_comp_δ_last]

/-- Degeneracy retraction `X.σ i ≫ H.cylinderStep i.castSucc.succ = H.h i`. -/
@[reassoc]
theorem Homotopy.σ_comp_cylinderStep_succ (H : Homotopy f g) {n : ℕ} (i : Fin (n + 1)) :
    X.σ i ≫ H.cylinderStep i.castSucc.succ = H.h i := by
  rw [Homotopy.cylinderStep_succ, ← Category.assoc, ← H.h_comp_σ_succ_of_lt i i le_rfl,
    Category.assoc, Y.δ_comp_σ_self' (Fin.castSucc_succ i), Category.comp_id]

/-- Compatibility of `Homotopy.cylinderStep` with face maps `δ j` and `SimplexCategory.toMk₁`. -/
@[reassoc]
theorem Homotopy.δ_comp_cylinderStep (H : Homotopy f g) {n : ℕ} (j : Fin (n + 2))
    (k : Fin (n + 3)) :
    X.δ j ≫ H.cylinderStep (SimplexCategory.toMk₁Equiv.symm (SimplexCategory.δ j ≫
      SimplexCategory.toMk₁ k)) = H.cylinderStep k ≫ Y.δ j := by
  by_cases hkj : k ≤ j.castSucc
  · rw [SimplexCategory.δ_comp_toMk₁_of_le k j hkj]
    change X.δ j ≫ H.cylinderStep (SimplexCategory.toMk₁Equiv.symm
      (SimplexCategory.toMk₁Equiv _)) = _; rw [Equiv.symm_apply_apply]
    cases k using Fin.cases with
    | zero =>
      have hc : (0 : Fin (n + 3)).castPred
          (Fin.ne_last_of_lt (lt_of_le_of_lt hkj j.castSucc_lt_succ)) = 0 := rfl
      rw [hc, Homotopy.cylinderStep_zero, Homotopy.cylinderStep_zero, SimplicialObject.δ_naturality]
    | succ i =>
      obtain ⟨r, rfl⟩ := Fin.eq_castSucc_of_ne_last
        (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.mp (lt_of_le_of_lt hkj j.castSucc_lt_succ)))
      have hc : r.castSucc.succ.castPred
          (Fin.ne_last_of_lt (lt_of_le_of_lt hkj j.castSucc_lt_succ)) = r.succ := by ext; rfl
      have hrj : r.succ ≤ j := Fin.le_def.mpr (by
        have := Fin.le_def.mp hkj; simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; exact this)
      rw [hc, Homotopy.cylinderStep_succ, Homotopy.cylinderStep_succ, Category.assoc,
        ← Fin.castSucc_succ, ← Y.δ_comp_δ hrj,
        ← H.h_castSucc_comp_δ_succ_of_lt_assoc j r (lt_of_lt_of_le r.castSucc_lt_succ hrj)]
  · have hlt : j.castSucc < k := not_le.mp hkj
    rw [SimplexCategory.δ_comp_toMk₁_of_lt k j hlt]
    change X.δ j ≫ H.cylinderStep (SimplexCategory.toMk₁Equiv.symm
      (SimplexCategory.toMk₁Equiv _)) = _; rw [Equiv.symm_apply_apply]
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt); rw [Fin.pred_succ]
    cases i using Fin.cases with
    | zero =>
      obtain rfl : j = 0 := Fin.ext (by
        have := Fin.lt_def.mp hlt
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, zero_add] at this ⊢; omega)
      rw [Homotopy.cylinderStep_zero, Homotopy.cylinderStep_succ, Category.assoc,
        ← Y.δ_comp_δ_self, Fin.castSucc_zero, H.h_zero_comp_δ_zero_assoc,
        SimplicialObject.δ_naturality]
    | succ r =>
      rw [Homotopy.cylinderStep_succ, Homotopy.cylinderStep_succ]
      have hle : j ≤ r.succ := Fin.le_def.mpr (by
        have := Fin.lt_def.mp hlt; simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega)
      rcases lt_or_eq_of_le hle with hjr | rfl
      · rw [← H.h_succ_comp_δ_castSucc_of_lt_assoc j r (Fin.le_castSucc_iff.mpr hjr),
          Category.assoc, Y.δ_comp_δ (le_of_lt hjr)]
      · have hcs : r.succ.castSucc = r.castSucc.succ := Fin.castSucc_succ r
        rw [Category.assoc, ← Y.δ_comp_δ_self, hcs, H.h_succ_comp_δ_castSucc_succ_assoc r, ← hcs,
          Y.δ_comp_δ_self, ← H.h_castSucc_comp_δ_succ_of_lt_assoc r.succ r r.castSucc_lt_succ]

/-- Compatibility of `Homotopy.cylinderStep` with degeneracy maps `σ j` and
`SimplexCategory.toMk₁`. -/
@[reassoc]
theorem Homotopy.σ_comp_cylinderStep (H : Homotopy f g) {n : ℕ} (j : Fin (n + 1))
    (k : Fin (n + 2)) :
    X.σ j ≫ H.cylinderStep (SimplexCategory.toMk₁Equiv.symm (SimplexCategory.σ j ≫
      SimplexCategory.toMk₁ k)) = H.cylinderStep k ≫ Y.σ j := by
  by_cases hkj : k ≤ j.castSucc
  · rw [SimplexCategory.σ_comp_toMk₁_of_le k j hkj]
    change X.σ j ≫ H.cylinderStep (SimplexCategory.toMk₁Equiv.symm
      (SimplexCategory.toMk₁Equiv _)) = _; rw [Equiv.symm_apply_apply]
    cases k using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, Homotopy.cylinderStep_zero, Homotopy.cylinderStep_zero,
        SimplicialObject.σ_naturality]
    | succ i =>
      have hij : i ≤ j := Fin.le_def.mpr (by
        have := Fin.le_def.mp hkj; simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega)
      rw [Fin.castSucc_succ, Homotopy.cylinderStep_succ, Homotopy.cylinderStep_succ,
        ← H.h_comp_σ_succ_of_lt_assoc j i hij, ← Fin.castSucc_succ, Y.δ_comp_σ_of_le hkj,
        Category.assoc]
  · have hlt : j.castSucc < k := not_le.mp hkj
    rw [SimplexCategory.σ_comp_toMk₁_of_lt k j hlt]
    change X.σ j ≫ H.cylinderStep (SimplexCategory.toMk₁Equiv.symm
      (SimplexCategory.toMk₁Equiv _)) = _; rw [Equiv.symm_apply_apply]
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt)
    have hji : j ≤ i := Fin.le_def.mpr (by
      have := Fin.lt_def.mp hlt; simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega)
    rw [Homotopy.cylinderStep_succ, Homotopy.cylinderStep_succ,
      ← H.h_comp_σ_castSucc_of_le_assoc j i hji,
      Y.δ_comp_σ_of_gt (lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr hji) i.castSucc_lt_succ),
      Category.assoc]

/-- Compatibility of `Homotopy.cylinderStep` with every morphism `θ : ⦋m⦌ ⟶ ⦋n⦌` in
`SimplexCategory`. -/
@[reassoc]
theorem Homotopy.map_comp_cylinderStep (H : Homotopy f g) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (k : Fin (n + 2)) :
    X.map (Quiver.Hom.op θ) ≫
      H.cylinderStep (SimplexCategory.toMk₁Equiv.symm (θ ≫ SimplexCategory.toMk₁ k)) =
      H.cylinderStep k ≫ Y.map (Quiver.Hom.op θ) := by
  let W : MorphismProperty SimplexCategory := fun a b φ ↦ ∀ (r : Fin (b.len + 2)),
    X.map (Quiver.Hom.op φ) ≫
      H.cylinderStep (SimplexCategory.toMk₁Equiv.symm (φ ≫ SimplexCategory.toMk₁ r)) =
      H.cylinderStep r ≫ Y.map (Quiver.Hom.op φ)
  have : W.IsMultiplicative :=
    { id_mem a r := by
        rcases a with ⟨a⟩
        change X.map (Quiver.Hom.op (𝟙 ⦋a⦌)) ≫
          H.cylinderStep (SimplexCategory.toMk₁Equiv.symm (𝟙 ⦋a⦌ ≫ SimplexCategory.toMk₁ r)) =
          H.cylinderStep r ≫ Y.map (Quiver.Hom.op (𝟙 ⦋a⦌))
        rw [Category.id_comp, op_id, X.map_id, Y.map_id, Category.id_comp, Category.comp_id]
        exact congrArg H.cylinderStep (Equiv.symm_apply_apply SimplexCategory.toMk₁Equiv r)
      comp_mem {a b c} φ ψ hφ hψ r := by
        rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
        dsimp [W] at hφ hψ ⊢
        have heq := Equiv.apply_symm_apply SimplexCategory.toMk₁Equiv (ψ ≫ SimplexCategory.toMk₁ r)
        change SimplexCategory.toMk₁ _ = _ at heq
        rw [X.map_comp, Y.map_comp, Category.assoc, Category.assoc φ, ← heq, hφ,
          ← Category.assoc (X.map _), hψ, Category.assoc] }
  have hW : W = ⊤ := SimplexCategory.morphismProperty_eq_top W
    (fun i r ↦ H.δ_comp_cylinderStep i r) (fun i r ↦ H.σ_comp_cylinderStep i r)
  exact (hW.symm ▸ trivial : W θ) k

end CylinderStep

section DiscreteCylinder

/-- The discrete-interval cylinder simplicial space `X × Δ[1]_disc` sending `k : SimplexCategoryᵒᵖ`
to `TopCat.of (X.obj k × TopCat.discrete.obj (k.unop ⟶ ⦋1⦌))`. -/
@[expose] def discreteCylinder (X : SimplicialObject TopCat.{u}) : SimplicialObject TopCat.{u} where
  obj k := TopCat.of (X.obj k × TopCat.discrete.obj (k.unop ⟶ ⦋1⦌))
  map {k l} θ := TopCat.ofHom <| (X.map θ).hom.prodMap
    ⟨fun φ ↦ θ.unop ≫ φ, by
      have : DiscreteTopology (TopCat.discrete.obj (k.unop ⟶ ⦋1⦌)) := inferInstance
      exact continuous_of_discreteTopology⟩
  map_id k := TopCat.ext fun ⟨x, φ⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (X.map_id k) x) (Category.id_comp φ)
  map_comp θ η := TopCat.ext fun ⟨x, φ⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (X.map_comp θ η) x) (Category.assoc η.unop θ.unop φ)

/-- Object evaluation of `discreteCylinder X` at `k` is
`TopCat.of (X.obj k × TopCat.discrete.obj (k.unop ⟶ ⦋1⦌))`. -/
@[simp, grind =] theorem discreteCylinder_obj (X : SimplicialObject TopCat.{u})
    (k : SimplexCategoryᵒᵖ) :
    (discreteCylinder X).obj k = TopCat.of (X.obj k × TopCat.discrete.obj (k.unop ⟶ ⦋1⦌)) := rfl

/-- Morphism action of `discreteCylinder X` sends `(x, φ)` to `(X.map θ x, θ.unop ≫ φ)`. -/
@[simp, grind =] theorem discreteCylinder_map_apply (X : SimplicialObject TopCat.{u})
    {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (p : (discreteCylinder X).obj k) :
    dsimp% (discreteCylinder X).map θ p = (X.map θ p.1, θ.unop ≫ p.2) := rfl

/-- Bottom inclusion `X ⟶ discreteCylinder X` at vertex `0` (`SimplexCategory.const _ ⦋1⦌ 0`). -/
@[expose] def discreteCylinderι₀ (X : SimplicialObject TopCat.{u}) : X ⟶ discreteCylinder X where
  app k := TopCat.ofHom <| (ContinuousMap.id (X.obj k)).prodMk
    (ContinuousMap.const _ (SimplexCategory.const k.unop ⦋1⦌ 0))
  naturality _ _ _ := TopCat.ext fun _ ↦ Prod.ext rfl (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Component evaluation of `discreteCylinderι₀ X` sends `x` to `(x, const k.unop ⦋1⦌ 0)`. -/
@[simp, grind =] theorem discreteCylinderι₀_app_apply (X : SimplicialObject TopCat.{u})
    (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    dsimp% (discreteCylinderι₀ X).app k x =
      ((x, SimplexCategory.const k.unop ⦋1⦌ 0) : (discreteCylinder X).obj k) := rfl

/-- Top inclusion `X ⟶ discreteCylinder X` at vertex `1` (`SimplexCategory.const _ ⦋1⦌ 1`). -/
@[expose] def discreteCylinderι₁ (X : SimplicialObject TopCat.{u}) : X ⟶ discreteCylinder X where
  app k := TopCat.ofHom <| (ContinuousMap.id (X.obj k)).prodMk
    (ContinuousMap.const _ (SimplexCategory.const k.unop ⦋1⦌ 1))
  naturality _ _ _ := TopCat.ext fun _ ↦ Prod.ext rfl (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Component evaluation of `discreteCylinderι₁ X` sends `x` to `(x, const k.unop ⦋1⦌ 1)`. -/
@[simp, grind =] theorem discreteCylinderι₁_app_apply (X : SimplicialObject TopCat.{u})
    (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    dsimp% (discreteCylinderι₁ X).app k x =
      ((x, SimplexCategory.const k.unop ⦋1⦌ 1) : (discreteCylinder X).obj k) := rfl

private theorem toMk₁Equiv_symm_const_zero (n : ℕ) :
    SimplexCategory.toMk₁Equiv.symm (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) = Fin.last (n + 1) := by
  apply SimplexCategory.toMk₁Equiv.injective; rw [Equiv.apply_symm_apply]
  refine ConcreteCategory.hom_ext _ _ fun j ↦ ?_
  change _ = if j.castSucc < Fin.last (n + 1) then (0 : Fin 2) else 1
  rw [ite_eq_left (Fin.castSucc_lt_last j)]; rfl

private theorem toMk₁Equiv_symm_const_one (n : ℕ) :
    SimplexCategory.toMk₁Equiv.symm (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1) = 0 := by
  apply SimplexCategory.toMk₁Equiv.injective; rw [Equiv.apply_symm_apply]
  refine ConcreteCategory.hom_ext _ _ fun j ↦ ?_
  change _ = if j.castSucc < (0 : Fin (n + 2)) then (0 : Fin 2) else 1
  rw [ite_eq_right (not_lt.mpr (Fin.zero_le _))]; rfl

/-- A combinatorial simplicial homotopy `H : Homotopy f g` in `SimplicialObject TopCat.{u}` induces
a morphism of simplicial spaces `discreteCylinder X ⟶ Y`. -/
@[expose] def Homotopy.toDiscreteCylinder {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) : discreteCylinder X ⟶ Y where
  app k := TopCat.ofHom
    ⟨fun p ↦ H.cylinderStep (n := k.unop.len) (SimplexCategory.toMk₁Equiv.symm p.2) p.1, by
      have : DiscreteTopology (TopCat.discrete.obj (k.unop ⟶ ⦋1⦌)) := inferInstance
      exact continuous_prod_of_discrete_right.mpr fun φ ↦
        (H.cylinderStep (n := k.unop.len) (SimplexCategory.toMk₁Equiv.symm φ)).hom.continuous⟩
  naturality {k l} θ := by
    rcases k with ⟨⟨n⟩⟩; rcases l with ⟨⟨m⟩⟩; apply TopCat.ext; rintro ⟨x, φ⟩
    have hφ : SimplexCategory.toMk₁ (SimplexCategory.toMk₁Equiv.symm φ) = φ :=
      Equiv.apply_symm_apply SimplexCategory.toMk₁Equiv φ
    have hm := ConcreteCategory.congr_hom
      (H.map_comp_cylinderStep θ.unop (SimplexCategory.toMk₁Equiv.symm φ)) x
    rwa [hφ] at hm

/-- Component evaluation of `H.toDiscreteCylinder` on `p = (x, φ)` equals
`H.cylinderStep (toMk₁Equiv.symm p.2) p.1`. -/
@[simp, grind =] theorem Homotopy.toDiscreteCylinder_app_apply
    {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y} (H : Homotopy f g) {n : ℕ}
    (p : (discreteCylinder X) _⦋n⦌) :
    dsimp% H.toDiscreteCylinder.app (Opposite.op ⦋n⦌) p =
      H.cylinderStep (SimplexCategory.toMk₁Equiv.symm p.2) p.1 := rfl

/-- Restricting `H.toDiscreteCylinder` along `discreteCylinderι₀ X` recovers `f`. -/
@[reassoc (attr := simp)] theorem discreteCylinderι₀_comp_toDiscreteCylinder
    {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y} (H : Homotopy f g) :
    discreteCylinderι₀ X ≫ H.toDiscreteCylinder = f := by
  ext ⟨⟨n⟩⟩ x
  change H.cylinderStep (SimplexCategory.toMk₁Equiv.symm (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0)) x = _
  rw [toMk₁Equiv_symm_const_zero, Homotopy.cylinderStep_last]

/-- Restricting `H.toDiscreteCylinder` along `discreteCylinderι₁ X` recovers `g`. -/
@[reassoc (attr := simp)] theorem discreteCylinderι₁_comp_toDiscreteCylinder
    {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y} (H : Homotopy f g) :
    discreteCylinderι₁ X ≫ H.toDiscreteCylinder = g := by
  ext ⟨⟨n⟩⟩ x
  change H.cylinderStep (SimplexCategory.toMk₁Equiv.symm (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1)) x = _
  rw [toMk₁Equiv_symm_const_one, Homotopy.cylinderStep_zero]

end DiscreteCylinder

end CategoryTheory.SimplicialObject

namespace SSet

private theorem toMk₁Equiv_symm_stdSimplex_objEquiv {n : ℕ} (k : Fin (n + 2)) :
    SimplexCategory.toMk₁Equiv.symm (stdSimplex.objEquiv (stdSimplex.objMk₁.{u} k)) = k :=
  SimplexCategory.toMk₁Equiv.injective <| (Equiv.apply_symm_apply _ _).trans
    (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Construct a cylinder homotopy `SSet.Homotopy f g` (`X ⊗ Δ[1] ⟶ Y`) from a combinatorial
simplicial homotopy `SimplicialObject.Homotopy f g`. -/
@[expose] def Homotopy.ofSimplicialObjectHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) : SSet.Homotopy f g where
  h :=
    { app Δ := TypeCat.ofHom fun p ↦
        H.cylinderStep (n := Δ.unop.len)
          (SimplexCategory.toMk₁Equiv.symm (stdSimplex.objEquiv p.2)) p.1
      naturality {Δ₁ Δ₂} θ := by
        rcases Δ₁ with ⟨⟨n⟩⟩; rcases Δ₂ with ⟨⟨m⟩⟩; ext ⟨x, y⟩
        have hy : SimplexCategory.toMk₁
            (SimplexCategory.toMk₁Equiv.symm (stdSimplex.objEquiv y)) = stdSimplex.objEquiv y :=
          Equiv.apply_symm_apply SimplexCategory.toMk₁Equiv _
        have hm := ConcreteCategory.congr_hom
          (H.map_comp_cylinderStep θ.unop
            (SimplexCategory.toMk₁Equiv.symm (stdSimplex.objEquiv y))) x
        rw [hy] at hm
        change H.cylinderStep
            (SimplexCategory.toMk₁Equiv.symm (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ y)))
            (X.map θ x) =
          Y.map θ (H.cylinderStep (SimplexCategory.toMk₁Equiv.symm (stdSimplex.objEquiv y)) x)
        rwa [stdSimplex.map_apply, Equiv.apply_symm_apply] }
  h₀ := by
    ext ⟨⟨n⟩⟩ x
    change H.cylinderStep
      (SimplexCategory.toMk₁Equiv.symm (stdSimplex.objEquiv ((ι₀.app (Opposite.op ⦋n⦌) x).2))) x =
      f.app (Opposite.op ⦋n⦌) x
    rw [show stdSimplex.objEquiv ((ι₀.app (Opposite.op ⦋n⦌) x).2) = SimplexCategory.const ⦋n⦌ ⦋1⦌ 0
        from ConcreteCategory.hom_ext _ _ fun k ↦ ι₀_app_snd_apply x k,
      CategoryTheory.SimplicialObject.toMk₁Equiv_symm_const_zero,
      SimplicialObject.Homotopy.cylinderStep_last]
  h₁ := by
    ext ⟨⟨n⟩⟩ x
    change H.cylinderStep
      (SimplexCategory.toMk₁Equiv.symm (stdSimplex.objEquiv ((ι₁.app (Opposite.op ⦋n⦌) x).2))) x =
      g.app (Opposite.op ⦋n⦌) x
    rw [show stdSimplex.objEquiv ((ι₁.app (Opposite.op ⦋n⦌) x).2) = SimplexCategory.const ⦋n⦌ ⦋1⦌ 1
        from ConcreteCategory.hom_ext _ _ fun k ↦ ι₁_app_snd_apply x k,
      CategoryTheory.SimplicialObject.toMk₁Equiv_symm_const_one,
      SimplicialObject.Homotopy.cylinderStep_zero]
  rel := by ext ⟨⟨n⟩⟩ ⟨⟨_, hx⟩, _⟩; exact False.elim hx

/-- Component evaluation of `(Homotopy.ofSimplicialObjectHomotopy H).h` on `p`. -/
@[simp, grind =] theorem Homotopy.ofSimplicialObjectHomotopy_h_app_apply
    {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SimplicialObject.Homotopy f g) {n : ℕ}
    (p : (X ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    dsimp% (Homotopy.ofSimplicialObjectHomotopy H).h.app (Opposite.op ⦋n⦌) p =
      H.cylinderStep (SimplexCategory.toMk₁Equiv.symm (stdSimplex.objEquiv p.2)) p.1 := rfl

/-- Equivalence `SSet.Homotopy f g ≃ CategoryTheory.SimplicialObject.Homotopy f g` between
cylinder homotopies `X ⊗ Δ[1] ⟶ Y` and combinatorial simplicial homotopies in `SSet`. -/
@[expose] def homotopyEquivSimplicialObjectHomotopy {X Y : SSet.{u}} (f g : X ⟶ Y) :
    SSet.Homotopy f g ≃ CategoryTheory.SimplicialObject.Homotopy f g where
  toFun := Homotopy.toSimplicialObjectHomotopy
  invFun := Homotopy.ofSimplicialObjectHomotopy
  left_inv H := by
    apply RelativeMorphism.Homotopy.ext; ext ⟨⟨n⟩⟩ ⟨x, y⟩
    obtain ⟨k, rfl⟩ := stdSimplex.objMk₁_surjective y
    change (H.toSimplicialObjectHomotopy.cylinderStep
      (SimplexCategory.toMk₁Equiv.symm (stdSimplex.objEquiv (stdSimplex.objMk₁ k)))) x =
      H.h.app (Opposite.op ⦋n⦌) (x, stdSimplex.objMk₁ k)
    rw [toMk₁Equiv_symm_stdSimplex_objEquiv]
    have hcod (r : Fin (n + 2)) :
        (yonedaEquiv.symm x ▷ Δ[1]).app (Opposite.op ⦋n⦌)
          (prodStdSimplex₁.codimOneSimplex r).val = (x, stdSimplex.objMk₁ r) :=
      Prod.ext ((yonedaEquiv_symm_app_objEquiv_symm x (𝟙 ⦋n⦌)).trans
        (by rw [op_id, X.map_id, types_id_apply])) rfl
    cases k using Fin.cases with
    | zero =>
      change Y.δ 0 (H.h.app (Opposite.op ⦋n + 1⦌)
        ((yonedaEquiv.symm x ▷ Δ[1]).app (Opposite.op ⦋n + 1⦌)
          (prodStdSimplex₁.nonDegenerateEquiv 0).val)) = _
      rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
      conv_lhs => rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl]
      rw [prodStdSimplex₁.δ_castSucc_nonDegenerateEquiv 0, Fin.castSucc_zero, hcod 0]
    | succ i =>
      change Y.δ i.succ (H.h.app (Opposite.op ⦋n + 1⦌)
        ((yonedaEquiv.symm x ▷ Δ[1]).app (Opposite.op ⦋n + 1⦌)
          (prodStdSimplex₁.nonDegenerateEquiv i).val)) = _
      rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply,
        prodStdSimplex₁.δ_succ_nonDegenerateEquiv i, hcod i.succ]
  right_inv H := by
    ext n i x
    let q : X _⦋n + 1⦌ ⊗ Δ[1] _⦋n + 1⦌ :=
      (yonedaEquiv.symm x ▷ Δ[1]).app (Opposite.op ⦋n + 1⦌)
        (prodStdSimplex₁.nonDegenerateEquiv i).val
    change H.cylinderStep (SimplexCategory.toMk₁Equiv.symm (stdSimplex.objEquiv q.2)) q.1 = H.h i x
    rw [show q.2 = stdSimplex.objMk₁ i.succ.castSucc from rfl,
      toMk₁Equiv_symm_stdSimplex_objEquiv,
      show q.1 = X.σ i x from yonedaEquiv_symm_app_objEquiv_symm x (SimplexCategory.σ i),
      Fin.castSucc_succ]
    exact ConcreteCategory.congr_hom (H.σ_comp_cylinderStep_succ i) x

/-- Forward application of `homotopyEquivSimplicialObjectHomotopy f g` is
`Homotopy.toSimplicialObjectHomotopy`. -/
@[simp, grind =] theorem homotopyEquivSimplicialObjectHomotopy_apply {X Y : SSet.{u}}
    (f g : X ⟶ Y) (H : SSet.Homotopy f g) :
    homotopyEquivSimplicialObjectHomotopy f g H = H.toSimplicialObjectHomotopy := rfl

/-- Inverse application of `homotopyEquivSimplicialObjectHomotopy f g` is
`Homotopy.ofSimplicialObjectHomotopy`. -/
@[simp, grind =] theorem homotopyEquivSimplicialObjectHomotopy_symm_apply {X Y : SSet.{u}}
    (f g : X ⟶ Y) (H : CategoryTheory.SimplicialObject.Homotopy f g) :
    (homotopyEquivSimplicialObjectHomotopy f g).symm H =
      Homotopy.ofSimplicialObjectHomotopy H := rfl

end SSet

namespace CategoryTheory.SimplicialObject

section PrismRealization

open unitInterval

private def simplexPrismPush {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) {p : ℕ} (x : X _⦋p⦌) :
    SSet.toSimplicialTop.obj (Δ[p] ⊗ Δ[1] : SSet.{u}) ⟶ Y where
  app m := TopCat.ofHom (X := TopCat.discrete.obj ((Δ[p] ⊗ Δ[1] : SSet.{u}).obj m))
    ⟨fun q ↦
      let q' : (Δ[p] ⊗ Δ[1] : SSet.{u}).obj m := q
      H.toDiscreteCylinder.app m
        (X.map (SSet.stdSimplex.objEquiv q'.1).op x, SSet.stdSimplex.objEquiv q'.2),
      continuous_of_discreteTopology⟩
  naturality {m m'} θ := TopCat.ext fun ⟨α, φ⟩ ↦ by
    have hα : SSet.stdSimplex.objEquiv ((Δ[p] : SSet.{u}).map θ α) =
        θ.unop ≫ SSet.stdSimplex.objEquiv α := by
      rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply]
    have hφ : SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ φ) =
        θ.unop ≫ SSet.stdSimplex.objEquiv φ := by
      rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply]
    have hX : X.map (θ.unop ≫ SSet.stdSimplex.objEquiv α).op x =
        X.map θ (X.map (SSet.stdSimplex.objEquiv α).op x) := by
      rw [op_comp, X.map_comp, TopCat.comp_app]; rfl
    change H.toDiscreteCylinder.app m'
        (X.map (SSet.stdSimplex.objEquiv ((Δ[p] : SSet.{u}).map θ α)).op x,
          SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ φ)) =
      (H.toDiscreteCylinder.app m ≫ Y.map θ)
        (X.map (SSet.stdSimplex.objEquiv α).op x, SSet.stdSimplex.objEquiv φ)
    rw [hα, hφ, hX, ← H.toDiscreteCylinder.naturality θ]; rfl

private theorem simplexPrismPush_naturality {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    SSet.toSimplicialTop.map (SSet.stdSimplex.map θ ▷ Δ[1]) ≫
      simplexPrismPush H x = simplexPrismPush H (X.map θ.op x) := by
  refine NatTrans.ext (funext fun r ↦ TopCat.ext fun ⟨α, φ⟩ ↦ ?_)
  have hα : SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map θ).app r α) =
      SSet.stdSimplex.objEquiv α ≫ θ := by
    conv_lhs => rw [show α = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv α) from
      (Equiv.symm_apply_apply _ _).symm, ← SSet.stdSimplex.objEquiv_symm_comp]
    exact Equiv.apply_symm_apply _ _
  change H.toDiscreteCylinder.app r
      (X.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map θ).app r α)).op x,
        SSet.stdSimplex.objEquiv φ) =
    H.toDiscreteCylinder.app r
      (X.map (SSet.stdSimplex.objEquiv α).op (X.map θ.op x), SSet.stdSimplex.objEquiv φ)
  rw [hα, op_comp, X.map_comp, TopCat.comp_app]

private theorem map_simplexPrismPush_inv_toTopObjMk {X Y : SimplicialObject TopCat.{u}}
    {f g : X ⟶ Y} (H : Homotopy f g) {p n : ℕ} (x : X _⦋p⦌)
    (q : (Δ[p] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    geometricRealization.map (simplexPrismPush H x)
      ((SSet.geometricRealizationIso (Δ[p] ⊗ Δ[1] : SSet.{u})).inv (SSet.toTopObjMk q w)) =
      geometricRealization.ι Y ⦋n⦌
        (H.cylinderStep (SimplexCategory.toMk₁Equiv.symm
            (SSet.stdSimplex.objEquiv
              ((CartesianMonoidalCategory.snd (Δ[p] : SSet.{u}) Δ[1]).app _ q)))
          (X.map (SSet.stdSimplex.objEquiv
              ((CartesianMonoidalCategory.fst (Δ[p] : SSet.{u}) Δ[1]).app _ q)).op x),
          TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋n⦌) w) := by
  rw [SSet.geometricRealizationIso_inv_toTopObjMk]
  exact geometricRealization.map_ι (simplexPrismPush H x) ⦋n⦌
    (q : (SSet.toSimplicialTop.obj (Δ[p] ⊗ Δ[1] : SSet.{u})) _⦋n⦌)
    (TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋n⦌) w)

private theorem toTopObjMk_surjective (K : SSet.{u}) (u : |K|) :
    ∃ (n : ℕ) (q : K _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))), SSet.toTopObjMk q w = u := by
  obtain ⟨⟨n⟩, q, t, hq⟩ := geometricRealization.ι_jointly_surjective (SSet.toSimplicialTop.obj K)
    ((SSet.geometricRealizationIso K).inv u)
  let q' : K _⦋n⦌ := q
  refine ⟨n, q', (TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋n⦌)).symm t, ?_⟩
  exact (SSet.geometricRealizationIso_hom_ι K n q' t).symm.trans <|
    (congrArg (SSet.geometricRealizationIso K).hom hq).trans
      (ConcreteCategory.congr_hom (SSet.geometricRealizationIso K).inv_hom_id u)

private theorem t2Space_toTop_prodStdSimplex₁ (p : ℕ) : T2Space |(Δ[p] ⊗ Δ[1] : SSet.{u})| := by
  let T : TopCat.{u} := TopCat.of (ULift.{u} (StdSimplex ℝ (Fin (p + 1) × Fin 2)))
  let Φ : |(Δ[p] ⊗ Δ[1] : SSet.{u})| ⟶ T :=
    (sSetTopAdj.homEquiv (Δ[p] ⊗ Δ[1] : SSet.{u}) T).symm
      { app Δ := TypeCat.ofHom fun q ↦ (TopCat.toSSetObjEquiv T Δ).symm
          ⟨fun w ↦ ULift.up (StdSimplex.map (SSet.prodStdSimplex.objEquiv q) w),
            continuous_uliftUp.comp (StdSimplex.continuous_map ℝ _)⟩
        naturality Δ Δ' θ := by
          rcases Δ with ⟨⟨m⟩⟩; rcases Δ' with ⟨⟨n⟩⟩
          ext q; apply (TopCat.toSSetObjEquiv T (op ⦋n⦌)).injective
          refine ContinuousMap.ext fun w ↦ ULift.ext ?_
          change ((TopCat.toSSetObjEquiv T (op ⦋n⦌))
              ((TopCat.toSSetObjEquiv T (op ⦋n⦌)).symm _) w).down =
            ((TopCat.toSSetObjEquiv T (op ⦋n⦌))
              ((TopCat.toSSet.obj T).map θ.unop.op ((TopCat.toSSetObjEquiv T (op ⦋m⦌)).symm _))
              w).down
          rw [Equiv.apply_symm_apply, TopCat.toSSetObjEquiv_naturality_apply,
            Equiv.apply_symm_apply]
          exact (StdSimplex.map_map w θ.unop (SSet.prodStdSimplex.objEquiv q)).symm }
  have hΦ {n : ℕ} (q : (Δ[p] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
      (Φ (SSet.toTopObjMk q w)).down = StdSimplex.map (SSet.prodStdSimplex.objEquiv q) w := by
    rw [SSet.apply_toTopObjMk]
    dsimp only [Φ]
    rw [Equiv.apply_symm_apply]
    change (TopCat.toSSetObjEquiv T (op ⦋n⦌) ((TopCat.toSSetObjEquiv T (op ⦋n⦌)).symm _) w).down = _
    rw [Equiv.apply_symm_apply]; rfl
  have hT : T2Space T := T2Space.of_injective_continuous ULift.down_injective continuous_uliftDown
  refine T2Space.of_injective_continuous (f := Φ) (fun u₁ u₂ h ↦ ?_) Φ.hom.continuous
  obtain ⟨n₁, q₁, w₁, rfl⟩ := toTopObjMk_surjective _ u₁
  obtain ⟨n₂, q₂, w₂, rfl⟩ := toTopObjMk_surjective _ u₂
  exact SSet.prodStdSimplex.toTopObjMk_eq_of_map_eq <|
    (hΦ q₁ w₁).symm.trans ((congrArg ULift.down h).trans (hΦ q₂ w₂))

private noncomputable def prismCover (p : ℕ) :
    Fin (p + 1) × StdSimplex ℝ (Fin (p + 2)) → |(Δ[p] ⊗ Δ[1] : SSet.{u})| :=
  fun q ↦ SSet.toTopObjMk (SSet.prodStdSimplex₁.nonDegenerateEquiv.{u} q.1).val q.2

private theorem isProperMap_prismCover (p : ℕ) : IsProperMap (prismCover.{u} p) := by
  have : T2Space |(Δ[p] ⊗ Δ[1] : SSet.{u})| := t2Space_toTop_prodStdSimplex₁.{u} p
  exact (continuous_prod_of_discrete_left.mpr fun k ↦
    SSet.continuous_toTopObjMk (SSet.prodStdSimplex₁.nonDegenerateEquiv.{u} k).val).isProperMap

private theorem surjective_prismCover (p : ℕ) : Function.Surjective (prismCover.{u} p) := by
  intro u
  obtain ⟨n, q, w, rfl⟩ := toTopObjMk_surjective _ u
  have hmem : q ∈ (SSet.prodStdSimplex₁.filtration.{u} (Fin.last p)).obj (op ⦋n⦌) := by
    rw [SSet.prodStdSimplex₁.filtration_last]; trivial
  simp only [SSet.prodStdSimplex₁.filtration, Subfunctor.iSup_obj, Set.mem_iUnion] at hmem
  obtain ⟨⟨k, _⟩, hk⟩ := hmem
  obtain ⟨θ, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ q).mp hk
  exact ⟨(k, StdSimplex.map θ w), (SSet.toTopObjMk_map θ _ w).symm⟩

private noncomputable def prismEval {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) (p : ℕ) (q : (X _⦋p⦌ : Type u) × |(Δ[p] ⊗ Δ[1] : SSet.{u})|) :
    geometricRealization Y :=
  geometricRealization.map (simplexPrismPush H q.1)
    ((SSet.geometricRealizationIso (Δ[p] ⊗ Δ[1] : SSet.{u})).inv q.2)

private theorem continuous_prismEval {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) (p : ℕ) : Continuous (prismEval H p) := by
  have hq : IsQuotientMap (Prod.map (id : X _⦋p⦌ → X _⦋p⦌) (prismCover.{u} p)) :=
    (isProperMap_id.prodMap (isProperMap_prismCover.{u} p)).isClosedMap.isQuotientMap
      (isProperMap_id.prodMap (isProperMap_prismCover.{u} p)).continuous
      (Function.surjective_id.prodMap (surjective_prismCover.{u} p))
  rw [hq.continuous_iff]
  have heq : prismEval H p ∘ Prod.map id (prismCover.{u} p) =
      fun q : (X _⦋p⦌ : Type u) × (Fin (p + 1) × StdSimplex ℝ (Fin (p + 2))) ↦
        geometricRealization.ι Y ⦋p + 1⦌
          (H.h q.2.1 q.1, TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋p + 1⦌)
            q.2.2) := by
    funext ⟨x, k, w⟩
    change geometricRealization.map (simplexPrismPush H x)
      ((SSet.geometricRealizationIso (Δ[p] ⊗ Δ[1] : SSet.{u})).inv
        (SSet.toTopObjMk (SSet.prodStdSimplex₁.nonDegenerateEquiv.{u} k).val w)) = _
    rw [map_simplexPrismPush_inv_toTopObjMk]; congr 1; refine Prod.ext ?_ rfl
    have h1 := Equiv.apply_symm_apply SSet.stdSimplex.objEquiv.{u} (SimplexCategory.σ k)
    have h2 : SimplexCategory.toMk₁Equiv.symm (SSet.stdSimplex.objEquiv
        ((CartesianMonoidalCategory.snd (Δ[p] : SSet.{u}) Δ[1]).app _
          (SSet.prodStdSimplex₁.nonDegenerateEquiv.{u} k).val)) = k.castSucc.succ :=
      (SSet.toMk₁Equiv_symm_stdSimplex_objEquiv.{u} k.succ.castSucc).trans (Fin.castSucc_succ k)
    change H.cylinderStep _ (X.map (SSet.stdSimplex.objEquiv
      (SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.σ k))).op x) = H.h k x
    rw [h1, h2]; exact ConcreteCategory.congr_hom (H.σ_comp_cylinderStep_succ k) x
  rw [heq]
  have hcont : Continuous fun z : Fin (p + 1) ×
      ((X _⦋p⦌ : Type u) × StdSimplex ℝ (Fin (p + 2))) ↦
        geometricRealization.ι Y ⦋p + 1⦌
          (H.h z.1 z.2.1, TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋p + 1⦌)
            z.2.2) :=
    continuous_prod_of_discrete_left.mpr fun k ↦
      (geometricRealization.ι Y ⦋p + 1⦌).continuous.comp <|
        ((H.h k).hom.continuous.comp continuous_fst).prodMk
          ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋p + 1⦌)).continuous.comp
            continuous_snd)
  exact hcont.comp <| (continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))

private noncomputable def prismLevelFun {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) (p : ℕ)
    (q : ((X _⦋p⦌ : Type u) × (SimplexCategory.toTop.{u}.obj ⦋p⦌ : Type u)) × I) :
    geometricRealization Y :=
  prismEval H p (q.1.1, SSet.prodStdSimplex₁.prism.{u} p
    ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋p⦌)).symm q.1.2, q.2))

private theorem continuous_prismLevelFun {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) (p : ℕ) : Continuous (prismLevelFun H p) :=
  (continuous_prismEval H p).comp <| (continuous_fst.comp continuous_fst).prodMk <|
    (SSet.prodStdSimplex₁.prism.{u} p).continuous.comp <|
      ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋p⦌)).symm.continuous.comp
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd

private theorem prismLevelFun_map {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌)
    (w : SimplexCategory.toTop.{u}.obj ⦋m⦌) (t : I) :
    prismLevelFun H m ((X.map θ.op x, w), t) =
      prismLevelFun H n ((x, SimplexCategory.toTop.{u}.map θ w), t) := by
  change geometricRealization.map (simplexPrismPush H (X.map θ.op x))
      ((SSet.geometricRealizationIso (Δ[m] ⊗ Δ[1] : SSet.{u})).inv _) =
    geometricRealization.map (simplexPrismPush H x)
      ((SSet.geometricRealizationIso (Δ[n] ⊗ Δ[1] : SSet.{u})).inv _)
  rw [← simplexPrismPush_naturality H θ x, geometricRealization.map_comp, TopCat.comp_app]; congr 1
  have hnat := ConcreteCategory.congr_hom
    (SSet.toSimplicialTopCompGeometricRealizationIso.inv.naturality
      (SSet.stdSimplex.map θ ▷ (Δ[1] : SSet.{u})))
    (SSet.prodStdSimplex₁.prism.{u} m
      ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋m⦌)).symm w, t))
  simp only [Functor.comp_map, geometricRealizationFunctor_map,
    SSet.toSimplicialTopCompGeometricRealizationIso_inv_app] at hnat
  exact hnat.symm.trans (congrArg _ (SSet.prodStdSimplex₁.prism_naturality θ _ t))

private noncomputable def prismSliceDesc {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) (t : I) : C(geometricRealization X, geometricRealization Y) :=
  geometricRealization.desc
    (fun k ↦ ⟨fun p ↦ prismLevelFun H k.len ((p.1, p.2), t),
      (continuous_prismLevelFun H k.len).comp (continuous_id.prodMk continuous_const)⟩)
    (fun m n θ x w ↦ by rcases m with ⟨m⟩; rcases n with ⟨n⟩; exact prismLevelFun_map H θ x w t)

private theorem prismSliceDesc_ι {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) (t : I) (k : SimplexCategory)
    (x : X.obj (Opposite.op k)) (w : SimplexCategory.toTop.{u}.obj k) :
    prismSliceDesc H t (geometricRealization.ι X k (x, w)) =
      prismLevelFun H k.len ((x, w), t) := geometricRealization.desc_ι _ _ k (x, w)

/-- Prism realization of a combinatorial simplicial homotopy `H : Homotopy f g` in
`SimplicialObject TopCat.{u}`, yielding a continuous homotopy between
`(geometricRealization.map f).hom` and `(geometricRealization.map g).hom`. -/
def Homotopy.toGeometricRealization {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y}
    (H : Homotopy f g) :
    ContinuousMap.Homotopy (geometricRealization.map f).hom (geometricRealization.map g).hom where
  toFun q := prismSliceDesc H q.1 q.2
  continuous_toFun :=
    (geometricRealization.isQuotientMap_sigma X).continuous_lift_prod_right <| by
      have hcont : Continuous fun r : Σ k : SimplexCategory,
          ((X.obj (Opposite.op k) : Type u) × (SimplexCategory.toTop.{u}.obj k : Type u)) × I ↦
            prismLevelFun H r.1.len r.2 :=
        continuous_sigma fun k ↦ by rcases k with ⟨p⟩; exact continuous_prismLevelFun H p
      exact (hcont.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)).congr
        fun ⟨t, k, x, w⟩ ↦ (prismSliceDesc_ι H t k x w).symm
  map_zero_left z := by
    obtain ⟨⟨p⟩, x, w, rfl⟩ := geometricRealization.ι_jointly_surjective X z
    refine (prismSliceDesc_ι H 0 ⦋p⦌ x w).trans ?_
    change geometricRealization.map (simplexPrismPush H x)
      ((SSet.geometricRealizationIso (Δ[p] ⊗ Δ[1] : SSet.{u})).inv
        (SSet.prodStdSimplex₁.prism.{u} p
          ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋p⦌)).symm w, 0))) = _
    rw [SSet.prodStdSimplex₁.prism_zero, SSet.toTop_map_toTopObjMk,
      map_simplexPrismPush_inv_toTopObjMk, geometricRealization.map_ι]
    refine congrArg (geometricRealization.ι Y ⦋p⦌) <| Prod.ext ?_
      ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋p⦌)).apply_symm_apply w)
    have hf : (CartesianMonoidalCategory.fst (Δ[p] : SSet.{u}) Δ[1]).app (Opposite.op ⦋p⦌)
        (SSet.ι₀.app (Opposite.op ⦋p⦌) (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋p⦌))) =
        SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋p⦌) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.ι₀_fst _) (Opposite.op ⦋p⦌)) _
    have hs : SSet.stdSimplex.objEquiv
        ((CartesianMonoidalCategory.snd (Δ[p] : SSet.{u}) Δ[1]).app _
          (SSet.ι₀.app _ (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋p⦌)))) =
        SimplexCategory.const ⦋p⦌ ⦋1⦌ 0 :=
      ConcreteCategory.hom_ext _ _ fun j ↦
        SSet.ι₀_app_snd_apply (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋p⦌)) j
    rw [hf, Equiv.apply_symm_apply, hs, op_id, X.map_id, TopCat.id_app,
      toMk₁Equiv_symm_const_zero, Homotopy.cylinderStep_last]
  map_one_left z := by
    obtain ⟨⟨p⟩, x, w, rfl⟩ := geometricRealization.ι_jointly_surjective X z
    refine (prismSliceDesc_ι H 1 ⦋p⦌ x w).trans ?_
    change geometricRealization.map (simplexPrismPush H x)
      ((SSet.geometricRealizationIso (Δ[p] ⊗ Δ[1] : SSet.{u})).inv
        (SSet.prodStdSimplex₁.prism.{u} p
          ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋p⦌)).symm w, 1))) = _
    rw [SSet.prodStdSimplex₁.prism_one, SSet.toTop_map_toTopObjMk,
      map_simplexPrismPush_inv_toTopObjMk, geometricRealization.map_ι]
    refine congrArg (geometricRealization.ι Y ⦋p⦌) <| Prod.ext ?_
      ((TopCat.uliftFunctorObjHomeo.{u} (SimplexCategory.toTop₀.obj ⦋p⦌)).apply_symm_apply w)
    have hf : (CartesianMonoidalCategory.fst (Δ[p] : SSet.{u}) Δ[1]).app (Opposite.op ⦋p⦌)
        (SSet.ι₁.app (Opposite.op ⦋p⦌) (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋p⦌))) =
        SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋p⦌) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.ι₁_fst _) (Opposite.op ⦋p⦌)) _
    have hs : SSet.stdSimplex.objEquiv
        ((CartesianMonoidalCategory.snd (Δ[p] : SSet.{u}) Δ[1]).app _
          (SSet.ι₁.app _ (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋p⦌)))) =
        SimplexCategory.const ⦋p⦌ ⦋1⦌ 1 :=
      ConcreteCategory.hom_ext _ _ fun j ↦
        SSet.ι₁_app_snd_apply (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋p⦌)) j
    rw [hf, Equiv.apply_symm_apply, hs, op_id, X.map_id, TopCat.id_app,
      toMk₁Equiv_symm_const_one, Homotopy.cylinderStep_zero]

/-- Combinatorially simplicially homotopic morphisms of simplicial spaces induce homotopic maps on
thin geometric realizations. -/
theorem geometricRealization.map_homotopic_of_homotopy {X Y : SimplicialObject TopCat.{u}}
    {f g : X ⟶ Y} (H : Homotopy f g) :
    (geometricRealization.map f).hom.Homotopic (geometricRealization.map g).hom :=
  ⟨H.toGeometricRealization⟩

/-- If `Nonempty (Homotopy f g)` in `SimplicialObject TopCat.{u}`, then `geometricRealization.map f`
is a weak homotopy equivalence if and only if `geometricRealization.map g` is. -/
theorem geometricRealization.isWeakHomotopyEquivalence_map_iff_of_homotopy
    {X Y : SimplicialObject TopCat.{u}} {f g : X ⟶ Y} (h : Nonempty (Homotopy f g)) :
    (geometricRealization.map f).hom.IsWeakHomotopyEquivalence ↔
      (geometricRealization.map g).hom.IsWeakHomotopyEquivalence := by
  obtain ⟨H⟩ := h; have hhom := geometricRealization.map_homotopic_of_homotopy H
  exact ⟨fun hf ↦ hf.of_homotopic hhom, fun hg ↦ hg.of_homotopic hhom.symm⟩

end PrismRealization

section HomotopyEquivAndDecalage

/-- Every combinatorial simplicial homotopy equivalence `E : HomotopyEquiv X Y` in
`SimplicialObject TopCat.{u}` induces a homotopy equivalence between `geometricRealization X` and
`geometricRealization Y`. -/
@[expose] def HomotopyEquiv.toGeometricRealizationHomotopyEquiv {X Y : SimplicialObject TopCat.{u}}
    (E : HomotopyEquiv X Y) :
    ContinuousMap.HomotopyEquiv (geometricRealization X) (geometricRealization Y) where
  toFun := (geometricRealization.map E.hom).hom
  invFun := (geometricRealization.map E.inv).hom
  left_inv := by
    simpa [geometricRealization.map_comp, geometricRealization.map_id] using
      geometricRealization.map_homotopic_of_homotopy E.homInvId
  right_inv := by
    simpa [geometricRealization.map_comp, geometricRealization.map_id] using
      geometricRealization.map_homotopic_of_homotopy E.invHomId

/-- Forward map `toFun` of `E.toGeometricRealizationHomotopyEquiv` is
`(geometricRealization.map E.hom).hom`. -/
@[simp, grind =] theorem HomotopyEquiv.toGeometricRealizationHomotopyEquiv_toFun
    {X Y : SimplicialObject TopCat.{u}} (E : HomotopyEquiv X Y) :
    E.toGeometricRealizationHomotopyEquiv.toFun = (geometricRealization.map E.hom).hom := rfl

/-- Inverse map `invFun` of `E.toGeometricRealizationHomotopyEquiv` is
`(geometricRealization.map E.inv).hom`. -/
@[simp, grind =] theorem HomotopyEquiv.toGeometricRealizationHomotopyEquiv_invFun
    {X Y : SimplicialObject TopCat.{u}} (E : HomotopyEquiv X Y) :
    E.toGeometricRealizationHomotopyEquiv.invFun = (geometricRealization.map E.inv).hom := rfl

/-- The forward morphism of any combinatorial simplicial homotopy equivalence induces a weak
homotopy equivalence on thin geometric realizations. -/
theorem HomotopyEquiv.isWeakHomotopyEquivalence_geometricRealization_map
    {X Y : SimplicialObject TopCat.{u}} (E : HomotopyEquiv X Y) :
    (geometricRealization.map E.hom).hom.IsWeakHomotopyEquivalence :=
  E.toGeometricRealizationHomotopyEquiv.isWeakHomotopyEquivalence

/-- An extra degeneracy on an augmented simplicial space `A : SimplicialObject.Augmented TopCat.{u}`
induces a homotopy equivalence `geometricRealization A.left ≃ₕ A.right` with forward map
`(geometricRealization.augment A.hom).hom` and inverse
`(ed.s' ≫ geometricRealization.vertex A.left).hom`. -/
@[expose] def Augmented.ExtraDegeneracy.geometricRealizationHomotopyEquiv
    {A : SimplicialObject.Augmented TopCat.{u}} (ed : A.ExtraDegeneracy) :
    ContinuousMap.HomotopyEquiv (geometricRealization A.left) A.right where
  toFun := (geometricRealization.augment A.hom).hom
  invFun := (ed.s' ≫ geometricRealization.vertex A.left).hom
  left_inv := by
    let e := ed.simplicialHomotopyEquiv.toGeometricRealizationHomotopyEquiv.trans
      (TopCat.homeoOfIso (geometricRealization.constIso A.right)).toHomotopyEquiv
    have hto : geometricRealization.map A.hom ≫ (geometricRealization.constIso A.right).hom =
        geometricRealization.augment A.hom := by ext; simp
    have hc : (geometricRealization.constIso A.right).inv =
        geometricRealization.vertex ((Functor.const _).obj A.right) := by ext; simp
    have hinv : (geometricRealization.constIso A.right).inv ≫ geometricRealization.map ed.section_ =
        ed.s' ≫ geometricRealization.vertex A.left := by
      rw [hc, geometricRealization.vertex_comp_map, ed.section_app_op_mk_zero]
    have hto' : e.toFun = (geometricRealization.augment A.hom).hom := congrArg TopCat.Hom.hom hto
    have hinv' : e.invFun = (ed.s' ≫ geometricRealization.vertex A.left).hom :=
      congrArg TopCat.Hom.hom hinv
    simpa only [hto', hinv'] using e.left_inv
  right_inv := by
    have heq : (ed.s' ≫ geometricRealization.vertex A.left) ≫ geometricRealization.augment A.hom =
        𝟙 A.right := by rw [Category.assoc, geometricRealization.vertex_comp_augment, ed.s'_comp_ε]
    change TopCat.Hom.hom ((ed.s' ≫ geometricRealization.vertex A.left) ≫
      geometricRealization.augment A.hom) |>.Homotopic (TopCat.Hom.hom (𝟙 A.right))
    rw [heq]

/-- Forward map `toFun` of `ed.geometricRealizationHomotopyEquiv` is
`(geometricRealization.augment A.hom).hom`. -/
@[simp, grind =] theorem Augmented.ExtraDegeneracy.geometricRealizationHomotopyEquiv_toFun
    {A : SimplicialObject.Augmented TopCat.{u}} (ed : A.ExtraDegeneracy) :
    ed.geometricRealizationHomotopyEquiv.toFun = (geometricRealization.augment A.hom).hom := rfl

/-- Inverse map `invFun` of `ed.geometricRealizationHomotopyEquiv` is
`(ed.s' ≫ geometricRealization.vertex A.left).hom`. -/
@[simp, grind =] theorem Augmented.ExtraDegeneracy.geometricRealizationHomotopyEquiv_invFun
    {A : SimplicialObject.Augmented TopCat.{u}} (ed : A.ExtraDegeneracy) :
    ed.geometricRealizationHomotopyEquiv.invFun =
      (ed.s' ≫ geometricRealization.vertex A.left).hom := rfl

/-- For every simplicial space `X : SimplicialObject TopCat.{u}`, the thin geometric realization of
Illusie's initial décalage `(decalage TopCat.{u}).obj X` contracts onto `X _⦋0⦌` via a canonical
homotopy equivalence. -/
@[expose] def decalageGeometricRealizationHomotopyEquiv (X : SimplicialObject TopCat.{u}) :
    ContinuousMap.HomotopyEquiv (geometricRealization ((decalage TopCat.{u}).obj X)) (X _⦋0⦌) :=
  (decalageExtraDegeneracy X).geometricRealizationHomotopyEquiv

/-- Forward map `toFun` of `decalageGeometricRealizationHomotopyEquiv X` is
`(geometricRealization.augment (decalageToConstZero X)).hom`. -/
@[simp, grind =] theorem decalageGeometricRealizationHomotopyEquiv_toFun
    (X : SimplicialObject TopCat.{u}) :
    (decalageGeometricRealizationHomotopyEquiv X).toFun =
      (geometricRealization.augment (decalageToConstZero X)).hom := rfl

/-- Inverse map `invFun` of `decalageGeometricRealizationHomotopyEquiv X` is
`(X.σ 0 ≫ geometricRealization.vertex ((decalage TopCat.{u}).obj X)).hom`. -/
@[simp, grind =] theorem decalageGeometricRealizationHomotopyEquiv_invFun
    (X : SimplicialObject TopCat.{u}) :
    (decalageGeometricRealizationHomotopyEquiv X).invFun =
      (X.σ 0 ≫ geometricRealization.vertex ((decalage TopCat.{u}).obj X)).hom := rfl

/-- For every simplicial space `X : SimplicialObject TopCat.{u}`, the thin geometric realization of
the final décalage `(finalDecalage TopCat.{u}).obj X` contracts onto `X _⦋0⦌` via a canonical
homotopy equivalence obtained by conjugating `decalageGeometricRealizationHomotopyEquiv` with
orientation reversal. -/
@[expose] def finalDecalageGeometricRealizationHomotopyEquiv (X : SimplicialObject TopCat.{u}) :
    ContinuousMap.HomotopyEquiv
      (geometricRealization ((finalDecalage TopCat.{u}).obj X)) (X _⦋0⦌) :=
  ((TopCat.homeoOfIso ((geometricRealization.opIso ((finalDecalage TopCat.{u}).obj X)).symm ≪≫
      geometricRealizationFunctor.mapIso
        ((opFunctorCompDecalageIso TopCat.{u}).app X).symm)).toHomotopyEquiv.trans
    (decalageGeometricRealizationHomotopyEquiv (_root_.SimplicialObject.opFunctor.obj X))).trans
    (TopCat.homeoOfIso
      (_root_.SimplicialObject.opObjIso (X := X) (n := Opposite.op ⦋0⦌))).toHomotopyEquiv

end HomotopyEquivAndDecalage

section NonVacuity

/-- The thin geometric realization of the initial décalage of
`TauCeti.topologicalNerve (Codiscrete ℝ)` is nontrivial and homotopy equivalent to `ℝ` via
`decalageGeometricRealizationHomotopyEquiv`, whereas on `SSet.toSimplicialTop.obj Δ[1]` the initial
décalage contracts onto the nontrivial two-point space while failing to be isomorphic to the
constant simplicial space. -/
theorem exists_nontrivial_decalage_realization_homotopyEquiv :
    (∃ (X : SimplicialObject TopCat.{0}),
      Nontrivial (X _⦋0⦌) ∧
      Nontrivial (geometricRealization ((decalage TopCat.{0}).obj X)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv
        (geometricRealization ((decalage TopCat.{0}).obj X)) (X _⦋0⦌))) ∧
    Nontrivial ((SSet.toSimplicialTop.obj (Δ[1] : SSet.{0})) _⦋0⦌) ∧
    IsEmpty (((decalage TopCat.{0}).obj (SSet.toSimplicialTop.obj (Δ[1] : SSet.{0}))) ≅
      (const TopCat.{0}).obj ((SSet.toSimplicialTop.obj (Δ[1] : SSet.{0})) _⦋0⦌)) ∧
    Nonempty (ContinuousMap.HomotopyEquiv
      (geometricRealization
        ((decalage TopCat.{0}).obj (SSet.toSimplicialTop.obj (Δ[1] : SSet.{0}))))
      ((SSet.toSimplicialTop.obj (Δ[1] : SSet.{0})) _⦋0⦌)) := by
  refine ⟨?_, ?_⟩
  · let X : SimplicialObject TopCat.{0} := TauCeti.topologicalNerve (Codiscrete ℝ)
    let x₀ : X _⦋0⦌ := ComposableArrows.mk₀ (Codiscrete.mk (0 : ℝ))
    let x₁ : X _⦋0⦌ := ComposableArrows.mk₀ (Codiscrete.mk (1 : ℝ))
    have hne : x₀ ≠ x₁ := fun h ↦
      zero_ne_one (congrArg (fun z ↦ TauCeti.PairGroupoid.nerveHomeomorph ℝ 0 z 0) h)
    have hcomp (x : X _⦋0⦌) :
        (decalageGeometricRealizationHomotopyEquiv X).toFun
          ((decalageGeometricRealizationHomotopyEquiv X).invFun x) = x := by
      change ((decalageExtraDegeneracy X).s' ≫
        (geometricRealization.vertex ((augmentedDecalage TopCat.{0}).obj X).left ≫
          geometricRealization.augment ((augmentedDecalage TopCat.{0}).obj X).hom)) x = x
      rw [geometricRealization.vertex_comp_augment, (decalageExtraDegeneracy X).s'_comp_ε]; rfl
    exact ⟨X, ⟨x₀, x₁, hne⟩,
      ⟨_, _, fun h ↦ hne ((hcomp x₀).symm.trans ((congrArg _ h).trans (hcomp x₁)))⟩,
      ⟨decalageGeometricRealizationHomotopyEquiv X⟩⟩
  · let K := SSet.toSimplicialTop.obj (Δ[1] : SSet.{0})
    refine ⟨⟨SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1, fun h ↦
      Fin.zero_ne_one (SSet.stdSimplex.obj₀Equiv.symm.injective h)⟩,
      ⟨fun e ↦ ?_⟩, ⟨decalageGeometricRealizationHomotopyEquiv K⟩⟩
    refine isEmpty_decalage_stdSimplex_one_iso_const.false
      (NatIso.ofComponents (fun m ↦ (TopCat.homeoOfIso (e.app m)).toEquiv.toIso) fun θ ↦ ?_)
    ext x; exact ConcreteCategory.congr_hom (e.hom.naturality θ) x

end NonVacuity

end CategoryTheory.SimplicialObject
