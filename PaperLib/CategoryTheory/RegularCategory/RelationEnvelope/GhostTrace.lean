module

public import PaperLib.CategoryTheory.RegularCategory.RelationEnvelope.Subquotient
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Knop's Ghost Algebra Homomorphism and Exact Trace Factorization

This module constructs Knop's ghost algebra homomorphism `ghostAlgHom` on `End W` for every object
`W : LinearRelationCat Fq k t` over an arbitrary commutative ring `k`, defines the recursive
class-function weights `ghostClassWeight` on `GL_m(Fq)`, proves their conjugation invariance
`ghostClassWeight_conj`, and establishes the exact factorization `relTrace_eq_ghostTrace` of the
categorical trace through `ghostAlgHom`.

## Main definitions

- `PaperLib.CategoryTheory.RelationEnvelope.GLm`,
  `PaperLib.CategoryTheory.RelationEnvelope.GhostBlock`,
  `PaperLib.CategoryTheory.RelationEnvelope.GhostAlgebra`:
  general linear groups `GL_m(Fq)` and Knop's ghost algebra
  `∏_{m = 0}^{finrank W} M_{S_m(W)}(k[GL_m(Fq)]ᵐᵒᵖ)`.
- `PaperLib.CategoryTheory.RelationEnvelope.ghostComponentHom`,
  `PaperLib.CategoryTheory.RelationEnvelope.ghostAlgHom`:
  unital $k$-algebra homomorphisms from `End W` into `GhostBlock` and `GhostAlgebra`.
- `PaperLib.CategoryTheory.RelationEnvelope.ghostClassWeight`,
  `PaperLib.CategoryTheory.RelationEnvelope.ghostTrace`:
  recursive class weights on `GL_m(Fq)` and the total ghost trace `GhostAlgebra Fq k W →ₗ[k] k`.

## Main results

- `PaperLib.CategoryTheory.RelationEnvelope.ghostClassWeight_conj`:
  conjugation invariance of `ghostClassWeight` on `GL_m(Fq)`.
- `PaperLib.CategoryTheory.RelationEnvelope.relTrace_eq_ghostTrace`:
  exact factorization `relTrace W f = ghostTrace W (ghostAlgHom W f)` over any commutative ring `k`.

## References

- F. Knop, *Tensor envelopes of regular categories*, Adv. Math. **214** (2007), no. 2, 571–617,
  DOI `10.1016/j.aim.2007.03.001`.
-/

public section

open scoped BigOperators
open CategoryTheory

namespace PaperLib.CategoryTheory.RelationEnvelope

universe u v

section GhostHomomorphism

/-- General linear group `(Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq)` in degree `m`. -/
abbrev GLm (Fq : Type u) [Field Fq] (m : ℕ) : Type u :=
  (Fin m → Fq) ≃ₗ[Fq] (Fin m → Fq)

/-- Degree-`m` matrix block of Knop's ghost algebra attached to `W`. -/
abbrev GhostBlock (Fq : Type u) [Field Fq]
    (k : Type v) [CommRing k] (W : Type u) [AddCommGroup W] [Module Fq W] (m : ℕ) :
    Type (max u v) :=
  Matrix (Subquotient Fq W m) (Subquotient Fq W m) (MonoidAlgebra k (GLm Fq m))ᵐᵒᵖ

/-- Knop's ghost algebra `∏_{m = 0}^{finrank W} M_{S_m(W)}(k[GL_m(Fq)]ᵐᵒᵖ)` attached to an object
`W : LinearRelationCat Fq k t`. -/
abbrev GhostAlgebra (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [CommRing k] {t : k} (W : LinearRelationCat Fq k t) : Type (max u v) :=
  ∀ m : Fin (Module.finrank Fq W + 1), GhostBlock Fq k W m.1

section Construction

variable {Fq : Type u} [Field Fq] [Finite Fq] {k : Type v} [CommRing k] {t : k}

private abbrev RankMaxType (W : LinearRelationCat Fq k t) (m : ℕ) : Type u :=
  { Q : Submodule Fq ((Fin m → Fq) × W) // goursatRank Q = m }

private noncomputable def inclRankMax (W : LinearRelationCat Fq k t) (m : ℕ) :
    (RankMaxType W m →₀ k) →ₗ[k] (LinearRelationCat.of Fq k t (Fin m → Fq) ⟶ W) :=
  Finsupp.lmapDomain k k Subtype.val

private noncomputable def projRankMax (W : LinearRelationCat Fq k t) (m : ℕ) :
    (LinearRelationCat.of Fq k t (Fin m → Fq) ⟶ W) →ₗ[k] (RankMaxType W m →₀ k) :=
  Finsupp.lsum k fun Q ↦
    if h : goursatRank Q = m then Finsupp.lsingle ⟨Q, h⟩ else 0

private theorem projRankMax_single_of_eq {W : LinearRelationCat Fq k t} {m : ℕ}
    {Q : Submodule Fq ((Fin m → Fq) × W)} (h : goursatRank Q = m) (a : k) :
    projRankMax W m (Finsupp.single Q a) = Finsupp.single ⟨Q, h⟩ a := by
  unfold projRankMax; erw [Finsupp.lsum_apply, Finsupp.sum_single_index (by simp [h])]; simp [h]

private theorem projRankMax_single_of_ne {W : LinearRelationCat Fq k t} {m : ℕ}
    {Q : Submodule Fq ((Fin m → Fq) × W)} (h : goursatRank Q ≠ m) (a : k) :
    projRankMax W m (Finsupp.single Q a) = 0 := by
  unfold projRankMax; erw [Finsupp.lsum_apply, Finsupp.sum_single_index (by simp [h])]; simp [h]

private theorem projRankMax_inclRankMax (W : LinearRelationCat Fq k t) (m : ℕ)
    (v : RankMaxType W m →₀ k) :
    projRankMax W m (inclRankMax W m v) = v := by
  suffices hlin : (projRankMax W m).comp (inclRankMax W m) = LinearMap.id from
    congrFun (congrArg DFunLike.coe hlin) v
  refine Finsupp.lhom_ext' fun ⟨Q, hQ⟩ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  erw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; exact projRankMax_single_of_eq hQ 1

private theorem projRankMax_comp_eq (W : LinearRelationCat Fq k t) (m : ℕ)
    (y : LinearRelationCat.of Fq k t (Fin m → Fq) ⟶ W) (f : W ⟶ W) :
    projRankMax W m (y ≫ f) = projRankMax W m (inclRankMax W m (projRankMax W m y) ≫ f) := by
  let Xm := LinearRelationCat.of Fq k t (Fin m → Fq)
  let L : (Submodule Fq ((Fin m → Fq) × W) →₀ k) →ₗ[k]
      (Submodule Fq (W × W) →₀ k) →ₗ[k] (RankMaxType W m →₀ k) :=
    { toFun := fun y' ↦ (projRankMax W m).comp (LinearRelationCat.compBilin Xm W W y')
      map_add' := fun _ _ ↦ by apply LinearMap.ext; intro _; simp [map_add]
      map_smul' := fun _ _ ↦ by apply LinearMap.ext; intro _; simp [map_smul] }
  let R : (Submodule Fq ((Fin m → Fq) × W) →₀ k) →ₗ[k]
      (Submodule Fq (W × W) →₀ k) →ₗ[k] (RankMaxType W m →₀ k) :=
    { toFun := fun y' ↦ (projRankMax W m).comp
        (LinearRelationCat.compBilin Xm W W (inclRankMax W m (projRankMax W m y')))
      map_add' := fun _ _ ↦ by apply LinearMap.ext; intro _; simp [map_add]
      map_smul' := fun _ _ ↦ by apply LinearMap.ext; intro _; simp [map_smul] }
  have hLR : L = R := by
    refine Finsupp.lhom_ext' fun Q ↦ LinearMap.ext_ring <|
      Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
    change projRankMax W m ((Finsupp.single Q (1 : k) : Xm ⟶ W) ≫
        (Finsupp.single P (1 : k) : W ⟶ W)) =
      projRankMax W m (inclRankMax W m (projRankMax W m (Finsupp.single Q (1 : k))) ≫
        (Finsupp.single P (1 : k) : W ⟶ W))
    by_cases hQ : goursatRank Q = m
    · rw [projRankMax_single_of_eq hQ, inclRankMax, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
    · rw [projRankMax_single_of_ne hQ, map_zero, Limits.zero_comp, map_zero,
        LinearRelationCat.single_comp_single]
      have hle₁ : goursatRank Q ≤ m := by simpa [Module.finrank_fin_fun] using goursatRank_le_left Q
      have hle₂ := goursatRank_relComp_le_left Q P
      exact projRankMax_single_of_ne (by omega) _
  exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hLR) y)) f

private noncomputable def actRankMax (W : LinearRelationCat Fq k t) (m : ℕ) :
    End W →ₐ[k] Module.End k (RankMaxType W m →₀ k) where
  toFun f := (projRankMax W m).comp
    ((LinearRelationCat.compBilin
      (LinearRelationCat.of Fq k t (Fin m → Fq)) W W).flip f.asHom ∘ₗ inclRankMax W m)
  map_one' := by
    apply LinearMap.ext; intro v
    change projRankMax W m (inclRankMax W m v ≫ 𝟙 W) = v
    rw [Category.comp_id, projRankMax_inclRankMax]
  map_mul' f₁ f₂ := by
    apply LinearMap.ext; intro v
    change projRankMax W m (inclRankMax W m v ≫ (f₂.asHom ≫ f₁.asHom)) =
      projRankMax W m
        (inclRankMax W m (projRankMax W m (inclRankMax W m v ≫ f₂.asHom)) ≫ f₁.asHom)
    rw [← Category.assoc, projRankMax_comp_eq]
  map_zero' := by
    apply LinearMap.ext; intro v
    change projRankMax W m (inclRankMax W m v ≫ 0) = 0
    rw [Limits.comp_zero, map_zero]
  map_add' f₁ f₂ := by
    apply LinearMap.ext; intro v
    change projRankMax W m (inclRankMax W m v ≫ (f₁.asHom + f₂.asHom)) = _
    rw [Preadditive.comp_add, map_add]
    rfl
  commutes' c := by
    apply LinearMap.ext; intro v
    change projRankMax W m (inclRankMax W m v ≫ (c • 𝟙 W)) = c • v
    rw [Linear.comp_smul, Category.comp_id, map_smul, projRankMax_inclRankMax]

private noncomputable def coordBimodEquiv (W : LinearRelationCat Fq k t) (m : ℕ) :
    (Subquotient Fq W m × GLm Fq m →₀ k) ≃ₗ[k] (RankMaxType W m →₀ k) :=
  Finsupp.domLCongr (rankMaxRelEquiv (Fq := Fq) (W := W) m)

private noncomputable def actCoord (W : LinearRelationCat Fq k t) (m : ℕ) :
    End W →ₐ[k] Module.End k (Subquotient Fq W m × GLm Fq m →₀ k) where
  toFun f := (coordBimodEquiv W m).symm.toLinearMap.comp
    ((actRankMax W m f).comp (coordBimodEquiv W m).toLinearMap)
  map_one' := by
    apply LinearMap.ext; intro x
    change (coordBimodEquiv W m).symm (actRankMax W m 1 (coordBimodEquiv W m x)) = x
    rw [map_one]
    exact (coordBimodEquiv W m).symm_apply_apply x
  map_mul' f₁ f₂ := by
    apply LinearMap.ext; intro x
    change (coordBimodEquiv W m).symm (actRankMax W m (f₁ * f₂) (coordBimodEquiv W m x)) = _
    rw [map_mul]; simp
  map_zero' := by apply LinearMap.ext; intro x; simp
  map_add' f₁ f₂ := by apply LinearMap.ext; intro x; simp [map_add]
  commutes' c := by
    apply LinearMap.ext; intro x
    change (coordBimodEquiv W m).symm (actRankMax W m (algebraMap k (End W) c)
      (coordBimodEquiv W m x)) = c • x
    rw [AlgHom.commutes]
    change (coordBimodEquiv W m).symm (c • coordBimodEquiv W m x) = c • x
    rw [map_smul, LinearEquiv.symm_apply_apply]

private theorem coordBimodEquiv_actCoord_single (W : LinearRelationCat Fq k t) (m : ℕ)
    (f : End W) (S : Subquotient Fq W m) (h : GLm Fq m) :
    coordBimodEquiv W m (actCoord W m f (Finsupp.single (S, h) (1 : k))) =
      projRankMax W m
        ((Finsupp.single (rankMaxRelOf S h).1 (1 : k) :
          LinearRelationCat.of Fq k t (Fin m → Fq) ⟶ W) ≫ f.asHom) := by
  unfold actCoord
  simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.apply_symm_apply]
  simp only [actRankMax, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.coe_comp, Function.comp_apply, coordBimodEquiv, Finsupp.domLCongr_single,
    rankMaxRelEquiv_apply, inclRankMax]
  erw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

private noncomputable def leftMulGL (W : LinearRelationCat Fq k t) (m : ℕ) (g : GLm Fq m) :
    (Subquotient Fq W m × GLm Fq m →₀ k) →ₗ[k] (Subquotient Fq W m × GLm Fq m →₀ k) :=
  Finsupp.lmapDomain k k (fun p ↦ (p.1, g * p.2))

private theorem actCoord_leftMulGL (W : LinearRelationCat Fq k t) (m : ℕ)
    (f : End W) (g : GLm Fq m) (x : Subquotient Fq W m × GLm Fq m →₀ k) :
    actCoord W m f (leftMulGL W m g x) = leftMulGL W m g (actCoord W m f x) := by
  let Xm := LinearRelationCat.of Fq k t (Fin m → Fq)
  suffices hlin : (actCoord W m f).comp (leftMulGL W m g) =
      (leftMulGL W m g).comp (actCoord W m f) by
    exact congrFun (congrArg DFunLike.coe hlin) x
  refine Finsupp.lhom_ext' fun ⟨S, h⟩ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, leftMulGL,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  apply (coordBimodEquiv W m).injective
  have hlhs := coordBimodEquiv_actCoord_single W m f S (g * h)
  have hg_hom : @Eq (Xm ⟶ W)
      (Finsupp.single (rankMaxRelOf S (g * h)).1 (1 : k))
      ((Finsupp.single g.symm.toLinearMap.graph (1 : k) : Xm ⟶ Xm) ≫
        (Finsupp.single (rankMaxRelOf S h).1 (1 : k) : Xm ⟶ W)) := by
    rw [LinearRelationCat.single_comp_single, PaperLib.Submodule.graph_relExcessDim, pow_zero,
      mul_one, mul_one, graph_symm_relComp_rankMaxRelOf]
  have hcomm_proj : ∀ y : Xm ⟶ W,
      projRankMax W m ((Finsupp.single g.symm.toLinearMap.graph (1 : k) : Xm ⟶ Xm) ≫ y) =
      coordBimodEquiv W m (leftMulGL W m g ((coordBimodEquiv W m).symm (projRankMax W m y))) := by
    intro y
    let gMap : (Submodule Fq ((Fin m → Fq) × W) →₀ k) →ₗ[k] (Xm ⟶ W) :=
      LinearRelationCat.compBilin Xm Xm W (Finsupp.single g.symm.toLinearMap.graph (1 : k))
    let pMap : (Submodule Fq ((Fin m → Fq) × W) →₀ k) →ₗ[k] (RankMaxType W m →₀ k) :=
      projRankMax W m
    suffices hlin2 : (projRankMax W m).comp gMap =
        (coordBimodEquiv W m).toLinearMap.comp
          ((leftMulGL W m g).comp ((coordBimodEquiv W m).symm.toLinearMap.comp pMap)) by
      exact congrFun (congrArg DFunLike.coe hlin2) y
    refine Finsupp.lhom_ext' fun Q ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Finsupp.lsingle_apply]
    change projRankMax W m (@CategoryStruct.comp (LinearRelationCat Fq k t) _ Xm Xm W
      (Finsupp.single g.symm.toLinearMap.graph (1 : k)) (Finsupp.single Q (1 : k))) = _
    rw [LinearRelationCat.single_comp_single, PaperLib.Submodule.graph_relExcessDim, pow_zero,
      mul_one, mul_one]
    by_cases hQ : goursatRank Q = m
    · obtain ⟨⟨S', h'⟩, hS'⟩ := (rankMaxRelEquiv (Fq := Fq) (W := W) m).surjective ⟨Q, hQ⟩
      rw [rankMaxRelEquiv_apply] at hS'
      have hQ_val : Q = (rankMaxRelOf S' h').1 := (congrArg Subtype.val hS').symm
      subst hQ_val
      rw [graph_symm_relComp_rankMaxRelOf,
        projRankMax_single_of_eq (rankMaxRelOf S' (g * h')).2,
        projRankMax_single_of_eq hQ]
      have hsymm : (coordBimodEquiv W m).symm
          (Finsupp.single ⟨(rankMaxRelOf S' h').1, hQ⟩ (1 : k)) =
          Finsupp.single (S', h') (1 : k) := by
        apply (coordBimodEquiv W m).injective
        simp [coordBimodEquiv]
      rw [hsymm]
      simp [leftMulGL, coordBimodEquiv, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    · rw [projRankMax_single_of_ne hQ, map_zero, map_zero, map_zero]
      have hrank_eq : goursatRank (g.symm.toLinearMap.graph.relComp Q) = goursatRank Q := by
        apply le_antisymm
        · exact goursatRank_relComp_le_right _ Q
        · have hinv : g.toLinearMap.graph.relComp (g.symm.toLinearMap.graph.relComp Q) = Q := by
            rw [← Submodule.relComp_assoc, LinearMap.graph_relComp_graph, g.symm_comp,
              Submodule.graph_id_relComp]
          calc
            goursatRank Q = goursatRank
                (g.toLinearMap.graph.relComp (g.symm.toLinearMap.graph.relComp Q)) := by rw [hinv]
            _ ≤ goursatRank (g.symm.toLinearMap.graph.relComp Q) :=
              goursatRank_relComp_le_right _ _
      exact projRankMax_single_of_ne (hrank_eq.symm ▸ hQ) _
  rw [hlhs, hg_hom, Category.assoc, hcomm_proj, ← coordBimodEquiv_actCoord_single W m f S h,
    LinearEquiv.symm_apply_apply, leftMulGL, Finsupp.lmapDomain_apply]

private noncomputable def sliceAt (W : LinearRelationCat Fq k t) (m : ℕ)
    (T : Subquotient Fq W m) (z : Subquotient Fq W m × GLm Fq m →₀ k) :
    MonoidAlgebra k (GLm Fq m) :=
  (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)).symm
    (z.comapDomain (fun h ↦ (T, h))
      (Function.Injective.injOn fun _ _ heq ↦ (Prod.mk.inj heq).2))

private theorem coeff_sliceAt (W : LinearRelationCat Fq k t) (m : ℕ)
    (T : Subquotient Fq W m) (z : Subquotient Fq W m × GLm Fq m →₀ k) (h : GLm Fq m) :
    (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m) (sliceAt W m T z)) h =
      z (T, h) := by
  simp only [sliceAt, LinearEquiv.apply_symm_apply, Finsupp.comapDomain_apply]

private theorem sliceAt_add (W : LinearRelationCat Fq k t) (m : ℕ)
    (T : Subquotient Fq W m) (z₁ z₂ : Subquotient Fq W m × GLm Fq m →₀ k) :
    sliceAt W m T (z₁ + z₂) = sliceAt W m T z₁ + sliceAt W m T z₂ := by
  apply (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)).injective
  ext h
  rw [map_add, Finsupp.add_apply, coeff_sliceAt, coeff_sliceAt, coeff_sliceAt, Finsupp.add_apply]

private theorem sliceAt_smul (W : LinearRelationCat Fq k t) (m : ℕ)
    (T : Subquotient Fq W m) (c : k) (z : Subquotient Fq W m × GLm Fq m →₀ k) :
    sliceAt W m T (c • z) = c • sliceAt W m T z := by
  apply (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)).injective
  ext h
  rw [map_smul, Finsupp.smul_apply, coeff_sliceAt, coeff_sliceAt, Finsupp.smul_apply]

private theorem sliceAt_single_eq (W : LinearRelationCat Fq k t) (m : ℕ)
    (S : Subquotient Fq W m) (h : GLm Fq m) (c : k) :
    sliceAt W m S (Finsupp.single (S, h) c) = MonoidAlgebra.single h c := by
  apply (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)).injective
  ext g
  rw [coeff_sliceAt]
  by_cases hg : g = h
  · subst hg; simp
  · simp [hg]

private theorem sliceAt_single_of_ne (W : LinearRelationCat Fq k t) (m : ℕ)
    {T S : Subquotient Fq W m} (hTS : T ≠ S) (h : GLm Fq m) (c : k) :
    sliceAt W m T (Finsupp.single (S, h) c) = 0 := by
  apply (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)).injective
  ext g
  rw [coeff_sliceAt, map_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne]
  exact fun heq ↦ hTS (Prod.mk.inj heq).1

omit [Finite Fq] in
private theorem monoidAlgebra_single_one {m : ℕ} :
    MonoidAlgebra.single (1 : GLm Fq m) (1 : k) = 1 := rfl

/-- Degree-`m` ghost algebra homomorphism
`End W →ₐ[k] Matrix (Subquotient Fq W m) (Subquotient Fq W m) (MonoidAlgebra k (GLm Fq m))ᵐᵒᵖ`. -/
noncomputable def ghostComponentHom (W : LinearRelationCat Fq k t) (m : ℕ) :
    End W →ₐ[k] GhostBlock Fq k W m where
  toFun f := Matrix.of fun T S ↦
    MulOpposite.op (sliceAt W m T (actCoord W m f (Finsupp.single (S, 1) 1)))
  map_one' := by
    ext T S; simp only [Matrix.of_apply, map_one, one_apply_eq_self]
    by_cases hTS : T = S
    · subst hTS; simp [Matrix.one_apply_eq, sliceAt_single_eq, monoidAlgebra_single_one]
    · simp [Matrix.one_apply_ne hTS, sliceAt_single_of_ne W m hTS]
  map_mul' f₁ f₂ := by
    classical
    let _ : Fintype (GLm Fq m) :=
      have : Finite (GLm Fq m) := Finite.of_injective
        (fun g : GLm Fq m ↦ (g : (Fin m → Fq) → (Fin m → Fq))) DFunLike.coe_injective
      Fintype.ofFinite (GLm Fq m)
    ext U S; simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← MulOpposite.unop_inj]; simp only [MulOpposite.unop_op]
    apply (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)).injective
    ext g
    let evG : (GLm Fq m →₀ k) →+ k :=
      { toFun := fun z ↦ z g, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let evUG : (Subquotient Fq W m × GLm Fq m →₀ k) →+ k :=
      { toFun := fun z ↦ z (U, g), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    change evG (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)
        (sliceAt W m U (actCoord W m (f₁ * f₂) (Finsupp.single (S, 1) 1)))) =
      evG (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)
        ((MulOpposite.opLinearEquiv k).symm
          (∑ j, MulOpposite.op (sliceAt W m U (actCoord W m f₁ (Finsupp.single (j, 1) 1))) *
            MulOpposite.op (sliceAt W m j (actCoord W m f₂ (Finsupp.single (S, 1) 1))))))
    rw [map_sum, map_sum, map_sum evG]
    change (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)
        (sliceAt W m U (actCoord W m (f₁ * f₂) (Finsupp.single (S, 1) 1)))) g = _
    rw [coeff_sliceAt, map_mul, mul_apply_eq_comp]
    let w := actCoord W m f₂ (Finsupp.single (S, 1) 1)
    have hw_exp : w = ∑ p : Subquotient Fq W m × GLm Fq m,
        w p • leftMulGL W m p.2 (Finsupp.single (p.1, 1) (1 : k)) := by
      conv_lhs => rw [← Finsupp.sum_single w]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ Finsupp.single_zero _)]
      refine Finset.sum_congr rfl fun ⟨T, h⟩ _ ↦ ?_
      simp [leftMulGL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single]
    change evUG (actCoord W m f₁ w) = _
    rw [hw_exp, map_sum, map_sum evUG]
    change (∑ x : Subquotient Fq W m × GLm Fq m,
      (actCoord W m f₁ (w x • leftMulGL W m x.2 (Finsupp.single (x.1, 1) (1 : k)))) (U, g)) = _
    simp_rw [map_smul, actCoord_leftMulGL, Finsupp.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    let eM := MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)
    have hexp : ∀ a : MonoidAlgebra k (GLm Fq m),
        a = ∑ x : GLm Fq m, MonoidAlgebra.single x ((eM a) x) := fun a ↦ by
      conv_lhs => rw [← eM.symm_apply_apply a, ← Finsupp.sum_single (eM a)]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ Finsupp.single_zero _), map_sum]; rfl
    let A := sliceAt W m T w
    let B := sliceAt W m U (actCoord W m f₁ (Finsupp.single (T, 1) 1))
    have hmul_coeff : (eM (A * B)) g =
        ∑ h : GLm Fq m, w (T, h) * (actCoord W m f₁ (Finsupp.single (T, 1) 1)) (U, h⁻¹ * g) := by
      change evG (eM (A * B)) = _
      conv_lhs => rw [hexp A, hexp B, Finset.sum_mul]
      rw [map_sum, map_sum evG]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum, map_sum, map_sum evG, Finset.sum_eq_single (h⁻¹ * g)]
      · rw [MonoidAlgebra.single_mul_single]
        change (Finsupp.single (h * (h⁻¹ * g)) ((eM A) h * (eM B) (h⁻¹ * g))) g = _
        rw [mul_inv_cancel_left, Finsupp.single_eq_same, coeff_sliceAt, coeff_sliceAt]
      · intro b _ hb
        rw [MonoidAlgebra.single_mul_single]
        change (Finsupp.single (h * b) ((eM A) h * (eM B) b)) g = 0
        exact Finsupp.single_eq_of_ne fun heq ↦ hb (by rw [heq, inv_mul_cancel_left])
      · exact fun ha ↦ absurd (Finset.mem_univ _) ha
    change _ = (eM (A * B)) g
    rw [hmul_coeff]
    refine Finset.sum_congr rfl fun h _ ↦ congrArg (w (T, h) * ·) ?_
    let z := actCoord W m f₁ (Finsupp.single (T, 1) 1)
    change evUG (leftMulGL W m h z) = z (U, h⁻¹ * g)
    conv_lhs => rw [← Finsupp.sum_single z]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ Finsupp.single_zero _), map_sum, map_sum evUG,
      Finset.sum_eq_single (U, h⁻¹ * g)]
    · change (leftMulGL W m h (Finsupp.single (U, h⁻¹ * g) (z (U, h⁻¹ * g)))) (U, g) = _
      rw [leftMulGL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      simp only [mul_inv_cancel_left, Finsupp.single_eq_same]
    · rintro ⟨a, b⟩ _ hab
      change (leftMulGL W m h (Finsupp.single (a, b) (z (a, b)))) (U, g) = 0
      rw [leftMulGL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact Finsupp.single_eq_of_ne fun heq ↦ hab
        (Prod.ext (Prod.mk.inj heq).1.symm (by rw [(Prod.mk.inj heq).2, inv_mul_cancel_left]))
    · exact fun ha ↦ absurd (Finset.mem_univ _) ha
  map_zero' := by
    ext T S; simp only [Matrix.of_apply, map_zero, LinearMap.zero_apply, Matrix.zero_apply]
    have h0 : sliceAt W m T 0 = 0 := by
      apply (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)).injective
      ext g; rw [coeff_sliceAt, map_zero, Finsupp.zero_apply, Finsupp.zero_apply]
    rw [h0, MulOpposite.op_zero]
  map_add' f₁ f₂ := by
    ext T S; simp only [Matrix.of_apply, map_add, LinearMap.add_apply, sliceAt_add,
      MulOpposite.op_add, Matrix.add_apply]
  commutes' c := by
    ext T S
    have hc : algebraMap k (End W) c = c • 1 := Algebra.algebraMap_eq_smul_one c
    simp only [Matrix.of_apply, hc, map_smul, map_one, LinearMap.smul_apply, one_apply_eq_self,
      sliceAt_smul, MulOpposite.op_smul, Matrix.algebraMap_eq_diagonal]
    by_cases hTS : T = S
    · subst hTS
      simp [Matrix.diagonal_apply_eq, sliceAt_single_eq, monoidAlgebra_single_one,
        Algebra.algebraMap_eq_smul_one]
    · simp [Matrix.diagonal_apply_ne _ hTS, sliceAt_single_of_ne W m hTS]

/-- **Knop's Ghost Algebra Homomorphism**:
canonical $k$-algebra homomorphism `End W →ₐ[k] GhostAlgebra Fq k W` assembling
`ghostComponentHom W m` across `0 ≤ m ≤ finrank Fq W`. -/
noncomputable def ghostAlgHom (W : LinearRelationCat Fq k t) :
    End W →ₐ[k] GhostAlgebra Fq k W :=
  AlgHom.pi fun m ↦ ghostComponentHom W m.1

@[simp]
theorem ghostAlgHom_apply (W : LinearRelationCat Fq k t) (f : End W)
    (m : Fin (Module.finrank Fq W + 1)) :
    ghostAlgHom W f m = ghostComponentHom W m.1 f := by
  rfl

end Construction

end GhostHomomorphism

section TraceFactorization

/-- Recursive class-function weights `λ_m : GL_m(Fq) → k` factoring `relTrace` through
`ghostAlgHom`. -/
noncomputable def ghostClassWeight (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [CommRing k] (t : k) : (m : ℕ) → GLm Fq m → k
  | m, g =>
    t ^ Module.finrank Fq (LinearMap.ker (g.toLinearMap - LinearMap.id)) -
      ∑ l : Fin m,
        ∑ S : Subquotient Fq (Fin m → Fq) l.1,
          ((MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq l.1))
            (MulOpposite.unop
              (ghostComponentHom (LinearRelationCat.of Fq k t (Fin m → Fq)) l.1
                (End.of (Finsupp.single g.symm.toLinearMap.graph (1 : k))) S S))).sum
            fun h c ↦ c * ghostClassWeight Fq k t l.1 h
termination_by m => m
decreasing_by exact l.2

section TraceDefs

variable {Fq : Type u} [Field Fq] [Finite Fq] {k : Type v} [CommRing k] {t : k}

omit [Finite Fq] in
@[simp]
private theorem glm_one_symm {m : ℕ} : (1 : GLm Fq m).symm = 1 := by
  ext x i; rfl

omit [Finite Fq] in
@[simp]
private theorem glm_one_apply {m : ℕ} (x : Fin m → Fq) : (1 : GLm Fq m) x = x :=
  rfl

private noncomputable def ghostElemTrace (t : k) (m : ℕ) :
    (MonoidAlgebra k (GLm Fq m))ᵐᵒᵖ →ₗ[k] k :=
  (Finsupp.lsum k fun h : GLm Fq m ↦
    LinearMap.toSpanSingleton k k (ghostClassWeight Fq k t m h)).comp
    ((MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)).toLinearMap.comp
      (MulOpposite.opLinearEquiv k).symm.toLinearMap)

private theorem ghostElemTrace_op_single (m : ℕ) (h : GLm Fq m) (c : k) :
    ghostElemTrace (Fq := Fq) (k := k) t m
        (MulOpposite.op (MonoidAlgebra.single h c)) =
      c * ghostClassWeight Fq k t m h := by
  change (Finsupp.lsum k fun g : GLm Fq m ↦
    LinearMap.toSpanSingleton k k (ghostClassWeight Fq k t m g)) (Finsupp.single h c) = _
  simp

private noncomputable def ghostBlockTrace (W : LinearRelationCat Fq k t) (m : ℕ) :
    GhostBlock Fq k W m →ₗ[k] k where
  toFun M := ∑ S : Subquotient Fq W m,
    ghostElemTrace (Fq := Fq) (k := k) t m (M S S)
  map_add' M₁ M₂ := by simp [Matrix.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c M := by simp [Matrix.smul_apply, map_smul, Finset.mul_sum]

/-- Total $k$-linear ghost trace `GhostAlgebra Fq k W →ₗ[k] k`. -/
noncomputable def ghostTrace (W : LinearRelationCat Fq k t) :
    GhostAlgebra Fq k W →ₗ[k] k where
  toFun M := ∑ m : Fin (Module.finrank Fq W + 1), ghostBlockTrace W m.1 (M m)
  map_add' M₁ M₂ := by simp [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c M := by simp [Pi.smul_apply, map_smul, Finset.mul_sum]

private theorem ghostClassWeight_def (m : ℕ) (g : GLm Fq m) :
    ghostClassWeight Fq k t m g =
      t ^ Module.finrank Fq (LinearMap.ker (g.toLinearMap - LinearMap.id)) -
        ∑ l : Fin m,
          ghostBlockTrace (LinearRelationCat.of Fq k t (Fin m → Fq)) l.1
            (ghostComponentHom (LinearRelationCat.of Fq k t (Fin m → Fq)) l.1
              (End.of (Finsupp.single g.symm.toLinearMap.graph (1 : k)))) := by
  conv_lhs => rw [ghostClassWeight]
  congr 1

private theorem ghostBlockTrace_mul_comm_of_conj (W : LinearRelationCat Fq k t) (l : ℕ)
    (hconj : ∀ γ h : GLm Fq l,
      ghostClassWeight Fq k t l (γ * h * γ⁻¹) = ghostClassWeight Fq k t l h)
    (A B : GhostBlock Fq k W l) :
    ghostBlockTrace W l (A * B) = ghostBlockTrace W l (B * A) := by
  have helem_comm : ∀ r s : (MonoidAlgebra k (GLm Fq l))ᵐᵒᵖ,
      ghostElemTrace (Fq := Fq) (k := k) t l (r * s) =
        ghostElemTrace (Fq := Fq) (k := k) t l (s * r) := by
    let eOp := (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq l)).symm.trans
      (MulOpposite.opLinearEquiv k)
    intro r s
    obtain ⟨r', rfl⟩ := eOp.surjective r; obtain ⟨s', rfl⟩ := eOp.surjective s
    let L : (GLm Fq l →₀ k) →ₗ[k] (GLm Fq l →₀ k) →ₗ[k] k :=
      { toFun := fun x ↦
          { toFun := fun y ↦ ghostElemTrace t l (eOp x * eOp y)
            map_add' := fun y₁ y₂ ↦ by rw [map_add, mul_add, map_add]
            map_smul' := fun c y₁ ↦ by rw [map_smul, mul_smul_comm, map_smul]; rfl }
        map_add' := fun x₁ x₂ ↦ by
          apply LinearMap.ext; intro y; change ghostElemTrace t l (eOp (x₁ + x₂) * eOp y) = _
          rw [map_add, add_mul, map_add]; rfl
        map_smul' := fun c x₁ ↦ by
          apply LinearMap.ext; intro y; change ghostElemTrace t l (eOp (c • x₁) * eOp y) = _
          rw [map_smul, smul_mul_assoc, map_smul]; rfl }
    let R : (GLm Fq l →₀ k) →ₗ[k] (GLm Fq l →₀ k) →ₗ[k] k :=
      { toFun := fun x ↦
          { toFun := fun y ↦ ghostElemTrace t l (eOp y * eOp x)
            map_add' := fun y₁ y₂ ↦ by rw [map_add, add_mul, map_add]
            map_smul' := fun c y₁ ↦ by rw [map_smul, smul_mul_assoc, map_smul]; rfl }
        map_add' := fun x₁ x₂ ↦ by
          apply LinearMap.ext; intro y; change ghostElemTrace t l (eOp y * eOp (x₁ + x₂)) = _
          rw [map_add, mul_add, map_add]; rfl
        map_smul' := fun c x₁ ↦ by
          apply LinearMap.ext; intro y; change ghostElemTrace t l (eOp y * eOp (c • x₁)) = _
          rw [map_smul, mul_smul_comm, map_smul]; rfl }
    have hLR : L = R := by
      refine Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
      refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
      have heOp : ∀ g : GLm Fq l,
          eOp (Finsupp.single g (1 : k)) = MulOpposite.op (MonoidAlgebra.single g (1 : k)) :=
        fun _ ↦ rfl
      change ghostElemTrace t l (eOp (Finsupp.single a (1 : k)) *
          eOp (Finsupp.single b (1 : k))) =
        ghostElemTrace t l (eOp (Finsupp.single b (1 : k)) *
          eOp (Finsupp.single a (1 : k)))
      rw [heOp a, heOp b, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
        ghostElemTrace_op_single, ghostElemTrace_op_single, one_mul, one_mul]
      have hab : b * a = b * (a * b) * b⁻¹ := by simp [mul_assoc]
      rw [hab, hconj]
    exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hLR) r')) s'
  simp only [ghostBlockTrace, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ helem_comm _ _

/-- Conjugation invariance of `ghostClassWeight`:
`ghostClassWeight Fq k t m (γ * g * γ⁻¹) = ghostClassWeight Fq k t m g`. -/
theorem ghostClassWeight_conj (m : ℕ) (γ g : GLm Fq m) :
    ghostClassWeight Fq k t m (γ * g * γ⁻¹) = ghostClassWeight Fq k t m g := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [ghostClassWeight_def, ghostClassWeight_def]
    have hker : Module.finrank Fq (LinearMap.ker ((γ * g * γ⁻¹).toLinearMap - LinearMap.id)) =
        Module.finrank Fq (LinearMap.ker (g.toLinearMap - LinearMap.id)) := by
      let eKer : LinearMap.ker (g.toLinearMap - LinearMap.id) ≃ₗ[Fq]
          LinearMap.ker ((γ * g * γ⁻¹).toLinearMap - LinearMap.id) :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨γ x, by
            have hx' : g x = x := sub_eq_zero.mp hx
            apply sub_eq_zero.mpr
            change γ (g (γ.symm (γ x))) = γ x
            rw [LinearEquiv.symm_apply_apply, hx']⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨γ.symm y, by
            have hy' : γ (g (γ.symm y)) = y := sub_eq_zero.mp hy
            apply sub_eq_zero.mpr
            exact γ.injective (hy'.trans (LinearEquiv.apply_symm_apply γ y).symm)⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (LinearEquiv.symm_apply_apply γ x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (LinearEquiv.apply_symm_apply γ y)
          map_add' := fun ⟨x₁, _⟩ ⟨x₂, _⟩ ↦ Subtype.ext (map_add γ x₁ x₂)
          map_smul' := fun c ⟨x, _⟩ ↦ Subtype.ext (map_smul γ c x) }
      exact eKer.symm.finrank_eq
    rw [hker]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    let Xm := LinearRelationCat.of Fq k t (Fin m → Fq)
    let iγ : Xm ≅ Xm := LinearRelationCat.isoOfLinearEquiv (t := t) γ.symm
    let u : End Xm := End.of iγ.hom
    let v : End Xm := End.of iγ.inv
    let x : End Xm := End.of (Finsupp.single g.symm.toLinearMap.graph (1 : k) : Xm ⟶ Xm)
    have huv : u * v = 1 := by ext1; exact iγ.inv_hom_id
    have hconj_end :
        End.of (Finsupp.single (γ * g * γ⁻¹).symm.toLinearMap.graph (1 : k) : Xm ⟶ Xm) =
          v * x * u := by
      ext1; change _ = iγ.hom ≫ x.asHom ≫ iγ.inv; symm
      rw [LinearRelationCat.isoOfLinearEquiv_conj_single]; congr 1; ext ⟨a, b⟩
      simp only [LinearMap.mem_graph_iff, LinearEquiv.coe_toLinearMap, Submodule.mem_comap,
        LinearEquiv.prodCongr_apply]
      have hsymm : (γ * g * γ⁻¹).symm a = γ (g.symm (γ.symm a)) := by
        apply (γ * g * γ⁻¹).injective; rw [LinearEquiv.apply_symm_apply]
        change a = γ (g (γ.symm (γ (g.symm (γ.symm a))))); simp
      exact ⟨fun hab ↦ by rw [hsymm, ← hab, LinearEquiv.apply_symm_apply],
        fun hab ↦ by rw [hab, hsymm, LinearEquiv.symm_apply_apply]⟩
    rw [hconj_end, _root_.map_mul (ghostComponentHom Xm l.1),
      ghostBlockTrace_mul_comm_of_conj Xm l.1 (ih l.1 l.2),
      ← _root_.map_mul (ghostComponentHom Xm l.1), ← mul_assoc, huv, one_mul]

private theorem ghostElemTrace_diagonal_single_of_stabilizes
    (W : LinearRelationCat Fq k t) (m : ℕ) (R : Submodule Fq (W × W))
    (S : Subquotient Fq W m) (h : GLm Fq m)
    (hh : (rankMaxRelOf S 1).1.relComp R = (rankMaxRelOf S h).1) :
    ghostElemTrace (Fq := Fq) (k := k) t m
        (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W)) S S) =
      t ^ Module.finrank Fq ↥(S.kerSub ⊓ leftKer R) * ghostClassWeight Fq k t m h := by
  let Q₀ := (rankMaxRelOf S 1).1
  let c : k := t ^ Module.finrank Fq ↥(S.kerSub ⊓ leftKer R)
  have hexcess : PaperLib.Submodule.relExcessDim Q₀ R =
      Module.finrank Fq ↥(S.kerSub ⊓ leftKer R) := by
    rw [PaperLib.Submodule.relExcessDim_def, relKernel_eq_rightKer_inf_leftKer,
      rightKer_rankMaxRelOf]
  have hact : actCoord W m (End.of (Finsupp.single R (1 : k) : W ⟶ W))
        (Finsupp.single (S, 1) (1 : k)) = Finsupp.single (S, h) c := by
    apply (coordBimodEquiv W m).injective
    have hlhs := coordBimodEquiv_actCoord_single W m
      (End.of (Finsupp.single R (1 : k) : W ⟶ W)) S 1
    rw [hlhs, LinearRelationCat.single_comp_single, one_mul, one_mul, hexcess]
    have hQ_rk : goursatRank (Q₀.relComp R) = m := hh ▸ (rankMaxRelOf S h).2
    rw [projRankMax_single_of_eq hQ_rk]
    have hsub : (⟨Q₀.relComp R, hQ_rk⟩ : RankMaxType W m) = rankMaxRelOf S h := Subtype.ext hh
    rw [hsub]; simp [coordBimodEquiv, c]
  have hslice := sliceAt_single_eq W m S h c
  change ghostElemTrace t m (MulOpposite.op (sliceAt W m S
    (actCoord W m (End.of (Finsupp.single R (1 : k) : W ⟶ W)) (Finsupp.single (S, 1) 1)))) = _
  rw [hact, hslice, ghostElemTrace_op_single]

private theorem ghostElemTrace_diagonal_single_of_not_stabilizes
    (W : LinearRelationCat Fq k t) (m : ℕ) (R : Submodule Fq (W × W))
    (S : Subquotient Fq W m)
    (hnot : ∀ h : GLm Fq m, (rankMaxRelOf S 1).1.relComp R ≠ (rankMaxRelOf S h).1) :
    ghostElemTrace (Fq := Fq) (k := k) t m
        (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W)) S S) = 0 := by
  let Q₀ := (rankMaxRelOf S 1).1
  let Q' := Q₀.relComp R
  let c : k := t ^ PaperLib.Submodule.relExcessDim Q₀ R
  have hslice0 : sliceAt W m S
      (actCoord W m (End.of (Finsupp.single R (1 : k) : W ⟶ W))
        (Finsupp.single (S, 1) (1 : k))) = 0 := by
    apply (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)).injective
    ext g
    rw [coeff_sliceAt, map_zero, Finsupp.zero_apply]
    have hproj : coordBimodEquiv W m
          (actCoord W m (End.of (Finsupp.single R (1 : k) : W ⟶ W))
            (Finsupp.single (S, 1) (1 : k))) =
        projRankMax W m (Finsupp.single Q' c) := by
      have hlhs := coordBimodEquiv_actCoord_single W m
        (End.of (Finsupp.single R (1 : k) : W ⟶ W)) S 1
      rw [hlhs, LinearRelationCat.single_comp_single, one_mul, one_mul]
    by_cases hQ' : goursatRank Q' = m
    · obtain ⟨⟨S', h'⟩, hS'⟩ := (rankMaxRelEquiv (Fq := Fq) (W := W) m).surjective ⟨Q', hQ'⟩
      have hact : actCoord W m (End.of (Finsupp.single R (1 : k) : W ⟶ W))
            (Finsupp.single (S, 1) (1 : k)) =
          Finsupp.single (S', h') c := by
        apply (coordBimodEquiv W m).injective
        rw [hproj, projRankMax_single_of_eq hQ', ← hS']
        simp [coordBimodEquiv]
      rw [hact, Finsupp.single_eq_of_ne]
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [rankMaxRelEquiv_apply] at hS'
      exact hnot g (congrArg Subtype.val hS').symm
    · have hact : actCoord W m (End.of (Finsupp.single R (1 : k) : W ⟶ W))
            (Finsupp.single (S, 1) (1 : k)) = 0 := by
        apply (coordBimodEquiv W m).injective
        rw [hproj, projRankMax_single_of_ne hQ', map_zero]
      rw [hact, Finsupp.zero_apply]
  change ghostElemTrace t m (MulOpposite.op (sliceAt W m S _)) = 0
  rw [hslice0, MulOpposite.op_zero, map_zero]

omit [Finite Fq] in
private theorem finrank_map_mkQ_of_le {W : Type u} [AddCommGroup W] [Module Fq W]
    [FiniteDimensional Fq W] {K C : Submodule Fq W} (hKC : K ≤ C) :
    Module.finrank Fq (C.map K.mkQ) + Module.finrank Fq K = Module.finrank Fq C := by
  let f : C →ₗ[Fq] C.map K.mkQ :=
    (K.mkQ.comp C.subtype).codRestrict (C.map K.mkQ) fun x ↦ ⟨x.1, x.2, rfl⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨_, ⟨x, hxC, rfl⟩⟩
    exact ⟨⟨x, hxC⟩, rfl⟩
  let eKer : LinearMap.ker f ≃ₗ[Fq] K :=
    { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, by
        have hmk : K.mkQ x = 0 := Subtype.ext_iff.mp hx
        exact (Submodule.Quotient.mk_eq_zero K).mp hmk⟩
      invFun := fun ⟨x, hxK⟩ ↦
        ⟨⟨x, hKC hxK⟩, Subtype.ext ((Submodule.Quotient.mk_eq_zero K).mpr hxK)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, eKer.finrank_eq] at h
  exact h

private theorem relTrace_single_eq_ghostTrace_case_quot
    (W : LinearRelationCat Fq k t) (R : Submodule Fq (W × W))
    (hK : rightKer R ≠ ⊥)
    (ih : ∀ (W' : LinearRelationCat Fq k t), Module.finrank Fq W' < Module.finrank Fq W →
      ∀ R' : Submodule Fq (W' × W'),
        relTrace W' (End.of (Finsupp.single R' (1 : k) : W' ⟶ W')) =
          ghostTrace W' (ghostAlgHom W' (End.of (Finsupp.single R' (1 : k) : W' ⟶ W')))) :
    relTrace W (End.of (Finsupp.single R (1 : k) : W ⟶ W)) =
      ghostTrace W (ghostAlgHom W (End.of (Finsupp.single R (1 : k) : W ⟶ W))) := by
  classical
  let K : Submodule Fq W := rightKer R
  let π : W →ₗ[Fq] W ⧸ K := K.mkQ
  have hπ_surj : Function.Surjective π := Submodule.mkQ_surjective K
  let Wbar : LinearRelationCat Fq k t := LinearRelationCat.of Fq k t (W ⧸ K)
  let Rbar : Submodule Fq (Wbar × Wbar) := R.map (π.prodMap π)
  have hK_pos : 0 < Module.finrank Fq K := by
    obtain ⟨x, hxK, hx0⟩ : ∃ x ∈ K, x ≠ 0 := by
      by_contra! h
      exact hK (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot Fq).mpr (h x hx))
    have h1 : Module.finrank Fq (Submodule.span Fq {x}) = 1 := finrank_span_singleton hx0
    have hxs : Submodule.span Fq {x} ≤ K := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hxK
    have hle := Submodule.finrank_mono hxs
    omega
  have hdim_sum : Module.finrank Fq Wbar + Module.finrank Fq K = Module.finrank Fq W :=
    Submodule.finrank_quotient_add_finrank K
  have hlt : Module.finrank Fq Wbar < Module.finrank Fq W := by omega
  have hlhs : relTrace W (End.of (Finsupp.single R (1 : k) : W ⟶ W)) =
      t ^ Module.finrank Fq (K ⊓ leftKer R : Submodule Fq W) *
        relTrace Wbar (End.of (Finsupp.single Rbar (1 : k) : Wbar ⟶ Wbar)) := by
    rw [relTrace_single, relTrace_single, one_mul, one_mul, ← pow_add]
    congr 1
    let ΔW := (LinearMap.id : W →ₗ[Fq] W).graph
    let ΔWbar := (LinearMap.id : Wbar →ₗ[Fq] Wbar).graph
    let fΔ : (R ⊓ ΔW : Submodule Fq (W × W)) →ₗ[Fq] (Rbar ⊓ ΔWbar : Submodule Fq (Wbar × Wbar)) :=
      ((π.prodMap π).comp (R ⊓ ΔW).subtype).codRestrict (Rbar ⊓ ΔWbar) fun ⟨⟨u, v⟩, hR, huv⟩ ↦
        have hv : v = u := huv
        ⟨⟨(u, v), hR, rfl⟩, congrArg π hv⟩
    have hfΔ_surj : Function.Surjective fΔ := by
      rintro ⟨⟨x, y⟩, hRbar, hxy⟩
      have hyx : y = x := hxy
      rcases hRbar with ⟨⟨u, w⟩, huw, huv_eq⟩
      simp only [LinearMap.prodMap_apply] at huv_eq
      rcases Prod.mk.inj huv_eq with ⟨hπu, hπw⟩
      have hw_sub : w - u ∈ K := by
        refine (Submodule.Quotient.mk_eq_zero K).mp ?_
        change π (w - u) = 0
        rw [map_sub, hπw, hyx, hπu, sub_self]
      have huu : (u, u) ∈ R := by
        have hdiff : (u, u) = (u, w) - (0, w - u) := by ext <;> simp
        rw [hdiff]; exact R.sub_mem huw hw_sub
      exact ⟨⟨(u, u), huu, rfl⟩, Subtype.ext (Prod.ext hπu (hπu.trans hyx.symm))⟩
    let eKerΔ : LinearMap.ker fΔ ≃ₗ[Fq] (K ⊓ leftKer R : Submodule Fq W) :=
      { toFun := fun ⟨⟨⟨u, v⟩, hR, huv⟩, hker⟩ ↦ ⟨u, by
          have hv : v = u := huv
          rw [hv] at hR
          have hπu : π u = 0 := (Prod.mk.inj (Subtype.ext_iff.mp hker)).1
          have huK : u ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hπu
          have huL : (u, (0 : W)) ∈ R := by
            have hsub : (u, (0 : W)) = (u, u) - (0, u) := by ext <;> simp
            rw [hsub]
            exact R.sub_mem hR huK
          exact ⟨huK, huL⟩⟩
        invFun := fun ⟨u, huK, huL⟩ ↦
          ⟨⟨(u, u), by simpa using R.add_mem huL huK, rfl⟩, by
            apply Subtype.ext
            have hπu : π u = 0 := (Submodule.Quotient.mk_eq_zero K).mpr huK
            exact Prod.ext hπu hπu⟩
        left_inv := fun ⟨⟨⟨u, v⟩, _, huv⟩, _⟩ ↦ by
          have hv : v = u := huv
          apply Subtype.ext
          apply Subtype.ext
          exact Prod.ext rfl hv.symm
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker fΔ
    rw [LinearMap.range_eq_top.mpr hfΔ_surj, finrank_top, eKerΔ.finrank_eq] at hrn
    dsimp only [ΔW, ΔWbar] at hrn
    omega
  have hblock_gt : ∀ m : ℕ, Module.finrank Fq Wbar < m →
      ghostBlockTrace W m
        (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W))) = 0 := by
    intro m hm
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    refine ghostElemTrace_diagonal_single_of_not_stabilizes W m R S fun h hh ↦ ?_
    have hKS : K ≤ S.kerSub := by
      rw [← rightKer_rankMaxRelOf S h, ← hh]
      exact rightKer_le_rightKer_relComp _ R
    have hKdim : Module.finrank Fq K ≤ Module.finrank Fq S.kerSub := Submodule.finrank_mono hKS
    have hS2 : Module.finrank Fq S.domSub ≤ Module.finrank Fq W := Submodule.finrank_le S.domSub
    have hSm : Module.finrank Fq S.domSub - Module.finrank Fq S.kerSub = m := S.finrank_sub
    omega
  have hblock_le : ∀ m : ℕ, m ≤ Module.finrank Fq Wbar →
      ghostBlockTrace W m
        (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W))) =
      t ^ Module.finrank Fq (K ⊓ leftKer R : Submodule Fq W) *
        ghostBlockTrace Wbar m
          (ghostComponentHom Wbar m (End.of (Finsupp.single Rbar (1 : k) : Wbar ⟶ Wbar))) := by
    intro m _
    change ∑ S : Subquotient Fq W m, _ = _ * ∑ Sbar : Subquotient Fq Wbar m, _
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : Subquotient Fq W m ↦ K ≤ S.kerSub)]
    have hnotK : (Finset.univ.filter (fun S : Subquotient Fq W m ↦ ¬ K ≤ S.kerSub)).sum
        (fun S ↦ ghostElemTrace t m
          (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W)) S S)) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hnK : ¬ K ≤ S.kerSub := (Finset.mem_filter.mp hS).2
      refine ghostElemTrace_diagonal_single_of_not_stabilizes W m R S fun h hh ↦ hnK ?_
      rw [← rightKer_rankMaxRelOf S h, ← hh]
      exact rightKer_le_rightKer_relComp _ R
    rw [hnotK, add_zero]
    let toBar : { S : Subquotient Fq W m //
        S ∈ Finset.univ.filter (fun S : Subquotient Fq W m ↦ K ≤ S.kerSub) } ≃
        Subquotient Fq Wbar m :=
      { toFun := fun ⟨S, hS⟩ ↦
          have hKS : K ≤ S.kerSub := (Finset.mem_filter.mp hS).2
          ⟨S.kerSub.map π, S.domSub.map π, Submodule.map_mono S.ker_le_dom, by
            have h1 := finrank_map_mkQ_of_le hKS
            have h2 := finrank_map_mkQ_of_le (hKS.trans S.ker_le_dom)
            calc
              Module.finrank Fq ↥(S.domSub.map π) - Module.finrank Fq ↥(S.kerSub.map π)
                  = (Module.finrank Fq ↥(S.domSub.map K.mkQ) + Module.finrank Fq K) -
                      (Module.finrank Fq ↥(S.kerSub.map K.mkQ) + Module.finrank Fq K) :=
                    (Nat.add_sub_add_right _ _ _).symm
              _ = Module.finrank Fq S.domSub - Module.finrank Fq S.kerSub := by rw [h2, h1]
              _ = m := S.finrank_sub⟩
        invFun := fun Sbar ↦
          have hK0 : K ≤ Sbar.kerSub.comap π := fun x hxK ↦ by
            simp [Submodule.mem_comap, π, (Submodule.Quotient.mk_eq_zero K).mpr hxK]
          have hle : Sbar.kerSub.comap π ≤ Sbar.domSub.comap π :=
            Submodule.comap_mono Sbar.ker_le_dom
          ⟨⟨Sbar.kerSub.comap π, Sbar.domSub.comap π, hle, by
            have hm1 : (Sbar.kerSub.comap π).map π = Sbar.kerSub :=
              Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr hπ_surj]; exact le_top)
            have hm2 : (Sbar.domSub.comap π).map π = Sbar.domSub :=
              Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr hπ_surj]; exact le_top)
            have d1 := finrank_map_mkQ_of_le hK0
            have d2 := finrank_map_mkQ_of_le (hK0.trans hle)
            rw [← d2, ← d1, Nat.add_sub_add_right]
            erw [hm2, hm1]; exact Sbar.finrank_sub⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK0⟩⟩
        left_inv := fun ⟨S, hS⟩ ↦ by
          have hKS : K ≤ S.kerSub := (Finset.mem_filter.mp hS).2
          have hker : LinearMap.ker π = K := Submodule.ker_mkQ K
          have hc1 : (S.kerSub.map π).comap π = S.kerSub := by
            rw [Submodule.comap_map_eq, hker, sup_eq_left.mpr hKS]
          have hc2 : (S.domSub.map π).comap π = S.domSub := by
            rw [Submodule.comap_map_eq, hker, sup_eq_left.mpr (hKS.trans S.ker_le_dom)]
          exact Subtype.ext (Subquotient.ext hc1 hc2)
        right_inv := fun Sbar ↦ by
          have hm1 : (Sbar.kerSub.comap π).map π = Sbar.kerSub :=
            Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr hπ_surj]; exact le_top)
          have hm2 : (Sbar.domSub.comap π).map π = Sbar.domSub :=
            Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr hπ_surj]; exact le_top)
          exact Subquotient.ext hm1 hm2 }
    rw [← Finset.sum_attach, ← Finset.univ_eq_attach, ← toBar.symm.sum_comp]
    refine Finset.sum_congr rfl fun Sbar _ ↦ ?_
    let S := (toBar.symm Sbar).1
    have hKS : K ≤ S.kerSub := (Finset.mem_filter.mp (toBar.symm Sbar).2).2
    have hSbar_eq : toBar ⟨S, (toBar.symm Sbar).2⟩ = Sbar := toBar.apply_symm_apply Sbar
    have hmap1 : S.kerSub.map π = Sbar.kerSub := congrArg Subquotient.kerSub hSbar_eq
    have hmap2 : S.domSub.map π = Sbar.domSub := congrArg Subquotient.domSub hSbar_eq
    let qMap : S.domSub →ₗ[Fq] Sbar.quot :=
      (Sbar.kerSub.comap Sbar.domSub.subtype).mkQ.comp
        ((π.comp S.domSub.subtype).codRestrict Sbar.domSub fun x ↦ hmap2 ▸ ⟨x.1, x.2, rfl⟩)
    have hqSurj : Function.Surjective qMap := by
      intro q
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← hmap2] at hy
      rcases hy with ⟨x, hxS, rfl⟩
      exact ⟨⟨x, hxS⟩, rfl⟩
    have hqKer : LinearMap.ker qMap = S.kerSub.comap S.domSub.subtype := by
      ext ⟨x, hxS⟩
      simp only [LinearMap.mem_ker, qMap, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.coe_subtype, LinearMap.codRestrict_apply]
      rfl
    let qIso : S.quot ≃ₗ[Fq] Sbar.quot :=
      (Submodule.quotEquivOfEq _ _ hqKer.symm).trans (qMap.quotKerEquivOfSurjective hqSurj)
    have hqIso_mk : ∀ (w : W) (hw : w ∈ S.domSub),
        qIso (Submodule.Quotient.mk ⟨w, hw⟩) =
          Submodule.Quotient.mk ⟨π w, hmap2 ▸ ⟨w, hw, rfl⟩⟩ := fun _ _ ↦ rfl
    let γ : GLm Fq m := S.coordEquiv.trans (qIso.trans Sbar.coordEquiv.symm)
    have hγ_coord : ∀ x : Fin m → Fq, qIso (S.coordEquiv x) = Sbar.coordEquiv (γ x) := by
      intro x
      change qIso (S.coordEquiv x) = Sbar.coordEquiv (Sbar.coordEquiv.symm (qIso (S.coordEquiv x)))
      rw [LinearEquiv.apply_symm_apply]
    have hrel_comp : ∀ (x : Fin m → Fq) (w : W),
        (x, w) ∈ (rankMaxRelOf S 1).1.relComp R ↔
          (γ x, π w) ∈ (rankMaxRelOf Sbar 1).1.relComp Rbar := by
      intro x w
      simp only [Submodule.mem_relComp, mem_rankMaxRelOf, glm_one_symm, glm_one_apply]
      constructor
      · rintro ⟨v, ⟨hv, hvq⟩, hvw⟩
        refine ⟨π v, ⟨hmap2 ▸ ⟨v, hv, rfl⟩, ?_⟩, ⟨(v, w), hvw, rfl⟩⟩
        rw [← hγ_coord, hvq, hqIso_mk]
      · rintro ⟨vbar, ⟨hvbar, hvbarq⟩, hRbar⟩
        rcases hRbar with ⟨⟨v₀, w₀⟩, hvw₀, heq₀⟩
        simp only [LinearMap.prodMap_apply] at heq₀
        rcases Prod.mk.inj heq₀ with ⟨hπv₀, hπw₀⟩
        have hv₀ : v₀ ∈ S.domSub := by
          change v₀ ∈ Sbar.domSub.comap π
          simpa [hπv₀] using hvbar
        have hw_diff : w - w₀ ∈ K := by
          refine (Submodule.Quotient.mk_eq_zero K).mp ?_
          change π (w - w₀) = 0
          rw [map_sub, hπw₀, sub_self]
        have hvw : (v₀, w) ∈ R := by
          have hsum : (v₀, w) = (v₀, w₀) + (0, w - w₀) := by ext <;> simp
          rw [hsum]
          exact R.add_mem hvw₀ hw_diff
        refine ⟨v₀, ⟨hv₀, qIso.injective ?_⟩, hvw⟩
        rw [hγ_coord, hvbarq, hqIso_mk]
        congr 1
        exact Subtype.ext hπv₀.symm
    have hrel_target : ∀ (h : GLm Fq m) (x : Fin m → Fq) (w : W),
        (x, w) ∈ (rankMaxRelOf S h).1 ↔
          (γ x, π w) ∈ (rankMaxRelOf Sbar (γ * h * γ⁻¹)).1 := by
      intro h x w
      simp only [mem_rankMaxRelOf]
      have hsymm : (γ * h * γ⁻¹).symm (γ x) = γ (h.symm x) := by
        apply (γ * h * γ⁻¹).injective
        rw [LinearEquiv.apply_symm_apply]
        change γ x = γ (h (γ.symm (γ (h.symm x))))
        simp
      rw [hsymm, ← hγ_coord]
      constructor
      · rintro ⟨hw, hx⟩
        refine ⟨hmap2 ▸ ⟨w, hw, rfl⟩, ?_⟩
        rw [hx, hqIso_mk]
      · rintro ⟨hwbar, hx⟩
        have hw : w ∈ S.domSub := hwbar
        refine ⟨hw, qIso.injective ?_⟩
        rw [hx, hqIso_mk]
    have hstab_iff : ∀ h : GLm Fq m,
        (rankMaxRelOf S 1).1.relComp R = (rankMaxRelOf S h).1 ↔
          (rankMaxRelOf Sbar 1).1.relComp Rbar = (rankMaxRelOf Sbar (γ * h * γ⁻¹)).1 := by
      intro h
      constructor
      · intro hh
        ext ⟨xbar, wbar⟩
        obtain ⟨w, rfl⟩ := hπ_surj wbar
        obtain ⟨x, rfl⟩ := γ.surjective xbar
        rw [← hrel_comp, hh, hrel_target]
      · intro hhbar
        ext ⟨x, w⟩
        rw [hrel_comp, hhbar, ← hrel_target]
    have hdimK : Module.finrank Fq (S.kerSub ⊓ leftKer R : Submodule Fq W) =
        Module.finrank Fq (K ⊓ leftKer R : Submodule Fq W) +
          Module.finrank Fq (Sbar.kerSub ⊓ leftKer Rbar : Submodule Fq Wbar) := by
      let fK : (S.kerSub ⊓ leftKer R : Submodule Fq W) →ₗ[Fq]
          (Sbar.kerSub ⊓ leftKer Rbar : Submodule Fq Wbar) :=
        (π.comp (S.kerSub ⊓ leftKer R).subtype).codRestrict (Sbar.kerSub ⊓ leftKer Rbar)
          fun ⟨u, huS, huL⟩ ↦ ⟨hmap1 ▸ ⟨u, huS, rfl⟩, ⟨(u, 0), huL, by simp⟩⟩
      have hfK_surj : Function.Surjective fK := by
        rintro ⟨ubar, hubarS, hubarL⟩
        rcases hubarL with ⟨⟨u', w'⟩, huw', heq'⟩
        simp only [LinearMap.prodMap_apply] at heq'
        rcases Prod.mk.inj heq' with ⟨hπu', hπw'⟩
        have hw'K : w' ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hπw'
        have hu'L : (u', (0 : W)) ∈ R := by
          have hsub : (u', (0 : W)) = (u', w') - (0, w') := by ext <;> simp
          rw [hsub]
          exact R.sub_mem huw' hw'K
        have hu'S : u' ∈ S.kerSub := by
          change u' ∈ Sbar.kerSub.comap π
          simpa [hπu'] using hubarS
        exact ⟨⟨u', hu'S, hu'L⟩, Subtype.ext hπu'⟩
      let eKerK : LinearMap.ker fK ≃ₗ[Fq] (K ⊓ leftKer R : Submodule Fq W) :=
        { toFun := fun ⟨⟨u, _, huL⟩, hker⟩ ↦
            ⟨u, (Submodule.Quotient.mk_eq_zero K).mp (Subtype.ext_iff.mp hker), huL⟩
          invFun := fun ⟨u, huK, huL⟩ ↦
            ⟨⟨u, hKS huK, huL⟩, Subtype.ext ((Submodule.Quotient.mk_eq_zero K).mpr huK)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hrn := LinearMap.finrank_range_add_finrank_ker fK
      rw [LinearMap.range_eq_top.mpr hfK_surj, finrank_top, eKerK.finrank_eq] at hrn
      omega
    change ghostElemTrace t m (ghostComponentHom W m _ S S) = _
    by_cases hs : ∃ h : GLm Fq m, (rankMaxRelOf S 1).1.relComp R = (rankMaxRelOf S h).1
    · rcases hs with ⟨h, hh⟩
      have hhbar := (hstab_iff h).mp hh
      rw [ghostElemTrace_diagonal_single_of_stabilizes W m R S h hh,
        ghostElemTrace_diagonal_single_of_stabilizes Wbar m Rbar Sbar (γ * h * γ⁻¹) hhbar,
        ghostClassWeight_conj m γ h, hdimK, pow_add, mul_assoc]
    · push Not at hs
      have hsbar : ∀ h' : GLm Fq m,
          (rankMaxRelOf Sbar 1).1.relComp Rbar ≠ (rankMaxRelOf Sbar h').1 := by
        intro h' hh'
        have heq : γ * (γ⁻¹ * h' * γ) * γ⁻¹ = h' := by simp [mul_assoc]
        rw [← heq] at hh'
        exact hs (γ⁻¹ * h' * γ) ((hstab_iff _).mpr hh')
      rw [ghostElemTrace_diagonal_single_of_not_stabilizes W m R S hs,
        ghostElemTrace_diagonal_single_of_not_stabilizes Wbar m Rbar Sbar hsbar, mul_zero]
  have hrhs : ghostTrace W (ghostAlgHom W (End.of (Finsupp.single R (1 : k) : W ⟶ W))) =
      t ^ Module.finrank Fq (K ⊓ leftKer R : Submodule Fq W) *
        ghostTrace Wbar
          (ghostAlgHom Wbar (End.of (Finsupp.single Rbar (1 : k) : Wbar ⟶ Wbar))) := by
    change ∑ m : Fin (Module.finrank Fq W + 1),
        ghostBlockTrace W m.1
          (ghostComponentHom W m.1 (End.of (Finsupp.single R (1 : k) : W ⟶ W))) =
      _ * ∑ m : Fin (Module.finrank Fq Wbar + 1),
        ghostBlockTrace Wbar m.1
          (ghostComponentHom Wbar m.1 (End.of (Finsupp.single Rbar (1 : k) : Wbar ⟶ Wbar)))
    rw [Fin.sum_univ_eq_sum_range (fun m ↦
          ghostBlockTrace W m
            (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W)))),
      Fin.sum_univ_eq_sum_range (fun m ↦
          ghostBlockTrace Wbar m
            (ghostComponentHom Wbar m (End.of (Finsupp.single Rbar (1 : k) : Wbar ⟶ Wbar)))),
      Finset.mul_sum]
    have hsub : Finset.range (Module.finrank Fq Wbar + 1) ⊆
        Finset.range (Module.finrank Fq W + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      exact hblock_le m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    · intro m _ hmnot
      exact hblock_gt m (by simp only [Finset.mem_range, not_lt] at hmnot; omega)
  rw [hlhs, hrhs, ih Wbar hlt Rbar]

private theorem ghostBlockTrace_single_comap_of_injective
    {W' W : LinearRelationCat Fq k t}
    (ι : W' →ₗ[Fq] W) (hι_inj : Function.Injective ι)
    (R : Submodule Fq (W × W)) (hDom : rightDom R ≤ LinearMap.range ι) (m : ℕ) :
    ghostBlockTrace W m
        (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W))) =
      ghostBlockTrace W' m
        (ghostComponentHom W' m
          (End.of (Finsupp.single (R.comap (ι.prodMap ι)) (1 : k) : W' ⟶ W'))) := by
  classical
  let D : Submodule Fq W := LinearMap.range ι
  let R' : Submodule Fq (W' × W') := R.comap (ι.prodMap ι)
  change ∑ S : Subquotient Fq W m, _ = ∑ S' : Subquotient Fq W' m, _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Subquotient Fq W m ↦ S.domSub ≤ D)]
  have hnotD : (Finset.univ.filter (fun S : Subquotient Fq W m ↦ ¬ S.domSub ≤ D)).sum
      (fun S ↦ ghostElemTrace t m
        (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W)) S S)) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hnD : ¬ S.domSub ≤ D := (Finset.mem_filter.mp hS).2
    refine ghostElemTrace_diagonal_single_of_not_stabilizes W m R S fun h hh ↦ hnD ?_
    rw [← rightDom_rankMaxRelOf S h, ← hh]
    exact (rightDom_relComp_le _ R).trans hDom
  rw [hnotD, add_zero]
  let fromSub : Subquotient Fq W' m ≃
      { S : Subquotient Fq W m //
        S ∈ Finset.univ.filter (fun S : Subquotient Fq W m ↦ S.domSub ≤ D) } :=
    { toFun := fun S' ↦
        ⟨⟨S'.kerSub.map ι, S'.domSub.map ι, Submodule.map_mono S'.ker_le_dom, by
          rw [(Submodule.equivMapOfInjective ι hι_inj S'.domSub).symm.finrank_eq,
            (Submodule.equivMapOfInjective ι hι_inj S'.kerSub).symm.finrank_eq]
          exact S'.finrank_sub⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩⟩⟩
      invFun := fun ⟨S, hS⟩ ↦
        have hSD : S.domSub ≤ D := (Finset.mem_filter.mp hS).2
        have hS1D : S.kerSub ≤ D := S.ker_le_dom.trans hSD
        ⟨S.kerSub.comap ι, S.domSub.comap ι, Submodule.comap_mono S.ker_le_dom, by
          have hm1 : (S.kerSub.comap ι).map ι = S.kerSub := Submodule.map_comap_eq_self hS1D
          have hm2 : (S.domSub.comap ι).map ι = S.domSub := Submodule.map_comap_eq_self hSD
          have d1 := (Submodule.equivMapOfInjective ι hι_inj (S.kerSub.comap ι)).symm.finrank_eq
          have d2 := (Submodule.equivMapOfInjective ι hι_inj (S.domSub.comap ι)).symm.finrank_eq
          rw [hm1] at d1; rw [hm2] at d2; rw [← d2, ← d1]
          exact S.finrank_sub⟩
      left_inv := fun S' ↦ Subquotient.ext
        (Submodule.comap_map_eq_of_injective hι_inj S'.kerSub)
        (Submodule.comap_map_eq_of_injective hι_inj S'.domSub)
      right_inv := fun ⟨S, hS⟩ ↦ by
        have hSD : S.domSub ≤ D := (Finset.mem_filter.mp hS).2
        exact Subtype.ext (Subquotient.ext
          (Submodule.map_comap_eq_self (S.ker_le_dom.trans hSD))
          (Submodule.map_comap_eq_self hSD)) }
  rw [← Finset.sum_attach, ← Finset.univ_eq_attach, ← fromSub.sum_comp]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  let S := (fromSub S').1
  let qMap : S'.domSub →ₗ[Fq] S.quot :=
    (S.kerSub.comap S.domSub.subtype).mkQ.comp
      ((ι.comp S'.domSub.subtype).codRestrict S.domSub fun x ↦ ⟨x.1, x.2, rfl⟩)
  have hqSurj : Function.Surjective qMap := by
    intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rcases hy with ⟨x, hxS', rfl⟩
    exact ⟨⟨x, hxS'⟩, rfl⟩
  have hqKer : LinearMap.ker qMap = S'.kerSub.comap S'.domSub.subtype := by
    ext ⟨x, hxS'⟩
    simp only [LinearMap.mem_ker, qMap, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype]
    constructor
    · intro hmem
      rcases Submodule.mem_map.mp hmem with ⟨y, hy, hyx⟩
      have hyx' : y = x := hι_inj hyx
      exact hyx' ▸ hy
    · exact fun hx1 ↦ Submodule.mem_map.mpr ⟨x, hx1, rfl⟩
  let qIso : S'.quot ≃ₗ[Fq] S.quot :=
    (Submodule.quotEquivOfEq _ _ hqKer.symm).trans (qMap.quotKerEquivOfSurjective hqSurj)
  have hqIso_mk : ∀ (w' : W') (hw' : w' ∈ S'.domSub),
      qIso (Submodule.Quotient.mk ⟨w', hw'⟩) =
        Submodule.Quotient.mk ⟨ι w', ⟨w', hw', rfl⟩⟩ := fun _ _ ↦ rfl
  let γ : GLm Fq m := S'.coordEquiv.trans (qIso.trans S.coordEquiv.symm)
  have hγ_coord : ∀ x : Fin m → Fq, qIso (S'.coordEquiv x) = S.coordEquiv (γ x) := fun x ↦
    (S.coordEquiv.apply_symm_apply (qIso (S'.coordEquiv x))).symm
  have hrel_comp : ∀ (x' : Fin m → Fq) (w' : W'),
      (x', w') ∈ (rankMaxRelOf S' 1).1.relComp R' ↔
        (γ x', ι w') ∈ (rankMaxRelOf S 1).1.relComp R := by
    intro x' w'
    simp only [Submodule.mem_relComp, mem_rankMaxRelOf, glm_one_symm, glm_one_apply]
    constructor
    · rintro ⟨v', ⟨hv', hv'q⟩, hvw'⟩
      refine ⟨ι v', ⟨⟨v', hv', rfl⟩, ?_⟩, hvw'⟩
      rw [← hγ_coord, hv'q, hqIso_mk]
    · rintro ⟨v, ⟨⟨v', hv', rfl⟩, hvq⟩, hvw⟩
      refine ⟨v', ⟨hv', qIso.injective ?_⟩, hvw⟩
      rw [hγ_coord, hvq, hqIso_mk]
  have hrel_target : ∀ (h' : GLm Fq m) (x' : Fin m → Fq) (w' : W'),
      (x', w') ∈ (rankMaxRelOf S' h').1 ↔
        (γ x', ι w') ∈ (rankMaxRelOf S (γ * h' * γ⁻¹)).1 := by
    intro h' x' w'
    simp only [mem_rankMaxRelOf]
    have hsymm : (γ * h' * γ⁻¹).symm (γ x') = γ (h'.symm x') := by
      apply (γ * h' * γ⁻¹).injective
      rw [LinearEquiv.apply_symm_apply]
      change γ x' = γ (h' (γ.symm (γ (h'.symm x'))))
      simp
    rw [hsymm, ← hγ_coord]
    constructor
    · rintro ⟨hw', hx'⟩
      exact ⟨⟨w', hw', rfl⟩, by rw [hx', hqIso_mk]⟩
    · rintro ⟨⟨w'', hw'', hw_eq⟩, hx'⟩
      have heq := hι_inj hw_eq
      subst heq
      exact ⟨hw'', qIso.injective (by rw [hx', hqIso_mk])⟩
  have hstab_iff : ∀ h' : GLm Fq m,
      (rankMaxRelOf S' 1).1.relComp R' = (rankMaxRelOf S' h').1 ↔
        (rankMaxRelOf S 1).1.relComp R = (rankMaxRelOf S (γ * h' * γ⁻¹)).1 := by
    intro h'
    constructor
    · intro hh'
      ext ⟨x, w⟩
      by_cases hwD : w ∈ D
      · obtain ⟨w', rfl⟩ := hwD
        obtain ⟨x', rfl⟩ := γ.surjective x
        rw [← hrel_comp, hh', hrel_target]
      · constructor
        · exact fun hmem ↦ absurd (hDom (rightDom_relComp_le _ R (mem_rightDom.mpr ⟨x, hmem⟩))) hwD
        · intro hmem
          have hwS : w ∈ S.domSub :=
            (rightDom_rankMaxRelOf S (γ * h' * γ⁻¹)) ▸ mem_rightDom.mpr ⟨x, hmem⟩
          rcases hwS with ⟨w', _, rfl⟩
          exact absurd ⟨w', rfl⟩ hwD
    · intro hh
      ext ⟨x', w'⟩
      rw [hrel_comp, hh, ← hrel_target]
  have hdimK : Module.finrank Fq (S.kerSub ⊓ leftKer R : Submodule Fq W) =
      Module.finrank Fq (S'.kerSub ⊓ leftKer R' : Submodule Fq W') := by
    let fK : (S'.kerSub ⊓ leftKer R' : Submodule Fq W') →ₗ[Fq]
        (S.kerSub ⊓ leftKer R : Submodule Fq W) :=
      (ι.comp (S'.kerSub ⊓ leftKer R').subtype).codRestrict (S.kerSub ⊓ leftKer R)
        fun ⟨u', huS', huL'⟩ ↦ ⟨⟨u', huS', rfl⟩, by simpa [R', mem_leftKer] using huL'⟩
    have hfK_bij : Function.Bijective fK := by
      refine ⟨fun a b h ↦ Subtype.ext (hι_inj (Subtype.ext_iff.mp h)), fun z ↦ ?_⟩
      rcases Submodule.mem_map.mp z.2.1 with ⟨u', huS', hu_eq⟩
      refine ⟨⟨u', huS', ?_⟩, Subtype.ext hu_eq⟩
      change (ι u', ι 0) ∈ R
      rw [map_zero, hu_eq]; exact z.2.2
    exact (LinearEquiv.ofBijective fK hfK_bij).symm.finrank_eq
  change ghostElemTrace t m (ghostComponentHom W m _ S S) = _
  by_cases hs' : ∃ h' : GLm Fq m, (rankMaxRelOf S' 1).1.relComp R' = (rankMaxRelOf S' h').1
  · rcases hs' with ⟨h', hh'⟩
    have hh := (hstab_iff h').mp hh'
    rw [ghostElemTrace_diagonal_single_of_stabilizes W m R S (γ * h' * γ⁻¹) hh,
      ghostElemTrace_diagonal_single_of_stabilizes W' m R' S' h' hh',
      ghostClassWeight_conj m γ h', hdimK]
  · push Not at hs'
    have hs : ∀ h : GLm Fq m, (rankMaxRelOf S 1).1.relComp R ≠ (rankMaxRelOf S h).1 := by
      intro h hh
      have heq : γ * (γ⁻¹ * h * γ) * γ⁻¹ = h := by simp [mul_assoc]
      rw [← heq] at hh
      exact hs' (γ⁻¹ * h * γ) ((hstab_iff _).mpr hh)
    rw [ghostElemTrace_diagonal_single_of_not_stabilizes W m R S hs,
      ghostElemTrace_diagonal_single_of_not_stabilizes W' m R' S' hs']

private theorem relTrace_single_eq_ghostTrace_case_dom
    (W : LinearRelationCat Fq k t) (R : Submodule Fq (W × W))
    (hDom : rightDom R ≠ ⊤)
    (ih : ∀ (W' : LinearRelationCat Fq k t), Module.finrank Fq W' < Module.finrank Fq W →
      ∀ R' : Submodule Fq (W' × W'),
        relTrace W' (End.of (Finsupp.single R' (1 : k) : W' ⟶ W')) =
          ghostTrace W' (ghostAlgHom W' (End.of (Finsupp.single R' (1 : k) : W' ⟶ W')))) :
    relTrace W (End.of (Finsupp.single R (1 : k) : W ⟶ W)) =
      ghostTrace W (ghostAlgHom W (End.of (Finsupp.single R (1 : k) : W ⟶ W))) := by
  classical
  let D : Submodule Fq W := rightDom R
  let W' : LinearRelationCat Fq k t := LinearRelationCat.of Fq k t D
  let ι : W' →ₗ[Fq] W := D.subtype
  have hι_inj : Function.Injective ι := D.injective_subtype
  let R' : Submodule Fq (W' × W') := R.comap (ι.prodMap ι)
  have hlt : Module.finrank Fq W' < Module.finrank Fq W :=
    Submodule.finrank_lt hDom
  have hlhs : relTrace W (End.of (Finsupp.single R (1 : k) : W ⟶ W)) =
      relTrace W' (End.of (Finsupp.single R' (1 : k) : W' ⟶ W')) := by
    rw [relTrace_single, relTrace_single, one_mul, one_mul]
    congr 1
    let eΔ : (R' ⊓ (LinearMap.id : W' →ₗ[Fq] W').graph : Submodule Fq (W' × W')) ≃ₗ[Fq]
        (R ⊓ (LinearMap.id : W →ₗ[Fq] W).graph : Submodule Fq (W × W)) :=
      { toFun := fun ⟨⟨u, v⟩, hR', huv⟩ ↦ ⟨(ι u, ι v), hR', congrArg ι huv⟩
        invFun := fun ⟨⟨u, v⟩, hR, huv⟩ ↦
          have hv : v = u := huv
          have huD : u ∈ D := mem_rightDom.mpr ⟨u, hv ▸ hR⟩
          ⟨(⟨u, huD⟩, ⟨v, hv.symm ▸ huD⟩), hR, Subtype.ext hv⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact eΔ.symm.finrank_eq
  have hblock_gt : ∀ m : ℕ, Module.finrank Fq W' < m →
      ghostBlockTrace W m
        (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W))) = 0 := by
    intro m hm
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    refine ghostElemTrace_diagonal_single_of_not_stabilizes W m R S fun h hh ↦ ?_
    have hSD : S.domSub ≤ D := by
      rw [← rightDom_rankMaxRelOf S h, ← hh]
      exact rightDom_relComp_le _ R
    have hSdim : Module.finrank Fq S.domSub ≤ Module.finrank Fq D := Submodule.finrank_mono hSD
    have hSm : Module.finrank Fq S.domSub - Module.finrank Fq S.kerSub = m := S.finrank_sub
    change Module.finrank Fq D < m at hm
    omega
  have hrhs : ghostTrace W (ghostAlgHom W (End.of (Finsupp.single R (1 : k) : W ⟶ W))) =
      ghostTrace W' (ghostAlgHom W' (End.of (Finsupp.single R' (1 : k) : W' ⟶ W'))) := by
    change ∑ m : Fin (Module.finrank Fq W + 1),
        ghostBlockTrace W m.1
          (ghostComponentHom W m.1 (End.of (Finsupp.single R (1 : k) : W ⟶ W))) =
      ∑ m : Fin (Module.finrank Fq W' + 1),
        ghostBlockTrace W' m.1
          (ghostComponentHom W' m.1 (End.of (Finsupp.single R' (1 : k) : W' ⟶ W')))
    rw [Fin.sum_univ_eq_sum_range (fun m ↦
          ghostBlockTrace W m
            (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W)))),
      Fin.sum_univ_eq_sum_range (fun m ↦
          ghostBlockTrace W' m
            (ghostComponentHom W' m (End.of (Finsupp.single R' (1 : k) : W' ⟶ W'))))]
    have hsub : Finset.range (Module.finrank Fq W' + 1) ⊆
        Finset.range (Module.finrank Fq W + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      exact ghostBlockTrace_single_comap_of_injective ι hι_inj R
        (by rw [Submodule.range_subtype]) m
    · intro m _ hmnot
      exact hblock_gt m (by simp only [Finset.mem_range, not_lt] at hmnot; omega)
  rw [hlhs, hrhs, ih W' hlt R']

private theorem ghostBlockTrace_conj_equiv {W' W : LinearRelationCat Fq k t}
    (e : W' ≃ₗ[Fq] W) (m : ℕ) (f : End W) :
    ghostBlockTrace W' m
        (ghostComponentHom W' m
          (End.of ((LinearRelationCat.isoOfLinearEquiv (t := t) e).hom ≫ f.asHom ≫
            (LinearRelationCat.isoOfLinearEquiv (t := t) e).inv))) =
      ghostBlockTrace W m (ghostComponentHom W m f) := by
  let ie : W' ≅ W := LinearRelationCat.isoOfLinearEquiv (t := t) e
  let ieEnd := PaperLib.CategoryTheory.Iso.endAlgEquiv (k := k) ie.symm
  let eEnd := End.linearEquiv (R := k) (X := W)
  obtain ⟨f', rfl⟩ := eEnd.symm.surjective f
  revert f'
  suffices hlin : (ghostBlockTrace W' m).comp ((ghostComponentHom W' m).toLinearMap.comp
        (ieEnd.toLinearMap.comp eEnd.symm.toLinearMap)) =
      (ghostBlockTrace W m).comp ((ghostComponentHom W m).toLinearMap.comp eEnd.symm.toLinearMap) by
    intro f'
    exact congrFun (congrArg DFunLike.coe hlin) f'
  refine Finsupp.lhom_ext' fun R ↦ LinearMap.ext_ring ?_
  have hconjR : (ieEnd (End.of (Finsupp.single R (1 : k) : W ⟶ W))) =
      End.of (Finsupp.single (R.comap (e.prodCongr e).toLinearMap) (1 : k) : W' ⟶ W') := by
    ext1
    change ie.hom ≫ (Finsupp.single R (1 : k) : W ⟶ W) ≫ ie.inv = _
    exact LinearRelationCat.isoOfLinearEquiv_conj_single e e R 1
  have hprod : (e.prodCongr e).toLinearMap = e.toLinearMap.prodMap e.toLinearMap := by
    apply LinearMap.ext; rintro ⟨x, y⟩; rfl
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply]
  change ghostBlockTrace W' m (ghostComponentHom W' m
      (ieEnd (End.of (Finsupp.single R (1 : k) : W ⟶ W)))) =
    ghostBlockTrace W m (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W)))
  rw [hconjR, hprod]
  exact (ghostBlockTrace_single_comap_of_injective e.toLinearMap e.injective R
    (by rw [LinearMap.range_eq_top.mpr e.surjective]; exact le_top) m).symm

private theorem relTrace_single_eq_ghostTrace_graph (N : ℕ) (g₀ : GLm Fq N) :
    let XN := LinearRelationCat.of Fq k t (Fin N → Fq)
    relTrace XN (End.of (Finsupp.single g₀.symm.toLinearMap.graph (1 : k) : XN ⟶ XN)) =
      ghostTrace XN
        (ghostAlgHom XN (End.of (Finsupp.single g₀.symm.toLinearMap.graph (1 : k) : XN ⟶ XN))) := by
  classical
  intro XN
  let f₀ : End XN := End.of (Finsupp.single g₀.symm.toLinearMap.graph (1 : k) : XN ⟶ XN)
  have hlhs : relTrace XN f₀ =
      t ^ Module.finrank Fq (LinearMap.ker (g₀.toLinearMap - LinearMap.id)) := by
    rw [relTrace_single, one_mul]; congr 1
    let eFix : LinearMap.ker (g₀.toLinearMap - LinearMap.id) ≃ₗ[Fq]
        (g₀.symm.toLinearMap.graph ⊓
          (LinearMap.id : (Fin N → Fq) →ₗ[Fq] _).graph : Submodule Fq (XN × XN)) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨(x, x), ⟨by
          have hx' : g₀ x = x := sub_eq_zero.mp hx
          exact (g₀.symm_apply_eq.mpr hx'.symm).symm, rfl⟩⟩
        invFun := fun ⟨⟨x, y⟩, hg, hid⟩ ↦ ⟨x, by
          have hyx : y = x := hid; rw [hyx] at hg
          have hgs : g₀.symm x = x := hg.symm
          exact sub_eq_zero.mpr (by simpa using congrArg g₀ hgs.symm)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨x, y⟩, _, hid⟩ ↦ Subtype.ext (Prod.ext rfl (show y = x from hid).symm)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact eFix.symm.finrank_eq
  have hfinN : Module.finrank Fq XN = N := by
    change Module.finrank Fq (Fin N → Fq) = N; exact Module.finrank_fin_fun Fq
  have htop_block : ghostBlockTrace XN N (ghostComponentHom XN N f₀) =
      ghostClassWeight Fq k t N g₀ := by
    let S₀ : Subquotient Fq XN N :=
      ⟨⊥, ⊤, bot_le, by rw [finrank_top, hfinN, finrank_bot, Nat.sub_zero]⟩
    have huniq : ∀ S : Subquotient Fq XN N, S = S₀ := fun S ↦ by
      have hle : Module.finrank Fq S.domSub ≤ N :=
        (Submodule.finrank_le S.domSub).trans_eq hfinN
      have hleK := Submodule.finrank_mono S.ker_le_dom
      have hsub := S.finrank_sub
      have hK0_dim : Module.finrank Fq S.kerSub = 0 := by omega
      have h0 : S.kerSub = ⊥ := eq_bot_iff.mpr fun x hxS ↦ by
        by_cases hx : x = 0
        · exact (Submodule.mem_bot Fq).mpr hx
        · have h1 : Module.finrank Fq (Submodule.span Fq {x}) = 1 := finrank_span_singleton hx
          have hxs : Submodule.span Fq {x} ≤ S.kerSub := by
            rw [Submodule.span_singleton_le_iff_mem]; exact hxS
          have hle1 := Submodule.finrank_mono hxs
          omega
      exact Subquotient.ext h0 (Submodule.eq_top_of_finrank_eq (by rw [hfinN]; omega))
    change ∑ S : Subquotient Fq XN N, _ = _
    rw [Finset.sum_eq_single S₀ (fun S _ hne ↦ absurd (huniq S) hne)
      (fun hnot ↦ absurd (Finset.mem_univ S₀) hnot)]
    let qTop : (Fin N → Fq) →ₗ[Fq] S₀.quot :=
      (S₀.kerSub.comap S₀.domSub.subtype).mkQ.comp
        ((LinearMap.id : (Fin N → Fq) →ₗ[Fq] _).codRestrict S₀.domSub fun _ ↦ Submodule.mem_top)
    have hqBij : Function.Bijective qTop := ⟨fun x₁ x₂ hx ↦ by
      have hsub : (Submodule.Quotient.mk ⟨x₁ - x₂, Submodule.mem_top⟩ : S₀.quot) = 0 := by
        change Submodule.Quotient.mk
          ((⟨x₁, Submodule.mem_top⟩ : S₀.domSub) - ⟨x₂, Submodule.mem_top⟩) = 0
        rw [Submodule.Quotient.mk_sub]; exact sub_eq_zero.mpr hx
      exact sub_eq_zero.mp ((Submodule.mem_bot Fq).mp
        ((Submodule.Quotient.mk_eq_zero (S₀.kerSub.comap S₀.domSub.subtype)).mp hsub)),
      fun q ↦ by obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact ⟨x, rfl⟩⟩
    let qIso : (Fin N → Fq) ≃ₗ[Fq] S₀.quot := LinearEquiv.ofBijective qTop hqBij
    let α : GLm Fq N := S₀.coordEquiv.trans qIso.symm
    have hqIso_α : ∀ x : Fin N → Fq, qIso (α x) = S₀.coordEquiv x := fun x ↦
      qIso.apply_symm_apply (S₀.coordEquiv x)
    let h₀ : GLm Fq N := α⁻¹ * g₀ * α
    have hstab : (rankMaxRelOf S₀ 1).1.relComp g₀.symm.toLinearMap.graph =
        (rankMaxRelOf S₀ h₀).1 := by
      ext ⟨x, z⟩
      have hdom : ∀ y : XN, y ∈ S₀.domSub := fun _ ↦ Submodule.mem_top
      simp only [Submodule.mem_relComp, mem_rankMaxRelOf, LinearMap.mem_graph_iff,
        LinearEquiv.coe_toLinearMap, glm_one_symm, glm_one_apply, hdom, exists_true_left]
      have hh₀_symm : α (h₀.symm x) = g₀.symm (α x) := by
        have h1 : h₀ (α.symm (g₀.symm (α x))) = x := by
          change α.symm (g₀ (α (α.symm (g₀.symm (α x))))) = x; simp
        have h2 : h₀.symm x = α.symm (g₀.symm (α x)) := h₀.symm_apply_eq.mpr h1.symm
        rw [h2, LinearEquiv.apply_symm_apply]
      constructor
      · rintro ⟨v, hvq, rfl⟩
        have hv_eq : v = α x := qIso.injective (hqIso_α x ▸ hvq).symm
        subst hv_eq
        rw [← hqIso_α (h₀.symm x), hh₀_symm]; rfl
      · intro hzq
        have hz_eq : z = α (h₀.symm x) :=
          (qIso.injective ((hqIso_α (h₀.symm x)).trans hzq)).symm
        exact ⟨α x, (hqIso_α x).symm, by rw [hz_eq, hh₀_symm]⟩
    rw [ghostElemTrace_diagonal_single_of_stabilizes XN N g₀.symm.toLinearMap.graph S₀ h₀ hstab]
    have hbot : (S₀.kerSub ⊓ leftKer g₀.symm.toLinearMap.graph : Submodule Fq XN) = ⊥ :=
      bot_inf_eq _
    have hconj : ghostClassWeight Fq k t N h₀ = ghostClassWeight Fq k t N g₀ := by
      have hh₀ : h₀ = α⁻¹ * g₀ * (α⁻¹)⁻¹ := by simp [h₀]
      rw [hh₀, ghostClassWeight_conj]
    rw [hbot, finrank_bot, pow_zero, one_mul, hconj]
  change relTrace XN f₀ = ∑ m : Fin (Module.finrank Fq XN + 1),
    ghostBlockTrace XN m.1 (ghostComponentHom XN m.1 f₀)
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ ghostBlockTrace XN m (ghostComponentHom XN m f₀)),
    hfinN, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, htop_block, hlhs,
    ghostClassWeight_def N g₀]
  ring

private theorem relTrace_single_eq_ghostTrace_aux :
    ∀ (n : ℕ) (W : LinearRelationCat Fq k t), Module.finrank Fq W = n →
      ∀ R : Submodule Fq (W × W),
        relTrace W (End.of (Finsupp.single R (1 : k) : W ⟶ W)) =
          ghostTrace W (ghostAlgHom W (End.of (Finsupp.single R (1 : k) : W ⟶ W))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hWn R
    have ihW : ∀ (W' : LinearRelationCat Fq k t), Module.finrank Fq W' < Module.finrank Fq W →
        ∀ R' : Submodule Fq (W' × W'),
          relTrace W' (End.of (Finsupp.single R' (1 : k) : W' ⟶ W')) =
            ghostTrace W' (ghostAlgHom W' (End.of (Finsupp.single R' (1 : k) : W' ⟶ W'))) :=
      fun W' hlt R' ↦ ih (Module.finrank Fq W') (hWn ▸ hlt) W' rfl R'
    by_cases hK : rightKer R ≠ ⊥
    · exact relTrace_single_eq_ghostTrace_case_quot W R hK ihW
    · push Not at hK
      by_cases hDom : rightDom R ≠ ⊤
      · exact relTrace_single_eq_ghostTrace_case_dom W R hDom ihW
      · push Not at hDom
        obtain ⟨g, hg, _⟩ := eq_graph_linearEquiv_of_ker_bot_dom_top hK hDom
        obtain ⟨e⟩ : Nonempty ((Fin n → Fq) ≃ₗ[Fq] W) :=
          ⟨((Module.finBasis Fq W).equivFun.trans
            (LinearEquiv.piCongrLeft Fq (fun _ ↦ Fq) (finCongr hWn))).symm⟩
        let Xn := LinearRelationCat.of Fq k t (Fin n → Fq)
        let ie : Xn ≅ W := LinearRelationCat.isoOfLinearEquiv (t := t) e
        let g₀ : GLm Fq n := (e.trans (g.trans e.symm)).symm
        have hconj_hom : ie.hom ≫ (Finsupp.single R (1 : k) : W ⟶ W) ≫ ie.inv =
            (Finsupp.single g₀.symm.toLinearMap.graph (1 : k) : Xn ⟶ Xn) := by
          rw [LinearRelationCat.isoOfLinearEquiv_conj_single, hg]
          congr 1; ext ⟨x, y⟩
          simp only [Submodule.mem_comap, LinearMap.mem_graph_iff, LinearEquiv.coe_toLinearMap,
            LinearEquiv.prodCongr_apply, g₀, LinearEquiv.symm_symm, LinearEquiv.trans_apply]
          exact ⟨fun h ↦ by simpa using congrArg e.symm h,
            fun h ↦ by simpa using congrArg e h⟩
        have hlhs : relTrace W (End.of (Finsupp.single R (1 : k) : W ⟶ W)) =
            relTrace Xn (End.of (Finsupp.single g₀.symm.toLinearMap.graph (1 : k) : Xn ⟶ Xn)) := by
          rw [← hconj_hom, relTrace_comp_comm]; simp [Category.assoc]
        have hrhs : ghostTrace W
              (ghostAlgHom W (End.of (Finsupp.single R (1 : k) : W ⟶ W))) =
            ghostTrace Xn
              (ghostAlgHom Xn
                (End.of (Finsupp.single g₀.symm.toLinearMap.graph (1 : k) : Xn ⟶ Xn))) := by
          change ∑ m : Fin (Module.finrank Fq W + 1),
              ghostBlockTrace W m.1
                (ghostComponentHom W m.1 (End.of (Finsupp.single R (1 : k) : W ⟶ W))) =
            ∑ m : Fin (Module.finrank Fq Xn + 1),
              ghostBlockTrace Xn m.1
                (ghostComponentHom Xn m.1
                  (End.of (Finsupp.single g₀.symm.toLinearMap.graph (1 : k) : Xn ⟶ Xn)))
          have hXndim : Module.finrank Fq Xn = n := by
            change Module.finrank Fq (Fin n → Fq) = n
            exact Module.finrank_fin_fun Fq
          rw [Fin.sum_univ_eq_sum_range (fun m ↦
                ghostBlockTrace W m
                  (ghostComponentHom W m (End.of (Finsupp.single R (1 : k) : W ⟶ W)))),
            Fin.sum_univ_eq_sum_range (fun m ↦
                ghostBlockTrace Xn m
                  (ghostComponentHom Xn m
                    (End.of (Finsupp.single g₀.symm.toLinearMap.graph (1 : k) : Xn ⟶ Xn)))),
            hWn, hXndim]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hce := (ghostBlockTrace_conj_equiv (W' := Xn) e m
            (End.of (Finsupp.single R (1 : k) : W ⟶ W))).symm
          rwa [hconj_hom] at hce
        rw [hlhs, hrhs]
        exact relTrace_single_eq_ghostTrace_graph n g₀

/-- **Exact Factorization of Categorical Trace through `ghostAlgHom`**:
for every commutative ring `k`, every `t : k`, every `W : LinearRelationCat Fq k t`, and every
`f : End W`, `relTrace W f = ghostTrace W (ghostAlgHom W f)`. -/
theorem relTrace_eq_ghostTrace (W : LinearRelationCat Fq k t) (f : End W) :
    relTrace W f = ghostTrace W (ghostAlgHom W f) := by
  let eEnd := End.linearEquiv (R := k) (X := W)
  obtain ⟨f', rfl⟩ := eEnd.symm.surjective f
  revert f'
  suffices hlin : (relTrace W).comp eEnd.symm.toLinearMap =
      (ghostTrace W).comp ((ghostAlgHom W).toLinearMap.comp eEnd.symm.toLinearMap) by
    intro f'
    exact congrFun (congrArg DFunLike.coe hlin) f'
  refine Finsupp.lhom_ext' fun R ↦ LinearMap.ext_ring ?_
  exact relTrace_single_eq_ghostTrace_aux (Module.finrank Fq W) W rfl R

end TraceDefs

end TraceFactorization

end PaperLib.CategoryTheory.RelationEnvelope
