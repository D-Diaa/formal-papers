module

public import PaperLib.AlgebraicTopology.PersistentHomology.DegreeRips.Hierarchy
public import PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SingularSet

import Mathlib.Topology.Homotopy.Equiv
import PaperLib.AlgebraicTopology.SimplicialSet.RealizationCW
import PaperLib.AlgebraicTopology.SimplicialSet.Subdivision
import PaperLib.CategoryTheory.HigherToposAlgebra.RealizationPullback
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Convex.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Poset-Nerve Strong Deformation Retractions for Cluster Hierarchies

Proves that any monotone retraction $\iota : L \hookrightarrow P$, $r : P \to L$ satisfying
$r(\iota(x)) = x$ and $\iota(r(p)) \le p$ induces a strong deformation retraction of the geometric
realization $|\mathrm{N}(P)|$ onto $|\mathrm{N}(L)|$ via an explicit prism homotopy, specializes
this result to the layer-point and branch-point subposets $\mathrm{L}_k(X)$ and
$\mathrm{Br}_k(X)$ of a degree Rips cluster hierarchy $\Gamma_k(X)$, and provides separating
finite metric witnesses.

## Main results

* `PaperLib.CategoryTheory.nerve.homotopyRel_of_retraction`: simplicial homotopy and
  geometric-realization relative homotopy for an order-preserving retraction $\iota(r(p)) \le p$.
* `PaperLib.CategoryTheory.nerve.isStrongDeformationRetract_range_toTop`: strong deformation
  retraction in `TauCeti.IsStrongDeformationRetract` on the closed image of $|\mathrm{N}(\iota)|$.
* `PaperLib.PreAbstractSimplicialComplex.LayerPoint.isStrongDeformationRetract_toTop_nerve`,
  `PaperLib.PreAbstractSimplicialComplex.BranchPoint.isStrongDeformationRetract_toTop_nerve`:
  specialization to $\mathrm{L}_k(X) \hookrightarrow \Gamma_k(X)$ and
  $\mathrm{Br}_k(X) \hookrightarrow \Gamma_k(X)$.
* `PaperLib.PreAbstractSimplicialComplex.exists_nontrivial_layerPoint_strongDeformationRetract`,
  `PaperLib.PreAbstractSimplicialComplex.exists_layerPoint_not_isBranchPoint`: nontrivial 3-point
  and 4-point separating metric witnesses.

## References

* Daniel Quillen, *Homotopy properties of the poset of nontrivial $p$-subgroups of a group*,
  Advances in Mathematics 28 (1978), 101--128, doi:10.1016/0001-8708(78)90058-0.
* Dmitry Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics,
  vol. 21, Springer, 2008, doi:10.1007/978-3-540-71962-5.
* Paul G. Goerss and John F. Jardine, *Simplicial Homotopy Theory*, Modern Birkhäuser Classics,
  Birkhäuser, 2009, doi:10.1007/978-3-0346-0189-4.
-/

public section

open scoped ENNReal

namespace PaperLib

/-! ### 1. Poset-nerve strong deformation retractions -/

namespace CategoryTheory.nerve

open _root_.CategoryTheory _root_.CategoryTheory.nerve

section DeformationRetract

universe u

open MonoidalCategory CartesianMonoidalCategory Simplicial

private noncomputable def cylHomeo (X : SSet.{u}) : |X| × unitInterval ≃ₜ |X ⊗ Δ[1]| :=
  ((Homeomorph.refl |X|).prodCongr
    (TopCat.I.homeomorph.symm.trans
      (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).symm)).trans
    (SSet.toTopProdHomeo X Δ[1]).symm

private lemma toTopProdHomeo_cylHomeo (X : SSet.{u}) (z : |X|) (t : unitInterval) :
    SSet.toTopProdHomeo X Δ[1] (cylHomeo X (z, t)) =
      (z, (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).symm
        (TopCat.I.homeomorph.symm t)) := by
  dsimp only [cylHomeo]
  rw [Homeomorph.trans_apply, (SSet.toTopProdHomeo X Δ[1]).apply_symm_apply]
  rfl

private lemma toTop_fst_cylHomeo (X : SSet.{u}) (z : |X|) (t : unitInterval) :
    SSet.toTop.map (fst X Δ[1]) (cylHomeo X (z, t)) = z := by
  have h := congrArg (fun p : |X| × |Δ[1]| ↦ p.1)
    ((SSet.toTopProdHomeo_apply X Δ[1] (cylHomeo X (z, t))).symm.trans
      (toTopProdHomeo_cylHomeo X z t))
  exact h

private lemma cylHomeo_naturality {X Y : SSet.{u}} (f : X ⟶ Y)
    (z : |X|) (t : unitInterval) :
    SSet.toTop.map (f ▷ Δ[1]) (cylHomeo X (z, t)) = cylHomeo Y (SSet.toTop.map f z, t) := by
  apply (SSet.toTopProdHomeo Y Δ[1]).injective
  rw [SSet.toTopProdHomeo_apply, toTopProdHomeo_cylHomeo]
  refine Prod.ext ?_ ?_
  · change SSet.toTop.map (fst Y Δ[1])
      (SSet.toTop.map (f ▷ Δ[1]) (cylHomeo X (z, t))) = SSet.toTop.map f z
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, whiskerRight_fst, Functor.map_comp,
      ConcreteCategory.comp_apply, toTop_fst_cylHomeo]
  · change SSet.toTop.map (snd Y Δ[1])
      (SSet.toTop.map (f ▷ Δ[1]) (cylHomeo X (z, t))) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, whiskerRight_snd]
    exact congrArg (fun p : |X| × |Δ[1]| ↦ p.2)
      ((SSet.toTopProdHomeo_apply X Δ[1] (cylHomeo X (z, t))).symm.trans
        (toTopProdHomeo_cylHomeo X z t))

private lemma toTop_const_zero (X : SSet.{u}) (z : |X|) :
    SSet.toTop.map (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 0)) z =
      (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).symm
        (TopCat.I.homeomorph.symm 0) := by
  have hfac : SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 0) =
      SSet.stdSimplex.isTerminalObj₀.from X ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
    ext ⟨n⟩ x
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    rfl
  rw [hfac, Functor.map_comp, ConcreteCategory.comp_apply,
    Subsingleton.elim (SSet.toTop.map (SSet.stdSimplex.isTerminalObj₀.from X) z) default]
  apply (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).injective
  rw [(TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).apply_symm_apply]
  change TopCat.stdSimplexHomeomorphI.{u} (⦋1⦌.toTopHomeo
    (((SSet.toTop.{u}.map (SSet.stdSimplex.δ (1 : Fin 2))).hom) default)) = 0
  rw [← TopCat.stdSimplexHomeomorphI_vertex_zero]
  congr 1
  refine (SimplexCategory.toTopHomeo_naturality_apply _ _).trans ?_
  rw [Subsingleton.elim (⦋0⦌.toTopHomeo default) (Convexity.StdSimplex.single 0),
    Convexity.StdSimplex.map_single]
  rfl

private lemma toTop_const_one (X : SSet.{u}) (z : |X|) :
    SSet.toTop.map (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 1)) z =
      (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).symm
        (TopCat.I.homeomorph.symm 1) := by
  have hfac : SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 1) =
      SSet.stdSimplex.isTerminalObj₀.from X ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
    ext ⟨n⟩ x
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    rfl
  rw [hfac, Functor.map_comp, ConcreteCategory.comp_apply,
    Subsingleton.elim (SSet.toTop.map (SSet.stdSimplex.isTerminalObj₀.from X) z) default]
  apply (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).injective
  rw [(TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).apply_symm_apply]
  change TopCat.stdSimplexHomeomorphI.{u} (⦋1⦌.toTopHomeo
    (((SSet.toTop.{u}.map (SSet.stdSimplex.δ (0 : Fin 2))).hom) default)) = 1
  rw [← TopCat.stdSimplexHomeomorphI_vertex_one]
  congr 1
  refine (SimplexCategory.toTopHomeo_naturality_apply _ _).trans ?_
  rw [Subsingleton.elim (⦋0⦌.toTopHomeo default) (Convexity.StdSimplex.single 0),
    Convexity.StdSimplex.map_single]
  rfl

private lemma cylHomeo_zero (X : SSet.{u}) (z : |X|) :
    cylHomeo X (z, 0) = SSet.toTop.map SSet.ι₀ z := by
  apply (SSet.toTopProdHomeo X Δ[1]).injective
  rw [toTopProdHomeo_cylHomeo, SSet.toTopProdHomeo_apply]
  refine Prod.ext ?_ ?_
  · change z = SSet.toTop.map (fst X Δ[1]) (SSet.toTop.map SSet.ι₀ z)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.ι₀_fst,
      _root_.CategoryTheory.Functor.map_id]
    rfl
  · change (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).symm
        (TopCat.I.homeomorph.symm 0) =
      SSet.toTop.map (snd X Δ[1]) (SSet.toTop.map SSet.ι₀ z)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.ι₀_snd, toTop_const_zero]

private lemma cylHomeo_one (X : SSet.{u}) (z : |X|) :
    cylHomeo X (z, 1) = SSet.toTop.map SSet.ι₁ z := by
  apply (SSet.toTopProdHomeo X Δ[1]).injective
  rw [toTopProdHomeo_cylHomeo, SSet.toTopProdHomeo_apply]
  refine Prod.ext ?_ ?_
  · change z = SSet.toTop.map (fst X Δ[1]) (SSet.toTop.map SSet.ι₁ z)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.ι₁_fst,
      _root_.CategoryTheory.Functor.map_id]
    rfl
  · change (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}).symm
        (TopCat.I.homeomorph.symm 1) =
      SSet.toTop.map (snd X Δ[1]) (SSet.toTop.map SSet.ι₁ z)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.ι₁_snd, toTop_const_one]

/-- Given order-preserving maps `ι : L →o P` and `r : P →o L` with `r (ι x) = x` and
`ι (r p) ≤ p`, the geometric realization of `nerveMap ι` is a left inverse of `nerveMap r`
and there is a continuous homotopy from `id` to `|nerveMap (ι ∘ r)|` relative to
`range |nerveMap ι|`. -/
theorem homotopyRel_of_retraction {L P : Type u} [PartialOrder L] [PartialOrder P]
    (ι : L →o P) (r : P →o L) (hrι : ∀ x, r (ι x) = x) (hιr : ∀ p, ι (r p) ≤ p) :
    nerveMap ι.monotone.functor ≫ nerveMap r.monotone.functor = 𝟙 (nerve L) ∧
      Nonempty ((ContinuousMap.id |(nerve P : SSet.{u})|).HomotopyRel
        (SSet.toTop.map (nerveMap (ι.comp r).monotone.functor)).hom
        (Set.range (SSet.toTop.map (nerveMap ι.monotone.functor)))) := by
  have hcomp : nerveMap ι.monotone.functor ≫ nerveMap r.monotone.functor = 𝟙 (nerve L) := by
    ext ⟨⟨m⟩⟩ σ : 4
    exact ext_of_isThin (C := L) (funext fun k ↦ hrι (σ.obj k))
  let H : SSet.Homotopy (nerveMap (ι.comp r).monotone.functor) (𝟙 (nerve P)) :=
    SSet.Homotopy.mk'
      { app m := ↾fun p ↦
          (show Monotone fun j : Fin (m.unop.len + 1) ↦
              if SSet.stdSimplex.asOrderHom p.2 j = 0
              then ι (r (p.1.obj j)) else p.1.obj j from
            fun j l hjl ↦ by
              dsimp only
              split_ifs with hj hl hl
              · exact ι.monotone (r.monotone (p.1.monotone hjl))
              · exact (hιr (p.1.obj j)).trans (p.1.monotone hjl)
              · exact absurd
                  (Fin.le_zero_iff.1 (hl ▸ (SSet.stdSimplex.asOrderHom p.2).monotone hjl)) hj
              · exact p.1.monotone hjl).functor
        naturality _ _ _ := by
          ext p : 3
          exact ext_of_isThin (C := P) rfl }
      (by ext ⟨⟨m⟩⟩ σ : 4; exact ext_of_isThin (C := P) rfl)
      (by
        ext ⟨⟨m⟩⟩ σ : 4
        exact ext_of_isThin (C := P) (funext fun j ↦ by
          change (if (1 : Fin 2) = 0 then ι (r (σ.obj j)) else σ.obj j) = σ.obj j
          simp))
  have hwhisker : nerveMap ι.monotone.functor ▷ Δ[1] ≫ H.h =
      fst (nerve L) Δ[1] ≫ nerveMap ι.monotone.functor := by
    ext ⟨⟨m⟩⟩ p : 4
    exact ext_of_isThin (C := P) (funext fun j ↦ by
      change (if SSet.stdSimplex.asOrderHom p.2 j = 0
        then ι (r (ι (p.1.obj j))) else ι (p.1.obj j)) = ι (p.1.obj j)
      rw [hrι]
      split_ifs <;> rfl)
  let K : ContinuousMap.Homotopy
      (SSet.toTop.map (nerveMap (ι.comp r).monotone.functor)).hom
      (ContinuousMap.id |(nerve P : SSet.{u})|) :=
    { toFun := fun q ↦ SSet.toTop.map H.h (cylHomeo (nerve P) (q.2, q.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ by
        rw [cylHomeo_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp, H.h₀]
      map_one_left := fun z ↦ by
        rw [cylHomeo_one, ← ConcreteCategory.comp_apply, ← Functor.map_comp, H.h₁,
          _root_.CategoryTheory.Functor.map_id]
        simp }
  refine ⟨hcomp, ⟨{ toHomotopy := K.symm, prop' := fun t z hz ↦ ?_ }⟩⟩
  obtain ⟨a, rfl⟩ := hz
  change SSet.toTop.map H.h
      (cylHomeo (nerve P) (SSet.toTop.map (nerveMap ι.monotone.functor) a,
        unitInterval.symm t)) =
    SSet.toTop.map (nerveMap ι.monotone.functor) a
  rw [← cylHomeo_naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp, hwhisker,
    Functor.map_comp, ConcreteCategory.comp_apply, toTop_fst_cylHomeo]

/-- For order-preserving maps `ι : L →o P` and `r : P →o L` with `r (ι x) = x` and
`ι (r p) ≤ p`, the image of `|nerveMap ι|` is a strong deformation retract of `|nerve P|`. -/
theorem isStrongDeformationRetract_range_toTop {L P : Type u} [PartialOrder L] [PartialOrder P]
    (ι : L →o P) (r : P →o L) (hrι : ∀ x, r (ι x) = x) (hιr : ∀ p, ι (r p) ≤ p) :
    TauCeti.IsStrongDeformationRetract
      (Set.range (SSet.toTop.map (nerveMap ι.monotone.functor))) := by
  obtain ⟨hcomp, ⟨H⟩⟩ := homotopyRel_of_retraction ι r hrι hιr
  have hinj : Function.Injective ι := fun x y hxy ↦ by
    calc x = r (ι x) := (hrι x).symm
      _ = r (ι y) := congrArg r hxy
      _ = y := hrι y
  have hmono : Mono (nerveMap ι.monotone.functor) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro σ₁ σ₂ hσ
    exact ext_of_isThin (C := L)
      (funext fun j ↦ hinj (congrArg (fun (F : ComposableArrows P n.unop.len) ↦ F.obj j) hσ))
  have hce : Topology.IsClosedEmbedding (SSet.toTop.map (nerveMap ι.monotone.functor)) :=
    SSet.isClosedEmbedding_toTop_map_of_mono (nerveMap ι.monotone.functor)
  let e : |(nerve L : SSet.{u})| ≃ₜ
      Set.range (SSet.toTop.map (nerveMap ι.monotone.functor)) :=
    hce.isEmbedding.toHomeomorph
  let ret : C(|(nerve P : SSet.{u})|,
      Set.range (SSet.toTop.map (nerveMap ι.monotone.functor))) :=
    ⟨fun z ↦ e (SSet.toTop.map (nerveMap r.monotone.functor) z), by fun_prop⟩
  have hret_fix :
      ∀ a : Set.range (SSet.toTop.map (nerveMap ι.monotone.functor)), ret a = a := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    apply Subtype.ext
    have hfg : SSet.toTop.map (nerveMap r.monotone.functor)
        (SSet.toTop.map (nerveMap ι.monotone.functor) x) = x := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hcomp,
        _root_.CategoryTheory.Functor.map_id]
      rfl
    change SSet.toTop.map (nerveMap ι.monotone.functor)
      (SSet.toTop.map (nerveMap r.monotone.functor)
        (SSet.toTop.map (nerveMap ι.monotone.functor) x)) =
      SSet.toTop.map (nerveMap ι.monotone.functor) x
    rw [hfg]
  have hcomp_top : (ContinuousMap.subtypeVal
      (Set.range (SSet.toTop.map (nerveMap ι.monotone.functor)))).comp ret =
      (SSet.toTop.map (nerveMap (ι.comp r).monotone.functor)).hom := by
    ext z
    change SSet.toTop.map (nerveMap ι.monotone.functor)
      (SSet.toTop.map (nerveMap r.monotone.functor) z) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  rw [TauCeti.isStrongDeformationRetract_def]
  exact ⟨ret, hret_fix, ⟨hcomp_top ▸ H⟩⟩

end DeformationRetract

end CategoryTheory.nerve

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section HierarchyNerveRetract

universe u

variable (X : Type u) [PseudoMetricSpace X] (k : ℕ) [Finite X]

/-- The realization `|nerve (LayerPoint X k)|` embeds as a strong deformation retract of
`|nerve (ClusterHierarchy X k)|`. -/
theorem LayerPoint.isStrongDeformationRetract_toTop_nerve :
    TauCeti.IsStrongDeformationRetract (Set.range (SSet.toTop.map
      (_root_.CategoryTheory.nerveMap (LayerPoint.coeOrderHom X k).monotone.functor))) :=
  CategoryTheory.nerve.isStrongDeformationRetract_range_toTop
    (LayerPoint.coeOrderHom X k) (ClusterHierarchy.maxLayerPointOrderHom X k)
    ClusterHierarchy.maxLayerPoint_coe ClusterHierarchy.maxLayerPoint_le

/-- The realization `|nerve (BranchPoint X k)|` embeds as a strong deformation retract of
`|nerve (ClusterHierarchy X k)|`. -/
theorem BranchPoint.isStrongDeformationRetract_toTop_nerve :
    TauCeti.IsStrongDeformationRetract (Set.range (SSet.toTop.map
      (_root_.CategoryTheory.nerveMap (BranchPoint.coeOrderHom X k).monotone.functor))) :=
  CategoryTheory.nerve.isStrongDeformationRetract_range_toTop
    (BranchPoint.coeOrderHom X k) (ClusterHierarchy.maxBranchPointOrderHom X k)
    ClusterHierarchy.maxBranchPoint_coe ClusterHierarchy.maxBranchPoint_le

end HierarchyNerveRetract

/-! ### 2. Nontrivial positive and separating finite metric witnesses -/

section Witnesses

private def wedgeTriangleDist (x y : Fin 3) : ℝ :=
  if x = y then 0 else if (x.1 = 2 ∨ y.1 = 2) then 2 else 1

private lemma wedgeTriangleDist_comm (x y : Fin 3) :
    wedgeTriangleDist x y = wedgeTriangleDist y x := by
  fin_cases x <;> fin_cases y <;> simp [wedgeTriangleDist]

private lemma wedgeTriangleDist_triangle (x y z : Fin 3) :
    wedgeTriangleDist x z ≤ wedgeTriangleDist x y + wedgeTriangleDist y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [wedgeTriangleDist]

@[instance_reducible]
private noncomputable def wedgeTriangleMetric : MetricSpace (Fin 3) :=
  MetricSpace.ofDistTopology wedgeTriangleDist
    (fun x ↦ by simp [wedgeTriangleDist])
    wedgeTriangleDist_comm
    wedgeTriangleDist_triangle
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
      have hxy : x = y := by
        fin_cases x <;> fin_cases y <;> simp [wedgeTriangleDist] at hy ⊢ <;> norm_num at hy
      exact hxy ▸ hx⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp [wedgeTriangleDist] at hxy ⊢)

private def fin4StepDist (x y : Fin 4) : ℝ :=
  if x = y then 0
  else if (x.1 = 3 ∧ (y.1 = 1 ∨ y.1 = 2)) ∨ (y.1 = 3 ∧ (x.1 = 1 ∨ x.1 = 2)) then 2
  else 1

private lemma fin4StepDist_comm (x y : Fin 4) : fin4StepDist x y = fin4StepDist y x := by
  fin_cases x <;> fin_cases y <;> simp [fin4StepDist]

private lemma fin4StepDist_triangle (x y z : Fin 4) :
    fin4StepDist x z ≤ fin4StepDist x y + fin4StepDist y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [fin4StepDist]

@[instance_reducible]
private noncomputable def fin4StepMetric : MetricSpace (Fin 4) :=
  MetricSpace.ofDistTopology fin4StepDist
    (fun x ↦ by simp [fin4StepDist])
    fin4StepDist_comm
    fin4StepDist_triangle
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
      have hxy : x = y := by
        fin_cases x <;> fin_cases y <;> simp [fin4StepDist] at hy ⊢ <;> norm_num at hy
      exact hxy ▸ hx⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp [fin4StepDist] at hxy ⊢)

private lemma adj_degreeRips_of_vertices {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {s : ℝ≥0∞} {k : ℕ} {u v : X} (hu : u ∈ (degreeRipsComplex X s k).vertices)
    (hv : v ∈ (degreeRipsComplex X s k).vertices) (huv : edist u v ≤ s) :
    (degreeRipsComplex X s k).Adj u v := by
  rw [adj_iff, mem_degreeRipsComplex_iff]
  refine ⟨Finset.insert_nonempty u {v}, fun w hw ↦ ?_, fun a ha b hb ↦ ?_⟩
  · rcases Finset.mem_insert.1 hw with rfl | hw'
    · exact (mem_vertices_degreeRipsComplex_iff X).1 hu
    · rw [Finset.mem_singleton.1 hw']
      exact (mem_vertices_degreeRipsComplex_iff X).1 hv
  · rcases Finset.mem_insert.1 ha with rfl | ha' <;>
      rcases Finset.mem_insert.1 hb with rfl | hb'
    · simp
    · rw [Finset.mem_singleton.1 hb']; exact huv
    · rw [Finset.mem_singleton.1 ha', edist_comm]; exact huv
    · rw [Finset.mem_singleton.1 ha', Finset.mem_singleton.1 hb']; simp

/-- Positive witness: on a `3`-point metric space with distances `1, 2, 2` and `k = 1`, the
layer poset `LayerPoint` is nontrivial and its nerve realization is a strong deformation retract
of the cluster hierarchy nerve realization. -/
theorem exists_nontrivial_layerPoint_strongDeformationRetract :
    ∃ (X : Type) (inst : MetricSpace X) (_ : Finite X),
      Nontrivial (@LayerPoint X inst.toPseudoMetricSpace 1) ∧
      TauCeti.IsStrongDeformationRetract (Set.range (SSet.toTop.map
        (_root_.CategoryTheory.nerveMap
          (@LayerPoint.coeOrderHom X inst.toPseudoMetricSpace 1).monotone.functor))) := by
  let _ := wedgeTriangleMetric
  have hdist : ∀ a b : Fin 3, dist a b = wedgeTriangleDist a b := fun _ _ ↦ rfl
  have h1 : (0 : Fin 3) ∈ (degreeRipsComplex (Fin 3) 1 1).vertices := by
    rw [mem_vertices_degreeRipsComplex_iff]
    have hsub : (↑({1} : Finset (Fin 3)) : Set (Fin 3)) ⊆
        {y : Fin 3 | y ≠ 0 ∧ edist (0 : Fin 3) y ≤ 1} := by
      intro y hy
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨by decide, ?_⟩
      rw [edist_dist, hdist]
      norm_num [wedgeTriangleDist]
    exact (by simp : 1 ≤ (↑({1} : Finset (Fin 3)) : Set (Fin 3)).ncard).trans
      (Set.ncard_le_ncard hsub (Set.toFinite _))
  have h2 : (0 : Fin 3) ∈ (degreeRipsComplex (Fin 3) 2 1).vertices :=
    vertices_mono (degreeRipsComplex_mono_scale (by norm_num) 1) h1
  let p₁ : LayerPoint (Fin 3) 1 :=
    (ClusterHierarchy.mkVertex (Fin 3) 1 1 0 h1).maxLayerPoint
  let p₂ : LayerPoint (Fin 3) 1 :=
    (ClusterHierarchy.mkVertex (Fin 3) 1 2 0 h2).maxLayerPoint
  have hne : p₁ ≠ p₂ := by
    intro heq
    have hv := congrArg (fun p : LayerPoint (Fin 3) 1 ↦ p.1.comp.vertexSet) heq
    rw [ClusterHierarchy.maxLayerPoint_vertexSet, ClusterHierarchy.maxLayerPoint_vertexSet] at hv
    have h2_mem : (2 : Fin 3) ∈
        (ClusterHierarchy.mkVertex (Fin 3) 1 2 0 h2).comp.vertexSet := by
      change (2 : Fin 3) ∈ (componentOf (degreeRipsComplex (Fin 3) 2 1) 0 h2).vertexSet
      have h2_vert : (2 : Fin 3) ∈ (degreeRipsComplex (Fin 3) 2 1).vertices := by
        rw [mem_vertices_degreeRipsComplex_iff]
        have hsub : (↑({0} : Finset (Fin 3)) : Set (Fin 3)) ⊆
            {y : Fin 3 | y ≠ 2 ∧ edist (2 : Fin 3) y ≤ 2} := by
          intro y hy
          rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
          subst hy
          refine ⟨by decide, ?_⟩
          rw [edist_dist, hdist]
          norm_num [wedgeTriangleDist]
        exact (by simp : 1 ≤ (↑({0} : Finset (Fin 3)) : Set (Fin 3)).ncard).trans
          (Set.ncard_le_ncard hsub (Set.toFinite _))
      have hed02 : edist (0 : Fin 3) 2 ≤ 2 := by
        rw [edist_dist, hdist]
        norm_num [wedgeTriangleDist]
      exact PathComponent.mem_vertexSet_iff.2
        ⟨h2_vert, (componentOf_eq_of_adj (adj_degreeRips_of_vertices h2 h2_vert hed02)).symm⟩
    rw [← hv] at h2_mem
    have h2_vert1 :=
      (ClusterHierarchy.mkVertex (Fin 3) 1 1 0 h1).comp.vertexSet_subset_vertices h2_mem
    change (2 : Fin 3) ∈ (degreeRipsComplex (Fin 3) 1 1).vertices at h2_vert1
    rw [mem_vertices_degreeRipsComplex_iff] at h2_vert1
    have hsub_empty : {y : Fin 3 | y ≠ 2 ∧ edist (2 : Fin 3) y ≤ 1} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hne2 hed
      rw [edist_dist, hdist] at hed
      fin_cases y <;> simp [wedgeTriangleDist] at hne2 hed
    rw [hsub_empty, Set.ncard_empty] at h2_vert1
    omega
  exact ⟨Fin 3, wedgeTriangleMetric, inferInstance, ⟨⟨p₁, p₂, hne⟩⟩,
    LayerPoint.isStrongDeformationRetract_toTop_nerve (Fin 3) 1⟩

private lemma fin4Step_three_notMem_vertices {t : ℝ≥0∞} (ht : t < 2) :
    (3 : Fin 4) ∉
      (@degreeRipsComplex (Fin 4) fin4StepMetric.toPseudoMetricSpace t 2).vertices := by
  let _ := fin4StepMetric
  have hdist : ∀ a b : Fin 4, dist a b = fin4StepDist a b := fun _ _ ↦ rfl
  change (3 : Fin 4) ∉ (degreeRipsComplex (Fin 4) t 2).vertices
  rw [mem_vertices_degreeRipsComplex_iff]
  have hsub3 : {y : Fin 4 | y ≠ 3 ∧ edist (3 : Fin 4) y ≤ t} ⊆ ({0} : Set (Fin 4)) := by
    intro y hy
    rcases hy with ⟨hne, hed⟩
    rw [edist_dist, hdist] at hed
    fin_cases y
    · exact Set.mem_singleton 0
    · have : (2 : ℝ≥0∞) ≤ t := by simpa [fin4StepDist] using hed
      exact absurd (this.trans_lt ht) (lt_irrefl 2)
    · have : (2 : ℝ≥0∞) ≤ t := by simpa [fin4StepDist] using hed
      exact absurd (this.trans_lt ht) (lt_irrefl 2)
    · exact absurd rfl hne
  have hle1 : {y : Fin 4 | y ≠ 3 ∧ edist (3 : Fin 4) y ≤ t}.ncard ≤ 1 :=
    (Set.ncard_le_ncard hsub3 (Set.toFinite _)).trans (by simp)
  omega

/-- Separating witness: on a `4`-point metric space with `k = 2`, there exists a layer point
that is not a branch point (`Br_2(X) ≠ L_2(X)`). -/
theorem exists_layerPoint_not_isBranchPoint :
    ∃ (X : Type) (inst : MetricSpace X) (_ : Finite X)
      (p : @ClusterHierarchy X inst.toPseudoMetricSpace 2),
      p.IsLayerPoint ∧ ¬ p.IsBranchPoint := by
  let _ := fin4StepMetric
  have hdist : ∀ a b : Fin 4, dist a b = fin4StepDist a b := fun _ _ ↦ rfl
  have hall2 : ∀ x : Fin 4, x ∈ (degreeRipsComplex (Fin 4) 2 2).vertices := by
    intro x
    rw [mem_vertices_degreeRipsComplex_iff]
    have hsub : ↑(Finset.univ.erase x) ⊆ {y : Fin 4 | y ≠ x ∧ edist x y ≤ 2} := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_erase] at hy
      refine ⟨hy.1, ?_⟩
      rw [edist_dist, hdist]
      fin_cases x <;> fin_cases y <;> norm_num [fin4StepDist]
    calc 2 ≤ (↑(Finset.univ.erase x) : Set (Fin 4)).ncard := by
          rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ x),
            Finset.card_univ]
          decide
      _ ≤ {y : Fin 4 | y ≠ x ∧ edist x y ≤ 2}.ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
  let p : ClusterHierarchy (Fin 4) 2 := ClusterHierarchy.mkVertex (Fin 4) 2 2 0 (hall2 0)
  have hp_scale : p.scale = 2 := rfl
  have hp_layer : p.IsLayerPoint := by
    rw [ClusterHierarchy.isLayerPoint_iff_forall]
    intro q hqp hlt
    refine Set.ssubset_iff_subset_ne.2 ⟨hqp.2, fun heq ↦ ?_⟩
    have hed03 : edist (0 : Fin 4) 3 ≤ 2 := by
      rw [edist_dist, hdist]
      norm_num [fin4StepDist]
    have h3p : (3 : Fin 4) ∈ p.comp.vertexSet :=
      PathComponent.mem_vertexSet_iff.2 ⟨hall2 3, (componentOf_eq_of_adj
        (adj_degreeRips_of_vertices (hall2 0) (hall2 3) hed03)).symm⟩
    exact fin4Step_three_notMem_vertices (hp_scale ▸ hlt)
      (q.comp.vertexSet_subset_vertices (heq.symm ▸ h3p))
  have hp_not_br : ¬ p.IsBranchPoint := by
    have h01 : (0 : Fin 4) ∈ (degreeRipsComplex (Fin 4) 1 2).vertices := by
      rw [mem_vertices_degreeRipsComplex_iff]
      have hsub : (↑({1, 2} : Finset (Fin 4)) : Set (Fin 4)) ⊆
          {y : Fin 4 | y ≠ 0 ∧ edist (0 : Fin 4) y ≤ 1} := by
        intro y hy
        rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl <;> refine ⟨by decide, ?_⟩ <;>
          rw [edist_dist, hdist] <;> norm_num [fin4StepDist]
      exact (by simp : 2 ≤ (↑({1, 2} : Finset (Fin 4)) : Set (Fin 4)).ncard).trans
        (Set.ncard_le_ncard hsub (Set.toFinite _))
    rintro (⟨s₀, hs₀, hbr⟩ | hnone)
    · let s : ℝ≥0∞ := max s₀ 1
      have h1lt2 : (1 : ℝ≥0∞) < p.scale := by
        change (1 : ℝ≥0∞) < 2
        norm_num
      have hs_mem : s ∈ Set.Ico s₀ p.scale := ⟨le_max_left _ _, max_lt hs₀ h1lt2⟩
      obtain ⟨q₁, q₂, hne, hq₁s, hq₂s, _, _⟩ := hbr s hs_mem
      have h3_not_s : (3 : Fin 4) ∉ (degreeRipsComplex (Fin 4) s 2).vertices :=
        fin4Step_three_notMem_vertices (hp_scale ▸ hs_mem.2)
      have hed_s : ∀ u v : Fin 4, u ≠ 3 → v ≠ 3 → edist u v ≤ s := by
        intro u v hu3 hv3
        refine le_trans ?_ (le_max_right s₀ 1 : (1 : ℝ≥0∞) ≤ s)
        rw [edist_dist, hdist]
        fin_cases u <;> fin_cases v <;> simp at hu3 hv3 ⊢ <;> norm_num [fin4StepDist]
      have hsub_s : Subsingleton (PathComponent (degreeRipsComplex (Fin 4) s 2)) :=
        ⟨fun c₁ c₂ ↦ by
          obtain ⟨u, hu'⟩ := c₁.vertexSet_nonempty
          obtain ⟨hu, rfl⟩ := PathComponent.mem_vertexSet_iff.1 hu'
          obtain ⟨v, hv'⟩ := c₂.vertexSet_nonempty
          obtain ⟨hv, rfl⟩ := PathComponent.mem_vertexSet_iff.1 hv'
          exact componentOf_eq_of_adj (adj_degreeRips_of_vertices hu hv
            (hed_s u v (fun h ↦ h3_not_s (h ▸ hu)) (fun h ↦ h3_not_s (h ▸ hv))))⟩
      have hcluster_eq : ∀ a b : ClusterHierarchy (Fin 4) 2,
          a.scale = s → b.scale = s → a = b := by
        rintro ⟨sa, ca⟩ ⟨sb, cb⟩ rfl rfl
        congr 1
        exact @Subsingleton.elim _ hsub_s ca cb
      exact hne (hcluster_eq q₁ q₂ hq₁s hq₂s)
    · refine hnone ⟨ClusterHierarchy.mkVertex (Fin 4) 2 1 0 h01, ?_, ?_⟩
      · change (1 : ℝ≥0∞) < 2
        norm_num
      · rw [ClusterHierarchy.mkVertex_le_iff]
        exact ⟨by change (1 : ℝ≥0∞) ≤ 2; norm_num, PathComponent.mem_vertexSet_self _ 0 (hall2 0)⟩
  exact ⟨Fin 4, fin4StepMetric, inferInstance, p, hp_layer, hp_not_br⟩

end Witnesses

end PreAbstractSimplicialComplex

end PaperLib
