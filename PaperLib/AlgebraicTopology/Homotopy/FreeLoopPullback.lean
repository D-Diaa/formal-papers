module

public import PaperLib.AlgebraicTopology.Homotopy.FiberMonodromy
public import PaperLib.Topology.CompactOpen.MappingSpace.Group

import PaperLib.Topology.Circle.Bruschlinsky
import PaperLib.Topology.CompactOpen.MappingSpace.Basic

/-!
# Free-Loop Homotopy Pullbacks, Nullhomotopic Fiber Splittings, and Path-to-Loop Equivalences

This module develops mapping-space postcomposition functoriality (`PaperLib.postcomp_homotopic`,
`PaperLib.postcompHomotopyEquiv`, `PaperLib.freeLoopMap`, `PaperLib.constFreeLoop`), free-loop
homotopy pullbacks (`PaperLib.FreeLoopPullback`) and their contractible-base, contractible-codomain,
and homotopy-equivalence specializations, nullhomotopic mapping-path fiber splittings
(`PaperLib.mappingPathFiberNullhomotopicEquiv`), indexed path-to-loop equivalences
(`PaperLib.pathHomotopyEquivLoop`, `PaperLib.piPathHomotopyEquivLoop`) together with
contractibility corollaries (`PaperLib.instContractibleSpaceLoop`,
`PaperLib.instContractibleSpaceContinuousMap`, `PaperLib.instContractibleSpacePi`), and positive
and negative `[Nontrivial]` / sharpness witnesses on `Circle`.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.freeLoopMap`, `PaperLib.freeLoopMap_def`, `PaperLib.freeLoopMap_apply`,
  `PaperLib.freeLoopMap_id`, `PaperLib.freeLoopMap_comp`, `PaperLib.postcomp_homotopic`,
  `PaperLib.postcompHomotopyEquiv`, `PaperLib.postcompHomotopyEquiv_toFun`,
  `PaperLib.postcompHomotopyEquiv_invFun`, `PaperLib.postcompHomotopyEquiv_apply`,
  `PaperLib.postcompHomotopyEquiv_symm_apply`, `PaperLib.freeLoopMap_homotopic`,
  `PaperLib.freeLoopMapHomotopyEquiv`, `PaperLib.freeLoopMapHomotopyEquiv_toFun`,
  `PaperLib.freeLoopMapHomotopyEquiv_invFun`, `PaperLib.freeLoopMapHomotopyEquiv_apply`,
  `PaperLib.freeLoopMapHomotopyEquiv_symm_apply`, `PaperLib.constFreeLoop`,
  `PaperLib.constFreeLoop_def`, `PaperLib.constFreeLoop_apply`,
  `PaperLib.freeLoopMap_comp_constFreeLoop`.
* `PaperLib.instContractibleSpaceLoop`, `PaperLib.instContractibleSpaceContinuousMap`,
  `PaperLib.instContractibleSpacePi`.
* `PaperLib.HomotopyPullback.equivProdOfContractibleSpace`,
  `PaperLib.HomotopyPullback.equivProdOfContractibleSpace_toFun`,
  `PaperLib.HomotopyPullback.sndHomotopyEquivOfLeft`,
  `PaperLib.HomotopyPullback.sndHomotopyEquivOfLeft_toFun`,
  `PaperLib.FreeLoopPullback`, `PaperLib.freeLoopPullbackUniqueHomeomorph`,
  `PaperLib.freeLoopPullbackUniqueHomeomorph_def`,
  `PaperLib.freeLoopPullbackUniqueHomeomorph_apply_val`,
  `PaperLib.freeLoopPullbackUniqueHomeomorph_symm_fst`,
  `PaperLib.freeLoopPullbackUniqueHomeomorph_symm_path_apply`,
  `PaperLib.freeLoopPullbackCodomainUniqueHomeomorph`,
  `PaperLib.freeLoopPullbackCodomainUniqueHomeomorph_def`,
  `PaperLib.freeLoopPullbackCodomainUniqueHomeomorph_apply`,
  `PaperLib.freeLoopPullbackCodomainUniqueHomeomorph_symm_val`,
  `PaperLib.freeLoopPullbackEquivProdOfContractibleSpace`,
  `PaperLib.freeLoopPullbackEquivProdOfContractibleSpace_toFun`,
  `PaperLib.freeLoopPullbackEquivBaseOfHomotopyEquiv`,
  `PaperLib.freeLoopPullbackEquivBaseOfHomotopyEquiv_toFun`.
* `PaperLib.mappingPathFiberNullhomotopicEquiv`,
  `PaperLib.mappingPathFiberNullhomotopicEquiv_apply`,
  `PaperLib.mappingPathFiberNullhomotopicEquiv_symm_apply`,
  `PaperLib.fst_comp_mappingPathFiberNullhomotopicEquiv`.
* `PaperLib.pathSymmHomeomorph`, `PaperLib.pathSymmHomeomorph_def`,
  `PaperLib.pathSymmHomeomorph_apply`, `PaperLib.pathHomotopyEquivLoop`,
  `PaperLib.pathHomotopyEquivLoop_apply`, `PaperLib.piPathHomotopyEquivLoop`,
  `PaperLib.piPathHomotopyEquivLoop_apply`.
* `PaperLib.not_simplyConnectedSpace_circle`, `PaperLib.nontrivial_fundamentalGroup_circle`,
  `PaperLib.nontrivial_zerothHomotopy_freeLoopPullback_circleSq`,
  `PaperLib.nontrivial_zerothHomotopy_mappingPathFiber_circleConst`,
  `PaperLib.not_nullhomotopic_id_circle`,
  `PaperLib.isEmpty_homotopyEquiv_mappingPathFiber_circleId_prod_loop`.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61, Springer, 1978,
  DOI `10.1007/978-1-4612-6318-0`.
* M. Arkowitz, *Introduction to Homotopy Theory*, Universitext, Springer, 2011,
  DOI `10.1007/978-1-4419-7329-0`.
* J. P. May and K. Ponto, *More Concise Algebraic Topology*, University of Chicago Press, 2011,
  DOI `10.7208/chicago/9780226511795.001.0001`.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval
open scoped ContinuousMap

namespace PaperLib

universe u v w w'

/-! ### 0. Shared path-family and homotopy-equivalence helpers -/

section SharedHelpers

private def transAssocMap : C(I, I) :=
  ⟨fun t ↦ ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩,
    by fun_prop⟩

private theorem pathFam_trans_symm_trans_homotopicWith {P W : Type*} [TopologicalSpace P]
    [TopologicalSpace W] {a b c : P → W} (α : ∀ p, Path (a p) (b p)) (hα : Continuous ↿α)
    (γ : ∀ p, Path (a p) (c p)) (hγ : Continuous ↿γ) (ha : Continuous a) :
    ∃ K : C(I × P, C(I, W)),
      (∀ s p, K (s, p) 0 = a p) ∧ (∀ s p, K (s, p) 1 = c p) ∧
      (∀ p, K (0, p) = ((α p).trans ((α p).symm.trans (γ p))).toContinuousMap) ∧
      (∀ p, K (1, p) = (γ p).toContinuousMap) := by
  let q₁ : ∀ p, Path (a p) (c p) := fun p ↦ (α p).trans ((α p).symm.trans (γ p))
  let q₂ : ∀ p, Path (a p) (c p) := fun p ↦ ((α p).trans (α p).symm).trans (γ p)
  have hαs := Path.symm_continuous_family α hα
  have hq₁ := Path.trans_continuous_family α hα _ (Path.trans_continuous_family _ hαs γ hγ)
  have hq₃ : Continuous ↿fun p : P ↦ (Path.refl (a p)).trans (γ p) :=
    Path.trans_continuous_family (fun p ↦ Path.refl (a p)) (ha.comp continuous_fst) γ hγ
  let F₁ : C(P, C(I, W)) :=
    ⟨fun p ↦ (q₁ p).toContinuousMap, ContinuousMap.continuous_of_continuous_uncurry _ hq₁⟩
  let F₂ : C(P, C(I, W)) := ⟨fun p ↦ (q₂ p).toContinuousMap,
    ContinuousMap.continuous_of_continuous_uncurry _
      (Path.trans_continuous_family _ (Path.trans_continuous_family α hα _ hαs) γ hγ)⟩
  let F₃ : C(P, C(I, W)) := ⟨fun p ↦ ((Path.refl (a p)).trans (γ p)).toContinuousMap,
    ContinuousMap.continuous_of_continuous_uncurry _ hq₃⟩
  let F₄ : C(P, C(I, W)) :=
    ⟨fun p ↦ (γ p).toContinuousMap, ContinuousMap.continuous_of_continuous_uncurry _ hγ⟩
  have hcc : Continuous fun z : (I × P) × I ↦
      (z.1.2, Set.Icc.convexComb z.2 (transAssocMap z.2) z.1.1) :=
    (continuous_snd.comp continuous_fst).prodMk (Set.Icc.continuous_convexComb_prod.comp
      (continuous_snd.prodMk ((transAssocMap.continuous.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_fst))))
  let H₁ : F₁.Homotopy F₂ :=
    { toContinuousMap := ContinuousMap.curry ⟨fun z ↦ (↿q₁) (z.1.2,
        Set.Icc.convexComb z.2 (transAssocMap z.2) z.1.1), hq₁.comp hcc⟩
      map_zero_left p := ContinuousMap.ext fun t ↦ by
        change q₁ p (Set.Icc.convexComb t (transAssocMap t) 0) = q₁ p t
        rw [Set.Icc.convexComb_zero]
      map_one_left p := ContinuousMap.ext fun t ↦ by
        change q₁ p (Set.Icc.convexComb t (transAssocMap t) 1) = q₂ p t
        rw [Set.Icc.convexComb_one]
        exact congrArg (· t) (Path.Homotopy.trans_assoc_reparam (α p) (α p).symm (γ p)).symm }
  let midFam : ∀ sp : I × P, Path (a sp.2) (a sp.2) := fun sp ↦
    { toFun u := α sp.2 ⟨Path.Homotopy.reflTransSymmAux (sp.1, u),
        Path.Homotopy.reflTransSymmAux_mem_I _⟩
      continuous_toFun := (α sp.2).continuous.comp (by fun_prop)
      source' := by simp [Path.Homotopy.reflTransSymmAux]
      target' := by
        have h : (⟨Path.Homotopy.reflTransSymmAux (sp.1, 1),
            Path.Homotopy.reflTransSymmAux_mem_I _⟩ : I) = 0 :=
          Subtype.ext <| by norm_num [Path.Homotopy.reflTransSymmAux]
        rw [h]; exact (α sp.2).source }
  have hmid : Continuous ↿midFam := hα.comp <| (continuous_snd.comp continuous_fst).prodMk <|
    Continuous.subtype_mk (Path.Homotopy.continuous_reflTransSymmAux.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) _
  let H₂ : F₂.Homotopy F₃ :=
    { toFun sp := ((midFam (σ sp.1, sp.2)).trans (γ sp.2)).toContinuousMap
      continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _ <|
        (Path.trans_continuous_family (fun sp : I × P ↦ midFam (σ sp.1, sp.2))
          (hmid.comp (((unitInterval.continuous_symm.comp
            (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
          (fun sp : I × P ↦ γ sp.2)
          (hγ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      map_zero_left p := ContinuousMap.ext fun t ↦ by
        change ((midFam (σ 0, p)).trans (γ p)) t = q₂ p t
        rw [symm_zero, Path.trans_apply, Path.trans_apply]; split_ifs
        · exact (Path.Homotopy.reflTransSymm (α p)).apply_one _
        · rfl
      map_one_left p := ContinuousMap.ext fun t ↦ by
        change ((midFam (σ 1, p)).trans (γ p)) t = ((Path.refl (a p)).trans (γ p)) t
        rw [symm_one, Path.trans_apply, Path.trans_apply]; split_ifs
        · exact (Path.Homotopy.reflTransSymm (α p)).apply_zero _
        · rfl }
  let H₃ : F₃.Homotopy F₄ :=
    { toFun sp := (Path.delayReflLeft sp.1 (γ sp.2)).toContinuousMap
      continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _ <|
        Path.delayReflLeft_continuous_family (fun sp : I × P ↦ γ sp.2)
          (hγ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
          ContinuousMap.fst
      map_zero_left p := ContinuousMap.ext fun t ↦ congrArg (· t) (Path.delayReflLeft_zero (γ p))
      map_one_left p := ContinuousMap.ext fun t ↦ congrArg (· t) (Path.delayReflLeft_one (γ p)) }
  let H := H₁.trans (H₂.trans H₃)
  refine ⟨H.toContinuousMap, fun s p ↦ ?_, fun s p ↦ ?_, H.apply_zero, H.apply_one⟩
  · change H (s, p) 0 = a p; simp only [H, ContinuousMap.Homotopy.trans_apply]; split_ifs
    · change q₁ p (Set.Icc.convexComb 0 (transAssocMap 0) _) = a p
      rw [show transAssocMap 0 = 0 from Subtype.ext Path.Homotopy.transAssocReparamAux_zero,
        Set.Icc.convexComb_eq]; exact (q₁ p).source
    · exact ((midFam (_, p)).trans (γ p)).source
    · exact (Path.delayReflLeft _ (γ p)).source
  · change H (s, p) 1 = c p; simp only [H, ContinuousMap.Homotopy.trans_apply]; split_ifs
    · change q₁ p (Set.Icc.convexComb 1 (transAssocMap 1) _) = c p
      rw [show transAssocMap 1 = 1 from Subtype.ext Path.Homotopy.transAssocReparamAux_one,
        Set.Icc.convexComb_eq]; exact (q₁ p).target
    · exact ((midFam (_, p)).trans (γ p)).target
    · exact (Path.delayReflLeft _ (γ p)).target

private def zerothHomotopyEquivOfHomotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) : ZerothHomotopy X ≃ ZerothHomotopy Y where
  toFun := PaperLib.ZerothHomotopy.map e.toFun
  invFun := PaperLib.ZerothHomotopy.map e.invFun
  left_inv c := by
    simpa [PaperLib.ZerothHomotopy.map_comp, PaperLib.ZerothHomotopy.map_id] using
      congrFun (PaperLib.ContinuousMap.Homotopic.zerothHomotopy_map_eq e.left_inv) c
  right_inv c := by
    simpa [PaperLib.ZerothHomotopy.map_comp, PaperLib.ZerothHomotopy.map_id] using
      congrFun (PaperLib.ContinuousMap.Homotopic.zerothHomotopy_map_eq e.right_inv) c

end SharedHelpers

/-! ### 1. Free-loop functoriality and free-loop homotopy pullbacks -/

section FreeLoopFunctoriality

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Postcomposition map `C(Circle, X) → C(Circle, Y)` induced by `p : C(X, Y)`. -/
@[expose] def freeLoopMap (p : C(X, Y)) : C(C(Circle, X), C(Circle, Y)) :=
  ⟨p.comp, ContinuousMap.continuous_postcomp p⟩

/-- Explicit definitional unfolding of `freeLoopMap`. -/
theorem freeLoopMap_def (p : C(X, Y)) :
    freeLoopMap p = ⟨p.comp, ContinuousMap.continuous_postcomp p⟩ := rfl

/-- Evaluation of `freeLoopMap p` on a free loop `γ : C(Circle, X)`. -/
@[simp, grind =] theorem freeLoopMap_apply (p : C(X, Y)) (γ : C(Circle, X)) :
    freeLoopMap p γ = p.comp γ := rfl

/-- Functoriality on identities: `freeLoopMap (id X) = id C(Circle, X)`. -/
@[simp, grind =] theorem freeLoopMap_id :
    freeLoopMap (ContinuousMap.id X) = ContinuousMap.id C(Circle, X) := by ext; rfl

/-- Functoriality on compositions:
`freeLoopMap (q.comp p) = (freeLoopMap q).comp (freeLoopMap p)`. -/
theorem freeLoopMap_comp (q : C(Y, Z)) (p : C(X, Y)) :
    freeLoopMap (q.comp p) = (freeLoopMap q).comp (freeLoopMap p) := by ext; rfl

/-- Postcomposition preserves homotopies of continuous maps `C(B, X) → C(B, Y)` for any
topological space `B`. -/
theorem postcomp_homotopic (B : Type*) [TopologicalSpace B] {p₀ p₁ : C(X, Y)}
    (h : p₀.Homotopic p₁) :
    (⟨p₀.comp, ContinuousMap.continuous_postcomp p₀⟩ : C(C(B, X), C(B, Y))).Homotopic
      ⟨p₁.comp, ContinuousMap.continuous_postcomp p₁⟩ := by
  rw [← PaperLib.ContinuousMap.compLeftContinuousMap_def,
    ← PaperLib.ContinuousMap.compLeftContinuousMap_def]
  exact PaperLib.ContinuousMap.Homotopic.compLeftContinuousMap B h

/-- Induced homotopy equivalence `C(B, X) ≃ₕ C(B, Y)` from `e : X ≃ₕ Y` for any
topological space `B`. -/
@[expose] def postcompHomotopyEquiv (B : Type*) [TopologicalSpace B] (e : X ≃ₕ Y) :
    C(B, X) ≃ₕ C(B, Y) where
  toFun := ⟨e.toFun.comp, ContinuousMap.continuous_postcomp e.toFun⟩
  invFun := ⟨e.invFun.comp, ContinuousMap.continuous_postcomp e.invFun⟩
  left_inv := by
    have hcomp :
        (⟨e.invFun.comp, ContinuousMap.continuous_postcomp e.invFun⟩ :
            C(C(B, Y), C(B, X))).comp
          ⟨e.toFun.comp, ContinuousMap.continuous_postcomp e.toFun⟩ =
          ⟨(e.invFun.comp e.toFun).comp,
            ContinuousMap.continuous_postcomp (e.invFun.comp e.toFun)⟩ := by
      ext; rfl
    have hid :
        (⟨(ContinuousMap.id X).comp,
            ContinuousMap.continuous_postcomp (ContinuousMap.id X)⟩ :
            C(C(B, X), C(B, X))) = ContinuousMap.id C(B, X) := by
      ext; rfl
    rw [hcomp, ← hid]
    exact postcomp_homotopic B e.left_inv
  right_inv := by
    have hcomp :
        (⟨e.toFun.comp, ContinuousMap.continuous_postcomp e.toFun⟩ :
            C(C(B, X), C(B, Y))).comp
          ⟨e.invFun.comp, ContinuousMap.continuous_postcomp e.invFun⟩ =
          ⟨(e.toFun.comp e.invFun).comp,
            ContinuousMap.continuous_postcomp (e.toFun.comp e.invFun)⟩ := by
      ext; rfl
    have hid :
        (⟨(ContinuousMap.id Y).comp,
            ContinuousMap.continuous_postcomp (ContinuousMap.id Y)⟩ :
            C(C(B, Y), C(B, Y))) = ContinuousMap.id C(B, Y) := by
      ext; rfl
    rw [hcomp, ← hid]
    exact postcomp_homotopic B e.right_inv

/-- Forward map of `postcompHomotopyEquiv B e` is postcomposition with `e.toFun`. -/
@[simp, grind =] theorem postcompHomotopyEquiv_toFun (B : Type*) [TopologicalSpace B]
    (e : X ≃ₕ Y) :
    (postcompHomotopyEquiv B e).toFun =
      ⟨e.toFun.comp, ContinuousMap.continuous_postcomp e.toFun⟩ := rfl

/-- Inverse map of `postcompHomotopyEquiv B e` is postcomposition with `e.invFun`. -/
@[simp, grind =] theorem postcompHomotopyEquiv_invFun (B : Type*) [TopologicalSpace B]
    (e : X ≃ₕ Y) :
    (postcompHomotopyEquiv B e).invFun =
      ⟨e.invFun.comp, ContinuousMap.continuous_postcomp e.invFun⟩ := rfl

/-- Evaluation of `postcompHomotopyEquiv B e` at `f : C(B, X)`. -/
theorem postcompHomotopyEquiv_apply (B : Type*) [TopologicalSpace B] (e : X ≃ₕ Y) (f : C(B, X)) :
    postcompHomotopyEquiv B e f = e.toFun.comp f := rfl

/-- Evaluation of `(postcompHomotopyEquiv B e).symm` at `g : C(B, Y)`. -/
@[simp, grind =] theorem postcompHomotopyEquiv_symm_apply (B : Type*) [TopologicalSpace B]
    (e : X ≃ₕ Y) (g : C(B, Y)) :
    (postcompHomotopyEquiv B e).symm g = e.invFun.comp g := rfl

/-- Free-loop functoriality preserves homotopies of continuous maps. -/
theorem freeLoopMap_homotopic {p₀ p₁ : C(X, Y)} (h : p₀.Homotopic p₁) :
    (freeLoopMap p₀).Homotopic (freeLoopMap p₁) := postcomp_homotopic Circle h

/-- Induced homotopy equivalence `C(Circle, X) ≃ₕ C(Circle, Y)` from `e : X ≃ₕ Y`. -/
@[expose] def freeLoopMapHomotopyEquiv (e : X ≃ₕ Y) : C(Circle, X) ≃ₕ C(Circle, Y) :=
  postcompHomotopyEquiv Circle e

/-- Forward map of `freeLoopMapHomotopyEquiv e` is `freeLoopMap e.toFun`. -/
@[simp, grind =] theorem freeLoopMapHomotopyEquiv_toFun (e : X ≃ₕ Y) :
    (freeLoopMapHomotopyEquiv e).toFun = freeLoopMap e.toFun := rfl

/-- Inverse map of `freeLoopMapHomotopyEquiv e` is `freeLoopMap e.invFun`. -/
@[simp, grind =] theorem freeLoopMapHomotopyEquiv_invFun (e : X ≃ₕ Y) :
    (freeLoopMapHomotopyEquiv e).invFun = freeLoopMap e.invFun := rfl

/-- Evaluation of `freeLoopMapHomotopyEquiv e` at `γ : C(Circle, X)`. -/
theorem freeLoopMapHomotopyEquiv_apply (e : X ≃ₕ Y) (γ : C(Circle, X)) :
    freeLoopMapHomotopyEquiv e γ = e.toFun.comp γ := rfl

/-- Evaluation of `(freeLoopMapHomotopyEquiv e).symm` at `γ : C(Circle, Y)`. -/
@[simp, grind =] theorem freeLoopMapHomotopyEquiv_symm_apply (e : X ≃ₕ Y) (γ : C(Circle, Y)) :
    (freeLoopMapHomotopyEquiv e).symm γ = e.invFun.comp γ := rfl

variable (X) in
/-- Constant-loop embedding `X → C(Circle, X)` sending `x` to `ContinuousMap.const Circle x`. -/
@[expose] def constFreeLoop : C(X, C(Circle, X)) := ContinuousMap.const'

variable (X) in
/-- Explicit definitional unfolding of `constFreeLoop`. -/
theorem constFreeLoop_def : constFreeLoop X = ContinuousMap.const' := rfl

/-- Evaluation of `constFreeLoop X` at `x : X`. -/
@[simp, grind =] theorem constFreeLoop_apply (x : X) :
    constFreeLoop X x = ContinuousMap.const Circle x := rfl

/-- Naturality of `constFreeLoop` with respect to `freeLoopMap`. -/
theorem freeLoopMap_comp_constFreeLoop (p : C(X, Y)) :
    (freeLoopMap p).comp (constFreeLoop X) = (constFreeLoop Y).comp p := by ext; rfl

end FreeLoopFunctoriality

section ContractibilityCorollaries

/-- If `Θ` is contractible, then the based loop space `Ω Θ θ₀` is contractible. -/
scoped instance instContractibleSpaceLoop {Θ : Type*} [TopologicalSpace Θ] [ContractibleSpace Θ]
    (θ₀ : Θ) : ContractibleSpace (Ω Θ θ₀) := by
  obtain ⟨_, ⟨H⟩⟩ := id_nullhomotopic Θ
  let seg : ∀ s : I, Path θ₀ (H (s, θ₀)) := fun s ↦
    { toFun u := H (⟨(s : ℝ) * (u : ℝ), unitInterval.mul_mem s.2 u.2⟩, θ₀)
      continuous_toFun := H.continuous.comp (by fun_prop)
      source' := by simp [H.apply_zero], target' := by simp }
  let mid : ∀ (s : I) (ℓ : Ω Θ θ₀), Path (H (s, θ₀)) (H (s, θ₀)) := fun s ℓ ↦
    { toFun t := H (s, ℓ t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk ℓ.continuous)
      source' := by rw [ℓ.source], target' := by rw [ℓ.target] }
  have hseg : Continuous ↿seg :=
    H.continuous.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const)
  have hsegFam : Continuous ↿(fun q : I × Ω Θ θ₀ ↦ seg q.1) :=
    hseg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hmid : Continuous ↿(fun q : I × Ω Θ θ₀ ↦ mid q.1 q.2) := H.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk (Path.continuous_uncurry_iff.2 continuous_snd))
  have hKfam := Path.trans_continuous_family _
    (Path.trans_continuous_family (fun q : I × Ω Θ θ₀ ↦ seg q.1) hsegFam _ hmid) _
    (Path.symm_continuous_family (fun q : I × Ω Θ θ₀ ↦ seg q.1) hsegFam)
  let ℓ₁ : Ω Θ θ₀ := ((seg 1).trans (Path.refl (H (1, θ₀)))).trans (seg 1).symm
  let preWrap : C(Ω Θ θ₀, Ω Θ θ₀) :=
    ⟨fun ℓ ↦ (Path.refl θ₀).trans ℓ, continuous_const.path_trans continuous_id⟩
  let wrap : C(Ω Θ θ₀, Ω Θ θ₀) := ⟨fun ℓ ↦ ((Path.refl θ₀).trans ℓ).trans (Path.refl θ₀),
    (continuous_const.path_trans continuous_id).path_trans continuous_const⟩
  have h0a : (ContinuousMap.id (Ω Θ θ₀)).Homotopic preWrap :=
    ContinuousMap.Homotopic.symm ⟨{
      toFun q := Path.delayReflLeft q.1 q.2, continuous_toFun := Path.continuous_delayReflLeft
      map_zero_left ℓ := Path.delayReflLeft_zero ℓ
      map_one_left ℓ := Path.delayReflLeft_one ℓ }⟩
  have h0b : preWrap.Homotopic wrap :=
    ContinuousMap.Homotopic.symm ⟨{
      toFun q := Path.delayReflRight q.1 ((Path.refl θ₀).trans q.2)
      continuous_toFun := Path.continuous_delayReflRight.comp
        (continuous_fst.prodMk (continuous_const.path_trans continuous_snd))
      map_zero_left ℓ := Path.delayReflRight_zero ((Path.refl θ₀).trans ℓ)
      map_one_left ℓ := Path.delayReflRight_one ((Path.refl θ₀).trans ℓ) }⟩
  have h1 : wrap.Homotopic (ContinuousMap.const (Ω Θ θ₀) ℓ₁) := ⟨{
    toFun q := ((seg q.1).trans (mid q.1 q.2)).trans (seg q.1).symm
    continuous_toFun := Path.continuous_uncurry_iff.1 hKfam
    map_zero_left ℓ := Path.ext <| funext fun t ↦ by
      have hs0 : ∀ u, seg 0 u = θ₀ := fun u ↦ by
        change H (⟨(0 : ℝ) * (u : ℝ), _⟩, θ₀) = θ₀; simp [H.apply_zero]
      have hm0 : ∀ u, mid 0 ℓ u = ℓ u := fun u ↦ H.apply_zero (ℓ u)
      change (((seg 0).trans (mid 0 ℓ)).trans (seg 0).symm) t =
        (((Path.refl θ₀).trans ℓ).trans (Path.refl θ₀)) t
      simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply, Path.refl_apply, hs0, hm0]
    map_one_left ℓ := Path.ext <| funext fun t ↦ by
      have hm1 : ∀ u, mid 1 ℓ u = H (1, θ₀) := fun u ↦ by
        change H (1, ℓ u) = H (1, θ₀); rw [H.apply_one, H.apply_one]; rfl
      change (((seg 1).trans (mid 1 ℓ)).trans (seg 1).symm) t =
        (((seg 1).trans (Path.refl (H (1, θ₀)))).trans (seg 1).symm) t
      simp only [Path.trans_apply, hm1]; split_ifs <;> rfl }⟩
  exact (contractible_iff_id_nullhomotopic (Ω Θ θ₀)).2 ⟨ℓ₁, (h0a.trans h0b).trans h1⟩

/-- Mapping space `C(B, Φ)` into a contractible space is contractible for any topological
space `B` (in particular for `B = Circle`). -/
scoped instance instContractibleSpaceContinuousMap (B : Type*) [TopologicalSpace B]
    {Φ : Type*} [TopologicalSpace Φ] [ContractibleSpace Φ] : ContractibleSpace C(B, Φ) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Φ
  exact (postcompHomotopyEquiv B e).contractibleSpace

/-- Any indexed product `∀ i, X i` of contractible spaces is contractible. -/
scoped instance instContractibleSpacePi {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ContractibleSpace (X i)] :
    ContractibleSpace (∀ i, X i) :=
  (ContinuousMap.HomotopyEquiv.piCongrRight fun i ↦
    (ContractibleSpace.hequiv_unit (X i)).some).contractibleSpace

end ContractibilityCorollaries

section HomotopyPullbackSpecializations

namespace HomotopyPullback

open _root_.HomotopyPullback

variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type w'}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- When the codomain `Z` is contractible, `_root_.HomotopyPullback f g` is homotopy equivalent
to `X × Y` via `(fst f g).prodMk (snd f g)`. -/
def equivProdOfContractibleSpace [ContractibleSpace Z]
    (f : C(X, Z)) (g : C(Y, Z)) : _root_.HomotopyPullback f g ≃ₕ X × Y :=
  let hNull := id_nullhomotopic Z
  let z₀ := hNull.choose; let H := hNull.choose_spec.some
  let e₁ := congrHomotopyEquiv (H.compContinuousMap f) (H.compContinuousMap g)
  let e₂ : _root_.HomotopyPullback (ContinuousMap.const X z₀) (ContinuousMap.const Y z₀) ≃ₜ
      (X × Y) × Ω Z z₀ :=
    { toFun p := ((p.val.1, p.val.2.1), ⟨p.val.2.2, p.property.1, p.property.2⟩)
      invFun q := ⟨(q.1.1, q.1.2, q.2.toContinuousMap), q.2.source, q.2.target⟩
      left_inv _ := rfl, right_inv _ := rfl
      continuous_toFun := ((fst _ _).continuous.prodMk (snd _ _).continuous).prodMk
        (continuous_induced_rng.2 (path _ _).continuous)
      continuous_invFun := ((continuous_fst.fst).prodMk ((continuous_fst.snd).prodMk
        (continuous_induced_dom.comp continuous_snd))).subtype_mk _ }
  let e₃ : (X × Y) × Ω Z z₀ ≃ₕ X × Y :=
    ((ContinuousMap.HomotopyEquiv.refl (X × Y)).prodCongr
      (ContractibleSpace.hequiv_unit (Ω Z z₀)).some).trans
      (Homeomorph.prodUnique (X × Y) Unit).toHomotopyEquiv
  let eTotal := (e₁.trans e₂.toHomotopyEquiv).trans e₃
  { toFun := (fst f g).prodMk (snd f g), invFun := eTotal.invFun,
    left_inv := eTotal.left_inv, right_inv := eTotal.right_inv }

/-- Forward map of `PaperLib.HomotopyPullback.equivProdOfContractibleSpace f g` is
`(fst f g).prodMk (snd f g)`. -/
@[simp, grind =] theorem equivProdOfContractibleSpace_toFun [ContractibleSpace Z]
    (f : C(X, Z)) (g : C(Y, Z)) :
    (equivProdOfContractibleSpace f g).toFun = (fst f g).prodMk (snd f g) := by
  rw [equivProdOfContractibleSpace]

private def pullbackPostcomp {f : C(X, Z)} {g : C(Y, Z)} (k : C(Z, W)) :
    C(_root_.HomotopyPullback f g, _root_.HomotopyPullback (k.comp f) (k.comp g)) :=
  ⟨fun p ↦ ⟨(p.val.1, p.val.2.1, k.comp p.val.2.2),
      congrArg k p.property.1, congrArg k p.property.2⟩,
    ((fst f g).continuous.prodMk ((snd f g).continuous.prodMk
      ((ContinuousMap.continuous_postcomp k).comp (path f g).continuous))).subtype_mk _⟩

private theorem liftPathHomotopic {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {a : C(A, C)} {b : C(B, C)}
    (u : C(D, A)) (v : C(D, B)) {F₀ F₁ : (a.comp u).Homotopy (b.comp v)}
    (G : C((I × I) × D, C)) (hG0 : ∀ s d, G ((s, 0), d) = a (u d))
    (hG1 : ∀ s d, G ((s, 1), d) = b (v d)) (h0 : ∀ t d, G ((0, t), d) = F₀ (t, d))
    (h1 : ∀ t d, G ((1, t), d) = F₁ (t, d)) : (lift u v F₀).Homotopic (lift u v F₁) :=
  let gPath : C(I × D, C(I, C)) := ContinuousMap.curry
    ⟨fun q ↦ G ((q.1.1, q.2), q.1.2), G.continuous.comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))⟩
  ⟨{ toFun sd := ⟨(u sd.2, v sd.2, gPath sd), hG0 sd.1 sd.2, hG1 sd.1 sd.2⟩
     continuous_toFun := ((u.continuous.comp continuous_snd).prodMk
       ((v.continuous.comp continuous_snd).prodMk gPath.continuous)).subtype_mk _
     map_zero_left d := ext rfl rfl (ContinuousMap.ext fun t ↦ h0 t d)
     map_one_left d := ext rfl rfl (ContinuousMap.ext fun t ↦ h1 t d) }⟩

private theorem congrMap_comp_pullbackPostcomp_homotopic {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {f : C(X, Z)} {r : C(Z, X)}
    (H : (f.comp r).Homotopy (ContinuousMap.id Z)) (a : C(A, Z)) (b : C(B, Z)) :
    ((congrMap (H.compContinuousMap a) (H.compContinuousMap b)).comp
      ((pullbackPostcomp f).comp (pullbackPostcomp r))).Homotopic
      (ContinuousMap.id (_root_.HomotopyPullback a b)) := by
  let P := _root_.HomotopyPullback a b
  let toP : ∀ p : P, Path (a p.val.1) (b p.val.2.1) :=
    fun p ↦ ⟨p.val.2.2, p.property.1, p.property.2⟩
  have htoP : Continuous ↿toP := ((path a b).continuous.comp continuous_fst).eval continuous_snd
  have hmulL : Continuous fun z : (I × P) × I ↦
      (⟨(z.1.1 : ℝ) * (z.2 : ℝ), unitInterval.mul_mem z.1.1.2 z.2.2⟩ : I) :=
    Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)) _
  have hmulR : Continuous fun z : (I × P) × I ↦
      (⟨(z.1.1 : ℝ) * (σ z.2 : ℝ), unitInterval.mul_mem z.1.1.2 (σ z.2).2⟩ : I) :=
    Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_snd))) _
  let q₁ : ∀ sp : I × P, Path (a sp.2.val.1) (H (σ sp.1, a sp.2.val.1)) := fun sp ↦
    { toFun u := H (σ ⟨(sp.1 : ℝ) * (u : ℝ), unitInterval.mul_mem sp.1.2 u.2⟩, a sp.2.val.1)
      continuous_toFun := H.continuous.comp
        ((unitInterval.continuous_symm.comp (Continuous.subtype_mk
          (continuous_const.mul continuous_subtype_val) _)).prodMk continuous_const)
      source' := by simp, target' := by simp }
  let q₂ : ∀ sp : I × P, Path (H (σ sp.1, a sp.2.val.1)) (H (σ sp.1, b sp.2.val.2.1)) := fun sp ↦
    { toFun u := H (σ sp.1, sp.2.val.2.2 u)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk sp.2.val.2.2.continuous)
      source' := by simp [sp.2.property.1]
      target' := by simp [sp.2.property.2] }
  let q₃ : ∀ sp : I × P, Path (H (σ sp.1, b sp.2.val.2.1)) (b sp.2.val.2.1) := fun sp ↦
    { toFun u := H (σ ⟨(sp.1 : ℝ) * (σ u : ℝ), unitInterval.mul_mem sp.1.2 (σ u).2⟩, b sp.2.val.2.1)
      continuous_toFun := H.continuous.comp
        ((unitInterval.continuous_symm.comp (Continuous.subtype_mk
          (continuous_const.mul (continuous_subtype_val.comp unitInterval.continuous_symm))
            _)).prodMk continuous_const)
      source' := by simp, target' := by simp }
  have hq₁ : Continuous ↿q₁ := H.continuous.comp ((unitInterval.continuous_symm.comp hmulL).prodMk
    (a.continuous.comp ((fst a b).continuous.comp (continuous_snd.comp continuous_fst))))
  have hq₂ : Continuous ↿q₂ := H.continuous.comp
    ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
      (((path a b).continuous.comp (continuous_snd.comp continuous_fst)).eval continuous_snd))
  have hq₃ : Continuous ↿q₃ := H.continuous.comp ((unitInterval.continuous_symm.comp hmulR).prodMk
    (b.continuous.comp ((snd a b).continuous.comp (continuous_snd.comp continuous_fst))))
  obtain ⟨Q, hQdef, hQ⟩ :
      ∃ Q : ∀ sp : I × P, Path (a sp.2.val.1) (b sp.2.val.2.1),
        (∀ sp, Q sp = ((q₁ sp).trans (q₂ sp)).trans (q₃ sp)) ∧ Continuous ↿Q :=
    ⟨fun sp ↦ ((q₁ sp).trans (q₂ sp)).trans (q₃ sp), fun _ ↦ rfl,
      Path.trans_continuous_family _ (Path.trans_continuous_family _ hq₁ _ hq₂) _ hq₃⟩
  let F₀ : (a.comp (fst a b)).Homotopy (b.comp (snd a b)) :=
    { toFun tp := Q (1, tp.2) tp.1
      continuous_toFun :=
        hQ.comp (((continuous_const (y := (1 : I))).prodMk continuous_snd).prodMk continuous_fst)
      map_zero_left p := (Q (1, p)).source, map_one_left p := (Q (1, p)).target }
  obtain ⟨rFam, hrFamDef, hrFam⟩ :
      ∃ rFam : ∀ p : P, Path (a p.val.1) (b p.val.2.1),
        (∀ p, rFam p = (Path.refl _).trans (toP p)) ∧ Continuous ↿rFam :=
    ⟨fun p ↦ (Path.refl _).trans (toP p), fun _ ↦ rfl,
      Path.trans_continuous_family (fun p : P ↦ Path.refl (a p.val.1))
        ((a.comp (fst a b)).continuous.comp continuous_fst) toP htoP⟩
  obtain ⟨rb, hrbDef, hrb⟩ :
      ∃ rb : ∀ p : P, Path (a p.val.1) (b p.val.2.1),
        (∀ p, rb p = (rFam p).trans (Path.refl (b p.val.2.1))) ∧ Continuous ↿rb :=
    ⟨fun p ↦ (rFam p).trans (Path.refl (b p.val.2.1)), fun _ ↦ rfl,
      Path.trans_continuous_family rFam hrFam (fun p : P ↦ Path.refl (b p.val.2.1))
        ((b.comp (snd a b)).continuous.comp continuous_fst)⟩
  let F₁ : (a.comp (fst a b)).Homotopy (b.comp (snd a b)) :=
    { toFun tp := rb tp.2 tp.1
      continuous_toFun := hrb.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left p := (rb p).source, map_one_left p := (rb p).target }
  let F₂ : (a.comp (fst a b)).Homotopy (b.comp (snd a b)) :=
    { toFun tp := rFam tp.2 tp.1
      continuous_toFun := hrFam.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left p := (rFam p).source, map_one_left p := (rFam p).target }
  have hEq : (congrMap (H.compContinuousMap a) (H.compContinuousMap b)).comp
      ((pullbackPostcomp f).comp (pullbackPostcomp r)) = lift (fst a b) (snd a b) F₀ := by
    refine lift_unique
      (ContinuousMap.ext fun p ↦ by
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, fst_congrMap]; rfl)
      (ContinuousMap.ext fun p ↦ by
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, snd_congrMap]; rfl) fun t p ↦ ?_
    change (((H.compContinuousMap a).symm.compContinuousMap (fst _ _)).trans
      (commHomotopy _ _) |>.trans ((H.compContinuousMap b).compContinuousMap (snd _ _)))
      (t, pullbackPostcomp f (pullbackPostcomp r p)) = Q (1, p) t
    simp only [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.symm_apply,
      ContinuousMap.Homotopy.compContinuousMap_apply, commHomotopy_apply, hQdef, Path.trans_apply,
      q₁, q₂, q₃]
    split_ifs
    · exact congrArg (fun s : I ↦ H (s, a p.val.1)) (Subtype.ext (by simp))
    · change f (r _) = H (σ 1, _); rw [symm_one, H.apply_zero]; rfl
    · exact congrArg (fun s : I ↦ H (s, b p.val.2.1)) (Subtype.ext (by simp))
  have h01 : (lift (fst a b) (snd a b) F₀).Homotopic (lift (fst a b) (snd a b) F₁) :=
    liftPathHomotopic (fst a b) (snd a b)
      ⟨fun z ↦ Q (σ z.1.1, z.2) z.1.2, hQ.comp
        (((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
          continuous_snd).prodMk (continuous_snd.comp continuous_fst))⟩
      (fun s p ↦ (Q (σ s, p)).source) (fun s p ↦ (Q (σ s, p)).target)
      (fun t p ↦ by change Q (σ 0, p) t = _; rw [symm_zero]; rfl)
      (fun t p ↦ by
        change Q (σ 1, p) t = rb p t
        rw [symm_one, hQdef, hrbDef, hrFamDef]
        simp only [Path.trans_apply, q₁, q₂, q₃]; split_ifs <;> simp [toP])
  have h12 : (lift (fst a b) (snd a b) F₁).Homotopic (lift (fst a b) (snd a b) F₂) :=
    liftPathHomotopic (fst a b) (snd a b)
      ⟨fun z ↦ Path.delayReflRight z.1.1 (rFam z.2) z.1.2, hrFam.comp (continuous_snd.prodMk
        (unitInterval.continuous_qRight.comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_fst))))⟩
      (fun s p ↦ (Path.delayReflRight s _).source) (fun s p ↦ (Path.delayReflRight s _).target)
      (fun t p ↦ by
        change Path.delayReflRight 0 (rFam p) t = rb p t
        rw [Path.delayReflRight_zero, hrbDef])
      (fun t p ↦ by
        change Path.delayReflRight 1 (rFam p) t = rFam p t
        rw [Path.delayReflRight_one])
  have h23 : (lift (fst a b) (snd a b) F₂).Homotopic
      (lift (fst a b) (snd a b) (compCommHomotopy (ContinuousMap.id P))) :=
    liftPathHomotopic (fst a b) (snd a b)
      ⟨fun z ↦ Path.delayReflLeft z.1.1 (toP z.2) z.1.2,
        (Path.delayReflLeft_continuous_family (fun q : I × P ↦ toP q.2)
          (htoP.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
          ContinuousMap.fst).comp
          (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
            (continuous_snd.comp continuous_fst))⟩
      (fun s p ↦ (Path.delayReflLeft s _).source) (fun s p ↦ (Path.delayReflLeft s _).target)
      (fun t p ↦ by
        change Path.delayReflLeft 0 (toP p) t = rFam p t
        rw [Path.delayReflLeft_zero, hrFamDef])
      (fun t p ↦ by
        change Path.delayReflLeft 1 (toP p) t = toP p t
        rw [Path.delayReflLeft_one])
  rw [hEq, ← lift_fst_snd_compCommHomotopy (ContinuousMap.id P)]; exact h01.trans (h12.trans h23)

private def sndHomotopyEquivOfIdLeft (g : C(Y, Z)) :
    _root_.HomotopyPullback (ContinuousMap.id Z) g ≃ₕ Y where
  toFun := snd (ContinuousMap.id Z) g
  invFun := ⟨fun y ↦ ⟨(g y, y, ContinuousMap.const I (g y)), rfl, rfl⟩,
    (g.continuous.prodMk (continuous_id.prodMk
      (ContinuousMap.continuous_const'.comp g.continuous))).subtype_mk _⟩
  left_inv := ContinuousMap.Homotopic.symm ⟨{
    toFun sp := ⟨(sp.2.val.2.2 sp.1, sp.2.val.2.1,
      ⟨fun t ↦ sp.2.val.2.2 (Set.Icc.convexComb sp.1 1 t),
        sp.2.val.2.2.continuous.comp (by fun_prop)⟩),
      by simp, by simp [sp.2.property.2]⟩
    continuous_toFun := by
      refine ((((path (.id Z) g).continuous.comp continuous_snd).eval continuous_fst).prodMk
        (((snd (.id Z) g).continuous.comp continuous_snd).prodMk ?_)).subtype_mk _
      exact ContinuousMap.continuous_of_continuous_uncurry _ <|
        ((path (.id Z) g).continuous.comp (continuous_snd.comp continuous_fst)).eval
          (Set.Icc.continuous_convexComb_prod.comp ((continuous_fst.comp continuous_fst).prodMk
            (continuous_const.prodMk continuous_snd)))
    map_zero_left p := ext p.property.1 rfl (ContinuousMap.ext fun t ↦ by
      change p.val.2.2 (Set.Icc.convexComb 0 1 t) = p.val.2.2 t; rw [Set.Icc.convexComb_zero_one])
    map_one_left p := ext p.property.2 rfl (ContinuousMap.ext fun t ↦ by
      change p.val.2.2 (Set.Icc.convexComb 1 1 t) = g p.val.2.1
      rw [Set.Icc.convexComb_eq, p.property.2]) }⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- If `e : X ≃ₕ Z`, then `HomotopyPullback.snd e.toFun g` is a homotopy equivalence
`_root_.HomotopyPullback e.toFun g ≃ₕ Y`. -/
def sndHomotopyEquivOfLeft (e : X ≃ₕ Z) (g : C(Y, Z)) :
    _root_.HomotopyPullback e.toFun g ≃ₕ Y :=
  let f := e.toFun; let r := e.invFun; let HL := e.left_inv.some; let HR := e.right_inv.some
  let α : C(_root_.HomotopyPullback f g, _root_.HomotopyPullback (r.comp f) (r.comp g)) :=
    pullbackPostcomp r
  let β₁ : C(_root_.HomotopyPullback (r.comp f) (r.comp g),
      _root_.HomotopyPullback ((f.comp r).comp f) ((f.comp r).comp g)) := pullbackPostcomp f
  let CR := congrHomotopyEquiv (HR.compContinuousMap f) (HR.compContinuousMap g)
  let β := CR.toFun.comp β₁
  let γ₁ : C(_root_.HomotopyPullback ((f.comp r).comp f) ((f.comp r).comp g),
      _root_.HomotopyPullback ((r.comp f).comp (r.comp f)) ((r.comp f).comp (r.comp g))) :=
    pullbackPostcomp r
  let CL := congrHomotopyEquiv (HL.compContinuousMap (r.comp f)) (HL.compContinuousMap (r.comp g))
  let γ := (CL.toFun.comp γ₁).comp CR.invFun
  have hβα : (β.comp α).Homotopic (ContinuousMap.id _) :=
    congrMap_comp_pullbackPostcomp_homotopic HR f g
  have hγβ : (γ.comp β).Homotopic (ContinuousMap.id _) := by
    have hcr : ((CR.invFun.comp CR.toFun).comp β₁).Homotopic β₁ := by
      simpa only [ContinuousMap.id_comp] using CR.left_inv.comp (ContinuousMap.Homotopic.refl β₁)
    exact ((ContinuousMap.Homotopic.refl (CL.toFun.comp γ₁)).comp hcr).trans
      (congrMap_comp_pullbackPostcomp_homotopic HL (r.comp f) (r.comp g))
  have hαγ : α.Homotopic γ :=
    ((ContinuousMap.Homotopic.refl α).trans
      ((hγβ.comp (ContinuousMap.Homotopic.refl α)).symm)).trans
      ((ContinuousMap.Homotopic.refl γ).comp hβα)
  let eα : _root_.HomotopyPullback f g ≃ₕ _root_.HomotopyPullback (r.comp f) (r.comp g) :=
    { toFun := α, invFun := β, left_inv := hβα,
      right_inv := (hαγ.comp (ContinuousMap.Homotopic.refl β)).trans hγβ }
  let eComp :=
    (eα.trans (congrHomotopyEquiv HL (ContinuousMap.Homotopy.refl (r.comp g)))).trans
      (sndHomotopyEquivOfIdLeft (r.comp g))
  have hto : eComp.toFun = snd e.toFun g := by
    ext p : 1
    change snd (ContinuousMap.id X) (r.comp g)
      (congrHomotopyEquiv HL (ContinuousMap.Homotopy.refl (r.comp g)) (eα p)) = _
    rw [congrHomotopyEquiv_apply, snd_congrMap]; rfl
  { toFun := snd e.toFun g, invFun := eComp.invFun,
    left_inv := hto ▸ eComp.left_inv, right_inv := hto ▸ eComp.right_inv }

/-- The forward map of `PaperLib.HomotopyPullback.sndHomotopyEquivOfLeft e g` is
`snd e.toFun g`. -/
@[simp, grind =] theorem sndHomotopyEquivOfLeft_toFun (e : X ≃ₕ Z) (g : C(Y, Z)) :
    (sndHomotopyEquivOfLeft e g).toFun = snd e.toFun g := by
  rw [sndHomotopyEquivOfLeft]

end HomotopyPullback

end HomotopyPullbackSpecializations

section FreeLoopPullback

variable {Θ : Type u} {Φ : Type v} {Z : Type w}
  [TopologicalSpace Θ] [TopologicalSpace Φ] [TopologicalSpace Z]

/-- The **free-loop homotopy pullback** of `p : C(Θ, Φ)` and `f : C(Z, Φ)`, defined as the
homotopy pullback of `freeLoopMap p : C(C(Circle, Θ), C(Circle, Φ))` and
`(constFreeLoop Φ).comp f : C(Z, C(Circle, Φ))`. -/
abbrev FreeLoopPullback (p : C(Θ, Φ)) (f : C(Z, Φ)) : Type (max u v w) :=
  _root_.HomotopyPullback (freeLoopMap p) ((constFreeLoop Φ).comp f)

/-- **Contractible-base specialization (`[Unique U]`):** `FreeLoopPullback p f` is explicitly
homeomorphic to `C(Circle, TauCeti.MappingPathFiber p (f default))`. -/
def freeLoopPullbackUniqueHomeomorph {U : Type w'} [TopologicalSpace U] [Unique U]
    (p : C(Θ, Φ)) (f : C(U, Φ)) :
    FreeLoopPullback p f ≃ₜ C(Circle, TauCeti.MappingPathFiber p (f default)) where
  toFun q :=
    ⟨fun z ↦ ⟨(q.val.1 z, ((ContinuousMap.uncurry q.val.2.2).comp
        ContinuousMap.prodSwap).curry z),
      congrArg (fun g : C(Circle, Φ) ↦ g z) q.property.1,
      (congrArg (fun g : C(Circle, Φ) ↦ g z) q.property.2).trans
        (congrArg f (Unique.eq_default q.val.2.1))⟩,
      (q.val.1.continuous.prodMk (ContinuousMap.curry _).continuous).subtype_mk _⟩
  invFun α :=
    let α₁ : C(Circle, Θ) := ⟨fun z ↦ (α z).val.1, continuous_subtype_val.fst.comp α.continuous⟩
    let α₂ : C(Circle, C(I, Φ)) :=
      ⟨fun z ↦ (α z).val.2, continuous_subtype_val.snd.comp α.continuous⟩
    ⟨(α₁, default, ((ContinuousMap.uncurry α₂).comp ContinuousMap.prodSwap).curry),
      ContinuousMap.ext fun z ↦ (α z).property.1,
      ContinuousMap.ext fun z ↦ (α z).property.2⟩
  left_inv _ := _root_.HomotopyPullback.ext rfl (Subsingleton.elim _ _)
    (ContinuousMap.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl)
  right_inv _ :=
    ContinuousMap.ext fun _ ↦ Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ ↦ rfl))
  continuous_toFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine ((((_root_.HomotopyPullback.fst _ _).continuous.comp continuous_fst).eval
      continuous_snd).prodMk ?_).subtype_mk _
    exact (ContinuousMap.continuous_curry.comp ((ContinuousMap.continuous_precomp
      ContinuousMap.prodSwap).comp (ContinuousMap.continuous_uncurry.comp
        ((_root_.HomotopyPullback.path _ _).continuous.comp continuous_fst)))).eval continuous_snd
  continuous_invFun := by
    let α₁ : C(C(Circle, TauCeti.MappingPathFiber p (f default)) × Circle, Θ) :=
      ⟨fun p ↦ (p.1 p.2).val.1,
        continuous_subtype_val.fst.comp (continuous_fst.eval continuous_snd)⟩
    let α₂ : C(C(Circle, TauCeti.MappingPathFiber p (f default)) × Circle, C(I, Φ)) :=
      ⟨fun p ↦ (p.1 p.2).val.2,
        continuous_subtype_val.snd.comp (continuous_fst.eval continuous_snd)⟩
    have hc₂ : Continuous fun α : C(Circle, TauCeti.MappingPathFiber p (f default)) ↦
        ((ContinuousMap.uncurry (α₂.curry α)).comp ContinuousMap.prodSwap).curry :=
      ContinuousMap.continuous_curry.comp ((ContinuousMap.continuous_precomp
        ContinuousMap.prodSwap).comp (ContinuousMap.continuous_uncurry.comp α₂.curry.continuous))
    exact (α₁.curry.continuous.prodMk (continuous_const.prodMk hc₂)).subtype_mk _

/-- Definitional unfolding of `freeLoopPullbackUniqueHomeomorph`. -/
theorem freeLoopPullbackUniqueHomeomorph_def {U : Type w'} [TopologicalSpace U] [Unique U]
    (p : C(Θ, Φ)) (f : C(U, Φ)) (q : FreeLoopPullback p f) (z : Circle) :
    (freeLoopPullbackUniqueHomeomorph p f q z).val =
      (q.val.1 z, ((ContinuousMap.uncurry q.val.2.2).comp ContinuousMap.prodSwap).curry z) := by
  rw [freeLoopPullbackUniqueHomeomorph]; rfl

/-- Evaluation of `freeLoopPullbackUniqueHomeomorph p f q z`. -/
@[simp, grind =] theorem freeLoopPullbackUniqueHomeomorph_apply_val {U : Type w'}
    [TopologicalSpace U] [Unique U] (p : C(Θ, Φ)) (f : C(U, Φ))
    (q : FreeLoopPullback p f) (z : Circle) (t : I) :
    ((freeLoopPullbackUniqueHomeomorph p f q z).val.2) t = q.val.2.2 t z := by
  rw [freeLoopPullbackUniqueHomeomorph]; rfl

/-- First coordinate of `(freeLoopPullbackUniqueHomeomorph p f).symm α`. -/
@[simp, grind =] theorem freeLoopPullbackUniqueHomeomorph_symm_fst {U : Type w'}
    [TopologicalSpace U] [Unique U] (p : C(Θ, Φ)) (f : C(U, Φ))
    (α : C(Circle, TauCeti.MappingPathFiber p (f default))) :
    ((freeLoopPullbackUniqueHomeomorph p f).symm α).val.1 =
      (TauCeti.MappingPathFiber.proj p (f default)).comp α := by
  rw [freeLoopPullbackUniqueHomeomorph]; ext z
  rw [ContinuousMap.comp_apply, TauCeti.MappingPathFiber.proj_apply]; rfl

/-- Path evaluation of `(freeLoopPullbackUniqueHomeomorph p f).symm α`. -/
@[simp, grind =] theorem freeLoopPullbackUniqueHomeomorph_symm_path_apply {U : Type w'}
    [TopologicalSpace U] [Unique U] (p : C(Θ, Φ)) (f : C(U, Φ))
    (α : C(Circle, TauCeti.MappingPathFiber p (f default))) (t : I) (z : Circle) :
    ((freeLoopPullbackUniqueHomeomorph p f).symm α).val.2.2 t z = (α z).val.2 t := by
  rw [freeLoopPullbackUniqueHomeomorph]; rfl

/-- **Contractible-codomain homeomorphism (`[Unique U]`):** `FreeLoopPullback p f` is explicitly
homeomorphic to `C(Circle, Θ) × Z` whenever the codomain `U` is `Unique`. -/
@[expose] def freeLoopPullbackCodomainUniqueHomeomorph {U : Type w'} [TopologicalSpace U]
    [Unique U] (p : C(Θ, U)) (f : C(Z, U)) : FreeLoopPullback p f ≃ₜ C(Circle, Θ) × Z where
  toFun q := (q.val.1, q.val.2.1)
  invFun q := ⟨(q.1, q.2, ContinuousMap.const I (ContinuousMap.const Circle default)),
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  left_inv _ := _root_.HomotopyPullback.ext rfl rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  continuous_toFun :=
    (_root_.HomotopyPullback.fst _ _).continuous.prodMk
      (_root_.HomotopyPullback.snd _ _).continuous
  continuous_invFun := (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).subtype_mk _

/-- Definitional unfolding of `freeLoopPullbackCodomainUniqueHomeomorph`. -/
theorem freeLoopPullbackCodomainUniqueHomeomorph_def {U : Type w'} [TopologicalSpace U]
    [Unique U] (p : C(Θ, U)) (f : C(Z, U)) (q : FreeLoopPullback p f) :
    freeLoopPullbackCodomainUniqueHomeomorph p f q = (q.val.1, q.val.2.1) := rfl

/-- Forward evaluation of `freeLoopPullbackCodomainUniqueHomeomorph`. -/
@[simp, grind =] theorem freeLoopPullbackCodomainUniqueHomeomorph_apply {U : Type w'}
    [TopologicalSpace U] [Unique U] (p : C(Θ, U)) (f : C(Z, U)) (q : FreeLoopPullback p f) :
    freeLoopPullbackCodomainUniqueHomeomorph p f q = (q.val.1, q.val.2.1) := rfl

/-- Inverse evaluation of `freeLoopPullbackCodomainUniqueHomeomorph`. -/
@[simp, grind =] theorem freeLoopPullbackCodomainUniqueHomeomorph_symm_val {U : Type w'}
    [TopologicalSpace U] [Unique U] (p : C(Θ, U)) (f : C(Z, U)) (q : C(Circle, Θ) × Z) :
    ((freeLoopPullbackCodomainUniqueHomeomorph p f).symm q).val =
      (q.1, q.2, ContinuousMap.const I (ContinuousMap.const Circle default)) := rfl

/-- **Contractible-codomain homotopy equivalence:** when `ContractibleSpace Φ`,
`FreeLoopPullback p f ≃ₕ C(Circle, Θ) × Z`. -/
def freeLoopPullbackEquivProdOfContractibleSpace [ContractibleSpace Φ]
    (p : C(Θ, Φ)) (f : C(Z, Φ)) : FreeLoopPullback p f ≃ₕ C(Circle, Θ) × Z :=
  HomotopyPullback.equivProdOfContractibleSpace (freeLoopMap p) ((constFreeLoop Φ).comp f)

/-- Forward map of `freeLoopPullbackEquivProdOfContractibleSpace`. -/
@[simp, grind =] theorem freeLoopPullbackEquivProdOfContractibleSpace_toFun [ContractibleSpace Φ]
    (p : C(Θ, Φ)) (f : C(Z, Φ)) :
    (freeLoopPullbackEquivProdOfContractibleSpace p f).toFun =
      (_root_.HomotopyPullback.fst (freeLoopMap p) ((constFreeLoop Φ).comp f)).prodMk
        (_root_.HomotopyPullback.snd (freeLoopMap p) ((constFreeLoop Φ).comp f)) := by
  rw [freeLoopPullbackEquivProdOfContractibleSpace]; simp

/-- **Homotopy-equivalence specialization:** if `p : Θ ≃ₕ Φ`, then `_root_.HomotopyPullback.snd`
induces a homotopy equivalence `FreeLoopPullback p.toFun f ≃ₕ Z`. -/
def freeLoopPullbackEquivBaseOfHomotopyEquiv (p : Θ ≃ₕ Φ) (f : C(Z, Φ)) :
    FreeLoopPullback p.toFun f ≃ₕ Z :=
  HomotopyPullback.sndHomotopyEquivOfLeft (freeLoopMapHomotopyEquiv p) ((constFreeLoop Φ).comp f)

/-- Forward map of `freeLoopPullbackEquivBaseOfHomotopyEquiv` is `_root_.HomotopyPullback.snd`. -/
@[simp, grind =] theorem freeLoopPullbackEquivBaseOfHomotopyEquiv_toFun (p : Θ ≃ₕ Φ)
    (f : C(Z, Φ)) :
    (freeLoopPullbackEquivBaseOfHomotopyEquiv p f).toFun =
      _root_.HomotopyPullback.snd (freeLoopMap p.toFun) ((constFreeLoop Φ).comp f) := by
  rw [freeLoopPullbackEquivBaseOfHomotopyEquiv]; simp

end FreeLoopPullback

/-! ### 2. Homotopy pullback splitting for nullhomotopic maps -/

section NullhomotopicSplitting

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- **Nullhomotopic fiber splitting:** given `f : C(X, Z)`, `z₀ : Z`, and a nullhomotopy
`H : f.Homotopy (ContinuousMap.const X z₀)`, the mapping-path fiber `TauCeti.MappingPathFiber f z₀`
is homotopy equivalent to `X × Ω Z z₀` strictly over the source projection to `X`. -/
def mappingPathFiberNullhomotopicEquiv (f : C(X, Z)) (z₀ : Z)
    (H : f.Homotopy (ContinuousMap.const X z₀)) :
    TauCeti.MappingPathFiber f z₀ ≃ₕ X × Ω Z z₀ :=
  let HPath : ∀ x : X, Path (f x) z₀ := fun x ↦
    { toFun t := H (t, x)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.apply_zero x, target' := H.apply_one x }
  let hHPath : Continuous ↿HPath := H.continuous.comp (continuous_snd.prodMk continuous_fst)
  let fibPath : ∀ p : TauCeti.MappingPathFiber f z₀, Path (f p.val.1) z₀ :=
    fun p ↦ ⟨p.val.2, p.property.1, p.property.2⟩
  let hfibPath : Continuous ↿fibPath :=
    (continuous_subtype_val.snd.comp continuous_fst).eval continuous_snd
  let toF : C(TauCeti.MappingPathFiber f z₀, X × Ω Z z₀) :=
    ⟨fun p ↦ (p.val.1, (HPath p.val.1).symm.trans (fibPath p)),
      continuous_subtype_val.fst.prodMk (continuous_induced_rng.2 <|
        ContinuousMap.continuous_of_continuous_uncurry _ <| Path.trans_continuous_family _
          (Path.symm_continuous_family
            (fun p : TauCeti.MappingPathFiber f z₀ ↦ HPath p.val.1)
            (hHPath.comp ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)))
          fibPath hfibPath)⟩
  let invF : C(X × Ω Z z₀, TauCeti.MappingPathFiber f z₀) :=
    ⟨fun q ↦ ⟨(q.1, ((HPath q.1).trans q.2).toContinuousMap),
        ((HPath q.1).trans q.2).source, ((HPath q.1).trans q.2).target⟩,
      (continuous_fst.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ <|
        Path.trans_continuous_family (fun q : X × Ω Z z₀ ↦ HPath q.1)
          (hHPath.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
          (fun q : X × Ω Z z₀ ↦ q.2) (Path.continuous_uncurry_iff.2 continuous_snd))).subtype_mk _⟩
  have hleft : (invF.comp toF).Homotopic (ContinuousMap.id _) := by
    obtain ⟨K, hK0, hK1, hKz, hKo⟩ := pathFam_trans_symm_trans_homotopicWith
      (fun p : TauCeti.MappingPathFiber f z₀ ↦ HPath p.val.1)
      (hHPath.comp ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd))
      fibPath hfibPath (f.continuous.comp continuous_subtype_val.fst)
    exact ⟨{
      toFun sp := ⟨(sp.2.val.1, K sp), hK0 sp.1 sp.2, hK1 sp.1 sp.2⟩
      continuous_toFun :=
        ((continuous_subtype_val.fst.comp continuous_snd).prodMk K.continuous).subtype_mk _
      map_zero_left p := Subtype.ext (Prod.ext rfl (hKz p))
      map_one_left p := Subtype.ext (Prod.ext rfl (hKo p)) }⟩
  have hright : (toF.comp invF).Homotopic (ContinuousMap.id _) := by
    obtain ⟨K, hK0, hK1, hKz, hKo⟩ := pathFam_trans_symm_trans_homotopicWith
      (fun q : X × Ω Z z₀ ↦ (HPath q.1).symm)
      (Path.symm_continuous_family (fun q : X × Ω Z z₀ ↦ HPath q.1)
        (hHPath.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
      (fun q ↦ q.2) (Path.continuous_uncurry_iff.2 continuous_snd) continuous_const
    exact ⟨{
      toFun sp := (sp.2.1, ⟨K sp, hK0 sp.1 sp.2, hK1 sp.1 sp.2⟩)
      continuous_toFun :=
        (continuous_fst.comp continuous_snd).prodMk (continuous_induced_rng.2 K.continuous)
      map_zero_left q := Prod.ext rfl (Path.ext <| funext fun t ↦ by
        change K (0, q) t = (((HPath q.1).symm).trans ((HPath q.1).trans q.2)) t
        rw [hKz q, Path.symm_symm]; rfl)
      map_one_left q := Prod.ext rfl (Path.ext <| funext fun t ↦ congrArg (· t) (hKo q)) }⟩
  { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright }

/-- Explicit evaluation of `mappingPathFiberNullhomotopicEquiv`. -/
@[simp, grind =] theorem mappingPathFiberNullhomotopicEquiv_apply (f : C(X, Z)) (z₀ : Z)
    (H : f.Homotopy (ContinuousMap.const X z₀)) (p : TauCeti.MappingPathFiber f z₀) :
    mappingPathFiberNullhomotopicEquiv f z₀ H p =
      (p.val.1,
        (Path.mk ⟨fun t ↦ H (t, p.val.1),
            H.continuous.comp (continuous_id.prodMk continuous_const)⟩
          (H.apply_zero p.val.1) (H.apply_one p.val.1) : Path (f p.val.1) z₀).symm.trans
          ⟨p.val.2, p.property.1, p.property.2⟩) := by
  rw [mappingPathFiberNullhomotopicEquiv]; rfl

/-- Explicit inverse evaluation of `mappingPathFiberNullhomotopicEquiv`. -/
@[simp, grind =] theorem mappingPathFiberNullhomotopicEquiv_symm_apply (f : C(X, Z)) (z₀ : Z)
    (H : f.Homotopy (ContinuousMap.const X z₀)) (q : X × Ω Z z₀) :
    ((mappingPathFiberNullhomotopicEquiv f z₀ H).symm q).val =
      (q.1,
        ((Path.mk ⟨fun t ↦ H (t, q.1),
            H.continuous.comp (continuous_id.prodMk continuous_const)⟩
          (H.apply_zero q.1) (H.apply_one q.1) :
          Path (f q.1) z₀).trans q.2).toContinuousMap) := by
  rw [mappingPathFiberNullhomotopicEquiv]; rfl

/-- The forward map of `mappingPathFiberNullhomotopicEquiv` lies strictly over
`TauCeti.MappingPathFiber.proj f z₀`. -/
@[simp, grind =] theorem fst_comp_mappingPathFiberNullhomotopicEquiv (f : C(X, Z)) (z₀ : Z)
    (H : f.Homotopy (ContinuousMap.const X z₀)) :
    Prod.fst ∘ (mappingPathFiberNullhomotopicEquiv f z₀ H).toFun =
      TauCeti.MappingPathFiber.proj f z₀ := by
  ext p
  rw [Function.comp_apply, TauCeti.MappingPathFiber.proj_apply,
    show (mappingPathFiberNullhomotopicEquiv f z₀ H).toFun p =
      mappingPathFiberNullhomotopicEquiv f z₀ H p from rfl,
    mappingPathFiberNullhomotopicEquiv_apply]

end NullhomotopicSplitting

/-! ### 3. Path-space product equivalence to iterated loop spaces -/

section PiPathEquivLoop

variable {Θ : Type*} [TopologicalSpace Θ] {θ₀ : Θ} {ι : Type*}

/-- Path-reversal homeomorphism `Path x y ≃ₜ Path y x`. -/
@[expose] def pathSymmHomeomorph (x y : Θ) : Path x y ≃ₜ Path y x where
  toFun := Path.symm
  invFun := Path.symm
  left_inv := Path.symm_symm
  right_inv := Path.symm_symm
  continuous_toFun := Path.continuous_symm
  continuous_invFun := Path.continuous_symm

/-- Definitional unfolding of `pathSymmHomeomorph`. -/
theorem pathSymmHomeomorph_def (x y : Θ) :
    (pathSymmHomeomorph x y : Path x y → Path y x) = Path.symm := rfl

/-- Evaluation of `pathSymmHomeomorph`. -/
@[simp, grind =] theorem pathSymmHomeomorph_apply (x y : Θ) (γ : Path x y) :
    pathSymmHomeomorph x y γ = γ.symm := rfl

/-- Homotopy equivalence `Path a b ≃ₕ Ω Θ θ₀` induced by reference paths `α : Path θ₀ a` and
`β : Path θ₀ b`, sending `γ ↦ (α ⬝ γ) ⬝ β⁻¹`. -/
@[expose] def pathHomotopyEquivLoop {a b : Θ} (α : Path θ₀ a) (β : Path θ₀ b) :
    Path a b ≃ₕ Ω Θ θ₀ :=
  ((Path.prependHomotopyEquiv α b).trans (pathSymmHomeomorph θ₀ b).toHomotopyEquiv).trans
    ((Path.prependHomotopyEquiv β θ₀).trans (pathSymmHomeomorph θ₀ θ₀).toHomotopyEquiv)

/-- Forward evaluation of `pathHomotopyEquivLoop`. -/
@[simp, grind =] theorem pathHomotopyEquivLoop_apply {a b : Θ} (α : Path θ₀ a) (β : Path θ₀ b)
    (γ : Path a b) : pathHomotopyEquivLoop α β γ = (β.trans (α.trans γ).symm).symm := by
  change (Path.prependHomotopyEquiv β θ₀ ((Path.prependHomotopyEquiv α b γ).symm)).symm = _
  rw [Path.prependHomotopyEquiv_apply, Path.prependHomotopyEquiv_apply]

/-- Indexed product homotopy equivalence `(∀ r : ι, Path (a r) (b r)) ≃ₕ (ι → Ω Θ θ₀)`
induced by reference paths `α : ∀ r, Path θ₀ (a r)` and `β : ∀ r, Path θ₀ (b r)`. -/
@[expose] def piPathHomotopyEquivLoop {a b : ι → Θ}
    (α : ∀ r : ι, Path θ₀ (a r)) (β : ∀ r : ι, Path θ₀ (b r)) :
    (∀ r : ι, Path (a r) (b r)) ≃ₕ (ι → Ω Θ θ₀) :=
  ContinuousMap.HomotopyEquiv.piCongrRight fun r ↦ pathHomotopyEquivLoop (α r) (β r)

/-- Forward evaluation of `piPathHomotopyEquivLoop`. -/
@[simp, grind =] theorem piPathHomotopyEquivLoop_apply {a b : ι → Θ}
    (α : ∀ r : ι, Path θ₀ (a r)) (β : ∀ r : ι, Path θ₀ (b r))
    (γ : ∀ r : ι, Path (a r) (b r)) (r : ι) :
    piPathHomotopyEquivLoop α β γ r = (β r |>.trans ((α r).trans (γ r)).symm).symm :=
  pathHomotopyEquivLoop_apply (α r) (β r) (γ r)

end PiPathEquivLoop

/-! ### 4. Concrete `[Nontrivial]` positive and negative witnesses on `Circle` -/

section CircleWitnesses

open TauCeti

/-- `Circle` is not simply connected, witnessed by the absence of a continuous real phase lift
for `ContinuousMap.id Circle`. -/
theorem not_simplyConnectedSpace_circle : ¬ SimplyConnectedSpace Circle := by
  intro _
  have : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  exact _root_.ContinuousMap.not_hasPhaseLift_id_circle
    (_root_.ContinuousMap.hasPhaseLift_of_simplyConnectedSpace (ContinuousMap.id Circle))

/-- The fundamental group `FundamentalGroup Circle x₀` is nontrivial at every basepoint `x₀`. -/
theorem nontrivial_fundamentalGroup_circle (x₀ : Circle) :
    Nontrivial (FundamentalGroup Circle x₀) := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply not_simplyConnectedSpace_circle
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, fun x y ↦ ⟨fun p q ↦ ?_⟩⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ x
  obtain ⟨δ⟩ := PathConnectedSpace.joined y x₀
  let α : _root_.Path.Homotopic.Quotient x₀ x := _root_.Path.Homotopic.Quotient.mk γ
  let β : _root_.Path.Homotopic.Quotient y x₀ := _root_.Path.Homotopic.Quotient.mk δ
  have hloop : (α.trans p).trans β = (α.trans q).trans β := by
    change FundamentalGroup.toPath (FundamentalGroup.fromPath ((α.trans p).trans β)) =
      FundamentalGroup.toPath (FundamentalGroup.fromPath ((α.trans q).trans β))
    exact congrArg FundamentalGroup.toPath (Subsingleton.elim _ _)
  have cancel (r : _root_.Path.Homotopic.Quotient x y) :
      r = (α.symm.trans ((α.trans r).trans β)).trans β.symm := by
    rw [← _root_.Path.Homotopic.Quotient.trans_assoc,
      ← _root_.Path.Homotopic.Quotient.trans_assoc,
      _root_.Path.Homotopic.Quotient.symm_trans, _root_.Path.Homotopic.Quotient.refl_trans,
      _root_.Path.Homotopic.Quotient.trans_assoc, _root_.Path.Homotopic.Quotient.trans_symm,
      _root_.Path.Homotopic.Quotient.trans_refl]
  rw [cancel p, cancel q, hloop]

/-- **Positive free-loop witness on `Circle`:** `FreeLoopPullback circleSqMap (.const PUnit 1)`
has nontrivial `ZerothHomotopy`, witnessed by two constant loops in distinct path components of
`MappingPathFiber circleSqMap 1`. -/
scoped instance nontrivial_zerothHomotopy_freeLoopPullback_circleSq :
    Nontrivial (ZerothHomotopy (FreeLoopPullback circleSqMap
      (ContinuousMap.const PUnit.{1} (1 : Circle)))) := by
  let e := freeLoopPullbackUniqueHomeomorph.{0, 0, 0} circleSqMap
    (ContinuousMap.const PUnit.{1} (1 : Circle))
  have hne : ZerothHomotopy.mk (MappingPathFiber.basepoint circleSqMap circleSqMap_one) ≠
      ZerothHomotopy.mk circleSqFiberAntipode := by
    intro h
    have h' := congrArg (PointedHomotopySet.boolEquivZerothHomotopy
      (MappingPathFiber circleSqMap 1)
      (MappingPathFiber.basepoint circleSqMap circleSqMap_one)).symm h
    rw [← PointedHomotopySet.boolEquivZerothHomotopy_const, Equiv.symm_apply_apply,
      PointedHomotopySet.boolEquivZerothHomotopy_symm_mk] at h'
    exact circleSqFiberAntipode_mk_ne_const h'.symm
  have hneLoop : ZerothHomotopy.mk
        (ContinuousMap.const Circle (MappingPathFiber.basepoint circleSqMap circleSqMap_one)) ≠
      ZerothHomotopy.mk (ContinuousMap.const Circle circleSqFiberAntipode) := by
    intro h
    have hEval := congrArg (PaperLib.ZerothHomotopy.map (mappingSpaceEval (1 : Circle))) h
    rw [PaperLib.ZerothHomotopy.map_mk, PaperLib.ZerothHomotopy.map_mk, mappingSpaceEval_apply,
      mappingSpaceEval_apply, ContinuousMap.const_apply, ContinuousMap.const_apply] at hEval
    exact hne hEval
  exact @Equiv.nontrivial _ _ e.zerothHomotopyCongr ⟨⟨_, _, hneLoop⟩⟩

private lemma nontrivial_zerothHomotopy_circle_prod_loop :
    Nontrivial (ZerothHomotopy (Circle × Ω Circle (1 : Circle))) := by
  have hntLoop : Nontrivial (ZerothHomotopy (Ω Circle (1 : Circle))) :=
    @Equiv.nontrivial _ _
      (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup (X := Circle) (x := 1))
      (nontrivial_fundamentalGroup_circle 1)
  obtain ⟨x, y, hxy⟩ := hntLoop
  exact @Equiv.nontrivial _ _ (PaperLib.ZerothHomotopy.prodEquiv Circle (Ω Circle (1 : Circle)))
    ⟨⟨(ZerothHomotopy.mk 1, x), (ZerothHomotopy.mk 1, y),
      fun h ↦ hxy (congrArg Prod.snd h)⟩⟩

/-- **Positive nullhomotopic splitting witness on `Circle`:** for `f = const Circle 1`,
`MappingPathFiber f 1 ≃ₕ Circle × Ω Circle 1` has nontrivial `π₀`. -/
scoped instance nontrivial_zerothHomotopy_mappingPathFiber_circleConst :
    Nontrivial (ZerothHomotopy (MappingPathFiber
      (ContinuousMap.const Circle (1 : Circle)) (1 : Circle))) := by
  let e := mappingPathFiberNullhomotopicEquiv (ContinuousMap.const Circle (1 : Circle))
    (1 : Circle) (ContinuousMap.Homotopy.refl _)
  exact @Equiv.nontrivial _ _ (zerothHomotopyEquivOfHomotopyEquiv e)
    nontrivial_zerothHomotopy_circle_prod_loop

/-- **Negative nullhomotopic witness:** `ContinuousMap.id Circle` is not nullhomotopic. -/
theorem not_nullhomotopic_id_circle : ¬ (ContinuousMap.id Circle).Nullhomotopic :=
  _root_.ContinuousMap.not_nullhomotopic_id_circle

/-- **Sharpness witness for nullhomotopic splitting:** `MappingPathFiber (.id Circle) 1` is
contractible (hence has subsingleton `π₀`), whereas `Circle × Ω Circle 1` has nontrivial `π₀`, so no
homotopy equivalence `MappingPathFiber (.id Circle) 1 ≃ₕ Circle × Ω Circle 1` exists. -/
theorem isEmpty_homotopyEquiv_mappingPathFiber_circleId_prod_loop :
    IsEmpty (MappingPathFiber (ContinuousMap.id Circle) (1 : Circle) ≃ₕ
      Circle × Ω Circle (1 : Circle)) := by
  refine ⟨fun e ↦ ?_⟩
  have hntFiber : Nontrivial (ZerothHomotopy (MappingPathFiber (ContinuousMap.id Circle) 1)) :=
    @Equiv.nontrivial _ _ (zerothHomotopyEquivOfHomotopyEquiv e)
      nontrivial_zerothHomotopy_circle_prod_loop
  have hsub : Subsingleton (ZerothHomotopy (MappingPathFiber (ContinuousMap.id Circle) 1)) :=
    (pathConnectedSpace_iff_zerothHomotopy.1 inferInstance).2
  obtain ⟨a, b, hab⟩ := hntFiber
  exact hab (hsub.elim a b)

end CircleWitnesses

end PaperLib

end
