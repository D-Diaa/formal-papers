/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Paracomplex.Manifold
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.VectorField.Prod

import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Product Affine Connections, Shirokov Christoffel Realization, and Flatness

Product affine connections `PaperLib.CovariantDerivative.prod`, Shirokov's Christoffel symbol
realization `PaperLib.CovariantDerivative.christoffelSymbol_prod_eq_shirokovChristoffel` in the
split-complex idempotent basis, smoothness
(`PaperLib.CovariantDerivative.instContMDiffCovariantDerivativeProd`), and preservation of
torsion-freeness and flatness under products (`isTorsionFree_prod_iff`,
`curvatureOperator_prod_prodVectorField`, `tangentSpaceProdEquiv_curvatureTensor_prod`,
`isFlat_prod_iff`).

## Main declarations

* `PaperLib.CovariantDerivative.prod`, `PaperLib.CovariantDerivative.prod_apply`,
  `PaperLib.CovariantDerivative.prod_prodVectorField_apply`,
  `PaperLib.CovariantDerivative.christoffelMap_prod`,
  `PaperLib.CovariantDerivative.christoffelSymbol_prod_eq_shirokovChristoffel`,
  `PaperLib.CovariantDerivative.isTorsionFree_prod`,
  `PaperLib.CovariantDerivative.isTorsionFree_prod_iff`,
  `PaperLib.CovariantDerivative.instContMDiffCovariantDerivativeProd`,
  `PaperLib.CovariantDerivative.IsFlat`,
  `PaperLib.CovariantDerivative.curvatureOperator_prod_prodVectorField`,
  `PaperLib.CovariantDerivative.tangentSpaceProdEquiv_curvatureTensor_prod`,
  `PaperLib.CovariantDerivative.isFlat_prod_iff`.

## References

* V. Cruceanu, P. Fortuny, and P. M. Gadea, *A Survey on Paracomplex Geometry*, Rocky Mountain J.
  Math. **26** (1996), no. 1, 83–115, DOI: `10.1216/rmjm/1181072105`.
* D. V. Alekseevsky, C. Medori, and A. Tomassini, *Homogeneous para-Kähler Einstein manifolds*,
  Russian Math. Surveys **64** (2009), no. 1, 1–43, DOI: `10.1070/rm2009v064n01abeh004591`.
* K. L. Duggal and A. Bejancu, *Lightlike Submanifolds of Semi-Riemannian Manifolds and
  Applications*, Springer, 1996, DOI: `10.1007/978-94-017-2089-2`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, New York, 2012,
  DOI: `10.1007/978-1-4419-9982-5`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PaperLib Set
  TensorProduct VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

/-! ### Product Affine Connections, Shirokov Realization, and Flatness -/

namespace PaperLib.CovariantDerivative

section ProdConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]

omit [IsManifold I 2 M] [IsManifold J 2 N] in
private lemma trivializationAt_prod_apply_snd
    [IsManifold I 1 M] [IsManifold J 1 N]
    {p q : M × N} (hq : q ∈ (extChartAt (I.prod J) p).source)
    (v : TangentSpace (I.prod J) q) :
    (trivializationAt (E × F) (TangentSpace (I.prod J)) p ⟨q, v⟩).2 =
      ((trivializationAt E (TangentSpace I) p.1
          ⟨q.1, (TauCeti.Manifold.tangentSpaceProdEquiv q v).1⟩).2,
        (trivializationAt F (TangentSpace J) p.2
          ⟨q.2, (TauCeti.Manifold.tangentSpaceProdEquiv q v).2⟩).2) := by
  have hq' : q ∈ (extChartAt (I.prod J) q).source ∩ (extChartAt (I.prod J) p).source :=
    ⟨mem_extChartAt_source q, hq⟩
  rw [TangentBundle.trivializationAt_apply_tangentCoordChange,
    TangentBundle.trivializationAt_apply_tangentCoordChange,
    TangentBundle.trivializationAt_apply_tangentCoordChange,
    TauCeti.Manifold.tangentCoordChange_prod hq']
  simp only [TauCeti.Manifold.tangentSpaceProdEquiv_apply]; rfl

private lemma trivializationAt_prod_snd_eventuallyEq
    {σ : Π p : M × N, TangentSpace (I.prod J) p} (p : M × N) :
    ∀ᶠ q in 𝓝 p,
      (trivializationAt (E × F) (TangentSpace (I.prod J)) p ⟨q, σ q⟩).2 =
        ((trivializationAt E (TangentSpace I) p.1
            ⟨q.1, (TauCeti.Manifold.tangentSpaceProdEquiv q (σ q)).1⟩).2,
          (trivializationAt F (TangentSpace J) p.2
            ⟨q.2, (TauCeti.Manifold.tangentSpaceProdEquiv q (σ q)).2⟩).2) := by
  filter_upwards [(isOpen_extChartAt_source (I := I.prod J) (x := p)).mem_nhds
    (mem_extChartAt_source p)] with q hq
  exact trivializationAt_prod_apply_snd hq (σ q)

private lemma mdifferentiableAt_slice_fst
    {σ : Π p : M × N, TangentSpace (I.prod J) p} {p : M × N} (hσ : MDiffAt (T% σ) p) :
    MDiffAt (T% (fun x : M ↦
      ((TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (σ (x, p.2))).1))) p.1 := by
  let e₁ := trivializationAt E (TangentSpace I) p.1
  let eProd := trivializationAt (E × F) (TangentSpace (I.prod J)) p
  have hp₁ : p.1 ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.1
  have hprod := ((eProd.mdifferentiableAt_section_iff (I.prod J) σ
    (FiberBundle.mem_baseSet_trivializationAt _ _ p)).mp hσ).comp p.1
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  dsimp only [eProd, Function.comp_def, id_eq] at hprod
  exact (e₁.mdifferentiableAt_section_iff I _ hp₁).mpr
    (((ContinuousLinearMap.fst ℝ E F).mdifferentiableAt.comp p.1 hprod
    ).congr_of_eventuallyEq (((continuous_id.prodMk continuous_const).continuousAt.eventually
      (trivializationAt_prod_snd_eventuallyEq (σ := σ) p)).mono fun x hx ↦ by
        exact (congrArg Prod.fst hx).symm))

private lemma mdifferentiableAt_slice_snd
    {σ : Π p : M × N, TangentSpace (I.prod J) p} {p : M × N} (hσ : MDiffAt (T% σ) p) :
    MDiffAt (T% (fun y : N ↦
      ((TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (σ (p.1, y))).2))) p.2 := by
  let e₂ := trivializationAt F (TangentSpace J) p.2
  let eProd := trivializationAt (E × F) (TangentSpace (I.prod J)) p
  have hp₂ : p.2 ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) p.2
  have hprod := ((eProd.mdifferentiableAt_section_iff (I.prod J) σ
    (FiberBundle.mem_baseSet_trivializationAt _ _ p)).mp hσ).comp p.2
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  dsimp only [eProd, Function.comp_def, id_eq] at hprod
  exact (e₂.mdifferentiableAt_section_iff J _ hp₂).mpr
    (((ContinuousLinearMap.snd ℝ E F).mdifferentiableAt.comp p.2 hprod
    ).congr_of_eventuallyEq (((continuous_const.prodMk continuous_id).continuousAt.eventually
      (trivializationAt_prod_snd_eventuallyEq (σ := σ) p)).mono fun y hy ↦ by
        exact (congrArg Prod.snd hy).symm))

private lemma mdifferentiableAt_constFiber_snd
    {σ : Π p : M × N, TangentSpace (I.prod J) p} {p : M × N} (hσ : MDiffAt (T% σ) p) :
    MDiffAt (fun y : N ↦
      (trivializationAt E (TangentSpace I) p.1
        ⟨p.1, (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (σ (p.1, y))).1⟩).2) p.2 := by
  let eProd := trivializationAt (E × F) (TangentSpace (I.prod J)) p
  have hprod := ((eProd.mdifferentiableAt_section_iff (I.prod J) σ
    (FiberBundle.mem_baseSet_trivializationAt _ _ p)).mp hσ).comp p.2
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  dsimp only [eProd, Function.comp_def, id_eq] at hprod
  refine ((ContinuousLinearMap.fst ℝ E F).mdifferentiableAt.comp p.2 hprod).congr_of_eventuallyEq
    (((continuous_const.prodMk continuous_id).continuousAt.eventually
      (trivializationAt_prod_snd_eventuallyEq (σ := σ) p)).mono fun y hy ↦ ?_)
  exact (congrArg Prod.fst hy).symm

private lemma mdifferentiableAt_constFiber_fst
    {σ : Π p : M × N, TangentSpace (I.prod J) p} {p : M × N} (hσ : MDiffAt (T% σ) p) :
    MDiffAt (fun x : M ↦
      (trivializationAt F (TangentSpace J) p.2
        ⟨p.2, (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (σ (x, p.2))).2⟩).2) p.1 := by
  let eProd := trivializationAt (E × F) (TangentSpace (I.prod J)) p
  have hprod := ((eProd.mdifferentiableAt_section_iff (I.prod J) σ
    (FiberBundle.mem_baseSet_trivializationAt _ _ p)).mp hσ).comp p.1
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  dsimp only [eProd, Function.comp_def, id_eq] at hprod
  refine ((ContinuousLinearMap.snd ℝ E F).mdifferentiableAt.comp p.1 hprod).congr_of_eventuallyEq
    (((continuous_id.prodMk continuous_const).continuousAt.eventually
      (trivializationAt_prod_snd_eventuallyEq (σ := σ) p)).mono fun x hx ↦ ?_)
  exact (congrArg Prod.snd hx).symm

omit [IsManifold I 2 M] [IsManifold J 2 N] in
private lemma mvfderiv_prod_split {f : M × N → ℝ} {p : M × N} (hf : MDiffAt f p)
    (v₁ : TangentSpace I p.1) (v₂ : TangentSpace J p.2) :
    d% f p ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm (v₁, v₂)) =
      d% (fun x : M ↦ f (x, p.2)) p.1 v₁ + d% (fun y : N ↦ f (p.1, y)) p.2 v₂ := by
  rcases p with ⟨x₀, y₀⟩
  have hcomp₁ := DFunLike.congr_fun
    (mvfderiv_comp x₀ hf (mdifferentiableAt_id.prodMk (mdifferentiableAt_const (c := y₀)))) v₁
  have hcomp₂ := DFunLike.congr_fun
    (mvfderiv_comp y₀ hf ((mdifferentiableAt_const (c := x₀)).prodMk mdifferentiableAt_id)) v₂
  have hm₁ := DFunLike.congr_fun
    (mfderiv_prodMk (I := I) (x := x₀) mdifferentiableAt_id
      (mdifferentiableAt_const (I' := J) (c := y₀))) v₁
  have hm₂ := DFunLike.congr_fun
    (mfderiv_prodMk (I := J) (x := y₀)
      (mdifferentiableAt_const (I' := I) (c := x₀)) mdifferentiableAt_id) v₂
  simp only [mfderiv_id, mfderiv_const] at hm₁ hm₂
  dsimp only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply] at hcomp₁ hcomp₂ hm₁ hm₂ ⊢
  rw [hcomp₁, hcomp₂]
  erw [hm₁, hm₂]
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply, ← (d% f (x₀, y₀)).map_add]
  exact congrArg (d% f (x₀, y₀)) (Prod.ext (add_zero v₁).symm (zero_add v₂).symm)

variable (I) in
omit [IsManifold J 2 N] in
private lemma prod_coord_fst_eq (x : M) (u : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x ⟨x, u⟩).2 = u := by
  rw [← (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt _ _ x),
    TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]

variable (J) in
omit [IsManifold I 2 M] in
private lemma prod_coord_snd_eq (y : N) (v : TangentSpace J y) :
    (trivializationAt F (TangentSpace J) y ⟨y, v⟩).2 = v := by
  rw [← (trivializationAt F (TangentSpace J) y).continuousLinearMapAt_apply_of_mem (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt _ _ y),
    TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]

variable (I) in
omit [IsManifold J 2 N] in
private lemma symmL_trivializationAt_coord_fst (x : M) (u : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x).symmL ℝ x
      (trivializationAt E (TangentSpace I) x ⟨x, u⟩).2 = u := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx, e.symmL_continuousLinearMapAt hx]

variable (J) in
omit [IsManifold I 2 M] in
private lemma symmL_trivializationAt_coord_snd (y : N) (v : TangentSpace J y) :
    (trivializationAt F (TangentSpace J) y).symmL ℝ y
      (trivializationAt F (TangentSpace J) y ⟨y, v⟩).2 = v := by
  let e := trivializationAt F (TangentSpace J) y
  have hy : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) y
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy, e.symmL_continuousLinearMapAt hy]

private lemma continuousLinearMapAt_prod_self (p : M × N) (v : TangentSpace (I.prod J) p) :
    (trivializationAt (E × F) (TangentSpace (I.prod J)) p).continuousLinearMapAt ℝ p v =
      TauCeti.Manifold.tangentSpaceProdEquiv p v := by
  rw [(trivializationAt (E × F) (TangentSpace (I.prod J)) p).continuousLinearMapAt_apply_of_mem
      (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt _ _ p),
    trivializationAt_prod_apply_snd (mem_extChartAt_source p),
    prod_coord_fst_eq I, prod_coord_snd_eq J]
  rfl

/-- The **product affine connection** `prod cov₁ cov₂` on $M \times N$ induced by affine
connections `cov₁` on $M$ and `cov₂` on $N$. -/
def prod
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) :
    _root_.CovariantDerivative (I.prod J) (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p) where
  toFun σ p :=
    let e₁ := trivializationAt E (TangentSpace I) p.1
    let e₂ := trivializationAt F (TangentSpace J) p.2
    let d₁ : TangentSpace I p.1 × TangentSpace J p.2 →L[ℝ] TangentSpace I p.1 :=
      (cov₁ (fun x : M ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (σ (x, p.2))).1)
          p.1).comp
          (ContinuousLinearMap.fst ℝ (TangentSpace I p.1) (TangentSpace J p.2)) +
        (e₁.symmL ℝ p.1).comp
          ((mvfderiv J (fun y : N ↦
              (e₁ ⟨p.1, (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (σ (p.1, y))).1⟩).2)
              p.2).comp
            (ContinuousLinearMap.snd ℝ (TangentSpace I p.1) (TangentSpace J p.2)))
    let d₂ : TangentSpace I p.1 × TangentSpace J p.2 →L[ℝ] TangentSpace J p.2 :=
      (e₂.symmL ℝ p.2).comp
          ((mvfderiv I (fun x : M ↦
              (e₂ ⟨p.2, (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (σ (x, p.2))).2⟩).2)
              p.1).comp
            (ContinuousLinearMap.fst ℝ (TangentSpace I p.1) (TangentSpace J p.2))) +
        (cov₂ (fun y : N ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (σ (p.1, y))).2)
          p.2).comp
          (ContinuousLinearMap.snd ℝ (TangentSpace I p.1) (TangentSpace J p.2))
    (TauCeti.Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
      ((d₁.prod d₂).comp (TauCeti.Manifold.tangentSpaceProdEquiv p).toContinuousLinearMap)
  isCovariantDerivativeOnUniv :=
    { add := by
        intro σ τ p hσ hτ _; ext v
        rw [add_apply]
        apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
        rw [map_add]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply, add_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
        set v₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
        set v₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
        have hsec₁ : (fun x : M ↦
              (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) ((σ + τ) (x, p.2))).1) =
            (fun x : M ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (σ (x, p.2))).1) +
              fun x : M ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (τ (x, p.2))).1 := by
          funext x; simp [Pi.add_apply, map_add]
        have hsec₂ : (fun y : N ↦
              (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) ((σ + τ) (p.1, y))).2) =
            (fun y : N ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (σ (p.1, y))).2) +
              fun y : N ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (τ (p.1, y))).2 := by
          funext y; simp [Pi.add_apply, map_add]
        have hf₁ : (fun y : N ↦ (trivializationAt E (TangentSpace I) p.1
              ⟨p.1, (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) ((σ + τ) (p.1, y))).1⟩).2) =
            (fun y : N ↦ (trivializationAt E (TangentSpace I) p.1
                ⟨p.1, (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (σ (p.1, y))).1⟩).2) +
              fun y : N ↦ (trivializationAt E (TangentSpace I) p.1
                ⟨p.1, (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (τ (p.1, y))).1⟩).2 := by
          funext y
          simp only [prod_coord_fst_eq I, Pi.add_apply, map_add, Prod.fst_add]; rfl
        have hf₂ : (fun x : M ↦ (trivializationAt F (TangentSpace J) p.2
              ⟨p.2, (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) ((σ + τ) (x, p.2))).2⟩).2) =
            (fun x : M ↦ (trivializationAt F (TangentSpace J) p.2
                ⟨p.2, (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (σ (x, p.2))).2⟩).2) +
              fun x : M ↦ (trivializationAt F (TangentSpace J) p.2
                ⟨p.2, (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (τ (x, p.2))).2⟩).2 := by
          funext x
          simp only [prod_coord_snd_eq J, Pi.add_apply, map_add, Prod.snd_add]; rfl
        refine Prod.ext ?_ ?_
        · rw [hsec₁, hf₁,
            cov₁.isCovariantDerivativeOnUniv.add (mdifferentiableAt_slice_fst hσ)
              (mdifferentiableAt_slice_fst hτ) (mem_univ p.1),
            mvfderiv_add (mdifferentiableAt_constFiber_snd hσ)
              (mdifferentiableAt_constFiber_snd hτ)]
          simp only [add_apply, map_add, Prod.fst_add]
          abel
        · rw [hsec₂, hf₂,
            cov₂.isCovariantDerivativeOnUniv.add (mdifferentiableAt_slice_snd hσ)
              (mdifferentiableAt_slice_snd hτ) (mem_univ p.2),
            mvfderiv_add (mdifferentiableAt_constFiber_fst hσ)
              (mdifferentiableAt_constFiber_fst hτ)]
          simp only [add_apply, map_add, Prod.snd_add]
          abel
      leibniz := by
        intro σ f p hσ hf _
        have hf₁ : MDiffAt (fun x : M ↦ f (x, p.2)) p.1 :=
          hf.comp p.1 (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
        have hf₂ : MDiffAt (fun y : N ↦ f (p.1, y)) p.2 :=
          hf.comp p.2 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
        ext v
        rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
        rw [map_add, map_smul, map_smul]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply, add_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
        set v₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
        set v₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
        have hsec₁ : (fun x : M ↦
              (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) ((f • σ) (x, p.2))).1) =
            (fun x : M ↦ f (x, p.2)) •
              fun x : M ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (σ (x, p.2))).1 := by
          funext x; simp [Pi.smul_apply', map_smul]
        have hsec₂ : (fun y : N ↦
              (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) ((f • σ) (p.1, y))).2) =
            (fun y : N ↦ f (p.1, y)) •
              fun y : N ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (σ (p.1, y))).2 := by
          funext y; simp [Pi.smul_apply', map_smul]
        have hf_smul₁ : (fun y : N ↦ (trivializationAt E (TangentSpace I) p.1
              ⟨p.1, (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) ((f • σ) (p.1, y))).1⟩).2) =
            (fun y : N ↦ f (p.1, y)) • fun y : N ↦ (trivializationAt E (TangentSpace I) p.1
              ⟨p.1, (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (σ (p.1, y))).1⟩).2 := by
          funext y
          simp only [prod_coord_fst_eq I, Pi.smul_apply', map_smul, Prod.smul_fst]; rfl
        have hf_smul₂ : (fun x : M ↦ (trivializationAt F (TangentSpace J) p.2
              ⟨p.2, (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) ((f • σ) (x, p.2))).2⟩).2) =
            (fun x : M ↦ f (x, p.2)) • fun x : M ↦ (trivializationAt F (TangentSpace J) p.2
              ⟨p.2, (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (σ (x, p.2))).2⟩).2 := by
          funext x
          simp only [prod_coord_snd_eq J, Pi.smul_apply', map_smul, Prod.smul_snd]; rfl
        have hv_split : v = (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (v₁, v₂) :=
          ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm_apply_apply v).symm
        have hprod_split : d% f p v = d% (fun x : M ↦ f (x, p.2)) p.1 v₁ +
            d% (fun y : N ↦ f (p.1, y)) p.2 v₂ := by
          conv_lhs => rw [hv_split]
          exact mvfderiv_prod_split hf v₁ v₂
        have hleib₁ := DFunLike.congr_fun (cov₁.isCovariantDerivativeOnUniv.leibniz
          (mdifferentiableAt_slice_fst hσ) hf₁ (mem_univ p.1)) v₁
        have hleib₂ := DFunLike.congr_fun
          (mvfderiv_smul hf₂ (mdifferentiableAt_constFiber_snd hσ) (x := p.2)) v₂
        have hleib₃ := DFunLike.congr_fun
          (mvfderiv_smul hf₁ (mdifferentiableAt_constFiber_fst hσ) (x := p.1)) v₁
        have hleib₄ := DFunLike.congr_fun (cov₂.isCovariantDerivativeOnUniv.leibniz
          (mdifferentiableAt_slice_snd hσ) hf₂ (mem_univ p.2)) v₂
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply] at hleib₁ hleib₂ hleib₃ hleib₄
        refine Prod.ext ?_ ?_
        · simp only [Prod.smul_fst, Prod.fst_add]
          rw [hsec₁, hf_smul₁, hleib₁, hleib₂, map_add, map_smul, map_smul,
            symmL_trivializationAt_coord_fst I, Prod.mk.eta, hprod_split, add_smul, smul_add]
          abel
        · simp only [Prod.smul_snd, Prod.snd_add]
          rw [hf_smul₂, hsec₂, hleib₃, hleib₄, map_add, map_smul, map_smul,
            symmL_trivializationAt_coord_snd J, Prod.mk.eta, hprod_split, add_smul, smul_add]
          abel }

/-- Evaluation formula for the product connection `prod cov₁ cov₂`. -/
theorem prod_apply
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (σ : Π p : M × N, TangentSpace (I.prod J) p) (p : M × N) (v : TangentSpace (I.prod J) p) :
    TauCeti.Manifold.tangentSpaceProdEquiv p ((prod cov₁ cov₂) σ p v) =
      (cov₁ (fun x : M ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (σ (x, p.2))).1) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 +
          (trivializationAt E (TangentSpace I) p.1).symmL ℝ p.1
            (d% (fun y : N ↦
              (trivializationAt E (TangentSpace I) p.1
                ⟨p.1, (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (σ (p.1, y))).1⟩).2) p.2
              (TauCeti.Manifold.tangentSpaceProdEquiv p v).2),
        (trivializationAt F (TangentSpace J) p.2).symmL ℝ p.2
            (d% (fun x : M ↦
              (trivializationAt F (TangentSpace J) p.2
                ⟨p.2, (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2) (σ (x, p.2))).2⟩).2) p.1
              (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) +
          cov₂ (fun y : N ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y) (σ (p.1, y))).2) p.2
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).2) := by
  dsimp only [prod, CoeFun.coe]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- On a product vector field `prodVectorField Y₁ Y₂`, the product connection `prod cov₁ cov₂`
differentiates factor by factor:
`(∇¹ × ∇²)_{(v₁, v₂)} (Y₁, Y₂) = (∇¹_{v₁} Y₁, ∇²_{v₂} Y₂)`. -/
theorem prod_prodVectorField_apply
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (Y₁ : Π x : M, TangentSpace I x) (Y₂ : Π y : N, TangentSpace J y)
    (p : M × N) (v : TangentSpace (I.prod J) p) :
    TauCeti.Manifold.tangentSpaceProdEquiv p
        ((prod cov₁ cov₂) (TauCeti.Manifold.prodVectorField Y₁ Y₂) p v) =
      (cov₁ Y₁ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1,
        cov₂ Y₂ p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2) := by
  rw [prod_apply]
  have hs₁ : (fun x : M ↦
      (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2)
        (TauCeti.Manifold.prodVectorField Y₁ Y₂ (x, p.2))).1) = Y₁ := by
    funext x; rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  have hs₂ : (fun y : N ↦
      (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y)
        (TauCeti.Manifold.prodVectorField Y₁ Y₂ (p.1, y))).2) = Y₂ := by
    funext y; rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  have hc₁ : (fun y : N ↦ (trivializationAt E (TangentSpace I) p.1
      ⟨p.1, (TauCeti.Manifold.tangentSpaceProdEquiv (p.1, y)
        (TauCeti.Manifold.prodVectorField Y₁ Y₂ (p.1, y))).1⟩).2) =
      fun _ ↦ (trivializationAt E (TangentSpace I) p.1 ⟨p.1, Y₁ p.1⟩).2 := by
    funext y; rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  have hc₂ : (fun x : M ↦ (trivializationAt F (TangentSpace J) p.2
      ⟨p.2, (TauCeti.Manifold.tangentSpaceProdEquiv (x, p.2)
        (TauCeti.Manifold.prodVectorField Y₁ Y₂ (x, p.2))).2⟩).2) =
      fun _ ↦ (trivializationAt F (TangentSpace J) p.2 ⟨p.2, Y₂ p.2⟩).2 := by
    funext x; rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  rw [hs₁, hs₂, hc₁, hc₂, mvfderiv_const _, mvfderiv_const _]
  simp only [zero_apply, map_zero, add_zero, zero_add]

private lemma mdifferentiableAt_zeroSection (x : M) :
    MDiffAt (T% (0 : Π x' : M, TangentSpace I x')) x :=
  (contMDiffAt_zeroSection (𝕜 := ℝ) (E := TangentSpace I) (n := 1)).mdifferentiableAt one_ne_zero

private lemma mdifferentiableAt_symmL_const {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet) (u : E) :
    MDiffAt (T% (fun x' : M ↦ (trivializationAt E (TangentSpace I) x).symmL ℝ x' u)) x :=
  ((trivializationAt E (TangentSpace I) x).contMDiffAt_symmL (n := 1) hx).mdifferentiableAt
    one_ne_zero |>.clm_bundle_apply
    ((contMDiffAt_section_iff (x₀ := x) (n := 1)).mpr (by simpa using contMDiffAt_const)
      |>.mdifferentiableAt one_ne_zero)

private lemma covariantDerivative_symmL_eq_christoffelForm [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E)
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {x : M} (hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (u : E) (v : TangentSpace I x) :
    cov (fun x' : M ↦ (trivializationAt E (TangentSpace I) x).symmL ℝ x' u) x v =
      TauCeti.Manifold.christoffelForm b
        (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet)) x
        ((trivializationAt E (TangentSpace I) x).symmL ℝ x u) v := by
  let e := trivializationAt E (TangentSpace I) x
  have hI1 : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  have hsec : (fun x' : M ↦ e.symmL ℝ x' u) =ᶠ[𝓝 x] fun x' ↦ e.symm x' u :=
    Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun x' hx' ↦
      e.symmL_apply (R := ℝ) hx' u
  have hsymm_diff : MDiffAt (T% (fun x' : M ↦ e.symm x' u)) x :=
    (mdifferentiableAt_symmL_const hx u).congr_of_eventuallyEq
      (hsec.symm.mono fun x' hx' ↦ congrArg (TotalSpace.mk' E x') hx')
  have hcongr := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (mdifferentiableAt_symmL_const hx u) hsymm_diff Filter.univ_mem hsec
  rw [hcongr, TauCeti.Manifold.covariantDerivative_symm_eq_christoffelForm b
    (cov.isCovariantDerivativeOn (s := e.baseSet)) hx u, ← e.symmL_apply (R := ℝ) hx u]

/-- **Christoffel map of a product connection**: the model-space Christoffel map of
`prod cov₁ cov₂` at `(x, y)` splits into the direct sum of the Christoffel maps of `cov₁` and
`cov₂`. -/
theorem christoffelMap_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (x : M) (y : N) (u₁ w₁ : E) (u₂ w₂ : F) :
    TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (E × F))
        ((prod cov₁ cov₂).isCovariantDerivativeOn
          (s := (trivializationAt (E × F) (TangentSpace (I.prod J)) (x, y)).baseSet))
        (x, y) (u₁, u₂) (w₁, w₂) =
      (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
          (cov₁.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x).baseSet)) x u₁ w₁,
        TauCeti.Manifold.christoffelMap (Module.finBasis ℝ F)
          (cov₂.isCovariantDerivativeOn
            (s := (trivializationAt F (TangentSpace J) y).baseSet)) y u₂ w₂) := by
  let e₁ := trivializationAt E (TangentSpace I) x
  let e₂ := trivializationAt F (TangentSpace J) y
  let eProd := trivializationAt (E × F) (TangentSpace (I.prod J)) (x, y)
  have hx : x ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hy : y ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) y
  have hxy : (x, y) ∈ eProd.baseSet := by simp [eProd]
  rw [TauCeti.Manifold.christoffelMap_apply (Module.finBasis ℝ (E × F)) _,
    TauCeti.Manifold.christoffelMap_apply (Module.finBasis ℝ E) _,
    TauCeti.Manifold.christoffelMap_apply (Module.finBasis ℝ F) _,
    ← covariantDerivative_symmL_eq_christoffelForm (Module.finBasis ℝ (E × F)) (prod cov₁ cov₂) hxy,
    ← covariantDerivative_symmL_eq_christoffelForm (Module.finBasis ℝ E) cov₁ hx,
    ← covariantDerivative_symmL_eq_christoffelForm (Module.finBasis ℝ F) cov₂ hy]
  have hsymm_w := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
    (I := I) (J := J) (p := (x, y)) (q := (x, y)) hxy (w₁, w₂)
  have hx'_eq : ∀ x' ∈ e₁.baseSet,
      TauCeti.Manifold.tangentSpaceProdEquiv (x', y) (eProd.symmL ℝ (x', y) (u₁, u₂)) =
        (e₁.symmL ℝ x' u₁, e₂.symmL ℝ y u₂) := fun x' hx' ↦
    TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
      (I := I) (J := J) (p := (x, y)) (q := (x', y)) ⟨hx', hy⟩ (u₁, u₂)
  have hy'_eq : ∀ y' ∈ e₂.baseSet,
      TauCeti.Manifold.tangentSpaceProdEquiv (x, y') (eProd.symmL ℝ (x, y') (u₁, u₂)) =
        (e₁.symmL ℝ x u₁, e₂.symmL ℝ y' u₂) := fun y' hy' ↦
    TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
      (I := I) (J := J) (p := (x, y)) (q := (x, y')) ⟨hx, hy'⟩ (u₁, u₂)
  have h1_eq :
      (fun x' : M ↦
        (TauCeti.Manifold.tangentSpaceProdEquiv (x', y) (eProd.symmL ℝ (x', y) (u₁, u₂))).1) =ᶠ[𝓝 x]
      fun x' : M ↦ e₁.symmL ℝ x' u₁ :=
    Filter.eventually_of_mem (e₁.open_baseSet.mem_nhds hx) fun x' hx' ↦
      congrArg Prod.fst (hx'_eq x' hx')
  have h2_eq :
      (fun y' : N ↦
        (TauCeti.Manifold.tangentSpaceProdEquiv (x, y') (eProd.symmL ℝ (x, y') (u₁, u₂))).2) =ᶠ[𝓝 y]
      fun y' : N ↦ e₂.symmL ℝ y' u₂ :=
    Filter.eventually_of_mem (e₂.open_baseSet.mem_nhds hy) fun y' hy' ↦
      congrArg Prod.snd (hy'_eq y' hy')
  have hc1_eq : (fun y' : N ↦ (e₁ ⟨x, (TauCeti.Manifold.tangentSpaceProdEquiv (x, y')
      (eProd.symmL ℝ (x, y') (u₁, u₂))).1⟩).2) =ᶠ[𝓝 y] fun _ : N ↦ (e₁ ⟨x, e₁.symmL ℝ x u₁⟩).2 :=
    Filter.eventually_of_mem (e₂.open_baseSet.mem_nhds hy) fun y' hy' ↦ by
      dsimp only
      rw [congrArg Prod.fst (hy'_eq y' hy')]
  have hc2_eq : (fun x' : M ↦ (e₂ ⟨y, (TauCeti.Manifold.tangentSpaceProdEquiv (x', y)
      (eProd.symmL ℝ (x', y) (u₁, u₂))).2⟩).2) =ᶠ[𝓝 x] fun _ : M ↦ (e₂ ⟨y, e₂.symmL ℝ y u₂⟩).2 :=
    Filter.eventually_of_mem (e₁.open_baseSet.mem_nhds hx) fun x' hx' ↦ by
      dsimp only
      rw [congrArg Prod.snd (hx'_eq x' hx')]
  have hslice₁ : MDiffAt (T% (fun x' : M ↦
      (TauCeti.Manifold.tangentSpaceProdEquiv (x', y) (eProd.symmL ℝ (x', y) (u₁, u₂))).1)) x :=
    mdifferentiableAt_slice_fst (p := (x, y)) (mdifferentiableAt_symmL_const hxy (u₁, u₂))
  have hslice₂ : MDiffAt (T% (fun y' : N ↦
      (TauCeti.Manifold.tangentSpaceProdEquiv (x, y') (eProd.symmL ℝ (x, y') (u₁, u₂))).2)) y :=
    mdifferentiableAt_slice_snd (p := (x, y)) (mdifferentiableAt_symmL_const hxy (u₁, u₂))
  have hcov₁ := cov₁.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hslice₁ (mdifferentiableAt_symmL_const hx u₁) Filter.univ_mem h1_eq
  have hcov₂ := cov₂.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hslice₂ (mdifferentiableAt_symmL_const hy u₂) Filter.univ_mem h2_eq
  have hd₁ : d% (fun y' : N ↦ (e₁ ⟨x, (TauCeti.Manifold.tangentSpaceProdEquiv (x, y')
      (eProd.symmL ℝ (x, y') (u₁, u₂))).1⟩).2) y = 0 := by
    rw [hc1_eq.mvfderiv_eq]; exact mvfderiv_const _
  have hd₂ : d% (fun x' : M ↦ (e₂ ⟨y, (TauCeti.Manifold.tangentSpaceProdEquiv (x', y)
      (eProd.symmL ℝ (x', y) (u₁, u₂))).2⟩).2) x = 0 := by
    rw [hc2_eq.mvfderiv_eq]; exact mvfderiv_const _
  have hprod := prod_apply cov₁ cov₂ (fun q ↦ eProd.symmL ℝ q (u₁, u₂)) (x, y)
    (eProd.symmL ℝ (x, y) (w₁, w₂))
  dsimp only [eProd, e₁, e₂] at hprod hsymm_w hcov₁ hcov₂ hd₁ hd₂ ⊢
  rw [continuousLinearMapAt_prod_self,
    TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self (I := I) x,
    TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self (I := J) y,
    hprod, hsymm_w]
  dsimp only
  rw [hcov₁, hd₁, hcov₂, hd₂, zero_apply, map_zero, add_zero, zero_apply, map_zero, zero_add]
  rfl

/-- **Shirokov Christoffel realization on $M \times M$**: in the product local frame of
$M \times M$ indexed by $\iota \times \mathrm{Fin}\,2$, the Christoffel symbols of
`prod cov covDual` coincide with `Paracomplex.shirokovChristoffel Paracomplex.idemBasis` applied
to the split-complex Christoffel symbols of `cov` and `covDual`. -/
theorem christoffelSymbol_prod_eq_shirokovChristoffel
    {ι : Type*}
    (b : Module.Basis ι ℝ E)
    (cov covDual : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x₀ : M) (i j k : ι) (α β γ : Fin 2) :
    let e := trivializationAt E (TangentSpace I) x₀
    let eProd := trivializationAt (E × E) (TangentSpace (I.prod I)) (x₀, x₀)
    let eIdx : (ι ⊕ ι) ≃ (ι × Fin 2) :=
      { toFun := Sum.elim (fun m ↦ (m, 0)) (fun m ↦ (m, 1))
        invFun := fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
        left_inv := fun s ↦ by cases s <;> simp
        right_inv := fun ⟨m, s⟩ ↦ by fin_cases s <;> simp }
    let bProd : Module.Basis (ι × Fin 2) ℝ (E × E) := (b.prod b).reindex eIdx
    let Γ_A : ι → ι → ι → Fin 2 → ℝ := fun a c d s ↦
      if s = 0 then TauCeti.Manifold.christoffelSymbol I b e cov c d a x₀
      else TauCeti.Manifold.christoffelSymbol I b e covDual c d a x₀
    TauCeti.Manifold.christoffelSymbol (I.prod I) bProd eProd (prod cov covDual)
        (j, β) (k, γ) (i, α) (x₀, x₀) =
      Paracomplex.shirokovChristoffel Paracomplex.idemBasis Γ_A i α j β k γ := by
  classical
  intro e eProd eIdx bProd Γ_A
  rw [Paracomplex.shirokovChristoffel_idemBasis]
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hp₀ : (x₀, x₀) ∈ eProd.baseSet := by simp [eProd]
  have hsymm_b (idx : ι × Fin 2) :
      eProd.symmL ℝ (x₀, x₀) (bProd idx) =
        (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).symm
          (if idx.2 = 0 then (e.symmL ℝ x₀ (b idx.1), 0) else (0, e.symmL ℝ x₀ (b idx.1))) := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := I)
      (by simp), ContinuousLinearEquiv.apply_symm_apply]
    rcases idx with ⟨m, s⟩; fin_cases s <;>
      simp [bProd, eIdx, e, TauCeti.Manifold.symmL_trivializationAt_self] <;> rfl
  have hsec_idx (s : Fin 2) :
      (fun q : M × M ↦ if q ∈ eProd.baseSet then eProd.symm q (bProd (k, s)) else 0) =ᶠ[𝓝 (x₀, x₀)]
        if s = 0 then TauCeti.Manifold.prodVectorField (I := I) (J := I)
          (fun x ↦ e.symmL ℝ x (b k)) (0 : Π _ : M, TangentSpace I _)
        else TauCeti.Manifold.prodVectorField (I := I) (J := I)
          (0 : Π _ : M, TangentSpace I _) (fun y ↦ e.symmL ℝ y (b k)) := by
    filter_upwards [eProd.open_baseSet.mem_nhds hp₀] with q hq
    simp only [hq, ↓reduceIte]
    rw [← Trivialization.symmL_apply (R := ℝ) _ hq]
    apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := I) hq]
    fin_cases s
    · simp only [Fin.zero_eta, ↓reduceIte, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
      simp [bProd, eIdx, e]
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte,
        TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
      simp [bProd, eIdx, e]
  have hsec_inl :
      (fun q : M × M ↦ if q ∈ eProd.baseSet then eProd.symm q (bProd (k, 0)) else 0) =ᶠ[𝓝 (x₀, x₀)]
        TauCeti.Manifold.prodVectorField (I := I) (J := I)
          (fun x ↦ e.symmL ℝ x (b k)) (0 : Π _ : M, TangentSpace I _) := by
    simpa using hsec_idx 0
  have hsec_inr :
      (fun q : M × M ↦ if q ∈ eProd.baseSet then eProd.symm q (bProd (k, 1)) else 0) =ᶠ[𝓝 (x₀, x₀)]
        TauCeti.Manifold.prodVectorField (I := I) (J := I)
          (0 : Π _ : M, TangentSpace I _) (fun y ↦ e.symmL ℝ y (b k)) := by
    simpa using hsec_idx 1
  have hdiff_inl :
      MDiffAt (T% (TauCeti.Manifold.prodVectorField (I := I) (J := I)
        (fun x ↦ e.symmL ℝ x (b k)) (0 : Π _ : M, TangentSpace I _))) (x₀, x₀) :=
    TauCeti.Manifold.mdifferentiableAt_prodVectorField (I := I) (J := I) (p := (x₀, x₀))
      (mdifferentiableAt_symmL_const hx₀ (b k)) (mdifferentiableAt_zeroSection x₀)
  have hdiff_inr :
      MDiffAt (T% (TauCeti.Manifold.prodVectorField (I := I) (J := I)
        (0 : Π _ : M, TangentSpace I _) (fun y ↦ e.symmL ℝ y (b k)))) (x₀, x₀) :=
    TauCeti.Manifold.mdifferentiableAt_prodVectorField (I := I) (J := I) (p := (x₀, x₀))
      (mdifferentiableAt_zeroSection x₀) (mdifferentiableAt_symmL_const hx₀ (b k))
  have hsec_m : (fun x : M ↦ if x ∈ e.baseSet then e.symm x (b k) else 0) =ᶠ[𝓝 x₀]
      fun x ↦ e.symmL ℝ x (b k) := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
    simp only [hx, ↓reduceIte]
    exact (Trivialization.symmL_apply (R := ℝ) _ hx _).symm
  have hcov_m : cov (e.localFrame b k) x₀ =
      cov (fun x ↦ e.symmL ℝ x (b k)) x₀ := by
    have hlf : (e.localFrame b k : Π x : M, TangentSpace I x) =
        fun x ↦ if x ∈ e.baseSet then e.symm x (b k) else 0 := by
      funext x; by_cases hx : x ∈ e.baseSet
      · simp [Bundle.Trivialization.localFrame, hx, TauCeti.Manifold.basisAt_apply,
          Trivialization.symmL_apply (R := ℝ) _ hx]
      · simp [Bundle.Trivialization.localFrame, hx]
    rw [hlf]
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((mdifferentiableAt_symmL_const hx₀ (b k)).congr_of_eventuallyEq
        (hsec_m.mono fun x hx ↦ congrArg (TotalSpace.mk' E x) hx))
      (mdifferentiableAt_symmL_const hx₀ (b k)) Filter.univ_mem hsec_m
  have hcovDual_m : covDual (e.localFrame b k) x₀ =
      covDual (fun x ↦ e.symmL ℝ x (b k)) x₀ := by
    have hlf : (e.localFrame b k : Π x : M, TangentSpace I x) =
        fun x ↦ if x ∈ e.baseSet then e.symm x (b k) else 0 := by
      funext x; by_cases hx : x ∈ e.baseSet
      · simp [Bundle.Trivialization.localFrame, hx, TauCeti.Manifold.basisAt_apply,
          Trivialization.symmL_apply (R := ℝ) _ hx]
      · simp [Bundle.Trivialization.localFrame, hx]
    rw [hlf]
    exact covDual.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((mdifferentiableAt_symmL_const hx₀ (b k)).congr_of_eventuallyEq
        (hsec_m.mono fun x hx ↦ congrArg (TotalSpace.mk' E x) hx))
      (mdifferentiableAt_symmL_const hx₀ (b k)) Filter.univ_mem hsec_m
  have hlf_prod (s : Fin 2) :
      (eProd.localFrame bProd (k, s) : Π q : M × M, TangentSpace (I.prod I) q) =
        fun q ↦ if q ∈ eProd.baseSet then eProd.symm q (bProd (k, s)) else 0 := by
    funext q; by_cases hq : q ∈ eProd.baseSet
    · simp [Bundle.Trivialization.localFrame, hq, TauCeti.Manifold.basisAt_apply,
        Trivialization.symmL_apply (R := ℝ) _ hq]
    · simp [Bundle.Trivialization.localFrame, hq]
  have hlfc_m_coord (m : ι) (u : TangentSpace I x₀) :
      b.repr (e ⟨x₀, u⟩).2 m = e.localFrameCoeff I b m x₀ u := by
    have h := e.localFrameCoeff_eq_coeff (I := I) (b := b)
      (s := FiberBundle.extend E u) hx₀ (i := m)
    dsimp only [TotalSpace.mk'] at h
    rw [FiberBundle.extend_apply_self] at h
    exact h.symm
  have hlfc_prod (m : ι) (s : Fin 2) (u v : TangentSpace I x₀) :
      eProd.localFrameCoeff (I.prod I) bProd (m, s) (x₀, x₀)
        ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).symm (u, v)) =
        if s = 0 then e.localFrameCoeff I b m x₀ u
        else e.localFrameCoeff I b m x₀ v := by
    let W := (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).symm (u, v)
    have h := eProd.localFrameCoeff_eq_coeff (I := I.prod I) (b := bProd)
      (s := FiberBundle.extend (E × E) W) hp₀ (i := (m, s))
    dsimp only [TotalSpace.mk'] at h
    rw [FiberBundle.extend_apply_self] at h
    rw [h]
    have hcoord : (eProd ⟨(x₀, x₀), W⟩).2 = ((e ⟨x₀, u⟩).2, (e ⟨x₀, v⟩).2) := by
      dsimp only [eProd, e, W]
      rw [trivializationAt_prod_apply_snd (mem_extChartAt_source (x₀, x₀)),
        ContinuousLinearEquiv.apply_symm_apply]
    rw [hcoord]
    dsimp only [bProd]
    rw [Module.Basis.repr_reindex_apply]
    fin_cases s <;> simp [eIdx, hlfc_m_coord]
  have hlf_j : e.localFrame b j x₀ = e.symmL ℝ x₀ (b j) := by
    simp only [Bundle.Trivialization.localFrame, hx₀, ↓reduceDIte]
    rw [TauCeti.Manifold.basisAt_apply b hx₀, Trivialization.symmL_apply (R := ℝ) _ hx₀]
  have hΓ_0 : Γ_A i j k 0 =
      e.localFrameCoeff I b i x₀ (cov (e.localFrame b k) x₀ (e.symmL ℝ x₀ (b j))) := by
    simp only [Γ_A, ↓reduceIte, TauCeti.Manifold.christoffelSymbol_apply, hlf_j]
  have hΓ_1 : Γ_A i j k 1 =
      e.localFrameCoeff I b i x₀ (covDual (e.localFrame b k) x₀ (e.symmL ℝ x₀ (b j))) := by
    simp only [Γ_A, one_ne_zero, ↓reduceIte, TauCeti.Manifold.christoffelSymbol_apply, hlf_j]
  have hsec_inl_tot := hsec_inl.mono fun q hq ↦ congrArg (TotalSpace.mk' (E × E) q) hq
  have hsec_inr_tot := hsec_inr.mono fun q hq ↦ congrArg (TotalSpace.mk' (E × E) q) hq
  fin_cases γ
  · dsimp only [Fin.zero_eta]
    rw [TauCeti.Manifold.christoffelSymbol_apply, hlf_prod 0,
      (prod cov covDual).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hdiff_inl.congr_of_eventuallyEq hsec_inl_tot) hdiff_inl
        Filter.univ_mem hsec_inl]
    simp only [Bundle.Trivialization.localFrame, hp₀, ↓reduceDIte]
    rw [TauCeti.Manifold.basisAt_apply bProd hp₀, hsymm_b]
    have hval := prod_prodVectorField_apply cov covDual
      (fun x ↦ e.symmL ℝ x (b k)) (0 : Π _ : M, TangentSpace I _) (x₀, x₀)
      ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).symm
        (if (j, β).2 = 0 then (e.symmL ℝ x₀ (b (j, β).1), 0)
        else (0, e.symmL ℝ x₀ (b (j, β).1))))
    have hval' : (prod cov covDual)
        (TauCeti.Manifold.prodVectorField (fun x ↦ e.symmL ℝ x (b k))
          (0 : Π _ : M, TangentSpace I _)) (x₀, x₀)
        ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).symm
          (if (j, β).2 = 0 then (e.symmL ℝ x₀ (b (j, β).1), 0)
          else (0, e.symmL ℝ x₀ (b (j, β).1)))) =
        (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).symm
          (cov (fun x ↦ e.symmL ℝ x (b k)) x₀
              (if β = 0 then e.symmL ℝ x₀ (b j) else 0),
            covDual (0 : Π _ : M, TangentSpace I _) x₀
              (if β = 0 then 0 else e.symmL ℝ x₀ (b j))) := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).injective
      rw [hval, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      fin_cases β <;> simp
    rw [hval', ← hcov_m, covDual.isCovariantDerivativeOnUniv.zero (mem_univ x₀), hlfc_prod]
    fin_cases α <;> fin_cases β <;> simp [hΓ_0]
  · dsimp only [Fin.mk_one]
    rw [TauCeti.Manifold.christoffelSymbol_apply, hlf_prod 1,
      (prod cov covDual).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hdiff_inr.congr_of_eventuallyEq hsec_inr_tot) hdiff_inr
        Filter.univ_mem hsec_inr]
    simp only [Bundle.Trivialization.localFrame, hp₀, ↓reduceDIte]
    rw [TauCeti.Manifold.basisAt_apply bProd hp₀, hsymm_b]
    have hval := prod_prodVectorField_apply cov covDual
      (0 : Π _ : M, TangentSpace I _) (fun y ↦ e.symmL ℝ y (b k)) (x₀, x₀)
      ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).symm
        (if (j, β).2 = 0 then (e.symmL ℝ x₀ (b (j, β).1), 0)
        else (0, e.symmL ℝ x₀ (b (j, β).1))))
    have hval' : (prod cov covDual)
        (TauCeti.Manifold.prodVectorField (0 : Π _ : M, TangentSpace I _)
          (fun y ↦ e.symmL ℝ y (b k))) (x₀, x₀)
        ((TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).symm
          (if (j, β).2 = 0 then (e.symmL ℝ x₀ (b (j, β).1), 0)
          else (0, e.symmL ℝ x₀ (b (j, β).1)))) =
        (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).symm
          (cov (0 : Π _ : M, TangentSpace I _) x₀
              (if β = 0 then e.symmL ℝ x₀ (b j) else 0),
            covDual (fun y ↦ e.symmL ℝ y (b k)) x₀
              (if β = 0 then 0 else e.symmL ℝ x₀ (b j))) := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, x₀)).injective
      rw [hval, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      fin_cases β <;> simp
    rw [hval', ← hcovDual_m, cov.isCovariantDerivativeOnUniv.zero (mem_univ x₀), hlfc_prod]
    fin_cases α <;> fin_cases β <;> simp [hΓ_1]

/-- **Torsion-freeness of a product connection**: if `cov₁` and `cov₂` are torsion-free, then
`prod cov₁ cov₂` is torsion-free. -/
theorem isTorsionFree_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I (minSmoothness ℝ 2) M] [IsManifold J (minSmoothness ℝ 2) N]
    {cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (ht₁ : cov₁.IsTorsionFree) (ht₂ : cov₂.IsTorsionFree) :
    (prod cov₁ cov₂).IsTorsionFree := by
  have hI1 : IsManifold I 1 M := IsManifold.of_le (n := minSmoothness ℝ 2)
    ((show (1 : ℕ∞ω) ≤ 2 by norm_num).trans le_minSmoothness)
  have hJ1 : IsManifold J 1 N := IsManifold.of_le (n := minSmoothness ℝ 2)
    ((show (1 : ℕ∞ω) ≤ 2 by norm_num).trans le_minSmoothness)
  rw [isTorsionFree_iff_torsion_eq_zero] at ht₁ ht₂ ⊢
  ext p u v
  let e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
  have hu : u = e.symm ((e u).1, 0) + e.symm (0, (e u).2) := by
    apply e.injective
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      Prod.mk_add_mk, add_zero, zero_add]
  have hv : v = e.symm ((e v).1, 0) + e.symm (0, (e v).2) := by
    apply e.injective
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      Prod.mk_add_mk, add_zero, zero_add]
  have h_hh (a b : TangentSpace I p.1) :
      (prod cov₁ cov₂).torsion p (e.symm (a, 0)) (e.symm (b, 0)) = 0 := by
    let U := TauCeti.Manifold.prodVectorField (extend E a) (0 : Π y : N, TangentSpace J y)
    let V := TauCeti.Manifold.prodVectorField (extend E b) (0 : Π y : N, TangentSpace J y)
    have hU : MDiffAt (T% U) p :=
      TauCeti.Manifold.mdifferentiableAt_prodVectorField
        (mdifferentiableAt_extend I E a) (mdifferentiableAt_zeroSection p.2)
    have hV : MDiffAt (T% V) p :=
      TauCeti.Manifold.mdifferentiableAt_prodVectorField
        (mdifferentiableAt_extend I E b) (mdifferentiableAt_zeroSection p.2)
    have hU0 : U p = e.symm (a, 0) := e.injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply]; dsimp only [U, e]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, extend_apply_self]; rfl)
    have hV0 : V p = e.symm (b, 0) := e.injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply]; dsimp only [V, e]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, extend_apply_self]; rfl)
    rw [← hU0, ← hV0, (prod cov₁ cov₂).torsion_apply hU hV]
    apply e.injective
    rw [map_sub, map_sub, map_zero, prod_prodVectorField_apply, prod_prodVectorField_apply,
      TauCeti.Manifold.mlieBracket_prodVectorField (mdifferentiableAt_extend I E a)
        (mdifferentiableAt_extend I E b) (mdifferentiableAt_zeroSection p.2)
        (mdifferentiableAt_zeroSection p.2)]
    dsimp only [U, V, e]
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    have ht1' := congr($ht₁ p.1 (extend E a p.1) (extend E b p.1))
    rw [cov₁.torsion_apply (mdifferentiableAt_extend I E a) (mdifferentiableAt_extend I E b),
      extend_apply_self, extend_apply_self] at ht1'
    ext <;> simp [extend_apply_self, ht1']
  have h_vv (a b : TangentSpace J p.2) :
      (prod cov₁ cov₂).torsion p (e.symm (0, a)) (e.symm (0, b)) = 0 := by
    let U := TauCeti.Manifold.prodVectorField (0 : Π x : M, TangentSpace I x) (extend F a)
    let V := TauCeti.Manifold.prodVectorField (0 : Π x : M, TangentSpace I x) (extend F b)
    have hU : MDiffAt (T% U) p := TauCeti.Manifold.mdifferentiableAt_prodVectorField
      (mdifferentiableAt_zeroSection p.1) (mdifferentiableAt_extend J F a)
    have hV : MDiffAt (T% V) p := TauCeti.Manifold.mdifferentiableAt_prodVectorField
      (mdifferentiableAt_zeroSection p.1) (mdifferentiableAt_extend J F b)
    have hU0 : U p = e.symm (0, a) := e.injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply]; dsimp only [U, e]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, extend_apply_self]; rfl)
    have hV0 : V p = e.symm (0, b) := e.injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply]; dsimp only [V, e]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, extend_apply_self]; rfl)
    rw [← hU0, ← hV0, (prod cov₁ cov₂).torsion_apply hU hV]
    apply e.injective
    rw [map_sub, map_sub, map_zero, prod_prodVectorField_apply, prod_prodVectorField_apply,
      TauCeti.Manifold.mlieBracket_prodVectorField (mdifferentiableAt_zeroSection p.1)
        (mdifferentiableAt_zeroSection p.1) (mdifferentiableAt_extend J F a)
        (mdifferentiableAt_extend J F b)]
    dsimp only [U, V, e]
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    have ht2' := congr($ht₂ p.2 (extend F a p.2) (extend F b p.2))
    rw [cov₂.torsion_apply (mdifferentiableAt_extend J F a) (mdifferentiableAt_extend J F b),
      extend_apply_self, extend_apply_self] at ht2'
    ext <;> simp [extend_apply_self, ht2']
  have h_hv (a : TangentSpace I p.1) (b : TangentSpace J p.2) :
      (prod cov₁ cov₂).torsion p (e.symm (a, 0)) (e.symm (0, b)) = 0 := by
    let U := TauCeti.Manifold.prodVectorField (extend E a) (0 : Π y : N, TangentSpace J y)
    let V := TauCeti.Manifold.prodVectorField (0 : Π x : M, TangentSpace I x) (extend F b)
    have hU : MDiffAt (T% U) p := TauCeti.Manifold.mdifferentiableAt_prodVectorField
      (mdifferentiableAt_extend I E a) (mdifferentiableAt_zeroSection p.2)
    have hV : MDiffAt (T% V) p := TauCeti.Manifold.mdifferentiableAt_prodVectorField
      (mdifferentiableAt_zeroSection p.1) (mdifferentiableAt_extend J F b)
    have hU0 : U p = e.symm (a, 0) := e.injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply]; dsimp only [U, e]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, extend_apply_self]; rfl)
    have hV0 : V p = e.symm (0, b) := e.injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply]; dsimp only [V, e]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, extend_apply_self]; rfl)
    rw [← hU0, ← hV0, (prod cov₁ cov₂).torsion_apply hU hV,
      TauCeti.Manifold.mlieBracket_prodVectorField_horizontal_vertical
        (mdifferentiableAt_extend I E a) (mdifferentiableAt_extend J F b)]
    apply e.injective
    rw [map_sub, map_sub, map_zero, prod_prodVectorField_apply, prod_prodVectorField_apply]
    dsimp only [U, V, e]
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    ext <;> simp
  have h_vh (a : TangentSpace J p.2) (b : TangentSpace I p.1) :
      (prod cov₁ cov₂).torsion p (e.symm (0, a)) (e.symm (b, 0)) = 0 := by
    rw [(prod cov₁ cov₂).torsion_antisymm, h_hv, neg_zero]
  rw [hu, hv]; simp [map_add, add_apply, h_hh, h_hv, h_vh, h_vv]

/-- On nonempty manifolds, `prod cov₁ cov₂` is torsion-free if and only if both `cov₁` and `cov₂`
are torsion-free. -/
theorem isTorsionFree_prod_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I (minSmoothness ℝ 2) M] [IsManifold J (minSmoothness ℝ 2) N]
    [Nonempty M] [Nonempty N]
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) :
    (prod cov₁ cov₂).IsTorsionFree ↔ cov₁.IsTorsionFree ∧ cov₂.IsTorsionFree := by
  have hI1 : IsManifold I 1 M := IsManifold.of_le (n := minSmoothness ℝ 2)
    ((show (1 : ℕ∞ω) ≤ 2 by norm_num).trans le_minSmoothness)
  have hJ1 : IsManifold J 1 N := IsManifold.of_le (n := minSmoothness ℝ 2)
    ((show (1 : ℕ∞ω) ≤ 2 by norm_num).trans le_minSmoothness)
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ isTorsionFree_prod h₁ h₂⟩
  · rw [isTorsionFree_iff] at h ⊢; intro X₁ Y₁ x₀ hX₁ hY₁; obtain ⟨y₀⟩ := ‹Nonempty N›
    have hp := congrArg (fun v ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y₀) v).1)
      (h (TauCeti.Manifold.mdifferentiableAt_prodVectorField (I := I) (J := J) (p := (x₀, y₀))
          hX₁ (mdifferentiableAt_zeroSection y₀))
        (TauCeti.Manifold.mdifferentiableAt_prodVectorField (I := I) (J := J) (p := (x₀, y₀))
          hY₁ (mdifferentiableAt_zeroSection y₀)))
    rw [map_sub, prod_prodVectorField_apply, prod_prodVectorField_apply,
      TauCeti.Manifold.mlieBracket_prodVectorField hX₁ hY₁
        (mdifferentiableAt_zeroSection y₀) (mdifferentiableAt_zeroSection y₀),
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField] at hp
    exact hp
  · rw [isTorsionFree_iff] at h ⊢; intro X₂ Y₂ y₀ hX₂ hY₂; obtain ⟨x₀⟩ := ‹Nonempty M›
    have hp := congrArg (fun v ↦ (TauCeti.Manifold.tangentSpaceProdEquiv (x₀, y₀) v).2)
      (h (TauCeti.Manifold.mdifferentiableAt_prodVectorField (I := I) (J := J) (p := (x₀, y₀))
          (mdifferentiableAt_zeroSection x₀) hX₂)
        (TauCeti.Manifold.mdifferentiableAt_prodVectorField (I := I) (J := J) (p := (x₀, y₀))
          (mdifferentiableAt_zeroSection x₀) hY₂))
    rw [map_sub, prod_prodVectorField_apply, prod_prodVectorField_apply,
      TauCeti.Manifold.mlieBracket_prodVectorField
        (mdifferentiableAt_zeroSection x₀) (mdifferentiableAt_zeroSection x₀) hX₂ hY₂,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField] at hp
    exact hp

end ProdConnection

section ProdSmoothAndFlat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]

omit [T2Space M] [T2Space N] in
private lemma prod_covariantDerivative_local_expansion
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    {σ : Π q : M × N, TangentSpace (I.prod J) q} (hσ : CMDiff ∞ (T% σ))
    (X : Π q : M × N, TangentSpace (I.prod J) q) (p₀ : M × N) :
    let e₁ := trivializationAt E (TangentSpace I) p₀.1
    let e₂ := trivializationAt F (TangentSpace J) p₀.2
    let b₁ := Module.Basis.ofVectorSpace ℝ E
    let b₂ := Module.Basis.ofVectorSpace ℝ F
    let c₁ (i : _) (q : M × N) : ℝ :=
      b₁.coord i (e₁ ⟨q.1, (TauCeti.Manifold.tangentSpaceProdEquiv q (σ q)).1⟩).2
    let c₂ (j : _) (q : M × N) : ℝ :=
      b₂.coord j (e₂ ⟨q.2, (TauCeti.Manifold.tangentSpaceProdEquiv q (σ q)).2⟩).2
    let s₁ (i : _) : Π q : M × N, TangentSpace (I.prod J) q :=
      TauCeti.Manifold.prodVectorField (e₁.localFrame b₁ i) 0
    let s₂ (j : _) : Π q : M × N, TangentSpace (I.prod J) q :=
      TauCeti.Manifold.prodVectorField 0 (e₂.localFrame b₂ j)
    ∀ᶠ q in 𝓝 p₀,
      (prod cov₁ cov₂) σ q (X q) =
        ∑ i, (c₁ i q • (prod cov₁ cov₂) (s₁ i) q (X q) + d% (c₁ i) q (X q) • s₁ i q) +
        ∑ j, (c₂ j q • (prod cov₁ cov₂) (s₂ j) q (X q) + d% (c₂ j) q (X q) • s₂ j q) := by
  classical
  intro e₁ e₂ b₁ b₂ c₁ c₂ s₁ s₂
  let eProd := trivializationAt (E × F) (TangentSpace (I.prod J)) p₀
  have hp₁ : p₀.1 ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p₀.1
  have hp₂ : p₀.2 ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) p₀.2
  let U := e₁.baseSet ×ˢ e₂.baseSet
  have hU : IsOpen U := e₁.open_baseSet.prod e₂.open_baseSet
  have hpU : p₀ ∈ U := ⟨hp₁, hp₂⟩
  have hc₁_smooth (i : _) : CMDiff[U] ∞ (c₁ i) := by
    intro q hq
    have hq' : q ∈ eProd.baseSet := hq
    have hsec_q := (eProd.contMDiffAt_section_iff hq').mp (hσ q)
    have hfst_q : ContMDiffAt (I.prod J) 𝓘(ℝ, E) ∞
        (fun z ↦ (e₁ ⟨z.1, (TauCeti.Manifold.tangentSpaceProdEquiv z (σ z)).1⟩).2) q :=
      (((ContinuousLinearMap.fst ℝ E F).contDiff.contMDiff.contMDiffAt).comp q
        hsec_q).congr_of_eventuallyEq
        (Filter.eventually_of_mem (eProd.open_baseSet.mem_nhds hq') fun z hz ↦
          (congrArg Prod.fst
            (trivializationAt_prod_apply_snd (by simpa [eProd] using hz) (σ z))).symm)
    exact ((b₁.coord i).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp q
      hfst_q).contMDiffWithinAt
  have hc₂_smooth (j : _) : CMDiff[U] ∞ (c₂ j) := by
    intro q hq
    have hq' : q ∈ eProd.baseSet := hq
    have hsec_q := (eProd.contMDiffAt_section_iff hq').mp (hσ q)
    have hsnd_q : ContMDiffAt (I.prod J) 𝓘(ℝ, F) ∞
        (fun z ↦ (e₂ ⟨z.2, (TauCeti.Manifold.tangentSpaceProdEquiv z (σ z)).2⟩).2) q :=
      (((ContinuousLinearMap.snd ℝ E F).contDiff.contMDiff.contMDiffAt).comp q
        hsec_q).congr_of_eventuallyEq
        (Filter.eventually_of_mem (eProd.open_baseSet.mem_nhds hq') fun z hz ↦
          (congrArg Prod.snd
            (trivializationAt_prod_apply_snd (by simpa [eProd] using hz) (σ z))).symm)
    exact ((b₂.coord j).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp q
      hsnd_q).contMDiffWithinAt
  have hs₁_smooth (i : _) :
      CMDiff[U] ∞ (fun q ↦ TotalSpace.mk' (E × F) q (s₁ i q)) := fun q hq ↦
    (TauCeti.Manifold.contMDiffAt_prodVectorField
      ((e₁.contMDiffOn_localFrame_baseSet ∞ b₁ i q.1 hq.1).contMDiffAt
        (e₁.open_baseSet.mem_nhds hq.1))
      (contMDiffAt_zeroSection (𝕜 := ℝ) (E := TangentSpace J) (n := ∞))).contMDiffWithinAt
  have hs₂_smooth (j : _) :
      CMDiff[U] ∞ (fun q ↦ TotalSpace.mk' (E × F) q (s₂ j q)) := fun q hq ↦
    (TauCeti.Manifold.contMDiffAt_prodVectorField
      (contMDiffAt_zeroSection (𝕜 := ℝ) (E := TangentSpace I) (n := ∞))
      ((e₂.contMDiffOn_localFrame_baseSet ∞ b₂ j q.2 hq.2).contMDiffAt
        (e₂.open_baseSet.mem_nhds hq.2))).contMDiffWithinAt
  let sum₁ : Π q : M × N, TangentSpace (I.prod J) q := ∑ i, c₁ i • s₁ i
  let sum₂ : Π q : M × N, TangentSpace (I.prod J) q := ∑ j, c₂ j • s₂ j
  have hlocal_eq : ∀ q ∈ U, σ q = (sum₁ + sum₂) q := by
    intro q hq
    apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    dsimp only [sum₁, sum₂, Pi.add_apply, s₁, s₂]
    simp only [Finset.sum_apply, Pi.smul_apply']
    conv_rhs => rw [map_add, map_sum, map_sum]
    have ht1 (i : _) : TauCeti.Manifold.tangentSpaceProdEquiv q
        (c₁ i q • TauCeti.Manifold.prodVectorField
          (e₁.localFrame b₁ i) (0 : Π y : N, TangentSpace J y) q) =
        (c₁ i q • e₁.symmL ℝ q.1 (b₁ i), 0) := by
      rw [map_smul, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
      simp only [Bundle.Trivialization.localFrame, hq.1, ↓reduceDIte, Pi.zero_apply, smul_zero,
        Prod.smul_mk]
      rw [TauCeti.Manifold.basisAt_apply b₁ hq.1 i]
    have ht2 (j : _) : TauCeti.Manifold.tangentSpaceProdEquiv q
        (c₂ j q • TauCeti.Manifold.prodVectorField
          (0 : Π x : M, TangentSpace I x) (e₂.localFrame b₂ j) q) =
        (0, c₂ j q • e₂.symmL ℝ q.2 (b₂ j)) := by
      rw [map_smul, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
      simp only [Bundle.Trivialization.localFrame, hq.2, ↓reduceDIte, Pi.zero_apply, smul_zero,
        Prod.smul_mk]
      rw [TauCeti.Manifold.basisAt_apply b₂ hq.2 j]
    simp_rw [ht1, ht2]
    have hsum1_eq : (∑ x, (c₁ x q • e₁.symmL ℝ q.1 (b₁ x), (0 : TangentSpace J q.2))) =
        (∑ x, c₁ x q • e₁.symmL ℝ q.1 (b₁ x), 0) :=
      Prod.ext Prod.fst_sum (Prod.snd_sum.trans Finset.sum_const_zero)
    have hsum2_eq : (∑ x, ((0 : TangentSpace I q.1), c₂ x q • e₂.symmL ℝ q.2 (b₂ x))) =
        (0, ∑ x, c₂ x q • e₂.symmL ℝ q.2 (b₂ x)) :=
      Prod.ext (Prod.fst_sum.trans Finset.sum_const_zero) Prod.snd_sum
    rw [hsum1_eq, hsum2_eq, Prod.mk_add_mk, add_zero, zero_add]
    refine Prod.ext ?_ ?_
    · dsimp only
      conv_lhs => rw [← e₁.symmL_continuousLinearMapAt (R := ℝ) hq.1
        ((TauCeti.Manifold.tangentSpaceProdEquiv q (σ q)).1)]
      rw [e₁.continuousLinearMapAt_apply_of_mem (R := ℝ) hq.1,
        ← b₁.sum_repr (e₁ ⟨q.1, (TauCeti.Manifold.tangentSpaceProdEquiv q (σ q)).1⟩).2, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (e₁.symmL ℝ q.1).map_smul _ _
    · dsimp only
      conv_lhs => rw [← e₂.symmL_continuousLinearMapAt (R := ℝ) hq.2
        ((TauCeti.Manifold.tangentSpaceProdEquiv q (σ q)).2)]
      rw [e₂.continuousLinearMapAt_apply_of_mem (R := ℝ) hq.2,
        ← b₂.sum_repr (e₂ ⟨q.2, (TauCeti.Manifold.tangentSpaceProdEquiv q (σ q)).2⟩).2, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (e₂.symmL ℝ q.2).map_smul _ _
  filter_upwards [hU.mem_nhds hpU] with q hq
  have hc₁_q (i : _) := (hc₁_smooth i q hq).contMDiffAt (hU.mem_nhds hq)
  have hc₂_q (j : _) := (hc₂_smooth j q hq).contMDiffAt (hU.mem_nhds hq)
  have hs₁_q (i : _) := (hs₁_smooth i q hq).contMDiffAt (hU.mem_nhds hq)
  have hs₂_q (j : _) := (hs₂_smooth j q hq).contMDiffAt (hU.mem_nhds hq)
  have hsum1_smooth : ContMDiffAt (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F)) ∞ (T% sum₁) q := by
    simpa [sum₁, Finset.sum_apply] using
      ContMDiffAt.sum_section (s := Finset.univ) fun i _ ↦ (hc₁_q i).smul_section (hs₁_q i)
  have hsum2_smooth : ContMDiffAt (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F)) ∞ (T% sum₂) q := by
    simpa [sum₂, Finset.sum_apply] using
      ContMDiffAt.sum_section (s := Finset.univ) fun j _ ↦ (hc₂_q j).smul_section (hs₂_q j)
  have hcongr := (prod cov₁ cov₂).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hσ q).mdifferentiableAt (by simp))
    ((hsum1_smooth.add_section hsum2_smooth).mdifferentiableAt (by simp))
    Filter.univ_mem (Filter.eventually_of_mem (hU.mem_nhds hq) hlocal_eq)
  rw [hcongr, (prod cov₁ cov₂).isCovariantDerivativeOnUniv.add
      (hsum1_smooth.mdifferentiableAt (by simp)) (hsum2_smooth.mdifferentiableAt (by simp))
      (mem_univ q)]
  dsimp only [sum₁, sum₂]
  have hc₁_mdiff (i : _) := (hc₁_q i).mdifferentiableAt (by simp)
  have hc₂_mdiff (j : _) := (hc₂_q j).mdifferentiableAt (by simp)
  have hs₁_mdiff (i : _) := (hs₁_q i).mdifferentiableAt (by simp)
  have hs₂_mdiff (j : _) := (hs₂_q j).mdifferentiableAt (by simp)
  rw [TauCeti.Manifold.covariantDerivative_sum (prod cov₁ cov₂).isCovariantDerivativeOnUniv
      (τ := fun i ↦ c₁ i • s₁ i) (mem_univ q) (fun i _ ↦ (hc₁_mdiff i).smul_section (hs₁_mdiff i)),
    TauCeti.Manifold.covariantDerivative_sum (prod cov₁ cov₂).isCovariantDerivativeOnUniv
      (τ := fun j ↦ c₂ j • s₂ j) (mem_univ q) (fun j _ ↦ (hc₂_mdiff j).smul_section (hs₂_mdiff j))]
  simp only [add_apply, sum_apply]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariantDerivative_smul_section_apply (prod cov₁ cov₂) (hc₁_mdiff i) (hs₁_mdiff i) (X q)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariantDerivative_smul_section_apply (prod cov₁ cov₂) (hc₂_mdiff j) (hs₂_mdiff j) (X q)]

omit [FiniteDimensional ℝ E] [T2Space M]
  [FiniteDimensional ℝ F] [T2Space N] in
private lemma contMDiffAt_mvfderiv_sec_apply
    {f : M × N → ℝ} {p₀ : M × N} (hf : ContMDiffAt (I.prod J) 𝓘(ℝ) ∞ f p₀)
    {X : Π q : M × N, TangentSpace (I.prod J) q}
    (hX : ContMDiffAt (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F)) ∞ (T% X) p₀) :
    ContMDiffAt (I.prod J) 𝓘(ℝ) ∞ (fun q ↦ d% f q (X q)) p₀ :=
  hf.mvfderiv hX (by simp)

/-- Smoothness of the product connection `prod cov₁ cov₂` when `cov₁` and `cov₂` are smooth. -/
instance instContMDiffCovariantDerivativeProd
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞] :
    ContMDiffCovariantDerivative (prod cov₁ cov₂) ∞ where
  contMDiff :=
    { contMDiff := fun {σ} hσ ↦ by
        rw [contMDiffOn_univ, TauCeti.Manifold.contMDiff_hom_iff]
        intro X hX p₀
        have hσ' : CMDiff ∞ (T% σ) := by simpa using contMDiffOn_univ.mp hσ
        let e₁ := trivializationAt E (TangentSpace I) p₀.1
        let e₂ := trivializationAt F (TangentSpace J) p₀.2
        let eProd := trivializationAt (E × F) (TangentSpace (I.prod J)) p₀
        have hp₁ : p₀.1 ∈ e₁.baseSet :=
          FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p₀.1
        have hp₂ : p₀.2 ∈ e₂.baseSet :=
          FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) p₀.2
        have hpProd : p₀ ∈ eProd.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ p₀
        let b₁ := Module.Basis.ofVectorSpace ℝ E; let b₂ := Module.Basis.ofVectorSpace ℝ F
        let U := e₁.baseSet ×ˢ e₂.baseSet
        have hU : IsOpen U := e₁.open_baseSet.prod e₂.open_baseSet
        have hpU : p₀ ∈ U := ⟨hp₁, hp₂⟩
        let c₁ (i : _) (q : M × N) : ℝ :=
          b₁.coord i (e₁ ⟨q.1, (TauCeti.Manifold.tangentSpaceProdEquiv q (σ q)).1⟩).2
        let c₂ (j : _) (q : M × N) : ℝ :=
          b₂.coord j (e₂ ⟨q.2, (TauCeti.Manifold.tangentSpaceProdEquiv q (σ q)).2⟩).2
        let s₁ (i : _) : Π q : M × N, TangentSpace (I.prod J) q :=
          TauCeti.Manifold.prodVectorField (e₁.localFrame b₁ i) 0
        let s₂ (j : _) : Π q : M × N, TangentSpace (I.prod J) q :=
          TauCeti.Manifold.prodVectorField 0 (e₂.localFrame b₂ j)
        have hc₁p (i : _) : ContMDiffAt (I.prod J) 𝓘(ℝ) ∞ (c₁ i) p₀ := by
          have hsec_p := (eProd.contMDiffAt_section_iff hpProd).mp (hσ' p₀)
          have hfst_p : ContMDiffAt (I.prod J) 𝓘(ℝ, E) ∞
              (fun z ↦ (e₁ ⟨z.1, (TauCeti.Manifold.tangentSpaceProdEquiv z (σ z)).1⟩).2) p₀ :=
            (((ContinuousLinearMap.fst ℝ E F).contDiff.contMDiff.contMDiffAt).comp p₀
              hsec_p).congr_of_eventuallyEq
              (Filter.eventually_of_mem (eProd.open_baseSet.mem_nhds hpProd) fun z hz ↦
                (congrArg Prod.fst
                  (trivializationAt_prod_apply_snd (by simpa [eProd] using hz) (σ z))).symm)
          exact (b₁.coord i).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp p₀ hfst_p
        have hc₂p (j : _) : ContMDiffAt (I.prod J) 𝓘(ℝ) ∞ (c₂ j) p₀ := by
          have hsec_p := (eProd.contMDiffAt_section_iff hpProd).mp (hσ' p₀)
          have hsnd_p : ContMDiffAt (I.prod J) 𝓘(ℝ, F) ∞
              (fun z ↦ (e₂ ⟨z.2, (TauCeti.Manifold.tangentSpaceProdEquiv z (σ z)).2⟩).2) p₀ :=
            (((ContinuousLinearMap.snd ℝ E F).contDiff.contMDiff.contMDiffAt).comp p₀
              hsec_p).congr_of_eventuallyEq
              (Filter.eventually_of_mem (eProd.open_baseSet.mem_nhds hpProd) fun z hz ↦
                (congrArg Prod.snd
                  (trivializationAt_prod_apply_snd (by simpa [eProd] using hz) (σ z))).symm)
          exact (b₂.coord j).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp p₀ hsnd_p
        have hs₁p (i : _) : ContMDiffAt (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F)) ∞ (T% (s₁ i)) p₀ :=
          TauCeti.Manifold.contMDiffAt_prodVectorField
            ((e₁.contMDiffOn_localFrame_baseSet ∞ b₁ i p₀.1 hp₁).contMDiffAt
              (e₁.open_baseSet.mem_nhds hp₁))
            (contMDiffAt_zeroSection (𝕜 := ℝ) (E := TangentSpace J) (n := ∞))
        have hs₂p (j : _) : ContMDiffAt (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F)) ∞ (T% (s₂ j)) p₀ :=
          TauCeti.Manifold.contMDiffAt_prodVectorField
            (contMDiffAt_zeroSection (𝕜 := ℝ) (E := TangentSpace I) (n := ∞))
            ((e₂.contMDiffOn_localFrame_baseSet ∞ b₂ j p₀.2 hp₂).contMDiffAt
              (e₂.open_baseSet.mem_nhds hp₂))
        have hX_sec := (eProd.contMDiffAt_section_iff hpProd).mp (hX p₀)
        have hXq₁ : ContMDiffAt (I.prod J) (I.prod 𝓘(ℝ, E)) ∞ (fun q : M × N ↦
            TotalSpace.mk' E q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1) p₀ :=
          (e₁.contMDiffAt_iff (e₁.mem_source.mpr hp₁)).mpr ⟨contMDiffAt_fst (I := I) (J := J),
            (((ContinuousLinearMap.fst ℝ E F).contDiff.contMDiff.contMDiffAt).comp p₀
              hX_sec).congr_of_eventuallyEq
              (Filter.eventually_of_mem (eProd.open_baseSet.mem_nhds hpProd) fun q hq ↦
                (congrArg Prod.fst
                  (trivializationAt_prod_apply_snd (by simpa [eProd] using hq) (X q))).symm)⟩
        have hXq₂ : ContMDiffAt (I.prod J) (J.prod 𝓘(ℝ, F)) ∞ (fun q : M × N ↦
            TotalSpace.mk' F q.2 (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).2) p₀ :=
          (e₂.contMDiffAt_iff (e₂.mem_source.mpr hp₂)).mpr ⟨contMDiffAt_snd (I := I) (J := J),
            (((ContinuousLinearMap.snd ℝ E F).contDiff.contMDiff.contMDiffAt).comp p₀
              hX_sec).congr_of_eventuallyEq
              (Filter.eventually_of_mem (eProd.open_baseSet.mem_nhds hpProd) fun q hq ↦
                (congrArg Prod.snd
                  (trivializationAt_prod_apply_snd (by simpa [eProd] using hq) (X q))).symm)⟩
        have hterm₁ (i : _) : ContMDiffAt (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F)) ∞
            (fun q ↦ TotalSpace.mk' (E × F) q
              (c₁ i q • (prod cov₁ cov₂) (s₁ i) q (X q) + d% (c₁ i) q (X q) • s₁ i q)) p₀ := by
          have hcov_on := (cov₁.contMDiffCovariantDerivativeOn_of_isOpen e₁.open_baseSet).contMDiff
            (k := ∞) (e₁.contMDiffOn_localFrame_baseSet ∞ b₁ i)
          have hcov_q := (hcov_on.comp (contMDiffOn_fst (I := I) (J := J) (s := U))
            (fun q hq ↦ hq.1)).contMDiffAt (hU.mem_nhds hpU)
          have hcov₁_loc : ContMDiffAt (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F)) ∞
              (fun q ↦ TotalSpace.mk' (E × F) q ((prod cov₁ cov₂) (s₁ i) q (X q))) p₀ := by
            refine (eProd.contMDiffAt_section_iff hpProd).mpr ?_
            have h1 := ((e₁.contMDiffAt_iff (e₁.mem_source.mpr hp₁)).mp
              (hcov_q.clm_bundle_apply hXq₁)).2
            refine (h1.prodMk_space (contMDiffAt_const (c := (0 : F)))).congr_of_eventuallyEq
              (Filter.eventually_of_mem (eProd.open_baseSet.mem_nhds hpProd) fun q hq ↦ ?_)
            dsimp only; rw [trivializationAt_prod_apply_snd (by simpa [eProd] using hq)]
            have hprod := prod_prodVectorField_apply cov₁ cov₂ (e₁.localFrame b₁ i) 0 q (X q)
            have h2' := congrArg Prod.snd hprod
            rw [cov₂.isCovariantDerivativeOnUniv.zero] at h2'
            have hq₂ : q.2 ∈ e₂.baseSet :=
              (by simpa [eProd, e₁, e₂] using hq : q.1 ∈ e₁.baseSet ∧ q.2 ∈ e₂.baseSet).2
            exact Prod.ext (congrArg (fun u ↦ (e₁ ⟨q.1, u⟩).2) (congrArg Prod.fst hprod))
              ((congrArg (fun v ↦ (e₂ ⟨q.2, v⟩).2) h2').trans
                ((congrFun (e₂.coe_linearMapAt_of_mem (R := ℝ) hq₂) 0).symm.trans (map_zero _)))
          exact ((hc₁p i).smul_section hcov₁_loc).add_section
            ((contMDiffAt_mvfderiv_sec_apply (hc₁p i) (hX p₀)).smul_section (hs₁p i))
        have hterm₂ (j : _) : ContMDiffAt (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F)) ∞
            (fun q ↦ TotalSpace.mk' (E × F) q
              (c₂ j q • (prod cov₁ cov₂) (s₂ j) q (X q) + d% (c₂ j) q (X q) • s₂ j q)) p₀ := by
          have hcov_on := (cov₂.contMDiffCovariantDerivativeOn_of_isOpen e₂.open_baseSet).contMDiff
            (k := ∞) (e₂.contMDiffOn_localFrame_baseSet ∞ b₂ j)
          have hcov_q := (hcov_on.comp (contMDiffOn_snd (I := I) (J := J) (s := U))
            (fun q hq ↦ hq.2)).contMDiffAt (hU.mem_nhds hpU)
          have hcov₂_loc : ContMDiffAt (I.prod J) ((I.prod J).prod 𝓘(ℝ, E × F)) ∞
              (fun q ↦ TotalSpace.mk' (E × F) q ((prod cov₁ cov₂) (s₂ j) q (X q))) p₀ := by
            refine (eProd.contMDiffAt_section_iff hpProd).mpr ?_
            have h2 := ((e₂.contMDiffAt_iff (e₂.mem_source.mpr hp₂)).mp
              (hcov_q.clm_bundle_apply hXq₂)).2
            refine ((contMDiffAt_const (c := (0 : E))).prodMk_space h2).congr_of_eventuallyEq
              (Filter.eventually_of_mem (eProd.open_baseSet.mem_nhds hpProd) fun q hq ↦ ?_)
            dsimp only; rw [trivializationAt_prod_apply_snd (by simpa [eProd] using hq)]
            have hprod := prod_prodVectorField_apply cov₁ cov₂ 0 (e₂.localFrame b₂ j) q (X q)
            have h1' := congrArg Prod.fst hprod
            rw [cov₁.isCovariantDerivativeOnUniv.zero] at h1'
            have hq₁ : q.1 ∈ e₁.baseSet :=
              (by simpa [eProd, e₁, e₂] using hq : q.1 ∈ e₁.baseSet ∧ q.2 ∈ e₂.baseSet).1
            exact Prod.ext ((congrArg (fun u ↦ (e₁ ⟨q.1, u⟩).2) h1').trans
              ((congrFun (e₁.coe_linearMapAt_of_mem (R := ℝ) hq₁) 0).symm.trans (map_zero _)))
              (congrArg (fun v ↦ (e₂ ⟨q.2, v⟩).2) (congrArg Prod.snd hprod))
          exact ((hc₂p j).smul_section hcov₂_loc).add_section
            ((contMDiffAt_mvfderiv_sec_apply (hc₂p j) (hX p₀)).smul_section (hs₂p j))
        exact ((ContMDiffAt.sum_section (s := Finset.univ) fun i _ ↦ hterm₁ i).add_section
          (ContMDiffAt.sum_section (s := Finset.univ) fun j _ ↦ hterm₂ j)).congr_of_eventuallyEq
          ((prod_covariantDerivative_local_expansion cov₁ cov₂ hσ' X p₀).mono fun _ hq ↦ by
            dsimp only [Pi.add_apply, Finset.sum_apply]; rw [hq]) }

/-- A smooth affine connection on the tangent bundle is **flat** if its pointwise curvature tensor
vanishes identically (`cov.curvatureTensor = 0`). -/
def IsFlat (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] : Prop := cov.curvatureTensor = 0

lemma isFlat_def (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] : IsFlat cov ↔ cov.curvatureTensor = 0 := by rfl

@[grind =]
lemma isFlat_iff_apply (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    IsFlat cov ↔ ∀ (x : M) (u v w : TangentSpace I x), cov.curvatureTensor x u v w = 0 := by
  rw [isFlat_def]; exact ⟨fun h x u v w ↦ by simp [h], fun h ↦ by ext x u v w; exact h x u v w⟩

omit [T2Space M] [T2Space N] in
/-- The curvature operator of `prod cov₁ cov₂` on smooth product vector fields splits factor by
factor: `R^{M × N}((X₁, X₂), (Y₁, Y₂))(Z₁, Z₂) = (R^M(X₁, Y₁)Z₁, R^N(X₂, Y₂)Z₂)`. -/
theorem curvatureOperator_prod_prodVectorField
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    {X₁ Y₁ Z₁ : Π x : M, TangentSpace I x} {X₂ Y₂ Z₂ : Π y : N, TangentSpace J y}
    (hX₁ : CMDiff ∞ (T% X₁)) (hY₁ : CMDiff ∞ (T% Y₁)) (_hZ₁ : CMDiff ∞ (T% Z₁))
    (hX₂ : CMDiff ∞ (T% X₂)) (hY₂ : CMDiff ∞ (T% Y₂)) (_hZ₂ : CMDiff ∞ (T% Z₂)) :
    (prod cov₁ cov₂).curvatureOperator (TauCeti.Manifold.prodVectorField X₁ X₂)
        (TauCeti.Manifold.prodVectorField Y₁ Y₂) (TauCeti.Manifold.prodVectorField Z₁ Z₂) =
      TauCeti.Manifold.prodVectorField
        (cov₁.curvatureOperator X₁ Y₁ Z₁) (cov₂.curvatureOperator X₂ Y₂ Z₂) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (by simp : minSmoothness ℝ 2 ≤ ∞)
  have : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (by simp : minSmoothness ℝ 2 ≤ ∞)
  have hd {W₁ : Π x : M, TangentSpace I x} {W₂ : Π y : N, TangentSpace J y}
      (h₁ : CMDiff ∞ (T% W₁)) (h₂ : CMDiff ∞ (T% W₂)) (p : M × N) :
      MDiffAt (T% W₁) p.1 ∧ MDiffAt (T% W₂) p.2 :=
    ⟨(h₁ p.1).mdifferentiableAt (by simp), (h₂ p.2).mdifferentiableAt (by simp)⟩
  have hcov (W₁ : Π x : M, TangentSpace I x) (W₂ : Π y : N, TangentSpace J y) :
      (fun q ↦ (prod cov₁ cov₂) (TauCeti.Manifold.prodVectorField Z₁ Z₂) q
          (TauCeti.Manifold.prodVectorField W₁ W₂ q)) =
        TauCeti.Manifold.prodVectorField (I := I) (J := J)
          (fun x ↦ cov₁ Z₁ x (W₁ x)) (fun y ↦ cov₂ Z₂ y (W₂ y)) := by
    funext q; apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    rw [prod_prodVectorField_apply, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  funext p; apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
  rw [curvatureOperator_apply, hcov X₁ X₂, hcov Y₁ Y₂,
    TauCeti.Manifold.mlieBracket_prodVectorField (hd hX₁ hX₂ p).1 (hd hY₁ hY₂ p).1
      (hd hX₁ hX₂ p).2 (hd hY₁ hY₂ p).2,
    map_sub, map_sub, prod_prodVectorField_apply, prod_prodVectorField_apply,
    prod_prodVectorField_apply]
  simp only [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, curvatureOperator_apply,
    Prod.mk_sub_mk]

/-- **Pointwise curvature tensor of a product connection**:
`R^{M × N}((u₁, u₂), (v₁, v₂))(w₁, w₂) = (R^M(u₁, v₁)w₁, R^N(u₂, v₂)w₂)`. -/
theorem tangentSpaceProdEquiv_curvatureTensor_prod
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (p : M × N) (u v w : TangentSpace (I.prod J) p) :
    TauCeti.Manifold.tangentSpaceProdEquiv p ((prod cov₁ cov₂).curvatureTensor p u v w) =
      (cov₁.curvatureTensor p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).1,
        cov₂.curvatureTensor p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).2) := by
  have : ContMDiffCovariantDerivative (prod cov₁ cov₂) ∞ :=
    instContMDiffCovariantDerivativeProd cov₁ cov₂
  set e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
  obtain ⟨X₁, hX₁, hX₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e u).1
  obtain ⟨X₂, hX₂, hX₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e u).2
  obtain ⟨Y₁, hY₁, hY₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e v).1
  obtain ⟨Y₂, hY₂, hY₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e v).2
  obtain ⟨Z₁, hZ₁, hZ₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e w).1
  obtain ⟨Z₂, hZ₂, hZ₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e w).2
  have hvalue {W₁ : Π x : M, TangentSpace I x} {W₂ : Π y : N, TangentSpace J y}
      {t : TangentSpace (I.prod J) p} (h₁ : W₁ p.1 = (e t).1) (h₂ : W₂ p.2 = (e t).2) :
      TauCeti.Manifold.prodVectorField W₁ W₂ p = t := by
    apply e.injective; rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, h₁, h₂]
  rw [← hvalue hX₁p hX₂p, ← hvalue hY₁p hY₂p, ← hvalue hZ₁p hZ₂p,
    curvatureTensor_apply _ p (TauCeti.Manifold.contMDiff_prodVectorField hX₁ hX₂)
      (TauCeti.Manifold.contMDiff_prodVectorField hY₁ hY₂)
      (TauCeti.Manifold.contMDiff_prodVectorField hZ₁ hZ₂),
    curvatureOperator_prod_prodVectorField cov₁ cov₂ hX₁ hY₁ hZ₁ hX₂ hY₂ hZ₂]
  simp only [e, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
    curvatureTensor_apply _ _ hX₁ hY₁ hZ₁, curvatureTensor_apply _ _ hX₂ hY₂ hZ₂]

/-- **Flatness of a product connection**: on nonempty smooth manifolds, `prod cov₁ cov₂` is flat
if and only if both `cov₁` and `cov₂` are flat. -/
theorem isFlat_prod_iff
    (cov₁ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (cov₂ : _root_.CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    [Nonempty M] [Nonempty N] :
    IsFlat (prod cov₁ cov₂) ↔ IsFlat cov₁ ∧ IsFlat cov₂ := by
  have : ContMDiffCovariantDerivative (prod cov₁ cov₂) ∞ :=
    instContMDiffCovariantDerivativeProd cov₁ cov₂
  rw [isFlat_iff_apply, isFlat_iff_apply, isFlat_iff_apply]
  refine ⟨fun h ↦ ⟨fun x u v w ↦ ?_, fun y u v w ↦ ?_⟩, fun ⟨h₁, h₂⟩ p u v w ↦ ?_⟩
  · obtain ⟨y⟩ := ‹Nonempty N›
    set e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) (x, y)
    have hp := congrArg Prod.fst (tangentSpaceProdEquiv_curvatureTensor_prod cov₁ cov₂ (x, y)
      (e.symm (u, 0)) (e.symm (v, 0)) (e.symm (w, 0)))
    rw [h] at hp; simpa [e, TauCeti.Manifold.tangentSpaceProdEquiv_apply] using hp.symm
  · obtain ⟨x⟩ := ‹Nonempty M›
    set e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := J) (x, y)
    have hp := congrArg Prod.snd (tangentSpaceProdEquiv_curvatureTensor_prod cov₁ cov₂ (x, y)
      (e.symm (0, u)) (e.symm (0, v)) (e.symm (0, w)))
    rw [h] at hp; simpa [e, TauCeti.Manifold.tangentSpaceProdEquiv_apply] using hp.symm
  · apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_curvatureTensor_prod, h₁, h₂, map_zero]; rfl

end ProdSmoothAndFlat
end PaperLib.CovariantDerivative
