module

public import PaperLib.AlgebraicTopology.SimplicialSet.MinimalKan
public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationEquiv
public import PaperLib.GroupTheory.Semigroup.EnvelopingGroup
public import PaperLib.GroupTheory.Semigroup.Monogenic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Order.Hom.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

import PaperLib.AlgebraicTopology.ClassifyingSpace.CellPeelLoop
import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationCell
import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationNorm
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
import TauCeti.AlgebraicTopology.Homotopy.SingularSet
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid
import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Homotopy.Path

/-!
# Fundamental Group of the Classifying Space of a Monoid (McDuff's Lemma 1)

This module proves **McDuff's Lemma 1**: for every monoid $M$, the geometric realization
$|N(\mathrm{SingleObj}\,M)|$ of the nerve of $M$ is path-connected and its fundamental group at
the canonical basepoint is canonically isomorphic to the universal enveloping group
$\mathcal{G}(M)$ (`Semigroup.EnvelopingGroup M`):
\[
  \pi_1\bigl(|N(\mathrm{SingleObj}\,M)|, x_0\bigr) \simeq^* \mathcal{G}(M).
\]
As consequences, we prove:
- For aperiodic monoids (`Monoid.IsAperiodic`), $\mathcal{G}(M)$ is trivial and
  $|N(\mathrm{SingleObj}\,M)|$ is simply connected.
- For finite monoids $M$, $\eta_M : M \to \mathcal{G}(M)$ is surjective, so $\mathcal{G}(M)$ and
  every $\pi_1(|N(\mathrm{SingleObj}\,M)|, x)$ are finite.
- Nontrivial witnesses: `Multiplicative (ZMod 2)` (nontrivial $\pi_1$) and `Fin 2 →o Fin 2`
  (nontrivial finite aperiodic monoid with simply connected classifying space).

## Main declarations

- `monoidClassifyingSpaceBasepoint`, `instPathConnectedSpaceNerveSingleObj`,
  `monoidClassifyingSpaceLoop`, `monoidClassifyingSpaceLoopClass`.
- `envelopingGroupToFundamentalGroup`, `monoidClassifyingSpaceFundamentalGroupMulEquiv`.
- `Monoid.IsAperiodic`, `Monoid.IsAperiodic.subsingleton_envelopingGroup`,
  `Monoid.IsAperiodic.simplyConnectedSpace_nerve`.
- `Semigroup.EnvelopingGroup.surjective_ofMonoidHom_of_finite`,
  `Semigroup.EnvelopingGroup.instFiniteOfFinite`, `instFiniteFundamentalGroupNerveSingleObj`.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial SSet Convexity Topology
open scoped unitInterval Topology.Homotopy

universe u

/-! ### 1. Basepoint, Path-Connectedness, and Canonical Loops on `|nerve (SingleObj M)|` -/

section BasepointAndLoops

variable (M : Type u) [Monoid M]

/-- The canonical basepoint $x_0$ of $|N(\mathrm{SingleObj}\,M)|$. -/
noncomputable def monoidClassifyingSpaceBasepoint : |nerve (SingleObj M)| :=
  SSet.toTopObjMk (nerveEquiv.symm (SingleObj.star M)) default

/-- Definitional expansion of `monoidClassifyingSpaceBasepoint`. -/
lemma monoidClassifyingSpaceBasepoint_def :
    monoidClassifyingSpaceBasepoint M =
      SSet.toTopObjMk (nerveEquiv.symm (SingleObj.star M)) default := rfl

/-- `monoidClassifyingSpaceBasepoint M` agrees with `SSet.toTopPoint` of the unique `0`-simplex. -/
lemma monoidClassifyingSpaceBasepoint_eq_toTopPoint :
    monoidClassifyingSpaceBasepoint M =
      SSet.toTopPoint (X := nerve (SingleObj M)) (nerveEquiv.symm (SingleObj.star M)) := by
  let v₀ : (nerve (SingleObj M)) _⦋0⦌ := nerveEquiv.symm (SingleObj.star M)
  have h0 : SSet.toTopPoint (stdSimplex.obj₀Equiv.{u}.symm 0) =
      SSet.toTopObjMk (stdSimplex.obj₀Equiv.{u}.symm 0) default :=
    (SimplexCategory.toTopHomeo ⦋0⦌).injective (Subsingleton.elim _ _)
  have hb :
      (SSet.yonedaEquiv.symm v₀).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.{u}.symm 0) = v₀ := by
    have h1 : stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1) =
        stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
      stdSimplex.objEquiv.injective (by ext j; fin_cases j; rfl)
    rw [h1, SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id, CategoryTheory.Functor.map_id,
      types_id_apply]
  change SSet.toTopObjMk v₀ default = SSet.toTopPoint v₀
  rw [← hb, ← SSet.toTop_map_toTopPoint, ← SSet.toTop_map_toTopObjMk, h0]

private lemma subsingleton_nerve_singleObj_zero : Subsingleton ((nerve (SingleObj M)) _⦋0⦌) :=
  nerveEquiv.injective.subsingleton

/-- The classifying space $|N(\mathrm{SingleObj}\,M)|$ of any monoid $M$ is path-connected. -/
instance instPathConnectedSpaceNerveSingleObj : PathConnectedSpace |nerve (SingleObj M)| := by
  have := subsingleton_nerve_singleObj_zero M
  have : Subsingleton (SSet.π₀ (nerve (SingleObj M))) := ⟨fun a b ↦ by
    induction a using SSet.π₀.rec with | mk x =>
    induction b using SSet.π₀.rec with | mk y =>
    exact congrArg SSet.π₀.mk (Subsingleton.elim x y)⟩
  have : Subsingleton (ZerothHomotopy |nerve (SingleObj M)|) :=
    (SSet.π₀EquivZerothHomotopy (nerve (SingleObj M))).symm.injective.subsingleton
  exact ⟨⟨monoidClassifyingSpaceBasepoint M⟩, fun x y ↦
    Quotient.exact (Subsingleton.elim (ZerothHomotopy.mk x) (ZerothHomotopy.mk y))⟩

variable {M}

/-- The $1$-simplex of `nerve (SingleObj M)` corresponding to $m \in M$. -/
def monoidNerveEdge (m : M) : (nerve (SingleObj M)) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) m

/-- Definitional expansion of `monoidNerveEdge`. -/
lemma monoidNerveEdge_def (m : M) :
    monoidNerveEdge m =
      ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) m := rfl

private lemma homeomorphI_symm_zero :
    StdSimplex.homeomorphI.symm (0 : I) = StdSimplex.map (SimplexCategory.δ (1 : Fin 2)) default :=
  StdSimplex.homeomorphI.injective (by
    rw [Homeomorph.apply_symm_apply]; exact (StdSimplex.homeomorphI_map_succAbove_one _).symm)

private lemma homeomorphI_symm_one :
    StdSimplex.homeomorphI.symm (1 : I) = StdSimplex.map (SimplexCategory.δ (0 : Fin 2)) default :=
  StdSimplex.homeomorphI.injective (by
    rw [Homeomorph.apply_symm_apply]; exact (StdSimplex.homeomorphI_map_succAbove_zero _).symm)

/-- The canonical loop $\gamma_m$ at `monoidClassifyingSpaceBasepoint M` traced by `m : M`. -/
noncomputable def monoidClassifyingSpaceLoop (m : M) :
    Path (monoidClassifyingSpaceBasepoint M) (monoidClassifyingSpaceBasepoint M) where
  toFun t := SSet.toTopObjMk (monoidNerveEdge m) (StdSimplex.homeomorphI.symm t)
  continuous_toFun :=
    (SSet.continuous_toTopObjMk (monoidNerveEdge m)).comp StdSimplex.homeomorphI.symm.continuous
  source' := by
    rw [homeomorphI_symm_zero, ← SSet.toTopObjMk_map]
    have := subsingleton_nerve_singleObj_zero M
    exact congrArg (fun v ↦ SSet.toTopObjMk v default) (Subsingleton.elim _ _)
  target' := by
    rw [homeomorphI_symm_one, ← SSet.toTopObjMk_map]
    have := subsingleton_nerve_singleObj_zero M
    exact congrArg (fun v ↦ SSet.toTopObjMk v default) (Subsingleton.elim _ _)

/-- The canonical loop `monoidClassifyingSpaceLoop m` evaluated at `t`. -/
@[simp]
lemma monoidClassifyingSpaceLoop_apply (m : M) (t : I) :
    monoidClassifyingSpaceLoop m t =
      SSet.toTopObjMk (monoidNerveEdge m) (StdSimplex.homeomorphI.symm t) := rfl

/-- The loop class of `monoidClassifyingSpaceLoop m` in `FundamentalGroup`. -/
noncomputable def monoidClassifyingSpaceLoopClass (m : M) :
    FundamentalGroup |nerve (SingleObj M)| (monoidClassifyingSpaceBasepoint M) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (monoidClassifyingSpaceLoop m))

/-! ### 2. Homomorphism `EnvelopingGroup M →* FundamentalGroup |nerve (SingleObj M)| x₀` -/

private lemma ofCube_one_eq_homeomorphI_symm (t : I^(Fin 1)) :
    StdSimplex.ofCube 1 t = StdSimplex.homeomorphI.symm (t 0) :=
  StdSimplex.homeomorphI.injective (by
    rw [Homeomorph.apply_symm_apply, StdSimplex.homeomorphI_apply_eq_mk]
    exact Subtype.ext (StdSimplex.ofCube_one_weights_one t))

/-- The canonical loop map `m ↦ [γ_m]` is multiplicative: `[γ_{a * b}] = [γ_a] * [γ_b]`. -/
lemma monoidClassifyingSpaceLoopClass_mul (a b : M) :
    monoidClassifyingSpaceLoopClass (a * b) =
      monoidClassifyingSpaceLoopClass a * monoidClassifyingSpaceLoopClass b := by
  let x₀ := monoidClassifyingSpaceBasepoint M
  have := subsingleton_nerve_singleObj_zero M
  let mkLoop (m : M) : {φ : C(StdSimplex ℝ (Fin 2), |nerve (SingleObj M)|) //
      ∀ (i : Fin 2) (z : StdSimplex ℝ (Fin 1)), φ (z.map i.succAbove) = x₀} :=
    ⟨⟨SSet.toTopObjMk (monoidNerveEdge m), SSet.continuous_toTopObjMk _⟩, fun i z ↦ by
      change SSet.toTopObjMk (monoidNerveEdge m) (StdSimplex.map (SimplexCategory.δ i) z) =
        SSet.toTopObjMk (nerveEquiv.symm (SingleObj.star M)) default
      rw [← SSet.toTopObjMk_map, Subsingleton.elim z default]
      exact congrArg (fun v ↦ SSet.toTopObjMk v default) (Subsingleton.elim _ _)⟩
  let s₂ : (nerve (SingleObj M)) _⦋2⦌ :=
    ComposableArrows.mk₂ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M)
      (X₂ := SingleObj.star M) b a
  let τ : C(StdSimplex ℝ (Fin 3), |nerve (SingleObj M)|) :=
    ⟨SSet.toTopObjMk s₂, SSet.continuous_toTopObjMk s₂⟩
  have hface {i : Fin 3} {m : M} (h : (nerve (SingleObj M)).δ i s₂ = monoidNerveEdge m)
      (z : StdSimplex ℝ (Fin 2)) : τ (z.map i.succAbove) = (mkLoop m).1 z := by
    change SSet.toTopObjMk s₂ (StdSimplex.map (SimplexCategory.δ i) z) = _
    rw [← SSet.toTopObjMk_map]; exact congrArg (fun e ↦ SSet.toTopObjMk e z) h
  have hδ1 : (nerve (SingleObj M)).δ 1 s₂ = monoidNerveEdge (a * b) := by
    rw [nerve.δ₁_mk₂_eq]; rfl
  have hhom := GenLoop.homotopic_simplexEquiv_transAt_last (n := 0)
    (φ := mkLoop b) (ψ := mkLoop a) (χ := mkLoop (a * b)) τ
    (fun j hj _ ↦ absurd hj (Fin.not_lt_zero j)) (hface (nerve.δ₀_mk₂_eq _ _))
    (hface hδ1) (hface (nerve.δ₂_mk₂_eq _ _))
  let gLoop (m : M) : HomotopyGroup (Fin 1) |nerve (SingleObj M)| x₀ :=
    Quotient.mk (GenLoop.Homotopic.setoid (Fin 1) x₀) (GenLoop.simplexEquiv _ x₀ 1 (mkLoop m))
  have hpi1 : gLoop (a * b) = gLoop a * gLoop b := by
    rw [show gLoop a * gLoop b = Quotient.mk (GenLoop.Homotopic.setoid (Fin 1) x₀)
      (GenLoop.transAt (0 : Fin 1) (GenLoop.simplexEquiv _ x₀ 1 (mkLoop b))
        (GenLoop.simplexEquiv _ x₀ 1 (mkLoop a))) from HomotopyGroup.mul_spec (i := (0 : Fin 1))]
    exact Quotient.sound hhom
  have hval (m : M) :
      HomotopyGroup.pi1MulEquivFundamentalGroup (gLoop m) = monoidClassifyingSpaceLoopClass m := by
    refine CategoryTheory.End.ext (congrArg Path.Homotopic.Quotient.mk ?_); ext t
    change (GenLoop.simplexEquiv _ x₀ 1 (mkLoop m)) (fun _ ↦ t) = _
    rw [GenLoop.simplexEquiv_apply, ofCube_one_eq_homeomorphI_symm]; rfl
  have hcongr := congrArg HomotopyGroup.pi1MulEquivFundamentalGroup hpi1
  rw [map_mul, hval (a * b), hval a, hval b] at hcongr; exact hcongr

end BasepointAndLoops

section HomomorphismAndLeftInverse

/-- The canonical group homomorphism
$\varphi_M : \mathcal{G}(M) \to^* \pi_1(|N(\mathrm{SingleObj}\,M)|, x_0)$
sending `Semigroup.EnvelopingGroup.of m` to the loop class `[γ_m]`. -/
noncomputable def envelopingGroupToFundamentalGroup (M : Type u) [Monoid M] :
    Semigroup.EnvelopingGroup M →*
      FundamentalGroup |nerve (SingleObj M)| (monoidClassifyingSpaceBasepoint M) :=
  Semigroup.EnvelopingGroup.lift
    { toFun := monoidClassifyingSpaceLoopClass
      map_mul' := monoidClassifyingSpaceLoopClass_mul }

/-- `envelopingGroupToFundamentalGroup M` sends `of m` to `monoidClassifyingSpaceLoopClass m`. -/
@[simp]
lemma envelopingGroupToFundamentalGroup_of {M : Type u} [Monoid M] (m : M) :
    envelopingGroupToFundamentalGroup M (Semigroup.EnvelopingGroup.of m) =
      monoidClassifyingSpaceLoopClass m :=
  Semigroup.EnvelopingGroup.lift_of _ m

/-! ### 3. Left Inverse `FundamentalGroup |nerve (SingleObj M)| x₀ →* EnvelopingGroup M` -/

private instance instIsGroupoidSingleObj (G : Type u) [Group G] : IsGroupoid (SingleObj G) :=
  ⟨fun f ↦ ⟨⟨f⁻¹, inv_mul_cancel f, mul_inv_cancel f⟩⟩⟩

private lemma unit_app_zero_eq (K : SSet.{u}) (v : K _⦋0⦌) :
    (sSetTopAdj.unit.app K).app (op ⦋0⦌) v =
      TopCat.toSSetObj₀Equiv.symm (SSet.toTopPoint v) := by
  apply TopCat.toSSetObj₀Equiv.injective; rw [Equiv.apply_symm_apply]
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have h0 : TopCat.toSSetObj₀Equiv
      ((sSetTopAdj.unit.app (Δ[0] : SSet.{u})).app (op ⦋0⦌) v₀) = SSet.toTopPoint v₀ :=
    ⦋0⦌.toTopHomeo.injective (Subsingleton.elim _ _)
  let f : (Δ[0] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm v
  have hfx : f.app (op ⦋0⦌) v₀ = v := Equiv.apply_symm_apply SSet.yonedaEquiv v
  have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app (sSetTopAdj.unit.naturality f) _) v₀
  dsimp at hnat; rw [← hfx, ← SSet.toTop_map_toTopPoint f v₀, ← h0, hnat]; rfl

private lemma mapOfEq_fromPath_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (γ : Path x₀ x₀) (δ : Path y₀ y₀)
    (h : ∀ t, f (γ t) = δ t) :
    FundamentalGroup.mapOfEq f hf (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) := by
  refine CategoryTheory.End.ext ?_; rw [FundamentalGroup.mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk γ).map f).cast hf.symm hf.symm = _
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (by ext t; exact h t)

/-- For a group `G`, the canonical isomorphism
$\pi_1(|N(\mathrm{SingleObj}\,G)|, x_0) \simeq^* G$. -/
private noncomputable def groupClassifyingSpaceFundamentalGroupMulEquiv (G : Type u) [Group G] :
    FundamentalGroup |nerve (SingleObj G)| (monoidClassifyingSpaceBasepoint G) ≃* G := by
  let K : SSet.{u} := nerve (SingleObj G)
  have hKan : KanComplex K := nerve.kanComplex
  let uK : K ⟶ TopCat.toSSet.obj |K| := sSetTopAdj.unit.app K
  let v₀ : K _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  let x₀ := monoidClassifyingSpaceBasepoint G
  have hη_v₀ : uK.app (op ⦋0⦌) v₀ = TopCat.toSSetObj₀Equiv.symm x₀ := by
    have hx₀ : x₀ = SSet.toTopPoint v₀ := monoidClassifyingSpaceBasepoint_eq_toTopPoint G
    rw [hx₀]; exact unit_app_zero_eq K v₀
  have hWE : IsWeakHomotopyEquivalence uK := isWeakHomotopyEquivalence_sSetTopAdj_unit K
  have hbij : Function.Bijective (KanComplex.π.mapHom (n := 0) uK hη_v₀) := by
    rw [show ⇑(KanComplex.π.mapHom (n := 0) uK hη_v₀) =
      KanComplex.π.map (n := 1) uK hη_v₀ from funext (KanComplex.π.mapHom_apply uK hη_v₀)]
    exact bijective_π_map_congr_pub uK rfl hη_v₀
      ((bijective_π_of_isWeakHomotopyEquivalence uK).2 0 v₀)
  exact MulEquiv.unop
    ((MulEquiv.op (HomotopyGroup.pi1MulEquivFundamentalGroup (X := |K|) (x := x₀))).symm.trans
      ((TopCat.toSSetPiMulEquivHomotopyGroupMulOpposite |K| x₀ 0).symm.trans
        ((MulEquiv.ofBijective _ hbij).symm.trans (nerve.singleObjπ₁MulEquivMulOpposite G))))

private lemma groupClassifyingSpaceFundamentalGroupMulEquiv_loopClass (G : Type u) [Group G]
    (g : G) :
    groupClassifyingSpaceFundamentalGroupMulEquiv G (monoidClassifyingSpaceLoopClass g) = g := by
  let K : SSet.{u} := nerve (SingleObj G)
  have hKan : KanComplex K := nerve.kanComplex
  let uK : K ⟶ TopCat.toSSet.obj |K| := sSetTopAdj.unit.app K
  let v₀ : K _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  let x₀ := monoidClassifyingSpaceBasepoint G
  have hη_v₀ : uK.app (op ⦋0⦌) v₀ = TopCat.toSSetObj₀Equiv.symm x₀ := by
    have hx₀ : x₀ = SSet.toTopPoint v₀ := monoidClassifyingSpaceBasepoint_eq_toTopPoint G
    rw [hx₀]; exact unit_app_zero_eq K v₀
  let p : K.PtSimplex 1 v₀ := (nerve.singleObjPtSimplex₁Equiv G).symm g
  have hp_img : TopCat.toSSetPiEquivHomotopyGroup |K| x₀ 0
      (KanComplex.π.map (n := 1) uK hη_v₀ (KanComplex.π.mk p)) =
      HomotopyGroup.pi1MulEquivFundamentalGroup.symm (monoidClassifyingSpaceLoopClass g) := by
    apply HomotopyGroup.pi1MulEquivFundamentalGroup.injective
    rw [MulEquiv.apply_symm_apply, KanComplex.π.map_mk, TopCat.toSSetPiEquivHomotopyGroup_mk]
    refine CategoryTheory.End.ext (congrArg Path.Homotopic.Quotient.mk ?_); ext t
    have hpy : SSet.yonedaEquiv p.map = monoidNerveEdge g := by
      rw [nerve.singleObjPtSimplex₁Equiv_symm_apply_map, Equiv.apply_symm_apply]; rfl
    change (GenLoop.simplexEquiv |K| x₀ 1 (TopCat.ptSimplexEquiv |K| x₀ 0
      (p.comp (RelativeMorphism.ofSimplex₀ uK v₀ _ hη_v₀) (by simp)))) (fun _ ↦ t) = _
    rw [GenLoop.simplexEquiv_apply, TopCat.coe_ptSimplexEquiv_apply, ofCube_one_eq_homeomorphI_symm]
    change (|K|.toSSetObjEquiv (op ⦋1⦌)) (SSet.yonedaEquiv (p.map ≫ uK)) _ = _
    rw [SSet.yonedaEquiv_comp, hpy]
    exact (SSet.toTopObjMk_def (monoidNerveEdge g) (StdSimplex.homeomorphI.symm t)).symm
  have hkey : (groupClassifyingSpaceFundamentalGroupMulEquiv G).symm g =
      monoidClassifyingSpaceLoopClass g := by
    dsimp only [groupClassifyingSpaceFundamentalGroupMulEquiv]
    change MulOpposite.unop ((MulEquiv.op (HomotopyGroup.pi1MulEquivFundamentalGroup
      (X := |K|) (x := x₀))) ((TopCat.toSSetPiMulEquivHomotopyGroupMulOpposite |K| x₀ 0)
        ((KanComplex.π.mapHom (n := 0) uK hη_v₀)
          ((nerve.singleObjπ₁MulEquivMulOpposite G).symm (MulOpposite.op g))))) = _
    rw [nerve.singleObjπ₁MulEquivMulOpposite_symm_apply, MulOpposite.unop_op,
      KanComplex.π.mapHom_apply, TopCat.toSSetPiMulEquivHomotopyGroupMulOpposite_apply, hp_img]
    exact MulEquiv.apply_symm_apply _ _
  rw [← hkey, MulEquiv.apply_symm_apply]

/-- `envelopingGroupToFundamentalGroup M` is injective. -/
theorem envelopingGroupToFundamentalGroup_injective (M : Type u) [Monoid M] :
    Function.Injective (envelopingGroupToFundamentalGroup M) := by
  let G := Semigroup.EnvelopingGroup M
  let F : SingleObj M ⥤ SingleObj G := SingleObj.mapHom M G Semigroup.EnvelopingGroup.ofMonoidHom
  let f : C(|nerve (SingleObj M)|, |nerve (SingleObj G)|) := (SSet.toTop.map (nerveMap F)).hom
  have hf_base : f (monoidClassifyingSpaceBasepoint M) = monoidClassifyingSpaceBasepoint G := by
    let vM : (nerve (SingleObj M)) _⦋0⦌ := nerveEquiv.symm (SingleObj.star M)
    change SSet.toTop.map (nerveMap F) (SSet.toTopObjMk vM default) = SSet.toTopObjMk _ default
    rw [SSet.toTop_map_toTopObjMk]
    have := subsingleton_nerve_singleObj_zero G
    exact congrArg (fun v ↦ SSet.toTopObjMk v default) (Subsingleton.elim _ _)
  let ψ : FundamentalGroup |nerve (SingleObj M)| (monoidClassifyingSpaceBasepoint M) →* G :=
    (groupClassifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom.comp
      (FundamentalGroup.mapOfEq f hf_base)
  have hcomp : ψ.comp (envelopingGroupToFundamentalGroup M) = MonoidHom.id G := by
    refine Semigroup.EnvelopingGroup.hom_ext fun m ↦ ?_
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, envelopingGroupToFundamentalGroup_of]
    have hmap_loop : FundamentalGroup.mapOfEq f hf_base (monoidClassifyingSpaceLoopClass m) =
        monoidClassifyingSpaceLoopClass (Semigroup.EnvelopingGroup.of m) :=
      mapOfEq_fromPath_eq f hf_base _ _ fun t ↦ by
        change SSet.toTop.map (nerveMap F) (SSet.toTopObjMk (monoidNerveEdge m) _) =
          SSet.toTopObjMk (monoidNerveEdge (Semigroup.EnvelopingGroup.of m)) _
        rw [SSet.toTop_map_toTopObjMk, monoidNerveEdge_def, nerveMap_app_mk₁]; rfl
    change groupClassifyingSpaceFundamentalGroupMulEquiv G
      (FundamentalGroup.mapOfEq f hf_base (monoidClassifyingSpaceLoopClass m)) = _
    rw [hmap_loop]
    exact groupClassifyingSpaceFundamentalGroupMulEquiv_loopClass G (Semigroup.EnvelopingGroup.of m)
  exact Function.HasLeftInverse.injective ⟨ψ, fun x ↦ by
    have h : ψ (envelopingGroupToFundamentalGroup M x) = x := DFunLike.congr_fun hcomp x
    exact h⟩

end HomomorphismAndLeftInverse

/-! ### 4. Surjectivity via Cell Peeling and McDuff's Lemma 1 -/

section SurjectivityAndMainTheorem

private lemma homeomorphI_symm_weights_ne_zero {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) (j : Fin 2) :
    (StdSimplex.homeomorphI.symm t).weights j ≠ 0 := by
  intro hj
  have hval : (t : ℝ) = (StdSimplex.homeomorphI.symm t).weights 1 := by
    have := congrArg Subtype.val (StdSimplex.homeomorphI.apply_symm_apply t)
    rw [StdSimplex.homeomorphI_apply_eq_mk] at this; exact this.symm
  fin_cases j
  · have htot := (StdSimplex.homeomorphI.symm t).total_of_fintype
    have hj0 : (StdSimplex.homeomorphI.symm t).weights 0 = 0 := hj
    rw [Fin.sum_univ_two, hj0, zero_add] at htot; exact h1 (Subtype.ext (hval.trans htot))
  · exact h0 (Subtype.ext (hval.trans hj))

private lemma default_weights_ne_zero (j : Fin 1) :
    (default : StdSimplex ℝ (Fin 1)).weights j ≠ 0 := by
  have h1 := (default : StdSimplex ℝ (Fin 1)).total_of_fintype
  rw [Fin.sum_univ_one] at h1; rw [Fin.eq_zero j, h1]; exact one_ne_zero

/-- For a finite `1`-dimensional subcomplex `B` of `nerve (SingleObj M)` containing the unique
`0`-simplex, every loop in `|B|` pushes into the range of `envelopingGroupToFundamentalGroup M`. -/
private lemma loop_mem_range_of_dim_le_one {M : Type u} [Monoid M]
    (B : (nerve (SingleObj M)).Subcomplex) [Finite (Σ n : ℕ, (B : SSet.{u}).nonDegenerate n)]
    (hdim : ∀ (n : ℕ), (B : SSet.{u}).nonDegenerate n → n ≤ 1)
    (hv₀ : nerveEquiv.symm (SingleObj.star M) ∈ B.obj (op ⦋0⦌))
    (γ : Path (SSet.toTopObjMk (X := B) ⟨nerveEquiv.symm (SingleObj.star M), hv₀⟩ default)
      (SSet.toTopObjMk (X := B) ⟨nerveEquiv.symm (SingleObj.star M), hv₀⟩ default)) :
    let vB : (B : SSet.{u}) _⦋0⦌ := ⟨nerveEquiv.symm (SingleObj.star M), hv₀⟩
    let xB : |B| := SSet.toTopObjMk vB default
    let hxB : SSet.toTop.map B.ι xB = monoidClassifyingSpaceBasepoint M := by
      rw [SSet.toTop_map_toTopObjMk]; rfl
    FundamentalGroup.mapOfEq (SSet.toTop.map B.ι).hom hxB
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∈
      (envelopingGroupToFundamentalGroup M).range := by
  intro vB xB hxB
  have hsub0B : Subsingleton ((B : SSet.{u}) _⦋0⦌) :=
    ⟨fun a b ↦ Subtype.ext ((subsingleton_nerve_singleObj_zero M).elim a.1 b.1)⟩
  let ι := (B : SSet.{u}).nonDegenerate 1
  let loopOf (e : ι) : Path xB xB :=
    { toFun := fun t ↦ SSet.toTopObjMk e.1 (StdSimplex.homeomorphI.symm t)
      continuous_toFun :=
        (SSet.continuous_toTopObjMk e.1).comp StdSimplex.homeomorphI.symm.continuous
      source' := by
        rw [homeomorphI_symm_zero, ← SSet.toTopObjMk_map]
        exact congrArg (fun v ↦ SSet.toTopObjMk v default) (Subsingleton.elim _ _)
      target' := by
        rw [homeomorphI_symm_one, ← SSet.toTopObjMk_map]
        exact congrArg (fun v ↦ SSet.toTopObjMk v default) (Subsingleton.elim _ _) }
  have hloop_ne {e : ι} {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) : loopOf e t ≠ xB := fun h ↦ by
    have hnf := congrArg (fun z ↦ (SSet.toTopNormalForm (B : SSet.{u}) z).1) h
    have hvB : vB ∈ (B : SSet.{u}).nonDegenerate 0 := by rw [SSet.nonDegenerate_zero]; trivial
    change (SSet.toTopNormalForm (B : SSet.{u}) (SSet.toTopObjMk e.1 _)).1 =
      (SSet.toTopNormalForm (B : SSet.{u}) (SSet.toTopObjMk vB default)).1 at hnf
    rw [SSet.toTopNormalForm_toTopObjMk_nonDegenerate (B : SSet.{u}) e _
        (homeomorphI_symm_weights_ne_zero h0 h1),
      SSet.toTopNormalForm_toTopObjMk_nonDegenerate (B : SSet.{u}) ⟨vB, hvB⟩ default
        default_weights_ne_zero] at hnf
    exact one_ne_zero hnf
  let f : C(TauCeti.WedgeSum (fun _ : ι ↦ (1 : Circle)), |B|) :=
    TauCeti.WedgeSum.lift (fun e : ι ↦ (loopOf e).toCircle) xB
      (fun e ↦ (loopOf e).toCircle_one)
  have hbase {e : ι} {t : I} (heq : loopOf e t = xB) :
      TauCeti.WedgeSum.incl (fun _ : ι ↦ (1 : Circle)) e (TauCeti.unitToCircle t) =
        TauCeti.WedgeSum.base _ := by
    rw [TauCeti.WedgeSum.incl_eq_base_iff, TauCeti.unitToCircle_eq_one_iff]
    by_contra h01; push Not at h01; exact hloop_ne h01.1 h01.2 heq
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ heq
    induction w₁ using TauCeti.WedgeSum.ind with
    | base =>
      induction w₂ using TauCeti.WedgeSum.ind with
      | base => rfl
      | incl e₂ z₂ =>
        obtain ⟨t₂, rfl⟩ := TauCeti.unitToCircle_surjective z₂
        rw [TauCeti.WedgeSum.lift_base, TauCeti.WedgeSum.lift_incl, Path.toCircle_unitToCircle]
          at heq
        exact (hbase heq.symm).symm
    | incl e₁ z₁ =>
      obtain ⟨t₁, rfl⟩ := TauCeti.unitToCircle_surjective z₁
      induction w₂ using TauCeti.WedgeSum.ind with
      | base =>
        rw [TauCeti.WedgeSum.lift_base, TauCeti.WedgeSum.lift_incl, Path.toCircle_unitToCircle]
          at heq
        exact hbase heq
      | incl e₂ z₂ =>
        obtain ⟨t₂, rfl⟩ := TauCeti.unitToCircle_surjective z₂
        rw [TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_incl, Path.toCircle_unitToCircle,
          Path.toCircle_unitToCircle] at heq
        by_cases h1 : t₁ = 0 ∨ t₁ = 1
        · have hl1 : loopOf e₁ t₁ = xB :=
            h1.elim (fun h ↦ h ▸ (loopOf e₁).source) (fun h ↦ h ▸ (loopOf e₁).target)
          exact (hbase hl1).trans (hbase (hl1 ▸ heq).symm).symm
        · push Not at h1
          by_cases h2 : t₂ = 0 ∨ t₂ = 1
          · exact absurd (heq.trans (h2.elim (fun h ↦ h ▸ (loopOf e₂).source)
              (fun h ↦ h ▸ (loopOf e₂).target))) (hloop_ne h1.1 h1.2)
          · push Not at h2
            have hnf := congrArg (SSet.toTopNormalForm (B : SSet.{u})) heq
            change SSet.toTopNormalForm (B : SSet.{u}) (SSet.toTopObjMk e₁.1 _) =
              SSet.toTopNormalForm (B : SSet.{u}) (SSet.toTopObjMk e₂.1 _) at hnf
            rw [SSet.toTopNormalForm_toTopObjMk_nonDegenerate (B : SSet.{u}) e₁ _
                (homeomorphI_symm_weights_ne_zero h1.1 h1.2),
              SSet.toTopNormalForm_toTopObjMk_nonDegenerate (B : SSet.{u}) e₂ _
                (homeomorphI_symm_weights_ne_zero h2.1 h2.2)] at hnf
            have hpair := eq_of_heq (Sigma.mk.inj hnf).2
            have he_eq : e₁ = e₂ := congrArg Prod.fst hpair
            have ht_eq : t₁ = t₂ :=
              StdSimplex.homeomorphI.symm.injective (congrArg (fun p ↦ p.2.1) hpair)
            subst he_eq ht_eq; rfl
  have hf_surj : Function.Surjective f := by
    intro z; rcases hnf : SSet.toTopNormalForm (B : SSet.{u}) z with ⟨n, y, ⟨w, hw⟩⟩
    have hz : z = SSet.toTopObjMk y.1 w := by
      rw [← (SSet.toTopNormalForm (B : SSet.{u})).symm_apply_apply z, hnf,
        SSet.toTopNormalForm_symm_apply]
    have hn : n ≤ 1 := hdim n y
    match n with
    | 0 => exact ⟨TauCeti.WedgeSum.base _, by
        rw [TauCeti.WedgeSum.lift_base, hz, Subsingleton.elim y.1 vB,
          Subsingleton.elim w default]⟩
    | 1 =>
      refine ⟨TauCeti.WedgeSum.incl _ y (TauCeti.unitToCircle (StdSimplex.homeomorphI w)), ?_⟩
      rw [TauCeti.WedgeSum.lift_incl, Path.toCircle_unitToCircle]
      change SSet.toTopObjMk y.1 (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI w)) = z
      rw [Homeomorph.symm_apply_apply, hz]
    | n + 2 => omega
  have : Finite ι := Finite.of_injective
    (fun e : ι ↦ (⟨1, e⟩ : Σ n, (B : SSet.{u}).nonDegenerate n))
    (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
  have : CompactSpace (TauCeti.WedgeSum (fun _ : ι ↦ (1 : Circle))) :=
    TauCeti.WedgeSum.isQuotientMap_sumElim.surjective.compactSpace
      TauCeti.WedgeSum.isQuotientMap_sumElim.continuous
  have : T2Space |B| := SSet.t2Space_toTop_of_finite (B : SSet.{u})
  let eHomeo : TauCeti.WedgeSum (fun _ : ι ↦ (1 : Circle)) ≃ₜ |B| :=
    f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  have heBase : eHomeo (TauCeti.WedgeSum.base _) = xB := TauCeti.WedgeSum.lift_base _ _ _
  let φB := FundamentalGroup.mapOfEq (SSet.toTop.map B.ι).hom hxB
  let ψW : FreeGroup ι →* FundamentalGroup |B| xB :=
    (FundamentalGroup.homeomorphMulEquivOfEq eHomeo heBase).toMonoidHom.comp
      (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv ι).symm.toMonoidHom
  have hgen_mem (e : ι) : φB (ψW (FreeGroup.of e)) ∈
      (envelopingGroupToFundamentalGroup M).range := by
    have hgen : ψW (FreeGroup.of e) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopOf e)) := by
      have hcirc : (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv ι).symm (FreeGroup.of e) =
          FundamentalGroup.mapOfEq (TauCeti.WedgeSum.incl _ e)
            (TauCeti.WedgeSum.incl_apply_self e)
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) :=
        (MulEquiv.symm_apply_eq _).2
          (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv_expLoop e).symm
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom,
        FundamentalGroup.homeomorphMulEquivOfEq_apply, hcirc, FundamentalGroup.mapOfEq_comp]
      exact mapOfEq_fromPath_eq _ _ Circle.expLoop (loopOf e) fun t ↦ by
        change f (TauCeti.WedgeSum.incl _ e (Circle.expLoop t)) = loopOf e t
        rw [TauCeti.WedgeSum.lift_incl, Circle.expLoop_apply]; exact (loopOf e).toCircle_exp t
    rw [hgen]
    let m : M := e.1.1.map' 0 1
    have hm : monoidNerveEdge m = e.1.1 :=
      ComposableArrows.ext₁ rfl rfl (by simp [monoidNerveEdge, m])
    refine ⟨Semigroup.EnvelopingGroup.of m, ?_⟩
    rw [envelopingGroupToFundamentalGroup_of]; symm
    exact mapOfEq_fromPath_eq _ _ (loopOf e) (monoidClassifyingSpaceLoop m) fun t ↦ by
      change SSet.toTop.map B.ι (SSet.toTopObjMk e.1 _) = SSet.toTopObjMk (monoidNerveEdge m) _
      rw [SSet.toTop_map_toTopObjMk, hm]; rfl
  have hψW_surj : Function.Surjective ψW :=
    (FundamentalGroup.homeomorphMulEquivOfEq eHomeo heBase).surjective.comp
      (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv ι).symm.surjective
  obtain ⟨w, hw⟩ := hψW_surj (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  change φB (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∈ _; rw [← hw]
  exact FreeGroup.induction_on w (by simp) hgen_mem
    (fun e _ ↦ by rw [map_inv, map_inv]; exact Subgroup.inv_mem _ (hgen_mem e))
    (fun a b ha hb ↦ by rw [map_mul, map_mul]; exact Subgroup.mul_mem _ ha hb)

/-- Induction on cell count: every loop in a finite subcomplex of `nerve (SingleObj M)` pushes
into the range of `envelopingGroupToFundamentalGroup M`. -/
private lemma loop_in_finite_subcomplex_mem_range {M : Type u} [Monoid M] :
    ∀ (N : ℕ) (B : (nerve (SingleObj M)).Subcomplex)
      [Finite (Σ n : ℕ, (B : SSet.{u}).nonDegenerate n)],
      Nat.card (Σ n : ℕ, (B : SSet.{u}).nonDegenerate n) = N →
      (hv₀ : nerveEquiv.symm (SingleObj.star M) ∈ B.obj (op ⦋0⦌)) →
      ∀ (γ : Path (SSet.toTopObjMk (X := B) ⟨nerveEquiv.symm (SingleObj.star M), hv₀⟩ default)
          (SSet.toTopObjMk (X := B) ⟨nerveEquiv.symm (SingleObj.star M), hv₀⟩ default))
        (hxB : SSet.toTop.map B.ι
          (SSet.toTopObjMk (X := B) ⟨nerveEquiv.symm (SingleObj.star M), hv₀⟩ default) =
          monoidClassifyingSpaceBasepoint M),
      FundamentalGroup.mapOfEq (SSet.toTop.map B.ι).hom hxB
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∈
        (envelopingGroupToFundamentalGroup M).range := by
  intro N; induction N with
  | zero =>
    intro B _ hcard hv₀
    have : Nonempty (Σ n : ℕ, (B : SSet.{u}).nonDegenerate n) :=
      ⟨⟨0, ⟨⟨_, hv₀⟩, by rw [SSet.nonDegenerate_zero]; trivial⟩⟩⟩
    have : 0 < Nat.card (Σ n : ℕ, (B : SSet.{u}).nonDegenerate n) := Nat.card_pos; omega
  | succ k ih =>
    intro B _ hcard hv₀ γ hxB
    have : Nonempty (Σ n : ℕ, (B : SSet.{u}).nonDegenerate n) :=
      ⟨⟨0, ⟨⟨_, hv₀⟩, by rw [SSet.nonDegenerate_zero]; trivial⟩⟩⟩
    rcases SSet.peelMaxCell (B : SSet.{u}) with ⟨d, P⟩
    match d with
    | 0 =>
      exact loop_mem_range_of_dim_le_one B (fun n y ↦ (P.max_dim n y).trans (by omega)) hv₀ γ
    | 1 => exact loop_mem_range_of_dim_le_one B (fun n y ↦ P.max_dim n y) hv₀ γ
    | r + 2 =>
      let v₀ : (nerve (SingleObj M)) _⦋0⦌ := nerveEquiv.symm (SingleObj.star M)
      have hv₀_sub :
          (⟨v₀, hv₀⟩ : (B : SSet.{u}) _⦋0⦌) ∈ P.sub.obj (op ⦋0⦌) := by
        rw [P.mem_sub_iff]; intro f hf _
        have hle := @SimplexCategory.len_le_of_epi _ _ f hf; dsimp at hle; omega
      let a₀ : |P.sub| := SSet.toTopObjMk (X := P.sub) ⟨⟨v₀, hv₀⟩, hv₀_sub⟩ default
      have ha₀ :
          SSet.toTop.map P.sub.ι a₀ = SSet.toTopObjMk (X := B) ⟨v₀, hv₀⟩ default := by
        rw [SSet.toTop_map_toTopObjMk]; rfl
      let γ' : Path (SSet.toTop.map P.sub.ι a₀) (SSet.toTop.map P.sub.ι a₀) :=
        γ.cast ha₀ ha₀
      obtain ⟨ε, hγε⟩ := P.exists_loop_in_sub a₀ γ'
      let B' : (nerve (SingleObj M)).Subcomplex :=
        { obj := fun n ↦ {x | ∃ hx : x ∈ B.obj n, ⟨x, hx⟩ ∈ P.sub.obj n}
          map := fun f x ⟨hx, hxs⟩ ↦ ⟨B.map f hx, P.sub.map f hxs⟩ }
      let homP : (P.sub : SSet.{u}) ⟶ (B' : SSet.{u}) :=
        { app := fun _ ↦ TypeCat.ofHom fun y ↦ ⟨y.1.1, ⟨y.1.2, y.2⟩⟩
          naturality := fun _ _ _ ↦ rfl }
      have := P.finite_nonDegenerate_sub
      let eND : (Σ n : ℕ, (P.sub : SSet.{u}).nonDegenerate n) ≃
          (Σ n : ℕ, (B' : SSet.{u}).nonDegenerate n) :=
        { toFun := fun c ↦ ⟨c.1, ⟨⟨c.2.1.1.1, ⟨c.2.1.1.2, c.2.1.2⟩⟩,
            (SSet.mem_nonDegenerate_subcomplex_iff B' _).2
              ((SSet.mem_nonDegenerate_subcomplex_iff B _).1
                ((SSet.mem_nonDegenerate_subcomplex_iff P.sub _).1 c.2.2))⟩⟩
          invFun := fun c ↦ ⟨c.1, ⟨⟨⟨c.2.1.1, c.2.1.2.1⟩, c.2.1.2.2⟩,
            (SSet.mem_nonDegenerate_subcomplex_iff P.sub _).2
              ((SSet.mem_nonDegenerate_subcomplex_iff B _).2
                ((SSet.mem_nonDegenerate_subcomplex_iff B' _).1 c.2.2))⟩⟩
          left_inv := fun ⟨_, ⟨⟨⟨_, _⟩, _⟩, _⟩⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨⟨_, ⟨_, _⟩⟩, _⟩⟩ ↦ rfl }
      have hfin_B' : Finite (Σ n : ℕ, (B' : SSet.{u}).nonDegenerate n) := Finite.of_equiv _ eND
      have hcard_B' : Nat.card (Σ n : ℕ, (B' : SSet.{u}).nonDegenerate n) = k := by
        rw [← Nat.card_congr eND]; have := P.natCard_sub_add_one; omega
      have hv₀_B' : v₀ ∈ B'.obj (op ⦋0⦌) := ⟨hv₀, hv₀_sub⟩
      have hxB' : SSet.toTop.map B'.ι (SSet.toTopObjMk (X := B') ⟨v₀, hv₀_B'⟩ default) =
          monoidClassifyingSpaceBasepoint M := by rw [SSet.toTop_map_toTopObjMk]; rfl
      let ε' : Path (SSet.toTopObjMk (X := B') ⟨v₀, hv₀_B'⟩ default)
          (SSet.toTopObjMk (X := B') ⟨v₀, hv₀_B'⟩ default) :=
        (ε.map (SSet.toTop.map homP).hom.continuous).cast
          (by rw [SSet.toTop_map_toTopObjMk]; rfl) (by rw [SSet.toTop_map_toTopObjMk]; rfl)
      have heq_img :
          FundamentalGroup.mapOfEq (SSet.toTop.map B.ι).hom hxB
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
            FundamentalGroup.mapOfEq (SSet.toTop.map B'.ι).hom hxB'
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ε')) := by
        refine CategoryTheory.End.ext ?_
        rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
        change ((Path.Homotopic.Quotient.mk γ).map (SSet.toTop.map B.ι).hom).cast _ _ =
          ((Path.Homotopic.Quotient.mk ε').map (SSet.toTop.map B'.ι).hom).cast _ _
        have hba : SSet.toTop.map B.ι (SSet.toTop.map P.sub.ι a₀) =
            monoidClassifyingSpaceBasepoint M := ha₀ ▸ hxB
        have hq2 : Path.Homotopic.Quotient.mk (γ'.map (SSet.toTop.map B.ι).hom.continuous) =
            Path.Homotopic.Quotient.mk ((ε.map (SSet.toTop.map P.sub.ι).hom.continuous).map
              (SSet.toTop.map B.ι).hom.continuous) :=
          Quotient.sound (hγε.map (SSet.toTop.map B.ι).hom)
        have hcast : Path.Homotopic.Quotient.mk
              ((γ'.map (SSet.toTop.map B.ι).hom.continuous).cast hba.symm hba.symm) =
            Path.Homotopic.Quotient.mk
              (((ε.map (SSet.toTop.map P.sub.ι).hom.continuous).map
                (SSet.toTop.map B.ι).hom.continuous).cast hba.symm hba.symm) := by
          rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast, hq2]
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
          ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
        have hmap : SSet.toTop.map P.sub.ι ≫ SSet.toTop.map B.ι =
            SSet.toTop.map homP ≫ SSet.toTop.map B'.ι := by
          rw [← Functor.map_comp, ← Functor.map_comp]; rfl
        have h1 : (γ.map (SSet.toTop.map B.ι).hom.continuous).cast hxB.symm hxB.symm =
            (γ'.map (SSet.toTop.map B.ι).hom.continuous).cast hba.symm hba.symm := by ext t; rfl
        have h3 : ((ε.map (SSet.toTop.map P.sub.ι).hom.continuous).map
            (SSet.toTop.map B.ι).hom.continuous).cast hba.symm hba.symm =
            (ε'.map (SSet.toTop.map B'.ι).hom.continuous).cast hxB'.symm hxB'.symm := by
          ext t; exact ConcreteCategory.congr_hom hmap (ε t)
        rw [h1, ← h3]; exact hcast
      rw [heq_img]; exact @ih B' hfin_B' hcard_B' hv₀_B' ε' hxB'

/-- `envelopingGroupToFundamentalGroup M` is surjective: every loop in `|nerve (SingleObj M)|`
is homotopic to a product of the canonical loops `γ_m` and their inverses. -/
theorem envelopingGroupToFundamentalGroup_surjective (M : Type u) [Monoid M] :
    Function.Surjective (envelopingGroupToFundamentalGroup M) := by
  intro g
  obtain ⟨γ, rfl⟩ :
      ∃ γ : Path (monoidClassifyingSpaceBasepoint M) (monoidClassifyingSpaceBasepoint M),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
    ⟨Quotient.out (FundamentalGroup.toPath g), FundamentalGroup.fromPath_mk_out g⟩
  obtain ⟨A, hA_fin, hA_sub⟩ :=
    SSet.exists_finite_subcomplex_of_isCompact (nerve (SingleObj M)) (isCompact_range γ.continuous)
  have hv₀_mem : nerveEquiv.symm (SingleObj.star M) ∈ A.obj (op ⦋0⦌) := by
    have hx₀_mem : monoidClassifyingSpaceBasepoint M ∈ Set.range (SSet.toTop.map A.ι) :=
      hA_sub ⟨0, γ.source⟩
    rw [SSet.mem_range_toTop_subcomplex_iff] at hx₀_mem
    have hv : nerveEquiv.symm (SingleObj.star M) ∈ (nerve (SingleObj M)).nonDegenerate 0 := by
      rw [SSet.nonDegenerate_zero]; trivial
    rw [monoidClassifyingSpaceBasepoint_def, SSet.toTopNormalForm_toTopObjMk_nonDegenerate
      (nerve (SingleObj M)) ⟨_, hv⟩ default default_weights_ne_zero] at hx₀_mem
    exact hx₀_mem
  let liftPair := SSet.liftIntoSubcomplex A γ γ.continuous (fun t ↦ hA_sub ⟨t, rfl⟩)
  let xA : |A| :=
    SSet.toTopObjMk (X := A) ⟨nerveEquiv.symm (SingleObj.star M), hv₀_mem⟩ default
  have hxA : SSet.toTop.map A.ι xA = monoidClassifyingSpaceBasepoint M := by
    rw [SSet.toTop_map_toTopObjMk]; rfl
  let γA : Path xA xA :=
    ⟨liftPair.1,
      SSet.toTop_map_ι_injective A ((liftPair.2 0).trans (γ.source.trans hxA.symm)),
      SSet.toTop_map_ι_injective A ((liftPair.2 1).trans (γ.target.trans hxA.symm))⟩
  have hmem := @loop_in_finite_subcomplex_mem_range M _
    (Nat.card (Σ n : ℕ, (A : SSet.{u}).nonDegenerate n)) A hA_fin rfl hv₀_mem γA hxA
  rwa [mapOfEq_fromPath_eq (SSet.toTop.map A.ι).hom hxA γA γ liftPair.2] at hmem

/-- For every monoid $M$, the fundamental group of the classifying space
$|N(\mathrm{SingleObj}\,M)|$ at the canonical basepoint is canonically isomorphic to the universal
enveloping group $\mathcal{G}(M) = \mathrm{Semigroup.EnvelopingGroup}\,M$. -/
noncomputable def monoidClassifyingSpaceFundamentalGroupMulEquiv (M : Type u) [Monoid M] :
    FundamentalGroup |nerve (SingleObj M)| (monoidClassifyingSpaceBasepoint M) ≃*
      Semigroup.EnvelopingGroup M :=
  (MulEquiv.ofBijective (envelopingGroupToFundamentalGroup M)
    ⟨envelopingGroupToFundamentalGroup_injective M,
      envelopingGroupToFundamentalGroup_surjective M⟩).symm

/-- The inverse of `monoidClassifyingSpaceFundamentalGroupMulEquiv M` maps `of m` to `[γ_m]`. -/
@[simp]
lemma monoidClassifyingSpaceFundamentalGroupMulEquiv_symm_of {M : Type u} [Monoid M] (m : M) :
    (monoidClassifyingSpaceFundamentalGroupMulEquiv M).symm (Semigroup.EnvelopingGroup.of m) =
      monoidClassifyingSpaceLoopClass m :=
  envelopingGroupToFundamentalGroup_of m

/-- `monoidClassifyingSpaceFundamentalGroupMulEquiv M` maps `[γ_m]` to `of m`. -/
@[simp]
lemma monoidClassifyingSpaceFundamentalGroupMulEquiv_loopClass {M : Type u} [Monoid M] (m : M) :
    monoidClassifyingSpaceFundamentalGroupMulEquiv M (monoidClassifyingSpaceLoopClass m) =
      Semigroup.EnvelopingGroup.of m := by
  rw [← monoidClassifyingSpaceFundamentalGroupMulEquiv_symm_of, MulEquiv.apply_symm_apply]

end SurjectivityAndMainTheorem

/-! ### 5. Aperiodic Monoids, Finite Monoids, and Nontrivial Witnesses -/

section AperiodicAndFinite

/-- A monoid $M$ is **aperiodic** if every $a \in M$ satisfies $\exists r \in \mathbb{N},\;
a^r = a^{r + 1}$. -/
def Monoid.IsAperiodic (M : Type*) [Monoid M] : Prop :=
  ∀ a : M, ∃ r : ℕ, a ^ r = a ^ (r + 1)

/-- Definitional unfolding of `Monoid.IsAperiodic`. -/
lemma Monoid.isAperiodic_def {M : Type*} [Monoid M] :
    Monoid.IsAperiodic M ↔ ∀ a : M, ∃ r : ℕ, a ^ r = a ^ (r + 1) := Iff.rfl

/-- Characterization of `Monoid.IsAperiodic`. -/
@[simp, grind =]
lemma Monoid.isAperiodic_iff {M : Type*} [Monoid M] :
    Monoid.IsAperiodic M ↔ ∀ a : M, ∃ r : ℕ, a ^ r = a ^ (r + 1) := Iff.rfl

/-- Every `Monoid.IsAperiodic` monoid is also aperiodic as a semigroup (`Semigroup.IsAperiodic`). -/
lemma Monoid.IsAperiodic.toSemigroup {M : Type*} [Monoid M] (h : Monoid.IsAperiodic M) :
    Semigroup.IsAperiodic M := by
  refine Semigroup.isAperiodic_of_forall_exists_ppow_succ_eq fun a ↦ ?_
  obtain ⟨r, hr⟩ := h a
  let n : ℕ+ := ⟨r + 1, Nat.succ_pos r⟩
  refine ⟨n, ?_⟩
  rw [Semigroup.ppow_eq_pow, Semigroup.ppow_eq_pow]
  change a ^ (r + 1 + 1) = a ^ (r + 1)
  rw [pow_succ, ← hr, ← pow_succ]; exact hr.symm

/-- The universal enveloping group of an aperiodic monoid is trivial. -/
theorem Monoid.IsAperiodic.subsingleton_envelopingGroup {M : Type*} [Monoid M]
    (h : Monoid.IsAperiodic M) : Subsingleton (Semigroup.EnvelopingGroup M) := by
  have hof (a : M) : Semigroup.EnvelopingGroup.of a = 1 := by
    obtain ⟨r, hr⟩ := h a
    have hm := congrArg Semigroup.EnvelopingGroup.ofMonoidHom hr
    rw [map_pow, map_pow, pow_succ, Semigroup.EnvelopingGroup.ofMonoidHom_apply] at hm
    exact (mul_left_cancel ((mul_one _).trans hm)).symm
  have htop : (⊥ : Subgroup (Semigroup.EnvelopingGroup M)) = ⊤ := by
    rw [eq_top_iff, ← Semigroup.EnvelopingGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩; exact Subgroup.mem_bot.2 (hof a)
  exact ⟨fun x y ↦ (Subgroup.mem_bot.1 (htop ▸ trivial : x ∈ ⊥)).trans
    (Subgroup.mem_bot.1 (htop ▸ trivial : y ∈ ⊥)).symm⟩

/-- The classifying space $|N(\mathrm{SingleObj}\,M)|$ of an aperiodic monoid is simply
connected. -/
theorem Monoid.IsAperiodic.simplyConnectedSpace_nerve {M : Type u} [Monoid M]
    (h : Monoid.IsAperiodic M) : SimplyConnectedSpace |nerve (SingleObj M)| := by
  have := h.subsingleton_envelopingGroup
  have : Subsingleton
      (FundamentalGroup |nerve (SingleObj M)| (monoidClassifyingSpaceBasepoint M)) :=
    (monoidClassifyingSpaceFundamentalGroupMulEquiv M).injective.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup
    (monoidClassifyingSpaceBasepoint M)

/-- For a finite monoid $M$, `Semigroup.EnvelopingGroup.ofMonoidHom` is surjective. -/
theorem Semigroup.EnvelopingGroup.surjective_ofMonoidHom_of_finite {M : Type*} [Monoid M]
    [Finite M] : Function.Surjective (Semigroup.EnvelopingGroup.ofMonoidHom (M := M)) := by
  have hinv (a : M) : (Semigroup.EnvelopingGroup.of a)⁻¹ ∈
      Set.range (Semigroup.EnvelopingGroup.ofMonoidHom (M := M)) := by
    obtain ⟨i, j, hij, hpow⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ a ^ n)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hpow.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
    have hpow_one : (Semigroup.EnvelopingGroup.of a) ^ (j - i) = 1 := by
      refine (mul_left_cancel (a := (Semigroup.EnvelopingGroup.of a) ^ i) ?_).symm
      rw [mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
      simpa only [map_pow, Semigroup.EnvelopingGroup.ofMonoidHom_apply] using
        congrArg Semigroup.EnvelopingGroup.ofMonoidHom hpow
    refine ⟨a ^ (j - i - 1), ?_⟩
    rw [map_pow, Semigroup.EnvelopingGroup.ofMonoidHom_apply]
    exact eq_inv_of_mul_eq_one_left
      (by rw [← pow_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt), hpow_one])
  let H : Subgroup (Semigroup.EnvelopingGroup M) :=
    { carrier := Set.range (Semigroup.EnvelopingGroup.ofMonoidHom (M := M))
      one_mem' := ⟨1, map_one _⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ a b⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact hinv a }
  have hH_top : H = ⊤ := by
    rw [eq_top_iff, ← Semigroup.EnvelopingGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩
  intro g; have : g ∈ H := by rw [hH_top]; trivial
  exact this

/-- The universal enveloping group of a finite monoid is finite. -/
instance Semigroup.EnvelopingGroup.instFiniteOfFinite (M : Type*) [Monoid M] [Finite M] :
    Finite (Semigroup.EnvelopingGroup M) :=
  Finite.of_surjective _ Semigroup.EnvelopingGroup.surjective_ofMonoidHom_of_finite

/-- For every finite monoid $M$ and basepoint $x$, $\pi_1(|N(\mathrm{SingleObj}\,M)|, x)$ is
finite. -/
instance instFiniteFundamentalGroupNerveSingleObj (M : Type u) [Monoid M] [Finite M]
    (x : |nerve (SingleObj M)|) : Finite (FundamentalGroup |nerve (SingleObj M)| x) :=
  Finite.of_equiv _ ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
    (x₀ := x) (x₁ := monoidClassifyingSpaceBasepoint M)).trans
      (monoidClassifyingSpaceFundamentalGroupMulEquiv M)).symm.toEquiv

/-! #### Nontrivial witnesses -/

/-- Witness 1: `π₁(|nerve (SingleObj (Multiplicative (ZMod 2)))|)` is isomorphic to
`Multiplicative (ZMod 2)`. -/
noncomputable def zmodTwoClassifyingSpaceFundamentalGroupMulEquiv :
    FundamentalGroup |nerve (SingleObj (Multiplicative (ZMod 2)))|
        (monoidClassifyingSpaceBasepoint (Multiplicative (ZMod 2))) ≃*
      Multiplicative (ZMod 2) :=
  (monoidClassifyingSpaceFundamentalGroupMulEquiv (Multiplicative (ZMod 2))).trans
    (Semigroup.EnvelopingGroup.mulEquivSelf (Multiplicative (ZMod 2)))

/-- `π₁(|nerve (SingleObj (Multiplicative (ZMod 2)))|)` is nontrivial. -/
lemma nontrivial_fundamentalGroup_nerve_zmodTwo :
    Nontrivial (FundamentalGroup |nerve (SingleObj (Multiplicative (ZMod 2)))|
      (monoidClassifyingSpaceBasepoint (Multiplicative (ZMod 2)))) :=
  zmodTwoClassifyingSpaceFundamentalGroupMulEquiv.symm.injective.nontrivial

/-- `|nerve (SingleObj (Multiplicative (ZMod 2)))|` is not simply connected. -/
lemma not_simplyConnectedSpace_nerve_zmodTwo :
    ¬ SimplyConnectedSpace |nerve (SingleObj (Multiplicative (ZMod 2)))| := fun hsc ↦
  not_subsingleton_iff_nontrivial.2 nontrivial_fundamentalGroup_nerve_zmodTwo
    (TauCeti.subsingleton_fundamentalGroup_iff.2 fun γ ↦
      (simply_connected_iff_loops_nullhomotopic.1 hsc).2 _ γ)

/-- Witness 2: the order-preserving endomorphism monoid `Fin 2 →o Fin 2` is aperiodic. -/
lemma isAperiodic_orderHom_fin_two : Monoid.IsAperiodic (Fin 2 →o Fin 2) := by
  intro f; refine ⟨2, ?_⟩; ext x
  have h2 : (f ^ 2) x = f (f x) := by simp [sq]
  have h3 : (f ^ 3) x = f (f (f x)) := by simp [pow_succ]
  change ((f ^ 2) x : ℕ) = ((f ^ 3) x : ℕ); rw [h2, h3]
  have hfin (y : Fin 2) : y = 0 ∨ y = 1 := by fin_cases y <;> simp
  have hmono : f 0 ≤ f 1 := f.monotone (by decide)
  fin_cases x <;> rcases hfin (f 0) with h0 | h0 <;> rcases hfin (f 1) with h1 | h1 <;> simp_all

/-- `Fin 2 →o Fin 2` is nontrivial. -/
lemma nontrivial_orderHom_fin_two : Nontrivial (Fin 2 →o Fin 2) :=
  ⟨⟨OrderHom.id, OrderHom.const (Fin 2) (0 : Fin 2),
    fun h ↦ absurd (DFunLike.congr_fun h 1) (by decide)⟩⟩

/-- The classifying space `|nerve (SingleObj (Fin 2 →o Fin 2))|` is simply connected. -/
lemma simplyConnectedSpace_nerve_orderHom_fin_two :
    SimplyConnectedSpace |nerve (SingleObj (Fin 2 →o Fin 2))| :=
  isAperiodic_orderHom_fin_two.simplyConnectedSpace_nerve

end AperiodicAndFinite
