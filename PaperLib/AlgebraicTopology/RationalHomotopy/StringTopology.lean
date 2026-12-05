module

public import PaperLib.Algebra.DifferentialGraded.Derivation.Basic
public import PaperLib.AlgebraicGeometry.CalabiYau.TianTodorov.Defs
public import PaperLib.AlgebraicGeometry.CalabiYau.TianTodorov.PolyExtWitness
public import PaperLib.AlgebraicTopology.RationalHomotopy.CochainCdga
public import PaperLib.AlgebraicTopology.RationalHomotopy.SphereProjectiveModels
public import PaperLib.AlgebraicTopology.RationalHomotopy.SullivanAlgebra
public import Mathlib.Data.Rat.Defs
public import TauCeti.Algebra.Module.GradedModule.Prod
public import TauCeti.Algebra.Module.GradedModule.Shift
public import TauCeti.Topology.MappingSpace.FreeLoop

import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Data.Matrix.Basic
import TauCeti.Algebra.Module.GradedModule.KoszulTwist.Algebra
import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Prod.Basic

/-!
# String Topology: Free Loop Spaces, Vigué-Poirrier–Sullivan Models, and BV Algebras

This module develops the topological and algebraic foundations of string topology in rational
homotopy theory on canonical free loop space, signed symmetric algebra, minimal Sullivan model,
and Batalin–Vilkovisky (BV) algebra carriers:
1. The free loop space $LX = C(S^1, X)$ with continuous $S^1$-rotation action, evaluation at $1$,
   constant loops, equivariant functoriality, and the topological Chas–Sullivan figure-eight
   correspondence $LX \times LX \leftarrow LX \times_X LX \to LX$.
2. The Vigué-Poirrier–Sullivan (VPS) free loop space Sullivan model
   $(\Lambda(V \oplus \overline{V}), D)$ with canonical degree-`-1` shift derivation $s$
   satisfying $s^2 = 0$, $Ds + sD = 0$, $D^2 = 0$, preserving minimality and Sullivan nilpotence,
   together with the CDGA inclusion and projection retract.
3. Gerstenhaber bracket identities, cohomology descent for general differential BV algebras, and
   specialization to the rational $S^1$-rotation operator on VPS cohomology.
4. Non-degenerate topological, $LS^2$, and genuine order-2 BV witnesses under standard Lean
   axioms.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped DirectSum

namespace RationalHomotopy

universe u v w

/-! ### 1. Free loop space $LX = C(S^1, X)$ with $S^1$-action and figure-eight correspondence -/

section FreeLoopSpace

open scoped unitInterval

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]

/-- Continuous $S^1$-rotation action `(z, γ) ↦ (w ↦ γ (z * w))` on `C(Circle, X)`. -/
@[expose] def freeLoopRotate : C(Circle × C(Circle, X), C(Circle, X)) :=
  ContinuousMap.curry ⟨fun p : (Circle × C(Circle, X)) × Circle ↦ p.1.2 (p.1.1 * p.2),
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).mul continuous_snd))⟩

@[simp] theorem freeLoopRotate_apply (z : Circle) (γ : C(Circle, X)) (w : Circle) :
    freeLoopRotate (z, γ) w = γ (z * w) := rfl

@[simp] theorem freeLoopRotate_one (γ : C(Circle, X)) : freeLoopRotate (1, γ) = γ := by ext w; simp

/-- Associativity of the $S^1$-rotation action on `C(Circle, X)`. -/
theorem freeLoopRotate_mul (z₁ z₂ : Circle) (γ : C(Circle, X)) :
    freeLoopRotate (z₁ * z₂, γ) = freeLoopRotate (z₁, freeLoopRotate (z₂, γ)) := by
  ext w; simp [mul_comm z₁ z₂, mul_assoc]

/-- Rotation by `z : Circle` as a self-homeomorphism of `C(Circle, X)`. -/
@[expose] def freeLoopRotateHomeomorph (z : Circle) : C(Circle, X) ≃ₜ C(Circle, X) where
  toFun γ := freeLoopRotate (z, γ)
  invFun γ := freeLoopRotate (z⁻¹, γ)
  left_inv γ := by
    change freeLoopRotate (z⁻¹, freeLoopRotate (z, γ)) = γ
    rw [← freeLoopRotate_mul, inv_mul_cancel, freeLoopRotate_one]
  right_inv γ := by
    change freeLoopRotate (z, freeLoopRotate (z⁻¹, γ)) = γ
    rw [← freeLoopRotate_mul, mul_inv_cancel, freeLoopRotate_one]
  continuous_toFun := freeLoopRotate.continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := freeLoopRotate.continuous.comp (continuous_const.prodMk continuous_id)

@[simp] theorem freeLoopRotateHomeomorph_apply (z : Circle) (γ : C(Circle, X)) :
    freeLoopRotateHomeomorph z γ = freeLoopRotate (z, γ) := rfl

@[simp] theorem freeLoopRotateHomeomorph_symm_apply (z : Circle) (γ : C(Circle, X)) :
    (freeLoopRotateHomeomorph z).symm γ = freeLoopRotate (z⁻¹, γ) := rfl

/-- Evaluation at `1 : Circle` on the free loop space `C(Circle, X)`. -/
@[expose] def freeLoopEval : C(C(Circle, X), X) := TauCeti.mappingSpaceEval (1 : Circle)

@[simp] theorem freeLoopEval_apply (γ : C(Circle, X)) : freeLoopEval γ = γ 1 :=
  TauCeti.mappingSpaceEval_apply 1 γ

/-- Constant-loop inclusion `X → C(Circle, X)`. -/
@[expose] def freeLoopConst : C(X, C(Circle, X)) := ContinuousMap.const'

@[simp] theorem freeLoopConst_apply (x : X) (w : Circle) : freeLoopConst x w = x := rfl

@[simp] theorem freeLoopEval_comp_freeLoopConst :
    (freeLoopEval (X := X)).comp freeLoopConst = ContinuousMap.id X :=
  TauCeti.mappingSpaceEval_comp_const' (1 : Circle)

/-- The $S^1$-fixed points of `freeLoopRotate` are precisely the constant loops. -/
theorem isFixed_freeLoopRotate_iff (γ : C(Circle, X)) :
    (∀ z : Circle, freeLoopRotate (z, γ) = γ) ↔ ∃ x : X, γ = freeLoopConst x := by
  constructor
  · intro hfix; refine ⟨γ 1, ?_⟩; ext w; simpa [mul_one] using DFunLike.congr_fun (hfix w) 1
  · rintro ⟨x, rfl⟩ z; ext w; rfl

/-- Functorial action `C(X, Y) → C(LX, LY)` by post-composition. -/
@[expose] def freeLoopMap (f : C(X, Y)) : C(C(Circle, X), C(Circle, Y)) :=
  ⟨fun γ ↦ f.comp γ, ContinuousMap.continuous_postcomp f⟩

@[simp] theorem freeLoopMap_apply (f : C(X, Y)) (γ : C(Circle, X)) (w : Circle) :
    freeLoopMap f γ w = f (γ w) := rfl

@[simp] theorem freeLoopMap_id :
    freeLoopMap (ContinuousMap.id X) = ContinuousMap.id C(Circle, X) := by ext γ w; rfl

/-- Functoriality of `freeLoopMap` under composition of continuous maps. -/
theorem freeLoopMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    freeLoopMap (g.comp f) = (freeLoopMap g).comp (freeLoopMap f) := by ext γ w; rfl

/-- $S^1$-equivariance of `freeLoopMap` with respect to `freeLoopRotate`. -/
theorem freeLoopMap_freeLoopRotate (f : C(X, Y)) (z : Circle) (γ : C(Circle, X)) :
    freeLoopMap f (freeLoopRotate (z, γ)) = freeLoopRotate (z, freeLoopMap f γ) := by ext w; rfl

/-- Naturality of basepoint evaluation `freeLoopEval` with respect to `freeLoopMap`. -/
theorem freeLoopEval_comp_freeLoopMap (f : C(X, Y)) :
    freeLoopEval.comp (freeLoopMap f) = f.comp freeLoopEval := by ext γ; simp

/-- Naturality of the constant-loop map `freeLoopConst` with respect to `freeLoopMap`. -/
theorem freeLoopMap_comp_freeLoopConst (f : C(X, Y)) :
    (freeLoopMap f).comp freeLoopConst = freeLoopConst.comp f := by ext x w; rfl

variable (X) in
/-- The Chas–Sullivan figure-eight pullback space $LX \times_X LX$. -/
abbrev FigureEightSpace : Type u := { p : C(Circle, X) × C(Circle, X) // p.1 1 = p.2 1 }

/-- Inclusion `FigureEightSpace X → C(Circle, X) × C(Circle, X)`. -/
@[expose] def figureEightIncl : C(FigureEightSpace X, C(Circle, X) × C(Circle, X)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- First loop projection `LX ×_X LX → LX`. -/
@[expose] def figureEightFst : C(FigureEightSpace X, C(Circle, X)) :=
  ContinuousMap.fst.comp figureEightIncl

/-- Second loop projection `LX ×_X LX → LX`. -/
@[expose] def figureEightSnd : C(FigureEightSpace X, C(Circle, X)) :=
  ContinuousMap.snd.comp figureEightIncl

@[simp] theorem figureEightIncl_apply (p : FigureEightSpace X) : figureEightIncl p = p.1 := rfl

@[simp] theorem figureEightFst_apply (p : FigureEightSpace X) : figureEightFst p = p.1.1 := rfl

@[simp] theorem figureEightSnd_apply (p : FigureEightSpace X) : figureEightSnd p = p.1.2 := rfl

/-- The two projections from `FigureEightSpace X` agree after evaluation at `1 : Circle`. -/
theorem freeLoopEval_comp_figureEightFst_eq_snd :
    (freeLoopEval (X := X)).comp figureEightFst = freeLoopEval.comp figureEightSnd := by
  ext p; simp [p.2]

/-- Functoriality of `FigureEightSpace` under continuous maps. -/
@[expose] def figureEightMap (f : C(X, Y)) : C(FigureEightSpace X, FigureEightSpace Y) :=
  ⟨fun p ↦ ⟨(freeLoopMap f p.1.1, freeLoopMap f p.1.2), congrArg f p.2⟩,
    Continuous.subtype_mk
      (((freeLoopMap f).continuous.comp figureEightFst.continuous).prodMk
        ((freeLoopMap f).continuous.comp figureEightSnd.continuous)) _⟩

@[simp] theorem figureEightMap_apply (f : C(X, Y)) (p : FigureEightSpace X) :
    (figureEightMap f p).1 = (freeLoopMap f p.1.1, freeLoopMap f p.1.2) := rfl

private theorem projIcc_zero_eq : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) :=
  Set.projIcc_left (a := (0 : ℝ)) (b := 1) zero_le_one

private theorem projIcc_one_eq : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) :=
  Set.projIcc_right (a := (0 : ℝ)) (b := 1) zero_le_one

private def figureEightConcatUncurry : C(FigureEightSpace X × I, X) :=
  ⟨fun q ↦ if (q.2 : ℝ) ≤ 1 / 2 then
      q.1.1.1 (TauCeti.unitToCircle (Set.projIcc 0 1 zero_le_one (2 * (q.2 : ℝ))))
    else
      q.1.1.2 (TauCeti.unitToCircle (Set.projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1))),
    Continuous.if_le
      (continuous_eval.comp ((figureEightFst.continuous.comp continuous_fst).prodMk
        (TauCeti.unitToCircle.continuous.comp (continuous_projIcc.comp
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))))
      (continuous_eval.comp ((figureEightSnd.continuous.comp continuous_fst).prodMk
        (TauCeti.unitToCircle.continuous.comp (continuous_projIcc.comp
          ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
            continuous_const)))))
      (continuous_subtype_val.comp continuous_snd) continuous_const fun q hq ↦ by
        have h2' : 2 * (q.2 : ℝ) - 1 = 0 := by linarith
        have h2 : 2 * (q.2 : ℝ) = 1 := by linarith
        rw [h2', h2, projIcc_one_eq, projIcc_zero_eq, TauCeti.unitToCircle_one,
          TauCeti.unitToCircle_zero]
        exact q.1.2⟩

private theorem figureEightConcatUncurry_closed (p : FigureEightSpace X) :
    ContinuousMap.curry figureEightConcatUncurry p 0 =
      ContinuousMap.curry figureEightConcatUncurry p 1 := by
  change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _
  have h0 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : ¬ (((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc, ite_eq_right_iff.mpr fun hc ↦ absurd hc h1]
  have h20 : 2 * ((0 : I) : ℝ) = 0 := by norm_num
  have h21 : 2 * ((1 : I) : ℝ) - 1 = 1 := by norm_num
  rw [h20, h21, projIcc_zero_eq, projIcc_one_eq, TauCeti.unitToCircle_zero,
    TauCeti.unitToCircle_one]
  exact p.2

private def figureEightConcatClosedUnitPath :
    C(FigureEightSpace X, TauCeti.ClosedUnitPath X) :=
  ⟨fun p ↦ ⟨ContinuousMap.curry figureEightConcatUncurry p, figureEightConcatUncurry_closed p⟩,
    Continuous.subtype_mk (ContinuousMap.curry figureEightConcatUncurry).continuous _⟩

/-- Continuous loop concatenation `LX ×_X LX → LX` of the Chas–Sullivan correspondence. -/
def figureEightConcat : C(FigureEightSpace X, C(Circle, X)) :=
  (⟨TauCeti.circleMapHomeomorphClosedUnitPath.symm,
    TauCeti.circleMapHomeomorphClosedUnitPath.symm.continuous⟩ :
      C(TauCeti.ClosedUnitPath X, C(Circle, X))).comp figureEightConcatClosedUnitPath

/-- Explicit formula for `figureEightConcat` along `TauCeti.unitToCircle`. -/
theorem figureEightConcat_unitToCircle (p : FigureEightSpace X) (t : I) :
    figureEightConcat p (TauCeti.unitToCircle t) =
      if (t : ℝ) ≤ 1 / 2 then
        p.1.1 (TauCeti.unitToCircle (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))))
      else
        p.1.2 (TauCeti.unitToCircle (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))) := by
  change TauCeti.circleMapHomeomorphClosedUnitPath.symm
    (figureEightConcatClosedUnitPath p) (TauCeti.unitToCircle t) = _
  rw [TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle]; rfl

/-- Compatibility of `figureEightConcat` with `Path.trans`. -/
theorem figureEightConcat_unitToCircle_eq_trans (p : FigureEightSpace X) (t : I) :
    figureEightConcat p (TauCeti.unitToCircle t) =
      ((TauCeti.basedMapCircleOneHomeomorphPath (p.1.1 1) ⟨p.1.1, rfl⟩).trans
        (TauCeti.basedMapCircleOneHomeomorphPath (p.1.1 1) ⟨p.1.2, p.2.symm⟩)) t := by
  rw [figureEightConcat_unitToCircle, Path.trans_apply]
  split_ifs with ht
  · have hmem : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
    rw [Set.projIcc_of_mem zero_le_one hmem,
      TauCeti.basedMapCircleOneHomeomorphPath_apply (p.1.1 1) ⟨p.1.1, rfl⟩]
  · have hmem : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
    rw [Set.projIcc_of_mem zero_le_one hmem,
      TauCeti.basedMapCircleOneHomeomorphPath_apply (p.1.1 1) ⟨p.1.2, p.2.symm⟩]

@[simp] theorem figureEightConcat_apply_one (p : FigureEightSpace X) :
    figureEightConcat p 1 = p.1.1 1 := by
  have h := figureEightConcat_unitToCircle p 0
  rw [TauCeti.unitToCircle_zero] at h
  have h20 : 2 * ((0 : I) : ℝ) = 0 := by norm_num
  rw [h, ite_eq_left_iff.mpr fun hc ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) hc, h20,
    projIcc_zero_eq, TauCeti.unitToCircle_zero]

/-- Basepoint evaluation commutes with `figureEightConcat` and `figureEightFst`. -/
theorem freeLoopEval_comp_figureEightConcat :
    (freeLoopEval (X := X)).comp figureEightConcat = freeLoopEval.comp figureEightFst := by
  ext p; simp

@[simp] theorem figureEightConcat_const_const (x : X) :
    figureEightConcat ⟨(freeLoopConst x, freeLoopConst x), rfl⟩ = freeLoopConst x := by
  ext w; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective w
  rw [figureEightConcat_unitToCircle]; split_ifs <;> rfl

private theorem joined_of_closedPathHomotopy {x : X} {α β : C(Circle, X)}
    {p q : Path x x} (H : Path.Homotopy p q)
    (hα : ∀ t : I, α (TauCeti.unitToCircle t) = p t)
    (hβ : ∀ t : I, β (TauCeti.unitToCircle t) = q t) : Joined α β := by
  have hcur : Continuous fun s : I ↦
      TauCeti.circleMapHomeomorphClosedUnitPath.symm
        ⟨ContinuousMap.curry H.toContinuousMap s, by
          change H (s, 0) = H (s, 1)
          rw [H.eq_fst s (Or.inl rfl), H.eq_fst s (Or.inr rfl)]
          exact p.source.trans p.target.symm⟩ :=
    TauCeti.circleMapHomeomorphClosedUnitPath.symm.continuous.comp
      (Continuous.subtype_mk (ContinuousMap.curry H.toContinuousMap).continuous _)
  refine ⟨⟨⟨_, hcur⟩, ?_, ?_⟩⟩
  · ext w; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective w
    rw [TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle]
    change H (0, t) = _; rw [H.apply_zero, hα]; rfl
  · ext w; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective w
    rw [TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle]
    change H (1, t) = _; rw [H.apply_one, hβ]; rfl

/-- Right homotopy unit law for figure-eight loop concatenation. -/
theorem figureEightConcat_const_right_joined (γ : C(Circle, X)) :
    Joined (figureEightConcat ⟨(γ, freeLoopConst (γ 1)), rfl⟩) γ := by
  let ω := TauCeti.basedMapCircleOneHomeomorphPath (γ 1) ⟨γ, rfl⟩
  have hconst : TauCeti.basedMapCircleOneHomeomorphPath (γ 1) ⟨freeLoopConst (γ 1), rfl⟩ =
      Path.refl (γ 1) := by ext t; exact TauCeti.basedMapCircleOneHomeomorphPath_apply _ _ t
  refine joined_of_closedPathHomotopy (Path.Homotopy.transRefl ω) (fun t ↦ ?_) (fun t ↦ ?_)
  · rw [figureEightConcat_unitToCircle_eq_trans, hconst]
  · exact (TauCeti.basedMapCircleOneHomeomorphPath_apply (γ 1) ⟨γ, rfl⟩ t).symm

/-- Left homotopy unit law for figure-eight loop concatenation. -/
theorem figureEightConcat_const_left_joined (γ : C(Circle, X)) :
    Joined (figureEightConcat ⟨(freeLoopConst (γ 1), γ), rfl⟩) γ := by
  let ω := TauCeti.basedMapCircleOneHomeomorphPath (γ 1) ⟨γ, rfl⟩
  have hconst : TauCeti.basedMapCircleOneHomeomorphPath (γ 1) ⟨freeLoopConst (γ 1), rfl⟩ =
      Path.refl (γ 1) := by ext t; exact TauCeti.basedMapCircleOneHomeomorphPath_apply _ _ t
  refine joined_of_closedPathHomotopy (Path.Homotopy.reflTrans ω) (fun t ↦ ?_) (fun t ↦ ?_)
  · rw [figureEightConcat_unitToCircle_eq_trans]; change (TauCeti.basedMapCircleOneHomeomorphPath
      (γ 1) ⟨freeLoopConst (γ 1), rfl⟩ |>.trans ω) t = _; rw [hconst]
  · exact (TauCeti.basedMapCircleOneHomeomorphPath_apply (γ 1) ⟨γ, rfl⟩ t).symm

/-- Naturality of figure-eight loop concatenation under continuous maps. -/
theorem freeLoopMap_figureEightConcat (f : C(X, Y)) (p : FigureEightSpace X) :
    freeLoopMap f (figureEightConcat p) = figureEightConcat (figureEightMap f p) := by
  ext w; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective w
  simp only [freeLoopMap_apply, figureEightConcat_unitToCircle, figureEightMap_apply]
  split_ifs <;> rfl

end FreeLoopSpace

/-! ### 2. Vigué-Poirrier–Sullivan (VPS) Sullivan model of the free loop space -/

section OddDerivationLift

variable {K : Type u} [CommRing K] {W : Type u} [AddCommGroup W] [Module K W]

private theorem signedSym_hom_ind {H : TauCeti.InternalGrading K W ℤ}
    (P : TauCeti.SignedSym H → Prop) (h0 : P 0) (h1 : P 1)
    (hgen : ∀ {p : ℤ} {x : W}, x ∈ H.piece p → P (TauCeti.SignedSym.generator H x))
    (hmul : ∀ {p q : ℤ} {u v : TauCeti.SignedSym H},
      u ∈ TauCeti.signedSymPiece H p → v ∈ TauCeti.signedSymPiece H q → P u → P v → P (u * v))
    (hadd : ∀ {u v : TauCeti.SignedSym H}, P u → P v → P (u + v))
    (hsmul : ∀ (r : K) {u : TauCeti.SignedSym H}, P u → P (r • u))
    (a : TauCeti.SignedSym H) : P a := by
  induction a using DirectSum.Decomposition.inductionOn (TauCeti.signedSymPiece H) with
  | zero => exact h0
  | @homogeneous _ x =>
    exact (TauCeti.SignedSym.homogeneous_induction H
      (P := fun q c ↦ c ∈ TauCeti.signedSymPiece H q ∧ P c)
      ⟨SetLike.GradedOne.one_mem, h1⟩
      (fun _ _ hv ↦ ⟨TauCeti.generator_mem_signedSymPiece H hv, hgen hv⟩)
      (fun _ _ _ _ hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, hmul hu.1 hv.1 hu.2 hv.2⟩)
      (fun _ ↦ ⟨zero_mem _, h0⟩)
      (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, hadd hu.2 hv.2⟩)
      (fun _ r _ hu ↦ ⟨Submodule.smul_mem _ r hu.1, hsmul r hu.2⟩) x.2).2
  | add _ _ hx hy => exact hadd hx hy

private theorem negOnePow_add_mul_odd {p q k : ℤ} (hk : Odd k) :
    p.negOnePow * (p * (q + k)).negOnePow = (p * q).negOnePow := by
  obtain ⟨m, rfl⟩ := hk
  have h1 : p + p * (q + (2 * m + 1)) = p * q + 2 * (p * (m + 1)) := by ring
  rw [← Int.negOnePow_add, h1, Int.negOnePow_add,
    Int.negOnePow_even (2 * (p * (m + 1))) ⟨p * (m + 1), by ring⟩, mul_one]

private theorem negOnePow_mul_odd_left {p q k : ℤ} (hk : Odd k) :
    ((p + k) * q).negOnePow = (p * q).negOnePow * q.negOnePow := by
  obtain ⟨m, rfl⟩ := hk
  have h1 : (p + (2 * m + 1)) * q = p * q + q + 2 * (m * q) := by ring
  rw [h1, Int.negOnePow_add, Int.negOnePow_even (2 * (m * q)) ⟨m * q, by ring⟩, mul_one,
    Int.negOnePow_add]

private def oddDerivMatrixLift {H : TauCeti.InternalGrading K W ℤ} {k : ℤ} (hk : Odd k)
    (δ : W →ₗ[K] TauCeti.SignedSym H)
    (hδ : TauCeti.LinearMap.IsHomogeneous δ H.piece (TauCeti.signedSymPiece H) k) :
    TauCeti.SignedSym H →ₐ[K] Matrix (Fin 2) (Fin 2) (TauCeti.SignedSym H) := by
  let twist := TauCeti.InternalGrading.koszulTwistAlgEquiv (TauCeti.signedSymPiece H) 1
  let F : W →ₗ[K] Matrix (Fin 2) (Fin 2) (TauCeti.SignedSym H) :=
    { toFun := fun x ↦ Matrix.of ![![twist (TauCeti.SignedSym.generator H x), δ x],
                          ![0, TauCeti.SignedSym.generator H x]]
      map_add' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp }
  refine TauCeti.SignedSym.lift H F fun p q x y hx hy ↦ ?_
  rw [← Int.negOnePow_def, Units.smul_def]
  have hgx := TauCeti.generator_mem_signedSymPiece H hx
  have hgy := TauCeti.generator_mem_signedSymPiece H hy
  have hδx := hδ.map_mem hx
  have hδy := hδ.map_mem hy
  have hcomm : ∀ {a b : TauCeti.SignedSym H} {r s : ℤ},
      a ∈ TauCeti.signedSymPiece H r → b ∈ TauCeti.signedSymPiece H s →
      a * b = ((r * s).negOnePow : ℤ) • (b * a) := fun ha hb ↦
    (instIsGradedCommutativeSignedSymPiece H).mul_comm_koszul_zsmul ha hb
  have hτx : twist (TauCeti.SignedSym.generator H x) =
      p.negOnePow • TauCeti.SignedSym.generator H x := by
    rw [TauCeti.InternalGrading.koszulTwistAlgEquiv_apply_of_mem _ 1 hgx, one_mul]
  have hτy : twist (TauCeti.SignedSym.generator H y) =
      q.negOnePow • TauCeti.SignedSym.generator H y := by
    rw [TauCeti.InternalGrading.koszulTwistAlgEquiv_apply_of_mem _ 1 hgy, one_mul]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
      mul_zero, add_zero, hτx, hτy, smul_mul_assoc, mul_smul_comm]
    rw [hcomm hgx hgy]; simp only [Units.smul_def, smul_smul]; congr 1; ring
  · simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, hτx, hτy, smul_mul_assoc, smul_add]
    rw [hcomm hgx hδy, hcomm hδx hgy, add_comm]
    have hs1 : p.negOnePow • ((p * (q + k)).negOnePow : ℤ) •
        (δ y * TauCeti.SignedSym.generator H x) =
        ((p * q).negOnePow : ℤ) • (δ y * TauCeti.SignedSym.generator H x) := by
      rw [← Units.smul_def, smul_smul, negOnePow_add_mul_odd hk, Units.smul_def]
    have hs2 : (((p + k) * q).negOnePow : ℤ) • (TauCeti.SignedSym.generator H y * δ x) =
        ((p * q).negOnePow : ℤ) • (q.negOnePow • (TauCeti.SignedSym.generator H y * δ x)) := by
      rw [← Units.smul_def, ← Units.smul_def, smul_smul, negOnePow_mul_odd_left hk]
    rw [hs1, hs2, add_comm]
  · simp [F, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
      zero_mul, zero_add]
    exact hcomm hgx hgy

private theorem oddDerivMatrixLift_diag {H : TauCeti.InternalGrading K W ℤ} {k : ℤ} (hk : Odd k)
    (δ : W →ₗ[K] TauCeti.SignedSym H)
    (hδ : TauCeti.LinearMap.IsHomogeneous δ H.piece (TauCeti.signedSymPiece H) k)
    (a : TauCeti.SignedSym H) :
    oddDerivMatrixLift hk δ hδ a 0 0 =
        TauCeti.InternalGrading.koszulTwistAlgEquiv (TauCeti.signedSymPiece H) 1 a ∧
      oddDerivMatrixLift hk δ hδ a 1 0 = 0 ∧ oddDerivMatrixLift hk δ hδ a 1 1 = a := by
  induction a using TauCeti.SignedSym.induction with
  | algebraMap _ => simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  | generator _ => simp [oddDerivMatrixLift, TauCeti.SignedSym.lift_generator]
  | mul _ _ ha hb =>
    simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  | add _ _ ha hb => simp [map_add, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

/-- Universal extension of any homogeneous odd-degree generator map `δ` (`Odd k`) to an odd
graded derivation on `TauCeti.SignedSym H`. -/
def liftOddDerivation {H : TauCeti.InternalGrading K W ℤ} {k : ℤ} (hk : Odd k)
    (δ : W →ₗ[K] TauCeti.SignedSym H)
    (hδ : TauCeti.LinearMap.IsHomogeneous δ H.piece (TauCeti.signedSymPiece H) k) :
    TauCeti.SignedSym H →ₗ[K] TauCeti.SignedSym H where
  toFun a := oddDerivMatrixLift hk δ hδ a 0 1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp] theorem liftOddDerivation_generator {H : TauCeti.InternalGrading K W ℤ} {k : ℤ} (hk : Odd k)
    (δ : W →ₗ[K] TauCeti.SignedSym H)
    (hδ : TauCeti.LinearMap.IsHomogeneous δ H.piece (TauCeti.signedSymPiece H) k) (x : W) :
    liftOddDerivation hk δ hδ (TauCeti.SignedSym.generator H x) = δ x := by
  simp [liftOddDerivation, oddDerivMatrixLift, TauCeti.SignedSym.lift_generator]

/-- Graded Leibniz rule for `liftOddDerivation`. -/
theorem liftOddDerivation_mul {H : TauCeti.InternalGrading K W ℤ} {k : ℤ} (hk : Odd k)
    (δ : W →ₗ[K] TauCeti.SignedSym H)
    (hδ : TauCeti.LinearMap.IsHomogeneous δ H.piece (TauCeti.signedSymPiece H) k)
    {p : ℤ} {a : TauCeti.SignedSym H} (ha : a ∈ TauCeti.signedSymPiece H p)
    (b : TauCeti.SignedSym H) :
    liftOddDerivation hk δ hδ (a * b) =
      liftOddDerivation hk δ hδ a * b + p.negOnePow • (a * liftOddDerivation hk δ hδ b) := by
  have hd := oddDerivMatrixLift_diag hk δ hδ a; have hdb := oddDerivMatrixLift_diag hk δ hδ b
  change (oddDerivMatrixLift hk δ hδ (a * b)) 0 1 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hd.1, hdb.2.2,
    TauCeti.InternalGrading.koszulTwistAlgEquiv_apply_of_mem _ 1 ha, one_mul, smul_mul_assoc,
    add_comm]; rfl

@[simp] theorem liftOddDerivation_one {H : TauCeti.InternalGrading K W ℤ} {k : ℤ} (hk : Odd k)
    (δ : W →ₗ[K] TauCeti.SignedSym H)
    (hδ : TauCeti.LinearMap.IsHomogeneous δ H.piece (TauCeti.signedSymPiece H) k) :
    liftOddDerivation hk δ hδ 1 = 0 := by
  change (oddDerivMatrixLift hk δ hδ 1) 0 1 = 0; rw [map_one]; simp

/-- Homogeneity of degree `k` for `liftOddDerivation`. -/
theorem isHomogeneous_liftOddDerivation {H : TauCeti.InternalGrading K W ℤ} {k : ℤ} (hk : Odd k)
    (δ : W →ₗ[K] TauCeti.SignedSym H)
    (hδ : TauCeti.LinearMap.IsHomogeneous δ H.piece (TauCeti.signedSymPiece H) k) :
    TauCeti.LinearMap.IsHomogeneous (liftOddDerivation hk δ hδ)
      (TauCeti.signedSymPiece H) (TauCeti.signedSymPiece H) k := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro p a ha
  refine (TauCeti.SignedSym.homogeneous_induction H
    (P := fun q c ↦ c ∈ TauCeti.signedSymPiece H q ∧
      liftOddDerivation hk δ hδ c ∈ TauCeti.signedSymPiece H (q + k))
    ⟨SetLike.GradedOne.one_mem, by rw [liftOddDerivation_one]; exact zero_mem _⟩
    (fun _ _ hx ↦ ⟨TauCeti.generator_mem_signedSymPiece H hx, by
      rw [liftOddDerivation_generator]; exact hδ.map_mem hx⟩)
    (fun q r u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, by
      rw [liftOddDerivation_mul hk δ hδ hu.1 v]
      have h1 : liftOddDerivation hk δ hδ u * v ∈ TauCeti.signedSymPiece H (q + r + k) := by
        simpa [add_assoc, add_comm, add_left_comm] using SetLike.mul_mem_graded hu.2 hv.1
      have h2 : u * liftOddDerivation hk δ hδ v ∈ TauCeti.signedSymPiece H (q + r + k) := by
        simpa [add_assoc] using SetLike.mul_mem_graded hu.1 hv.2
      exact add_mem h1 (Submodule.smul_of_tower_mem _ _ h2)⟩)
    (fun _ ↦ ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩)
    (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, by rw [map_add]; exact add_mem hu.2 hv.2⟩)
    (fun _ r _ hu ↦ ⟨Submodule.smul_mem _ r hu.1, by
      rw [map_smul]; exact Submodule.smul_mem _ r hu.2⟩) ha).2

/-- `liftOddDerivation` is a degree-`k` graded derivation on `TauCeti.SignedSym H`. -/
theorem isGradedDerivation_liftOddDerivation {H : TauCeti.InternalGrading K W ℤ} {k : ℤ}
    (hk : Odd k) (δ : W →ₗ[K] TauCeti.SignedSym H)
    (hδ : TauCeti.LinearMap.IsHomogeneous δ H.piece (TauCeti.signedSymPiece H) k) :
    TauCeti.IsGradedDerivation (TauCeti.signedSymPiece H) k (liftOddDerivation hk δ hδ) := by
  rw [TauCeti.isGradedDerivation_iff]
  refine ⟨fun _ _ ha ↦ (isHomogeneous_liftOddDerivation hk δ hδ).map_mem ha, fun p a ha b ↦ ?_⟩
  rw [liftOddDerivation_mul hk δ hδ ha b]
  obtain ⟨m, rfl⟩ := hk
  have h1 : (2 * m + 1) * p = p + 2 * (m * p) := by ring
  rw [h1, Int.negOnePow_add, Int.negOnePow_even (2 * (m * p)) ⟨m * p, by ring⟩, mul_one]

/-- Any graded derivation of `TauCeti.SignedSym H` vanishing on all generators is zero. -/
theorem eq_zero_of_isGradedDerivation_generator {H : TauCeti.InternalGrading K W ℤ} {m : ℤ}
    {E : TauCeti.SignedSym H →ₗ[K] TauCeti.SignedSym H}
    (hE : TauCeti.IsGradedDerivation (TauCeti.signedSymPiece H) m E)
    (hgen : ∀ x : W, E (TauCeti.SignedSym.generator H x) = 0) : E = 0 := by
  ext a; rw [LinearMap.zero_apply]
  exact signedSym_hom_ind (fun c ↦ E c = 0) (map_zero E) hE.map_one (fun _ ↦ hgen _)
    (fun hu _ hpu hpv ↦ by rw [hE.leibniz hu, hpu, hpv, zero_mul, mul_zero, smul_zero, add_zero])
    (fun hpu hpv ↦ by rw [map_add, hpu, hpv, add_zero])
    (fun r _ hpu ↦ by rw [map_smul, hpu, smul_zero]) a

end OddDerivationLift

section VPSModel

variable {K : Type u} [CommRing K] {V : Type u} [AddCommGroup V] [Module K V]

/-- Doubled generator grading $V \oplus \overline{V}$ placing $(0, v)$ in degree $|v| - 1$. -/
abbrev vpsGrading (G : TauCeti.InternalGrading K V ℤ) : TauCeti.InternalGrading K (V × V) ℤ :=
  G.prod (G.shift 1)

/-- Grading pieces of `vpsGrading`. -/
theorem vpsGrading_piece (G : TauCeti.InternalGrading K V ℤ) (p : ℤ) :
    (vpsGrading G).piece p = (G.piece p).prod (G.piece (p + 1)) := by
  rw [TauCeti.InternalGrading.prod_piece, TauCeti.InternalGrading.shift_piece]

/-- Generator assignment `(v, w) ↦ (0, v)` for the degree-`-1` VPS shift derivation $s$. -/
@[expose] def vpsShiftGen (G : TauCeti.InternalGrading K V ℤ) :
    V × V →ₗ[K] TauCeti.SignedSym (vpsGrading G) :=
  (TauCeti.SignedSym.generator (vpsGrading G)).comp
    ((LinearMap.inr K V V).comp (LinearMap.fst K V V))

@[simp] theorem vpsShiftGen_apply (G : TauCeti.InternalGrading K V ℤ) (z : V × V) :
    vpsShiftGen G z = TauCeti.SignedSym.generator (vpsGrading G) (0, z.1) := rfl

/-- Homogeneity of degree `-1` for `vpsShiftGen`. -/
theorem isHomogeneous_vpsShiftGen (G : TauCeti.InternalGrading K V ℤ) :
    TauCeti.LinearMap.IsHomogeneous (vpsShiftGen G)
      (vpsGrading G).piece (TauCeti.signedSymPiece (vpsGrading G)) (-1) := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro p z hz; rw [vpsShiftGen_apply]
  refine TauCeti.generator_mem_signedSymPiece (vpsGrading G) ?_
  rw [vpsGrading_piece] at hz ⊢; exact ⟨zero_mem _, by simpa using hz.1⟩

/-- Canonical degree-`-1` derivation $s$ on $\Lambda(V \oplus \overline{V})$ sending
$(v, 0) \mapsto (0, v)$ and $(0, v) \mapsto 0$. -/
def vpsShiftDeriv (G : TauCeti.InternalGrading K V ℤ) :
    TauCeti.SignedSym (vpsGrading G) →ₗ[K] TauCeti.SignedSym (vpsGrading G) :=
  liftOddDerivation (by decide : Odd (-1 : ℤ)) (vpsShiftGen G) (isHomogeneous_vpsShiftGen G)

@[simp] theorem vpsShiftDeriv_generator (G : TauCeti.InternalGrading K V ℤ) (z : V × V) :
    vpsShiftDeriv G (TauCeti.SignedSym.generator (vpsGrading G) z) =
      TauCeti.SignedSym.generator (vpsGrading G) (0, z.1) :=
  liftOddDerivation_generator _ _ _ z

/-- Graded Leibniz rule for `vpsShiftDeriv`. -/
theorem vpsShiftDeriv_mul (G : TauCeti.InternalGrading K V ℤ) {p : ℤ}
    {a : TauCeti.SignedSym (vpsGrading G)} (ha : a ∈ TauCeti.signedSymPiece (vpsGrading G) p)
    (b : TauCeti.SignedSym (vpsGrading G)) :
    vpsShiftDeriv G (a * b) = vpsShiftDeriv G a * b + p.negOnePow • (a * vpsShiftDeriv G b) :=
  liftOddDerivation_mul _ _ _ ha b

/-- Homogeneity of degree `-1` for `vpsShiftDeriv`. -/
theorem isHomogeneous_vpsShiftDeriv (G : TauCeti.InternalGrading K V ℤ) :
    TauCeti.LinearMap.IsHomogeneous (vpsShiftDeriv G)
      (TauCeti.signedSymPiece (vpsGrading G)) (TauCeti.signedSymPiece (vpsGrading G)) (-1) :=
  isHomogeneous_liftOddDerivation _ _ _

/-- `vpsShiftDeriv` is a degree-`-1` graded derivation. -/
theorem isGradedDerivation_vpsShiftDeriv (G : TauCeti.InternalGrading K V ℤ) :
    TauCeti.IsGradedDerivation (TauCeti.signedSymPiece (vpsGrading G)) (-1) (vpsShiftDeriv G) :=
  isGradedDerivation_liftOddDerivation _ _ _

/-- The canonical VPS shift derivation satisfies $s^2 = 0$ over any commutative ring `K`. -/
theorem vpsShiftDeriv_comp_self (G : TauCeti.InternalGrading K V ℤ) :
    vpsShiftDeriv G ∘ₗ vpsShiftDeriv G = 0 := by
  ext a; rw [LinearMap.comp_apply, LinearMap.zero_apply]
  refine signedSym_hom_ind (fun c ↦ vpsShiftDeriv G (vpsShiftDeriv G c) = 0)
    (by simp) (by simp [vpsShiftDeriv]) (fun _ ↦ by simp [vpsShiftDeriv_generator])
    (fun {q _ u v} hu _ hpu hpv ↦ ?_) (fun hpu hpv ↦ by simp [hpu, hpv])
    (fun r _ hpu ↦ by simp [hpu]) a
  have hsu := (isHomogeneous_vpsShiftDeriv G).map_mem hu
  rw [vpsShiftDeriv_mul G hu v, map_add, LinearMap.map_smul_of_tower,
    vpsShiftDeriv_mul G hsu v, vpsShiftDeriv_mul G hu _, hpu, hpv, zero_mul, mul_zero,
    smul_zero, zero_add, add_zero]
  have hsign : (q + (-1)).negOnePow = -q.negOnePow := by
    rw [Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, mul_neg_one]
  rw [hsign, Units.neg_smul, neg_add_cancel]

@[simp] theorem vpsShiftDeriv_apply_self (G : TauCeti.InternalGrading K V ℤ)
    (a : TauCeti.SignedSym (vpsGrading G)) : vpsShiftDeriv G (vpsShiftDeriv G a) = 0 :=
  LinearMap.congr_fun (vpsShiftDeriv_comp_self G) a

/-- Generator differential assignment `D(v, 0) = inl (δ v)`, `D(0, v) = -s (inl (δ v))`. -/
def vpsGenDiff (G : TauCeti.InternalGrading K V ℤ) (δ : V →ₗ[K] TauCeti.SignedSym G) :
    V × V →ₗ[K] TauCeti.SignedSym (vpsGrading G) :=
  LinearMap.coprod ((TauCeti.SignedSym.inl G (G.shift 1)).toAlgHom.toLinearMap.comp δ)
    (-(vpsShiftDeriv G).comp ((TauCeti.SignedSym.inl G (G.shift 1)).toAlgHom.toLinearMap.comp δ))

@[simp] theorem vpsGenDiff_apply (G : TauCeti.InternalGrading K V ℤ)
    (δ : V →ₗ[K] TauCeti.SignedSym G) (z : V × V) :
    vpsGenDiff G δ z = TauCeti.SignedSym.inl G (G.shift 1) (δ z.1) -
      vpsShiftDeriv G (TauCeti.SignedSym.inl G (G.shift 1) (δ z.2)) := by
  simp [vpsGenDiff, sub_eq_add_neg]

/-- Action of `vpsGenDiff` on base generators `(v, 0)`. -/
theorem vpsGenDiff_inl (G : TauCeti.InternalGrading K V ℤ) (δ : V →ₗ[K] TauCeti.SignedSym G)
    (v : V) : vpsGenDiff G δ (v, 0) = TauCeti.SignedSym.inl G (G.shift 1) (δ v) := by simp

/-- Action of `vpsGenDiff` on shifted generators `(0, v)`. -/
theorem vpsGenDiff_inr (G : TauCeti.InternalGrading K V ℤ) (δ : V →ₗ[K] TauCeti.SignedSym G)
    (v : V) : vpsGenDiff G δ (0, v) =
      -vpsShiftDeriv G (TauCeti.SignedSym.inl G (G.shift 1) (δ v)) :=
  by simp

/-- Homogeneity of degree `+1` for `vpsGenDiff`. -/
theorem isHomogeneous_vpsGenDiff (G : TauCeti.InternalGrading K V ℤ)
    {δ : V →ₗ[K] TauCeti.SignedSym G}
    (hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1) :
    TauCeti.LinearMap.IsHomogeneous (vpsGenDiff G δ)
      (vpsGrading G).piece (TauCeti.signedSymPiece (vpsGrading G)) 1 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro p z hz
  rw [vpsGrading_piece] at hz; rw [vpsGenDiff_apply]
  have h1 := (TauCeti.SignedSym.inl G (G.shift 1)).map_mem (hδ.map_mem hz.1)
  have h2a := (TauCeti.SignedSym.inl G (G.shift 1)).map_mem (hδ.map_mem hz.2)
  have h2 := (isHomogeneous_vpsShiftDeriv G).map_mem h2a
  have hdeg : p + 1 + 1 + (-1) = p + 1 := by omega
  rw [hdeg] at h2; exact sub_mem h1 h2

/-- The Vigué-Poirrier–Sullivan differential `D` on `TauCeti.SignedSym (vpsGrading G)`. -/
@[expose] def vpsDifferential (G : TauCeti.InternalGrading K V ℤ) (δ : V →ₗ[K] TauCeti.SignedSym G)
    (hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1) :
    TauCeti.SignedSym (vpsGrading G) →ₗ[K] TauCeti.SignedSym (vpsGrading G) :=
  TauCeti.SignedSym.liftDerivation (vpsGenDiff G δ) (isHomogeneous_vpsGenDiff G hδ) (uzpow_one (-1))

/-- Homogeneity of degree `+1` for `vpsDifferential`. -/
theorem isHomogeneous_vpsDifferential (G : TauCeti.InternalGrading K V ℤ)
    (δ : V →ₗ[K] TauCeti.SignedSym G)
    (hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1) :
    TauCeti.LinearMap.IsHomogeneous (vpsDifferential G δ hδ)
      (TauCeti.signedSymPiece (vpsGrading G)) (TauCeti.signedSymPiece (vpsGrading G)) 1 :=
  TauCeti.SignedSym.isHomogeneous_liftDerivation _ (uzpow_one (-1))

/-- `vpsDifferential` is a degree-`+1` graded derivation. -/
theorem isGradedDerivation_vpsDifferential (G : TauCeti.InternalGrading K V ℤ)
    (δ : V →ₗ[K] TauCeti.SignedSym G)
    (hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1) :
    TauCeti.IsGradedDerivation (TauCeti.signedSymPiece (vpsGrading G)) 1
      (vpsDifferential G δ hδ) := by
  rw [TauCeti.isGradedDerivation_iff]
  refine ⟨fun _ _ ha ↦ (isHomogeneous_vpsDifferential G δ hδ).map_mem ha, fun _ _ ha b ↦ ?_⟩
  rw [vpsDifferential, one_mul]
  exact TauCeti.SignedSym.liftDerivation_mul (isHomogeneous_vpsGenDiff G hδ) (uzpow_one (-1)) ha b

/-- The VPS differential extends the base differential `liftDerivation δ` along `SignedSym.inl`. -/
theorem vpsDifferential_inl (G : TauCeti.InternalGrading K V ℤ)
    {δ : V →ₗ[K] TauCeti.SignedSym G}
    (hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1)
    (a : TauCeti.SignedSym G) :
    vpsDifferential G δ hδ (TauCeti.SignedSym.inl G (G.shift 1) a) =
      TauCeti.SignedSym.inl G (G.shift 1)
        (TauCeti.SignedSym.liftDerivation δ hδ (uzpow_one (-1)) a) := by
  refine signedSym_hom_ind (fun c ↦ vpsDifferential G δ hδ (TauCeti.SignedSym.inl G (G.shift 1) c) =
      TauCeti.SignedSym.inl G (G.shift 1)
        (TauCeti.SignedSym.liftDerivation δ hδ (uzpow_one (-1)) c))
    (by simp) (by simp [vpsDifferential])
    (fun _ ↦ by
      rw [TauCeti.SignedSym.inl_generator, vpsDifferential,
        TauCeti.SignedSym.liftDerivation_generator, vpsGenDiff_inl,
        TauCeti.SignedSym.liftDerivation_generator])
    (fun {p _ u v} hu _ hpu hpv ↦ ?_) (fun hpu hpv ↦ by simp [hpu, hpv])
    (fun r _ hpu ↦ by simp [hpu]) a
  have hinl : TauCeti.SignedSym.inl G (G.shift 1) u ∈ TauCeti.signedSymPiece (vpsGrading G) p :=
    (TauCeti.SignedSym.inl G (G.shift 1)).map_mem hu
  have hsmul : ∀ c : TauCeti.SignedSym G,
      TauCeti.SignedSym.inl G (G.shift 1) (p.negOnePow • c) =
        p.negOnePow • TauCeti.SignedSym.inl G (G.shift 1) c := fun c ↦ by
    rcases Int.units_eq_one_or p.negOnePow with hp | hp <;> simp [hp]
  rw [map_mul, vpsDifferential,
    TauCeti.SignedSym.liftDerivation_mul (isHomogeneous_vpsGenDiff G hδ) (uzpow_one (-1)) hinl,
    TauCeti.SignedSym.liftDerivation_mul hδ (uzpow_one (-1)) hu, ← Int.negOnePow_def,
    map_add, map_mul, hsmul, map_mul]
  change vpsDifferential G δ hδ (TauCeti.SignedSym.inl G (G.shift 1) u) * _ +
    p.negOnePow • (_ * vpsDifferential G δ hδ (TauCeti.SignedSym.inl G (G.shift 1) v)) = _
  rw [hpu, hpv]

/-- Anticommutation `D ∘ s + s ∘ D = 0` between the VPS differential and shift derivation. -/
theorem vpsDifferential_anticomm_vpsShiftDeriv (G : TauCeti.InternalGrading K V ℤ)
    {δ : V →ₗ[K] TauCeti.SignedSym G}
    (hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1) :
    vpsDifferential G δ hδ ∘ₗ vpsShiftDeriv G + vpsShiftDeriv G ∘ₗ vpsDifferential G δ hδ = 0 := by
  have hbr : TauCeti.gradedEndBracket 1 (-1) (vpsDifferential G δ hδ) (vpsShiftDeriv G) =
      vpsDifferential G δ hδ ∘ₗ vpsShiftDeriv G +
        vpsShiftDeriv G ∘ₗ vpsDifferential G δ hδ := by
    rw [TauCeti.gradedEndBracket_def]
    have hsign : ((1 : ℤ) * (-1)).negOnePow = -1 := by decide
    rw [hsign, Units.neg_smul, one_smul, sub_neg_eq_add]
  rw [← hbr]
  refine eq_zero_of_isGradedDerivation_generator
    ((isGradedDerivation_vpsDifferential G δ hδ).gradedEndBracket
      (isGradedDerivation_vpsShiftDeriv G)) fun z ↦ ?_
  rw [hbr, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    vpsShiftDeriv_generator, vpsDifferential, TauCeti.SignedSym.liftDerivation_generator,
    TauCeti.SignedSym.liftDerivation_generator, vpsGenDiff_inr, vpsGenDiff_apply,
    map_sub, vpsShiftDeriv_apply_self, sub_zero, neg_add_cancel]

/-- `vpsShiftDeriv G` is a degree-`-1` DG derivation for the VPS differential `D`. -/
theorem isDGDerivation_vpsShiftDeriv (G : TauCeti.InternalGrading K V ℤ)
    {δ : V →ₗ[K] TauCeti.SignedSym G}
    (hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1) :
    TauCeti.IsDGDerivation (TauCeti.signedSymPiece (vpsGrading G))
      (vpsDifferential G δ hδ) (-1) (vpsShiftDeriv G) := by
  rw [TauCeti.isDGDerivation_iff]
  refine ⟨isGradedDerivation_vpsShiftDeriv G, ?_⟩
  rw [TauCeti.gradedEndBracket_def]
  have hsign : ((1 : ℤ) * (-1)).negOnePow = -1 := by decide
  rw [hsign, Units.neg_smul, one_smul, sub_neg_eq_add]
  exact vpsDifferential_anticomm_vpsShiftDeriv G hδ

/-- If `(SignedSym G, d)` is a DG algebra, then `(SignedSym (vpsGrading G), vpsDifferential)` is
again a DG algebra ($D^2 = 0$). -/
theorem isDGAlgebra_vpsDifferential (G : TauCeti.InternalGrading K V ℤ)
    {δ : V →ₗ[K] TauCeti.SignedSym G}
    {hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1}
    (hDG : TauCeti.IsDGAlgebra (TauCeti.signedSymPiece G)
      (TauCeti.SignedSym.liftDerivation δ hδ (uzpow_one (-1)))) :
    TauCeti.IsDGAlgebra (TauCeti.signedSymPiece (vpsGrading G)) (vpsDifferential G δ hδ) := by
  rw [vpsDifferential, TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff]
  intro z
  change vpsDifferential G δ hδ (vpsGenDiff G δ z) = 0
  rw [vpsGenDiff_apply, map_sub, vpsDifferential_inl G hδ]
  have hanti : ∀ a, vpsDifferential G δ hδ (vpsShiftDeriv G a) =
      -vpsShiftDeriv G (vpsDifferential G δ hδ a) := fun a ↦
    eq_neg_of_add_eq_zero_left
      (LinearMap.congr_fun (vpsDifferential_anticomm_vpsShiftDeriv G hδ) a)
  rw [hanti, vpsDifferential_inl G hδ]
  have hd0 := (TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff hδ).mp hDG
  rw [hd0 z.1, hd0 z.2, map_zero, map_zero, neg_zero, sub_zero]

/-- Explicit square-zero identity `D ∘ D = 0` for the VPS differential. -/
theorem vpsDifferential_comp_self (G : TauCeti.InternalGrading K V ℤ)
    {δ : V →ₗ[K] TauCeti.SignedSym G}
    {hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1}
    (hDG : TauCeti.IsDGAlgebra (TauCeti.signedSymPiece G)
      (TauCeti.SignedSym.liftDerivation δ hδ (uzpow_one (-1)))) :
    vpsDifferential G δ hδ ∘ₗ vpsDifferential G δ hδ = 0 :=
  LinearMap.ext (isDGAlgebra_vpsDifferential G hDG).sq_zero

private theorem augmentation_vpsShiftDeriv (G : TauCeti.InternalGrading K V ℤ)
    (a : TauCeti.SignedSym (vpsGrading G)) :
    TauCeti.SignedSym.augmentation (vpsGrading G) (vpsShiftDeriv G a) = 0 :=
  signedSym_hom_ind (fun c ↦ TauCeti.SignedSym.augmentation (vpsGrading G) (vpsShiftDeriv G c) = 0)
    (by simp) (by simp [vpsShiftDeriv])
    (fun _ ↦ by rw [vpsShiftDeriv_generator, TauCeti.SignedSym.augmentation_generator])
    (fun hu _ hpu hpv ↦ by
      rw [vpsShiftDeriv_mul G hu, map_add, map_mul, hpu, zero_mul, zero_add,
        Units.smul_def, map_zsmul, map_mul, hpv, mul_zero, smul_zero])
    (fun hpu hpv ↦ by simp [hpu, hpv]) (fun r _ hpu ↦ by simp [hpu]) a

private theorem linearRetract_vpsShiftDeriv (G : TauCeti.InternalGrading K V ℤ)
    (a : TauCeti.SignedSym (vpsGrading G)) :
    TauCeti.SignedSym.linearRetract (vpsGrading G) (vpsShiftDeriv G a) =
      (0, (TauCeti.SignedSym.linearRetract (vpsGrading G) a).1) := by
  refine signedSym_hom_ind
    (fun c ↦ TauCeti.SignedSym.linearRetract (vpsGrading G) (vpsShiftDeriv G c) =
      (0, (TauCeti.SignedSym.linearRetract (vpsGrading G) c).1))
    (by simp [Prod.zero_eq_mk]) (by simp [vpsShiftDeriv, Prod.zero_eq_mk])
    (fun _ ↦ by
      rw [vpsShiftDeriv_generator, TauCeti.SignedSym.linearRetract_generator,
        TauCeti.SignedSym.linearRetract_generator])
    (fun {q _ u v} hu _ hpu hpv ↦ ?_) (fun hpu hpv ↦ by simp [hpu, hpv])
    (fun r _ hpu ↦ by simp [hpu]) a
  rw [vpsShiftDeriv_mul G hu v, map_add, LinearMap.map_smul_of_tower,
    TauCeti.SignedSym.linearRetract_mul, TauCeti.SignedSym.linearRetract_mul,
    TauCeti.SignedSym.linearRetract_mul, augmentation_vpsShiftDeriv, augmentation_vpsShiftDeriv,
    zero_smul, zero_smul, zero_add, add_zero, hpu, hpv]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [add_comm]
  · have haug := TauCeti.SignedSym.augmentation_eq_zero_of_mem_signedSymPiece_ne_zero hq0 hu
    simp [haug]

private theorem inl_mem_decomposableSubmodule (G : TauCeti.InternalGrading K V ℤ)
    {a : TauCeti.SignedSym G} (ha : a ∈ TauCeti.SignedSym.decomposableSubmodule G) :
    TauCeti.SignedSym.inl G (G.shift 1) a ∈
      TauCeti.SignedSym.decomposableSubmodule (vpsGrading G) := by
  have haug : ∀ b : TauCeti.SignedSym G,
      TauCeti.SignedSym.augmentation (vpsGrading G) (TauCeti.SignedSym.inl G (G.shift 1) b) =
        TauCeti.SignedSym.augmentation G b := fun b ↦ by
    induction b using TauCeti.SignedSym.induction with
    | algebraMap _ => simp
    | generator _ =>
      rw [TauCeti.SignedSym.inl_generator, TauCeti.SignedSym.augmentation_generator,
        TauCeti.SignedSym.augmentation_generator]
    | mul _ _ h₁ h₂ => rw [map_mul, map_mul, map_mul, h₁, h₂]
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  have hlin : ∀ b : TauCeti.SignedSym G,
      TauCeti.SignedSym.linearRetract (vpsGrading G) (TauCeti.SignedSym.inl G (G.shift 1) b) =
        (TauCeti.SignedSym.linearRetract G b, 0) := fun b ↦ by
    induction b using TauCeti.SignedSym.induction with
    | algebraMap _ => simp [Prod.zero_eq_mk]
    | generator _ =>
      rw [TauCeti.SignedSym.inl_generator, TauCeti.SignedSym.linearRetract_generator,
        TauCeti.SignedSym.linearRetract_generator]
    | mul _ _ h₁ h₂ =>
      rw [map_mul, TauCeti.SignedSym.linearRetract_mul, TauCeti.SignedSym.linearRetract_mul,
        haug, haug, h₁, h₂]; simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; simp
  rw [TauCeti.SignedSym.mem_decomposableSubmodule_iff] at ha ⊢
  exact ⟨by rw [haug, ha.1], by rw [hlin, ha.2]; rfl⟩

/-- Minimality of `δ` implies minimality of `vpsGenDiff G δ`. -/
theorem isMinimalDifferential_vpsGenDiff (G : TauCeti.InternalGrading K V ℤ)
    {δ : V →ₗ[K] TauCeti.SignedSym G}
    (hmin : TauCeti.SignedSym.IsMinimalDifferential G δ) :
    TauCeti.SignedSym.IsMinimalDifferential (vpsGrading G) (vpsGenDiff G δ) := by
  rw [TauCeti.SignedSym.isMinimalDifferential_iff_decomposableSubmodule] at hmin ⊢
  intro z; rw [vpsGenDiff_apply]
  have h1 := inl_mem_decomposableSubmodule G (hmin z.1)
  have h2a := inl_mem_decomposableSubmodule G (hmin z.2)
  rw [TauCeti.SignedSym.mem_decomposableSubmodule_iff] at h2a
  exact sub_mem h1 ((TauCeti.SignedSym.mem_decomposableSubmodule_iff _).mpr
    ⟨augmentation_vpsShiftDeriv G _, by rw [linearRetract_vpsShiftDeriv, h2a.2]; rfl⟩)

private theorem sullivanFiltration_homogeneous_span (G : TauCeti.InternalGrading K V ℤ)
    (δ : V →ₗ[K] TauCeti.SignedSym G) (n : ℕ) :
    sullivanFiltration G δ n ≤
      Submodule.span K { x : V | x ∈ sullivanFiltration G δ n ∧ ∃ p : ℤ, x ∈ G.piece p } := by
  cases n with
  | zero => simp
  | succ _ =>
    exact iSup_le fun p _ hv ↦ Submodule.subset_span ⟨Submodule.mem_iSup_of_mem p hv, p, hv.1⟩

private theorem inl_and_shift_mem_signedSymSubalgebra (G : TauCeti.InternalGrading K V ℤ)
    {U : Submodule K V}
    (hU : U ≤ Submodule.span K { x : V | x ∈ U ∧ ∃ p : ℤ, x ∈ G.piece p })
    {a : TauCeti.SignedSym G} (ha : a ∈ signedSymSubalgebra G U) :
    TauCeti.SignedSym.inl G (G.shift 1) a ∈ signedSymSubalgebra (vpsGrading G) (U.prod U) ∧
      vpsShiftDeriv G (TauCeti.SignedSym.inl G (G.shift 1) a) ∈
        signedSymSubalgebra (vpsGrading G) (U.prod U) := by
  let S := signedSymSubalgebra (vpsGrading G) (U.prod U)
  let T : Submodule K (TauCeti.SignedSym G) :=
    Submodule.span K { c : TauCeti.SignedSym G |
      (∃ p : ℤ, c ∈ TauCeti.signedSymPiece G p) ∧
        TauCeti.SignedSym.inl G (G.shift 1) c ∈ S ∧
        vpsShiftDeriv G (TauCeti.SignedSym.inl G (G.shift 1) c) ∈ S }
  have hT_sub : ∀ c ∈ T, TauCeti.SignedSym.inl G (G.shift 1) c ∈ S ∧
      vpsShiftDeriv G (TauCeti.SignedSym.inl G (G.shift 1) c) ∈ S := fun c hc ↦
    Submodule.span_induction (fun _ hx ↦ ⟨hx.2.1, hx.2.2⟩) ⟨by simp, by simp⟩
      (fun _ _ _ _ hx hy ↦ ⟨by rw [map_add]; exact add_mem hx.1 hy.1,
        by rw [map_add, map_add]; exact add_mem hx.2 hy.2⟩)
      (fun r _ _ hx ↦ ⟨by rw [map_smul]; exact S.smul_mem hx.1 r,
        by rw [map_smul, map_smul]; exact S.smul_mem hx.2 r⟩) hc
  have hT_one : (1 : TauCeti.SignedSym G) ∈ T :=
    Submodule.subset_span ⟨⟨0, SetLike.GradedOne.one_mem⟩, by simp, by simp [vpsShiftDeriv]⟩
  have hT_mul : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T := by
    intro x hx
    refine Submodule.span_induction ?_ (fun _ _ ↦ by rw [zero_mul]; exact zero_mem T)
      (fun _ _ _ _ h₁ h₂ y hy ↦ by rw [add_mul]; exact add_mem (h₁ y hy) (h₂ y hy))
      (fun r _ _ h₁ y hy ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem T r (h₁ y hy)) hx
    rintro c₁ ⟨⟨p₁, hp₁⟩, hc₁_inl, hc₁_s⟩ y hy
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact zero_mem T)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
      (fun r _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem T r h₁) hy
    rintro c₂ ⟨⟨p₂, hp₂⟩, hc₂_inl, hc₂_s⟩
    refine Submodule.subset_span ⟨⟨p₁ + p₂, SetLike.mul_mem_graded hp₁ hp₂⟩,
      by rw [map_mul]; exact S.mul_mem hc₁_inl hc₂_inl, ?_⟩
    have hc₁_piece : TauCeti.SignedSym.inl G (G.shift 1) c₁ ∈
        TauCeti.signedSymPiece (vpsGrading G) p₁ :=
      (TauCeti.SignedSym.inl G (G.shift 1)).map_mem hp₁
    rw [map_mul, vpsShiftDeriv_mul G hc₁_piece]
    exact S.add_mem (S.mul_mem hc₁_s hc₂_inl)
      (S.toSubmodule.smul_of_tower_mem _ (S.mul_mem hc₁_inl hc₂_s))
  refine hT_sub a (Algebra.adjoin_induction ?_
    (fun r ↦ by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem T r hT_one)
    (fun _ _ _ _ hx hy ↦ add_mem hx hy) (fun _ _ _ _ hx hy ↦ hT_mul _ hx _ hy) ha)
  rintro _ ⟨u, hu, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun r _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem T r hx) (hU hu)
  rintro x ⟨hxU, p, hxp⟩
  refine Submodule.subset_span ⟨⟨p, TauCeti.generator_mem_signedSymPiece G hxp⟩, ?_, ?_⟩
  · rw [TauCeti.SignedSym.inl_generator]
    exact Algebra.subset_adjoin ⟨(x, 0), ⟨hxU, zero_mem U⟩, rfl⟩
  · rw [TauCeti.SignedSym.inl_generator, vpsShiftDeriv_generator]
    exact Algebra.subset_adjoin ⟨(0, x), ⟨zero_mem U, hxU⟩, rfl⟩

/-- Sullivan nilpotence of `(G, δ)` passes to `(vpsGrading G, vpsGenDiff G δ)`. -/
theorem isSullivanNilpotent_vpsGenDiff (G : TauCeti.InternalGrading K V ℤ)
    {δ : V →ₗ[K] TauCeti.SignedSym G} (hnil : IsSullivanNilpotent G δ) :
    IsSullivanNilpotent (vpsGrading G) (vpsGenDiff G δ) := by
  have hle : ∀ n : ℕ, (sullivanFiltration G δ n).prod (sullivanFiltration G δ n) ≤
      sullivanFiltration (vpsGrading G) (vpsGenDiff G δ) n := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      have hsub : signedSymSubalgebra (vpsGrading G)
            ((sullivanFiltration G δ m).prod (sullivanFiltration G δ m)) ≤
          signedSymSubalgebra (vpsGrading G)
            (sullivanFiltration (vpsGrading G) (vpsGenDiff G δ) m) :=
        Algebra.adjoin_mono (Set.image_mono ih)
      have hδ_le : sullivanFiltration G δ (m + 1) ≤
          (signedSymSubalgebra G (sullivanFiltration G δ m)).toSubmodule.comap δ :=
        iSup_le fun _ ↦ inf_le_right
      have hstep : ∀ (f : V →ₗ[K] V × V),
          (∀ {p : ℤ} {x : V}, x ∈ sullivanFiltration G δ (m + 1) → x ∈ G.piece p →
            f x ∈ sullivanFiltration (vpsGrading G) (vpsGenDiff G δ) (m + 1)) →
          ∀ {u : V}, u ∈ sullivanFiltration G δ (m + 1) →
            f u ∈ sullivanFiltration (vpsGrading G) (vpsGenDiff G δ) (m + 1) := by
        intro f hf u hu
        refine Submodule.span_induction
          (s := { x : V | x ∈ sullivanFiltration G δ (m + 1) ∧ ∃ p : ℤ, x ∈ G.piece p })
          (fun _ hx ↦ hf hx.1 hx.2.choose_spec) (by simp)
          (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
          (fun r _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx)
          (sullivanFiltration_homogeneous_span G δ (m + 1) hu)
      rintro ⟨v, w⟩ ⟨hv, hw⟩
      have hdecomp : (v, w) = LinearMap.inl K V V v + LinearMap.inr K V V w := by ext <;> simp
      rw [hdecomp]
      refine add_mem (hstep (LinearMap.inl K V V) (fun {p x} hx hxp ↦ ?_) hv)
        (hstep (LinearMap.inr K V V) (fun {p x} hx hxp ↦ ?_) hw)
      · have hmem := (inl_and_shift_mem_signedSymSubalgebra G
          (sullivanFiltration_homogeneous_span G δ m) (hδ_le hx)).1
        refine mem_sullivanFiltration_succ_of_mem_piece (vpsGrading G) (vpsGenDiff G δ)
          (p := p) (by rw [vpsGrading_piece]; exact ⟨hxp, zero_mem _⟩) ?_
        change vpsGenDiff G δ (x, 0) ∈ _; rw [vpsGenDiff_inl]; exact hsub hmem
      · have hmem := (inl_and_shift_mem_signedSymSubalgebra G
          (sullivanFiltration_homogeneous_span G δ m) (hδ_le hx)).2
        refine mem_sullivanFiltration_succ_of_mem_piece (vpsGrading G) (vpsGenDiff G δ)
          (p := p - 1) (by rw [vpsGrading_piece]; exact ⟨zero_mem _, by simpa using hxp⟩) ?_
        change vpsGenDiff G δ (0, x) ∈ _; rw [vpsGenDiff_inr]; exact neg_mem (hsub hmem)
  rw [isSullivanNilpotent_iff] at hnil ⊢; rw [eq_top_iff]; rintro ⟨v, w⟩ _
  have hmap_le : ∀ (f : V →ₗ[K] V × V),
      (∀ n x, x ∈ sullivanFiltration G δ n →
        f x ∈ sullivanFiltration (vpsGrading G) (vpsGenDiff G δ) n) →
      ∀ u : V, f u ∈ ⨆ n : ℕ, sullivanFiltration (vpsGrading G) (vpsGenDiff G δ) n := by
    intro f hf u
    have hu : u ∈ ⨆ n : ℕ, sullivanFiltration G δ n := by rw [hnil]; trivial
    have hle' : (⨆ n : ℕ, sullivanFiltration G δ n).map f ≤
        ⨆ n : ℕ, sullivanFiltration (vpsGrading G) (vpsGenDiff G δ) n := by
      rw [Submodule.map_iSup]
      exact iSup_le fun n _ ⟨x, hx, hfx⟩ ↦ hfx ▸ Submodule.mem_iSup_of_mem n (hf n x hx)
    exact hle' ⟨u, hu, rfl⟩
  have hdecomp : (v, w) = LinearMap.inl K V V v + LinearMap.inr K V V w := by ext <;> simp
  rw [hdecomp]
  exact add_mem
    (hmap_le (LinearMap.inl K V V) (fun n _ hx ↦ hle n ⟨hx, zero_mem _⟩) v)
    (hmap_le (LinearMap.inr K V V) (fun n _ hx ↦ hle n ⟨zero_mem _, hx⟩) w)

/-- The Vigué-Poirrier–Sullivan cochain CDGA $(\Lambda(V \oplus \overline{V}), D)$ attached to
any minimal Sullivan algebra `M`. -/
@[expose] def vpsModelCdga (M : MinimalSullivanAlgebra K) : CochainCDGA K where
  Carrier := TauCeti.SignedSym (vpsGrading M.grading)
  piece := TauCeti.signedSymPiece (vpsGrading M.grading)
  d := vpsDifferential M.grading M.δ M.isHomogeneous_δ
  isCommDG :=
    ⟨isDGAlgebra_vpsDifferential M.grading M.isDG,
      instIsGradedCommutativeSignedSymPiece (vpsGrading M.grading)⟩
  piece_neg q hq := by
    rw [TauCeti.signedSymPiece_eq_span, Submodule.span_eq_bot]
    rintro a ⟨n, d, x, hx, rfl, rfl⟩
    have hex : ∃ i, d i < 0 := by
      by_contra! hge
      have hsum : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ ↦ hge i
      omega
    obtain ⟨i, hi⟩ := hex
    have hbot : (vpsGrading M.grading).piece (d i) = ⊥ := by
      rw [vpsGrading_piece, M.piece_nonpos (by omega), M.piece_nonpos (by omega)]
      exact (Submodule.eq_bot_iff _).mpr fun _ h ↦ Prod.ext h.1 h.2
    have hxi : x i = 0 := (Submodule.eq_bot_iff _).mp hbot _ (hx i)
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by rw [hxi, map_zero]⟩)

/-- **Vigué-Poirrier–Sullivan Minimal Model**: if `M` is simply connected (`piece p = ⊥` for
`p ≤ 1`), then its free loop space model is again a `MinimalSullivanAlgebra K`. -/
@[expose] def vpsModel (M : MinimalSullivanAlgebra K)
    (h1 : ∀ ⦃p : ℤ⦄, p ≤ 1 → M.grading.piece p = ⊥) : MinimalSullivanAlgebra K where
  Gen := M.Gen × M.Gen
  grading := vpsGrading M.grading
  piece_nonpos _ hp := by
    rw [vpsGrading_piece, h1 (by omega), h1 (by omega)]
    exact (Submodule.eq_bot_iff _).mpr fun _ h ↦ Prod.ext h.1 h.2
  δ := vpsGenDiff M.grading M.δ
  isHomogeneous_δ := isHomogeneous_vpsGenDiff M.grading M.isHomogeneous_δ
  isDG := isDGAlgebra_vpsDifferential M.grading M.isDG
  isMinimal := isMinimalDifferential_vpsGenDiff M.grading M.isMinimal
  isNilpotent := isSullivanNilpotent_vpsGenDiff M.grading M.isNilpotent

/-- The underlying CDGA of `vpsModel M h1` equals `vpsModelCdga M`. -/
theorem vpsModel_toCDGA (M : MinimalSullivanAlgebra K)
    (h1 : ∀ ⦃p : ℤ⦄, p ≤ 1 → M.grading.piece p = ⊥) : (vpsModel M h1).toCDGA = vpsModelCdga M := rfl

/-- Canonical CDGA inclusion $M \hookrightarrow (\Lambda(V \oplus \overline{V}), D)$, dual of
$\mathrm{ev}_1 : LX \to X$. -/
@[expose] def vpsIncl (M : MinimalSullivanAlgebra K) : M.toCDGA.Hom (vpsModelCdga M) where
  toGradedAlgHom := TauCeti.SignedSym.inl M.grading (M.grading.shift 1)
  map_d' a := by
    change vpsDifferential M.grading M.δ M.isHomogeneous_δ _ = _
    exact vpsDifferential_inl M.grading M.isHomogeneous_δ a

@[simp] theorem vpsIncl_apply (M : MinimalSullivanAlgebra K) (a : TauCeti.SignedSym M.grading) :
    vpsIncl M a = TauCeti.SignedSym.inl M.grading (M.grading.shift 1) a := rfl

private theorem isHomogeneous_fst_vps (G : TauCeti.InternalGrading K V ℤ) :
    TauCeti.LinearMap.IsHomogeneous (LinearMap.fst K V V) (vpsGrading G).piece G.piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro p z hz
  rw [vpsGrading_piece] at hz; simpa using hz.1

private def vpsProjAlgHom (G : TauCeti.InternalGrading K V ℤ) :
    TauCeti.SignedSym (vpsGrading G) →ₐ[K] TauCeti.SignedSym G :=
  TauCeti.SignedSym.map (vpsGrading G) G (LinearMap.fst K V V) (isHomogeneous_fst_vps G)

private theorem vpsProjAlgHom_inl (G : TauCeti.InternalGrading K V ℤ) (a : TauCeti.SignedSym G) :
    vpsProjAlgHom G (TauCeti.SignedSym.inl G (G.shift 1) a) = a := by
  have h : (vpsProjAlgHom G).comp (TauCeti.SignedSym.inl G (G.shift 1)).toAlgHom =
      AlgHom.id K (TauCeti.SignedSym G) :=
    TauCeti.SignedSym.hom_ext G fun v ↦ by
      change vpsProjAlgHom G (TauCeti.SignedSym.inl G (G.shift 1)
        (TauCeti.SignedSym.generator G v)) = _
      rw [TauCeti.SignedSym.inl_generator, vpsProjAlgHom, TauCeti.SignedSym.map_generator]; rfl
  exact AlgHom.congr_fun h a

private theorem vpsProjAlgHom_vpsShiftDeriv (G : TauCeti.InternalGrading K V ℤ)
    (a : TauCeti.SignedSym (vpsGrading G)) : vpsProjAlgHom G (vpsShiftDeriv G a) = 0 :=
  signedSym_hom_ind (fun c ↦ vpsProjAlgHom G (vpsShiftDeriv G c) = 0)
    (by simp) (by simp [vpsShiftDeriv])
    (fun _ ↦ by simp [vpsShiftDeriv_generator, vpsProjAlgHom, TauCeti.SignedSym.map_generator])
    (fun hu _ hpu hpv ↦ by
      rw [vpsShiftDeriv_mul G hu, map_add, map_mul, hpu, zero_mul, zero_add,
        Units.smul_def, map_zsmul, map_mul, hpv, mul_zero, smul_zero])
    (fun hpu hpv ↦ by simp [hpu, hpv]) (fun r _ hpu ↦ by simp [hpu]) a

private def vpsProjGradedHom (G : TauCeti.InternalGrading K V ℤ) :
    TauCeti.signedSymPiece (vpsGrading G) →ₐᵍ[K] TauCeti.signedSymPiece G where
  toAlgHom := vpsProjAlgHom G
  map_mem ha :=
    TauCeti.SignedSym.homogeneous_induction (vpsGrading G)
      (P := fun q c ↦ vpsProjAlgHom G c ∈ TauCeti.signedSymPiece G q)
      (by rw [map_one]; exact SetLike.GradedOne.one_mem)
      (fun _ _ hz ↦ by
        rw [vpsProjAlgHom, TauCeti.SignedSym.map_generator, LinearMap.fst_apply]
        rw [vpsGrading_piece] at hz; exact TauCeti.generator_mem_signedSymPiece G hz.1)
      (fun _ _ _ _ hu hv ↦ by rw [map_mul]; exact SetLike.mul_mem_graded hu hv)
      (fun _ ↦ by rw [map_zero]; exact zero_mem _)
      (fun _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun _ r _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) ha

/-- Canonical CDGA projection $(\Lambda(V \oplus \overline{V}), D) \twoheadrightarrow M$ sending
$\bar{v} \mapsto 0$, dual of $c : X \to LX$. -/
def vpsProj (M : MinimalSullivanAlgebra K) : (vpsModelCdga M).Hom M.toCDGA where
  toGradedAlgHom := vpsProjGradedHom M.grading
  map_d' := d_comp_gradedAlgHom (isHomogeneous_vpsGenDiff M.grading M.isHomogeneous_δ) M.toCDGA
    (vpsProjGradedHom M.grading) fun z ↦ by
      change TauCeti.SignedSym.liftDerivation M.δ M.isHomogeneous_δ (uzpow_one (-1))
        (vpsProjAlgHom M.grading (TauCeti.SignedSym.generator (vpsGrading M.grading) z)) =
        vpsProjAlgHom M.grading (vpsGenDiff M.grading M.δ z)
      rw [vpsProjAlgHom, TauCeti.SignedSym.map_generator, LinearMap.fst_apply,
        TauCeti.SignedSym.liftDerivation_generator]
      change M.δ z.1 = vpsProjAlgHom M.grading (vpsGenDiff M.grading M.δ z)
      rw [vpsGenDiff_apply, map_sub, vpsProjAlgHom_inl, vpsProjAlgHom_vpsShiftDeriv, sub_zero]

@[simp] theorem vpsProj_generator (M : MinimalSullivanAlgebra K) (z : M.Gen × M.Gen) :
    vpsProj M (TauCeti.SignedSym.generator (vpsGrading M.grading) z) =
      TauCeti.SignedSym.generator M.grading z.1 := by
  change vpsProjAlgHom M.grading (TauCeti.SignedSym.generator (vpsGrading M.grading) z) = _
  rw [vpsProjAlgHom, TauCeti.SignedSym.map_generator]; rfl

/-- The VPS projection vanishes on the image of `vpsShiftDeriv`. -/
theorem vpsProj_vpsShiftDeriv (M : MinimalSullivanAlgebra K)
    (a : TauCeti.SignedSym (vpsGrading M.grading)) : vpsProj M (vpsShiftDeriv M.grading a) = 0 :=
  vpsProjAlgHom_vpsShiftDeriv M.grading a

@[simp] theorem vpsProj_comp_vpsIncl (M : MinimalSullivanAlgebra K) :
    (vpsProj M).comp (vpsIncl M) = TauCeti.DGAlgHom.id M.toCDGA.isDG := by
  ext a; rw [TauCeti.DGAlgHom.comp_apply, TauCeti.DGAlgHom.id_apply, vpsIncl_apply]
  exact vpsProjAlgHom_inl M.grading a

end VPSModel

/-! ### 3. Algebraic $S^1$-action, cohomology BV descent, and Gerstenhaber bracket -/

section BVAndGerstenhaber

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

variable (𝒜) in
/-- The **Gerstenhaber / BV bracket** derived from `Δ` on `(A, 𝒜)`, identifying with
`TauCeti.tianTodorovBracket`. -/
abbrev gerstenhaberBracket (Δ : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  TauCeti.tianTodorovBracket 𝒜 Δ

/-- Evaluation formula for `gerstenhaberBracket` on homogeneous first arguments. -/
theorem gerstenhaberBracket_apply_of_mem {Δ : A →ₗ[R] A} {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (b : A) :
    gerstenhaberBracket 𝒜 Δ a b =
      p.negOnePow • (Δ (a * b) - Δ a * b - p.negOnePow • (a * Δ b)) := by
  rw [gerstenhaberBracket, TauCeti.tianTodorovBracket_apply_of_mem ha b]
  simp only [smul_sub, smul_smul, Int.units_mul_self, one_smul]

/-- Every degree-`-1` graded derivation has identically vanishing Gerstenhaber bracket. -/
theorem gerstenhaberBracket_eq_zero_of_isGradedDerivation {s : A →ₗ[R] A}
    (hs : TauCeti.IsGradedDerivation 𝒜 (-1) s) (a b : A) : gerstenhaberBracket 𝒜 s a b = 0 :=
  TauCeti.tianTodorovBracket_eq_zero_of_isGradedDerivation hs a b

/-- Every square-zero degree-`-1` graded derivation is a (degenerate) BV operator. -/
theorem isBVOperator_of_isGradedDerivation_sq_zero {s : A →ₗ[R] A}
    (hs : TauCeti.IsGradedDerivation 𝒜 (-1) s) (hsq : s ∘ₗ s = 0) : TauCeti.IsBVOperator 𝒜 s := by
  rw [TauCeti.isBVOperator_iff]
  refine ⟨fun i x hx ↦ by simpa [sub_eq_add_neg] using hs.map_mem hx, ⟨hs.map_one, hsq⟩,
    fun _ _ _ _ _ _ _ ↦ by simp [TauCeti.tianTodorovBracket_eq_zero_of_isGradedDerivation hs]⟩

/-- Graded Poisson/Leibniz identity for the Gerstenhaber bracket of a BV operator. -/
theorem gerstenhaberBracket_leibniz {Δ : A →ₗ[R] A} (hΔ : TauCeti.IsBVOperator 𝒜 Δ)
    {p q : ℤ} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (c : A) :
    gerstenhaberBracket 𝒜 Δ a (b * c) = gerstenhaberBracket 𝒜 Δ a b * c +
      ((p - 1) * q).negOnePow • (b * gerstenhaberBracket 𝒜 Δ a c) :=
  hΔ.tianTodorovBracket_mul ha hb c

/-- Derivation property of a BV operator `Δ` with respect to its Gerstenhaber bracket. -/
theorem bv_map_gerstenhaberBracket {Δ : A →ₗ[R] A} (hΔ : TauCeti.IsBVOperator 𝒜 Δ)
    {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (b : A) :
    Δ (gerstenhaberBracket 𝒜 Δ a b) = gerstenhaberBracket 𝒜 Δ (Δ a) b +
      (p - 1).negOnePow • gerstenhaberBracket 𝒜 Δ a (Δ b) :=
  hΔ.map_tianTodorovBracket ha b

/-- Graded skew-symmetry of the Gerstenhaber bracket of a BV operator. -/
theorem gerstenhaberBracket_skew [TauCeti.IsGradedCommutative 𝒜] {Δ : A →ₗ[R] A}
    (hΔ : TauCeti.IsBVOperator 𝒜 Δ) {p q : ℤ} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    gerstenhaberBracket 𝒜 Δ a b = -(((p - 1) * (q - 1)).negOnePow • gerstenhaberBracket 𝒜 Δ b a) :=
  hΔ.tianTodorovBracket_skew ha hb

/-- Graded Jacobi identity for the Gerstenhaber bracket of a BV operator. -/
theorem gerstenhaberBracket_jacobi {Δ : A →ₗ[R] A}
    (hΔ : TauCeti.IsBVOperator 𝒜 Δ) {p q : ℤ} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (c : A) :
    gerstenhaberBracket 𝒜 Δ a (gerstenhaberBracket 𝒜 Δ b c) =
      gerstenhaberBracket 𝒜 Δ (gerstenhaberBracket 𝒜 Δ a b) c +
        ((p - 1) * (q - 1)).negOnePow • gerstenhaberBracket 𝒜 Δ b (gerstenhaberBracket 𝒜 Δ a c) :=
  hΔ.tianTodorovBracket_jacobi ha hb c

/-- In any differential BV algebra `(𝒜, d, Δ)`, `Δ` preserves `d`-cycles and `d`-boundaries. -/
theorem diffBV_map_mem_cycles {d Δ : A →ₗ[R] A} (h : TauCeti.IsDiffBVAlgebra 𝒜 d Δ)
    {z : A} (hz : z ∈ h.isDGAlgebra.cycles) : Δ z ∈ h.isDGAlgebra.cycles := by
  rw [h.isDGAlgebra.mem_cycles] at hz ⊢; rw [h.map_d_map_bv, hz, map_zero, neg_zero]

/-- In any differential BV algebra `(𝒜, d, Δ)`, `Δ` maps `d`-boundaries into `d`-boundaries. -/
theorem diffBV_map_mem_boundaries {d Δ : A →ₗ[R] A} (h : TauCeti.IsDiffBVAlgebra 𝒜 d Δ)
    {z : h.isDGAlgebra.cycles} (hz : z ∈ h.isDGAlgebra.boundaries) :
    (⟨Δ (z : A), diffBV_map_mem_cycles h z.2⟩ : h.isDGAlgebra.cycles) ∈
      h.isDGAlgebra.boundaries := by
  rw [h.isDGAlgebra.mem_boundaries] at hz ⊢; obtain ⟨u, hu⟩ := hz
  exact ⟨-Δ u, by change d (-Δ u) = Δ (z : A); rw [map_neg, h.map_d_map_bv, neg_neg, hu]⟩

/-- Descent of the BV operator `Δ` of any differential BV algebra `(𝒜, d, Δ)` to cohomology. -/
@[expose] def cohomologyBVOperator {d Δ : A →ₗ[R] A} (h : TauCeti.IsDiffBVAlgebra 𝒜 d Δ) :
    h.isDGAlgebra.Cohomology →ₗ[R] h.isDGAlgebra.Cohomology :=
  Submodule.mapQ (h.isDGAlgebra.boundaries.asIdeal.restrictScalars R)
    (h.isDGAlgebra.boundaries.asIdeal.restrictScalars R)
    ((Δ.comp h.isDGAlgebra.cycles.val.toLinearMap).codRestrict h.isDGAlgebra.cycles.toSubmodule
      fun z ↦ diffBV_map_mem_cycles h z.2)
    (fun _ hz ↦ TwoSidedIdeal.mem_asIdeal.mpr
      (diffBV_map_mem_boundaries h (TwoSidedIdeal.mem_asIdeal.mp hz)))

@[simp] theorem cohomologyBVOperator_mk {d Δ : A →ₗ[R] A} (h : TauCeti.IsDiffBVAlgebra 𝒜 d Δ)
    (z : h.isDGAlgebra.cycles) :
    cohomologyBVOperator h (Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal z) =
      Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal
        ⟨Δ (z : A), diffBV_map_mem_cycles h z.2⟩ := rfl

/-- The descended cohomology BV operator `cohomologyBVOperator h` squares to zero. -/
theorem cohomologyBVOperator_comp_self {d Δ : A →ₗ[R] A} (h : TauCeti.IsDiffBVAlgebra 𝒜 d Δ) :
    cohomologyBVOperator h ∘ₗ cohomologyBVOperator h = 0 := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.comp_apply, LinearMap.zero_apply, cohomologyBVOperator_mk, cohomologyBVOperator_mk]
  have h0 : (⟨Δ (Δ (z : A)), diffBV_map_mem_cycles h (diffBV_map_mem_cycles h z.2)⟩ :
      h.isDGAlgebra.cycles) = 0 := Subtype.ext (h.isBVOperator.sq_zero (z : A))
  rw [h0, map_zero]

/-- On homogeneous cohomology classes, the cohomology Gerstenhaber bracket is represented by the
chain-level Gerstenhaber bracket of `Δ`. -/
theorem gerstenhaberBracket_cohomologyBVOperator_mk {d Δ : A →ₗ[R] A}
    (h : TauCeti.IsDiffBVAlgebra 𝒜 d Δ) {p : ℤ} {x : h.isDGAlgebra.cycles}
    (hx : (x : A) ∈ 𝒜 p) (y : h.isDGAlgebra.cycles) :
    gerstenhaberBracket h.isDGAlgebra.cohomologyGrading (cohomologyBVOperator h)
        (Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal x)
        (Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal y) =
      Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal
        ⟨gerstenhaberBracket 𝒜 Δ (x : A) (y : A), by
          rw [h.isDGAlgebra.mem_cycles, h.map_d_tianTodorovBracket hx (y : A),
            h.isDGAlgebra.mem_cycles.mp x.2, h.isDGAlgebra.mem_cycles.mp y.2]; simp⟩ := by
  let q : h.isDGAlgebra.cycles →+* h.isDGAlgebra.Cohomology :=
    Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal
  have hsmul : ∀ (u : ℤˣ) (c : h.isDGAlgebra.cycles), q (u • c) = u • q c := fun u c ↦ by
    rcases Int.units_eq_one_or u with hu | hu <;> simp [hu, q]
  have hx_coh : q x ∈ h.isDGAlgebra.cohomologyGrading p :=
    h.isDGAlgebra.mem_cohomologyGrading.mpr ⟨x, hx, rfl⟩
  rw [gerstenhaberBracket, TauCeti.tianTodorovBracket_apply_of_mem hx_coh]
  change p.negOnePow • cohomologyBVOperator h (q x * q y) -
      p.negOnePow • (cohomologyBVOperator h (q x) * q y) - q x * cohomologyBVOperator h (q y) = _
  rw [← map_mul q x y, cohomologyBVOperator_mk, cohomologyBVOperator_mk, cohomologyBVOperator_mk]
  change p.negOnePow • q _ - p.negOnePow • (q _ * q y) - q x * q _ = q _
  rw [← map_mul q, ← map_mul q, ← hsmul, ← hsmul, ← map_sub q, ← map_sub q]
  congr 1; ext; exact (TauCeti.tianTodorovBracket_apply_of_mem hx (y : A)).symm

/-- **Cohomology Descent of Differential BV Algebras**: `cohomologyBVOperator h` is a genuine
`TauCeti.IsBVOperator` on cohomology `h.isDGAlgebra.Cohomology`. -/
theorem isBVOperator_cohomologyBVOperator {d Δ : A →ₗ[R] A} (h : TauCeti.IsDiffBVAlgebra 𝒜 d Δ) :
    TauCeti.IsBVOperator h.isDGAlgebra.cohomologyGrading (cohomologyBVOperator h) := by
  rw [TauCeti.isBVOperator_iff]
  refine ⟨?_, ⟨?_, cohomologyBVOperator_comp_self h⟩, ?_⟩
  · intro i x hx; obtain ⟨z, hz, rfl⟩ := h.isDGAlgebra.mem_cohomologyGrading.mp hx
    exact h.isDGAlgebra.mem_cohomologyGrading.mpr
      ⟨⟨Δ (z : A), diffBV_map_mem_cycles h z.2⟩, h.isBVOperator.map_mem hz, rfl⟩
  · change cohomologyBVOperator h (Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal 1) = 0
    rw [cohomologyBVOperator_mk]
    have h1 : (⟨Δ ((1 : h.isDGAlgebra.cycles) : A),
        diffBV_map_mem_cycles h (1 : h.isDGAlgebra.cycles).2⟩ : h.isDGAlgebra.cycles) = 0 :=
      Subtype.ext h.isBVOperator.map_one
    rw [h1, map_zero]
  · intro i j u hu v hv w
    obtain ⟨x, hx, rfl⟩ := h.isDGAlgebra.mem_cohomologyGrading.mp hu
    obtain ⟨y, hy, rfl⟩ := h.isDGAlgebra.mem_cohomologyGrading.mp hv
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    let q : h.isDGAlgebra.cycles →+* h.isDGAlgebra.Cohomology :=
      Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal
    have hsmul : ∀ (c : ℤˣ) (t : h.isDGAlgebra.cycles), q (c • t) = c • q t := fun c t ↦ by
      rcases Int.units_eq_one_or c with hc | hc <;> simp [hc, q]
    change gerstenhaberBracket _ (cohomologyBVOperator h) (q x) (q y * q z) = _
    rw [← map_mul q y z, gerstenhaberBracket_cohomologyBVOperator_mk h hx (y * z),
      gerstenhaberBracket_cohomologyBVOperator_mk h hx y,
      gerstenhaberBracket_cohomologyBVOperator_mk h hx z]
    change q _ = q _ * q z + ((i - 1) * j).negOnePow • (q y * q _)
    rw [← map_mul q, ← map_mul q, ← hsmul, ← map_add q]
    congr 1; ext; exact h.isBVOperator.tianTodorovBracket_mul hx hy (z : A)

end BVAndGerstenhaber

section VPSBVStructure

variable {K : Type u} [CommRing K]

/-- The VPS shift derivation `vpsShiftDeriv G` is a (degenerate) BV operator. -/
theorem isBVOperator_vpsShiftDeriv {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) :
    TauCeti.IsBVOperator (TauCeti.signedSymPiece (vpsGrading G)) (vpsShiftDeriv G) :=
  isBVOperator_of_isGradedDerivation_sq_zero
    (isGradedDerivation_vpsShiftDeriv G) (vpsShiftDeriv_comp_self G)

/-- `(vpsModelCdga M, D, s)` forms a differential BV algebra. -/
theorem isDiffBVAlgebra_vpsModel (M : MinimalSullivanAlgebra K) :
    TauCeti.IsDiffBVAlgebra (vpsModelCdga M).piece (vpsModelCdga M).d (vpsShiftDeriv M.grading) :=
  ⟨(vpsModelCdga M).isCommDG, isBVOperator_vpsShiftDeriv M.grading,
    vpsDifferential_anticomm_vpsShiftDeriv M.grading M.isHomogeneous_δ⟩

/-- Rational $S^1$-rotation BV operator $\Delta$ on the cohomology of the VPS model. -/
@[expose] def vpsCohomologyB (M : MinimalSullivanAlgebra K) :
    (vpsModelCdga M).isDG.Cohomology →ₗ[K] (vpsModelCdga M).isDG.Cohomology :=
  cohomologyBVOperator (isDiffBVAlgebra_vpsModel M)

@[simp] theorem vpsCohomologyB_mk (M : MinimalSullivanAlgebra K)
    (z : (vpsModelCdga M).isDG.cycles) :
    vpsCohomologyB M (Ideal.Quotient.mk (vpsModelCdga M).isDG.boundaries.asIdeal z) =
      Ideal.Quotient.mk (vpsModelCdga M).isDG.boundaries.asIdeal
        ⟨vpsShiftDeriv M.grading (z : (vpsModelCdga M).Carrier),
          diffBV_map_mem_cycles (isDiffBVAlgebra_vpsModel M) z.2⟩ := rfl

/-- The rational $S^1$-rotation operator `vpsCohomologyB M` squares to zero. -/
theorem vpsCohomologyB_comp_self (M : MinimalSullivanAlgebra K) :
    vpsCohomologyB M ∘ₗ vpsCohomologyB M = 0 :=
  cohomologyBVOperator_comp_self (isDiffBVAlgebra_vpsModel M)

/-- `vpsCohomologyB M` is a degree-`-1` graded derivation on VPS cohomology. -/
theorem isGradedDerivation_vpsCohomologyB (M : MinimalSullivanAlgebra K) :
    TauCeti.IsGradedDerivation (vpsModelCdga M).isDG.cohomologyGrading (-1) (vpsCohomologyB M) := by
  have heq : vpsCohomologyB M =
      (isDGDerivation_vpsShiftDeriv M.grading M.isHomogeneous_δ).cohomologyDerivation
        (vpsModelCdga M).isDG :=
    (isDGDerivation_vpsShiftDeriv M.grading M.isHomogeneous_δ).eq_cohomologyDerivation
      (vpsModelCdga M).isDG fun _ ↦ rfl
  rw [heq]
  exact (isDGDerivation_vpsShiftDeriv M.grading
    M.isHomogeneous_δ).isGradedDerivation_cohomologyDerivation (vpsModelCdga M).isDG

/-- `vpsCohomologyB M` is a BV operator on VPS cohomology. -/
theorem isBVOperator_vpsCohomologyB (M : MinimalSullivanAlgebra K) :
    TauCeti.IsBVOperator (vpsModelCdga M).isDG.cohomologyGrading (vpsCohomologyB M) :=
  isBVOperator_cohomologyBVOperator (isDiffBVAlgebra_vpsModel M)

/-- The Gerstenhaber bracket induced by `vpsShiftDeriv` vanishes identically on cochains. -/
theorem gerstenhaberBracket_vpsShiftDeriv_eq_zero (M : MinimalSullivanAlgebra K)
    (a b : (vpsModelCdga M).Carrier) :
    gerstenhaberBracket (vpsModelCdga M).piece (vpsShiftDeriv M.grading) a b = 0 :=
  gerstenhaberBracket_eq_zero_of_isGradedDerivation (isGradedDerivation_vpsShiftDeriv M.grading) a b

/-- The Gerstenhaber bracket induced by `vpsCohomologyB M` vanishes identically on cohomology. -/
theorem gerstenhaberBracket_vpsCohomologyB_eq_zero (M : MinimalSullivanAlgebra K)
    (a b : (vpsModelCdga M).isDG.Cohomology) :
    gerstenhaberBracket (vpsModelCdga M).isDG.cohomologyGrading (vpsCohomologyB M) a b = 0 :=
  gerstenhaberBracket_eq_zero_of_isGradedDerivation (isGradedDerivation_vpsCohomologyB M) a b

end VPSBVStructure

/-! ### 4. Non-degenerate intended-domain witnesses -/

section Witnesses

/-- Topological witness: the identity loop on `Circle` is not fixed by `freeLoopRotate`. -/
theorem not_isFixed_freeLoopRotate_id :
    ¬ (∀ z : Circle, freeLoopRotate (z, ContinuousMap.id Circle) = ContinuousMap.id Circle) := by
  intro hfix
  have h := DFunLike.congr_fun (hfix (-1 : Circle)) 1
  simp only [freeLoopRotate_apply, ContinuousMap.id_apply, mul_one] at h
  have hval : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val h
  norm_num at hval

/-- Topological witness: figure-eight concatenation of two identity loops on `Circle` equals
`w ↦ w ^ 2`. -/
theorem figureEightConcat_id_id_apply (w : Circle) :
    figureEightConcat ⟨(ContinuousMap.id Circle, ContinuousMap.id Circle), rfl⟩ w = w ^ 2 := by
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective w
  rw [figureEightConcat_unitToCircle]
  split_ifs with ht
  · have hmem : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
    rw [ContinuousMap.id_apply, TauCeti.unitToCircle_apply, TauCeti.unitToCircle_apply,
      Set.projIcc_of_mem zero_le_one hmem, sq, ← Circle.exp_add]
    congr 1; ring
  · have hmem : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
    rw [ContinuousMap.id_apply, TauCeti.unitToCircle_apply, TauCeti.unitToCircle_apply,
      Set.projIcc_of_mem zero_le_one hmem, sq, ← Circle.exp_add]
    have hshift : 2 * Real.pi * (2 * (t : ℝ) - 1) =
        2 * Real.pi * (t : ℝ) + 2 * Real.pi * (t : ℝ) - 2 * Real.pi := by ring
    rw [hshift, Circle.exp_sub, Circle.exp_two_pi, div_one]

/-- Topological non-degeneracy: the concatenation of two identity loops on `Circle` is neither
the identity loop nor the constant loop at `1`. -/
theorem figureEightConcat_id_id_nondegenerate :
    figureEightConcat ⟨(ContinuousMap.id Circle, ContinuousMap.id Circle), rfl⟩ ≠
        ContinuousMap.id Circle ∧
      figureEightConcat ⟨(ContinuousMap.id Circle, ContinuousMap.id Circle), rfl⟩ ≠
        freeLoopConst 1 := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (-1 : Circle)
    rw [figureEightConcat_id_id_apply, ContinuousMap.id_apply] at h1
    have hval : (((-1 : Circle) ^ 2 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg Subtype.val h1
    norm_num at hval
  · intro h
    have h1 := DFunLike.congr_fun h (Circle.exp (Real.pi / 2))
    rw [figureEightConcat_id_id_apply, freeLoopConst_apply] at h1
    have hval : ((Circle.exp (Real.pi / 2) ^ 2 : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
      congrArg Subtype.val h1
    rw [sq, ← Circle.exp_add, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at hval
    simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at hval
    norm_num at hval

/-- Every even-sphere minimal Sullivan algebra ($k \ge 1$) is simply connected. -/
theorem evenSphereMinimalAlgebra_simplyConnected (K : Type u) [CommRing K] {k : ℕ} (hk : 1 ≤ k) :
    ∀ ⦃p : ℤ⦄, p ≤ 1 → (evenSphereMinimalAlgebra K k hk).grading.piece p = ⊥ := by
  intro p hp
  have hunit : ∀ (d : ℤ), 2 ≤ d →
      (TauCeti.InternalGrading.finsupp K (fun _ : Unit ↦ d)).piece p = ⊥ := by
    intro d hd; rw [Submodule.eq_bot_iff]; intro c hc; rw [Finsupp.unique_single c]
    by_cases hc0 : c () = 0
    · simp [hc0]
    · have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hc) () hc0; omega
  have hev : (TauCeti.SignedSym.evenSphereEvenGrading K k).piece p = ⊥ :=
    hunit (2 * (k : ℤ)) (by omega)
  have hod : (TauCeti.SignedSym.evenSphereOddGrading K k).piece p = ⊥ :=
    hunit (4 * (k : ℤ) - 1) (by omega)
  change ((TauCeti.SignedSym.evenSphereEvenGrading K k).prod
    (TauCeti.SignedSym.evenSphereOddGrading K k)).piece p = ⊥
  rw [TauCeti.InternalGrading.prod_piece, hev, hod]
  exact (Submodule.eq_bot_iff _).mpr fun _ h ↦ Prod.ext h.1 h.2

/-- The Vigué-Poirrier–Sullivan minimal Sullivan model of $LS^2$ over `ℚ`. -/
def twoSphereVPSModel : MinimalSullivanAlgebra ℚ :=
  vpsModel (evenSphereMinimalAlgebra ℚ 1 le_rfl)
    (evenSphereMinimalAlgebra_simplyConnected ℚ le_rfl)

/-- Definitional formula for `twoSphereVPSModel`. -/
theorem twoSphereVPSModel_def :
    twoSphereVPSModel =
      vpsModel (evenSphereMinimalAlgebra ℚ 1 le_rfl)
        (evenSphereMinimalAlgebra_simplyConnected ℚ le_rfl) := by
  rw [twoSphereVPSModel]

/-- Algebraic VPS witness on $S^2$: in `twoSphereVPSModel` over `ℚ`, $D(\bar{y}) = -2 x \bar{x}
\neq 0$, while $D^2 = 0$ and $Ds + sD = 0$. -/
theorem twoSphereVPSModel_diff_yBar :
    let M := evenSphereMinimalAlgebra ℚ 1 le_rfl
    let xGen : M.Gen := (Finsupp.single () (1 : ℚ), 0)
    let yGen : M.Gen := (0, Finsupp.single () (1 : ℚ))
    let x := TauCeti.SignedSym.generator (vpsGrading M.grading) (xGen, 0)
    let xBar := TauCeti.SignedSym.generator (vpsGrading M.grading) (0, xGen)
    let yBar := TauCeti.SignedSym.generator (vpsGrading M.grading) (0, yGen)
    let D := vpsDifferential M.grading M.δ M.isHomogeneous_δ
    let s := vpsShiftDeriv M.grading
    D yBar = (-2 : ℚ) • (x * xBar) ∧ D yBar ≠ 0 ∧ D ∘ₗ D = 0 ∧ D ∘ₗ s + s ∘ₗ D = 0 := by
  intro M xGen yGen x xBar yBar D s
  have hxGen_mem : xGen ∈ M.grading.piece 2 := by
    change xGen ∈ ((TauCeti.SignedSym.evenSphereEvenGrading ℚ 1).prod
      (TauCeti.SignedSym.evenSphereOddGrading ℚ 1)).piece 2
    rw [TauCeti.InternalGrading.prod_piece]
    exact ⟨TauCeti.InternalGrading.mem_finsupp_piece_iff.mpr fun _ _ ↦ by norm_num, zero_mem _⟩
  have hx_mem : x ∈ TauCeti.signedSymPiece (vpsGrading M.grading) 2 :=
    TauCeti.generator_mem_signedSymPiece _ (by rw [vpsGrading_piece]; exact ⟨hxGen_mem, zero_mem _⟩)
  have hxBar_mem : xBar ∈ TauCeti.signedSymPiece (vpsGrading M.grading) 1 :=
    TauCeti.generator_mem_signedSymPiece _
      (by rw [vpsGrading_piece]; exact ⟨zero_mem _, by simpa using hxGen_mem⟩)
  have hδy : M.δ yGen = TauCeti.SignedSym.generator M.grading xGen ^ 2 := by
    change TauCeti.SignedSym.evenSphereDifferential ℚ 1 yGen = _
    rw [TauCeti.SignedSym.evenSphereDifferential_apply]
    change TauCeti.SignedSym.inl _ _ (TauCeti.SignedSym.evenSphereOddMap ℚ 1
      (Finsupp.single () (1 : ℚ))) = _
    rw [TauCeti.SignedSym.evenSphereOddMap_single, one_smul, map_pow,
      TauCeti.SignedSym.inl_generator]; rfl
  have hD : D yBar = (-2 : ℚ) • (x * xBar) := by
    change TauCeti.SignedSym.liftDerivation (vpsGenDiff M.grading M.δ) _ (uzpow_one (-1))
      (TauCeti.SignedSym.generator (vpsGrading M.grading) (0, yGen)) = _
    rw [TauCeti.SignedSym.liftDerivation_generator, vpsGenDiff_inr, hδy, map_pow,
      TauCeti.SignedSym.inl_generator, sq]
    change -s (x * x) = _
    rw [vpsShiftDeriv_mul M.grading hx_mem x]
    have hcomm : xBar * x = x * xBar := by
      have hc := (instIsGradedCommutativeSignedSymPiece (vpsGrading M.grading)).mul_comm_koszul
        hxBar_mem hx_mem
      have h1 : ((1 : ℤ) * 2).negOnePow = 1 := by decide
      rw [h1, one_smul] at hc; exact hc
    have h2 : (2 : ℤ).negOnePow = 1 := by decide
    rw [vpsShiftDeriv_generator M.grading (xGen, 0), h2, one_smul, hcomm, neg_smul, two_smul,
      neg_add]
  have hne : (-2 : ℚ) • (x * xBar) ≠ 0 := by
    let eval0 : M.Gen →ₗ[ℚ] ℚ := (Finsupp.lapply ()).comp (LinearMap.fst ℚ _ _)
    let inlLin : ℚ →ₗ[ℚ] TrivSqZeroExt ℚ ℚ := Algebra.linearMap ℚ (TrivSqZeroExt ℚ ℚ)
    let φGen := (inlLin.comp eval0).coprod ((TrivSqZeroExt.inrHom ℚ ℚ).comp eval0)
    have hφ : ∀ (p q : ℤ) (a b : M.Gen × M.Gen),
        a ∈ (vpsGrading M.grading).piece p → b ∈ (vpsGrading M.grading).piece q →
        φGen a * φGen b = ((-1 : ℤˣ) ^ (p * q)) • (φGen b * φGen a) := by
      intro p q a b ha hb; rw [← Int.negOnePow_def, Units.smul_def]
      rw [vpsGrading_piece] at ha hb
      have hpiece : ∀ (r : ℤ) (u : M.Gen), u ∈ M.grading.piece r → r ≠ 2 → eval0 u = 0 := by
        intro r u hu hr
        change u ∈ ((TauCeti.SignedSym.evenSphereEvenGrading ℚ 1).prod
          (TauCeti.SignedSym.evenSphereOddGrading ℚ 1)).piece r at hu
        rw [TauCeti.InternalGrading.prod_piece] at hu; by_contra h0
        have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hu.1) () h0; omega
      by_cases hp1 : p = 1
      · subst hp1; have ha1 := hpiece 1 a.1 ha.1 (by omega)
        by_cases hq1 : q = 1
        · subst hq1; have hb1 := hpiece 1 b.1 hb.1 (by omega); simp [φGen, inlLin, ha1, hb1]
        · have hb2 := hpiece (q + 1) b.2 hb.2 (by omega)
          by_cases hq2 : q = 2
          · subst hq2; have hs : ((1 : ℤ) * 2).negOnePow = 1 := by decide
            rw [hs, Units.val_one, one_smul, mul_comm]
          · have hb1 := hpiece q b.1 hb.1 hq2; simp [φGen, inlLin, hb1, hb2]
      · have ha2 := hpiece (p + 1) a.2 ha.2 (by omega)
        by_cases hp2 : p = 2
        · subst hp2; have hs : ((2 : ℤ) * q).negOnePow = 1 := Int.negOnePow_even _ ⟨q, by ring⟩
          rw [hs, Units.val_one, one_smul, mul_comm]
        · have ha1 := hpiece p a.1 ha.1 hp2; simp [φGen, inlLin, ha1, ha2]
    let φ := TauCeti.SignedSym.lift (vpsGrading M.grading) φGen hφ
    intro h0
    have he1 : eval0 xGen = 1 := Finsupp.single_eq_same
    have he0 : eval0 0 = 0 := map_zero eval0
    have hφx : φ x = TrivSqZeroExt.inl (1 : ℚ) := by
      dsimp only [φ, x]; rw [TauCeti.SignedSym.lift_generator]
      change inlLin (eval0 xGen) + TrivSqZeroExt.inrHom ℚ ℚ (eval0 0) = _
      rw [he1, he0, map_zero, add_zero, Algebra.linearMap_apply, TrivSqZeroExt.algebraMap_eq_inl]
    have hφxBar : φ xBar = TrivSqZeroExt.inr (1 : ℚ) := by
      dsimp only [φ, xBar]; rw [TauCeti.SignedSym.lift_generator]
      change inlLin (eval0 0) + TrivSqZeroExt.inrHom ℚ ℚ (eval0 xGen) = _
      rw [he1, he0, map_zero, zero_add]; rfl
    have hval := congrArg (fun t ↦ TrivSqZeroExt.snd (φ t)) h0
    rw [map_smul, map_mul, hφx, hφxBar, map_zero, TrivSqZeroExt.snd_zero,
      TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_inr] at hval
    norm_num at hval
  exact ⟨hD, hD ▸ hne, vpsDifferential_comp_self M.grading M.isDG,
    vpsDifferential_anticomm_vpsShiftDeriv M.grading M.isHomogeneous_δ⟩

/-- Separation witness: on `TauCeti.PolyExtBV R`, `TauCeti.polyExtBVOp R` is a genuine order-2
BV operator with nonzero Gerstenhaber bracket, hence not a degree-`-1` graded derivation. -/
theorem polyExtBV_genuine_orderTwo_bvOperator (R : Type u) [CommRing R] [Nontrivial R] :
    TauCeti.IsBVOperator (TauCeti.polyExtBVGrading R) (TauCeti.polyExtBVOp R) ∧
      (∃ a b : TauCeti.PolyExtBV R,
        gerstenhaberBracket (TauCeti.polyExtBVGrading R) (TauCeti.polyExtBVOp R) a b ≠ 0) ∧
      ¬ TauCeti.IsGradedDerivation (TauCeti.polyExtBVGrading R) (-1) (TauCeti.polyExtBVOp R) := by
  have hBV := (TauCeti.isDiffBVAlgebra_polyExtBV R).isBVOperator
  have hw := TauCeti.polyExtBV_tianTodorovBracket_witness R
  have hex : ∃ a b : TauCeti.PolyExtBV R,
      gerstenhaberBracket (TauCeti.polyExtBVGrading R) (TauCeti.polyExtBVOp R) a b ≠ 0 :=
    ⟨_, _, hw.1 ▸ hw.2⟩
  refine ⟨hBV, hex, fun hder ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hex
  exact hab (gerstenhaberBracket_eq_zero_of_isGradedDerivation hder a b)

end Witnesses

end RationalHomotopy
