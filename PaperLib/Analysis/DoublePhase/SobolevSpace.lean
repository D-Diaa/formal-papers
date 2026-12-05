/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DoublePhase.LebesgueEmbeddings
public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.Sobolev.RobinEigenvalue
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Double-Phase Musielak–Orlicz Sobolev Spaces $W^{1,\mathcal{H}}(\Omega)$

Banach, reflexive, separable, and infinite-dimensional double-phase Sobolev space
`DoublePhase.DoublePhaseW1H Ω p q a` ($W^{1,\mathcal{H}}(\Omega)$ for $1 < p \le q$ and
$a \ge 0$ a.e.), endowed with the additive Luxemburg norm `‖u‖ = ‖u.val‖ + ‖u.grad‖`,
continuous linear projections `valCLM` and `gradCLM`, product embedding `toProdCLM`,
Sobolev embeddings `toW1pCLM` and `ofW1p`, and lifting of constants and $C^1(\mathbb{R}^N)$
functions.

## Main declarations
* `DoublePhase.DoublePhaseW1H`, `DoublePhase.DoublePhaseW1H.ext`,
  `DoublePhase.DoublePhaseW1H.ext_val`, `DoublePhase.DoublePhaseW1H.ext_val_ae`,
  `DoublePhase.DoublePhaseW1H.norm_def`, `DoublePhase.DoublePhaseW1H.valCLM`,
  `DoublePhase.DoublePhaseW1H.gradCLM`, `DoublePhase.DoublePhaseW1H.toProdCLM`,
  `DoublePhase.DoublePhaseW1H.lipschitzWith_toProdCLM`,
  `DoublePhase.DoublePhaseW1H.antilipschitzWith_toProdCLM`,
  `DoublePhase.DoublePhaseW1H.toW1pCLM`, `DoublePhase.DoublePhaseW1H.ofW1p`,
  `DoublePhase.DoublePhaseW1H.isClosed_range_toProdCLM`,
  `DoublePhase.DoublePhaseW1H.instCompleteSpace`,
  `DoublePhase.DoublePhaseW1H.surjective_inclusionInDoubleDual`,
  `DoublePhase.DoublePhaseW1H.instSecondCountableTopology`,
  `DoublePhase.DoublePhaseW1H.instSeparableSpace`, `DoublePhase.DoublePhaseW1H.const`,
  `DoublePhase.DoublePhaseW1H.exists_of_contDiff`,
  `DoublePhase.DoublePhaseW1H.not_finiteDimensional`.
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace DoublePhase

/-! ### 1. Double-phase Sobolev space `DoublePhaseW1H` and Banach/reflexive/separable structure -/

section Definition

/-- Double-phase Musielak–Orlicz Sobolev space $W^{1,\mathcal{H}}(\Omega)$ of functions
$u \in L^{\mathcal{H}}(\Omega; \mathbb{R})$ possessing a weak gradient
$\nabla u \in L^{\mathcal{H}}(\Omega; \mathbb{R}^N)$ on an open set
$\Omega \subseteq \mathbb{R}^N$. -/
structure DoublePhaseW1H {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) → ℝ)
    [IsDoublePhase (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a] where
  /-- Function value in `DoublePhaseLp ℝ (volume.restrict Ω) p q a`. -/
  val : DoublePhaseLp ℝ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a
  /-- Weak gradient in `DoublePhaseLp (EuclideanSpace ℝ (Fin N)) (volume.restrict Ω) p q a`. -/
  grad : DoublePhaseLp (EuclideanSpace ℝ (Fin N))
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a
  /-- Weak Fréchet differentiability compatibility on `Ω`. -/
  hasWeakFDeriv : TauCeti.HasWeakFDerivOn volume Ω (val : EuclideanSpace ℝ (Fin N) → ℝ)
    (fun x ↦ innerSL ℝ (grad x))

end Definition

namespace DoublePhaseW1H
section BasicStructure

variable {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ}
  {a : EuclideanSpace ℝ (Fin N) → ℝ}
  [h : IsDoublePhase (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a]

private lemma grad_eq_of_val_eq {u v : DoublePhaseW1H Ω p q a} (hval : u.val = v.val) :
    u.grad = v.grad := by
  have hw := (u.hasWeakFDeriv.congr_ae (hval ▸ EventuallyEq.rfl)).ae_eq v.hasWeakFDeriv
  exact DoublePhaseLp.ext (hw.mono fun _ hx ↦ innerSL_inj.mp hx)

@[ext] theorem ext {u v : DoublePhaseW1H Ω p q a} (hv : u.val = v.val) (hg : u.grad = v.grad) :
    u = v := by
  cases u; cases v; simp_all

theorem ext_val {u v : DoublePhaseW1H Ω p q a} (hv : u.val = v.val) : u = v :=
  ext hv (grad_eq_of_val_eq hv)

theorem ext_val_ae {u v : DoublePhaseW1H Ω p q a}
    (hv : (u.val : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] v.val) : u = v :=
  ext_val (DoublePhaseLp.ext hv)

instance instZero : Zero (DoublePhaseW1H Ω p q a) where
  zero :=
    ⟨0, 0, (TauCeti.hasWeakFDerivOn_zero.congr_ae
      DoublePhaseLp.coeFn_zero.symm).congr_ae_deriv
        (DoublePhaseLp.coeFn_zero.mono fun _ hx ↦ by
          dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, map_zero])⟩

instance instNeg : Neg (DoublePhaseW1H Ω p q a) where
  neg u :=
    ⟨-u.val, -u.grad,
      (u.hasWeakFDeriv.neg.congr_ae (DoublePhaseLp.coeFn_neg u.val).symm).congr_ae_deriv
      ((DoublePhaseLp.coeFn_neg u.grad).mono fun _ hx ↦ by
        dsimp only [Pi.neg_apply] at hx ⊢; rw [hx, map_neg])⟩

instance instAdd : Add (DoublePhaseW1H Ω p q a) where
  add u v :=
    ⟨u.val + v.val, u.grad + v.grad,
      ((u.hasWeakFDeriv.add v.hasWeakFDeriv).congr_ae
        (DoublePhaseLp.coeFn_add u.val v.val).symm).congr_ae_deriv
      ((DoublePhaseLp.coeFn_add u.grad v.grad).mono fun _ hx ↦ by
        dsimp only [Pi.add_apply] at hx ⊢; rw [hx, map_add])⟩

instance instSub : Sub (DoublePhaseW1H Ω p q a) where
  sub u v :=
    ⟨u.val - v.val, u.grad - v.grad,
      ((u.hasWeakFDeriv.sub v.hasWeakFDeriv).congr_ae
        (DoublePhaseLp.coeFn_sub u.val v.val).symm).congr_ae_deriv
      ((DoublePhaseLp.coeFn_sub u.grad v.grad).mono fun _ hx ↦ by
        dsimp only [Pi.sub_apply] at hx ⊢; rw [hx, map_sub])⟩

instance instSMul : SMul ℝ (DoublePhaseW1H Ω p q a) where
  smul c u :=
    ⟨c • u.val, c • u.grad,
      ((u.hasWeakFDeriv.const_smul c).congr_ae
        (DoublePhaseLp.coeFn_smul c u.val).symm).congr_ae_deriv
      ((DoublePhaseLp.coeFn_smul c u.grad).mono fun _ hx ↦ by
        dsimp only [Pi.smul_apply] at hx ⊢; rw [hx, map_smul])⟩

@[simp, grind =] theorem val_zero : (0 : DoublePhaseW1H Ω p q a).val = 0 := by rfl

@[simp, grind =] theorem grad_zero : (0 : DoublePhaseW1H Ω p q a).grad = 0 := by rfl

@[simp, grind =] theorem val_neg (u : DoublePhaseW1H Ω p q a) : (-u).val = -u.val := by rfl

@[simp, grind =] theorem grad_neg (u : DoublePhaseW1H Ω p q a) : (-u).grad = -u.grad := by rfl

@[simp, grind =] theorem val_add (u v : DoublePhaseW1H Ω p q a) :
    (u + v).val = u.val + v.val := by rfl

@[simp, grind =] theorem grad_add (u v : DoublePhaseW1H Ω p q a) :
    (u + v).grad = u.grad + v.grad := by rfl

@[simp, grind =] theorem val_sub (u v : DoublePhaseW1H Ω p q a) :
    (u - v).val = u.val - v.val := by rfl

@[simp, grind =] theorem grad_sub (u v : DoublePhaseW1H Ω p q a) :
    (u - v).grad = u.grad - v.grad := by rfl

@[simp, grind =] theorem val_smul (c : ℝ) (u : DoublePhaseW1H Ω p q a) :
    (c • u).val = c • u.val := by rfl

@[simp, grind =] theorem grad_smul (c : ℝ) (u : DoublePhaseW1H Ω p q a) :
    (c • u).grad = c • u.grad := by rfl

instance instAddCommGroup : AddCommGroup (DoublePhaseW1H Ω p q a) where
  add_assoc u v w := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add u := ext (zero_add _) (zero_add _)
  add_zero u := ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm u v := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg u v := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance instModule : Module ℝ (DoublePhaseW1H Ω p q a) where
  one_smul _u := ext (one_smul _ _) (one_smul _ _)
  mul_smul _c _d _u := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _c := ext (smul_zero _) (smul_zero _)
  smul_add _c _u _v := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _c _d _u := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _u := ext (zero_smul _ _) (zero_smul _ _)

/-- `DoublePhaseW1H Ω p q a` is a normed abelian group under the additive Luxemburg norm
`‖u‖ = ‖u.val‖ + ‖u.grad‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DoublePhaseW1H Ω p q a) :=
  fast_instance%
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u : DoublePhaseW1H Ω p q a ↦ ‖u.val‖ + ‖u.grad‖
      map_zero' := by simp
      neg' := fun u ↦ by simp
      add_le' := fun u v ↦ by
        simp only [val_add, grad_add]
        linarith [norm_add_le u.val v.val, norm_add_le u.grad v.grad]
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        have hv : ‖u.val‖ = 0 := by linarith [norm_nonneg u.val, norm_nonneg u.grad]
        have hg : ‖u.grad‖ = 0 := by linarith [norm_nonneg u.val, norm_nonneg u.grad]
        exact ext (norm_eq_zero.mp hv) (norm_eq_zero.mp hg) }

/-- Additive double-phase Sobolev norm `‖u‖ = ‖u.val‖ + ‖u.grad‖`. -/
theorem norm_def (u : DoublePhaseW1H Ω p q a) : ‖u‖ = ‖u.val‖ + ‖u.grad‖ := by rfl

/-- `DoublePhaseW1H Ω p q a` is a real normed vector space. -/
instance instNormedSpace : NormedSpace ℝ (DoublePhaseW1H Ω p q a) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, val_smul, grad_smul, norm_smul, norm_smul, mul_add]

theorem norm_val_le (u : DoublePhaseW1H Ω p q a) : ‖u.val‖ ≤ ‖u‖ := by
  rw [norm_def]; linarith [norm_nonneg u.grad]

theorem norm_grad_le (u : DoublePhaseW1H Ω p q a) : ‖u.grad‖ ≤ ‖u‖ := by
  rw [norm_def]; linarith [norm_nonneg u.val]

/-- Continuous linear value projection `DoublePhaseW1H Ω p q a →L[ℝ] DoublePhaseLp ℝ ν p q a`. -/
def valCLM : DoublePhaseW1H Ω p q a →L[ℝ]
    DoublePhaseLp ℝ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a :=
  LinearMap.mkContinuous
    { toFun := DoublePhaseW1H.val
      map_add' := val_add
      map_smul' := val_smul } 1 fun u ↦ by rw [one_mul]; exact norm_val_le u

@[simp, grind =] theorem valCLM_apply (u : DoublePhaseW1H Ω p q a) : valCLM u = u.val := by rfl

/-- Continuous linear gradient projection `DoublePhaseW1H Ω p q a →L[ℝ] DoublePhaseLp E ν p q a`. -/
def gradCLM : DoublePhaseW1H Ω p q a →L[ℝ]
    DoublePhaseLp (EuclideanSpace ℝ (Fin N))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a :=
  LinearMap.mkContinuous
    { toFun := DoublePhaseW1H.grad
      map_add' := grad_add
      map_smul' := grad_smul } 1 fun u ↦ by rw [one_mul]; exact norm_grad_le u

@[simp, grind =] theorem gradCLM_apply (u : DoublePhaseW1H Ω p q a) : gradCLM u = u.grad := by rfl

/-- Continuous linear product embedding `u ↦ (u.val, u.grad)` into
`DoublePhaseLp ℝ ν p q a × DoublePhaseLp (EuclideanSpace ℝ (Fin N)) ν p q a`. -/
def toProdCLM : DoublePhaseW1H Ω p q a →L[ℝ]
    DoublePhaseLp ℝ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a ×
      DoublePhaseLp (EuclideanSpace ℝ (Fin N))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a :=
  valCLM.prod gradCLM

@[simp, grind =] theorem toProdCLM_apply (u : DoublePhaseW1H Ω p q a) :
    toProdCLM u = (u.val, u.grad) := by rfl

theorem lipschitzWith_toProdCLM :
    LipschitzWith 1 (toProdCLM (Ω := Ω) (p := p) (q := q) (a := a)) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact max_le (norm_val_le (u - v)) (norm_grad_le (u - v))

theorem antilipschitzWith_toProdCLM :
    AntilipschitzWith 2 (toProdCLM (Ω := Ω) (p := p) (q := q) (a := a)) :=
  AntilipschitzWith.of_le_mul_dist fun u v ↦ by
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm, ← map_sub]
    change ‖u - v‖ ≤ 2 * max ‖(u - v).val‖ ‖(u - v).grad‖
    rw [norm_def]
    linarith [le_max_left ‖(u - v).val‖ ‖(u - v).grad‖,
      le_max_right ‖(u - v).val‖ ‖(u - v).grad‖]

private def toW1p_mk [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    TauCeti.W1p volume Ω (ENNReal.ofReal p) :=
  TauCeti.W1p.mk (DoublePhaseLp.toLpCLM u.val) (DoublePhaseLp.toLpCLM u.grad)
    ((u.hasWeakFDeriv.congr_ae (DoublePhaseLp.coeFn_toLpCLM u.val).symm).congr_ae_deriv
      ((DoublePhaseLp.coeFn_toLpCLM u.grad).mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [hx]))

private lemma value_toW1p_mk [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    TauCeti.W1p.value (toW1p_mk u) = DoublePhaseLp.toLpCLM u.val :=
  TauCeti.W1p.value_mk _ _ _

private lemma gradient_toW1p_mk [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    TauCeti.W1p.gradient (toW1p_mk u) = DoublePhaseLp.toLpCLM u.grad :=
  TauCeti.W1p.gradient_mk _ _ _

private lemma toW1p_mk_add [Fact (1 ≤ ENNReal.ofReal p)] (u v : DoublePhaseW1H Ω p q a) :
    toW1p_mk (u + v) = toW1p_mk u + toW1p_mk v := by
  refine TauCeti.W1p.ext_value ?_
  have h1 : TauCeti.W1p.value (toW1p_mk (u + v)) =
      DoublePhaseLp.toLpCLM u.val + DoublePhaseLp.toLpCLM v.val := by
    rw [value_toW1p_mk, val_add, map_add]
  have h2 : TauCeti.W1p.value (toW1p_mk u + toW1p_mk v) =
      DoublePhaseLp.toLpCLM u.val + DoublePhaseLp.toLpCLM v.val := by
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
      value_toW1p_mk, value_toW1p_mk]
  exact h1.trans h2.symm

private lemma toW1p_mk_smul [Fact (1 ≤ ENNReal.ofReal p)] (c : ℝ) (u : DoublePhaseW1H Ω p q a) :
    toW1p_mk (c • u) = c • toW1p_mk u := by
  refine TauCeti.W1p.ext_value ?_
  have h1 : TauCeti.W1p.value (toW1p_mk (c • u)) = c • DoublePhaseLp.toLpCLM u.val := by
    rw [value_toW1p_mk, val_smul, map_smul]
  have h2 : TauCeti.W1p.value (c • toW1p_mk u) = c • DoublePhaseLp.toLpCLM u.val := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, value_toW1p_mk]
  exact h1.trans h2.symm

/-- Continuous linear embedding `DoublePhaseW1H Ω p q a →L[ℝ] TauCeti.W1p volume Ω (ofReal p)`. -/
def toW1pCLM [Fact (1 ≤ ENNReal.ofReal p)] :
    DoublePhaseW1H Ω p q a →L[ℝ] TauCeti.W1p volume Ω (ENNReal.ofReal p) :=
  LinearMap.mkContinuous
    { toFun := toW1p_mk
      map_add' := toW1p_mk_add
      map_smul' := fun c u ↦ toW1p_mk_smul c u } 1 fun u ↦ by
    rw [one_mul]
    refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans ?_
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [value_toW1p_mk, gradient_toW1p_mk, norm_def]
    exact add_le_add (DoublePhaseLp.norm_toLpCLM_le u.val) (DoublePhaseLp.norm_toLpCLM_le u.grad)

theorem value_toW1pCLM [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    TauCeti.W1p.value (toW1pCLM u) = DoublePhaseLp.toLpCLM u.val :=
  value_toW1p_mk u

theorem gradient_toW1pCLM [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    TauCeti.W1p.gradient (toW1pCLM u) = DoublePhaseLp.toLpCLM u.grad :=
  gradient_toW1p_mk u

theorem value_toW1pCLM_ae [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    TauCeti.W1p.value (toW1pCLM u)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] u.val := by
  rw [value_toW1pCLM]; exact DoublePhaseLp.coeFn_toLpCLM u.val

theorem gradient_toW1pCLM_ae [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseW1H Ω p q a) :
    TauCeti.W1p.gradient (toW1pCLM u)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] u.grad := by
  rw [gradient_toW1pCLM]; exact DoublePhaseLp.coeFn_toLpCLM u.grad

theorem toW1pCLM_injective [Fact (1 ≤ ENNReal.ofReal p)] :
    Function.Injective (toW1pCLM (Ω := Ω) (p := p) (q := q) (a := a)) := by
  intro u v huv
  refine ext_val_ae ((value_toW1pCLM_ae u).symm.trans ?_)
  rw [huv]
  exact value_toW1pCLM_ae v

/-- Construct an element of `DoublePhaseW1H Ω p q a` from a `TauCeti.W1p` function whose value
and gradient have finite double-phase modulars. -/
def ofW1p [Fact (1 ≤ ENNReal.ofReal p)] (w : TauCeti.W1p volume Ω (ENNReal.ofReal p))
    (hw_v : MemDoublePhaseLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a
      (TauCeti.W1p.value w))
    (hw_g : MemDoublePhaseLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a
      (TauCeti.W1p.gradient w)) : DoublePhaseW1H Ω p q a where
  val := hw_v.toDoublePhaseLp (TauCeti.W1p.value w)
  grad := hw_g.toDoublePhaseLp (TauCeti.W1p.gradient w)
  hasWeakFDeriv :=
    ((TauCeti.W1p.hasWeakFDerivOn w).congr_ae
      (DoublePhaseLp.coeFn_toDoublePhaseLp hw_v).symm).congr_ae_deriv
      ((DoublePhaseLp.coeFn_toDoublePhaseLp hw_g).mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [hx])

theorem ofW1p_val_ae [Fact (1 ≤ ENNReal.ofReal p)] (w : TauCeti.W1p volume Ω (ENNReal.ofReal p))
    (hw_v : MemDoublePhaseLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a
      (TauCeti.W1p.value w))
    (hw_g : MemDoublePhaseLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a
      (TauCeti.W1p.gradient w)) :
    ((ofW1p w hw_v hw_g).val : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] TauCeti.W1p.value w :=
  DoublePhaseLp.coeFn_toDoublePhaseLp hw_v

theorem ofW1p_grad_ae [Fact (1 ≤ ENNReal.ofReal p)] (w : TauCeti.W1p volume Ω (ENNReal.ofReal p))
    (hw_v : MemDoublePhaseLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a
      (TauCeti.W1p.value w))
    (hw_g : MemDoublePhaseLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a
      (TauCeti.W1p.gradient w)) :
    ((ofW1p w hw_v hw_g).grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] TauCeti.W1p.gradient w :=
  DoublePhaseLp.coeFn_toDoublePhaseLp hw_g

theorem toW1pCLM_ofW1p [Fact (1 ≤ ENNReal.ofReal p)]
    (w : TauCeti.W1p volume Ω (ENNReal.ofReal p))
    (hw_v : MemDoublePhaseLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a
      (TauCeti.W1p.value w))
    (hw_g : MemDoublePhaseLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a
      (TauCeti.W1p.gradient w)) :
    toW1pCLM (ofW1p w hw_v hw_g) = w :=
  TauCeti.W1p.ext_value (Lp.ext ((value_toW1pCLM_ae _).trans (ofW1p_val_ae w hw_v hw_g)))

/-- Closedness of the range of `toProdCLM` in `DoublePhaseLp ℝ × DoublePhaseLp (ℝ^N)`. -/
theorem isClosed_range_toProdCLM :
    IsClosed (range (toProdCLM (Ω := Ω) (p := p) (q := q) (a := a))) := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  rw [← isSeqClosed_iff_isClosed]
  intro fgSeq fg hmem hlim
  choose uSeq huSeq using hmem
  have hlim' : Tendsto (fun n ↦ toProdCLM (uSeq n)) atTop (𝓝 fg) :=
    hlim.congr fun n ↦ (huSeq n).symm
  have hv_lim : Tendsto (fun n ↦ (uSeq n).val) atTop (𝓝 fg.1) :=
    (continuous_fst.tendsto fg).comp hlim'
  have hg_lim : Tendsto (fun n ↦ (uSeq n).grad) atTop (𝓝 fg.2) :=
    (continuous_snd.tendsto fg).comp hlim'
  have hu_cauchy : CauchySeq uSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hlim'.cauchySeq (ε / 2) (by positivity)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    have hb := (antilipschitzWith_toProdCLM (Ω := Ω) (p := p) (q := q) (a := a)).le_mul_dist
      (uSeq m) (uSeq n)
    have hdm := hN₀ m hm n hn
    rw [NNReal.coe_ofNat] at hb
    linarith
  have hw_cauchy : CauchySeq (fun n ↦ toW1pCLM (uSeq n)) :=
    (toW1pCLM (Ω := Ω) (p := p) (q := q) (a := a)).uniformContinuous.comp_cauchySeq hu_cauchy
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hw_val_lim : Tendsto (fun n ↦ DoublePhaseLp.toLpCLM (uSeq n).val) atTop
      (𝓝 (TauCeti.W1p.value w)) := by
    have ht := (TauCeti.W1p.valueL.continuous.tendsto w).comp hw_lim
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply, value_toW1pCLM] using ht
  have hw_grad_lim : Tendsto (fun n ↦ DoublePhaseLp.toLpCLM (uSeq n).grad) atTop
      (𝓝 (TauCeti.W1p.gradient w)) := by
    have ht := (TauCeti.W1p.gradientL.continuous.tendsto w).comp hw_lim
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply, gradient_toW1pCLM] using ht
  have hw_val_eq : TauCeti.W1p.value w = DoublePhaseLp.toLpCLM fg.1 :=
    tendsto_nhds_unique hw_val_lim ((DoublePhaseLp.toLpCLM.continuous.tendsto fg.1).comp hv_lim)
  have hw_grad_eq : TauCeti.W1p.gradient w = DoublePhaseLp.toLpCLM fg.2 :=
    tendsto_nhds_unique hw_grad_lim ((DoublePhaseLp.toLpCLM.continuous.tendsto fg.2).comp hg_lim)
  have hweak : TauCeti.HasWeakFDerivOn volume Ω (fg.1 : EuclideanSpace ℝ (Fin N) → ℝ)
      (fun x ↦ innerSL ℝ (fg.2 x)) := by
    refine ((TauCeti.W1p.hasWeakFDerivOn w).congr_ae ?_).congr_ae_deriv ?_
    · rw [hw_val_eq]; exact DoublePhaseLp.coeFn_toLpCLM fg.1
    · rw [hw_grad_eq]
      exact (DoublePhaseLp.coeFn_toLpCLM fg.2).mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]
  exact ⟨⟨fg.1, fg.2, hweak⟩, rfl⟩

/-- Completeness of `DoublePhaseW1H Ω p q a`. -/
instance instCompleteSpace : CompleteSpace (DoublePhaseW1H Ω p q a) := by
  have hu : IsUniformInducing (toProdCLM (Ω := Ω) (p := p) (q := q) (a := a)) :=
    antilipschitzWith_toProdCLM.isUniformInducing lipschitzWith_toProdCLM.uniformContinuous
  exact (hu.rangeFactorization.completeSpace_congr rangeFactorization_surjective).mpr
    (completeSpace_coe_iff_isComplete.mpr isClosed_range_toProdCLM.isComplete)

private lemma prod_surjective_inclusionInDoubleDual {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X × Y)) := by
  intro Φ
  obtain ⟨x, hx⟩ := hX (Φ.comp ((ContinuousLinearMap.fst ℝ X Y).precomp ℝ))
  obtain ⟨y, hy⟩ := hY (Φ.comp ((ContinuousLinearMap.snd ℝ X Y).precomp ℝ))
  refine ⟨(x, y), ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = (f.comp (ContinuousLinearMap.inl ℝ X Y)).comp (ContinuousLinearMap.fst ℝ X Y) +
      (f.comp (ContinuousLinearMap.inr ℝ X Y)).comp (ContinuousLinearMap.snd ℝ X Y) :=
    ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [← map_add]
  have h1 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inl ℝ X Y))) hx
  have h2 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inr ℝ X Y))) hy
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1 h2
  rw [NormedSpace.dual_def]; conv_rhs => rw [hf]; rw [map_add, ← h1, ← h2, ← map_add]; simp

/-- Reflexivity of `DoublePhaseW1H Ω p q a`. -/
theorem surjective_inclusionInDoubleDual :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (DoublePhaseW1H Ω p q a)) := by
  let T := toProdCLM (Ω := Ω) (p := p) (q := q) (a := a)
  let S : Submodule ℝ
      (DoublePhaseLp ℝ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a ×
        DoublePhaseLp (EuclideanSpace ℝ (Fin N))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a) :=
    LinearMap.range T.toLinearMap
  have hanti := antilipschitzWith_toProdCLM (Ω := Ω) (p := p) (q := q) (a := a)
  let eLin : DoublePhaseW1H Ω p q a ≃ₗ[ℝ] S := LinearEquiv.ofInjective T.toLinearMap hanti.injective
  have hcont_inv : Continuous eLin.symm :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ by
      have hb := hanti.le_mul_dist (eLin.symm x) (eLin.symm y)
      have hx : toProdCLM (eLin.symm x) = x.1 := congrArg Subtype.val (eLin.apply_symm_apply x)
      have hy : toProdCLM (eLin.symm y) = y.1 := congrArg Subtype.val (eLin.apply_symm_apply y)
      exact hb.trans_eq (by rw [hx, hy, Subtype.dist_eq])).continuous
  let eCLM : DoublePhaseW1H Ω p q a ≃L[ℝ] S :=
    { eLin with continuous_toFun := T.continuous.subtype_mk _, continuous_invFun := hcont_inv }
  exact eCLM.surjective_inclusionInDoubleDual_iff.mpr
    (S.surjective_inclusionInDoubleDual isClosed_range_toProdCLM
      (prod_surjective_inclusionInDoubleDual
        DoublePhaseLp.surjective_inclusionInDoubleDual
        DoublePhaseLp.surjective_inclusionInDoubleDual))

/-- Second-countability of `DoublePhaseW1H Ω p q a`. -/
instance instSecondCountableTopology : SecondCountableTopology (DoublePhaseW1H Ω p q a) := by
  have _ : MeasurableSpace.CountablyGenerated (EuclideanSpace ℝ (Fin N)) :=
    BorelSpace.countablyGenerated
  exact (antilipschitzWith_toProdCLM (Ω := Ω) (p := p) (q := q) (a := a)).isUniformInducing
    lipschitzWith_toProdCLM.uniformContinuous |>.isInducing.secondCountableTopology

/-- Separability of `DoublePhaseW1H Ω p q a`. -/
instance instSeparableSpace : SeparableSpace (DoublePhaseW1H Ω p q a) := inferInstance

/-- Constant function `c : ℝ` lifted into `DoublePhaseW1H Ω p q a` when `volume.restrict Ω` is
finite and `a` is essentially bounded above. -/
def const [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M)
    (c : ℝ) : DoublePhaseW1H Ω p q a := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let _hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let w : TauCeti.W1p volume Ω (ENNReal.ofReal p) := TauCeti.W1p.const c
  refine ofW1p w ?_ ?_
  · let f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      Lp.const (ENNReal.ofReal q) _ c
    let u := DoublePhaseLp.ofLpQCLM (p := p) ha_bdd f
    have hae : (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] u := by
      rw [TauCeti.W1p.value_const]
      exact (Lp.coeFn_const _ _ c).trans
        ((Lp.coeFn_const (ENNReal.ofReal q) _ c).symm.trans
          (DoublePhaseLp.coeFn_ofLpQCLM ha_bdd f).symm)
    have hmem := memDoublePhaseLp_iff.mp (DoublePhaseLp.memDoublePhaseLp u)
    exact memDoublePhaseLp_iff.mpr ⟨hmem.1.congr hae.symm,
      by rw [eModular_congr_ae hae]; exact hmem.2⟩
  · rw [TauCeti.W1p.gradient_const]
    exact memDoublePhaseLp_iff.mpr ⟨aestronglyMeasurable_zero.congr (Lp.coeFn_zero _ _ _).symm, by
      rw [eModular_congr_ae (Lp.coeFn_zero _ _ _), eModular_zero _ h.p_pos h.q_pos _]
      exact ENNReal.zero_lt_top⟩

theorem const_val_ae [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M)
    (c : ℝ) :
    ((const ha_bdd c : DoublePhaseW1H Ω p q a).val : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun _ ↦ c := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  refine (ofW1p_val_ae _ _ _).trans ?_
  rw [TauCeti.W1p.value_const]
  exact Lp.coeFn_const (ENNReal.ofReal p) _ c

theorem const_grad_eq_zero [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M)
    (c : ℝ) : (const ha_bdd c : DoublePhaseW1H Ω p q a).grad = 0 := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  refine DoublePhaseLp.ext ((ofW1p_grad_ae _ _ _).trans ?_)
  rw [TauCeti.W1p.gradient_const]
  exact (Lp.coeFn_zero _ _ _).trans DoublePhaseLp.coeFn_zero.symm

/-- Lift any `ContDiff ℝ 1` function on `ℝ^N` into `DoublePhaseW1H Ω p q a` on a bounded
Lipschitz domain when `a` is essentially bounded above. -/
theorem exists_of_contDiff
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ u : DoublePhaseW1H Ω p q a,
      (u.val : EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] f ∧
      (u.grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] ∇ f := by
  let _hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let _hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have _instFin : IsFiniteMeasure ν :=
    PaperLib.Analysis.Sobolev.isFiniteMeasure_restrict_of_isBoundedLipschitzDomain hΩ
  obtain ⟨w, hw_v, hw_g, _⟩ :=
    Sobolev.exists_w1p_of_contDiff_of_isBoundedLipschitzDomain (p := p) Ω hΩ hf
  obtain ⟨M, _, haM⟩ := ha_bdd
  have hcomp_cl : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure
  obtain ⟨Cf, hCf⟩ := hcomp_cl.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨Cg, hCg⟩ := hcomp_cl.exists_bound_of_continuousOn
    ((hf.continuous_fderiv one_ne_zero).norm.continuousOn.congr (fun _ _ ↦ rfl))
  have hmem_v : MemDoublePhaseLp ν p q a (TauCeti.W1p.value w) := by
    refine memDoublePhaseLp_iff.mpr ⟨(Lp.aestronglyMeasurable _), ?_⟩
    rw [eModular_def]
    set Kv : ℝ≥0∞ := ENNReal.ofReal (Cf ^ p + max M 0 * Cf ^ q)
    have hle : (∫⁻ x, ENNReal.ofReal
        (‖TauCeti.W1p.value w x‖ ^ p + max (a x) 0 * ‖TauCeti.W1p.value w x‖ ^ q) ∂ν) ≤
        ∫⁻ _, Kv ∂ν := by
      refine lintegral_mono_ae ((hw_v.and (haM.and (ae_restrict_mem Ω.isOpen.measurableSet))).mono
        fun x ⟨hvx, hax, hxΩ⟩ ↦ ENNReal.ofReal_le_ofReal ?_)
      have hfx : ‖TauCeti.W1p.value w x‖ ≤ Cf := by
        rw [hvx]; exact hCf x (subset_closure hxΩ)
      have ha_nn : max (a x) 0 ≤ max M 0 := max_le_max hax le_rfl
      exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) hfx h.p_pos.le)
        (mul_le_mul ha_nn (Real.rpow_le_rpow (norm_nonneg _) hfx h.q_pos.le)
          (by positivity) (le_max_right _ _))
    refine hle.trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)
  have hmem_g : MemDoublePhaseLp ν p q a (TauCeti.W1p.gradient w) := by
    refine memDoublePhaseLp_iff.mpr ⟨(Lp.aestronglyMeasurable _), ?_⟩
    rw [eModular_def]
    set Kg : ℝ≥0∞ := ENNReal.ofReal (Cg ^ p + max M 0 * Cg ^ q)
    have hle : (∫⁻ x, ENNReal.ofReal
        (‖TauCeti.W1p.gradient w x‖ ^ p + max (a x) 0 * ‖TauCeti.W1p.gradient w x‖ ^ q) ∂ν) ≤
        ∫⁻ _, Kg ∂ν := by
      refine lintegral_mono_ae ((hw_g.and (haM.and (ae_restrict_mem Ω.isOpen.measurableSet))).mono
        fun x ⟨hgx, hax, hxΩ⟩ ↦ ENNReal.ofReal_le_ofReal ?_)
      have hfx : ‖TauCeti.W1p.gradient w x‖ ≤ Cg := by
        rw [hgx]; simpa [gradient] using hCg x (subset_closure hxΩ)
      have ha_nn : max (a x) 0 ≤ max M 0 := max_le_max hax le_rfl
      exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) hfx h.p_pos.le)
        (mul_le_mul ha_nn (Real.rpow_le_rpow (norm_nonneg _) hfx h.q_pos.le)
          (by positivity) (le_max_right _ _))
    refine hle.trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)
  exact ⟨ofW1p w hmem_v hmem_g, (ofW1p_val_ae w hmem_v hmem_g).trans hw_v,
    (ofW1p_grad_ae w hmem_v hmem_g).trans hw_g⟩

private lemma memDoublePhaseLp_of_closedBall_bound
    {F : Type*} [NormedAddCommGroup F] {M : ℝ}
    (haM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M)
    (c₀ : EuclideanSpace ℝ (Fin N)) (r₀ : ℝ) {C : ℝ} (_hC : 0 ≤ C)
    {g : EuclideanSpace ℝ (Fin N) → F}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg_supp : ∀ x, x ∉ closedBall c₀ r₀ → g x = 0)
    (hg_bdd : ∀ x ∈ closedBall c₀ r₀, ‖g x‖ ≤ C) :
    MemDoublePhaseLp (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) p q a g := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  refine memDoublePhaseLp_iff.mpr ⟨hg_meas, ?_⟩
  rw [eModular_def]
  have hν_fin : ν (closedBall c₀ r₀) < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt measure_closedBall_lt_top
  set K : ℝ≥0∞ := ENNReal.ofReal (C ^ p + max M 0 * C ^ q)
  have hle : (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ p + max (a x) 0 * ‖g x‖ ^ q) ∂ν) ≤
      ∫⁻ x, (closedBall c₀ r₀).indicator (fun _ ↦ K) x ∂ν := by
    refine lintegral_mono_ae (haM.mono fun x hax ↦ ?_)
    by_cases hx : x ∈ closedBall c₀ r₀
    · rw [indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgx : ‖g x‖ ≤ C := hg_bdd x hx
      have ha_nn : max (a x) 0 ≤ max M 0 := max_le_max hax le_rfl
      exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) hgx h.p_pos.le)
        (mul_le_mul ha_nn (Real.rpow_le_rpow (norm_nonneg _) hgx h.q_pos.le)
          (by positivity) (le_max_right _ _))
    · rw [indicator_of_notMem hx, hg_supp x hx, norm_zero, Real.zero_rpow h.p_pos.ne',
        Real.zero_rpow h.q_pos.ne', mul_zero, add_zero, ENNReal.ofReal_zero]
  refine hle.trans_lt ?_
  rw [lintegral_indicator_const measurableSet_closedBall]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν_fin

/-- Infinite-dimensionality of `DoublePhaseW1H Ω p q a` on any nonempty open domain
`Ω ⊆ ℝ^N` (`1 ≤ N`) with essentially bounded weight `a`. -/
theorem not_finiteDimensional (hN : 1 ≤ N)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), a x ≤ M) :
    ¬ Module.Finite ℝ (DoublePhaseW1H Ω p q a) := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨M, _, haM⟩ := ha_bdd
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let v : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  let c : ℕ → EuclideanSpace ℝ (Fin N) := fun k ↦ x₀ + ((R / 2) * (1 / ((k : ℝ) + 2))) • v
  let r : ℕ → ℝ := fun k ↦ (R / 8) / (((k : ℝ) + 2) * ((k : ℝ) + 3))
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by positivity
  have hsub_ball : ∀ k : ℕ, ball (c k) (r k) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    fun k x hx ↦ hball <| by
      rw [mem_ball] at hx ⊢
      have h1 : ‖c k - x₀‖ = (R / 2) * (1 / ((k : ℝ) + 2)) := by
        dsimp [c]
        rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity)]
      have h2 : (R / 2) * (1 / ((k : ℝ) + 2)) ≤ R / 4 := by
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        calc (R / 2) * (1 / ((k : ℝ) + 2)) ≤ (R / 2) * (1 / 2) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le zero_lt_two hk) (by positivity)
          _ = R / 4 := by ring
      have h3 : r k ≤ R / 48 := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hk3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        calc r k = (R / 8) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := rfl
          _ ≤ (R / 8) / (2 * 3) := div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul hk2 hk3 (by positivity) (by positivity))
          _ = R / 48 := by ring
      calc dist x x₀ ≤ dist x (c k) + dist (c k) x₀ := dist_triangle _ _ _
        _ = dist x (c k) + ‖c k - x₀‖ := by rw [dist_eq_norm (c k) x₀]
        _ < r k + R / 4 := add_lt_add_of_lt_of_le hx (h1 ▸ h2)
        _ ≤ R / 48 + R / 4 := add_le_add h3 le_rfl
        _ < R := by linarith
  have hdisj : ∀ j k : ℕ, j ≠ k → Disjoint (ball (c j) (r j)) (ball (c k) (r k)) := by
    suffices hlt : ∀ j k : ℕ, j < k → Disjoint (ball (c j) (r j)) (ball (c k) (r k)) by
      intro j k hjk
      rcases lt_or_gt_of_ne hjk with h1 | h2
      · exact hlt j k h1
      · exact (hlt k j h2).symm
    intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    rw [mem_ball] at hxj hxk
    have hdist : (R / 2) / (((j : ℝ) + 2) * ((j : ℝ) + 3)) ≤ dist (c j) (c k) := by
      have hj1 : (j : ℝ) + 3 ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : j + 3 ≤ k + 2)
      have hsub_eq :
          c j - c k = ((R / 2) * (1 / ((j : ℝ) + 2) - 1 / ((k : ℝ) + 2))) • v := by
        dsimp [c]; rw [add_sub_add_left_eq_sub, ← sub_smul, ← mul_sub]
      have hcoeff : (R / 2) / (((j : ℝ) + 2) * ((j : ℝ) + 3)) ≤
          (R / 2) * (1 / ((j : ℝ) + 2) - 1 / ((k : ℝ) + 2)) := by
        have hdiff :
            1 / (((j : ℝ) + 2) * ((j : ℝ) + 3)) ≤ 1 / ((j : ℝ) + 2) - 1 / ((k : ℝ) + 2) := by
          have heq : 1 / (((j : ℝ) + 2) * ((j : ℝ) + 3)) =
              1 / ((j : ℝ) + 2) - 1 / ((j : ℝ) + 3) := by
            field_simp; ring
          rw [heq]
          linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (j : ℝ) + 3) hj1]
        have := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ R / 2)
        rwa [mul_one_div] at this
      rw [dist_eq_norm, hsub_eq, norm_smul, hv, mul_one,
        Real.norm_of_nonneg (le_trans (by positivity) hcoeff)]
      exact hcoeff
    have htri := dist_triangle (c j) x (c k)
    have hrk_le : r k ≤ r j := by
      have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
    have hsum : dist (c j) (c k) < r j + r k := htri.trans_lt (by rw [dist_comm (c j) x]; linarith)
    have h4 : r j + r k ≤ (R / 4) / (((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
      calc r j + r k ≤ r j + r j := add_le_add le_rfl hrk_le
        _ = (R / 4) / (((j : ℝ) + 2) * ((j : ℝ) + 3)) := by dsimp [r]; ring
    linarith [show (R / 4) / (((j : ℝ) + 2) * ((j : ℝ) + 3)) <
        (R / 2) / (((j : ℝ) + 2) * ((j : ℝ) + 3)) by
      exact div_lt_div_of_pos_right (by linarith) (by positivity)]
  let bump : ∀ k : ℕ, ContDiffBump (c k) :=
    fun k ↦ ⟨r k / 2, r k, by positivity, by linarith [hr_pos k]⟩
  let φ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k x ↦ bump k x
  have hφ_cd : ∀ k, ContDiff ℝ 1 (φ k) := fun k ↦ (bump k).contDiff
  have hφ_supp : ∀ k x, x ∉ ball (c k) (r k) → φ k x = 0 := fun k x hx ↦
    (bump k).zero_of_le_dist (by simpa [mem_ball, not_lt] using hx)
  have hφ_one : ∀ k x, x ∈ ball (c k) (r k / 2) → φ k x = 1 := fun k x hx ↦
    (bump k).one_of_mem_closedBall (by simpa [mem_ball, mem_closedBall] using hx.le)
  have hφ_mem : ∀ k, ∃ u : DoublePhaseW1H Ω p q a,
      (u.val : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[ν] φ k := fun k ↦ by
    have hv_m : MemDoublePhaseLp ν p q a (φ k) := by
      refine memDoublePhaseLp_of_closedBall_bound haM (c k) (r k) zero_le_one
        (hφ_cd k).continuous.aestronglyMeasurable
        (fun x hx ↦ hφ_supp k x fun hxb ↦ hx (ball_subset_closedBall hxb)) ?_
      intro x _
      rw [Real.norm_eq_abs, abs_of_nonneg (bump k).nonneg]
      exact (bump k).le_one
    obtain ⟨Cg, hCg_nn, hCg⟩ :
        ∃ Cg ≥ 0, ∀ x ∈ closedBall (c k) (r k), ‖∇ (φ k) x‖ ≤ Cg := by
      have hg_cont : Continuous (fun x ↦ ‖∇ (φ k) x‖) :=
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
          ((hφ_cd k).continuous_fderiv one_ne_zero)).congr fun x ↦ by
            simp [gradient]).norm
      obtain ⟨C0, hC0⟩ := (isCompact_closedBall (c k) (r k)).exists_bound_of_continuousOn
        hg_cont.continuousOn
      refine ⟨max C0 0, le_max_right _ _, fun x hx ↦ ?_⟩
      have hbd : ‖∇ (φ k) x‖ ≤ C0 := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC0 x hx
      exact hbd.trans (le_max_left _ _)
    have hg_supp : ∀ x, x ∉ closedBall (c k) (r k) → ∇ (φ k) x = 0 := fun x hx ↦ by
      have hev : φ k =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        exact hφ_supp k y fun hyb ↦ hy (ball_subset_closedBall hyb)
      simp [gradient, hev.fderiv_eq]
    have hg_cont' : Continuous (∇ (φ k)) :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
        ((hφ_cd k).continuous_fderiv one_ne_zero)).congr fun _ ↦ by simp [gradient]
    have hg_m : MemDoublePhaseLp ν p q a (∇ (φ k)) :=
      memDoublePhaseLp_of_closedBall_bound haM (c k) (r k) hCg_nn
        hg_cont'.aestronglyMeasurable hg_supp hCg
    refine ⟨⟨hv_m.toDoublePhaseLp (φ k), hg_m.toDoublePhaseLp (∇ (φ k)), ?_⟩,
      DoublePhaseLp.coeFn_toDoublePhaseLp hv_m⟩
    exact ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω)
      (hφ_cd k).contDiffOn).congr_ae
        (DoublePhaseLp.coeFn_toDoublePhaseLp hv_m).symm).congr_ae_deriv
      ((DoublePhaseLp.coeFn_toDoublePhaseLp hg_m).mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [hx])
  choose uSeq huSeq using hφ_mem
  have hlin : LinearIndependent ℝ uSeq := by
    rw [linearIndependent_iff']
    intro s w hsum j hj
    have hval0 : (valCLM (∑ k ∈ s, w k • uSeq k) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[ν] 0 := by
      rw [hsum, map_zero]
      exact DoublePhaseLp.coeFn_zero
    have hsum_val : ∀ t : Finset ℕ,
        ((∑ k ∈ t, w k • (uSeq k).val : DoublePhaseLp ℝ ν p q a) :
          EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[ν] fun x ↦ ∑ k ∈ t, w k * φ k x := by
      intro t
      induction t using Finset.induction with
      | empty =>
        rw [Finset.sum_empty]
        exact (DoublePhaseLp.coeFn_zero (E := ℝ) (μ := ν) (p := p) (q := q) (a := a)).mono
          fun _ hx ↦ by simpa using hx
      | @insert a t ha iht =>
        rw [Finset.sum_insert ha]
        filter_upwards [DoublePhaseLp.coeFn_add (w a • (uSeq a).val)
            (∑ k ∈ t, w k • (uSeq k).val),
          DoublePhaseLp.coeFn_smul (w a) (uSeq a).val, huSeq a, iht] with x hadd hsm ha_val hsum_t
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, ha_val, hsum_t,
          Finset.sum_insert ha]
    have hcomb : (fun x ↦ ∑ k ∈ s, w k * φ k x) =ᵐ[ν] 0 := by
      have hm := hsum_val s
      rw [show (∑ k ∈ s, w k • (uSeq k).val) = valCLM (∑ k ∈ s, w k • uSeq k) by
        simp [map_sum, map_smul]] at hm
      exact hm.symm.trans hval0
    have hball_sub : ball (c j) (r j / 2) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
      (Metric.ball_subset_ball (by linarith [hr_pos j])).trans (hsub_ball j)
    have hν_pos : 0 < ν (ball (c j) (r j / 2)) := by
      have _instNontriv : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
        let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
        infer_instance
      rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hball_sub]
      exact Metric.measure_ball_pos volume (c j) (by positivity)
    have _instNeBot : (ae (ν.restrict (ball (c j) (r j / 2)))).NeBot := ae_neBot.mpr fun h0 ↦ by
      have h0' := congrArg (fun m ↦ m univ) h0
      rw [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h0'
      exact hν_pos.ne' h0'
    obtain ⟨x, hxj, hx0⟩ :=
      ((ae_restrict_mem (measurableSet_ball (x := c j) (ε := r j / 2))).and
        (ae_restrict_of_ae hcomb)).exists
    have hsum_j : ∑ k ∈ s, w k * φ k x = w j := by
      rw [Finset.sum_eq_single j]
      · rw [hφ_one j x hxj, mul_one]
      · intro k _ hkj
        have hx_not : x ∉ ball (c k) (r k) := fun hxk ↦
          Set.disjoint_left.mp (hdisj k j hkj) hxk
            (Metric.ball_subset_ball (by linarith [hr_pos j]) hxj)
        rw [hφ_supp k x hx_not, mul_zero]
      · intro hjn; exact absurd hj hjn
    rw [← hsum_j]; exact hx0
  intro _hfin
  let n := Module.finrank ℝ (DoublePhaseW1H Ω p q a) + 1
  have hlin_fin : LinearIndependent ℝ (uSeq ∘ Fin.val : Fin n → DoublePhaseW1H Ω p q a) :=
    hlin.comp Fin.val Fin.val_injective
  have hle := hlin_fin.fintype_card_le_finrank
  simp only [Fintype.card_fin, n] at hle
  omega

end BasicStructure
end DoublePhaseW1H
end DoublePhase
