/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.TorusDirac.TwistedDirac
public import PaperLib.Geometry.Riemannian.TorusDirac.ZakHermite1D
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Twisted Lichnerowicz–Weitzenböck Formula, Gårding Bound, and PSC Estimate on the Flat Torus

This module proves the pointwise and integrated twisted Lichnerowicz–Weitzenböck identities for
the twisted Dirac operator `PaperLib.TorusDirac.twistedDiracFull` on `UnitAddTorus (Fin (2 * m))`
with an arbitrary smooth Riemannian metric `g`, compares the Riemannian volume measure with
Lebesgue measure on `PaperLib.TorusDirac.unitCube`, and deduces both the `H¹` Gårding energy
estimate and the strict positive `L²` lower bound under positive-scalar-curvature dominance for
`PaperLib.TorusDirac.twistedDiracPos`.

## Main results

* `PaperLib.TorusDirac.twistedDiracFull_sq_eq`: pointwise twisted Lichnerowicz–Weitzenböck
  identity.
* `PaperLib.TorusDirac.integral_twistedDiracFull_normSq`: integrated twisted
  Lichnerowicz–Weitzenböck identity with respect to `TauCeti.riemannianVolume`.
* `PaperLib.TorusDirac.exists_riemannianVolume_bounds_unitCube`: two-sided volume comparison
  between `TauCeti.riemannianVolume` and Lebesgue measure on `PaperLib.TorusDirac.unitCube`.
* `PaperLib.TorusDirac.exists_garding_bound_twistedDiracPos`: `H¹` Gårding energy bound on
  `unitCube (2 * m)` for the positive-chirality twisted Dirac operator
  `PaperLib.TorusDirac.twistedDiracPos`.
* `PaperLib.TorusDirac.exists_pos_lower_bound_twistedDiracPos`: strict positive `L²` lower bound
  for `PaperLib.TorusDirac.twistedDiracPos` under scalar-curvature dominance over the twisting
  curvature.

## References

* M. Gromov and H. B. Lawson, Jr., *Spin and scalar curvature in the presence of a fundamental
  group. I*, Ann. of Math. (2) **111** (1980), no. 2, 209–230.
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton Math. Ser., vol. 38,
  Princeton Univ. Press, 1989.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Finset MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.TorusDirac

private local instance instIsFiniteMeasureUnitCubeLich (n : ℕ) :
    IsFiniteMeasure (volume.restrict (unitCube n)) :=
  isFiniteMeasure_unitCube n

/-! ### Section 1: Fiber, frame, and continuity helpers -/

private theorem continuous_sum_finset {X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {ι : Type*} (S : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  induction S using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons i S hi ih =>
    refine ((hf i (Finset.mem_cons_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))).congr fun x ↦ ?_
    rw [Pi.add_apply, Finset.sum_cons]

private theorem eval_section_finsetSum {m : ℕ} {α : Type*} [Fintype α] {ι : Type*} (S : Finset ι)
    (F : ι → Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (x : UnitAddTorus (Fin (2 * m))) : (∑ i ∈ S, F i) x = ∑ i ∈ S, F i x := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons i S hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ContMDiffSection.coe_add, Pi.add_apply, ih]

private theorem toFun_finsetSum' {m : ℕ} {α : Type*} [Fintype α] {ι : Type*}
    {x : UnitAddTorus (Fin (2 * m))} (S : Finset ι) (t : ι → ThetaFiber m α x)
    (v : {v : Fin (2 * m) → ℝ // ofPi (2 * m) v = x}) :
    (∑ i ∈ S, t i).toFun v = ∑ i ∈ S, (t i).toFun v := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons i S hi ih => rw [Finset.sum_cons, Finset.sum_cons, ThetaFiber.add_toFun, ih]

private theorem mapFiberCLM_mul {m : ℕ} {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (L₁ : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ γ)
    (L₂ : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (x : UnitAddTorus (Fin (2 * m))) (u : ThetaFiber m α x) :
    mapFiberCLM L₁ x (mapFiberCLM L₂ x u) = mapFiberCLM (L₁.comp L₂) x u :=
  ThetaFiber.ext fun _ ↦ by simp [mapFiberCLM_toFun]

private theorem mapFiberCLM_add_op {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (L₁ L₂ : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (x : UnitAddTorus (Fin (2 * m))) (u : ThetaFiber m α x) :
    mapFiberCLM (L₁ + L₂) x u = mapFiberCLM L₁ x u + mapFiberCLM L₂ x u :=
  ThetaFiber.ext fun _ ↦ by simp [mapFiberCLM_toFun]

private theorem mapFiberCLM_smul_real_op {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (r : ℝ) (L : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (x : UnitAddTorus (Fin (2 * m))) (u : ThetaFiber m α x) :
    mapFiberCLM (r • L) x u = r • mapFiberCLM L x u :=
  ThetaFiber.ext fun _ ↦ by simp [mapFiberCLM_toFun]

private theorem mapFiberCLM_one {m : ℕ} {α : Type*} [Fintype α]
    (x : UnitAddTorus (Fin (2 * m))) (u : ThetaFiber m α x) :
    mapFiberCLM (1 : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) x u = u :=
  ThetaFiber.ext fun _ ↦ by simp [mapFiberCLM_toFun]

private theorem mapFiberCLM_sum_op {m : ℕ} {α β : Type*} [Fintype α] [Fintype β] {ι : Type*}
    (S : Finset ι) (L : ι → (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β))
    (x : UnitAddTorus (Fin (2 * m))) (u : ThetaFiber m α x) :
    mapFiberCLM (∑ i ∈ S, L i) x u = ∑ i ∈ S, mapFiberCLM (L i) x u := by
  induction S using Finset.cons_induction with
  | empty => exact ThetaFiber.ext fun _ ↦ by simp [mapFiberCLM_toFun]
  | cons i S hi ih => rw [Finset.sum_cons, Finset.sum_cons, mapFiberCLM_add_op, ih]

private theorem thetaInnerR_self {m : ℕ} {α : Type*} [Fintype α]
    {x : UnitAddTorus (Fin (2 * m))} (u : ThetaFiber m α x) :
    thetaInnerR u u = thetaNormSq u :=
  (thetaInnerR_def u u).trans (thetaNormSq_def u).symm

private theorem thetaInnerR_add_left {m : ℕ} {α : Type*} [Fintype α]
    {x : UnitAddTorus (Fin (2 * m))} (u₁ u₂ w : ThetaFiber m α x) :
    thetaInnerR (u₁ + u₂) w = thetaInnerR u₁ w + thetaInnerR u₂ w := by
  obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
  simp only [thetaInnerR_def, thetaInnerC_eq_inner hv, ThetaFiber.add_toFun, inner_add_left,
    Complex.add_re]

private theorem thetaInnerR_add_right {m : ℕ} {α : Type*} [Fintype α]
    {x : UnitAddTorus (Fin (2 * m))} (u w₁ w₂ : ThetaFiber m α x) :
    thetaInnerR u (w₁ + w₂) = thetaInnerR u w₁ + thetaInnerR u w₂ := by
  obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
  simp only [thetaInnerR_def, thetaInnerC_eq_inner hv, ThetaFiber.add_toFun, inner_add_right,
    Complex.add_re]

private theorem thetaInnerR_neg_left {m : ℕ} {α : Type*} [Fintype α]
    {x : UnitAddTorus (Fin (2 * m))} (u w : ThetaFiber m α x) :
    thetaInnerR (-u) w = -thetaInnerR u w := by
  obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
  simp only [thetaInnerR_def, thetaInnerC_eq_inner hv, ThetaFiber.neg_toFun, inner_neg_left,
    Complex.neg_re]

private theorem thetaInnerR_sub_left {m : ℕ} {α : Type*} [Fintype α]
    {x : UnitAddTorus (Fin (2 * m))} (u₁ u₂ w : ThetaFiber m α x) :
    thetaInnerR (u₁ - u₂) w = thetaInnerR u₁ w - thetaInnerR u₂ w := by
  rw [sub_eq_add_neg, thetaInnerR_add_left, thetaInnerR_neg_left, sub_eq_add_neg]

private theorem thetaInnerR_smul_real_left {m : ℕ} {α : Type*} [Fintype α]
    {x : UnitAddTorus (Fin (2 * m))} (r : ℝ) (u w : ThetaFiber m α x) :
    thetaInnerR (r • u) w = r * thetaInnerR u w := by
  obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
  rw [thetaInnerR_def, thetaInnerR_def, thetaInnerC_eq_inner hv, thetaInnerC_eq_inner hv,
    ThetaFiber.smul_real_toFun, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul]

private theorem thetaInnerR_smul_real_right {m : ℕ} {α : Type*} [Fintype α]
    {x : UnitAddTorus (Fin (2 * m))} (r : ℝ) (u w : ThetaFiber m α x) :
    thetaInnerR u (r • w) = r * thetaInnerR u w := by
  obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
  rw [thetaInnerR_def, thetaInnerR_def, thetaInnerC_eq_inner hv, thetaInnerC_eq_inner hv,
    ThetaFiber.smul_real_toFun, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]

private theorem thetaInnerR_sum_left {m : ℕ} {α : Type*} [Fintype α]
    {x : UnitAddTorus (Fin (2 * m))} {ι : Type*} (S : Finset ι)
    (u : ι → ThetaFiber m α x) (w : ThetaFiber m α x) :
    thetaInnerR (∑ i ∈ S, u i) w = ∑ i ∈ S, thetaInnerR (u i) w := by
  induction S using Finset.cons_induction with
  | empty =>
    obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x; simp [thetaInnerR_def, thetaInnerC_eq_inner hv]
  | cons i S hi ih => rw [Finset.sum_cons, Finset.sum_cons, thetaInnerR_add_left, ih]

private theorem thetaInnerR_sum_right {m : ℕ} {α : Type*} [Fintype α]
    {x : UnitAddTorus (Fin (2 * m))} {ι : Type*} (S : Finset ι)
    (u : ThetaFiber m α x) (w : ι → ThetaFiber m α x) :
    thetaInnerR u (∑ i ∈ S, w i) = ∑ i ∈ S, thetaInnerR u (w i) := by
  induction S using Finset.cons_induction with
  | empty =>
    obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x; simp [thetaInnerR_def, thetaInnerC_eq_inner hv]
  | cons i S hi ih => rw [Finset.sum_cons, Finset.sum_cons, thetaInnerR_add_right, ih]

private theorem thetaNormSq_nonneg {m : ℕ} {α : Type*} [Fintype α]
    {x : UnitAddTorus (Fin (2 * m))} (u : ThetaFiber m α x) : 0 ≤ thetaNormSq u := by
  obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x; rw [thetaNormSq_eq_norm_sq hv]; positivity

private theorem thetaInnerR_cliffMat_right {m : ℕ} {x : UnitAddTorus (Fin (2 * m))}
    (a : Fin (2 * m)) (u w : ThetaFiber m (Fin m → Bool) x) :
    thetaInnerR u (mapFiberCLM (cliffMat m a) x w) =
      -thetaInnerR (mapFiberCLM (cliffMat m a) x u) w := by
  obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
  simp only [thetaInnerR_def, thetaInnerC_eq_inner hv, mapFiberCLM_toFun]
  rw [cliffMat_skew_re, neg_neg]

private theorem contMDiff_thetaInnerR {m : ℕ} {α : Type*} [Fintype α]
    (s t : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    ContMDiff (torusModel (2 * m)) 𝓘(ℝ) ∞ (fun x ↦ thetaInnerR (s x) (t x)) := by
  have hfun : (fun x ↦ thetaInnerR (s x) (t x)) =
      Complex.reCLM ∘ fun x ↦ thetaInnerC (s x) (t x) :=
    funext fun x ↦ thetaInnerR_def (s x) (t x)
  rw [hfun]
  exact (Complex.reCLM.contMDiff (n := ∞)).comp (contMDiff_thetaInnerC s t)

private theorem continuous_thetaNormSq {m : ℕ} {α : Type*} [Fintype α]
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    Continuous (fun x ↦ thetaNormSq (s x)) := by
  have hfun : (fun x ↦ thetaNormSq (s x)) = fun x ↦ thetaInnerR (s x) (s x) :=
    funext fun x ↦ (thetaInnerR_self (s x)).symm
  rw [hfun]
  exact (contMDiff_thetaInnerR s s).continuous

private def frameOB {n : ℕ} [Nonempty (Fin n)] (g : TorusMetric n) (e : TorusFrame n)
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (x : UnitAddTorus (Fin n)) :
    let : RiemannianBundle (fun y : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) y) :=
      ⟨g.toRiemannianMetric⟩
    OrthonormalBasis (Fin n) ℝ (TangentSpace (torusModel n) x) :=
  let : RiemannianBundle (fun y : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) y) :=
    ⟨g.toRiemannianMetric⟩
  have hon : Orthonormal ℝ (fun a : Fin n ↦ e a x) := orthonormal_iff_ite.mpr (he_on x)
  (basisOfOrthonormalOfCardEqFinrank hon
    (by change Fintype.card (Fin n) = Module.finrank ℝ (Fin n → ℝ); simp)).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])

private theorem frameOB_apply {n : ℕ} [Nonempty (Fin n)] (g : TorusMetric n) (e : TorusFrame n)
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (x : UnitAddTorus (Fin n)) (a : Fin n) : (frameOB g e he_on x) a = e a x := by
  let : RiemannianBundle (fun y : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) y) :=
    ⟨g.toRiemannianMetric⟩
  unfold frameOB; rw [Module.Basis.coe_toOrthonormalBasis]
  exact congrFun (coe_basisOfOrthonormalOfCardEqFinrank _ _) a

private theorem vec_eq_sum_frame' {n : ℕ} (g : TorusMetric n) (e : TorusFrame n)
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (x : UnitAddTorus (Fin n)) (v : TangentSpace (torusModel n) x) :
    v = ∑ a : Fin n, g.inner x v (e a x) • e a x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact funext fun i ↦ Fin.elim0 i
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let : RiemannianBundle (fun y : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) y) :=
      ⟨g.toRiemannianMetric⟩
    refine ((frameOB g e he_on x).sum_repr' v).symm.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [frameOB_apply, real_inner_comm]; rfl

private theorem contMDiff_tangent_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    (X : ι → TorusVecField n)
    (hX : ∀ i ∈ S, ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (X i))) :
    ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (fun x ↦ ∑ i ∈ S, X i x)) := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact contMDiff_zeroSection (IB := torusModel n) (F := Fin n → ℝ)
      (E := TangentSpace (torusModel n)) (n := ∞)
  | cons i S hi ih =>
    have hadd := (hX i (Finset.mem_cons_self i S)).add_section
      (ih fun j hj ↦ hX j (Finset.mem_cons_of_mem hj))
    exact fun x ↦ (hadd x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      TotalSpace.ext rfl (heq_of_eq (Finset.sum_cons hi)))

/-! ### Section 2: Pointwise twisted Lichnerowicz–Weitzenböck identity -/

section Lichnerowicz

variable {m : ℕ} (g : TorusMetric (2 * m)) (e : TorusFrame (2 * m))
variable (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a)))

private theorem twistedSpinCov_finsetSum {ι : Type*} (S : Finset ι) (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (F : ι → Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    twistedSpinCov g e he X hX (∑ i ∈ S, F i) =
      ∑ i ∈ S, twistedSpinCov g e he X hX (F i) := by
  induction S using Finset.cons_induction with
  | empty => simpa using twistedSpinCov_smul_real g e he X hX 0 0
  | cons i S hi ih => rw [Finset.sum_cons, Finset.sum_cons, twistedSpinCov_add, ih]

private theorem twistedSpinCov_congr_vec {X Y : TorusVecField (2 * m)} (hXY : X = Y)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (hY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% Y))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    twistedSpinCov g e he X hX s = twistedSpinCov g e he Y hY s := by subst hXY; rfl

private theorem thetaConnForm_sum_smul (v : Fin (2 * m) → ℝ) {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (w : ι → Fin (2 * m) → ℝ) :
    thetaConnForm m v (∑ i ∈ S, c i • w i) = ∑ i ∈ S, (c i : ℂ) * thetaConnForm m v (w i) := by
  induction S using Finset.cons_induction with
  | empty => simp [thetaConnForm_apply]
  | cons i S hi ih =>
    simp only [Finset.sum_cons, thetaConnForm_add_right, thetaConnForm_smul_right, ih]

private theorem twistedSpinCov_sum_vec {ι : Type*} (S : Finset ι)
    (f : ι → UnitAddTorus (Fin (2 * m)) → ℝ) (V : ι → TorusVecField (2 * m))
    (hV : ∀ i, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (V i)))
    (hsum : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞
      (T% (fun y ↦ ∑ i ∈ S, f i y • V i y)))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    twistedSpinCov g e he (fun y ↦ ∑ i ∈ S, f i y • V i y) hsum s x =
      ∑ i ∈ S, f i x • twistedSpinCov g e he (V i) (hV i) s x := by
  refine ThetaFiber.ext fun ⟨v, hv⟩ ↦ ?_
  rw [toFun_eq_liftSection _ hv, toFun_finsetSum', liftSection_twistedSpinCov,
    thetaCovDerivLift_apply, hv]
  let W : ι → (Fin (2 * m) → ℝ) := fun i ↦ V i x
  have hrhs : ∑ i ∈ S, (f i x • twistedSpinCov g e he (V i) (hV i) s x).toFun ⟨v, hv⟩ =
      ∑ i ∈ S, f i x • (fderiv ℝ (liftSection s) v (W i) +
        thetaConnForm m v (W i) • liftSection s v +
        cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q (V i) x) (liftSection s v)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [ThetaFiber.smul_real_toFun, toFun_eq_liftSection _ hv, liftSection_twistedSpinCov,
        thetaCovDerivLift_apply, hv]
  rw [hrhs]
  have hfd : fderiv ℝ (liftSection s) v (∑ i ∈ S, f i x • W i) =
      ∑ i ∈ S, f i x • fderiv ℝ (liftSection s) v (W i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have hconn : thetaConnForm m v (∑ i ∈ S, f i x • W i) • liftSection s v =
      ∑ i ∈ S, f i x • (thetaConnForm m v (W i) • liftSection s v) := by
    rw [thetaConnForm_sum_smul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.real_smul, smul_assoc]
  have hform : ∀ p q : Fin (2 * m),
      frameConnForm g e p q (fun y ↦ ∑ i ∈ S, f i y • V i y) x =
        ∑ i ∈ S, f i x * frameConnForm g e p q (V i) x := fun p q ↦ by
    simp only [frameConnForm_def, map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hspin :
      cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q (fun y ↦ ∑ i ∈ S, f i y • V i y) x)
        (liftSection s v) =
      ∑ i ∈ S, f i x • cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q (V i) x)
        (liftSection s v) := by
    simp only [cliffMatSpinEnd_def, hform, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply]
    conv_rhs => arg 2; ext i; rw [smul_comm (f i x) (1 / 4 : ℝ)]
    rw [← Finset.smul_sum]; congr 1
    simp_rw [Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact (Finset.sum_smul (R := ℝ)).trans (Finset.sum_congr rfl fun i _ ↦ mul_smul (f i x) _ _)
  change fderiv ℝ (liftSection s) v (∑ i ∈ S, f i x • W i) +
      thetaConnForm m v (∑ i ∈ S, f i x • W i) • liftSection s v +
      cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q (fun y ↦ ∑ i ∈ S, f i y • V i y) x)
        (liftSection s v) = _
  rw [hfd, hconn, hspin]; simp_rw [smul_add, Finset.sum_add_distrib]

include he in
private theorem mlieBracket_frame_eq
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (a b : Fin (2 * m)) (y : UnitAddTorus (Fin (2 * m))) :
    VectorField.mlieBracket (torusModel (2 * m)) (e a) (e b) y =
      ∑ k : Fin (2 * m),
        (frameConnForm g e b k (e a) y - frameConnForm g e a k (e b) y) • e k y := by
  let : RiemannianBundle (fun z : UnitAddTorus (Fin (2 * m)) ↦
      TangentSpace (torusModel (2 * m)) z) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (torusModel (2 * m)) 1 (Fin (2 * m) → ℝ)
      (fun z : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) z) :=
    (Bundle.instIsContMDiffRiemannianBundle g).of_le (WithTop.coe_le_coe.mpr le_top)
  have htf : (CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
      (UnitAddTorus (Fin (2 * m)))).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (torusModel (2 * m)))
  have hbr := ((CovariantDerivative.isTorsionFree_iff _).mp htf
    ((he a).mdifferentiable (by simp) y) ((he b).mdifferentiable (by simp) y)).symm
  rw [hbr]
  conv_lhs =>
    rw [vec_eq_sum_frame' g e he_on y (CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
        (UnitAddTorus (Fin (2 * m))) (e b) y (e a y)),
      vec_eq_sum_frame' g e he_on y (CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
        (UnitAddTorus (Fin (2 * m))) (e a) y (e b y))]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sub_smul, frameConnForm_def, frameConnForm_def, leviCivitaOfMetric_def g]

private theorem spinCurv_sum_eq_scalarCurvature
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (x : UnitAddTorus (Fin (2 * m))) :
    let : RiemannianBundle (fun y : UnitAddTorus (Fin (2 * m)) ↦
        TangentSpace (torusModel (2 * m)) y) := ⟨g.toRiemannianMetric⟩
    let _ := contMDiffCovariantDerivative_leviCivitaOfMetric g
    (1 / 2 : ℝ) • ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
        (cliffMat m a * cliffMat m b) * cliffMatSpinEnd m (fun p q ↦
          g.inner x ((CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
            (UnitAddTorus (Fin (2 * m)))).curvatureTensor x (e a x) (e b x) (e p x)) (e q x)) =
      ((1 / 4 : ℝ) * g.scalarCurvature x) • (1 : SpinFiber m →L[ℂ] SpinFiber m) := by
  intro _ _
  let : IsContMDiffRiemannianBundle (torusModel (2 * m)) ∞ (Fin (2 * m) → ℝ)
      (fun y : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let : IsContMDiffRiemannianBundle (torusModel (2 * m)) 2 (Fin (2 * m) → ℝ)
      (fun y : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) y) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let : IsContMDiffRiemannianBundle (torusModel (2 * m)) 1 (Fin (2 * m) → ℝ)
      (fun y : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) y) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  set lc := CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
    (UnitAddTorus (Fin (2 * m)))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsc : g.scalarCurvature x = 0 := by
      rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
      exact lc.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero x
        (lc.curvatureTensor_eq_zero_of_finrank_le_one x
          (by change Module.finrank ℝ (Fin 0 → ℝ) ≤ 1; simp))
    have hzero : (∑ a : Fin (2 * 0), ∑ b : Fin (2 * 0),
        (cliffMat 0 a * cliffMat 0 b) * cliffMatSpinEnd 0 (fun p q ↦
          g.inner x ((CovariantDerivative.leviCivitaConnection (torusModel (2 * 0))
            (UnitAddTorus (Fin (2 * 0)))).curvatureTensor x (e a x) (e b x) (e p x)) (e q x))) =
        0 := Finset.sum_eq_zero fun a _ ↦ Fin.elim0 a
    rw [hsc, hzero]
    ext v
    simp
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  set R : Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → Fin (2 * m) → ℝ :=
    fun i j p q ↦ g.inner x (lc.curvatureTensor x (e i x) (e j x) (e p x)) (e q x)
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (torusModel (2 * m))
    (M := UnitAddTorus (Fin (2 * m)))
  have ht : lc.torsion = 0 :=
    CovariantDerivative.torsion_leviCivitaConnection_eq_zero (torusModel (2 * m))
  have hskew : ∀ i j p q, R i j p q = -R j i p q := fun i j p q ↦ by
    simp only [R, lc.curvatureTensor_antisymm x (e i x) (e j x), LinearMap.neg_apply]
    change inner ℝ (-(lc.curvatureTensor x (e j x) (e i x) (e p x))) (e q x) = _
    rw [inner_neg_left]; rfl
  have hpair : ∀ i j p q, R i j p q = R p q i j := fun i j p q ↦
    hmc.inner_curvatureTensor_swap_pairs ht x (e i x) (e j x) (e p x) (e q x)
  have hbianchi : ∀ i j p q, R i j p q + R j p i q + R p i j q = 0 := fun i j p q ↦ by
    have h := congrArg (fun v ↦ g.inner x v (e q x))
      (lc.curvatureTensor_cyclic_eq_zero ht x (e i x) (e j x) (e p x))
    simpa only [R, map_add, add_apply, map_zero, zero_apply] using h
  have hlhs :
      (1 / 2 : ℝ) • ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
          (cliffMat m a * cliffMat m b) * cliffMatSpinEnd m (fun p q ↦ R a b p q) =
        (1 / 8 : ℝ) • ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), ∑ p : Fin (2 * m), ∑ q : Fin (2 * m),
          R i j p q • (cliffMat m i * cliffMat m j * cliffMat m p * cliffMat m q) := by
    have hinner : ∀ a b : Fin (2 * m),
        (cliffMat m a * cliffMat m b) * cliffMatSpinEnd m (fun p q ↦ R a b p q) =
          (1 / 4 : ℝ) • ∑ p : Fin (2 * m), ∑ q : Fin (2 * m),
            R a b p q • (cliffMat m a * cliffMat m b * cliffMat m p * cliffMat m q) := fun a b ↦ by
      refine ContinuousLinearMap.ext fun ψ ↦ ?_
      simp only [cliffMatSpinEnd_def, mul_apply_eq_comp, FunLike.coe_smul, FunLike.coe_sum,
        Pi.smul_apply, Finset.sum_apply, map_sum, ContinuousLinearMap.map_smul_of_tower]
    simp_rw [hinner, ← Finset.smul_sum, smul_smul]; norm_num
  have hscal : -(∑ i : Fin (2 * m), ∑ j : Fin (2 * m), R i j i j) = g.scalarCurvature x := by
    rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def,
      lc.scalarCurvature_eq_sum_inner_curvatureTensor x (frameOB g e he_on x),
      ← Finset.sum_neg_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [frameOB_apply, frameOB_apply]
    have hlast := hmc.inner_curvatureTensor_eq_neg x (e i x) (e j x) (e i x) (e j x)
    change -inner ℝ (lc.curvatureTensor x (e i x) (e j x) (e i x)) (e j x) =
      inner ℝ (e i x) (lc.curvatureTensor x (e i x) (e j x) (e j x))
    linarith
  rw [hlhs, cliffMat_lichnerowicz_quartic m R hskew hpair hbianchi]
  congr 1; linarith

/-- **Pointwise twisted Lichnerowicz–Weitzenböck identity** on `UnitAddTorus (Fin (2 * m))`:
`D² s = ∇*∇ s + (1/4) R_g s + (1/2) ∑_{a,b} F^E(e_a, e_b) c_a c_b s`. -/
theorem twistedDiracFull_sq_eq
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    twistedDiracFull g e he (twistedDiracFull g e he s) x =
      -(∑ a : Fin (2 * m),
          twistedSpinCov g e he (e a) (he a) (twistedSpinCov g e he (e a) (he a) s) x -
        ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
          frameConnForm g e a b (e a) x • twistedSpinCov g e he (e b) (he b) s x) +
      ((1 / 4 : ℝ) * g.scalarCurvature x) • s x +
      (1 / 2 : ℝ) • ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
        thetaCurvForm m (e a x) (e b x) • mapFiberCLM (cliffMat m a * cliffMat m b) x (s x) := by
  let : RiemannianBundle (fun y : UnitAddTorus (Fin (2 * m)) ↦
      TangentSpace (torusModel (2 * m)) y) := ⟨g.toRiemannianMetric⟩
  let _ := contMDiffCovariantDerivative_leviCivitaOfMetric g
  let ns : Fin (2 * m) → Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯ :=
    fun a ↦ twistedSpinCov g e he (e a) (he a) s
  let nns : Fin (2 * m) → Fin (2 * m) → ThetaFiber m (Fin m → Bool) x :=
    fun a b ↦ twistedSpinCov g e he (e a) (he a) (ns b) x
  have hexp : twistedDiracFull g e he (twistedDiracFull g e he s) x =
      (∑ a, ∑ b, ∑ k,
        frameConnForm g e b k (e a) x • mapFiberCLM (cliffMat m a * cliffMat m k) x (ns b x)) +
      (∑ a, ∑ b, mapFiberCLM (cliffMat m a * cliffMat m b) x (nns a b)) := by
    conv_lhs => rw [twistedDiracFull_def, eval_section_finsetSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mapSectionCLM_apply, twistedDiracFull_def, twistedSpinCov_finsetSum, eval_section_finsetSum,
      map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [twistedSpinCov_cliffMat_comm g e he he_on (e a) (he a) b (ns b) x, map_add, map_sum,
      mapSectionCLM_apply, mapFiberCLM_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul_of_tower, mapSectionCLM_apply, mapFiberCLM_mul]; rfl
  have hsecond :
      (∑ a, ∑ b, mapFiberCLM (cliffMat m a * cliffMat m b) x (nns a b)) =
        -(∑ a, nns a a) +
        (1 / 2 : ℝ) • ∑ a, ∑ b, mapFiberCLM (cliffMat m a * cliffMat m b) x (nns a b -
          nns b a) := by
    apply smul_right_injective (M := ThetaFiber m (Fin m → Bool) x) (by norm_num : (2 : ℝ) ≠ 0)
    dsimp only
    rw [smul_add, smul_neg, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
      two_smul]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hcomb : ∀ a : Fin (2 * m),
        (∑ b, mapFiberCLM (cliffMat m a * cliffMat m b) x (nns a b)) +
          (∑ b, mapFiberCLM (cliffMat m b * cliffMat m a) x (nns b a)) =
        (-2 : ℝ) • nns a a + ∑ b,
          mapFiberCLM (cliffMat m a * cliffMat m b) x (nns a b - nns b a) := fun a ↦ by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ b, mapFiberCLM (cliffMat m a * cliffMat m b) x (nns a b) +
            mapFiberCLM (cliffMat m b * cliffMat m a) x (nns b a) =
          mapFiberCLM (cliffMat m a * cliffMat m b + cliffMat m b * cliffMat m a) x (nns b a) +
            mapFiberCLM (cliffMat m a * cliffMat m b) x (nns a b - nns b a) := fun b ↦ by
        rw [mapFiberCLM_add_op, map_sub]; abel
      simp_rw [hterm, Finset.sum_add_distrib]; congr 1
      simp_rw [cliffMat_anticomm, mapFiberCLM_smul_real_op, mapFiberCLM_one]
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
    simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.smul_sum, neg_smul]
  have hbr_smooth : ∀ a b : Fin (2 * m), ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent
      ∞ (T% (VectorField.mlieBracket (torusModel (2 * m)) (e a) (e b))) :=
    fun a b ↦ VectorField.contMDiff_mlieBracket (he a) (he b)
  have hcomm_sub : ∀ a b : Fin (2 * m), nns a b - nns b a =
      twistedSpinCov g e he (VectorField.mlieBracket (torusModel (2 * m)) (e a) (e b))
          (hbr_smooth a b) s x + thetaCurvForm m (e a x) (e b x) • s x +
        mapFiberCLM (cliffMatSpinEnd m (fun p q ↦
          g.inner x ((CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
            (UnitAddTorus (Fin (2 * m)))).curvatureTensor x (e a x) (e b x) (e p x)) (e q x)))
          x (s x) := fun a b ↦ by
    have hc := twistedSpinCov_commutator g e he he_on (e a) (e b) (he a) (he b) (hbr_smooth a b) s x
    change nns a b - nns b a - twistedSpinCov g e he _ (hbr_smooth a b) s x = _ at hc
    rw [sub_eq_iff_eq_add] at hc; rw [hc]; abel
  have hcurv_split :
      (1 / 2 : ℝ) • ∑ a, ∑ b, mapFiberCLM (cliffMat m a * cliffMat m b) x (nns a b - nns b a) =
        (1 / 2 : ℝ) • ∑ a, ∑ b, mapFiberCLM (cliffMat m a * cliffMat m b) x
            (twistedSpinCov g e he (VectorField.mlieBracket (torusModel (2 * m)) (e a) (e b))
              (hbr_smooth a b) s x) +
        ((1 / 4 : ℝ) * g.scalarCurvature x) • s x +
        (1 / 2 : ℝ) • ∑ a, ∑ b,
          thetaCurvForm m (e a x) (e b x) • mapFiberCLM (cliffMat m a * cliffMat m b) x (s x) := by
    simp_rw [hcomm_sub, map_add, LinearMap.map_smul, mapFiberCLM_mul,
      Finset.sum_add_distrib, smul_add]
    have hspin :
        (1 / 2 : ℝ) • ∑ a, ∑ b, mapFiberCLM ((cliffMat m a * cliffMat m b).comp
            (cliffMatSpinEnd m (fun p q ↦
              g.inner x ((CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
                (UnitAddTorus (Fin (2 * m)))).curvatureTensor x (e a x) (e b x) (e p x)) (e q x))))
            x (s x) = ((1 / 4 : ℝ) * g.scalarCurvature x) • s x := by
      have h1 :
          (1 / 2 : ℝ) • ∑ a, ∑ b, mapFiberCLM ((cliffMat m a * cliffMat m b).comp
              (cliffMatSpinEnd m (fun p q ↦
                g.inner x ((CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
                  (UnitAddTorus (Fin (2 * m)))).curvatureTensor x (e a x) (e b x) (e p x))
                  (e q x))))
              x (s x) =
            mapFiberCLM ((1 / 2 : ℝ) • ∑ a, ∑ b, (cliffMat m a * cliffMat m b) *
              cliffMatSpinEnd m (fun p q ↦
                g.inner x ((CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
                  (UnitAddTorus (Fin (2 * m)))).curvatureTensor x (e a x) (e b x) (e p x))
                  (e q x)))
              x (s x) := by
        rw [mapFiberCLM_smul_real_op, mapFiberCLM_sum_op]
        congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [mapFiberCLM_sum_op]; rfl
      rw [h1, spinCurv_sum_eq_scalarCurvature g e he_on x, mapFiberCLM_smul_real_op,
        mapFiberCLM_one]
    rw [hspin]; abel
  have hbr_eval : ∀ a b : Fin (2 * m),
      twistedSpinCov g e he (VectorField.mlieBracket (torusModel (2 * m)) (e a) (e b))
          (hbr_smooth a b) s x =
        ∑ k, (frameConnForm g e b k (e a) x - frameConnForm g e a k (e b) x) • ns k x :=
      fun a b ↦ by
    have heq_vec := funext (mlieBracket_frame_eq g e he he_on a b)
    have hsum_cd : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞
        (T% (fun y ↦ ∑ k, (frameConnForm g e b k (e a) y -
          frameConnForm g e a k (e b) y) • e k y)) := fun y₀ ↦
      (hbr_smooth a b y₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
        TotalSpace.ext rfl (heq_of_eq (mlieBracket_frame_eq g e he he_on a b y).symm))
    rw [twistedSpinCov_congr_vec g e he heq_vec (hbr_smooth a b) hsum_cd s]
    exact twistedSpinCov_sum_vec g e he Finset.univ _ e he hsum_cd s x
  have hconn_brack :
      (∑ a, ∑ b, ∑ k, frameConnForm g e b k (e a) x •
        mapFiberCLM (cliffMat m a * cliffMat m k) x (ns b x)) +
      (1 / 2 : ℝ) • ∑ a, ∑ b, mapFiberCLM (cliffMat m a * cliffMat m b) x
        (twistedSpinCov g e he (VectorField.mlieBracket (torusModel (2 * m)) (e a) (e b))
          (hbr_smooth a b) s x) =
      ∑ a, ∑ b, frameConnForm g e a b (e a) x • ns b x := by
    have hTconn :
        (∑ a, ∑ b, ∑ k, frameConnForm g e b k (e a) x •
          mapFiberCLM (cliffMat m a * cliffMat m k) x (ns b x)) =
        -∑ a, ∑ b, ∑ k, frameConnForm g e b k (e a) x •
          mapFiberCLM (cliffMat m a * cliffMat m b) x (ns k x) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [frameConnForm_skew g e he he_on b k (e a) x, neg_smul]
    have hTbrack :
        (∑ a, ∑ b, mapFiberCLM (cliffMat m a * cliffMat m b) x
            (twistedSpinCov g e he (VectorField.mlieBracket (torusModel (2 * m)) (e a) (e b))
              (hbr_smooth a b) s x)) =
        (∑ a, ∑ b, ∑ k, frameConnForm g e b k (e a) x •
          mapFiberCLM (cliffMat m a * cliffMat m b) x (ns k x)) -
        (∑ a, ∑ b, ∑ k, frameConnForm g e b k (e a) x •
          mapFiberCLM (cliffMat m b * cliffMat m a) x (ns k x)) := by
      simp_rw [hbr_eval, map_sum, LinearMap.map_smul_of_tower, sub_smul, Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_comm
    rw [hTconn, hTbrack]
    apply smul_right_injective (M := ThetaFiber m (Fin m → Bool) x) (by norm_num : (2 : ℝ) ≠ 0)
    dsimp only
    rw [smul_add, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
    have hsum_comb :
        (2 : ℝ) • (-∑ a, ∑ b, ∑ k, frameConnForm g e b k (e a) x •
            mapFiberCLM (cliffMat m a * cliffMat m b) x (ns k x)) +
          ((∑ a, ∑ b, ∑ k, frameConnForm g e b k (e a) x •
            mapFiberCLM (cliffMat m a * cliffMat m b) x (ns k x)) -
          (∑ a, ∑ b, ∑ k, frameConnForm g e b k (e a) x •
            mapFiberCLM (cliffMat m b * cliffMat m a) x (ns k x))) =
        -(∑ a, ∑ b, ∑ k, frameConnForm g e b k (e a) x •
          mapFiberCLM (cliffMat m a * cliffMat m b + cliffMat m b * cliffMat m a) x (ns k x)) := by
      simp_rw [mapFiberCLM_add_op, smul_add, Finset.sum_add_distrib]; module
    rw [hsum_comb]; simp_rw [cliffMat_anticomm, mapFiberCLM_smul_real_op, mapFiberCLM_one]
    have hcollapse : ∀ a : Fin (2 * m),
        (∑ b, ∑ k, frameConnForm g e b k (e a) x • ((if a = b then (-2 : ℝ) else 0) • ns k x)) =
        (-2 : ℝ) • ∑ k, frameConnForm g e a k (e a) x • ns k x := fun a ↦ by
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp only [↓reduceIte, Finset.smul_sum, smul_smul, mul_comm]
    simp_rw [hcollapse, ← Finset.smul_sum, neg_smul, neg_neg]
  rw [hexp, hsecond, hcurv_split]
  calc
    _ = -(∑ a, nns a a) +
        ((∑ a, ∑ b, ∑ k, frameConnForm g e b k (e a) x •
            mapFiberCLM (cliffMat m a * cliffMat m k) x (ns b x)) +
          (1 / 2 : ℝ) • ∑ a, ∑ b, mapFiberCLM (cliffMat m a * cliffMat m b) x
            (twistedSpinCov g e he (VectorField.mlieBracket (torusModel (2 * m)) (e a) (e b))
              (hbr_smooth a b) s x)) +
        ((1 / 4 : ℝ) * g.scalarCurvature x) • s x +
        (1 / 2 : ℝ) • ∑ a, ∑ b, thetaCurvForm m (e a x) (e b x) •
          mapFiberCLM (cliffMat m a * cliffMat m b) x (s x) := by abel
    _ = _ := by rw [hconn_brack, neg_sub]; abel

/-! ### Section 3: Integrated twisted Lichnerowicz–Weitzenböck identity -/

private theorem divergence_frame_eq
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (a : Fin (2 * m)) (x : UnitAddTorus (Fin (2 * m))) :
    let : RiemannianBundle (fun y : UnitAddTorus (Fin (2 * m)) ↦
        TangentSpace (torusModel (2 * m)) y) := ⟨g.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle (torusModel (2 * m)) 1 (Fin (2 * m) → ℝ)
        (fun y : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) y) :=
      (Bundle.instIsContMDiffRiemannianBundle g).of_le (WithTop.coe_le_coe.mpr le_top)
    TauCeti.Manifold.divergence (torusModel (2 * m)) (e a) x =
      ∑ b : Fin (2 * m), frameConnForm g e a b (e b) x := by
  intro _ _
  have : Nonempty (Fin (2 * m)) := ⟨a⟩
  rw [TauCeti.Manifold.divergence_eq_sum_inner (torusModel (2 * m)) (e a) x (frameOB g e he_on x)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [frameOB_apply, frameConnForm_def, leviCivitaOfMetric_def g]; rfl

include he in
private theorem divergence_sum_frame_smul
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (f : Fin (2 * m) → UnitAddTorus (Fin (2 * m)) → ℝ)
    (hf : ∀ a, ContMDiff (torusModel (2 * m)) 𝓘(ℝ) ∞ (f a))
    (x : UnitAddTorus (Fin (2 * m))) :
    let : RiemannianBundle (fun y : UnitAddTorus (Fin (2 * m)) ↦
        TangentSpace (torusModel (2 * m)) y) := ⟨g.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle (torusModel (2 * m)) 1 (Fin (2 * m) → ℝ)
        (fun y : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) y) :=
      (Bundle.instIsContMDiffRiemannianBundle g).of_le (WithTop.coe_le_coe.mpr le_top)
    TauCeti.Manifold.divergence (torusModel (2 * m))
        (fun y ↦ ∑ a : Fin (2 * m), f a y • e a y) x =
      ∑ a : Fin (2 * m),
        (mvfderiv (torusModel (2 * m)) (f a) x (e a x) +
          f a x * ∑ b : Fin (2 * m), frameConnForm g e a b (e b) x) := by
  intro _ _
  rw [TauCeti.Manifold.divergence_finsetSum (torusModel (2 * m)) Finset.univ
    (fun a y ↦ f a y • e a y) x fun a _ ↦ ((hf a).smul_section (he a)).mdifferentiable (by simp) x]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsmul := TauCeti.Manifold.divergence_smul_function (I := torusModel (2 * m)) (f a) (e a) x
    ((hf a).mdifferentiable (by simp) x) ((he a).mdifferentiable (by simp) x)
  change TauCeti.Manifold.divergence (torusModel (2 * m)) (f a • e a) x = _
  rw [hsmul, divergence_frame_eq g e he_on a x, add_comm]

/-- **Integrated twisted Lichnerowicz–Weitzenböck identity** on `UnitAddTorus (Fin (2 * m))`. -/
theorem integral_twistedDiracFull_normSq
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    let _ : RiemannianBundle (fun x : UnitAddTorus (Fin (2 * m)) ↦
        TangentSpace (torusModel (2 * m)) x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle (Fin (2 * m) → ℝ)
        (fun x : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    ∫ x : UnitAddTorus (Fin (2 * m)), thetaNormSq (twistedDiracFull g e he s x)
        ∂TauCeti.riemannianVolume (torusModel (2 * m)) (UnitAddTorus (Fin (2 * m))) =
      ∫ x : UnitAddTorus (Fin (2 * m)),
        ((∑ a : Fin (2 * m), thetaNormSq (twistedSpinCov g e he (e a) (he a) s x)) +
          (1 / 4 : ℝ) * g.scalarCurvature x * thetaNormSq (s x) +
          (1 / 2 : ℝ) * thetaInnerR
            (∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
              thetaCurvForm m (e a x) (e b x) • mapFiberCLM (cliffMat m a * cliffMat m b) x (s x))
            (s x))
        ∂TauCeti.riemannianVolume (torusModel (2 * m)) (UnitAddTorus (Fin (2 * m))) := by
  intro _ _
  let : IsContMDiffRiemannianBundle (torusModel (2 * m)) ∞ (Fin (2 * m) → ℝ)
      (fun y : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let : IsContMDiffRiemannianBundle (torusModel (2 * m)) 1 (Fin (2 * m) → ℝ)
      (fun y : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) y) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let Ds := twistedDiracFull g e he s
  let ns : Fin (2 * m) → Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯ :=
    fun a ↦ twistedSpinCov g e he (e a) (he a) s
  let f₁ : Fin (2 * m) → UnitAddTorus (Fin (2 * m)) → ℝ :=
    fun a y ↦ thetaInnerR (Ds y) (mapSectionCLM (cliffMat m a) s y)
  let f₂ : Fin (2 * m) → UnitAddTorus (Fin (2 * m)) → ℝ := fun a y ↦ thetaInnerR (ns a y) (s y)
  let W₁ : TorusVecField (2 * m) := fun y ↦ ∑ a, f₁ a y • e a y
  let W₂ : TorusVecField (2 * m) := fun y ↦ ∑ a, f₂ a y • e a y
  have hf₁ : ∀ a, ContMDiff (torusModel (2 * m)) 𝓘(ℝ) ∞ (f₁ a) :=
    fun a ↦ contMDiff_thetaInnerR Ds (mapSectionCLM (cliffMat m a) s)
  have hf₂ : ∀ a, ContMDiff (torusModel (2 * m)) 𝓘(ℝ) ∞ (f₂ a) :=
    fun a ↦ contMDiff_thetaInnerR (ns a) s
  have hW₁ : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent 1 (T% W₁) :=
    (contMDiff_tangent_sum Finset.univ (fun a y ↦ f₁ a y • e a y) fun a _ ↦
      (hf₁ a).smul_section (he a)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hW₂ : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent 1 (T% W₂) :=
    (contMDiff_tangent_sum Finset.univ (fun a y ↦ f₂ a y • e a y) fun a _ ↦
      (hf₂ a).smul_section (he a)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiv₁ : ∀ x, TauCeti.Manifold.divergence (torusModel (2 * m)) W₁ x =
      thetaNormSq (Ds x) - thetaInnerR (twistedDiracFull g e he Ds x) (s x) := fun x ↦ by
    rw [divergence_sum_frame_smul g e he he_on f₁ hf₁ x]
    have hmvf : ∀ a : Fin (2 * m), mvfderiv (torusModel (2 * m)) (f₁ a) x (e a x) =
        -thetaInnerR (mapSectionCLM (cliffMat m a) (twistedSpinCov g e he (e a) (he a) Ds) x) (s x)
          + (∑ b, frameConnForm g e a b (e a) x *
            thetaInnerR (Ds x) (mapSectionCLM (cliffMat m b) s x))
          + thetaInnerR (Ds x) (mapSectionCLM (cliffMat m a) (ns a) x) := fun a ↦ by
      rw [mvfderiv_thetaInnerR_twistedSpinCov g e he he_on (e a) (he a) Ds
        (mapSectionCLM (cliffMat m a) s) x,
        twistedSpinCov_cliffMat_comm g e he he_on (e a) (he a) a s x,
        thetaInnerR_add_right, thetaInnerR_sum_right, mapSectionCLM_apply,
        thetaInnerR_cliffMat_right, mapSectionCLM_apply, mapSectionCLM_apply]
      simp_rw [thetaInnerR_smul_real_right]; ring
    simp_rw [hmvf, Finset.sum_add_distrib]
    have hD2 : ∑ a, -thetaInnerR
          (mapSectionCLM (cliffMat m a) (twistedSpinCov g e he (e a) (he a) Ds) x) (s x) =
        -thetaInnerR (twistedDiracFull g e he Ds x) (s x) := by
      rw [Finset.sum_neg_distrib, twistedDiracFull_def, eval_section_finsetSum,
        thetaInnerR_sum_left]
    have hD1 : ∑ a, thetaInnerR (Ds x) (mapSectionCLM (cliffMat m a) (ns a) x) =
        thetaNormSq (Ds x) := by
      rw [← thetaInnerR_sum_right, ← eval_section_finsetSum, ← twistedDiracFull_def,
        thetaInnerR_self]
    have h2 : (∑ a, f₁ a x * ∑ b, frameConnForm g e a b (e b) x) =
        -∑ a, ∑ b, frameConnForm g e a b (e a) x *
          thetaInnerR (Ds x) (mapSectionCLM (cliffMat m b) s x) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [frameConnForm_skew g e he he_on a b (e a) x]; dsimp only [f₁]; ring
    rw [hD2, hD1, h2]; ring
  have hdiv₂ : ∀ x, TauCeti.Manifold.divergence (torusModel (2 * m)) W₂ x =
      (∑ a, thetaNormSq (ns a x)) -
        thetaInnerR (-(∑ a, twistedSpinCov g e he (e a) (he a) (ns a) x -
          ∑ a, ∑ b, frameConnForm g e a b (e a) x • ns b x)) (s x) := fun x ↦ by
    rw [divergence_sum_frame_smul g e he he_on f₂ hf₂ x]
    have hmvf : ∀ a, mvfderiv (torusModel (2 * m)) (f₂ a) x (e a x) =
        thetaInnerR (twistedSpinCov g e he (e a) (he a) (ns a) x) (s x) +
          thetaNormSq (ns a x) := fun a ↦ by
      rw [mvfderiv_thetaInnerR_twistedSpinCov g e he he_on (e a) (he a) (ns a) s x,
        thetaInnerR_self]
    simp_rw [hmvf, Finset.sum_add_distrib]
    have hterm2 : (∑ a, f₂ a x * ∑ b, frameConnForm g e a b (e b) x) =
        -∑ a, ∑ b, frameConnForm g e a b (e a) x * thetaInnerR (ns b x) (s x) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [frameConnForm_skew g e he he_on a b (e a) x]; dsimp only [f₂]; ring
    rw [hterm2, thetaInnerR_neg_left, thetaInnerR_sub_left, thetaInnerR_sum_left]
    simp_rw [thetaInnerR_sum_left, thetaInnerR_smul_real_left]; ring
  have hpt : ∀ x : UnitAddTorus (Fin (2 * m)),
      thetaNormSq (Ds x) -
        ((∑ a, thetaNormSq (ns a x)) + (1 / 4 : ℝ) * g.scalarCurvature x * thetaNormSq (s x) +
          (1 / 2 : ℝ) * thetaInnerR (∑ a, ∑ b, thetaCurvForm m (e a x) (e b x) •
            mapFiberCLM (cliffMat m a * cliffMat m b) x (s x)) (s x)) =
      TauCeti.Manifold.divergence (torusModel (2 * m)) W₁ x -
        TauCeti.Manifold.divergence (torusModel (2 * m)) W₂ x := fun x ↦ by
    rw [hdiv₁ x, hdiv₂ x, twistedDiracFull_sq_eq g e he he_on s x, thetaInnerR_add_left,
      thetaInnerR_add_left, thetaInnerR_smul_real_left, thetaInnerR_smul_real_left,
      thetaInnerR_self]
    dsimp only [ns]; ring
  set μ := TauCeti.riemannianVolume (torusModel (2 * m)) (UnitAddTorus (Fin (2 * m)))
  have hintL : Integrable (fun x ↦ thetaNormSq (Ds x)) μ :=
    (continuous_thetaNormSq Ds).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintW₁ := TauCeti.Manifold.integrable_divergence hW₁ (HasCompactSupport.of_compactSpace _)
  have hintW₂ := TauCeti.Manifold.integrable_divergence hW₂ (HasCompactSupport.of_compactSpace _)
  have hintR : Integrable (fun x ↦ (∑ a, thetaNormSq (ns a x)) +
      (1 / 4 : ℝ) * g.scalarCurvature x * thetaNormSq (s x) +
      (1 / 2 : ℝ) * thetaInnerR (∑ a, ∑ b, thetaCurvForm m (e a x) (e b x) •
        mapFiberCLM (cliffMat m a * cliffMat m b) x (s x)) (s x)) μ :=
    (hintL.sub (hintW₁.sub hintW₂)).congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.sub_apply]; linarith [hpt x])
  refine sub_eq_zero.mp ?_
  rw [← integral_sub hintL hintR, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub hintW₁ hintW₂,
    TauCeti.Manifold.integral_divergence_eq_zero hW₁ (HasCompactSupport.of_compactSpace _),
    TauCeti.Manifold.integral_divergence_eq_zero hW₂ (HasCompactSupport.of_compactSpace _),
      sub_self]

end Lichnerowicz

/-! ### Section 4: Volume comparison on `unitCube` -/

private abbrev halfOpenCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1

private abbrev closedCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

private theorem ofPi_image_halfOpenCube (n : ℕ) : ofPi n '' halfOpenCube n = Set.univ := by
  ext x
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨v, rfl⟩ := surjective_ofPi n x
  refine ⟨fun i ↦ Int.fract (v i), fun i _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  have h : (fun i ↦ Int.fract (v i)) = v + fun i ↦ ((-⌊v i⌋ : ℤ) : ℝ) := by
    ext i; simp [Int.fract, sub_eq_add_neg]
  rw [h, ofPi_add_intCast]

private theorem injOn_ofPi_halfOpenCube (n : ℕ) : InjOn (ofPi n) (halfOpenCube n) := by
  intro v hv w hw hvw
  obtain ⟨k, rfl⟩ := ofPi_eq_iff.mp hvw
  have hk : k = 0 := by
    ext i
    have hvi : w i + (k i : ℝ) ∈ Set.Ico (0 : ℝ) 1 := hv i trivial
    have hwi : w i ∈ Set.Ico (0 : ℝ) 1 := hw i trivial
    have hlt1 : k i < 1 := by exact_mod_cast (by linarith [hvi.2, hwi.1] : (k i : ℝ) < 1)
    have hgt1 : -1 < k i := by exact_mod_cast (by linarith [hvi.1, hwi.2] : (-1 : ℝ) < (k i : ℝ))
    simp only [Pi.zero_apply]; omega
  ext i; simp [hk]

private theorem unitCube_ae_eq_halfOpenCube (n : ℕ) :
    (unitCube n : Set (Fin n → ℝ)) =ᵐ[volume] halfOpenCube n := by
  have hsub : unitCube n ⊆ halfOpenCube n := fun v hv i _ ↦ Ioo_subset_Ico_self (hv i trivial)
  have hvol_ho : volume (halfOpenCube n) = 1 := by
    rw [halfOpenCube, volume_pi_pi]; simp [Real.volume_Ico]
  have hdiff : volume (halfOpenCube n \ unitCube n) = 0 := by
    rw [measure_sdiff hsub (measurableSet_unitCube n).nullMeasurableSet
      (by rw [volume_unitCube]; exact ENNReal.one_ne_top), hvol_ho, volume_unitCube, tsub_self]
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hdiff⟩

private theorem riemannianJacobian_ofPi_pos {n : ℕ} (g : TorusMetric n) (v : Fin n → ℝ) :
    let : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) x) :=
      ⟨g.toRiemannianMetric⟩
    0 < TauCeti.riemannianJacobian (I := torusModel n) (Pi.basisFun ℝ (Fin n)) (ofPi n) v := by
  intro _
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
  refine Real.sqrt_pos.mpr (Matrix.det_gram_pos_iff.mpr ?_)
  have hfun : (fun i : Fin n ↦ mfderiv 𝓘(ℝ, Fin n → ℝ) (torusModel n) (ofPi n) v
      (Pi.basisFun ℝ (Fin n) i)) = fun i ↦ Pi.basisFun ℝ (Fin n) i := by
    funext i; rw [mfderiv_ofPi]; rfl
  rw [hfun]; exact (Pi.basisFun ℝ (Fin n)).linearIndependent

/-- **Two-sided volume comparison on `unitCube`**: the Riemannian volume integral of any
nonnegative continuous function on `UnitAddTorus (Fin n)` is uniformly comparable to its Lebesgue
integral over `unitCube n`. -/
theorem exists_riemannianVolume_bounds_unitCube {n : ℕ} (g : TorusMetric n) :
    let _ : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) x) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle (Fin n → ℝ)
        (fun x : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ f : UnitAddTorus (Fin n) → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
        c₁ * (∫ v in unitCube n, f (ofPi n v)) ≤
          ∫ x : UnitAddTorus (Fin n), f x
            ∂TauCeti.riemannianVolume (torusModel n) (UnitAddTorus (Fin n)) ∧
        ∫ x : UnitAddTorus (Fin n), f x
            ∂TauCeti.riemannianVolume (torusModel n) (UnitAddTorus (Fin n)) ≤
          c₂ * (∫ v in unitCube n, f (ofPi n v)) := by
  intro _ _
  let J : (Fin n → ℝ) → ℝ :=
    TauCeti.riemannianJacobian (I := torusModel n) (Pi.basisFun ℝ (Fin n)) (ofPi n)
  have hJ_cont : Continuous J :=
    continuousOn_univ.mp <|
      TauCeti.continuousOn_riemannianJacobian (I := torusModel n) (Pi.basisFun ℝ (Fin n))
        ((contMDiff_ofPi n).of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffOn isOpen_univ
  have hK : IsCompact (closedCube n) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKne : (closedCube n).Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨vmin, _, hvmin⟩ := hK.exists_isMinOn hKne hJ_cont.continuousOn
  obtain ⟨vmax, _, hvmax⟩ := hK.exists_isMaxOn hKne hJ_cont.continuousOn
  refine ⟨J vmin, J vmax, riemannianJacobian_ofPi_pos g vmin, riemannianJacobian_ofPi_pos g vmax,
    fun f hf hf_nn ↦ ?_⟩
  have hint_eq :
      ∫ x : UnitAddTorus (Fin n), f x
          ∂TauCeti.riemannianVolume (torusModel n) (UnitAddTorus (Fin n)) =
        ∫ v in unitCube n, J v * f (ofPi n v) := by
    rw [← setIntegral_univ, ← ofPi_image_halfOpenCube n,
      ((isLocalDiffeomorph_ofPi n).isLocalDiffeomorphOn
        (halfOpenCube n)).setIntegral_riemannianVolume_image (by simp)
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) (injOn_ofPi_halfOpenCube n)
        (Pi.basisFun ℝ (Fin n)) f,
      Module.Basis.addHaar_basisFun (Fin n),
      setIntegral_congr_set (unitCube_ae_eq_halfOpenCube n).symm]
    rfl
  have hf_int : IntegrableOn (fun v ↦ f (ofPi n v)) (unitCube n) volume :=
    (memLp_two_of_continuous_unitCube (hf.comp (continuous_ofPi n))).integrable one_le_two
  have hJf_int : IntegrableOn (fun v ↦ J v * f (ofPi n v)) (unitCube n) volume :=
    (memLp_two_of_continuous_unitCube (hJ_cont.mul (hf.comp (continuous_ofPi n)))).integrable
      one_le_two
  rw [hint_eq, ← integral_const_mul, ← integral_const_mul]
  exact ⟨setIntegral_mono_on (hf_int.const_mul _) hJf_int (measurableSet_unitCube n) fun v hv ↦
      mul_le_mul_of_nonneg_right (hvmin fun i _ ↦ Ioo_subset_Icc_self (hv i trivial)) (hf_nn _),
    setIntegral_mono_on hJf_int (hf_int.const_mul _) (measurableSet_unitCube n) fun v hv ↦
      mul_le_mul_of_nonneg_right (hvmax fun i _ ↦ Ioo_subset_Icc_self (hv i trivial)) (hf_nn _)⟩

/-! ### Section 5: Gårding `H¹` energy bound and PSC lower bound for `twistedDiracPos` -/

section ChiralBounds

variable {m : ℕ} (g : TorusMetric (2 * m)) (e : TorusFrame (2 * m))
variable (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a)))

private theorem abs_thetaInnerR_curv_le
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    |thetaInnerR
        (∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
          thetaCurvForm m (e a x) (e b x) • mapFiberCLM (cliffMat m a * cliffMat m b) x (s x))
        (s x)| ≤
      (∑ a : Fin (2 * m), ∑ b : Fin (2 * m), ‖thetaCurvForm m (e a x) (e b x)‖) *
        thetaNormSq (s x) := by
  obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
  rw [thetaInnerR_def, thetaInnerC_eq_inner hv, thetaNormSq_eq_norm_sq hv]
  let ev : Fin (2 * m) → (Fin (2 * m) → ℝ) := fun a ↦ e a x
  set u : SpinFiber m := (s x).toFun ⟨v, hv⟩
  have htoFun :
      (∑ a, ∑ b, thetaCurvForm m (ev a) (ev b) •
        mapFiberCLM (cliffMat m a * cliffMat m b) x (s x)).toFun ⟨v, hv⟩ =
      ∑ a, ∑ b, thetaCurvForm m (ev a) (ev b) • cliffMat m a (cliffMat m b u) := by
    rw [toFun_finsetSum']; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [toFun_finsetSum']; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ThetaFiber.smul_complex_toFun, mapFiberCLM_toFun]; rfl
  change |(⟪(∑ a, ∑ b, thetaCurvForm m (ev a) (ev b) •
      mapFiberCLM (cliffMat m a * cliffMat m b) x (s x)).toFun ⟨v, hv⟩, u⟫_ℂ).re| ≤
    (∑ a, ∑ b, ‖thetaCurvForm m (ev a) (ev b)‖) * ‖u‖ ^ 2
  rw [htoFun]
  have hnorm_sum :
      ‖∑ a, ∑ b, thetaCurvForm m (ev a) (ev b) • cliffMat m a (cliffMat m b u)‖ ≤
      (∑ a, ∑ b, ‖thetaCurvForm m (ev a) (ev b)‖) * ‖u‖ := by
    calc _ ≤ ∑ a, ‖∑ b, thetaCurvForm m (ev a) (ev b) • cliffMat m a (cliffMat m b u)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a, ∑ b, ‖thetaCurvForm m (ev a) (ev b) • cliffMat m a (cliffMat m b u)‖ :=
          Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _
      _ = _ := by simp_rw [norm_smul, norm_cliffMat, ← Finset.sum_mul]
  calc _ ≤ ‖⟪∑ a, ∑ b, thetaCurvForm m (ev a) (ev b) • cliffMat m a (cliffMat m b u), u⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖∑ a, ∑ b, thetaCurvForm m (ev a) (ev b) • cliffMat m a (cliffMat m b u)‖ * ‖u‖ :=
        norm_inner_le_norm _ _
    _ ≤ ((∑ a, ∑ b, ‖thetaCurvForm m (ev a) (ev b)‖) * ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right hnorm_sum (norm_nonneg u)
    _ = _ := by ring

private theorem norm_cliffMatSpinEnd_le (A : Fin (2 * m) → Fin (2 * m) → ℝ) (u : SpinFiber m) :
    ‖cliffMatSpinEnd m A u‖ ≤
      ((1 / 4 : ℝ) * ∑ p : Fin (2 * m), ∑ q : Fin (2 * m), |A p q|) * ‖u‖ := by
  rw [cliffMatSpinEnd_def]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, mul_apply_eq_comp]
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
  calc
    (1 / 4 : ℝ) * ‖∑ p, ∑ q, A p q • cliffMat m p (cliffMat m q u)‖ ≤
      (1 / 4 : ℝ) * ∑ p, ‖∑ q, A p q • cliffMat m p (cliffMat m q u)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / 4 : ℝ) * ∑ p, ∑ q, ‖A p q • cliffMat m p (cliffMat m q u)‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ norm_sum_le _ _) (by positivity)
    _ = _ := by simp_rw [norm_smul, Real.norm_eq_abs, norm_cliffMat, ← Finset.sum_mul, mul_assoc]

private theorem norm_sectionToL2_sq_eq_thetaNormSq {γ : Type*} [Fintype γ]
    (t : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯) :
    ‖sectionToL2 m t‖ ^ 2 = ∫ v in unitCube (2 * m), thetaNormSq (t (ofPi (2 * m) v)) := by
  rw [norm_sectionToL2_sq]
  refine setIntegral_congr_fun (measurableSet_unitCube (2 * m)) fun v _ ↦ ?_
  rw [thetaNormSq_eq_norm_sq rfl, liftSection_apply]

private theorem thetaNormSq_ofPos_eq
    (ψ : Cₛ^∞⟮torusModel (2 * m); SpinPosFiber m, ThetaFiber m (ParityPos m)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    thetaNormSq (mapSectionCLM (ofPos m) ψ x) = thetaNormSq (ψ x) := by
  obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
  rw [thetaNormSq_eq_norm_sq hv, thetaNormSq_eq_norm_sq hv, mapSectionCLM_apply,
    mapFiberCLM_toFun, norm_ofPos]

private theorem thetaNormSq_twistedDiracFull_ofPos_eq
    (ψ : Cₛ^∞⟮torusModel (2 * m); SpinPosFiber m, ThetaFiber m (ParityPos m)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    thetaNormSq (twistedDiracFull g e he (mapSectionCLM (ofPos m) ψ) x) =
      thetaNormSq (twistedDiracPos g e he ψ x) := by
  rw [← ofNeg_twistedDiracPos g e he ψ]
  obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
  rw [thetaNormSq_eq_norm_sq hv, thetaNormSq_eq_norm_sq hv, mapSectionCLM_apply,
    mapFiberCLM_toFun, norm_ofNeg]

include he in
private theorem continuous_frame_coord (a b : Fin (2 * m)) :
    Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦ (e a x : Fin (2 * m) → ℝ) b) := by
  have h1 : ContMDiff (torusModel (2 * m)) 𝓘(ℝ, Fin (2 * m) → ℝ) ∞
      (fun x ↦ (e a x : Fin (2 * m) → ℝ)) := fun x₀ ↦ by
    obtain ⟨v₀, hv₀⟩ := surjective_ofPi (2 * m) x₀
    have hp₀ : x₀ ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4) :=
      ⟨v₀, Metric.mem_ball_self (by norm_num), hv₀⟩
    have hsmooth := (contDiff_liftVecField (e a) (he a)).contMDiff.contMDiffAt.comp x₀
      ((contMDiffOn_localLift v₀).contMDiffAt ((isOpen_ofPi_ball (2 * m) v₀).mem_nhds hp₀))
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ofPi_ball (2 * m) v₀).mem_nhds hp₀] with x hx
    change (e a x : Fin (2 * m) → ℝ) = (e a (ofPi (2 * m) (localLift v₀ x)) : Fin (2 * m) → ℝ)
    rw [ofPi_localLift v₀ hx]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m) ↦ ℝ) b).contMDiff.comp
    h1).continuous

include he in
private theorem continuous_thetaCurvForm_frame (a b : Fin (2 * m)) :
    Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦ thetaCurvForm m (e a x) (e b x)) := by
  let f : UnitAddTorus (Fin (2 * m)) → ℂ := fun x ↦ -2 * Real.pi * Complex.I *
    ∑ j : Fin m, (((e a x : Fin (2 * m) → ℝ) ⟨2 * j.1, by omega⟩ : ℂ) *
        ((e b x : Fin (2 * m) → ℝ) ⟨2 * j.1 + 1, by omega⟩ : ℂ) -
      ((e a x : Fin (2 * m) → ℝ) ⟨2 * j.1 + 1, by omega⟩ : ℂ) *
        ((e b x : Fin (2 * m) → ℝ) ⟨2 * j.1, by omega⟩ : ℂ))
  have hf : Continuous f :=
    continuous_const.mul <| continuous_sum_finset Finset.univ _ fun j _ ↦
      ((Complex.continuous_ofReal.comp (continuous_frame_coord e he a _)).mul
        (Complex.continuous_ofReal.comp (continuous_frame_coord e he b _))).sub
        ((Complex.continuous_ofReal.comp (continuous_frame_coord e he a _)).mul
        (Complex.continuous_ofReal.comp (continuous_frame_coord e he b _)))
  refine hf.congr fun x ↦ ?_
  let u : Fin (2 * m) → ℝ := e a x
  let w : Fin (2 * m) → ℝ := e b x
  change f x = thetaCurvForm m u w
  rw [thetaCurvForm_apply]

include he in
private theorem continuous_thetaInnerR_curv
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦ thetaInnerR
      (∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
        thetaCurvForm m (e a x) (e b x) • mapFiberCLM (cliffMat m a * cliffMat m b) x (s x))
      (s x)) := by
  have hrew : (fun x : UnitAddTorus (Fin (2 * m)) ↦ thetaInnerR
      (∑ a, ∑ b, thetaCurvForm m (e a x) (e b x) •
        mapFiberCLM (cliffMat m a * cliffMat m b) x (s x)) (s x)) =
      fun x ↦ ∑ a, ∑ b, (starRingEnd ℂ (thetaCurvForm m (e a x) (e b x)) *
        thetaInnerC (mapSectionCLM (cliffMat m a * cliffMat m b) s x) (s x)).re := by
    funext x
    rw [thetaInnerR_sum_left]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [thetaInnerR_sum_left]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
    simp only [thetaInnerR_def, thetaInnerC_eq_inner hv, ThetaFiber.smul_complex_toFun,
      mapSectionCLM_apply, mapFiberCLM_toFun, inner_smul_left]
  rw [hrew]
  refine continuous_sum_finset Finset.univ _ fun a _ ↦
    continuous_sum_finset Finset.univ _ fun b _ ↦ Complex.continuous_re.comp <|
      (Complex.continuous_conj.comp (continuous_thetaCurvForm_frame e he a b)).mul
        (contMDiff_thetaInnerC (mapSectionCLM (cliffMat m a * cliffMat m b) s) s).continuous

private theorem continuous_lichnerowicz_rhs
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦
      (∑ a : Fin (2 * m), thetaNormSq (twistedSpinCov g e he (e a) (he a) s x)) +
        (1 / 4 : ℝ) * g.scalarCurvature x * thetaNormSq (s x) +
        (1 / 2 : ℝ) * thetaInnerR
          (∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
            thetaCurvForm m (e a x) (e b x) • mapFiberCLM (cliffMat m a * cliffMat m b) x (s x))
          (s x)) :=
  ((continuous_sum_finset Finset.univ _ fun _ _ ↦ continuous_thetaNormSq _).add
    ((continuous_const.mul g.continuous_scalarCurvature).mul (continuous_thetaNormSq s))).add
    (continuous_const.mul (continuous_thetaInnerR_curv e he s))

/-- **Gårding `H¹` energy bound** on `unitCube (2 * m)` for `twistedDiracPos`. -/
theorem exists_garding_bound_twistedDiracPos
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ ψ : Cₛ^∞⟮torusModel (2 * m); SpinPosFiber m, ThetaFiber m (ParityPos m)⟯,
        ∑ b : Fin (2 * m), ‖sectionToL2 m (thetaCovDeriv (constVecField (2 * m) b)
          (contMDiff_constVecField (2 * m) b) ψ)‖ ^ 2 ≤
        C₁ * ‖sectionToL2 m (twistedDiracPos g e he ψ)‖ ^ 2 +
          C₂ * ‖sectionToL2 m ψ‖ ^ 2 := by
  let : RiemannianBundle (fun x : UnitAddTorus (Fin (2 * m)) ↦
      TangentSpace (torusModel (2 * m)) x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Fin (2 * m) → ℝ)
      (fun x : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : IsContMDiffRiemannianBundle (torusModel (2 * m)) ∞ (Fin (2 * m) → ℝ)
      (fun x : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  obtain ⟨c₁, c₂, hc₁, hc₂, hvol⟩ := exists_riemannianVolume_bounds_unitCube g
  obtain ⟨M_R, hM_R⟩ := isCompact_univ.exists_bound_of_continuousOn
    g.continuous_scalarCurvature.continuousOn
  have hF_cont : Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦
      ∑ a, ∑ b, ‖thetaCurvForm m (e a x) (e b x)‖) :=
    continuous_sum_finset Finset.univ _ fun a _ ↦ continuous_sum_finset Finset.univ _ fun b _ ↦
      (continuous_thetaCurvForm_frame e he a b).norm
  obtain ⟨M_F, hM_F⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
  have hα_cont : Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦
      ∑ b, ∑ a, (g.inner x (constVecField (2 * m) b x) (e a x)) ^ 2) :=
    continuous_sum_finset Finset.univ _ fun b _ ↦ continuous_sum_finset Finset.univ _ fun a _ ↦
      (((contMDiff_constVecField (2 * m) b).inner_bundle (he a)).continuous).pow 2
  obtain ⟨K₁₀, hK₁₀⟩ := isCompact_univ.exists_bound_of_continuousOn hα_cont.continuousOn
  set K₁ : ℝ := max 1 K₁₀
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hω_cont : Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦
      ∑ a, ((1 / 4 : ℝ) * ∑ p, ∑ q, |frameConnForm g e p q (e a) x|) ^ 2) :=
    continuous_sum_finset Finset.univ _ fun a _ ↦
      (continuous_const.mul (continuous_sum_finset Finset.univ _ fun p _ ↦
        continuous_sum_finset Finset.univ _ fun q _ ↦
          ((contMDiff_frameConnForm g e he (e a) (he a) p q).continuous).abs)).pow 2
  obtain ⟨K_ω₀, hK_ω₀⟩ := isCompact_univ.exists_bound_of_continuousOn hω_cont.continuousOn
  set K_ω : ℝ := max 0 K_ω₀
  have hK_ω_nn : 0 ≤ K_ω := le_max_left _ _
  set M₀ : ℝ := (1 / 4 : ℝ) * max 0 M_R + (1 / 2 : ℝ) * max 0 M_F
  have hM₀_nn : 0 ≤ M₀ := by positivity
  refine ⟨(2 * K₁ * c₂) / c₁ + 1, (2 * K₁ * (M₀ + K_ω) * c₂) / c₁ + 1,
    by positivity, by positivity, fun ψ ↦ ?_⟩
  set s := mapSectionCLM (ofPos m) ψ
  set Ds := twistedDiracFull g e he s
  set ns : Fin (2 * m) → Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯ :=
    fun a ↦ twistedSpinCov g e he (e a) (he a) s
  have hlich_pt : ∀ x : UnitAddTorus (Fin (2 * m)),
      (∑ a, thetaNormSq (ns a x)) ≤
        ((∑ a, thetaNormSq (ns a x)) + (1 / 4 : ℝ) * g.scalarCurvature x * thetaNormSq (s x) +
          (1 / 2 : ℝ) * thetaInnerR (∑ a, ∑ b, thetaCurvForm m (e a x) (e b x) •
            mapFiberCLM (cliffMat m a * cliffMat m b) x (s x)) (s x)) +
        M₀ * thetaNormSq (s x) := fun x ↦ by
    have hR_le : -max 0 M_R ≤ g.scalarCurvature x := by
      have h1 : |g.scalarCurvature x| ≤ max 0 M_R :=
        (by simpa [Real.norm_eq_abs] using hM_R x (Set.mem_univ x) :
          |g.scalarCurvature x| ≤ M_R).trans (le_max_right _ _)
      linarith [(abs_le.mp h1).1]
    have hF_le : (∑ a, ∑ b, ‖thetaCurvForm m (e a x) (e b x)‖) ≤ max 0 M_F := by
      have h1 := hM_F x (Set.mem_univ x)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h1
      exact h1.trans (le_max_right _ _)
    have hcurv := (abs_le.mp (abs_thetaInnerR_curv_le e s x)).1
    have hM₀_eq : M₀ = (1 / 4 : ℝ) * max 0 M_R + (1 / 2 : ℝ) * max 0 M_F := rfl
    nlinarith [thetaNormSq_nonneg (s x)]
  have hgrad_pt : ∀ x : UnitAddTorus (Fin (2 * m)),
      (∑ b, thetaNormSq (thetaCovDeriv (constVecField (2 * m) b)
          (contMDiff_constVecField (2 * m) b) ψ x)) ≤
      2 * K₁ * (∑ a, thetaNormSq (ns a x)) + 2 * K₁ * K_ω * thetaNormSq (s x) := fun x ↦ by
    obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
    have hstep1 :
        (∑ b, thetaNormSq (thetaCovDeriv (constVecField (2 * m) b)
            (contMDiff_constVecField (2 * m) b) ψ x)) ≤
        K₁ * ∑ a, thetaNormSq (thetaCovDeriv (e a) (he a) s x) := by
      have hterm : ∀ b : Fin (2 * m),
          thetaNormSq (thetaCovDeriv (constVecField (2 * m) b)
              (contMDiff_constVecField (2 * m) b) ψ x) ≤
            (∑ a, (g.inner x (constVecField (2 * m) b x) (e a x)) ^ 2) *
              (∑ a, thetaNormSq (thetaCovDeriv (e a) (he a) s x)) := fun b ↦ by
        rw [← thetaNormSq_ofPos_eq, ← thetaCovDeriv_mapSectionCLM, thetaNormSq_eq_norm_sq hv,
          toFun_eq_liftSection _ hv, liftSection_thetaCovDeriv]
        have hlin : thetaCovDerivLift (constVecField (2 * m) b) s v =
            ∑ a, g.inner x (constVecField (2 * m) b x) (e a x) •
              thetaCovDerivLift (e a) s v := by
          let W : Fin (2 * m) → (Fin (2 * m) → ℝ) := fun a ↦ e a x
          have hv_eq : (constVecField (2 * m) b x : Fin (2 * m) → ℝ) =
              ∑ a, g.inner x (constVecField (2 * m) b x) (e a x) • W a :=
            vec_eq_sum_frame' g e he_on x (constVecField (2 * m) b x)
          rw [thetaCovDerivLift_apply, hv]
          change fderiv ℝ (liftSection s) v (constVecField (2 * m) b x : Fin (2 * m) → ℝ) +
              thetaConnForm m v (constVecField (2 * m) b x : Fin (2 * m) → ℝ) • liftSection s v = _
          conv_lhs => rw [hv_eq]
          rw [map_sum, thetaConnForm_sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_smul, thetaCovDerivLift_apply, hv, smul_add, ← Complex.real_smul, smul_assoc]
        rw [hlin]
        have htri : ‖∑ a, g.inner x (constVecField (2 * m) b x) (e a x) •
              thetaCovDerivLift (e a) s v‖ ≤
            ∑ a, |g.inner x (constVecField (2 * m) b x) (e a x)| *
              ‖thetaCovDerivLift (e a) s v‖ :=
          (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun a _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
        calc _ ≤ (∑ a, |g.inner x (constVecField (2 * m) b x) (e a x)| *
                ‖thetaCovDerivLift (e a) s v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ (∑ a, |g.inner x (constVecField (2 * m) b x) (e a x)| ^ 2) *
                (∑ a, ‖thetaCovDerivLift (e a) s v‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = _ := by
              congr 1
              · exact Finset.sum_congr rfl fun a _ ↦ sq_abs _
              · exact Finset.sum_congr rfl fun a _ ↦ by
                  rw [thetaNormSq_eq_norm_sq hv, toFun_eq_liftSection _ hv,
                    liftSection_thetaCovDeriv]
      calc _ ≤ (∑ b, ∑ a, (g.inner x (constVecField (2 * m) b x) (e a x)) ^ 2) *
              (∑ a, thetaNormSq (thetaCovDeriv (e a) (he a) s x)) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun b _ ↦ hterm b
        _ ≤ K₁ * ∑ a, thetaNormSq (thetaCovDeriv (e a) (he a) s x) := by
            have hb := hK₁₀ x (Set.mem_univ x)
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hb
            exact mul_le_mul_of_nonneg_right (hb.trans (le_max_right _ _))
              (Finset.sum_nonneg fun _ _ ↦ thetaNormSq_nonneg _)
    have hstep2 :
        (∑ a, thetaNormSq (thetaCovDeriv (e a) (he a) s x)) ≤
        2 * (∑ a, thetaNormSq (ns a x)) + 2 * K_ω * thetaNormSq (s x) := by
      have hterm : ∀ a : Fin (2 * m),
          thetaNormSq (thetaCovDeriv (e a) (he a) s x) ≤
            2 * thetaNormSq (ns a x) +
              2 * (((1 / 4 : ℝ) * ∑ p, ∑ q, |frameConnForm g e p q (e a) x|) ^ 2) *
                thetaNormSq (s x) := fun a ↦ by
        rw [thetaNormSq_eq_norm_sq hv, thetaNormSq_eq_norm_sq hv, thetaNormSq_eq_norm_sq hv]
        set u₁ := (ns a x).toFun ⟨v, hv⟩
        set u₂ := (spinConnAction g e he (e a) (he a) s x).toFun ⟨v, hv⟩
        have hsub : (thetaCovDeriv (e a) (he a) s x).toFun ⟨v, hv⟩ = u₁ - u₂ := by
          have hadd : u₁ = (thetaCovDeriv (e a) (he a) s x).toFun ⟨v, hv⟩ + u₂ := by
            dsimp only [u₁, u₂, ns]
            rw [twistedSpinCov_def, ContMDiffSection.coe_add, Pi.add_apply, ThetaFiber.add_toFun]
          rw [hadd, add_sub_cancel_right]
        have hsq : ‖u₁ - u₂‖ ^ 2 ≤ 2 * ‖u₁‖ ^ 2 + 2 * ‖u₂‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u₁ u₂) 2
          nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖)]
        have hu₂ : ‖u₂‖ ≤ ((1 / 4 : ℝ) * ∑ p, ∑ q, |frameConnForm g e p q (e a) x|) *
            ‖(s x).toFun ⟨v, hv⟩‖ := by
          simpa only [u₂, spinConnAction_apply, mapFiberCLM_toFun] using
            norm_cliffMatSpinEnd_le (fun p q ↦ frameConnForm g e p q (e a) x)
              ((s x).toFun ⟨v, hv⟩)
        have hu₂_sq : ‖u₂‖ ^ 2 ≤ ((1 / 4 : ℝ) * ∑ p, ∑ q, |frameConnForm g e p q (e a) x|) ^ 2 *
            ‖(s x).toFun ⟨v, hv⟩‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg u₂) hu₂ 2
        rw [hsub]; linarith
      calc _ ≤ ∑ a, (2 * thetaNormSq (ns a x) +
              2 * (((1 / 4 : ℝ) * ∑ p, ∑ q, |frameConnForm g e p q (e a) x|) ^ 2) *
                thetaNormSq (s x)) := Finset.sum_le_sum fun a _ ↦ hterm a
        _ = 2 * (∑ a, thetaNormSq (ns a x)) +
            2 * (∑ a, ((1 / 4 : ℝ) * ∑ p, ∑ q, |frameConnForm g e p q (e a) x|) ^ 2) *
              thetaNormSq (s x) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := by
            have hb := hK_ω₀ x (Set.mem_univ x)
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hb
            have hle : _ ≤ K_ω := hb.trans (le_max_right _ _)
            nlinarith [thetaNormSq_nonneg (s x)]
    nlinarith
  let f_grad : UnitAddTorus (Fin (2 * m)) → ℝ := fun x ↦
    ∑ b, thetaNormSq (thetaCovDeriv (constVecField (2 * m) b)
      (contMDiff_constVecField (2 * m) b) ψ x)
  let f_sp : UnitAddTorus (Fin (2 * m)) → ℝ := fun x ↦ ∑ a, thetaNormSq (ns a x)
  let f_D : UnitAddTorus (Fin (2 * m)) → ℝ := fun x ↦ thetaNormSq (Ds x)
  let f_s : UnitAddTorus (Fin (2 * m)) → ℝ := fun x ↦ thetaNormSq (s x)
  let f_lich : UnitAddTorus (Fin (2 * m)) → ℝ := fun x ↦
    f_sp x + (1 / 4 : ℝ) * g.scalarCurvature x * f_s x +
      (1 / 2 : ℝ) * thetaInnerR (∑ a, ∑ b, thetaCurvForm m (e a x) (e b x) •
        mapFiberCLM (cliffMat m a * cliffMat m b) x (s x)) (s x)
  have hf_grad_cont : Continuous f_grad :=
    continuous_sum_finset Finset.univ _ fun _ _ ↦ continuous_thetaNormSq _
  have hf_sp_cont : Continuous f_sp :=
    continuous_sum_finset Finset.univ _ fun _ _ ↦ continuous_thetaNormSq _
  set μ := TauCeti.riemannianVolume (torusModel (2 * m)) (UnitAddTorus (Fin (2 * m)))
  have hi_grad : Integrable f_grad μ :=
    hf_grad_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_sp : Integrable f_sp μ :=
    hf_sp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_s : Integrable f_s μ :=
    (continuous_thetaNormSq s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_lich : Integrable f_lich μ :=
    (continuous_lichnerowicz_rhs g e he s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_sp : ∫ x, f_sp x ∂μ ≤ ∫ x, f_D x ∂μ + M₀ * ∫ x, f_s x ∂μ := by
    have h1 := integral_mono hi_sp (hi_lich.add (hi_s.const_mul M₀)) hlich_pt
    simp only [Pi.add_apply] at h1
    rwa [integral_add hi_lich (hi_s.const_mul M₀), integral_const_mul,
      ← integral_twistedDiracFull_normSq g e he he_on s] at h1
  have hint_grad : ∫ x, f_grad x ∂μ ≤
      (2 * K₁) * ∫ x, f_D x ∂μ + (2 * K₁ * (M₀ + K_ω)) * ∫ x, f_s x ∂μ := by
    have h1 := integral_mono hi_grad
      ((hi_sp.const_mul (2 * K₁)).add (hi_s.const_mul (2 * K₁ * K_ω))) hgrad_pt
    simp only [Pi.add_apply] at h1
    rw [integral_add (hi_sp.const_mul _) (hi_s.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    nlinarith
  have hvol_grad := (hvol f_grad hf_grad_cont fun x ↦
    Finset.sum_nonneg fun _ _ ↦ thetaNormSq_nonneg _).1
  have hvol_D := (hvol f_D (continuous_thetaNormSq Ds) fun x ↦ thetaNormSq_nonneg _).2
  have hvol_s := (hvol f_s (continuous_thetaNormSq s) fun x ↦ thetaNormSq_nonneg _).2
  have hcube_grad : ∫ v in unitCube (2 * m), f_grad (ofPi (2 * m) v) =
      ∑ b, ‖sectionToL2 m (thetaCovDeriv (constVecField (2 * m) b)
        (contMDiff_constVecField (2 * m) b) ψ)‖ ^ 2 := by
    dsimp only [f_grad]
    rw [integral_finsetSum (f := fun b v ↦ thetaNormSq ((thetaCovDeriv (constVecField (2 * m) b)
        (contMDiff_constVecField (2 * m) b) ψ) (ofPi (2 * m) v))) _ fun b _ ↦
      (memLp_two_of_continuous_unitCube ((continuous_thetaNormSq _).comp
        (continuous_ofPi (2 * m)))).integrable one_le_two]
    exact Finset.sum_congr rfl fun b _ ↦ (norm_sectionToL2_sq_eq_thetaNormSq _).symm
  have hcube_D : ∫ v in unitCube (2 * m), f_D (ofPi (2 * m) v) =
      ‖sectionToL2 m (twistedDiracPos g e he ψ)‖ ^ 2 := by
    rw [norm_sectionToL2_sq_eq_thetaNormSq]
    exact setIntegral_congr_fun (measurableSet_unitCube (2 * m)) fun v _ ↦
      thetaNormSq_twistedDiracFull_ofPos_eq g e he ψ _
  have hcube_s : ∫ v in unitCube (2 * m), f_s (ofPi (2 * m) v) = ‖sectionToL2 m ψ‖ ^ 2 := by
    rw [norm_sectionToL2_sq_eq_thetaNormSq]
    exact setIntegral_congr_fun (measurableSet_unitCube (2 * m)) fun v _ ↦
      thetaNormSq_ofPos_eq ψ _
  rw [hcube_grad] at hvol_grad; rw [hcube_D] at hvol_D; rw [hcube_s] at hvol_s
  have hmain : c₁ * (∑ b, ‖sectionToL2 m (thetaCovDeriv (constVecField (2 * m) b)
      (contMDiff_constVecField (2 * m) b) ψ)‖ ^ 2) ≤
      (2 * K₁ * c₂) * ‖sectionToL2 m (twistedDiracPos g e he ψ)‖ ^ 2 +
        (2 * K₁ * (M₀ + K_ω) * c₂) * ‖sectionToL2 m ψ‖ ^ 2 := by
    have : 0 ≤ 2 * K₁ := by positivity
    have : 0 ≤ 2 * K₁ * (M₀ + K_ω) := by positivity
    nlinarith
  have hdiv : (∑ b, ‖sectionToL2 m (thetaCovDeriv (constVecField (2 * m) b)
      (contMDiff_constVecField (2 * m) b) ψ)‖ ^ 2) ≤
      ((2 * K₁ * c₂) / c₁) * ‖sectionToL2 m (twistedDiracPos g e he ψ)‖ ^ 2 +
        ((2 * K₁ * (M₀ + K_ω) * c₂) / c₁) * ‖sectionToL2 m ψ‖ ^ 2 := by
    rw [← le_div_iff₀' hc₁] at hmain
    exact hmain.trans_eq (by field_simp [hc₁.ne'])
  nlinarith [sq_nonneg ‖sectionToL2 m (twistedDiracPos g e he ψ)‖, sq_nonneg ‖sectionToL2 m ψ‖]

/-- **Strict positive `L²` lower bound under PSC dominance** for `twistedDiracPos`. -/
theorem exists_pos_lower_bound_twistedDiracPos
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (hdom : ∃ δ : ℝ, 0 < δ ∧ ∀ x : UnitAddTorus (Fin (2 * m)),
      δ + (1 / 2 : ℝ) * ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
        ‖thetaCurvForm m (e a x) (e b x)‖ ≤ (1 / 4 : ℝ) * g.scalarCurvature x) :
    ∃ c : ℝ, 0 < c ∧
      ∀ ψ : Cₛ^∞⟮torusModel (2 * m); SpinPosFiber m, ThetaFiber m (ParityPos m)⟯,
        c * ‖sectionToL2 m ψ‖ ^ 2 ≤ ‖sectionToL2 m (twistedDiracPos g e he ψ)‖ ^ 2 := by
  let : RiemannianBundle (fun x : UnitAddTorus (Fin (2 * m)) ↦
      TangentSpace (torusModel (2 * m)) x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Fin (2 * m) → ℝ)
      (fun x : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : IsContMDiffRiemannianBundle (torusModel (2 * m)) ∞ (Fin (2 * m) → ℝ)
      (fun x : UnitAddTorus (Fin (2 * m)) ↦ TangentSpace (torusModel (2 * m)) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  obtain ⟨δ, hδ, hdom_x⟩ := hdom
  obtain ⟨c₁, c₂, hc₁, hc₂, hvol⟩ := exists_riemannianVolume_bounds_unitCube g
  refine ⟨(δ * c₁) / c₂, by positivity, fun ψ ↦ ?_⟩
  set s := mapSectionCLM (ofPos m) ψ
  set Ds := twistedDiracFull g e he s
  set μ := TauCeti.riemannianVolume (torusModel (2 * m)) (UnitAddTorus (Fin (2 * m)))
  have hpt : ∀ x : UnitAddTorus (Fin (2 * m)),
      δ * thetaNormSq (s x) ≤
        (∑ a, thetaNormSq (twistedSpinCov g e he (e a) (he a) s x)) +
          (1 / 4 : ℝ) * g.scalarCurvature x * thetaNormSq (s x) +
          (1 / 2 : ℝ) * thetaInnerR (∑ a, ∑ b, thetaCurvForm m (e a x) (e b x) •
            mapFiberCLM (cliffMat m a * cliffMat m b) x (s x)) (s x) := fun x ↦ by
    have hsp : 0 ≤ ∑ a, thetaNormSq (twistedSpinCov g e he (e a) (he a) s x) :=
      Finset.sum_nonneg fun _ _ ↦ thetaNormSq_nonneg _
    have hcurv := (abs_le.mp (abs_thetaInnerR_curv_le e s x)).1
    have hdx := hdom_x x
    nlinarith [thetaNormSq_nonneg (s x)]
  have hi_s : Integrable (fun x ↦ thetaNormSq (s x)) μ :=
    (continuous_thetaNormSq s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_lich : Integrable (fun x ↦
      (∑ a, thetaNormSq (twistedSpinCov g e he (e a) (he a) s x)) +
        (1 / 4 : ℝ) * g.scalarCurvature x * thetaNormSq (s x) +
        (1 / 2 : ℝ) * thetaInnerR (∑ a, ∑ b, thetaCurvForm m (e a x) (e b x) •
          mapFiberCLM (cliffMat m a * cliffMat m b) x (s x)) (s x)) μ :=
    (continuous_lichnerowicz_rhs g e he s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint := integral_mono (hi_s.const_mul δ) hi_lich hpt
  rw [integral_const_mul, ← integral_twistedDiracFull_normSq g e he he_on s] at hint
  have hvol_s := (hvol (fun x ↦ thetaNormSq (s x)) (continuous_thetaNormSq s)
    fun x ↦ thetaNormSq_nonneg _).1
  have hvol_D := (hvol (fun x ↦ thetaNormSq (Ds x)) (continuous_thetaNormSq Ds)
    fun x ↦ thetaNormSq_nonneg _).2
  have hcube_s : ∫ v in unitCube (2 * m), thetaNormSq (s (ofPi (2 * m) v)) =
      ‖sectionToL2 m ψ‖ ^ 2 := by
    rw [norm_sectionToL2_sq_eq_thetaNormSq]
    exact setIntegral_congr_fun (measurableSet_unitCube (2 * m)) fun v _ ↦
      thetaNormSq_ofPos_eq ψ _
  have hcube_D : ∫ v in unitCube (2 * m), thetaNormSq (Ds (ofPi (2 * m) v)) =
      ‖sectionToL2 m (twistedDiracPos g e he ψ)‖ ^ 2 := by
    rw [norm_sectionToL2_sq_eq_thetaNormSq]
    exact setIntegral_congr_fun (measurableSet_unitCube (2 * m)) fun v _ ↦
      thetaNormSq_twistedDiracFull_ofPos_eq g e he ψ _
  rw [hcube_s] at hvol_s; rw [hcube_D] at hvol_D
  have hmul : δ * c₁ * ‖sectionToL2 m ψ‖ ^ 2 ≤
      c₂ * ‖sectionToL2 m (twistedDiracPos g e he ψ)‖ ^ 2 := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hc₂]; linarith

end ChiralBounds

end PaperLib.TorusDirac

end
