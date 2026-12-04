/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.TorusDirac.CliffordRep
public import PaperLib.Geometry.Riemannian.TorusDirac.ThetaBundle
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Twisted Dirac Operators and Gram–Schmidt Frames on the Flat Torus

This module develops the Riemannian spin geometry of `UnitAddTorus (Fin (2 * m))` equipped with
an arbitrary smooth Riemannian metric `g` and twisted by the degree-1 theta bundle
`ThetaFiber m α`.

## Main definitions and results

* `PaperLib.TorusDirac.TorusMetric`, `PaperLib.TorusDirac.TorusVecField`,
  `PaperLib.TorusDirac.TorusFrame`, `PaperLib.TorusDirac.constVecField`,
  `PaperLib.TorusDirac.gramSchmidtFrame`, `PaperLib.TorusDirac.invLowerTri`,
  `PaperLib.TorusDirac.metricOfLowerTriFrame`: smooth coordinate vector fields, global smooth
  lower-triangular positive-diagonal Gram–Schmidt orthonormal frames, and the inverse metric
  construction.
* `PaperLib.TorusDirac.leviCivitaOfMetric`, `PaperLib.TorusDirac.frameConnForm`,
  `PaperLib.TorusDirac.spinConnAction`, `PaperLib.TorusDirac.twistedSpinCov`: Levi-Civita
  connection 1-forms, spin connection endomorphism, and twisted spin covariant derivative with
  metric compatibility, Clifford compatibility, and exact curvature commutator
  `PaperLib.TorusDirac.twistedSpinCov_commutator`.
* `PaperLib.TorusDirac.twistedDiracFull`, `PaperLib.TorusDirac.twistedDiracPos`,
  `PaperLib.TorusDirac.twistedDiracNeg`, `PaperLib.TorusDirac.twistedDiracPosZeroOrder`,
  `PaperLib.TorusDirac.twistedDiracNegZeroOrder`: full and chiral twisted Dirac operators,
  continuity of zeroth-order spin-connection terms, and coordinate lift expansions
  `PaperLib.TorusDirac.twistedDiracPos_lift_eq` and
  `PaperLib.TorusDirac.twistedDiracNeg_lift_eq`.

## References

* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton Math. Ser., vol. 38,
  Princeton Univ. Press, 1989.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Finset MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.TorusDirac

/-- Smooth Riemannian metric on `UnitAddTorus (Fin n)`. -/
abbrev TorusMetric (n : ℕ) :=
  Bundle.ContMDiffRiemannianMetric (torusModel n) ∞ (Fin n → ℝ)
    (fun x : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) x)

/-- Tangent vector field on `UnitAddTorus (Fin n)`. -/
abbrev TorusVecField (n : ℕ) := (x : UnitAddTorus (Fin n)) → TangentSpace (torusModel n) x

/-- Global frame of `n` vector fields on `UnitAddTorus (Fin n)`. -/
abbrev TorusFrame (n : ℕ) := Fin n → TorusVecField n

/-! ### Section 1: Constant vector fields, Gram–Schmidt frames, and inverse metric construction -/

private theorem tangentTriv_snd_eq {n : ℕ} (x₀ : UnitAddTorus (Fin n))
    {x : UnitAddTorus (Fin n)} (hx : x ∈ (chartAt (ModelPi fun _ : Fin n ↦ ℝ) x₀).source)
    (v : TangentSpace (torusModel n) x) :
    (trivializationAt (Fin n → ℝ) (TangentSpace (torusModel n)) x₀ ⟨x, v⟩).2 = v := by
  have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := torusModel n) hx
  have hbase : x ∈ (trivializationAt (Fin n → ℝ) (TangentSpace (torusModel n)) x₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbase v, h1]
  have hcomp : HasMFDerivAt (torusModel n) 𝓘(ℝ, Fin n → ℝ) (extChartAt (torusModel n) x₀) x
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
    refine (TauCeti.hasMFDerivAt_pi (M := fun _ : Fin n ↦ ℝ) (I := fun _ ↦ 𝓘(ℝ))
      (f := extChartAt (torusModel n) x₀) fun i ↦ ?_).congr_mfderiv ContinuousLinearMap.pi_proj
    have hxi : x i ∈ (chartAt ℝ (x₀ i)).source := hx i trivial
    have hmf_i : mfderiv 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀ i)) (x i) = ContinuousLinearMap.id ℝ ℝ :=
      AddCircle.mfderiv_of_coe_apply (fun y hy ↦ AddCircle.coe_apply_of_mem_atlas
        (chart_mem_atlas ℝ (x₀ i)) hy) hxi
    have hd_i : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀ i)) (x i) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ)) (x := x₀ i)).contMDiffAt
        ((chartAt ℝ (x₀ i)).open_source.mem_nhds hxi)).mdifferentiableAt one_ne_zero
    exact ((hd_i.hasMFDerivAt.congr_mfderiv (by rw [hmf_i]; rfl)).comp x
      (TauCeti.hasMFDerivAt_apply (M := fun _ : Fin n ↦ UnitAddCircle)
        (I := fun _ ↦ 𝓘(ℝ)) i x)).congr_mfderiv (ContinuousLinearMap.id_comp _)
  change mfderiv (torusModel n) 𝓘(ℝ, Fin n → ℝ) (extChartAt (torusModel n) x₀) x v = v
  rw [hcomp.mfderiv]; rfl

private theorem tangentTriv_symm_eq {n : ℕ} (x₀ : UnitAddTorus (Fin n))
    {x : UnitAddTorus (Fin n)} (hx : x ∈ (chartAt (ModelPi fun _ : Fin n ↦ ℝ) x₀).source)
    (v : Fin n → ℝ) :
    (trivializationAt (Fin n → ℝ) (TangentSpace (torusModel n)) x₀).symm x v = v := by
  have hbase : x ∈ (trivializationAt (Fin n → ℝ) (TangentSpace (torusModel n)) x₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  exact (tangentTriv_snd_eq x₀ hx _).symm.trans (by rw [Trivialization.apply_mk_symm _ hbase])

private theorem contMDiff_tangent_iff_torus {n : ℕ} (X : TorusVecField n) :
    ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% X) ↔
      ContMDiff (torusModel n) 𝓘(ℝ, Fin n → ℝ) ∞ (fun x ↦ (X x : Fin n → ℝ)) := by
  constructor <;> intro hX x₀
  · have hsec := ((trivializationAt (Fin n → ℝ) (TangentSpace (torusModel n))
      x₀).contMDiffAt_section_iff (mem_baseSet_trivializationAt _ _ x₀)).mp (hX x₀)
    refine hsec.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (ModelPi fun _ : Fin n ↦ ℝ) x₀).open_source.mem_nhds
      (mem_chart_source _ x₀)] with x hx
    exact (tangentTriv_snd_eq x₀ hx (X x)).symm
  · rw [(trivializationAt (Fin n → ℝ) (TangentSpace (torusModel n))
      x₀).contMDiffAt_section_iff (mem_baseSet_trivializationAt _ _ x₀)]
    refine (hX x₀).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (ModelPi fun _ : Fin n ↦ ℝ) x₀).open_source.mem_nhds
      (mem_chart_source _ x₀)] with x hx
    exact tangentTriv_snd_eq x₀ hx (X x)

private theorem contMDiff_bilinForm_of_torus {n : ℕ}
    (B : UnitAddTorus (Fin n) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ))
    (hB : ContMDiff (torusModel n) 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) ∞ B) :
    ContMDiff (torusModel n) ((torusModel n).prod 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
        (E := fun y : UnitAddTorus (Fin n) ↦
          TangentSpace (torusModel n) y →L[ℝ] TangentSpace (torusModel n) y →L[ℝ] ℝ) x (B x)) := by
  intro x₀
  let B' : ∀ y : UnitAddTorus (Fin n),
      TangentSpace (torusModel n) y →L[ℝ] TangentSpace (torusModel n) y →L[ℝ] ℝ := fun y ↦ B y
  change ContMDiffAt (torusModel n)
    ((torusModel n).prod 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) x (B' x)) x₀
  rw [Bundle.contMDiffAt_section_iff x₀]
  refine (hB x₀).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (ModelPi fun _ : Fin n ↦ ℝ) x₀).open_source.mem_nhds
    (mem_chart_source _ x₀)] with x hx
  have hbase : x ∈ (trivializationAt (Fin n → ℝ) (TangentSpace (torusModel n)) x₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hhom : x ∈ (trivializationAt ((Fin n → ℝ) →L[ℝ] ℝ)
      (fun z : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) z →L[ℝ] ℝ) x₀).baseSet := by
    simpa using hbase
  ext u v
  simp only [B', hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    hhom, ite_true, Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet,
    Set.mem_univ, Trivial.trivialization_apply, ContinuousLinearMap.comp_apply,
    Trivialization.symmL_apply _ hbase, tangentTriv_symm_eq x₀ hx]
  change B x ((trivializationAt (Fin n → ℝ) (TangentSpace (torusModel n)) x₀).symmL ℝ x u) v =
    B x u v
  rw [Trivialization.symmL_apply _ hbase, tangentTriv_symm_eq x₀ hx]

private theorem contMDiff_metric_inner_apply {n : ℕ} (g : TorusMetric n)
    {u v : UnitAddTorus (Fin n) → (Fin n → ℝ)}
    (hu : ContMDiff (torusModel n) 𝓘(ℝ, Fin n → ℝ) ∞ u)
    (hv : ContMDiff (torusModel n) 𝓘(ℝ, Fin n → ℝ) ∞ v) :
    ContMDiff (torusModel n) 𝓘(ℝ) ∞ (fun x ↦ g.inner x (u x) (v x)) := by
  let : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) x) :=
    ⟨g.toRiemannianMetric⟩
  exact ((contMDiff_tangent_iff_torus u).mpr hu).inner_bundle
    ((contMDiff_tangent_iff_torus v).mpr hv)

/-- Constant coordinate vector field `E_a = ∂/∂x_a` on `UnitAddTorus (Fin n)`. -/
def constVecField (n : ℕ) (a : Fin n) (x : UnitAddTorus (Fin n)) :
    TangentSpace (torusModel n) x :=
  Pi.single a (1 : ℝ)

theorem constVecField_def (n : ℕ) (a : Fin n) :
    constVecField n a = fun _ ↦ Pi.single a (1 : ℝ) := (rfl)

@[simp] theorem constVecField_apply (n : ℕ) (a : Fin n) (x : UnitAddTorus (Fin n)) :
    constVecField n a x = Pi.single a (1 : ℝ) := (rfl)

/-- Every constant coordinate vector field on `UnitAddTorus (Fin n)` is smooth. -/
theorem contMDiff_constVecField (n : ℕ) (a : Fin n) :
    ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (constVecField n a)) :=
  (contMDiff_tangent_iff_torus (constVecField n a)).mpr contMDiff_const

private def gramSchmidtAux {n : ℕ} (g : TorusMetric n) (x : UnitAddTorus (Fin n)) :
    (k : ℕ) → k < n → (Fin n → ℝ)
  | k, hk =>
    let u : Fin n → ℝ := Pi.single ⟨k, hk⟩ (1 : ℝ) -
      ∑ j : Fin k, g.inner x (Pi.single ⟨k, hk⟩ (1 : ℝ))
        (gramSchmidtAux g x j.1 (lt_trans j.2 hk)) • gramSchmidtAux g x j.1 (lt_trans j.2 hk)
    (Real.sqrt (g.inner x u u))⁻¹ • u

private theorem gramSchmidtAux_props {n : ℕ} (g : TorusMetric n) (x : UnitAddTorus (Fin n)) :
    ∀ (k : ℕ) (hk : k < n),
      (∀ b : Fin n, k < b.1 → gramSchmidtAux g x k hk b = 0) ∧
      0 < gramSchmidtAux g x k hk ⟨k, hk⟩ ∧
      g.inner x (gramSchmidtAux g x k hk) (gramSchmidtAux g x k hk) = 1 ∧
      ∀ (j : ℕ) (hj : j < k),
        g.inner x (gramSchmidtAux g x k hk) (gramSchmidtAux g x j (lt_trans hj hk)) = 0 := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let u : Fin n → ℝ := Pi.single ⟨k, hk⟩ (1 : ℝ) -
      ∑ j : Fin k, g.inner x (Pi.single ⟨k, hk⟩ (1 : ℝ))
        (gramSchmidtAux g x j.1 (lt_trans j.2 hk)) • gramSchmidtAux g x j.1 (lt_trans j.2 hk)
    have hu_tri : ∀ b : Fin n, k < b.1 → u b = 0 := fun b hb ↦ by
      simp only [u, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
        zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [(ih j.1 j.2 (lt_trans j.2 hk)).1 b (lt_trans j.2 hb), mul_zero]
    have hu_diag : u ⟨k, hk⟩ = 1 := by
      simp only [u, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      rw [Finset.sum_eq_zero fun j _ ↦ by
        rw [(ih j.1 j.2 (lt_trans j.2 hk)).1 ⟨k, hk⟩ j.2, mul_zero], sub_zero]
    have hu_pos : 0 < g.inner x u u :=
      g.pos x u fun h ↦ by
        have h0 : u ⟨k, hk⟩ = 0 := by rw [h]; rfl
        linarith
    have hsqrt_pos : 0 < Real.sqrt (g.inner x u u) := Real.sqrt_pos.mpr hu_pos
    have hgs : gramSchmidtAux g x k hk = (Real.sqrt (g.inner x u u))⁻¹ • u := by rw [gramSchmidtAux]
    let ut : TangentSpace (torusModel n) x := u
    have hgs_t : (gramSchmidtAux g x k hk : TangentSpace (torusModel n) x) =
        (Real.sqrt (g.inner x ut ut))⁻¹ • ut := hgs
    refine ⟨fun b hb ↦ by rw [hgs, Pi.smul_apply, hu_tri b hb, smul_zero],
      by rw [hgs, Pi.smul_apply, hu_diag, smul_eq_mul, mul_one]; exact inv_pos.mpr hsqrt_pos, ?_,
        ?_⟩
    · rw [hgs_t, map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp [hsqrt_pos.ne']
      rw [div_eq_one_iff_eq (pow_ne_zero 2 hsqrt_pos.ne')]
      exact (Real.sq_sqrt hu_pos.le).symm
    · intro j hj
      set w : TangentSpace (torusModel n) x := gramSchmidtAux g x j (lt_trans hj hk)
      rw [hgs_t, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      suffices hzero : g.inner x ut w = 0 by rw [hzero, mul_zero]
      let ek : TangentSpace (torusModel n) x := Pi.single ⟨k, hk⟩ (1 : ℝ)
      let ei : Fin k → TangentSpace (torusModel n) x :=
        fun i ↦ gramSchmidtAux g x i.1 (lt_trans i.2 hk)
      have hut : ut = ek - ∑ i : Fin k, g.inner x ek (ei i) • ei i := rfl
      rw [hut, map_sub, sub_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
      have hsum : ∑ i : Fin k, g.inner x (g.inner x ek (ei i) • ei i) w = g.inner x ek w := by
        simp_rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin k)]
        · rw [show g.inner x (ei ⟨j, hj⟩) w = 1 from (ih j hj (lt_trans hj hk)).2.2.1, mul_one]
        · intro i _ hij
          rcases lt_or_gt_of_ne (show i.1 ≠ j from fun h ↦ hij (Fin.ext h)) with hlt | hgt
          · rw [g.symm x (ei i) w,
              show g.inner x w (ei i) = 0 from (ih j hj (lt_trans hj hk)).2.2.2 i.1 hlt, mul_zero]
          · rw [show g.inner x (ei i) w = 0 from (ih i.1 i.2 (lt_trans i.2 hk)).2.2.2 j hgt,
              mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hsum, sub_self]

private theorem contMDiff_gramSchmidtAux {n : ℕ} (g : TorusMetric n) :
    ∀ (k : ℕ) (hk : k < n),
      ContMDiff (torusModel n) 𝓘(ℝ, Fin n → ℝ) ∞ (fun x ↦ gramSchmidtAux g x k hk) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let u : UnitAddTorus (Fin n) → (Fin n → ℝ) := fun x ↦ Pi.single ⟨k, hk⟩ (1 : ℝ) -
      ∑ j : Fin k, g.inner x (Pi.single ⟨k,
        hk⟩ (1 : ℝ)) (gramSchmidtAux g x j.1 (lt_trans j.2 hk)) •
        gramSchmidtAux g x j.1 (lt_trans j.2 hk)
    have hu_cd : ContMDiff (torusModel n) 𝓘(ℝ, Fin n → ℝ) ∞ u :=
      contMDiff_const.sub (ContMDiff.sum fun j _ ↦
        (contMDiff_metric_inner_apply g contMDiff_const (ih j.1 j.2 (lt_trans j.2 hk))).smul
          (ih j.1 j.2 (lt_trans j.2 hk)))
    have hu_pos : ∀ x, 0 < g.inner x (u x) (u x) := fun x ↦
      g.pos x (u x) fun h ↦ by
        have h0 : u x ⟨k, hk⟩ = 0 := by rw [h]; rfl
        have h1 : u x ⟨k, hk⟩ = 1 := by
          simp only [u, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same]
          rw [Finset.sum_eq_zero fun j _ ↦ by
            rw [(gramSchmidtAux_props g x j.1 (lt_trans j.2 hk)).1 ⟨k, hk⟩ j.2, mul_zero], sub_zero]
        linarith
    have hnorm : ContMDiff (torusModel n) 𝓘(ℝ) ∞ (fun x ↦ (Real.sqrt (g.inner x (u x) (u x)))⁻¹) :=
      fun x ↦ (contDiffAt_inv ℝ (Real.sqrt_pos.mpr (hu_pos x)).ne').contMDiffAt.comp x
        ((Real.contDiffAt_sqrt (hu_pos x).ne').contMDiffAt.comp x
          (contMDiff_metric_inner_apply g hu_cd hu_cd x))
    rw [show (fun x ↦ gramSchmidtAux g x k hk) =
        fun x ↦ (Real.sqrt (g.inner x (u x) (u x)))⁻¹ • u x from
      funext fun x ↦ by rw [gramSchmidtAux]]
    exact hnorm.smul hu_cd

/-- Global smooth lower-triangular positive-diagonal `g`-orthonormal frame on `UnitAddTorus (Fin n)`
obtained by Gram–Schmidt orthonormalization of the coordinate vector fields. -/
def gramSchmidtFrame {n : ℕ} (g : TorusMetric n) (a : Fin n) (x : UnitAddTorus (Fin n)) :
    TangentSpace (torusModel n) x :=
  gramSchmidtAux g x a.1 a.2

/-- Every vector field in `gramSchmidtFrame g` is smooth. -/
theorem contMDiff_gramSchmidtFrame {n : ℕ} (g : TorusMetric n) (a : Fin n) :
    ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (gramSchmidtFrame g a)) :=
  (contMDiff_tangent_iff_torus (gramSchmidtFrame g a)).mpr (contMDiff_gramSchmidtAux g a.1 a.2)

/-- `gramSchmidtFrame g` is pointwise `g`-orthonormal at every point of the torus. -/
theorem gramSchmidtFrame_orthonormal {n : ℕ} (g : TorusMetric n)
    (x : UnitAddTorus (Fin n)) (a b : Fin n) :
    g.inner x (gramSchmidtFrame g a x) (gramSchmidtFrame g b x) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; exact (gramSchmidtAux_props g x a.1 a.2).2.2.1
  · simp only [hab, ↓reduceIte]
    rcases lt_or_gt_of_ne (show a.1 ≠ b.1 from fun h ↦ hab (Fin.ext h)) with hlt | hgt
    · rw [g.symm x]; exact (gramSchmidtAux_props g x b.1 b.2).2.2.2 a.1 hlt
    · exact (gramSchmidtAux_props g x a.1 a.2).2.2.2 b.1 hgt

/-- `gramSchmidtFrame g` is lower-triangular in the coordinate basis. -/
theorem gramSchmidtFrame_lowerTriangular {n : ℕ} (g : TorusMetric n)
    (x : UnitAddTorus (Fin n)) (a b : Fin n) (hab : a < b) :
    gramSchmidtFrame g a x b = 0 :=
  (gramSchmidtAux_props g x a.1 a.2).1 b hab

/-- `gramSchmidtFrame g` has strictly positive diagonal entries in the coordinate basis. -/
theorem gramSchmidtFrame_diag_pos {n : ℕ} (g : TorusMetric n)
    (x : UnitAddTorus (Fin n)) (a : Fin n) :
    0 < gramSchmidtFrame g a x a :=
  (gramSchmidtAux_props g x a.1 a.2).2.1

private def invLowerTriAux {n : ℕ} (X : TorusFrame n) (x : UnitAddTorus (Fin n)) (a : Fin n) :
    (c : ℕ) → c < n → ℝ
  | c, hc => (X ⟨c, hc⟩ x ⟨c, hc⟩)⁻¹ * ((if a.1 = c then (1 : ℝ) else 0) -
      ∑ b : Fin c, invLowerTriAux X x a b.1 (lt_trans b.2 hc) * X ⟨c, hc⟩ x ⟨b.1, lt_trans b.2 hc⟩)

/-- Smooth inverse-transpose matrix `A_{ac}(x)` of a lower-triangular positive-diagonal frame `X`,
satisfying `∑_b A_{ab}(x) X_c(x)_b = δ_{ac}`. -/
def invLowerTri {n : ℕ} (X : TorusFrame n) (x : UnitAddTorus (Fin n)) (a c : Fin n) : ℝ :=
  invLowerTriAux X x a c.1 c.2

private theorem invLowerTriAux_zero_of_lt {n : ℕ} (X : TorusFrame n) (x : UnitAddTorus (Fin n))
    (a : Fin n) : ∀ (c : ℕ) (hc : c < n), c < a.1 → invLowerTriAux X x a c hc = 0 := by
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro hc hca; rw [invLowerTriAux]
    have hne : a.1 ≠ c := by omega
    rw [Finset.sum_eq_zero fun b _ ↦ by
      rw [ih b.1 b.2 (lt_trans b.2 hc) (lt_trans b.2 hca), zero_mul]]
    simp [hne]

theorem invLowerTri_diag {n : ℕ} (X : TorusFrame n) (x : UnitAddTorus (Fin n)) (a : Fin n) :
    invLowerTri X x a a = (X a x a)⁻¹ := by
  change invLowerTriAux X x a a.1 a.2 = (X a x a)⁻¹
  rw [invLowerTriAux, Finset.sum_eq_zero fun b _ ↦ by
    rw [invLowerTriAux_zero_of_lt X x a b.1 (lt_trans b.2 a.2) b.2, zero_mul]]
  simp

theorem invLowerTri_mul_frame {n : ℕ} (X : TorusFrame n)
    (hX_tri : ∀ x a b, a < b → X a x b = 0) (hX_pos : ∀ x a, 0 < X a x a)
    (x : UnitAddTorus (Fin n)) (a c : Fin n) :
    ∑ b : Fin n, invLowerTri X x a b * X c x b = if a = c then 1 else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin n ↦ b.1 ≤ c.1),
    Finset.sum_eq_zero (s := Finset.univ.filter (fun b : Fin n ↦ ¬ b.1 ≤ c.1)) fun b hb ↦ by
      rw [hX_tri x c b (lt_of_not_ge (Finset.mem_filter.mp hb).2), mul_zero],
    add_zero, ← Finset.add_sum_erase _ _ (show c ∈ Finset.univ.filter (fun b : Fin n ↦ b.1 ≤ c.1)
      by simp)]
  have hlo : ∑ b ∈ (Finset.univ.filter (fun b : Fin n ↦ b.1 ≤ c.1)).erase c,
      invLowerTri X x a b * X c x b =
      ∑ b : Fin c.1, invLowerTriAux X x a b.1 (lt_trans b.2 c.2) * X c x ⟨b.1, lt_trans b.2 c.2⟩ :=
    Finset.sum_bij
      (fun b hb ↦ (⟨b.1, lt_of_le_of_ne (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
        (fun h ↦ Finset.ne_of_mem_erase hb (Fin.ext h))⟩ : Fin c.1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin c.1 → ℕ) h))
      (fun b _ ↦ ⟨⟨b.1, lt_trans b.2 c.2⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2.le⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hlo]
  have hdiag : invLowerTri X x a c * X c x c = (if a.1 = c.1 then (1 : ℝ) else 0) -
      ∑ b : Fin c.1, invLowerTriAux X x a b.1 (lt_trans b.2 c.2) * X c x ⟨b.1,
        lt_trans b.2 c.2⟩ := by
    change invLowerTriAux X x a c.1 c.2 * X c x c = _
    rw [invLowerTriAux]
    have hc_eq : (⟨c.1, c.2⟩ : Fin n) = c := rfl
    rw [hc_eq, mul_comm, ← mul_assoc, mul_inv_cancel₀ (hX_pos x c).ne', one_mul]
  rw [hdiag, sub_add_cancel]
  by_cases h : a = c
  · subst h; simp
  · simp [h, show a.1 ≠ c.1 from fun heq ↦ h (Fin.ext heq)]

private theorem contMDiff_invLowerTriAux {n : ℕ} (X : TorusFrame n)
    (hX_cd : ∀ a, ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (X a)))
    (hX_pos : ∀ x a, 0 < X a x a) (a : Fin n) :
    ∀ (c : ℕ) (hc : c < n),
      ContMDiff (torusModel n) 𝓘(ℝ) ∞ (fun x ↦ invLowerTriAux X x a c hc) := by
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro hc
    have hcoord : ∀ d b : Fin n, ContMDiff (torusModel n) 𝓘(ℝ) ∞ (fun x ↦ X d x b) := fun d b ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) b).contMDiff.comp
        ((contMDiff_tangent_iff_torus (X d)).mp (hX_cd d))
    rw [show (fun x ↦ invLowerTriAux X x a c hc) = fun x ↦
        (X ⟨c, hc⟩ x ⟨c, hc⟩)⁻¹ * ((if a.1 = c then (1 : ℝ) else 0) -
          ∑ b : Fin c, invLowerTriAux X x a b.1 (lt_trans b.2 hc) *
            X ⟨c, hc⟩ x ⟨b.1, lt_trans b.2 hc⟩) from funext fun x ↦ by rw [invLowerTriAux]]
    have hinv : ContMDiff (torusModel n) 𝓘(ℝ) ∞ (fun x ↦ (X ⟨c, hc⟩ x ⟨c, hc⟩)⁻¹) := fun x ↦
      (contDiffAt_inv ℝ (hX_pos x ⟨c, hc⟩).ne').contMDiffAt.comp x (hcoord ⟨c, hc⟩ ⟨c, hc⟩ x)
    exact hinv.mul (contMDiff_const.sub (ContMDiff.sum fun b _ ↦
      (ih b.1 b.2 (lt_trans b.2 hc)).mul (hcoord ⟨c, hc⟩ ⟨b.1, lt_trans b.2 hc⟩)))

/-- Each entry of `invLowerTri X` is smooth on `UnitAddTorus (Fin n)`. -/
theorem contMDiff_invLowerTri {n : ℕ} (X : TorusFrame n)
    (hX_cd : ∀ a, ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (X a)))
    (hX_pos : ∀ x a, 0 < X a x a) (a c : Fin n) :
    ContMDiff (torusModel n) 𝓘(ℝ) ∞ (fun x ↦ invLowerTri X x a c) :=
  contMDiff_invLowerTriAux X hX_cd hX_pos a c.1 c.2

private def metricOfMatrixCLM {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (A a b * A a c) •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) b).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) c))

private theorem metricOfMatrixCLM_apply {n : ℕ} (A : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    metricOfMatrixCLM A u v =
      ∑ a : Fin n, (∑ b : Fin n, A a b * u b) * (∑ b : Fin n, A a b * v b) := by
  simp only [metricOfMatrixCLM, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Smooth Riemannian metric on `UnitAddTorus (Fin n)` for which a given smooth lower-triangular
positive-diagonal frame `X` is globally orthonormal. -/
def metricOfLowerTriFrame {n : ℕ} (X : TorusFrame n)
    (hX_cd : ∀ a, ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (X a)))
    (hX_pos : ∀ x a, 0 < X a x a) : TorusMetric n :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    ⟨fun x ↦ metricOfMatrixCLM (invLowerTri X x),
      contMDiff_bilinForm_of_torus (fun x ↦ metricOfMatrixCLM (invLowerTri X x))
        (ContMDiff.sum fun a _ ↦ ContMDiff.sum fun b _ ↦ ContMDiff.sum fun c _ ↦
          ((contMDiff_invLowerTri X hX_cd hX_pos a b).mul
            (contMDiff_invLowerTri X hX_cd hX_pos a c)).smul contMDiff_const)⟩
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun x u v ↦ by
          let u' : Fin n → ℝ := u; let v' : Fin n → ℝ := v
          change metricOfMatrixCLM (invLowerTri X x) u' v' =
            metricOfMatrixCLM (invLowerTri X x) v' u'
          simp only [metricOfMatrixCLM_apply]
          exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _,
        fun x u hu ↦ by
          let u' : Fin n → ℝ := u
          change 0 < metricOfMatrixCLM (invLowerTri X x) u' u'
          rw [metricOfMatrixCLM_apply]
          have hnz : ∃ a : Fin n, ∑ b : Fin n, invLowerTri X x a b * u' b ≠ 0 := by
            by_contra h; push Not at h
            have hzero : ∀ k : ℕ, k ≤ n → ∀ a : Fin n, n - k ≤ a.1 → u' a = 0 := by
              intro k; induction k with
              | zero => intro _ a ha; omega
              | succ k ih =>
                intro hk a ha
                by_cases heq : a.1 = n - (k + 1)
                · have ha0 := h a
                  rw [Finset.sum_eq_single a (fun b _ hba ↦ by
                    rcases lt_or_gt_of_ne (show b.1 ≠ a.1 from fun h' ↦ hba (Fin.ext h')) with
                      hlt | hgt
                    · rw [show invLowerTri X x a b = 0 from
                        invLowerTriAux_zero_of_lt X x a b.1 b.2 hlt, zero_mul]
                    · rw [ih (by omega) b (by omega), mul_zero])
                    (fun h' ↦ False.elim (h' (Finset.mem_univ _))), invLowerTri_diag] at ha0
                  exact (mul_eq_zero.mp ha0).resolve_left (inv_ne_zero (hX_pos x a).ne')
                · exact ih (by omega) a (by omega)
            exact hu (funext fun a ↦ hzero n le_rfl a (by omega))
          obtain ⟨a₀, ha₀⟩ := hnz
          exact Finset.sum_pos' (fun a _ ↦ mul_self_nonneg _)
            ⟨a₀, Finset.mem_univ a₀, mul_self_pos.mpr ha₀⟩⟩)

/-- Explicit inner-product formula for `metricOfLowerTriFrame`. -/
theorem metricOfLowerTriFrame_inner {n : ℕ} (X : TorusFrame n)
    (hX_cd : ∀ a, ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (X a)))
    (hX_pos : ∀ x a, 0 < X a x a) (x : UnitAddTorus (Fin n)) (u v : TangentSpace (torusModel n) x) :
    (metricOfLowerTriFrame X hX_cd hX_pos).inner x u v =
      ∑ a : Fin n, (∑ b : Fin n, invLowerTri X x a b * u b) *
        (∑ b : Fin n, invLowerTri X x a b * v b) := by
  rw [metricOfLowerTriFrame, Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  exact metricOfMatrixCLM_apply (invLowerTri X x) u v

/-- Any smooth lower-triangular positive-diagonal frame `X` is globally orthonormal for
`metricOfLowerTriFrame X`. -/
theorem metricOfLowerTriFrame_orthonormal {n : ℕ} (X : TorusFrame n)
    (hX_cd : ∀ a, ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (X a)))
    (hX_tri : ∀ x a b, a < b → X a x b = 0) (hX_pos : ∀ x a, 0 < X a x a)
    (x : UnitAddTorus (Fin n)) (a b : Fin n) :
    (metricOfLowerTriFrame X hX_cd hX_pos).inner x (X a x) (X b x) = if a = b then 1 else 0 := by
  rw [metricOfLowerTriFrame_inner]
  simp_rw [invLowerTri_mul_frame X hX_tri hX_pos x]
  by_cases hab : a = b
  · subst hab; simp [Finset.sum_eq_single a]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i = a
    · subst hia; simp [hab]
    · simp [hia]

/-! ### Section 2: Twisted spin connection and twisted Dirac operators -/

/-- The Levi-Civita connection of a smooth Riemannian metric `g` on `UnitAddTorus (Fin n)`. -/
def leviCivitaOfMetric {n : ℕ} (g : TorusMetric n) :
    CovariantDerivative (torusModel n) (Fin n → ℝ)
      (fun x : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) x) :=
  let : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) x) :=
    ⟨g.toRiemannianMetric⟩
  CovariantDerivative.leviCivitaConnection (torusModel n) (UnitAddTorus (Fin n))

theorem leviCivitaOfMetric_def {n : ℕ} (g : TorusMetric n) :
    let : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) x) :=
      ⟨g.toRiemannianMetric⟩
    leviCivitaOfMetric g =
      CovariantDerivative.leviCivitaConnection (torusModel n) (UnitAddTorus (Fin n)) :=
  (rfl)

/-- Smoothness instance for the Levi-Civita connection of a smooth metric on the torus. -/
theorem contMDiffCovariantDerivative_leviCivitaOfMetric {n : ℕ} (g : TorusMetric n) :
    let : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) x) :=
      ⟨g.toRiemannianMetric⟩
    CovariantDerivative.ContMDiffCovariantDerivative
      (CovariantDerivative.leviCivitaConnection (torusModel n) (UnitAddTorus (Fin n))) ∞ := by
  let : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) x) :=
    ⟨g.toRiemannianMetric⟩
  exact CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff.mp
    (CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection (n := ∞) (m := ∞)
      (k := ∞) isOpen_univ (by simp) (by simp))

private theorem contMDiff_leviCivita_apply {n : ℕ} (g : TorusMetric n) (Y X : TorusVecField n)
    (hY : ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% Y))
    (hX : ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% X)) :
    ContMDiff (torusModel n) (torusModel n).tangent ∞
      (T% (fun x ↦ leviCivitaOfMetric g Y x (X x))) := by
  let : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) x) :=
    ⟨g.toRiemannianMetric⟩
  have := contMDiffCovariantDerivative_leviCivitaOfMetric g
  exact (CovariantDerivative.leviCivitaConnection (torusModel n)
    (UnitAddTorus (Fin n))).contMDiff_apply hX hY

private def frameOrthonormalBasis {n : ℕ} [Nonempty (Fin n)] (g : TorusMetric n) (e : TorusFrame n)
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (x : UnitAddTorus (Fin n)) :
    let : RiemannianBundle (fun y : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) y) :=
      ⟨g.toRiemannianMetric⟩
    OrthonormalBasis (Fin n) ℝ (TangentSpace (torusModel n) x) :=
  let : RiemannianBundle (fun y : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) y) :=
    ⟨g.toRiemannianMetric⟩
  have hon : Orthonormal ℝ (fun a : Fin n ↦ e a x) :=
    orthonormal_iff_ite.mpr fun a b ↦ he_on x a b
  (basisOfOrthonormalOfCardEqFinrank hon
    (by change Fintype.card (Fin n) = Module.finrank ℝ (Fin n → ℝ); simp)).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])

private theorem frameOrthonormalBasis_apply {n : ℕ} [Nonempty (Fin n)] (g : TorusMetric n)
    (e : TorusFrame n) (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (x : UnitAddTorus (Fin n)) (a : Fin n) :
    (frameOrthonormalBasis g e he_on x) a = e a x := by
  let : RiemannianBundle (fun y : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) y) :=
    ⟨g.toRiemannianMetric⟩
  unfold frameOrthonormalBasis
  rw [Module.Basis.coe_toOrthonormalBasis]
  exact congrFun (coe_basisOfOrthonormalOfCardEqFinrank _ _) a

private theorem vec_eq_sum_frame {n : ℕ} (g : TorusMetric n) (e : TorusFrame n)
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (x : UnitAddTorus (Fin n)) (v : TangentSpace (torusModel n) x) :
    v = ∑ a : Fin n, g.inner x v (e a x) • e a x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact funext fun i ↦ Fin.elim0 i
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let : RiemannianBundle (fun y : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) y) :=
      ⟨g.toRiemannianMetric⟩
    refine ((frameOrthonormalBasis g e he_on x).sum_repr' v).symm.trans
      (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [frameOrthonormalBasis_apply, real_inner_comm]; rfl

private theorem inner_eq_sum_frame {n : ℕ} (g : TorusMetric n) (e : TorusFrame n)
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (x : UnitAddTorus (Fin n)) (u v : TangentSpace (torusModel n) x) :
    g.inner x u v = ∑ a : Fin n, g.inner x u (e a x) * g.inner x v (e a x) := by
  conv_lhs => rw [vec_eq_sum_frame g e he_on x u, vec_eq_sum_frame g e he_on x v]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, he_on]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp [mul_comm]

private theorem liftSection_finsetSum {m : ℕ} {α : Type*} [Fintype α] {ι : Type*} (S : Finset ι)
    (F : ι → Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (v : Fin (2 * m) → ℝ) :
    liftSection (∑ i ∈ S, F i) v = ∑ i ∈ S, liftSection (F i) v := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S hi ih => rw [Finset.sum_cons, Finset.sum_cons, liftSection_add, Pi.add_apply, ih]

private theorem toFun_finsetSum {m : ℕ} {α : Type*} [Fintype α] {ι : Type*}
    {p : UnitAddTorus (Fin (2 * m))} (S : Finset ι) (t : ι → ThetaFiber m α p)
    (v : {v : Fin (2 * m) → ℝ // ofPi (2 * m) v = p}) :
    (∑ i ∈ S, t i).toFun v = ∑ i ∈ S, (t i).toFun v := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons i S hi ih => rw [Finset.sum_cons, Finset.sum_cons, ThetaFiber.add_toFun, ih]

section SpinConnection

variable {m : ℕ} (g : TorusMetric (2 * m)) (e : TorusFrame (2 * m))

/-- Levi-Civita connection 1-form `ω_{ab}(X) = g(∇_X e_a, e_b)` in the global frame `e`. -/
def frameConnForm (a b : Fin (2 * m)) (X : TorusVecField (2 * m))
    (x : UnitAddTorus (Fin (2 * m))) : ℝ :=
  g.inner x (leviCivitaOfMetric g (e a) x (X x)) (e b x)

theorem frameConnForm_def (a b : Fin (2 * m)) (X : TorusVecField (2 * m))
    (x : UnitAddTorus (Fin (2 * m))) :
    frameConnForm g e a b X x = g.inner x (leviCivitaOfMetric g (e a) x (X x)) (e b x) := (rfl)

theorem frameConnForm_add_vec (a b : Fin (2 * m)) (X Y : TorusVecField (2 * m))
    (x : UnitAddTorus (Fin (2 * m))) :
    frameConnForm g e a b (X + Y) x = frameConnForm g e a b X x + frameConnForm g e a b Y x := by
  simp only [frameConnForm_def, Pi.add_apply, map_add, add_apply]

theorem frameConnForm_smul_vec (a b : Fin (2 * m)) (f : UnitAddTorus (Fin (2 * m)) → ℝ)
    (X : TorusVecField (2 * m)) (x : UnitAddTorus (Fin (2 * m))) :
    frameConnForm g e a b (fun y ↦ f y • X y) x = f x * frameConnForm g e a b X x := by
  simp only [frameConnForm_def, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

section SmoothFrame

variable (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a)))
include he

/-- Skew-symmetry `ω_{ba}(X) = -ω_{ab}(X)` of the Levi-Civita frame connection 1-forms. -/
theorem frameConnForm_skew
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (a b : Fin (2 * m)) (X : TorusVecField (2 * m)) (x : UnitAddTorus (Fin (2 * m))) :
    frameConnForm g e b a X x = -frameConnForm g e a b X x := by
  let : RiemannianBundle (fun y : UnitAddTorus (Fin (2 * m)) ↦
      TangentSpace (torusModel (2 * m)) y) := ⟨g.toRiemannianMetric⟩
  have hmc := (CovariantDerivative.isMetricCompatible_leviCivitaConnection
    (torusModel (2 * m)) (M := UnitAddTorus (Fin (2 * m)))).mvfderiv_inner_eq X
    ((he a).mdifferentiable (by simp) x) ((he b).mdifferentiable (by simp) x)
  rw [show (fun y : UnitAddTorus (Fin (2 * m)) ↦ inner ℝ (e a y) (e b y)) =
      fun _ ↦ if a = b then (1 : ℝ) else 0 from funext fun y ↦ he_on y a b,
    mvfderiv_const, zero_apply] at hmc
  have hcomm : inner ℝ (e a x) (leviCivitaOfMetric g (e b) x (X x)) =
      frameConnForm g e b a X x := by rw [real_inner_comm]; rfl
  change 0 = frameConnForm g e a b X x + inner ℝ (e a x) (leviCivitaOfMetric g (e b) x (X x)) at hmc
  rw [hcomm] at hmc; linarith

/-- Smoothness of the Levi-Civita frame connection 1-form `ω_{ab}(X)`. -/
theorem contMDiff_frameConnForm (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (a b : Fin (2 * m)) : ContMDiff (torusModel (2 * m)) 𝓘(ℝ) ∞ (frameConnForm g e a b X) := by
  let : RiemannianBundle (fun y : UnitAddTorus (Fin (2 * m)) ↦
      TangentSpace (torusModel (2 * m)) y) := ⟨g.toRiemannianMetric⟩
  exact (contMDiff_leviCivita_apply g (e a) X (he a) hX).inner_bundle (he b)

/-- The spin connection endomorphism action `s ↦ ρ(ω(X)) s`. -/
def spinConnAction (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯ :=
  sectionOfEquivariant
    (fun v ↦ cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b X (ofPi (2 * m) v))
      (liftSection s v))
    (by
      rw [show (fun v ↦ cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b X (ofPi (2 * m) v))
            (liftSection s v)) = fun v ↦ (1 / 4 : ℝ) • ∑ a, ∑ b,
              frameConnForm g e a b X (ofPi (2 * m) v) •
                ((cliffMat m a * cliffMat m b) (liftSection s v)) from funext fun v ↦ by
        rw [cliffMatSpinEnd_def]
        simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply]]
      refine (contDiff_const (c := (1 / 4 : ℝ))).smul
        (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_)
      have hω : ContDiff ℝ ∞ (fun v ↦ frameConnForm g e a b X (ofPi (2 * m) v)) :=
        contMDiff_iff_contDiff.mp
          ((contMDiff_frameConnForm g e he X hX a b).comp (contMDiff_ofPi (2 * m)))
      have hL : ContDiff ℝ ∞ (fun v ↦ ((cliffMat m a * cliffMat m b) (liftSection s v))) :=
        ((cliffMat m a * cliffMat m b).restrictScalars ℝ).contDiff.comp (contDiff_liftSection s)
      exact hω.smul hL)
    (fun v k ↦ by rw [ofPi_add_intCast, liftSection_equivariant, map_smul])

@[simp] theorem liftSection_spinConnAction (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (v : Fin (2 * m) → ℝ) :
    liftSection (spinConnAction g e he X hX s) v =
      cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b X (ofPi (2 * m) v)) (liftSection s v) :=
  congrFun (liftSection_sectionOfEquivariant _ _ _) v

@[simp] theorem spinConnAction_apply (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    spinConnAction g e he X hX s x =
      mapFiberCLM (cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b X x)) x (s x) := by
  refine ThetaFiber.ext fun ⟨v, hv⟩ ↦ ?_
  rw [toFun_eq_liftSection _ hv, liftSection_spinConnAction, mapFiberCLM_toFun,
    toFun_eq_liftSection _ hv, hv]

/-- The twisted spin covariant derivative `∇^{sp}_X s = ∇^E_X s + ρ(ω(X)) s`. -/
def twistedSpinCov (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯ :=
  thetaCovDeriv X hX s + spinConnAction g e he X hX s

theorem twistedSpinCov_def (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    twistedSpinCov g e he X hX s = thetaCovDeriv X hX s + spinConnAction g e he X hX s := (rfl)

@[simp] theorem liftSection_twistedSpinCov (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (v : Fin (2 * m) → ℝ) :
    liftSection (twistedSpinCov g e he X hX s) v = thetaCovDerivLift X s v +
      cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b X (ofPi (2 * m) v)) (liftSection s v)
        := by
  rw [twistedSpinCov_def, liftSection_add, Pi.add_apply, liftSection_thetaCovDeriv,
    liftSection_spinConnAction]

theorem twistedSpinCov_add (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s t : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    twistedSpinCov g e he X hX (s + t) =
      twistedSpinCov g e he X hX s + twistedSpinCov g e he X hX t := by
  refine liftSection_injective (funext fun v ↦ ?_)
  rw [liftSection_add, Pi.add_apply, liftSection_twistedSpinCov, liftSection_twistedSpinCov,
    liftSection_twistedSpinCov, ← liftSection_thetaCovDeriv X hX (s + t), thetaCovDeriv_add,
    liftSection_add, Pi.add_apply, liftSection_thetaCovDeriv, liftSection_thetaCovDeriv,
    liftSection_add, Pi.add_apply, map_add]; abel

theorem twistedSpinCov_smul_real (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (r : ℝ) (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    twistedSpinCov g e he X hX (r • s) = r • twistedSpinCov g e he X hX s := by
  refine liftSection_injective (funext fun v ↦ ?_)
  rw [liftSection_smul_real, Pi.smul_apply, liftSection_twistedSpinCov, liftSection_twistedSpinCov,
    ← liftSection_thetaCovDeriv X hX (r • s), thetaCovDeriv_smul_real, liftSection_smul_real,
    Pi.smul_apply, liftSection_thetaCovDeriv, liftSection_smul_real, Pi.smul_apply,
    ContinuousLinearMap.map_smul_of_tower, smul_add]

theorem twistedSpinCov_smul_fun (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (f : C^∞⟮torusModel (2 * m), UnitAddTorus (Fin (2 * m)); 𝓘(ℝ), ℝ⟯)
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    twistedSpinCov g e he X hX (f • s) x =
      mvfderiv (torusModel (2 * m)) f x (X x) • s x + f x • twistedSpinCov g e he X hX s x := by
  change thetaCovDeriv X hX (f • s) x + spinConnAction g e he X hX (f • s) x =
    mvfderiv (torusModel (2 * m)) f x (X x) • s x +
      f x • (thetaCovDeriv X hX s x + spinConnAction g e he X hX s x)
  rw [thetaCovDeriv_smul_fun, spinConnAction_apply, spinConnAction_apply, smul_contMDiffMap_apply,
    LinearMap.map_smul_of_tower, smul_add]; abel

theorem twistedSpinCov_add_vec (X Y : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (hY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% Y))
    (hXY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (X + Y)))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    twistedSpinCov g e he (X + Y) hXY s =
      twistedSpinCov g e he X hX s + twistedSpinCov g e he Y hY s := by
  refine liftSection_injective (funext fun v ↦ ?_)
  have hspin : cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b (X + Y) (ofPi (2 * m) v)) =
      cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b X (ofPi (2 * m) v)) +
        cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b Y (ofPi (2 * m) v)) := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    simp only [cliffMatSpinEnd_def, frameConnForm_add_vec, add_apply,
      FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply]
    simp only [add_smul, Finset.sum_add_distrib, smul_add]
  rw [liftSection_twistedSpinCov, liftSection_add, Pi.add_apply, liftSection_twistedSpinCov,
    liftSection_twistedSpinCov, ← liftSection_thetaCovDeriv (X + Y) hXY,
    thetaCovDeriv_add_vec X Y hX hY hXY, liftSection_add, Pi.add_apply,
    liftSection_thetaCovDeriv, liftSection_thetaCovDeriv, hspin, add_apply]; abel

theorem twistedSpinCov_smul_vec (f : UnitAddTorus (Fin (2 * m)) → ℝ) (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (hfX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (fun y ↦ f y • X y)))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    twistedSpinCov g e he (fun y ↦ f y • X y) hfX s x = f x • twistedSpinCov g e he X hX s x := by
  have hspin : cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b (fun y ↦ f y • X y) x) =
      f x • cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b X x) := by
    simp only [cliffMatSpinEnd_def, frameConnForm_smul_vec, mul_smul, ← Finset.smul_sum,
      smul_comm (1 / 4 : ℝ) (f x)]
  refine ThetaFiber.ext fun ⟨v, hv⟩ ↦ ?_
  change (thetaCovDeriv (fun y ↦ f y • X y) hfX s x +
      spinConnAction g e he (fun y ↦ f y • X y) hfX s x).toFun ⟨v, hv⟩ =
    (f x • (thetaCovDeriv X hX s x + spinConnAction g e he X hX s x)).toFun ⟨v, hv⟩
  rw [ThetaFiber.add_toFun, ThetaFiber.smul_real_toFun, ThetaFiber.add_toFun,
    thetaCovDeriv_smul_vec f X hX hfX s x, spinConnAction_apply, spinConnAction_apply,
    ThetaFiber.smul_real_toFun, mapFiberCLM_toFun, mapFiberCLM_toFun, hspin,
    FunLike.coe_smul, Pi.smul_apply, smul_add]

/-- Compatibility of `twistedSpinCov` with Clifford multiplication:
`∇^{sp}_X (c_a s) = ∑_b ω_{ab}(X) c_b s + c_a (∇^{sp}_X s)`. -/
theorem twistedSpinCov_cliffMat_comm
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (a : Fin (2 * m)) (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    twistedSpinCov g e he X hX (mapSectionCLM (cliffMat m a) s) x =
      (∑ b : Fin (2 * m), frameConnForm g e a b X x • mapSectionCLM (cliffMat m b) s x) +
        mapSectionCLM (cliffMat m a) (twistedSpinCov g e he X hX s) x := by
  have hcomm := cliffMatSpinEnd_comm_cliffMat m
    (fun p q ↦ frameConnForm_skew g e he he_on p q X x) a
  refine ThetaFiber.ext fun ⟨v, hv⟩ ↦ ?_
  rw [toFun_eq_liftSection _ hv, ThetaFiber.add_toFun, toFun_finsetSum, toFun_eq_liftSection _ hv,
    liftSection_mapSectionCLM, liftSection_twistedSpinCov, liftSection_twistedSpinCov,
    ← liftSection_thetaCovDeriv X hX, thetaCovDeriv_mapSectionCLM, liftSection_mapSectionCLM,
    liftSection_thetaCovDeriv, liftSection_mapSectionCLM, hv, map_add]
  have hpt := congrArg (fun L : SpinFiber m →L[ℂ] SpinFiber m ↦ L (liftSection s v)) hcomm
  simp only [sub_apply, mul_apply_eq_comp, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply] at hpt
  have hterm : ∑ b, (frameConnForm g e a b X x • mapSectionCLM (cliffMat m b) s x).toFun ⟨v, hv⟩ =
      ∑ b, frameConnForm g e a b X x • cliffMat m b (liftSection s v) :=
    Finset.sum_congr rfl fun b _ ↦ by
      rw [ThetaFiber.smul_real_toFun, toFun_eq_liftSection _ hv, liftSection_mapSectionCLM]
  rw [hterm, ← hpt]; abel

/-- Metric compatibility of `twistedSpinCov` with the real inner product `thetaInnerR`. -/
theorem mvfderiv_thetaInnerR_twistedSpinCov
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s t : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    mvfderiv (torusModel (2 * m)) (fun y ↦ thetaInnerR (s y) (t y)) x (X x) =
      thetaInnerR (twistedSpinCov g e he X hX s x) (t x) +
        thetaInnerR (s x) (twistedSpinCov g e he X hX t x) := by
  rw [mvfderiv_thetaInnerR X hX s t x]
  obtain ⟨v, hv⟩ := surjective_ofPi (2 * m) x
  simp only [thetaInnerR_def, thetaInnerC_eq_inner hv]
  change (⟪(thetaCovDeriv X hX s x).toFun ⟨v, hv⟩, (t x).toFun ⟨v, hv⟩⟫_ℂ).re +
      (⟪(s x).toFun ⟨v, hv⟩, (thetaCovDeriv X hX t x).toFun ⟨v, hv⟩⟫_ℂ).re =
    (⟪(thetaCovDeriv X hX s x + spinConnAction g e he X hX s x).toFun ⟨v, hv⟩,
        (t x).toFun ⟨v, hv⟩⟫_ℂ).re +
      (⟪(s x).toFun ⟨v, hv⟩,
        (thetaCovDeriv X hX t x + spinConnAction g e he X hX t x).toFun ⟨v, hv⟩⟫_ℂ).re
  simp only [ThetaFiber.add_toFun, spinConnAction_apply, mapFiberCLM_toFun, inner_add_left,
    inner_add_right, Complex.add_re]
  have hre : (⟪cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b X x) ((s x).toFun ⟨v, hv⟩),
      (t x).toFun ⟨v, hv⟩⟫_ℂ).re =
    -(⟪(s x).toFun ⟨v, hv⟩, cliffMatSpinEnd m (fun a b ↦ frameConnForm g e a b X x)
      ((t x).toFun ⟨v, hv⟩)⟫_ℂ).re := by
    rw [cliffMatSpinEnd_skew m (fun a b ↦ frameConnForm_skew g e he he_on a b X x), Complex.neg_re]
  linarith

private theorem frame_curvature_eq
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (X Y : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (hY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% Y))
    (x : UnitAddTorus (Fin (2 * m))) (p q : Fin (2 * m)) :
    let : RiemannianBundle (fun y : UnitAddTorus (Fin (2 * m)) ↦
        TangentSpace (torusModel (2 * m)) y) := ⟨g.toRiemannianMetric⟩
    let _ := contMDiffCovariantDerivative_leviCivitaOfMetric g
    mvfderiv (torusModel (2 * m)) (frameConnForm g e p q Y) x (X x) -
      mvfderiv (torusModel (2 * m)) (frameConnForm g e p q X) x (Y x) -
      frameConnForm g e p q (VectorField.mlieBracket (torusModel (2 * m)) X Y) x +
      ∑ r : Fin (2 * m), (frameConnForm g e p r Y x * frameConnForm g e r q X x -
        frameConnForm g e p r X x * frameConnForm g e r q Y x) =
      g.inner x ((CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
        (UnitAddTorus (Fin (2 * m)))).curvatureTensor x (X x) (Y x) (e p x)) (e q x) := by
  intro _ _
  set lc := CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
    (UnitAddTorus (Fin (2 * m)))
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (torusModel (2 * m))
    (M := UnitAddTorus (Fin (2 * m)))
  have hstep : ∀ (U V : TorusVecField (2 * m)),
      ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% V) →
      mvfderiv (torusModel (2 * m)) (frameConnForm g e p q V) x (U x) =
        g.inner x (lc (fun y ↦ lc (e p) y (V y)) x (U x)) (e q x) -
          ∑ r : Fin (2 * m), frameConnForm g e p r V x * frameConnForm g e r q U x :=
            fun U V hV ↦ by
    have h1 := hmc.mvfderiv_inner_eq U
      ((contMDiff_leviCivita_apply g (e p) V (he p) hV).mdifferentiable (by simp) x)
      ((he q).mdifferentiable (by simp) x)
    have h2 : g.inner x (lc (e p) x (V x)) (lc (e q) x (U x)) =
        -∑ r : Fin (2 * m), frameConnForm g e p r V x * frameConnForm g e r q U x := by
      rw [inner_eq_sum_frame g e he_on x, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change frameConnForm g e p r V x * frameConnForm g e q r U x = _
      rw [frameConnForm_skew g e he he_on r q U x, mul_neg]
    change mvfderiv (torusModel (2 * m)) (frameConnForm g e p q V) x (U x) =
      g.inner x (lc (fun y ↦ lc (e p) y (V y)) x (U x)) (e q x) +
        g.inner x (lc (e p) x (V x)) (lc (e q) x (U x)) at h1
    rw [h1, h2]; ring
  rw [hstep X Y hY, hstep Y X hX, CovariantDerivative.curvatureTensor_apply lc x hX hY (he p),
    CovariantDerivative.curvatureOperator_apply, map_sub, map_sub, sub_apply, sub_apply]
  change (g.inner x (lc (fun y ↦ lc (e p) y (Y y)) x (X x)) (e q x) -
        ∑ r, frameConnForm g e p r Y x * frameConnForm g e r q X x) -
      (g.inner x (lc (fun y ↦ lc (e p) y (X y)) x (Y x)) (e q x) -
        ∑ r, frameConnForm g e p r X x * frameConnForm g e r q Y x) -
      g.inner x (lc (e p) x (VectorField.mlieBracket (torusModel (2 * m)) X Y x)) (e q x) +
      ∑ r, (frameConnForm g e p r Y x * frameConnForm g e r q X x -
        frameConnForm g e p r X x * frameConnForm g e r q Y x) = _
  rw [Finset.sum_sub_distrib]; ring

private theorem thetaCovDeriv_spinConnAction (X Y : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (hY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% Y))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    thetaCovDeriv X hX (spinConnAction g e he Y hY s) x =
      mapFiberCLM (cliffMatSpinEnd m
          (fun p q ↦ mvfderiv (torusModel (2 * m)) (frameConnForm g e p q Y) x (X x))) x (s x) +
        spinConnAction g e he Y hY (thetaCovDeriv X hX s) x := by
  let f : Fin (2 * m) → Fin (2 * m) →
      C^∞⟮torusModel (2 * m), UnitAddTorus (Fin (2 * m)); 𝓘(ℝ), ℝ⟯ := fun p q ↦
    ⟨frameConnForm g e p q Y, contMDiff_frameConnForm g e he Y hY p q⟩
  have hspin : spinConnAction g e he Y hY s = (1 / 4 : ℝ) • ∑ p : Fin (2 * m),
      ∑ q : Fin (2 * m), f p q • mapSectionCLM (cliffMat m p * cliffMat m q) s := by
    refine liftSection_injective (funext fun v ↦ ?_)
    rw [liftSection_spinConnAction, cliffMatSpinEnd_def, liftSection_smul_real, Pi.smul_apply,
      liftSection_finsetSum]
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [liftSection_finsetSum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [liftSection_smul_fun, liftSection_mapSectionCLM]; rfl
  have hcov_sum : ∀ {ι : Type} (S : Finset ι)
      (F : ι → Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯),
      thetaCovDeriv X hX (∑ i ∈ S, F i) = ∑ i ∈ S, thetaCovDeriv X hX (F i) := fun S F ↦ by
    induction S using Finset.cons_induction with
    | empty =>
      refine liftSection_injective (funext fun v ↦ ?_)
      rw [Finset.sum_empty, Finset.sum_empty, liftSection_thetaCovDeriv, thetaCovDerivLift_apply,
        liftSection_zero, show (0 : (Fin (2 * m) → ℝ) → SpinFiber m) = fun _ ↦ 0 from rfl,
        fderiv_const_apply]
      let w : Fin (2 * m) → ℝ := X (ofPi (2 * m) v)
      change (0 : (Fin (2 * m) → ℝ) →L[ℝ] SpinFiber m) w +
        thetaConnForm m v w • (0 : SpinFiber m) = 0
      rw [zero_apply, smul_zero, add_zero]
    | cons i S hi ih => rw [Finset.sum_cons, Finset.sum_cons, thetaCovDeriv_add, ih]
  rw [hspin, thetaCovDeriv_smul_real, hcov_sum]
  refine ThetaFiber.ext fun ⟨v, hv⟩ ↦ ?_
  have heval_sum : ∀ {ι : Type} (S : Finset ι)
      (F : ι → Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯),
      ((∑ i ∈ S, F i) x).toFun ⟨v, hv⟩ = ∑ i ∈ S, (F i x).toFun ⟨v, hv⟩ := fun S F ↦ by
    induction S using Finset.cons_induction with
    | empty => rfl
    | cons i S hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ContMDiffSection.coe_add, Pi.add_apply,
        ThetaFiber.add_toFun, ih]
  change ((1 / 4 : ℝ) • (∑ p, thetaCovDeriv X hX (∑ q,
      f p q • mapSectionCLM (cliffMat m p * cliffMat m q) s)) x).toFun ⟨v, hv⟩ = _
  rw [ThetaFiber.smul_real_toFun, heval_sum]
  have hinner : ∀ p : Fin (2 * m),
      (thetaCovDeriv X hX (∑ q, f p q • mapSectionCLM (cliffMat m p * cliffMat m q) s) x).toFun
          ⟨v, hv⟩ =
        ∑ q : Fin (2 * m), (mvfderiv (torusModel (2 * m)) (frameConnForm g e p q Y) x (X x) •
              (cliffMat m p * cliffMat m q) ((s x).toFun ⟨v, hv⟩) +
            frameConnForm g e p q Y x •
              (cliffMat m p * cliffMat m q) ((thetaCovDeriv X hX s x).toFun ⟨v, hv⟩)) := fun p ↦ by
    rw [hcov_sum, heval_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [thetaCovDeriv_smul_fun, ThetaFiber.add_toFun, ThetaFiber.smul_real_toFun,
      ThetaFiber.smul_real_toFun, thetaCovDeriv_mapSectionCLM, mapSectionCLM_apply,
      mapSectionCLM_apply, mapFiberCLM_toFun, mapFiberCLM_toFun]; rfl
  simp_rw [hinner, Finset.sum_add_distrib, smul_add]
  rw [ThetaFiber.add_toFun, spinConnAction_apply, mapFiberCLM_toFun, mapFiberCLM_toFun,
    cliffMatSpinEnd_def, cliffMatSpinEnd_def]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply]

/-- Exact curvature commutator of `twistedSpinCov`:
`([∇^{sp}_X, ∇^{sp}_Y] - ∇^{sp}_{[X, Y]}) s = F^E(X, Y) • s + ρ(R(X, Y)) s`. -/
theorem twistedSpinCov_commutator
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (X Y : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (hY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% Y))
    (hXY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞
      (T% (VectorField.mlieBracket (torusModel (2 * m)) X Y)))
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    let : RiemannianBundle (fun y : UnitAddTorus (Fin (2 * m)) ↦
        TangentSpace (torusModel (2 * m)) y) := ⟨g.toRiemannianMetric⟩
    let _ := contMDiffCovariantDerivative_leviCivitaOfMetric g
    (twistedSpinCov g e he X hX (twistedSpinCov g e he Y hY s) -
      twistedSpinCov g e he Y hY (twistedSpinCov g e he X hX s) -
      twistedSpinCov g e he (VectorField.mlieBracket (torusModel (2 * m)) X Y) hXY s) x =
      thetaCurvForm m (X x) (Y x) • s x +
        mapFiberCLM (cliffMatSpinEnd m (fun p q ↦
          g.inner x ((CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
            (UnitAddTorus (Fin (2 * m)))).curvatureTensor x (X x) (Y x) (e p x)) (e q x)))
          x (s x) := by
  intro _ _
  have hcurv_E := thetaCovDeriv_commutator X Y hX hY hXY s x
  have hcomm_spin := cliffMatSpinEnd_comm_spinEnd m (B := fun p q ↦ frameConnForm g e p q Y x)
    (fun p q ↦ frameConnForm_skew g e he he_on p q X x)
  have hR := frame_curvature_eq g e he he_on X Y hX hY x
  have hspin_lin :
      cliffMatSpinEnd m
          (fun p q ↦ mvfderiv (torusModel (2 * m)) (frameConnForm g e p q Y) x (X x)) -
        cliffMatSpinEnd m
          (fun p q ↦ mvfderiv (torusModel (2 * m)) (frameConnForm g e p q X) x (Y x)) -
        cliffMatSpinEnd m (fun p q ↦
          frameConnForm g e p q (VectorField.mlieBracket (torusModel (2 * m)) X Y) x) +
        (cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q X x) *
          cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q Y x) -
          cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q Y x) *
          cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q X x)) =
      cliffMatSpinEnd m (fun p q ↦
        g.inner x ((CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
          (UnitAddTorus (Fin (2 * m)))).curvatureTensor x (X x) (Y x) (e p x)) (e q x)) := by
    rw [hcomm_spin]
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    simp only [cliffMatSpinEnd_def, add_apply, sub_apply,
      FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply]
    simp only [← smul_sub, ← smul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← sub_smul, ← add_smul]
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      congrArg (fun r : ℝ ↦ r • (cliffMat m p * cliffMat m q) ψ) (hR p q)
  refine ThetaFiber.ext fun ⟨v, hv⟩ ↦ ?_
  have hexp : ∀ (U V : TorusVecField (2 * m))
      (hU : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% U))
      (hV : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% V)),
      (twistedSpinCov g e he U hU (twistedSpinCov g e he V hV s) x).toFun ⟨v, hv⟩ =
        (thetaCovDeriv U hU (thetaCovDeriv V hV s) x).toFun ⟨v, hv⟩ +
        cliffMatSpinEnd m
          (fun p q ↦ mvfderiv (torusModel (2 * m)) (frameConnForm g e p q V) x (U x))
          ((s x).toFun ⟨v, hv⟩) +
        cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q V x)
          ((thetaCovDeriv U hU s x).toFun ⟨v, hv⟩) +
        cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q U x)
          ((thetaCovDeriv V hV s x).toFun ⟨v, hv⟩) +
        (cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q U x) *
          cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q V x)) ((s x).toFun ⟨v, hv⟩) := by
    intro U V hU hV
    change (thetaCovDeriv U hU (thetaCovDeriv V hV s + spinConnAction g e he V hV s) x +
        spinConnAction g e he U hU (thetaCovDeriv V hV s + spinConnAction g e he V hV s) x).toFun
          ⟨v, hv⟩ = _
    rw [thetaCovDeriv_add, ThetaFiber.add_toFun, ContMDiffSection.coe_add, Pi.add_apply,
      ThetaFiber.add_toFun, thetaCovDeriv_spinConnAction g e he U V hU hV s x, ThetaFiber.add_toFun,
      spinConnAction_apply, spinConnAction_apply, ContMDiffSection.coe_add, Pi.add_apply, map_add,
      ThetaFiber.add_toFun, spinConnAction_apply]
    simp only [mapFiberCLM_toFun, mul_apply_eq_comp]; abel
  have hE_pt := congrArg (fun u : ThetaFiber m (Fin m → Bool) x ↦ u.toFun ⟨v, hv⟩) hcurv_E
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, ThetaFiber.sub_toFun,
    ThetaFiber.smul_complex_toFun] at hE_pt
  have hL_pt := congrArg (fun L : SpinFiber m →L[ℂ] SpinFiber m ↦ L ((s x).toFun ⟨v, hv⟩)) hspin_lin
  simp only [add_apply, sub_apply] at hL_pt
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, ThetaFiber.sub_toFun, ThetaFiber.add_toFun,
    ThetaFiber.smul_complex_toFun, mapFiberCLM_toFun]
  rw [hexp X Y hX hY, hexp Y X hY hX]
  change _ - _ - ((thetaCovDeriv _ hXY s x).toFun ⟨v, hv⟩ +
    (spinConnAction g e he _ hXY s x).toFun ⟨v, hv⟩) = _
  rw [spinConnAction_apply, mapFiberCLM_toFun, ← hE_pt, ← hL_pt]; abel

/-- Full twisted Dirac operator `D s = ∑_a c_a ∇^{sp}_{e_a} s`. -/
def twistedDiracFull (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯ :=
  ∑ a : Fin (2 * m), mapSectionCLM (cliffMat m a) (twistedSpinCov g e he (e a) (he a) s)

theorem twistedDiracFull_def
    (s : Cₛ^∞⟮torusModel (2 * m); SpinFiber m, ThetaFiber m (Fin m → Bool)⟯) :
    twistedDiracFull g e he s =
      ∑ a : Fin (2 * m), mapSectionCLM (cliffMat m a) (twistedSpinCov g e he (e a) (he a) s) :=
  (rfl)

/-- Positive-chirality twisted Dirac operator `D^+ : Γ(S^+ ⊗ E) → Γ(S^- ⊗ E)`. -/
def twistedDiracPos (ψ : Cₛ^∞⟮torusModel (2 * m); SpinPosFiber m, ThetaFiber m (ParityPos m)⟯) :
    Cₛ^∞⟮torusModel (2 * m); SpinNegFiber m, ThetaFiber m (ParityNeg m)⟯ :=
  mapSectionCLM (toNeg m) (twistedDiracFull g e he (mapSectionCLM (ofPos m) ψ))

/-- Negative-chirality twisted Dirac operator `D^- : Γ(S^- ⊗ E) → Γ(S^+ ⊗ E)`. -/
def twistedDiracNeg (φ : Cₛ^∞⟮torusModel (2 * m); SpinNegFiber m, ThetaFiber m (ParityNeg m)⟯) :
    Cₛ^∞⟮torusModel (2 * m); SpinPosFiber m, ThetaFiber m (ParityPos m)⟯ :=
  mapSectionCLM (toPos m) (twistedDiracFull g e he (mapSectionCLM (ofNeg m) φ))

/-- `D` maps positive-chirality sections into negative-chirality sections via `twistedDiracPos`. -/
theorem ofNeg_twistedDiracPos
    (ψ : Cₛ^∞⟮torusModel (2 * m); SpinPosFiber m, ThetaFiber m (ParityPos m)⟯) :
    mapSectionCLM (ofNeg m) (twistedDiracPos g e he ψ) =
      twistedDiracFull g e he (mapSectionCLM (ofPos m) ψ) := by
  refine liftSection_injective (funext fun v ↦ ?_)
  rw [twistedDiracPos, liftSection_mapSectionCLM, liftSection_mapSectionCLM, twistedDiracFull_def,
    liftSection_finsetSum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [liftSection_mapSectionCLM, liftSection_twistedSpinCov,
    ← liftSection_thetaCovDeriv (e a) (he a), thetaCovDeriv_mapSectionCLM,
    liftSection_mapSectionCLM, liftSection_mapSectionCLM, cliffMatSpinEnd_ofPos, ← map_add,
    cliffMat_ofPos, toNeg_ofNeg]

/-- `D` maps negative-chirality sections into positive-chirality sections via `twistedDiracNeg`. -/
theorem ofPos_twistedDiracNeg
    (φ : Cₛ^∞⟮torusModel (2 * m); SpinNegFiber m, ThetaFiber m (ParityNeg m)⟯) :
    mapSectionCLM (ofPos m) (twistedDiracNeg g e he φ) =
      twistedDiracFull g e he (mapSectionCLM (ofNeg m) φ) := by
  refine liftSection_injective (funext fun v ↦ ?_)
  rw [twistedDiracNeg, liftSection_mapSectionCLM, liftSection_mapSectionCLM, twistedDiracFull_def,
    liftSection_finsetSum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [liftSection_mapSectionCLM, liftSection_twistedSpinCov,
    ← liftSection_thetaCovDeriv (e a) (he a), thetaCovDeriv_mapSectionCLM,
    liftSection_mapSectionCLM, liftSection_mapSectionCLM, cliffMatSpinEnd_ofNeg, ← map_add,
    cliffMat_ofNeg, toPos_ofPos]

/-- Zeroth-order spin-connection bundle endomorphism in `twistedDiracPos`. -/
def twistedDiracPosZeroOrder (x : UnitAddTorus (Fin (2 * m))) :
    SpinPosFiber m →L[ℂ] SpinNegFiber m :=
  (toNeg m).comp ((∑ a : Fin (2 * m),
    (cliffMat m a).comp (cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q (e a) x))).comp
    (ofPos m))

omit he in
theorem twistedDiracPosZeroOrder_def (x : UnitAddTorus (Fin (2 * m))) :
    twistedDiracPosZeroOrder g e x =
      (toNeg m).comp ((∑ a : Fin (2 * m),
        (cliffMat m a).comp (cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q (e a) x))).comp
        (ofPos m)) :=
  (rfl)

/-- Zeroth-order spin-connection bundle endomorphism in `twistedDiracNeg`. -/
def twistedDiracNegZeroOrder (x : UnitAddTorus (Fin (2 * m))) :
    SpinNegFiber m →L[ℂ] SpinPosFiber m :=
  (toPos m).comp ((∑ a : Fin (2 * m),
    (cliffMat m a).comp (cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q (e a) x))).comp
    (ofNeg m))

omit he in
theorem twistedDiracNegZeroOrder_def (x : UnitAddTorus (Fin (2 * m))) :
    twistedDiracNegZeroOrder g e x =
      (toPos m).comp ((∑ a : Fin (2 * m),
        (cliffMat m a).comp (cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q (e a) x))).comp
        (ofNeg m)) :=
  (rfl)

private theorem continuous_spinConnSum :
    Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦ ∑ a : Fin (2 * m),
      (cliffMat m a).comp (cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q (e a) x))) := by
  have hsum : ∀ {ι : Type} (S : Finset ι)
      (F : ι → UnitAddTorus (Fin (2 * m)) → (SpinFiber m →L[ℂ] SpinFiber m)),
      (∀ i ∈ S, Continuous (F i)) → Continuous (fun x ↦ ∑ i ∈ S, F i x) := fun S F hF ↦ by
    induction S using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons i S hi ih =>
      refine ((hF i (Finset.mem_cons_self i S)).add
        (ih fun j hj ↦ hF j (Finset.mem_cons_of_mem hj))).congr fun x ↦ ?_
      rw [Pi.add_apply, Finset.sum_cons]
  have hcont : Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦ ∑ a : Fin (2 * m), (1 / 4 : ℝ) •
      ∑ p, ∑ q, frameConnForm g e p q (e a) x •
        ((cliffMat m a).comp (cliffMat m p * cliffMat m q))) :=
    hsum Finset.univ _ fun a _ ↦
      (hsum Finset.univ _ fun p _ ↦ hsum Finset.univ _ fun q _ ↦
        continuous_smul.comp
          ((contMDiff_frameConnForm g e he (e a) (he a) p q).continuous.prodMk
            continuous_const)).const_smul (1 / 4 : ℝ)
  refine hcont.congr fun x ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ext ψ; simp [cliffMatSpinEnd_def, map_sum, ContinuousLinearMap.map_smul_of_tower]

theorem continuous_twistedDiracPosZeroOrder : Continuous (twistedDiracPosZeroOrder g e) := by
  unfold twistedDiracPosZeroOrder
  exact ((ContinuousLinearMap.compL ℂ (SpinPosFiber m) (SpinFiber m) (SpinNegFiber m)
    (toNeg m)).comp ((ContinuousLinearMap.compL ℂ (SpinPosFiber m) (SpinFiber m)
      (SpinFiber m)).flip (ofPos m))).continuous.comp (continuous_spinConnSum g e he)

theorem continuous_twistedDiracNegZeroOrder : Continuous (twistedDiracNegZeroOrder g e) := by
  unfold twistedDiracNegZeroOrder
  exact ((ContinuousLinearMap.compL ℂ (SpinNegFiber m) (SpinFiber m) (SpinPosFiber m)
    (toPos m)).comp ((ContinuousLinearMap.compL ℂ (SpinNegFiber m) (SpinFiber m)
      (SpinFiber m)).flip (ofNeg m))).continuous.comp (continuous_spinConnSum g e he)

omit he in
private theorem thetaCovDerivLift_eq_sum_constVec {α : Type*} [Fintype α]
    (X : TorusVecField (2 * m))
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) (v : Fin (2 * m) → ℝ) :
    thetaCovDerivLift X s v =
      ∑ b : Fin (2 * m), (X (ofPi (2 * m) v) b : ℝ) •
        thetaCovDerivLift (constVecField (2 * m) b) s v := by
  let w : Fin (2 * m) → ℝ := X (ofPi (2 * m) v)
  have hX : w = ∑ b : Fin (2 * m), w b • Pi.single b (1 : ℝ) :=
    funext fun c ↦ by simp [Finset.sum_apply, Pi.single_apply]
  have hconn : thetaConnForm m v w =
      ∑ b : Fin (2 * m), (w b : ℂ) *
        thetaConnForm m v (constVecField (2 * m) b (ofPi (2 * m) v)) := by
    conv_lhs => rw [hX]
    induction (Finset.univ : Finset (Fin (2 * m))) using Finset.cons_induction with
    | empty => simp [thetaConnForm_apply]
    | cons b S hb ih =>
      simp only [Finset.sum_cons, thetaConnForm_add_right, thetaConnForm_smul_right, ih]; rfl
  rw [thetaCovDerivLift_apply]
  change fderiv ℝ (liftSection s) v w + thetaConnForm m v w • liftSection s v = _
  conv_lhs => arg 1; rw [hX]
  rw [map_sum, hconn, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, thetaCovDerivLift_apply, smul_add, ← Complex.real_smul, smul_assoc]; rfl

private theorem twistedDiracChiral_lift_eq {α β : Type*} [Fintype α] [Fintype β]
    (ι : EuclideanSpace ℂ α →L[ℂ] SpinFiber m) (pr : SpinFiber m →L[ℂ] EuclideanSpace ℂ β)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) (v : Fin (2 * m) → ℝ) :
    liftSection (mapSectionCLM pr (twistedDiracFull g e he (mapSectionCLM ι s))) v =
      (∑ b : Fin (2 * m), ∑ a : Fin (2 * m), (e a (ofPi (2 * m) v) b : ℝ) •
        (pr.comp ((cliffMat m a).comp ι)) (thetaCovDerivLift (constVecField (2 * m) b) s v)) +
      (pr.comp ((∑ a : Fin (2 * m), (cliffMat m a).comp
        (cliffMatSpinEnd m (fun p q ↦ frameConnForm g e p q (e a) (ofPi (2 * m) v)))).comp ι))
        (liftSection s v) := by
  rw [liftSection_mapSectionCLM, twistedDiracFull_def, liftSection_finsetSum, map_sum]
  have hterm : ∀ a : Fin (2 * m),
      pr (liftSection (mapSectionCLM (cliffMat m a)
          (twistedSpinCov g e he (e a) (he a) (mapSectionCLM ι s))) v) =
        (∑ b : Fin (2 * m), (e a (ofPi (2 * m) v) b : ℝ) •
            (pr.comp ((cliffMat m a).comp ι)) (thetaCovDerivLift (constVecField (2 * m) b) s v)) +
          pr (cliffMat m a (cliffMatSpinEnd m
            (fun p q ↦ frameConnForm g e p q (e a) (ofPi (2 * m) v)) (ι (liftSection s v)))) := by
    intro a
    rw [liftSection_mapSectionCLM, liftSection_twistedSpinCov g e he, map_add, map_add,
      liftSection_mapSectionCLM]
    congr 1
    rw [← liftSection_thetaCovDeriv (e a) (he a), thetaCovDeriv_mapSectionCLM,
      liftSection_mapSectionCLM, liftSection_thetaCovDeriv, thetaCovDerivLift_eq_sum_constVec,
      map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      ContinuousLinearMap.map_smul_of_tower]; rfl
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1; simp [map_sum]

/-- Coordinate expansion of `twistedDiracPos`. -/
theorem twistedDiracPos_lift_eq
    (ψ : Cₛ^∞⟮torusModel (2 * m); SpinPosFiber m, ThetaFiber m (ParityPos m)⟯)
    (v : Fin (2 * m) → ℝ) :
    liftSection (twistedDiracPos g e he ψ) v =
      (∑ b : Fin (2 * m), ∑ a : Fin (2 * m), (e a (ofPi (2 * m) v) b : ℝ) •
        cliffPosMat m a (thetaCovDerivLift (constVecField (2 * m) b) ψ v)) +
      twistedDiracPosZeroOrder g e (ofPi (2 * m) v) (liftSection ψ v) := by
  unfold twistedDiracPos twistedDiracPosZeroOrder
  simpa only [cliffPosMat_def] using
    twistedDiracChiral_lift_eq g e he (ofPos m) (toNeg m) ψ v

/-- Coordinate expansion of `twistedDiracNeg`. -/
theorem twistedDiracNeg_lift_eq
    (φ : Cₛ^∞⟮torusModel (2 * m); SpinNegFiber m, ThetaFiber m (ParityNeg m)⟯)
    (v : Fin (2 * m) → ℝ) :
    liftSection (twistedDiracNeg g e he φ) v =
      (∑ b : Fin (2 * m), ∑ a : Fin (2 * m), (e a (ofPi (2 * m) v) b : ℝ) •
        cliffNegMat m a (thetaCovDerivLift (constVecField (2 * m) b) φ v)) +
      twistedDiracNegZeroOrder g e (ofPi (2 * m) v) (liftSection φ v) := by
  unfold twistedDiracNeg twistedDiracNegZeroOrder
  simpa only [cliffNegMat_def] using
    twistedDiracChiral_lift_eq g e he (ofNeg m) (toPos m) φ v

end SmoothFrame

end SpinConnection

end PaperLib.TorusDirac

end
