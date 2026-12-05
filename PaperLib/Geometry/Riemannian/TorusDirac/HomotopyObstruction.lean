/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.TorusDirac.Lichnerowicz
public import PaperLib.Geometry.Riemannian.TorusDirac.SobolevH1
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Fredholm Homotopy and Gromov--Lawson PSC Obstruction on Even-Half-Dimensional Tori

This module realizes `PaperLib.TorusDirac.twistedDiracPos` for an arbitrary smooth Riemannian
metric `g` and smooth orthonormal frame `e` on `UnitAddTorus (Fin (2 * m))` as a bounded linear
operator `PaperLib.TorusDirac.twistedDiracPosH1` from
`PaperLib.TorusDirac.H1Space m (ParityPos m)` to `PaperLib.TorusDirac.L2Cube m (ParityNeg m)`,
proves upper semi-Fredholmness via the Gårding bound and Peetre's criterion, connects it along a
norm-continuous path of upper semi-Fredholm operators to `PaperLib.TorusDirac.flatDiracPosH1 m`
via straight-line interpolation of lower-triangular positive-diagonal frames, deduces
Fredholmness with index `1` (hence a nontrivial kernel) whenever `Even m`, and combines this with
`k`-fold covering pullbacks and the twisted Lichnerowicz--Weitzenböck lower bound to prove that no
smooth Riemannian metric on `UnitAddTorus (Fin (2 * m))` with `Even m` admits positive scalar
curvature.

## Main definitions and results

* `PaperLib.TorusDirac.continuous_frameCliffEnd`, `PaperLib.TorusDirac.twistedDiracPosH1`:
  bounded extension of `PaperLib.TorusDirac.twistedDiracPos` to
  `PaperLib.TorusDirac.H1Space m (ParityPos m)`.
* `PaperLib.TorusDirac.twistedDiracPosH1_h1BasisVec`,
  `PaperLib.TorusDirac.exists_section_of_mem_span_h1BasisVec`: agreement on Zak--Hermite basis
  vectors and finite-span smooth representation.
* `PaperLib.TorusDirac.isUpperSemiFredholm_twistedDiracPosH1`: upper semi-Fredholmness from
  Gårding + Peetre.
* `PaperLib.TorusDirac.frameHomotopy`, `PaperLib.TorusDirac.metricHomotopy`,
  `PaperLib.TorusDirac.continuous_twistedDiracPosH1_homotopy`: clamped straight-line homotopy and
  operator-norm continuity.
* `PaperLib.TorusDirac.isFredholm_and_index_eq_one_twistedDiracPosH1`,
  `PaperLib.TorusDirac.exists_nonzero_ker_twistedDiracPosH1`: Fredholm index `1` and nonzero
  kernel.
* `PaperLib.TorusDirac.coverMap`,
  `PaperLib.TorusDirac.not_hasPositiveScalarCurvature_of_even_half`: `k`-fold covering pullback
  and the Gromov--Lawson PSC obstruction in dimension `4k`.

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

private local instance instIsFiniteMeasureUnitCubeHomotopy (n : ℕ) :
    IsFiniteMeasure (volume.restrict (unitCube n)) :=
  isFiniteMeasure_unitCube n

/-! ### Section 1: Continuity and smoothness helpers on `UnitAddTorus` -/

private theorem continuous_of_continuous_comp_ofPi {n : ℕ} {E : Type*} [TopologicalSpace E]
    {f : UnitAddTorus (Fin n) → E} (hf : Continuous (f ∘ ofPi n)) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨v₀, hv₀⟩ := surjective_ofPi n x₀
  have hx₀ : x₀ ∈ ofPi n '' Metric.ball v₀ (1 / 4) :=
    ⟨v₀, Metric.mem_ball_self (by norm_num), hv₀⟩
  refine (hf.continuousAt.comp ((contMDiffOn_localLift v₀).continuousOn.continuousAt
    ((isOpen_ofPi_ball n v₀).mem_nhds hx₀))).congr ?_
  filter_upwards [(isOpen_ofPi_ball n v₀).mem_nhds hx₀] with x hx
  dsimp only [Function.comp_apply]; rw [ofPi_localLift v₀ hx]

private theorem continuous_frame_coord {m : ℕ} (e : TorusFrame (2 * m))
    (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a)))
    (a b : Fin (2 * m)) :
    Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦ (e a x b : ℝ)) :=
  (continuous_apply b).comp
    (continuous_of_continuous_comp_ofPi (contDiff_liftVecField (e a) (he a)).continuous)

private theorem continuous_sum_finset_homotopy {X M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {ι : Type*} (S : Finset ι)
    (f : ι → X → M) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  induction S using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons i S hi ih =>
    refine ((hf i (Finset.mem_cons_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))).congr fun x ↦ ?_
    rw [Pi.add_apply, Finset.sum_cons]

private theorem contMDiff_linearComb_vecField {n : ℕ} (r₁ r₂ : ℝ) (X Y : TorusVecField n)
    (hX : ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% X))
    (hY : ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% Y)) :
    ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (fun x ↦ r₁ • X x + r₂ • Y x)) := by
  intro x₀
  set triv := trivializationAt (Fin n → ℝ) (TangentSpace (torusModel n)) x₀
  have hmem : x₀ ∈ triv.baseSet := mem_baseSet_trivializationAt _ _ x₀
  rw [triv.contMDiffAt_section_iff hmem]
  have hX' := (triv.contMDiffAt_section_iff hmem).mp (hX x₀)
  have hY' := (triv.contMDiffAt_section_iff hmem).mp (hY x₀)
  have hcomb := ((contMDiffAt_const (I' := 𝓘(ℝ)) (c := r₁)).smul hX').add
    ((contMDiffAt_const (I' := 𝓘(ℝ)) (c := r₂)).smul hY')
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [triv.open_baseSet.mem_nhds hmem] with x hx
  have hlin := triv.linear ℝ hx
  change (triv ⟨x, r₁ • X x + r₂ • Y x⟩).2 = r₁ • (triv ⟨x, X x⟩).2 + r₂ • (triv ⟨x, Y x⟩).2
  rw [hlin.map_add, hlin.map_smul, hlin.map_smul]

private theorem eventually_forall_norm_sub_lt {m : ℕ} {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] (A : X → UnitAddTorus (Fin (2 * m)) → E)
    (hA : Continuous fun p : X × UnitAddTorus (Fin (2 * m)) ↦ A p.1 p.2) (t₀ : X) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in 𝓝 t₀, ∀ x : UnitAddTorus (Fin (2 * m)), ‖A t x - A t₀ x‖ < ε := by
  have hW_open : IsOpen {p : X × UnitAddTorus (Fin (2 * m)) | ‖A p.1 p.2 - A t₀ p.2‖ < ε} :=
    isOpen_lt ((hA.sub (hA.comp (continuous_const.prodMk continuous_snd))).norm) continuous_const
  have hsub : ({t₀} : Set X) ×ˢ (Set.univ : Set (UnitAddTorus (Fin (2 * m)))) ⊆
      {p : X × UnitAddTorus (Fin (2 * m)) | ‖A p.1 p.2 - A t₀ p.2‖ < ε} := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    simp only [Set.mem_singleton_iff] at ht; subst ht
    change ‖A t x - A t x‖ < ε; rw [sub_self, norm_zero]; exact hε
  obtain ⟨U, V, hU_open, _, ht₀U, hV_univ, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW_open hsub
  filter_upwards [hU_open.mem_nhds (ht₀U rfl)] with t ht x
  exact hUV (Set.mk_mem_prod ht (hV_univ (Set.mem_univ x)))

private theorem continuous_l2MulContEnd_family {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    {X : Type*} [TopologicalSpace X]
    (A : X → UnitAddTorus (Fin (2 * m)) → (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β))
    (hA : Continuous fun p : X × UnitAddTorus (Fin (2 * m)) ↦ A p.1 p.2) :
    Continuous fun t : X ↦
      l2MulContEnd (A t) (hA.comp (continuous_const.prodMk continuous_id)) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_forall_norm_sub_lt A hA t₀ (half_pos hε)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), l2MulContEnd_sub]
  exact lt_of_le_of_lt (norm_l2MulContEnd_le_of_bound _ _ (half_pos hε).le fun x ↦ (ht x).le)
    (half_lt_self hε)

/-! ### Section 2: Bounded twisted chiral Dirac operator on `H1Space` and upper semi-Fredholmness -/

/-- Continuity of the coordinate-wise Clifford endomorphism `x ↦ ∑_a e_a(x)_b c_a^+` associated
with a smooth frame `e`. -/
theorem continuous_frameCliffEnd {m : ℕ} (e : TorusFrame (2 * m))
    (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a)))
    (b : Fin (2 * m)) :
    Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦
      ∑ a : Fin (2 * m), (e a x b : ℝ) • cliffPosMat m a) :=
  continuous_sum_finset_homotopy Finset.univ _ fun a _ ↦
    (continuous_frame_coord e he a b).smul continuous_const

/-- Bounded extension of `twistedDiracPos` from `H1Space m (ParityPos m)` to
`L2Cube m (ParityNeg m)`. -/
def twistedDiracPosH1 {m : ℕ} (g : TorusMetric (2 * m)) (e : TorusFrame (2 * m))
    (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a))) :
    H1Space m (ParityPos m) →L[ℂ] L2Cube m (ParityNeg m) :=
  (∑ b : Fin (2 * m),
    (l2MulContEnd (fun x ↦ ∑ a : Fin (2 * m), (e a x b : ℝ) • cliffPosMat m a)
      (continuous_frameCliffEnd e he b)).comp (covDerivH1 m (ParityPos m) b)) +
  (l2MulContEnd (twistedDiracPosZeroOrder g e)
    (continuous_twistedDiracPosZeroOrder g e he)).comp (h1ToL2 m (ParityPos m))

theorem twistedDiracPosH1_def {m : ℕ} (g : TorusMetric (2 * m)) (e : TorusFrame (2 * m))
    (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a))) :
    twistedDiracPosH1 g e he =
      (∑ b : Fin (2 * m),
        (l2MulContEnd (fun x ↦ ∑ a : Fin (2 * m), (e a x b : ℝ) • cliffPosMat m a)
          (continuous_frameCliffEnd e he b)).comp (covDerivH1 m (ParityPos m) b)) +
      (l2MulContEnd (twistedDiracPosZeroOrder g e)
        (continuous_twistedDiracPosZeroOrder g e he)).comp (h1ToL2 m (ParityPos m)) :=
  (rfl)

private theorem twistedDiracPosH1_eq_sectionToL2 {m : ℕ} (g : TorusMetric (2 * m))
    (e : TorusFrame (2 * m))
    (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a)))
    {u : H1Space m (ParityPos m)}
    {ψ : Cₛ^∞⟮torusModel (2 * m); SpinPosFiber m, ThetaFiber m (ParityPos m)⟯}
    (hu₀ : h1ToL2 m (ParityPos m) u = sectionToL2 m ψ)
    (hu₁ : ∀ b : Fin (2 * m), covDerivH1 m (ParityPos m) b u =
      sectionToL2 m (thetaCovDeriv (constVecField (2 * m) b)
        (contMDiff_constVecField (2 * m) b) ψ)) :
    twistedDiracPosH1 g e he u = sectionToL2 m (twistedDiracPos g e he ψ) := by
  rw [twistedDiracPosH1_def, add_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Lp.ext ?_
  let F (b : Fin (2 * m)) (x : UnitAddTorus (Fin (2 * m))) : SpinPosFiber m →L[ℂ] SpinNegFiber m :=
    ∑ a : Fin (2 * m), (e a x b : ℝ) • cliffPosMat m a
  let T (b : Fin (2 * m)) : H1Space m (ParityPos m) →L[ℂ] L2Cube m (ParityNeg m) :=
    (l2MulContEnd (F b) (continuous_frameCliffEnd e he b)).comp (covDerivH1 m (ParityPos m) b)
  have hsum_ae : ∀ (S : Finset (Fin (2 * m))),
      ((∑ b ∈ S, T b u : L2Cube m (ParityNeg m)) : (Fin (2 * m) → ℝ) → SpinNegFiber m) =ᵐ[
          volume.restrict (unitCube (2 * m))]
        fun v ↦ ∑ b ∈ S, ∑ a : Fin (2 * m), (e a (ofPi (2 * m) v) b : ℝ) •
          cliffPosMat m a (thetaCovDerivLift (constVecField (2 * m) b) ψ v) := by
    intro S; induction S using Finset.cons_induction with
    | empty =>
      filter_upwards [Lp.coeFn_zero (SpinNegFiber m) 2 (volume.restrict (unitCube (2 * m)))] with
        v hv
      simpa using hv
    | cons b S hb ih =>
      rw [Finset.sum_cons]
      have hb_ae := l2MulContEnd_sectionToL2_ae (F b) (continuous_frameCliffEnd e he b)
        (thetaCovDeriv (constVecField (2 * m) b) (contMDiff_constVecField (2 * m) b) ψ)
      filter_upwards [Lp.coeFn_add (T b u) (∑ b' ∈ S, T b' u), hb_ae, ih] with v hadd h1 h2
      rw [hadd, Pi.add_apply, h2]
      change (l2MulContEnd (F b) (continuous_frameCliffEnd e he b)
          (covDerivH1 m (ParityPos m) b u) : (Fin (2 * m) → ℝ) → SpinNegFiber m) v + _ = _
      rw [hu₁ b, h1, Finset.sum_cons]
      congr 1
      simp only [F, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        liftSection_thetaCovDeriv]
  have hzero_ae := l2MulContEnd_sectionToL2_ae (twistedDiracPosZeroOrder g e)
    (continuous_twistedDiracPosZeroOrder g e he) ψ
  filter_upwards [Lp.coeFn_add (∑ b : Fin (2 * m), T b u)
      (((l2MulContEnd (twistedDiracPosZeroOrder g e)
        (continuous_twistedDiracPosZeroOrder g e he)).comp (h1ToL2 m (ParityPos m))) u),
    hsum_ae Finset.univ, hzero_ae, sectionToL2_ae m (twistedDiracPos g e he ψ)] with
    v hadd h1 h2 h3
  rw [hadd, Pi.add_apply, h1, ContinuousLinearMap.comp_apply, hu₀, h2, h3, twistedDiracPos_lift_eq]

/-- On every Zak--Hermite basis vector, `twistedDiracPosH1` agrees with `twistedDiracPos`. -/
@[simp] theorem twistedDiracPosH1_h1BasisVec {m : ℕ} (g : TorusMetric (2 * m))
    (e : TorusFrame (2 * m))
    (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a)))
    (α : Fin m → ℕ) (ε : ParityPos m) :
    twistedDiracPosH1 g e he (h1BasisVec m (ParityPos m) α ε) =
      sectionToL2 m (twistedDiracPos g e he (zakHermiteSection m α ε)) :=
  twistedDiracPosH1_eq_sectionToL2 g e he (h1ToL2_h1BasisVec m (ParityPos m) α ε)
    fun b ↦ covDerivH1_h1BasisVec m (ParityPos m) b α ε

private theorem thetaCovDeriv_zero {m : ℕ} {α : Type*} [Fintype α]
    (X : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X)) :
    thetaCovDeriv X hX (0 : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) = 0 := by
  refine liftSection_injective (funext fun v ↦ ?_)
  rw [liftSection_thetaCovDeriv, thetaCovDerivLift_apply, liftSection_zero]
  change fderiv ℝ (fun _ : Fin (2 * m) → ℝ ↦ (0 : EuclideanSpace ℂ α)) v (X (ofPi (2 * m) v)) +
      thetaConnForm m v (X (ofPi (2 * m) v)) • (0 : EuclideanSpace ℂ α) = 0
  rw [fderiv_const_apply, smul_zero, add_zero]; rfl

/-- Every finite linear combination of Zak--Hermite basis vectors in `H1Space m (ParityPos m)` is
represented simultaneously on `h1ToL2`, `covDerivH1`, and `twistedDiracPosH1` by a smooth section
of `S^+ ⊗ E`. -/
theorem exists_section_of_mem_span_h1BasisVec {m : ℕ} (g : TorusMetric (2 * m))
    (e : TorusFrame (2 * m))
    (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a)))
    {u : H1Space m (ParityPos m)}
    (hu : u ∈ Submodule.span ℂ (Set.range fun p : (Fin m → ℕ) × ParityPos m ↦
      h1BasisVec m (ParityPos m) p.1 p.2)) :
    ∃ ψ : Cₛ^∞⟮torusModel (2 * m); SpinPosFiber m, ThetaFiber m (ParityPos m)⟯,
      h1ToL2 m (ParityPos m) u = sectionToL2 m ψ ∧
      (∀ b : Fin (2 * m), covDerivH1 m (ParityPos m) b u =
        sectionToL2 m (thetaCovDeriv (constVecField (2 * m) b)
          (contMDiff_constVecField (2 * m) b) ψ)) ∧
      twistedDiracPosH1 g e he u = sectionToL2 m (twistedDiracPos g e he ψ) := by
  suffices h : ∃ ψ : Cₛ^∞⟮torusModel (2 * m); SpinPosFiber m, ThetaFiber m (ParityPos m)⟯,
      h1ToL2 m (ParityPos m) u = sectionToL2 m ψ ∧
      ∀ b : Fin (2 * m), covDerivH1 m (ParityPos m) b u =
        sectionToL2 m (thetaCovDeriv (constVecField (2 * m) b)
          (contMDiff_constVecField (2 * m) b) ψ) by
    rcases h with ⟨ψ, h0, h1⟩
    exact ⟨ψ, h0, h1, twistedDiracPosH1_eq_sectionToL2 g e he h0 h1⟩
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨α, ε⟩, rfl⟩
    exact ⟨zakHermiteSection m α ε, h1ToL2_h1BasisVec m (ParityPos m) α ε,
      fun b ↦ covDerivH1_h1BasisVec m (ParityPos m) b α ε⟩
  | zero => exact ⟨0, by simp, fun b ↦ by rw [map_zero, thetaCovDeriv_zero, sectionToL2_zero]⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨ψ₁, hx0, hx1⟩; rcases ihy with ⟨ψ₂, hy0, hy1⟩
    exact ⟨ψ₁ + ψ₂, by rw [map_add, hx0, hy0, sectionToL2_add],
      fun b ↦ by rw [map_add, hx1 b, hy1 b, thetaCovDeriv_add, sectionToL2_add]⟩
  | smul c x _ ihx =>
    rcases ihx with ⟨ψ, hx0, hx1⟩
    exact ⟨mapSectionCLM (c • ContinuousLinearMap.id ℂ (SpinPosFiber m)) ψ,
      by rw [map_smul, hx0, sectionToL2_mapSectionCLM_smul],
      fun b ↦ by rw [map_smul, hx1 b, thetaCovDeriv_mapSectionCLM, sectionToL2_mapSectionCLM_smul]⟩

/-- For every smooth Riemannian metric `g` and smooth `g`-orthonormal frame `e` on
`UnitAddTorus (Fin (2 * m))`, `twistedDiracPosH1 g e he` is upper semi-Fredholm. -/
theorem isUpperSemiFredholm_twistedDiracPosH1 {m : ℕ} (g : TorusMetric (2 * m))
    (e : TorusFrame (2 * m))
    (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a)))
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0) :
    (twistedDiracPosH1 g e he).IsUpperSemiFredholm := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hgarding⟩ := exists_garding_bound_twistedDiracPos g e he he_on
  let K : H1Space m (ParityPos m) →L[ℂ] L2Cube m (ParityPos m) :=
    ((Real.sqrt (C₂ + 1) : ℝ) : ℂ) • h1ToL2 m (ParityPos m)
  have hK : IsCompactOperator K := by
    change IsCompactOperator
      (((Real.sqrt (C₂ + 1) : ℝ) : ℂ) • (h1ToL2 m (ParityPos m) : _ → _))
    exact (isCompactOperator_h1ToL2 m (ParityPos m)).smul ((Real.sqrt (C₂ + 1) : ℝ) : ℂ)
  refine (twistedDiracPosH1 g e he).isUpperSemiFredholm_of_compact_estimate_dense hK
    (dense_span_h1BasisVec m (ParityPos m)) (C := Real.sqrt C₁) fun u hu ↦ ?_
  obtain ⟨ψ, h0, h1, hD⟩ := exists_section_of_mem_span_h1BasisVec g e he hu
  have hsq : ‖u‖ ^ 2 ≤ C₁ * ‖twistedDiracPosH1 g e he u‖ ^ 2 +
      (C₂ + 1) * ‖h1ToL2 m (ParityPos m) u‖ ^ 2 := by
    have hcoer := norm_sq_le_h1ToL2_add_sum_covDerivH1 m (ParityPos m) u
    have hg := hgarding ψ
    simp_rw [← h1] at hg; rw [← hD, ← h0] at hg; linarith
  have hKnorm : ‖K u‖ = Real.sqrt (C₂ + 1) * ‖h1ToL2 m (ParityPos m) u‖ := by
    change ‖((Real.sqrt (C₂ + 1) : ℝ) : ℂ) • h1ToL2 m (ParityPos m) u‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  rw [← sq, ← sq, hKnorm]
  have h1sq : (Real.sqrt C₁ * ‖twistedDiracPosH1 g e he u‖) ^ 2 =
      C₁ * ‖twistedDiracPosH1 g e he u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hC₁.le]
  have h2sq : (Real.sqrt (C₂ + 1) * ‖h1ToL2 m (ParityPos m) u‖) ^ 2 =
      (C₂ + 1) * ‖h1ToL2 m (ParityPos m) u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hcross : 0 ≤ 2 * (Real.sqrt C₁ * ‖twistedDiracPosH1 g e he u‖) *
      (Real.sqrt (C₂ + 1) * ‖h1ToL2 m (ParityPos m) u‖) := by positivity
  nlinarith

/-! ### Section 3: Straight-line frame homotopy and Koszul norm continuity -/

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _

private theorem clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le (by norm_num) (min_le_left _ _)

private theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Clamped straight-line homotopy `e_t = (1 - s(t)) e₀ + s(t) e₁` (with `s(t) = max 0 (min 1 t)`)
between `constVecField n` and `gramSchmidtFrame g`. -/
def frameHomotopy {n : ℕ} (g : TorusMetric n) (t : ℝ) : TorusFrame n :=
  fun a x ↦ (1 - max 0 (min 1 t)) • constVecField n a x + max 0 (min 1 t) • gramSchmidtFrame g a x

theorem frameHomotopy_def {n : ℕ} (g : TorusMetric n) (t : ℝ) :
    frameHomotopy g t = fun a x ↦
      (1 - max 0 (min 1 t)) • constVecField n a x + max 0 (min 1 t) • gramSchmidtFrame g a x :=
  (rfl)

theorem frameHomotopy_apply {n : ℕ} (g : TorusMetric n) (t : ℝ) (a : Fin n)
    (x : UnitAddTorus (Fin n)) :
    frameHomotopy g t a x =
      (1 - max 0 (min 1 t)) • constVecField n a x + max 0 (min 1 t) • gramSchmidtFrame g a x :=
  (rfl)

theorem frameHomotopy_zero {n : ℕ} (g : TorusMetric n) :
    frameHomotopy g 0 = constVecField n := by
  funext a x
  rw [frameHomotopy_apply]
  simp only [min_eq_right zero_le_one, max_self, sub_zero, one_smul, zero_smul, add_zero]

theorem frameHomotopy_one {n : ℕ} (g : TorusMetric n) :
    frameHomotopy g 1 = gramSchmidtFrame g := by
  funext a x
  rw [frameHomotopy_apply]
  simp only [min_self, max_eq_right zero_le_one, sub_self, zero_smul, one_smul, zero_add]

theorem contMDiff_frameHomotopy {n : ℕ} (g : TorusMetric n) (t : ℝ) (a : Fin n) :
    ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (frameHomotopy g t a)) :=
  contMDiff_linearComb_vecField (1 - max 0 (min 1 t)) (max 0 (min 1 t)) (constVecField n a)
    (gramSchmidtFrame g a) (contMDiff_constVecField n a) (contMDiff_gramSchmidtFrame g a)

private theorem frameHomotopy_coord {n : ℕ} (g : TorusMetric n) (t : ℝ)
    (a b : Fin n) (x : UnitAddTorus (Fin n)) :
    (frameHomotopy g t a x : Fin n → ℝ) b =
      (1 - clamp01 t) * (Pi.single a (1 : ℝ) : Fin n → ℝ) b +
        clamp01 t * (gramSchmidtFrame g a x : Fin n → ℝ) b := by
  rw [frameHomotopy_apply, constVecField_apply]; rfl

theorem frameHomotopy_lowerTriangular {n : ℕ} (g : TorusMetric n) (t : ℝ)
    (x : UnitAddTorus (Fin n)) (a b : Fin n) (hab : a < b) :
    frameHomotopy g t a x b = 0 := by
  rw [frameHomotopy_coord, Pi.single_eq_of_ne (ne_of_gt hab),
    gramSchmidtFrame_lowerTriangular g x a b hab]
  ring

theorem frameHomotopy_diag_pos {n : ℕ} (g : TorusMetric n) (t : ℝ)
    (x : UnitAddTorus (Fin n)) (a : Fin n) :
    0 < frameHomotopy g t a x a := by
  rw [frameHomotopy_coord, Pi.single_eq_same, mul_one]
  have hs0 : 0 ≤ clamp01 t := clamp01_nonneg t
  have hs1 : clamp01 t ≤ 1 := clamp01_le_one t
  have hdiag : 0 < gramSchmidtFrame g a x a := gramSchmidtFrame_diag_pos g x a
  by_cases h : clamp01 t = 0
  · rw [h]; norm_num
  · have hpos : 0 < clamp01 t := lt_of_le_of_ne hs0 (Ne.symm h); nlinarith

/-- Riemannian metric homotopy `g_t` on `UnitAddTorus (Fin n)` for which `frameHomotopy g t` is
globally orthonormal for every `t : ℝ`. -/
def metricHomotopy {n : ℕ} (g : TorusMetric n) (t : ℝ) : TorusMetric n :=
  metricOfLowerTriFrame (frameHomotopy g t) (contMDiff_frameHomotopy g t)
    (frameHomotopy_diag_pos g t)

theorem metricHomotopy_orthonormal {n : ℕ} (g : TorusMetric n) (t : ℝ)
    (x : UnitAddTorus (Fin n)) (a b : Fin n) :
    (metricHomotopy g t).inner x (frameHomotopy g t a x) (frameHomotopy g t b x) =
      if a = b then 1 else 0 :=
  metricOfLowerTriFrame_orthonormal (frameHomotopy g t) (contMDiff_frameHomotopy g t)
    (frameHomotopy_lowerTriangular g t) (frameHomotopy_diag_pos g t) x a b

private theorem frameConnForm_koszul_orthonormal {m : ℕ} (g : TorusMetric (2 * m))
    (e : TorusFrame (2 * m))
    (he : ∀ a, ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (e a)))
    (he_on : ∀ x a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (p q a : Fin (2 * m)) (x : UnitAddTorus (Fin (2 * m))) :
    frameConnForm g e p q (e a) x =
      (-g.inner x (e p x) (VectorField.mlieBracket (torusModel (2 * m)) (e a) (e q) x)
       - g.inner x (e q x) (VectorField.mlieBracket (torusModel (2 * m)) (e p) (e a) x)
       + g.inner x (e a x) (VectorField.mlieBracket (torusModel (2 * m)) (e q) (e p) x)) / 2 := by
  let : RiemannianBundle (fun y : UnitAddTorus (Fin (2 * m)) ↦
      TangentSpace (torusModel (2 * m)) y) := ⟨g.toRiemannianMetric⟩
  have hkos := CovariantDerivative.leviCivitaConnection_apply_inner
    (I := torusModel (2 * m)) (M := UnitAddTorus (Fin (2 * m)))
    ((he a).mdifferentiable (by simp) x)
    ((he p).mdifferentiable (by simp) x)
    ((he q).mdifferentiable (by simp) x)
  have hconst : ∀ i j : Fin (2 * m),
      (fun y : UnitAddTorus (Fin (2 * m)) ↦ inner ℝ (e i y) (e j y)) =
        fun _ ↦ if i = j then (1 : ℝ) else 0 := fun i j ↦ funext fun y ↦ he_on y i j
  rw [frameConnForm_def, leviCivitaOfMetric_def]
  change inner ℝ (CovariantDerivative.leviCivitaConnection (torusModel (2 * m))
      (UnitAddTorus (Fin (2 * m))) (e p) x (e a x)) (e q x) = _
  rw [hkos]
  have hd : ∀ i j k : Fin (2 * m),
      mvfderiv (torusModel (2 * m)) (fun y ↦ inner ℝ (e i y) (e j y)) x (e k x) = 0 := by
    intro i j k; rw [hconst i j, mvfderiv_const]; rfl
  change (mvfderiv (torusModel (2 * m)) (fun y ↦ inner ℝ (e p y) (e q y)) x (e a x) +
      mvfderiv (torusModel (2 * m)) (fun y ↦ inner ℝ (e q y) (e a y)) x (e p x) -
      mvfderiv (torusModel (2 * m)) (fun y ↦ inner ℝ (e a y) (e p y)) x (e q x) -
      g.inner x (e p x) (VectorField.mlieBracket (torusModel (2 * m)) (e a) (e q) x) -
      g.inner x (e q x) (VectorField.mlieBracket (torusModel (2 * m)) (e p) (e a) x) +
      g.inner x (e a x) (VectorField.mlieBracket (torusModel (2 * m)) (e q) (e p) x)) / 2 = _
  rw [hd p q a, hd q a p, hd a p q]; ring

private theorem invLowerTri_rec {n : ℕ} (X : TorusFrame n)
    (hX_tri : ∀ x a b, a < b → X a x b = 0) (hX_pos : ∀ x a, 0 < X a x a)
    (x : UnitAddTorus (Fin n)) (a c : Fin n) :
    invLowerTri X x a c =
      (X c x c)⁻¹ * ((if a = c then (1 : ℝ) else 0) -
        ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < c), invLowerTri X x a b * X c x b) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin n ↦ b ≤ c)
    (fun b ↦ invLowerTri X x a b * X c x b)).trans (invLowerTri_mul_frame X hX_tri hX_pos x a c)
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun b : Fin n ↦ ¬ b ≤ c)) fun b hb ↦ by
      rw [hX_tri x c b (lt_of_not_ge (Finset.mem_filter.mp hb).2), mul_zero], add_zero] at hsplit
  have herase_sum := (Finset.add_sum_erase (s := Finset.univ.filter (fun b : Fin n ↦ b ≤ c))
    (f := fun b ↦ invLowerTri X x a b * X c x b)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ c, le_rfl⟩)).trans hsplit
  have herase : (Finset.univ.filter (fun b : Fin n ↦ b ≤ c)).erase c =
      Finset.univ.filter (fun b : Fin n ↦ b < c) := by ext b; simp [lt_iff_le_and_ne, and_comm]
  rw [herase] at herase_sum
  have hsub : invLowerTri X x a c * X c x c = (if a = c then (1 : ℝ) else 0) -
      ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < c), invLowerTri X x a b * X c x b := by
    linarith
  rw [← hsub, mul_comm (invLowerTri X x a c), ← mul_assoc, inv_mul_cancel₀ (hX_pos x c).ne',
    one_mul]

private theorem continuous_frameHomotopy_coord {m : ℕ} (g : TorusMetric (2 * m))
    (a b : Fin (2 * m)) :
    Continuous (fun p : ℝ × UnitAddTorus (Fin (2 * m)) ↦ frameHomotopy g p.1 a p.2 b) := by
  rw [show (fun p : ℝ × UnitAddTorus (Fin (2 * m)) ↦ frameHomotopy g p.1 a p.2 b) = _ from
    funext fun p ↦ frameHomotopy_coord g p.1 a b p.2]
  exact ((continuous_const.sub (continuous_clamp01.comp continuous_fst)).mul continuous_const).add
    ((continuous_clamp01.comp continuous_fst).mul
      ((continuous_frame_coord (gramSchmidtFrame g) (contMDiff_gramSchmidtFrame g) a b).comp
        continuous_snd))

private theorem continuous_invLowerTri_homotopy {m : ℕ} (g : TorusMetric (2 * m))
    (a c : Fin (2 * m)) :
    Continuous (fun p : ℝ × UnitAddTorus (Fin (2 * m)) ↦
      invLowerTri (frameHomotopy g p.1) p.2 a c) := by
  suffices h : ∀ (k : ℕ) (hk : k < 2 * m),
      Continuous (fun p : ℝ × UnitAddTorus (Fin (2 * m)) ↦
        invLowerTri (frameHomotopy g p.1) p.2 a ⟨k, hk⟩) from h c.1 c.2
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; let ck : Fin (2 * m) := ⟨k, hk⟩
    rw [show (fun p : ℝ × UnitAddTorus (Fin (2 * m)) ↦
        invLowerTri (frameHomotopy g p.1) p.2 a ck) = _ from
      funext fun p ↦ invLowerTri_rec (frameHomotopy g p.1) (frameHomotopy_lowerTriangular g p.1)
        (frameHomotopy_diag_pos g p.1) p.2 a ck]
    have hinv := (continuous_frameHomotopy_coord g ck ck).inv₀ fun p ↦
      (frameHomotopy_diag_pos g p.1 p.2 ck).ne'
    have hsum := continuous_sum_finset_homotopy
      (Finset.univ.filter (fun b : Fin (2 * m) ↦ b < ck))
      (fun b (p : ℝ × UnitAddTorus (Fin (2 * m))) ↦
        invLowerTri (frameHomotopy g p.1) p.2 a b * frameHomotopy g p.1 ck p.2 b)
      fun b hb ↦ (ih b.1 (Finset.mem_filter.mp hb).2 b.2).mul
        (continuous_frameHomotopy_coord g ck b)
    exact hinv.mul (continuous_const.sub hsum)

private theorem metricHomotopy_inner_frame_left {n : ℕ} (g : TorusMetric n) (t : ℝ)
    (x : UnitAddTorus (Fin n)) (a : Fin n) (w : TangentSpace (torusModel n) x) :
    (metricHomotopy g t).inner x (frameHomotopy g t a x) w =
      ∑ b : Fin n, invLowerTri (frameHomotopy g t) x a b * w b := by
  rw [metricHomotopy, metricOfLowerTriFrame_inner]
  simp_rw [invLowerTri_mul_frame (frameHomotopy g t) (frameHomotopy_lowerTriangular g t)
    (frameHomotopy_diag_pos g t) x _ a]
  rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [hca])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp

private theorem mlieBracket_constVecField {m : ℕ} (a b : Fin (2 * m))
    (x : UnitAddTorus (Fin (2 * m))) :
    (VectorField.mlieBracket (torusModel (2 * m))
      (constVecField (2 * m) a) (constVecField (2 * m) b) x : Fin (2 * m) → ℝ) = 0 := by
  obtain ⟨v, rfl⟩ := surjective_ofPi (2 * m) x
  rw [mlieBracket_ofPi _ _ (contMDiff_constVecField (2 * m) a)
    (contMDiff_constVecField (2 * m) b)]
  simp only [constVecField_apply, fderiv_const_apply]
  exact sub_self _

private theorem continuous_mlieBracket_torus {m : ℕ} (X Y : TorusVecField (2 * m))
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (hY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% Y)) :
    Continuous (fun x : UnitAddTorus (Fin (2 * m)) ↦
      (VectorField.mlieBracket (torusModel (2 * m)) X Y x : Fin (2 * m) → ℝ)) := by
  refine continuous_of_continuous_comp_ofPi ?_
  have hfun : (fun x ↦ (VectorField.mlieBracket (torusModel (2 * m)) X Y x : Fin (2 * m) → ℝ)) ∘
      ofPi (2 * m) = fun v ↦
        fderiv ℝ (fun u ↦ (Y (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v (X (ofPi (2 * m) v)) -
          fderiv ℝ (fun u ↦ (X (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v (Y (ofPi (2 * m) v)) :=
    funext fun v ↦ mlieBracket_ofPi X Y hX hY v
  rw [hfun]
  have hXc := contDiff_liftVecField X hX
  have hYc := contDiff_liftVecField Y hY
  exact ((hYc.continuous_fderiv (by simp)).clm_apply hXc.continuous).sub
    ((hXc.continuous_fderiv (by simp)).clm_apply hYc.continuous)

private theorem mlieBracket_frameHomotopy {m : ℕ} (g : TorusMetric (2 * m)) (t : ℝ)
    (a b : Fin (2 * m)) (x : UnitAddTorus (Fin (2 * m))) :
    (VectorField.mlieBracket (torusModel (2 * m))
        (frameHomotopy g t a) (frameHomotopy g t b) x : Fin (2 * m) → ℝ) =
      (clamp01 t * (1 - clamp01 t)) •
        ((VectorField.mlieBracket (torusModel (2 * m))
          (constVecField (2 * m) a) (gramSchmidtFrame g b) x : Fin (2 * m) → ℝ) -
         (VectorField.mlieBracket (torusModel (2 * m))
          (constVecField (2 * m) b) (gramSchmidtFrame g a) x : Fin (2 * m) → ℝ)) +
      (clamp01 t * clamp01 t) •
        (VectorField.mlieBracket (torusModel (2 * m))
          (gramSchmidtFrame g a) (gramSchmidtFrame g b) x : Fin (2 * m) → ℝ) := by
  obtain ⟨v, rfl⟩ := surjective_ofPi (2 * m) x
  let gs (c : Fin (2 * m)) : (Fin (2 * m) → ℝ) → (Fin (2 * m) → ℝ) :=
    fun u ↦ gramSchmidtFrame g c (ofPi (2 * m) u)
  have hfd : ∀ c : Fin (2 * m),
      fderiv ℝ (fun u ↦ (frameHomotopy g t c (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v =
        clamp01 t • fderiv ℝ (gs c) v := by
    intro c
    have hdiff : DifferentiableAt ℝ (gs c) v :=
      (contDiff_liftVecField (gramSchmidtFrame g c)
        (contMDiff_gramSchmidtFrame g c)).differentiable (by simp) v
    have hhas : HasFDerivAt
        (fun u ↦ (1 - clamp01 t) • (Pi.single c (1 : ℝ) : Fin (2 * m) → ℝ) + clamp01 t • gs c u)
        (0 + clamp01 t • fderiv ℝ (gs c) v) v :=
      (hasFDerivAt_const ((1 - clamp01 t) • (Pi.single c (1 : ℝ) : Fin (2 * m) → ℝ)) v).add
        (hdiff.hasFDerivAt.const_smul (clamp01 t))
    have heq : (fun u ↦ (frameHomotopy g t c (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) =
        fun u ↦ (1 - clamp01 t) • (Pi.single c (1 : ℝ) : Fin (2 * m) → ℝ) + clamp01 t • gs c u :=
      funext fun u ↦ funext fun i ↦ frameHomotopy_coord g t c i (ofPi (2 * m) u)
    rw [heq, hhas.fderiv, zero_add]
  have h1 := mlieBracket_ofPi (frameHomotopy g t a) (frameHomotopy g t b)
    (contMDiff_frameHomotopy g t a) (contMDiff_frameHomotopy g t b) v
  have h01 : ∀ i j : Fin (2 * m), (VectorField.mlieBracket (torusModel (2 * m))
      (constVecField (2 * m) i) (gramSchmidtFrame g j) (ofPi (2 * m) v) : Fin (2 * m) → ℝ) =
      fderiv ℝ (gs j) v (Pi.single i (1 : ℝ) : Fin (2 * m) → ℝ) := fun i j ↦ by
    rw [mlieBracket_ofPi (constVecField (2 * m) i) (gramSchmidtFrame g j)
      (contMDiff_constVecField (2 * m) i) (contMDiff_gramSchmidtFrame g j) v]
    simp_rw [constVecField_apply]
    change fderiv ℝ (gs j) v (Pi.single i (1 : ℝ) : Fin (2 * m) → ℝ) -
      fderiv ℝ (fun _ : Fin (2 * m) → ℝ ↦ (Pi.single i (1 : ℝ) : Fin (2 * m) → ℝ)) v (gs j v) = _
    rw [fderiv_const_apply]; exact sub_zero _
  have h4 : (VectorField.mlieBracket (torusModel (2 * m))
      (gramSchmidtFrame g a) (gramSchmidtFrame g b) (ofPi (2 * m) v) : Fin (2 * m) → ℝ) =
      fderiv ℝ (gs b) v (gs a v) - fderiv ℝ (gs a) v (gs b v) :=
    mlieBracket_ofPi (gramSchmidtFrame g a) (gramSchmidtFrame g b)
      (contMDiff_gramSchmidtFrame g a) (contMDiff_gramSchmidtFrame g b) v
  have hfa : (frameHomotopy g t a (ofPi (2 * m) v) : Fin (2 * m) → ℝ) =
      (1 - clamp01 t) • (Pi.single a (1 : ℝ) : Fin (2 * m) → ℝ) + clamp01 t • gs a v :=
    funext fun i ↦ frameHomotopy_coord g t a i (ofPi (2 * m) v)
  have hfb : (frameHomotopy g t b (ofPi (2 * m) v) : Fin (2 * m) → ℝ) =
      (1 - clamp01 t) • (Pi.single b (1 : ℝ) : Fin (2 * m) → ℝ) + clamp01 t • gs b v :=
    funext fun i ↦ frameHomotopy_coord g t b i (ofPi (2 * m) v)
  rw [h1, h01 a b, h01 b a, h4, hfd a, hfd b]
  let A : Fin (2 * m) → ℝ := fderiv ℝ (gs b) v (Pi.single a (1 : ℝ))
  let B : Fin (2 * m) → ℝ := fderiv ℝ (gs a) v (Pi.single b (1 : ℝ))
  let C : Fin (2 * m) → ℝ := fderiv ℝ (gs b) v (gs a v)
  let D : Fin (2 * m) → ℝ := fderiv ℝ (gs a) v (gs b v)
  change (clamp01 t • fderiv ℝ (gs b) v) (frameHomotopy g t a (ofPi (2 * m) v) : Fin (2 * m) → ℝ) -
    (clamp01 t • fderiv ℝ (gs a) v) (frameHomotopy g t b (ofPi (2 * m) v) : Fin (2 * m) → ℝ) =
    (clamp01 t * (1 - clamp01 t)) • (A - B) + (clamp01 t * clamp01 t) • (C - D)
  rw [hfa, hfb]; simp only [smul_apply, map_add, map_smul]
  change (1 - clamp01 t) • clamp01 t • A + clamp01 t • clamp01 t • C -
    ((1 - clamp01 t) • clamp01 t • B + clamp01 t • clamp01 t • D) = _
  module

private theorem continuous_mlieBracket_frameHomotopy {m : ℕ} (g : TorusMetric (2 * m))
    (a b : Fin (2 * m)) :
    Continuous (fun p : ℝ × UnitAddTorus (Fin (2 * m)) ↦
      (VectorField.mlieBracket (torusModel (2 * m))
        (frameHomotopy g p.1 a) (frameHomotopy g p.1 b) p.2 : Fin (2 * m) → ℝ)) := by
  rw [show (fun p : ℝ × UnitAddTorus (Fin (2 * m)) ↦
      (VectorField.mlieBracket (torusModel (2 * m))
        (frameHomotopy g p.1 a) (frameHomotopy g p.1 b) p.2 : Fin (2 * m) → ℝ)) = _ from
    funext fun p ↦ mlieBracket_frameHomotopy g p.1 a b p.2]
  have hc1 := continuous_mlieBracket_torus (constVecField (2 * m) a) (gramSchmidtFrame g b)
    (contMDiff_constVecField (2 * m) a) (contMDiff_gramSchmidtFrame g b)
  have hc2 := continuous_mlieBracket_torus (constVecField (2 * m) b) (gramSchmidtFrame g a)
    (contMDiff_constVecField (2 * m) b) (contMDiff_gramSchmidtFrame g a)
  have hc3 := continuous_mlieBracket_torus (gramSchmidtFrame g a) (gramSchmidtFrame g b)
    (contMDiff_gramSchmidtFrame g a) (contMDiff_gramSchmidtFrame g b)
  have hs := continuous_clamp01.comp (continuous_fst : Continuous (Prod.fst :
    ℝ × UnitAddTorus (Fin (2 * m)) → ℝ))
  exact ((hs.mul (continuous_const.sub hs)).smul ((hc1.comp continuous_snd).sub
    (hc2.comp continuous_snd))).add ((hs.mul hs).smul (hc3.comp continuous_snd))

private theorem continuous_frameConnForm_homotopy {m : ℕ} (g : TorusMetric (2 * m))
    (p q a : Fin (2 * m)) :
    Continuous (fun z : ℝ × UnitAddTorus (Fin (2 * m)) ↦
      frameConnForm (metricHomotopy g z.1) (frameHomotopy g z.1) p q
        (frameHomotopy g z.1 a) z.2) := by
  have hterm : ∀ i j k : Fin (2 * m),
      Continuous (fun z : ℝ × UnitAddTorus (Fin (2 * m)) ↦
        (metricHomotopy g z.1).inner z.2 (frameHomotopy g z.1 i z.2)
          (VectorField.mlieBracket (torusModel (2 * m))
            (frameHomotopy g z.1 j) (frameHomotopy g z.1 k) z.2)) := fun i j k ↦ by
    rw [show (fun z : ℝ × UnitAddTorus (Fin (2 * m)) ↦
        (metricHomotopy g z.1).inner z.2 (frameHomotopy g z.1 i z.2)
          (VectorField.mlieBracket (torusModel (2 * m))
            (frameHomotopy g z.1 j) (frameHomotopy g z.1 k) z.2)) = _ from
      funext fun z ↦ metricHomotopy_inner_frame_left g z.1 z.2 i _]
    exact continuous_sum_finset_homotopy Finset.univ _ fun c _ ↦
      (continuous_invLowerTri_homotopy g i c).mul
        ((continuous_apply c).comp (continuous_mlieBracket_frameHomotopy g j k))
  rw [show (fun z : ℝ × UnitAddTorus (Fin (2 * m)) ↦
      frameConnForm (metricHomotopy g z.1) (frameHomotopy g z.1) p q
        (frameHomotopy g z.1 a) z.2) = _ from
    funext fun z ↦ frameConnForm_koszul_orthonormal (metricHomotopy g z.1) (frameHomotopy g z.1)
      (contMDiff_frameHomotopy g z.1) (metricHomotopy_orthonormal g z.1) p q a z.2]
  exact (((hterm p a q).neg.sub (hterm q p a)).add (hterm a q p)).div_const 2

private theorem continuous_twistedDiracPosZeroOrder_homotopy {m : ℕ} (g : TorusMetric (2 * m)) :
    Continuous (fun z : ℝ × UnitAddTorus (Fin (2 * m)) ↦
      twistedDiracPosZeroOrder (metricHomotopy g z.1) (frameHomotopy g z.1) z.2) := by
  have hspin : Continuous (fun z : ℝ × UnitAddTorus (Fin (2 * m)) ↦
      ∑ a : Fin (2 * m), (cliffMat m a).comp
        (cliffMatSpinEnd m (fun p q ↦ frameConnForm (metricHomotopy g z.1)
          (frameHomotopy g z.1) p q (frameHomotopy g z.1 a) z.2))) := by
    have hcont : Continuous (fun z : ℝ × UnitAddTorus (Fin (2 * m)) ↦
        ∑ a : Fin (2 * m), (1 / 4 : ℝ) • ∑ p, ∑ q,
          frameConnForm (metricHomotopy g z.1) (frameHomotopy g z.1) p q
            (frameHomotopy g z.1 a) z.2 •
          ((cliffMat m a).comp (cliffMat m p * cliffMat m q))) :=
      continuous_sum_finset_homotopy Finset.univ _ fun a _ ↦
        (continuous_sum_finset_homotopy Finset.univ _ fun p _ ↦
          continuous_sum_finset_homotopy Finset.univ _ fun q _ ↦
            continuous_smul.comp ((continuous_frameConnForm_homotopy g p q a).prodMk
              continuous_const)).const_smul (1 / 4 : ℝ)
    refine hcont.congr fun z ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ext ψ; simp [cliffMatSpinEnd_def, map_sum, ContinuousLinearMap.map_smul_of_tower]
  have hfun : (fun z : ℝ × UnitAddTorus (Fin (2 * m)) ↦
      twistedDiracPosZeroOrder (metricHomotopy g z.1) (frameHomotopy g z.1) z.2) =
    fun z ↦ (toNeg m).comp ((∑ a : Fin (2 * m), (cliffMat m a).comp
      (cliffMatSpinEnd m (fun p q ↦ frameConnForm (metricHomotopy g z.1)
        (frameHomotopy g z.1) p q (frameHomotopy g z.1 a) z.2))).comp (ofPos m)) :=
    funext fun z ↦ twistedDiracPosZeroOrder_def (metricHomotopy g z.1) (frameHomotopy g z.1) z.2
  rw [hfun]
  exact ((ContinuousLinearMap.compL ℂ (SpinPosFiber m) (SpinFiber m) (SpinNegFiber m)
    (toNeg m)).comp ((ContinuousLinearMap.compL ℂ (SpinPosFiber m) (SpinFiber m)
      (SpinFiber m)).flip (ofPos m))).continuous.comp hspin

/-- Operator-norm continuity of `t ↦ twistedDiracPosH1 (metricHomotopy g t) (frameHomotopy g t)`.
-/
theorem continuous_twistedDiracPosH1_homotopy {m : ℕ} (g : TorusMetric (2 * m)) :
    Continuous (fun t : ℝ ↦
      twistedDiracPosH1 (metricHomotopy g t) (frameHomotopy g t)
        (contMDiff_frameHomotopy g t)) := by
  rw [show (fun t : ℝ ↦ twistedDiracPosH1 (metricHomotopy g t) (frameHomotopy g t)
        (contMDiff_frameHomotopy g t)) = _ from funext fun t ↦ twistedDiracPosH1_def _ _ _]
  refine (continuous_sum_finset_homotopy Finset.univ _ fun b _ ↦ ?_).add ?_
  · have hA : Continuous (fun z : ℝ × UnitAddTorus (Fin (2 * m)) ↦
        ∑ a : Fin (2 * m), (frameHomotopy g z.1 a z.2 b : ℝ) • cliffPosMat m a) :=
      continuous_sum_finset_homotopy Finset.univ _ fun a _ ↦
        continuous_smul.comp ((continuous_frameHomotopy_coord g a b).prodMk continuous_const)
    exact ((ContinuousLinearMap.compL ℂ (H1Space m (ParityPos m)) (L2Cube m (ParityPos m))
      (L2Cube m (ParityNeg m))).flip (covDerivH1 m (ParityPos m) b)).continuous.comp
      (continuous_l2MulContEnd_family (fun t x ↦ ∑ a : Fin (2 * m),
        (frameHomotopy g t a x b : ℝ) • cliffPosMat m a) hA)
  · exact ((ContinuousLinearMap.compL ℂ (H1Space m (ParityPos m)) (L2Cube m (ParityPos m))
      (L2Cube m (ParityNeg m))).flip (h1ToL2 m (ParityPos m))).continuous.comp
      (continuous_l2MulContEnd_family
        (fun t x ↦ twistedDiracPosZeroOrder (metricHomotopy g t) (frameHomotopy g t) x)
        (continuous_twistedDiracPosZeroOrder_homotopy g))

private theorem twistedDiracPosH1_homotopy_zero {m : ℕ} (g : TorusMetric (2 * m)) :
    twistedDiracPosH1 (metricHomotopy g 0) (frameHomotopy g 0) (contMDiff_frameHomotopy g 0) =
      flatDiracPosH1 m := by
  have hzero : twistedDiracPosZeroOrder (metricHomotopy g 0) (frameHomotopy g 0) = 0 := by
    funext x; rw [twistedDiracPosZeroOrder_def]
    have hω : ∀ a p q : Fin (2 * m),
        frameConnForm (metricHomotopy g 0) (frameHomotopy g 0) p q
          (frameHomotopy g 0 a) x = 0 := fun a p q ↦ by
      rw [frameConnForm_koszul_orthonormal (metricHomotopy g 0) (frameHomotopy g 0)
        (contMDiff_frameHomotopy g 0) (metricHomotopy_orthonormal g 0)]
      have hbr : ∀ i j : Fin (2 * m), VectorField.mlieBracket (torusModel (2 * m))
          (frameHomotopy g 0 i) (frameHomotopy g 0 j) x = 0 := fun i j ↦ by
        rw [frameHomotopy_zero]; exact mlieBracket_constVecField i j x
      rw [hbr a q, hbr p a, hbr q p]; simp
    have hsum : (∑ a : Fin (2 * m), (cliffMat m a).comp
        (cliffMatSpinEnd m (fun p q ↦ frameConnForm (metricHomotopy g 0) (frameHomotopy g 0)
          p q (frameHomotopy g 0 a) x))) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        have he : cliffMatSpinEnd m (fun p q ↦ frameConnForm (metricHomotopy g 0)
            (frameHomotopy g 0) p q (frameHomotopy g 0 a) x) = 0 := by
          ext ψ; simp [cliffMatSpinEnd_def, hω]
        rw [he, ContinuousLinearMap.comp_zero]
    rw [hsum, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]; rfl
  have hl2_zero : l2MulContEnd (twistedDiracPosZeroOrder (metricHomotopy g 0) (frameHomotopy g 0))
      (continuous_twistedDiracPosZeroOrder (metricHomotopy g 0) (frameHomotopy g 0)
        (contMDiff_frameHomotopy g 0)) = 0 := by
    ext1 f; refine Lp.ext ?_
    filter_upwards [l2MulContEnd_ae (twistedDiracPosZeroOrder (metricHomotopy g 0)
        (frameHomotopy g 0)) _ f,
      Lp.coeFn_zero (SpinNegFiber m) 2 (volume.restrict (unitCube (2 * m)))] with v h1 h2
    rw [h1, hzero, Pi.zero_apply, zero_apply, zero_apply, h2, Pi.zero_apply]
  have hframe : ∀ (b : Fin (2 * m)) (x : UnitAddTorus (Fin (2 * m))),
      (∑ a : Fin (2 * m), (frameHomotopy g 0 a x b : ℝ) • cliffPosMat m a) =
        cliffPosMat m b := fun b x ↦ by
    rw [frameHomotopy_zero, Finset.sum_eq_single b (fun a _ hab ↦ by
      rw [constVecField_apply,
        Pi.single_eq_of_ne (Ne.symm hab)]; exact zero_smul ℝ (cliffPosMat m a))
      (fun h ↦ False.elim (h (Finset.mem_univ _))), constVecField_apply, Pi.single_eq_same,
      one_smul]
  rw [twistedDiracPosH1_def, hl2_zero, ContinuousLinearMap.zero_comp, add_zero, flatDiracPosH1_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; congr 1
  ext1 f; refine Lp.ext ?_
  filter_upwards [l2MulContEnd_ae (fun x ↦ ∑ a : Fin (2 * m),
      (frameHomotopy g 0 a x b : ℝ) • cliffPosMat m a) _ f,
    l2MulContEnd_ae (fun _ ↦ cliffPosMat m b) continuous_const f] with v h1 h2
  rw [h1, h2, hframe b]

private theorem inner_eq_of_same_orthonormal_frame {n : ℕ} (g₁ g₂ : TorusMetric n)
    (e : TorusFrame n)
    (h₁ : ∀ x a b, g₁.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (h₂ : ∀ x a b, g₂.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (x : UnitAddTorus (Fin n)) (u v : TangentSpace (torusModel n) x) :
    g₁.inner x u v = g₂.inner x u v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu : u = 0 := funext fun i ↦ Fin.elim0 i
    rw [hu, map_zero, zero_apply, map_zero, zero_apply]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let : RiemannianBundle (fun y : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) y) :=
      ⟨g₁.toRiemannianMetric⟩
    have hon : Orthonormal ℝ (fun a : Fin n ↦ e a x) := orthonormal_iff_ite.mpr fun a b ↦ h₁ x a b
    let B : OrthonormalBasis (Fin n) ℝ (TangentSpace (torusModel n) x) :=
      (basisOfOrthonormalOfCardEqFinrank hon
        (by change Fintype.card (Fin n) = Module.finrank ℝ (Fin n → ℝ); simp)).toOrthonormalBasis
        (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
    have hB : ∀ a : Fin n, B a = e a x := fun a ↦ by
      dsimp only [B]; rw [Module.Basis.coe_toOrthonormalBasis]
      exact congrFun (coe_basisOfOrthonormalOfCardEqFinrank _ _) a
    have hrepr : ∀ w : TangentSpace (torusModel n) x,
        w = ∑ a : Fin n, g₁.inner x w (e a x) • e a x := fun w ↦
      (B.sum_repr' w).symm.trans (Finset.sum_congr rfl fun a _ ↦ by rw [hB a, real_inner_comm]; rfl)
    conv_lhs => rw [hrepr u, hrepr v]
    conv_rhs => rw [hrepr u, hrepr v]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, h₁, h₂]

private theorem twistedDiracPosH1_homotopy_one {m : ℕ} (g : TorusMetric (2 * m)) :
    twistedDiracPosH1 (metricHomotopy g 1) (frameHomotopy g 1) (contMDiff_frameHomotopy g 1) =
      twistedDiracPosH1 g (gramSchmidtFrame g) (contMDiff_gramSchmidtFrame g) := by
  have hinner : ∀ x u v, (metricHomotopy g 1).inner x u v = g.inner x u v := fun x u v ↦
    inner_eq_of_same_orthonormal_frame (metricHomotopy g 1) g (gramSchmidtFrame g)
      (fun y a b ↦ by simpa only [frameHomotopy_one] using metricHomotopy_orthonormal g 1 y a b)
      (gramSchmidtFrame_orthonormal g) x u v
  have hzero : twistedDiracPosZeroOrder (metricHomotopy g 1) (frameHomotopy g 1) =
      twistedDiracPosZeroOrder g (gramSchmidtFrame g) := by
    funext x; rw [twistedDiracPosZeroOrder_def, twistedDiracPosZeroOrder_def]
    congr 2; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 2; funext p q
    rw [frameConnForm_koszul_orthonormal (metricHomotopy g 1) (frameHomotopy g 1)
      (contMDiff_frameHomotopy g 1) (metricHomotopy_orthonormal g 1),
      frameConnForm_koszul_orthonormal g (gramSchmidtFrame g)
      (contMDiff_gramSchmidtFrame g) (gramSchmidtFrame_orthonormal g)]
    simp only [frameHomotopy_one, hinner]
  rw [twistedDiracPosH1_def, twistedDiracPosH1_def]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ ?_; congr 1
    ext1 f; refine Lp.ext ?_
    filter_upwards [l2MulContEnd_ae (fun x ↦ ∑ a : Fin (2 * m),
        (frameHomotopy g 1 a x b : ℝ) • cliffPosMat m a) _ f,
      l2MulContEnd_ae (fun x ↦ ∑ a : Fin (2 * m),
        (gramSchmidtFrame g a x b : ℝ) • cliffPosMat m a) _ f] with v h1 h2
    rw [h1, h2, frameHomotopy_one]
  · congr 1; ext1 f; refine Lp.ext ?_
    filter_upwards [l2MulContEnd_ae (twistedDiracPosZeroOrder (metricHomotopy g 1)
        (frameHomotopy g 1)) _ f,
      l2MulContEnd_ae (twistedDiracPosZeroOrder g (gramSchmidtFrame g)) _ f] with v h1 h2
    rw [h1, h2, hzero]

/-! ### Section 4: Fredholm index `1` and existence of a nonzero twisted harmonic spinor -/

/-- For every even `m` and smooth Riemannian metric `g` on `UnitAddTorus (Fin (2 * m))`,
`twistedDiracPosH1 g (gramSchmidtFrame g)` is Fredholm of index `1`. -/
theorem isFredholm_and_index_eq_one_twistedDiracPosH1 {m : ℕ} (hm : Even m)
    (g : TorusMetric (2 * m)) :
    (twistedDiracPosH1 g (gramSchmidtFrame g) (contMDiff_gramSchmidtFrame g)).IsFredholm ∧
      (twistedDiracPosH1 g (gramSchmidtFrame g) (contMDiff_gramSchmidtFrame g)).index = 1 := by
  let A : ℝ → H1Space m (ParityPos m) →L[ℂ] L2Cube m (ParityNeg m) := fun t ↦
    twistedDiracPosH1 (metricHomotopy g t) (frameHomotopy g t) (contMDiff_frameHomotopy g t)
  have hflat := isFredholm_and_index_eq_one_flatDiracPosH1 hm
  have hA0 : A 0 = flatDiracPosH1 m := twistedDiracPosH1_homotopy_zero g
  have hA1 : A 1 = twistedDiracPosH1 g (gramSchmidtFrame g) (contMDiff_gramSchmidtFrame g) :=
    twistedDiracPosH1_homotopy_one g
  have hcontOn : ContinuousOn A (Set.Icc (0 : ℝ) 1) :=
    (continuous_twistedDiracPosH1_homotopy g).continuousOn
  have hres := hcontOn.isFredholm_and_index_eq_of_isUpperSemiFredholm_of_isPreconnected
    (fun t _ ↦ isUpperSemiFredholm_twistedDiracPosH1 (metricHomotopy g t) (frameHomotopy g t)
      (contMDiff_frameHomotopy g t) (metricHomotopy_orthonormal g t))
    isPreconnected_Icc (x₀ := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩ (hA0.symm ▸ hflat.1)
    (x := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩
  rw [hA1, hA0, hflat.2] at hres; exact hres

/-- For every even `m` and smooth Riemannian metric `g` on `UnitAddTorus (Fin (2 * m))`,
`twistedDiracPosH1 g (gramSchmidtFrame g)` has a nonzero kernel element. -/
theorem exists_nonzero_ker_twistedDiracPosH1 {m : ℕ} (hm : Even m) (g : TorusMetric (2 * m)) :
    ∃ u : H1Space m (ParityPos m), u ≠ 0 ∧
      twistedDiracPosH1 g (gramSchmidtFrame g) (contMDiff_gramSchmidtFrame g) u = 0 := by
  set T := twistedDiracPosH1 g (gramSchmidtFrame g) (contMDiff_gramSchmidtFrame g)
  have hidx := (isFredholm_and_index_eq_one_twistedDiracPosH1 hm g).2
  rw [ContinuousLinearMap.index_eq_finrank_sub] at hidx
  have hpos_int : (0 : ℤ) < (Module.finrank ℂ (LinearMap.ker (T : H1Space m (ParityPos m) →ₗ[ℂ]
      L2Cube m (ParityNeg m))) : ℤ) := by
    linarith [Int.natCast_nonneg (Module.finrank ℂ (L2Cube m (ParityNeg m) ⧸
      LinearMap.range (T : H1Space m (ParityPos m) →ₗ[ℂ] L2Cube m (ParityNeg m))))]
  have : Nontrivial (LinearMap.ker (T : H1Space m (ParityPos m) →ₗ[ℂ]
      L2Cube m (ParityNeg m))) := Module.nontrivial_of_finrank_pos (by exact_mod_cast hpos_int)
  obtain ⟨⟨u, hu⟩, hne0⟩ := exists_ne (0 : LinearMap.ker (T : H1Space m (ParityPos m) →ₗ[ℂ]
      L2Cube m (ParityNeg m)))
  exact ⟨u, fun h0 ↦ hne0 (Subtype.ext h0), hu⟩

/-! ### Section 5: `k`-fold torus covering pullback and Gromov--Lawson PSC obstruction -/

/-- The `k`-fold self-covering map `x ↦ k • x` on `UnitAddTorus (Fin n)`. -/
def coverMap (n k : ℕ) (x : UnitAddTorus (Fin n)) : UnitAddTorus (Fin n) := k • x

theorem coverMap_def (n k : ℕ) : coverMap n k = fun x ↦ k • x := (rfl)

theorem coverMap_apply (n k : ℕ) (x : UnitAddTorus (Fin n)) : coverMap n k x = k • x :=
  (rfl)

private theorem coverMap_ofPi (n k : ℕ) (v : Fin n → ℝ) :
    coverMap n k (ofPi n v) = ofPi n ((k : ℝ) • v) := by
  ext i; simp only [coverMap_apply, ofPi_apply, Pi.smul_apply, smul_eq_mul]
  change k • QuotientAddGroup.mk (v i) = QuotientAddGroup.mk ((k : ℝ) * v i)
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]

private theorem hasMFDerivAt_localLift {n : ℕ} (v₀ : Fin n → ℝ) :
    HasMFDerivAt (torusModel n) 𝓘(ℝ, Fin n → ℝ) (localLift v₀) (ofPi n v₀)
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
  have hx₀ : ofPi n v₀ ∈ ofPi n '' Metric.ball v₀ (1 / 4) :=
    ⟨v₀, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4), rfl⟩
  have hmd : MDifferentiableAt (torusModel n) 𝓘(ℝ, Fin n → ℝ) (localLift v₀) (ofPi n v₀) :=
    ((contMDiffOn_localLift v₀).contMDiffAt
      ((isOpen_ofPi_ball n v₀).mem_nhds hx₀)).mdifferentiableAt (by simp)
  have hcomp := hmd.hasMFDerivAt.comp v₀ (hasMFDerivAt_ofPi n v₀)
  have hid : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (localLift v₀ ∘ ofPi n) v₀
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
    refine (hasMFDerivAt_id (I := 𝓘(ℝ, Fin n → ℝ)) (x := v₀)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with v hv
    exact localLift_ofPi v₀ hv
  exact hmd.hasMFDerivAt.congr_mfderiv
    (by ext w; exact DFunLike.congr_fun (hcomp.mfderiv.symm.trans hid.mfderiv) w)

theorem contMDiff_coverMap (n k : ℕ) :
    ContMDiff (torusModel n) (torusModel n) (∞ + 1) (coverMap n k) := by
  intro x₀; obtain ⟨v₀, rfl⟩ := surjective_ofPi n x₀
  have hx₀ : ofPi n v₀ ∈ ofPi n '' Metric.ball v₀ (1 / 4) :=
    ⟨v₀, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4), rfl⟩
  have hloc := (contMDiffOn_localLift v₀).contMDiffAt ((isOpen_ofPi_ball n v₀).mem_nhds hx₀)
  have hsmul : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun v : Fin n → ℝ ↦ (k : ℝ) • v) :=
    ((k : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).contMDiff
  have hcongr : ContMDiffAt (torusModel n) (torusModel n) ∞ (coverMap n k) (ofPi n v₀) := by
    refine ((contMDiff_ofPi n).contMDiffAt.comp (ofPi n v₀)
      (hsmul.contMDiffAt.comp (ofPi n v₀) hloc)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ofPi_ball n v₀).mem_nhds hx₀] with x hx
    dsimp only [Function.comp_apply]; rw [← coverMap_ofPi, ofPi_localLift v₀ hx]
  simpa using hcongr

theorem hasMFDerivAt_coverMap (n k : ℕ) (x : UnitAddTorus (Fin n)) :
    HasMFDerivAt (torusModel n) (torusModel n) (coverMap n k) x
      ((k : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
  obtain ⟨v₀, rfl⟩ := surjective_ofPi n x
  have hx₀ : ofPi n v₀ ∈ ofPi n '' Metric.ball v₀ (1 / 4) :=
    ⟨v₀, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4), rfl⟩
  have hloc0 : localLift v₀ (ofPi n v₀) = v₀ :=
    localLift_ofPi v₀ (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))
  have houter : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) (torusModel n)
      (fun v : Fin n → ℝ ↦ ofPi n ((k : ℝ) • v)) (localLift v₀ (ofPi n v₀))
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).comp
        ((k : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ))) := by
    rw [hloc0]
    exact (hasMFDerivAt_ofPi n ((k : ℝ) • v₀)).comp v₀
      ((k : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).hasMFDerivAt
  have hcongr : HasMFDerivAt (torusModel n) (torusModel n) (coverMap n k) (ofPi n v₀)
      (((ContinuousLinearMap.id ℝ (Fin n → ℝ)).comp
        ((k : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ))).comp
          (ContinuousLinearMap.id ℝ (Fin n → ℝ))) := by
    refine (houter.comp (ofPi n v₀) (hasMFDerivAt_localLift v₀)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ofPi_ball n v₀).mem_nhds hx₀] with y hy
    change coverMap n k y = ofPi n ((k : ℝ) • localLift v₀ y)
    rw [← coverMap_ofPi, ofPi_localLift v₀ hy]
  exact hcongr.congr_mfderiv (by ext w; rfl)

theorem isInvertible_mfderiv_coverMap (n : ℕ) {k : ℕ} (hk : 0 < k) (x : UnitAddTorus (Fin n)) :
    (mfderiv (torusModel n) (torusModel n) (coverMap n k) x).IsInvertible := by
  rw [(hasMFDerivAt_coverMap n k x).mfderiv]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    { toFun := fun v ↦ (k : ℝ) • v
      map_add' := smul_add _
      map_smul' := fun r v ↦ smul_comm _ _ _
      invFun := fun v ↦ (k : ℝ)⁻¹ • v
      left_inv := fun v ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hk0, one_smul]
      right_inv := fun v ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hk0, one_smul]
      continuous_toFun := continuous_id.const_smul (k : ℝ)
      continuous_invFun := continuous_id.const_smul (k : ℝ)⁻¹ }
  exact ⟨e, by ext v; rfl⟩

private theorem exists_pos_inner_lower_bound {n : ℕ} (g : TorusMetric n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (y : UnitAddTorus (Fin n)) (w : Fin n → ℝ),
      c₀ * ‖w‖ ^ 2 ≤ g.inner y w w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun y w ↦ ?_⟩
    have hw : w = 0 := funext fun i ↦ Fin.elim0 i
    subst hw; rw [norm_zero, zero_pow (by norm_num), mul_zero]
    change (0 : ℝ) ≤ g.inner y (0 : TangentSpace (torusModel 0) y) 0; rw [map_zero]
  · let : RiemannianBundle (fun y : UnitAddTorus (Fin n) ↦ TangentSpace (torusModel n) y) :=
      ⟨g.toRiemannianMetric⟩
    have hcoeff : ∀ a b : Fin n, Continuous (fun y : UnitAddTorus (Fin n) ↦
        g.inner y (constVecField n a y) (constVecField n b y)) := fun a b ↦
      ((contMDiff_constVecField n a).inner_bundle (contMDiff_constVecField n b)).continuous
    have hexpand : ∀ (y : UnitAddTorus (Fin n)) (w : Fin n → ℝ), g.inner y w w =
        ∑ a : Fin n, ∑ b : Fin n, w a * w b * g.inner y (constVecField n a y)
          (constVecField n b y) := fun y w ↦ by
      have hw : (w : TangentSpace (torusModel n) y) = ∑ a : Fin n, w a • constVecField n a y := by
        funext c; simp_rw [constVecField_apply]
        change w c = (∑ a : Fin n, w a • (Pi.single a (1 : ℝ) : Fin n → ℝ)) c
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by rw [g.symm y]; ring
    have hcont : Continuous (fun p : UnitAddTorus (Fin n) × (Fin n → ℝ) ↦ g.inner p.1 p.2 p.2) := by
      rw [show (fun p : UnitAddTorus (Fin n) × (Fin n → ℝ) ↦ g.inner p.1 p.2 p.2) = _ from
        funext fun p ↦ hexpand p.1 p.2]
      exact continuous_sum_finset_homotopy Finset.univ _ fun a _ ↦
        continuous_sum_finset_homotopy Finset.univ _ fun b _ ↦
          ((((continuous_apply a).comp continuous_snd).mul
            ((continuous_apply b).comp continuous_snd)).mul ((hcoeff a b).comp continuous_fst))
    let K : Set (UnitAddTorus (Fin n) × (Fin n → ℝ)) :=
      (Set.univ : Set (UnitAddTorus (Fin n))) ×ˢ Metric.sphere (0 : Fin n → ℝ) 1
    have hK_nonempty : K.Nonempty := by
      refine ⟨(0, Pi.single ⟨0, hn⟩ (1 : ℝ)), Set.mem_univ _, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
      have hsup : Finset.univ.sup (fun i : Fin n ↦ ‖(Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) i‖₊) =
          (1 : NNReal) := by
        refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (le_trans (by simp) (Finset.le_sup
          (f := fun i : Fin n ↦ ‖(Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) i‖₊)
            (Finset.mem_univ ⟨0, hn⟩)))
        by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp
        · simp [Pi.single_eq_of_ne hi]
      simp [hsup]
    obtain ⟨⟨y₀, w₀⟩, hy₀w₀, hmin⟩ :=
      (isCompact_univ.prod (isCompact_sphere (0 : Fin n → ℝ) 1)).exists_isMinOn
        hK_nonempty hcont.continuousOn
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
      have h1 : ‖w₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy₀w₀.2
      rw [h0, norm_zero] at h1; norm_num at h1
    refine ⟨g.inner y₀ w₀ w₀, g.pos y₀ w₀ hw₀_ne, fun y w ↦ ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; rw [norm_zero, zero_pow (by norm_num), mul_zero]
      change (0 : ℝ) ≤ g.inner y (0 : TangentSpace (torusModel n) y) 0; rw [map_zero]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hle : g.inner y₀ w₀ w₀ ≤ g.inner y (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) :=
        hmin (a := (y, ‖w‖⁻¹ • w)) ⟨Set.mem_univ _, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hwn.ne']⟩
      let wt : TangentSpace (torusModel n) y := w
      have hscale : g.inner y (‖w‖⁻¹ • wt) (‖w‖⁻¹ • wt) = (‖w‖ ^ 2)⁻¹ * g.inner y wt wt := by
        rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        field_simp [hwn.ne']
      have hle' : g.inner y₀ w₀ w₀ ≤ (‖w‖ ^ 2)⁻¹ * g.inner y w w := hle.trans_eq hscale
      have hsq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hwn
      calc g.inner y₀ w₀ w₀ * ‖w‖ ^ 2
          ≤ ((‖w‖ ^ 2)⁻¹ * g.inner y w w) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hle' hsq.le
        _ = g.inner y w w := by field_simp [hsq.ne']

/-- **Gromov--Lawson positive scalar curvature obstruction on `4k`-dimensional tori**: for every
even `m : ℕ`, no smooth Riemannian metric on `UnitAddTorus (Fin (2 * m))` has everywhere strictly
positive scalar curvature. -/
theorem not_hasPositiveScalarCurvature_of_even_half {m : ℕ} (hm : Even m)
    (g : TorusMetric (2 * m)) : ¬ g.HasPositiveScalarCurvature := by
  intro hg
  obtain ⟨ε, hε, hε_le⟩ := hg.exists_pos_le
  obtain ⟨c₀, hc₀, hc₀_le⟩ := exists_pos_inner_lower_bound g
  let C : ℝ := 2 * Real.pi * (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ 2 / c₀
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (Real.sqrt (8 * C / ε))
  set K : ℕ := max 1 k
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 k)
  have hK_sq : 8 * C / ε < (K : ℝ) ^ 2 := by
    have hK_gt : Real.sqrt (8 * C / ε) < (K : ℝ) :=
      lt_of_lt_of_le hk_gt (Nat.cast_le.mpr (le_max_right 1 k))
    have hsq := pow_lt_pow_left₀ hK_gt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let gk : TorusMetric (2 * m) :=
    g.pullback (coverMap (2 * m) K) (contMDiff_coverMap (2 * m) K)
      fun x ↦ (isInvertible_mfderiv_coverMap (2 * m) hK_pos x).injective
  let ek : TorusFrame (2 * m) := gramSchmidtFrame gk
  let ekV (a : Fin (2 * m)) (x : UnitAddTorus (Fin (2 * m))) : Fin (2 * m) → ℝ := ek a x
  have hek_cd := contMDiff_gramSchmidtFrame gk
  have hek_on := gramSchmidtFrame_orthonormal gk
  have hR_ge : ∀ x : UnitAddTorus (Fin (2 * m)), ε ≤ gk.scalarCurvature x := fun x ↦ by
    rw [g.scalarCurvature_pullback_of_isInvertible (contMDiff_coverMap (2 * m) K)
      (fun y ↦ isInvertible_mfderiv_coverMap (2 * m) hK_pos y) x]
    exact hε_le (coverMap (2 * m) K x)
  have hnorm_ek : ∀ (x : UnitAddTorus (Fin (2 * m))) (a : Fin (2 * m)),
      ‖ekV a x‖ ^ 2 ≤ 1 / ((K : ℝ) ^ 2 * c₀) := fun x a ↦ by
    have h1 : gk.inner x (ek a x) (ek a x) = 1 := by simpa using hek_on x a a
    rw [Bundle.ContMDiffRiemannianMetric.pullback_inner,
      (hasMFDerivAt_coverMap (2 * m) K x).mfderiv] at h1
    let v : TangentSpace (torusModel (2 * m)) (coverMap (2 * m) K x) := ekV a x
    have hpull : g.inner (coverMap (2 * m) K x) ((K : ℝ) • v) ((K : ℝ) • v) =
        (K : ℝ) ^ 2 * g.inner (coverMap (2 * m) K x) v v := by
      rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    have h1' : (K : ℝ) ^ 2 * g.inner (coverMap (2 * m) K x) v v = 1 := hpull.symm.trans h1
    have hlb := hc₀_le (coverMap (2 * m) K x) (ekV a x)
    rw [le_div_iff₀' (by positivity : 0 < (K : ℝ) ^ 2 * c₀)]; nlinarith
  have hcurv_le : ∀ x : UnitAddTorus (Fin (2 * m)),
      (1 / 2 : ℝ) * ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
        ‖thetaCurvForm m (ek a x) (ek b x)‖ ≤ (1 / 8 : ℝ) * ε := fun x ↦ by
    have hpt : ∀ a b : Fin (2 * m),
        ‖thetaCurvForm m (ek a x) (ek b x)‖ ≤ 4 * Real.pi * (m : ℝ) / ((K : ℝ) ^ 2 * c₀) := by
      intro a b
      have hbd : ∀ c : Fin (2 * m), ‖ekV c x‖ ≤ Real.sqrt (1 / ((K : ℝ) ^ 2 * c₀)) := fun c ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hnorm_ek x c)
      have hprod : ‖ekV a x‖ * ‖ekV b x‖ ≤ 1 / ((K : ℝ) ^ 2 * c₀) :=
        (mul_le_mul (hbd a) (hbd b) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt (by positivity))
      calc ‖thetaCurvForm m (ek a x) (ek b x)‖
          ≤ 4 * Real.pi * (m : ℝ) * ‖ekV a x‖ * ‖ekV b x‖ :=
            norm_thetaCurvForm_le m (ekV a x) (ekV b x)
        _ = 4 * Real.pi * (m : ℝ) * (‖ekV a x‖ * ‖ekV b x‖) := by ring
        _ ≤ 4 * Real.pi * (m : ℝ) * (1 / ((K : ℝ) ^ 2 * c₀)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 4 * Real.pi * (m : ℝ) / ((K : ℝ) ^ 2 * c₀) := by ring
    have hsum : ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), ‖thetaCurvForm m (ek a x) (ek b x)‖ ≤
        ((2 * m : ℕ) : ℝ) ^ 2 * (4 * Real.pi * (m : ℝ) / ((K : ℝ) ^ 2 * c₀)) :=
      (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpt a b).trans_eq
        (by simp [sq, mul_assoc])
    have hK_bound : C / (K : ℝ) ^ 2 ≤ (1 / 8 : ℝ) * ε := by
      rw [div_lt_iff₀ hε] at hK_sq
      rw [div_le_iff₀ (by positivity : 0 < (K : ℝ) ^ 2)]; linarith
    calc (1 / 2 : ℝ) * ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
          ‖thetaCurvForm m (ek a x) (ek b x)‖
        ≤ (1 / 2 : ℝ) * (((2 * m : ℕ) : ℝ) ^ 2 *
            (4 * Real.pi * (m : ℝ) / ((K : ℝ) ^ 2 * c₀))) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = C / (K : ℝ) ^ 2 := by dsimp only [C]; ring
      _ ≤ (1 / 8 : ℝ) * ε := hK_bound
  have hdom : ∃ δ : ℝ, 0 < δ ∧ ∀ x : UnitAddTorus (Fin (2 * m)),
      δ + (1 / 2 : ℝ) * ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
        ‖thetaCurvForm m (ek a x) (ek b x)‖ ≤ (1 / 4 : ℝ) * gk.scalarCurvature x :=
    ⟨(1 / 8 : ℝ) * ε, by positivity, fun x ↦ by linarith [hR_ge x, hcurv_le x]⟩
  obtain ⟨c, hc, hlb_smooth⟩ := exists_pos_lower_bound_twistedDiracPos gk ek hek_cd hek_on hdom
  have hclosed : IsClosed {u : H1Space m (ParityPos m) |
      c * ‖h1ToL2 m (ParityPos m) u‖ ^ 2 ≤ ‖twistedDiracPosH1 gk ek hek_cd u‖ ^ 2} :=
    isClosed_le
      (continuous_const.mul ((continuous_norm.comp (h1ToL2 m (ParityPos m)).continuous).pow 2))
      ((continuous_norm.comp (twistedDiracPosH1 gk ek hek_cd).continuous).pow 2)
  have hdense_sub : (Submodule.span ℂ (Set.range fun p : (Fin m → ℕ) × ParityPos m ↦
      h1BasisVec m (ParityPos m) p.1 p.2) : Set (H1Space m (ParityPos m))) ⊆
      {u : H1Space m (ParityPos m) |
        c * ‖h1ToL2 m (ParityPos m) u‖ ^ 2 ≤ ‖twistedDiracPosH1 gk ek hek_cd u‖ ^ 2} := by
    intro u hu
    obtain ⟨ψ, h0, _, hD⟩ := exists_section_of_mem_span_h1BasisVec gk ek hek_cd hu
    change c * ‖h1ToL2 m (ParityPos m) u‖ ^ 2 ≤ ‖twistedDiracPosH1 gk ek hek_cd u‖ ^ 2
    rw [h0, hD]; exact hlb_smooth ψ
  have hlb_all : ∀ u : H1Space m (ParityPos m),
      c * ‖h1ToL2 m (ParityPos m) u‖ ^ 2 ≤ ‖twistedDiracPosH1 gk ek hek_cd u‖ ^ 2 := fun u ↦
    ((dense_span_h1BasisVec m (ParityPos m)).closure_eq ▸
      hclosed.closure_subset_iff.mpr hdense_sub) (Set.mem_univ u)
  obtain ⟨u, hu_ne, hu_ker⟩ := exists_nonzero_ker_twistedDiracPosH1 hm gk
  have hu_le := hlb_all u
  rw [hu_ker, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hu_le
  have hsq0 : ‖h1ToL2 m (ParityPos m) u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hu_le hc
  have hnorm0 : ‖h1ToL2 m (ParityPos m) u‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  exact hu_ne (h1ToL2_injective m (ParityPos m)
    ((norm_eq_zero.mp hnorm0).trans (map_zero _).symm))

end PaperLib.TorusDirac

end
